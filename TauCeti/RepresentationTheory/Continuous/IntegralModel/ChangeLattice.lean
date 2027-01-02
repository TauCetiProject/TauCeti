/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.Subquotient
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Hom
public import TauCeti.Topology.Algebra.Module.Quotient
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Change of lattice on discrete coefficients

A stable lattice `T` in a continuous representation `V` gives the coefficient module
`A = V / T` used in ordinary Selmer groups (Skinner–Urban, *The Iwasawa main conjectures
for GL₂*, §1.1). The action is jointly continuous for the quotient topology, which is
discrete when the lattice is open.

For `S ≤ T` the identity of `V` induces a surjection `V / S → V / T`. Its kernel is
the image of `T`, identified with `T / S` by `Submodule.quotientComapSubtypeEquivMapMkQ`.
This gives a finite kernel over a discrete valuation ring with finite residue field.

For a stable subspace `W`, the projection to `(V / W) / im(T)` defines the local condition
by taking a kernel on cohomology. Over a DVR the comparison admits a reverse map up to
a power of the uniformizer, compatible with this projection. This bounds the error on
cohomology even when finiteness of the coefficient kernel does not imply finiteness on
cohomology. For homothetic lattices, scalar multiplication itself gives an isomorphism.
-/

public section

open Submodule

namespace TauCeti.GaloisLattice.IntegralModel

variable {Γ : Type*} [Monoid Γ] [TopologicalSpace Γ] {O : Type*} [CommRing O]

section Basic

variable {E : Type*} [CommRing E] [Algebra O E]
  {V : Type*} [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
  [TopologicalSpace V] [ContinuousAdd V] {ρ : ContinuousRep Γ E V}
  {U : Type*} [AddCommGroup U] [Module E U] [Module O U] [IsScalarTower O E U]
  [TopologicalSpace U] [ContinuousAdd U] {σ : ContinuousRep Γ E U}

/-- The jointly continuous action on the quotient of the ambient representation by
a stable lattice, with scalars restricted to the coefficient ring. -/
def modLattice (T : IntegralModel O ρ) : ContinuousRep Γ O (V ⧸ T.lattice) :=
  (ρ.restrictScalars O).quotient T.lattice (by
    simpa only [ContinuousRep.restrictScalars_apply] using T.stable)

/-- The coefficient representation is the quotient after restriction of scalars to `O`. -/
theorem modLattice_def (T : IntegralModel O ρ) :
    T.modLattice = (ρ.restrictScalars O).quotient T.lattice (by
      simpa only [ContinuousRep.restrictScalars_apply] using T.stable) :=
  (rfl)

@[simp]
theorem modLattice_apply_mk (T : IntegralModel O ρ) (g : Γ) (x : V) :
    T.modLattice g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) := by
  rw [modLattice_def, ContinuousRep.quotient_apply_mk, ContinuousRep.restrictScalars_apply]

omit [ContinuousAdd V] [ContinuousAdd U] in
private theorem mapQ_restrictScalars_apply_mk (T : IntegralModel O ρ) (L : IntegralModel O σ)
    (f : ρ.Hom σ) (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) (x : V) :
    T.lattice.mapQ L.lattice (f.toLinearMap.restrictScalars O) hf (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) := by
  rw [T.lattice.mapQ_apply L.lattice (f.toLinearMap.restrictScalars O) (h := hf),
    LinearMap.restrictScalars_apply, Representation.IntertwiningMap.toLinearMap_apply,
    ContinuousRep.Hom.toIntertwiningMap_apply]

/-- Descent of a continuous intertwiner carrying the source lattice into the target lattice. -/
def mapModLattice (T : IntegralModel O ρ) (L : IntegralModel O σ) (f : ρ.Hom σ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) : T.modLattice.Hom L.modLattice :=
  .ofContinuousLinearMap
    { toLinearMap := T.lattice.mapQ L.lattice (f.toLinearMap.restrictScalars O) hf
      cont := T.lattice.isQuotientMap_mkQ.continuous_iff.mpr
        (L.lattice.continuous_mkQ.comp f.cont) } <| by
    intro g y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp only [ContinuousLinearMap.coe_mk', modLattice_apply_mk,
      mapQ_restrictScalars_apply_mk T L f hf, f.isIntertwining]

@[simp]
theorem mapModLattice_apply_mk (T : IntegralModel O ρ) (L : IntegralModel O σ) (f : ρ.Hom σ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) (x : V) :
    T.mapModLattice L f hf (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := by
  simp only [mapModLattice, ContinuousRep.Hom.ofContinuousLinearMap_apply,
    ContinuousLinearMap.coe_mk', mapQ_restrictScalars_apply_mk T L f hf]

variable {S T L : IntegralModel O ρ}

/-- As a linear map, descent is the map on quotients after restriction of scalars. -/
theorem mapModLattice_toLinearMap (L : IntegralModel O σ) (f : ρ.Hom σ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) :
    (T.mapModLattice L f hf).toLinearMap =
      T.lattice.mapQ L.lattice (f.toLinearMap.restrictScalars O) hf := by
  apply quot_hom_ext
  intro x
  rw [Representation.IntertwiningMap.toLinearMap_apply, ContinuousRep.Hom.toIntertwiningMap_apply,
    mapModLattice_apply_mk, mapQ_restrictScalars_apply_mk T L f hf]

/-- A surjective intertwiner carrying one lattice into another remains surjective
on the quotient coefficients. -/
theorem mapModLattice_surjective (L : IntegralModel O σ) (f : ρ.Hom σ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) (hsurj : Function.Surjective f) :
    Function.Surjective (T.mapModLattice L f hf) := by
  rw [← ContinuousRep.Hom.coe_toIntertwiningMap, ← Representation.IntertwiningMap.coe_toLinearMap,
    mapModLattice_toLinearMap]
  apply Submodule.mapQ_surjective
  simpa only [LinearMap.coe_restrictScalars, Representation.IntertwiningMap.coe_toLinearMap,
    ContinuousRep.Hom.coe_toIntertwiningMap] using hsurj

/-- The canonical surjection on coefficients induced by an inclusion of lattices. -/
def changeLattice (h : S ≤ T) : S.modLattice.Hom T.modLattice :=
  S.mapModLattice T (.id ρ) (fun _ hx ↦ by simpa using lattice_le_lattice.mpr h hx)

@[simp]
theorem changeLattice_apply_mk (h : S ≤ T) (x : V) :
    changeLattice h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  simp [changeLattice]

/-- Forgetting continuity and equivariance gives the canonical quotient map. -/
theorem changeLattice_toLinearMap (h : S ≤ T) :
    (changeLattice h).toLinearMap = factor (lattice_le_lattice.mpr h) := by
  rw [changeLattice, mapModLattice_toLinearMap, factor]
  apply quot_hom_ext
  intro x
  rw [mapQ_restrictScalars_apply_mk, ContinuousRep.Hom.id_apply, mapQ_apply, LinearMap.id_apply]

/-- Morphisms from the coefficient representation agree if they agree on classes of
ambient vectors. -/
@[ext 1100]
theorem modLattice_hom_ext {N : Type*} [AddCommMonoid N] [Module O N] [TopologicalSpace N]
    {τ : ContinuousRep Γ O N} {f g : S.modLattice.Hom τ}
    (h : ∀ x : V, f (Submodule.Quotient.mk x) = g (Submodule.Quotient.mk x)) : f = g :=
  ContinuousRep.Hom.ext fun x ↦ Submodule.Quotient.induction_on _ x h

/-- Descending a composite agrees with composing the two descents. -/
theorem mapModLattice_comp_mapModLattice {P : Type*} [AddCommGroup P] [Module E P] [Module O P]
    [IsScalarTower O E P] [TopologicalSpace P] [ContinuousAdd P] {τ : ContinuousRep Γ E P}
    (L : IntegralModel O σ) (N : IntegralModel O τ) (f : ρ.Hom σ) (g : σ.Hom τ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) (hg : ∀ y ∈ L.lattice, g y ∈ N.lattice) :
    (L.mapModLattice N g hg).comp (T.mapModLattice L f hf) =
      T.mapModLattice N (g.comp f) (fun x hx ↦ by simpa using hg _ (hf x hx)) := by
  ext x
  simp

@[simp]
theorem mapModLattice_id (h : ∀ x ∈ S.lattice, ContinuousRep.Hom.id ρ x ∈ T.lattice) :
    S.mapModLattice T (.id ρ) h =
      changeLattice (show S ≤ T from lattice_le_lattice.mp fun x hx ↦ by simpa using h x hx) :=
  (rfl)

@[simp]
theorem changeLattice_self (T : IntegralModel O ρ) :
    changeLattice (lattice_le_lattice.mp (le_refl T.lattice)) = .id T.modLattice := by
  ext x
  simp

@[simp]
theorem changeLattice_comp (h : S ≤ T) (k : T ≤ L) :
    (changeLattice k).comp (changeLattice h) =
      changeLattice (lattice_le_lattice.mp
        ((lattice_le_lattice.mpr h).trans (lattice_le_lattice.mpr k))) := by
  ext x
  simp

/-- Every coefficient class lifts through change of lattice. -/
theorem changeLattice_surjective (h : S ≤ T) :
    Function.Surjective (changeLattice h) := by
  unfold changeLattice
  apply mapModLattice_surjective
  simp [Function.Surjective]

/-- The kernel of change of lattice is the image of the larger lattice in the source. -/
theorem ker_changeLattice (h : S ≤ T) :
    LinearMap.ker (changeLattice h).toLinearMap = T.lattice.map S.lattice.mkQ := by
  rw [changeLattice_toLinearMap, factor, ker_mapQ, comap_id]

/-- The kernel is finite whenever the lattice inclusion has finite cokernel. -/
theorem finite_ker_changeLattice (h : S ≤ T)
    [Finite (T.lattice ⧸ S.lattice.comap T.lattice.subtype)] :
    Finite (LinearMap.ker (changeLattice h).toLinearMap) := by
  rw [ker_changeLattice]
  exact Finite.of_equiv _ (T.lattice.quotientComapSubtypeEquivMapMkQ S.lattice).toEquiv

/-- Descent commutes with enlarging both lattices. -/
theorem changeLattice_comp_mapModLattice {L L' : IntegralModel O σ}
    (h : S ≤ T) (k : L ≤ L') (f : ρ.Hom σ)
    (hS : ∀ x ∈ S.lattice, f x ∈ L.lattice) (hT : ∀ x ∈ T.lattice, f x ∈ L'.lattice) :
    (changeLattice k).comp (S.mapModLattice L f hS) =
      (T.mapModLattice L' f hT).comp (changeLattice h) := by
  ext x
  simp

variable [ContinuousConstSMul E V]

/-- Multiplication by an ambient scalar carrying one lattice into another. The scalar need
not be integral, so this also applies to the inverse of a homothety. -/
def smulModLattice (S T : IntegralModel O ρ) (c : E)
    (hc : ∀ x ∈ S.lattice, c • x ∈ T.lattice) : S.modLattice.Hom T.modLattice :=
  S.mapModLattice T (c • ContinuousRep.Hom.id ρ) (by simpa using hc)

@[simp]
theorem smulModLattice_apply_mk (c : E) (hc : ∀ x ∈ S.lattice, c • x ∈ T.lattice) (x : V) :
    S.smulModLattice T c hc (Submodule.Quotient.mk x) = Submodule.Quotient.mk (c • x) := by
  simp [smulModLattice]

/-- Multiplication by one induces the canonical change of lattice. -/
@[simp]
theorem smulModLattice_one (h : ∀ x ∈ S.lattice, (1 : E) • x ∈ T.lattice) :
    S.smulModLattice T 1 h =
      changeLattice (lattice_le_lattice.mp fun x hx ↦ by simpa using h x hx) := by
  ext x
  simp

/-- Composing scalar maps multiplies their scalars. -/
@[simp]
theorem smulModLattice_comp_smulModLattice (c d : E)
    (hc : ∀ x ∈ S.lattice, c • x ∈ T.lattice) (hd : ∀ x ∈ T.lattice, d • x ∈ L.lattice) :
    (T.smulModLattice L d hd).comp (S.smulModLattice T c hc) =
      S.smulModLattice L (d * c) (fun x hx ↦ by rw [mul_smul]; exact hd _ (hc x hx)) := by
  ext x
  simp [smul_smul]

/-- Changing the source lattice before a scalar map preserves the scalar. -/
@[simp]
theorem smulModLattice_comp_changeLattice (h : S ≤ T) (c : E)
    (hc : ∀ x ∈ T.lattice, c • x ∈ L.lattice) :
    (T.smulModLattice L c hc).comp (changeLattice h) =
      S.smulModLattice L c (fun x hx ↦ hc x (lattice_le_lattice.mpr h hx)) := by
  ext x
  simp

/-- Enlarging the target lattice after a scalar map preserves the scalar. -/
@[simp]
theorem changeLattice_comp_smulModLattice (h : T ≤ L) (c : E)
    (hc : ∀ x ∈ S.lattice, c • x ∈ T.lattice) :
    (changeLattice h).comp (S.smulModLattice T c hc) =
      S.smulModLattice L c (fun x hx ↦ lattice_le_lattice.mpr h (hc x hx)) := by
  ext x
  simp

/-- Scalar multiplication identifies the coefficient representations of homothetic lattices. -/
def smulModLatticeIso (T : IntegralModel O ρ) (c : Eˣ) :
    T.modLattice.Iso (c • T).modLattice :=
  .ofHomInv
    (T.smulModLattice (c • T) c (fun x hx ↦ by
      rw [lattice_smul]
      exact smul_mem_pointwise_smul x c T.lattice hx))
    ((c • T).smulModLattice T (↑c⁻¹ : E) (fun x hx ↦ by
      rw [lattice_smul] at hx
      exact (Set.mem_smul_set_iff_inv_smul_mem (a := c) (A := (T.lattice : Set V))).mp hx))
    (by simp)
    (by simp)

/-- The forward morphism of the homothety is multiplication by `c`. -/
@[simp]
theorem toHom_smulModLatticeIso (T : IntegralModel O ρ) (c : Eˣ) :
    (T.smulModLatticeIso c).toHom = T.smulModLattice (c • T) c (fun x hx ↦ by
      rw [lattice_smul]
      exact smul_mem_pointwise_smul x c T.lattice hx) := by
  rw [smulModLatticeIso, ContinuousRep.Iso.toHom_ofHomInv]

/-- The inverse morphism of the homothety is multiplication by `c⁻¹`. -/
@[simp]
theorem toHom_smulModLatticeIso_symm (T : IntegralModel O ρ) (c : Eˣ) :
    (T.smulModLatticeIso c).symm.toHom =
      (c • T).smulModLattice T (↑c⁻¹ : E) (fun x hx ↦ by
        rw [lattice_smul] at hx
        exact (Set.mem_smul_set_iff_inv_smul_mem (a := c) (A := (T.lattice : Set V))).mp hx) := by
  rw [smulModLatticeIso, ContinuousRep.Iso.ofHomInv_symm, ContinuousRep.Iso.toHom_ofHomInv]

@[simp]
theorem smulModLatticeIso_apply_mk (T : IntegralModel O ρ) (c : Eˣ) (x : V) :
    T.smulModLatticeIso c (Submodule.Quotient.mk x) = Submodule.Quotient.mk (c • x) := by
  simp [smulModLatticeIso, Units.smul_def]

@[simp]
theorem smulModLatticeIso_symm_apply_mk (T : IntegralModel O ρ) (c : Eˣ) (x : V) :
    (T.smulModLatticeIso c).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (c⁻¹ • x) := by
  apply (T.smulModLatticeIso c).injective
  simp

/-- When `a T ≤ S ≤ T`, changing lattice and then multiplying back gives `a` on `V / S`. -/
@[simp]
theorem smulModLattice_changeLattice (h : S ≤ T) (a : O)
    (ha : ∀ x ∈ T.lattice, algebraMap O E a • x ∈ S.lattice) (x : V ⧸ S.lattice) :
    T.smulModLattice S (algebraMap O E a) ha (changeLattice h x) = a • x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp

/-- In the other order the composite is multiplication by `a` on `V / T`. -/
@[simp]
theorem changeLattice_smulModLattice (h : S ≤ T) (a : O)
    (ha : ∀ x ∈ T.lattice, algebraMap O E a • x ∈ S.lattice) (x : V ⧸ T.lattice) :
    changeLattice h (T.smulModLattice S (algebraMap O E a) ha x) = a • x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp

end Basic

section LocalRing

variable {E : Type*} [Field E] [Algebra O E] [IsFractionRing O E]
  {V : Type*} [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
  [TopologicalSpace V] [ContinuousAdd V] {ρ : ContinuousRep Γ E V}
  [IsLocalRing O] [IsNoetherianRing O] [Ring.KrullDimLE 1 O]
  {S T : IntegralModel O ρ}

/-- Over a Noetherian local domain of dimension at most one, the natural cardinality
of the kernel is the natural cardinality of the residue field raised to the relative length
of the lattices. Here `Nat.card` counts an infinite type as zero. -/
theorem natCard_ker_changeLattice (h : S ≤ T) :
    Nat.card (LinearMap.ker (changeLattice h).toLinearMap) =
      Nat.card (IsLocalRing.ResidueField O) ^ (T.lattice.lengthIndex S.lattice).toNat := by
  rw [ker_changeLattice, ← Nat.card_congr
    (T.lattice.quotientComapSubtypeEquivMapMkQ S.lattice).toEquiv,
    lengthIndex_of_le (lattice_le_lattice.mpr h), Int.toNat_natCast]
  exact natCard_eq_pow_of_length_eq (ENat.natCast_toNat
    (length_quotient_comap_subtype_ne_top E (IsLattice.fg E T.lattice) S.lattice)).symm

/-- Over a Noetherian local domain of dimension at most one with finite residue field,
the kernel of change of lattice is finite. -/
theorem finite_ker_changeLattice_of_finite_residueField [Finite (IsLocalRing.ResidueField O)]
    (h : S ≤ T) : Finite (LinearMap.ker (changeLattice h).toLinearMap) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_ker_changeLattice]
    exact pow_ne_zero _ Nat.card_pos.ne'

end LocalRing

section Filtration

variable {E : Type*} [Field E] [Algebra O E] [IsFractionRing O E]
  {V : Type*} [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
  [TopologicalSpace V] [ContinuousAdd V] {ρ : ContinuousRep Γ E V}
  (T : IntegralModel O ρ) (W : Submodule E V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W)

/-- The projection from `V / T` to the coefficients of the quotient representation,
`(V / W) / im(T)`. For an ordinary line this is the map to the minus coefficients. -/
def modLatticeProjection :
    T.modLattice.Hom (T.quotientModel W hW).modLattice :=
  T.mapModLattice (T.quotientModel W hW)
    (.ofContinuousLinearMap W.mkQL (by
      intro g x
      simp only [mkQL_apply, mkQ_apply, ContinuousRep.quotient_apply_mk]))
    (fun x hx ↦ by
      rw [lattice_quotientModel, ContinuousRep.Hom.ofContinuousLinearMap_apply]
      exact mem_map_of_mem hx)

@[simp]
theorem modLatticeProjection_apply_mk (x : V) :
    T.modLatticeProjection W hW (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (W.mkQ x) := by
  simp [modLatticeProjection]

/-- Underlying linear map of the projection to the quotient coefficients. -/
theorem modLatticeProjection_toLinearMap :
    (T.modLatticeProjection W hW).toLinearMap =
      T.lattice.mapQ (T.quotientModel W hW).lattice (W.mkQ.restrictScalars O)
        (by rw [lattice_quotientModel]; exact le_comap_map _ _) := by
  rw [modLatticeProjection, mapModLattice_toLinearMap]
  apply quot_hom_ext
  intro x
  rw [mapQ_restrictScalars_apply_mk, ContinuousRep.Hom.ofContinuousLinearMap_apply, mkQL_apply,
    mapQ_apply, LinearMap.restrictScalars_apply]

/-- The projection `V / T → (V / W) / im(T)` is surjective. -/
theorem modLatticeProjection_surjective :
    Function.Surjective (T.modLatticeProjection W hW) := by
  unfold modLatticeProjection
  apply mapModLattice_surjective
  simpa only [Function.Surjective, ContinuousRep.Hom.ofContinuousLinearMap_apply, mkQL_apply]
    using W.mkQ_surjective

/-- The kernel of the projection is the image of the invariant subspace in `V / T`. -/
theorem ker_modLatticeProjection :
    LinearMap.ker (T.modLatticeProjection W hW).toLinearMap =
      (W.restrictScalars O).map T.lattice.mkQ := by
  rw [modLatticeProjection_toLinearMap, ker_mapQ, lattice_quotientModel, comap_map_eq]
  simp only [LinearMap.ker_restrictScalars, ker_mkQ, Submodule.map_sup, mkQ_map_self, bot_sup_eq]

variable {T} {S : IntegralModel O ρ}

/-- Change of lattice commutes with the projection to the coefficients of the quotient
representation `V / W`. -/
theorem modLatticeProjection_comp_changeLattice (h : S ≤ T) :
    (T.modLatticeProjection W hW).comp (changeLattice h) =
      (changeLattice (quotientModel_mono W hW h)).comp (S.modLatticeProjection W hW) := by
  unfold modLatticeProjection
  exact (changeLattice_comp_mapModLattice h (quotientModel_mono W hW h) _ _ _).symm

/-- Scalar multiplication commutes with the projection to the coefficients of the quotient
representation `V / W`. -/
theorem modLatticeProjection_comp_smulModLattice [ContinuousConstSMul E V]
    (c : E) (hc : ∀ x ∈ S.lattice, c • x ∈ T.lattice) :
    (T.modLatticeProjection W hW).comp (S.smulModLattice T c hc) =
      ((S.quotientModel W hW).smulModLattice (T.quotientModel W hW) c
        (smul_mem_quotientModel W hW c hc)).comp (S.modLatticeProjection W hW) := by
  ext x
  simp

/-- Over a DVR, one exponent works for change of lattice on both the ambient coefficients
and the quotient coefficients. The reverse maps commute with the projection, so they
preserve the kernel condition obtained by projecting cocycles. -/
theorem exists_changeLattice_inverse_up_to_pow [IsDomain O] [IsDiscreteValuationRing O]
    [ContinuousConstSMul E V] (h : S ≤ T)
    {π : O} (hπ : π ∈ IsLocalRing.maximalIdeal O) :
    ∃ (n : ℕ) (f : T.modLattice.Hom S.modLattice)
        (g : (T.quotientModel W hW).modLattice.Hom (S.quotientModel W hW).modLattice),
      (S.modLatticeProjection W hW).comp f = g.comp (T.modLatticeProjection W hW) ∧
      (∀ x, f (changeLattice h x) = π ^ n • x) ∧ (∀ y, changeLattice h (f y) = π ^ n • y) ∧
      (∀ x, g (changeLattice (quotientModel_mono W hW h) x) = π ^ n • x) ∧
      (∀ y, changeLattice (quotientModel_mono W hW h) (g y) = π ^ n • y) := by
  obtain ⟨n, hn, _⟩ := T.exists_pow_le S
  have ha (x : V) (hx : x ∈ T.lattice) : algebraMap O E (π ^ n) • x ∈ S.lattice := by
    rw [algebraMap_smul]
    exact hn (smul_mem_smul (Ideal.pow_mem_pow hπ n) hx)
  refine ⟨n, _, _, modLatticeProjection_comp_smulModLattice W hW _ ha, ?_⟩
  simp only [smulModLattice_changeLattice, changeLattice_smulModLattice, implies_true, and_self]

end Filtration

end TauCeti.GaloisLattice.IntegralModel
