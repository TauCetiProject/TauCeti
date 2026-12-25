/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.Subquotient
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Hom
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RepresentationTheory.RestrictScalars
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Topology.Algebra.Module.Quotient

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
  let ρ₀ : ContinuousRep Γ O V := ⟨ρ.toRepresentation.restrictScalars O, by
    simpa only [Representation.restrictScalars_apply] using ρ.continuous_action⟩
  ρ₀.quotient T.lattice (fun g x hx ↦ by
    rw [← ContinuousRep.coe_toRepresentation, Representation.restrictScalars_apply]
    exact T.stable g x hx)

@[simp]
theorem modLattice_apply_mk (T : IntegralModel O ρ) (g : Γ) (x : V) :
    T.modLattice g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) := by
  unfold modLattice
  rw [ContinuousRep.quotient_apply_mk, ← ContinuousRep.coe_toRepresentation,
    Representation.restrictScalars_apply, ContinuousRep.coe_toRepresentation]

/-- Descent of a continuous intertwiner carrying the source lattice into the target lattice. -/
def mapModLattice (T : IntegralModel O ρ) (L : IntegralModel O σ) (f : ρ.Hom σ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) : T.modLattice.Hom L.modLattice :=
  .ofContinuousLinearMap
    { toLinearMap := T.lattice.mapQ L.lattice (f.toLinearMap.restrictScalars O) hf
      cont := T.lattice.isQuotientMap_mkQ.continuous_iff.mpr
        (L.lattice.continuous_mkQ.comp f.cont) } <| by
    intro g y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [modLattice_apply_mk]
    have hm (z : V) := T.lattice.mapQ_apply L.lattice (f.toLinearMap.restrictScalars O)
      (h := hf) z
    simp only [ContinuousLinearMap.coe_mk']
    rw [hm, hm, modLattice_apply_mk]
    exact congrArg L.lattice.mkQ (f.isIntertwining g x)

@[simp]
theorem mapModLattice_apply_mk (T : IntegralModel O ρ) (L : IntegralModel O σ) (f : ρ.Hom σ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) (x : V) :
    T.mapModLattice L f hf (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := by
  rw [mapModLattice, ContinuousRep.Hom.ofContinuousLinearMap_apply]
  exact T.lattice.mapQ_apply L.lattice (f.toLinearMap.restrictScalars O) (h := hf) x

variable {S T L : IntegralModel O ρ}

/-- As a linear map, descent is the map on quotients after restriction of scalars. -/
theorem mapModLattice_toLinearMap (L : IntegralModel O σ) (f : ρ.Hom σ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) :
    (T.mapModLattice L f hf).toLinearMap =
      T.lattice.mapQ L.lattice (f.toLinearMap.restrictScalars O) hf :=
  quot_hom_ext _ _ _ (T.mapModLattice_apply_mk L f hf)

/-- The canonical surjection on coefficients induced by an inclusion of lattices. -/
def changeLattice (h : S.lattice ≤ T.lattice) : S.modLattice.Hom T.modLattice :=
  S.mapModLattice T (.id ρ) (fun _ hx ↦ by simpa using h hx)

@[simp]
theorem changeLattice_apply_mk (h : S.lattice ≤ T.lattice) (x : V) :
    changeLattice h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  simp [changeLattice]

/-- Forgetting continuity and equivariance gives the canonical quotient map. -/
theorem changeLattice_toLinearMap (h : S.lattice ≤ T.lattice) :
    (changeLattice h).toLinearMap = factor h :=
  quot_hom_ext _ _ _ (changeLattice_apply_mk h)

/-- Two coefficient morphisms agree if they agree on classes of ambient vectors. -/
theorem modLattice_hom_ext {L : IntegralModel O σ} {f g : S.modLattice.Hom L.modLattice}
    (h : ∀ x : V, f (Submodule.Quotient.mk x) = g (Submodule.Quotient.mk x)) : f = g :=
  ContinuousRep.Hom.ext fun x ↦ Submodule.Quotient.induction_on _ x h

/-- Descending a composite agrees with composing the two descents. -/
theorem mapModLattice_comp_mapModLattice {P : Type*} [AddCommGroup P] [Module E P] [Module O P]
    [IsScalarTower O E P] [TopologicalSpace P] [ContinuousAdd P] {τ : ContinuousRep Γ E P}
    (L : IntegralModel O σ) (N : IntegralModel O τ) (f : ρ.Hom σ) (g : σ.Hom τ)
    (hf : ∀ x ∈ T.lattice, f x ∈ L.lattice) (hg : ∀ y ∈ L.lattice, g y ∈ N.lattice) :
    (L.mapModLattice N g hg).comp (T.mapModLattice L f hf) =
      T.mapModLattice N (g.comp f) (fun x hx ↦ by simpa using hg _ (hf x hx)) := by
  apply modLattice_hom_ext
  intro x
  simp

@[simp]
theorem mapModLattice_id (h : ∀ x ∈ S.lattice, ContinuousRep.Hom.id ρ x ∈ T.lattice) :
    S.mapModLattice T (.id ρ) h =
      changeLattice (S := S) (T := T) (fun x hx ↦ by simpa using h x hx) :=
  (rfl)

@[simp]
theorem changeLattice_self (T : IntegralModel O ρ) :
    changeLattice (S := T) (T := T) le_rfl = .id T.modLattice := by
  apply modLattice_hom_ext
  intro x
  simp

@[simp]
theorem changeLattice_comp (h : S.lattice ≤ T.lattice) (k : T.lattice ≤ L.lattice) :
    (changeLattice k).comp (changeLattice h) =
      changeLattice (S := S) (T := L) (h.trans k) := by
  apply modLattice_hom_ext
  intro x
  simp

/-- Every coefficient class lifts through change of lattice. -/
theorem changeLattice_surjective (h : S.lattice ≤ T.lattice) :
    Function.Surjective (changeLattice h) := by
  have hs := factor_surjective h
  rw [← changeLattice_toLinearMap h] at hs
  exact hs

/-- The kernel of change of lattice is the image of the larger lattice in the source. -/
theorem ker_changeLattice (h : S.lattice ≤ T.lattice) :
    LinearMap.ker (changeLattice h).toLinearMap = T.lattice.map S.lattice.mkQ := by
  rw [changeLattice_toLinearMap, factor, ker_mapQ, comap_id]

/-- The kernel is finite whenever the lattice inclusion has finite cokernel. -/
theorem finite_ker_changeLattice (h : S.lattice ≤ T.lattice)
    [Finite (T.lattice ⧸ S.lattice.comap T.lattice.subtype)] :
    Finite (LinearMap.ker (changeLattice h).toLinearMap) := by
  rw [ker_changeLattice]
  exact Finite.of_equiv _ (T.lattice.quotientComapSubtypeEquivMapMkQ S.lattice).toEquiv

/-- Descent commutes with enlarging both lattices. -/
theorem changeLattice_comp_mapModLattice {L L' : IntegralModel O σ}
    (h : S.lattice ≤ T.lattice) (k : L.lattice ≤ L'.lattice) (f : ρ.Hom σ)
    (hS : ∀ x ∈ S.lattice, f x ∈ L.lattice) (hT : ∀ x ∈ T.lattice, f x ∈ L'.lattice) :
    (changeLattice k).comp (S.mapModLattice L f hS) =
      (T.mapModLattice L' f hT).comp (changeLattice h) := by
  apply modLattice_hom_ext
  intro x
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

/-- Scalar multiplication identifies the coefficient representations of homothetic lattices. -/
def smulModLatticeIso (T : IntegralModel O ρ) (c : Eˣ) :
    T.modLattice.Iso (c • T).modLattice :=
  .ofHomInv
    (T.smulModLattice (c • T) c (fun x hx ↦ by
      rw [lattice_smul]
      exact smul_mem_pointwise_smul x c T.lattice hx))
    ((c • T).smulModLattice T (↑c⁻¹ : E) (fun x hx ↦ by
      rw [lattice_smul] at hx
      obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists x c T.lattice).mp hx
      simpa only [Units.smul_def, smul_smul, Units.inv_mul, one_smul] using hy))
    (by
      apply modLattice_hom_ext
      intro x
      simp [smul_smul])
    (by
      apply modLattice_hom_ext
      intro x
      simp [smul_smul])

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
theorem smulModLattice_changeLattice (h : S.lattice ≤ T.lattice) (a : O)
    (ha : ∀ x ∈ T.lattice, algebraMap O E a • x ∈ S.lattice) (x : V ⧸ S.lattice) :
    T.smulModLattice S (algebraMap O E a) ha (changeLattice h x) = a • x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp

/-- In the other order the composite is multiplication by `a` on `V / T`. -/
@[simp]
theorem changeLattice_smulModLattice (h : S.lattice ≤ T.lattice) (a : O)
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
theorem natCard_ker_changeLattice (h : S.lattice ≤ T.lattice) :
    Nat.card (LinearMap.ker (changeLattice h).toLinearMap) =
      Nat.card (IsLocalRing.ResidueField O) ^ (T.lattice.lengthIndex S.lattice).toNat := by
  rw [ker_changeLattice, ← Nat.card_congr
    (T.lattice.quotientComapSubtypeEquivMapMkQ S.lattice).toEquiv,
    lengthIndex_of_le h, Int.toNat_natCast]
  exact natCard_eq_pow_of_length_eq (ENat.natCast_toNat
    (length_quotient_comap_subtype_ne_top E (IsLattice.fg E T.lattice) S.lattice)).symm

/-- In particular, for a DVR with finite residue field the kernel is automatically finite. -/
theorem finite_ker_changeLattice_of_finite_residueField [Finite (IsLocalRing.ResidueField O)]
    (h : S.lattice ≤ T.lattice) : Finite (LinearMap.ker (changeLattice h).toLinearMap) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_ker_changeLattice]
    exact pow_ne_zero _ Nat.card_pos.ne'

end LocalRing

section ImageLattices

variable {E : Type*} [Field E] [Algebra O E] [IsFractionRing O E]
  {V : Type*} [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
  [TopologicalSpace V] [ContinuousAdd V] {ρ : ContinuousRep Γ E V}
  {S T : IntegralModel O ρ} (W : Submodule E V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W)

/-- Enlarging the lattice enlarges its image in the quotient representation. -/
theorem quotientModel_mono (h : S.lattice ≤ T.lattice) :
    (S.quotientModel W hW).lattice ≤ (T.quotientModel W hW).lattice := by
  rw [lattice_quotientModel, lattice_quotientModel]
  exact map_mono h

/-- A scalar carrying one lattice into another acts by the same scalar on the image lattices. -/
theorem smul_mem_quotientModel (c : E) (hc : ∀ x ∈ S.lattice, c • x ∈ T.lattice) :
    ∀ x ∈ (S.quotientModel W hW).lattice, c • x ∈ (T.quotientModel W hW).lattice := by
  rw [lattice_quotientModel, lattice_quotientModel]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, hc x hx, W.mkQ.map_smul c x⟩

end ImageLattices

section Filtration

variable {E : Type*} [Field E] [Algebra O E] [IsFractionRing O E]
  {V : Type*} [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] {ρ : ContinuousRep Γ E V}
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
        (by rw [lattice_quotientModel]; exact le_comap_map _ _) :=
  quot_hom_ext _ _ _ (T.modLatticeProjection_apply_mk W hW)

/-- Every minus class lifts to a coefficient class. -/
theorem modLatticeProjection_surjective :
    Function.Surjective (T.modLatticeProjection W hW) := by
  have hs := T.lattice.mapQ_surjective (T.quotientModel W hW).lattice
    (W.mkQ.restrictScalars O) (by rw [lattice_quotientModel]; exact le_comap_map _ _)
    W.mkQ_surjective
  rw [← modLatticeProjection_toLinearMap T W hW] at hs
  exact hs

/-- The kernel of the projection is the image of the invariant subspace in `V / T`. -/
theorem ker_modLatticeProjection :
    LinearMap.ker (T.modLatticeProjection W hW).toLinearMap =
      (W.restrictScalars O).map T.lattice.mkQ := by
  rw [modLatticeProjection_toLinearMap, ker_mapQ, lattice_quotientModel, comap_map_eq]
  simp only [LinearMap.ker_restrictScalars, ker_mkQ, Submodule.map_sup, mkQ_map_self, bot_sup_eq]

variable {T} {S : IntegralModel O ρ}

/-- Change of lattice respects the local projection. -/
theorem modLatticeProjection_comp_changeLattice (h : S.lattice ≤ T.lattice) :
    (T.modLatticeProjection W hW).comp (changeLattice h) =
      (changeLattice (quotientModel_mono W hW h)).comp (S.modLatticeProjection W hW) := by
  unfold modLatticeProjection
  exact (changeLattice_comp_mapModLattice h (quotientModel_mono W hW h) _ _ _).symm

/-- The reverse scalar map also respects the local projection. -/
theorem modLatticeProjection_comp_smulModLattice [TopologicalSpace E]
    [ContinuousSMul E V] (c : E)
    (hc : ∀ x ∈ S.lattice, c • x ∈ T.lattice) :
    (T.modLatticeProjection W hW).comp (S.smulModLattice T c hc) =
      ((S.quotientModel W hW).smulModLattice (T.quotientModel W hW) c
        (smul_mem_quotientModel W hW c hc)).comp (S.modLatticeProjection W hW) := by
  apply modLattice_hom_ext
  intro x
  simp

/-- Over a DVR, one exponent works for change of lattice on both the ambient coefficients
and the quotient coefficients. The reverse maps commute with the projection, so they
preserve the kernel condition obtained by projecting cocycles. -/
theorem exists_changeLattice_inverse_up_to_pow [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace E] [ContinuousSMul E V] (h : S.lattice ≤ T.lattice)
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

section ValuativeTopology

open ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsValuativeTopology E]
  {V : Type*} [AddCommGroup V] [Module E V] [Module 𝒪[E] V] [IsScalarTower 𝒪[E] E V]
  [TopologicalSpace V] [IsModuleTopology E V] {ρ : ContinuousRep Γ E V}

/-- A full lattice over the valuation ring gives discrete coefficients. -/
instance discreteTopology_modLattice (T : IntegralModel 𝒪[E] ρ) :
    DiscreteTopology (V ⧸ T.lattice) :=
  have := IsModuleTopology.toContinuousAdd E V
  Submodule.Quotient.discreteTopology_of_isOpen _ (IsFullLattice.isOpen T.lattice)

end ValuativeTopology

end TauCeti.GaloisLattice.IntegralModel
