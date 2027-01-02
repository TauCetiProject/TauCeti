/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.TopCoinvariants.Functoriality
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.TopCoinvariants.MilnorK
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DimensionShift
public import TauCeti.RepresentationTheory.Homological.GroupHomology.HomologicalCommutator
public import TauCeti.RingTheory.Jacobson.Semilocal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.Semilocal
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Invariants

/-!
# The connecting homomorphism from the homology of `GL_n` to the top homology of frames

Let `R` be a semilocal ring. The augmented complex of unimodular frames of `Rⁿ` is exact in degrees
`< n` and its term in degree `0` is the trivial representation, so that the `n` successive
connecting homomorphisms (`TauCeti.groupHomology.iteratedδ`) map `Hₙ(GL_n(R), k)` to the
coinvariants `Sₙ(R)` of its homology in degree `n`. This file defines the resulting homomorphism
`TauCeti.topFrameδ k R n`, Suslin's `Hₙ(GL_n(R)) → Sₙ(R)`. It vanishes on the image of
`Hₙ(GL_m(R))` for `m < n`, because `GL_m(R)` fixes a vector of the standard basis, it is natural in
the ring, and its values for `n ≤ 2` are computed.

## The sign

Let `Dₙ` be the composite of the connecting homomorphisms, without any sign. Then `D₁` sends the
class of a unit `a` to `-⟨a⟩`: the chain `[a] ⊗ e₁` lifts the cycle `[a]`, and its boundary is
`a⁻¹ e₁ - e₁`, the negative of a translate of the cycle `a e₁ - e₁` defining `⟨a⟩`. We define
`δₙ = (-1) ^ (n (n + 1) / 2) Dₙ`, which amounts to multiplying the connecting homomorphism
`H_q → H_{q-1}` by `(-1) ^ q`. With this convention `δ₁` sends the class of `a` to `⟨a⟩`, and `δ₂`
sends the product of the classes of `a` and `b` to
`⟨a, b⟩ - ⟨1, b⟩ - ⟨a, 1⟩ + ⟨1, 1⟩`, whose image in Milnor K-theory is the symbol `{a, b}`, without
a sign.

## Main definitions

* `TauCeti.topFrameδ k R n`: the homomorphism `δₙ : Hₙ(GL_n(R), k) → Sₙ(R)`.

## Main results

* `TauCeti.topFrameδ_map_eq_zero`: `δₙ` vanishes on the image of the homology of every group which
  acts on `Rⁿ` with a fixed unimodular vector.
* `TauCeti.topFrameδ_map_stabilizeGL_eq_zero`: `δₙ` vanishes on the image of `Hₙ(GL_m(R), k)` for
  `m < n`.
* `TauCeti.topFrameCoinvariantsMap_topFrameδ`: `δₙ` is natural in the ring.
* `TauCeti.topFrameδ_zero_H0π`, `TauCeti.topFrameδ_one_H1π`: `δ₀` and `δ₁` send the classes of
  `r ∈ k` and of `r [g]` to `r ⟨⟩` and to `r ⟨det g⟩`.
* `TauCeti.topFrameδ_two_homologicalCommutator`: the value of `δ₂` on the class of
  `[diag(a, 1) | diag(1, b)] - [diag(1, b) | diag(a, 1)]`.
* `TauCeti.topFrameCoinvariantsOneEquiv_topFrameδ`,
  `TauCeti.coe_topFrameCoinvariantsToMilnorK_topFrameδ_homologicalCommutator`: for `k = ℤ` these
  values correspond to the determinant in `Rˣ` and to the Milnor symbol `{a, b}`.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
-/

public section

noncomputable section

open CategoryTheory Limits Matrix groupHomology

namespace TauCeti

open Finsupp TauCeti.groupHomology

universe u

section Chains

variable (k : Type u) {R : Type u} [Ring k] [Ring R]

/-- The chain in degree `0` of the frame complex attached to a scalar, as a boundary. -/
private theorem d_hom_single_eq_chainComplexXZeroIso_inv {n : ℕ}
    (e : (frameSystem R (Fin n)).carrier 1) (r : k) :
    (((frameSystem R (Fin n)).chainComplex k).d 1 0).hom
      (((frameSystem R (Fin n)).chainComplexXIso k 1).inv.hom (MonoidAlgebra.single e r)) =
        ((frameSystem R (Fin n)).chainComplexXZeroIso k
          (zero_mem_frameSystem_carrier_zero R (Fin n))).inv.hom r := by
  rw [ColumnSystem.chainComplex_d_hom_apply, ColumnSystem.chainComplexXZeroIso_inv_hom_apply,
    ColumnSystem.d_hom_single]
  simp [Subsingleton.elim (ColumnSystem.face _ 0 e)
    ⟨0, zero_mem_frameSystem_carrier_zero R (Fin n)⟩]

/-- A chain with values in the multiples of one frame with one column lifts the corresponding chain
with values in the scalars. -/
private theorem mapRange_d_single {α : Type*} {n : ℕ} (x : α)
    (e : (frameSystem R (Fin n)).carrier 1) (r : k) :
    mapRange.linearMap (((frameSystem R (Fin n)).chainComplex k).d 1 0).hom.toLinearMap
      (single x (((frameSystem R (Fin n)).chainComplexXIso k 1).inv.hom
        (MonoidAlgebra.single e r))) =
      single x (((frameSystem R (Fin n)).chainComplexXZeroIso k
        (zero_mem_frameSystem_carrier_zero R (Fin n))).inv.hom r) := by
  rw [mapRange.linearMap_apply, mapRange_single]
  exact congrArg _ (d_hom_single_eq_chainComplexXZeroIso_inv k e r)

/-- The action of `GL_n(R)` on the frames, as chains of the complex of frames. -/
private theorem ρ_chainComplexXIso_inv_hom_single {n p : ℕ} (g : GL (Fin n) R)
    (A : (frameSystem R (Fin n)).carrier p) (r : k) :
    (((frameSystem R (Fin n)).chainComplex k).X p).ρ g
      (((frameSystem R (Fin n)).chainComplexXIso k p).inv.hom (MonoidAlgebra.single A r)) =
        ((frameSystem R (Fin n)).chainComplexXIso k p).inv.hom
          (MonoidAlgebra.single (g • A) r) := by
  rw [← Rep.hom_comm_apply, Representation.ofMulAction_single]

/-- A class `t` in the top homology whose cycle is the chain `y` is the class of a cycle of the
complex of frames equal to `y`. -/
private theorem exists_homologyπ_eq [RankCondition R] {n : ℕ} (t : topFrameHomology k R n)
    (y : Rep.ofMulAction k (GL (Fin n) R) ((frameSystem R (Fin n)).carrier n))
    (h : (ColumnSystem.inclusionHom k
      (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin n)) n).hom y =
        (topFrameHomologyι k R n).hom t) :
    ∃ x : ((frameSystem R (Fin n)).chainComplex k).cycles n,
      (((frameSystem R (Fin n)).chainComplex k).iCycles n).hom x =
        ((frameSystem R (Fin n)).chainComplexXIso k n).inv.hom y ∧
      (((frameSystem R (Fin n)).chainComplex k).homologyπ n).hom x = t := by
  let F := frameSystem R (Fin n)
  let ι := ColumnSystem.inclusionHom k
    (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin n)) n
  obtain ⟨x, rfl⟩ := (Rep.epi_iff_surjective ((F.chainComplex k).homologyπ n)).1 inferInstance t
  have h1 := congr(($(homologyπ_comp_topFrameHomologyι k R n)).hom x)
  have h2 : Mono ((F.chainComplexXIso k n).hom ≫ ι) := by
    have := ColumnSystem.mono_chainComplexInclusion_f k
      (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin n)) n
    rw [ColumnSystem.chainComplexInclusion_f, ← Category.assoc] at this
    exact mono_of_mono _ ((generalPositionSystem R (Fin n)).chainComplexXIso k n).inv
  refine ⟨x, (Rep.mono_iff_injective _).1 h2 ?_, rfl⟩
  have h3 : (F.chainComplexXIso k n).inv ≫ (F.chainComplexXIso k n).hom ≫ ι = ι := by simp
  exact (h1.symm.trans h.symm).trans congr(($h3).hom y).symm

end Chains

section Definition

variable (k R : Type u) [CommRing k] [Ring R] [IsSemilocalRing R] (n : ℕ)

/-- The complex of frames of `Rⁿ` is exact in degrees `< n`. -/
private theorem exactAt_of_lt : ∀ q < n, ((frameSystem R (Fin n)).chainComplex k).ExactAt q :=
  fun _ hq ↦ frameSystem_chainComplex_exactAt_of_lt k (by simpa using hq)

/-- **The connecting homomorphism** `δₙ : Hₙ(GL_n(R), k) → Sₙ(R)` of a semilocal ring `R` (Suslin):
the composite of the `n` successive connecting homomorphisms of the augmented complex of unimodular
frames of `Rⁿ`, multiplied by `(-1) ^ (n (n + 1) / 2)`. The sign is chosen so that `δ₁` sends the
class of a unit `a` to `⟨a⟩`. -/
def topFrameδ : groupHomology (Rep.trivial k (GL (Fin n) R) k) n →ₗ[k] topFrameCoinvariants k R n :=
  (-1 : ℤ) ^ (n * (n + 1) / 2) • ((functor k _ n).map
    ((frameSystem R (Fin n)).chainComplexXZeroIso k
      (zero_mem_frameSystem_carrier_zero R (Fin n))).inv ≫
      groupHomology.iteratedδ _ n (Nat.zero_add n) (exactAt_of_lt k R n) ≫ (H0Iso _).hom).hom

variable {R n} in
/-- The definition of `δₙ`, applied to a homology class. -/
theorem topFrameδ_apply (h0 : 0 ∈ (frameSystem R (Fin n)).carrier 0)
    (hC : ∀ q < n, ((frameSystem R (Fin n)).chainComplex k).ExactAt q)
    (x : groupHomology (Rep.trivial k (GL (Fin n) R) k) n) :
    topFrameδ k R n x = (-1 : ℤ) ^ (n * (n + 1) / 2) •
      (H0Iso (topFrameHomology k R n)).hom (groupHomology.iteratedδ _ n (Nat.zero_add n) hC
        ((functor k _ n).map ((frameSystem R (Fin n)).chainComplexXZeroIso k h0).inv x)) :=
  (rfl)

end Definition

section Vanishing

variable (k : Type u) {R : Type u} [CommRing k] [Ring R] [IsSemilocalRing R] {n : ℕ}

/-- If a group `H` acts on `Rⁿ` through `f : H →* GL_n(R)` with a fixed unimodular vector, then `δₙ`
vanishes on the image of `Hₙ(H, k)`. -/
theorem topFrameδ_map_eq_zero {H : Type u} [Group H] (f : H →* GL (Fin n) R)
    (A : (frameSystem R (Fin n)).carrier 1) (hA : ∀ h, f h • A = A)
    (φ : Rep.trivial k H k ⟶ Rep.res f (Rep.trivial k (GL (Fin n) R) k))
    (x : groupHomology (Rep.trivial k H k) n) :
    topFrameδ k R n (map f φ n x) = 0 := by
  obtain _ | p := n
  · -- a unimodular vector of `R⁰` exists only over the zero ring
    obtain ⟨B, hB⟩ : (A : Matrix (Fin 0) (Fin 1) R) ∈ unimodularFrames R (Fin 0) (Fin 1) := by
      simpa using A.property
    have : Subsingleton R := subsingleton_of_zero_eq_one <| by
      simpa [Matrix.mul_apply] using congrFun₂ hB 0 0
    exact Subsingleton.elim _ _
  -- the map `φ` of coefficients lifts along the augmentation `C₁ → C₀ = k` to an equivariant map
  -- `ε`, which sends `1` to a multiple of the fixed vector
  let F := frameSystem R (Fin (p + 1))
  let h0 := zero_mem_frameSystem_carrier_zero R (Fin (p + 1))
  let a : (F.chainComplex k).X 1 := (F.chainComplexXIso k 1).inv.hom (MonoidAlgebra.single A 1)
  have ha : a ∈ (Rep.res f ((F.chainComplex k).X 1)).ρ.invariants := fun h ↦ by
    refine (Rep.hom_comm_apply (F.chainComplexXIso k 1).inv (f h) _).symm.trans (congrArg _ ?_)
    rw [Representation.ofMulAction_single, hA]
  let ε := (Rep.trivialHomEquivInvariants (Rep.res f ((F.chainComplex k).X 1))).symm
    ⟨φ.hom 1 • a, Submodule.smul_mem _ _ ha⟩
  have hε : ε ≫ (Rep.resFunctor f).map ((F.chainComplex k).d 1 0) =
      φ ≫ (Rep.resFunctor f).map (F.chainComplexXZeroIso k h0).inv := by
    refine (Rep.trivialHomEquivInvariants _).injective (Subtype.ext ?_)
    rw [Rep.coe_trivialHomEquivInvariants_apply, Rep.coe_trivialHomEquivInvariants_apply]
    -- evaluate the two composites at `1`; restriction to `H` does not change the underlying maps
    change ((F.chainComplex k).d 1 0).hom (ε.hom 1) =
      (F.chainComplexXZeroIso k h0).inv.hom (φ.hom 1)
    rw [Rep.trivialHomEquivInvariants_symm_apply_hom, one_smul, map_smul,
      d_hom_single_eq_chainComplexXZeroIso_inv, ← map_smul, smul_eq_mul, mul_one]
  have h1 := (map_comp_functor_map f φ (F.chainComplexXZeroIso k h0).inv (p + 1)).trans
    ((congrArg (groupHomology.map f · (p + 1)) hε.symm).trans
      (map_comp_functor_map f ε ((F.chainComplex k).d 1 0) (p + 1)).symm)
  have h2 := congr($h1 x)
  have h3 := congr($(map_d_comp_iteratedδ (Nat.zero_add (p + 1)) (exactAt_of_lt k R (p + 1)))
    (map f ε (p + 1) x))
  rw [ModuleCat.comp_apply] at h3
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h2
  rw [topFrameδ_apply k h0 (exactAt_of_lt k R (p + 1)), h2, h3]
  simp

/-- **The connecting homomorphism `δₙ` vanishes on the image of `Hₙ(GL_m(R), k)`** for `m < n`,
under the stabilization `g ↦ diag(g, 1)`. -/
theorem topFrameδ_map_stabilizeGL_eq_zero {m : ℕ} (h : m < n)
    (φ : Rep.trivial k (GL (Fin m) R) k ⟶
      Rep.res (stabilizeGL R h.le) (Rep.trivial k (GL (Fin n) R) k))
    (x : groupHomology (Rep.trivial k (GL (Fin m) R) k) n) :
    topFrameδ k R n (map (stabilizeGL R h.le) φ n x) = 0 := by
  refine topFrameδ_map_eq_zero k _ ⟨(1 : Matrix (Fin n) (Fin n) R).submatrix id fun _ ↦ ⟨m, h⟩, ?_⟩
    (fun g ↦ Subtype.ext ?_) φ x
  · rw [frameSystem_carrier]
    exact submatrix_one_mem_unimodularFrames (Function.injective_of_subsingleton _)
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, coe_stabilizeGL_apply]

end Vanishing

section Naturality

variable (k : Type u) {R S : Type u} [CommRing k] [CommRing R] [CommRing S] [IsSemilocalRing R]
  [IsSemilocalRing S] (f : R →+* S) (n : ℕ)

omit [IsSemilocalRing R] [IsSemilocalRing S] in
/-- The maps on `Sₙ` and on `H₀(GL_n, -)` induced by `f` correspond to each other. -/
private theorem topFrameCoinvariantsMap_H0Iso_hom (x : H0 (topFrameHomology k R n)) :
    topFrameCoinvariantsMap k f n ((H0Iso (topFrameHomology k R n)).hom x) =
      (H0Iso (topFrameHomology k S n)).hom
        (map (GeneralLinearGroup.map f) (topFrameHomologyMap k f n) 0 x) := by
  induction x using H0_induction_on with | h x => ?_
  rw [H0π_comp_map_apply, H0π_comp_H0Iso_hom_apply, H0π_comp_H0Iso_hom_apply]
  exact topFrameCoinvariantsMap_mk k f n x

/-- **The connecting homomorphism `δₙ` is natural** in the semilocal ring `R`. -/
theorem topFrameCoinvariantsMap_topFrameδ
    (x : groupHomology (Rep.trivial k (GL (Fin n) R) k) n) :
    topFrameCoinvariantsMap k f n (topFrameδ k R n x) =
      topFrameδ k S n
        (map (GeneralLinearGroup.map f) (𝟙 (Rep.trivial k (GL (Fin n) R) k)) n x) := by
  let Φ := (frameSystem_mapsTo (m := Fin n) f).chainComplexMap k
  have h0 : ((frameSystem R (Fin n)).chainComplexXZeroIso k
      (zero_mem_frameSystem_carrier_zero R (Fin n))).inv ≫ Φ.f 0 =
        𝟙 (Rep.trivial k (GL (Fin n) R) k) ≫ (Rep.resFunctor (GeneralLinearGroup.map f)).map
          ((frameSystem S (Fin n)).chainComplexXZeroIso k
            (zero_mem_frameSystem_carrier_zero S (Fin n))).inv := by
    refine (Rep.trivialHomEquivInvariants _).injective (Subtype.ext ?_)
    rw [Rep.coe_trivialHomEquivInvariants_apply, Rep.coe_trivialHomEquivInvariants_apply]
    -- evaluate the two composites at `1`; restriction to `GL_n(R)` does not change the
    -- underlying maps
    change (Φ.f 0).hom (((frameSystem R (Fin n)).chainComplexXZeroIso k _).inv.hom 1) =
      ((frameSystem S (Fin n)).chainComplexXZeroIso k _).inv.hom 1
    rw [ColumnSystem.chainComplexXZeroIso_inv_hom_apply,
      ColumnSystem.chainComplexXZeroIso_inv_hom_apply,
      ColumnSystem.MapsTo.chainComplexMap_f_hom_single]
    exact congrArg (fun A ↦ ((frameSystem S (Fin n)).chainComplexXIso k 0).inv.hom
      (MonoidAlgebra.single A 1)) (Subtype.ext (Subsingleton.elim _ _))
  have h1 := iteratedδ_naturality (GeneralLinearGroup.map f) Φ (Nat.zero_add n)
    (exactAt_of_lt k R n) (exactAt_of_lt k S n)
  rw [← topFrameHomologyMap_eq] at h1
  have h2 := (functor_map_comp_map (GeneralLinearGroup.map f) _ (Φ.f 0) n).trans
    ((congrArg (groupHomology.map (GeneralLinearGroup.map f) · n) h0).trans
      (map_comp_functor_map (GeneralLinearGroup.map f) _ _ n).symm)
  rw [topFrameδ_apply k (zero_mem_frameSystem_carrier_zero R (Fin n)) (exactAt_of_lt k R n),
    topFrameδ_apply k (zero_mem_frameSystem_carrier_zero S (Fin n)) (exactAt_of_lt k S n),
    map_zsmul, topFrameCoinvariantsMap_H0Iso_hom]
  refine congrArg (_ • (H0Iso _).hom ·) ?_
  have h3 := congr($h1 ((functor k _ n).map ((frameSystem R (Fin n)).chainComplexXZeroIso k
    (zero_mem_frameSystem_carrier_zero R (Fin n))).inv x))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h3
  refine h3.trans (congrArg _ ?_)
  exact congr($h2 x)

end Naturality

section Values

variable (k : Type u) {R : Type u} [CommRing k] [CommRing R]

/-- `δ₀ : H₀(GL₀(R), k) → S₀(R)` sends the class of `r` to `r ⟨⟩`. -/
theorem topFrameδ_zero_H0π [IsSemilocalRing R] (r : k) :
    topFrameδ k R 0 (H0π (Rep.trivial k (GL (Fin 0) R) k) r) = r • topFrameClass k ![] := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  obtain ⟨x, hx, hxt⟩ := exists_homologyπ_eq k
    ((topFrameBoundary k R 0).hom (MonoidAlgebra.single (standardGeneralPosition ![]) r))
    (MonoidAlgebra.single ⟨0, zero_mem_frameSystem_carrier_zero R (Fin 0)⟩ r) (by
      rw [topFrameHomologyι_topFrameBoundary_single]
      simp [Subsingleton.elim (ColumnSystem.face _ 0 _) (Set.inclusion
        (frameSystem_carrier_subset_generalPositionSystem_carrier 0)
          ⟨0, zero_mem_frameSystem_carrier_zero R (Fin 0)⟩)])
  rw [topFrameδ_apply k (zero_mem_frameSystem_carrier_zero R (Fin 0)) (exactAt_of_lt k R 0),
    functor_map, H0π_comp_map_apply, iteratedδ_H0π (exactAt_of_lt k R 0) _ x
    (hx.trans (ColumnSystem.chainComplexXZeroIso_inv_hom_apply ..).symm), H0π_comp_H0Iso_hom_apply,
    hxt]
  simp

/-- The last face of a translate of `(e₁, …, eₙ, ∑ aᵢ eᵢ)` is that of the standard frame. -/
private theorem face_last_smul_standardGeneralPosition {n : ℕ} (g : GL (Fin n) R) (a : Fin n → Rˣ) :
    ColumnSystem.face _ (Fin.last n) (g • standardGeneralPosition a) =
      Set.inclusion (frameSystem_carrier_subset_generalPositionSystem_carrier n)
        (g • standardUnimodularFrame R le_rfl) := by
  refine (ColumnSystem.face_smul _ _ _ _).trans (Subtype.ext ?_)
  ext i j
  simp [Matrix.mul_apply]

/-- The map of `1`-chains induced by a map of coefficients. -/
private theorem chainsMap₁_single {G : Type u} [Group G] {A B : Rep.{u} k G} (φ : A ⟶ B) (g : G)
    (a : A) : chainsMap₁ (MonoidHom.id G) φ (single g a) = single g (φ.hom a) := by
  simp [chainsMap₁]

/-- The map of `2`-chains induced by a map of coefficients. -/
private theorem chainsMap₂_single {G : Type u} [Group G] {A B : Rep.{u} k G} (φ : A ⟶ B) (g : G × G)
    (a : A) : chainsMap₂ (MonoidHom.id G) φ (single g a) = single g (φ.hom a) := by
  simp [chainsMap₂]

/-- **The normalization of the connecting homomorphism**: `δ₁ : H₁(GL₁(R), k) → S₁(R)` sends the
class of the cycle `r [g]` to `r ⟨det g⟩`. -/
theorem topFrameδ_one_H1π [IsSemilocalRing R] (g : GL (Fin 1) R) (r : k) :
    topFrameδ k R 1 (H1π _ ((cycles₁IsoOfIsTrivial _).inv (single g r))) =
      r • topFrameClass k ![GeneralLinearGroup.det g] := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  let e : (frameSystem R (Fin 1)).carrier 1 := standardUnimodularFrame R le_rfl
  let P := g⁻¹ • standardGeneralPosition ![GeneralLinearGroup.det g]
  have hP0 : ColumnSystem.face _ 0 P = Set.inclusion
      (frameSystem_carrier_subset_generalPositionSystem_carrier 1) e := by
    refine (ColumnSystem.face_smul _ _ _ _).trans (inv_smul_eq_iff.2 (Subtype.ext ?_))
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [e] using snocCol_apply_last (1 : Matrix (Fin 1) (Fin 1) R) _ 0
  have hP1 : ColumnSystem.face _ 1 P = Set.inclusion
      (frameSystem_carrier_subset_generalPositionSystem_carrier 1) (g⁻¹ • e) :=
    face_last_smul_standardGeneralPosition _ _
  obtain ⟨x, hx, hxt⟩ := exists_homologyπ_eq k
    (-(topFrameBoundary k R 1).hom (MonoidAlgebra.single P r))
    (MonoidAlgebra.single (g⁻¹ • e) r - MonoidAlgebra.single e r) (by
      rw [map_neg, topFrameHomologyι_topFrameBoundary_single, map_sub]
      simp [Fin.sum_univ_two, hP0, hP1, sub_eq_add_neg, add_comm])
  rw [topFrameδ_apply k (zero_mem_frameSystem_carrier_zero R (Fin 1)) (exactAt_of_lt k R 1),
    functor_map, H1π_comp_map_apply, iteratedδ_H1π (exactAt_of_lt k R 1) _
    (single g (((frameSystem R (Fin 1)).chainComplexXIso k 1).inv.hom (MonoidAlgebra.single e r)))
      ?_ x ?_, H0π_comp_H0Iso_hom_apply, hxt]
  · simp [P]
  · rw [coe_mapCycles₁, cycles₁IsoOfIsTrivial_inv_apply, mapRange_d_single]
    exact (chainsMap₁_single k (A := Rep.trivial k _ k) _ g r).symm
  · rw [hx, d₁₀_single, map_sub, ρ_chainComplexXIso_inv_hom_single]

/-- The translate `(a⁻¹ e₁, b⁻¹ e₂, e₁ + e₂)` of `(e₁, e₂, a e₁ + b e₂)`. -/
private def conePosition (a b : Rˣ) : (generalPositionSystem R (Fin 2)).carrier 3 :=
  (GeneralLinearGroup.diagonal ![a, b])⁻¹ • standardGeneralPosition ![a, b]

/-- The matrix of `(a⁻¹ e₁, b⁻¹ e₂, e₁ + e₂)`. -/
private theorem coe_conePosition (a b : Rˣ) :
    (conePosition a b : Matrix (Fin 2) (Fin 3) R) = !![(↑a⁻¹ : R), 0, 1; 0, (↑b⁻¹ : R), 1] := by
  rw [conePosition, ← map_inv, ColumnSystem.coe_smul, coe_standardGeneralPosition,
    MonoidHom.id_apply, GeneralLinearGroup.coe_diagonal_apply, mul_snocCol, Matrix.mul_one]
  ext i j
  induction j using Fin.lastCases with
  | last =>
    rw [snocCol_apply_last, mulVec_diagonal]
    fin_cases i <;> simp
  | cast j =>
    rw [snocCol_apply_castSucc]
    fin_cases i <;> fin_cases j <;> simp

/-- The boundary of `(a⁻¹ e₁, b⁻¹ e₂, e₁ + e₂)` is the sum of a term which does not depend on `a`, a
term which does not depend on `b`, and the frame `(a⁻¹ e₁, b⁻¹ e₂)`. -/
private theorem topFrameHomologyι_topFrameBoundary_conePosition [Nontrivial R] (a b : Rˣ) :
    (topFrameHomologyι k R 2).hom
        ((topFrameBoundary k R 2).hom (MonoidAlgebra.single (conePosition a b) 1)) =
      MonoidAlgebra.single (ColumnSystem.face _ 0 (conePosition 1 b)) 1 -
        MonoidAlgebra.single (ColumnSystem.face _ 1 (conePosition a 1)) 1 +
          MonoidAlgebra.single (Set.inclusion
            (frameSystem_carrier_subset_generalPositionSystem_carrier 2)
              ((GeneralLinearGroup.diagonal ![a, b])⁻¹ • standardUnimodularFrame R le_rfl)) 1 := by
  have h0 : ColumnSystem.face _ 0 (conePosition 1 b) =
      ColumnSystem.face _ 0 (conePosition a b) := Subtype.ext <| by
    rw [ColumnSystem.coe_face, ColumnSystem.coe_face, coe_conePosition, coe_conePosition]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : ColumnSystem.face _ 1 (conePosition a 1) =
      ColumnSystem.face _ 1 (conePosition a b) := Subtype.ext <| by
    rw [ColumnSystem.coe_face, ColumnSystem.coe_face, coe_conePosition, coe_conePosition]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.succAbove]
  have h2 : ColumnSystem.face _ 2 (conePosition a b) = Set.inclusion
      (frameSystem_carrier_subset_generalPositionSystem_carrier 2)
        ((GeneralLinearGroup.diagonal ![a, b])⁻¹ • standardUnimodularFrame R le_rfl) :=
    face_last_smul_standardGeneralPosition _ _
  rw [topFrameHomologyι_topFrameBoundary_single, ← h2, h0, h1]
  simp [Fin.sum_univ_three, sub_eq_add_neg]

/-- For `g = diag(a, 1)` and `g' = diag(1, b)`, the boundary of the chain
`[g | g'] e₂ - [g' | g] e₁` lifts to the chain `([g'] - [g g'] + [g]) (e₁, e₂)`. -/
private theorem mapRange_d_standardUnimodularFrame (a b : Rˣ) {g g' : GL (Fin 2) R}
    (hg : g = GeneralLinearGroup.diagonal ![a, 1])
    (hg' : g' = GeneralLinearGroup.diagonal ![1, b]) :
    let F := frameSystem R (Fin 2)
    let E : F.carrier 2 := standardUnimodularFrame R le_rfl
    let E' := (F.chainComplexXIso k 2).inv.hom (MonoidAlgebra.single E 1)
    mapRange.linearMap ((F.chainComplex k).d 2 1).hom.toLinearMap
      (single g' E' - single (g * g') E' + single g E') =
        d₂₁ ((F.chainComplex k).X 1)
          (single (g, g') ((F.chainComplexXIso k 1).inv.hom (MonoidAlgebra.single (F.face 0 E) 1)) -
            single (g', g)
              ((F.chainComplexXIso k 1).inv.hom (MonoidAlgebra.single (F.face 1 E) 1))) := by
  intro F E E'
  have hE : ((F.chainComplex k).d 2 1).hom E' =
      (F.chainComplexXIso k 1).inv.hom (MonoidAlgebra.single (F.face 0 E) 1) -
        (F.chainComplexXIso k 1).inv.hom (MonoidAlgebra.single (F.face 1 E) 1) := by
    rw [ColumnSystem.chainComplex_d_hom_apply, ColumnSystem.d_hom_single, ← map_sub]
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  have h0 : g⁻¹ • F.face 0 E = F.face 0 E := inv_smul_eq_iff.2 <| Subtype.ext <| by
    subst hg
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, E]
  have h1 : g'⁻¹ • F.face 1 E = F.face 1 E := inv_smul_eq_iff.2 <| Subtype.ext <| by
    subst hg'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, E]
  have hgg' : g' * g = g * g' := by
    rw [hg, hg', ← map_mul, ← map_mul, mul_comm]
  have hs (x : GL (Fin 2) R) : mapRange.linearMap ((F.chainComplex k).d 2 1).hom.toLinearMap
      (single x E') =
        single x ((F.chainComplexXIso k 1).inv.hom (MonoidAlgebra.single (F.face 0 E) 1)) -
        single x ((F.chainComplexXIso k 1).inv.hom (MonoidAlgebra.single (F.face 1 E) 1)) := by
    rw [mapRange.linearMap_apply, mapRange_single, ← single_sub]
    exact congrArg _ hE
  rw [map_add, map_sub, hs, hs, hs, map_sub (d₂₁ _).hom, d₂₁_single, d₂₁_single,
    ρ_chainComplexXIso_inv_hom_single, ρ_chainComplexXIso_inv_hom_single, h0, h1, hgg']
  abel

/-- **The connecting homomorphism `δ₂` on the torus.** For units `a`, `b` the class in
`H₂(GL₂(R), k)` of `[diag(a, 1) | diag(1, b)] - [diag(1, b) | diag(a, 1)]`, the product of the
classes of `a` and `b`, is sent to `⟨a, b⟩ - ⟨1, b⟩ - ⟨a, 1⟩ + ⟨1, 1⟩`. -/
theorem topFrameδ_two_homologicalCommutator [IsSemilocalRing R] (a b : Rˣ)
    (h : Commute (GeneralLinearGroup.diagonal ![a, 1]) (GeneralLinearGroup.diagonal ![1, b])) :
    topFrameδ k R 2 (homologicalCommutator k h) =
      topFrameClass k ![a, b] - topFrameClass k ![1, b] - topFrameClass k ![a, 1] +
        topFrameClass k ![1, 1] := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  let F := frameSystem R (Fin 2)
  let E : F.carrier 2 := standardUnimodularFrame R le_rfl
  obtain ⟨g, hg⟩ : ∃ g, g = GeneralLinearGroup.diagonal ![a, 1] := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = GeneralLinearGroup.diagonal ![1, b] := ⟨_, rfl⟩
  let B (a b : Rˣ) := (topFrameBoundary k R 2).hom (MonoidAlgebra.single (conePosition a b) 1)
  have hgg' : (g * g')⁻¹ = (GeneralLinearGroup.diagonal ![a, b])⁻¹ := by
    rw [hg, hg', ← map_mul]
    congr 2
    ext i
    fin_cases i <;> simp
  have h11 : (GeneralLinearGroup.diagonal ![(1 : Rˣ), 1])⁻¹ • E = E := by
    rw [show ![(1 : Rˣ), 1] = 1 by ext i; fin_cases i <;> simp, map_one, inv_one, one_smul]
  obtain ⟨x, hx, hxt⟩ := exists_homologyπ_eq k (B 1 b + B a 1 - B a b - B 1 1)
    (MonoidAlgebra.single (g'⁻¹ • E) 1 - MonoidAlgebra.single E 1 -
      (MonoidAlgebra.single ((g * g')⁻¹ • E) 1 - MonoidAlgebra.single E 1) +
        (MonoidAlgebra.single (g⁻¹ • E) 1 - MonoidAlgebra.single E 1)) (by
      have hB (a b : Rˣ) := topFrameHomologyι_topFrameBoundary_conePosition k a b
      rw [map_sub (topFrameHomologyι k R 2).hom, map_sub (topFrameHomologyι k R 2).hom,
        map_add (topFrameHomologyι k R 2).hom, hB, hB, hB, hB, h11, ← hgg', ← hg, ← hg']
      simp only [map_add, map_sub, ColumnSystem.inclusionHom_hom_single, E]
      abel)
  simp only [← hg, ← hg'] at h
  rw [← homologicalCommutator_congr h _ hg hg',
    ← H2π_eq_homologicalCommutator h ⟨_, single_sub_single_mem_cycles₂ h 1⟩ rfl,
    topFrameδ_apply k (zero_mem_frameSystem_carrier_zero R (Fin 2)) (exactAt_of_lt k R 2),
    functor_map, H2π_comp_map_apply, iteratedδ_H2π (exactAt_of_lt k R 2) _ _ ?_ _
      (mapRange_d_standardUnimodularFrame k a b hg hg') x ?_, H0π_comp_H0Iso_hom_apply, hxt]
  · simp only [B, conePosition, map_add, map_sub, mk_topFrameBoundary_hom_single, one_smul,
      generalPositionCoord_smul, generalPositionCoord_standardGeneralPosition]
    simp
    abel
  · rw [coe_mapCycles₂, map_sub, map_sub, mapRange_d_single, mapRange_d_single]
    exact (congrArg₂ (· - ·) (chainsMap₂_single k (A := Rep.trivial k _ k) _ _ _)
      (chainsMap₂_single k (A := Rep.trivial k _ k) _ _ _)).symm
  · rw [hx, map_add, map_sub, map_sub, map_sub, map_sub, map_add (d₁₀ _).hom, map_sub (d₁₀ _).hom,
      d₁₀_single, d₁₀_single, d₁₀_single, ρ_chainComplexXIso_inv_hom_single,
      ρ_chainComplexXIso_inv_hom_single, ρ_chainComplexXIso_inv_hom_single]

end Values

section MilnorK

/-- Under the identification of `S₁(R)` with the units of `R`, the homomorphism
`δ₁ : H₁(GL₁(R), ℤ) → S₁(R)` sends the class of `r [g]` to `det g ^ r`, written additively. -/
theorem topFrameCoinvariantsOneEquiv_topFrameδ {R : Type} [CommRing R] [IsSemilocalRing R]
    (g : GL (Fin 1) R) (r : ℤ) :
    topFrameCoinvariantsOneEquiv R
        (topFrameδ ℤ R 1 (H1π _ ((cycles₁IsoOfIsTrivial _).inv (Finsupp.single g r)))) =
      r • Additive.ofMul (GeneralLinearGroup.det g) := by
  rw [topFrameδ_one_H1π]
  -- the `ℤ`-module structure of the coinvariants is that of the underlying additive group
  let inst : Module ℤ (topFrameCoinvariants ℤ R 1) := Representation.Coinvariants.instModule _
  refine (congrArg (topFrameCoinvariantsOneEquiv R) (int_smul_eq_zsmul inst r _)).trans
    ((map_zsmul (topFrameCoinvariantsOneEquiv R) r _).trans ?_)
  rw [topFrameCoinvariantsOneEquiv_topFrameClass, cons_val_zero]

/-- Let `F` be a field for which tuples in general position have common extensions, for instance an
infinite field. Under the homomorphism `S₂(F) → K₂ᴹ(F)`, the value of `δ₂` on the class of
`[diag(a, 1) | diag(1, b)] - [diag(1, b) | diag(a, 1)]` becomes the Milnor symbol `{a, b}`. -/
theorem coe_topFrameCoinvariantsToMilnorK_topFrameδ_homologicalCommutator {F : Type} [Field F]
    [HasGeneralPositionVector F (Fin 2)] (a b : Fˣ)
    (h : Commute (GeneralLinearGroup.diagonal ![a, 1]) (GeneralLinearGroup.diagonal ![1, b])) :
    (topFrameCoinvariantsToMilnorK F 2 (topFrameδ ℤ F 2 (homologicalCommutator ℤ h)) : MilnorK F) =
      MilnorK.symbol [a, b] := by
  rw [topFrameδ_two_homologicalCommutator]
  simp

end MilnorK

end TauCeti
