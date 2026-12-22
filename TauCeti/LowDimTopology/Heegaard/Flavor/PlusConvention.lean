/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Summand
public import TauCeti.Algebra.Polynomial.Laurent.Tower
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# `HF⁺` in the convention of Ozsváth and Szabó

Let `H` be a Heegaard diagram, given by its region incidence data `TauCeti.HeegaardRegionSystem`.
Our `CF⁻` is the copy of the free module on the generators over `(ZMod 2)[U]` inside `CF^∞`
spanned by the chains `U ^ k x` with `k ≥ 0` (`TauCeti.HeegaardRegionSystem.minusLattice`), and
our `CF⁺` is `CF^∞ ⧸ CF⁻`, in which the lowest class over a generator `x` is that of `U⁻¹ x`, of
degree `gr(x) + 2` (`TauCeti.LowDimTopology.Heegaard.Flavor.Tower`). Ozsváth and Szabó write
`[x, i]` for `U ^ (-i) x` and take for `CF⁻` the span of the `[x, i]` with `i < 0`, that is
`U • CF⁻` (`TauCeti.HeegaardRegionSystem.shiftedMinusLattice`, spanned by the `U ^ k x` with
`k ≥ 1`, `TauCeti.HeegaardRegionSystem.mem_shiftedMinusLattice_iff`). Their `CF⁺` is
`CF^∞ ⧸ U • CF⁻`, spanned by the classes of the `[x, i]` with `i ≥ 0`, in which `x = [x, 0]`
itself is nonzero (`TauCeti.HeegaardRegionSystem.single_T_mem_shiftedMinusLattice_iff`) of
degree `gr(x)` (`TauCeti.HeegaardRegionSystem.mk_single_one_mem_shiftedPlusGrading_piece`). The
correction term `d(Y, s)` is defined in their convention, so this file identifies the two.

* **The chain isomorphism.** Multiplication by the unit `U` of `(ZMod 2)[U, U⁻¹]` is an
  automorphism of `CF^∞` (`TauCeti.HeegaardRegionSystem.infinityXSMulEquiv`) carrying `CF⁻` onto
  `U • CF⁻`. It therefore induces an isomorphism of the quotients
  (`TauCeti.HeegaardRegionSystem.plusEquivShiftedPlus`), which commutes with the differentials
  induced by the infinity differential, since that differential is linear over the Laurent
  polynomials (`TauCeti.HeegaardRegionSystem.plusEquivShiftedPlus_comp_plusDifferential`). It
  lowers degrees by two (`TauCeti.HeegaardRegionSystem.isHomogeneous_plusEquivShiftedPlus`): the
  class of `U⁻¹ x` goes to the class of `x`.
* **The homologies.** So our `HF⁺` and theirs, `H.shiftedPlusHomology χ h`, are isomorphic
  (`TauCeti.HeegaardRegionSystem.plusHomologyEquivShiftedPlusHomology`), by an isomorphism lowering
  degrees by two (`IsMaslovGrading.isHomogeneous_plusHomologyEquivShiftedPlusHomology`, in the
  namespace `TauCeti.HeegaardRegionSystem`).
  It carries `HF^∞ → HF⁺` to `U` followed by their `HF^∞ → HF⁺`
  (`TauCeti.HeegaardRegionSystem.plusHomologyEquivShiftedPlusHomology_infinityToPlus`). As `U` is
  bijective on `HF^∞`, the images of `HF^∞` in the two versions of `HF⁺` correspond
  (`TauCeti.HeegaardRegionSystem.range_infinityToShiftedPlus`).
* **The bottom of the tower.** Hence `q` is the degree of a nonzero class in the image of `HF^∞` in
  their `HF⁺` exactly when `q + 2` is one in ours
  (`IsMaslovGrading.mem_shiftedTowerDegrees_iff_add_two_mem_towerDegrees`, in the namespace
  `TauCeti.HeegaardRegionSystem`), and the least such degree in their convention is
  `towerBottom - 2`
  (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_shiftedTowerDegrees`). When the minus
  differential vanishes it is the least grading `gr(x₀)` of a generator
  (`IsMaslovGrading.isLeast_shiftedTowerDegrees_of_minusDifferential_eq_zero`); on the diagram of
  `S³` with its generator in degree `0` this is `d(S³) = 0`, in
  `TauCeti.LowDimTopology.Heegaard.LensSpace.Tower`.

As in `TauCeti.LowDimTopology.Heegaard.Flavor.Tower`, the complexes count domains, `∂⁻ ∘ ∂⁻ = 0` is
a hypothesis, and `gr` is an arbitrary Maslov grading: the absolute normalization of the grading,
which turns the least degree of the tower into the correction term, is not part of this file.

## Main definitions

* `TauCeti.HeegaardRegionSystem.infinityXSMulEquiv`: multiplication by `U` on `CF^∞`.
* `TauCeti.HeegaardRegionSystem.shiftedMinusLattice`: `U • CF⁻`, the `CF⁻` of Ozsváth and Szabó.
* `TauCeti.HeegaardRegionSystem.plusEquivShiftedPlus`: the isomorphism
  `CF^∞ ⧸ CF⁻ ≃ CF^∞ ⧸ U • CF⁻`.
* `TauCeti.HeegaardRegionSystem.shiftedPlusGrading`,
  `TauCeti.HeegaardRegionSystem.shiftedPlusDifferential`,
  `TauCeti.HeegaardRegionSystem.shiftedPlusHomology` and
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.shiftedPlusHomologyGrading`: the grading, the
  differential and the graded homology of `CF^∞ ⧸ U • CF⁻`.
* `TauCeti.HeegaardRegionSystem.infinityToShiftedPlus`: the map `HF^∞ → HF⁺` of Ozsváth and Szabó.
* `TauCeti.HeegaardRegionSystem.plusHomologyEquivShiftedPlusHomology`: the identification of the
  two versions of `HF⁺`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.shiftedTowerDegrees`: the degrees of the nonzero
  homogeneous classes in the image of `HF^∞` in the `HF⁺` of Ozsváth and Szabó.

## Main results

* `IsMaslovGrading.isHomogeneous_plusHomologyEquivShiftedPlusHomology`, in the namespace
  `TauCeti.HeegaardRegionSystem`: the identification of the two versions of `HF⁺` lowers degrees by
  two.
* `TauCeti.HeegaardRegionSystem.plusHomologyEquivShiftedPlusHomology_infinityToPlus` and
  `TauCeti.HeegaardRegionSystem.range_infinityToShiftedPlus`: it matches the images of `HF^∞`.
* `IsMaslovGrading.mem_shiftedTowerDegrees_iff_add_two_mem_towerDegrees`, in the namespace
  `TauCeti.HeegaardRegionSystem`: the tower degrees of the two conventions differ by two.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_shiftedTowerDegrees`: the bottom of the
  tower of Ozsváth and Szabó is `towerBottom - 2`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes `CF^∞`, `CF⁻`,
  `CF⁺` and the notation `[x, i]`).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 (the correction
  term as the least grading of the image of `HF^∞` in `HF⁺`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section Lattice

variable {R : Type*} [CommSemiring R]

variable (H R) in
/-- Multiplication by `U` on `CF^∞`, the free module on the generators over the Laurent polynomials
`R[T;T⁻¹]` in `U = T 1`. Since `U` is a unit of `R[T;T⁻¹]`, it is a linear automorphism. -/
noncomputable def infinityXSMulEquiv :
    (H.Generator →₀ R[T;T⁻¹]) ≃ₗ[R[X]] H.Generator →₀ R[T;T⁻¹] :=
  (LinearEquiv.smulOfUnit (isUnit_T (R := R) 1).unit).restrictScalars R[X]

/-- The automorphism `infinityXSMulEquiv` is multiplication by `U`. -/
@[simp]
theorem infinityXSMulEquiv_apply (c : H.Generator →₀ R[T;T⁻¹]) :
    H.infinityXSMulEquiv R c = (X : R[X]) • c := by
  -- By definition the automorphism is multiplication by the unit `T 1`.
  have h : H.infinityXSMulEquiv R c = (T 1 : R[T;T⁻¹]) • c := rfl
  ext x
  rw [h, smul_apply, smul_apply, X_smul_eq_T_one_mul, smul_eq_mul]

/-- The inverse of multiplication by `U` on `CF^∞` is multiplication by `U⁻¹ = T (-1)`. -/
@[simp]
theorem infinityXSMulEquiv_symm_apply (c : H.Generator →₀ R[T;T⁻¹]) :
    (H.infinityXSMulEquiv R).symm c = (T (-1) : R[T;T⁻¹]) • c := by
  rw [LinearEquiv.symm_apply_eq, infinityXSMulEquiv_apply]
  ext x
  simp [X_smul_eq_T_one_mul, ← mul_assoc]

variable (H R) in
/-- The copy of `CF⁻` in `CF^∞` in the convention of Ozsváth and Szabó: `U` times our `CF⁻`
(`TauCeti.HeegaardRegionSystem.minusLattice`), spanned by the chains `U ^ k x` with `k ≥ 1`, which
are their generators `[x, i]` with `i < 0`. -/
noncomputable def shiftedMinusLattice : Submodule R[X] (H.Generator →₀ R[T;T⁻¹]) :=
  (H.minusLattice R).map (H.infinityXSMulEquiv R).toLinearMap

/-- A chain of `CF^∞` lies in `U • CF⁻` exactly when `U⁻¹` times it lies in `CF⁻`. -/
theorem mem_shiftedMinusLattice_iff_T_smul_mem {c : H.Generator →₀ R[T;T⁻¹]} :
    c ∈ H.shiftedMinusLattice R ↔ (T (-1) : R[T;T⁻¹]) • c ∈ H.minusLattice R := by
  rw [shiftedMinusLattice, Submodule.mem_map_equiv, infinityXSMulEquiv_symm_apply]

/-- A chain of `CF^∞` lies in `U • CF⁻` exactly when each of its terms `U ^ k x` has `k ≥ 1`. -/
theorem mem_shiftedMinusLattice_iff {c : H.Generator →₀ R[T;T⁻¹]} :
    c ∈ H.shiftedMinusLattice R ↔ ∀ x (k : ℤ), (c x).coeff k ≠ 0 → 0 < k := by
  rw [mem_shiftedMinusLattice_iff_T_smul_mem, mem_minusLattice_iff]
  refine forall_congr' fun x => ?_
  simp only [Set.mem_range, exists_toLaurent_eq_iff, smul_apply, smul_eq_mul, T_mul, coeff_mul_T]
  refine ⟨fun h k hk => ?_, fun h j hj => ?_⟩
  · by_contra hk'
    exact hk (by simpa using h (k - 1) (by omega))
  · by_contra hj'
    have := h _ hj'
    omega

/-- The chain `U ^ k x` lies in `U • CF⁻` exactly when `k ≥ 1`. -/
@[simp]
theorem single_T_mem_shiftedMinusLattice_iff [Nontrivial R] (x : H.Generator) (k : ℤ) :
    Finsupp.single x (T k : R[T;T⁻¹]) ∈ H.shiftedMinusLattice R ↔ 0 < k := by
  rw [mem_shiftedMinusLattice_iff]
  refine ⟨fun h => h x k (by simp [T_apply]), fun hk y j hj => ?_⟩
  by_cases hy : y = x
  · subst hy
    simp only [Finsupp.single_eq_same, T_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
    rwa [hj.1]
  · simp [Finsupp.single_eq_of_ne hy] at hj

/-- `U • CF⁻` is the image of `CF⁻` under multiplication by `U`. -/
theorem map_infinityXSMulEquiv_minusLattice :
    (H.minusLattice R).map (H.infinityXSMulEquiv R).toLinearMap = H.shiftedMinusLattice R :=
  (rfl)

end Lattice

section Quotient

variable {R : Type*} [CommRing R]

/-- A chain of `CF^∞` lies in `U • CF⁻` exactly when each of its coefficients lies in `U · R[U]`
(`TauCeti.towerPlusSubmodule`), as a chain lies in `CF⁻` exactly when its coefficients lie in
`R[U]` (`TauCeti.HeegaardRegionSystem.mem_minusLattice_iff`). -/
theorem mem_shiftedMinusLattice_iff_forall_mem_towerPlusSubmodule
    {c : H.Generator →₀ R[T;T⁻¹]} :
    c ∈ H.shiftedMinusLattice R ↔ ∀ x, c x ∈ towerPlusSubmodule R := by
  simp only [mem_shiftedMinusLattice_iff, mem_towerPlusSubmodule_iff]
  exact forall_congr' fun x => forall_congr' fun k => by rw [← not_le, not_imp_not]

variable (H R) in
/-- **Multiplication by `U` identifies the two versions of `CF⁺`.** It carries our `CF⁻` onto
`U • CF⁻`, so it induces an isomorphism from `CF⁺ = CF^∞ ⧸ CF⁻` onto the `CF⁺` of Ozsváth and
Szabó, `CF^∞ ⧸ U • CF⁻`. -/
noncomputable def plusEquivShiftedPlus :
    ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) ≃ₗ[R[X]]
      (H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R :=
  Submodule.Quotient.equiv _ _ (H.infinityXSMulEquiv R) map_infinityXSMulEquiv_minusLattice

/-- The identification of the two versions of `CF⁺` sends the class of `c` to the class of
`U • c`. -/
@[simp]
theorem plusEquivShiftedPlus_mk (c : H.Generator →₀ R[T;T⁻¹]) :
    H.plusEquivShiftedPlus R (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ((X : R[X]) • c) := by
  rw [plusEquivShiftedPlus, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, infinityXSMulEquiv_apply]

/-- The inverse identification of the two versions of `CF⁺` sends the class of `c` to the class
of `U⁻¹ c`. -/
@[simp]
theorem plusEquivShiftedPlus_symm_mk (c : H.Generator →₀ R[T;T⁻¹]) :
    (H.plusEquivShiftedPlus R).symm (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ((T (-1) : R[T;T⁻¹]) • c) := by
  rw [LinearEquiv.symm_apply_eq, plusEquivShiftedPlus_mk, ← infinityXSMulEquiv_apply,
    ← infinityXSMulEquiv_symm_apply, LinearEquiv.apply_symm_apply]

end Quotient

section Grading

variable {R : Type*} [CommRing R] {gr : H.Generator → ℚ}

/-- **Multiplication by `U` lowers the degree of `CF^∞` by two.** -/
theorem isHomogeneous_infinityXSMulEquiv :
    LinearMap.IsHomogeneous (H.infinityXSMulEquiv R).toLinearMap (H.infinityGrading R gr).piece
      (H.infinityGrading R gr).piece (-2) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hc => by
    rw [infinityGrading_piece] at hc ⊢
    rw [LinearEquiv.coe_toLinearMap, infinityXSMulEquiv_apply, ← sub_eq_add_neg]
    exact X_smul_mem_infinityGradedPiece hc

/-- **Multiplication by `U⁻¹` raises the degree of `CF^∞` by two.** -/
theorem isHomogeneous_infinityXSMulEquiv_symm :
    LinearMap.IsHomogeneous (H.infinityXSMulEquiv R).symm.toLinearMap
      (H.infinityGrading R gr).piece (H.infinityGrading R gr).piece 2 :=
  LinearMap.isHomogeneous_def.2 fun q _ hc => by
    rw [infinityGrading_piece] at hc ⊢
    rw [LinearEquiv.coe_toLinearMap, infinityXSMulEquiv_symm_apply]
    simpa using T_smul_mem_infinityGradedPiece hc (-1)

variable (H R gr) in
/-- `U • CF⁻` is a homogeneous submodule of `CF^∞`: it contains the homogeneous components of each
of its chains, since `U⁻¹` shifts these components and `CF⁻` is homogeneous. -/
theorem isHomogeneous_shiftedMinusLattice :
    DirectSum.SetLike.IsHomogeneous (H.infinityGrading R gr).piece (H.shiftedMinusLattice R) := by
  intro q c hc
  rw [shiftedMinusLattice, Submodule.mem_map_equiv] at hc ⊢
  have := (isHomogeneous_infinityXSMulEquiv_symm (H := H) (R := R) (gr := gr)).map_decompose q c
  rw [LinearEquiv.coe_toLinearMap] at this
  rw [this]
  exact isHomogeneous_minusLattice H R gr _ hc

variable (H R gr) in
/-- The grading of the `CF⁺` of Ozsváth and Szabó, `CF^∞ ⧸ U • CF⁻`, by a grading `gr` of the
generators: its degree-`q` piece is the image of that of `CF^∞`, so that the class of `U ^ k x`,
`k ≤ 0`, has degree `gr(x) - 2 k`, and the class of a generator `x` itself has degree `gr(x)`. -/
noncomputable def shiftedPlusGrading :
    InternalGrading R ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R) ℚ :=
  (H.infinityGrading R gr).quotient (H.shiftedMinusLattice R)
    (isHomogeneous_shiftedMinusLattice H R gr)

/-- The degree-`q` piece of `CF^∞ ⧸ U • CF⁻` is the image of the degree-`q` piece of `CF^∞`. -/
@[simp]
theorem shiftedPlusGrading_piece (q : ℚ) :
    (H.shiftedPlusGrading R gr).piece q =
      (H.infinityGradedPiece R gr q).map ((H.shiftedMinusLattice R).mkQ.restrictScalars R) := by
  rw [shiftedPlusGrading, InternalGrading.quotient_piece, infinityGrading_piece]

/-- A class of `CF^∞ ⧸ U • CF⁻` has degree `q` exactly when it is the class of a chain of `CF^∞`
of degree `q`. -/
theorem mem_shiftedPlusGrading_piece_iff {q : ℚ}
    {y : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R} :
    y ∈ (H.shiftedPlusGrading R gr).piece q ↔
      ∃ c ∈ H.infinityGradedPiece R gr q, Submodule.Quotient.mk c = y := by
  rw [shiftedPlusGrading, InternalGrading.mem_quotient_piece_iff, infinityGrading_piece]

/-- The class in `CF^∞ ⧸ U • CF⁻` of a chain of `CF^∞` of degree `q` has degree `q`. -/
theorem mk_mem_shiftedPlusGrading_piece {q : ℚ} {c : H.Generator →₀ R[T;T⁻¹]}
    (hc : c ∈ H.infinityGradedPiece R gr q) :
    (Submodule.Quotient.mk c : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R) ∈
      (H.shiftedPlusGrading R gr).piece q :=
  mem_shiftedPlusGrading_piece_iff.mpr ⟨c, hc, rfl⟩

/-- In the convention of Ozsváth and Szabó the class of a generator `x` has degree `gr(x)`. -/
-- Not `@[simp]`: the simp lemma `shiftedPlusGrading_piece` rewrites its left-hand side.
theorem mk_single_one_mem_shiftedPlusGrading_piece (x : H.Generator) :
    (Submodule.Quotient.mk (Finsupp.single x 1) :
        (H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R) ∈
      (H.shiftedPlusGrading R gr).piece (gr x) := by
  simpa using mk_mem_shiftedPlusGrading_piece (single_T_mem_infinityGradedPiece (R := R)
    (gr := gr) x 0)

/-- **The identification of the two versions of `CF⁺` lowers degrees by two**: the class of
`U ^ k x`, `k < 0`, of degree `gr(x) - 2 k` in our `CF⁺`, goes to the class of `U ^ (k + 1) x`, of
degree `gr(x) - 2 k - 2`. -/
theorem isHomogeneous_plusEquivShiftedPlus :
    LinearMap.IsHomogeneous (H.plusEquivShiftedPlus R).toLinearMap (H.plusGrading R gr).piece
      (H.shiftedPlusGrading R gr).piece (-2) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hy => by
    obtain ⟨c, hc, rfl⟩ := mem_plusGrading_piece_iff.mp hy
    rw [LinearEquiv.coe_toLinearMap, plusEquivShiftedPlus_mk, ← sub_eq_add_neg]
    exact mk_mem_shiftedPlusGrading_piece (X_smul_mem_infinityGradedPiece hc)

end Grading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ}

section Differential

/-- The infinity differential preserves `U • CF⁻`: it commutes with `U` and preserves `CF⁻`. -/
theorem shiftedMinusLattice_le_comap_infinityDifferential :
    H.shiftedMinusLattice (ZMod 2) ≤ (H.shiftedMinusLattice (ZMod 2)).comap
      ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]) := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨_, minusLattice_le_comap_of_apply_mapRange_toLaurent
    (infinityDifferential_mapRange_toLaurent (χ := χ)) hc, ?_⟩
  simp

variable (H) in
/-- The plus differential in the convention of Ozsváth and Szabó: the `(ZMod 2)[X]`-linear
endomorphism of `CF^∞ ⧸ U • CF⁻` induced by the infinity differential. -/
noncomputable def shiftedPlusDifferential (χ : Region → ℤ) :
    ((H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.shiftedMinusLattice (ZMod 2)) →ₗ[(ZMod 2)[X]]
      (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.shiftedMinusLattice (ZMod 2) :=
  (H.shiftedMinusLattice (ZMod 2)).mapQ (H.shiftedMinusLattice (ZMod 2))
    ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])
    shiftedMinusLattice_le_comap_infinityDifferential

/-- The plus differential of Ozsváth and Szabó sends the class of a chain to the class of its
infinity differential. -/
@[simp]
theorem shiftedPlusDifferential_mk (c : H.Generator →₀ (ZMod 2)[T;T⁻¹]) :
    H.shiftedPlusDifferential χ (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (H.infinityDifferential χ c) :=
  Submodule.mapQ_apply _ _ _ c

/-- The quotient map of `CF^∞` onto `CF^∞ ⧸ U • CF⁻` is a chain map. -/
theorem shiftedMinusLattice_mkQ_comp_infinityDifferential :
    (H.shiftedMinusLattice (ZMod 2)).mkQ ∘ₗ
        (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] =
      H.shiftedPlusDifferential χ ∘ₗ (H.shiftedMinusLattice (ZMod 2)).mkQ := by
  ext c
  simp

/-- **The identification of the two versions of `CF⁺` is a chain map**, since the infinity
differential commutes with `U`. -/
theorem plusEquivShiftedPlus_comp_plusDifferential :
    (H.plusEquivShiftedPlus (ZMod 2)).toLinearMap ∘ₗ H.plusDifferential χ =
      H.shiftedPlusDifferential χ ∘ₗ (H.plusEquivShiftedPlus (ZMod 2)).toLinearMap := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  simp

/-- If the minus differential squares to zero, so does the plus differential of Ozsváth and
Szabó. -/
theorem shiftedPlusDifferential_comp_self_eq_zero
    (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.shiftedPlusDifferential χ ∘ₗ H.shiftedPlusDifferential χ = 0 := by
  ext c
  simp [← LinearMap.comp_apply (H.infinityDifferential χ),
    infinityDifferential_comp_self_eq_zero_iff.mpr h]

end Differential

section Homology

variable (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

variable (H χ) in
/-- `HF⁺` in the convention of Ozsváth and Szabó: the homology of the plus differential on
`CF^∞ ⧸ U • CF⁻`, a module over `(ZMod 2)[X]` in which `X` acts as `U`. -/
abbrev shiftedPlusHomology (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) : Type _ :=
  (H.shiftedPlusDifferential χ).homology (shiftedPlusDifferential_comp_self_eq_zero h)

variable (H) in
/-- The map `HF^∞ → HF⁺` in the convention of Ozsváth and Szabó, induced by the quotient map from
`CF^∞` onto `CF^∞ ⧸ U • CF⁻`. -/
noncomputable def infinityToShiftedPlus (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.infinityHomology χ h →ₗ[(ZMod 2)[X]] H.shiftedPlusHomology χ h :=
  LinearMap.homologyMap _ (restrictScalars_infinityDifferential_comp_self_eq_zero h)
    (shiftedPlusDifferential_comp_self_eq_zero h) shiftedMinusLattice_mkQ_comp_infinityDifferential

/-- `HF^∞ → HF⁺` in the convention of Ozsváth and Szabó sends the class of a cycle to the class of
its image in `CF^∞ ⧸ U • CF⁻`. -/
@[simp]
theorem infinityToShiftedPlus_mk
    (z : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])) :
    H.infinityToShiftedPlus h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (z : H.Generator →₀ (ZMod 2)[T;T⁻¹]),
        LinearMap.map_mem_ker_of_comp_eq _ shiftedMinusLattice_mkQ_comp_infinityDifferential
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

variable (H) in
/-- **Multiplication by `U` identifies our `HF⁺` with that of Ozsváth and Szabó**: the
isomorphism induced on homology by the chain isomorphism
`TauCeti.HeegaardRegionSystem.plusEquivShiftedPlus`. -/
noncomputable def plusHomologyEquivShiftedPlusHomology
    (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.plusHomology χ h ≃ₗ[(ZMod 2)[X]] H.shiftedPlusHomology χ h :=
  (H.plusEquivShiftedPlus (ZMod 2)).homologyEquiv _ _ plusEquivShiftedPlus_comp_plusDifferential

/-- The identification of the two versions of `HF⁺` sends the class of a cycle `z` to the class
of `U • z`. -/
@[simp]
theorem plusHomologyEquivShiftedPlusHomology_mk (z : LinearMap.ker (H.plusDifferential χ)) :
    H.plusHomologyEquivShiftedPlusHomology h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.plusEquivShiftedPlus (ZMod 2) z,
        LinearMap.map_mem_ker_of_comp_eq _ plusEquivShiftedPlus_comp_plusDifferential
          z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ z

/-- **The identification of the two versions of `HF⁺` turns `HF^∞ → HF⁺` into `U` followed by
`HF^∞ → HF⁺` of Ozsváth and Szabó.** -/
theorem plusHomologyEquivShiftedPlusHomology_infinityToPlus (b : H.infinityHomology χ h) :
    H.plusHomologyEquivShiftedPlusHomology h (H.infinityToPlus h b) =
      H.infinityToShiftedPlus h ((X : (ZMod 2)[X]) • b) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [← Submodule.Quotient.mk_smul, infinityToPlus_mk, plusHomologyEquivShiftedPlusHomology_mk,
    infinityToShiftedPlus_mk]
  congr 1
  ext1
  exact plusEquivShiftedPlus_mk (R := ZMod 2) _

/-- **The images of `HF^∞` correspond**: since `U` acts bijectively on `HF^∞`, the image of `HF^∞`
in the `HF⁺` of Ozsváth and Szabó is the image under the identification of its image in our
`HF⁺`. -/
theorem range_infinityToShiftedPlus :
    LinearMap.range (H.infinityToShiftedPlus h) =
      (LinearMap.range (H.infinityToPlus h)).map
        (H.plusHomologyEquivShiftedPlusHomology h).toLinearMap := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b', rfl⟩ := (X_smul_infinityHomology_bijective h).2 b
    exact ⟨_, ⟨b', rfl⟩, plusHomologyEquivShiftedPlusHomology_infinityToPlus h b'⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨_, (plusHomologyEquivShiftedPlusHomology_infinityToPlus h b).symm⟩

end Homology

namespace IsMaslovGrading

variable {gr : H.Generator → ℚ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

/-- The plus differential of Ozsváth and Szabó has degree `-1` for a Maslov grading. -/
theorem isHomogeneous_shiftedPlusDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.shiftedPlusDifferential χ) (H.shiftedPlusGrading (ZMod 2) gr).piece
      (H.shiftedPlusGrading (ZMod 2) gr).piece (-1) :=
  InternalGrading.isHomogeneous_mapQ _ _ _ h.isHomogeneous_infinityDifferential_infinityGrading _

variable (hd) in
/-- The **grading of `HF⁺` in the convention of Ozsváth and Szabó** by a Maslov grading `gr`: its
piece of degree `q` consists of the classes of cycles of `CF^∞ ⧸ U • CF⁻` of degree `q`, the
class of `U ^ k x`, `k ≤ 0`, having chain degree `gr(x) - 2 k` (so its homology class, whenever
it is a cycle, has that degree). -/
noncomputable def shiftedPlusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading (ZMod 2) (H.shiftedPlusHomology χ hd) ℚ :=
  (H.shiftedPlusGrading (ZMod 2) gr).homology h.isHomogeneous_shiftedPlusDifferential
    (shiftedPlusDifferential_comp_self_eq_zero hd)

/-- The grading of the `HF⁺` of Ozsváth and Szabó is the grading of the homology of
`CF^∞ ⧸ U • CF⁻` with its grading by `gr`. -/
theorem shiftedPlusHomologyGrading_def (h : H.IsMaslovGrading χ gr) :
    h.shiftedPlusHomologyGrading hd =
      (H.shiftedPlusGrading (ZMod 2) gr).homology h.isHomogeneous_shiftedPlusDifferential
        (shiftedPlusDifferential_comp_self_eq_zero hd) :=
  (rfl)

/-- A class of `HF⁺` of Ozsváth and Szabó has degree `q` exactly when it is the class of a cycle of
degree `q`. -/
theorem mem_shiftedPlusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.shiftedPlusHomology χ hd} :
    y ∈ (h.shiftedPlusHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker (H.shiftedPlusDifferential χ),
        (c : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.shiftedMinusLattice (ZMod 2)) ∈
            (H.shiftedPlusGrading (ZMod 2) gr).piece q ∧
          (H.shiftedPlusDifferential χ).homologyπ (shiftedPlusDifferential_comp_self_eq_zero hd)
            c = y := by
  rw [shiftedPlusHomologyGrading_def, InternalGrading.mem_homology_piece_iff]

/-- **The map `HF^∞ → HF⁺` of Ozsváth and Szabó has degree `0`.** -/
theorem isHomogeneous_infinityToShiftedPlus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.infinityToShiftedPlus hd) (h.infinityHomologyGrading hd).piece
      (h.shiftedPlusHomologyGrading hd).piece 0 := by
  rw [infinityToShiftedPlus, infinityHomologyGrading_def, shiftedPlusHomologyGrading_def]
  exact InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _
    (InternalGrading.isHomogeneous_mkQ (H.infinityGrading (ZMod 2) gr) _ _)

/-- **The identification of our `HF⁺` with that of Ozsváth and Szabó lowers degrees by two.** -/
theorem isHomogeneous_plusHomologyEquivShiftedPlusHomology (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.plusHomologyEquivShiftedPlusHomology hd).toLinearMap
      (h.plusHomologyGrading hd).piece (h.shiftedPlusHomologyGrading hd).piece (-2) := by
  rw [plusHomologyEquivShiftedPlusHomology, plusHomologyGrading_def,
    shiftedPlusHomologyGrading_def]
  exact InternalGrading.isHomogeneous_homologyEquiv _ _ _ _ _ _ _
    isHomogeneous_plusEquivShiftedPlus

/-- A class of our `HF⁺` has degree `q + 2` exactly when its image in the `HF⁺` of Ozsváth and
Szabó has degree `q`. -/
theorem plusHomologyEquivShiftedPlusHomology_mem_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.plusHomology χ hd} :
    H.plusHomologyEquivShiftedPlusHomology hd y ∈ (h.shiftedPlusHomologyGrading hd).piece q ↔
      y ∈ (h.plusHomologyGrading hd).piece (q + 2) := by
  -- Shifting the source grading by `2` makes the identification homogeneous of degree `0`.
  have h0 : LinearMap.IsHomogeneous (H.plusHomologyEquivShiftedPlusHomology hd).toLinearMap
      ((h.plusHomologyGrading hd).shift 2).piece (h.shiftedPlusHomologyGrading hd).piece 0 :=
    LinearMap.isHomogeneous_def.2 fun p y hy => by
      rw [InternalGrading.shift_piece] at hy
      simpa using h.isHomogeneous_plusHomologyEquivShiftedPlusHomology.map_mem hy
  rw [h0.linearEquiv_mem_piece_iff, InternalGrading.shift_piece]

variable (hd) in
/-- The **degrees of the tower** in the `HF⁺` of Ozsváth and Szabó: the degrees `q` of its nonzero
homogeneous classes which lie in the image of `HF^∞`. -/
def shiftedTowerDegrees (h : H.IsMaslovGrading χ gr) : Set ℚ :=
  {q | ∃ y ∈ (h.shiftedPlusHomologyGrading hd).piece q,
    y ∈ LinearMap.range (H.infinityToShiftedPlus hd) ∧ y ≠ 0}

/-- A degree `q` is a tower degree in the `HF⁺` of Ozsváth and Szabó exactly when some nonzero
class of degree `q` lies in the image of `HF^∞`. -/
theorem mem_shiftedTowerDegrees_iff (h : H.IsMaslovGrading χ gr) {q : ℚ} :
    q ∈ h.shiftedTowerDegrees hd ↔ ∃ y ∈ (h.shiftedPlusHomologyGrading hd).piece q,
      y ∈ LinearMap.range (H.infinityToShiftedPlus hd) ∧ y ≠ 0 :=
  Iff.rfl

/-- **The tower degrees of the two conventions differ by two**: `q` is a tower degree in the `HF⁺`
of Ozsváth and Szabó exactly when `q + 2` is one in ours. -/
theorem mem_shiftedTowerDegrees_iff_add_two_mem_towerDegrees (h : H.IsMaslovGrading χ gr)
    {q : ℚ} : q ∈ h.shiftedTowerDegrees hd ↔ q + 2 ∈ h.towerDegrees hd := by
  rw [mem_shiftedTowerDegrees_iff, mem_towerDegrees_iff, range_infinityToShiftedPlus]
  refine ⟨fun ⟨y, hy, hyr, hy0⟩ => ?_, fun ⟨y, hy, hyr, hy0⟩ => ?_⟩
  · obtain ⟨y, hyr, rfl⟩ := hyr
    exact ⟨y, h.plusHomologyEquivShiftedPlusHomology_mem_piece_iff.mp hy, hyr,
      fun h0 => hy0 (by rw [h0, map_zero])⟩
  · exact ⟨_, h.plusHomologyEquivShiftedPlusHomology_mem_piece_iff.mpr hy,
      Submodule.mem_map_of_mem hyr, by simpa using hy0⟩

/-- The tower degrees in the `HF⁺` of Ozsváth and Szabó are nonempty exactly when ours are. -/
theorem shiftedTowerDegrees_nonempty_iff (h : H.IsMaslovGrading χ gr) :
    (h.shiftedTowerDegrees hd).Nonempty ↔ (h.towerDegrees hd).Nonempty :=
  ⟨fun ⟨q, hq⟩ => ⟨q + 2, h.mem_shiftedTowerDegrees_iff_add_two_mem_towerDegrees.mp hq⟩,
    fun ⟨q, hq⟩ => ⟨q - 2, h.mem_shiftedTowerDegrees_iff_add_two_mem_towerDegrees.mpr
      (by rwa [sub_add_cancel])⟩⟩

/-- **The bottom of the tower in the convention of Ozsváth and Szabó is `towerBottom - 2`**: when
the image of `HF^∞` in `HF⁺` is nonzero, `towerBottom - 2` is the least degree of a nonzero
homogeneous class in the image of `HF^∞` in their `HF⁺`. For the absolute grading of a rational
homology sphere, restricted to a spin^c structure, this least degree is their correction term
`d`. -/
theorem isLeast_shiftedTowerDegrees (h : H.IsMaslovGrading χ gr)
    (hne : (h.towerDegrees hd).Nonempty) :
    IsLeast (h.shiftedTowerDegrees hd) (h.towerBottom hd - 2) := by
  have hl := h.isLeast_towerBottom hne
  refine ⟨h.mem_shiftedTowerDegrees_iff_add_two_mem_towerDegrees.mpr
    (by rw [sub_add_cancel]; exact hl.1), fun q hq => ?_⟩
  have := hl.2 (h.mem_shiftedTowerDegrees_iff_add_two_mem_towerDegrees.mp hq)
  linarith

/-- **The bottom of the tower of Ozsváth and Szabó when the minus differential vanishes** is the
least grading `gr(x₀)` of a generator. -/
theorem isLeast_shiftedTowerDegrees_of_minusDifferential_eq_zero (h : H.IsMaslovGrading χ gr)
    (h₀ : H.minusDifferential χ = 0) {x₀ : H.Generator} (hx₀ : ∀ x, gr x₀ ≤ gr x) :
    IsLeast (h.shiftedTowerDegrees hd) (gr x₀) := by
  classical
  have hne : (h.towerDegrees hd).Nonempty := ⟨_, h.epsilonTowerDegrees_subset_towerDegrees _
    (h.isLeast_epsilonTowerDegrees_of_minusDifferential_eq_zero h₀ fun x _ => hx₀ x).1⟩
  simpa [h.towerBottom_eq_of_minusDifferential_eq_zero h₀ hx₀] using
    h.isLeast_shiftedTowerDegrees hne

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
