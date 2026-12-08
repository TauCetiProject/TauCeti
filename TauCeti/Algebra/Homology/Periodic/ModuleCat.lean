/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.Periodic.Shift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Homology.Periodic.Basic

/-!
# Exactness and shifts of periodic complexes of modules

A two-periodic complex `C` of modules, a complex for the shape `ComplexShape.up (ZMod 2)`, has two
differentials `C.d 0 1 : C₀ → C₁` and `C.d 1 0 : C₁ → C₀`. In this shape the degree preceding `j`
is also the degree following it, since `ZMod 2` has characteristic two, so exactness in degree `j`
compares the image of the differential into `Cⱼ` with the kernel of the differential out of `Cⱼ`,
both involving the same other degree. So over a field the two terms of an acyclic complex have the
same dimension, the sum of the ranks of the two differentials.

For a periodic complex of modules graded by any `ZMod p`, with ordered bases `c i` of its terms,
the shift `C⟦k⟧` has the bases `c (i + k)` of its terms `C⟦k⟧ᵢ = Cᵢ₊ₖ`, and in these bases the
matrices of its differentials are those of `C` multiplied by the sign `(-1) ^ k`; the images of the
differentials therefore keep their ranks.

## Main results

* `HomologicalComplex.exactAt_iff_range_eq_ker_zmod_two`: exactness in a degree.
* `HomologicalComplex.acyclic_iff_range_eq_ker_zmod_two`: a two-periodic complex of modules is
  acyclic exactly when the image of each differential is the kernel of the other.
* `HomologicalComplex.acyclic_iff_of_linearEquiv_zmod_two`: linear equivalences intertwining the
  differentials of two two-periodic complexes up to a unit, preserving or exchanging the parities,
  preserve acyclicity.
* `HomologicalComplex.finrank_X_zero_eq_finrank_X_one_of_acyclic`: the even and odd terms of an
  acyclic two-periodic complex of vector spaces with finite-dimensional even term have the same
  dimension.
* `HomologicalComplex.toMatrix_shift_d`: the matrices of the differentials of a shifted periodic
  complex of modules.
* `HomologicalComplex.finrank_range_shift_d`: the differentials of a shifted periodic complex of
  modules have images of the same ranks as those of the complex.
-/

public section

open CategoryTheory

namespace HomologicalComplex

variable {R : Type*} [Ring R] (C : HomologicalComplex (ModuleCat R) (ComplexShape.up (ZMod 2)))

/-- A two-periodic complex of modules is exact in degree `j` exactly when the image of the
differential into degree `j` is the kernel of the differential out of degree `j`. -/
theorem exactAt_iff_range_eq_ker_zmod_two {j k : ZMod 2} (hjk : j + 1 = k) :
    C.ExactAt j ↔ LinearMap.range (C.d k j).hom = LinearMap.ker (C.d j k).hom :=
  C.exactAt_iff_range_eq_ker ((ComplexShape.up _).prev_eq' (hjk ▸ CharTwo.add_cancel_right j 1))
    ((ComplexShape.up _).next_eq' hjk)

/-- A two-periodic complex of modules is acyclic exactly when the image of each differential is
the kernel of the other. -/
theorem acyclic_iff_range_eq_ker_zmod_two :
    C.Acyclic ↔ LinearMap.range (C.d 1 0).hom = LinearMap.ker (C.d 0 1).hom ∧
      LinearMap.range (C.d 0 1).hom = LinearMap.ker (C.d 1 0).hom := by
  rw [← C.exactAt_iff_range_eq_ker_zmod_two (zero_add 1),
    ← C.exactAt_iff_range_eq_ker_zmod_two (CharTwo.add_self_eq_zero 1)]
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ ?_⟩
  fin_cases i
  exacts [h.1, h.2]

/-- A two-periodic complex of modules whose differential `C.d i i'` vanishes is acyclic exactly
when the other differential `C.d i' i` is bijective. -/
theorem acyclic_iff_bijective_of_d_eq_zero {i i' : ZMod 2} (hii' : i + 1 = i')
    (hd : C.d i i' = 0) : C.Acyclic ↔ Function.Bijective (C.d i' i).hom := by
  have hi : C.ExactAt i ↔ Function.Surjective (C.d i' i).hom := by
    rw [C.exactAt_iff_range_eq_ker_zmod_two hii', hd, ModuleCat.hom_zero, LinearMap.ker_zero,
      LinearMap.range_eq_top]
  have hi' : C.ExactAt i' ↔ Function.Injective (C.d i' i).hom := by
    rw [C.exactAt_iff_range_eq_ker_zmod_two (hii' ▸ CharTwo.add_cancel_right i 1), hd,
      ModuleCat.hom_zero, LinearMap.range_zero, eq_comm, LinearMap.ker_eq_bot]
  rw [Function.Bijective, ← hi, ← hi']
  refine ⟨fun h ↦ ⟨h i', h i⟩, fun h m ↦ ?_⟩
  have hm : ∀ a b : ZMod 2, b = a ∨ b = a + 1 := by decide
  obtain rfl | rfl : m = i ∨ m = i' := hii' ▸ hm i m
  exacts [h.2, h.1]

/-- **The Euler characteristic of an acyclic two-periodic complex vanishes.** The even and odd
terms of an acyclic two-periodic complex of vector spaces with finite-dimensional even term have
the same dimension, the sum of the ranks of the two differentials. -/
theorem finrank_X_zero_eq_finrank_X_one_of_acyclic {F : Type*} [DivisionRing F]
    {C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
    [FiniteDimensional F (C.X 0)] (h : C.Acyclic) :
    Module.finrank F (C.X 0) = Module.finrank F (C.X 1) := by
  obtain ⟨h₀, h₁⟩ := C.acyclic_iff_range_eq_ker_zmod_two.1 h
  -- The odd term is finite-dimensional: the image of `C.d 1 0` lies in the even term, and its
  -- kernel is the image of the even term under `C.d 0 1`.
  have : FiniteDimensional F (C.X 1) :=
    ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (C.d 1 0).hom (IsNoetherian.noetherian _)
      (by rw [top_inf_eq, ← h₁, LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _)⟩
  have e₀ := LinearMap.finrank_range_add_finrank_ker (C.d 0 1).hom
  have e₁ := LinearMap.finrank_range_add_finrank_ker (C.d 1 0).hom
  rw [← h₀] at e₀
  rw [← h₁] at e₁
  omega

end HomologicalComplex

namespace HomologicalComplex

/-! ### Linear equivalences intertwining the differentials up to a unit -/

variable {R : Type*} [Ring R]
  {C D : HomologicalComplex (ModuleCat R) (ComplexShape.up (ZMod 2))}

/-- Linear equivalences `e₀ : Cⱼ ≃ D₀` and `e₁ : Cₖ ≃ D₁`, for `{j, k} = {0, 1}`, intertwining the
differentials of two-periodic complexes `C` and `D` up to a unit make `D` acyclic exactly when `C`
is. -/
theorem acyclic_iff_of_linearEquiv_zmod_two {j k : ZMod 2} (hjk : j + 1 = k)
    (e₀ : C.X j ≃ₗ[R] D.X 0) (e₁ : C.X k ≃ₗ[R] D.X 1) {u : R} (hu : IsUnit u)
    (h₀₁ : ∀ x, (D.d 0 1).hom (e₀ x) = u • e₁ ((C.d j k).hom x))
    (h₁₀ : ∀ x, (D.d 1 0).hom (e₁ x) = u • e₀ ((C.d k j).hom x)) :
    D.Acyclic ↔ C.Acyclic := by
  have hkj : k + 1 = j := by rw [← hjk, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h₀ := exactAt_iff_of_linearEquiv ((ComplexShape.up _).prev_eq' hkj)
    ((ComplexShape.up _).next_eq' hjk) CochainComplex.prev_zmod_two_zero
    CochainComplex.next_zmod_two_zero e₁ e₀ e₁ hu hu h₁₀ h₀₁
  have h₁ := exactAt_iff_of_linearEquiv ((ComplexShape.up _).prev_eq' hjk)
    ((ComplexShape.up _).next_eq' hkj) CochainComplex.prev_zmod_two_one
    CochainComplex.next_zmod_two_one e₀ e₁ e₀ hu hu h₀₁ h₁₀
  have hi (i : ZMod 2) : i = j ∨ i = k := by
    rw [← hjk]
    exact (by decide : ∀ i j : ZMod 2, i = j ∨ i = j + 1) i j
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · rcases hi i with rfl | rfl
    exacts [h₀.1 (h 0), h₁.1 (h 1)]
  · fin_cases i
    exacts [h₀.2 (h j), h₁.2 (h k)]

end HomologicalComplex

namespace HomologicalComplex

/-! ### Matrices of the differentials of a shift -/

variable {A : Type*} [CommRing A]

/-- The matrices of the differentials of the shift `C⟦k⟧` of a periodic complex of modules, in the
bases `c (i + k)` of its terms `C⟦k⟧ᵢ = Cᵢ₊ₖ`, are those of `C` multiplied by the sign
`(-1) ^ k`. -/
theorem toMatrix_shift_d {p : ℕ} {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod p))}
    {r : ZMod p → ℕ} (c : ∀ i, Module.Basis (Fin (r i)) A (C.X i)) (k : ℤ) (i j : ZMod p) :
    LinearMap.toMatrix (c (i + k)) (c (j + k)) ((C⟦k⟧).d i j).hom =
      ((k.negOnePow : ℤ) • LinearMap.toMatrix (c (i + k)) (c (j + k))
        (C.d (i + k) (j + k)).hom) := by
  rw [TauCeti.PeriodicComplex.shiftFunctor_obj_d', Units.smul_def, ModuleCat.hom_zsmul, map_zsmul]

/-- The differentials of the shift `C⟦k⟧` of a periodic complex of modules have images of the
same ranks as the corresponding differentials of `C`, from which they differ by the sign
`(-1) ^ k`. -/
theorem finrank_range_shift_d {R : Type*} [Ring R] {p : ℕ}
    {C : HomologicalComplex (ModuleCat R) (ComplexShape.up (ZMod p))} (k : ℤ) {i j i' j' : ZMod p}
    (hi : i' = i + k) (hj : j' = j + k) :
    Module.finrank R (LinearMap.range ((C⟦k⟧).d i j).hom) =
      Module.finrank R (LinearMap.range (C.d i' j').hom) := by
  subst hi hj
  rw [TauCeti.PeriodicComplex.shiftFunctor_obj_d', Units.smul_def, ModuleCat.hom_zsmul]
  -- The sign `(-1) ^ k` is `±1`, and negating a linear map keeps its image. The two images then
  -- differ only in their ambient modules `C⟦k⟧.X j` and `C.X (j + k)`, which are equal by
  -- definition (`TauCeti.PeriodicComplex.shiftFunctor_obj_X'`), so `rfl` closes the goals.
  rcases Int.units_eq_one_or k.negOnePow with h | h
  · rw [h, Units.val_one, one_smul]
    rfl
  · rw [h, Units.val_neg, Units.val_one, neg_one_zsmul, LinearMap.range_neg]
    rfl

end HomologicalComplex
