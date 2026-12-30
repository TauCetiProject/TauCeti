/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Complex
public import TauCeti.AlgebraicTopology.SimplicialObject.HomologyZero
import TauCeti.AlgebraicGeometry.Chow.Cubical.DegreeZero
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat

/-!
# Higher Chow groups

Let `X` be a scheme locally of finite type over a field. The **higher Chow group** `CH_j(X, n)`,
`Chow.higherChowGroup k X j n`, is the homology in degree `n` of Bloch's cycle complex of `X` in
dimension grading `j`. On an equidimensional `X` of dimension `d` it is `CHᵖ(X, n)` for `p = d - j`,
and for `X` smooth it is the motivic cohomology group `H²ᵖ⁻ⁿ(X, ℤ(p))`.

This file proves that `CH_j(X, 0)` is the Chow group `CH_j(X)` of `j`-dimensional cycles modulo
rational equivalence, and that the higher Chow groups vanish in two ranges for reasons of dimension.

* *Degree zero.* The `1`-simplex over `X` is the affine line `𝔸¹_X`, and its two vertices are the
  fibres at `1` and at `0`. So the boundaries of the cycles on it are the differences of the two
  fibres of the admissible cycles on `𝔸¹_X`, which are the cycles rationally equivalent to zero.
* *Small dimension.* `CH_j(X, n) = 0` for `j + n < 0`, since the `n`-simplex over `X` then has no
  cycles of dimension `j + n`. For the spectrum of a field `F` this says that `CHᵖ(F, n) = 0` for
  `n < p`.
* *Top dimension.* If `X` has dimension at most `d`, then `CH_d(X, n) = 0` for `n > 0`, since all
  the cycles in positive degree are degenerate.

For the spectrum of a field `F`, the group `CH⁰(F, n)` is therefore `ℤ` for `n = 0` and zero for
`n > 0`, and `CH¹(F, 0) = 0`.

## Main declarations

* `Chow.higherChowGroup`: the higher Chow groups;
* `Chow.mem_ratEquiv_iff_exists_simplicialFace_sub_eq`: the boundaries of the cycles on the
  `1`-simplex are the cycles rationally equivalent to zero;
* `Chow.higherChowGroupZeroEquiv`: the isomorphism `CH_j(X, 0) ≃ CH_j(X)`;
* `Chow.isZero_higherChowGroup_of_neg`, `Chow.isZero_higherChowGroup_succ_of_dim_le`: the vanishing
  in small and in top dimension.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Lecture 17.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k]

/-- The **higher Chow group** `CH_j(X, n)` of a scheme `X` locally of finite type over a field, in
dimension grading `j`: the homology in degree `n` of Bloch's cycle complex `z_j(X, *)`. -/
abbrev higherChowGroup (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) (n : ℕ) : ModuleCat.{u} ℤ :=
  (simplicialCycleComplex k X j).homology n

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] {j : ℤ}

/-! ### Degree zero -/

section DegreeZero

variable [IsLocallyNoetherian X]

/-- A cycle on the `1`-simplex over `X` is a cubical cycle on the `1`-cube over `X`, and its first
and last faces are the faces at `1` and at `0`. -/
private lemma simplicialCyclesZeroEquiv_simplicialFace_sub (α : simplicialCycles X j 1)
    (β : cubicalCycles X j 1) (h : α.val = β.val) :
    simplicialCyclesZeroEquiv X j (simplicialFace k j 0 α - simplicialFace k j 1 α) =
      cubicalCyclesZeroEquiv X j (cubicalFace k j 0 true β - cubicalFace k j 0 false β) := by
  have h₀ : (simplicialFace k j 0 α).val = (cubicalFace k j 0 true β).val := by
    simp [coe_simplicialFace_zero, coe_cubicalFace, h, -coe_simplicialFace]
  have h₁ : (simplicialFace k j 1 α).val = (cubicalFace k j 0 false β).val := by
    simpa [coe_cubicalFace, h, -coe_simplicialFace] using coe_simplicialFace_last k α
  ext x
  obtain ⟨y, rfl⟩ := (𝔸(ULift.{u} (Fin 0); X) ↘ X).surjective x
  rw [simplicialCyclesZeroEquiv_apply, cubicalCyclesZeroEquiv_apply, AddSubgroup.coe_sub,
    AddSubgroup.coe_sub, h₀, h₁]

/-- **The boundaries on the `1`-simplex are the cycles rationally equivalent to zero**: a cycle on
`X` is rationally equivalent to zero exactly when it is the difference `∂_0 α - ∂_1 α` of the two
faces of an admissible cycle `α` on the `1`-simplex over `X`, that is, of its fibres at `1` and
at `0`. -/
theorem mem_ratEquiv_iff_exists_simplicialFace_sub_eq {β : cyclesOfDimension X j} :
    β ∈ RatEquiv X j ↔ ∃ α : simplicialCycles X j 1,
      simplicialCyclesZeroEquiv X j (simplicialFace k j 0 α - simplicialFace k j 1 α) = β := by
  rw [← neg_mem_iff, mem_ratEquiv_iff_exists_cubicalFace_sub_eq k]
  simp only [eq_neg_iff_add_eq_zero (b := β), ← neg_eq_iff_add_eq_zero, ← map_neg, neg_sub]
  constructor
  · rintro ⟨α, h⟩
    exact ⟨⟨α.val, (simplicialCycles_one X j).ge α.property⟩,
      (simplicialCyclesZeroEquiv_simplicialFace_sub k _ α rfl).trans h⟩
  · rintro ⟨α, h⟩
    exact ⟨⟨α.val, (simplicialCycles_one X j).le α.property⟩,
      (simplicialCyclesZeroEquiv_simplicialFace_sub k α _ rfl).symm.trans h⟩

variable (X j) in
/-- The class map from cycles on `X` to the higher Chow group in degree zero. -/
private def cyclesHigherChowClass : cyclesOfDimension X j →+ higherChowGroup k X j 0 :=
  (simplicialCycleModule k X j).homologyZeroClass.toAddMonoidHom.comp
    (simplicialCyclesZeroEquiv X j).symm.toAddMonoidHom

omit [IsLocallyNoetherian X] in
/-- The class of the cycle on `X` given by a cycle on the `0`-simplex is the class of the latter. -/
private lemma cyclesHigherChowClass_simplicialCyclesZeroEquiv (α : simplicialCycles X j 0) :
    cyclesHigherChowClass k X j (simplicialCyclesZeroEquiv X j α) =
      (simplicialCycleModule k X j).homologyZeroClass α :=
  congrArg (simplicialCycleModule k X j).homologyZeroClass
    ((simplicialCyclesZeroEquiv X j).symm_apply_apply α)

omit [IsLocallyNoetherian X] in
/-- Every class in degree zero is the class of a cycle on `X`. -/
private lemma cyclesHigherChowClass_surjective :
    Function.Surjective (cyclesHigherChowClass k X j) :=
  (simplicialCycleModule k X j).homologyZeroClass_surjective.comp
    (simplicialCyclesZeroEquiv X j).symm.surjective

/-- The class of a cycle on `X` vanishes exactly when it is rationally equivalent to zero. -/
private lemma ker_cyclesHigherChowClass : (cyclesHigherChowClass k X j).ker = RatEquiv X j := by
  ext β
  rw [AddMonoidHom.mem_ker, mem_ratEquiv_iff_exists_simplicialFace_sub_eq k]
  refine (simplicialCycleModule k X j).homologyZeroClass_eq_zero_iff.trans
    (exists_congr fun α ↦ ?_)
  -- the simplices of `simplicialCycleModule k X j` are by definition the simplicial cycles
  have h : (simplicialCycleModule k X j).δ 0 α - (simplicialCycleModule k X j).δ 1 α =
      (simplicialFace k j 0 α - simplicialFace k j 1 α : simplicialCycles X j 0) :=
    congrArg₂ (· - ·) (simplicialCycleModule_δ_apply k 0 α) (simplicialCycleModule_δ_apply k 1 α)
  rw [h]
  exact (simplicialCyclesZeroEquiv X j).eq_symm_apply

/-- **The higher Chow group in degree zero is the Chow group**: `CH_j(X, 0) ≃ CH_j(X)`, by sending
the class of a cycle on the `0`-simplex over `X`, a `j`-dimensional cycle on `X`, to its cycle
class. -/
def higherChowGroupZeroEquiv (X : Scheme.{u}) [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) :
    higherChowGroup k X j 0 ≃+ ChowGroup X j :=
  (ChowGroup.liftEquiv _ (ker_cyclesHigherChowClass k)
    (cyclesHigherChowClass_surjective k)).symm

/-- The identification in degree zero sends the class of a cycle on the `0`-simplex to the class of
the corresponding cycle on `X`. -/
@[simp]
theorem higherChowGroupZeroEquiv_homologyZeroClass (α : simplicialCycles X j 0) :
    higherChowGroupZeroEquiv k X j ((simplicialCycleModule k X j).homologyZeroClass α) =
      cycleClass (simplicialCyclesZeroEquiv X j α) := by
  rw [← cyclesHigherChowClass_simplicialCyclesZeroEquiv]
  exact ChowGroup.liftEquiv_symm_apply _ _ _ _

/-- The inverse of the identification in degree zero sends the class of a cycle on `X` to the class
of the corresponding cycle on the `0`-simplex. -/
@[simp]
theorem higherChowGroupZeroEquiv_symm_cycleClass (β : cyclesOfDimension X j) :
    (higherChowGroupZeroEquiv k X j).symm (cycleClass β) =
      (simplicialCycleModule k X j).homologyZeroClass ((simplicialCyclesZeroEquiv X j).symm β) :=
  ChowGroup.liftEquiv_cycleClass _ _ _ β

end DegreeZero

/-! ### Vanishing for reasons of dimension -/

/-- The higher Chow group `CH_j(X, n)` vanishes for `j + n < 0`: there are no cycles of negative
dimension. For the spectrum of a field `F` this says that `CHᵖ(F, n) = 0` for `n < p`. -/
theorem isZero_higherChowGroup_of_neg {n : ℕ} (h : j + n < 0) :
    IsZero (higherChowGroup k X j n) := by
  have : Subsingleton (simplicialCycles X j n) := by
    rw [simplicialCycles_eq_bot_of_neg h]
    infer_instance
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    -- the terms of the complex are by definition the groups of simplicial cycles
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (simplicialCycles X j n)))

/-- If `X` has dimension at most `d`, the higher Chow groups `CH_d(X, n)` vanish for `n > 0`: on an
equidimensional `X` of dimension `d` these are the groups `CH⁰(X, n)`. -/
theorem isZero_higherChowGroup_succ_of_dim_le {d : ℕ} (hX : topologicalKrullDim X ≤ d) (n : ℕ) :
    IsZero (higherChowGroup k X d (n + 1)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  refine ((simplicialCycleModule k X d).alternatingFaceMapComplex_exactAt_succ_iff.mpr
    fun z hz ↦ ⟨0, ?_⟩).isZero_homology
  -- A degenerate simplex `σ_0 y` with `∂_0 σ_0 y = y` equal to zero is zero.
  obtain ⟨y, rfl⟩ := simplicialCyclesDegen_surjective_of_dim_le hX 0 z
  have hy : y = 0 := (simplicialFace_castSucc_simplicialCyclesDegen k 0 y).symm.trans
    ((simplicialCycleModule_δ_apply k _ _).symm.trans (hz 0))
  rw [map_zero, hy, map_zero]
  -- the terms of the complex are by definition the groups of simplicial cycles
  rfl

/-- For a field `k`, the group `CH⁰(k, 0)` is `ℤ`. -/
example : higherChowGroup k (Spec (.of k)) 0 0 ≃+ ℤ :=
  (higherChowGroupZeroEquiv k _ 0).trans (ChowGroup.equivIntOfUnique _)

/-- For a field `k`, the groups `CH⁰(k, n)` vanish for `n > 0`. -/
example (n : ℕ) : IsZero (higherChowGroup k (Spec (.of k)) 0 (n + 1)) :=
  isZero_higherChowGroup_succ_of_dim_le (d := 0) k
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans
      (ringKrullDim_eq_zero_of_field k)).le n

/-- For a field `k`, the group `CH¹(k, 0)` vanishes. -/
example : IsZero (higherChowGroup k (Spec (.of k)) (-1) 0) :=
  isZero_higherChowGroup_of_neg k (by simp)

end TauCeti.AlgebraicGeometry.Chow
