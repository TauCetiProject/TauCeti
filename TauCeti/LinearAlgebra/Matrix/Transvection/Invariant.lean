/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Fixed vectors and invariant subspaces of transvections

The transvection `transvection i j c` adds `c` times the `j`-th coordinate of a vector to its
`i`-th coordinate (`Matrix.transvection_mulVec`). So it fixes a vector `v` exactly when
`c * v j = 0`; when `c` is not a zero divisor and `i ≠ j`, its fixed vectors form the coordinate
hyperplane `{v | v j = 0}`. In `K²` the two opposite unipotents `[[1, a], [0, 1]]` and
`[[1, 0], [b, 1]]` with `a, b ≠ 0` therefore have the distinct fixed lines `K e₀` and `K e₁`.
They have no common invariant line: the only subspaces of `K²` stable under both are `0` and
`K²` (`Matrix.eq_bot_or_eq_top_of_transvection_mulVec_mem`). Since this holds over every field,
any group containing two such matrices acts absolutely irreducibly on `K²`.

The image of `transvection i j c` minus the identity is the line spanned by
`Pi.single i c` (`Matrix.range_mulVecLin_transvection_sub_one`). Over a domain with `c ≠ 0`, the
quotient of `n → R` by this line has rank `card n - 1`
(`Matrix.finrank_quotient_range_mulVecLin_transvection_sub_one`).

## Main results

* `Matrix.transvection_mulVec`: `transvection i j c *ᵥ v = v + Pi.single i (c * v j)`.
* `Matrix.transvection_mulVec_eq_self_iff`: the fixed vectors of a transvection.
* `Matrix.range_mulVecLin_transvection_sub_one`: the image of a transvection minus the identity.
* `Matrix.finrank_quotient_range_mulVecLin_transvection_sub_one`: over a domain, the quotient by
  that image has rank `card n - 1` when `c ≠ 0`.
* `Matrix.isSemisimple_mulVecLin_transvection_iff`: over a field a transvection is semisimple only
  for `c = 0`.
* `Matrix.eq_bot_or_eq_top_of_transvection_mulVec_mem`: opposite nontrivial transvections have no
  common invariant subspace in `K²` other than `0` and `K²`.
-/

public section

namespace Matrix

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `transvection i j c` adds `c` times the `j`-th coordinate of a vector to its `i`-th
coordinate. -/
theorem transvection_mulVec (i j : n) (c : R) (v : n → R) :
    transvection i j c *ᵥ v = v + Pi.single i (c * v j) := by
  ext k
  rcases eq_or_ne k i with rfl | hk
  · simp [transvection, add_mulVec, single_mulVec]
  · simp [transvection, add_mulVec, single_mulVec, hk]

/-- A transvection `transvection i j c` fixes a vector `v` exactly when `c * v j = 0`. -/
theorem transvection_mulVec_eq_self_iff (i j : n) (c : R) (v : n → R) :
    transvection i j c *ᵥ v = v ↔ c * v j = 0 := by
  rw [transvection_mulVec, add_eq_left, Pi.single_eq_zero_iff]

/-- The image of `transvection i j c` minus the identity is the line spanned by
`Pi.single i c`. -/
theorem range_mulVecLin_transvection_sub_one (i j : n) (c : R) :
    LinearMap.range ((transvection i j c).mulVecLin - 1) = R ∙ Pi.single i c := by
  have key (w : n → R) : ((transvection i j c).mulVecLin - 1) w = w j • Pi.single i c := by
    simp [transvection_mulVec, ← Pi.single_smul', mul_comm]
  ext v
  simp only [LinearMap.mem_range, key, Submodule.mem_span_singleton]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w j, hw⟩, fun ⟨r, hr⟩ ↦ ⟨Pi.single j r, by simpa using hr⟩⟩

/-- Over a domain, the quotient of `n → R` by the image of `transvection i j c` minus the
identity has rank `card n - 1` when `c ≠ 0`, whether or not `c` is a unit. On `R²` this rank is
one. -/
theorem finrank_quotient_range_mulVecLin_transvection_sub_one [IsDomain R] (i j : n) {c : R}
    (hc : c ≠ 0) :
    Module.finrank R ((n → R) ⧸ LinearMap.range ((transvection i j c).mulVecLin - 1)) =
      Fintype.card n - 1 := by
  have h := Submodule.finrank_quotient_add_finrank
    (LinearMap.range ((transvection i j c).mulVecLin - 1))
  rw [range_mulVecLin_transvection_sub_one, ← (LinearEquiv.toSpanNonzeroSingleton R _ _
    (by simpa using hc)).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  rw [range_mulVecLin_transvection_sub_one]
  omega

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Opposite transvections have no common invariant line in `K²`.** If `a ≠ 0` and `b ≠ 0`, a
subspace of `K²` stable under both `[[1, a], [0, 1]]` and `[[1, 0], [b, 1]]` is `0` or `K²`. -/
theorem eq_bot_or_eq_top_of_transvection_mulVec_mem {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {W : Submodule K (Fin 2 → K)} (hWa : ∀ v ∈ W, transvection 0 1 a *ᵥ v ∈ W)
    (hWb : ∀ v ∈ W, transvection 1 0 b *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  -- For `v ∈ W` with `v j ≠ 0`, rescaling the difference `c v_j e_i` of `v` and its image gives
  -- `e_i ∈ W`.
  have key {i j : Fin 2} {c : K} (hc : c ≠ 0) (hW : ∀ v ∈ W, transvection i j c *ᵥ v ∈ W)
      {v : Fin 2 → K} (hv : v ∈ W) (hvj : v j ≠ 0) : Pi.single i (1 : K) ∈ W := by
    have h := W.smul_mem (c * v j)⁻¹ (W.sub_mem (hW v hv) hv)
    rwa [transvection_mulVec, add_sub_cancel_left, ← Pi.single_smul', smul_eq_mul,
      inv_mul_cancel₀ (mul_ne_zero hc hvj)] at h
  refine or_iff_not_imp_left.2 fun hW ↦ ?_
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 hW
  -- Both coordinate vectors lie in `W`.
  have he : Pi.single 0 (1 : K) ∈ W ∧ Pi.single 1 (1 : K) ∈ W := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun h0 ↦ hv0 (by ext i; fin_cases i <;> simp [h0, h1])
      have e1 := key hb hWb hv h0
      exact ⟨key ha hWa e1 (by simp), e1⟩
    · have e0 := key ha hWa hv h1
      exact ⟨e0, key hb hWb e0 (by simp)⟩
  refine Submodule.eq_top_iff'.2 fun w ↦ ?_
  have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hw]
  exact W.add_mem (W.smul_mem _ he.1) (W.smul_mem _ he.2)

/-- **A nontrivial transvection is not semisimple**: for `i ≠ j` the matrix `transvection i j c`
acts semisimply on column vectors exactly when `c = 0`. -/
@[simp]
theorem isSemisimple_mulVecLin_transvection_iff {n : Type*} [Fintype n] [DecidableEq n] {i j : n}
    (hij : i ≠ j) {c : K} :
    Module.End.IsSemisimple (transvection i j c).mulVecLin ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  -- `transvection i j c - 1 = single i j c` is semisimple, and its square is zero.
  rw [← Module.End.isSemisimple_sub_algebraMap_iff (μ := 1), map_one, transvection, mulVecLin_add,
    mulVecLin_one, ← Module.End.one_eq_id, add_sub_cancel_left] at h
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple
    ⟨2, by rw [pow_two, Module.End.mul_eq_comp, ← mulVecLin_mul]; simp [hij.symm]⟩ h
  simpa using congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i

end Field

end Matrix
