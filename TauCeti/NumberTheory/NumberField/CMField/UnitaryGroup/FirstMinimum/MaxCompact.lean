/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Invariance of the height under the standard compact subgroup

Let `V = (J, x)` be a framed hermitian space of signs `s` over a CM field `E`, and let
`K = K_∞(s) × K₀` be the standard compact subgroup of `G(s)`
(`TauCeti.adelicUnitaryGroup.maxCompact`). Moving `V` by `k ∈ K` changes neither its lattice nor
the length of any rational vector. The lattice is unchanged because the finite component `k_f`
lies in `K₀ ⊆ GL_n(Ô)`
(`TauCeti.FramedHermitianSpace.lattice_smul_of_mem_integralAdelicUnitaryGroup`).
The lengths are unchanged because at every infinite place `w` the archimedean coordinates in the
frame `x` are those in the frame `x k` multiplied by the matrix of `k` at `w`, which is unitary for
the identity form when `k_∞ ∈ K_∞(s)`. Hence the first minimum is unchanged, and the height
`ht_V(g) = λ(V·g)⁻¹` is right invariant under `K`. Together with its left invariance under the
rational points `Γ_V` (`TauCeti.FramedHermitianSpace.height_rationalEmbedding_mul`), the height is
constant on every double coset `Γ_V g K`.

No hypothesis on the frame or on the Gram matrix is needed: the invariance holds for every space
with an adelic frame.

## Main results

* `TauCeti.FramedHermitianSpace.archCoordsAt_eq_archMatrixAt_mulVec`: the archimedean coordinates
  at `w` in the frame `x` are the matrix of `h` at `w` applied to those in the frame `x h`.
* `TauCeti.FramedHermitianSpace.vectorLength_smul_of_mem_maxCompact`: moving by `k` with
  `k_∞ ∈ K_∞(s)` preserves the length of every rational vector.
* `TauCeti.FramedHermitianSpace.vectorLength_le_mul_of_forall_norm_archCoordsAt_le`: lengths
  compare as the local archimedean coordinates do at every infinite place.
* `TauCeti.FramedHermitianSpace.vectorLength_le_mul_vectorLength_smul`: moving by `h` changes
  lengths by at most the operator norm of the archimedean matrices of `h`.
* `TauCeti.FramedHermitianSpace.vectorLength_mulVec_sub_le`: a rational point whose archimedean
  matrices are within `r` of the identity moves every rational vector by at most `r` times its
  length.
* `TauCeti.FramedHermitianSpace.firstMinimum_smul_of_mem_maxCompact`: moving by `k ∈ K` preserves
  the first minimum.
* `TauCeti.FramedHermitianSpace.height_mul_of_mem_maxCompact`: `ht_V(g k) = ht_V(g)` for `k ∈ K`.
* `TauCeti.FramedHermitianSpace.height_eq_of_mem_doubleCoset`: `ht_V` is constant on the double
  cosets `Γ_V g K`.

## References

The route of the formal proof of the short proof of the generalized Riemann hypothesis: the folder
`grh` of https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s)

/-- The local archimedean coordinates at `w` of a rational vector in `V` are the matrix of `h` at
`w` applied to its local coordinates in the moved space `V·h`. -/
theorem archCoordsAt_eq_archMatrixAt_mulVec (h : adelicUnitaryGroup E s) (w : InfinitePlace E)
    (y : ι → E) :
    V.archCoordsAt w y = WithLp.toLp 2
      (adelicUnitaryGroup.archMatrixAt w h *ᵥ ((MulOpposite.op h • V).archCoordsAt w y).ofLp) := by
  ext i
  rw [archCoordsAt_apply, V.archCoords_apply_eq_sum_mul_archCoords_smul h, PiLp.toLp_apply,
    mulVec_apply_eq_sum]
  simp only [adelicUnitaryGroup.archMatrixAt_apply, archCoordsAt_apply]

/-- Moving `V` by an element `k` whose infinite component lies in `K_∞(s)` preserves the norm of
the local archimedean coordinates at every infinite place, the matrix of `k` there being
unitary. -/
theorem norm_archCoordsAt_smul_of_mem_maxCompact {k : adelicUnitaryGroup E s}
    (hk : adelicUnitaryGroup.infinitePart E s k ∈ infiniteAdelicUnitaryGroup.maxCompact E s)
    (w : InfinitePlace E) (y : ι → E) :
    ‖(MulOpposite.op k • V).archCoordsAt w y‖ = ‖V.archCoordsAt w y‖ := by
  rw [V.archCoordsAt_eq_archMatrixAt_mulVec k w y, ← toEuclideanCLM_toLp, WithLp.toLp_ofLp,
    ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem toEuclideanCLM
      ((adelicUnitaryGroup.infinitePart_mem_maxCompact_iff k).1 hk w))]

/-- Moving `V` by an element whose infinite component lies in `K_∞(s)` preserves the length of
every rational vector. -/
@[simp]
theorem vectorLength_smul_of_mem_maxCompact {k : adelicUnitaryGroup E s}
    (hk : adelicUnitaryGroup.infinitePart E s k ∈ infiniteAdelicUnitaryGroup.maxCompact E s)
    (y : ι → E) :
    (MulOpposite.op k • V).vectorLength y = V.vectorLength y := by
  refine (sq_eq_sq₀ (vectorLength_nonneg _ y) (V.vectorLength_nonneg y)).1 ?_
  simp only [vectorLength_sq_eq_sum_norm_archCoordsAt_sq,
    V.norm_archCoordsAt_smul_of_mem_maxCompact hk]

/-- **Comparing lengths place by place.** If at every infinite place the local archimedean
coordinates of `a` in `V` have norm at most `r` times those of `b` in `V'`, then
`‖a‖_V ≤ r ‖b‖_{V'}`. -/
theorem vectorLength_le_mul_of_forall_norm_archCoordsAt_le {V' : FramedHermitianSpace E s}
    {a b : ι → E} {r : ℝ}
    (h : ∀ w : InfinitePlace E, ‖V.archCoordsAt w a‖ ≤ r * ‖V'.archCoordsAt w b‖) :
    V.vectorLength a ≤ r * V'.vectorLength b := by
  rcases le_or_gt 0 r with hr | hr
  · refine (pow_le_pow_iff_left₀ (V.vectorLength_nonneg a)
      (mul_nonneg hr (V'.vectorLength_nonneg b)) two_ne_zero).1 ?_
    rw [mul_pow, vectorLength_sq_eq_sum_norm_archCoordsAt_sq,
      vectorLength_sq_eq_sum_norm_archCoordsAt_sq, Finset.mul_sum]
    gcongr with w
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h w) 2
  · -- for `r < 0` all coordinates of `a` and `b` vanish
    have hb (w : InfinitePlace E) : ‖V'.archCoordsAt w b‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (h w)) hr) (norm_nonneg _)
    have ha (w : InfinitePlace E) : ‖V.archCoordsAt w a‖ = 0 :=
      le_antisymm ((h w).trans_eq (by rw [hb w, mul_zero])) (norm_nonneg _)
    have h_zero {W : FramedHermitianSpace E s} {y : ι → E}
        (hy : ∀ w : InfinitePlace E, ‖W.archCoordsAt w y‖ = 0) : W.vectorLength y = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by simp [vectorLength_sq_eq_sum_norm_archCoordsAt_sq, hy])
    rw [h_zero ha, h_zero hb, mul_zero]

open scoped Matrix.Norms.L2Operator in
/-- **Lengths under an archimedean move.** If the complex matrix of `h ∈ G(s)` has operator norm at
most `C` at every infinite place, then `‖y‖_V ≤ C ‖y‖_{V·h}` for every rational vector `y`. -/
theorem vectorLength_le_mul_vectorLength_smul (h : adelicUnitaryGroup E s) {C : ℝ}
    (hC : ∀ w, ‖adelicUnitaryGroup.archMatrixAt w h‖ ≤ C) (y : ι → E) :
    V.vectorLength y ≤ C * (MulOpposite.op h • V).vectorLength y := by
  refine V.vectorLength_le_mul_of_forall_norm_archCoordsAt_le fun w ↦ ?_
  rw [V.archCoordsAt_eq_archMatrixAt_mulVec h w y]
  exact (Matrix.l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _))

/-- At an infinite place `w`, the local archimedean coordinates of `γ y` are those of `y` multiplied
by the complex matrix of `V.rationalEmbedding γ` at `w`. -/
theorem archCoordsAt_mulVec (γ : unitaryGroupOf V.gram) (w : InfinitePlace E) (y : ι → E) :
    V.archCoordsAt w (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      WithLp.toLp 2 (adelicUnitaryGroup.archMatrixAt w (V.rationalEmbedding γ) *ᵥ
        (V.archCoordsAt w y).ofLp) := by
  rw [V.archCoordsAt_eq_archMatrixAt_mulVec (V.rationalEmbedding γ)]
  congr 3
  ext i
  simp only [archCoordsAt_apply, archCoords_smul_rationalEmbedding_mulVec]

open scoped Matrix.Norms.L2Operator in
/-- If the complex matrix of `V.rationalEmbedding γ` is within `r` of the identity at every infinite
place, then `γ` moves every vector by at most `r` times its length: `‖γ y - y‖ ≤ r ‖y‖`. -/
theorem vectorLength_mulVec_sub_le (γ : unitaryGroupOf V.gram) {r : ℝ}
    (hr : ∀ w : InfinitePlace E,
      ‖adelicUnitaryGroup.archMatrixAt w (V.rationalEmbedding γ) - 1‖ ≤ r) (y : ι → E) :
    V.vectorLength (((γ : GL ι E) : Matrix ι ι E) *ᵥ y - y) ≤ r * V.vectorLength y := by
  refine V.vectorLength_le_mul_of_forall_norm_archCoordsAt_le fun w ↦ ?_
  have h_eq : V.archCoordsAt w (((γ : GL ι E) : Matrix ι ι E) *ᵥ y - y) =
      WithLp.toLp 2 ((adelicUnitaryGroup.archMatrixAt w (V.rationalEmbedding γ) - 1) *ᵥ
        (V.archCoordsAt w y).ofLp) := by
    rw [archCoordsAt_sub, archCoordsAt_mulVec, sub_mulVec, one_mulVec, WithLp.toLp_sub,
      WithLp.toLp_ofLp]
  rw [h_eq]
  exact (Matrix.l2_opNorm_mulVec _ _).trans (by gcongr; exact hr w)

/-- **The standard compact subgroup preserves the first minimum**: `λ(V·k) = λ(V)` for `k` in
`K_∞(s) × K₀`. -/
@[simp]
theorem firstMinimum_smul_of_mem_maxCompact {k : adelicUnitaryGroup E s}
    (hk : k ∈ adelicUnitaryGroup.maxCompact E s) :
    (MulOpposite.op k • V).firstMinimum = V.firstMinimum := by
  rw [adelicUnitaryGroup.mem_maxCompact_iff] at hk
  have hlen : (MulOpposite.op k • V).vectorLength = V.vectorLength :=
    funext (V.vectorLength_smul_of_mem_maxCompact hk.1)
  rw [firstMinimum_def, firstMinimum_def, hlen,
    V.lattice_smul_of_mem_integralAdelicUnitaryGroup (MulOpposite.op k) hk.2]

/-- **The height is right invariant under the standard compact subgroup**: `ht_V(g k) = ht_V(g)`
for `k` in `K_∞(s) × K₀`. -/
@[simp]
theorem height_mul_of_mem_maxCompact (g : adelicUnitaryGroup E s) {k : adelicUnitaryGroup E s}
    (hk : k ∈ adelicUnitaryGroup.maxCompact E s) : V.height (g * k) = V.height g := by
  rw [height_def, height_def, MulOpposite.op_mul, mul_smul,
    (MulOpposite.op g • V).firstMinimum_smul_of_mem_maxCompact hk]

/-- **The height is constant on the double cosets `Γ_V g K`**, for `Γ_V` the rational points of
`V` and `K = K_∞(s) × K₀` the standard compact subgroup. -/
theorem height_eq_of_mem_doubleCoset {g g' : adelicUnitaryGroup E s}
    (hg' : g' ∈ DoubleCoset.doubleCoset g V.rationalPoints (adelicUnitaryGroup.maxCompact E s)) :
    V.height g' = V.height g := by
  obtain ⟨_, hγ, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg'
  rw [SetLike.mem_coe, rationalPoints_def, MonoidHom.mem_range] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  rw [V.height_mul_of_mem_maxCompact _ hk, height_rationalEmbedding_mul]

end FramedHermitianSpace

end TauCeti
