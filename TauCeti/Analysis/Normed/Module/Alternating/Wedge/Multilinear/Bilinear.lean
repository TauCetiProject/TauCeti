/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Pow

/-!
# Characteristic forms of a skew bilinear map

The curvature of a connection is often given at a point as a continuous bilinear map
`T : E →L[ℝ] E →L[ℝ] V` with `T v w = -T w v`, rather than as an alternating map in two arguments.
For a continuous `k`-linear map `f` on `V` this file defines the form `f(T ∧ ⋯ ∧ T)` of degree
`2 * k` (`ContinuousMultilinearMap.bilinearWedgePow`). It is the wedge
`ContinuousMultilinearMap.multilinearWedgePow` along `f` of `k` copies of the two-form
`(v, w) ↦ ½ (T v w - T w v)`, the skew part of `T`, which is `(v, w) ↦ T v w` when `T` is skew.
Taking the skew part makes the definition meaningful for every `T`, so it can be applied to a
curvature that is skew only almost everywhere.

For skew `T` the value on `(v₁, …, v_{2k})` is

`2⁻ᵏ ∑_σ sign σ • f(T(v_{σ(1)}, v_{σ(2)}), …, T(v_{σ(2k-1)}, v_{σ(2k)}))`

(`ContinuousMultilinearMap.bilinearWedgePow_apply`), and for `k = 2` and symmetric `f` it is
`2 (f(T(a, b), T(c, d)) - f(T(a, c), T(b, d)) + f(T(a, d), T(b, c)))` on `(a, b, c, d)`
(`ContinuousMultilinearMap.bilinearWedgePow_two_apply`).

## Main definitions

* `ContinuousMultilinearMap.bilinearWedgePow f T`: the form `f(T ∧ ⋯ ∧ T)`.

## Main results

* `ContinuousMultilinearMap.bilinearWedgePow_eq_multilinearWedgePow`: comparison with the wedge
  power of a two-form.
* `ContinuousMultilinearMap.norm_bilinearWedgePow_le`,
  `ContinuousMultilinearMap.norm_bilinearWedgePow_sub_le`: size and dependence on `T`.
* `ContinuousMultilinearMap.norm_bilinearWedgePow_apply_le`,
  `ContinuousMultilinearMap.norm_bilinearWedgePow_apply_sub_le`: the same bounds for the values on
  vectors of norm at most one.
* `ContinuousMultilinearMap.bilinearWedgePow_compL_comp`,
  `ContinuousMultilinearMap.bilinearWedgePow_compContinuousMultilinearMap`,
  `ContinuousMultilinearMap.compContinuousLinearMap_bilinearWedgePow`: naturality in the
  coefficients and in the vectors.
-/

public section

noncomputable section

open Equiv

namespace ContinuousMultilinearMap

variable {k : ℕ} {E E' V V' W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- **The characteristic form of a skew bilinear map**: the form `f(T ∧ ⋯ ∧ T)` of degree `2 * k`,
the wedge along the `k`-linear map `f` of `k` copies of the two-form `(v, w) ↦ T v w`. For a `T`
that is not skew, the skew part `(v, w) ↦ ½ (T v w - T w v)` is taken. -/
def bilinearWedgePow (f : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V) : E [⋀^Fin (2 * k)]→L[ℝ] W :=
  f.multilinearWedgePow
    ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E V T)

variable {f : V [×k]→L[ℝ] W} {T T' : E →L[ℝ] E →L[ℝ] V}

theorem bilinearWedgePow_def (f : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V) :
    f.bilinearWedgePow T = f.multilinearWedgePow
      ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E V T) :=
  (rfl)

/-- If `T` is a two-form `φ` read as a bilinear map, then `f(T ∧ ⋯ ∧ T) = f(φ ∧ ⋯ ∧ φ)`. -/
theorem bilinearWedgePow_eq_multilinearWedgePow (f : V [×k]→L[ℝ] W) {φ : E [⋀^Fin 2]→L[ℝ] V}
    (h : ∀ v w, φ ![v, w] = T v w) : f.bilinearWedgePow T = f.multilinearWedgePow φ := by
  rw [bilinearWedgePow_def]
  congr 1
  ext v
  have hT (v w : E) : T w v = -T v w := by
    rw [← h, ← h, ContinuousAlternatingMap.apply_vecCons_swap]
  rw [TauCeti.ContinuousAlternatingMap.inv_two_smul_alternatizeBilinCLM_apply_of_skew hT, ← h]
  exact congrArg φ (FinVec.etaExpand_eq v)

/-- **The form `f(T ∧ ⋯ ∧ T)` of a skew `T` as a sum over permutations.** The two arguments of the
`i`-th factor are those with indices `2 i` and `2 i + 1`. -/
theorem bilinearWedgePow_apply (f : V [×k]→L[ℝ] W) (hT : ∀ v w, T w v = -T v w)
    (v : Fin (2 * k) → E) :
    f.bilinearWedgePow T v = ((2 : ℝ) ^ k)⁻¹ •
      ∑ σ : Perm (Fin (2 * k)), Perm.sign σ • f fun i ↦
        T (v (σ (finCongr (mul_comm k 2) (finProdFinEquiv (i, 0)))))
          (v (σ (finCongr (mul_comm k 2) (finProdFinEquiv (i, 1))))) := by
  rw [bilinearWedgePow_def, multilinearWedgePow_apply, Nat.factorial_two, Nat.cast_ofNat]
  simp only [TauCeti.ContinuousAlternatingMap.inv_two_smul_alternatizeBilinCLM_apply_of_skew hT]

/-- For `k = 0`, the form `f(T ∧ ⋯ ∧ T)` of degree zero is the constant `f`. -/
@[simp]
theorem bilinearWedgePow_zero_apply (f : V [×0]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V)
    (v : Fin 0 → E) :
    DFunLike.coe (F := E [⋀^Fin 0]→L[ℝ] W) (f.bilinearWedgePow T) v = f 0 :=
  f.multilinearWedgePow_zero_apply _ v

/-- For `k = 1`, the form `f(T)` is `f` applied to the skew part of `T`. -/
@[simp]
theorem bilinearWedgePow_one_apply (f : V [×1]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V)
    (v : Fin (2 * 1) → E) :
    f.bilinearWedgePow T v = f fun _ ↦ (2⁻¹ : ℝ) • (T (v 0) (v 1) - T (v 1) (v 0)) := by
  rw [bilinearWedgePow_def, multilinearWedgePow_one_apply]
  simp only [_root_.smul_apply, TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
    Function.comp_apply, Fin.cast_eq_self]

/-- **The square of a skew bilinear map along a symmetric bilinear map**: `f(T ∧ T)` takes on
`(a, b, c, d)` the value `2 (f(T(a, b), T(c, d)) - f(T(a, c), T(b, d)) + f(T(a, d), T(b, c)))`. -/
theorem bilinearWedgePow_two_apply {f : V [×2]→L[ℝ] W} (hf : ∀ x y, f ![y, x] = f ![x, y])
    (hT : ∀ v w, T w v = -T v w) (a b c d : E) :
    f.bilinearWedgePow T ![a, b, c, d] =
      (2 : ℝ) • (f ![T a b, T c d] - f ![T a c, T b d] + f ![T a d, T b c]) := by
  rw [bilinearWedgePow_def, multilinearWedgePow_two_apply]
  simp only [TauCeti.ContinuousAlternatingMap.inv_two_smul_alternatizeBilinCLM_apply_of_skew hT,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hf (T a d) (T b c), hf (T a c) (T b d), hf (T a b) (T c d)]
  module

/-- **Norm bound**: `‖f(T ∧ ⋯ ∧ T)‖ ≤ (2k)! / 2ᵏ ‖f‖ ‖T‖ᵏ`. -/
theorem norm_bilinearWedgePow_le (f : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V) :
    ‖f.bilinearWedgePow T‖ ≤ (2 * k).factorial / 2 ^ k * ‖f‖ * ‖T‖ ^ k := by
  refine (f.norm_multilinearWedgePow_le _).trans ?_
  rw [Nat.factorial_two, Nat.cast_ofNat]
  gcongr
  exact TauCeti.ContinuousAlternatingMap.norm_inv_two_smul_alternatizeBilinCLM_apply_le T

/-- **Local Lipschitz bound**: `‖f(T ∧ ⋯ ∧ T) - f(T' ∧ ⋯ ∧ T')‖` is at most
`(2k)! / 2ᵏ ‖f‖ k max(‖T‖, ‖T'‖)ᵏ⁻¹ ‖T - T'‖`. -/
theorem norm_bilinearWedgePow_sub_le (f : V [×k]→L[ℝ] W) (T T' : E →L[ℝ] E →L[ℝ] V) :
    ‖f.bilinearWedgePow T - f.bilinearWedgePow T'‖ ≤
      (2 * k).factorial / 2 ^ k * ‖f‖ * (k * max ‖T‖ ‖T'‖ ^ (k - 1) * ‖T - T'‖) := by
  refine (f.norm_multilinearWedgePow_sub_le _ _).trans ?_
  rw [Nat.factorial_two, Nat.cast_ofNat, ← smul_sub, ← map_sub]
  gcongr
  · exact TauCeti.ContinuousAlternatingMap.norm_inv_two_smul_alternatizeBilinCLM_apply_le T
  · exact TauCeti.ContinuousAlternatingMap.norm_inv_two_smul_alternatizeBilinCLM_apply_le T'
  · exact TauCeti.ContinuousAlternatingMap.norm_inv_two_smul_alternatizeBilinCLM_apply_le (T - T')

/-- **Pointwise bound**: `‖f(T ∧ ⋯ ∧ T)(v)‖ ≤ (2k)! / 2ᵏ ‖f‖ ‖T‖ᵏ` for vectors `vᵢ` of norm at most
one, for example those of an orthonormal basis. -/
theorem norm_bilinearWedgePow_apply_le (f : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V)
    {v : Fin (2 * k) → E} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖f.bilinearWedgePow T v‖ ≤ (2 * k).factorial / 2 ^ k * ‖f‖ * ‖T‖ ^ k :=
  ((f.bilinearWedgePow T).toContinuousMultilinearMap.unit_le_opNorm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 hv)).trans (f.norm_bilinearWedgePow_le T)

/-- **Pointwise local Lipschitz bound**: `‖f(T ∧ ⋯ ∧ T)(v) - f(T' ∧ ⋯ ∧ T')(v)‖` is at most
`(2k)! / 2ᵏ ‖f‖ k (‖T‖ + ‖T'‖)ᵏ⁻¹ ‖T - T'‖` for vectors `vᵢ` of norm at most one. -/
theorem norm_bilinearWedgePow_apply_sub_le (f : V [×k]→L[ℝ] W) (T T' : E →L[ℝ] E →L[ℝ] V)
    {v : Fin (2 * k) → E} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖f.bilinearWedgePow T v - f.bilinearWedgePow T' v‖ ≤
      (2 * k).factorial / 2 ^ k * ‖f‖ * k * ((‖T‖ + ‖T'‖) ^ (k - 1) * ‖T - T'‖) := by
  have hmax : max ‖T‖ ‖T'‖ ≤ ‖T‖ + ‖T'‖ := max_le_add_of_nonneg (norm_nonneg T) (norm_nonneg T')
  refine (((f.bilinearWedgePow T - f.bilinearWedgePow T').toContinuousMultilinearMap.unit_le_opNorm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 hv)).trans
      (f.norm_bilinearWedgePow_sub_le T T')).trans ?_
  rw [mul_assoc _ (k : ℝ), mul_assoc (k : ℝ)]
  gcongr

/-- `f(T ∧ ⋯ ∧ T)` is continuous in `T`. -/
@[fun_prop]
theorem continuous_bilinearWedgePow (f : V [×k]→L[ℝ] W) :
    Continuous fun T : E →L[ℝ] E →L[ℝ] V ↦ f.bilinearWedgePow T :=
  f.continuous_multilinearWedgePow.comp
    ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E V).continuous

/-- `f(c T ∧ ⋯ ∧ c T) = cᵏ f(T ∧ ⋯ ∧ T)`. -/
@[simp]
theorem bilinearWedgePow_smul (f : V [×k]→L[ℝ] W) (c : ℝ) (T : E →L[ℝ] E →L[ℝ] V) :
    f.bilinearWedgePow (c • T) = c ^ k • f.bilinearWedgePow T := by
  rw [bilinearWedgePow_def, map_smul, smul_comm, multilinearWedgePow_smul, bilinearWedgePow_def]

/-- `f(0 ∧ ⋯ ∧ 0) = 0` for `k ≠ 0`. -/
@[simp]
theorem bilinearWedgePow_zero_right (f : V [×k]→L[ℝ] W) (hk : k ≠ 0) :
    f.bilinearWedgePow (0 : E →L[ℝ] E →L[ℝ] V) = 0 :=
  (f.bilinearWedgePow_eq_multilinearWedgePow (φ := 0) fun v w ↦ by simp).trans
    (f.multilinearWedgePow_zero_right hk)

/-- `f(T ∧ ⋯ ∧ T)` is additive in the multilinear map `f`. -/
@[simp]
theorem add_bilinearWedgePow (f f' : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V) :
    (f + f').bilinearWedgePow T = f.bilinearWedgePow T + f'.bilinearWedgePow T :=
  add_multilinearWedgePow f f' _

/-- `f(T ∧ ⋯ ∧ T)` is homogeneous in the multilinear map `f`. -/
@[simp]
theorem smul_bilinearWedgePow (c : ℝ) (f : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V) :
    (c • f).bilinearWedgePow T = c • f.bilinearWedgePow T :=
  smul_multilinearWedgePow c f _

/-- `f(T ∧ ⋯ ∧ T)` vanishes for `f = 0`, also in degree `k = 0`. -/
@[simp]
theorem zero_bilinearWedgePow (T : E →L[ℝ] E →L[ℝ] V) :
    (0 : V [×k]→L[ℝ] W).bilinearWedgePow T = 0 :=
  zero_multilinearWedgePow _

/-- `f(T ∧ ⋯ ∧ T)` changes sign with the multilinear map `f`. -/
@[simp]
theorem neg_bilinearWedgePow (f : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V) :
    (-f).bilinearWedgePow T = -f.bilinearWedgePow T :=
  neg_multilinearWedgePow f _

/-- `f(T ∧ ⋯ ∧ T)` is subtractive in the multilinear map `f`. -/
@[simp]
theorem sub_bilinearWedgePow (f f' : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V) :
    (f - f').bilinearWedgePow T = f.bilinearWedgePow T - f'.bilinearWedgePow T :=
  sub_multilinearWedgePow f f' _

/-- A continuous linear map `L` applied to the values of `T` moves onto the arguments of `f`:
`f(L T ∧ ⋯ ∧ L T) = (f ∘ (L, …, L))(T ∧ ⋯ ∧ T)`. -/
theorem bilinearWedgePow_compL_comp (f : V [×k]→L[ℝ] W) (L : V' →L[ℝ] V)
    (T : E →L[ℝ] E →L[ℝ] V') :
    f.bilinearWedgePow (ContinuousLinearMap.compL ℝ E V' V L ∘L T) =
      (f.compContinuousLinearMap fun _ ↦ L).bilinearWedgePow T := by
  rw [bilinearWedgePow_def, bilinearWedgePow_def,
    ← multilinearWedgePow_compContinuousAlternatingMap]
  congr 1
  ext v
  simp [smul_sub]

/-- Postcomposing `f` with a continuous linear map `g` postcomposes the form:
`(g ∘ f)(T ∧ ⋯ ∧ T) = g ∘ f(T ∧ ⋯ ∧ T)`. -/
@[simp]
theorem bilinearWedgePow_compContinuousMultilinearMap (g : W →L[ℝ] W') (f : V [×k]→L[ℝ] W)
    (T : E →L[ℝ] E →L[ℝ] V) :
    (g.compContinuousMultilinearMap f).bilinearWedgePow T =
      g.compContinuousAlternatingMap (f.bilinearWedgePow T) :=
  multilinearWedgePow_compContinuousMultilinearMap g f _

/-- `f(T ∧ ⋯ ∧ T)` commutes with pullback along a continuous linear map `ℓ`:
`ℓ^*(f(T ∧ ⋯ ∧ T)) = f(ℓ^*T ∧ ⋯ ∧ ℓ^*T)`. -/
@[simp]
theorem compContinuousLinearMap_bilinearWedgePow (f : V [×k]→L[ℝ] W) (T : E →L[ℝ] E →L[ℝ] V)
    (ℓ : E' →L[ℝ] E) :
    (f.bilinearWedgePow T).compContinuousLinearMap ℓ =
      f.bilinearWedgePow (T.bilinearComp ℓ ℓ) := by
  rw [bilinearWedgePow_def, bilinearWedgePow_def, compContinuousLinearMap_multilinearWedgePow]
  congr 1
  ext v
  simp

end ContinuousMultilinearMap
