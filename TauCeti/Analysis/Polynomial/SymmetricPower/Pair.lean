/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.SymmetricPower.Torus
import TauCeti.Data.Sym.Pair
import TauCeti.RingTheory.Polynomial.SymmetricPower.Pair

/-!
# The derivative of the elementary symmetric coordinates of a pair

Along two functions `a` and `b`, the derivative of the elementary symmetric coordinates
`(a b, -(a + b))` of the pair `a x ::ₛ b x ::ₛ .nil` is `a' (b, -1) + b' (a, -1)`
(`Sym.hasFDerivAt_coeffEquiv_pair`, and `Sym.hasDerivAt_coeffEquiv_pair` for curves). In particular
the coordinates are differentiable where `a` and `b` are (`Sym.differentiableAt_coeffEquiv_pair`).
If `a` and `b` are distinct at a parameter where `a` has nonzero derivative and `b` is continuous,
the pair is transverse there to the divisor `V_w` of the pairs containing the point `w` of `a`: the
monic polynomial of the pair, evaluated at `w`, has nonzero derivative
(`Sym.deriv_eval_toMonic_pair_ne_zero`).

For two curves in `ℂ`, the pairs with one point on each of them form a torus in `Sym² ℂ`. Its
tangent space at `{x, y}`, for the velocities `v` and `w`, is
`TauCeti.torusTangentSpace ![x, y] ![v, w]`, the real span of `v (y, -1)` and `w (x, -1)`
(`TauCeti.torusTangentSpace_pair`).

These are the cases of two points of the results of
`TauCeti.Analysis.Polynomial.SymmetricPower.Torus`.
-/

public section

open scoped Polynomial

namespace Sym

variable {𝕜 K : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField K] [IsAlgClosed K]
  [NormedAlgebra 𝕜 K]

/-- The derivative of the elementary symmetric coordinates of the pair `a x ::ₛ b x ::ₛ .nil`, for
two functions `a` and `b` with derivatives `a'` and `b'`, is `a' (b x, -1) + b' (a x, -1)`. -/
theorem hasFDerivAt_coeffEquiv_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {a b : E → K} {a' b' : E →L[𝕜] K} {x : E} (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun x ↦ coeffEquiv K 2 (a x ::ₛ b x ::ₛ .nil))
      (a'.smulRight ![b x, -1] + b'.smulRight ![a x, -1]) x := by
  have hab (y : E) : (fun i ↦ ![a, b] i y) = ![a y, b y] := by
    funext i
    fin_cases i <;> simp
  have h := hasFDerivAt_coeffEquiv_ofFn (x := ![a, b]) (x' := ![a', b'])
    (Fin.forall_fin_two.2 ⟨ha, hb⟩)
  simpa only [hab, ofFn_pair, Fin.sum_univ_two, TauCeti.rootDeriv_pair_zero,
    TauCeti.rootDeriv_pair_one, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The derivative of the elementary symmetric coordinates of the pair `a t ::ₛ b t ::ₛ .nil` along
two curves `a` and `b` with derivatives `a'` and `b'` is `a' (b t, -1) + b' (a t, -1)`. -/
theorem hasDerivAt_coeffEquiv_pair {a b : 𝕜 → K} {a' b' : K} {t : 𝕜} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t ↦ coeffEquiv K 2 (a t ::ₛ b t ::ₛ .nil))
      (a' • ![b t, -1] + b' • ![a t, -1]) t :=
  (hasFDerivAt_coeffEquiv_pair ha.hasFDerivAt hb.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

/-- The elementary symmetric coordinates of the pair `a x ::ₛ b x ::ₛ .nil` are differentiable where
the functions `a` and `b` are. -/
theorem differentiableAt_coeffEquiv_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {a b : E → K} {x : E} (ha : DifferentiableAt 𝕜 a x) (hb : DifferentiableAt 𝕜 b x) :
    DifferentiableAt 𝕜 (fun x ↦ coeffEquiv K 2 (a x ::ₛ b x ::ₛ .nil)) x :=
  (hasFDerivAt_coeffEquiv_pair ha.hasFDerivAt hb.hasFDerivAt).differentiableAt

omit [IsAlgClosed K] in
/-- **Two distinct sheets are transverse to `V_w`.** Let `a` and `b` be two curves which are
distinct at `t`, where `a` has a nonzero derivative and `b` is continuous. Then the monic polynomial
`(X - a) (X - b)` of the pair, evaluated at the point `a t`, has a nonzero derivative at `t`. -/
theorem deriv_eval_toMonic_pair_ne_zero {a b : 𝕜 → K} {t : 𝕜} (hne : a t ≠ b t)
    (ha : deriv a t ≠ 0) (hb : ContinuousAt b t) :
    deriv (fun s ↦ (toMonic (a s ::ₛ b s ::ₛ .nil) : K[X]).eval (a t)) t ≠ 0 := by
  have hd : HasDerivAt (fun s ↦ (toMonic (a s ::ₛ b s ::ₛ .nil) : K[X]).eval (a t))
      (-deriv a t * (a t - b t)) t := by
    have h := (differentiableAt_of_deriv_ne_zero ha).hasDerivAt.const_sub (a t)
    rw [hasDerivAt_iff_tendsto_slope] at h ⊢
    refine (h.mul (hb.tendsto.const_sub (a t) |>.mono_left nhdsWithin_le_nhds)).congr fun s ↦ ?_
    simp [slope_def_module]
  rw [hd.deriv]
  exact mul_ne_zero (neg_ne_zero.2 ha) (sub_ne_zero.2 hne)

end Sym

namespace TauCeti

/-- The tangent space at `{x, y}` of the torus of two curves with velocities `v` at `x` and `w` at
`y` is the real span of `v (y, -1)` and `w (x, -1)`. -/
theorem torusTangentSpace_pair (x y v w : ℂ) : torusTangentSpace ![x, y] ![v, w] =
    Submodule.span ℝ {v • ![y, -1], w • ![x, -1]} := by
  rw [torusTangentSpace_def]
  congr 1
  ext u
  simp [Fin.exists_fin_two, eq_comm]

end TauCeti
