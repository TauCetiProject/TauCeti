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
(`Sym.hasFDerivAt_coeffEquiv_pair`, and `Sym.hasDerivAt_coeffEquiv_pair` for curves). So two
distinct curves with nonzero derivatives are transverse to the divisor `V_w` of the pairs containing
one of their points `w`: the monic polynomial of the pair, evaluated at `w`, has nonzero derivative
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

/-- **Two distinct sheets are transverse to `V_w`.** Along two curves `q 0` and `q 1` which are
distinct at `t` and have nonzero derivatives there, the monic polynomial `(X - q 0) (X - q 1)` of
the pair, evaluated at a point `w` of the pair at `t`, has a nonzero derivative at `t`. -/
theorem deriv_eval_toMonic_pair_ne_zero {q : Fin 2 → 𝕜 → K} {t : 𝕜} {w : K}
    (hne : q 0 t ≠ q 1 t) (hq : ∀ i, DifferentiableAt 𝕜 (q i) t ∧ deriv (q i) t ≠ 0)
    (hw : w ∈ q 0 t ::ₛ q 1 t ::ₛ (.nil : Sym K 0)) :
    deriv (fun s ↦ (toMonic (q 0 s ::ₛ q 1 s ::ₛ .nil) : K[X]).eval w) t ≠ 0 := by
  have heval (s : 𝕜) : (toMonic (q 0 s ::ₛ q 1 s ::ₛ .nil) : K[X]).eval w =
      (w - q 0 s) * (w - q 1 s) := by
    rw [eval_toMonic_two, coeffEquiv_pair]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hd := ((hq 0).1.hasDerivAt.const_sub w).fun_mul ((hq 1).1.hasDerivAt.const_sub w)
  simp only [heval]
  rw [hd.deriv]
  simp only [mem_cons, notMem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · simpa [sub_eq_zero] using ⟨(hq 0).2, hne⟩
  · simpa [sub_eq_zero] using ⟨hne.symm, (hq 1).2⟩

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
