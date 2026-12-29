/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Gauss
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Shift

/-!
# The fractional (Beta) integral of the Gauss function on the cut plane

For `0 < Re d < Re c` and `z` in the cut plane `1 − z ∈ slitPlane`, the principal branch of the
regularized Gauss function satisfies (DLMF 15.6.8)

```text
𝐅(a, b; c; z) = Γ(c − d)⁻¹ ∫₀¹ 𝐅(a, b; d; z t) t^{d−1} (1 − t)^{c−d−1} dt,
```

with principal powers. For `t ∈ [0, 1]` the argument `z t` lies in the cut plane when `z` does.

## Main results

* `Complex.regularizedGaussHypergeometric_eq_integral_15_6_8`: DLMF 15.6.8.

## Implementation notes

This is Euler's integral for the generalized hypergeometric function
(`Complex.regularizedGeneralizedHypergeometric_eq_eulerIntegral`, DLMF 16.5.2) with the upper
parameter `d` and the lower parameter `c` added to `𝐅({a, b}; {d}; ·)`: the upper `d` then cancels
against the lower `d` up to the factor `Γ(d)⁻¹`
(`TauCeti.regularizedGeneralizedHypergeometric_cons_cons_self`), and `𝐅({a, b}; {c}; ·)` is the
Gauss function (`Complex.regularizedGeneralizedHypergeometric_pair_singleton`).

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 2.2.4, p. 68.
* NIST Digital Library of Mathematical Functions, equation 15.6.8,
  <https://dlmf.nist.gov/15.6.E8>.

The statement follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/PrincipalBetaTransform.lean`
(`regularizedGaussHypergeometric_eq_beta_integral`); the proof is new.
-/

public section

open TauCeti

namespace Complex

/-- **The fractional integral of the Gauss function** (DLMF 15.6.8): for `0 < Re d < Re c` and
`1 − z ∈ slitPlane`,
`𝐅(a, b; c; z) = Γ(c − d)⁻¹ ∫₀¹ 𝐅(a, b; d; z t) t^{d−1} (1 − t)^{c−d−1} dt`, for all `a`, `b`. -/
theorem regularizedGaussHypergeometric_eq_integral_15_6_8 (a b : ℂ) {c d z : ℂ} (hd : 0 < d.re)
    (hdc : d.re < c.re) (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z = (Gamma (c - d))⁻¹ *
      ∫ t in (0 : ℝ)..1, regularizedGaussHypergeometric a b d (z * t) * (t : ℂ) ^ (d - 1) *
        (1 - (t : ℂ)) ^ (c - d - 1) := by
  -- Euler's integral adds the upper parameter `d` and the lower parameter `c` to `𝐅({a, b}; {d})`
  have he := regularizedGeneralizedHypergeometric_eq_eulerIntegral (a₀ := d) (b₀ := c)
    (a := {a, b}) (b := {d}) (by simp) hd hdc (fun _ => hz)
  rw [show (c ::ₘ {d} : Multiset ℂ) = d ::ₘ {c} from Multiset.cons_swap c d 0,
    regularizedGeneralizedHypergeometric_cons_cons_self, mul_inv, mul_assoc] at he
  simp only [regularizedGeneralizedHypergeometric_pair_singleton] at he
  rw [mul_left_cancel₀ (inv_ne_zero (Gamma_ne_zero_of_re_pos hd)) he]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => (mul_rotate _ _ _).symm

end Complex
