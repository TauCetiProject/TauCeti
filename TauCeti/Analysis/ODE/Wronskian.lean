/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The Wronskian of a scalar second-order linear equation

For two solutions `φ`, `ψ` of the equation `f'' = q f` on a preconnected open subset of `ℝ` or
`ℂ`, with values in a normed commutative algebra and without a first-order term, the Wronskian
`ψ φ' - φ ψ'` has derivative `ψ q φ - φ q ψ = 0`, so it is constant. For the fundamental pair of
global solutions with `φ(a) = 0`, `φ'(a) = 1` and `ψ(a) = 1` it is identically one.

For an equation in Sturm–Liouville form `(p f')' + q f = 0`, written out as
`p f'' + p' f' + q f = 0`, again with values in a normed commutative algebra (for instance
complex-valued functions of a real variable), the product `p (f g' - f' g)` of `p` with the
Wronskian of two solutions has derivative `(q₁ - q₂) f g` when `f` solves the equation with `q₁`
and `g` with `q₂` (Lagrange's identity). For arbitrary twice differentiable `f` and `g` the
derivative is `f (p g')' - (p f')' g`. For a common `q` this is Abel's identity:
`p (f g' - f' g)` is constant on every open preconnected set where both solve the equation. Only
the values of `p'` and `q` at the points of the set enter, so no regularity of `q` is needed, and
`p` may vanish.

With a first-order term, Abel's identity holds pointwise over any nontrivially normed field: if
`f` and `g` satisfy `y'' + p y' + q y = 0` at a point `t`, the Wronskian `f g' - f' g` has
derivative `-p (f g' - f' g)` at `t`. For `P y'' + Q y' + R y = 0` at a point `t`, where the
scalars `P`, `Q`, `R` are the coefficients evaluated at `t` and `P ≠ 0`, this gives
`-(Q / P) (f g' - f' g)`.

## Main results

* `DifferentiableAt.wronskian_mul_left`: multiplying both functions by the same differentiable
  factor multiplies their Wronskian by its square.
* `DifferentiableAt.eq_and_eq_of_wronskian_ne_zero`: coefficient uniqueness for constant
  linear combinations agreeing near a point with nonzero Wronskian.
* `TauCeti.wronskian_eq_of_hasDerivAt`: the Wronskian of two solutions of `f'' = q f` on a
  preconnected open set is constant.
* `TauCeti.wronskian_eq_of_iteratedDeriv_eq_mul`: the same for `C²` solutions, with the equation
  written with `iteratedDeriv 2` and the Wronskian with `deriv`.
* `TauCeti.wronskian_mul_eq_add_of_hasDerivAt`,
  `TauCeti.wronskian_mul_eq_add_of_iteratedDeriv_eq_mul`: for three solutions,
  `𝒲{g, h} f = 𝒲{f, h} g + 𝒲{g, f} h` with the Wronskians `𝒲{u, w} = u w' - u' w` taken at any one
  point, for derivatives given by functions and for `C²` solutions.
* `TauCeti.exists_eqOn_of_wronskian_ne_zero`,
  `TauCeti.exists_eqOn_of_deriv_deriv_eq_mul_of_wronskian_ne_zero`: two solutions with nonzero
  Wronskian span all solutions, for derivatives given by functions and for a solution of the
  equation written with `deriv`.
* `TauCeti.wronskian_eq_one_of_hasDerivAt`: the Wronskian of the fundamental pair is one.
* `TauCeti.wronskian_eq_of_deriv_deriv_eq_mul_of_mem_Icc`: for functions `C²` on `(a, b)`,
  continuous on `[a, b]` together with their derivatives, that solve `f'' = q f` on `(a, b)`, the
  Wronskian is constant on the closed interval `[a, b]`.
* `TauCeti.eqOn_of_fundamental_pair`, `TauCeti.eqOn_deriv_of_fundamental_pair`: such a solution
  is `φ a c + φ' a s` on `[a, b]`, with Cauchy data at the endpoint `a`, for a fundamental pair
  `c`, `s` of such solutions with data `(1, 0)` and `(0, 1)` at `a`; its derivative is
  `φ a c' + φ' a s'` there.
* `HasDerivAt.mul_wronskian`: Lagrange's identity `(p (f g' - f' g))' = f (p g')' - (p f')' g` at a
  point, for arbitrary twice differentiable `f` and `g`.
* `TauCeti.hasDerivAt_mul_wronskian_of_sturmLiouville`: Lagrange's identity
  `(p (f g' - f' g))' = (q₁ - q₂) f g` for the expanded Sturm–Liouville equation.
* `TauCeti.mul_wronskian_eq_of_sturmLiouville`: Abel's identity, `p (f g' - f' g)` is constant on
  an open preconnected set.
* `TauCeti.wronskian_ne_zero_of_sturmLiouville`: if `p (f g' - f' g)` is nonzero at one point of
  such a set, the Wronskian `f g' - f' g` vanishes nowhere on it.
* `HasDerivAt.wronskian_of_secondOrderLinearEquation`: Abel's identity at a point, for
  `y'' + p y' + q y = 0`.
* `DifferentiableAt.hasDerivAt_wronskian_of_secondOrderLinearEquation`: Abel's identity at a
  point `t` for `P y'' + Q y' + R y = 0` with scalar coefficients `P ≠ 0`, `Q`, `R` (the
  coefficients evaluated at `t`), written with `deriv`.

## References

* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §3.7 (Abel's identity)
  and Ch. 5 (Sturm–Liouville equations and Lagrange's identity).
-/

public section

open Set Topology

namespace TauCeti

/-- Multiplying both functions by a common differentiable factor multiplies their Wronskian
by the square of that factor. -/
theorem _root_.DifferentiableAt.wronskian_mul_left {𝕜 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {h f g : 𝕜 → 𝔸} {z : 𝕜}
    (hh : DifferentiableAt 𝕜 h z) (hf : DifferentiableAt 𝕜 f z) (hg : DifferentiableAt 𝕜 g z) :
    h z * f z * deriv (fun w => h w * g w) z - deriv (fun w => h w * f w) z * (h z * g z) =
      h z ^ 2 * (f z * deriv g z - deriv f z * g z) := by
  rw [deriv_fun_mul hh hg, deriv_fun_mul hh hf]
  ring

/-- Two constant linear combinations of functions differentiable at a point with nonzero
Wronskian have the same coefficients if they agree near that point. -/
theorem _root_.DifferentiableAt.eq_and_eq_of_wronskian_ne_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {u v : 𝕜 → 𝕜} {z a b c d : 𝕜}
    (hu : DifferentiableAt 𝕜 u z) (hv : DifferentiableAt 𝕜 v z)
    (hW : u z * deriv v z - deriv u z * v z ≠ 0)
    (h : (fun x ↦ a * u x + b * v x) =ᶠ[𝓝 z] fun x ↦ c * u x + d * v x) :
    a = c ∧ b = d := by
  have hd : a * deriv u z + b * deriv v z = c * deriv u z + d * deriv v z :=
    ((hu.hasDerivAt.const_mul a).add (hv.hasDerivAt.const_mul b)).unique
      (((hu.hasDerivAt.const_mul c).add (hv.hasDerivAt.const_mul d)).congr_of_eventuallyEq h)
  have hdet : Matrix.det !![u z, v z; deriv u z, deriv v z] ≠ 0 := by
    simpa only [Matrix.det_fin_two_of, mul_comm (v z)] using hW
  have heq : (![a, b] : Fin 2 → 𝕜) = ![c, d] :=
    Matrix.mulVec_injective_of_det_ne_zero hdet (by
      ext i
      fin_cases i
      · simpa [Matrix.mulVec, Fin.sum_univ_two, mul_comm] using h.eq_of_nhds
      · simpa [Matrix.mulVec, Fin.sum_univ_two, mul_comm] using hd)
  exact ⟨congrFun heq 0, congrFun heq 1⟩

variable {𝕜 : Type*}

section FirstOrderTerm

variable [NontriviallyNormedField 𝕜]

/-- **Abel's identity** at a point: if `f` and `g` have derivatives `f'`, `g'` at `t`, these have
derivatives `f''`, `g''` at `t`, and both satisfy `y'' + p y' + q y = 0` at `t`, then the
Wronskian `f g' - f' g` has derivative `-p (f g' - f' g)` at `t`. -/
theorem _root_.HasDerivAt.wronskian_of_secondOrderLinearEquation {f f' g g' : 𝕜 → 𝕜}
    {f'' g'' p q t : 𝕜}
    (hf : HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' t)
    (hg : HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g'' t)
    (hfe : f'' + p * f' t + q * f t = 0) (hge : g'' + p * g' t + q * g t = 0) :
    HasDerivAt (fun s ↦ f s * g' s - f' s * g s) (-p * (f t * g' t - f' t * g t)) t :=
  ((hf.mul hg').sub (hf'.mul hg)).congr_deriv (by linear_combination f t * hge - g t * hfe)

/-- **Abel's identity** at a point `t` for the equation `P y'' + Q y' + R y = 0`, where the
scalars `P`, `Q`, `R` are the coefficients evaluated at `t` and the leading one is `P ≠ 0`: if
`f`, `g`, `f'` and `g'` are differentiable at `t` and `f`, `g` satisfy the equation at `t`, then
the Wronskian `f g' - f' g` has derivative `-(Q / P) (f g' - f' g)` at `t`. -/
theorem _root_.DifferentiableAt.hasDerivAt_wronskian_of_secondOrderLinearEquation {f g : 𝕜 → 𝕜}
    {P Q R t : 𝕜} (hP : P ≠ 0)
    (hf : DifferentiableAt 𝕜 f t) (hdf : DifferentiableAt 𝕜 (deriv f) t)
    (hg : DifferentiableAt 𝕜 g t) (hdg : DifferentiableAt 𝕜 (deriv g) t)
    (hfe : P * deriv (deriv f) t + Q * deriv f t + R * f t = 0)
    (hge : P * deriv (deriv g) t + Q * deriv g t + R * g t = 0) :
    HasDerivAt (fun s ↦ f s * deriv g s - deriv f s * g s)
      (-(Q / P) * (f t * deriv g t - deriv f t * g t)) t := by
  -- Divided by `P`, the equation is `y'' + p y' + q y = 0`.
  refine hf.hasDerivAt.wronskian_of_secondOrderLinearEquation (q := R / P) hdf.hasDerivAt
    hg.hasDerivAt hdg.hasDerivAt ?_ ?_
  · field_simp
    linear_combination hfe
  · field_simp
    linear_combination hge

end FirstOrderTerm

section RCLike

variable {𝔸 : Type*} [RCLike 𝕜] [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
  {q φ φ' ψ ψ' u w f g h : 𝕜 → 𝔸} {s : Set 𝕜}

/-- The Wronskian `ψ φ' - φ ψ'` of two solutions of `f'' = q f` on a preconnected open set `s`
of `ℝ` or `ℂ` is constant on `s`. -/
theorem wronskian_eq_of_hasDerivAt (hs : IsOpen s) (hs' : IsPreconnected s)
    (hφ : ∀ t ∈ s, HasDerivAt φ (φ' t) t) (hφ' : ∀ t ∈ s, HasDerivAt φ' (q t * φ t) t)
    (hψ : ∀ t ∈ s, HasDerivAt ψ (ψ' t) t) (hψ' : ∀ t ∈ s, HasDerivAt ψ' (q t * ψ t) t)
    {t a : 𝕜} (ht : t ∈ s) (ha : a ∈ s) :
    ψ t * φ' t - φ t * ψ' t = ψ a * φ' a - φ a * ψ' a := by
  have hderiv (r : 𝕜) (hr : r ∈ s) : HasDerivAt (fun r ↦ ψ r * φ' r - φ r * ψ' r) 0 r :=
    (((hψ r hr).mul (hφ' r hr)).sub ((hφ r hr).mul (hψ' r hr))).congr_deriv (by ring)
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hderiv r hr).deriv) ht ha

/-- **Three solutions of `w'' = q w`**, with derivatives given by functions: for solutions `f`, `g`,
`h` on a preconnected open set `s`, and `x, y ∈ s`,
`𝒲{g, h}(y) f(x) = 𝒲{f, h}(y) g(x) + 𝒲{g, f}(y) h(x)`, where `𝒲{u, w} = u w' - u' w`. -/
theorem wronskian_mul_eq_add_of_hasDerivAt {f' g' h' : 𝕜 → 𝔸} (hs : IsOpen s)
    (hs' : IsPreconnected s)
    (hf : ∀ t ∈ s, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ s, HasDerivAt f' (q t * f t) t)
    (hg : ∀ t ∈ s, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ s, HasDerivAt g' (q t * g t) t)
    (hh : ∀ t ∈ s, HasDerivAt h (h' t) t) (hh' : ∀ t ∈ s, HasDerivAt h' (q t * h t) t)
    {x y : 𝕜} (hx : x ∈ s) (hy : y ∈ s) :
    (g y * h' y - g' y * h y) * f x =
      (f y * h' y - f' y * h y) * g x + (g y * f' y - g' y * f y) * h x := by
  linear_combination -(f x) * wronskian_eq_of_hasDerivAt hs hs' hh hh' hg hg' hx hy +
    g x * wronskian_eq_of_hasDerivAt hs hs' hh hh' hf hf' hx hy +
    h x * wronskian_eq_of_hasDerivAt hs hs' hf hf' hg hg' hx hy

/-- **Two solutions of `w'' = q w` with nonzero Wronskian span all solutions**, on a preconnected
open set and with values in a normed field. The Wronskian is constant, so it is enough that it is
nonzero at one point. -/
theorem exists_eqOn_of_wronskian_ne_zero {F : Type*} [NormedField F] [NormedAlgebra 𝕜 F]
    {q f f' g g' h h' : 𝕜 → F} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hf : ∀ t ∈ s, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ s, HasDerivAt f' (q t * f t) t)
    (hg : ∀ t ∈ s, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ s, HasDerivAt g' (q t * g t) t)
    (hh : ∀ t ∈ s, HasDerivAt h (h' t) t) (hh' : ∀ t ∈ s, HasDerivAt h' (q t * h t) t)
    {a : 𝕜} (ha : a ∈ s) (hW : g a * h' a - g' a * h a ≠ 0) :
    ∃ A B : F, EqOn f (fun x ↦ A * g x + B * h x) s := by
  refine ⟨(f a * h' a - f' a * h a) / (g a * h' a - g' a * h a),
    (g a * f' a - g' a * f a) / (g a * h' a - g' a * h a), fun x hx ↦ ?_⟩
  dsimp only
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hW, mul_comm]
  exact wronskian_mul_eq_add_of_hasDerivAt hs hs' hf hf' hg hg' hh hh' hx ha

/-- **Two solutions of `w'' = q w` with nonzero Wronskian span all solutions**, for a solution `f`
of the equation written with `deriv`. Only differentiability of `f` and `deriv f` on the set is
assumed, and no regularity of `q`. -/
theorem exists_eqOn_of_deriv_deriv_eq_mul_of_wronskian_ne_zero {F : Type*} [NormedField F]
    [NormedAlgebra 𝕜 F] {q f g g' h h' : 𝕜 → F} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hf : DifferentiableOn 𝕜 f s) (hf' : DifferentiableOn 𝕜 (deriv f) s)
    (hfq : ∀ t ∈ s, deriv (deriv f) t = q t * f t)
    (hg : ∀ t ∈ s, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ s, HasDerivAt g' (q t * g t) t)
    (hh : ∀ t ∈ s, HasDerivAt h (h' t) t) (hh' : ∀ t ∈ s, HasDerivAt h' (q t * h t) t)
    {a : 𝕜} (ha : a ∈ s) (hW : g a * h' a - g' a * h a ≠ 0) :
    ∃ A B : F, EqOn f (fun x ↦ A * g x + B * h x) s :=
  exists_eqOn_of_wronskian_ne_zero hs hs'
    (fun _ ht ↦ (hf.differentiableAt (hs.mem_nhds ht)).hasDerivAt)
    (fun t ht ↦ hfq t ht ▸ (hf'.differentiableAt (hs.mem_nhds ht)).hasDerivAt)
    hg hg' hh hh' ha hW

/-- **The Wronskian of `C²` solutions is constant.** For two solutions `u`, `w` of `w'' = q w`,
`C²` on a preconnected open set `s`, the Wronskian `u w' - u' w` takes the same value at any two
points of `s`. No continuity of `q` is needed. -/
theorem wronskian_eq_of_iteratedDeriv_eq_mul (hs : IsOpen s) (hs' : IsPreconnected s)
    (hu : ContDiffOn 𝕜 2 u s) (huq : ∀ x ∈ s, iteratedDeriv 2 u x = q x * u x)
    (hw : ContDiffOn 𝕜 2 w s) (hwq : ∀ x ∈ s, iteratedDeriv 2 w x = q x * w x) {x y : 𝕜}
    (hx : x ∈ s) (hy : y ∈ s) :
    u x * deriv w x - deriv u x * w x = u y * deriv w y - deriv u y * w y := by
  rw [mul_comm (deriv u x), mul_comm (deriv u y)]
  exact wronskian_eq_of_hasDerivAt hs hs' (fun t ht ↦ (hw.hasDerivAt_and_hasDerivAt_deriv hs ht).1)
    (fun t ht ↦ hwq t ht ▸ (hw.hasDerivAt_and_hasDerivAt_deriv hs ht).2)
    (fun t ht ↦ (hu.hasDerivAt_and_hasDerivAt_deriv hs ht).1)
    (fun t ht ↦ huq t ht ▸ (hu.hasDerivAt_and_hasDerivAt_deriv hs ht).2) hx hy

/-- **Three solutions are linearly dependent, with Wronskians as coefficients.** For three solutions
`f`, `g`, `h` of `w'' = q w`, `C²` on a preconnected open set `s`, and `x, y ∈ s`,
`𝒲{g, h}(y) f(x) = 𝒲{f, h}(y) g(x) + 𝒲{g, f}(y) h(x)`, where `𝒲{u, w} = u w' - u' w`. -/
theorem wronskian_mul_eq_add_of_iteratedDeriv_eq_mul (hs : IsOpen s) (hs' : IsPreconnected s)
    (hf : ContDiffOn 𝕜 2 f s) (hfq : ∀ x ∈ s, iteratedDeriv 2 f x = q x * f x)
    (hg : ContDiffOn 𝕜 2 g s) (hgq : ∀ x ∈ s, iteratedDeriv 2 g x = q x * g x)
    (hh : ContDiffOn 𝕜 2 h s) (hhq : ∀ x ∈ s, iteratedDeriv 2 h x = q x * h x) {x y : 𝕜}
    (hx : x ∈ s) (hy : y ∈ s) :
    (g y * deriv h y - deriv g y * h y) * f x =
      (f y * deriv h y - deriv f y * h y) * g x + (g y * deriv f y - deriv g y * f y) * h x :=
  wronskian_mul_eq_add_of_hasDerivAt hs hs'
    (fun _ ht ↦ (hf.hasDerivAt_and_hasDerivAt_deriv hs ht).1)
    (fun t ht ↦ hfq t ht ▸ (hf.hasDerivAt_and_hasDerivAt_deriv hs ht).2)
    (fun _ ht ↦ (hg.hasDerivAt_and_hasDerivAt_deriv hs ht).1)
    (fun t ht ↦ hgq t ht ▸ (hg.hasDerivAt_and_hasDerivAt_deriv hs ht).2)
    (fun _ ht ↦ (hh.hasDerivAt_and_hasDerivAt_deriv hs ht).1)
    (fun t ht ↦ hhq t ht ▸ (hh.hasDerivAt_and_hasDerivAt_deriv hs ht).2) hx hy

/-- The Wronskian `ψ φ' - φ ψ'` of the fundamental pair of solutions of `f'' = q f` at `a`, with
`φ(a) = 0`, `φ'(a) = 1` and `ψ(a) = 1`, is identically one. The value `ψ'(a)` is irrelevant,
since it is multiplied by `φ(a) = 0`. -/
theorem wronskian_eq_one_of_hasDerivAt {a : 𝕜}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (q t * φ t) t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : ∀ t, HasDerivAt ψ' (q t * ψ t) t)
    (hφa : φ a = 0) (hφ'a : φ' a = 1) (hψa : ψ a = 1) (t : 𝕜) :
    ψ t * φ' t - φ t * ψ' t = 1 := by
  rw [wronskian_eq_of_hasDerivAt isOpen_univ isPreconnected_univ (fun t _ ↦ hφ t)
    (fun t _ ↦ hφ' t) (fun t _ ↦ hψ t) (fun t _ ↦ hψ' t) (mem_univ t) (mem_univ a), hφa, hφ'a,
    hψa]
  ring

end RCLike

section Interval

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] {a b : ℝ} {q c s φ f g : ℝ → 𝔸}

/-- **The Wronskian on a closed interval.** For two functions `f`, `g` that are `C²` on `(a, b)`,
continuous on `[a, b]` together with their derivatives, and that solve `φ'' = q φ` on `(a, b)`, the
Wronskian `f g' - f' g` is constant on `[a, b]`: it is continuous on `[a, b]`, and its derivative
vanishes on `(a, b)`. -/
theorem wronskian_eq_of_deriv_deriv_eq_mul_of_mem_Icc (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hf₀ : ContinuousOn f (Icc a b)) (hf₁ : ContinuousOn (deriv f) (Icc a b))
    (hg : ContDiffOn ℝ 2 g (Ioo a b)) (hg₀ : ContinuousOn g (Icc a b))
    (hg₁ : ContinuousOn (deriv g) (Icc a b))
    (hfq : ∀ θ ∈ Ioo a b, deriv (deriv f) θ = q θ * f θ)
    (hgq : ∀ θ ∈ Ioo a b, deriv (deriv g) θ = q θ * g θ) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    f θ * deriv g θ - deriv f θ * g θ = f a * deriv g a - deriv f a * g a := by
  refine eqOn_const_Icc_of_hasDerivAt_zero (f := fun t ↦ f t * deriv g t - deriv f t * g t)
    ((hf₀.mul hg₁).sub (hf₁.mul hg₀)) (fun t ht ↦ ?_) hθ
  obtain ⟨hf', hf''⟩ := hf.hasDerivAt_and_hasDerivAt_deriv isOpen_Ioo ht
  obtain ⟨hg', hg''⟩ := hg.hasDerivAt_and_hasDerivAt_deriv isOpen_Ioo ht
  refine ((hf'.mul hg'').sub (hf''.mul hg')).congr_deriv ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hfq t ht,
    hgq t ht]
  ring

/-- The two identities of `TauCeti.eqOn_of_fundamental_pair` and
`TauCeti.eqOn_deriv_of_fundamental_pair` at one point, proved together. -/
private lemma eq_and_deriv_eq_of_fundamental_pair (hc : ContDiffOn ℝ 2 c (Ioo a b))
    (hc₀ : ContinuousOn c (Icc a b)) (hc₁ : ContinuousOn (deriv c) (Icc a b))
    (hs : ContDiffOn ℝ 2 s (Ioo a b)) (hs₀ : ContinuousOn s (Icc a b))
    (hs₁ : ContinuousOn (deriv s) (Icc a b)) (hφ : ContDiffOn ℝ 2 φ (Ioo a b))
    (hφ₀ : ContinuousOn φ (Icc a b)) (hφ₁ : ContinuousOn (deriv φ) (Icc a b))
    (hcq : ∀ θ ∈ Ioo a b, deriv (deriv c) θ = q θ * c θ)
    (hsq : ∀ θ ∈ Ioo a b, deriv (deriv s) θ = q θ * s θ)
    (hφq : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ = q θ * φ θ)
    (hc0 : c a = 1) (hc1 : deriv c a = 0) (hs0 : s a = 0) (hs1 : deriv s a = 1) {θ : ℝ}
    (hθ : θ ∈ Icc a b) :
    φ θ = φ a * c θ + deriv φ a * s θ ∧
      deriv φ θ = φ a * deriv c θ + deriv φ a * deriv s θ := by
  have e1 := wronskian_eq_of_deriv_deriv_eq_mul_of_mem_Icc hc hc₀ hc₁ hs hs₀ hs₁ hcq hsq hθ
  have e2 := wronskian_eq_of_deriv_deriv_eq_mul_of_mem_Icc hφ hφ₀ hφ₁ hs hs₀ hs₁ hφq hsq hθ
  have e3 := wronskian_eq_of_deriv_deriv_eq_mul_of_mem_Icc hφ hφ₀ hφ₁ hc hc₀ hc₁ hφq hcq hθ
  rw [hc0, hc1, hs0, hs1] at e1
  rw [hs0, hs1] at e2
  rw [hc0, hc1] at e3
  constructor
  · linear_combination (-φ θ) * e1 + c θ * e2 - s θ * e3
  · linear_combination (-deriv φ θ) * e1 + deriv c θ * e2 - deriv s θ * e3

/-- **Solutions through a fundamental pair.** Let `c`, `s` be functions that are `C²` on `(a, b)`,
continuous on `[a, b]` together with their derivatives, solve `φ'' = q φ` on `(a, b)` and have
Cauchy data `(1, 0)` and `(0, 1)` at `a`. Every function `φ` with the same regularity that solves
the equation on `(a, b)` equals `φ a c + φ' a s` on `[a, b]`. -/
theorem eqOn_of_fundamental_pair (hc : ContDiffOn ℝ 2 c (Ioo a b))
    (hc₀ : ContinuousOn c (Icc a b)) (hc₁ : ContinuousOn (deriv c) (Icc a b))
    (hs : ContDiffOn ℝ 2 s (Ioo a b)) (hs₀ : ContinuousOn s (Icc a b))
    (hs₁ : ContinuousOn (deriv s) (Icc a b)) (hφ : ContDiffOn ℝ 2 φ (Ioo a b))
    (hφ₀ : ContinuousOn φ (Icc a b)) (hφ₁ : ContinuousOn (deriv φ) (Icc a b))
    (hcq : ∀ θ ∈ Ioo a b, deriv (deriv c) θ = q θ * c θ)
    (hsq : ∀ θ ∈ Ioo a b, deriv (deriv s) θ = q θ * s θ)
    (hφq : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ = q θ * φ θ)
    (hc0 : c a = 1) (hc1 : deriv c a = 0) (hs0 : s a = 0) (hs1 : deriv s a = 1) :
    EqOn φ (fun θ ↦ φ a * c θ + deriv φ a * s θ) (Icc a b) := fun _ hθ ↦
  (eq_and_deriv_eq_of_fundamental_pair hc hc₀ hc₁ hs hs₀ hs₁ hφ hφ₀ hφ₁ hcq hsq hφq
    hc0 hc1 hs0 hs1 hθ).1

/-- **Derivatives of solutions through a fundamental pair.** Let `c`, `s` be functions that are
`C²` on `(a, b)`, continuous on `[a, b]` together with their derivatives, solve `φ'' = q φ` on
`(a, b)` and have Cauchy data `(1, 0)` and `(0, 1)` at `a`. Every function `φ` with the same
regularity that solves the equation on `(a, b)` has `φ' = φ a c' + φ' a s'` on `[a, b]`. -/
theorem eqOn_deriv_of_fundamental_pair (hc : ContDiffOn ℝ 2 c (Ioo a b))
    (hc₀ : ContinuousOn c (Icc a b)) (hc₁ : ContinuousOn (deriv c) (Icc a b))
    (hs : ContDiffOn ℝ 2 s (Ioo a b)) (hs₀ : ContinuousOn s (Icc a b))
    (hs₁ : ContinuousOn (deriv s) (Icc a b)) (hφ : ContDiffOn ℝ 2 φ (Ioo a b))
    (hφ₀ : ContinuousOn φ (Icc a b)) (hφ₁ : ContinuousOn (deriv φ) (Icc a b))
    (hcq : ∀ θ ∈ Ioo a b, deriv (deriv c) θ = q θ * c θ)
    (hsq : ∀ θ ∈ Ioo a b, deriv (deriv s) θ = q θ * s θ)
    (hφq : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ = q θ * φ θ)
    (hc0 : c a = 1) (hc1 : deriv c a = 0) (hs0 : s a = 0) (hs1 : deriv s a = 1) :
    EqOn (deriv φ) (fun θ ↦ φ a * deriv c θ + deriv φ a * deriv s θ) (Icc a b) := fun _ hθ ↦
  (eq_and_deriv_eq_of_fundamental_pair hc hc₀ hc₁ hs hs₀ hs₁ hφ hφ₀ hφ₁ hcq hsq hφq
    hc0 hc1 hs0 hs1 hθ).2

end Interval

section SturmLiouville

variable {𝔸 : Type*} {p f g : 𝕜 → 𝔸}

/-- **Lagrange's identity** at a point `z`, for functions with values in a normed commutative
algebra: `p (f g' - f' g)` has derivative `f (p g'' + p' g') - (p f'' + p' f') g` at `z`. No
differential equation is assumed, and `f'` and `g'` need to be the derivatives of `f` and `g` only
at `z`. -/
theorem _root_.HasDerivAt.mul_wronskian [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {f' g' : 𝕜 → 𝔸} {p' f'' g'' : 𝔸} {z : 𝕜}
    (hp : HasDerivAt p p' z) (hf : HasDerivAt f (f' z) z) (hf' : HasDerivAt f' f'' z)
    (hg : HasDerivAt g (g' z) z) (hg' : HasDerivAt g' g'' z) :
    HasDerivAt (fun x ↦ p x * (f x * g' x - f' x * g x))
      (f z * (p z * g'' + p' * g' z) - (p z * f'' + p' * f' z) * g z) z :=
  (hp.fun_mul ((hf.fun_mul hg').fun_sub (hf'.fun_mul hg))).congr_deriv (by ring)

/-- Lagrange's identity for two Sturm–Liouville equations at a point, with the
first derivatives given as functions and the second derivatives as values. -/
theorem _root_.HasDerivAt.mul_wronskian_of_eq [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {f' g' : 𝕜 → 𝔸} {p' f'' g'' q₁ q₂ : 𝔸} {z : 𝕜}
    (hp : HasDerivAt p p' z) (hf : HasDerivAt f (f' z) z) (hf' : HasDerivAt f' f'' z)
    (hg : HasDerivAt g (g' z) z) (hg' : HasDerivAt g' g'' z)
    (hfq : p z * f'' + p' * f' z + q₁ * f z = 0)
    (hgq : p z * g'' + p' * g' z + q₂ * g z = 0) :
    HasDerivAt (fun x ↦ p x * (f x * g' x - f' x * g x)) ((q₁ - q₂) * f z * g z) z :=
  (hp.mul_wronskian hf hf' hg hg').congr_deriv (by linear_combination f z * hgq - g z * hfq)

/-- **Lagrange's identity** for the Sturm–Liouville equation `(p f')' + q f = 0`, written out as
`p f'' + p' f' + q f = 0`, for functions with values in a normed commutative algebra. If `f`
solves it at `z` with `q = q₁` and `g` with `q = q₂`, then `p (f g' - f' g)` has derivative
`(q₁ - q₂) f g` at `z`. -/
theorem hasDerivAt_mul_wronskian_of_sturmLiouville [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {p' q₁ q₂ : 𝔸} {z : 𝕜}
    (hp : HasDerivAt p p' z)
    (hf : DifferentiableAt 𝕜 f z) (hf' : DifferentiableAt 𝕜 (deriv f) z)
    (hg : DifferentiableAt 𝕜 g z) (hg' : DifferentiableAt 𝕜 (deriv g) z)
    (hfq : p z * deriv (deriv f) z + p' * deriv f z + q₁ * f z = 0)
    (hgq : p z * deriv (deriv g) z + p' * deriv g z + q₂ * g z = 0) :
    HasDerivAt (fun x ↦ p x * (f x * deriv g x - deriv f x * g x)) ((q₁ - q₂) * f z * g z) z :=
  hp.mul_wronskian_of_eq hf.hasDerivAt hf'.hasDerivAt hg.hasDerivAt hg'.hasDerivAt hfq hgq

variable [RCLike 𝕜] [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {p' q : 𝕜 → 𝔸} {V : Set 𝕜}

/-- **Abel's identity** for the Sturm–Liouville equation `p f'' + p' f' + q f = 0`, for functions
with values in a normed commutative algebra: the product `p (f g' - f' g)` of `p` with the
Wronskian of two solutions is constant on every open preconnected set on which both solve the
equation. -/
theorem mul_wronskian_eq_of_sturmLiouville (hV : IsOpen V) (hVc : IsPreconnected V)
    (hp : ∀ z ∈ V, HasDerivAt p (p' z) z)
    (hf : DifferentiableOn 𝕜 f V) (hf' : DifferentiableOn 𝕜 (deriv f) V)
    (hg : DifferentiableOn 𝕜 g V) (hg' : DifferentiableOn 𝕜 (deriv g) V)
    (hfq : ∀ z ∈ V, p z * deriv (deriv f) z + p' z * deriv f z + q z * f z = 0)
    (hgq : ∀ z ∈ V, p z * deriv (deriv g) z + p' z * deriv g z + q z * g z = 0)
    {x z : 𝕜} (hx : x ∈ V) (hz : z ∈ V) :
    p x * (f x * deriv g x - deriv f x * g x) = p z * (f z * deriv g z - deriv f z * g z) := by
  have hW (y : 𝕜) (hy : y ∈ V) :
      HasDerivAt (fun x ↦ p x * (f x * deriv g x - deriv f x * g x)) 0 y := by
    have hV' := hV.mem_nhds hy
    simpa using hasDerivAt_mul_wronskian_of_sturmLiouville (hp y hy) (hf.differentiableAt hV')
      (hf'.differentiableAt hV') (hg.differentiableAt hV') (hg'.differentiableAt hV')
      (hfq y hy) (hgq y hy)
  exact hV.is_const_of_deriv_eq_zero hVc
    (fun y hy ↦ (hW y hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ (hW y hy).deriv)
    hx hz

/-- If the product `p (f g' - f' g)` of `p` with the Wronskian of two solutions of the
Sturm–Liouville equation `p f'' + p' f' + q f = 0` is nonzero at one point of an open preconnected
set, then the Wronskian `f g' - f' g` vanishes nowhere on that set. -/
theorem wronskian_ne_zero_of_sturmLiouville (hV : IsOpen V) (hVc : IsPreconnected V)
    (hp : ∀ z ∈ V, HasDerivAt p (p' z) z)
    (hf : DifferentiableOn 𝕜 f V) (hf' : DifferentiableOn 𝕜 (deriv f) V)
    (hg : DifferentiableOn 𝕜 g V) (hg' : DifferentiableOn 𝕜 (deriv g) V)
    (hfq : ∀ z ∈ V, p z * deriv (deriv f) z + p' z * deriv f z + q z * f z = 0)
    (hgq : ∀ z ∈ V, p z * deriv (deriv g) z + p' z * deriv g z + q z * g z = 0)
    {z₀ z : 𝕜} (hz₀ : z₀ ∈ V) (hz : z ∈ V)
    (hW : p z₀ * (f z₀ * deriv g z₀ - deriv f z₀ * g z₀) ≠ 0) :
    f z * deriv g z - deriv f z * g z ≠ 0 := by
  intro h
  rw [mul_wronskian_eq_of_sturmLiouville hV hVc hp hf hf' hg hg' hfq hgq hz₀ hz, h, mul_zero]
    at hW
  exact hW rfl

end SturmLiouville

end TauCeti
