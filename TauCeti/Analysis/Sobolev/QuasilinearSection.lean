/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Analysis.Normed.Operator.Trilinear
public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.Topology.ContinuousMap.Bounded.Normed

/-!
# Quasilinear first-order sections on spaces of `Lᵖ` jets with continuous representatives

A Floer cylinder, a Floer strip, and more generally a solution of a perturbed Cauchy–Riemann
equation on a domain of the plane, is a zero of a first-order operator of the form

`F(u) = ∂s u + A(z, u) ∂t u + G(z, u)`,

with coefficients `A(z, y) ∈ L(V, V)` and `G(z, y) ∈ V` depending on the domain point `z = (s, t)`
and on the value `y` of the map. For the Floer equation
`∂s u - X_{K_s}(u) + J(u) (∂t u - X_{K_t}(u)) = 0` one takes `A = J` and
`G = -X_{K_s} - J X_{K_t}`. Transversality and gluing study the zeros of `F` near a reference map
`w` in a chart `ξ ↦ w + ξ`, with `ξ` in a Sobolev space `W^{1,p}` for `p > 2`, the dimension of the
domain. This file constructs the map `ξ ↦ F(w + ξ) - F(w)` between Banach spaces and its derivative.

**The setting.** Let `μ` be a measure on the plane `ℝ × ℝ` and `X` a space of `Lᵖ(μ)` jets
`x = (ξ, ξ_s, ξ_t)`, that is a submodule of `Lᵖ(μ, V × V × V)`, whose values have continuous
representatives: a continuous linear map `e : X →L[ℝ] (ℝ × ℝ →ᵇ V)` with `e x` almost everywhere
equal to the value `ξ` of `x`. The Sobolev spaces `W^{1,p}` of the cylinder
(`TauCeti.CylinderSobolev.continuousValue`) and of the strip with boundary conditions
(`TauCeti.StripSobolev.continuousValueIccExtend`) are of this form for `2 < p < ∞`, by the Sobolev
embedding. The value `e x` is what the nonlinear coefficients are evaluated at, and the norm of `e`
bounds it uniformly by the norm of `x`; this is where `p > 2` enters.

The coefficients need only be continuous in `(z, y)` on `U × V`, for a set `U` of domain points
carrying almost all of `μ`; their values at the other domain points never matter. This is the
situation on a punctured domain such as the pair of pants `ℂ ∖ {0, 1}` with the conformal Sobolev
space `TauCeti.ConformalSobolev.W1p` of its cylindrical metric, where the equation is read in the
orthonormal frame of the metric: the rescaled coefficients are continuous on the domain `U`, but
in general have no continuous extension to the punctures. On the cylinder and the strip `U` is
the whole plane.

**The section.** For `x = (ξ, ξ_s, ξ_t)` in `X` and a function `b` standing for `∂t w`, the
**quasilinear section** `TauCeti.quasilinearSection e A G w b` sends `x` to the class in `Lᵖ(μ)` of

`ξ_s + A(z, w + ξ) (b + ξ_t) - A(z, w) b + G(z, w + ξ) - G(z, w)`,

with `ξ` read through its continuous representative `e x`. When `b = ∂t w` and `x` is the jet of a
differentiable section `ξ`, this expression is `F(w + ξ) - F(w)`
(`TauCeti.quasilinearSection_ae_eq_of_ae_eq_jet`): the operator in the chart, minus its value at the
reference map, which need not lie in `Lᵖ`. When the expression does not lie in `Lᵖ`, the section
takes the value `0`. Its pointwise formula is `TauCeti.quasilinearSection_apply_ae`, under bounds
making every term of it lie in `Lᵖ`: `b` and `A` bounded, `A` and `G` Lipschitz in `y`, uniformly
in `z`. Under these hypotheses its zeros are the `x` in `X` solving the weak equation
`ξ_s + A(z, w + ξ) (b + ξ_t) - A(z, w) b + G(z, w + ξ) - G(z, w) = 0` almost everywhere; that such a
zero is a classical solution is elliptic regularity. On the cylinder, with `b = ∂t w` and
`F(w) = 0`, the pointwise formula shows that a zero satisfies `F(u) = 0` almost everywhere for
`u = w + ξ`, with the weak derivatives of `ξ`; for finite-dimensional `V`, `p < ∞`, `ℓ ≥ 1` and
periodic `w`, `A`, `G` of class `C^ℓ`, with `A(z, u z)² = -1`, elliptic regularity then makes `u`
of class `C^ℓ` (`TauCeti.CylinderSobolev.contDiff_add_continuousValue_of_ae_eq_zero`); on the strip
it makes `u` of class `C^ℓ` on the open strip `ℝ × (0, 1)`
(`TauCeti.StripSobolev.contDiffOn_add_continuousValueIccExtend_of_ae_eq_zero`). For a reference
map with `F(w)` in `Lᵖ`, such as a pre-glued map, the section plus the constant `F(w)` agrees with
`ξ ↦ F(w + ξ)` on jets of differentiable sections, an affine shift with the same derivative.

**The linearization.** At `x₀ = (ξ₀, ξ₀_s, ξ₀_t)`, with `u₀ = w + ξ₀`, the derivative of the
section is the operator `TauCeti.quasilinearLinearization e A A' G' w b x₀`,

`h ↦ h_s + A(z, u₀) h_t + (A'(z, u₀) h) (b + ξ₀_t) + G'(z, u₀) h`,

for the derivatives `A'`, `G'` of `A`, `G` in `y` (`TauCeti.quasilinearLinearization_apply_ae`). Its
zeroth-order coefficient contains the weak derivative `ξ₀_t`, which lies only in `Lᵖ`; the term
`(A'(z, u₀) h) ξ₀_t` lies in `Lᵖ` because `h` is bounded by `‖e‖` times its norm in `X`.

**Strict differentiability** (`TauCeti.hasStrictFDerivAt_quasilinearSection`).
If `A'` and `G'` are bounded, and uniformly continuous in `y` uniformly in `z`
(`UniformEquicontinuous`), the section is strictly differentiable at every `x₀`, with derivative
the linearization. The first-order remainder of the section at `x₁`, `x₂` near `x₀` is the sum of
four terms: `(A(u₁) - A(u₀)) (ξ₁_t - ξ₂_t)`, which is small since `e` keeps `u₁` uniformly close
to `u₀`; the Taylor remainders of `A` and `G` between `u₂` and `u₁`, which the mean value
inequality bounds by the oscillation of `A'` and `G'` near `u₀`; and
`(A'(u₀) (ξ₁ - ξ₂)) (ξ₂_t - ξ₀_t)`, which is small since `ξ₂_t` is close to `ξ₀_t` in `Lᵖ`. Strict
differentiability is what the implicit function theorem and the Sard–Smale theorem ask of the
section.

**The second derivative** (`TauCeti.contDiff_two_quasilinearSection`). If moreover `A'` and `G'`
are differentiable in `y`, with second derivatives `A''` and `G''` that are bounded and uniformly
continuous in `y` uniformly in `z`, the linearization `x₀ ↦ D(x₀)` is itself strictly
differentiable (`TauCeti.hasStrictFDerivAt_quasilinearLinearization`). Its derivative at `x₀` is
the continuous bilinear map `TauCeti.quasilinearSecondDerivative`,

`(k, h) ↦ (A'(u₀) κ) η_t + (A'(u₀) η) κ_t + (A''(u₀) κ η) (b + ξ₀_t) + G''(u₀) κ η`,

for `k`, `h` with values `κ`, `η` (`TauCeti.quasilinearSecondDerivative_apply_ae`), so the section
is `C²`. The remainder `D(x₁) h - D(x₂) h - D²(x₀)(x₁ - x₂, h)` is the sum of five terms: the Taylor
remainders of `A`, `A'` and `G'` between `u₂` and `u₁`, which the oscillation of `A'`, `A''` and
`G''` near `u₀` bounds, and `(A'(u₁) - A'(u₀)) η (ξ₁ - ξ₂)_t` and `(A'(u₁) - A'(u₂)) η (ξ₂ - ξ₀)_t`,
which the Lipschitz bound on `A'` makes small. The Sard–Smale theorem asks a Fredholm section of
index `ι` to be of class `C^k` for some `k > ι`, so `C²` is what transversality needs for problems
of index one.

**Affine dependence on the zeroth-order term.** The coefficient `G` enters the section only through
`G(z, w + ξ) - G(z, w)`, so the section of an affine combination `G + ∑ cᵢ (Gᵢ - G)` of zeroth-order
coefficients is the same affine combination of the sections of `G` and of the `Gᵢ`
(`TauCeti.quasilinearSection_add_sum_smul_sub`). Varying the Hamiltonian `K_s` of the Floer
equation along finitely many directions varies `G` in this way, and the identity makes the section
of the varied equation a `C¹` function of the increment and the weights together.

The analogue for paths on the line, the trajectory section of a vector field, is
`TauCeti.WeakDerivStep.trajectorySection`.

## Main definitions

* `TauCeti.quasilinearSection`: the section
  `x ↦ ξ_s + A(w + ξ) (b + ξ_t) - A(w) b + G(w + ξ) - G(w)` from `X` to `Lᵖ(μ)`.
* `TauCeti.quasilinearLinearization`: its linearization at `x₀`.
* `TauCeti.quasilinearSecondDerivative`: its second derivative at `x₀`.

## Main results

* `TauCeti.quasilinearSection_apply_ae`: the pointwise formula of the section.
* `TauCeti.quasilinearSection_zero`: it vanishes at the reference map.
* `TauCeti.quasilinearSection_congr_ae`: it only depends on the reference data almost everywhere.
* `TauCeti.quasilinearSection_ae_eq_of_ae_eq_jet`: its value on the jet of a section.
* `TauCeti.quasilinearSection_add_sum_smul_sub`: the section is affine in the zeroth-order
  coefficient `G`.
* `TauCeti.quasilinearLinearization_apply_ae`: the pointwise formula of the linearization.
* `TauCeti.hasStrictFDerivAt_quasilinearSection`: for coefficients differentiable in `y` with
  bounded, continuous, uniformly equicontinuous derivatives, the section is strictly
  differentiable, with derivative the linearization.
* `TauCeti.quasilinearSecondDerivative_apply_ae`: the pointwise formula of the second derivative.
* `TauCeti.hasStrictFDerivAt_quasilinearLinearization`: for coefficients twice differentiable in
  `y` with bounded, continuous, uniformly equicontinuous second derivatives, the linearization is
  strictly differentiable, with derivative the second derivative.
* `TauCeti.contDiff_two_quasilinearSection`: under the same hypotheses, the section is `C²`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Proposition 3.5.3, on the nonlinear Cauchy–Riemann operator as a section in `W^{1,p}`
  charts and its linearization.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, Section 3, on the Floer section on `W^{1,p}` of the
  cylinder.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

open StripSobolev (jet jet_apply)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {U : Set (ℝ × ℝ)}

/-! ### Preliminaries -/

omit [NormedSpace ℝ V] in
/-- A coefficient continuous jointly in the domain point and the value over `U × V`, for a set `U`
carrying almost all of `μ`, evaluated along a measurable map, is measurable. -/
private theorem aestronglyMeasurable_comp_uncurry {Y : Type*} [TopologicalSpace Y]
    {A : ℝ × ℝ → V → Y} (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hA : ContinuousOn (Function.uncurry A) (U ×ˢ univ)) {u : ℝ × ℝ → V}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun z ↦ A z (u z)) μ :=
  hA.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hu)
    (hU.mono fun _ hz ↦ ⟨hz, mem_univ _⟩)

omit [NormedSpace ℝ V] in
/-- For `b` bounded by `B`, `‖b z + v_t‖ ≤ B + ‖v‖` for a triple `v = (v₁, v_s, v_t)`. -/
private theorem norm_add_snd_snd_le {b : ℝ × ℝ → V} {B : ℝ} (hbB : ∀ z, ‖b z‖ ≤ B)
    (z : ℝ × ℝ) (v : V × V × V) : ‖b z + v.2.2‖ ≤ B + ‖v‖ :=
  (norm_add_le _ _).trans (add_le_add (hbB z) (Prod.norm_snd_snd_le v))

/-! ### The section -/

variable {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {w b : ℝ × ℝ → V}

/-- The pointwise expression `ξ_s + A(w + ξ) (b + ξ_t) - A(w) b + G(w + ξ) - G(w)` of the
quasilinear section at an element `x = (ξ, ξ_s, ξ_t)` of `X`. -/
private def sectionFun (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (A : ℝ × ℝ → V → V →L[ℝ] V)
    (G : ℝ × ℝ → V → V) (w b : ℝ × ℝ → V) (x : X) (z : ℝ × ℝ) : V :=
  ((x : Lp (V × V × V) p μ) z).2.1 +
    (A z (w z + e x z) (b z + ((x : Lp (V × V × V) p μ) z).2.2) - A z (w z) (b z)) +
    (G z (w z + e x z) - G z (w z))

/-- Under bounds on `b` and `A` and Lipschitz bounds on `A` and `G` in the value, the pointwise
expression of the quasilinear section lies in `Lᵖ`. -/
private theorem memLp_sectionFun (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) {B C : ℝ} {K L : ℝ≥0}
    (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C) (hAL : ∀ z, LipschitzWith K (A z))
    (hGL : ∀ z, LipschitzWith L (G z)) (x : X) :
    MemLp (sectionFun e A G w b x) p μ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hAC 0 0)
  have hx := Lp.aestronglyMeasurable (x : Lp (V × V × V) p μ)
  have hu : AEStronglyMeasurable (fun z ↦ w z + e x z) μ :=
    hw.add (e x).continuous.aestronglyMeasurable
  have hAd := ((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂ (hb.add hx.snd.snd)
    (aestronglyMeasurable_comp_uncurry hU hA hu)).sub
    ((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂ hb
      (aestronglyMeasurable_comp_uncurry hU hA hw))
  have hGd :=
    (aestronglyMeasurable_comp_uncurry hU hG hu).sub (aestronglyMeasurable_comp_uncurry hU hG hw)
  refine (Lp.memLp (x : Lp (V × V × V) p μ)).of_le_mul (c := 1 + C + K * B + L)
    ((hx.snd.fst.add hAd).add hGd) ?_
  filter_upwards [he x] with z hz
  set v := (x : Lp (V × V × V) p μ) z
  set ξ := e x z
  have h0 : ‖ξ‖ ≤ ‖v‖ := hz ▸ norm_fst_le v
  have h1 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h2 : ‖v.2.2‖ ≤ ‖v‖ := Prod.norm_snd_snd_le v
  have hAd : ‖A z (w z + ξ) (b z + v.2.2) - A z (w z) (b z)‖ ≤ C * ‖v‖ + K * ‖v‖ * B := by
    have he : A z (w z + ξ) (b z + v.2.2) - A z (w z) (b z) =
        A z (w z + ξ) v.2.2 + (A z (w z + ξ) - A z (w z)) (b z) := by
      rw [map_add, sub_apply]
      abel
    have hL : ‖A z (w z + ξ) - A z (w z)‖ ≤ K * ‖v‖ :=
      ((hAL z).norm_sub_le _ _).trans (by rw [add_sub_cancel_left]; gcongr)
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((A z _).le_of_opNorm_le (hAC z _) _).trans (by gcongr)
    · exact ((A z (w z + ξ) - A z (w z)).le_opNorm _).trans
        (mul_le_mul hL (hbB z) (norm_nonneg _) (by positivity))
  have hGd : ‖G z (w z + ξ) - G z (w z)‖ ≤ L * ‖v‖ :=
    ((hGL z).norm_sub_le _ _).trans (by rw [add_sub_cancel_left]; gcongr)
  calc ‖sectionFun e A G w b x z‖
      ≤ ‖v.2.1‖ + ‖A z (w z + ξ) (b z + v.2.2) - A z (w z) (b z)‖ +
          ‖G z (w z + ξ) - G z (w z)‖ := norm_add₃_le
    _ ≤ ‖v‖ + (C * ‖v‖ + K * ‖v‖ * B) + L * ‖v‖ := by gcongr
    _ = (1 + C + K * B + L) * ‖v‖ := by ring

open scoped Classical in
/-- **The quasilinear section** of the operator `F(u) = ∂s u + A(z, u) ∂t u + G(z, u)` around a
reference map `w`, with `b` standing for `∂t w`, on a space `X` of `Lᵖ(μ)` jets whose values have
the continuous representatives `e`: the map from `X` to `Lᵖ(μ)` sending `x = (ξ, ξ_s, ξ_t)` to the
class of `ξ_s + A(w + ξ) (b + ξ_t) - A(w) b + G(w + ξ) - G(w)`, with `ξ` read through `e x`. When
`b = ∂t w` and `x` is the jet of a differentiable section `ξ`, this is `F(w + ξ) - F(w)`
(`TauCeti.quasilinearSection_ae_eq_of_ae_eq_jet`). The expression lies in `Lᵖ` under the bounds of
`TauCeti.quasilinearSection_apply_ae`; when it does not, the section takes the value `0`. -/
def quasilinearSection (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (A : ℝ × ℝ → V → V →L[ℝ] V)
    (G : ℝ × ℝ → V → V) (w b : ℝ × ℝ → V) (x : X) : Lp V p μ :=
  if h : MemLp (sectionFun e A G w b x) p μ then h.toLp _ else 0

/-- **The pointwise formula of the quasilinear section.** Let `e` give continuous representatives
of the values of the elements of `X`. For coefficients `A` and `G` continuous in `(z, y)` on
`U × V`, `A` bounded, `A` and `G` Lipschitz in `y` uniformly in `z`, and `b` bounded, the section at
`x = (ξ, ξ_s, ξ_t)` is almost everywhere `ξ_s + A(w + ξ) (b + ξ_t) - A(w) b + G(w + ξ) - G(w)`. -/
theorem quasilinearSection_apply_ae
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    {B C : ℝ} {K L : ℝ≥0} (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hAL : ∀ z, LipschitzWith K (A z)) (hGL : ∀ z, LipschitzWith L (G z)) (x : X) :
    quasilinearSection e A G w b x =ᵐ[μ] fun z ↦
      ((x : Lp (V × V × V) p μ) z).2.1 +
        (A z (w z + e x z) (b z + ((x : Lp (V × V × V) p μ) z).2.2) - A z (w z) (b z)) +
        (G z (w z + e x z) - G z (w z)) := by
  have h := memLp_sectionFun he hU hA hG hw hb hbB hAC hAL hGL x
  have he : quasilinearSection e A G w b x = h.toLp _ := by simp [quasilinearSection, h]
  rw [he]
  exact h.coeFn_toLp

/-- The quasilinear section vanishes at the reference map. -/
@[simp]
theorem quasilinearSection_zero : quasilinearSection e A G w b 0 = 0 := by
  rw [quasilinearSection]
  split_ifs with h
  · refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [h.coeFn_toLp, Lp.coeFn_zero (V × V × V) p μ] with z hz h0
    rw [hz, sectionFun, Submodule.coe_zero, h0]
    simp
  · rfl

/-- **The quasilinear section only sees the reference data almost everywhere.** If `w = w'` and
`b = b'` almost everywhere, the quasilinear sections around `(w, b)` and `(w', b')` agree. -/
theorem quasilinearSection_congr_ae {w' b' : ℝ × ℝ → V} (hw : w =ᵐ[μ] w') (hb : b =ᵐ[μ] b') :
    quasilinearSection e A G w b = quasilinearSection e A G w' b' := by
  funext x
  have h : sectionFun e A G w b x =ᵐ[μ] sectionFun e A G w' b' x := by
    filter_upwards [hw, hb] with z hz hz'
    simp only [sectionFun, hz, hz']
  by_cases hm : MemLp (sectionFun e A G w b x) p μ
  · simp only [quasilinearSection, hm, (memLp_congr_ae h).1 hm, ↓reduceDIte]
    exact MemLp.toLp_congr hm _ h
  · simp only [quasilinearSection, hm, mt (memLp_congr_ae h).2 hm, ↓reduceDIte]

/-- **The quasilinear section only sees the coefficients almost everywhere in the domain.** If
`A z = A₁ z` and `G z = G₁ z` for almost every `z`, the quasilinear sections of `(A, G)` and
`(A₁, G₁)` agree. -/
theorem quasilinearSection_congr_coeff_ae {A₁ : ℝ × ℝ → V → V →L[ℝ] V} {G₁ : ℝ × ℝ → V → V}
    (hA : A =ᵐ[μ] A₁) (hG : G =ᵐ[μ] G₁) :
    quasilinearSection e A G w b = quasilinearSection e A₁ G₁ w b := by
  funext x
  have h : sectionFun e A G w b x =ᵐ[μ] sectionFun e A₁ G₁ w b x := by
    filter_upwards [hA, hG] with z hz hz'
    simp only [sectionFun, hz, hz']
  by_cases hm : MemLp (sectionFun e A G w b x) p μ
  · simp only [quasilinearSection, hm, (memLp_congr_ae h).1 hm, ↓reduceDIte]
    exact MemLp.toLp_congr hm _ h
  · simp only [quasilinearSection, hm, mt (memLp_congr_ae h).2 hm, ↓reduceDIte]

/-- **The section on jets of sections.** If an element `x` of `X` is almost everywhere the jet of
a section `ξ`, the quasilinear section at `x` is computed from the classical derivatives of `ξ`:
almost everywhere it is `∂s ξ + A(w + ξ) (b + ∂t ξ) - A(w) b + G(w + ξ) - G(w)`. -/
theorem quasilinearSection_ae_eq_of_ae_eq_jet
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    {B C : ℝ} {K L : ℝ≥0} (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hAL : ∀ z, LipschitzWith K (A z)) (hGL : ∀ z, LipschitzWith L (G z)) {x : X}
    {ξ : ℝ × ℝ → V} (hx : (x : Lp (V × V × V) p μ) =ᵐ[μ] jet ξ) :
    quasilinearSection e A G w b x =ᵐ[μ] fun z ↦
      fderiv ℝ ξ z (1, 0) + (A z (w z + ξ z) (b z + fderiv ℝ ξ z (0, 1)) - A z (w z) (b z)) +
        (G z (w z + ξ z) - G z (w z)) := by
  filter_upwards [quasilinearSection_apply_ae he hU hA hG hw hb hbB hAC hAL hGL x, hx, he x]
    with z hz hj hv
  rw [hz, ← hv, hj, jet_apply]

/-! ### The linearization -/

variable {A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- The pointwise expression `h_s + A(u₀) h_t + (A'(u₀) h) b + G'(u₀) h + (A'(u₀) h) ξ₀_t` of the
linearization at `x₀` of the quasilinear section, applied to `h`, with `u₀ = w + ξ₀`. The value
`h` enters the last term through its continuous representative and the others through its jet. -/
private def linFun (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (A : ℝ × ℝ → V → V →L[ℝ] V)
    (A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V) (G' : ℝ × ℝ → V → V →L[ℝ] V)
    (w b : ℝ × ℝ → V) (x₀ h : X) (z : ℝ × ℝ) : V :=
  ((h : Lp (V × V × V) p μ) z).2.1 +
    A z (w z + e x₀ z) ((h : Lp (V × V × V) p μ) z).2.2 +
    A' z (w z + e x₀ z) ((h : Lp (V × V × V) p μ) z).1 (b z) +
    G' z (w z + e x₀ z) ((h : Lp (V × V × V) p μ) z).1 +
    A' z (w z + e x₀ z) (e h z) ((x₀ : Lp (V × V × V) p μ) z).2.2

/-- The pointwise bound on the expression of the linearization:
`‖h_s + A(u₀) h_t + (A'(u₀) h) b + G'(u₀) h + (A'(u₀) h) ξ₀_t‖` is at most
`(1 + C + K B + L) ‖h‖ + K ‖h‖_∞ ‖ξ₀_t‖`, the jets being measured pointwise. -/
private theorem norm_linFun_le {B C K L : ℝ} (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (x₀ h : X) (z : ℝ × ℝ) :
    ‖linFun e A A' G' w b x₀ h z‖ ≤
      (1 + C + K * B + L) * ‖(h : Lp (V × V × V) p μ) z‖ +
        K * ‖e h‖ * ‖(x₀ : Lp (V × V × V) p μ) z‖ := by
  have hK : 0 ≤ K := (norm_nonneg (A' 0 0)).trans (hA'K 0 0)
  set v := (h : Lp (V × V × V) p μ) z
  set v₀ := (x₀ : Lp (V × V × V) p μ) z
  set u₀ := w z + e x₀ z
  have h1 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h2 : ‖v.2.2‖ ≤ ‖v‖ := Prod.norm_snd_snd_le v
  have h0 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h₀ : ‖v₀.2.2‖ ≤ ‖v₀‖ := Prod.norm_snd_snd_le v₀
  have hC : 0 ≤ C := (norm_nonneg _).trans (hAC z u₀)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hG'K z u₀)
  have hA : ‖A z u₀ v.2.2‖ ≤ C * ‖v‖ :=
    ((A z u₀).le_of_opNorm_le (hAC z u₀) _).trans (by gcongr)
  have hA'b : ‖A' z u₀ v.1 (b z)‖ ≤ K * ‖v‖ * B :=
    ((A' z u₀ v.1).le_opNorm _).trans (mul_le_mul
      (((A' z u₀).le_of_opNorm_le (hA'K z u₀) _).trans (by gcongr)) (hbB z) (norm_nonneg _)
      (by positivity))
  have hG' : ‖G' z u₀ v.1‖ ≤ L * ‖v‖ :=
    ((G' z u₀).le_of_opNorm_le (hG'K z u₀) _).trans (by gcongr)
  have hA't : ‖A' z u₀ (e h z) v₀.2.2‖ ≤ K * ‖e h‖ * ‖v₀‖ :=
    ((A' z u₀ _).le_opNorm _).trans (mul_le_mul
      (((A' z u₀).le_of_opNorm_le (hA'K z u₀) _).trans
        (by gcongr; exact BoundedContinuousFunction.norm_coe_le_norm _ _)) h₀ (norm_nonneg _)
      (by positivity))
  have htri : ‖linFun e A A' G' w b x₀ h z‖ ≤ ‖v.2.1‖ + ‖A z u₀ v.2.2‖ + ‖A' z u₀ v.1 (b z)‖ +
      ‖G' z u₀ v.1‖ + ‖A' z u₀ (e h z) v₀.2.2‖ :=
    (norm_add_le _ _).trans (add_le_add_left norm_add₄_le _)
  linarith

/-- The pointwise expression of the linearization at `x₀`, applied to `h`, is a.e. strongly
measurable. -/
private theorem aestronglyMeasurable_linFun (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    (x₀ h : X) : AEStronglyMeasurable (linFun e A A' G' w b x₀ h) μ := by
  have hu₀ : AEStronglyMeasurable (fun z ↦ w z + e x₀ z) μ :=
    hw.add (e x₀).continuous.aestronglyMeasurable
  have hx₀ := Lp.aestronglyMeasurable (x₀ : Lp (V × V × V) p μ)
  have hj := Lp.aestronglyMeasurable (h : Lp (V × V × V) p μ)
  have hA'u := aestronglyMeasurable_comp_uncurry hU hA'c hu₀
  -- Elaboration of `(ContinuousLinearMap.apply ℝ (V →L[ℝ] V)).aestronglyMeasurable_comp₂` cannot
  -- unify the normed and strong topologies on `V →L[ℝ] V →L[ℝ] V`; use `Continuous.clm_apply`.
  have hA'h := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hA'u hj.fst
  exact (((hj.snd.fst.add ((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂
    hj.snd.snd (aestronglyMeasurable_comp_uncurry hU hAc hu₀))).add
    ((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂ hb hA'h)).add
    ((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂ hj.fst
      (aestronglyMeasurable_comp_uncurry hU hG'c hu₀))).add
    ((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂ hx₀.snd.snd
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hA'u
        (e h).continuous.aestronglyMeasurable))

variable {B C : ℝ} {K L : ℝ≥0}

/-- Under bounds on `b`, `A`, `A'` and `G'`, the pointwise expression of the linearization at `x₀`
is the pointwise expression of a continuous linear map from `X` to `Lᵖ`. -/
private theorem exists_linFun (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (x₀ : X) :
    ∃ T : X →L[ℝ] Lp V p μ, ∀ h, T h =ᵐ[μ] linFun e A A' G' w b x₀ h := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hAC 0 0)
  have hmem (h : X) : MemLp (linFun e A A' G' w b x₀ h) p μ := by
    have hg : MemLp (fun z ↦ (1 + C + K * B + L) * ‖(h : Lp (V × V × V) p μ) z‖ +
        K * ‖e h‖ * ‖(x₀ : Lp (V × V × V) p μ) z‖) p μ :=
      ((Lp.memLp _).norm.const_mul _).add ((Lp.memLp _).norm.const_mul _)
    refine hg.of_le ?_ (ae_of_all _ fun z ↦
      (norm_linFun_le hbB hAC hA'K hG'K x₀ h z).trans (Real.le_norm_self _))
    exact aestronglyMeasurable_linFun hU hAc hA'c hG'c hw hb x₀ h
  let T : X →ₗ[ℝ] Lp V p μ :=
    { toFun h := (hmem h).toLp _
      map_add' h₁ h₂ := by
        refine Lp.ext ?_
        filter_upwards [(hmem (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem h₁).toLp _) ((hmem h₂).toLp _), (hmem h₁).coeFn_toLp,
          (hmem h₂).coeFn_toLp, Lp.coeFn_add (h₁ : Lp (V × V × V) p μ) h₂]
          with z e₁ e₂ e₃ e₄ e₅
        rw [e₁, e₂, Pi.add_apply, e₃, e₄]
        simp only [linFun, Submodule.coe_add, e₅, Pi.add_apply, map_add, Prod.fst_add,
          Prod.snd_add, add_apply]
        abel
      map_smul' c h := by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • h)).coeFn_toLp, Lp.coeFn_smul c ((hmem h).toLp _),
          (hmem h).coeFn_toLp, Lp.coeFn_smul c (h : Lp (V × V × V) p μ)] with z e₁ e₂ e₃ e₄
        rw [e₁, RingHom.id_apply, e₂, Pi.smul_apply, e₃]
        simp only [linFun, Submodule.coe_smul, e₄, Pi.smul_apply, map_smul, Prod.smul_fst,
          Prod.smul_snd, smul_apply, smul_add] }
  refine ⟨T.mkContinuous ((1 + C + K * B + L) + K * ‖e‖ * ‖x₀‖)
    fun h ↦ ?_, fun h ↦ (hmem h).coeFn_toLp⟩
  have hle := Lp.norm_le_add_of_ae_norm_le (f := (hmem h).toLp _)
    (g := (h : Lp (V × V × V) p μ)) (h := (x₀ : Lp (V × V × V) p μ))
    (a := 1 + C + K * B + L) (b := K * ‖e h‖) (by positivity) (by positivity) (by
      filter_upwards [(hmem h).coeFn_toLp] with z hz
      rw [hz]
      exact norm_linFun_le hbB hAC hA'K hG'K x₀ h z)
  have hE := e.le_opNorm h
  calc ‖T h‖ ≤ (1 + C + K * B + L) * ‖h‖ + K * ‖e h‖ * ‖x₀‖ := hle
    _ ≤ (1 + C + K * B + L) * ‖h‖ + K * (‖e‖ * ‖h‖) * ‖x₀‖ := by gcongr
    _ = _ := by ring

open scoped Classical in
/-- **The linearization of the quasilinear section** at `x₀ = (ξ₀, ξ₀_s, ξ₀_t)`: the continuous
linear map from `X` to `Lᵖ(μ)` sending `h` to the class of
`h_s + A(u₀) h_t + (A'(u₀) h) (b + ξ₀_t) + G'(u₀) h`, with `u₀ = w + ξ₀` and `A'`, `G'` the
derivatives of `A`, `G` in the value. The value of `h` enters the term with `ξ₀_t`, which lies
only in `Lᵖ`, through its continuous representative `e h`. When no continuous linear map with this
pointwise expression exists, the linearization is `0`; under the bounds of
`TauCeti.quasilinearLinearization_apply_ae` one exists, and it is unique. When `A'`, `G'` are the
derivatives of `A`, `G` in the value and the continuity, bound and uniform equicontinuity
hypotheses of `TauCeti.hasStrictFDerivAt_quasilinearSection` hold, it is the strict derivative of
`TauCeti.quasilinearSection` at `x₀`. -/
def quasilinearLinearization (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (A : ℝ × ℝ → V → V →L[ℝ] V)
    (A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V) (G' : ℝ × ℝ → V → V →L[ℝ] V) (w b : ℝ × ℝ → V)
    (x₀ : X) : X →L[ℝ] Lp V p μ :=
  if H : ∃ T : X →L[ℝ] Lp V p μ, ∀ h, T h =ᵐ[μ] linFun e A A' G' w b x₀ h then H.choose else 0

/-- **The pointwise formula of the linearization.** For coefficients `A`, `A'`, `G'` continuous in
`(z, y)` on `U × V` and bounded, and `b` bounded, the linearization at `x₀ = (ξ₀, ξ₀_s, ξ₀_t)`
applied to `h = (η, η_s, η_t)` is almost everywhere
`η_s + A(u₀) η_t + (A'(u₀) η) b + G'(u₀) η + (A'(u₀) η) ξ₀_t`, with `u₀ = w + ξ₀`, and with `ξ₀` and
the `η` of the last term read through the continuous representatives `e x₀` and `e h`. -/
theorem quasilinearLinearization_apply_ae (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (x₀ h : X) :
    quasilinearLinearization e A A' G' w b x₀ h =ᵐ[μ] fun z ↦
      ((h : Lp (V × V × V) p μ) z).2.1 +
        A z (w z + e x₀ z) ((h : Lp (V × V × V) p μ) z).2.2 +
        A' z (w z + e x₀ z) ((h : Lp (V × V × V) p μ) z).1 (b z) +
        G' z (w z + e x₀ z) ((h : Lp (V × V × V) p μ) z).1 +
        A' z (w z + e x₀ z) (e h z) ((x₀ : Lp (V × V × V) p μ) z).2.2 := by
  have H := exists_linFun hU hAc hA'c hG'c hw hb hbB hAC hA'K hG'K x₀ (e := e)
  rw [quasilinearLinearization, dite_eq_left_of_eq_true (eq_true H)]
  exact H.choose_spec h

/-! ### Strict differentiability -/

/-- The pointwise algebra of the first-order remainder of the section. Let `vᵢ` be the jets of
`x₀`, `x₁`, `x₂` at a point, `ξᵢ` their values and `vh = v₁ - v₂`, `vm = v₂ - v₀`. The remainder
`S x₁ - S x₂ - D (x₁ - x₂)` at that point is the sum of `(A(u₁) - A(u₀)) (v₁ - v₂)_t`, the Taylor
remainder of `A` between `u₂` and `u₁` applied to `b + v₂_t`, `(A'(u₀) (ξ₁ - ξ₂)) (v₂ - v₀)_t`, and
the Taylor remainder of `G`, with `uᵢ = w + ξᵢ`. Bounding each term gives the stated estimate,
given bounds `a₁` on `‖ξ₁ - ξ₀‖` and `a₂` on `‖ξ₁ - ξ₂‖`. -/
private theorem norm_remainder_apply_le (hbB : ∀ z, ‖b z‖ ≤ B) (hAL : ∀ z, LipschitzWith K (A z))
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (z : ℝ × ℝ) {ξ₀ ξ₁ ξ₂ : V} {v₀ v₁ v₂ vh vm : V × V × V}
    (hvh : vh = v₁ - v₂) (hvm : vm = v₂ - v₀) (hξ : vh.1 = ξ₁ - ξ₂) {ε a₁ a₂ : ℝ} (hε : 0 ≤ ε)
    (ha₁ : ‖ξ₁ - ξ₀‖ ≤ a₁) (ha₂ : ‖ξ₁ - ξ₂‖ ≤ a₂)
    (hmA : ‖A z (w z + ξ₁) - A z (w z + ξ₂) - A' z (w z + ξ₀) (ξ₁ - ξ₂)‖ ≤ ε * ‖ξ₁ - ξ₂‖)
    (hmG : ‖G z (w z + ξ₁) - G z (w z + ξ₂) - G' z (w z + ξ₀) (ξ₁ - ξ₂)‖ ≤ ε * ‖ξ₁ - ξ₂‖) :
    ‖v₁.2.1 + (A z (w z + ξ₁) (b z + v₁.2.2) - A z (w z) (b z)) + (G z (w z + ξ₁) - G z (w z)) -
        (v₂.2.1 + (A z (w z + ξ₂) (b z + v₂.2.2) - A z (w z) (b z)) +
          (G z (w z + ξ₂) - G z (w z))) -
        (vh.2.1 + A z (w z + ξ₀) vh.2.2 + A' z (w z + ξ₀) vh.1 (b z) +
          G' z (w z + ξ₀) vh.1 + A' z (w z + ξ₀) (ξ₁ - ξ₂) v₀.2.2)‖ ≤
      (K * a₁ + ε * B + ε) * ‖vh‖ + ε * a₂ * ‖v₂‖ + K * a₂ * ‖vm‖ := by
  have hξh : ‖ξ₁ - ξ₂‖ ≤ ‖vh‖ := hξ ▸ norm_fst_le vh
  have ha₁0 : 0 ≤ a₁ := (norm_nonneg _).trans ha₁
  have ha₂0 : 0 ≤ a₂ := (norm_nonneg _).trans ha₂
  have hv : ‖v₁.2.2 - v₂.2.2‖ ≤ ‖vh‖ := by
    rw [hvh]
    exact Prod.norm_snd_snd_le (v₁ - v₂)
  have hv₂ : ‖v₂.2.2‖ ≤ ‖v₂‖ := Prod.norm_snd_snd_le v₂
  have hv₀ : ‖v₂.2.2 - v₀.2.2‖ ≤ ‖vm‖ := by
    rw [hvm]
    exact Prod.norm_snd_snd_le (v₂ - v₀)
  -- The remainder is the sum of four terms.
  have hid : v₁.2.1 + (A z (w z + ξ₁) (b z + v₁.2.2) - A z (w z) (b z)) +
      (G z (w z + ξ₁) - G z (w z)) -
      (v₂.2.1 + (A z (w z + ξ₂) (b z + v₂.2.2) - A z (w z) (b z)) +
        (G z (w z + ξ₂) - G z (w z))) -
      (vh.2.1 + A z (w z + ξ₀) vh.2.2 + A' z (w z + ξ₀) vh.1 (b z) +
        G' z (w z + ξ₀) vh.1 + A' z (w z + ξ₀) (ξ₁ - ξ₂) v₀.2.2) =
      (A z (w z + ξ₁) - A z (w z + ξ₀)) (v₁.2.2 - v₂.2.2) +
        (A z (w z + ξ₁) - A z (w z + ξ₂) - A' z (w z + ξ₀) (ξ₁ - ξ₂)) (b z + v₂.2.2) +
        A' z (w z + ξ₀) (ξ₁ - ξ₂) (v₂.2.2 - v₀.2.2) +
        (G z (w z + ξ₁) - G z (w z + ξ₂) - G' z (w z + ξ₀) (ξ₁ - ξ₂)) := by
    rw [hξ, hvh]
    simp only [Prod.snd_sub, Prod.fst_sub, map_sub, map_add, sub_apply]
    abel
  have hTa : ‖(A z (w z + ξ₁) - A z (w z + ξ₀)) (v₁.2.2 - v₂.2.2)‖ ≤ K * a₁ * ‖vh‖ := by
    refine ((A z (w z + ξ₁) - A z (w z + ξ₀)).le_opNorm _).trans
      (mul_le_mul ?_ hv (norm_nonneg _) (by positivity))
    refine ((hAL z).norm_sub_le _ _).trans ?_
    rw [add_sub_add_left_eq_sub]
    gcongr
  have hTb : ‖(A z (w z + ξ₁) - A z (w z + ξ₂) - A' z (w z + ξ₀) (ξ₁ - ξ₂)) (b z + v₂.2.2)‖ ≤
      ε * B * ‖vh‖ + ε * a₂ * ‖v₂‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hB : 0 ≤ B := (norm_nonneg _).trans (hbB z)
    have h₂ : ‖b z + v₂.2.2‖ ≤ B + ‖v₂‖ := (norm_add_le _ _).trans (add_le_add (hbB z) hv₂)
    calc _ ≤ ε * ‖ξ₁ - ξ₂‖ * (B + ‖v₂‖) := mul_le_mul hmA h₂ (norm_nonneg _) (by positivity)
      _ = ε * B * ‖ξ₁ - ξ₂‖ + ε * ‖ξ₁ - ξ₂‖ * ‖v₂‖ := by ring
      _ ≤ ε * B * ‖vh‖ + ε * a₂ * ‖v₂‖ := by gcongr
  have hTc : ‖A' z (w z + ξ₀) (ξ₁ - ξ₂) (v₂.2.2 - v₀.2.2)‖ ≤ K * a₂ * ‖vm‖ :=
    ((A' z (w z + ξ₀) (ξ₁ - ξ₂)).le_opNorm _).trans (mul_le_mul
      (((A' z (w z + ξ₀)).le_of_opNorm_le (hA'K z _) _).trans (by gcongr)) hv₀
      (norm_nonneg _) (by positivity))
  have hTd : ‖G z (w z + ξ₁) - G z (w z + ξ₂) - G' z (w z + ξ₀) (ξ₁ - ξ₂)‖ ≤ ε * ‖vh‖ :=
    hmG.trans (by gcongr)
  rw [hid]
  refine norm_add₄_le.trans ?_
  linarith

/-- **The first-order remainder of the section.** Let `ε ≥ 0` bound the Taylor remainders of `A`
and `G` between the values `w + ξ₂` and `w + ξ₁` of `x₂` and `x₁`, relative to the derivatives
at the value `w + ξ₀` of `x₀`. Then the remainder `S x₁ - S x₂ - D (x₁ - x₂)` of the section `S`
with respect to the linearization `D` at `x₀` has norm at most
`‖x₁ - x₂‖ (K E (‖x₁ - x₀‖ + ‖x₂ - x₀‖) + ε (B + 1 + E ‖x₂‖))`, with `E` the norm of `e`. -/
private theorem norm_remainder_le
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C) (hAL : ∀ z, LipschitzWith K (A z))
    (hGL : ∀ z, LipschitzWith L (G z)) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) {x₀ x₁ x₂ : X} {ε : ℝ} (hε : 0 ≤ ε)
    (hmA : ∀ z, ‖A z (w z + e x₁ z) - A z (w z + e x₂ z) -
      A' z (w z + e x₀ z) (e x₁ z - e x₂ z)‖ ≤ ε * ‖e x₁ z - e x₂ z‖)
    (hmG : ∀ z, ‖G z (w z + e x₁ z) - G z (w z + e x₂ z) -
      G' z (w z + e x₀ z) (e x₁ z - e x₂ z)‖ ≤ ε * ‖e x₁ z - e x₂ z‖) :
    ‖quasilinearSection e A G w b x₁ - quasilinearSection e A G w b x₂ -
        quasilinearLinearization e A A' G' w b x₀ (x₁ - x₂)‖ ≤
      ‖x₁ - x₂‖ * (K * ‖e‖ * (‖x₁ - x₀‖ + ‖x₂ - x₀‖) + ε * (B + 1 + ‖e‖ * ‖x₂‖)) := by
  set E := ‖e‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  have key := Lp.norm_le_add_add_of_ae_norm_le
    (f := quasilinearSection e A G w b x₁ - quasilinearSection e A G w b x₂ -
      quasilinearLinearization e A A' G' w b x₀ (x₁ - x₂))
    (g := ((x₁ - x₂ : X) : Lp (V × V × V) p μ))
    (h := (x₂ : Lp (V × V × V) p μ))
    (k := ((x₂ - x₀ : X) : Lp (V × V × V) p μ))
    (a := K * (E * ‖x₁ - x₀‖) + ε * B + ε) (b := ε * (E * ‖x₁ - x₂‖))
    (c := K * (E * ‖x₁ - x₂‖)) (by positivity) (by positivity) (by positivity) (by
      filter_upwards [Lp.coeFn_sub (quasilinearSection e A G w b x₁ -
          quasilinearSection e A G w b x₂) (quasilinearLinearization e A A' G' w b x₀ (x₁ - x₂)),
        Lp.coeFn_sub (quasilinearSection e A G w b x₁) (quasilinearSection e A G w b x₂),
        quasilinearSection_apply_ae he hU hAc hGc hw hb hbB hAC hAL hGL x₁,
        quasilinearSection_apply_ae he hU hAc hGc hw hb hbB hAC hAL hGL x₂,
        quasilinearLinearization_apply_ae hU hAc hA'c hG'c hw hb hbB hAC hA'K hG'K x₀ (x₁ - x₂),
        Lp.coeFn_sub (x₁ : Lp (V × V × V) p μ) x₂, Lp.coeFn_sub (x₂ : Lp (V × V × V) p μ) x₀,
        he (x₁ - x₂)] with z e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
      rw [map_sub e, sub_apply] at e₅ e₈
      rw [e₁, Pi.sub_apply, e₂, Pi.sub_apply, e₃, e₄, e₅]
      exact norm_remainder_apply_le hbB hAL hA'K z (by rw [Submodule.coe_sub, e₆, Pi.sub_apply])
        (by rw [Submodule.coe_sub, e₇, Pi.sub_apply]) e₈ hε
        (e.norm_apply_sub_apply_le x₁ x₀ z) (e.norm_apply_sub_apply_le x₁ x₂ z) (hmA z) (hmG z))
  refine key.trans_eq ?_
  simp only [Submodule.norm_coe]
  ring

/-- Elements of `X` within `r ≤ δ / (E + 1)` of `x₀`, with `E` the norm of `e`, have continuous
representatives uniformly within `δ` of that of `x₀`. -/
private theorem dist_add_apply_lt {x x₀ : X} {δ r : ℝ} (hδ : 0 < δ)
    (hrδ : r ≤ δ / (‖e‖ + 1)) (hx : ‖x - x₀‖ < r) (y : V)
    (z : ℝ × ℝ) : dist (y + e x z) (y + e x₀ z) < δ := by
  rw [dist_add_left, dist_eq_norm]
  calc ‖e x z - e x₀ z‖
      ≤ ‖e‖ * ‖x - x₀‖ := e.norm_apply_sub_apply_le x x₀ z
    _ ≤ ‖e‖ * (δ / (‖e‖ + 1)) := by
        gcongr
        exact hx.le.trans hrδ
    _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg e]

/-- **The Taylor remainder along the continuous representatives.** If the derivatives `F' z` of
the maps `F z` oscillate by less than `ε` at distance less than `δ`, uniformly in `z`, then for
`x₁`, `x₂` within `r ≤ δ / (E + 1)` of `x₀`, the remainder of `F z` between `w + ξ₂` and `w + ξ₁`
relative to `F' z (w + ξ₀)` is at most `ε ‖ξ₁ - ξ₂‖`. This is the mean value inequality on the ball
of radius `δ` around `w + ξ₀`. -/
private theorem norm_sub_sub_apply_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : ℝ × ℝ → V → Y} {F' : ℝ × ℝ → V → V →L[ℝ] Y}
    (hF : ∀ z y, HasFDerivAt (F z) (F' z y) y) {δ ε r : ℝ} (hδ : 0 < δ)
    (hosc : ∀ y y', dist y y' < δ → ∀ z, dist (F' z y) (F' z y') < ε)
    (hrδ : r ≤ δ / (‖e‖ + 1)) {x₀ x₁ x₂ : X}
    (h₁ : ‖x₁ - x₀‖ < r) (h₂ : ‖x₂ - x₀‖ < r) (z : ℝ × ℝ) :
    ‖F z (w z + e x₁ z) - F z (w z + e x₂ z) - F' z (w z + e x₀ z) (e x₁ z - e x₂ z)‖ ≤
      ε * ‖e x₁ z - e x₂ z‖ := by
  have h := (convex_ball _ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ ↦ (hF z y).hasFDerivWithinAt)
    (fun y hy ↦ by
      rw [← dist_eq_norm]
      exact (hosc y _ (mem_ball.1 hy) z).le)
    (dist_add_apply_lt hδ hrδ h₂ (w z) z)
    (dist_add_apply_lt hδ hrδ h₁ (w z) z)
  simpa only [add_sub_add_left_eq_sub] using h

/-- The constants of the strict differentiability estimate: if `a₁, a₂ < r` with `r` at most
`c / (4 (K E + 1))`, and `n₂ ≤ n₀ + 1`, then
`K E (a₁ + a₂) + ε (B + 1 + E n₂) ≤ c` for `ε = c / (2 (B + 1 + E (n₀ + 1)))`. -/
private theorem mul_add_div_mul_le {E c a₁ a₂ n₀ n₂ r : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hc : 0 < c) (h₁ : a₁ < r) (h₂ : a₂ < r) (hrc : r ≤ c / (4 * (K * E + 1))) (hn₀ : 0 ≤ n₀)
    (hn₂ : n₂ ≤ n₀ + 1) :
    K * E * (a₁ + a₂) + c / (2 * (B + 1 + E * (n₀ + 1))) * (B + 1 + E * n₂) ≤ c := by
  have t₁ : K * E * (a₁ + a₂) ≤ c / 2 := by
    calc K * E * (a₁ + a₂) ≤ K * E * (2 * (c / (4 * (K * E + 1)))) := by
          gcongr
          linarith
      _ = c / 2 * (K * E / (K * E + 1)) := by field_simp; ring
      _ ≤ c / 2 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  have t₂ : c / (2 * (B + 1 + E * (n₀ + 1))) * (B + 1 + E * n₂) ≤ c / 2 := by
    calc c / (2 * (B + 1 + E * (n₀ + 1))) * (B + 1 + E * n₂)
        ≤ c / (2 * (B + 1 + E * (n₀ + 1))) * (B + 1 + E * (n₀ + 1)) := by gcongr
      _ = c / 2 := by field_simp
  linarith

/-- **The linearization of the quasilinear section.** Let `e` give continuous representatives of
the values of the elements of `X`, and let `b` be bounded. Let the coefficients `A` and `G` be
differentiable in the value `y`, with derivatives `A'` and `G'` that are bounded and uniformly
continuous in `y` uniformly in the domain point `z`, and with `A`, `A'`, `G`, `G'` continuous in
`(z, y)` on `U × V` and `A` bounded. Then the quasilinear section is strictly differentiable at
every `x₀ ∈ X`, and its derivative is the linearization
`h ↦ h_s + A(u₀) h_t + (A'(u₀) h) (b + ξ₀_t) + G'(u₀) h` at `x₀`. -/
theorem hasStrictFDerivAt_quasilinearSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hA'u : UniformEquicontinuous A') (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') (x₀ : X) :
    HasStrictFDerivAt (quasilinearSection e A G w b)
      (quasilinearLinearization e A A' G' w b x₀) x₀ := by
  have hAL (z : ℝ × ℝ) : LipschitzWith K (A z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hA z) (hA'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (G z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  set E := ‖e‖
  have hE : 0 ≤ E := norm_nonneg e
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  -- The scale `ε` of the Taylor remainders, the radius `δ` of uniform continuity of `A'` and `G'`
  -- at that scale, and the radius `r` in `X` within which both estimates apply.
  set ε := c / (2 * (B + 1 + E * (‖x₀‖ + 1)))
  have hε : 0 < ε := by positivity
  obtain ⟨δA, hδA, hA'δ⟩ :=
    (uniformEquicontinuous_iff (X := V →L[ℝ] V →L[ℝ] V) (Y := V) (F := A')).1 hA'u ε hε
  obtain ⟨δG, hδG, hG'δ⟩ :=
    (uniformEquicontinuous_iff (X := V →L[ℝ] V) (Y := V) (F := G')).1 hG'u ε hε
  set δ := min δA δG
  have hδ : 0 < δ := lt_min hδA hδG
  set r := min 1 (min (δ / (E + 1)) (c / (4 * (K * E + 1))))
  have hr : 0 < r := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hrδ : r ≤ δ / (E + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hrc : r ≤ c / (4 * (K * E + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, ?_⟩
  rintro ⟨x₁, x₂⟩ hx
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hx
  obtain ⟨h₁, h₂⟩ := hx
  simp only at h₁ h₂
  have hmA := norm_sub_sub_apply_le (w := w) hA hδ
    (fun y y' h ↦ hA'δ y y' (h.trans_le (min_le_left _ _))) hrδ h₁ h₂
  have hmG := norm_sub_sub_apply_le (w := w) hG hδ
    (fun y y' h ↦ hG'δ y y' (h.trans_le (min_le_right _ _))) hrδ h₁ h₂
  refine (norm_remainder_le he hU hAc hGc hA'c hG'c hw hb hbB hAC hAL hGL hA'K hG'K hε.le
    hmA hmG).trans ?_
  have hx₂ : ‖x₂‖ ≤ ‖x₀‖ + 1 := by
    have := norm_le_insert' x₂ x₀
    linarith [min_le_left 1 (min (δ / (E + 1)) (c / (4 * (K * E + 1))))]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left
    (mul_add_div_mul_le hB hE hc h₁ h₂ hrc (norm_nonneg _) hx₂) (norm_nonneg _)

/-! ### Affine dependence on the zeroth-order coefficient -/

/-- **The quasilinear section is affine in its zeroth-order coefficient.** Let `e` give continuous
representatives of the values of the elements of `X`, let `b` and `A` be bounded, and let `A`, `G`
and finitely many further zeroth-order coefficients `Gᵢ` be continuous in `(z, y)` on `U × V` and
Lipschitz in `y` uniformly in `z`. Then for all weights `cᵢ` the section of the coefficient
`G + ∑ cᵢ (Gᵢ - G)` is `S_G + ∑ cᵢ (S_{Gᵢ} - S_G)`, where `S_G` is the section of `G`. -/
theorem quasilinearSection_add_sum_smul_sub {ι : Type*} [Fintype ι] {Gs : ι → ℝ × ℝ → V → V}
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hGs : ∀ i, ContinuousOn (Function.uncurry (Gs i)) (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hAL : ∀ z, LipschitzWith K (A z)) (hGL : ∀ z, LipschitzWith L (G z))
    (hGsL : ∀ i z, LipschitzWith (Ls i) (Gs i z)) (c : ι → ℝ) (x : X) :
    quasilinearSection e A (fun z y ↦ G z y + ∑ i, c i • (Gs i z y - G z y)) w b x =
      quasilinearSection e A G w b x +
        ∑ i, c i • (quasilinearSection e A (Gs i) w b x - quasilinearSection e A G w b x) := by
  -- The pointwise expressions are already related by the same affine combination.
  have hfun : sectionFun e A (fun z y ↦ G z y + ∑ i, c i • (Gs i z y - G z y)) w b x =
      sectionFun e A G w b x +
        ∑ i, c i • (sectionFun e A (Gs i) w b x - sectionFun e A G w b x) := by
    funext z
    simp only [sectionFun, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      add_sub_add_left_eq_sub]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have hmem := memLp_sectionFun he hU hA hG hw hb hbB hAC hAL hGL x
  have hmems (i : ι) := memLp_sectionFun he hU hA (hGs i) hw hb hbB hAC hAL (hGsL i) x
  have hmemc : MemLp (sectionFun e A (fun z y ↦ G z y + ∑ i, c i • (Gs i z y - G z y)) w b x)
      p μ := by
    rw [hfun]
    exact hmem.add (memLp_finsetSum' _ fun i _ ↦ ((hmems i).sub hmem).const_smul (c i))
  have h₀ : quasilinearSection e A G w b x = hmem.toLp _ := by simp [quasilinearSection, hmem]
  have hs (i : ι) : quasilinearSection e A (Gs i) w b x = (hmems i).toLp _ := by
    simp [quasilinearSection, hmems i]
  have hc : quasilinearSection e A (fun z y ↦ G z y + ∑ i, c i • (Gs i z y - G z y)) w b x =
      hmemc.toLp _ := by
    simp [quasilinearSection, hmemc]
  simp only [hc, h₀, hs]
  refine Lp.ext ?_
  filter_upwards [hmemc.coeFn_toLp, Lp.coeFn_add (hmem.toLp _)
      (∑ i, c i • ((hmems i).toLp _ - hmem.toLp _)),
    Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ c i • ((hmems i).toLp _ - hmem.toLp _),
    hmem.coeFn_toLp, ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) ((hmems i).toLp _ - hmem.toLp _),
    ae_all_iff.2 fun i ↦ Lp.coeFn_sub ((hmems i).toLp _) (hmem.toLp _),
    ae_all_iff.2 fun i ↦ (hmems i).coeFn_toLp] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, hfun]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, h₄, h₅, h₆, h₇]

/-! ### The second derivative -/

section SecondDerivative

/- The operator-space shortcuts of `TauCeti.Analysis.Normed.Operator.Trilinear`, under which
instance search finds the norm on the space `V →L[ℝ] V →L[ℝ] V →L[ℝ] V` of second derivatives of
an operator-valued coefficient. -/
attribute [local instance] instNormedAddCommGroupBilinOp instNormedSpaceBilinOp
  instNormedAddCommGroupTrilinOp instNormedSpaceTrilinOp

variable {A'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
  {M N : ℝ≥0}

/-- The pointwise expression
`(A'(u₀) κ) η_t + (A'(u₀) η) κ_t + (A''(u₀) κ η) (b + ξ₀_t) + G''(u₀) κ η` of the second derivative
at `x₀` of the quasilinear section, applied to `k` and `h`, with `u₀ = w + ξ₀`. The values `κ` of
`k` and `η` of `h` are read through their continuous representatives, the slots `κ_t`, `η_t`
through their jets. -/
private def secondFun (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V)
    (A'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V) (G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V)
    (w b : ℝ × ℝ → V) (x₀ k h : X) (z : ℝ × ℝ) : V :=
  A' z (w z + e x₀ z) (e k z) ((h : Lp (V × V × V) p μ) z).2.2 +
    A' z (w z + e x₀ z) (e h z) ((k : Lp (V × V × V) p μ) z).2.2 +
    A'' z (w z + e x₀ z) (e k z) (e h z) (b z + ((x₀ : Lp (V × V × V) p μ) z).2.2) +
    G'' z (w z + e x₀ z) (e k z) (e h z)

/-- The pointwise bound on the expression of the second derivative: where the value `η` of `h` is
bounded by the jet of `h`, the expression is at most
`(K + M B + N) ‖κ‖_∞ ‖h‖ + K ‖η‖_∞ ‖k‖ + M ‖κ‖_∞ ‖η‖_∞ ‖x₀‖`, the jets being measured pointwise. -/
private theorem norm_secondFun_le (hbB : ∀ z, ‖b z‖ ≤ B) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hA''K : ∀ z y, ‖A'' z y‖ ≤ M) (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (x₀ k h : X) (z : ℝ × ℝ)
    (hη : ‖e h z‖ ≤ ‖(h : Lp (V × V × V) p μ) z‖) :
    ‖secondFun e A' A'' G'' w b x₀ k h z‖ ≤
      (K + M * B + N) * ‖e k‖ * ‖(h : Lp (V × V × V) p μ) z‖ +
        K * ‖e h‖ * ‖(k : Lp (V × V × V) p μ) z‖ +
        M * ‖e k‖ * ‖e h‖ * ‖(x₀ : Lp (V × V × V) p μ) z‖ := by
  set vh := (h : Lp (V × V × V) p μ) z
  set vk := (k : Lp (V × V × V) p μ) z
  set v₀ := (x₀ : Lp (V × V × V) p μ) z
  set u₀ := w z + e x₀ z
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB z)
  have hκ : ‖e k z‖ ≤ ‖e k‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
  have hη' : ‖e h z‖ ≤ ‖e h‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
  have hh : ‖vh.2.2‖ ≤ ‖vh‖ := Prod.norm_snd_snd_le vh
  have hk : ‖vk.2.2‖ ≤ ‖vk‖ := Prod.norm_snd_snd_le vk
  have h₀ : ‖b z + v₀.2.2‖ ≤ B + ‖v₀‖ := norm_add_snd_snd_le hbB z v₀
  have hA'u := hA'K z u₀
  have hA''u := hA''K z u₀
  have hG''u := hG''K z u₀
  have t₁ : ‖A' z u₀ (e k z) vh.2.2‖ ≤ K * ‖e k‖ * ‖vh‖ :=
    ((A' z u₀).le_opNorm₂ _ _).trans (by gcongr)
  have t₂ : ‖A' z u₀ (e h z) vk.2.2‖ ≤ K * ‖e h‖ * ‖vk‖ :=
    ((A' z u₀).le_opNorm₂ _ _).trans (by gcongr)
  have t₃ : ‖A'' z u₀ (e k z) (e h z) (b z + v₀.2.2)‖ ≤
      M * B * ‖e k‖ * ‖vh‖ + M * ‖e k‖ * ‖e h‖ * ‖v₀‖ := by
    calc _ ≤ ‖A'' z u₀ (e k z) (e h z)‖ * ‖b z + v₀.2.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A'' z u₀‖ * ‖e k z‖ * ‖e h z‖ * (B + ‖v₀‖) := by
          gcongr
          exact (A'' z u₀).le_opNorm₂ _ _
      _ ≤ M * ‖e k‖ * ‖e h z‖ * (B + ‖v₀‖) := by gcongr
      _ = M * B * ‖e k‖ * ‖e h z‖ + M * ‖e k‖ * ‖e h z‖ * ‖v₀‖ := by ring
      _ ≤ M * B * ‖e k‖ * ‖vh‖ + M * ‖e k‖ * ‖e h‖ * ‖v₀‖ := by gcongr
  have t₄ : ‖G'' z u₀ (e k z) (e h z)‖ ≤ N * ‖e k‖ * ‖vh‖ :=
    ((G'' z u₀).le_opNorm₂ _ _).trans (by gcongr)
  have htri : ‖secondFun e A' A'' G'' w b x₀ k h z‖ ≤ ‖A' z u₀ (e k z) vh.2.2‖ +
      ‖A' z u₀ (e h z) vk.2.2‖ + ‖A'' z u₀ (e k z) (e h z) (b z + v₀.2.2)‖ +
      ‖G'' z u₀ (e k z) (e h z)‖ := norm_add₄_le
  linarith

/-- The pointwise expression of the second derivative at `x₀`, applied to `k` and `h`, is a.e.
strongly measurable. -/
private theorem aestronglyMeasurable_secondFun
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hA''c : ContinuousOn (Function.uncurry A'') (U ×ˢ univ))
    (hG''c : ContinuousOn (Function.uncurry G'') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) (x₀ k h : X) :
    AEStronglyMeasurable (secondFun e A' A'' G'' w b x₀ k h) μ := by
  have hu₀ : AEStronglyMeasurable (fun z ↦ w z + e x₀ z) μ :=
    hw.add (e x₀).continuous.aestronglyMeasurable
  have hx₀ := Lp.aestronglyMeasurable (x₀ : Lp (V × V × V) p μ)
  have hj := Lp.aestronglyMeasurable (h : Lp (V × V × V) p μ)
  have hjk := Lp.aestronglyMeasurable (k : Lp (V × V × V) p μ)
  have hek := (e k).continuous.aestronglyMeasurable (μ := μ)
  have heh := (e h).continuous.aestronglyMeasurable (μ := μ)
  -- As in `aestronglyMeasurable_linFun`, the evaluations of operator-valued coefficients go
  -- through `Continuous.clm_apply`, since `aestronglyMeasurable_comp₂` of
  -- `ContinuousLinearMap.apply` does not unify the topologies on iterated operator spaces.
  have hA'u := aestronglyMeasurable_comp_uncurry hU hA'c hu₀
  have hA''u := aestronglyMeasurable_comp_uncurry hU hA''c hu₀
  have hG''u := aestronglyMeasurable_comp_uncurry hU hG''c hu₀
  have hA'k := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hA'u hek
  have hA'h := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hA'u heh
  have hA''kh := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hA''u hek) heh
  have hG''kh := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hG''u hek) heh
  exact (((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂ hj.snd.snd hA'k).add
    ((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂ hjk.snd.snd hA'h)).add
    ((ContinuousLinearMap.apply ℝ V).aestronglyMeasurable_comp₂ (hb.add hx₀.snd.snd) hA''kh)
    |>.add hG''kh

/-- The continuous representative of the value of `h` is almost everywhere bounded by the jet of
`h`. -/
private theorem ae_norm_apply_le (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (h : X) : ∀ᵐ z ∂μ, ‖e h z‖ ≤ ‖(h : Lp (V × V × V) p μ) z‖ := by
  filter_upwards [he h] with z hz
  rw [← hz]
  exact norm_fst_le _

/-- Under bounds on `b`, `A'`, `A''` and `G''`, the pointwise expression of the second derivative
lies in `Lᵖ`. -/
private theorem memLp_secondFun
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hA''c : ContinuousOn (Function.uncurry A'') (U ×ˢ univ))
    (hG''c : ContinuousOn (Function.uncurry G'') (U ×ˢ univ)) (hw : AEStronglyMeasurable w μ)
    (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hA''K : ∀ z y, ‖A'' z y‖ ≤ M) (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (x₀ k h : X) :
    MemLp (secondFun e A' A'' G'' w b x₀ k h) p μ := by
  have hg : MemLp (fun z ↦ (K + M * B + N) * ‖e k‖ * ‖(h : Lp (V × V × V) p μ) z‖ +
      K * ‖e h‖ * ‖(k : Lp (V × V × V) p μ) z‖ +
      M * ‖e k‖ * ‖e h‖ * ‖(x₀ : Lp (V × V × V) p μ) z‖) p μ :=
    (((Lp.memLp _).norm.const_mul _).add ((Lp.memLp _).norm.const_mul _)).add
      ((Lp.memLp _).norm.const_mul _)
  refine hg.of_le (aestronglyMeasurable_secondFun hU hA'c hA''c hG''c hw hb x₀ k h) ?_
  filter_upwards [ae_norm_apply_le he h] with z hz
  exact (norm_secondFun_le hbB hA'K hA''K hG''K x₀ k h z hz).trans (Real.le_norm_self _)

/-- The norm bound `‖e‖ (2 K + M B + N + M ‖e‖ ‖x₀‖) ‖k‖ ‖h‖` on the class of the pointwise
expression of the second derivative. -/
private theorem norm_toLp_secondFun_le
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hbB : ∀ z, ‖b z‖ ≤ B)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hA''K : ∀ z y, ‖A'' z y‖ ≤ M) (hG''K : ∀ z y, ‖G'' z y‖ ≤ N)
    {x₀ k h : X} (hmem : MemLp (secondFun e A' A'' G'' w b x₀ k h) p μ) :
    ‖hmem.toLp _‖ ≤ ‖e‖ * (2 * K + M * B + N + M * ‖e‖ * ‖x₀‖) * ‖k‖ * ‖h‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  have hle := Lp.norm_le_add_add_of_ae_norm_le (f := hmem.toLp _)
    (g := (h : Lp (V × V × V) p μ)) (h := (k : Lp (V × V × V) p μ))
    (k := (x₀ : Lp (V × V × V) p μ)) (a := (K + M * B + N) * ‖e k‖) (b := K * ‖e h‖)
    (c := M * ‖e k‖ * ‖e h‖) (by positivity) (by positivity) (by positivity) (by
      filter_upwards [hmem.coeFn_toLp, ae_norm_apply_le he h] with z hz hη
      rw [hz]
      exact norm_secondFun_le hbB hA'K hA''K hG''K x₀ k h z hη)
  have hk := e.le_opNorm k
  have hh := e.le_opNorm h
  simp only [Submodule.norm_coe] at hle
  calc ‖hmem.toLp _‖ ≤ (K + M * B + N) * ‖e k‖ * ‖h‖ + K * ‖e h‖ * ‖k‖ +
        M * ‖e k‖ * ‖e h‖ * ‖x₀‖ := hle
    _ ≤ (K + M * B + N) * (‖e‖ * ‖k‖) * ‖h‖ + K * (‖e‖ * ‖h‖) * ‖k‖ +
        M * (‖e‖ * ‖k‖) * (‖e‖ * ‖h‖) * ‖x₀‖ := by gcongr
    _ = _ := by ring

/-- The pointwise expression of the second derivative is almost everywhere linear in its first
argument `k`. -/
private theorem secondFun_smul_add_smul_left (x₀ : X) (c d : ℝ) (k₁ k₂ h : X) :
    secondFun e A' A'' G'' w b x₀ (c • k₁ + d • k₂) h =ᵐ[μ]
      c • secondFun e A' A'' G'' w b x₀ k₁ h + d • secondFun e A' A'' G'' w b x₀ k₂ h := by
  filter_upwards [Lp.coeFn_add (c • (k₁ : Lp (V × V × V) p μ)) (d • (k₂ : Lp (V × V × V) p μ)),
    Lp.coeFn_smul c (k₁ : Lp (V × V × V) p μ), Lp.coeFn_smul d (k₂ : Lp (V × V × V) p μ)]
    with z e₁ e₂ e₃
  simp only [secondFun, Submodule.coe_add, Submodule.coe_smul, e₁, e₂, e₃, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, Prod.snd_add, Prod.smul_snd, add_apply, smul_apply, smul_add]
  abel

/-- The pointwise expression of the second derivative is almost everywhere linear in its second
argument `h`. -/
private theorem secondFun_smul_add_smul_right (x₀ : X) (c d : ℝ) (k h₁ h₂ : X) :
    secondFun e A' A'' G'' w b x₀ k (c • h₁ + d • h₂) =ᵐ[μ]
      c • secondFun e A' A'' G'' w b x₀ k h₁ + d • secondFun e A' A'' G'' w b x₀ k h₂ := by
  filter_upwards [Lp.coeFn_add (c • (h₁ : Lp (V × V × V) p μ)) (d • (h₂ : Lp (V × V × V) p μ)),
    Lp.coeFn_smul c (h₁ : Lp (V × V × V) p μ), Lp.coeFn_smul d (h₂ : Lp (V × V × V) p μ)]
    with z e₁ e₂ e₃
  simp only [secondFun, Submodule.coe_add, Submodule.coe_smul, e₁, e₂, e₃, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, Prod.snd_add, Prod.smul_snd, add_apply, smul_apply, smul_add]
  abel

/-- Under bounds on `b`, `A'`, `A''` and `G''`, the pointwise expression of the second derivative
at `x₀` is the pointwise expression of a continuous bilinear map from `X` to `Lᵖ`. -/
private theorem exists_secondFun
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hA''c : ContinuousOn (Function.uncurry A'') (U ×ˢ univ))
    (hG''c : ContinuousOn (Function.uncurry G'') (U ×ˢ univ)) (hw : AEStronglyMeasurable w μ)
    (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hA''K : ∀ z y, ‖A'' z y‖ ≤ M) (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (x₀ : X) :
    ∃ T : X →L[ℝ] X →L[ℝ] Lp V p μ, ∀ k h, T k h =ᵐ[μ] secondFun e A' A'' G'' w b x₀ k h := by
  have hmem := memLp_secondFun he hU hA'c hA''c hG''c hw hb hbB hA'K hA''K hG''K x₀
  -- Each field reduces, through `MemLp.toLp_congr`, to the a.e. linearity in one slot.
  let T : X →ₗ[ℝ] X →ₗ[ℝ] Lp V p μ := LinearMap.mk₂ ℝ (fun k h ↦ (hmem k h).toLp _)
    (fun k₁ k₂ h ↦ ((hmem _ h).toLp_congr ((hmem k₁ h).add (hmem k₂ h))
      (by simpa using secondFun_smul_add_smul_left x₀ 1 1 k₁ k₂ h)).trans
        ((hmem k₁ h).toLp_add (hmem k₂ h)))
    (fun c k h ↦ ((hmem _ h).toLp_congr ((hmem k h).const_smul c)
      (by simpa using secondFun_smul_add_smul_left x₀ c 0 k k h)).trans
        ((hmem k h).toLp_const_smul c))
    (fun k h₁ h₂ ↦ ((hmem k _).toLp_congr ((hmem k h₁).add (hmem k h₂))
      (by simpa using secondFun_smul_add_smul_right x₀ 1 1 k h₁ h₂)).trans
        ((hmem k h₁).toLp_add (hmem k h₂)))
    (fun c k h ↦ ((hmem k _).toLp_congr ((hmem k h).const_smul c)
      (by simpa using secondFun_smul_add_smul_right x₀ c 0 k h h)).trans
        ((hmem k h).toLp_const_smul c))
  exact ⟨T.mkContinuous₂ (‖e‖ * (2 * K + M * B + N + M * ‖e‖ * ‖x₀‖)) fun k h ↦
    norm_toLp_secondFun_le he hbB hA'K hA''K hG''K (hmem k h),
    fun k h ↦ (hmem k h).coeFn_toLp⟩

open scoped Classical in
/-- **The second derivative of the quasilinear section** at `x₀ = (ξ₀, ξ₀_s, ξ₀_t)`: the
continuous bilinear map from `X` to `Lᵖ(μ)` sending `k` and `h`, with values `κ` and `η`, to the
class of `(A'(u₀) κ) η_t + (A'(u₀) η) κ_t + (A''(u₀) κ η) (b + ξ₀_t) + G''(u₀) κ η`, with
`u₀ = w + ξ₀` and `A''`, `G''` the derivatives of `A'`, `G'` in the value. The values are read
through the continuous representatives `e k`, `e h`. When no continuous bilinear map with this
pointwise expression exists, it is `0`; under the bounds of
`TauCeti.quasilinearSecondDerivative_apply_ae` one exists, and it is unique. Under the hypotheses
of `TauCeti.hasStrictFDerivAt_quasilinearLinearization` it is the strict derivative at `x₀` of the
linearization `TauCeti.quasilinearLinearization`. -/
def quasilinearSecondDerivative (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V) (A'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V)
    (G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V) (w b : ℝ × ℝ → V) (x₀ : X) :
    X →L[ℝ] X →L[ℝ] Lp V p μ :=
  if H : ∃ T : X →L[ℝ] X →L[ℝ] Lp V p μ, ∀ k h, T k h =ᵐ[μ] secondFun e A' A'' G'' w b x₀ k h then
    H.choose
  else 0

/-- **The pointwise formula of the second derivative.** Let `e` give continuous representatives
of the values of the elements of `X`. For coefficients `A'`, `A''`, `G''` continuous in `(z, y)` on
`U × V` and bounded, and `b` bounded, the second derivative at `x₀ = (ξ₀, ξ₀_s, ξ₀_t)` applied to
`k` and `h`, with values `κ`, `η` and `t`-slots `κ_t`, `η_t`, is almost everywhere
`(A'(u₀) κ) η_t + (A'(u₀) η) κ_t + (A''(u₀) κ η) (b + ξ₀_t) + G''(u₀) κ η`, with `u₀ = w + ξ₀`, the
values being read through the continuous representatives. -/
theorem quasilinearSecondDerivative_apply_ae
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hA''c : ContinuousOn (Function.uncurry A'') (U ×ˢ univ))
    (hG''c : ContinuousOn (Function.uncurry G'') (U ×ˢ univ)) (hw : AEStronglyMeasurable w μ)
    (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hA''K : ∀ z y, ‖A'' z y‖ ≤ M) (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (x₀ k h : X) :
    quasilinearSecondDerivative e A' A'' G'' w b x₀ k h =ᵐ[μ] fun z ↦
      A' z (w z + e x₀ z) (e k z) ((h : Lp (V × V × V) p μ) z).2.2 +
        A' z (w z + e x₀ z) (e h z) ((k : Lp (V × V × V) p μ) z).2.2 +
        A'' z (w z + e x₀ z) (e k z) (e h z) (b z + ((x₀ : Lp (V × V × V) p μ) z).2.2) +
        G'' z (w z + e x₀ z) (e k z) (e h z) := by
  have H := exists_secondFun he hU hA'c hA''c hG''c hw hb hbB hA'K hA''K hG''K x₀
  rw [quasilinearSecondDerivative, dite_eq_left_of_eq_true (eq_true H)]
  exact H.choose_spec k h

/-! ### Strict differentiability of the linearization -/

/-- The pointwise algebra of the remainder of the linearization: with `vk = v₁ - v₂`, the remainder
`D(x₁) h - D(x₂) h - D²(x₀)(x₁ - x₂, h)` at a point is the sum of the Taylor remainder of `A`
applied to `vh_t`, the Taylor remainder of `A'` applied to `η` and `b + v₀_t`,
`(A'(u₁) - A'(u₀)) η (v₁ - v₂)_t`, `(A'(u₁) - A'(u₂)) η (v₂ - v₀)_t` and the Taylor remainder of
`G'` applied to `η`, with `uᵢ = w + ξᵢ`. -/
private theorem secondRemainder_eq (z : ℝ × ℝ) {ξ₀ ξ₁ ξ₂ η : V} {v₀ v₁ v₂ vh vk : V × V × V}
    (hvk : vk = v₁ - v₂) :
    vh.2.1 + A z (w z + ξ₁) vh.2.2 + A' z (w z + ξ₁) η (b z) + G' z (w z + ξ₁) η +
        A' z (w z + ξ₁) η v₁.2.2 -
        (vh.2.1 + A z (w z + ξ₂) vh.2.2 + A' z (w z + ξ₂) η (b z) + G' z (w z + ξ₂) η +
          A' z (w z + ξ₂) η v₂.2.2) -
        (A' z (w z + ξ₀) (ξ₁ - ξ₂) vh.2.2 + A' z (w z + ξ₀) η vk.2.2 +
          A'' z (w z + ξ₀) (ξ₁ - ξ₂) η (b z + v₀.2.2) + G'' z (w z + ξ₀) (ξ₁ - ξ₂) η) =
      (A z (w z + ξ₁) - A z (w z + ξ₂) - A' z (w z + ξ₀) (ξ₁ - ξ₂)) vh.2.2 +
        (A' z (w z + ξ₁) - A' z (w z + ξ₂) - A'' z (w z + ξ₀) (ξ₁ - ξ₂)) η (b z + v₀.2.2) +
        (A' z (w z + ξ₁) - A' z (w z + ξ₀)) η (v₁.2.2 - v₂.2.2) +
        (A' z (w z + ξ₁) - A' z (w z + ξ₂)) η (v₂.2.2 - v₀.2.2) +
        (G' z (w z + ξ₁) - G' z (w z + ξ₂) - G'' z (w z + ξ₀) (ξ₁ - ξ₂)) η := by
  rw [hvk]
  simp only [Prod.snd_sub, map_sub, map_add, sub_apply]
  abel

/-- For `A'` that is `M`-Lipschitz in the value, `‖(A'(w + ξ) - A'(w + ξ')) η v‖ ≤ M a c d` when
`‖ξ - ξ'‖ ≤ a`, `‖η‖ ≤ c` and `‖v‖ ≤ d`. -/
private theorem norm_sub_apply_apply_le (hA'L : ∀ z, LipschitzWith M (A' z)) (z : ℝ × ℝ)
    {ξ ξ' η v : V} {a c d : ℝ} (ha : ‖ξ - ξ'‖ ≤ a) (hc : ‖η‖ ≤ c) (hd : ‖v‖ ≤ d) :
    ‖(A' z (w z + ξ) - A' z (w z + ξ')) η v‖ ≤ M * a * c * d := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  calc _ ≤ ‖A' z (w z + ξ) - A' z (w z + ξ')‖ * ‖η‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ M * a * c * d := by
        gcongr
        refine ((hA'L z).norm_sub_le _ _).trans ?_
        rw [add_sub_add_left_eq_sub]
        gcongr

/-- The pointwise bound on the remainder of the linearization. Let `vᵢ` be the jets of `x₀`, `x₁`,
`x₂` at a point, `ξᵢ` their values, `vk = v₁ - v₂`, `vm = v₂ - v₀`, and let `vh` be the jet and `η`
the value of `h`. Bounding each of the five terms of `secondRemainder_eq` gives the stated estimate
of `D(x₁) h - D(x₂) h - D²(x₀)(x₁ - x₂, h)` at that point, given bounds `a₁` on `‖ξ₁ - ξ₀‖`, `a₂`
on `‖ξ₁ - ξ₂‖` and `c` on `‖η‖`, and a bound `ε ‖ξ₁ - ξ₂‖` on the Taylor remainders. -/
private theorem norm_secondRemainder_apply_le (hbB : ∀ z, ‖b z‖ ≤ B)
    (hA'L : ∀ z, LipschitzWith M (A' z)) (z : ℝ × ℝ) {ξ₀ ξ₁ ξ₂ η : V}
    {v₀ v₁ v₂ vh vk vm : V × V × V} (hvk : vk = v₁ - v₂) (hvm : vm = v₂ - v₀) {ε a₁ a₂ c : ℝ}
    (hε : 0 ≤ ε) (ha₁ : ‖ξ₁ - ξ₀‖ ≤ a₁) (ha₂ : ‖ξ₁ - ξ₂‖ ≤ a₂) (hc : ‖η‖ ≤ c)
    (hηv : ‖η‖ ≤ ‖vh‖)
    (hmA : ‖A z (w z + ξ₁) - A z (w z + ξ₂) - A' z (w z + ξ₀) (ξ₁ - ξ₂)‖ ≤ ε * ‖ξ₁ - ξ₂‖)
    (hmA' : ‖A' z (w z + ξ₁) - A' z (w z + ξ₂) - A'' z (w z + ξ₀) (ξ₁ - ξ₂)‖ ≤ ε * ‖ξ₁ - ξ₂‖)
    (hmG' : ‖G' z (w z + ξ₁) - G' z (w z + ξ₂) - G'' z (w z + ξ₀) (ξ₁ - ξ₂)‖ ≤
      ε * ‖ξ₁ - ξ₂‖) :
    ‖vh.2.1 + A z (w z + ξ₁) vh.2.2 + A' z (w z + ξ₁) η (b z) + G' z (w z + ξ₁) η +
        A' z (w z + ξ₁) η v₁.2.2 -
        (vh.2.1 + A z (w z + ξ₂) vh.2.2 + A' z (w z + ξ₂) η (b z) + G' z (w z + ξ₂) η +
          A' z (w z + ξ₂) η v₂.2.2) -
        (A' z (w z + ξ₀) (ξ₁ - ξ₂) vh.2.2 + A' z (w z + ξ₀) η vk.2.2 +
          A'' z (w z + ξ₀) (ξ₁ - ξ₂) η (b z + v₀.2.2) + G'' z (w z + ξ₀) (ξ₁ - ξ₂) η)‖ ≤
      ε * a₂ * (B + 2) * ‖vh‖ + ε * a₂ * c * ‖v₀‖ + M * a₁ * c * ‖vk‖ + M * a₂ * c * ‖vm‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB z)
  have ha₂0 : 0 ≤ a₂ := (norm_nonneg _).trans ha₂
  have hh : ‖vh.2.2‖ ≤ ‖vh‖ := Prod.norm_snd_snd_le vh
  have hk : ‖v₁.2.2 - v₂.2.2‖ ≤ ‖vk‖ := by
    rw [hvk]
    exact Prod.norm_snd_snd_le (v₁ - v₂)
  have hm : ‖v₂.2.2 - v₀.2.2‖ ≤ ‖vm‖ := by
    rw [hvm]
    exact Prod.norm_snd_snd_le (v₂ - v₀)
  have h₀ : ‖b z + v₀.2.2‖ ≤ B + ‖v₀‖ := norm_add_snd_snd_le hbB z v₀
  rw [secondRemainder_eq z hvk]
  have t₁ : ‖(A z (w z + ξ₁) - A z (w z + ξ₂) - A' z (w z + ξ₀) (ξ₁ - ξ₂)) vh.2.2‖ ≤
      ε * a₂ * ‖vh‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hmA.trans (by gcongr)) hh (norm_nonneg _) (by positivity))
  have t₂ : ‖(A' z (w z + ξ₁) - A' z (w z + ξ₂) - A'' z (w z + ξ₀) (ξ₁ - ξ₂)) η
      (b z + v₀.2.2)‖ ≤ ε * a₂ * B * ‖vh‖ + ε * a₂ * c * ‖v₀‖ := by
    calc _ ≤ ‖A' z (w z + ξ₁) - A' z (w z + ξ₂) - A'' z (w z + ξ₀) (ξ₁ - ξ₂)‖ * ‖η‖ *
          ‖b z + v₀.2.2‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ε * a₂ * ‖η‖ * (B + ‖v₀‖) := by
          gcongr
          exact hmA'.trans (by gcongr)
      _ = ε * a₂ * B * ‖η‖ + ε * a₂ * ‖η‖ * ‖v₀‖ := by ring
      _ ≤ ε * a₂ * B * ‖vh‖ + ε * a₂ * c * ‖v₀‖ := by gcongr
  have t₃ := norm_sub_apply_apply_le (w := w) hA'L z ha₁ hc hk
  have t₄ := norm_sub_apply_apply_le (w := w) hA'L z ha₂ hc hm
  have t₅ : ‖(G' z (w z + ξ₁) - G' z (w z + ξ₂) - G'' z (w z + ξ₀) (ξ₁ - ξ₂)) η‖ ≤
      ε * a₂ * ‖vh‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hmG'.trans (by gcongr)) hηv (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ?_
  have := norm_add₄_le (a := (A z (w z + ξ₁) - A z (w z + ξ₂) - A' z (w z + ξ₀) (ξ₁ - ξ₂)) vh.2.2)
    (b := (A' z (w z + ξ₁) - A' z (w z + ξ₂) - A'' z (w z + ξ₀) (ξ₁ - ξ₂)) η (b z + v₀.2.2))
    (c := (A' z (w z + ξ₁) - A' z (w z + ξ₀)) η (v₁.2.2 - v₂.2.2))
    (d := (A' z (w z + ξ₁) - A' z (w z + ξ₂)) η (v₂.2.2 - v₀.2.2))
  linarith

/-- **The remainder of the linearization.** Let `ε ≥ 0` bound the Taylor remainders of `A`, `A'`
and `G'` between the values `w + ξ₂` and `w + ξ₁` of `x₂` and `x₁`, relative to the derivatives
at the value `w + ξ₀` of `x₀`. Then the remainder `D(x₁) h - D(x₂) h - D²(x₀)(x₁ - x₂, h)` of the
linearization `D` with respect to the second derivative `D²` at `x₀` has norm at most
`‖x₁ - x₂‖ ‖h‖ (ε E (B + 2 + E ‖x₀‖) + M E² (‖x₁ - x₀‖ + ‖x₂ - x₀‖))`, with `E` the norm of
`e`. -/
private theorem norm_secondRemainder_le
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hA''c : ContinuousOn (Function.uncurry A'') (U ×ˢ univ))
    (hG''c : ContinuousOn (Function.uncurry G'') (U ×ˢ univ)) (hw : AEStronglyMeasurable w μ)
    (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hA'L : ∀ z, LipschitzWith M (A' z))
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hA''K : ∀ z y, ‖A'' z y‖ ≤ M)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) {x₀ x₁ x₂ : X} {ε : ℝ} (hε : 0 ≤ ε)
    (hmA : ∀ z, ‖A z (w z + e x₁ z) - A z (w z + e x₂ z) -
      A' z (w z + e x₀ z) (e x₁ z - e x₂ z)‖ ≤ ε * ‖e x₁ z - e x₂ z‖)
    (hmA' : ∀ z, ‖A' z (w z + e x₁ z) - A' z (w z + e x₂ z) -
      A'' z (w z + e x₀ z) (e x₁ z - e x₂ z)‖ ≤ ε * ‖e x₁ z - e x₂ z‖)
    (hmG' : ∀ z, ‖G' z (w z + e x₁ z) - G' z (w z + e x₂ z) -
      G'' z (w z + e x₀ z) (e x₁ z - e x₂ z)‖ ≤ ε * ‖e x₁ z - e x₂ z‖) (h : X) :
    ‖quasilinearLinearization e A A' G' w b x₁ h - quasilinearLinearization e A A' G' w b x₂ h -
        quasilinearSecondDerivative e A' A'' G'' w b x₀ (x₁ - x₂) h‖ ≤
      ‖x₁ - x₂‖ * ‖h‖ *
        (ε * ‖e‖ * (B + 2 + ‖e‖ * ‖x₀‖) + M * ‖e‖ ^ 2 * (‖x₁ - x₀‖ + ‖x₂ - x₀‖)) := by
  set E := ‖e‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  have key := Lp.norm_le_add_add_add_of_ae_norm_le
    (f := quasilinearLinearization e A A' G' w b x₁ h -
      quasilinearLinearization e A A' G' w b x₂ h -
      quasilinearSecondDerivative e A' A'' G'' w b x₀ (x₁ - x₂) h)
    (g := (h : Lp (V × V × V) p μ)) (h := (x₀ : Lp (V × V × V) p μ))
    (k := ((x₁ - x₂ : X) : Lp (V × V × V) p μ)) (l := ((x₂ - x₀ : X) : Lp (V × V × V) p μ))
    (a := ε * (E * ‖x₁ - x₂‖) * (B + 2)) (b := ε * (E * ‖x₁ - x₂‖) * (E * ‖h‖))
    (c := M * (E * ‖x₁ - x₀‖) * (E * ‖h‖)) (d := M * (E * ‖x₁ - x₂‖) * (E * ‖h‖))
    (by positivity) (by positivity) (by positivity) (by positivity) (by
      filter_upwards [Lp.coeFn_sub (quasilinearLinearization e A A' G' w b x₁ h -
          quasilinearLinearization e A A' G' w b x₂ h)
          (quasilinearSecondDerivative e A' A'' G'' w b x₀ (x₁ - x₂) h),
        Lp.coeFn_sub (quasilinearLinearization e A A' G' w b x₁ h)
          (quasilinearLinearization e A A' G' w b x₂ h),
        quasilinearLinearization_apply_ae hU hAc hA'c hG'c hw hb hbB hAC hA'K hG'K x₁ h,
        quasilinearLinearization_apply_ae hU hAc hA'c hG'c hw hb hbB hAC hA'K hG'K x₂ h,
        quasilinearSecondDerivative_apply_ae he hU hA'c hA''c hG''c hw hb hbB hA'K hA''K hG''K x₀
          (x₁ - x₂) h,
        Lp.coeFn_sub (x₁ : Lp (V × V × V) p μ) x₂, Lp.coeFn_sub (x₂ : Lp (V × V × V) p μ) x₀,
        he h] with z e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
      rw [map_sub e, sub_apply] at e₅
      rw [e₁, Pi.sub_apply, e₂, Pi.sub_apply, e₃, e₄, e₅, e₈]
      refine norm_secondRemainder_apply_le hbB hA'L z
        (vk := ((x₁ - x₂ : X) : Lp (V × V × V) p μ) z)
        (vm := ((x₂ - x₀ : X) : Lp (V × V × V) p μ) z)
        (by rw [Submodule.coe_sub, e₆, Pi.sub_apply]) (by rw [Submodule.coe_sub, e₇, Pi.sub_apply])
        hε (e.norm_apply_sub_apply_le x₁ x₀ z) (e.norm_apply_sub_apply_le x₁ x₂ z)
        (((e h).norm_coe_le_norm z).trans (e.le_opNorm h)) (by rw [← e₈]; exact norm_fst_le _)
        (hmA z) (hmA' z) (hmG' z) |>.trans_eq ?_
      ring)
  refine key.trans_eq ?_
  simp only [Submodule.norm_coe]
  ring

/-- The constants of the second strict differentiability estimate: if `a₁, a₂ < r` with `r` at
most `c / (4 (M E² + 1))`, then `ε Q + M E² (a₁ + a₂) ≤ c` for `ε = c / (2 (Q + 1))` and
`Q ≥ 0`. -/
private theorem div_mul_add_mul_le {E Q c a₁ a₂ r : ℝ} (hQ : 0 ≤ Q) (hc : 0 < c) (h₁ : a₁ < r)
    (h₂ : a₂ < r) (hrc : r ≤ c / (4 * (M * E ^ 2 + 1))) :
    c / (2 * (Q + 1)) * Q + M * E ^ 2 * (a₁ + a₂) ≤ c := by
  have t₁ : M * E ^ 2 * (a₁ + a₂) ≤ c / 2 := by
    calc M * E ^ 2 * (a₁ + a₂) ≤ M * E ^ 2 * (2 * (c / (4 * (M * E ^ 2 + 1)))) := by
          gcongr
          linarith
      _ = c / 2 * (M * E ^ 2 / (M * E ^ 2 + 1)) := by field_simp; ring
      _ ≤ c / 2 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  have t₂ : c / (2 * (Q + 1)) * Q ≤ c / 2 := by
    calc c / (2 * (Q + 1)) * Q ≤ c / (2 * (Q + 1)) * (Q + 1) := by gcongr; linarith
      _ = c / 2 := by field_simp
  linarith

/-- **The linearization of the quasilinear section is strictly differentiable.** Let `e` give
continuous representatives of the values of the elements of `X`, and let `b` be bounded. Let the
coefficient `A` be bounded and differentiable in the value `y`, with a bounded derivative `A'`, and
let `A'` and the derivative `G'` of the zeroth-order coefficient, with `G'` bounded, be
differentiable in `y`, with derivatives `A''` and `G''` that are bounded and uniformly continuous
in `y` uniformly in the domain point `z`; let `A`, `A'`, `G'`, `A''`, `G''` be continuous in
`(z, y)` on `U × V`. Then the linearization `x₀ ↦ TauCeti.quasilinearLinearization e A A' G' w b x₀`
is strictly differentiable at every `x₀ ∈ X`, and its derivative is the second derivative
`k ↦ (h ↦ (A'(u₀) κ) η_t + (A'(u₀) η) κ_t + (A''(u₀) κ η) (b + ξ₀_t) + G''(u₀) κ η)`. -/
theorem hasStrictFDerivAt_quasilinearLinearization
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hA''c : ContinuousOn (Function.uncurry A'') (U ×ˢ univ))
    (hG''c : ContinuousOn (Function.uncurry G'') (U ×ˢ univ)) (hw : AEStronglyMeasurable w μ)
    (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hA' : ∀ z y, HasFDerivAt (A' z) (A'' z y) y) (hA''K : ∀ z y, ‖A'' z y‖ ≤ M)
    (hA''u : UniformEquicontinuous A'') (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y) (hG''K : ∀ z y, ‖G'' z y‖ ≤ N)
    (hG''u : UniformEquicontinuous G'') (x₀ : X) :
    HasStrictFDerivAt (quasilinearLinearization e A A' G' w b)
      (quasilinearSecondDerivative e A' A'' G'' w b x₀) x₀ := by
  have hA'L (z : ℝ × ℝ) : LipschitzWith M (A' z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hA' z) (hA''K z)
  have hA'u : UniformEquicontinuous A' := LipschitzWith.uniformEquicontinuous A' M hA'L
  set E := ‖e‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  -- The codomain is a space of operators; name it so that the normed instances are found.
  refine (hasStrictFDerivAt_iff_isLittleO (𝕜 := ℝ) (E := X) (F := X →L[ℝ] Lp V p μ)).2 ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- The scale `ε` of the Taylor remainders, the radius `δ` of uniform continuity of `A'`, `A''`
  -- and `G''` at that scale, and the radius `r` in `X` within which the estimates apply.
  set Q := E * (B + 2 + E * ‖x₀‖)
  have hQ : 0 ≤ Q := by positivity
  set ε := c / (2 * (Q + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, hA'δ⟩ :=
    (uniformEquicontinuous_iff (X := V →L[ℝ] V →L[ℝ] V) (Y := V) (F := A')).1 hA'u ε hε
  obtain ⟨δ₂, hδ₂, hA''δ⟩ :=
    (uniformEquicontinuous_iff (X := V →L[ℝ] V →L[ℝ] V →L[ℝ] V) (Y := V) (F := A'')).1
      hA''u ε hε
  obtain ⟨δ₃, hδ₃, hG''δ⟩ :=
    (uniformEquicontinuous_iff (X := V →L[ℝ] V →L[ℝ] V) (Y := V) (F := G'')).1 hG''u ε hε
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  set r := min (δ / (E + 1)) (c / (4 * (M * E ^ 2 + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrδ : r ≤ δ / (E + 1) := min_le_left _ _
  have hrc : r ≤ c / (4 * (M * E ^ 2 + 1)) := min_le_right _ _
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, ?_⟩
  rintro ⟨x₁, x₂⟩ hx
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hx
  obtain ⟨h₁, h₂⟩ := hx
  simp only at h₁ h₂
  have hmA := norm_sub_sub_apply_le (w := w) hA hδ
    (fun y y' h ↦ hA'δ y y' (h.trans_le (min_le_left _ _))) hrδ h₁ h₂
  have hmA' := norm_sub_sub_apply_le (w := w) hA' hδ
    (fun y y' h ↦ hA''δ y y' (h.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) hrδ h₁ h₂
  have hmG' := norm_sub_sub_apply_le (w := w) hG' hδ
    (fun y y' h ↦ hG''δ y y' (h.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) hrδ h₁
    h₂
  have hbound : ε * E * (B + 2 + E * ‖x₀‖) + M * E ^ 2 * (‖x₁ - x₀‖ + ‖x₂ - x₀‖) ≤ c := by
    rw [mul_assoc ε]
    exact div_mul_add_mul_le hQ hc h₁ h₂ hrc
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [sub_apply, sub_apply]
  refine (norm_secondRemainder_le he hU hAc hA'c hG'c hA''c hG''c hw hb hbB hAC hA'K hA'L hG'K hA''K
    hG''K hε.le hmA hmA' hmG' h).trans ?_
  calc ‖x₁ - x₂‖ * ‖h‖ * (ε * E * (B + 2 + E * ‖x₀‖) + M * E ^ 2 * (‖x₁ - x₀‖ + ‖x₂ - x₀‖))
      ≤ ‖x₁ - x₂‖ * ‖h‖ * c := by gcongr
    _ = c * ‖(x₁, x₂).1 - (x₁, x₂).2‖ * ‖h‖ := by ring

/-- **The quasilinear section is `C²`.** Let `e` give continuous representatives of the values of
the elements of `X`, and let `b` be bounded. Let the coefficients `A` and `G` be twice
differentiable in the value `y`, with `A`, `A'` and `G'` bounded, and with second derivatives
`A''` and `G''` that are bounded and uniformly continuous in `y` uniformly in the domain point `z`;
let `A`, `G` and their derivatives be continuous in `(z, y)` on `U × V`. Then the quasilinear
section is twice continuously differentiable. Its derivative is identified by
`TauCeti.hasStrictFDerivAt_quasilinearSection` and its second derivative by
`TauCeti.hasStrictFDerivAt_quasilinearLinearization`. -/
theorem contDiff_two_quasilinearSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
    (hA''c : ContinuousOn (Function.uncurry A'') (U ×ˢ univ))
    (hG''c : ContinuousOn (Function.uncurry G'') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ) (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hA' : ∀ z y, HasFDerivAt (A' z) (A'' z y) y)
    (hA''K : ∀ z y, ‖A'' z y‖ ≤ M) (hA''u : UniformEquicontinuous A'')
    (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y) (hG''K : ∀ z y, ‖G'' z y‖ ≤ N)
    (hG''u : UniformEquicontinuous G'') :
    ContDiff ℝ 2 (quasilinearSection e A G w b) := by
  have hA'u : UniformEquicontinuous A' := LipschitzWith.uniformEquicontinuous A' M fun z ↦
    lipschitzWith_of_norm_hasFDerivAt_le (hA' z) (hA''K z)
  have hG'u : UniformEquicontinuous G' := LipschitzWith.uniformEquicontinuous G' N fun z ↦
    lipschitzWith_of_norm_hasFDerivAt_le (hG' z) (hG''K z)
  have h := contDiff_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)
    (f := quasilinearSection e A G w b) |>.2 ⟨quasilinearLinearization e A A' G' w b,
      contDiff_one_of_forall_hasStrictFDerivAt fun x₀ ↦
        hasStrictFDerivAt_quasilinearLinearization he hU hAc hA'c hG'c hA''c hG''c hw hb hbB hAC hA
          hA'K hA' hA''K hA''u hG'K hG' hG''K hG''u x₀,
      fun x₀ ↦ (hasStrictFDerivAt_quasilinearSection he hU hAc hGc hA'c hG'c hw hb hbB hAC hA hA'K
        hA'u hG hG'K hG'u x₀).hasFDerivAt⟩
  exact_mod_cast h

end SecondDerivative

end TauCeti
