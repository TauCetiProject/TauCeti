/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.MeanOscillation
public import TauCeti.Analysis.PDE.Regularity.MeanOscillation
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.Ellipticity.Perturbation
import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
import TauCeti.Analysis.PDE.Regularity.Boundary.SharpFunctionMethod
import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The `W^{1,p}` estimate up to a flat boundary for coefficients of small mean oscillation

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space in `ℝ^{n+1}` and let `u ∈ H¹(ℝ^{n+1})` vanish
off `H` and solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `H`,

that is `∫_H ⟨a ∇u, ∇φ⟩ = ∫_H ⟨G, ∇φ⟩` for every test function `φ` on `H`, so that `u` has zero
boundary values on the hyperplane. Suppose that `a` is measurable and bounded by `Λ` on `H` and has
small mean oscillation on the half-balls: for every ball `B` centred in the closed half-space, some
constant matrix `A`, uniformly elliptic with constants `0 < λ ≤ Λ`, not assumed symmetric or
invariant under the reflection in the hyperplane, has `⨍_{B ∩ H} ‖a - A‖ ≤ δ`, in the operator norm
of the attached bilinear forms. This file proves the a priori estimate

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(H)}`, `2 < p < ∞`,

for every such `u` whose gradient lies in `Lᵖ`, with `C` and the threshold `δ` depending only on
`n`, `p`, `λ` and `Λ` (`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le`). It is the
boundary counterpart of the whole-space estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le`.

Dividing `a` and `G` by `λ` does not change the solutions, turns the ellipticity constants of the
frozen matrices into `1, Λ / λ` and a mean deviation `δ λ` into `δ`. So the estimate also holds with
`C` and `δ` depending on `λ` and `Λ` only through a bound `ratio` for `Λ / λ`, once the mean
deviation is measured as `⨍_{B ∩ H} ‖a - A‖ ≤ δ λ` and the datum enters as `‖G‖_{Lᵖ(H)} / λ`
(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_le_mul`).

Asking instead for small mean oscillation of the coefficient reflected across the hyperplane
(`TauCeti.PDE.reflectPrincipal`) would reduce the problem to the whole space. That hypothesis fails
for coefficients of vanishing mean oscillation in general: on a ball centred on the hyperplane the
reflected coefficient is close to `A` above it and to the reflected matrix `R A R` below it, and
these differ unless the conormal of `A` is normal. Here only `a` on `H` enters, as in the boundary
mean oscillation estimate
`TauCeti.PDE.exists_setAverage_ball_inter_norm_gradient_sub_inner_setAverage_div_smul_sq_le`, which
freezes the coefficients at an arbitrary elliptic matrix.

## The argument

Let `ρ` be the reflection in the hyperplane and `R` its linear part. The field
`g = ∇u - R (∇u ∘ ρ)`, the gradient of the odd reflection `u - u ∘ ρ`, agrees with `∇u` on `H`,
satisfies `g ∘ ρ = -R g` and dominates `∇u` in `Lᵖ`. Krylov's sharp function method at a flat
boundary (`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_rpow_le`) bounds
`‖g‖_{Lᵖ}` by the `Lᵖ` norm of the reflected datum `G' = 1_H G - 1_H (R G) ∘ ρ` once the square
mean oscillation of `g` is controlled on balls inside `H` and on half-balls centred on the
hyperplane.

* **Interior balls.** On a ball inside `H`, Krylov's interior mean oscillation estimate
  `TauCeti.PDE.setAverage_ball_norm_gradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le`
  applies to `u` on `H`.
* **Half-balls centred on the hyperplane.** There the boundary mean oscillation estimate bounds the
  deviation of `∇u` from a multiple `P` of `ν` on a half-ball, and `R P = -P`.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le`: the `W^{1,p}` estimate up to a
  flat boundary for coefficients of small mean oscillation on the half-balls, `2 < p < ∞`. Its
  special case for coefficients close to one elliptic matrix is
  `TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics **96**, AMS, 2008 (the sharp function method, and half-space problems).
* H. Dong, D. Kim, *Elliptic equations in divergence form with partially BMO coefficients*, Arch.
  Ration. Mech. Anal. **196** (2010), 25–70 (mean oscillation estimates on balls centred on a flat
  boundary, combined with interior ones).
-/

public section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The interior step.** On a ball `B(c, t) ⊆ H`, Krylov's mean oscillation estimate for the
weak solution `u` on `H`, read for any field `g` agreeing with `∇u` on `H` and any field `G'`
agreeing with `G` there. -/
private theorem exists_interior_step (lam Lam : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {H : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : W1p volume (⊤ : Opens E) 2}
      {G g G' : E → E} {p : ℝ≥0∞} {c : E} {ρ t δ q q' : ℝ},
      AEStronglyMeasurable a (volume.restrict H) → (∀ x ∈ H, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
      (∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) u)
          (W1p.ofTestFunctionₗ volume H 2 φ) = ∫ x in H, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      (∀ᵐ x, x ∈ H → g x = W1p.gradient u x) → (∀ x ∈ H, G' x = G x) →
      2 ≤ p → MemLp g p volume → MemLp G' p volume → q.HolderConjugate q' →
      ENNReal.ofReal (2 * q) ≤ p → 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      UniformlyEllipticOn (ball c t) (fun _ => A) lam Lam →
      ⨍ x in ball c t, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
        C * (ρ / t) ^ 2 * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
          C * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G' x‖ ^ 2) +
            ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  set D : ℝ := 2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)
  have hD : 0 ≤ D := by positivity
  refine ⟨4 * D + 2 * (4 * D + 2) / lam ^ 2 + 1, by positivity, ?_⟩
  intro H a A u G g G' p c ρ t δ q q' ham hbd hu hgH hG'H h2p hgp hG'p hq hqp hρ hρt hball hA hδ
  have ht : 0 < t := hρ.trans_le hρt
  have hLam : 0 ≤ Lam :=
    (norm_nonneg (matrixBilinearForm A)).trans (hA.opNorm_matrixBilinearForm_le (mem_ball_self ht))
  have : IsFiniteMeasure (volume.restrict (ball c t)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set uH := W1p.restrictL (le_top : H ≤ ⊤) u
  -- The gradient of the restriction agrees with `g` on `B(c, t)`, and `G` with `G'`.
  have hgB : (W1p.gradient uH : E → E) =ᵐ[volume.restrict (ball c t)] g := by
    have h1 := W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) u
    simp only [Opens.coe_top] at h1
    have h2 : ∀ᵐ x ∂volume.restrict H, g x = W1p.gradient u x :=
      (ae_restrict_iff' H.isOpen.measurableSet).2 hgH
    exact ae_restrict_of_ae_restrict_of_subset hball (h1.trans (h2.mono fun x hx => hx.symm))
  have hGB : (fun x => G x - 0) =ᵐ[volume.restrict (ball c t)] G' :=
    (ae_restrict_iff' measurableSet_ball).2
      (Filter.Eventually.of_forall fun x hx => by simp only [sub_zero, hG'H x (hball hx)])
  have haK : ∀ x ∈ ball c t, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
    fun x hx => hA.norm_matrixBilinearForm_sub_le_two_mul hx (hbd x (hball hx))
  have key := setAverage_ball_norm_gradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le
    hA (ham.mono_set hball) haK (u := uH) (G := G) (c := 0) hu hball
    (((hG'p.restrict _).mono_exponent h2p).ae_eq hGB.symm) hq
    (((hgp.restrict _).mono_exponent hqp).ae_eq hgB.symm) hρ hρt
  -- Transfer every average from `∇uH` and `G` to `g` and `G'`.
  have hosc (s : ℝ) (hs : s ≤ t) :
      ⨍ x in ball c s, ‖W1p.gradient uH x - ⨍ y in ball c s, W1p.gradient uH y‖ ^ 2 =
        ⨍ x in ball c s, ‖g x - ⨍ y in ball c s, g y‖ ^ 2 := by
    have h := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hs) hgB
    have havg := average_congr h
    exact average_congr (h.mono fun x hx => by simp only [hx, havg])
  have hpow : ⨍ x in ball c t, ‖W1p.gradient uH x‖ ^ (2 * q) = ⨍ x in ball c t, ‖g x‖ ^ (2 * q) :=
    average_congr (hgB.mono fun x hx => by simp only [hx])
  have hG2 : ⨍ x in ball c t, ‖G x - 0‖ ^ 2 = ⨍ x in ball c t, ‖G' x‖ ^ 2 :=
    average_congr (hGB.mono fun x hx => by simp only [hx])
  rw [hosc ρ hρt, hosc t le_rfl, hpow, hG2] at key
  refine key.trans ?_
  have hq'0 : 0 ≤ q'⁻¹ := inv_nonneg.2 hq.symm.pos.le
  have hosc0 : 0 ≤ ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2 :=
    average_nonneg fun x => by positivity
  have hY0 : 0 ≤ ⨍ x in ball c t, ‖G' x‖ ^ 2 := average_nonneg fun x => by positivity
  have hZ0 : 0 ≤ (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹ :=
    Real.rpow_nonneg (average_nonneg fun x => by positivity) _
  have hθ0 : 0 ≤ ⨍ x in ball c t, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ :=
    average_nonneg fun x => by positivity
  -- Compare the constants with `C`, and the mean deviation of `a` with `δ`.
  gcongr ?_ * _ * _ + ?_ * _ * (_ + (_ * ?_) ^ _ * _)
  · linarith [(by positivity : 0 ≤ 2 * (4 * D + 2) / lam ^ 2)]
  · linarith

/-- **The boundary step.** On a half-ball `B(z, s) ∩ H` centred on the boundary hyperplane, the
boundary mean oscillation estimate for `u`, read for a field `g` agreeing with `∇u` on `H` and a
field `G'` agreeing with `G` on `H`. The deviation is measured from a multiple `P` of `ν`, which the
reflection `R` in the hyperplane `ν^⊥` sends to `-P`. -/
private theorem exists_boundary_step {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {H : Opens E} {ν : E} {c₀ : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : W1p volume (⊤ : Opens E) 2}
      {G g G' : E → E} {p : ℝ≥0∞} {z : E} {s r δ q q' : ℝ},
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      AEStronglyMeasurable a (volume.restrict H) → (∀ x ∈ H, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
      (∀ᵐ x, x ∉ H → W1p.value u x = 0) →
      (∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) u)
          (W1p.ofTestFunctionₗ volume H 2 φ) = ∫ x in H, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      (∀ᵐ x, x ∈ H → g x = W1p.gradient u x) → (∀ x ∈ H, G' x = G x) →
      2 ≤ p → MemLp g p volume → MemLp G' p volume → q.HolderConjugate q' →
      ENNReal.ofReal (2 * q) ≤ p → ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      UniformlyEllipticOn (ball z r) (fun _ => A) lam Lam →
      ⨍ x in ball z r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ →
      ∃ P : E, (ℝ ∙ ν)ᗮ.reflection P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ 2 ≤
        C * (s / r) ^ 2 * (⨍ x in ball z r ∩ H, ‖g x‖ ^ 2) +
          C * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G' x‖ ^ 2) +
            ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ *
              (⨍ x in ball z r ∩ H, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  obtain ⟨C, hC, hbdry⟩ :=
    exists_setAverage_ball_inter_norm_gradient_sub_inner_setAverage_div_smul_sq_le (n := n)
      (Lam := Lam) hlam
  refine ⟨C, hC, ?_⟩
  intro H ν c₀ a A u G g G' p z s r δ q q' hν hH ham hbd hu0 hu hgH hG'H h2p hgp hG'p hq hqp hz
    hs hsr hA hδ
  set P : E := (⟪⨍ y in ball z s ∩ H, W1p.gradient u y, ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  refine ⟨P, by simp only [P, map_smul, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
    smul_neg], ?_⟩
  have hgHr (t : ℝ) : (W1p.gradient u : E → E) =ᵐ[volume.restrict (ball z t ∩ H)] g :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (((ae_restrict_iff' H.isOpen.measurableSet).2 hgH).mono fun x hx => hx.symm)
  have hGHr : (fun x => G x - 0) =ᵐ[volume.restrict (ball z r ∩ H)] G' :=
    (ae_restrict_iff' (measurableSet_ball.inter H.isOpen.measurableSet)).2
      (Filter.Eventually.of_forall fun x hx => by simp only [sub_zero, hG'H x hx.2])
  have : IsFiniteMeasure (volume.restrict (ball z r ∩ (H : Set E))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  have haK : ∀ x ∈ ball z r ∩ H,
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
    fun x hx => hA.norm_matrixBilinearForm_sub_le_two_mul hx.1 (hbd x hx.2)
  -- The boundary estimate is stated on `U ⊓ H`; transport the weak formulation from `H` to
  -- `⊤ ⊓ H`, which equals `H` only propositionally.
  have hu' : ∀ V : Opens E, V = H → ∀ hV : V ≤ ⊤, ∀ φ : 𝓓(V, ℝ),
      energyFormH1 a 0 0 (W1p.restrictL hV u) (W1p.ofTestFunctionₗ volume V 2 φ) =
        ∫ x in V, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ := by
    rintro V rfl _ φ
    exact hu φ
  have hu'' := hu' (⊤ ⊓ H) (top_inf_eq H) inf_le_left
  have key := hbdry (U := ⊤) (H := H) (c := 0) hA (ham.mono_set inter_subset_right) haK hν hH hz
    (subset_univ _) (by simpa only [Opens.coe_top, Measure.restrict_univ] using hu0) hu''
    (((hG'p.restrict _).mono_exponent h2p).ae_eq hGHr.symm) hq
    (((hgp.restrict _).mono_exponent hqp).ae_eq (hgHr r).symm) hs hsr 0
  -- Transfer every average from `∇u` and `G` to `g` and `G'`.
  rw [average_congr ((hgHr s).mono fun x hx => by simp only [hx] :
      (fun x => ‖W1p.gradient u x - P‖ ^ 2) =ᵐ[_] fun x => ‖g x - P‖ ^ 2),
    average_congr ((hgHr r).mono fun x hx => by simp only [hx, zero_smul, sub_zero] :
      (fun x => ‖W1p.gradient u x - (0 : ℝ) • ν‖ ^ 2) =ᵐ[_] fun x => ‖g x‖ ^ 2),
    average_congr (hGHr.mono fun x hx => by simp only [hx] :
      (fun x => ‖G x - 0‖ ^ 2) =ᵐ[_] fun x => ‖G' x‖ ^ 2),
    average_congr ((hgHr r).mono fun x hx => by simp only [hx] :
      (fun x => ‖W1p.gradient u x‖ ^ (2 * q)) =ᵐ[_] fun x => ‖g x‖ ^ (2 * q))] at key
  refine key.trans ?_
  have hθ0 : 0 ≤ ⨍ x in ball z r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ :=
    average_nonneg fun x => by positivity
  have hq'0 : 0 ≤ q'⁻¹ := inv_nonneg.2 hq.symm.pos.le
  have hLam : 0 ≤ Lam := hA.pos.le.trans hA.le
  have hr : 0 < r := hs.trans_le hsr
  gcongr
  exact Real.rpow_nonneg (average_nonneg fun x => by positivity) _

/-- **The odd reflection of the gradient.** If `u ∈ H¹(ℝ^{n+1})` vanishes off
`H = {c₀ < ⟪x, ν⟫}` and `∇u ∈ Lᵖ`, the field `g = ∇u - R (∇u ∘ ρ)`, the gradient of the odd
reflection `u - u ∘ ρ`, agrees with `∇u` on `H`, satisfies `g ∘ ρ = -R g`, lies in `Lᵖ` and
dominates `∇u` in `Lᵖ`. Here `ρ` is the reflection in the boundary hyperplane and `R` its linear
part. -/
private theorem exists_odd_reflection_gradient {H : Opens E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) {u : W1p volume (⊤ : Opens E) 2}
    (hu0 : ∀ᵐ x, x ∉ H → W1p.value u x = 0) {p : ℝ≥0∞}
    (hgp : MemLp (W1p.gradient u : E → E) p volume) :
    ∃ g : E → E, (∀ᵐ x, x ∈ H → g x = W1p.gradient u x) ∧
      (∀ x, g (hyperplaneReflection ν c₀ x) = -(ℝ ∙ ν)ᗮ.reflection (g x)) ∧
      MemLp g p volume ∧ eLpNorm (W1p.gradient u : E → E) p volume ≤ eLpNorm g p volume := by
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ν)ᗮ.reflection
  have hσ := measurePreserving_hyperplaneReflection (volume : Measure E) ν c₀
  have h0 : ∀ᵐ x, ⟪x, ν⟫_ℝ < c₀ → W1p.gradient u x = 0 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_inner_lt (u := u) hH
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using hu0)
  set g : E → E := fun x => W1p.gradient u x - R (W1p.gradient u (hyperplaneReflection ν c₀ x))
  have hgH : ∀ᵐ x, x ∈ H → g x = W1p.gradient u x := by
    filter_upwards [hσ.quasiMeasurePreserving.ae h0] with x hx hxH
    simp only [g]
    rw [hx ((inner_hyperplaneReflection_lt_iff hν c₀).2 ((hH x).1 hxH)), map_zero, sub_zero]
  refine ⟨g, hgH, fun x => ?_, hgp.sub (R.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    (hgp.comp_measurePreserving hσ)), eLpNorm_mono_ae hgp.aestronglyMeasurable ?_⟩
  · simp only [g, hyperplaneReflection_hyperplaneReflection, map_sub,
      Submodule.reflection_reflection, R]
    abel
  -- `∇u` agrees with `g` on `H` and vanishes below the hyperplane, which is null.
  filter_upwards [hgH, h0, measure_eq_zero_iff_ae_notMem.1
    (Measure.addHaar_setOf_inner_eq volume hν c₀)] with x h1 h2 h3
  rcases lt_or_gt_of_ne h3 with hlt | hgt
  · rw [h2 hlt, norm_zero]
    exact norm_nonneg _
  · rw [h1 ((hH x).2 hgt)]

/-- **The `W^{1,p}` estimate up to a flat boundary for coefficients of small mean oscillation.**
Let `2 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`,
`λ` and `Λ`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and let `a` be
a coefficient matrix, measurable on `H` and bounded by `Λ` there, of small mean oscillation on the
half-balls: for every ball `B` centred in the closed half-space `{c₀ ≤ ⟪x, ν⟫}`, some constant
matrix `A`, uniformly elliptic with constants `λ, Λ`, has `⨍_{B ∩ H} ‖a - A‖ ≤ δ`. Let
`u ∈ H¹(ℝ^{n+1})` vanish off `H` and solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `H`, that is
`∫_H ⟨a ∇u, ∇φ⟩ = ∫_H ⟨G, ∇φ⟩` for every test function `φ` on `H`, with `G ∈ Lᵖ(H)`, and let `∇u`
lie in `Lᵖ`. Then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(H)}`.

Only `a` on `H` matters, and the frozen matrices `A` are arbitrary elliptic matrices: neither
continuity, symmetry nor any invariance under the reflection in the boundary hyperplane is
assumed. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_inter_le {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a (volume.restrict H) →
        (∀ x ∈ H, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : E) (r : ℝ), c₀ ≤ ⟪c, ν⟫_ℝ → 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ H → W1p.value u x = 0) →
          (∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) u)
              (W1p.ofTestFunctionₗ volume H 2 φ) = ∫ x in H, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict H) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤ C * eLpNorm G p (volume.restrict H) := by
  -- Without ellipticity constants `0 < λ ≤ Λ` the hypothesis on the coefficients cannot hold.
  by_cases hlL : 0 < lam ∧ lam ≤ Lam
  swap
  · refine ⟨0, 1, one_pos, fun {H ν c₀ a} hν _ _ _ hosc => ?_⟩
    have hz : c₀ ≤ ⟪(c₀ / ‖ν‖ ^ 2) • ν, ν⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hν))]
    obtain ⟨A, hA, -⟩ := hosc _ 1 hz one_pos
    exact absurd ⟨hA.pos, hA.le⟩ hlL
  obtain ⟨hlam, hlLam⟩ := hlL
  obtain ⟨CI, hCI, hint⟩ := exists_interior_step (n := n) lam Lam
  obtain ⟨CB, hCB, hbdry⟩ := exists_boundary_step (n := n) hlam Lam
  obtain ⟨C, δ, hδ, h⟩ := exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_rpow_le
    (n := n) (V := E) (W := E) one_le_two (by rwa [ENNReal.ofReal_ofNat]) hp_top hCI hCB
    (by linarith : (0 : ℝ) ≤ 2 * Lam)
  refine ⟨2 * C, δ, hδ, ?_⟩
  intro H ν c₀ a hν hH ham hbd hosc u G hu0 hu hgp hGp
  obtain ⟨g, hgH, hgσ, hgp', hdom⟩ := exists_odd_reflection_gradient hν hH hu0 hgp
  -- The reflected datum `G' = 1_H G - 1_H (R G) ∘ ρ`, with `‖G' ∘ ρ‖ = ‖G'‖`.
  obtain ⟨G', hG'H, hG'σ, hG'p, hG'le⟩ :=
    exists_eqOn_and_comp_hyperplaneReflection_eq_neg_and_memLp (H := (H : Set E)) hν hH
      (T := (ℝ ∙ ν)ᗮ.reflection) (fun v => Submodule.reflection_reflection _ v)
      (one_le_two.trans hp.le) hGp
  -- The boundary sharp function method applies to `g`, by the interior and boundary steps.
  have hg := h (H := (H : Set E)) (T := (ℝ ∙ ν)ᗮ.reflection) hν hH
    (fun v => Submodule.reflection_reflection _ v) hgσ
    (fun x => by rw [hG'σ, norm_neg, LinearIsometryEquiv.norm_map]) hgp' hG'p
    (fun q q' hq hqp c ρ t hρ hρt hball => by
      obtain ⟨A, hA, hδA⟩ :=
        hosc c t ((hH c).1 (hball (mem_ball_self (hρ.trans_le hρt)))).le (hρ.trans_le hρt)
      rw [inter_eq_left.2 hball] at hδA
      simpa only [Real.rpow_two] using
        hint ham hbd hu hgH (fun x hx => hG'H hx) hp.le hgp' hG'p hq hqp hρ hρt hball hA hδA)
    (fun q q' hq hqp z s r hz hs hsr => by
      obtain ⟨A, hA, hδA⟩ := hosc z r hz.ge (hs.trans_le hsr)
      simpa only [Real.rpow_two] using hbdry hν hH ham hbd hu0 hu hgH (fun x hx => hG'H hx) hp.le
        hgp' hG'p hq hqp hz hs hsr hA hδA)
  calc eLpNorm (W1p.gradient u : E → E) p volume ≤ eLpNorm g p volume := hdom
    _ ≤ C * (2 * eLpNorm G p (volume.restrict H)) := hg.trans (by gcongr)
    _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * eLpNorm G p (volume.restrict H) := by
      push_cast
      ring

/-- **The `W^{1,p}` estimate up to a flat boundary for coefficients of small mean oscillation,
normalized by the ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There are constants `C`
and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and let `a` be a coefficient matrix, measurable on `H` and
bounded by `Λ` there, of small mean oscillation relative to `λ` on the half-balls, where
`Λ ≤ ratio · λ`: for every ball `B` centred in the closed half-space `{c₀ ≤ ⟪x, ν⟫}`, some constant
matrix `A`, uniformly elliptic with constants `λ, Λ`, has `⨍_{B ∩ H} ‖a - A‖ ≤ δ λ`. Let
`u ∈ H¹(ℝ^{n+1})` vanish off `H` and solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `H`, with
`G ∈ Lᵖ(H)`, and let `∇u` lie in `Lᵖ`. Then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(H)} / λ`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le`, whose constant and
threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_le_mul {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a (volume.restrict H) →
        (∀ x ∈ H, ‖matrixBilinearForm (a x)‖ ≤ Lam) → Lam ≤ ratio * lam →
        (∀ (c : E) (r : ℝ), c₀ ≤ ⟪c, ν⟫_ℝ → 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤
                δ * lam) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ H → W1p.value u x = 0) →
          (∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 (W1p.restrictL (le_top : H ≤ ⊤) u)
              (W1p.ofTestFunctionₗ volume H 2 φ) = ∫ x in H, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict H) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict H)) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_of_setAverage_inter_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {H ν c₀ a lam Lam} hν hH ham hbd hratio hosc u G hu0 hu hgp hGp => ?_⟩
  -- `λ > 0`: a frozen matrix exists on a ball centred on the boundary hyperplane.
  have hz : c₀ ≤ ⟪(c₀ / ‖ν‖ ^ 2) • ν, ν⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hν))]
  obtain ⟨A, hA, -⟩ := hosc _ 1 hz one_pos
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a` and `λ⁻¹ G`.
  have key := h hν hH (ham.const_smul lam⁻¹)
    (fun x hx => norm_matrixBilinearForm_inv_smul_le_of_le_mul hlam (hbd x hx) hratio)
    (fun c r hc hr => (hosc c r hc hr).imp' (lam⁻¹ • ·) fun A hA =>
      ⟨hA.1.inv_smul_of_le_mul hratio,
        setAverage_norm_matrixBilinearForm_inv_smul_sub_inv_smul_le hlam hA.2⟩)
    u (lam⁻¹ • G) hu0
    (fun φ => by
      simpa using energyFormH1_smul_coefficients_eq_of_eq (f := 0) lam⁻¹ ((hu φ).trans (by simp)))
    hgp (hGp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

end PDE

end TauCeti
