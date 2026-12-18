/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Topology.Algebra.Support

/-!
# Amplitudes from symbols in moving frequency coordinates

Let `b(z, η)` be a symbol of order `m` on `ℝⁿ`, let `κ : ℝⁿ → ℝⁿ` be smooth, let
`M(x, y)` be a smooth family of linear maps of `ℝⁿ`, and let `g(x, y)` be a smooth compactly
supported weight such that `M(x, y)` is invertible on the support of `g`. Then

`c(x, y, ξ) = g(x, y) • b(κ x, M(x, y) ξ)`

is an amplitude of order `m` (`TauCeti.Symbol.compAmplitude`) with proper input support.

Amplitudes of this form arise from changes of coordinates: if `κ` is a diffeomorphism, then
`κ x - κ y = Φ(x, y) (x - y)` for the averaged derivative `Φ(x, y)` of `κ` along the segment
from `y` to `x`, so the phase `⟪κ x - κ y, η⟫` becomes `⟪x - y, ξ⟫` after the frequency
substitution `η = M(x, y) ξ` with `M = (Φ*)⁻¹`. This is Kuranishi's trick; the operator in the new
coordinates is the quantization of an amplitude of the form above.

## The estimates

A derivative of `c` in a frequency direction `v` is `g(x, y) • ∂_η b(κ x, M ξ)[M v]`, a sum of
terms of the same form with `b` replaced by its frequency derivatives `∂_{η_k} b`, of order
`m - 1`. A derivative in a position direction differentiates `g`, the position argument `κ x` of
`b`, and the frequency argument `M(x, y) ξ`. In the last term the derivative `(∂M) ξ` is linear in
`ξ`, and on the support of `g` it equals `(∂M) M⁻¹ η` with `η = M ξ`; so it is a sum of terms of
the same form with `b` replaced by `η_r ∂_{η_k} b`, again of order `m`. By induction on the number
of derivatives, every mixed derivative `∂_x^α ∂_y^γ ∂_ξ^β c` is a finite sum of terms of the same
form of order `m - |β|`, and each such term is bounded by `C ⟨ξ⟩ ^ (m - |β|)`, since `⟨M ξ⟩` and
`⟨ξ⟩` are comparable on the compact support of the weight.

## Families depending on a parameter

Averaging an operator over a compact group acting by diffeomorphisms, or along any family of
changes of coordinates, produces a family of such amplitudes. Let `κ(x, p)`, `M(x, y, p)` and
`g(x, y, p)` depend smoothly on a parameter `p` in a normed space `P`, with `g` compactly supported
in `(x, y, p)` and `M` invertible on the support of `g`. Then the amplitudes
`c_p(x, y, ξ) = g(x, y, p) • b(κ(x, p), M(x, y, p) ξ)` (`TauCeti.Symbol.compAmplitudeFamily`)

* satisfy the amplitude estimates of order `m` with constants independent of `p`
  (`TauCeti.Symbol.exists_bound_compAmplitudeFamily`);
* have all their jets jointly continuous in `p` and `(x, y, ξ)`
  (`TauCeti.Symbol.continuous_iteratedFDeriv_coefficient_compAmplitudeFamily`), since `c_p(x, y, ξ)`
  is a smooth function of `(x, y, ξ, p)`;
* vanish for positions `(x, y)` outside one compact set, independent of `p`
  (`TauCeti.Symbol.coefficient_compAmplitudeFamily_eq_zero_of_notMem`).

These are the hypotheses under which a family of amplitudes can be integrated over a compact
parameter space, with the integral again an amplitude whose quantization is the integral of the
quantizations. The uniform estimates come from the same induction as for a single amplitude, run
for weights that depend smoothly on `p`: every derivative of `h(x, y, p) • b(κ(x, p), M(x, y, p) ξ)`
in `(x, y, ξ)` is a finite sum of terms of the same form, with weights built from `h`, `κ`, `M`
and `M⁻¹` and their derivatives, which are again smooth in `(x, y, p)` and supported in the support
of `h`. The constants come from bounds on compact sets of `(x, y, p)`. A single amplitude is the
family over a one-point parameter space.

## Main declarations

* `TauCeti.Symbol.compAmplitude`: the amplitude `g(x, y) • b(κ x, M(x, y) ξ)`.
* `TauCeti.Symbol.coefficient_compAmplitude`: its coefficient.
* `TauCeti.Symbol.hasProperInputSupport_compAmplitude`: it has proper input support, since it
  vanishes for input positions outside a compact set.
* `TauCeti.Symbol.compAmplitudeFamily`: the amplitudes `g(x, y, p) • b(κ(x, p), M(x, y, p) ξ)` of
  a family depending smoothly on a parameter `p`.
* `TauCeti.Symbol.compAmplitudeFamily_eq_compAmplitude`,
  `TauCeti.Symbol.hasProperInputSupport_compAmplitudeFamily`: each member is the amplitude
  `TauCeti.Symbol.compAmplitude` of the data at `p`, so it has proper input support.
* `TauCeti.Symbol.exists_bound_compAmplitudeFamily`,
  `TauCeti.Symbol.contDiff_coefficient_compAmplitudeFamily_uncurry`,
  `TauCeti.Symbol.continuous_iteratedFDeriv_coefficient_compAmplitudeFamily`,
  `TauCeti.Symbol.coefficient_compAmplitudeFamily_eq_zero_of_notMem`: their estimates are uniform
  in `p`, they are jointly smooth in `p` and `(x, y, ξ)`, their jets are jointly continuous, and
  they vanish outside a fixed compact set of positions.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, proof of
  Theorem 18.1.17.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]
  {κ : CoordinateSpace n → CoordinateSpace n}
  {M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n}

/-! ### The terms of the expansion -/

/-- The function `(x, y, ξ) ↦ h(x, y) • b(κ x, M(x, y) ξ)`. Every derivative of such a function is
a finite sum of functions of the same form. -/
private def term (κ : CoordinateSpace n → CoordinateSpace n)
    (M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (h : CoordinateSpace n × CoordinateSpace n → ℝ) {m : ℝ} (b : Symbol n V W m) :
    CoordinateSpace n × CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W :=
  fun p ↦ h (p.1, p.2.1) • b.coefficient (κ p.1, M (p.1, p.2.1) p.2.2)

private theorem contDiff_term (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M)
    {h : CoordinateSpace n × CoordinateSpace n → ℝ} (hh : ContDiff ℝ ∞ h) {m : ℝ}
    (b : Symbol n V W m) : ContDiff ℝ ∞ (term κ M h b) := by
  have hw : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n ↦
      (p.1, p.2.1) := by fun_prop
  exact (hh.comp hw).smul (b.contDiff_coefficient.comp
    ((hκ.comp contDiff_fst).prodMk ((hM.comp hw).clm_apply (contDiff_snd.comp contDiff_snd))))

/-- The chain rule for a term. -/
private theorem fderiv_term (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M)
    {h : CoordinateSpace n × CoordinateSpace n → ℝ} (hh : ContDiff ℝ ∞ h) {m : ℝ}
    (b : Symbol n V W m) (p d : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    fderiv ℝ (term κ M h b) p d =
      fderiv ℝ h (p.1, p.2.1) (d.1, d.2.1) • b.coefficient (κ p.1, M (p.1, p.2.1) p.2.2) +
        h (p.1, p.2.1) • fderiv ℝ b.coefficient (κ p.1, M (p.1, p.2.1) p.2.2)
          (fderiv ℝ κ p.1 d.1,
            fderiv ℝ M (p.1, p.2.1) (d.1, d.2.1) p.2.2 + M (p.1, p.2.1) d.2.2) := by
  set w : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n →
      CoordinateSpace n × CoordinateSpace n := fun p ↦ (p.1, p.2.1)
  have hw : HasFDerivAt w ((ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp p hasFDerivAt_snd)
  have hhw := ((hh.differentiable (by simp)) (w p)).hasFDerivAt.comp p hw
  have hMw := ((hM.differentiable (by simp)) (w p)).hasFDerivAt.comp p hw
  have hκ1 := ((hκ.differentiable (by simp)) p.1).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hMξ := hMw.clm_apply ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd)
  have hΨ := hκ1.prodMk hMξ
  have hb := ((b.contDiff_coefficient.differentiable (by simp)) _).hasFDerivAt.comp p hΨ
  have := hhw.smul hb
  have e : term κ M h b =
      (h ∘ w) • (b.coefficient ∘ fun x ↦ ((κ ∘ Prod.fst) x, ((M ∘ w) x) x.2.2)) := rfl
  rw [e, this.fderiv]
  simp [w, add_comm]

/-- The derivative of a term in a frequency direction. -/
private theorem fderiv_term_frequency (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M)
    {h : CoordinateSpace n × CoordinateSpace n → ℝ} (hh : ContDiff ℝ ∞ h) {m : ℝ}
    (b : Symbol n V W m) (v : CoordinateSpace n) :
    (fun p ↦ fderiv ℝ (term κ M h b) p (0, 0, v)) =
      ∑ k, term κ M (fun w ↦ h w * M w v k) (frequencyDeriv k b) := by
  funext p
  rw [fderiv_term hκ hM hh, Finset.sum_apply]
  simp [term, fderiv_coefficient_apply, Finset.smul_sum, smul_smul, mul_comm, Prod.mk_zero_zero]

/-- The coefficient `h(w) ⟪(∂_u M)(w) M(w)⁻¹ e_r, e_k⟫` of the term `η_r ∂_{η_k} b` in a position
derivative. -/
private def coeffInv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X → CoordinateSpace n →L[ℝ] CoordinateSpace n) (h : X → ℝ) (u : X) (k r : Fin n) :
    X → ℝ :=
  fun w ↦ h w * fderiv ℝ M w u (Ring.inverse (M w) (EuclideanSpace.single r 1)) k

/-- The derivative of a term in a position direction. -/
private theorem fderiv_term_position (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M)
    {h : CoordinateSpace n × CoordinateSpace n → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhM : ∀ w, h w ≠ 0 → IsUnit (M w)) {m : ℝ} (b : Symbol n V W m)
    (u : CoordinateSpace n × CoordinateSpace n) :
    (fun p ↦ fderiv ℝ (term κ M h b) p (u.1, u.2, 0)) =
      term κ M (fun w ↦ fderiv ℝ h w u) b +
        ∑ k, term κ M (fun w ↦ h w * fderiv ℝ κ w.1 u.1 k) (spatialDeriv k b) +
          ∑ k, ∑ r, term κ M (coeffInv M h u k r)
            ((ofInner (EuclideanSpace.single r 1)).comp (frequencyDeriv k b)) := by
  funext p
  set w := (p.1, p.2.1)
  rw [fderiv_term hκ hM hh]
  simp only [map_zero, add_zero, Prod.mk.eta, fderiv_coefficient_apply, Pi.add_apply,
    Finset.sum_apply, term]
  rw [smul_add, ← add_assoc]
  congr 1
  · congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_comm]
  · by_cases hw : h w = 0
    · simp only [w] at hw
      simp [coeffInv, hw]
    have hu := hhM w hw
    -- On the support of `h`, `(∂_u M) ξ = (∂_u M) M⁻¹ η` with `η = M ξ`.
    have hv : ∀ k, fderiv ℝ M w u p.2.2 k = ∑ r, M w p.2.2 r *
        fderiv ℝ M w u (Ring.inverse (M w) (EuclideanSpace.single r 1)) k := by
      intro k
      conv_lhs => rw [← ContinuousLinearMap.ringInverse_apply_apply hu p.2.2,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.coe_coe,
        LinearMap.apply_eq_sum_smul_apply_single, ContinuousLinearMap.coe_coe]
      simp
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hv k, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [coeffInv, coefficient_comp, coefficient_ofInner, EuclideanSpace.inner_single_right,
      smul_smul]
    ext v
    simp [w, smul_smul, ← Complex.coe_smul]
    congr 1
    ring

/-! ### Smoothness of the coefficients -/

private theorem contDiff_apply_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → CoordinateSpace n} (hf : ContDiff ℝ ∞ f) (k : Fin n) :
    ContDiff ℝ ∞ fun x ↦ f x k :=
  (EuclideanSpace.proj k : CoordinateSpace n →L[ℝ] ℝ).contDiff.comp hf

/-- The coefficient of a term in a position derivative involving `M⁻¹` is smooth, since `M` is
invertible near the support of `h`. -/
private theorem contDiff_coeffInv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → CoordinateSpace n →L[ℝ] CoordinateSpace n} (hM : ContDiff ℝ ∞ M) {h : X → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhM : tsupport h ⊆ {w | IsUnit (M w)}) (u : X) (k r : Fin n) :
    ContDiff ℝ ∞ (coeffInv M h u k r) := by
  have hU : IsOpen {w | IsUnit (M w)} := Units.isOpen.preimage hM.continuous
  have hg : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ M w u
      (Ring.inverse (M w) (EuclideanSpace.single r 1)) k) {w | IsUnit (M w)} := by
    intro w hw
    have hinv : ContDiffAt ℝ ∞ (fun w ↦ Ring.inverse (M w)) w := hM.contDiffAt.inverse hw
    have hd : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ M w u) w :=
      ((hM.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffAt
    have := hd.clm_apply (hinv.clm_apply
      (contDiffAt_const (c := (EuclideanSpace.single r 1 : CoordinateSpace n))))
    exact ((EuclideanSpace.proj k : CoordinateSpace n →L[ℝ] ℝ).contDiff.contDiffAt.comp w
      this).contDiffWithinAt
  exact ContDiffOn.contDiff_smul_of_tsupport_subset hg hU hh.contDiffOn hhM

/-! ### The estimates

The estimates are proved for families of terms whose data `κ(x, p)`, `M(x, y, p)` and weight
`h(x, y, p)` depend smoothly on a parameter `p ∈ P`, with constants independent of `p`. A single
term is the family over a one-point parameter space. -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The slices of a family of terms with smooth data are smooth. -/
private theorem contDiff_term_slice {κ : CoordinateSpace n × P → CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ κ)
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) {h : (CoordinateSpace n × CoordinateSpace n) × P → ℝ}
    (hh : ContDiff ℝ ∞ h) {m : ℝ} (b : Symbol n V W m) (p : P) :
    ContDiff ℝ ∞ (term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p)) (fun w ↦ h (w, p)) b) :=
  contDiff_term (hκ.comp (contDiff_prodMk_left p)) (hM.comp (contDiff_prodMk_left p))
    (hh.comp (contDiff_prodMk_left p)) b

/-- The derivative of a slice of a family of terms in a position direction, with the weights of
the resulting terms written as slices of smooth families. -/
private theorem fderiv_term_position_slice {κ : CoordinateSpace n × P → CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ κ)
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) {h : (CoordinateSpace n × CoordinateSpace n) × P → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhM : ∀ w, h w ≠ 0 → IsUnit (M w)) {m : ℝ} (b : Symbol n V W m)
    (u : CoordinateSpace n × CoordinateSpace n) (p : P) :
    (fun q ↦ fderiv ℝ (term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p)) (fun w ↦ h (w, p)) b) q
        (u.1, u.2, 0)) =
      term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p)) (fun w ↦ fderiv ℝ h (w, p) (u, 0)) b +
        ∑ k, term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p))
          (fun w ↦ h (w, p) * fderiv ℝ κ (w.1, p) (u.1, 0) k) (spatialDeriv k b) +
          ∑ k, ∑ r, term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p))
            (fun w ↦ coeffInv M h (u, 0) k r (w, p))
            ((ofInner (EuclideanSpace.single r 1)).comp (frequencyDeriv k b)) := by
  rw [fderiv_term_position (κ := fun x ↦ κ (x, p)) (M := fun w ↦ M (w, p))
    (h := fun w ↦ h (w, p)) (hκ.comp (contDiff_prodMk_left p)) (hM.comp (contDiff_prodMk_left p))
    (hh.comp (contDiff_prodMk_left p)) (fun w hw ↦ hhM _ hw) b u]
  have eh := fun w ↦ fderiv_slice_left (hh.differentiable (by simp) (w, p))
  have eκ := fun x ↦ fderiv_slice_left (hκ.differentiable (by simp) (x, p))
  have eM := fun w ↦ fderiv_slice_left (hM.differentiable (by simp) (w, p))
  unfold coeffInv
  simp only [eh, eκ, eM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

omit [NormedSpace ℝ P] in
/-- A term is bounded by `C ⟨ξ⟩ ^ m`, uniformly in the parameter. -/
private theorem exists_norm_term_le {κ : CoordinateSpace n × P → CoordinateSpace n}
    (hκ : Continuous κ)
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    {S : Set ((CoordinateSpace n × CoordinateSpace n) × P)} (hS : IsCompact S) {c : ℝ}
    (hc : 1 ≤ c) (hcS : ∀ w ∈ S, ∀ ξ, ‖M w ξ‖ ≤ c * ‖ξ‖ ∧ ‖ξ‖ ≤ c * ‖M w ξ‖)
    {h : (CoordinateSpace n × CoordinateSpace n) × P → ℝ} (hh : Continuous h)
    (hhS : tsupport h ⊆ S) {m : ℝ} (b : Symbol n V W m) :
    ∃ C, 0 ≤ C ∧ ∀ p q,
      ‖term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p)) (fun w ↦ h (w, p)) b q‖ ≤
        C * (1 + ‖q.2.2‖ ^ 2) ^ (m / 2) := by
  obtain ⟨H, hH⟩ := hh.bounded_above_of_compact_support
    (hS.of_isClosed_subset (isClosed_tsupport h) hhS)
  obtain ⟨B, hB0, hB⟩ := b.exists_bound_coefficient ((fun s ↦ κ (s.1.1, s.2)) '' S)
    (hS.image (by fun_prop))
  refine ⟨max H 0 * B * c ^ |m|, by positivity, fun p q ↦ ?_⟩
  by_cases hw : ((q.1, q.2.1), p) ∈ S
  · have hz : κ (q.1, p) ∈ (fun s ↦ κ (s.1.1, s.2)) '' S := ⟨_, hw, rfl⟩
    calc ‖term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p)) (fun w ↦ h (w, p)) b q‖
        = ‖h ((q.1, q.2.1), p)‖ * ‖b.coefficient (κ (q.1, p), M ((q.1, q.2.1), p) q.2.2)‖ :=
          norm_smul _ _
      _ ≤ max H 0 * (B * (1 + ‖M ((q.1, q.2.1), p) q.2.2‖ ^ 2) ^ (m / 2)) :=
        mul_le_mul ((hH _).trans (le_max_left _ _)) (hB _ hz _) (norm_nonneg _) (by positivity)
      _ ≤ max H 0 * (B * (c ^ |m| * (1 + ‖q.2.2‖ ^ 2) ^ (m / 2))) := by
        gcongr
        exact one_add_norm_sq_rpow_le_of_norm_le_mul hc m (hcS _ hw _).1 (hcS _ hw _).2
      _ = max H 0 * B * c ^ |m| * (1 + ‖q.2.2‖ ^ 2) ^ (m / 2) := by ring
  · have : h ((q.1, q.2.1), p) = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hw (hhS h')
    simp only [term, this, zero_smul, norm_zero]
    positivity

private theorem norm_sum_le_sum_mul {ι : Type*} (s : Finset ι) {A : Type*} [NormedAddCommGroup A]
    (f : ι → A) (C : ι → ℝ) {w : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ C i * w) :
    ‖∑ i ∈ s, f i‖ ≤ (∑ i ∈ s, C i) * w := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

/-- The position step of the estimates: if every weight supported in `S` gives terms whose
derivatives along `l` are bounded by `C ⟨ξ⟩ ^ (m' - d)`, uniformly in the parameter, then so does
one more derivative in a position direction `u`. A position derivative of a term is a sum of terms
of the same orders, with the weights `∂_u h`, `h ∂_u κ` and `coeffInv`. -/
private theorem exists_norm_iteratedFDerivAlong_append_position_le
    {κ : CoordinateSpace n × P → CoordinateSpace n} (hκ : ContDiff ℝ ∞ κ)
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) {S : Set ((CoordinateSpace n × CoordinateSpace n) × P)}
    (hSM : ∀ w ∈ S, IsUnit (M w)) {d : ℕ}
    (l : List (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n))
    (u : CoordinateSpace n × CoordinateSpace n)
    (hl : ∀ {m' : ℝ} (b' : Symbol n V W m') {h' : (CoordinateSpace n × CoordinateSpace n) × P → ℝ},
      ContDiff ℝ ∞ h' → tsupport h' ⊆ S → ∃ C, ∀ p q,
        ‖iteratedFDerivAlong ℝ l (term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p)) (fun w ↦ h' (w, p))
            b') q‖ ≤ C * (1 + ‖q.2.2‖ ^ 2) ^ ((m' - d) / 2))
    {m : ℝ} (b : Symbol n V W m) {h : (CoordinateSpace n × CoordinateSpace n) × P → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhS : tsupport h ⊆ S) :
    ∃ C, ∀ p q, ‖iteratedFDerivAlong ℝ (l ++ [(u.1, u.2, 0)])
        (term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p)) (fun w ↦ h (w, p)) b) q‖ ≤
      C * (1 + ‖q.2.2‖ ^ 2) ^ ((m - d) / 2) := by
  -- The weights of the three kinds of terms, and their smoothness.
  have hhA : ContDiff ℝ ∞ fun w ↦ fderiv ℝ h w (u, 0) :=
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hhB : ∀ k, ContDiff ℝ ∞ fun w : (CoordinateSpace n × CoordinateSpace n) × P ↦
      h w * fderiv ℝ κ (w.1.1, w.2) (u.1, 0) k := fun k ↦
    hh.mul (contDiff_apply_coord (((hκ.fderiv_right (m := ∞) (by simp)).comp
      (by fun_prop)).clm_apply contDiff_const) k)
  have hhD : ∀ k r, ContDiff ℝ ∞ (coeffInv M h (u, 0) k r) :=
    contDiff_coeffInv hM hh (fun w hw ↦ hSM w (hhS hw)) (u, 0)
  obtain ⟨CA, hCA⟩ := hl b hhA ((tsupport_fderiv_apply_subset ℝ (u, 0)).trans hhS)
  choose CB hCB using fun k ↦ hl (spatialDeriv k b) (hhB k)
    ((tsupport_mul_subset_left).trans hhS)
  choose CD hCD using fun k r ↦
    hl ((ofInner (EuclideanSpace.single r 1)).comp (frequencyDeriv k b)) (hhD k r)
      ((tsupport_mul_subset_left).trans hhS)
  refine ⟨CA + ∑ k, CB k + ∑ k, ∑ r, CD k r, fun p q ↦ ?_⟩
  have hA := contDiff_term_slice hκ hM hhA b p
  have hBk := fun k ↦ contDiff_term_slice hκ hM (hhB k) (spatialDeriv k b) p
  have hDkr := fun k r ↦ contDiff_term_slice hκ hM (hhD k r)
    ((ofInner (EuclideanSpace.single r 1)).comp (frequencyDeriv k b)) p
  have hDk : ∀ k, ContDiff ℝ ∞ (∑ r, term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p))
      (fun w ↦ coeffInv M h (u, 0) k r (w, p))
      ((ofInner (EuclideanSpace.single r 1)).comp (frequencyDeriv k b))) := fun k ↦ by
    simpa only [Finset.sum_fn] using ContDiff.sum fun r _ ↦ hDkr k r
  have hB : ContDiff ℝ ∞ (∑ k, term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p))
      (fun w ↦ h (w, p) * fderiv ℝ κ (w.1, p) (u.1, 0) k) (spatialDeriv k b)) := by
    simpa only [Finset.sum_fn] using ContDiff.sum fun k _ ↦ hBk k
  have hD : ContDiff ℝ ∞ (∑ k, ∑ r, term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p))
      (fun w ↦ coeffInv M h (u, 0) k r (w, p))
      ((ofInner (EuclideanSpace.single r 1)).comp (frequencyDeriv k b))) := by
    simpa only [Finset.sum_fn] using ContDiff.sum fun k _ ↦ hDk k
  have hAB : ContDiff ℝ ∞ (term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p))
      (fun w ↦ fderiv ℝ h (w, p) (u, 0)) b + ∑ k, term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p))
        (fun w ↦ h (w, p) * fderiv ℝ κ (w.1, p) (u.1, 0) k) (spatialDeriv k b)) := hA.add hB
  rw [iteratedFDerivAlong_append_singleton,
    fderiv_term_position_slice hκ hM hh (fun w hw ↦ hSM w (hhS (subset_tsupport _ hw))) b u p,
    iteratedFDerivAlong_add hAB hD _ (by simp), iteratedFDerivAlong_add hA hB _ (by simp),
    iteratedFDerivAlong_sum _ (fun k _ ↦ hBk k) _ (by simp),
    iteratedFDerivAlong_sum _ (fun k _ ↦ hDk k) _ (by simp)]
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [add_mul, add_mul]
  refine (norm_add₃_le).trans (add_le_add_three (hCA p q) ?_ ?_)
  · exact norm_sum_le_sum_mul _ _ _ fun k _ ↦ hCB k p q
  · rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [iteratedFDerivAlong_sum _ (fun r _ ↦ hDkr k r) _ (by simp)]
    simp only [Finset.sum_apply]
    refine norm_sum_le_sum_mul _ _ _ fun r _ ↦ ?_
    have := hCD k r p q
    rwa [show (1 + (m - 1) - (d : ℝ)) / 2 = (m - d) / 2 by ring] at this

/-- **Estimates for the terms.** Every mixed derivative `∂_x^α ∂_y^γ ∂_ξ^β` of a term
`h(x, y, p) • b(κ(x, p), M(x, y, p) ξ)` with `b` of order `m` is bounded by
`C ⟨ξ⟩ ^ (m - |β|)`, with `C` independent of the parameter `p`. -/
private theorem exists_norm_iteratedFDerivAlong_term_le
    {κ : CoordinateSpace n × P → CoordinateSpace n} (hκ : ContDiff ℝ ∞ κ)
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) {S : Set ((CoordinateSpace n × CoordinateSpace n) × P)}
    (hS : IsCompact S) (hSM : ∀ w ∈ S, IsUnit (M w)) (D : ℕ) :
    ∀ {m : ℝ} (b : Symbol n V W m) {h : (CoordinateSpace n × CoordinateSpace n) × P → ℝ},
      ContDiff ℝ ∞ h → tsupport h ⊆ S → ∀ α γ β : List (Fin n),
        α.length + γ.length + β.length = D → ∃ C, ∀ p q,
          ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β)
              (term (fun x ↦ κ (x, p)) (fun w ↦ M (w, p)) (fun w ↦ h (w, p)) b) q‖ ≤
            C * (1 + ‖q.2.2‖ ^ 2) ^ ((m - β.length) / 2) := by
  induction D with
  | zero =>
    intro m b h hh hhS α γ β hD
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (α = [] ∧ γ = []) ∧ β = [] := by
      simpa [List.length_eq_zero_iff] using hD
    obtain ⟨c, hc, hcS⟩ :=
      exists_norm_clm_apply_le_and_norm_le_of_isUnit hS hM.continuous.continuousOn hSM
    obtain ⟨C, -, hC⟩ := exists_norm_term_le hκ.continuous hS hc hcS hh.continuous hhS b
    exact ⟨C, fun p q ↦ by simpa [amplitudeDirections_def] using hC p q⟩
  | succ D ih =>
    intro m b h hh hhS α γ β hD
    rcases List.eq_nil_or_concat' β with rfl | ⟨β, j, rfl⟩
    · rcases List.eq_nil_or_concat' γ with rfl | ⟨γ, j, rfl⟩
      · rcases List.eq_nil_or_concat' α with rfl | ⟨α, j, rfl⟩
        · simp at hD
        · rw [amplitudeDirections_append_singleton_left]
          exact exists_norm_iteratedFDerivAlong_append_position_le hκ hM hSM _
            (EuclideanSpace.single j 1, 0) (fun b' h' hh' hh'S ↦
              ih b' hh' hh'S α [] [] (by simp at hD ⊢; omega)) b hh hhS
      · rw [amplitudeDirections_append_singleton_mid]
        exact exists_norm_iteratedFDerivAlong_append_position_le hκ hM hSM _
          (0, EuclideanSpace.single j 1) (fun b' h' hh' hh'S ↦
            ih b' hh' hh'S α γ [] (by simp at hD ⊢; omega)) b hh hhS
    · -- The frequency step: the weights are `h ⟪M e_j, e_k⟫`.
      have hhM : ∀ k, ContDiff ℝ ∞ fun w ↦ h w * M w (EuclideanSpace.single j 1) k := fun k ↦
        hh.mul (contDiff_apply_coord (hM.clm_apply contDiff_const) k)
      choose C hC using fun k ↦ ih (frequencyDeriv k b) (hhM k)
        ((tsupport_mul_subset_left).trans hhS) α γ β (by simp at hD ⊢; omega)
      refine ⟨∑ k, C k, fun p q ↦ ?_⟩
      rw [amplitudeDirections_append_singleton_right, iteratedFDerivAlong_append_singleton,
        fderiv_term_frequency (κ := fun x ↦ κ (x, p)) (M := fun w ↦ M (w, p))
          (h := fun w ↦ h (w, p)) (hκ.comp (contDiff_prodMk_left p))
          (hM.comp (contDiff_prodMk_left p)) (hh.comp (contDiff_prodMk_left p)),
        iteratedFDerivAlong_sum _
          (fun k _ ↦ contDiff_term_slice hκ hM (hhM k) (frequencyDeriv k b) p) _ (by simp)]
      simp only [Finset.sum_apply]
      refine norm_sum_le_sum_mul _ _ _ fun k _ ↦ ?_
      have := hC k p q
      rwa [order_sub_one_sub_length] at this

end Family

/-! ### The amplitude -/

/-- The **amplitude `g(x, y) • b(κ x, M(x, y) ξ)`** of a symbol `b` of order `m`, for a smooth map
`κ`, a smooth family `M(x, y)` of linear maps of `ℝⁿ`, and a smooth compactly supported weight `g`
such that `M(x, y)` is invertible on the support of `g`. It is an amplitude of order `m` with
proper input support (`TauCeti.Symbol.hasProperInputSupport_compAmplitude`). -/
def compAmplitude {m : ℝ} (b : Symbol n V W m) (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M)
    {g : CoordinateSpace n × CoordinateSpace n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w)) : Amplitude n V W m where
  coefficient := term κ M g b
  contDiff_coefficient := contDiff_term hκ hM hg b
  exists_bound _ _ α γ β := by
    -- A single amplitude is the family over a one-point parameter space.
    have hS : IsCompact (Prod.fst ⁻¹' tsupport g : Set ((CoordinateSpace n × CoordinateSpace n) ×
        Unit)) := by
      rw [← Set.prod_univ]
      exact hgc.isCompact.prod isCompact_univ
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDerivAlong_term_le (hκ.comp contDiff_fst)
      (hM.comp contDiff_fst) hS (fun w hw ↦ hgM w.1 hw) _ b (hg.comp contDiff_fst)
      (tsupport_comp_subset_preimage g continuous_fst) α γ β rfl
    exact ⟨max C 0, le_max_right _ _, fun x y _ ξ ↦ (hC () (x, y, ξ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

@[simp]
theorem coefficient_compAmplitude {m : ℝ} (b : Symbol n V W m) (hκ : ContDiff ℝ ∞ κ)
    (hM : ContDiff ℝ ∞ M) {g : CoordinateSpace n × CoordinateSpace n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w))
    (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    (b.compAmplitude hκ hM hg hgc hgM).coefficient p =
      g (p.1, p.2.1) • b.coefficient (κ p.1, M (p.1, p.2.1) p.2.2) := (rfl)

/-- The amplitude `g(x, y) • b(κ x, M(x, y) ξ)` vanishes for input positions `y` outside the
projection of the compact support of `g`, so it has proper input support. -/
theorem hasProperInputSupport_compAmplitude {m : ℝ} (b : Symbol n V W m)
    (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M) {g : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w)) :
    (b.compAmplitude hκ hM hg hgc hgM).HasProperInputSupport := by
  refine Amplitude.hasProperInputSupport_iff.2 fun _ _ ↦
    ⟨Prod.snd '' tsupport g, hgc.image continuous_snd, fun x _ y hy ξ ↦ ?_⟩
  have : g (x, y) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨_, h, rfl⟩
  simp [this]

/-! ### Families depending on a parameter -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {κ : CoordinateSpace n × P → CoordinateSpace n}
  {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
  {g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ}

/-- The **amplitudes `g(x, y, p) • b(κ(x, p), M(x, y, p) ξ)`** of a symbol `b` of order `m`, for
data depending smoothly on a parameter `p` in a normed space `P`: a smooth map `κ`, a smooth family
`M` of linear maps of `ℝⁿ`, and a smooth weight `g` with compact support in `(x, y, p)` such that
`M(x, y, p)` is invertible on the support of `g`. For each `p` this is the amplitude
`TauCeti.Symbol.compAmplitude` of the data at `p`. Its estimates are uniform in `p`
(`TauCeti.Symbol.exists_bound_compAmplitudeFamily`) and its jets are jointly continuous in `p`
and the variables
(`TauCeti.Symbol.continuous_iteratedFDeriv_coefficient_compAmplitudeFamily`). -/
def compAmplitudeFamily {m : ℝ} (b : Symbol n V W m) (hκ : ContDiff ℝ ∞ κ)
    (hM : ContDiff ℝ ∞ M) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgM : ∀ w ∈ tsupport g, IsUnit (M w)) (p : P) : Amplitude n V W m :=
  b.compAmplitude (κ := fun x ↦ κ (x, p)) (M := fun w ↦ M (w, p))
    (hκ.comp (contDiff_prodMk_left p)) (hM.comp (contDiff_prodMk_left p))
    (hg.comp (contDiff_prodMk_left p))
    (hgc.comp_prodMk_left p) fun _ hw ↦
      hgM _ (tsupport_comp_subset_preimage (f := fun w ↦ (w, p)) g (by fun_prop) hw)

variable {m : ℝ} (b : Symbol n V W m) (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M)
  (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w))

@[simp]
theorem coefficient_compAmplitudeFamily (p : P)
    (q : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    (b.compAmplitudeFamily hκ hM hg hgc hgM p).coefficient q =
      g ((q.1, q.2.1), p) • b.coefficient (κ (q.1, p), M ((q.1, q.2.1), p) q.2.2) :=
  (rfl)

/-- For each parameter `p`, the family member is the amplitude
`TauCeti.Symbol.compAmplitude` of the data `κ(·, p)`, `M(·, p)` and `g(·, p)`. -/
theorem compAmplitudeFamily_eq_compAmplitude (p : P) :
    b.compAmplitudeFamily hκ hM hg hgc hgM p =
      b.compAmplitude (κ := fun x ↦ κ (x, p)) (M := fun w ↦ M (w, p))
        (g := fun w ↦ g (w, p)) (hκ.comp (contDiff_prodMk_left p))
        (hM.comp (contDiff_prodMk_left p)) (hg.comp (contDiff_prodMk_left p))
        (hgc.comp_prodMk_left p) fun _ hw ↦
          hgM _ (tsupport_comp_subset_preimage (f := fun w ↦ (w, p)) g (by fun_prop) hw) :=
  (rfl)

/-- Each amplitude `g(x, y, p) • b(κ(x, p), M(x, y, p) ξ)` of the family has proper input
support. -/
theorem hasProperInputSupport_compAmplitudeFamily (p : P) :
    (b.compAmplitudeFamily hκ hM hg hgc hgM p).HasProperInputSupport := by
  rw [compAmplitudeFamily_eq_compAmplitude]
  exact b.hasProperInputSupport_compAmplitude _ _ _ _ _

/-- **Uniform estimates.** The amplitudes `g(x, y, p) • b(κ(x, p), M(x, y, p) ξ)` satisfy the
amplitude estimates of order `m` with constants independent of the parameter `p`, and of the
positions. -/
theorem exists_bound_compAmplitudeFamily (α γ β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ p x y ξ, ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β)
        (b.compAmplitudeFamily hκ hM hg hgc hgM p).coefficient (x, y, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDerivAlong_term_le hκ hM hgc.isCompact hgM _ b hg
    subset_rfl α γ β rfl
  exact ⟨max C 0, le_max_right _ _, fun p x y ξ ↦ (hC p (x, y, ξ)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

/-- **Joint smoothness.** The amplitudes `g(x, y, p) • b(κ(x, p), M(x, y, p) ξ)` are smooth in
`(x, y, ξ)` and the parameter `p` together. -/
theorem contDiff_coefficient_compAmplitudeFamily_uncurry :
    ContDiff ℝ ∞ fun s : (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) × P ↦
      (b.compAmplitudeFamily hκ hM hg hgc hgM s.2).coefficient s.1 := by
  simp only [coefficient_compAmplitudeFamily]
  exact (hg.comp (by fun_prop)).smul (b.contDiff_coefficient.comp ((hκ.comp (by fun_prop)).prodMk
    ((hM.comp (by fun_prop)).clm_apply (by fun_prop))))

/-- **Joint continuity of the jets.** Every iterated derivative in `(x, y, ξ)` of the amplitudes
`g(x, y, p) • b(κ(x, p), M(x, y, p) ξ)` is jointly continuous in the parameter `p` and in
`(x, y, ξ)`. -/
theorem continuous_iteratedFDeriv_coefficient_compAmplitudeFamily (k : ℕ) :
    Continuous fun q : P × (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (b.compAmplitudeFamily hκ hM hg hgc hgM q.1).coefficient q.2 := by
  have h := ((b.contDiff_coefficient_compAmplitudeFamily_uncurry hκ hM hg hgc hgM).contDiffOn
    (s := Set.univ)).continuousOn_iteratedFDeriv_partial isOpen_univ (k := k)
    (by exact_mod_cast le_top)
  exact (continuousOn_univ.1 h).comp continuous_swap

/-- The amplitudes `g(x, y, p) • b(κ(x, p), M(x, y, p) ξ)` vanish for all `p` at positions
`(x, y)` outside the compact projection of the support of `g`; in particular they have proper
input support uniformly in `p`. -/
theorem coefficient_compAmplitudeFamily_eq_zero_of_notMem (p : P)
    {x y ξ : CoordinateSpace n} (hxy : (x, y) ∉ Prod.fst '' tsupport g) :
    (b.compAmplitudeFamily hκ hM hg hgc hgM p).coefficient (x, y, ξ) = 0 := by
  have : g ((x, y), p) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxy ⟨_, h, rfl⟩
  simp [this]

end Family

end Symbol

end TauCeti
