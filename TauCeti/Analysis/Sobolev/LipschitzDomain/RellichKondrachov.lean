/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Compactness
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Components
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.AddHaar
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Rellich–Kondrachov on bounded Lipschitz domains

For a bounded Lipschitz domain `Ω ⊆ ℝ × E` and `1 ≤ p ≤ ∞`, the value map
`W^{1,p}(Ω) → Lᵖ(Ω)` is a compact operator. Unlike `TauCeti.W1p0.isCompactOperator_valueL`, this
concerns the whole Sobolev space, with no vanishing boundary values. The boundary regularity enters
only through the extension operator `TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith`: the
value map factors as extension to the whole space followed by restriction to `Ω`, and the latter is
compact by local Rellich compactness (`TauCeti.W1p.isCompactOperator_value_restrictL`), since
`closure Ω` is compact. At `p = ∞`, the local compactness theorem uses Arzelà–Ascoli for
the uniformly bounded equi-Lipschitz whole-space representatives.

Charts and a change of Haar measure carry this compactness to every bounded open subset `U` of a
finite-dimensional real inner product space `F` satisfying the intrinsic Lipschitz-domain condition
`(U : Set F).IsLipschitzDomain E'`, such as a bounded Lipschitz domain of `EuclideanSpace ℝ ι`, for
every additive Haar measure `μ` on `F`. The remaining statements are made in this setting.

Compactness then gives the Poincaré–Wirtinger inequality on bounded connected Lipschitz domains,
with a constant that is not explicit. On a finite disjoint union of bounded preconnected
Lipschitz open sets, one instead subtracts the mean on each piece, with a constant uniform in
the Sobolev function. Empty pieces are allowed, and no separation of the closures is required.

Compactness passes to every subcritical target exponent: if `F` has dimension `n`, `1 ≤ p ≤ ∞`
and `1 ≤ q < ∞` with `1/p - 1/q < 1/n`, then `W^{1,p}(U) → L^q(U)` is compact. For `p < n` this is
the range `q < p⋆` below the Sobolev conjugate `1/p⋆ = 1/p - 1/n`, and for `p ≥ n` it is every
finite `q`. For `q ≤ p` the inclusion factors through `Lᵖ(U)`, as `U` has finite measure. For
`q > p` choose a finite `s > q` still in the subcritical range: the inclusion is bounded into
`L^s(U)` (`TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain`), and
`1/q = (1 - θ)/p + θ/s` with `0 ≤ θ < 1`, so the interpolation inequality
`‖u‖_{L^q} ≤ ‖u‖_{Lᵖ} ^ (1 - θ) ‖u‖_{L^s} ^ θ` transfers compactness from `Lᵖ(U)` to `L^q(U)`
(`IsCompactOperator.of_forall_ae_eq_of_interpolation`). The inequality `1/p - 1/q < 1/n` is
strict: at `q = p⋆` the inclusion is bounded but not compact
(`TauCeti.W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq`).

## Main declarations

* `TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith`: Rellich–Kondrachov
  compactness of `W^{1,p}(Ω) → Lᵖ(Ω)`.
* `TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv`: the same
  on an affine-isometric copy of `Ω`.
* `TauCeti.W1p.isCompactOperator_value_ball`: the same on a Euclidean ball, in any nontrivial
  finite-dimensional inner product space.
* `TauCeti.W1p.isCompactOperator_value_Ioo`: the same on an open interval of `ℝ`.
* `TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain`: the same on a bounded open set of
  a finite-dimensional real inner product space satisfying the intrinsic Lipschitz-domain
  condition, for every additive Haar measure.
* `TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomain`: the
  Poincaré–Wirtinger inequality on a bounded connected Lipschitz domain.
* `TauCeti.W1p.exists_eqOn_setAverage_and_eLpNorm_value_sub_le_of_finite_isLipschitzDomain`:
  Poincaré–Wirtinger after subtracting the mean on each piece of a finite disjoint cover.
* `TauCeti.W1p.exists_isCompactOperator_of_isLipschitzDomain`: Rellich–Kondrachov
  compactness of `W^{1,p}(U) → L^q(U)` for every subcritical `q`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.7, Theorem 1, and §5.8.1, Theorem 1.
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 6.3.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Function

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov on bounded Lipschitz domains.** If `Ω` is a bounded Lipschitz domain and
`1 ≤ p ≤ ∞`, the value map `W^{1,p}(Ω) → Lᵖ(Ω)` is a compact operator. -/
theorem W1p.isCompactOperator_value_of_isLipschitzDomainWith
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := p)) := by
  obtain ⟨T, hT, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  have hK : IsCompactOperator
      ((W1p.value (mu := volume) (Omega := Ω) (p := p)).comp (W1p.restrictL le_top)) :=
    W1p.isCompactOperator_value_restrictL hb.isCompact_closure (subset_univ _)
  -- The value map is the value of the restriction of the extension.
  have heq : W1p.value (mu := volume) (Omega := Ω) (p := p) =
      ((W1p.value (mu := volume) (Omega := Ω) (p := p)).comp (W1p.restrictL le_top)).comp T := by
    rw [ContinuousLinearMap.comp_assoc, hT, ContinuousLinearMap.comp_id]
  rw [heq]
  exact hK.comp_clm T

/-- **Rellich–Kondrachov on rigid copies of bounded Lipschitz domains.** Let an affine isometry
`e` carry `U` onto a bounded Lipschitz domain `Ω ⊆ ℝ × E`, in the sense that `Ω = e⁻¹⁻¹(U)`.
Then for `1 ≤ p ≤ ∞` the value map `W^{1,p}(U) → Lᵖ(U)` is a compact operator. -/
theorem W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {U : Opens F}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩU : (Ω : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' U) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := U) (p := p)) :=
  W1p.isCompactOperator_value_of_affineIsometryEquiv e
    (hΩU ▸ (e.toHomeomorph.toEquiv.preimage_symm_preimage U).symm)
    (W1p.isCompactOperator_value_of_isLipschitzDomainWith hΩ hb)

/-- **Rellich–Kondrachov on a Euclidean ball.** On an open ball of a nontrivial finite-dimensional
real inner product space `F`, the value map `W^{1,p}(B) → Lᵖ(B)` is a compact operator for
`1 ≤ p ≤ ∞`. -/
theorem W1p.isCompactOperator_value_ball {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F]
    [BorelSpace F] (c : F) (r : ℝ) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := ⟨Metric.ball c r, Metric.isOpen_ball⟩)
      (p := p)) := by
  rcases le_or_gt r 0 with hr | hr
  · -- The ball is empty, so the target `Lᵖ` space is trivial.
    have := subsingleton_Lp_restrict_of_measure_eq_zero (E := ℝ) (p := p)
      (μ := (volume : Measure F)) (s := Metric.ball c r) (by simp [Metric.ball_eq_empty.2 hr])
    exact ⟨univ, isCompact_univ, by simp⟩
  -- A linear isometry onto `ℝ × (ℝ ∙ ν)ᗮ` for a unit vector `ν` carries the ball onto a ball,
  -- which is a bounded Lipschitz domain.
  obtain ⟨ν, hν⟩ := exists_norm_eq F zero_le_one
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ) := (lineOrthogonalIsometry ν hν).symm
  exact W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv
    (Ω := ⟨Metric.ball (e c) r, Metric.isOpen_ball⟩) (isLipschitzDomainWith_ball (e c) hr one_pos)
    Metric.isBounded_ball e.toAffineIsometryEquiv
    (e.symm.preimage_ball c r).symm

/-- **Rellich–Kondrachov on an interval.** The value map `W^{1,p}(a, b) → Lᵖ(a, b)` on an open
interval of `ℝ` is a compact operator for `1 ≤ p ≤ ∞`. -/
theorem W1p.isCompactOperator_value_Ioo (a b : ℝ) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p)) := by
  have hball : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) =
      ⟨Metric.ball ((a + b) / 2) ((b - a) / 2), Metric.isOpen_ball⟩ :=
    Opens.ext (Real.Ioo_eq_ball a b)
  rw [hball]
  exact W1p.isCompactOperator_value_ball _ _

/-! ### Intrinsic Lipschitz domains -/

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {U : Opens F}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Rellich–Kondrachov on intrinsic bounded Lipschitz domains.** Let `F` be a finite-dimensional
real inner product space and `U ⊆ F` a bounded open set satisfying the intrinsic Lipschitz-domain
condition `(U : Set F).IsLipschitzDomain E'` for some normed tangential model space `E'`. For every
additive Haar measure `μ` on `F` and `1 ≤ p ≤ ∞`, the value map `W^{1,p}(U) → Lᵖ(U)` is a compact
operator. -/
theorem W1p.isCompactOperator_value_of_isLipschitzDomain
    (hU : (U : Set F).IsLipschitzDomain E') (hb : IsBounded (U : Set F)) :
    IsCompactOperator (W1p.value (mu := mu) (Omega := U) (p := p)) := by
  -- When `frontier U` is empty, `closure U ⊆ U` is compact and local Rellich compactness applies.
  -- Otherwise a boundary chart carries `U` onto a Lipschitz domain of the model space `ℝ × E'`,
  -- followed by a change of Haar measure.
  rcases (frontier (U : Set F)).eq_empty_or_nonempty with hfr | hne
  · have hcl : closure (U : Set F) ⊆ U :=
      (isClopen_iff_frontier_eq_empty.mpr hfr).isClosed.closure_subset
    convert W1p.isCompactOperator_value_restrictL (mu := mu) (p := p)
      hb.isCompact_closure hcl using 1
    ext1 u
    simp
  obtain ⟨g, L, hL⟩ := hU.exists_isLipschitzDomainWith_image hb hne
  -- Give `E'` the inner product, finite dimension and Borel structure of its image in `F`.
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E') := g.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E' := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E' := e.finiteDimensional_snd
  let _ : MeasurableSpace E' := borel E'
  have _ : BorelSpace E' := ⟨rfl⟩
  let V : Opens (WithLp 2 (ℝ × E')) := ⟨g '' U, ((isLipschitzDomainWith_iff _ _).1 hL).1⟩
  exact W1p.isCompactOperator_value_of_addHaar (nu := volume)
    (W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv (Ω := V) hL
      (g.lipschitzWith.isBounded_image hb) g (g.toHomeomorph.image_eq_preimage_symm U))

/-- **The Poincaré–Wirtinger inequality on intrinsic bounded Lipschitz domains.** Let `U ⊆ F` be a
bounded, preconnected open set satisfying the intrinsic Lipschitz-domain condition, let `μ` be an
additive Haar measure on `F`, let `S ⊆ U` have positive measure, and let `1 ≤ p ≤ ∞`. There is a
constant `C` such that every `u ∈ W^{1,p}(U)` deviates from its mean over `S` by at most `C` times
the `Lᵖ` norm of its weak gradient. Taking `S = U` gives the inequality for the mean over the whole
domain, for every nonempty `U`. -/
theorem W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomain
    (hU : (U : Set F).IsLipschitzDomain E') (hb : IsBounded (U : Set F))
    (hconn : IsPreconnected (U : Set F)) {S : Set F} (hS : S ⊆ U) (hS0 : mu S ≠ 0) :
    ∃ C : ℝ≥0, ∀ u : W1p mu U p,
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂mu) p (mu.restrict U) ≤
        C * ‖W1p.gradient u‖ₑ := by
  obtain ⟨C, hC, hP⟩ := W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator
    (W1p.isCompactOperator_value_of_isLipschitzDomain (mu := mu) (p := p) hU hb) hconn
    hb.measure_lt_top.ne hS hS0
  rw [ENNReal.ofReal_eq_coe_nnreal hC] at hP
  exact ⟨⟨C, hC⟩, hP⟩

/-- **Poincaré–Wirtinger on finitely many components.** On a finite disjoint union of bounded
preconnected open sets satisfying the intrinsic Lipschitz-domain condition, the gradient controls
the deviation from the mean on each piece, for every additive Haar measure and every
`1 ≤ p ≤ ∞`. Empty pieces are allowed. The constant is uniform in the Sobolev function. -/
theorem W1p.exists_eqOn_setAverage_and_eLpNorm_value_sub_le_of_finite_isLipschitzDomain
    {ι : Type*} [Finite ι] {V : ι → Opens F}
    (hd : Pairwise (Disjoint on fun i ↦ (V i : Set F))) (hcover : ⋃ i, (V i : Set F) = U)
    (hL : ∀ i, (V i : Set F).IsLipschitzDomain E') (hb : ∀ i, IsBounded (V i : Set F))
    (hc : ∀ i, IsPreconnected (V i : Set F)) :
    ∃ C : ℝ≥0, ∀ u : W1p mu U p, ∃ m : F → ℝ,
      (∀ i, EqOn m (fun _ ↦ ⨍ y in V i, W1p.value u y ∂mu) (V i)) ∧
      eLpNorm (fun x ↦ W1p.value u x - m x) p (mu.restrict U) ≤ C * ‖W1p.gradient u‖ₑ := by
  classical
  let := Fintype.ofFinite ι
  have hP (i : ι) : ∃ C : ℝ≥0, ∀ v : W1p mu (V i) p,
      eLpNorm (fun x ↦ W1p.value v x - ⨍ y in V i, W1p.value v y ∂mu)
        p (mu.restrict (V i)) ≤ C * ‖W1p.gradient v‖ₑ := by
    rcases (V i : Set F).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun v ↦ by simp [hemp]⟩
    exact W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomain (hL i) (hb i) (hc i)
      subset_rfl ((V i).isOpen.measure_pos mu hne).ne'
  choose C hC using hP
  refine ⟨Finset.univ.sup C, fun u ↦
    W1p.exists_eqOn_setAverage_and_eLpNorm_value_sub_le_of_pairwise_disjoint
      hd hcover _ (fun i v ↦ ?_) u⟩
  exact (hC i v).trans <| mul_le_mul_left (by
    exact_mod_cast (Finset.le_sup (f := C) (Finset.mem_univ i))) _

/-- **Rellich–Kondrachov for subcritical target exponents on intrinsic Lipschitz domains.** Let
`U` be a bounded open subset of a nontrivial finite-dimensional real inner product space `F` of
dimension `n`, satisfying the intrinsic Lipschitz-domain condition, let `μ` be an additive Haar
measure on `F`, let `1 ≤ p ≤ ∞`, and let `1 ≤ q < ∞` with `1/p - 1/q < 1/n`. Then the inclusion
`W^{1,p}(U) → L^q(U)` is a compact operator. For `p < n` the condition says `q < p⋆`, where
`1/p⋆ = 1/p - 1/n`; for `p ≥ n` every finite `q` is allowed. -/
theorem W1p.exists_isCompactOperator_of_isLipschitzDomain [Nontrivial F] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hU : (U : Set F).IsLipschitzDomain E') (hb : IsBounded (U : Set F)) :
    ∃ S : W1p mu U p →L[ℝ] Lp ℝ q (mu.restrict (U : Set F)),
      IsCompactOperator S ∧ ∀ u, S u =ᵐ[mu.restrict (U : Set F)] W1p.value u := by
  obtain ⟨S, hS⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl
    (W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain (mu := mu) hq hpq hU hb)
  refine ⟨S, ?_, hS⟩
  have hK := W1p.isCompactOperator_value_of_isLipschitzDomain (mu := mu) (p := p) hU hb
  rcases le_total q p with hqp | hpq'
  · -- For `q ≤ p`, compactness into `Lᵖ(U)` passes down, as `U` has finite measure.
    have : IsFiniteMeasure (mu.restrict (U : Set F)) :=
      isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    exact hK.of_forall_ae_eq_of_le hqp hS
  -- For `p ≤ q`, interpolate between `Lᵖ(U)` and `L^s(U)` for a finite `s > q` in the
  -- subcritical range.
  obtain ⟨s, θ, hs₁, hs, hps, hθ0, hθ1, hrel⟩ :=
    exists_inv_eq_of_inv_lt_inv_add Fact.out hq hpq' hpq
  have : Fact (1 ≤ s) := ⟨hs₁⟩
  obtain ⟨T, hT⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl
    (W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain (mu := mu) hs hps hU hb)
  exact hK.of_forall_ae_eq_of_interpolation T hθ0 hθ1 hrel hS fun u => (hS u).trans (hT u).symm

end Intrinsic

end TauCeti

end
