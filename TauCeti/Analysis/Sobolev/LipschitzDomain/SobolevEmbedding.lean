/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
public import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Normed.Module.DiamFrontier
import TauCeti.Analysis.Sobolev.W1p.AddHaar
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Sobolev embedding on bounded Lipschitz domains

For a bounded Lipschitz domain `Ω ⊆ ℝ × E` of dimension `n`, an exponent `1 ≤ p < n` and the
Sobolev conjugate `p⋆ = np/(n - p)`, so that `1/p⋆ + 1/n = 1/p`, the inclusion
`W^{1,p}(Ω) → L^{p⋆}(Ω)` is a continuous linear map, and so `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`
for every `q ≤ p⋆`. Unlike `TauCeti.W1p0.sobolevEmbeddingL`, this concerns the whole Sobolev
space, with no vanishing boundary values; unlike the interior form
`TauCeti.W1p.exists_sobolevEmbeddingL_of_isCompact_closure`, the estimate reaches the boundary.

The boundary regularity enters only through the extension operator
`TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith`: the inclusion factors as extension to
`W^{1,p}(ℝ × E)`, the whole-space embedding `TauCeti.W1p.sobolevEmbeddingTopL`, and restriction
to `Ω`, for every extension operator `T`
(`TauCeti.W1p.exists_sobolevEmbeddingL_of_restrictL_comp_eq_id`). In particular
`‖u‖_{L^{p⋆}(Ω)} ≤ C ‖T‖ ‖u‖_{W^{1,p}(Ω)}` with the whole-space constant `C`
(`TauCeti.W1p.eLpNorm_value_le_of_restrictL_comp_eq_id`). Some regularity of `∂Ω` is genuinely
needed: on a bounded domain with a sufficiently sharp outward cusp, `W^{1,p}(Ω)` is not
contained in `L^{p⋆}(Ω)`.

The same estimates hold on a bounded Lipschitz domain `Ω` of a finite-dimensional real inner
product space `F`, such as `EuclideanSpace ℝ (Fin n)`, in the sense of the intrinsic predicate
`Set.IsLipschitzDomain`, and for every additive Haar measure `μ` on `F`. A boundary chart is an
affine isometry `g : F ≃ᵃⁱ[ℝ] ℝ × E` carrying `Ω` onto a bounded Lipschitz domain of the model
space (`Set.IsLipschitzDomain.exists_isLipschitzDomainWith_image`). Precomposition with `g⁻¹`
(`TauCeti.W1p.compAffineIsometryEquivL`) does not increase the `W^{1,p}` norm and preserves `Lˢ`
norms (`TauCeti.W1p.eLpNorm_value_le_of_affineIsometryEquiv`), and `μ` is a constant multiple of
Lebesgue measure, whose Sobolev space is the same
(`TauCeti.W1p.exists_eLpNorm_value_le_of_isAddHaarMeasure`).

The Sobolev inequality also holds for functions `u` with values in a finite-dimensional space, whose
weak derivatives are given along a basis `b` of the domain: if `1/p⋆ + 1/n = 1/p` with `p⋆ < ∞`,
there is a constant `C` with `‖u‖_{L^{p⋆}(Ω)} ≤ C (‖u‖_{Lᵖ(Ω)} + ∑ⱼ ‖∂_{bⱼ} u‖_{Lᵖ(Ω)})`. It
follows from the scalar inequality, applied to the coordinates of `u`.

## Main declarations

* `TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith`: the embedding
  `W^{1,p}(Ω) →L[ℝ] L^{p⋆}(Ω)`.
* `TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith`: the estimate
  `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for `q ≤ p⋆`.
* `TauCeti.W1p.memLp_value_of_isLipschitzDomainWith`: every `u ∈ W^{1,p}(Ω)` lies in `L^q(Ω)`
  for `q ≤ p⋆`.
* `TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith`: the
  estimate `‖u‖_{L^s(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for every finite `s` with `1/p - 1/s < 1/n`,
  including `p ≥ n`, where there is no Sobolev conjugate.
* `TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain`,
  `TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomain`,
  `TauCeti.W1p.memLp_value_of_isLipschitzDomain` and
  `TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain`: the same on
  bounded Lipschitz domains of a Euclidean space, for every additive Haar measure.
* `TauCeti.W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain`: on such a domain, a function
  of `W^{1,p}(Ω)` whose gradient lies in `L^q(Ω)`, `q < ∞`, has its value in `L^q(Ω)`.
* `TauCeti.exists_eLpNorm_le_of_hasWeakLineDerivOn_basis`: the Sobolev inequality for functions with
  values in a finite-dimensional space, on a bounded Lipschitz domain of a Euclidean space.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.1, Theorem 2.
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.12, Part I, Case B.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Sobolev embedding on bounded Lipschitz domains.** If `Ω ⊆ ℝ × E` is a bounded Lipschitz
domain of dimension `n`, `1 ≤ p` and `1/p⋆ + 1/n = 1/p` with `p⋆ < ∞`, then inclusion is a
continuous linear map `W^{1,p}(Ω) → L^{p⋆}(Ω)`. -/
theorem W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p volume Ω p →L[ℝ] Lp ℝ pstar (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
      ∀ u, S u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.value u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T, hT, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  obtain ⟨S, -, hS⟩ := W1p.exists_sobolevEmbeddingL_of_restrictL_comp_eq_id hpstar hexp hT
  exact ⟨S, hS⟩

/-- **The Sobolev inequality on bounded Lipschitz domains.** If `Ω ⊆ ℝ × E` is a bounded Lipschitz
domain of dimension `n`, `1 ≤ p` and `1/p⋆ + 1/n = 1/p` with `p⋆ < ∞`, then for every `q ≤ p⋆`
there is a constant `C` with `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for all `u ∈ W^{1,p}(Ω)`. -/
theorem W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {q : ℝ≥0∞} (hq : q ≤ pstar) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      eLpNorm (W1p.value u) q (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith hpstar hexp hΩ hb
  exact W1p.exists_eLpNorm_value_le_of_ae_eq hb.measure_lt_top.ne hq S hS

/-- **Integrability on bounded Lipschitz domains.** If `Ω ⊆ ℝ × E` is a bounded Lipschitz domain
of dimension `n`, every `u ∈ W^{1,p}(Ω)` lies in `L^q(Ω)` for every `q ≤ p⋆`, where
`1/p⋆ + 1/n = 1/p` and `p⋆ < ∞`. -/
theorem W1p.memLp_value_of_isLipschitzDomainWith (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {q : ℝ≥0∞} (hq : q ≤ pstar)
    (u : W1p volume Ω p) :
    MemLp (W1p.value u) q (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith hpstar hexp hΩ hb hq
  have hfin : C * ‖u‖ₑ < ∞ := by finiteness
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt hfin)

/-- **The Sobolev inequality on bounded Lipschitz domains for subcritical exponents.** If
`Ω ⊆ ℝ × E` is a bounded Lipschitz domain of dimension `n` and `1 ≤ p`, then for every finite `s`
with `1/p - 1/s < 1/n` there is a constant `C` with `‖u‖_{L^s(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for all
`u ∈ W^{1,p}(Ω)`. For `p < n` this is every `s < p⋆`; for `p ≥ n` it is every finite `s`. -/
theorem W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith {s : ℝ≥0∞}
    (hs : s ≠ ∞) (hps : p⁻¹ < s⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      eLpNorm (W1p.value u) s (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  rcases le_total s p with hsp | hps'
  · -- Below `p`, Hölder's inequality on the set `Ω` of finite measure suffices.
    exact W1p.exists_eLpNorm_value_le_of_ae_eq hb.measure_lt_top.ne hsp W1p.value
      fun _ => .rfl
  -- Above `p`, extend to the whole space and use the interior estimate on `Ω`.
  have hC : ∃ C : ℝ≥0, ∀ v : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p,
      eLpNorm (W1p.value v) s (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖v‖ₑ := by
    have hn : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Module.finrank_pos.ne'
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hs0 : s ≠ 0 := (zero_lt_one.trans_le ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans hps')).ne'
    have hgap : p.toReal⁻¹ - s.toReal⁻¹ < (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ)⁻¹ := by
      have h := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.2 hp0)
        (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hs0, ENNReal.inv_ne_top.2 hn⟩)).2 hps
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hs0) (ENNReal.inv_ne_top.2 hn)] at h
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
      linarith
    have hp : p ≠ ∞ := ne_top_of_le_ne_top hs hps'
    lift p to ℝ≥0 using hp
    lift s to ℝ≥0 using hs
    rw [ENNReal.coe_toReal, ENNReal.coe_toReal] at hgap
    exact W1p.exists_eLpNorm_value_le_of_subcritical_gain (Ω := ⊤)
      (by exact_mod_cast hps') hgap hb.isCompact_closure (subset_univ _)
  obtain ⟨C, hC⟩ := hC
  obtain ⟨T, hT, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  refine ⟨(C * ‖T‖ₑ).toNNReal, fun u => ?_⟩
  have hu : W1p.restrictL le_top (T u) = u := by
    simpa using congrArg (· u) hT
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)]
  calc eLpNorm (W1p.value u) s (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))
      = eLpNorm (W1p.value (W1p.restrictL le_top (T u))) s
          (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by rw [hu]
    _ = eLpNorm (W1p.value (T u)) s (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
        eLpNorm_congr_ae (W1p.value_restrictL_ae le_top (T u))
    _ ≤ C * ‖T u‖ₑ := hC (T u)
    _ ≤ C * (‖T‖ₑ * ‖u‖ₑ) := by gcongr; exact T.le_opENorm u
    _ = C * ‖T‖ₑ * ‖u‖ₑ := (mul_assoc _ _ _).symm

end ModelSpace

/-! ### Bounded Lipschitz domains of a Euclidean space -/

section Intrinsic

universe u

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An `Lˢ` bound on the values that holds on every bounded Lipschitz domain of every model space
`ℝ × E₀` holds, for Lebesgue measure, on a bounded Lipschitz domain `Ω` of `F`: a boundary chart
carries `Ω` onto such a domain, and the tangential model `E` inherits an inner product from `F`. -/
private theorem exists_eLpNorm_value_le_volume_of_isLipschitzDomain [Nontrivial F]
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {s : ℝ≥0∞}
    (H : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      [MeasurableSpace E₀] [BorelSpace E₀] (W : Opens (WithLp 2 (ℝ × E₀))) (L : ℝ≥0),
      (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L →
      IsBounded (W : Set (WithLp 2 (ℝ × E₀))) → finrank ℝ (WithLp 2 (ℝ × E₀)) = finrank ℝ F →
      ∃ C : ℝ≥0, ∀ v : W1p volume W p,
        eLpNorm (W1p.value v) s (volume.restrict (W : Set (WithLp 2 (ℝ × E₀)))) ≤ C * ‖v‖ₑ) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      eLpNorm (W1p.value u) s (volume.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  rcases (frontier (Ω : Set F)).eq_empty_or_nonempty with hfr | hne
  · -- A bounded open set with empty frontier is empty.
    exact ⟨0, fun u => by simp [hb.eq_empty_of_frontier_eq_empty hfr]⟩
  obtain ⟨g, L, hL⟩ := hΩ.exists_isLipschitzDomainWith_image hb hne
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := g.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E := e.finiteDimensional_snd
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨C, hC⟩ := H E ⟨g '' (Ω : Set F), ((isLipschitzDomainWith_iff _ _).1 hL).1⟩ L hL
    (g.lipschitzWith.isBounded_image hb) e.toLinearEquiv.finrank_eq.symm
  exact ⟨C, W1p.eLpNorm_value_le_of_affineIsometryEquiv g (g.toHomeomorph.preimage_image _).symm hC⟩

/-- **The Sobolev inequality on bounded Lipschitz domains of a Euclidean space.** Let `Ω` be a
bounded Lipschitz domain in a finite-dimensional real inner product space `F` of dimension `n`,
such as `EuclideanSpace ℝ (Fin n)`, and let `μ` be an additive Haar measure on `F`. If `1 ≤ p` and
`1/p⋆ + 1/n = 1/p` with `p⋆ < ∞`, then for every `q ≤ p⋆` there is a constant `C` with
`‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for all `u ∈ W^{1,p}(Ω)`. -/
theorem W1p.exists_eLpNorm_value_le_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {q : ℝ≥0∞} (hq : q ≤ pstar) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Ω p,
      eLpNorm (W1p.value u) q (mu.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  -- The exponent relation forces `n ≥ 1`, since `p ≠ 0`.
  have : Nontrivial F := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero fun h => ?_)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    simp only [h, CharP.cast_eq_zero, ENNReal.inv_zero, add_top] at hexp
    exact hp0 (ENNReal.inv_eq_top.1 hexp.symm)
  exact W1p.exists_eLpNorm_value_le_of_isAddHaarMeasure volume mu
    (exists_eLpNorm_value_le_volume_of_isLipschitzDomain hΩ hb fun _ _ _ _ _ _ _ _ hL hbW hn =>
      W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith hpstar (by rwa [hn]) hL hbW hq)

/-- **The Sobolev embedding on bounded Lipschitz domains of a Euclidean space.** Let `Ω` be a
bounded Lipschitz domain in a finite-dimensional real inner product space `F` of dimension `n` and
let `μ` be an additive Haar measure on `F`. If `1 ≤ p` and `1/p⋆ + 1/n = 1/p` with `p⋆ < ∞`, then
inclusion is a continuous linear map `W^{1,p}(Ω) → L^{p⋆}(Ω)`. -/
theorem W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p mu Ω p →L[ℝ] Lp ℝ pstar (mu.restrict (Ω : Set F)),
      ∀ u, S u =ᵐ[mu.restrict (Ω : Set F)] W1p.value u :=
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl
    (W1p.exists_eLpNorm_value_le_of_isLipschitzDomain hpstar hexp hΩ hb le_rfl)

/-- **Integrability on bounded Lipschitz domains of a Euclidean space.** If `Ω` is a bounded
Lipschitz domain in a finite-dimensional real inner product space of dimension `n` with an
additive Haar measure, every `u ∈ W^{1,p}(Ω)` lies in `L^q(Ω)` for every `q ≤ p⋆`, where
`1/p⋆ + 1/n = 1/p` and `p⋆ < ∞`. -/
theorem W1p.memLp_value_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {q : ℝ≥0∞} (hq : q ≤ pstar) (u : W1p mu Ω p) :
    MemLp (W1p.value u) q (mu.restrict (Ω : Set F)) := by
  obtain ⟨C, hC⟩ :=
    W1p.exists_eLpNorm_value_le_of_isLipschitzDomain (mu := mu) hpstar hexp hΩ hb hq
  have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt (by finiteness))

/-- **The Sobolev inequality on bounded Lipschitz domains of a Euclidean space for subcritical
exponents.** If `Ω` is a bounded Lipschitz domain in a nontrivial finite-dimensional real inner
product space `F` of dimension `n`, `μ` is an additive Haar measure on `F` and `1 ≤ p`, then for
every finite `s` with `1/p - 1/s < 1/n` there is a constant `C` with
`‖u‖_{L^s(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for all `u ∈ W^{1,p}(Ω)`. For `p < n` this is every `s < p⋆`;
for `p ≥ n` it is every finite `s`. -/
theorem W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain [Nontrivial F]
    {s : ℝ≥0∞} (hs : s ≠ ∞) (hps : p⁻¹ < s⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Ω p,
      eLpNorm (W1p.value u) s (mu.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  exact W1p.exists_eLpNorm_value_le_of_isAddHaarMeasure volume mu
    (exists_eLpNorm_value_le_volume_of_isLipschitzDomain hΩ hb fun _ _ _ _ _ _ _ _ hL hbW hn =>
      W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith hs (by rwa [hn]) hL
        hbW)

/-- The bootstrap behind `TauCeti.W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain`, by
induction on the number `k` of steps: each step raises the exponent `p` to `t` with
`1/t = 1/p - 1/(2n)`, a subcritical gain, until the gain from `p` to `q` is itself subcritical. -/
private theorem memLp_value_of_memLp_gradient_of_isLipschitzDomain_aux [Nontrivial F]
    {q : ℝ≥0∞} (hq : q ≠ ∞) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (k : ℕ) : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Ω p),
      p⁻¹ < q⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ + k * ((finrank ℝ F : ℝ≥0∞)⁻¹ / 2) →
      MemLp (W1p.gradient u) q (mu.restrict (Ω : Set F)) →
      MemLp (W1p.value u) q (mu.restrict (Ω : Set F)) := by
  have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set d : ℝ≥0∞ := (finrank ℝ F : ℝ≥0∞)⁻¹
  have hd0 : d ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hdtop : d ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 finrank_pos.ne')
  have hhalf : d / 2 < d := ENNReal.half_lt_self hd0 hdtop
  -- A subcritical gain gives `Lˢ` integrability of the value directly.
  have direct {s p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Ω p) (hs : s ≠ ∞) (hps : p⁻¹ < s⁻¹ + d) :
      MemLp (W1p.value u) s (mu.restrict (Ω : Set F)) := by
    obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain
      (mu := mu) hs hps hΩ hb
    exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt (by finiteness))
  induction k with
  | zero =>
    intro p _ u hp _
    exact direct u hq (by simpa using hp)
  | succ k ih =>
    intro p _ u hp hu
    by_cases hdir : p⁻¹ < q⁻¹ + d
    · exact direct u hq hdir
    rw [not_lt] at hdir
    -- Raise the exponent to `t`, with `1/t = 1/p - 1/(2n)`.
    have hdp : d ≤ p⁻¹ := le_add_self.trans hdir
    set t : ℝ≥0∞ := (p⁻¹ - d / 2)⁻¹
    have htinv : t⁻¹ = p⁻¹ - d / 2 := inv_inv _
    have hpt : p ≤ t := ENNReal.inv_le_inv.1 (htinv ▸ tsub_le_self)
    have : Fact (1 ≤ t) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans hpt⟩
    have htq : t ≤ q := ENNReal.inv_le_inv.1 <| by
      rw [htinv]
      exact ENNReal.le_sub_of_add_le_right (ne_top_of_lt hhalf)
        ((add_le_add le_rfl hhalf.le).trans hdir)
    have httop : t ≠ ∞ := by
      rw [← ENNReal.inv_ne_zero, htinv]
      exact (tsub_pos_of_lt (hhalf.trans_le hdp)).ne'
    have hpinv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
    have hgain : p⁻¹ < t⁻¹ + d := by
      rw [htinv]
      calc p⁻¹ = p⁻¹ - d / 2 + d / 2 := (tsub_add_cancel_of_le (hhalf.le.trans hdp)).symm
        _ < p⁻¹ - d / 2 + d :=
          ENNReal.add_lt_add_left (ne_top_of_le_ne_top hpinv tsub_le_self) hhalf
    -- The value of `u` lies in `Lᵗ`, and so does its gradient, so `u ∈ W^{1,t}(Ω)`.
    obtain ⟨w, hwv, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_memLp u (direct u httop hgain)
      (hu.mono_exponent htq)
    refine (ih w ?_ ((memLp_congr_ae hwg).2 hu)).ae_eq hwv
    rw [htinv]
    refine ENNReal.sub_lt_of_lt_add (hhalf.le.trans hdp) ?_
    rwa [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hp

/-- **Integrability of the gradient gives integrability of the value on bounded Lipschitz
domains.** Let `Ω` be a bounded Lipschitz domain in a finite-dimensional real inner product space
`F`, let `μ` be an additive Haar measure on `F` and let `1 ≤ p` and `q < ∞`. If
`u ∈ W^{1,p}(Ω)` has its weak gradient in `L^q(Ω)`, then its value lies in `L^q(Ω)`, so that
`u ∈ W^{1,q}(Ω)` (`TauCeti.W1p.exists_value_gradient_ae_eq_of_memLp`). -/
theorem W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {u : W1p mu Ω p} (hu : MemLp (W1p.gradient u) q (mu.restrict (Ω : Set F))) :
    MemLp (W1p.value u) q (mu.restrict (Ω : Set F)) := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- On the zero space every function is constant, and `Ω` has finite measure.
    have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
      isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    rw [show ⇑(W1p.value u) = fun _ => W1p.value u 0 from
      funext fun x => by rw [Subsingleton.elim x 0]]
    exact memLp_const _
  -- The number of steps of the bootstrap.
  have hd0 : (finrank ℝ F : ℝ≥0∞)⁻¹ / 2 ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _), ENNReal.ofNat_ne_top⟩
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hd0 ENNReal.one_ne_top
  refine memLp_value_of_memLp_gradient_of_isLipschitzDomain_aux hq hΩ hb k u ?_ hu
  exact (ENNReal.inv_le_one.2 Fact.out).trans_lt (hk.trans_le le_add_self)

end Intrinsic

/-! ### Vector-valued functions -/

section VectorValued

variable {E E' F κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure] {p pstar : ℝ≥0∞}

/-- The scalar case of `TauCeti.exists_eLpNorm_le_of_hasWeakLineDerivOn_basis`. -/
private theorem exists_eLpNorm_le_of_hasWeakLineDerivOn_basis_real [Fintype κ] (hp : 1 ≤ p)
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E)) (b : Basis κ ℝ E) :
    ∃ C : ℝ≥0, ∀ {u : E → ℝ} {D : κ → E → ℝ}, MemLp u p (μ.restrict Ω) →
      (∀ j, MemLp (D j) p (μ.restrict Ω)) → (∀ j, HasWeakLineDerivOn μ Ω u (D j) (b j)) →
        eLpNorm u pstar (μ.restrict Ω) ≤
          C * (eLpNorm u p (μ.restrict Ω) + ∑ j, eLpNorm (D j) p (μ.restrict Ω)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_isLipschitzDomain (mu := μ) hpstar hexp hΩ hb
    le_rfl
  -- The weak derivative is `∑ⱼ L j (D j)`, with `L j r = r • b.coord j`.
  let L (j : κ) : ℝ →L[ℝ] E →L[ℝ] ℝ :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ E ℝ (b.coord j).toContinuousLinearMap
  let M : ℝ≥0 := 1 + ∑ j, ‖L j‖₊
  refine ⟨C * M, fun {u D} hu hD h => ?_⟩
  have hw : HasWeakFDerivOn μ Ω u (fun x => ∑ j, L j (D j x)) := by
    simpa only [L, ContinuousLinearMap.smulRightL_apply_apply] using
      b.hasWeakFDerivOn_sum_smulRight (IntegrableOn.locallyIntegrableOn (hu.integrable hp)) h
  have hDL := memLp_finsetSum (f := fun j x => L j (D j x)) Finset.univ
    fun j _ => (L j).comp_memLp' (hD j)
  obtain ⟨v, hv, hvg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hDL hw
  calc eLpNorm u pstar (μ.restrict Ω) = eLpNorm (W1p.value v) pstar (μ.restrict Ω) :=
        (eLpNorm_congr_ae hv).symm
    _ ≤ C * ‖v‖ₑ := hC v
    _ ≤ C * (eLpNorm u p (μ.restrict Ω) + ∑ j, ‖L j‖₊ * eLpNorm (D j) p (μ.restrict Ω)) := by
      gcongr
      refine (W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hv hvg).trans ?_
      gcongr
      rw [← Finset.sum_fn]
      exact (eLpNorm_sum_le (f := fun j x => L j (D j x)) hp).trans
        (Finset.sum_le_sum fun j _ => (L j).eLpNorm_comp_le)
    _ ≤ C * (M * eLpNorm u p (μ.restrict Ω) + ∑ j, M * eLpNorm (D j) p (μ.restrict Ω)) := by
      gcongr with j
      · exact le_mul_of_one_le_left zero_le (by exact_mod_cast le_self_add)
      · exact (Finset.single_le_sum (f := fun j => ‖L j‖₊) (fun _ _ => zero_le)
          (Finset.mem_univ j)).trans le_add_self
    _ = (C * M : ℝ≥0) * (eLpNorm u p (μ.restrict Ω) + ∑ j, eLpNorm (D j) p (μ.restrict Ω)) := by
      rw [← Finset.mul_sum, ← mul_add, ← mul_assoc, ENNReal.coe_mul]

/-- **The Sobolev inequality for vector-valued functions on bounded Lipschitz domains.** Let `Ω` be
a bounded Lipschitz domain in dimension `d`, `1 ≤ p` and `1/p⋆ + 1/d = 1/p` with `p⋆ < ∞`, let `b`
be a basis of the ambient space and `F` a finite-dimensional space. There is a constant `C` with
`‖u‖_{L^{p⋆}(Ω)} ≤ C (‖u‖_{Lᵖ(Ω)} + ∑ⱼ ‖D j‖_{Lᵖ(Ω)})` for every `u ∈ Lᵖ(Ω; F)` with weak
derivatives `D j ∈ Lᵖ(Ω; F)` along the vectors `b j`. -/
theorem exists_eLpNorm_le_of_hasWeakLineDerivOn_basis [Fintype κ] [FiniteDimensional ℝ F]
    (hp : 1 ≤ p) (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E)) (b : Basis κ ℝ E) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {D : κ → E → F}, MemLp u p (μ.restrict Ω) →
      (∀ j, MemLp (D j) p (μ.restrict Ω)) → (∀ j, HasWeakLineDerivOn μ Ω u (D j) (b j)) →
        eLpNorm u pstar (μ.restrict Ω) ≤
          C * (eLpNorm u p (μ.restrict Ω) + ∑ j, eLpNorm (D j) p (μ.restrict Ω)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_hasWeakLineDerivOn_basis_real (μ := μ) hp hpstar hexp hΩ
    hb b
  have hps : 1 ≤ pstar := hp.trans (ENNReal.inv_le_inv.1 (hexp ▸ le_self_add))
  let c := finBasis ℝ F
  let φ (i : Fin (finrank ℝ F)) : F →L[ℝ] ℝ := (c.coord i).toContinuousLinearMap
  let M : ℝ≥0 := ∑ i, ‖c i‖₊ * ‖φ i‖₊
  refine ⟨C * M, fun {u D} hu hD h => ?_⟩
  set S := eLpNorm u p (μ.restrict Ω) + ∑ j, eLpNorm (D j) p (μ.restrict Ω)
  have hi (i) : eLpNorm (fun x => φ i (u x) • c i) pstar (μ.restrict Ω) ≤
      ‖c i‖₊ * (C * (‖φ i‖₊ * S)) := by
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (c i)).eLpNorm_comp_le
      (u := fun x => φ i (u x)) (p := pstar) (μ := μ.restrict Ω)
    rw [eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_toSpanSingleton] at h1
    refine h1.trans ?_
    gcongr
    refine (hC (u := fun x => φ i (u x)) (D := fun j x => φ i (D j x))
      ((φ i).comp_memLp' hu) (fun j => (φ i).comp_memLp' (hD j))
      fun j => (h j).clm_comp (φ i)).trans ?_
    gcongr
    rw [mul_add, Finset.mul_sum]
    gcongr <;> exact (φ i).eLpNorm_comp_le
  have hsum : (∑ i, fun x => φ i (u x) • c i) = u := by
    ext1 x
    rw [Finset.sum_apply]
    exact c.sum_repr (u x)
  calc eLpNorm u pstar (μ.restrict Ω)
      = eLpNorm (∑ i, fun x => φ i (u x) • c i) pstar (μ.restrict Ω) := by rw [hsum]
    _ ≤ ∑ i, eLpNorm (fun x => φ i (u x) • c i) pstar (μ.restrict Ω) := eLpNorm_sum_le hps
    _ ≤ ∑ i, ‖c i‖₊ * (C * (‖φ i‖₊ * S)) := Finset.sum_le_sum fun i _ => hi i
    _ = (C * M : ℝ≥0) * S := by
      push_cast [M]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

end VectorValued

end TauCeti

end
