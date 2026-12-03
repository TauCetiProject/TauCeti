/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Averaging.Basic
public import TauCeti.Analysis.Pseudodifferential.Integral.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.ChangeOfVariables

/-!
# Averaged symbols as Bochner integrals of Sobolev operators

Let a compact group `G` act on `ℝⁿ` and on the coefficient spaces, and let `a` be a symbol of
order `m` vanishing at positions outside a compact set. The average `avg a = ∫ g • a dμ(g)`
(`TauCeti.Symbol.average`) is the coefficient integral of the transported symbols `g • a`, which
all vanish at positions outside one compact set
(`TauCeti.Symbol.exists_compacts_coefficient_transport_eq_zero`). So the comparison of the
operator of a coefficient integral with the Bochner integral of the operators
(`TauCeti.Symbol.quantizeSobolev_integral_apply`) applies:

`Op(avg a) u = ∫ Op(g • a) u dμ(g)` for every `u ∈ H^s`,

as a Bochner integral in `H^{s - m}`.

The group acts on `H^{s,p}(ℝⁿ; V)`, `1 < p < ∞`, by `g • u = σ(g) ∘ u ∘ ρ(g)⁻¹`
(`TauCeti.besselPotentialRep`). On `H^s = H^{s,2}` the quantization of a transported symbol
intertwines these actions, `Op(g • a) ∘ g = g ∘ Op(a)`
(`TauCeti.Symbol.quantizeSobolev_transport_comp_besselPotentialRep`; for general isomorphisms
`TauCeti.Symbol.quantizeSobolev_transport_comp`), so it is the conjugated operator
`Op(g • a) = g • Op(a) • g⁻¹`
(`TauCeti.Symbol.quantizeSobolev_transport_eq_besselPotentialRep`). In the operator space
`H^s → H^{s - m'}`, `m < m'`, where the operator of a coefficient integral is the Bochner integral
of the operators (`TauCeti.Symbol.quantizeSobolev_inclusion_integral`), the averaged quantization
is therefore the Bochner average of the conjugated operators,

`Op(avg a) = ∫ g • Op(a) • g⁻¹ dμ(g)` as operators `H^s → H^{s - m'}`

(`TauCeti.Symbol.quantizeSobolev_inclusion_average`), the operator form of averaging in
Atiyah–Singer. For a left-invariant measure the averaged operator `H^s → H^{s - m}` is equivariant,
`Op(avg a) (g • u) = g • Op(avg a) u`
(`TauCeti.Symbol.quantizeSobolev_average_comp_besselPotentialRep`).

## Main results

* `TauCeti.Symbol.quantizeSobolev_average_apply`: the averaged operator is the average of the
  operators of the transported symbols.
* `TauCeti.Symbol.norm_quantizeSobolev_average_le`,
  `TauCeti.Symbol.norm_quantizeSobolev_average_le_of_probability`: a bound `C` on the operator
  norms of `Op(g • a) : H^s → H^{s - m}`, uniform in `g`, gives the bound `μ(G) C` for the
  averaged operator, and `C` for a probability average.
* `TauCeti.besselPotentialRep`: the representation `g • u = σ(g) ∘ u ∘ ρ(g)⁻¹` of `G` on
  `H^{s,p}(ℝⁿ; V)`.
* `TauCeti.Symbol.quantizeSobolev_transport_comp_besselPotentialRep`: the intertwining relation
  `Op(g • a) ∘ g = g ∘ Op(a)`.
* `TauCeti.Symbol.quantizeSobolev_transport_eq_besselPotentialRep`: `Op(g • a) = g • Op(a) • g⁻¹`.
* `TauCeti.Symbol.quantizeSobolev_inclusion_average`: the averaged quantization is the Bochner
  average of the conjugated quantizations.
* `TauCeti.Symbol.quantizeSobolev_average_comp_besselPotentialRep`: the averaged quantization is
  equivariant on Sobolev spaces.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Chapter III, proof of Theorem 9.7,
  p. 214: compact-group averaging of operators.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

namespace Symbol

variable {n : ℕ}


/-! ### Transport on Sobolev spaces -/

section Transport

variable {V W V' W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup V']
  [InnerProductSpace ℂ V'] [CompleteSpace V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  [CompleteSpace W'] {m : ℝ}

/-- **Quantization of a transported symbol, on Sobolev spaces.** For a linear automorphism `A` of
`ℝⁿ` and isomorphisms `e : V ≃ V'`, `f : W ≃ W'`, the operator `Op(transport A e f a)` intertwines
the actions `u ↦ e ∘ u ∘ A⁻¹` on `H^s(ℝⁿ; V)` and `w ↦ f ∘ w ∘ A⁻¹` on `H^{s - m}(ℝⁿ; W)` with
`Op(a)`. This is the Sobolev form of `TauCeti.Symbol.quantizeSchwartzValue_transport`. -/
theorem quantizeSobolev_transport_comp (A : CoordinateSpace n ≃L[ℝ] CoordinateSpace n)
    (e : V ≃L[ℂ] V') (f : W ≃L[ℂ] W') {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (s : ℝ) :
    (transport A e f a).quantizeSobolev (ha.transport A e f) s ∘L
        BesselPotentialSpace.postcomp _ s 2 (e : V →L[ℂ] V') ∘L
          (BesselPotentialSpace.compContinuousLinearEquiv V ENNReal.one_lt_two
            ENNReal.ofNat_ne_top s A.symm :
              H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V)) =
      BesselPotentialSpace.postcomp _ (s - m) 2 (f : W →L[ℂ] W') ∘L
        (BesselPotentialSpace.compContinuousLinearEquiv W ENNReal.one_lt_two
          ENNReal.ofNat_ne_top (s - m) A.symm :
            H^{s - m}(CoordinateSpace n, W) →L[ℂ] H^{s - m}(CoordinateSpace n, W)) ∘L
          a.quantizeSobolev ha s := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    BesselPotentialSpace.compContinuousLinearEquiv_toBesselPotentialSpaceCLM,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    HasCompactSpatialSupport.quantizeSobolev_toBesselPotentialSpaceCLM]
  congr 1
  ext y
  simp [quantizeSchwartzValue_transport]

end Transport

end Symbol

/-! ### The representation on Sobolev spaces -/

section BesselPotentialRep

variable {G : Type*} [Group G] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The action `u ↦ σ(g) ∘ u ∘ ρ(g)⁻¹` on `H^{s,p}(ℝⁿ; V)` of an element `g`. -/
private def besselPotentialRepFun (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n))
    (σ : G →* (V ≃L[ℂ] V)) (hp : 1 < p) (hp_top : p ≠ ∞) (s : ℝ) (g : G) :
    H^{s, p}(CoordinateSpace n, V) →L[ℂ] H^{s, p}(CoordinateSpace n, V) :=
  BesselPotentialSpace.postcomp _ s p (σ g : V →L[ℂ] V) ∘L
    (BesselPotentialSpace.compContinuousLinearEquiv V hp hp_top s (ρ g).symm :
      H^{s, p}(CoordinateSpace n, V) →L[ℂ] H^{s, p}(CoordinateSpace n, V))

private theorem besselPotentialRepFun_toBesselPotentialSpaceCLM
    (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)) (σ : G →* (V ≃L[ℂ] V)) (hp : 1 < p)
    (hp_top : p ≠ ∞) (s : ℝ) (g : G) (u : 𝓢(CoordinateSpace n, V)) :
    besselPotentialRepFun ρ σ hp hp_top s g (SchwartzMap.toBesselPotentialSpaceCLM s p u) =
      SchwartzMap.toBesselPotentialSpaceCLM s p (schwartzRep ρ σ g u) := by
  simp only [besselPotentialRepFun, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    BesselPotentialSpace.compContinuousLinearEquiv_toBesselPotentialSpaceCLM,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
  congr 1
  ext x
  simp

/-- The representation of `G` on the Bessel-potential space `H^{s,p}(ℝⁿ; V)`, `1 < p < ∞`, induced
by actions `ρ` on `ℝⁿ` and `σ` on `V`: `(g • u)(x) = σ(g) u(ρ(g)⁻¹ x)`. On Schwartz functions it is
`TauCeti.schwartzRep` (`TauCeti.besselPotentialRep_toBesselPotentialSpaceCLM`). -/
def besselPotentialRep (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n))
    (σ : G →* (V ≃L[ℂ] V)) (hp : 1 < p) (hp_top : p ≠ ∞) (s : ℝ) :
    G →* (H^{s, p}(CoordinateSpace n, V) →L[ℂ] H^{s, p}(CoordinateSpace n, V)) where
  toFun := besselPotentialRepFun ρ σ hp hp_top s
  map_one' := BesselPotentialSpace.continuousLinearMap_ext hp_top fun u ↦ by
    rw [besselPotentialRepFun_toBesselPotentialSpaceCLM, map_one, one_apply_eq_self,
      one_apply_eq_self]
  map_mul' g h := BesselPotentialSpace.continuousLinearMap_ext hp_top fun u ↦ by
    rw [mul_apply_eq_comp, besselPotentialRepFun_toBesselPotentialSpaceCLM, map_mul,
      mul_apply_eq_comp, besselPotentialRepFun_toBesselPotentialSpaceCLM,
      besselPotentialRepFun_toBesselPotentialSpaceCLM]

/-- The action of `g` on `H^{s,p}(ℝⁿ; V)` is `u ↦ σ(g) ∘ u ∘ ρ(g)⁻¹`: the pullback along `ρ(g)⁻¹`
followed by `σ(g)`. -/
theorem besselPotentialRep_apply (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n))
    (σ : G →* (V ≃L[ℂ] V)) (hp : 1 < p) (hp_top : p ≠ ∞) (s : ℝ) (g : G) :
    besselPotentialRep ρ σ hp hp_top s g =
      BesselPotentialSpace.postcomp _ s p (σ g : V →L[ℂ] V) ∘L
        (BesselPotentialSpace.compContinuousLinearEquiv V hp hp_top s (ρ g).symm :
          H^{s, p}(CoordinateSpace n, V) →L[ℂ] H^{s, p}(CoordinateSpace n, V)) :=
  (rfl)

/-- On Schwartz functions the representation on `H^{s,p}(ℝⁿ; V)` is `TauCeti.schwartzRep`. -/
@[simp]
theorem besselPotentialRep_toBesselPotentialSpaceCLM
    (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)) (σ : G →* (V ≃L[ℂ] V)) (hp : 1 < p)
    (hp_top : p ≠ ∞) (s : ℝ) (g : G) (u : 𝓢(CoordinateSpace n, V)) :
    besselPotentialRep ρ σ hp hp_top s g (SchwartzMap.toBesselPotentialSpaceCLM s p u) =
      SchwartzMap.toBesselPotentialSpaceCLM s p (schwartzRep ρ σ g u) :=
  besselPotentialRepFun_toBesselPotentialSpaceCLM ρ σ hp hp_top s g u

/-- On distributions the representation on `H^{s,p}(ℝⁿ; V)` is the pullback along `ρ(g)⁻¹`
followed by `σ(g)`. -/
@[simp]
theorem toDistr_besselPotentialRep (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n))
    (σ : G →* (V ≃L[ℂ] V)) (hp : 1 < p) (hp_top : p ≠ ∞) (s : ℝ) (g : G)
    (u : H^{s, p}(CoordinateSpace n, V)) :
    (besselPotentialRep ρ σ hp hp_top s g u).toDistr =
      PointwiseConvergenceCLM.postcomp _ (σ g : V →L[ℂ] V)
        (TemperedDistribution.compCLMOfContinuousLinearEquiv V (ρ g).symm u.toDistr) := by
  simp only [besselPotentialRep_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,
    BesselPotentialSpace.toDistr_postcomp, BesselPotentialSpace.toDistr_compContinuousLinearEquiv]

end BesselPotentialRep

namespace Symbol

/-! ### Averages applied to Sobolev functions -/

section AverageApply

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℝ}
  {ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)} {σ : G →* (V ≃L[ℂ] V)}
  {τ : G →* (W ≃L[ℂ] W)}
  (hρ : Continuous fun g ↦ (ρ g : CoordinateSpace n →L[ℝ] CoordinateSpace n))
  (hσ : Continuous fun g ↦ (σ g : V →L[ℂ] V)) (hτ : Continuous fun g ↦ (τ g : W →L[ℂ] W))
  {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)

include ha in
/-- **The averaged operator is the average of the operators of the transported symbols.** For the
average of a symbol `a` with compact spatial support over a compact group,
`Op(avg a) u = ∫ Op(g • a) u dμ(g)` for every `u ∈ H^s`, as a Bochner integral in
`H^{s - m}`. -/
theorem quantizeSobolev_average_apply (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s u =
      ∫ g, (transport (ρ g) (σ g) (τ g) a).quantizeSobolev (ha.transport (ρ g) (σ g) (τ g)) s u
        ∂μ := by
  obtain ⟨L, hL⟩ := exists_compacts_coefficient_transport_eq_zero (σ := σ) (τ := τ) hρ ha
  simp only [average_eq_integral]
  exact quantizeSobolev_integral_apply _ (continuous_iteratedFDeriv_transport hρ hσ hτ a)
    (exists_bound_transport hρ hσ hτ a) hL μ _ s u

include ha in
/-- **Operator-norm control of averages.** If the operators `Op(g • a) : H^s → H^{s - m}` of the
transported symbols have norm at most `C` for every `g`, the averaged operator has norm at most
`μ(G) C`. -/
theorem norm_quantizeSobolev_average_le (s : ℝ) {C : ℝ}
    (hC : ∀ g, ‖(transport (ρ g) (σ g) (τ g) a).quantizeSobolev
      (ha.transport (ρ g) (σ g) (τ g)) s‖ ≤ C) :
    ‖(average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s‖ ≤ μ.real univ * C := by
  obtain ⟨L, hL⟩ := exists_compacts_coefficient_transport_eq_zero (σ := σ) (τ := τ) hρ ha
  simp only [average_eq_integral]
  exact norm_quantizeSobolev_integral_le _ (continuous_iteratedFDeriv_transport hρ hσ hτ a)
    (exists_bound_transport hρ hσ hτ a) hL μ _ s hC

include ha in
/-- **Operator-norm control of averages.** A probability average of a symbol has operator norm
`H^s → H^{s - m}` at most `sup_g ‖Op(g • a)‖`. -/
theorem norm_quantizeSobolev_average_le_of_probability [IsProbabilityMeasure μ] (s : ℝ) {C : ℝ}
    (hC : ∀ g, ‖(transport (ρ g) (σ g) (τ g) a).quantizeSobolev
      (ha.transport (ρ g) (σ g) (τ g)) s‖ ≤ C) :
    ‖(average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s‖ ≤ C := by
  simpa using norm_quantizeSobolev_average_le μ hρ hσ hτ ha s hC

end AverageApply

/-! ### Averages of conjugated operators and equivariance -/

section Average

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m m' : ℝ}
  {ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)} {σ : G →* (V ≃L[ℂ] V)}
  {τ : G →* (W ≃L[ℂ] W)}
  (hρ : Continuous fun g ↦ (ρ g : CoordinateSpace n →L[ℝ] CoordinateSpace n))
  (hσ : Continuous fun g ↦ (σ g : V →L[ℂ] V)) (hτ : Continuous fun g ↦ (τ g : W →L[ℂ] W))

omit [TopologicalSpace G] [ContinuousInv G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [IsFiniteMeasure μ] in
/-- **Quantization of a transported symbol intertwines the representations**:
`Op(g • a) ∘ g = g ∘ Op(a)` on Sobolev spaces, for the representations
`TauCeti.besselPotentialRep` on `H^s(ℝⁿ; V)` and `H^{s - m}(ℝⁿ; W)`. -/
theorem quantizeSobolev_transport_comp_besselPotentialRep {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (g : G) :
    (transport (ρ g) (σ g) (τ g) a).quantizeSobolev (ha.transport _ _ _) s ∘L
        besselPotentialRep ρ σ ENNReal.one_lt_two ENNReal.ofNat_ne_top s g =
      besselPotentialRep ρ τ ENNReal.one_lt_two ENNReal.ofNat_ne_top (s - m) g ∘L
        a.quantizeSobolev ha s := by
  simpa only [besselPotentialRep_apply, ContinuousLinearMap.comp_assoc] using
    quantizeSobolev_transport_comp (ρ g) (σ g) (τ g) ha s

omit [TopologicalSpace G] [ContinuousInv G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [IsFiniteMeasure μ] in
/-- **Quantization of a transported symbol is the conjugated operator**:
`Op(g • a) = g • Op(a) • g⁻¹` on Sobolev spaces, for the representations
`TauCeti.besselPotentialRep` on `H^s(ℝⁿ; V)` and `H^{s - m}(ℝⁿ; W)`. -/
theorem quantizeSobolev_transport_eq_besselPotentialRep {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (g : G) :
    (transport (ρ g) (σ g) (τ g) a).quantizeSobolev (ha.transport _ _ _) s =
      besselPotentialRep ρ τ ENNReal.one_lt_two ENNReal.ofNat_ne_top (s - m) g ∘L
        a.quantizeSobolev ha s ∘L
          besselPotentialRep ρ σ ENNReal.one_lt_two ENNReal.ofNat_ne_top s g⁻¹ := by
  have hg : besselPotentialRep ρ σ ENNReal.one_lt_two ENNReal.ofNat_ne_top s g ∘L
      besselPotentialRep ρ σ ENNReal.one_lt_two ENNReal.ofNat_ne_top s g⁻¹ =
        ContinuousLinearMap.id ℂ _ := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel, map_one,
      ContinuousLinearMap.one_def]
  rw [← ContinuousLinearMap.comp_assoc, ← quantizeSobolev_transport_comp_besselPotentialRep,
    ContinuousLinearMap.comp_assoc, hg, ContinuousLinearMap.comp_id]

include hρ hσ hτ in
/-- **The averaged quantization is the average of the conjugated quantizations.** For a symbol
`a` of order `m` with compact spatial support and `m < m'`, as bounded operators
`H^s → H^{s - m'}`, the quantization of the average of `a` is the Bochner integral

`Op(avg a) = ∫ g • Op(a) • g⁻¹ dμ(g)`,

for the representations `TauCeti.besselPotentialRep` of `G` on `H^s(ℝⁿ; V)` and
`H^{s - m'}(ℝⁿ; W)`. -/
theorem quantizeSobolev_inclusion_average (h : m < m') {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    (inclusion h.le (average μ hρ hσ hτ a)).quantizeSobolev
        ((ha.average μ hρ hσ hτ).inclusion h.le) s =
      ∫ g, besselPotentialRep ρ τ ENNReal.one_lt_two ENNReal.ofNat_ne_top (s - m') g ∘L
        (inclusion h.le a).quantizeSobolev (ha.inclusion h.le) s ∘L
          besselPotentialRep ρ σ ENNReal.one_lt_two ENNReal.ofNat_ne_top s g⁻¹ ∂μ := by
  -- All the transported symbols `g • a` vanish outside one compact set `K`.
  obtain ⟨L, hL⟩ := exists_compacts_coefficient_transport_eq_zero (σ := σ) (τ := τ) hρ ha
  refine Eq.trans (by congr 1; rw [average_eq_integral])
    ((quantizeSobolev_inclusion_integral (fun g ↦ transport (ρ g) (σ g) (τ g) a)
      (continuous_iteratedFDeriv_transport hρ hσ hτ a) (exists_bound_transport hρ hσ hτ a) hL μ h
      s).trans (integral_congr_ae (.of_forall fun g ↦ ?_)))
  dsimp only
  rw [← quantizeSobolev_transport_eq_besselPotentialRep]
  congr 1
  exact (transport_inclusion h.le _ _ _ a).symm

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

include hρ hσ hτ in
/-- **The averaged quantization is equivariant on Sobolev spaces.** For a left-invariant measure
and a symbol `a` with compact spatial support, the quantization `H^s → H^{s - m}` of the average of
`a` intertwines the representations `TauCeti.besselPotentialRep` of `G`:
`Op(avg a) (h • u) = h • Op(avg a) u`. -/
theorem quantizeSobolev_average_comp_besselPotentialRep {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (h : G) :
    (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s ∘L
        besselPotentialRep ρ σ ENNReal.one_lt_two ENNReal.ofNat_ne_top s h =
      besselPotentialRep ρ τ ENNReal.one_lt_two ENNReal.ofNat_ne_top (s - m) h ∘L
        (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s := by
  have h₂ : (transport (ρ h) (σ h) (τ h) (average μ hρ hσ hτ a)).quantizeSobolev
      ((ha.average μ hρ hσ hτ).transport _ _ _) s =
        (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s := by
    congr 1
    exact transport_average μ hρ hσ hτ a h
  have h₁ := quantizeSobolev_transport_comp_besselPotentialRep (ρ := ρ) (σ := σ) (τ := τ)
    (ha.average μ hρ hσ hτ) s h
  rwa [h₂] at h₁

end Average

end Symbol

end TauCeti
