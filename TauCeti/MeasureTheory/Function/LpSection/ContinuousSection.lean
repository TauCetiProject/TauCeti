/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.Topology.VectorBundle.ContinuousSection.Action

/-!
# Continuous sections as `Lᵖ` sections

Let `E → B` be a vector bundle over `ℝ` or `ℂ` on a compact, second-countable base, with continuous
fibre norm, and let `μ` be a finite measure on the Borel sets of `B`. A continuous section `s` has
bounded fibre norm, at most its sup norm `‖s‖`, so it defines a class in `Lᵖ(E, μ)` for every
`p`. This is a continuous linear map from the Banach space `Γ(E)` of continuous sections with the
sup norm (`TauCeti.ContinuousSection.toLpSection`), of norm at most `μ(B) ^ (1 / p)`
(`TauCeti.ContinuousSection.norm_toLpSection_le`). It is injective when `μ` charges every nonempty
open set (`TauCeti.ContinuousSection.toLpSection_injective`): two continuous sections which agree
almost everywhere then agree everywhere. Without that hypothesis it is not: for the zero measure
every section has class `0`.

For a group `G` acting on `E` by isometries of the fibres covering a measure-preserving action on
`B` by homeomorphisms, this map intertwines the representation of `G` on continuous sections
(`TauCeti.IsometricBundleAction.continuousSectionRepresentation`) with the one on `Lᵖ` sections
(`TauCeti.IsometricBundleAction.lpSectionRepresentation`)
(`TauCeti.IsometricBundleAction.toLpSection_continuousSectionRepresentation`), and so is a
continuous intertwining map between them
(`TauCeti.IsometricBundleAction.continuousSectionToLpSection`). For `p = 2` and an invariant
Hermitian metric, this compares the sup-norm representation on continuous sections with the unitary
representation on `L²` sections.

The construction is the bundle counterpart of Mathlib's `ContinuousMap.toLp`, the class in `Lᵖ` of a
continuous function on a compact space.

## Main definitions

* `TauCeti.ContinuousSection.toLpSection`: the class in `Lᵖ(E, μ)` of a continuous section.
* `TauCeti.IsometricBundleAction.continuousSectionToLpSection`: the same map, as an intertwining
  map of the continuous-section and `Lᵖ`-section representations.

## Main results

* `TauCeti.ContinuousSection.coeFn_toLpSection`: the class of `s` is represented by `s`.
* `TauCeti.ContinuousSection.norm_toLpSection_le`: the norm bound `‖s‖_p ≤ μ(B) ^ (1 / p) ‖s‖`.
* `TauCeti.ContinuousSection.toLpSection_injective`: injectivity for a measure positive on open
  sets.
* `TauCeti.IsometricBundleAction.toLpSection_continuousSectionRepresentation`: equivariance.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §6
  (the action of a compact group on the sections of an equivariant bundle).
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal NNReal ContRepresentation

namespace TauCeti

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  (p : ℝ≥0∞) (μ : Measure B) [IsFiniteMeasure μ]

namespace ContinuousSection

omit [SecondCountableTopology B] in
/-- Over a compact base, the fibre norm of a continuous section is `p`-integrable for a finite
measure, being bounded by the sup norm. -/
theorem memLp_norm (s : ContinuousSection 𝕜 F E) : MemLp (fun x ↦ ‖s x‖) p μ :=
  .of_bound s.continuous.norm_bundle_of_continuousFiberNorm.aestronglyMeasurable ‖s‖
    (ae_of_all _ fun x ↦ by simpa using s.norm_apply_le x)

variable [Fact (1 ≤ p)]

/-- **Continuous sections as `Lᵖ` sections.** Over a compact base with a finite measure `μ`, the
class in `Lᵖ(E, μ)` of a continuous section, as a continuous linear map from the continuous
sections with the sup norm. -/
def toLpSection : ContinuousSection 𝕜 F E →L[𝕜] LpSection 𝕜 F E p μ :=
  LinearMap.mkContinuous
    { toFun s := LpSection.mk (𝕜 := 𝕜) s (.of_continuous s.continuous) (s.memLp_norm p μ)
      map_add' s t := by
        rw [LpSection.mk_add]
        exact LpSection.mk_eq_mk_iff.2 (ae_of_all _ fun x ↦ add_apply s t x)
      map_smul' c s := by
        rw [RingHom.id_apply, LpSection.mk_smul]
        exact LpSection.mk_eq_mk_iff.2 (ae_of_all _ fun x ↦ smul_apply c s x) }
    (measureUnivNNReal μ ^ p.toReal⁻¹) fun s ↦ by
      refine LpSection.norm_le_of_ae_bound _ (norm_nonneg s) ?_
      filter_upwards [LpSection.coeFn_mk (𝕜 := 𝕜) (p := p) (.of_continuous s.continuous)
        (s.memLp_norm p μ)] with x hx
      exact hx ▸ s.norm_apply_le x

/-- The class of a continuous section `s` is the class `LpSection.mk` of `s`. -/
theorem toLpSection_apply (s : ContinuousSection 𝕜 F E) :
    toLpSection p μ s = LpSection.mk (𝕜 := 𝕜) s (.of_continuous s.continuous) (s.memLp_norm p μ) :=
  (rfl)

/-- The class of a continuous section `s` is represented by `s`. -/
theorem coeFn_toLpSection (s : ContinuousSection 𝕜 F E) : ∀ᵐ x ∂μ, toLpSection p μ s x = s x :=
  LpSection.coeFn_mk _ _

/-- The `Lᵖ` norm of a continuous section is at most `μ(B) ^ (1 / p)` times its sup norm. -/
theorem norm_toLpSection_le (s : ContinuousSection 𝕜 F E) :
    ‖toLpSection p μ s‖ ≤ measureUnivNNReal μ ^ p.toReal⁻¹ * ‖s‖ :=
  LpSection.norm_le_of_ae_bound _ (norm_nonneg s) <|
    (coeFn_toLpSection p μ s).mono fun x hx ↦ hx ▸ s.norm_apply_le x

/-- **Injectivity.** For a measure positive on nonempty open sets, two continuous sections with the
same class in `Lᵖ(E, μ)` are equal. -/
theorem toLpSection_injective [μ.IsOpenPosMeasure] :
    Function.Injective (toLpSection (𝕜 := 𝕜) (F := F) (E := E) p μ) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs ↦ ext fun x ↦ norm_eq_zero.1 ?_
  -- The fibre norm of `s` is continuous and vanishes almost everywhere, hence everywhere.
  have hs' := coeFn_toLpSection p μ s
  rw [hs] at hs'
  have hae : (fun x ↦ ‖s x‖) =ᵐ[μ] 0 := by
    filter_upwards [hs', LpSection.coeFn_zero (𝕜 := 𝕜) (F := F) (E := E) (p := p) (μ := μ)]
      with y h₁ h₂
    rw [Pi.zero_apply, ← h₁, h₂, norm_zero]
  exact congrFun ((Continuous.ae_eq_iff_eq μ s.continuous.norm_bundle_of_continuousFiberNorm
    continuous_const).1 hae) x

end ContinuousSection

/-! ### Equivariance -/

namespace IsometricBundleAction

variable [FiniteDimensional 𝕜 F] {G : Type*} [Group G] [MulAction G B] [ContinuousConstSMul G B]
  (Φ : IsometricBundleAction 𝕜 F E G) {μ} (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  [Fact (1 ≤ p)]

/-- **Equivariance of the `Lᵖ` class of a continuous section.** The class in `Lᵖ(E, μ)` of a
continuous section moved by `g` is the class of the section, moved by `g` in `Lᵖ(E, μ)`. -/
theorem toLpSection_continuousSectionRepresentation (g : G) (s : ContinuousSection 𝕜 F E) :
    ContinuousSection.toLpSection p μ (Φ.continuousSectionRepresentation g s) =
      Φ.lpSectionRepresentation hμ p g (ContinuousSection.toLpSection p μ s) := by
  refine LpSection.ext _ _ ?_
  filter_upwards [ContinuousSection.coeFn_toLpSection p μ (Φ.continuousSectionRepresentation g s),
    Φ.coeFn_lpSectionRepresentation hμ g (ContinuousSection.toLpSection p μ s),
    (hμ g⁻¹).quasiMeasurePreserving.ae (ContinuousSection.coeFn_toLpSection p μ s)]
    with y h₁ h₂ h₃
  rw [h₁, h₂, continuousSectionRepresentation_apply]
  exact congrArg (Φ g y) h₃.symm

/-- **The `Lᵖ` realization of the continuous-section representation.** Taking classes in
`Lᵖ(E, μ)` is a continuous intertwining map from the representation on continuous sections with the
sup norm to the representation on `Lᵖ` sections. -/
def continuousSectionToLpSection :
    Φ.continuousSectionRepresentation →ⁱL Φ.lpSectionRepresentation hμ p where
  toContinuousLinearMap := ContinuousSection.toLpSection p μ
  isIntertwining' g := ContinuousLinearMap.ext fun s ↦
    Φ.toLpSection_continuousSectionRepresentation p hμ g s

@[simp]
theorem coe_continuousSectionToLpSection :
    ⇑(Φ.continuousSectionToLpSection p hμ) = ContinuousSection.toLpSection p μ :=
  (rfl)

end IsometricBundleAction

end TauCeti
