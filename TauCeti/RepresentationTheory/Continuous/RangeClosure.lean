/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Extending a representation to a completion

Let `D` be a vector space with a linear map `R` into a Banach space `H`, and let `σ` be a
representation of a group or monoid `G` on `D`. If every `σ g` satisfies an a priori estimate
`‖R (σ g u)‖ ≤ C ‖R u‖`, it extends by continuity to the closure of the range of `R`
(`LinearMap.rangeClosure`), and the extensions form a representation of `G` by bounded operators
(`Representation.rangeClosureRepresentation`). For example, `D` can be the smooth sections of a
vector bundle, `R` the readings of a section in finitely many charts and frames, and the closure a
Sobolev space of sections.

* **Strong continuity.** If `G` is a locally compact Baire group and `g ↦ R (σ g u)` is continuous
  for every `u : D`, the extended representation is strongly continuous
  (`Representation.continuous_rangeClosureRepresentation_apply`). No bound on the operators `σ g`
  uniform in `g` is assumed.
  Consequently the a priori estimates hold uniformly for `g` in a compact set
  (`Representation.exists_forall_norm_apply_le_of_isCompact`).
* **Intertwining operators.** An operator `P : D → D'` with `P ∘ σ g = τ g ∘ P` satisfying an a
  priori estimate extends to an intertwining map of the extended representations
  (`Representation.rangeClosureIntertwiningMap`).

## Main definitions

* `Representation.rangeClosureRepresentation`: the extension of a representation to the closure of
  the range of `R`.
* `Representation.rangeClosureIntertwiningMap`: the extension of an intertwining operator.
-/

public section

noncomputable section

open scoped ContRepresentation

namespace Representation

section Defs

variable {𝕜 G D D' H H' : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [AddCommGroup D]
  [Module 𝕜 D] [AddCommGroup D'] [Module 𝕜 D'] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup H'] [NormedSpace 𝕜 H'] [CompleteSpace H']
  (σ : Representation 𝕜 G D) (R : D →ₗ[𝕜] H) (hσ : ∀ g, ∃ C, ∀ u, ‖R (σ g u)‖ ≤ C * ‖R u‖)
  (τ : Representation 𝕜 G D') (R' : D' →ₗ[𝕜] H') (hτ : ∀ g, ∃ C, ∀ u, ‖R' (τ g u)‖ ≤ C * ‖R' u‖)

/-- **Extending a representation to a completion.** Let `σ` be a representation of `G` on `D` such
that every `σ g` satisfies an a priori estimate `‖R (σ g u)‖ ≤ C ‖R u‖`. The representation of `G`
on the closure of the range of `R` by the continuous extensions of the operators `σ g`
(`LinearMap.rangeClosureExtension`). -/
def rangeClosureRepresentation : ContRepresentation 𝕜 G R.rangeClosure :=
  .ofMonoidHom
    { toFun g := R.rangeClosureExtension R (σ g)
      map_one' := LinearMap.rangeClosureExtension_eq _ fun u ↦ by simp
      map_mul' g h := LinearMap.rangeClosureExtension_eq _ fun u ↦ by
        rw [mul_apply_eq_comp, LinearMap.rangeClosureExtension_toRangeClosure (hσ h),
          LinearMap.rangeClosureExtension_toRangeClosure (hσ g), map_mul, mul_apply_eq_comp] }

/-- Every `g` acts by the continuous extension of `σ g`. -/
theorem rangeClosureRepresentation_apply (g : G) :
    σ.rangeClosureRepresentation R hσ g = R.rangeClosureExtension R (σ g) :=
  (rfl)

/-- The extended representation acts on the elements `R u` as `σ` acts on `u`. -/
@[simp]
theorem rangeClosureRepresentation_toRangeClosure (g : G) (u : D) :
    σ.rangeClosureRepresentation R hσ g (R.toRangeClosure u) = R.toRangeClosure (σ g u) :=
  LinearMap.rangeClosureExtension_toRangeClosure (hσ g) u

variable {σ R τ R'}

/-- **Extending an intertwining operator.** An operator `P` with `P (σ g u) = τ g (P u)` which
satisfies an a priori estimate `‖R' (P u)‖ ≤ C ‖R u‖` extends to an intertwining map between the
representations on the completions. -/
def rangeClosureIntertwiningMap (P : D →ₗ[𝕜] D') (hP : ∃ C, ∀ u, ‖R' (P u)‖ ≤ C * ‖R u‖)
    (hPσ : ∀ g u, P (σ g u) = τ g (P u)) :
    σ.rangeClosureRepresentation R hσ →ⁱL τ.rangeClosureRepresentation R' hτ where
  toContinuousLinearMap := R.rangeClosureExtension R' P
  isIntertwining' g := LinearMap.rangeClosure_ext _ fun u ↦ by
    simp [LinearMap.rangeClosureExtension_toRangeClosure hP, hPσ]

/-- The intertwining map extending `P` is the continuous extension of `P`. -/
@[simp]
theorem toContinuousLinearMap_rangeClosureIntertwiningMap (P : D →ₗ[𝕜] D')
    (hP : ∃ C, ∀ u, ‖R' (P u)‖ ≤ C * ‖R u‖) (hPσ : ∀ g u, P (σ g u) = τ g (P u)) :
    (rangeClosureIntertwiningMap hσ hτ P hP hPσ).toContinuousLinearMap =
      R.rangeClosureExtension R' P :=
  (rfl)

/-- The intertwining map extending `P` acts as the continuous extension of `P`. -/
theorem rangeClosureIntertwiningMap_apply (P : D →ₗ[𝕜] D')
    (hP : ∃ C, ∀ u, ‖R' (P u)‖ ≤ C * ‖R u‖) (hPσ : ∀ g u, P (σ g u) = τ g (P u))
    (x : R.rangeClosure) :
    rangeClosureIntertwiningMap hσ hτ P hP hPσ x = R.rangeClosureExtension R' P x :=
  (rfl)

/-- The intertwining map extending `P` sends `R u` to `R' (P u)`. -/
@[simp]
theorem rangeClosureIntertwiningMap_toRangeClosure (P : D →ₗ[𝕜] D')
    (hP : ∃ C, ∀ u, ‖R' (P u)‖ ≤ C * ‖R u‖) (hPσ : ∀ g u, P (σ g u) = τ g (P u)) (u : D) :
    rangeClosureIntertwiningMap hσ hτ P hP hPσ (R.toRangeClosure u) = R'.toRangeClosure (P u) :=
  LinearMap.rangeClosureExtension_toRangeClosure hP u

end Defs

section StrongContinuity

variable {𝕜 G D H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [BaireSpace G] [AddCommGroup D] [Module 𝕜 D]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H] {σ : Representation 𝕜 G D}
  {R : D →ₗ[𝕜] H} (hσ : ∀ g, ∃ C, ∀ u, ‖R (σ g u)‖ ≤ C * ‖R u‖)

/-- **Strong continuity of the extended representation.** For a locally compact Baire group `G`,
such as a locally compact Hausdorff group, the extension of `σ` to the closure of the range of `R`
is strongly continuous as soon as `g ↦ R (σ g u)` is continuous for every `u : D`. -/
theorem continuous_rangeClosureRepresentation_apply (hc : ∀ u, Continuous fun g ↦ R (σ g u))
    (x : R.rangeClosure) : Continuous fun g ↦ σ.rangeClosureRepresentation R hσ g x := by
  refine ContRepresentation.continuous_apply_of_dense
    (W := LinearMap.range R.toRangeClosure) ?_ ?_ ?_ x
  · rw [LinearMap.coe_range]
    exact R.denseRange_toRangeClosure
  · rintro g _ ⟨u, rfl⟩
    exact ⟨σ g u, by simp⟩
  · rintro _ ⟨u, rfl⟩
    simp only [rangeClosureRepresentation_toRangeClosure]
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    simpa only [Function.comp_def, LinearMap.coe_toRangeClosure] using hc u

include hσ in
/-- **Uniform bounds on compact sets.** Under the hypotheses of
`Representation.continuous_rangeClosureRepresentation_apply`, the a priori estimates of the
operators `σ g` hold with one constant for all `g` in a compact set. -/
theorem exists_forall_norm_apply_le_of_isCompact (hc : ∀ u, Continuous fun g ↦ R (σ g u))
    {K : Set G} (hK : IsCompact K) : ∃ C, ∀ g ∈ K, ∀ u, ‖R (σ g u)‖ ≤ C * ‖R u‖ := by
  obtain ⟨C, hC⟩ := ContRepresentation.exists_norm_le_of_isCompact
    (continuous_rangeClosureRepresentation_apply hσ hc) hK
  refine ⟨C, fun g hg u ↦ ?_⟩
  have h := (σ.rangeClosureRepresentation R hσ g).le_of_opNorm_le (hC g hg) (R.toRangeClosure u)
  rwa [rangeClosureRepresentation_toRangeClosure, LinearMap.norm_toRangeClosure,
    LinearMap.norm_toRangeClosure] at h

end StrongContinuity

end Representation
