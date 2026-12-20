/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.L1
public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Scalar
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Representation
import TauCeti.Analysis.CStarAlgebra.Representation.Norm
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Weak containment and strong limits of covariant representations

A covariant pair `P` is weakly contained in `Q` if its integrated representation of the full
crossed product kills every element killed by that of `Q`. This relation is preserved under
pointwise strong limits in the first variable. In particular a strong limit of unitary conjugates
of a group representation is weakly contained in it, without any convergence of the conjugating
unitaries themselves.

The limits are along countably generated filters (for example a one-sided real limit), so
pointwise convergence suffices for dominated convergence of the vector integrals. We use
`FullCrossedProduct.denseRange_of` and contractivity to pass to the full crossed product;
no operator-norm continuity of the group representations is required.
-/

public section

open Filter MeasureTheory Topology
open scoped CompactlySupported CStarAlgebra

namespace TauCeti.CStarAction.CovariantRepresentation

variable {G A H K ι : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NonUnitalCStarAlgebra A] {α : CStarAction G A}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : CovariantRepresentation α H} {Q : CovariantRepresentation α K}
  {R : ι → CovariantRepresentation α H} {l : Filter ι} [l.IsCountablyGenerated]

section Integrals

variable {μ : Measure G}
  (hπ : ∀ a v, Tendsto (fun i => (R i).coefficient a v) l (𝓝 (P.coefficient a v)))
  (hU : ∀ g v, Tendsto (fun i => (R i).group g v) l (𝓝 (P.group g v)))

include hπ hU

private theorem tendsto_integral_coefficient_group {f : G → A} (hf : Integrable f μ) (v : H)
    (hm : ∀ i, AEStronglyMeasurable (fun g => (R i).coefficient (f g) ((R i).group g v)) μ) :
    Tendsto (fun i => ∫ g, (R i).coefficient (f g) ((R i).group g v) ∂μ) l
      (𝓝 (∫ g, P.coefficient (f g) (P.group g v) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun g => ‖f g‖ * ‖v‖)
    (.of_forall hm) (.of_forall fun i => .of_forall fun g => ?_)
    (hf.norm.mul_const _) (.of_forall fun g => ?_)
  · simpa only [one_mul] using (R i).coefficient.norm_apply_apply_le_of_opNorm_le
      ((R i).isUnitary.norm_le_one g) (f g) v
  · exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      (T := fun i => (R i).coefficient (f g))
      (.of_forall fun i => NonUnitalStarAlgHom.norm_apply_le (R i).coefficient (f g))
      (hπ _ _) (hU g v)

/-- Pointwise strong convergence of both parts of a covariant pair gives strong convergence
of the integrated operators for any fixed Bochner `L¹` coefficient function. -/
theorem tendsto_integratedOperatorBochnerL1_apply [R1Space G] [BorelSpace G]
    [μ.InnerRegularCompactLTTop] (f : Lp A 1 μ) (v : H) :
    Tendsto (fun i => (R i).integratedOperatorBochnerL1 μ f v) l
      (𝓝 (P.integratedOperatorBochnerL1 μ f v)) := by
  simp only [integratedOperatorBochnerL1_apply]
  exact tendsto_integral_coefficient_group hπ hU (L1.integrable_coeFn f) v fun i =>
    ((R i).integrable_integrand_of_integrable (L1.integrable_coeFn f) v).aestronglyMeasurable

/-- Strong convergence on compactly supported functions requires only finiteness of the
measure on compact sets, not inner regularity. -/
theorem tendsto_integratedOperator_apply [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]
    (f : C_c(G, A)) (v : H) :
    Tendsto (fun i => (R i).integratedOperator μ f v) l (𝓝 (P.integratedOperator μ f v)) := by
  simp only [integratedOperator_apply]
  exact tendsto_integral_coefficient_group hπ hU f.integrable v fun i =>
    ((R i).integrable_integrand μ f v).aestronglyMeasurable

end Integrals

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]

/-- Strong convergence of both parts of the pairs passes to every element of the full
crossed product, including for degenerate coefficient representations. -/
theorem tendsto_integratedFull_apply
    (hπ : ∀ a v, Tendsto (fun i => (R i).coefficient a v) l (𝓝 (P.coefficient a v)))
    (hU : ∀ g v, Tendsto (fun i => (R i).group g v) l (𝓝 (P.group g v)))
    (x : FullCrossedProduct α μ) (v : H) :
    Tendsto (fun i => (R i).integratedFull μ x v) l (𝓝 (P.integratedFull μ x v)) := by
  -- Fixing the vector turns the integrated forms into maps with common norm bound ‖v‖.
  let F (S : CovariantRepresentation α H) := (S.integratedFull μ).toContinuousLinearMap.flip v
  have hF (S : CovariantRepresentation α H) : ‖F S‖ ≤ 1 * ‖v‖ := by
    apply ContinuousLinearMap.le_of_opNorm_le
    rw [ContinuousLinearMap.opNorm_flip]
    exact NonUnitalStarAlgHom.norm_toContinuousLinearMap_le _
  have hd : ∀ y ∈ Set.range (FullCrossedProduct.of α μ),
      Tendsto (fun i => F (R i) y) l (𝓝 (F P y)) := by
    rintro _ ⟨f, rfl⟩
    simp only [F, ContinuousLinearMap.flip_apply, NonUnitalStarAlgHom.coe_toContinuousLinearMap,
      integratedFull_of, integratedStarAlgHom_apply]
    exact tendsto_integratedOperator_apply hπ hU f.ofConv v
  simpa only [F, ContinuousLinearMap.flip_apply, NonUnitalStarAlgHom.coe_toContinuousLinearMap]
    using ContinuousLinearMap.tendsto_apply_of_dense FullCrossedProduct.denseRange_of
      (f := fun i => F (R i)) (g := F P) (.of_forall fun i => hF (R i)) hd x

/-- Weak containment of covariant pairs, in the full crossed-product kernel convention.
For the trivial action on `ℂ` and scalar coefficient representations this is weak containment
of unitary group representations. -/
def IsWeaklyContained (P : CovariantRepresentation α H) (Q : CovariantRepresentation α K)
    (μ : Measure G) [μ.IsHaarMeasure] : Prop :=
  TwoSidedIdeal.ker (Q.integratedFull μ) ≤ TwoSidedIdeal.ker (P.integratedFull μ)

/-- Weak containment reverses inclusion of the integrated kernels. -/
theorem isWeaklyContained_iff : P.IsWeaklyContained Q μ ↔
    TwoSidedIdeal.ker (Q.integratedFull μ) ≤ TwoSidedIdeal.ker (P.integratedFull μ) :=
  Iff.rfl

@[simp]
theorem IsWeaklyContained.refl (P : CovariantRepresentation α H) : P.IsWeaklyContained P μ :=
  isWeaklyContained_iff.mpr le_rfl

theorem IsWeaklyContained.trans {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {S : CovariantRepresentation α L}
    (hPQ : P.IsWeaklyContained Q μ) (hQS : Q.IsWeaklyContained S μ) :
    P.IsWeaklyContained S μ :=
  isWeaklyContained_iff.mpr ((isWeaklyContained_iff.mp hQS).trans (isWeaklyContained_iff.mp hPQ))

/-- A bounded injective simultaneous intertwiner implies weak containment. -/
theorem isWeaklyContained_of_injective {T : H →L[ℂ] K} (hT : Function.Injective T)
    (hπ : ∀ a, T ∘L P.coefficient a = Q.coefficient a ∘L T)
    (hU : ∀ g, T ∘L P.group g = Q.group g ∘L T) : P.IsWeaklyContained Q μ := by
  intro x hx
  rw [TwoSidedIdeal.mem_ker] at hx ⊢
  ext v
  apply hT
  simpa only [ContinuousLinearMap.comp_apply, hx, zero_apply, map_zero]
    using DFunLike.congr_fun (comp_integratedFull μ hπ hU x) v

/-- A pointwise strong limit is weakly contained in `Q` if the approximating pairs are
frequently weakly contained in `Q`. -/
theorem isWeaklyContained_of_tendsto
    (hπ : ∀ a v, Tendsto (fun i => (R i).coefficient a v) l (𝓝 (P.coefficient a v)))
    (hU : ∀ g v, Tendsto (fun i => (R i).group g v) l (𝓝 (P.group g v)))
    (hR : ∃ᶠ i in l, (R i).IsWeaklyContained Q μ) : P.IsWeaklyContained Q μ := by
  intro x hx
  rw [TwoSidedIdeal.mem_ker]
  ext v
  refine tendsto_nhds_unique_of_frequently_eq (tendsto_integratedFull_apply hπ hU x v)
    tendsto_const_nhds (hR.mono fun i hi => ?_)
  rw [(TwoSidedIdeal.mem_ker _).mp (hi hx)]

end TauCeti.CStarAction.CovariantRepresentation

open TauCeti.CStarAction.CovariantRepresentation

namespace ContRepresentation.IsUnitary

variable {G H K ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : ContRepresentation ℂ G H} {ρ : ContRepresentation ℂ G K}

/-- A pointwise strong limit `π` of the conjugates `Uᵢ⁻¹ ρ Uᵢ` is weakly contained in `ρ`:
every element of the full group C⋆-algebra annihilated by `ρ` is annihilated by `π`. -/
theorem isWeaklyContained_of_tendsto_conj (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (hcπ : ∀ v, Continuous fun g => π g v) (hcρ : ∀ v, Continuous fun g => ρ g v)
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] (U : ι → H ≃ₗᵢ[ℂ] K)
    (h : ∀ g v, Tendsto (fun i => (U i).symm (ρ g (U i v))) l (𝓝 (π g v))) :
    (hπ.toCovariantRepresentation hcπ).IsWeaklyContained (hρ.toCovariantRepresentation hcρ) μ := by
  let σ (i : ι) : ContRepresentation ℂ G H :=
    .ofMonoidHom <| (MonoidHom.ofClass (U i).symm.conjStarAlgEquiv).comp ρ.toMonoidHom
  have hσ (i : ι) (g : G) (v : H) : σ i g v = (U i).symm (ρ g (U i v)) := by
    rw [← ContRepresentation.toMonoidHom_apply]
    simp [σ, ContRepresentation.toMonoidHom_apply]
  have hu (i : ι) : (σ i).IsUnitary := by
    rw [isUnitary_iff_norm_map]
    intro g v
    simp [hσ, hρ.norm_map]
  have hc (i : ι) (v : H) : Continuous fun g => σ i g v := by
    simp only [hσ]
    exact (U i).symm.continuous.comp (hcρ _)
  refine isWeaklyContained_of_tendsto (R := fun i => (hu i).toCovariantRepresentation (hc i))
    (l := l) ?_ ?_ (.of_forall fun i => ?_)
  · intro a v
    simp only [toCovariantRepresentation_coefficient]
    exact tendsto_const_nhds
  · simpa only [toCovariantRepresentation_group, hσ] using h
  · refine isWeaklyContained_of_injective (T := (U i).toContinuousLinearEquiv.toContinuousLinearMap)
      (U i).injective ?_ ?_
    · intro a
      ext v
      simp
    · intro g
      ext v
      simp [hσ]

end ContRepresentation.IsUnitary
