/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Representation
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.RepresentationTheory.Continuous.Transport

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
open scoped CStarAlgebra

namespace TauCeti.CStarAction.CovariantRepresentation

variable {G A H K ι : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NonUnitalCStarAlgebra A] {α : CStarAction G A}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : CovariantRepresentation α H} {Q : CovariantRepresentation α K}
  {R : ι → CovariantRepresentation α H} {l : Filter ι} [l.IsCountablyGenerated]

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

/-- Weak containment holds exactly when every element annihilated by `Q` is annihilated by `P`. -/
theorem isWeaklyContained_iff_forall : P.IsWeaklyContained Q μ ↔
    ∀ x, Q.integratedFull μ x = 0 → P.integratedFull μ x = 0 := by
  simp only [isWeaklyContained_iff, TwoSidedIdeal.le_iff, Set.subset_def, SetLike.mem_coe,
    TwoSidedIdeal.mem_ker]

/-- A weakly contained pair annihilates each element killed by the containing pair. -/
theorem IsWeaklyContained.integratedFull_eq_zero (h : P.IsWeaklyContained Q μ)
    {x : FullCrossedProduct α μ} (hx : Q.integratedFull μ x = 0) : P.integratedFull μ x = 0 :=
  isWeaklyContained_iff_forall.mp h x hx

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
  apply isWeaklyContained_iff_forall.mpr
  intro x hx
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
  apply isWeaklyContained_iff_forall.mpr
  intro x hx
  ext v
  refine tendsto_nhds_unique_of_frequently_eq (tendsto_integratedFull_apply hπ hU x v)
    tendsto_const_nhds (hR.mono fun i hi => ?_)
  rw [hi.integratedFull_eq_zero hx]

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
  let σ (i : ι) := ContinuousLinearEquiv.congr (U i).symm.toContinuousLinearEquiv ρ
  have hu (i : ι) : (σ i).IsUnitary := hρ.congr (U i).symm
  have hc (i : ι) (v : H) : Continuous fun g => σ i g v := by
    simp only [σ, ContinuousLinearEquiv.congr_apply]
    exact (U i).symm.continuous.comp (hcρ _)
  refine isWeaklyContained_of_tendsto (R := fun i => (hu i).toCovariantRepresentation (hc i))
    (l := l) ?_ ?_ (.of_forall fun i => ?_)
  · intro a v
    simp only [toCovariantRepresentation_coefficient]
    exact tendsto_const_nhds
  · simpa [σ] using h
  · refine isWeaklyContained_of_injective (T := (U i).toContinuousLinearEquiv.toContinuousLinearMap)
      (U i).injective ?_ ?_
    · intro a
      ext v
      simp
    · intro g
      ext v
      simp [σ]

end ContRepresentation.IsUnitary
