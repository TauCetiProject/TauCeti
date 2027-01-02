/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.Slice.Injectivity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding.OneForm

/-!
# The Coulomb slice modulo the stabilizer and the local gauge quotient

Let `P → M` be a principal bundle with compact structure group over a compact Riemannian manifold,
with an `Ad`-invariant inner product on the Lie algebra, and let `Θ` be a connection form on `P`.
On the smooth one-forms `η` with `d_Θ^* η = 0` which are small in the Sobolev space `H^s`,
`dim M < 2 s`, this file compares the action of the stabilizer `Z_Θ` of `Θ` with the action of the
gauge group on the connections `Θ + η`: the stabilizer of `Θ + η` is the stabilizer of `η` in `Z_Θ`,
and two such connections are gauge equivalent if and only if the one-forms are in the same orbit of
`Z_Θ`. The small slice is preserved by `Z_Θ`, so `η ↦ Θ + η` induces an injective map from its
quotient by `Z_Θ` to the set of gauge equivalence classes, which preserves stabilizers.

The smallness in `H^s` enters only through the Sobolev embedding of `H^s` into the continuous
sections
(`TauCeti.SquareChartPartition.eventually_forall_ofContMDiffSection_eq_norm_apply_le`), and the
action of `Z_Θ` preserves it because gauge transformations act on `ad(P)` by isometries.

## Main results

* `TauCeti.AssociatedBundle.exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff`: the
  comparison of stabilizers and of orbits, on a neighbourhood which the stabilizer preserves.
* `exists_mem_nhds_forall_gaugeStabilizer_add_inf_eq_and_exists_mem_smul_add_eq_iff`, in the
  namespace `TauCeti.AssociatedBundle`: the same comparison for a subgroup of the gauge group.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (slices for the action of the gauge group on connections).
-/

public section

noncomputable section

open Bundle Filter Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ν : Type*} [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (B : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

omit [T2Space M] [CompactSpace M] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsIsometricSMul G (AdjointModule IG G)] in
/-- An element of the stabilizer of `Θ` acts on `Θ + η` through `η`. -/
private theorem smul_add_eq_add_iff {u : gaugeGroup G P I₀ IG}
    (hu : u ∈ gaugeStabilizer Θ) (η η' : adTensorialForms G P I₀ IG 1) :
    u • (Θ + η.val) = Θ + η'.val ↔ u • η.val = η'.val := by
  rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff] at hu
  rw [smul_add, hu, add_right_inj]

/-- **The slice modulo the stabilizer.** Let `Θ` be a connection form on a principal bundle with
compact structure group over a compact Riemannian manifold `M`, with an `Ad`-invariant inner product
on the Lie algebra, and let `dim M < 2 s`. There is a neighbourhood `U` of `0` in `H^s` such that,
for smooth one-forms `η` and `η'` in `U` and in Coulomb gauge relative to `Θ`:

* the stabilizer of `Θ + η` in the gauge group consists of the elements of the stabilizer of `Θ`
  which fix `η`;
* `Θ + η` and `Θ + η'` are gauge equivalent if and only if `η` and `η'` are in the same orbit of the
  stabilizer of `Θ`, and every gauge transformation carrying `Θ + η` to `Θ + η'` fixes `Θ`.

Moreover the stabilizer of `Θ` preserves the smooth one-forms in `U`, so that it acts on the small
slice. -/
theorem exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff [CompactSpace G]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), (∀ η : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ U →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      gaugeStabilizer (Θ + η.val) = gaugeStabilizer Θ ⊓ gaugeStabilizer η.val ∧
      ∀ η' : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈ U →
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η') = 0 →
        (Θ + η'.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + η.val) ↔
          η'.val ∈ MulAction.orbit (gaugeStabilizer Θ) η.val) ∧
        ∀ u : gaugeGroup G P I₀ IG, u • (Θ + η.val) = Θ + η'.val → u ∈ gaugeStabilizer Θ) ∧
      ∀ u ∈ gaugeStabilizer Θ, ∀ η : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ U →
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection (gaugePullback u η)) ∈ U := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨δ, hδ, h⟩ := exists_forall_mem_gaugeStabilizer_of_smul_add_eq (P := P) hΘ
  -- The neighbourhood `U` consists of the classes of the one-forms `α` with `|α| ≤ δ`.
  have hU := B.eventually_forall_ofContMDiffSection_eq_norm_apply_le hs hδ
  have hη {η : adTensorialForms G P I₀ IG 1}
      (hη : B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ {a | ∀ α,
        B.ofContMDiffSection s α = a → ∀ x w, ‖α x w‖ ≤ δ * ‖w‖}) :
      ∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖ :=
    hη _ rfl
  refine ⟨_, hU, fun η hηU hcη ↦ ⟨?_, fun η' hη'U hcη' ↦
    ⟨⟨?_, ?_⟩, h η η' (hη hηU) (hη hη'U) hcη hcη'⟩⟩, fun u _ η hηU α hα x w ↦ ?_⟩
  · ext u
    simp only [← stabilizer_eq_gaugeStabilizer, Subgroup.mem_inf]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · have huΘ := h η η (hη hηU) (hη hηU) hcη hcη u hu
      exact ⟨(stabilizer_eq_gaugeStabilizer Θ).ge huΘ, (smul_add_eq_add_iff huΘ η η).1 hu⟩
    · exact (smul_add_eq_add_iff ((stabilizer_eq_gaugeStabilizer Θ).le hu.1) η η).2 hu.2
  · rintro ⟨u, hu⟩
    have huΘ := h η η' (hη hηU) (hη hη'U) hcη hcη' u hu
    exact ⟨⟨u, huΘ⟩, (smul_add_eq_add_iff huΘ η η').1 hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, (smul_add_eq_add_iff u.property η η').2 hu⟩
  · -- A gauge transformation acts on the fibres of `ad(P)` by isometries.
    have hα' := congrArg (B.continuousSection hs) hα
    rw [B.continuousSection_ofContMDiffSection, B.continuousSection_ofContMDiffSection] at hα'
    rw [congrFun hα' x, adTensorialOneFormsEquivSection_gaugePullback_apply, gaugeAction_apply,
      PrincipalBundle.Equiv.norm_associatedContinuousLinearEquiv]
    exact hη hηU x w

/-- **The slice modulo the stabilizer, for a subgroup of the gauge group.** In the setting of
`exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff`, there is a neighbourhood `U` of
`0` in `H^s` such that, for every subgroup `H` of the gauge group, for instance the gauge
transformations of determinant `1` of a unitary bundle, and for smooth one-forms `η` and `η'` in `U`
and in Coulomb gauge relative to `Θ`:

* the elements of `H` which fix `Θ + η` are those which fix `Θ` and `η`;
* `Θ + η` and `Θ + η'` are equivalent under `H` if and only if `η` and `η'` are related by an
  element of `H` which fixes `Θ`. -/
theorem exists_mem_nhds_forall_gaugeStabilizer_add_inf_eq_and_exists_mem_smul_add_eq_iff
    [CompactSpace G] (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), ∀ (H : Subgroup (gaugeGroup G P I₀ IG))
      (η : adTensorialForms G P I₀ IG 1),
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ U →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      gaugeStabilizer (Θ + η.val) ⊓ H = gaugeStabilizer Θ ⊓ H ⊓ gaugeStabilizer η.val ∧
      ∀ η' : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈ U →
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η') = 0 →
        ((∃ u ∈ H, u • (Θ + η.val) = Θ + η'.val) ↔
          ∃ u ∈ gaugeStabilizer Θ ⊓ H, u • η.val = η'.val) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨U, hU, h, -⟩ :=
    exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff (P := P) hΘ B hs
  refine ⟨U, hU, fun H η hηU hη ↦ ?_⟩
  obtain ⟨hstab, h⟩ := h η hηU hη
  refine ⟨by rw [hstab, inf_right_comm], fun η' hη'U hη' ↦ ⟨fun ⟨u, hu, hu'⟩ ↦ ?_,
    fun ⟨u, hu, hu'⟩ ↦ ⟨u, hu.2, (smul_add_eq_add_iff hu.1 η η').2 hu'⟩⟩⟩
  have huΘ := (h η' hη'U hη').2 u hu'
  exact ⟨u, ⟨huΘ, hu⟩, (smul_add_eq_add_iff huΘ η η').1 hu'⟩

end TauCeti.AssociatedBundle
