/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.Slice.Injectivity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding

/-!
# The Coulomb slice modulo the stabilizer and the local gauge quotient

Let `P → M` be a principal bundle with compact structure group over a compact Riemannian manifold,
with an `Ad`-invariant inner product on the Lie algebra, and let `Θ` be a connection form on `P`.
On the smooth one-forms `η` with `d_Θ^* η = 0` which are small in the Sobolev space `H^s`,
`dim M < 2 s`, this file compares the action of the stabilizer `Z_Θ` of `Θ` with the action of the
gauge group on the connections `Θ + η`: the stabilizer of `Θ + η` is the stabilizer of `η` in `Z_Θ`,
and two such connections are gauge equivalent if and only if the one-forms are in the same orbit of
`Z_Θ`. So `η ↦ Θ + η` induces an injective map from the quotient of the small slice by `Z_Θ` to the
set of gauge equivalence classes, which preserves stabilizers.

The smallness in `H^s` enters only through the Sobolev embedding of `H^s` into the continuous
sections.

## Main results

* `TauCeti.AssociatedBundle.eventually_forall_norm_adTensorialOneFormsEquivSection_apply_le`:
  one-forms small in `H^s` are uniformly small.
* `TauCeti.AssociatedBundle.exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff`: the
  comparison of stabilizers and of orbits.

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

omit [IG.Boundaryless] in
/-- **One-forms small in `H^s` are uniformly small**, `dim M < 2 s`: for every `δ > 0`, the smooth
one-forms `η` with values in the adjoint bundle which are close enough to zero in `H^s` satisfy
`|η| ≤ δ` everywhere. -/
theorem eventually_forall_norm_adTensorialOneFormsEquivSection_apply_le
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ η : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a →
      ∀ x w, ‖adTensorialOneFormsEquivSection η x w‖ ≤ δ * ‖w‖ := by
  have hK : IsCompact {v : TangentBundle I₀ M | v.proj ∈ Set.univ ∧ ‖v.snd‖ ≤ 1} :=
    isCompact_univ.norm_le_bundle 1
  -- The continuous representative of `a ∈ H^s` is jointly continuous in `a` and the vector.
  have hc : Continuous fun p : B.sobolevSpace s × TangentBundle I₀ M ↦
      ‖B.continuousSection hs p.1 p.2.proj p.2.snd‖ :=
    (ContinuousFiberNorm.continuous_norm (F := AdjointModule IG G)
      (E := fun x ↦ AdjointBundle IG G P x)).comp (Continuous.clm_bundle_apply (𝕜 := ℝ)
        ((B.continuous_totalSpace_continuousSection hs).comp (continuous_fst.prodMk
          ((FiberBundle.continuous_proj _ _).comp continuous_snd))) continuous_snd)
  have h0 (v : TangentBundle I₀ M) : ‖B.continuousSection hs 0 v.proj v.snd‖ = 0 := by
    have h := congrFun (B.continuousSection_ofContMDiffSection hs 0) v.proj
    rw [map_zero] at h
    rw [h]
    exact norm_zero (E := AdjointBundle IG G P v.proj)
  have hev := hK.eventually_forall_of_forall_eventually
    (P := fun (a : B.sobolevSpace s) v ↦ ‖B.continuousSection hs a v.proj v.snd‖ < δ)
    fun v _ ↦ hc.continuousAt.eventually_lt_const ((h0 v).trans_lt hδ)
  filter_upwards [hev] with a ha η hη x w
  subst hη
  simp only [B.continuousSection_ofContMDiffSection] at ha
  rcases eq_or_ne w 0 with rfl | hw
  · rw [map_zero, norm_zero, mul_zero]
    exact (norm_zero (E := AdjointBundle IG G P x)).le
  · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h := (ha ⟨x, ‖w‖⁻¹ • w⟩ ⟨Set.mem_univ _, by simp [norm_smul, hw'.ne']⟩).le
    rwa [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hw', mul_comm] at h

/-- **The slice modulo the stabilizer.** Let `Θ` be a connection form on a principal bundle with
compact structure group over a compact Riemannian manifold `M`, with an `Ad`-invariant inner product
on the Lie algebra, and let `dim M < 2 s`. For smooth one-forms `η` and `η'` which are small in
`H^s` and in Coulomb gauge relative to `Θ`:

* the stabilizer of `Θ + η` in the gauge group consists of the elements of the stabilizer of `Θ`
  which fix `η`;
* `Θ + η` and `Θ + η'` are gauge equivalent if and only if `η` and `η'` are in the same orbit of the
  stabilizer of `Θ`. -/
theorem exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff [CompactSpace G]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), ∀ η : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ U →
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 →
      gaugeStabilizer (Θ + η.val) = gaugeStabilizer Θ ⊓ gaugeStabilizer η.val ∧
      ∀ η' : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈ U →
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η') = 0 →
        (Θ + η'.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + η.val) ↔
          η'.val ∈ MulAction.orbit (gaugeStabilizer Θ) η.val) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨δ, hδ, h⟩ := exists_forall_mem_gaugeStabilizer_of_smul_add_eq (P := P) hΘ
  -- An element of the stabilizer of `Θ` acts on `Θ + η` through `η`.
  have hfix {u : gaugeGroup G P I₀ IG} (hu : u ∈ gaugeStabilizer Θ)
      (η η' : adTensorialForms G P I₀ IG 1) :
      u • (Θ + η.val) = Θ + η'.val ↔ u • η.val = η'.val := by
    rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff] at hu
    rw [smul_add, hu, add_right_inj]
  refine ⟨_, eventually_forall_norm_adTensorialOneFormsEquivSection_apply_le B hs hδ,
    fun η hη hcη ↦ ⟨?_, fun η' hη' hcη' ↦ ⟨?_, ?_⟩⟩⟩
  · ext u
    simp only [← stabilizer_eq_gaugeStabilizer, Subgroup.mem_inf]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · have huΘ := h η η (hη η rfl) (hη η rfl) hcη hcη u hu
      exact ⟨(stabilizer_eq_gaugeStabilizer Θ).ge huΘ, (hfix huΘ η η).1 hu⟩
    · exact (hfix ((stabilizer_eq_gaugeStabilizer Θ).le hu.1) η η).2 hu.2
  · rintro ⟨u, hu⟩
    have huΘ := h η η' (hη η rfl) (hη' η' rfl) hcη hcη' u hu
    exact ⟨⟨u, huΘ⟩, (hfix huΘ η η').1 hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, (hfix u.property η η').2 hu⟩

end TauCeti.AssociatedBundle
