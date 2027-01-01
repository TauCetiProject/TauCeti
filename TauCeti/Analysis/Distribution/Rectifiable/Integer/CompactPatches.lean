/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
import TauCeti.Analysis.Distribution.Mass.Extension
import TauCeti.Analysis.Distribution.Rectifiable.LipschitzPatch
import TauCeti.Analysis.Distribution.Rectifiable.OrientedPatch
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.Measure.Regular.CompactPieces
import TauCeti.Topology.MetricSpace.Antilipschitz.Basic

/-!
# Approximation of integer-rectifiable currents by compact patches

Let `T` be an integer-rectifiable `k`-current on an open subset `Ω` of a Euclidean space `V`. This
file shows that, on every relatively compact open subset of `Ω`, the current `T` is approximated in
mass by finite sums of integer multiples of integrals over bi-Lipschitz images `f(K)` of compact
sets `K ⊆ ℝᵏ`. Here `f : ℝᵏ → V` is Lipschitz on `ℝᵏ` and antilipschitz on `K`, and the integral of
a test form `φ` over `f(K)` is `∫ u in K, φ (f u) (Df(u) e₁, …, Df(u) eₖ)`.

The carrier of `T` is covered, up to a null set, by countably many disjoint bi-Lipschitz patches on
which the signed multiplicity of `T` is constant. The restriction of `T` to a compact subset of one
of them is an integer multiple of the integral over a compact patch, and finitely many such compact
subsets carry all but a small part of the mass.

## Main results

* `Distribution.IsIntegerRectifiable.exists_compact_patches_localMass_sub_lt`: the approximation of
  an integer-rectifiable current by finite sums of integrals over compact patches.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 (representation of rectifiable currents).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

/-- **Restriction to a compact part of a patch.** If the signed multiplicity `m` of a frame current
on a bi-Lipschitz patch `f(B)` has the constant value `j` on the part `E ⊆ B`, then the restriction
of the current to a compact subset `C` of `f(E)` is `j` times the integral over `f(K₀)`, for a
compact set `K₀` on which `f` is antilipschitz. -/
private theorem exists_compacts_massRestrict_frameCurrent_apply {θ : V → ℤ} {τ : V → Fin k → V}
    (hτ : Measurable τ) (hθi : LocallyIntegrableOn (fun y ↦ (θ y : ℝ)) Ω μHE[k])
    (hτo : ∀ y, θ y ≠ 0 → Orthonormal ℝ (τ y)) {B : Set D} {f : D → V} {m : D → ℤ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hi : AntilipschitzWith L (B.domRestrict f))
    (hmω : ∀ᵐ u ∂volume.restrict B, ∀ ω : V [⋀^Fin k]→L[ℝ] ℝ,
      (fderiv ℝ f u).normDet * ((θ (f u) : ℝ) * ω (τ (f u))) =
        (m u : ℝ) * ω (fderiv ℝ f u ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    (j : ℤ) {C : Set V} (hC : IsCompact C) (hCB : C ⊆ f '' (B ∩ m ⁻¹' {j})) :
    ∃ K₀ : Compacts D, AntilipschitzWith L ((K₀ : Set D).domRestrict f) ∧
      ∀ φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ), massRestrict (frameCurrent (fun y ↦ (θ y : ℝ)) τ)
          (hC.measurableSet.preimage measurable_subtypeVal) φ =
        j * ∫ u in (K₀ : Set D), φ (f u) (fderiv ℝ f u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  set E := B ∩ m ⁻¹' {j}
  have hiE : AntilipschitzWith L (E.domRestrict f) := hi.domRestrict_mono inter_subset_left
  -- The part of `E` over `C` is compact, since `f` is an embedding on `E`.
  have hKc : IsCompact (Subtype.val '' (E.domRestrict f ⁻¹' C)) :=
    (((hiE.isInducing hf.continuous.continuousOn.domRestrict).isCompact_preimage_iff
      (by rwa [range_domRestrict])).2 hC).image continuous_subtypeVal
  set K₀ : Compacts D := ⟨Subtype.val '' (E.domRestrict f ⁻¹' C), hKc⟩
  have hKE : (K₀ : Set D) ⊆ E := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have hfK : f '' K₀ = C := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa only [mem_preimage, domRestrict_apply] using hx
    · obtain ⟨x, hx, rfl⟩ := hCB hy
      refine mem_image_of_mem f (mem_image_of_mem Subtype.val (x := (⟨x, hx⟩ : E)) ?_)
      simpa only [mem_preimage, domRestrict_apply] using hy
  have hiK : AntilipschitzWith L ((K₀ : Set D).domRestrict f) := hiE.domRestrict_mono hKE
  refine ⟨K₀, hiK, fun φ ↦ ?_⟩
  have hres := massRestrict_frameCurrent_image_apply (Ω := Ω) hτ hθi hτo
    K₀.isCompact.measurableSet hf (injOn_iff_injective.2 hiK.injective)
    (ae_restrict_of_ae_restrict_of_subset (hKE.trans inter_subset_left) hmω) φ
  rw [massRestrict_congr _
    ((hfK ▸ hC.measurableSet : MeasurableSet (f '' K₀)).preimage measurable_subtypeVal)
    (by rw [hfK]), hres, ← integral_const_mul]
  refine setIntegral_congr_fun K₀.isCompact.measurableSet fun u hu ↦ ?_
  have hmu : m u = j := mem_singleton_iff.1 (mem_preimage.1 (hKE hu).2)
  simp only [hmu]

/-- **Decomposition into patches.** An integer-rectifiable current is carried by countably many
disjoint measurable sets `A q`, such that its restriction to a compact subset of one of them is an
integer multiple of the integral over a compact patch. -/
private theorem IsIntegerRectifiable.exists_disjoint_patches
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiable T) :
    ∃ A : ℕ × ℤ → Set V, (∀ q, MeasurableSet (A q)) ∧ Pairwise (Disjoint on A) ∧
      (∀ᵐ x : Ω ∂massMeasure T, (x : V) ∈ ⋃ q, A q) ∧
      ∀ q C, (hC : IsCompact C) → C ⊆ A q → ∃ (j : ℤ) (K : Compacts D) (f : C(D, V)),
        (∃ C : ℝ≥0, LipschitzWith C f) ∧
        (∃ L : ℝ≥0, AntilipschitzWith L ((K : Set D).domRestrict f)) ∧
        ∀ φ, Distribution.massRestrict T (hC.measurableSet.preimage measurable_subtypeVal) φ =
          j * ∫ u in (K : Set D), φ (f u) (fderiv ℝ f u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  obtain ⟨θ, τ, hθ, hτ, hS, hθi, hτo, ht, rfl⟩ := isIntegerRectifiable_iff.1 hT
  have ho : ∀ y, (θ y : ℝ) ≠ 0 → Orthonormal ℝ (τ y) := fun y hy ↦ hτo y (by exact_mod_cast hy)
  obtain ⟨B, f, K, L, hB, -, hf, hdis, hsub, hcov⟩ :=
    (hS.mono inter_subset_left).exists_disjoint_measurable_bilipschitz_cover
      (((hθ (measurableSet_singleton 0).compl).inter
        Ω.isOpen.measurableSet).nullMeasurableSet (μ := μHE[k]))
  have hinj (i : ℕ) : InjOn (f i) (B i) := injOn_iff_injective.2 (hf i).2.injective
  choose m hm _habs hmω using fun i ↦ exists_integer_multiplicity_pullback_of_tangent_frame
    (hθ.comp (hf i).1.continuous.measurable) (hτ.comp (hf i).1.continuous.measurable)
    (hB i) (.of_forall fun u ↦ hτo (f i u)) (ht.mono fun y hy hyA hyθ ↦
      (hy (hsub i hyA).2 hyθ).mono ((hsub i).trans inter_subset_left))
  -- Divide each patch by the value of its signed multiplicity.
  refine ⟨fun q ↦ f q.1 '' (B q.1 ∩ m q.1 ⁻¹' {q.2}), fun q ↦ ?_, ?_, ?_, fun q C hC hCA ↦ ?_⟩
  · exact ((hB _).inter (hm _ (measurableSet_singleton _))).image_of_continuousOn_injOn
      (hf _).1.continuous.continuousOn ((hinj _).mono inter_subset_left)
  · rintro ⟨i, a⟩ ⟨j, b⟩ hq
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun h ↦ hq (by rw [h])
      exact (((disjoint_singleton.2 hab).preimage (m i)).mono inter_subset_right
        inter_subset_right).image (hinj i) inter_subset_left inter_subset_left
    · exact (hdis hij).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  · filter_upwards [ae_ne_zero_massMeasure_frameCurrent_intCast hθ hθi hτ hτo,
      (quasiMeasurePreserving_massMeasure_frameCurrent hθi hτ ho).ae
        (eventuallyEqSet_iff.1 hcov)] with x hx hxS
    obtain ⟨i, u, hu, hux⟩ := mem_iUnion.1 (hxS.2 ⟨hx, x.property⟩)
    exact mem_iUnion.2 ⟨(i, m i u), u, ⟨hu, mem_preimage.2 (mem_singleton _)⟩, hux⟩
  · obtain ⟨K₀, hK₀, h⟩ := exists_compacts_massRestrict_frameCurrent_apply hτ hθi hτo (hf q.1).1
      (hf q.1).2 (hmω q.1) q.2 hC hCA
    exact ⟨q.2, K₀, ⟨f q.1, (hf q.1).1.continuous⟩, ⟨_, (hf q.1).1⟩, ⟨_, hK₀⟩, h⟩

/-- **Integer-rectifiable currents are limits in mass of sums of compact patches.** On a relatively
compact open subset `W` of `Ω`, an integer-rectifiable current is approximated in mass by currents
`S` that are finite sums of integer multiples of integrals over bi-Lipschitz images `f(K)` of
compact sets `K ⊆ ℝᵏ`. -/
theorem IsIntegerRectifiable.exists_compact_patches_localMass_sub_lt
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiable T) {W : Opens V}
    (hWc : IsCompact (closure (W : Set V))) (hWΩ : closure (W : Set V) ⊆ Ω) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ (N : ℕ) (m : Fin N → ℤ) (K : Fin N → Compacts D) (f : Fin N → C(D, V))
      (S : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ),
      (∀ i, ∃ C : ℝ≥0, LipschitzWith C (f i)) ∧
      (∀ i, ∃ L : ℝ≥0, AntilipschitzWith L ((K i : Set D).domRestrict (f i))) ∧
      (∀ φ, S φ = ∑ i, m i * ∫ u in (K i : Set D),
        φ (f i u) (fderiv ℝ (f i) u ∘ EuclideanSpace.basisFun (Fin k) ℝ)) ∧
      localMass (T - S) W < ε := by
  have hTm := hT.hasLocallyFiniteMass
  obtain ⟨A, hA, hAd, hTA, hp⟩ := hT.exists_disjoint_patches
  -- The image in `V` of the mass measure of `T` in `W` is a finite measure carried by the `A q`.
  have : IsFiniteMeasure ((massMeasure T).restrict ((↑) ⁻¹' (W : Set V))) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [massMeasure_preimage_coe hTm W.isOpen]
    exact ne_top_of_le_ne_top ((hasLocallyFiniteMass_iff_localMass_ne_top _).1 hTm _ hWc hWΩ)
      (localMass_mono subset_closure)
  let ν : Measure V := ((massMeasure T).restrict ((↑) ⁻¹' (W : Set V))).map (↑)
  have hνA : ν (⋃ q, A q)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtypeVal (MeasurableSet.iUnion hA).compl]
    exact Measure.absolutelyContinuous_restrict (measure_eq_zero_iff_ae_notMem.2
      (hTA.mono fun x hx ↦ by rwa [mem_preimage, notMem_compl_iff]))
  obtain ⟨C, s, hC, hCA, hs⟩ :=
    exists_finset_isCompact_measure_iUnion_sdiff_lt hA (measure_ne_top ν _) hε
  have hCm (q : ℕ × ℤ) : MeasurableSet ((↑) ⁻¹' C q : Set Ω) :=
    (hC q).measurableSet.preimage measurable_subtypeVal
  choose m K f hf hi hφ using fun q ↦ hp q (C q) (hC q) (hCA q)
  refine ⟨s.card, fun i ↦ m (s.equivFin.symm i), fun i ↦ K (s.equivFin.symm i),
    fun i ↦ f (s.equivFin.symm i), ∑ q ∈ s, Distribution.massRestrict T (hCm q), fun i ↦ hf _,
    fun i ↦ hi _, fun φ ↦ ?_, ?_⟩
  · rw [_root_.sum_apply, ← Finset.sum_coe_sort s, ← Equiv.sum_comp s.equivFin.symm]
    exact Finset.sum_congr rfl fun i _ ↦ hφ _ φ
  calc localMass (T - ∑ q ∈ s, Distribution.massRestrict T (hCm q)) W
      = ν (⋃ q ∈ s, C q)ᶜ := by
        rw [localMass_sub_sum_massRestrict hTm s hCm
          (fun q _ q' _ h ↦ ((hAd h).mono (hCA q) (hCA q')).preimage _) W.isOpen,
          Measure.map_apply measurable_subtypeVal
            (s.measurableSet_biUnion fun q _ ↦ (hC q).measurableSet).compl, preimage_compl,
          preimage_iUnion₂, Measure.restrict_apply
            (s.measurableSet_biUnion fun q _ ↦ hCm q).compl, Set.sdiff_eq, inter_comm]
    _ ≤ ν ((⋃ q, A q) \ ⋃ q ∈ s, C q) + ν (⋃ q, A q)ᶜ := by
        refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
        exact (em (x ∈ ⋃ q, A q)).imp (fun h ↦ ⟨h, hx⟩) id
    _ < ε := by rwa [hνA, add_zero]

end Distribution
