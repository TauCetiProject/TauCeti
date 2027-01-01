/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Distribution.Mass.Measurable
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Series
import TauCeti.Analysis.Distribution.Rectifiable.LipschitzPatch
import TauCeti.Analysis.Distribution.Rectifiable.OrientedPatch
import TauCeti.Analysis.Normed.Module.Alternating.SecondCountable
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Measurability of integrality in families of currents

Let `a ↦ T a` be a family of `k`-currents on an open subset `Ω` of a Euclidean space that is
weakly measurable, that is `a ↦ T a φ` is measurable for every test form `φ`. This file shows that
the parameters `a` for which `T a` is integer-rectifiable, locally integral, or an integral current
form a null-measurable set for every s-finite measure on the parameter space. This allows
Fubini's theorem to be applied to integrality, for instance when a current is sliced successively
by several functions.

An integer-rectifiable current is a limit, in mass on each relatively compact open set, of finite
sums of integer multiples of integrals over bi-Lipschitz images `f(K)` of compact sets
`K ⊆ ℝᵏ` (`Distribution.IsIntegerRectifiable.exists_localMass_sub_sum_lt`), and the
integer-rectifiable currents are closed under such limits. The pairs `(K, f)` range over a Polish
space, and the integral over `f(K)` depends measurably on `(K, f)`. So integer-rectifiability is
described by projections along Polish spaces of measurable sets, which are null-measurable by the
measurable projection theorem. No Borel measurability is claimed.

## Main declarations

* `Distribution.nullMeasurableSet_isIntegerRectifiable`,
  `Distribution.nullMeasurableSet_isLocallyIntegral`,
  `Distribution.nullMeasurableSet_isIntegralCurrent`: the parameters at which a weakly measurable
  family of currents is integer-rectifiable, locally integral, or an integral current, form a
  null-measurable set.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 (representation of rectifiable currents).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

/-! ### Compact bi-Lipschitz patches -/

/-- The pairs `(K, f)` of a compact set `K ⊆ ℝᵏ` and a Lipschitz map `f` that is bi-Lipschitz
on `K`. -/
private def bilipschitzPatches (V : Type*) [NormedAddCommGroup V] (k : ℕ) :
    Set (Compacts D × C(D, V)) :=
  {p | ∃ C L : ℕ, LipschitzWith C p.2 ∧ AntilipschitzWith L ((p.1 : Set D).domRestrict p.2)}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- For a fixed constant, the inverse Lipschitz bound of `f` on `K` is a closed condition on the
pair `(K, f)`. -/
private theorem isClosed_setOf_antilipschitzWith_domRestrict (L : ℝ≥0) :
    IsClosed {p : Compacts D × C(D, V) |
      AntilipschitzWith L ((p.1 : Set D).domRestrict p.2)} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp ↦ ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, antilipschitzWith_iff_le_mul_dist, not_forall,
    not_le] at hp
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hp
  -- The strict inequality persists for nearby points and maps.
  have hO : IsOpen {q : C(D, V) × D × D | L * dist (q.1 q.2.1) (q.1 q.2.2) < dist q.2.1 q.2.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨A, B, hA, hpA, hB, hxyB, hAB⟩ := mem_nhds_prod_iff'.1 (hO.mem_nhds
    (show (p.2, x, y) ∈ _ from hxy))
  obtain ⟨X, Y, hX, hxX, hY, hyY, hXY⟩ := mem_nhds_prod_iff'.1 (hB.mem_nhds hxyB)
  filter_upwards [(((Compacts.isOpen_inter_nonempty_of_isOpen hX).inter
    (Compacts.isOpen_inter_nonempty_of_isOpen hY)).prod hA).mem_nhds
      ⟨⟨⟨x, hx, hxX⟩, ⟨y, hy, hyY⟩⟩, hpA⟩] with q hq
  obtain ⟨⟨⟨x', hx', hxX'⟩, ⟨y', hy', hyY'⟩⟩, hqA⟩ := hq
  have hlt : L * dist (q.2 x') (q.2 y') < dist x' y' :=
    hAB (show (q.2, x', y') ∈ A ×ˢ B from ⟨hqA, hXY ⟨hxX', hyY'⟩⟩)
  exact fun h ↦ not_le.2 hlt (antilipschitzWith_iff_le_mul_dist.1 h ⟨x', hx'⟩ ⟨y', hy'⟩)

section Parameters

variable [MeasurableSpace (Compacts D)] [BorelSpace (Compacts D)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem measurableSet_bilipschitzPatches [SecondCountableTopology V] :
    MeasurableSet (bilipschitzPatches V k) := by
  have hC (C : ℝ≥0) : IsClosed {p : Compacts D × C(D, V) | LipschitzWith C p.2} := by
    simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le (by fun_prop) continuous_const
  simp only [bilipschitzPatches, ofPred_exists, ofPred_and]
  exact .iUnion fun C ↦ .iUnion fun L ↦
    ((hC C).inter (isClosed_setOf_antilipschitzWith_domRestrict L)).measurableSet

/-- The integral of a test form over the patch `f(K)` is measurable in `(K, f)`. -/
private theorem measurable_integral_patch (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    Measurable fun p : Compacts D × C(D, V) ↦
      ∫ u in (p.1 : Set D), φ (p.2 u) (fderiv ℝ p.2 u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  have hmem : MeasurableSet {q : (Compacts D × C(D, V)) × D | q.2 ∈ q.1.1} :=
    (Compacts.isClosed_setOfPred_mem.preimage
      (by fun_prop : Continuous fun q : (Compacts D × C(D, V)) × D ↦ (q.2, q.1.1))).measurableSet
  have hd : Measurable fun q : (Compacts D × C(D, V)) × D ↦ fderiv ℝ q.1.2 q.2 :=
    measurable_fderiv_with_param ℝ (f := fun p : Compacts D × C(D, V) ↦ p.2) (by fun_prop)
  have hv : Measurable fun q : (Compacts D × C(D, V)) × D ↦
      (fderiv ℝ q.1.2 q.2 ∘ EuclideanSpace.basisFun (Fin k) ℝ : Fin k → V) :=
    measurable_pi_lambda _ fun j ↦ (ContinuousLinearMap.measurable_apply _).comp hd
  have hφ : Continuous fun q : (Compacts D × C(D, V)) × D ↦ φ (q.1.2 q.2) :=
    φ.continuous.comp (by fun_prop)
  have hev : Continuous fun p : (V [⋀^Fin k]→L[ℝ] ℝ) × (Fin k → V) ↦ p.1 p.2 := by fun_prop
  have h := ((hev.comp_stronglyMeasurable
    (hφ.stronglyMeasurable.prodMk hv.stronglyMeasurable)).indicator hmem).integral_prod_right'
      (ν := (volume : Measure D))
  refine h.measurable.congr (funext fun p ↦ ?_)
  rw [← integral_indicator p.1.isCompact.measurableSet]
  rfl

end Parameters

/-- The current of integration over the patch `f(K)` with constant integer multiplicity, for the
parameters `(m, K, f)`. It is zero if `f` is not bi-Lipschitz on `K`. -/
private def patchCurrent (Ω : Opens V) (p : ℤ × Compacts D × C(D, V)) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  open scoped Classical in
  if h : p.2 ∈ bilipschitzPatches V k then
    p.1 • (exists_isIntegerRectifiable_of_bilipschitz (Ω := Ω) h.choose_spec.choose_spec.1
      p.2.1.isCompact.measurableSet h.choose_spec.choose_spec.2).choose
  else 0

private theorem isIntegerRectifiable_patchCurrent (p : ℤ × Compacts D × C(D, V)) :
    IsIntegerRectifiable (patchCurrent Ω p) := by
  rw [patchCurrent]
  split_ifs with h
  · exact (exists_isIntegerRectifiable_of_bilipschitz h.choose_spec.choose_spec.1
      p.2.1.isCompact.measurableSet h.choose_spec.choose_spec.2).choose_spec.1.zsmul _
  · exact isIntegerRectifiable_zero

private theorem patchCurrent_apply {p : ℤ × Compacts D × C(D, V)}
    (h : p.2 ∈ bilipschitzPatches V k) (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    patchCurrent Ω p φ = p.1 * ∫ u in (p.2.1 : Set D),
      φ (p.2.2 u) (fderiv ℝ p.2.2 u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  rw [patchCurrent, dif_pos h, ContinuousLinearMap.smul_apply, zsmul_eq_mul,
    (exists_isIntegerRectifiable_of_bilipschitz h.choose_spec.choose_spec.1
      p.2.1.isCompact.measurableSet h.choose_spec.choose_spec.2).choose_spec.2 φ]

private theorem measurable_patchCurrent_apply [MeasurableSpace (Compacts D)]
    [BorelSpace (Compacts D)] (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    Measurable fun p : ℤ × Compacts D × C(D, V) ↦ patchCurrent Ω p φ := by
  classical
  have h : (fun p : ℤ × Compacts D × C(D, V) ↦ patchCurrent Ω p φ) =
      (Prod.snd ⁻¹' bilipschitzPatches V k).indicator fun p ↦ (p.1 : ℝ) *
        ∫ u in (p.2.1 : Set D),
          φ (p.2.2 u) (fderiv ℝ p.2.2 u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
    ext p
    by_cases hp : p.2 ∈ bilipschitzPatches V k
    · rw [indicator_of_mem (mem_preimage.2 hp), patchCurrent_apply hp]
    · rw [indicator_of_notMem (by simpa using hp), patchCurrent, dif_neg hp,
        ContinuousLinearMap.zero_apply]
  rw [h]
  exact ((measurable_from_top.comp measurable_fst).mul
    ((measurable_integral_patch φ).comp measurable_snd)).indicator
      (measurableSet_bilipschitzPatches.preimage measurable_snd)

/-! ### Approximation of integer-rectifiable currents by patches -/

/-- **Restriction to a compact part of a patch.** If the signed multiplicity `m` of a frame current
on a bi-Lipschitz patch `f(B)` is constant on the part `E ⊆ B`, then the restriction of the current
to a compact subset `C` of `f(E)` is a patch current. -/
private theorem exists_patchCurrent_eq_massRestrict {θ : V → ℤ} {τ : V → Fin k → V}
    (hτ : Measurable τ) (hθi : LocallyIntegrableOn (fun y ↦ (θ y : ℝ)) Ω μHE[k])
    (hτo : ∀ y, θ y ≠ 0 → Orthonormal ℝ (τ y)) {B : Set D} {f : D → V} {m : D → ℤ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hi : AntilipschitzWith L (B.domRestrict f))
    (hmω : ∀ᵐ u ∂volume.restrict B, ∀ ω : V [⋀^Fin k]→L[ℝ] ℝ,
      (fderiv ℝ f u).normDet * ((θ (f u) : ℝ) * ω (τ (f u))) =
        (m u : ℝ) * ω (fderiv ℝ f u ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    (j : ℤ) {C : Set V} (hC : IsCompact C) (hCB : C ⊆ f '' (B ∩ m ⁻¹' {j})) :
    ∃ p : ℤ × Compacts D × C(D, V), patchCurrent Ω p =
      massRestrict (frameCurrent (fun y ↦ (θ y : ℝ)) τ)
        (hC.measurableSet.preimage measurable_subtypeVal) := by
  set E := B ∩ m ⁻¹' {j}
  have hiE : AntilipschitzWith L (E.domRestrict f) := hi.domRestrict_mono inter_subset_left
  -- The part of `E` over `C` is compact, since `f` is an embedding on `E`.
  have hKc : IsCompact (Subtype.val '' (E.domRestrict f ⁻¹' C)) :=
    (((hiE.isInducing hf.continuous.continuousOn.domRestrict).isCompact_preimage_iff
      (by rwa [range_domRestrict])).2 hC).image continuous_subtypeVal
  set K₀ : Compacts D := ⟨Subtype.val '' (E.domRestrict f ⁻¹' C), hKc⟩
  have hKE : (K₀ : Set D) ⊆ E := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hfK : f '' K₀ = C := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hx
    · obtain ⟨x, hx, rfl⟩ := hCB hy
      exact ⟨x, ⟨⟨x, hx⟩, hy, rfl⟩, rfl⟩
  have hiK : AntilipschitzWith L ((K₀ : Set D).domRestrict f) := hiE.domRestrict_mono hKE
  obtain ⟨M, hM⟩ := exists_nat_ge K
  obtain ⟨N, hN⟩ := exists_nat_ge L
  have hp : (K₀, (⟨f, hf.continuous⟩ : C(D, V))) ∈ bilipschitzPatches V k :=
    ⟨M, N, hf.weaken hM, fun x y ↦ (hiK x y).trans (by gcongr)⟩
  refine ⟨(j, K₀, ⟨f, hf.continuous⟩), ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hres := massRestrict_frameCurrent_image_apply (Ω := Ω) hτ hθi hτo
    K₀.isCompact.measurableSet hf (injOn_iff_injective.2 hiK.injective)
    (ae_restrict_of_ae_restrict_of_subset (hKE.trans inter_subset_left) hmω) φ
  rw [patchCurrent_apply hp, massRestrict_congr _
    ((hfK ▸ hC.measurableSet : MeasurableSet (f '' K₀)).preimage measurable_subtypeVal)
    (by rw [hfK]), hres, ← integral_const_mul]
  exact setIntegral_congr_fun K₀.isCompact.measurableSet fun u hu ↦ by
    simp [show m u = j from (hKE hu).2]

/-- The restrictions of a current of locally finite mass to finitely many disjoint sets `C i` sum to
its restriction to their union; the rest of its mass is that of the complement. -/
private theorem localMass_sub_sum_massRestrict_le {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : HasLocallyFiniteMass T) {C : ℕ → Set Ω} (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (W : Opens V) (N : ℕ) :
    localMass (T - ∑ i ∈ Finset.range N, massRestrict T (hC i)) W ≤
      (massMeasure T).restrict ((↑) ⁻¹' (W : Set V)) (⋃ i ∈ Finset.range N, C i)ᶜ := by
  have hU (N : ℕ) : MeasurableSet (⋃ i ∈ Finset.range N, C i) :=
    Finset.measurableSet_biUnion _ fun i _ ↦ hC i
  have hsum : ∑ i ∈ Finset.range N, massRestrict T (hC i) = massRestrict T (hU N) := by
    induction N with
    | zero => exact (massRestrict_eq_zero _ (by simp)).symm
    | succ N ih =>
      have hdis : Disjoint (⋃ i ∈ Finset.range N, C i) (C N) := by
        simp only [disjoint_iUnion_left, Finset.mem_range]
        exact fun i hi ↦ hd hi.ne
      rw [Finset.sum_range_succ, ih, ← massRestrict_union (hU N) (hC N) hdis]
      exact massRestrict_congr _ _ (by
        rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm])
  have hsub : T - ∑ i ∈ Finset.range N, massRestrict T (hC i) = massRestrict T (hU N).compl := by
    ext φ
    rw [hsum, _root_.sub_apply, ← massRestrict_add_massRestrict_compl_apply hT (hU N) φ,
      add_sub_cancel_left]
  rw [hsub, ← massMeasure_preimage_coe (hasLocallyFiniteMass_massRestrict _) W.isOpen,
    massMeasure_massRestrict hT, Measure.restrict_apply (W.isOpen.measurableSet.preimage
      measurable_subtypeVal), Measure.restrict_apply (hU N).compl, inter_comm]

/-- **Integer-rectifiable currents are limits in mass of sums of patches.** On a relatively compact
open subset `W` of `Ω`, an integer-rectifiable current is approximated in mass by finite sums of
integer multiples of integrals over bi-Lipschitz images of compact sets. -/
private theorem IsIntegerRectifiable.exists_localMass_sub_sum_lt
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiable T) {W : Opens V}
    (hWc : IsCompact (closure (W : Set V))) (hWΩ : closure (W : Set V) ⊆ Ω) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ (N : ℕ) (p : Fin N → ℤ × Compacts D × C(D, V)),
      localMass (T - ∑ i, patchCurrent Ω (p i)) W < ε := by
  have hTm := hT.hasLocallyFiniteMass
  obtain ⟨θ, τ, hθ, hτ, hS, hθi, hτo, ht, hTeq⟩ := isIntegerRectifiable_iff.1 hT
  have ho : ∀ y, (θ y : ℝ) ≠ 0 → Orthonormal ℝ (τ y) := fun y hy ↦ hτo y (by exact_mod_cast hy)
  -- Cover the carrier by disjoint patches, on which the signed multiplicity is constant.
  obtain ⟨B, f, K, L, hB, -, hf, hdis, hsub, hcov⟩ :=
    (hS.mono inter_subset_left).exists_disjoint_measurable_bilipschitz_cover
      (((hθ (measurableSet_singleton 0).compl).inter
        Ω.isOpen.measurableSet).nullMeasurableSet (μ := μHE[k]))
  have hinj (i : ℕ) : InjOn (f i) (B i) := injOn_iff_injective.2 (hf i).2.injective
  choose m hm - hmω using fun i ↦ exists_integer_multiplicity_pullback_of_tangent_frame
    (hθ.comp (hf i).1.continuous.measurable) (hτ.comp (hf i).1.continuous.measurable)
    (hB i) (.of_forall fun u ↦ hτo (f i u)) (ht.mono fun y hy hyA hyθ ↦
      (hy (hsub i hyA).2 hyθ).mono ((hsub i).trans inter_subset_left))
  let e : ℕ ≃ ℕ × ℤ := (Denumerable.eqv (ℕ × ℤ)).symm
  let A (q : ℕ) : Set V := f (e q).1 '' (B (e q).1 ∩ m (e q).1 ⁻¹' {(e q).2})
  have hA (q : ℕ) : MeasurableSet (A q) :=
    ((hB _).inter (hm _ (measurableSet_singleton _))).image_of_continuousOn_injOn
      (hf _).1.continuous.continuousOn ((hinj _).mono inter_subset_left)
  have hAd : Pairwise (Disjoint on A) := by
    intro q q' hq
    by_cases h1 : (e q).1 = (e q').1
    · have h2 : (e q).2 ≠ (e q').2 := fun h2 ↦ hq (e.injective (Prod.ext h1 h2))
      simp only [onFun, A, ← h1]
      exact (((disjoint_singleton.2 h2).preimage (m _)).mono inter_subset_right
        inter_subset_right).image (hinj _) inter_subset_left inter_subset_left
    · exact (hdis h1).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  have hAU : ⋃ q, A q = ⋃ i, f i '' B i := by
    refine Subset.antisymm (iUnion_subset fun q ↦ (image_mono inter_subset_left).trans
      (subset_iUnion (fun i ↦ f i '' B i) (e q).1)) (iUnion_subset fun i ↦ ?_)
    rintro _ ⟨u, hu, rfl⟩
    refine mem_iUnion.2 ⟨e.symm (i, m i u), ?_⟩
    simp only [A, Equiv.apply_symm_apply]
    exact ⟨u, ⟨hu, rfl⟩, rfl⟩
  -- Replace the patches by compact subsets, losing little mass in `W`.
  let ν : Measure V := ((massMeasure T).restrict ((↑) ⁻¹' (W : Set V))).map (↑)
  have hνW : massMeasure T ((↑) ⁻¹' (W : Set V)) ≠ ∞ := by
    rw [massMeasure_preimage_coe hTm W.isOpen]
    exact ne_top_of_le_ne_top ((hasLocallyFiniteMass_iff_localMass_ne_top _).1 hTm _ hWc hWΩ)
      (localMass_mono subset_closure)
  have : IsFiniteMeasure ((massMeasure T).restrict ((↑) ⁻¹' (W : Set V))) :=
    isFiniteMeasure_restrict.2 hνW
  have hνA : ν (⋃ q, A q)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtypeVal (MeasurableSet.iUnion hA).compl]
    refine Measure.absolutelyContinuous_restrict (ae_iff.1 (p := fun x : Ω ↦ (x : V) ∈ ⋃ q, A q) ?_)
    have h1 := ae_ne_zero_massMeasure_frameCurrent_intCast (n := ⊤) (Ω := Ω) hθ hθi hτ hτo
    have h2 := (quasiMeasurePreserving_massMeasure_frameCurrent (n := ⊤) hθi hτ ho).ae
      (eventuallyEqSet_iff.1 hcov)
    rw [← hTeq] at h1 h2
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hAU]
    exact hx2.2 ⟨hx1, x.2⟩
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose C hCA hCc hCδ using fun q ↦
    (hA q).exists_isCompact_sdiff_lt (measure_ne_top ν _) (hδ q).ne'
  have hCν : ν (⋃ q, C q)ᶜ < ε := by
    have hle : (⋃ q, C q)ᶜ ⊆ (⋃ q, A q)ᶜ ∪ ⋃ q, A q \ C q := by
      intro x hx
      by_cases hxA : x ∈ ⋃ q, A q
      · obtain ⟨q, hq⟩ := mem_iUnion.1 hxA
        exact Or.inr (mem_iUnion.2 ⟨q, hq, fun h ↦ hx (mem_iUnion.2 ⟨q, h⟩)⟩)
      · exact Or.inl hxA
    calc ν (⋃ q, C q)ᶜ ≤ ν (⋃ q, A q)ᶜ + ν (⋃ q, A q \ C q) :=
          (measure_mono hle).trans (measure_union_le _ _)
      _ ≤ 0 + ∑' q, δ q := add_le_add hνA.le
          ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun q ↦ (hCδ q).le))
      _ < ε := by rwa [zero_add]
  have hUm (N : ℕ) : MeasurableSet (⋃ q ∈ Finset.range N, C q) :=
    Finset.measurableSet_biUnion _ fun q _ ↦ (hCc q).measurableSet
  -- Finitely many of the compact pieces already suffice.
  obtain ⟨N, hN⟩ : ∃ N, ν (⋃ q ∈ Finset.range N, C q)ᶜ < ε := by
    have hlim := tendsto_measure_iInter_atTop (μ := ν)
      (s := fun N : ℕ ↦ (⋃ q ∈ Finset.range N, C q)ᶜ)
      (fun N ↦ (hUm N).compl.nullMeasurableSet)
      (fun M N h ↦ compl_subset_compl.2 (biUnion_subset_biUnion_left
        (Finset.range_subset_range.2 h))) ⟨0, measure_ne_top _ _⟩
    have hInter : ⋂ N : ℕ, (⋃ q ∈ Finset.range N, C q)ᶜ = (⋃ q, C q)ᶜ := by
      rw [← compl_iUnion]
      congr 1
      ext x
      simp only [mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨_, q, _, h⟩ ↦ ⟨q, h⟩, fun ⟨q, h⟩ ↦ ⟨q + 1, q, q.lt_succ_self, h⟩⟩
    rw [hInter] at hlim
    exact (hlim.eventually_lt_const hCν).exists
  choose p hp using fun q : ℕ ↦ exists_patchCurrent_eq_massRestrict (Ω := Ω) hτ hθi hτo
    (hf (e q).1).1 (hf (e q).1).2 (hmω (e q).1) (e q).2 (hCc q) (hCA q)
  refine ⟨N, fun i ↦ p i, lt_of_le_of_lt ?_ hN⟩
  have hsum : ∑ i : Fin N, patchCurrent Ω (p i) = ∑ i ∈ Finset.range N, massRestrict T
      ((hCc i).measurableSet.preimage measurable_subtypeVal) := by
    rw [Fin.sum_univ_eq_sum_range fun i ↦ patchCurrent Ω (p i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i, hTeq]
  rw [hsum, Measure.map_apply measurable_subtypeVal (hUm N).compl, preimage_compl,
    preimage_iUnion₂]
  exact localMass_sub_sum_massRestrict_le hTm
    (fun q ↦ (hCc q).measurableSet.preimage measurable_subtypeVal)
    (fun q q' h ↦ ((hAd h).mono (hCA q) (hCA q')).preimage _) W N

/-! ### Null-measurability of integrality -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  {T : α → 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}

/-- **Integer-rectifiability is null-measurable in families.** The parameters at which a weakly
measurable family of currents is integer-rectifiable form a null-measurable set. -/
theorem nullMeasurableSet_isIntegerRectifiable (hT : ∀ φ, Measurable fun a ↦ T a φ) :
    NullMeasurableSet {a | IsIntegerRectifiable (T a)} μ := by
  borelize (Compacts D)
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨W, hWc, hWΩ, hWmono, hWU, -⟩ := Ω.exists_monotone_isCompact_closure_iUnion_eq
  let A (j i N : ℕ) : Set ((Fin N → ℤ × Compacts D × C(D, V)) × α) :=
    {q | localMass (T q.2 - ∑ l, patchCurrent Ω (q.1 l)) (W j) < (i : ℝ≥0∞)⁻¹}
  have hA (j i N : ℕ) : MeasurableSet (A j i N) := by
    refine measurable_localMass (T := fun q : (Fin N → ℤ × Compacts D × C(D, V)) × α ↦
      T q.2 - ∑ l, patchCurrent Ω (q.1 l)) (fun φ ↦ ?_) (W j) measurableSet_Iio
    simp only [_root_.sub_apply, _root_.sum_apply]
    exact ((hT φ).comp measurable_snd).sub (Finset.measurable_sum _ fun l _ ↦
      (measurable_patchCurrent_apply φ).comp ((measurable_pi_apply l).comp measurable_fst))
  have heq : {a | IsIntegerRectifiable (T a)} = ⋂ (j : ℕ) (i : ℕ), ⋃ N, Prod.snd '' A j i N := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_image, Prod.exists, exists_eq_right, A]
    refine ⟨fun h j i ↦ h.exists_localMass_sub_sum_lt (hWc j) (hWΩ j) (by simp),
      fun h ↦ .of_forall_exists_localMass_sub_lt fun U hUc hUΩ ε hε ↦ ?_⟩
    obtain ⟨j, hj⟩ := hUc.elim_directed_cover (fun j ↦ (W j : Set V)) (fun j ↦ (W j).isOpen)
      (hUΩ.trans hWU.symm.subset)
      (Monotone.directed_le fun _ _ h ↦ SetLike.coe_subset_coe.2 (hWmono h))
    obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hε
    obtain ⟨N, p, hp⟩ := h j i
    exact ⟨_, sum_mem (S := integerRectifiableCurrents Ω ⊤ k)
      fun l _ ↦ isIntegerRectifiable_patchCurrent (p l),
      ((localMass_mono (subset_closure.trans hj)).trans_lt hp).trans hi⟩
  rw [heq]
  exact .iInter fun j ↦ .iInter fun i ↦ .iUnion fun N ↦ (hA j i N).nullMeasurableSet_image_snd

/-- **Local integrality is null-measurable in families.** The parameters at which a weakly
measurable family of currents is locally integral form a null-measurable set. -/
theorem nullMeasurableSet_isLocallyIntegral (hT : ∀ φ, Measurable fun a ↦ T a φ) :
    NullMeasurableSet {a | IsLocallyIntegral (T a)} μ := by
  cases k with
  | zero => simpa only [isLocallyIntegral_finZero_iff] using
      nullMeasurableSet_isIntegerRectifiable hT
  | succ k =>
    simp only [isLocallyIntegral_succ_iff, ofPred_and]
    exact (nullMeasurableSet_isIntegerRectifiable hT).inter
      (nullMeasurableSet_isIntegerRectifiable fun φ ↦ hT (extDerivCLM φ))

/-- **Integrality is null-measurable in families.** The parameters at which a weakly measurable
family of currents is an integral current form a null-measurable set. -/
theorem nullMeasurableSet_isIntegralCurrent (hT : ∀ φ, Measurable fun a ↦ T a φ) :
    NullMeasurableSet {a | IsIntegralCurrent (T a)} μ := by
  simp only [isIntegralCurrent_iff, ofPred_and]
  exact (nullMeasurableSet_isLocallyIntegral hT).inter (measurableSet_isNormal hT).nullMeasurableSet

end Distribution
