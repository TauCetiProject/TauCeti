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
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Sets.VietorisTopology
import TauCeti.Analysis.Distribution.Mass.Measurable
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Series
import TauCeti.Analysis.Distribution.Rectifiable.LipschitzPatch
import TauCeti.Analysis.Distribution.Rectifiable.OrientedPatch
import TauCeti.Analysis.Normed.Module.Alternating.SecondCountable
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.MeasureTheory.Measure.Regular.CompactPieces
import TauCeti.Topology.Compactness.SigmaCompact
import TauCeti.Topology.MetricSpace.Antilipschitz.Basic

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
`K ⊆ ℝᵏ`, and the integer-rectifiable currents are closed under such limits
(`Distribution.IsIntegerRectifiable.of_forall_exists_localMass_sub_lt`). The pairs `(K, f)` range
over a Polish space, and the integral over `f(K)` depends measurably on `(K, f)`. So
integer-rectifiability is described by projections along Polish spaces of measurable sets, which are
null-measurable by the measurable projection theorem. No Borel measurability is claimed.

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
    Set (Compacts (EuclideanSpace ℝ (Fin k)) × C(EuclideanSpace ℝ (Fin k), V)) :=
  {p | ∃ C L : ℕ, LipschitzWith C p.2 ∧
    AntilipschitzWith L ((p.1 : Set (EuclideanSpace ℝ (Fin k))).domRestrict p.2)}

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

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem measurableSet_bilipschitzPatches [SecondCountableTopology V]
    [MeasurableSpace (Compacts D)] [BorelSpace (Compacts D)] :
    MeasurableSet (bilipschitzPatches V k) := by
  have hC (C : ℝ≥0) : IsClosed {p : Compacts D × C(D, V) | LipschitzWith C p.2} := by
    simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le (by fun_prop) continuous_const
  simp only [bilipschitzPatches, ofPred_exists, ofPred_and]
  exact .iUnion fun C ↦ .iUnion fun L ↦
    ((hC C).inter (isClosed_setOf_antilipschitzWith_domRestrict L)).measurableSet

/-- The integral of a test form over the patch `f(K)` is measurable in `(K, f)`. -/
private theorem measurable_integral_patch [MeasurableSpace (Compacts D)] [BorelSpace (Compacts D)]
    (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    Measurable fun p : Compacts D × C(D, V) ↦
      ∫ u in (p.1 : Set D), φ (p.2 u) (fderiv ℝ p.2 u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  have hmem : MeasurableSet {q : (Compacts D × C(D, V)) × D | q.2 ∈ q.1.1} :=
    (Compacts.isClosed_setOfPred_mem.preimage
      (by fun_prop : Continuous fun q : (Compacts D × C(D, V)) × D ↦ (q.2, q.1.1))).measurableSet
  have hd : Measurable fun q : (Compacts D × C(D, V)) × D ↦ fderiv ℝ q.1.2 q.2 :=
    measurable_fderiv_with_param ℝ (f := fun p : Compacts D × C(D, V) ↦ p.2) (by fun_prop)
  have hv : Measurable fun q : (Compacts D × C(D, V)) × D ↦
      (fderiv ℝ q.1.2 q.2 ∘ EuclideanSpace.basisFun (Fin k) ℝ : Fin k → V) :=
    Measurable.of_eval fun j ↦ (ContinuousLinearMap.measurable_apply _).comp hd
  have hφ : Continuous fun q : (Compacts D × C(D, V)) × D ↦ φ (q.1.2 q.2) :=
    φ.continuous.comp (by fun_prop)
  have hev : Continuous fun p : (V [⋀^Fin k]→L[ℝ] ℝ) × (Fin k → V) ↦ p.1 p.2 := by fun_prop
  have h := ((hev.comp_stronglyMeasurable
    (hφ.stronglyMeasurable.prodMk hv.stronglyMeasurable)).indicator hmem).integral_prod_right'
      (ν := (volume : Measure D))
  convert h.measurable using 2 with p
  rw [← integral_indicator p.1.isCompact.measurableSet]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ p.1 <;> simp [hu]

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
  rw [patchCurrent, dite_eq_left h, FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul,
    (exists_isIntegerRectifiable_of_bilipschitz h.choose_spec.choose_spec.1
      p.2.1.isCompact.measurableSet h.choose_spec.choose_spec.2).choose_spec.2 φ]

private theorem measurable_patchCurrent_apply [MeasurableSpace (Compacts D)]
    [BorelSpace (Compacts D)] (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    Measurable fun p : ℤ × Compacts D × C(D, V) ↦ patchCurrent Ω p φ := by
  classical
  have h : (fun p : ℤ × Compacts D × C(D, V) ↦ patchCurrent Ω p φ) =
      (Prod.snd ⁻¹' bilipschitzPatches V k).indicator
        fun p : ℤ × Compacts D × C(D, V) ↦ (p.1 : ℝ) *
        ∫ u in (p.2.1 : Set D),
          φ (p.2.2 u) (fderiv ℝ p.2.2 u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
    ext p
    by_cases hp : p.2 ∈ bilipschitzPatches V k
    · rw [indicator_of_mem (mem_preimage.2 hp), patchCurrent_apply hp]
    · rw [indicator_of_notMem (by simpa using hp), patchCurrent, dite_eq_right hp,
        _root_.zero_apply]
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
  have hKE : (K₀ : Set D) ⊆ E := by rintro _ ⟨x, -, rfl⟩; exact x.property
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
    ⟨M, N, hf.weaken hM, fun x y ↦ (hiK x y).trans (mul_le_mul' (by exact_mod_cast hN) le_rfl)⟩
  refine ⟨(j, K₀, ⟨f, hf.continuous⟩), ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hres := massRestrict_frameCurrent_image_apply (Ω := Ω) hτ hθi hτo
    K₀.isCompact.measurableSet hf (injOn_iff_injective.2 hiK.injective)
    (ae_restrict_of_ae_restrict_of_subset (hKE.trans inter_subset_left) hmω) φ
  rw [patchCurrent_apply hp, massRestrict_congr _
    ((hfK ▸ hC.measurableSet : MeasurableSet (f '' K₀)).preimage measurable_subtypeVal)
    (by rw [hfK]), hres, ← integral_const_mul]
  exact setIntegral_congr_fun K₀.isCompact.measurableSet fun u hu ↦ by
    simp [show m u = j from (hKE hu).2]

/-- **Decomposition into patches.** An integer-rectifiable current is carried by countably many
disjoint measurable sets `A q`, such that its restriction to a compact subset of one of them is a
patch current. -/
private theorem IsIntegerRectifiable.exists_disjoint_patches
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiable T) :
    ∃ A : ℕ × ℤ → Set V, (∀ q, MeasurableSet (A q)) ∧ Pairwise (Disjoint on A) ∧
      (∀ᵐ x : Ω ∂massMeasure T, (x : V) ∈ ⋃ q, A q) ∧
      ∀ q C, (hC : IsCompact C) → C ⊆ A q → ∃ p : ℤ × Compacts D × C(D, V),
        patchCurrent Ω p =
          Distribution.massRestrict T (hC.measurableSet.preimage measurable_subtypeVal) := by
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
  refine ⟨fun q ↦ f q.1 '' (B q.1 ∩ m q.1 ⁻¹' {q.2}), fun q ↦ ?_, ?_, ?_, fun q C hC hCA ↦
    exists_patchCurrent_eq_massRestrict hτ hθi hτo (hf q.1).1 (hf q.1).2 (hmω q.1) q.2 hC hCA⟩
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
    exact mem_iUnion.2 ⟨(i, m i u), u, ⟨hu, rfl⟩, hux⟩

omit [FiniteDimensional ℝ V] in
/-- If disjoint measurable sets `C i`, for `i` in a finite set `s`, are removed from a current of
locally finite mass, then the local mass of the rest is at most the mass measure of the complement
of their union. -/
private theorem localMass_sub_sum_massRestrict_le {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : HasLocallyFiniteMass T) {ι : Type*} {C : ι → Set Ω} (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (W : Opens V) (s : Finset ι) :
    localMass (T - ∑ i ∈ s, massRestrict T (hC i)) W ≤
      (massMeasure T).restrict ((↑) ⁻¹' (W : Set V)) (⋃ i ∈ s, C i)ᶜ := by
  classical
  have hU (s : Finset ι) : MeasurableSet (⋃ i ∈ s, C i) :=
    s.measurableSet_biUnion fun i _ ↦ hC i
  have hsum : ∑ i ∈ s, massRestrict T (hC i) = massRestrict T (hU s) := by
    induction s using Finset.induction_on with
    | empty => exact (massRestrict_eq_zero _ (by simp)).symm
    | insert i s hi ih =>
      have hdis : Disjoint (C i) (⋃ j ∈ s, C j) := by
        simp only [disjoint_iUnion_right]
        exact fun j hj ↦ hd fun hij ↦ hi (hij ▸ hj)
      rw [Finset.sum_insert hi, ih, ← massRestrict_union (hC i) (hU s) hdis]
      exact massRestrict_congr _ _ (s.set_biUnion_insert i C).symm
  have hsub : T - ∑ i ∈ s, massRestrict T (hC i) = massRestrict T (hU s).compl := by
    ext φ
    rw [hsum, _root_.sub_apply, ← massRestrict_add_massRestrict_compl_apply hT (hU s) φ,
      add_sub_cancel_left]
  rw [hsub, ← massMeasure_preimage_coe (hasLocallyFiniteMass_massRestrict _) W.isOpen,
    massMeasure_massRestrict hT, Measure.restrict_apply (W.isOpen.measurableSet.preimage
      measurable_subtypeVal), Measure.restrict_apply (hU s).compl, inter_comm]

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
    exact Measure.absolutelyContinuous_restrict (ae_iff.1 hTA)
  obtain ⟨C, s, hC, hCA, hs⟩ :=
    exists_finset_isCompact_measure_iUnion_sdiff_lt hA (measure_ne_top ν _) hε
  choose p hp using fun q ↦ hp q (C q) (hC q) (hCA q)
  have hsum : ∑ i, patchCurrent Ω (p (s.equivFin.symm i)) = ∑ q ∈ s, Distribution.massRestrict T
      ((hC q).measurableSet.preimage measurable_subtypeVal) := by
    rw [Equiv.sum_comp s.equivFin.symm fun q : s ↦ patchCurrent Ω (p q),
      Finset.sum_coe_sort s fun q ↦ patchCurrent Ω (p q)]
    exact Finset.sum_congr rfl fun q _ ↦ hp q
  refine ⟨s.card, fun i ↦ p (s.equivFin.symm i), ?_⟩
  rw [hsum]
  calc localMass (T - ∑ q ∈ s, Distribution.massRestrict T
          ((hC q).measurableSet.preimage measurable_subtypeVal)) W
      ≤ ν (⋃ q ∈ s, C q)ᶜ := by
        rw [Measure.map_apply measurable_subtypeVal
          (s.measurableSet_biUnion fun q _ ↦ (hC q).measurableSet).compl, preimage_compl,
          preimage_iUnion₂]
        exact localMass_sub_sum_massRestrict_le hTm
          (fun q ↦ (hC q).measurableSet.preimage measurable_subtypeVal)
          (fun q q' h ↦ ((hAd h).mono (hCA q) (hCA q')).preimage _) W s
    _ ≤ ν ((⋃ q, A q) \ ⋃ q ∈ s, C q) + ν (⋃ q, A q)ᶜ := by
        refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
        exact (em (x ∈ ⋃ q, A q)).imp (fun h ↦ ⟨h, hx⟩) id
    _ < ε := by rwa [hνA, add_zero]

/-! ### Null-measurability of integrality -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  {T : α → 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}

/-- **Integer-rectifiability is null-measurable in families.** The parameters at which a weakly
measurable family of currents is integer-rectifiable form a null-measurable set. -/
theorem nullMeasurableSet_isIntegerRectifiable (hT : ∀ φ, Measurable fun a ↦ T a φ) :
    NullMeasurableSet {a | IsIntegerRectifiable (T a)} μ := by
  borelize (Compacts D)
  -- In steps, since instance search does not find the last of these instances directly.
  have : StandardBorelSpace (Compacts D) := inferInstance
  have : StandardBorelSpace C(D, V) := inferInstance
  have : StandardBorelSpace (ℤ × Compacts D × C(D, V)) := inferInstance
  have (N : ℕ) : StandardBorelSpace (Fin N → ℤ × Compacts D × C(D, V)) := inferInstance
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨W, hWc, -, hWΩ, hWU⟩ := Ω.exists_isCompact_closure_subset_succ_forall_exists_le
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
    obtain ⟨j, hj⟩ := hWU U hUc hUΩ
    obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hε
    obtain ⟨N, p, hp⟩ := h j i
    exact ⟨_, mem_integerRectifiableCurrents.1 (sum_mem fun l _ ↦
      mem_integerRectifiableCurrents.2 (isIntegerRectifiable_patchCurrent (p l))),
      ((localMass_mono (SetLike.coe_subset_coe.2 hj)).trans_lt hp).trans hi⟩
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
