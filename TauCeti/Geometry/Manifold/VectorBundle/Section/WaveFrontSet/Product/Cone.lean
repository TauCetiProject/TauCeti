/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.Cone
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology

/-!
# The wave front set of a product of scalar distributions on a manifold in a fixed cone

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, and let `Γ₁` and `Γ₂` be sets of covectors of `M`. The product cone

`Γ₁ + Γ₂ = {(x, ξ + η) | ξ + η ≠ 0, ξ = 0 or (x, ξ) ∈ Γ₁, η = 0 or (x, η) ∈ Γ₂}`
(`TauCeti.BundleDistribution.productCone`)

contains the wave front set of the product `S T` of scalar distributions
(`TauCeti.BundleDistribution.product`) whenever `WF(S) ⊆ Γ₁` and `WF(T) ⊆ Γ₂`
(`TauCeti.BundleDistribution.waveFrontSet_product_subset_productCone`, Hörmander I,
Theorem 8.2.10). Unlike the bound of `TauCeti.BundleDistribution.waveFrontSet_product_subset`, it
depends only on `Γ₁` and `Γ₂`, so it is the fixed target cone of the product on Hörmander's spaces
`𝓓'_Γ(M)`.

Read in the preferred chart `c_α` at a point `α`
(`TauCeti.BundleDistribution.chartCone`), the cone `Γ₁ + Γ₂` is the Euclidean product cone
(`TauCeti.productCone`) of the readings of `Γ₁` and `Γ₂`
(`TauCeti.BundleDistribution.chartCone_productCone`), since at each point of the chart domain the
reading of covectors is a linear bijection onto the covectors of `E`. For the same reason, the
absence of opposite covectors of `Γ₁` and `Γ₂` passes to their readings
(`TauCeti.BundleDistribution.chartCone_neg_notMem_chartCone`).

If `Γ₁` and `Γ₂` are cones closed in the complement of the zero section, with no covector of `Γ₁`
opposite to a covector of `Γ₂`, then `Γ₁ + Γ₂` is again closed in the complement of the zero
section (`TauCeti.BundleDistribution.isOpen_diff_productCone`). This is read in a chart from the
Euclidean statement `TauCeti.isOpen_diff_productCone`, since reading the covectors over the
domain of a chart in that chart is continuous. So the spaces
`𝓓'_{Γ₁ + Γ₂}(M)` are of the same kind as `𝓓'_{Γ₁}(M)` and `𝓓'_{Γ₂}(M)`, and products of several
factors can be iterated.

## Main declarations

* `TauCeti.BundleDistribution.productCone`: the cone `Γ₁ + Γ₂`, with `mem_productCone`,
  `productCone_mono`, `productCone_comm`, and the cone properties `ne_zero_of_mem_productCone`
  and `smul_mem_productCone`.
* `TauCeti.BundleDistribution.chartCone_productCone`: its reading in a chart is the Euclidean
  product cone of the readings.
* `TauCeti.BundleDistribution.chartCone_neg_notMem_chartCone`: no opposite covectors in charts.
* `TauCeti.BundleDistribution.isOpen_diff_productCone`: closedness of `Γ₁ + Γ₂`.
* `TauCeti.BundleDistribution.waveFrontSet_product_subset_productCone`: Hörmander's bound for the
  wave front set of the product, with the fixed cone `Γ₁ + Γ₂`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set) and §8.2
  after Theorem 8.2.4 (wave front sets on a manifold).
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace InnerProductSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.BundleDistribution

/-! ### The product cone -/

section Cone

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The cone `Γ₁ + Γ₂` of the nonzero covectors `ξ + η` at points `x` of `M`, with `ξ` either `0`
or a covector of `Γ₁` at `x`, and `η` either `0` or a covector of `Γ₂` at `x`. When `Γ₁` and `Γ₂`
contain the wave front sets of `S` and `T`, it contains that of the product `S T`
(`TauCeti.BundleDistribution.waveFrontSet_product_subset_productCone`), and it depends only on
`Γ₁` and `Γ₂`. This is the manifold version of `TauCeti.productCone`. -/
def productCone (Γ₁ Γ₂ : Set (CotangentBundle I M)) : Set (CotangentBundle I M) :=
  {p | p.snd ≠ 0 ∧ ∃ ξ η : TangentSpace I p.proj →L[ℝ] ℝ,
    (ξ = 0 ∨ TotalSpace.mk p.proj ξ ∈ Γ₁) ∧ (η = 0 ∨ TotalSpace.mk p.proj η ∈ Γ₂) ∧
      ξ + η = p.snd}

variable {Γ₁ Γ₂ : Set (CotangentBundle I M)}

@[simp]
theorem mem_productCone {p : CotangentBundle I M} :
    p ∈ productCone Γ₁ Γ₂ ↔ p.snd ≠ 0 ∧ ∃ ξ η : TangentSpace I p.proj →L[ℝ] ℝ,
      (ξ = 0 ∨ TotalSpace.mk p.proj ξ ∈ Γ₁) ∧ (η = 0 ∨ TotalSpace.mk p.proj η ∈ Γ₂) ∧
        ξ + η = p.snd :=
  Iff.rfl

/-- `productCone Γ₁ Γ₂` is monotone in `Γ₁` and in `Γ₂`. -/
theorem productCone_mono {Γ₁' Γ₂' : Set (CotangentBundle I M)} (h₁ : Γ₁ ⊆ Γ₁')
    (h₂ : Γ₂ ⊆ Γ₂') : productCone Γ₁ Γ₂ ⊆ productCone Γ₁' Γ₂' :=
  fun _ ⟨h0, ξ, η, hξ, hη, hξη⟩ ↦ ⟨h0, ξ, η, hξ.imp_right (@h₁ _), hη.imp_right (@h₂ _), hξη⟩

/-- `productCone` is symmetric in its two cones. -/
theorem productCone_comm : productCone Γ₂ Γ₁ = productCone Γ₁ Γ₂ := by
  ext p
  simp only [mem_productCone]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;>
    exact fun ⟨ξ, η, hξ, hη, hξη⟩ ↦ ⟨η, ξ, hη, hξ, by rw [add_comm, hξη]⟩

/-- The covectors of `productCone Γ₁ Γ₂` are nonzero. -/
theorem ne_zero_of_mem_productCone {p : CotangentBundle I M} (hp : p ∈ productCone Γ₁ Γ₂) :
    p.snd ≠ 0 :=
  hp.1

/-- Being `0` or a covector of a cone `Γ` at `x` is preserved by positive scaling. -/
private theorem smul_eq_zero_or_mem {Γ : Set (CotangentBundle I M)}
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ) {x : M}
    {a : TangentSpace I x →L[ℝ] ℝ} (h : a = 0 ∨ TotalSpace.mk x a ∈ Γ) {t : ℝ} (ht : 0 < t) :
    t • a = 0 ∨ TotalSpace.mk x (t • a) ∈ Γ :=
  h.imp (fun h ↦ by rw [h, smul_zero]) fun h ↦ hcone _ h t ht

/-- `productCone Γ₁ Γ₂` is a cone when `Γ₁` and `Γ₂` are. -/
theorem smul_mem_productCone
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
    {p : CotangentBundle I M} (hp : p ∈ productCone Γ₁ Γ₂) {t : ℝ} (ht : 0 < t) :
    TotalSpace.mk p.proj (t • p.snd) ∈ productCone Γ₁ Γ₂ := by
  obtain ⟨h0, ξ, η, hξ, hη, hξη⟩ := hp
  exact ⟨smul_ne_zero ht.ne' h0, t • ξ, t • η, smul_eq_zero_or_mem hcone₁ hξ ht,
    smul_eq_zero_or_mem hcone₂ hη ht, by rw [← smul_add, hξη]⟩

end Cone

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {Γ₁ Γ₂ : Set (CotangentBundle I M)}

/-! ### The product cone in charts -/

section Chart

variable (I) in
/-- The reading `ξ ∘ D(c_α⁻¹)(c_α y)` of a covector `ξ` at `y` in the preferred chart `c_α`,
identified with a vector of `E` through the inner product, as in
`TauCeti.BundleDistribution.chartCone`. -/
private abbrev readCovector (α y : M) (ξ : TangentSpace I y →L[ℝ] ℝ) : E :=
  (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm
    (scalarDensityChart I α y))

private theorem readCovector_add (α y : M) (ξ η : TangentSpace I y →L[ℝ] ℝ) :
    readCovector I α y (ξ + η) = readCovector I α y ξ + readCovector I α y η := by
  simp only [readCovector, ← map_add]
  -- `add_comp` does not apply, since `D(c_α⁻¹)(c_α y)` takes values in the tangent space at
  -- `c_α⁻¹ (c_α y)` rather than at `y`.
  exact congrArg _ (ContinuousLinearMap.ext fun _ ↦ rfl)

private theorem readCovector_neg (α y : M) (ξ : TangentSpace I y →L[ℝ] ℝ) :
    readCovector I α y (-ξ) = -readCovector I α y ξ := by
  simp only [readCovector, ← map_neg]
  exact congrArg _ (ContinuousLinearMap.ext fun _ ↦ rfl)

private theorem readCovector_eq_zero_iff {α y : M} (hy : y ∈ (scalarDensityChart I α).source)
    {ξ : TangentSpace I y →L[ℝ] ℝ} : readCovector I α y ξ = 0 ↔ ξ = 0 :=
  (scalarDensityChart I α).toDual_symm_comp_mfderiv_symm_eq_zero_iff
    (contMDiffOn_baseSetChart (I := I) _ α) (contMDiffOn_baseSetChart_symm _ α) hy

private theorem readCovector_injective {α y : M} (hy : y ∈ (scalarDensityChart I α).source) :
    Injective (readCovector I α y) := fun ξ η h ↦ by
  have h0 := (readCovector_eq_zero_iff hy (ξ := ξ + -η)).1 (by
    rw [readCovector_add, readCovector_neg, h, add_neg_cancel])
  rwa [add_neg_eq_zero] at h0

/-- A vector of the reading of `Γ` in the preferred chart at `α`, at the image of a point `y` of
the chart domain, is the reading of a covector of `Γ` at `y`. -/
private theorem exists_of_mem_chartCone' {Γ : Set (CotangentBundle I M)} {α y : M}
    (hy : y ∈ (scalarDensityChart I α).source) {a : E}
    (ha : (scalarDensityChart I α y, a) ∈ chartCone I Γ α) :
    ∃ ξ : TangentSpace I y →L[ℝ] ℝ, TotalSpace.mk y ξ ∈ Γ ∧ readCovector I α y ξ = a := by
  obtain ⟨⟨y', ξ⟩, hp, hys, hpq⟩ := mem_chartCone_iff.1 ha
  obtain rfl : y' = y :=
    (scalarDensityChart I α).injOn hys hy (congrArg Prod.fst hpq)
  exact ⟨ξ, hp, congrArg Prod.snd hpq⟩

/-- A point of the reading of `Γ` in the preferred chart at `α` lies over the chart target, as the
image of a point of the chart domain. -/
private theorem exists_eq_of_mem_chartCone {Γ : Set (CotangentBundle I M)} {α : M} {q : E × E}
    (hq : q ∈ chartCone I Γ α) :
    ∃ y ∈ (scalarDensityChart I α).source, scalarDensityChart I α y = q.1 := by
  obtain ⟨p, -, hps, rfl⟩ := mem_chartCone_iff.1 hq
  exact ⟨p.proj, hps, rfl⟩

/-- Being `0` or a covector of `Γ` at `y` is read in the preferred chart at `α` as being `0` or a
vector of the reading of `Γ` at `c_α y`. -/
private theorem eq_zero_or_mem_chartCone_iff {Γ : Set (CotangentBundle I M)} {α y : M}
    (hy : y ∈ (scalarDensityChart I α).source) {ξ : TangentSpace I y →L[ℝ] ℝ} :
    (readCovector I α y ξ = 0 ∨
        (scalarDensityChart I α y, readCovector I α y ξ) ∈ chartCone I Γ α) ↔
      (ξ = 0 ∨ TotalSpace.mk y ξ ∈ Γ) := by
  rw [readCovector_eq_zero_iff hy]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ mem_chartCone_iff.2 ⟨_, h, hy, rfl⟩⟩
  obtain ⟨ξ', hξ', hread⟩ := exists_of_mem_chartCone' hy h
  rwa [← readCovector_injective hy hread]

/-- **The product cone in charts.** The reading of `Γ₁ + Γ₂` in the preferred chart at `α` is the
Euclidean product cone of the readings of `Γ₁` and `Γ₂`. -/
@[simp]
theorem chartCone_productCone (α : M) :
    chartCone I (productCone Γ₁ Γ₂) α =
      TauCeti.productCone (chartCone I Γ₁ α) (chartCone I Γ₂ α) := by
  ext q
  constructor
  · intro hq
    obtain ⟨p, ⟨hp0, ξ, η, hξ, hη, hξη⟩, hy, rfl⟩ := mem_chartCone_iff.1 hq
    refine TauCeti.mem_productCone.2 ⟨mt (readCovector_eq_zero_iff hy).1 hp0,
      readCovector I α p.proj ξ, readCovector I α p.proj η, (eq_zero_or_mem_chartCone_iff hy).2 hξ,
      (eq_zero_or_mem_chartCone_iff hy).2 hη, ?_⟩
    rw [← readCovector_add, hξη]
  · obtain ⟨z, ζ⟩ := q
    intro hq
    obtain ⟨hζ, a, b, ha, hb, rfl⟩ := TauCeti.mem_productCone.1 hq
    -- One of `a` and `b` is nonzero, so `z` is the image `c_α y` of a point `y` of the chart
    -- domain.
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (scalarDensityChart I α).source, scalarDensityChart I α y = z := by
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact (hζ (add_zero 0)).elim
        · exact exists_eq_of_mem_chartCone hb
      · exact exists_eq_of_mem_chartCone ha
    -- Write `a` and `b` as the readings of covectors `ξ` and `η` at `y`.
    have hread (b : E) : ∃ η : TangentSpace I y →L[ℝ] ℝ, readCovector I α y η = b :=
      exists_toDual_symm_comp_mfderiv_symm_eq hy b
    obtain ⟨ξ, rfl⟩ := hread a
    obtain ⟨η, rfl⟩ := hread b
    rw [← readCovector_add] at hζ ⊢
    exact mem_chartCone_iff.2 ⟨⟨y, ξ + η⟩, ⟨mt (readCovector_eq_zero_iff hy).2 hζ, ξ, η,
      (eq_zero_or_mem_chartCone_iff hy).1 ha, (eq_zero_or_mem_chartCone_iff hy).1 hb, rfl⟩,
      hy, rfl⟩

/-- **No opposite covectors in charts.** If no covector of `Γ₁` is opposite to a covector of `Γ₂`,
then no vector of the reading of `Γ₁` in the preferred chart at `α` is opposite to a vector of the
reading of `Γ₂` at the same point. -/
theorem chartCone_neg_notMem_chartCone
    (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂) (α : M) {z a : E}
    (ha : (z, a) ∈ chartCone I Γ₁ α) : (z, -a) ∉ chartCone I Γ₂ α := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_of_mem_chartCone ha
  obtain ⟨ξ, hξ, rfl⟩ := exists_of_mem_chartCone' hy ha
  intro hb
  obtain ⟨η, hη, hηξ⟩ := exists_of_mem_chartCone' hy hb
  rw [← readCovector_neg] at hηξ
  exact hopp _ hξ (readCovector_injective hy hηξ ▸ hη)

/-- The reading `(c_α p.proj, p.snd ∘ D(c_α⁻¹)(c_α p.proj))` of the covectors `p` over the domain
of the preferred chart `c_α`, with the covector of `E` identified with a vector through the inner
product. -/
private def chartReadingCovector (α : M) (p : CotangentBundle I M) : E × E :=
  (scalarDensityChart I α p.proj, readCovector I α p.proj p.snd)

/-- **The reading of covectors in a chart is continuous** on the covectors over the chart
domain. -/
private theorem continuousOn_chartReadingCovector (α : M) :
    ContinuousOn (chartReadingCovector (I := I) α)
      {p | p.proj ∈ (scalarDensityChart I α).source} := by
  set c := scalarDensityChart I α
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun z ↦ ?_)
  have hg : ContinuousAt (fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      c z.val.proj) z :=
    ContinuousAt.comp (g := c) (f := fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      z.val.proj) (c.continuousAt z.property)
      ((FiberBundle.continuous_proj _ _).comp continuous_subtypeVal).continuousAt
  have hf : ContMDiffAt 𝓘(ℝ, E) I 1 c.symm (c z.val.proj) :=
    ((contMDiffOn_baseSetChart_symm (I := I) (n := ∞) _ α).contMDiffAt
      (c.open_target.mem_nhds (c.map_source z.property))).of_le (by simp)
  -- On the chart domain a covector `p` lies over `c⁻¹ (c p.proj)`, so its pullback along `c⁻¹`
  -- depends continuously on `p`.
  have hcov := CotangentBundle.continuousAt_mk_comp_mfderiv (Ψ := Subtype.val)
    (g := fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦ c z.val.proj) (f := c.symm)
    (fun z ↦ (c.left_inv z.property).symm) continuous_subtypeVal.continuousAt hg hf
  -- Read the pulled-back covector of `E` through `T*E ≃ E × E*`.
  have hsnd : ContinuousAt (fun z : {p : CotangentBundle I M // p.proj ∈ c.source} ↦
      readCovector I α z.val.proj z.val.snd) z := by
    have h := (toDual ℝ E).symm.continuous.continuousAt.comp
      ((continuous_snd.comp (CotangentBundle.modelSpaceDiffeomorph E).continuous).continuousAt.comp
        hcov)
    simp only [Function.comp_def, CotangentBundle.modelSpaceDiffeomorph_apply] at h
    exact h
  exact hg.prodMk hsnd

/-- **The product cone is closed.** If `Γ₁` and `Γ₂` are cones of nonzero covectors of `M`, closed
in the complement of the zero section, with no covector of `Γ₁` opposite to a covector of `Γ₂`,
then `productCone Γ₁ Γ₂` is closed in the complement of the zero section. -/
theorem isOpen_diff_productCone
    (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
    (hΓ₂ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
    (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂) :
    IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \
      productCone Γ₁ Γ₂) := by
  refine isOpen_iff_mem_nhds.2 fun p₀ ⟨hp₀, hp₀C⟩ ↦ ?_
  -- Read the covectors near `p₀` in the preferred chart at `p₀.proj`, where the product cone is
  -- the Euclidean product cone of the readings, which is closed.
  set c := scalarDensityChart I p₀.proj
  have hs : IsOpen {p : CotangentBundle I M | p.proj ∈ c.source} :=
    c.open_source.preimage (FiberBundle.continuous_proj _ _)
  have hp₀s : p₀.proj ∈ c.source := mem_baseSetChart_source _ p₀.proj
  have hO := TauCeti.isOpen_diff_productCone c.open_target
    (isOpen_diff_chartCone hΓ₁ p₀.proj) (isOpen_diff_chartCone hΓ₂ p₀.proj)
    (fun _ hq _ ht ↦ smul_mem_chartCone hcone₁ hq ht)
    (fun _ hq _ ht ↦ smul_mem_chartCone hcone₂ hq ht)
    fun z _ a ha ↦ chartCone_neg_notMem_chartCone hopp p₀.proj ha
  rw [← chartCone_productCone] at hO
  have hmem (p : CotangentBundle I M) (hps : p.proj ∈ c.source) (hp : p.snd ≠ 0)
      (hpC : p ∉ productCone Γ₁ Γ₂) :
      chartReadingCovector p₀.proj p ∈
        (c.target ×ˢ {0}ᶜ) \ chartCone I (productCone Γ₁ Γ₂) p₀.proj :=
    ⟨⟨c.map_source hps, mt (readCovector_eq_zero_iff hps).1 hp⟩, fun h ↦ hpC (by
      obtain ⟨ξ, hξ, hread⟩ := exists_of_mem_chartCone' hps h
      rwa [readCovector_injective hps hread] at hξ)⟩
  filter_upwards [hs.mem_nhds hp₀s, ((continuousOn_chartReadingCovector p₀.proj).continuousAt
    (hs.mem_nhds hp₀s)).preimage_mem_nhds
      (hO.mem_nhds (hmem p₀ hp₀s (mem_zeroSectionCompl.1 hp₀) hp₀C))]
    with p hps hp
  exact ⟨mem_zeroSectionCompl.2 fun h0 ↦ hp.1.2 ((readCovector_eq_zero_iff hps).2 h0),
    fun hpC ↦ hp.2 (mem_chartCone_iff.2 ⟨p, hpC, hps, rfl⟩)⟩

end Chart

/-! ### The wave front set of a product -/

variable [T2Space M] [MeasurableSpace E] [BorelSpace E]
  {S T : BundleDistribution I M ℝ (Trivial M ℝ)}

/-- **The wave front set of a product in a fixed cone.** If `WF(S) ⊆ Γ₁` and `WF(T) ⊆ Γ₂`, then
the wave front set of the product `S T` lies in the cone `productCone Γ₁ Γ₂`, which does not
depend on `S` and `T`. -/
theorem waveFrontSet_product_subset_productCone (h : NoOppositeCovectors S T)
    (hS : BundleTest.waveFrontSet I S ⊆ Γ₁) (hT : BundleTest.waveFrontSet I T ⊆ Γ₂) :
    BundleTest.waveFrontSet I (S.product T h) ⊆ productCone Γ₁ Γ₂ := by
  intro p hp
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := waveFrontSet_product_subset h hp
  exact ⟨(BundleTest.mem_waveFrontSet_iff.1 hp).1, ξ, η,
    (mem_insert_iff.1 hξ).imp_right fun h ↦ hS h, (mem_insert_iff.1 hη).imp_right fun h ↦ hT h,
    hξη⟩

end TauCeti.BundleDistribution
