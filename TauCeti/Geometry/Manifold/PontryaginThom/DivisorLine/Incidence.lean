/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine
public import TauCeti.Topology.FiberBundle.Pullback
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Incidence.Count
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Power

/-!
# Local indices of the canonical section of `𝒪(Σ mᵢ Cᵢ)`

Let `τ i : S i × ℂ → B` be framed tubes with pairwise disjoint images around the cores
`Cᵢ = f i (S i)`, and `𝒪(D)` the line bundle of the weighted cycle `D = Σ mᵢ Cᵢ`
(`TauCeti.tubeDivisorCore`), with its canonical section `1_D` (`TauCeti.tubeDivisorSection`),
which reads `v ^ mᵢ` at `τ i (x, v)` in the chart of the tube. This file computes the local
indices of `1_D` pulled back along a map `φ : P → B` from an oriented surface.

At a point `z` with `φ z` on the core `Cᵢ`, the local index of `φ^* 1_D` is `mᵢ` times the local
index at `z` of the normal coordinate `tubeCoord (τ i) ∘ φ` of the tube read along `φ`
(`TauCeti.sectionIndex_pullback_tubeDivisorSection_eq_mul_localIndex`): each incidence of `φ`
with a component of the divisor counts with the multiplicity of that component, times the local
intersection number of `φ` with the core. At a transverse crossing, where the normal coordinate
has local index `±1`, the local index of the section is `±mᵢ`. Pulled back along
`γ × δ : K × N → X × Y` for cycles of a space `X` and of a parameter space `Y`, this evaluates the
point and loop slants of the universal divisor line as weighted incidence counts
(`TauCeti.singularKronecker_singularSlant_firstChernClass_tubeDivisorCore_eq_sum`), the local
indices of `TauCeti.singularKronecker_singularSlant_firstChernClass_eq_sum_sectionIndex` being read
off component by component, with no division by multiplicity.

## Main definitions

* `TauCeti.tubeCoordAlong`: the normal coordinate `tubeCoord τ ∘ φ` of a tube, on the open
  preimage of the tube along `φ`.

## Main results

* `TauCeti.sectionIndex_pullback_tubeDivisorSection_eq_mul_localIndex`: the local index of the
  pulled-back canonical section at an incidence with the core `Cᵢ` is `mᵢ` times the local
  intersection number with the core.
* `TauCeti.singularKronecker_singularSlant_firstChernClass_tubeDivisorCore_eq_sum`: the slants
  `c₁(𝒪(D)) / γ_*[K]` evaluated on `δ_*[N]` are the incidence counts of `γ × δ` with the
  components of `D`, weighted by their multiplicities.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the universal divisor line and the weighted incidence classes).
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (the canonical section of the line bundle of a divisor).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Function MonoidalCategory Module Set Topology

namespace TauCeti

section TubeCoordAlong

variable {S M V P : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace V] [Zero V]
  [TopologicalSpace P] {τ : S × V → M}

/-- The normal coordinate `x ↦ tubeCoord τ (φ x)` of a tube `τ`, read along a map `φ : P → M` on
the open preimage `φ ⁻¹' range τ` of the image of the tube, where it is continuous. -/
def tubeCoordAlong (hτ : IsOpenEmbedding τ) (φ : C(P, M)) :
    C(TopologicalSpace.Opens.comap φ ⟨range τ, hτ.isOpen_range⟩, V) :=
  ⟨fun x ↦ tubeCoord τ (φ x),
    ((continuousOn_tubeCoord hτ).comp φ.continuous.continuousOn (mapsTo_preimage _ _)).domRestrict⟩

@[simp]
theorem tubeCoordAlong_apply (hτ : IsOpenEmbedding τ) (φ : C(P, M))
    (x : TopologicalSpace.Opens.comap φ ⟨range τ, hτ.isOpen_range⟩) :
    tubeCoordAlong hτ φ x = tubeCoord τ (φ x) :=
  (rfl)

end TubeCoordAlong

section Index

variable {B : Type} [TopologicalSpace B] {ι : Type*} {S : ι → Type*}
  [∀ i, TopologicalSpace (S i)] {f : ∀ i, S i → B} {τ : ∀ i, S i × ℂ → B}
  (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
  (hZ : IsClosed (⋃ i, range (f i))) (m : ι → ℕ)
  {P EP : Type} [TopologicalSpace P] [T2Space P] [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [FiniteDimensional ℝ EP] [ChartedSpace EP P]

/-- The underlying real vector bundle of `𝒪(Σ mᵢ Cᵢ)`. -/
local instance : VectorBundle ℝ ℂ (tubeDivisorCore h hd hZ m).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- **The local index of the canonical section of `𝒪(Σ mᵢ Cᵢ)` at an incidence.** Let `φ : P → B`
be a map from a surface with homological orientation `oP`, and `z` a point with `φ z` on the core
`Cᵢ`. On an open neighbourhood `U` of `z` mapped by `φ` into the tube `τ i`, let `g` be the normal
coordinate of the tube read along `φ`, `g x = tubeCoord (τ i) (φ x)`. Then the local index of the
pulled-back canonical section `φ^* 1_D` at `z`, for the complex orientation of the line, is `mᵢ`
times the local index of `g` at `z`, for any homological orientation of `ℂ` selecting the complex
orientation at the origin. -/
theorem sectionIndex_pullback_tubeDivisorSection_eq_mul_localIndex
    (oP : HomologicalOrientation P EP 2) (φ : C(P, B)) {i : ι} {z : P} (hz : φ z ∈ range (f i))
    (U : TopologicalSpace.Opens P) (hzU : z ∈ U) (hU : (U : Set P) ⊆ φ ⁻¹' range (τ i))
    (g : C(U, ℂ)) (hg : ∀ x : U, g x = tubeCoord (τ i) (φ x)) (oℂ : HomologicalOrientation ℂ ℂ 2)
    (hoℂ : oℂ 0 = Complex.orientation.localOrientation Complex.finrank_real_complex) :
    (VectorBundleOrientation.reindex (finCongr (by simp : 2 * finrank ℂ ℂ = 1 + 1))
        (VectorBundleOrientation.complex ℂ (⇑φ *ᵖ (tubeDivisorCore h hd hZ m).Fiber))).sectionIndex
        Complex.finrank_real_complex oP
        (Pullback.continuous_section_comp (continuous_tubeDivisorSection h hd hZ m) φ.continuous)
        z =
      m i * (oP.comap U.isOpenEmbedding').localIndex oℂ g ⟨z, hzU⟩ := by
  -- Read the section in the chart of the tube `τ i`, pulled back along `φ`.
  let e := ((tubeDivisorCore h hd hZ m).localTriv (some i)).pullback φ
  have : ((tubeDivisorCore h hd hZ m).localTriv (some i)).IsLinear ℝ :=
    Trivialization.isLinear_restrictScalars ℝ ℂ _
  have hUe : (U : Set P) ⊆ e.baseSet := fun x hx ↦ by
    simpa [e, Trivialization.pullback_baseSet] using hU hx
  refine VectorBundleOrientation.sectionIndex_eq_mul_localIndex_of_fiberCoord_eq_mul_pow _ oP _ e
    U hzU hUe (Eventually.of_forall fun x hx ↦
      VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ e hx) oℂ hoℂ
    (u := 1) (fun x ↦ ?_) one_ne_zero ?_
  · rw [one_apply, one_mul, hg, ← tubeDivisorSectionCoord_some]
    have hx : φ x ∈ ((tubeDivisorCore h hd hZ m).localTriv (some i)).baseSet := by
      rw [tubeDivisorCore_localTriv_baseSet_some]
      exact hU x.property
    exact localTriv_tubeDivisorSection h hd hZ m hx
  · rw [hg]
    exact ((h i).tubeCoord_eq_zero_iff ((h i).range_subset_range hz)).2 hz

end Index

/-! ### The slants of the line of a weighted divisor of `X × Y` -/

section Slant

attribute [local instance 1100] ModuleCat.instLinear

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*} [Fintype ι]
  {S : ι → Type*} [∀ i, TopologicalSpace (S i)] {f : ∀ i, S i → X × Y}
  {τ : ∀ i, S i × ℂ → X × Y} (h : ∀ i, IsFramedTube (f i) (τ i))
  (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
  (m : ι → ℕ)
  {K N EK EN : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [ChartedSpace EK K]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [ChartedSpace EN N]
  [ChartedSpace (EK × EN) (K × N)]

/-- The underlying real vector bundle of `𝒪(Σ mᵢ Cᵢ)`. -/
local instance : VectorBundle ℝ ℂ (tubeDivisorCore h hd hZ m).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- **The slants of the line of a weighted divisor are weighted incidence counts.** Let `𝒪(D)` be
the line over `X × Y` of the weighted cycle `D = Σ mᵢ Cᵢ` of the cores of framed tubes `τ i`, for
instance a universal divisor line over a parameter space `Y`. Let `γ : K → X` be a map from a
compact oriented `p`-manifold and `δ : N → Y` a map from a compact oriented `q`-manifold,
`p + q = 2`, and suppose that `γ × δ` meets each core `Cᵢ` at finitely many points of `K × N`,
the zeros of the normal coordinate `gᵢ = tubeCoord (τ i) ∘ (γ × δ)` of the tube on the preimage
of the tube (`TauCeti.tubeCoordAlong`). Then the slant `c₁(𝒪(D)) / γ_*[K]`, evaluated on
`δ_*[N]`, is

`∑ i, mᵢ * ∑_{gᵢ (k, n) = 0} ind_(k, n) gᵢ`,

each component counting its local intersection numbers with `γ × δ`, weighted by its
multiplicity, for the product orientation of `K × N`, `K` first, and any homological orientation
of `ℂ` selecting the complex orientation at the origin. -/
theorem singularKronecker_singularSlant_firstChernClass_tubeDivisorCore_eq_sum {p q : ℕ}
    (hpq : p + q = 2) (oK : HomologicalOrientation K EK p) (oN : HomologicalOrientation N EN q)
    (hp : finrank ℝ EK = p) (hq : finrank ℝ EN = q) (γ : C(K, X)) (δ : C(N, Y))
    (oℂ : HomologicalOrientation ℂ ℂ 2)
    (hoℂ : oℂ 0 = Complex.orientation.localOrientation Complex.finrank_real_complex)
    (hfin : ∀ i, {x | tubeCoordAlong (h i).isOpenEmbedding (γ.prodMap δ) x = 0}.Finite) :
    (((TopCat.of Y).singularKronecker ℤ q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y)
          ((λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ uliftIntIso.inv) p q 2 hpq
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom γ)).hom (oK.intFundamentalClass hp))
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber)))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom δ)).hom (oN.intFundamentalClass hq))).down =
      ∑ i, m i * ∑ x ∈ (hfin i).toFinset,
        ((hpq ▸ HomologicalOrientation.prod hp oK oN :
            HomologicalOrientation (K × N) (EK × EN) 2).comap
          (TopologicalSpace.Opens.comap (γ.prodMap δ)
            ⟨range (τ i), (h i).isOpenEmbedding.isOpen_range⟩).isOpenEmbedding').localIndex oℂ
          (tubeCoordAlong (h i).isOpenEmbedding (γ.prodMap δ)) x := by
  classical
  set φ := γ.prodMap δ
  set oKN := (hpq ▸ HomologicalOrientation.prod hp oK oN :
    HomologicalOrientation (K × N) (EK × EN) 2)
  -- The incidences with the core `Cᵢ`, as points of `K × N`.
  let T : ι → Finset (K × N) := fun i ↦ (hfin i).toFinset.map (Embedding.subtype _)
  have hT : ∀ i z, z ∈ T i ↔ z ∈ φ ⁻¹' range (τ i) ∧ tubeCoord (τ i) (φ z) = 0 := by
    intro i z
    simp only [T, Finset.mem_map, Set.Finite.mem_toFinset, Embedding.subtype_apply]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ ⟨x.property, hx⟩, fun ⟨hz, hz0⟩ ↦ ⟨⟨z, hz⟩, hz0, rfl⟩⟩
  have hTcore : ∀ i z, z ∈ T i ↔ φ z ∈ range (f i) := fun i z ↦ by
    rw [hT]
    refine ⟨fun ⟨hz, hz0⟩ ↦ ((h i).tubeCoord_eq_zero_iff hz).1 hz0, fun hz ↦ ?_⟩
    have hzτ := (h i).range_subset_range hz
    exact ⟨hzτ, ((h i).tubeCoord_eq_zero_iff hzτ).2 hz⟩
  -- The zeros of the pulled-back canonical section are incidences with cores.
  have hZα : {z : K × N | tubeDivisorSection h hd hZ m (γ z.1, δ z.2) = 0} ⊆
      ↑(Finset.univ.biUnion T) := fun z hz ↦ by
    obtain ⟨i, -, hzi⟩ := (tubeDivisorSection_eq_zero_iff h hd hZ m).1 hz
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hTcore i z).2 hzi⟩
  have hZαfin := (Finset.univ.biUnion T).finite_toSet.subset hZα
  rw [singularKronecker_singularSlant_firstChernClass_eq_sum_sectionIndex (finrank_self ℂ) hpq oK
    oN hp hq γ δ (continuous_tubeDivisorSection h hd hZ m) hZαfin]
  -- Incidences off the zeros lie on cores of multiplicity zero, where the index vanishes.
  rw [Finset.sum_subset (s₂ := Finset.univ.biUnion T) (fun z hz ↦ hZα (hZαfin.mem_toFinset.1 hz))
    ?_]
  swap
  · intro z _ hz
    exact VectorBundleOrientation.sectionIndex_of_ne_zero _ _ _ _
      fun h0 ↦ hz (hZαfin.mem_toFinset.2 h0)
  rw [Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.2 fun z hzi hzj ↦
    (hd hij).ne_of_mem ((h i).range_subset_range ((hTcore i z).1 hzi))
      ((h j).range_subset_range ((hTcore j z).1 hzj)) rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx0 : tubeCoord (τ i) (φ x) = 0 := by simpa using (hfin i).mem_toFinset.1 hx
  exact sectionIndex_pullback_tubeDivisorSection_eq_mul_localIndex h hd hZ m oKN φ
    (((h i).tubeCoord_eq_zero_iff x.property).1 hx0)
    (TopologicalSpace.Opens.comap φ ⟨range (τ i), (h i).isOpenEmbedding.isOpen_range⟩) x.property
    subset_rfl
    (tubeCoordAlong (h i).isOpenEmbedding φ) (fun _ ↦ rfl) oℂ hoℂ

end Slant

end TauCeti
