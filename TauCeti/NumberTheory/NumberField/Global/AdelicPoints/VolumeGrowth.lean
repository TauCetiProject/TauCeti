/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Height
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Group.NormBall
import TauCeti.MeasureTheory.Integral.Lebesgue.Sublevel.Growth
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.NormedAlgebra

/-!
# Negative powers of the height on the archimedean and on the rational points

Let `G = Spec H` be an affine group over a number field `K` and let `r : G → GL_n` be a closed
immersion with height `‖·‖_r` on `G(𝔸_K)` (`TauCeti.AdelicPoints.height`). The group
`G_∞ = ∏_{w | ∞} G(K_w)` of archimedean points is embedded by `r` in the units of the
algebra `∏_w M_n(K_w)`, of real dimension `n² [K : ℚ]`, and the norms of `r(x)` and `r(x)⁻¹` are at
most `n ‖x‖_r`. So for every left Haar measure on `G_∞`

* the volume of `{x ∈ G_∞ | ‖x‖_r ≤ T}` is `O(T ^ (2 n² [K : ℚ]))` for `T ≥ 1`;
* `∫ ‖x‖_r ^ (-s) dx` is finite for every `s > 2 n² [K : ℚ]`.

The second statement also holds on `G_∞ × S` for a compact set `S` of finite adelic points. The
exponent is not sharp: it comes from a volume count in `∏_w M_n(K_w)`
(`MeasureTheory.exists_measure_setOf_le_le_of_isInducing`). No reductivity of `G` is
assumed, and no Cartan decomposition of `G_∞` is used.

Likewise `∑ ‖γ‖_r ^ (-N)`, over the rational points `γ ∈ G(K)`, is finite for some `N`, by the
polynomial bound for the number of rational points of bounded height.

The integrability on `G_∞` is what is needed to integrate functions of moderate growth on `G(𝔸_K)`
against Schwartz functions, as in `TauCeti.AdelicSchwartzFunction.smoothing` and
`TauCeti.AdelicSchwartzFunction.convolution`, whose hypothesis
`TauCeti.GroupHeight.HasIntegrableInvPow` is
`TauCeti.AdelicPoints.AutomorphicData.hasIntegrableInvPow_restrictFst_groupHeight` here.

## Main results

* `TauCeti.AdelicPoints.exists_measure_setOf_height_le_le`,
  `TauCeti.AdelicPoints.integrable_height_rpow_neg`,
  `TauCeti.AdelicPoints.hasIntegrableInvPow_groupHeight_comp`: volume growth and integrability for a
  group mapping to `G(𝔸_K)` such that the infinite components induce its topology.
* `TauCeti.AdelicPoints.AutomorphicData.exists_measure_setOf_height_le_le`,
  `TauCeti.AdelicPoints.AutomorphicData.integrable_height_rpow_neg`,
  `TauCeti.AdelicPoints.AutomorphicData.hasIntegrableInvPow_restrictFst_groupHeight`: the case of
  `G_∞`.
* `TauCeti.AdelicPoints.AutomorphicData.integrableOn_height_rpow_neg_univ_prod`: integrability on
  `G_∞ × S`.
* `AutomorphicData.hasIntegrableInvPow_groupHeight_comp_rationalSubgroupOfInfinitePlacesFinite`:
  a negative power of the height is summable over the rational points `G(K)`.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  arXiv:0812.1684v3, §5.3.1, p. 27, where such an exponent is fixed for weighted function spaces.
-/

public section

open Function IsDedekindDomain MeasureTheory Module NumberField Topology
open TauCeti.GeneralLinear TauCeti.GlobalNumberFields
open scoped ENNReal Matrix.Norms.Operator NumberField NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

section Matrix

variable {K : Type*} [Field K] [NumberField K] {H : Type*} [CommRing H] [HopfAlgebra K H]
  (e : ClosedImmersion K H)

/-- The matrices of an adelic point at the infinite places. -/
private noncomputable def infiniteMatrix : AdelicPoints (𝓞 K) K H →*
    ∀ w : InfinitePlace K, Matrix (Fin e.dim) (Fin e.dim) w.Completion :=
  MonoidHom.pi fun w ↦ (Units.coeHom _).comp <|
    (e.onPoints w.Completion).comp (infinitePlaceProjection (𝓞 K) K H w)

private theorem infiniteMatrix_apply (x : AdelicPoints (𝓞 K) K H) (w : InfinitePlace K) :
    infiniteMatrix e x w = (e.onPoints w.Completion (infinitePlaceProjection (𝓞 K) K H w x)).val :=
  rfl

/-- The norm of the matrix of `x` at the infinite places is at most `n` times the height of `x`. -/
private theorem norm_infiniteMatrix_le (x : AdelicPoints (𝓞 K) K H) :
    ‖infiniteMatrix e x‖ ≤ e.dim * height e.coord x := by
  have hx := (height_pos e.coord x).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  refine (Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le hx fun i j ↦ ?_).trans_eq (by simp)
  have h := (norm_apply_le_euclideanLocalHeight _ (.inl (i, j))).trans <|
    euclideanLocalHeight_le_adelicTupleHeight
      (pointsMulEquiv e.dim (BialgHom.mapDomain e.coord x)).entriesAndInv w
  rw [← height_eq_adelicTupleHeight, entriesAndInv_pointsMulEquiv_mapDomain] at h
  simpa only [infiniteMatrix_apply, ClosedImmersion.onPoints_apply,
    infinitePlaceProjection_apply_apply, entryFamily_inl] using h

/-- The matrices at the infinite places induce the topology of the archimedean points. -/
private theorem isInducing_infiniteMatrix_comp {G : Type*} [TopologicalSpace G]
    {f : G → AdelicPoints (𝓞 K) K H}
    (hf : IsInducing fun x w ↦ infinitePlaceProjection (𝓞 K) K H w (f x)) :
    IsInducing (infiniteMatrix e ∘ f) := by
  have h (w : InfinitePlace K) : IsInducing fun y : InfiniteLocalPoints K H w ↦
      (e.onPoints w.Completion y).val :=
    Units.isOpenEmbedding_val.isInducing.comp (e.isEmbedding_onPoints w.Completion).isInducing
  convert (IsInducing.piMap h).comp hf using 1
  ext1 x
  funext w
  simp only [Function.comp_apply, Pi.map_apply, infiniteMatrix_apply]

end Matrix

section ClosedImmersion

variable {K : Type*} [Field K] [NumberField K] {H : Type*} [CommRing H] [HopfAlgebra K H] {n : ℕ}
  {φ : coordinateHopfAlgebra K n →ₐc[K] H}
  {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
  {f : G →* AdelicPoints (𝓞 K) K H}

/-- **Polynomial volume growth of the height.** Let `r : G' → GL_n` be a closed immersion of an
affine group over `K` and `f` a homomorphism from a topological group `G` to `G'(𝔸_K)` such that the
infinite components of `f` induce the topology of `G`; for instance `G` is the group of archimedean
points. For a left-invariant, locally finite measure on `G`, the volume of
`{‖f x‖_r ≤ T}` is `O(T ^ (2 n² [K : ℚ]))` for `T ≥ 1`. -/
theorem exists_measure_setOf_height_le_le (hφ : Surjective φ)
    (hf : IsInducing fun x w ↦ infinitePlaceProjection (𝓞 K) K H w (f x)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ T : ℝ, 1 ≤ T →
      μ {x | height φ (f x) ≤ T} ≤ ENNReal.ofReal (T ^ (2 * (n ^ 2 * finrank ℚ K) : ℝ)) * C := by
  let e : ClosedImmersion K H := ⟨n, φ, hφ⟩
  have hdim : finrank ℝ (∀ w : InfinitePlace K, Matrix (Fin e.dim) (Fin e.dim) w.Completion) =
      e.dim ^ 2 * finrank ℚ K := by
    have (w : InfinitePlace K) : Module.Free ℝ w.Completion := .of_divisionRing ..
    rw [← InfinitePlace.Completion.finrank_real_pi, finrank_pi_fintype, finrank_pi_fintype,
      Finset.mul_sum]
    simp only [finrank_matrix, Fintype.card_fin, sq]
  have := exists_measure_setOf_le_le_of_isInducing μ (ρ := (infiniteMatrix e).comp f)
    (isInducing_infiniteMatrix_comp e hf) n.cast_nonneg
    (fun x ↦ norm_infiniteMatrix_le e (f x))
    fun x ↦ by simpa using norm_infiniteMatrix_le e (f x)⁻¹
  simpa only [hdim, Nat.cast_mul, Nat.cast_pow] using this

/-- **Negative powers of the height are integrable.** Let `r : G' → GL_n` be a closed immersion of
an affine group over `K` and `f` a continuous homomorphism from a topological group `G` to `G'(𝔸_K)`
such that the infinite components of `f` induce the topology of `G`. For a left-invariant, locally
finite measure on `G`, the function `‖f x‖_r ^ (-s)` is integrable for every
`s > 2 n² [K : ℚ]`. -/
theorem integrable_height_rpow_neg [OpensMeasurableSpace G] (hφ : Surjective φ)
    (hfc : Continuous f) (hf : IsInducing fun x w ↦ infinitePlaceProjection (𝓞 K) K H w (f x))
    {s : ℝ} (hs : 2 * (n ^ 2 * finrank ℚ K) < s) :
    Integrable (fun x ↦ height φ (f x) ^ (-s)) μ := by
  obtain ⟨C, hC, h⟩ := exists_measure_setOf_height_le_le (μ := μ) hφ hf
  exact integrable_rpow_neg_of_measure_le_rpow ((continuous_height φ).comp hfc).aemeasurable
    (.of_forall fun x ↦ one_le_height φ (f x)) (hs.trans_le' (by positivity)) hs hC h

/-- The height of a closed immersion has an integrable negative power for every left-invariant,
locally finite measure on a topological group which maps continuously to the adelic points such that
the infinite components induce its topology. -/
theorem hasIntegrableInvPow_groupHeight_comp [OpensMeasurableSpace G] (hφ : Surjective φ)
    (hfc : Continuous f) (hf : IsInducing fun x w ↦ infinitePlaceProjection (𝓞 K) K H w (f x)) :
    ((groupHeight φ).comp f hfc).HasIntegrableInvPow μ :=
  GroupHeight.hasIntegrableInvPow_iff_exists_rpow.2 ⟨2 * (n ^ 2 * finrank ℚ K) + 1, by
    simpa using integrable_height_rpow_neg (μ := μ) hφ hfc hf (lt_add_one _)⟩

end ClosedImmersion

namespace AutomorphicData

universe u

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  (d : AutomorphicData K H)

/-- **The height is summable over the rational points**: the sum `∑ H(γ)⁻ᴺ` over `γ ∈ G(K)`
converges for some `N`, because the number of rational points of height at most `T` is bounded by a
power of `T`. -/
theorem hasIntegrableInvPow_groupHeight_comp_rationalSubgroupOfInfinitePlacesFinite
    [MeasurableSpace (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)]
    [BorelSpace (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)] :
    (d.groupHeight.comp (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H).subtype
      (Subgroup.continuous_subtype _)).HasIntegrableInvPow Measure.count := by
  have := d.integralModel.finiteType
  obtain ⟨C, N, hC⟩ := exists_ncard_setOf_height_diagonal_le d.embedding.surjective
  refine GroupHeight.hasIntegrableInvPow_iff_exists_measure_le.2
    ⟨N, ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun T hT ↦ ?_⟩
  have hfin := finite_setOf_height_diagonal_le d.embedding.surjective T
  let j : WithConv (H →ₐ[K] K) → rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H := fun x ↦
    ⟨_, infinitePlacesFiniteContinuousMulEquiv_diagonal_mem x⟩
  have hsub : {γ | d.groupHeight.comp (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H).subtype
      (Subgroup.continuous_subtype _) γ ≤ T} ⊆
        j '' {x | AdelicPoints.height d.embedding.coord (diagonal (𝓞 K) K H x) ≤ T} := by
    rintro ⟨γ, hγ⟩ hγT
    rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite] at hγ
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hγ
    refine ⟨x, ?_, rfl⟩
    rwa [Set.mem_ofPred_eq, GroupHeight.comp_apply, Subgroup.subtype_apply, coe_groupHeight,
      height_infinitePlacesFiniteContinuousMulEquiv] at hγT
  calc _ ≤ (Measure.count (j '' {x | AdelicPoints.height d.embedding.coord
          (diagonal (𝓞 K) K H x) ≤ T}) : ℝ≥0∞) := measure_mono hsub
    _ ≤ ENNReal.ofReal (C * T ^ N) := by
        rw [Measure.count_apply_finite' (hfin.image j) (isOpen_discrete _).measurableSet,
          ← Set.ncard_eq_toFinset_card _ (hfin.image j), ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal
          ((Nat.cast_le.2 (Set.ncard_image_le hfin)).trans (hC T hT))
    _ = _ := by rw [Real.rpow_natCast, mul_comm, ENNReal.ofReal_mul (by positivity)]

private theorem isInducing_infinitePlacesEmbed :
    IsInducing fun (x : ∀ w, InfiniteLocalPoints K H w) w ↦
      infinitePlaceProjection (𝓞 K) K H w (infinitePlacesEmbed (𝓞 K) K H x) := by
  simp only [infinitePlaceProjection_infinitePlacesEmbed]
  exact IsInducing.id

variable [MeasurableSpace (∀ w, InfiniteLocalPoints K H w)]
  [BorelSpace (∀ w, InfiniteLocalPoints K H w)] {μ : Measure (∀ w, InfiniteLocalPoints K H w)}
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]

/-- **Polynomial volume growth on the archimedean points.** Let `n` be the dimension of the matrix
embedding of the automorphic data. For a left Haar measure on `G_∞ = ∏_w G(K_w)`, the volume of the
set of points of height at most `T` is `O(T ^ (2 n² [K : ℚ]))` for `T ≥ 1`. -/
theorem exists_measure_setOf_height_le_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ T : ℝ, 1 ≤ T → μ {x | d.height (x, 1) ≤ T} ≤
      ENNReal.ofReal (T ^ (2 * (d.embedding.dim ^ 2 * finrank ℚ K) : ℝ)) * C := by
  simpa only [infinitePlacesEmbed_apply, ← height_def] using
    AdelicPoints.exists_measure_setOf_height_le_le (μ := μ) (f := infinitePlacesEmbed (𝓞 K) K H)
      d.embedding.surjective isInducing_infinitePlacesEmbed

/-- **Negative powers of the height are integrable on the archimedean points.** Let `n` be the
dimension of the matrix embedding of the automorphic data. For a left Haar measure on
`G_∞ = ∏_w G(K_w)`, the power `H ^ (-s)` of the height is integrable for every
`s > 2 n² [K : ℚ]`. -/
theorem integrable_height_rpow_neg {s : ℝ}
    (hs : 2 * (d.embedding.dim ^ 2 * finrank ℚ K) < s) :
    Integrable (fun x : ∀ w, InfiniteLocalPoints K H w ↦ d.height (x, 1) ^ (-s)) μ := by
  simpa only [infinitePlacesEmbed_apply, ← height_def] using
    AdelicPoints.integrable_height_rpow_neg (μ := μ) (f := infinitePlacesEmbed (𝓞 K) K H)
      d.embedding.surjective continuous_infinitePlacesEmbed isInducing_infinitePlacesEmbed hs

/-- The height of the automorphic data has an integrable negative power on the archimedean points,
for every left Haar measure. -/
theorem hasIntegrableInvPow_restrictFst_groupHeight :
    d.groupHeight.restrictFst.HasIntegrableInvPow μ :=
  GroupHeight.hasIntegrableInvPow_iff_exists_rpow.2 ⟨2 * (d.embedding.dim ^ 2 * finrank ℚ K) + 1, by
    simpa using d.integrable_height_rpow_neg (μ := μ) (lt_add_one _)⟩

/-- **Negative powers of the height are integrable on the adelic points with compact finite
support.** For a left Haar measure `μ` on `G_∞ = ∏_w G(K_w)`, a measure `ν` on `G(𝔸_{K,f})` which is
finite on compact sets, and a compact set `S` of finite adelic points, `H ^ (-s)` is
integrable on `G_∞ × S` for every `s > 2 n² [K : ℚ]`, with `n` the dimension of the matrix
embedding. The bound for `s` does not depend on `S`. -/
theorem integrableOn_height_rpow_neg_univ_prod [MeasurableSpace (FiniteAdelicPoints (𝓞 K) K H)]
    [OpensMeasurableSpace (FiniteAdelicPoints (𝓞 K) K H)]
    {ν : Measure (FiniteAdelicPoints (𝓞 K) K H)} [IsFiniteMeasureOnCompacts ν] {s : ℝ}
    (hs : 2 * (d.embedding.dim ^ 2 * finrank ℚ K) < s) {S : Set (FiniteAdelicPoints (𝓞 K) K H)}
    (hS : IsCompact S) :
    IntegrableOn (fun p ↦ d.height p ^ (-s)) (Set.univ ×ˢ S) (μ.prod ν) := by
  have := d.integralModel.finiteType
  have : SecondCountableTopology (∀ w, InfiniteLocalPoints K H w) := inferInstance
  simpa using GroupHeight.integrableOn_univ_prod_rpow_neg (K := d.groupHeight) (ν := ν)
    (by simpa using d.integrable_height_rpow_neg (μ := μ) hs) hS

end AutomorphicData

end TauCeti.AdelicPoints
