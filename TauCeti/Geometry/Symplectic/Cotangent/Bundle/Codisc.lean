/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cotangent
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.VectorBundle.Affine
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# The unit codisc and cosphere bundles of a Riemannian manifold

A Riemannian metric `g` on a manifold `M` measures covectors, and so singles out two subsets of the
cotangent bundle `T*M = TauCeti.CotangentBundle I M`:

* the **unit codisc bundle** `D*M = {z | ‖z.2‖ ≤ 1}` (`TauCeti.CotangentBundle.codiscBundle`);
* the **unit cosphere bundle** `S*M = {z | ‖z.2‖ = 1}` (`TauCeti.CotangentBundle.cosphereBundle`).

Here `‖p‖` is the norm of a covector for `g`, the operator norm for the metric norm on the tangent
space. With the canonical symplectic form of `T*M` and the Liouville form `-λ`, the codisc bundle
of a compact manifold is the standard example of a Liouville domain, and these are the sets on
which the symplectic capacities of cotangent bundles are computed. This file establishes their
point-set and smooth structure.

Both sets are closed, and their parts over a compact subset of `M` are compact
(`TauCeti.CotangentBundle.isCompact_codiscBundle_inter_preimage_proj`; more generally, so are the
covectors of norm at most `C` over a compact set,
`TauCeti.CotangentBundle.isCompact_setOf_norm_snd_le_inter_preimage_proj`), by
`IsCompact.norm_le_bundle_of_continuous`: near each point the bundle coordinates of a covector are
bounded by a multiple of its norm, since the inverse tangent trivialization is locally bounded. In
particular both are compact when `M` is compact (`TauCeti.CotangentBundle.isCompact_codiscBundle`).
Conversely `D*M` contains the zero section, which projects onto `M`, so `D*M` is compact exactly
when `M` is (`TauCeti.CotangentBundle.isCompact_codiscBundle_iff`).

Let `ρ : M → N` have invertible differentials preserving the norms of tangent vectors, for
instance a covering map with the lifted metric. Its cotangent map `ρ̂ : T*M → T*N`,
`(x, p) ↦ (ρ x, p ∘ (dρ_x)⁻¹)` (`TauCeti.CotangentBundle.cotangentMap`), preserves the norms of
covectors (`TauCeti.CotangentBundle.norm_cotangentMap_snd`), so `D*M` is the preimage of `D*N`
(`TauCeti.CotangentBundle.preimage_cotangentMap_codiscBundle`). A compact set of covectors of `N`
lies over a compact set and has bounded norm, so if preimages under `ρ` of compact sets lie in
compact sets then the same holds for `ρ̂`
(`TauCeti.CotangentBundle.tendsto_cotangentMap_cocompact`).

Since every nonzero value is a regular value of the norm of covectors
(`TauCeti.CotangentBundle.isRegularValue_norm_snd`), `S*M` is a regular level. For a smooth metric
on a boundaryless manifold, it carries the atlas `TauCeti.regularLevelChartedSpace` of
regular levels, for which it is a smooth manifold of dimension `dim T*M - 1`
(`TauCeti.CotangentBundle.instIsManifoldCosphereBundle`) and a smoothly embedded hypersurface of
`T*M` (`TauCeti.CotangentBundle.isSmoothEmbedding_coe_cosphereBundle`) whose tangent spaces are
the kernels of the differential of the norm
(`TauCeti.CotangentBundle.range_mfderiv_coe_cosphereBundle`).

Dividing a nonzero covector by its norm (`TauCeti.CotangentBundle.normalize`) lands in `S*M`, and
normalizing a smooth family of nonzero covectors gives a smooth map into `T*M`
(`TauCeti.CotangentBundle.contMDiff_normalize`), and into `S*M`
(`TauCeti.CotangentBundle.contMDiff_normalize_cosphereBundle`).

For a continuous one-form `σ` and `0 < c` with `‖σ‖ + c ≤ 1`, the fibrewise affine map
`z ↦ c • z + σ` carries `D*M` homeomorphically onto the codisc bundle `{‖p - σ‖ ≤ c}` of radius
`c` centred at `σ`, a subset of `D*M` (`TauCeti.CotangentBundle.centeredCodiscMap`,
`TauCeti.CotangentBundle.image_range_centeredCodiscMap`), and the interior of `D*M` by an open
embedding into itself onto `{‖p - σ‖ < c}`
(`TauCeti.CotangentBundle.isOpenEmbedding_centeredOpenCodiscMap`,
`TauCeti.CotangentBundle.image_range_centeredOpenCodiscMap`). It sends
the zero section to the graph of `σ`. When `c < ‖σ‖` everywhere, the centred codisc bundle misses
the zero section (`TauCeti.CotangentBundle.snd_centeredCodiscMap_ne_zero`). Such domains around
the graph of a one-form are among those to which the cotangent criterion of Barraud, Damian,
Humilière and Oancea (their Proposition 5.9) applies, including domains missing the zero section
(their Proposition 5.13).

## Main definitions

* `TauCeti.CotangentBundle.codiscBundle`: the unit codisc bundle `D*M`.
* `TauCeti.CotangentBundle.cosphereBundle`: the unit cosphere bundle `S*M`.
* `TauCeti.CotangentBundle.normalize`: the covector of norm one on the ray of a covector.
* `TauCeti.CotangentBundle.openCodiscBundle`: the open unit codisc bundle `{‖p‖ < 1}`.
* `TauCeti.CotangentBundle.centeredCodiscMap`: the map `z ↦ c • z + σ` from `D*M` onto the codisc
  bundle of radius `c` centred at a one-form `σ`, and
  `TauCeti.CotangentBundle.centeredOpenCodiscMap`, its restriction to the interior.

## Main results

* `TauCeti.CotangentBundle.isClosed_codiscBundle`,
  `TauCeti.CotangentBundle.isCompact_codiscBundle_inter_preimage_proj` and
  `TauCeti.CotangentBundle.isCompact_codiscBundle`: `D*M` is closed, compact over every compact
  subset of `M`, and compact over a compact manifold; similarly for `S*M`.
* `TauCeti.CotangentBundle.isCompact_codiscBundle_iff`: `D*M` is compact exactly when `M` is.
* `TauCeti.CotangentBundle.preimage_cotangentMap_codiscBundle`: the cotangent map of a local
  isometry pulls `D*N` back to `D*M`.
* `TauCeti.CotangentBundle.tendsto_cotangentMap_cocompact`: the cotangent map of a cocompact local
  isometry is cocompact.
* `TauCeti.CotangentBundle.range_inclusion_openCodiscBundle`: the open unit codisc bundle is the
  complement of `S*M` in `D*M`.
* `TauCeti.CotangentBundle.image_range_centeredCodiscMap`: the image of the centred codisc map is
  `{‖p - σ‖ ≤ c}`.
* `TauCeti.CotangentBundle.image_range_centeredOpenCodiscMap`: the image of its restriction to the
  interior is `{‖p - σ‖ < c}`.
* `TauCeti.CotangentBundle.snd_centeredCodiscMap_ne_zero`: it misses the zero section when
  `c < ‖σ‖`.
* `TauCeti.CotangentBundle.instIsManifoldCosphereBundle`: `S*M` is a smooth manifold.
* `TauCeti.CotangentBundle.isSmoothEmbedding_coe_cosphereBundle`: its inclusion into `T*M` is a
  smooth embedding.
* `TauCeti.CotangentBundle.contMDiff_normalize`,
  `TauCeti.CotangentBundle.contMDiff_normalize_cosphereBundle`: normalizing a smooth family of
  nonzero covectors is smooth, into `T*M` and into `S*M`.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2 and Chapter 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2, Proposition 5.9 and
  Proposition 5.13.
-/

public section

noncomputable section

open Bundle Set Filter Riemannian.Tensor
open Manifold
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The **unit codisc bundle** `D*M` of a Riemannian manifold: the covectors of norm at most one. -/
def codiscBundle : Set (CotangentBundle I M) :=
  {z | ‖z.snd‖ ≤ 1}

variable (I M) in
/-- The **unit cosphere bundle** `S*M` of a Riemannian manifold: the covectors of norm one. Its
body is exposed because the manifold structure on `S*M` is that of the regular level
`{z // ‖z.2‖ = 1}`, read through this definition. -/
@[expose] def cosphereBundle : Set (CotangentBundle I M) :=
  {z | ‖z.snd‖ = 1}

@[simp]
theorem mem_codiscBundle {z : CotangentBundle I M} : z ∈ codiscBundle I M ↔ ‖z.snd‖ ≤ 1 :=
  Iff.rfl

@[simp]
theorem mem_cosphereBundle {z : CotangentBundle I M} : z ∈ cosphereBundle I M ↔ ‖z.snd‖ = 1 :=
  Iff.rfl

theorem cosphereBundle_subset_codiscBundle : cosphereBundle I M ⊆ codiscBundle I M :=
  fun _ hz ↦ hz.le

/-- A covector of the unit cosphere bundle is not zero. -/
theorem snd_ne_zero_of_mem_cosphereBundle {z : CotangentBundle I M}
    (hz : z ∈ cosphereBundle I M) : z.snd ≠ 0 := fun h ↦ by
  rw [mem_cosphereBundle, h, (ContinuousLinearMap.opNorm_zero_iff _).2 rfl] at hz
  exact zero_ne_one hz

/-! ### Normalization of covectors -/

/-- The covector of norm one on the ray of a covector `q`, over the same base point
(`NormedSpace.normalize` on fibres). -/
def normalize (q : CotangentBundle I M) : CotangentBundle I M :=
  TotalSpace.mk' (E →L[ℝ] ℝ) q.proj (NormedSpace.normalize q.snd)

@[simp]
theorem proj_normalize (q : CotangentBundle I M) : (normalize q).proj = q.proj :=
  (rfl)

@[simp]
theorem snd_normalize (q : CotangentBundle I M) : (normalize q).snd = NormedSpace.normalize q.snd :=
  (rfl)

/-- Normalization divides a covector by its norm (the definition of `NormedSpace.normalize`). -/
theorem normalize_eq_mk_smul (q : CotangentBundle I M) :
    normalize q = TotalSpace.mk' (E →L[ℝ] ℝ) q.proj (‖q.snd‖⁻¹ • q.snd) := by
  rw [normalize, NormedSpace.normalize]

/-- The normalization of a covector other than zero has norm one. -/
theorem norm_snd_normalize {q : CotangentBundle I M} (hq : q.snd ≠ 0) : ‖(normalize q).snd‖ = 1 :=
  NormedSpace.norm_normalize (V := TangentSpace I q.proj →L[ℝ] ℝ) hq

/-- The normalization of a covector other than zero lies in the unit cosphere bundle. -/
theorem normalize_mem_cosphereBundle {q : CotangentBundle I M} (hq : q.snd ≠ 0) :
    normalize q ∈ cosphereBundle I M :=
  norm_snd_normalize hq

/-- Normalization only depends on the ray of a covector. -/
theorem normalize_mk_smul_of_pos (q : CotangentBundle I M) {c : ℝ} (hc : 0 < c) :
    normalize (TotalSpace.mk' (E →L[ℝ] ℝ) q.proj (c • q.snd)) = normalize q := by
  simp only [normalize, NormedSpace.normalize_smul_of_pos hc]

/-- A covector of norm one is its own normalization. -/
theorem normalize_eq_self_of_norm_eq_one {q : CotangentBundle I M} (hq : ‖q.snd‖ = 1) :
    normalize q = q := by
  rw [normalize, NormedSpace.normalize_eq_self_of_norm_eq_one hq]

/-- A covector is its norm times its normalization. The covector is written as the anonymous
constructor, the form in which the flow `p ↦ e^t p` of the radial field returns it
(`TauCeti.flowOf_vectorBundleEulerField`). -/
theorem mk_norm_smul_normalize (q : CotangentBundle I M) :
    (⟨(normalize q).proj, ‖q.snd‖ • (normalize q).snd⟩ : CotangentBundle I M) = q :=
  CotangentBundle.ext (proj_normalize q) fun v ↦ by
    simp only [snd_normalize]
    exact congrArg (· v) (NormedSpace.norm_smul_normalize (V := TangentSpace I q.proj →L[ℝ] ℝ)
      q.snd)

/-- **Covectors of every norm.** On a nonempty manifold of positive dimension there is a covector
of every norm `c ≥ 0`: a nonzero covector, normalized and scaled by `c`. -/
theorem exists_norm_snd_eq [Nonempty M] [Nontrivial E] {c : ℝ} (hc : 0 ≤ c) :
    ∃ z : CotangentBundle I M, ‖z.snd‖ = c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  set z₀ : CotangentBundle I M := ⟨Classical.arbitrary M, g⟩
  -- The covector `z₀.snd` is `g` by definition of `z₀`, and `g v = ‖v‖ ≠ 0`.
  have hz₀ : z₀.snd ≠ 0 := fun h ↦ by
    rw [show g = 0 from h, zero_apply] at hg
    exact hv (norm_eq_zero.1 (RCLike.ofReal_eq_zero.1 hg.symm))
  refine ⟨⟨(normalize z₀).proj, c • (normalize z₀).snd⟩, ?_⟩
  rw [norm_smul_snd, Real.norm_of_nonneg hc, norm_snd_normalize hz₀, mul_one]

/-! ### Codisc bundles centred at a one-form -/

section Centered

variable [IsManifold I 1 M] {σ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
  (hσ : Continuous fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (σ x) : CotangentBundle I M))
  {c : ℝ} (hc : 0 < c) (hσc : ∀ x, ‖σ x‖ + c ≤ 1)

/-- The covector `c • z + σ` has norm at most `c * ‖z‖ + ‖σ‖`. -/
private theorem norm_snd_affineHomeomorph_le (z : CotangentBundle I M) :
    ‖(VectorBundle.affineHomeomorph c hc.ne' σ hσ z).snd‖ ≤ c * ‖z.snd‖ + ‖σ z.proj‖ := by
  rw [VectorBundle.affineHomeomorph_apply]
  calc ‖c • z.snd + σ z.proj‖ ≤ ‖c • z.snd‖ + ‖σ z.proj‖ :=
        norm_add_le (E := TangentSpace I z.proj →L[ℝ] ℝ) _ _
    _ = c * ‖z.snd‖ + ‖σ z.proj‖ := by rw [norm_smul_snd c z, Real.norm_of_nonneg hc.le]

/-- The covector `c • z + σ` lies at distance `c * ‖z‖` from `σ`. -/
private theorem norm_snd_affineHomeomorph_sub (z : CotangentBundle I M) :
    ‖(VectorBundle.affineHomeomorph c hc.ne' σ hσ z).snd -
        σ (VectorBundle.affineHomeomorph c hc.ne' σ hσ z).proj‖ = c * ‖z.snd‖ := by
  rw [VectorBundle.affineHomeomorph_apply]
  dsimp only
  rw [add_sub_cancel_right, norm_smul_snd c z, Real.norm_of_nonneg hc.le]

/-- The preimage `c⁻¹ • (z - σ)` of a covector `z` has norm `c⁻¹ * ‖z - σ‖`. -/
private theorem norm_snd_affineHomeomorph_symm (z : CotangentBundle I M) :
    ‖((VectorBundle.affineHomeomorph c hc.ne' σ hσ).symm z).snd‖ = c⁻¹ * ‖z.snd - σ z.proj‖ := by
  rw [VectorBundle.affineHomeomorph_symm_apply]
  dsimp only
  rw [norm_smul_snd c⁻¹ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj (z.snd - σ z.proj)), norm_inv,
    Real.norm_of_nonneg hc.le]

include hσc in
private theorem mapsTo_codiscBundle :
    MapsTo (VectorBundle.affineHomeomorph c hc.ne' σ hσ) (codiscBundle I M)
      (codiscBundle I M) := fun z hz ↦ by
  rw [mem_codiscBundle] at hz ⊢
  nlinarith [norm_snd_affineHomeomorph_le hσ hc z, hσc z.proj]

/-- **The codisc bundle of radius `c` centred at a one-form `σ`**, as the image of the unit codisc
bundle `D*M` under `z ↦ c • z + σ`. For `0 < c` and `‖σ‖ + c ≤ 1` it maps `D*M` homeomorphically
onto `{‖p - σ‖ ≤ c}` (`TauCeti.CotangentBundle.image_range_centeredCodiscMap`) inside `D*M`, and
the zero section onto the graph of `σ`
(`TauCeti.CotangentBundle.coe_centeredCodiscMap_of_snd_eq_zero`). -/
def centeredCodiscMap : C(codiscBundle I M, codiscBundle I M) :=
  ⟨(mapsTo_codiscBundle hσ hc hσc).restrict _ _ _,
    (VectorBundle.affineHomeomorph c hc.ne' σ hσ).continuous.restrict _⟩

/-- The centred codisc map is the restriction of the affine homeomorphism `z ↦ c • z + σ` of
`T*M`. -/
private theorem coe_centeredCodiscMap (z : codiscBundle I M) :
    (centeredCodiscMap hσ hc hσc z : CotangentBundle I M) =
      VectorBundle.affineHomeomorph c hc.ne' σ hσ z.val :=
  (rfl)

/-- The centred codisc map is `z ↦ c • z + σ`. -/
@[simp]
theorem coe_centeredCodiscMap_apply (z : codiscBundle I M) :
    (centeredCodiscMap hσ hc hσc z : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) z.val.proj (c • z.val.snd + σ z.val.proj) := by
  rw [coe_centeredCodiscMap, VectorBundle.affineHomeomorph_apply]

/-- The centred codisc map covers the identity of `M`. -/
theorem proj_centeredCodiscMap (z : codiscBundle I M) :
    (centeredCodiscMap hσ hc hσc z : CotangentBundle I M).proj = z.val.proj := by
  rw [coe_centeredCodiscMap_apply]

/-- The centred codisc map is injective. -/
theorem injective_centeredCodiscMap : Function.Injective (centeredCodiscMap hσ hc hσc) := by
  intro z w h
  have h' := congrArg Subtype.val h
  rw [coe_centeredCodiscMap, coe_centeredCodiscMap] at h'
  exact Subtype.ext ((VectorBundle.affineHomeomorph c hc.ne' σ hσ).injective h')

/-- The centred codisc map sends the zero section to the graph of `σ`. -/
theorem coe_centeredCodiscMap_of_snd_eq_zero {z : codiscBundle I M} (hz : z.val.snd = 0) :
    (centeredCodiscMap hσ hc hσc z : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) z.val.proj (σ z.val.proj) := by
  rw [coe_centeredCodiscMap_apply, hz, smul_zero, zero_add]

/-- **The image of the centred codisc map** is the codisc bundle `{‖p - σ‖ ≤ c}` of radius `c`
centred at `σ`. -/
theorem image_range_centeredCodiscMap :
    Subtype.val '' range (centeredCodiscMap hσ hc hσc) =
      {z : CotangentBundle I M | ‖z.snd - σ z.proj‖ ≤ c} := by
  ext z
  simp only [mem_image, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [coe_centeredCodiscMap]
    exact (norm_snd_affineHomeomorph_sub hσ hc w.val).trans_le
      (mul_le_of_le_one_right hc.le (mem_codiscBundle.1 w.property))
  · intro hz
    -- The preimage is `c⁻¹ • (z - σ)`, of norm `c⁻¹ * ‖z - σ‖ ≤ 1`.
    refine ⟨_, ⟨⟨(VectorBundle.affineHomeomorph c hc.ne' σ hσ).symm z, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_codiscBundle, norm_snd_affineHomeomorph_symm hσ hc]
      exact inv_mul_le_one_of_le₀ hz hc.le
    · rw [coe_centeredCodiscMap]
      exact (VectorBundle.affineHomeomorph c hc.ne' σ hσ).apply_symm_apply z

/-- **The centred codisc bundle misses the zero section** when `σ` is longer than the radius
everywhere: if `c < ‖σ x‖` for every `x`, no covector `c • z + σ` with `z ∈ D*M` vanishes. -/
theorem snd_centeredCodiscMap_ne_zero (hσc' : ∀ x, c < ‖σ x‖) (z : codiscBundle I M) :
    (centeredCodiscMap hσ hc hσc z : CotangentBundle I M).snd ≠ 0 := by
  intro h
  rw [coe_centeredCodiscMap] at h
  -- The covector `0 = c • z + σ` lies at distance `‖σ‖` from `σ`, and at distance `c * ‖z‖ ≤ c`.
  have hle : ‖σ z.val.proj‖ ≤ c := by
    have hz := norm_snd_affineHomeomorph_sub hσ hc z.val
    rw [h, zero_sub, VectorBundle.affineHomeomorph_apply,
      norm_neg (E := TangentSpace I z.val.proj →L[ℝ] ℝ)] at hz
    exact hz.trans_le (mul_le_of_le_one_right hc.le (mem_codiscBundle.1 z.property))
  exact (hle.trans_lt (hσc' z.val.proj)).false

end Centered

variable [FiniteDimensional ℝ E]

section Topology

variable [IsManifold I 1 M] [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The **open unit codisc bundle** `{‖p‖ < 1}` of a Riemannian manifold, the interior of the unit
codisc bundle `D*M`. -/
def openCodiscBundle : TopologicalSpace.Opens (CotangentBundle I M) :=
  ⟨{z | ‖z.snd‖ < 1}, isOpen_lt continuous_norm_snd continuous_const⟩

@[simp]
theorem mem_openCodiscBundle {z : CotangentBundle I M} :
    z ∈ openCodiscBundle I M ↔ ‖z.snd‖ < 1 :=
  Iff.rfl

theorem openCodiscBundle_subset_codiscBundle :
    (openCodiscBundle I M : Set (CotangentBundle I M)) ⊆ codiscBundle I M :=
  fun _ hz ↦ mem_codiscBundle.2 (mem_openCodiscBundle.1 hz).le

/-- The inclusion of the open unit codisc bundle into the unit codisc bundle is an open
embedding. -/
theorem isOpenEmbedding_inclusion_openCodiscBundle :
    Topology.IsOpenEmbedding (inclusion (openCodiscBundle_subset_codiscBundle (I := I) (M := M))) :=
  .inclusion _ ((openCodiscBundle I M).isOpen.preimage continuous_subtypeVal)

/-- **The open unit codisc bundle is the complement of the cosphere bundle in the codisc
bundle.** -/
theorem range_inclusion_openCodiscBundle :
    range (inclusion (openCodiscBundle_subset_codiscBundle (I := I) (M := M))) =
      (range (inclusion (cosphereBundle_subset_codiscBundle (I := I) (M := M))))ᶜ := by
  ext ⟨z, hz⟩
  simp only [range_inclusion, mem_ofPred_eq, mem_compl_iff, SetLike.mem_coe, mem_openCodiscBundle,
    mem_cosphereBundle]
  exact (mem_codiscBundle.1 hz).lt_iff_ne

theorem isClosed_codiscBundle : IsClosed (codiscBundle I M) :=
  isClosed_le continuous_norm_snd continuous_const

theorem isClosed_cosphereBundle : IsClosed (cosphereBundle I M) :=
  isClosed_eq continuous_norm_snd continuous_const

/-- **Bounded covectors over a compact set form a compact set.** The covectors of norm at most `C`
lying over a compact subset of a Riemannian manifold form a compact subset of `T*M`. -/
theorem isCompact_setOf_norm_snd_le_inter_preimage_proj {K : Set M} (hK : IsCompact K) (C : ℝ) :
    IsCompact ({z : CotangentBundle I M | ‖z.snd‖ ≤ C} ∩
      π (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ⁻¹' K) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  convert hK.norm_le_bundle_of_continuous (F := E →L[ℝ] ℝ)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) continuous_norm_snd (fun x ↦ ?_) C using 1
  · ext; simp [and_comm]
  · exact (isContinuousFiberNorm_norm E
      (fun x : M ↦ TangentSpace I x)).exists_eventually_norm_continuousLinearMapAt_hom_le
        (E₂ := Trivial M ℝ) (isContinuousFiberNorm_trivial M ℝ) x

/-- **The unit codisc bundle over a compact set is compact.** The covectors of norm at most one
lying over a compact subset of a Riemannian manifold form a compact subset of `T*M`. -/
theorem isCompact_codiscBundle_inter_preimage_proj {K : Set M} (hK : IsCompact K) :
    IsCompact (codiscBundle I M ∩ π (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ⁻¹' K) :=
  isCompact_setOf_norm_snd_le_inter_preimage_proj hK 1

/-- The unit cosphere bundle over a compact subset of a Riemannian manifold is compact. -/
theorem isCompact_cosphereBundle_inter_preimage_proj {K : Set M} (hK : IsCompact K) :
    IsCompact (cosphereBundle I M ∩
      π (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ⁻¹' K) := by
  have := (isCompact_codiscBundle_inter_preimage_proj (I := I) hK).inter_right
    (isClosed_cosphereBundle (I := I))
  rwa [inter_right_comm, inter_eq_right.2 cosphereBundle_subset_codiscBundle] at this

/-- **The unit codisc bundle of a compact Riemannian manifold is compact.** -/
theorem isCompact_codiscBundle [CompactSpace M] : IsCompact (codiscBundle I M) := by
  simpa using isCompact_codiscBundle_inter_preimage_proj (I := I) (isCompact_univ (X := M))

/-- **The unit codisc bundle is compact exactly when the manifold is.** It contains the zero
section, which projects onto `M`, so `M` is compact when `D*M` is. -/
theorem isCompact_codiscBundle_iff : IsCompact (codiscBundle I M) ↔ CompactSpace M := by
  refine ⟨fun h ↦ ⟨?_⟩, fun _ ↦ isCompact_codiscBundle⟩
  -- Every point of `M` is the projection of its zero covector, which lies in `D*M`.
  refine (h.image (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))).of_isClosed_subset isClosed_univ fun x _ ↦
      ⟨⟨x, 0⟩, ?_, rfl⟩
  rw [mem_codiscBundle, (ContinuousLinearMap.opNorm_zero_iff _).2 rfl]
  exact zero_le_one

/-- The unit cosphere bundle of a compact Riemannian manifold is compact. -/
theorem isCompact_cosphereBundle [CompactSpace M] : IsCompact (cosphereBundle I M) := by
  simpa using isCompact_cosphereBundle_inter_preimage_proj (I := I) (isCompact_univ (X := M))

instance [CompactSpace M] : CompactSpace (codiscBundle I M) :=
  isCompact_iff_compactSpace.1 isCompact_codiscBundle

instance [CompactSpace M] : CompactSpace (cosphereBundle I M) :=
  isCompact_iff_compactSpace.1 isCompact_cosphereBundle

/-- **Room for a codisc bundle around a one-form without zeros.** On a compact manifold, a
continuous one-form `σ` without zeros has a positive multiple `r • σ` and a radius `c > 0` with
`‖r • σ‖ + c ≤ 1` and `c < ‖r • σ‖` everywhere. So the codisc bundle of radius `c` centred at
`r • σ` (`TauCeti.CotangentBundle.centeredCodiscMap`) lies in `D*M` and misses the zero section
(`TauCeti.CotangentBundle.snd_centeredCodiscMap_ne_zero`). -/
theorem exists_pos_forall_norm_smul_add_le_one_and_lt [CompactSpace M]
    {σ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
    (hσ : Continuous fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (σ x) : CotangentBundle I M))
    (hσ0 : ∀ x, σ x ≠ 0) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ x, ‖r • σ x‖ + c ≤ 1 ∧ c < ‖r • σ x‖ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, 1, one_pos, one_pos, isEmptyElim⟩
  -- Scale by `1 / (2 max ‖σ‖)` and take the radius `min ‖σ‖ / (4 max ‖σ‖)`.
  have hf : Continuous fun x ↦ ‖σ x‖ := continuous_norm_snd.comp hσ
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  have hm : 0 < ‖σ x₀‖ := (norm_nonneg _).lt_of_ne fun h ↦
    hσ0 x₀ ((ContinuousLinearMap.opNorm_zero_iff _).1 h.symm)
  have hmA : ‖σ x₀‖ ≤ ‖σ x₁‖ := hx₁ (mem_univ x₀)
  have hA : 0 < ‖σ x₁‖ := hm.trans_le hmA
  refine ⟨1 / (2 * ‖σ x₁‖), ‖σ x₀‖ / (4 * ‖σ x₁‖), by positivity, by positivity, fun x ↦ ?_⟩
  have hlo : ‖σ x₀‖ ≤ ‖σ x‖ := hx₀ (mem_univ x)
  have hhi : ‖σ x‖ ≤ ‖σ x₁‖ := hx₁ (mem_univ x)
  rw [norm_smul_snd _ (TotalSpace.mk' (E →L[ℝ] ℝ) x (σ x)), Real.norm_of_nonneg (by positivity)]
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

end Topology

/-! ### Cotangent maps of local isometries -/

section CotangentMap

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {ρ : M → N}

omit [FiniteDimensional ℝ E] in
/-- **Cotangent maps of local isometries preserve the norms of covectors.** If the differential of
`ρ` at `x` is invertible and preserves the norms of tangent vectors, then the cotangent map of `ρ`
sends a covector at `x` to a covector of the same norm. -/
theorem norm_cotangentMap_snd {z : CotangentBundle I M}
    (hd : (mfderiv I J ρ z.proj).IsInvertible)
    (hρ : ∀ v : TangentSpace I z.proj, ‖mfderiv I J ρ z.proj v‖ = ‖v‖) :
    ‖(cotangentMap I J ρ z).snd‖ = ‖z.snd‖ := by
  -- The differential is a linear isometry, so it preserves inner products, and pulling the image
  -- covector back along it recovers `z.snd`.
  let e : TangentSpace I z.proj →ₗᵢ[ℝ] TangentSpace J (ρ z.proj) :=
    ⟨(mfderiv I J ρ z.proj : _ →ₗ[ℝ] _), hρ⟩
  refine (norm_comp_mfderiv_of_isInvertible (proj_cotangentMap ρ z).symm hd e.inner_map_map
    _).symm.trans (congrArg _ ?_)
  ext v
  exact cotangentMap_snd_apply_mfderiv hd v

omit [FiniteDimensional ℝ E] in
/-- **The unit codisc bundle is the preimage of the unit codisc bundle under the cotangent map of
a local isometry.** If every differential of `ρ` is invertible and preserves the norms of tangent
vectors, then a covector of `M` has norm at most one exactly when its image under the cotangent
map of `ρ` has. -/
theorem preimage_cotangentMap_codiscBundle (hd : ∀ x, (mfderiv I J ρ x).IsInvertible)
    (hρ : ∀ x (v : TangentSpace I x), ‖mfderiv I J ρ x v‖ = ‖v‖) :
    cotangentMap I J ρ ⁻¹' codiscBundle J N = codiscBundle I M := by
  ext z
  simp [norm_cotangentMap_snd (hd z.proj) (hρ z.proj)]

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y)]

/-- **Cotangent maps of cocompact local isometries are cocompact.** If every differential of `ρ`
is invertible and preserves the norms of tangent vectors, and preimages under `ρ` of compact sets
lie in compact sets, then the same holds for the cotangent map of `ρ`: a compact set of covectors
of `N` lies over a compact set and has bounded norm, and so has its preimage. -/
theorem tendsto_cotangentMap_cocompact (hd : ∀ x, (mfderiv I J ρ x).IsInvertible)
    (hρ : ∀ x (v : TangentSpace I x), ‖mfderiv I J ρ x v‖ = ‖v‖)
    (hcpt : Tendsto ρ (cocompact M) (cocompact N)) :
    Tendsto (cotangentMap I J ρ) (cocompact (CotangentBundle I M))
      (cocompact (CotangentBundle J N)) := by
  -- Over an empty base there is nothing to prove; otherwise `F ≃ E` is finite-dimensional.
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · have : IsEmpty (CotangentBundle I M) := ⟨fun z ↦ hM.false z.proj⟩
    rw [filter_eq_bot_of_isEmpty (cocompact (CotangentBundle I M))]
    exact tendsto_bot
  obtain ⟨d, -⟩ := hd x
  have : FiniteDimensional ℝ F := d.toLinearEquiv.finiteDimensional
  refine (hasBasis_cocompact.tendsto_iff hasBasis_cocompact).2 fun K hK ↦ ?_
  -- The base points of the preimage of `K` lie in a compact set `L`, and their norms are bounded.
  obtain ⟨L, hL, hLsub⟩ := mem_cocompact'.1
    (hcpt (hK.image (FiberBundle.continuous_proj (F →L[ℝ] ℝ) _)).compl_mem_cocompact)
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm_snd.continuousOn
  refine ⟨_, isCompact_setOf_norm_snd_le_inter_preimage_proj hL C, fun z hz hzK ↦ hz ⟨?_,
    hLsub fun h ↦ h ⟨_, hzK, proj_cotangentMap ρ z⟩⟩⟩
  rw [mem_ofPred_eq, ← norm_cotangentMap_snd (hd z.proj) (hρ z.proj)]
  exact hC ⟨_, hzK, rfl⟩

end CotangentMap

/-! ### The interior of a centred codisc bundle -/

section CenteredInterior

variable [IsManifold I 1 M] [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  {σ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
  (hσ : Continuous fun x ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) x (σ x) : CotangentBundle I M))
  {c : ℝ} (hc : 0 < c) (hσc : ∀ x, ‖σ x‖ + c ≤ 1)

include hσc in
private theorem mapsTo_openCodiscBundle :
    MapsTo (VectorBundle.affineHomeomorph c hc.ne' σ hσ) (openCodiscBundle I M)
      (openCodiscBundle I M) := fun z hz ↦ by
  rw [SetLike.mem_coe, mem_openCodiscBundle] at hz ⊢
  nlinarith [norm_snd_affineHomeomorph_le hσ hc z, hσc z.proj]

/-- The restriction of the centred codisc map to the open unit codisc bundle `{‖p‖ < 1}`, the
interior of `D*M`, which it maps into itself. -/
def centeredOpenCodiscMap :
    openCodiscBundle I M → openCodiscBundle I M :=
  (mapsTo_openCodiscBundle hσ hc hσc).restrict _ _ _

/-- The restriction of the centred codisc map to the interior is the restriction of the affine
homeomorphism `z ↦ c • z + σ` of `T*M`. -/
private theorem coe_centeredOpenCodiscMap (z : openCodiscBundle I M) :
    (centeredOpenCodiscMap hσ hc hσc z : CotangentBundle I M) =
      VectorBundle.affineHomeomorph c hc.ne' σ hσ z.val :=
  (rfl)

/-- The restriction of the centred codisc map to the interior is `z ↦ c • z + σ`. -/
@[simp]
theorem coe_centeredOpenCodiscMap_apply (z : openCodiscBundle I M) :
    (centeredOpenCodiscMap hσ hc hσc z : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) z.val.proj (c • z.val.snd + σ z.val.proj) := by
  rw [coe_centeredOpenCodiscMap, VectorBundle.affineHomeomorph_apply]

/-- The restriction of the centred codisc map to the interior covers the identity of `M`. -/
theorem proj_centeredOpenCodiscMap (z : openCodiscBundle I M) :
    (centeredOpenCodiscMap hσ hc hσc z : CotangentBundle I M).proj = z.val.proj := by
  rw [coe_centeredOpenCodiscMap_apply]

/-- A covector of the interior of `D*M` lies in the range of the restriction of the centred codisc
map exactly when it lies within distance `c` of `σ`. Not a simp lemma: `Set.mem_range` rewrites its
left-hand side first. -/
theorem mem_range_centeredOpenCodiscMap {z : openCodiscBundle I M} :
    z ∈ range (centeredOpenCodiscMap hσ hc hσc) ↔ ‖z.val.snd - σ z.val.proj‖ < c := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [coe_centeredOpenCodiscMap]
    exact (norm_snd_affineHomeomorph_sub hσ hc w.val).trans_lt
      (mul_lt_of_lt_one_right hc (mem_openCodiscBundle.1 w.property))
  · intro hz
    -- The preimage is `c⁻¹ • (z - σ)`, of norm `c⁻¹ * ‖z - σ‖ < 1`.
    refine ⟨⟨(VectorBundle.affineHomeomorph c hc.ne' σ hσ).symm z, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_openCodiscBundle, norm_snd_affineHomeomorph_symm hσ hc]
      exact (inv_mul_lt_one₀ hc).2 hz
    · rw [coe_centeredOpenCodiscMap]
      exact (VectorBundle.affineHomeomorph c hc.ne' σ hσ).apply_symm_apply z.val

/-- **The image of the restriction of the centred codisc map to the interior** is the open codisc
bundle `{‖p - σ‖ < c}` of radius `c` centred at `σ`. -/
theorem image_range_centeredOpenCodiscMap :
    Subtype.val '' range (centeredOpenCodiscMap hσ hc hσc) =
      {z : CotangentBundle I M | ‖z.snd - σ z.proj‖ < c} := by
  ext z
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ (mem_range_centeredOpenCodiscMap hσ hc hσc).1 hw, fun hz ↦ ?_⟩
  -- A covector within distance `c` of `σ` has norm less than `‖σ‖ + c ≤ 1`.
  have hz1 : ‖z.snd‖ < 1 := calc
    ‖z.snd‖ ≤ ‖σ z.proj‖ + ‖z.snd - σ z.proj‖ :=
      norm_le_norm_add_norm_sub' (E := TangentSpace I z.proj →L[ℝ] ℝ) _ _
    _ < ‖σ z.proj‖ + c := add_lt_add_right hz _
    _ ≤ 1 := hσc z.proj
  exact ⟨⟨z, hz1⟩, (mem_range_centeredOpenCodiscMap hσ hc hσc).2 hz, rfl⟩

/-- The restriction of the centred codisc map to the interior of `D*M` is an open embedding. -/
theorem isOpenEmbedding_centeredOpenCodiscMap :
    Topology.IsOpenEmbedding (centeredOpenCodiscMap hσ hc hσc) := by
  have hcomp : Subtype.val ∘ centeredOpenCodiscMap hσ hc hσc =
      VectorBundle.affineHomeomorph c hc.ne' σ hσ ∘ Subtype.val :=
    funext (coe_centeredOpenCodiscMap hσ hc hσc)
  rw [← (openCodiscBundle I M).isOpenEmbedding'.of_comp_iff, hcomp]
  exact (VectorBundle.affineHomeomorph c hc.ne' σ hσ).isOpenEmbedding.comp
    (openCodiscBundle I M).isOpenEmbedding'

/-- Followed by the inclusion of the interior into `D*M`, the restriction of the centred codisc map
to the interior is the centred codisc map on the interior. -/
theorem inclusion_comp_centeredOpenCodiscMap :
    inclusion (openCodiscBundle_subset_codiscBundle (I := I) (M := M)) ∘
        centeredOpenCodiscMap hσ hc hσc =
      centeredCodiscMap hσ hc hσc ∘
        inclusion (openCodiscBundle_subset_codiscBundle (I := I) (M := M)) :=
  (rfl)

/-- The centred codisc map is an open embedding on the interior of `D*M`. -/
theorem isOpenEmbedding_centeredCodiscMap_comp_inclusion :
    Topology.IsOpenEmbedding (centeredCodiscMap hσ hc hσc ∘
      inclusion (openCodiscBundle_subset_codiscBundle (I := I) (M := M))) :=
  inclusion_comp_centeredOpenCodiscMap hσ hc hσc ▸
    isOpenEmbedding_inclusion_openCodiscBundle.comp
      (isOpenEmbedding_centeredOpenCodiscMap hσ hc hσc)

/-- The centred codisc map maps the interior of `D*M` into itself. -/
theorem range_centeredCodiscMap_comp_inclusion_subset :
    range (centeredCodiscMap hσ hc hσc ∘
        inclusion (openCodiscBundle_subset_codiscBundle (I := I) (M := M))) ⊆
      range (inclusion (openCodiscBundle_subset_codiscBundle (I := I) (M := M))) :=
  inclusion_comp_centeredOpenCodiscMap hσ hc hσc ▸ range_comp_subset_range _ _

end CenteredInterior

/-- When the unit cosphere bundle is not empty, its model space has one dimension less than the
cotangent bundle: a unit covector exists, so `dim T*M` is positive. -/
theorem finrank_add_one_of_nonempty_cosphereBundle [Nonempty (cosphereBundle I M)] :
    Module.finrank ℝ (Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) + 1 =
      Module.finrank ℝ (E × (E →L[ℝ] ℝ)) := by
  obtain ⟨z⟩ := ‹Nonempty (cosphereBundle I M)›
  have : Nontrivial (E →L[ℝ] ℝ) := ⟨⟨z.val.snd, 0, snd_ne_zero_of_mem_cosphereBundle z.property⟩⟩
  rw [Module.finrank_fin_fun]
  exact Nat.sub_add_cancel Module.finrank_pos

section Manifold

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The norm of covectors is smooth at the points of the unit cosphere bundle. -/
theorem contMDiffAt_norm_snd_of_mem_cosphereBundle (z : CotangentBundle I M)
    (hz : z ∈ cosphereBundle I M) :
    ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ (fun z : CotangentBundle I M ↦ ‖z.snd‖) z := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact contMDiffAt_norm_snd (snd_ne_zero_of_mem_cosphereBundle hz)

/-- **Normalizing a smooth family of nonzero covectors is smooth**: dividing each covector by its
norm, which is smooth away from the zero section. -/
theorem contMDiff_normalize {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {f : N → CotangentBundle I M}
    (hf : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f) (hf0 : ∀ y, (f y).snd ≠ 0) :
    ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun y ↦ normalize (f y) := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  -- The inverse norm of the family is smooth, since the norm is smooth away from zero.
  have hc : ContMDiff J 𝓘(ℝ) ∞ fun y ↦ ‖(f y).snd‖⁻¹ := fun y ↦
    ((contMDiffAt_norm_snd (n := ∞) (hf0 y)).comp y (hf y)).inv₀
      ((norm_ne_zero_iff (a := (f y).snd)).2 (hf0 y))
  -- Read in the cotangent bundle, the normalized family is `y ↦ ‖(f y).snd‖⁻¹ • f y`.
  simp only [normalize_eq_mk_smul]
  exact hc.smul_totalSpace hf

variable [I.Boundaryless]

/-- The unit cosphere bundle of a smooth Riemannian manifold without boundary, with the atlas of
the regular level `‖z.2‖ = 1` of the norm of covectors. -/
instance : ChartedSpace (Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
    (cosphereBundle I M) :=
  regularLevelChartedSpace
    (fun z hz ↦ (contMDiffAt_norm_snd_of_mem_cosphereBundle z hz).of_le ENat.LEInfty.out)
    (isRegularValue_norm_snd one_ne_zero) (by rw [Module.finrank_self])

/-- **The unit cosphere bundle is a smooth manifold**, of dimension `dim T*M - 1`. -/
instance instIsManifoldCosphereBundle :
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) ∞ (cosphereBundle I M) :=
  isManifold_regularLevel ENat.LEInfty.out contMDiffAt_norm_snd_of_mem_cosphereBundle
    (isRegularValue_norm_snd one_ne_zero) (by rw [Module.finrank_self])

/-- **The unit cosphere bundle is a smoothly embedded hypersurface** of the cotangent bundle. -/
theorem isSmoothEmbedding_coe_cosphereBundle :
    IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
      (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (Subtype.val : cosphereBundle I M → CotangentBundle I M) :=
  isSmoothEmbedding_coe_regularLevel ENat.LEInfty.out
    contMDiffAt_norm_snd_of_mem_cosphereBundle
    (isRegularValue_norm_snd one_ne_zero) (by rw [Module.finrank_self])

/-- The tangent space of the unit cosphere bundle at a covector is the kernel of the
differential of the norm of covectors there. -/
theorem range_mfderiv_coe_cosphereBundle (z : cosphereBundle I M) :
    (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (Subtype.val : cosphereBundle I M → CotangentBundle I M) z).range =
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) (fun z : CotangentBundle I M ↦ ‖z.snd‖) z).ker :=
  range_mfderiv_coe_regularLevel _ _ (by rw [Module.finrank_self]) z

/-- **Normalizing a smooth family of nonzero covectors is smooth into the unit cosphere
bundle.** -/
theorem contMDiff_normalize_cosphereBundle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {f : N → CotangentBundle I M}
    (hf : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f) (hf0 : ∀ y, (f y).snd ≠ 0) :
    ContMDiff J 𝓘(ℝ, Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) ∞
      (fun y ↦ (⟨normalize (f y), normalize_mem_cosphereBundle (hf0 y)⟩ : cosphereBundle I M)) := by
  have hval := contMDiff_normalize hf hf0
  exact (ContMDiff.iff_comp_isImmersion isSmoothEmbedding_coe_cosphereBundle.isImmersion).2
    ⟨hval.continuous.subtype_mk _, hval⟩

end Manifold

end CotangentBundle

end TauCeti
