/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Adjunction
public import TauCeti.Topology.Order.Sublevel
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.Subbundle
import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# The characteristic map of the negative disc bundle

Let `i : S → M` be a critical submanifold of a function `f` on a boundaryless manifold, with a
fibre metric `g` on its normal bundle `ν`, and give the negative normal spaces `ν⁻` the topology of
a subspace of `ν` (`TauCeti.subbundleTopology`). For `ε > 0` the negative disc bundle
`D_ε = {v ∈ ν⁻ | -½ Hessₛ (v, v) ≤ ε}` and its boundary `S_ε` are the disc and sphere bundles of
the fibre gauge `ρ_ε (v) = √(-½ Hessₛ (v, v) / ε)` on `ν⁻`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalGauge`,
`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`,
`IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge`,
`IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge`).

A map `Θ` from the total space of `ν` to `M` which is continuous on `D_ε` and puts `f` in the
Morse–Bott normal form `f (Θ v) = c + ½ Hessₛ (v, v)` there sends `D_ε` below the level `c` and
`S_ε` into the level `c - ε`. So it is a map of pairs
`(D_{ρ_ε}(ν⁻), S_{ρ_ε}(ν⁻)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`, the characteristic map of `Θ`
(`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), whose restriction to `S_ε` attaches `D_ε`
to the lower sublevel. It is the case `U = {f ≤ c + ε}` of the map of pairs
`(D_{ρ_ε}(ν⁻), S_{ρ_ε}(ν⁻)) ⟶ (U, {f ≤ c - ε})` given by `Θ`, for any set `U` containing
`{f ≤ c - ε}` and `Θ (D_ε)` (`IsCriticalSubmanifold.negativeDiscAttachingMap`); for instance `U`
can be the lower sublevel with the disc bundles of several critical submanifolds attached. It is
the only map of pairs into `(U, {f ≤ c - ε})` which is `Θ` on `D_ε`
(`IsCriticalSubmanifold.eq_negativeDiscAttachingMap`), and its range is the preimage of `Θ (D_ε)`
(`IsCriticalSubmanifold.range_negativeDiscAttachingMap_fst`). If `Θ` is injective on `D_ε` and
`D_ε` is compact, `Θ` embeds `D_ε` in `M` as a closed set
(`IsCriticalSubmanifold.isClosedEmbedding_domRestrict_negativeNormalGauge` and
`IsCriticalSubmanifold.isClosedEmbedding_negativeDiscAttachingMap_fst`), and it carries a point
of `D_ε` into `{f ≤ c - ε}` exactly when the point lies in `S_ε`
(`IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le`). Over a compact
Morse–Bott submanifold `D_ε` is compact
(`IsNondegenerateCriticalSubmanifold.compactSpace_gaugeDiscBundle_negativeNormalGauge`).

Crossing the level of a compact Morse–Bott submanifold, for any smooth normal form there is an
`ε₀ > 0` such that for `0 < ε < ε₀` with the band `f⁻¹[c - ε, c + ε]` compact and all its critical
points on `i`, the characteristic map is an isomorphism on relative singular homology and cohomology
(`exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap` and
`exists_isIso_singularCohomologyMap_negativeDiscCharacteristicMap`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`, in
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair`). It is the only map of pairs whose map of
ambient spaces is `Θ` (`IsCriticalSubmanifold.eq_negativeDiscCharacteristicMap`), so composites of
maps of pairs, such as those induced by a diffeomorphism of `M`, can be compared with it through
their values on `D_ε`.
A homotopy from `Θ` to another normal form `Θ'` on a neighbourhood of `D_ε`, along which `f` keeps
its value at each point, is a homotopy of maps of pairs between their characteristic maps
(`IsCriticalSubmanifold.nonempty_homotopy_negativeDiscCharacteristicMap_of_homotopy`), so the two
induce the same maps on relative homology and cohomology.

The model fibre labelling the total space of `ν⁻` is a free parameter: the subspace topology and
the gauge do not see it. For two labels the identity on vectors is an isomorphism of the
disc-sphere pairs (`IsCriticalSubmanifold.negativeDiscSpherePairModelIso`) through which the two
characteristic maps of `Θ` agree
(`IsCriticalSubmanifold.negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap`),
also read on relative singular homology and cohomology
(`IsCriticalSubmanifold.singularHomologyMap_negativeDiscCharacteristicMap_eq_comp`,
`IsCriticalSubmanifold.singularCohomologyMap_negativeDiscCharacteristicMap_eq_comp`).
This lets the characteristic maps be read with a model fibre in the universe of `M`, as the
orientation-twisted homology of disc-sphere pairs requires, while the vector bundle structure of
`ν⁻` is built from frames indexed by `Fin r`.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorem 15.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace SmoothEmbedding

section Gauge

variable {E S : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0) {P F' : Type*}

namespace IsCriticalSubmanifold

variable (h : i.IsCriticalSubmanifold f)
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)

/-- The **gauge of the negative disc bundle** of size `ε` of a critical submanifold, relative to a
fibre metric `g` on its normal spaces: the function `v ↦ √(-½ Hessₛ (v, v) / ε)` on the total space
of the negative normal spaces `ν⁻ s`, where `Hessₛ` is the normal Hessian. For `ε > 0` it is a
fibre gauge (`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`) whose disc and sphere
bundles are the negative disc and sphere bundles of size `ε`
(`IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge`). The model fibre `F'` of the
total space plays no role. -/
def negativeNormalGauge (F' : Type*) (ε : ℝ) :
    TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g s) → ℝ :=
  fun v ↦ √(-(2⁻¹ * h.normalHessian hn v.proj v.snd v.snd) / ε)

@[simp]
theorem negativeNormalGauge_apply {ε : ℝ}
    (v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s) :
    h.negativeNormalGauge hn g F' ε v = √(-(2⁻¹ * h.normalHessian hn v.proj v.snd v.snd) / ε) :=
  (rfl)

variable {h g}

/-- A vector of the negative normal bundle lies in the disc bundle of the gauge of size `ε > 0`
exactly when, as a normal vector, it lies in the negative disc bundle of size `ε`. -/
theorem mem_gaugeDiscBundle_negativeNormalGauge {ε : ℝ} (hε : 0 < ε)
    {v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s} :
    v ∈ gaugeDiscBundle (h.negativeNormalGauge hn g F' ε) ↔
      (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeDiscBundle hn P g ε := by
  rw [mem_gaugeDiscBundle, negativeNormalGauge_apply, Real.sqrt_le_one, div_le_one hε,
    mem_negativeDiscBundle]
  exact (and_iff_right v.snd.property).symm

/-- A vector of the negative normal bundle lies in the sphere bundle of the gauge of size `ε > 0`
exactly when, as a normal vector, it lies in the negative sphere bundle of size `ε`. -/
theorem mem_gaugeSphereBundle_negativeNormalGauge {ε : ℝ} (hε : 0 < ε)
    {v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s} :
    v ∈ gaugeSphereBundle (h.negativeNormalGauge hn g F' ε) ↔
      (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeSphereBundle hn P g ε := by
  rw [mem_gaugeSphereBundle, negativeNormalGauge_apply, Real.sqrt_eq_one, div_eq_one_iff_eq hε.ne',
    mem_negativeSphereBundle]
  exact (and_iff_right v.snd.property).symm

variable (h g) in
/-- The inclusion of the negative normal bundle into the normal bundle carries the disc bundle of
the gauge of size `ε > 0` onto the negative disc bundle of size `ε`. -/
theorem image_gaugeDiscBundle_negativeNormalGauge {ε : ℝ} (hε : 0 < ε) :
    (fun v : TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g s) ↦
        (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)) ''
      gaugeDiscBundle (h.negativeNormalGauge hn g F' ε) = h.negativeDiscBundle hn P g ε := by
  ext x
  refine ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 hv,
    fun hx ↦ ⟨⟨x.proj, ⟨x.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx⟩⟩,
      (mem_gaugeDiscBundle_negativeNormalGauge hn hε).2 hx, rfl⟩⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [IsManifold J 1 S]

variable (h g) in
/-- **The gauge of the negative disc bundle is a fibre gauge.** Let `i` be a critical submanifold
of a function `f` which is `C²` along it, with a fibre metric `g` on its normal bundle, and give the
negative normal spaces the topology of a subspace of the normal bundle. For `ε > 0` the function
`v ↦ √(-½ Hessₛ (v, v) / ε)` is continuous, positively homogeneous on each fibre and positive off
the zero section, since the normal Hessian is negative definite on the negative normal spaces. -/
theorem isFiberGauge_negativeNormalGauge (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ E'' = Module.finrank ℝ E - Module.finrank ℝ E') {ε : ℝ}
    (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := subbundleTopology E'' (F' := F') (h.negativeNormalSpace hn g)
    IsFiberGauge (h.negativeNormalGauge hn g F' ε) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := subbundleTopology E'' (F' := F') (h.negativeNormalSpace hn g)
  have : IsManifold I (0 + 2) M := by simpa using ‹IsManifold I 2 M›
  have : IsManifold J (0 + 1) S := by simpa using ‹IsManifold J 1 S›
  have hH := h.contMDiff_normalHessian_apply_self hn (k := 0) (by simpa using hk)
    (fun s ↦ by simpa using hf s) hdim
  rw [show h.negativeNormalGauge hn g F' ε = _ from funext (negativeNormalGauge_apply hn h g)]
  refine isFiberGauge_sqrt ?_ (fun {t} _ v ↦ ?_) fun {v} hv ↦ ?_
  · -- The quadratic form of the normal Hessian is continuous on the normal bundle, which contains
    -- the negative normal spaces as a subspace.
    exact ((continuous_const.mul (hH.continuous.comp
      (isEmbedding_totalSpace_subbundle E'' F' _).continuous)).neg).div_const ε
  · simp only [TotalSpace.mk', Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  · have hneg := h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g v.snd.property
      fun h0 ↦ hv (Subtype.ext h0)
    exact div_pos (by linarith) hε

end IsCriticalSubmanifold

end Gauge

section CharacteristicMap

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M}
  (hn : n ≠ 0) {P : Type*}

namespace IsCriticalSubmanifold

variable (h : i.IsCriticalSubmanifold f)
  (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
  {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε : ℝ}

omit [FiniteDimensional ℝ E] in
variable {h g F'} in
/-- A vector of the disc bundle of the gauge of size `ε > 0` is carried by a Morse–Bott normal form
`Θ` into the lower sublevel `{f ≤ c - ε}` exactly when it lies in the sphere bundle of the
gauge. -/
theorem mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le (hε : 0 < ε)
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s}
    (hv : v ∈ gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
    v ∈ gaugeSphereBundle (h.negativeNormalGauge hn g F' ε) ↔ f (Θ ⟨v.proj, v.snd⟩) ≤ c - ε := by
  rw [mem_gaugeSphereBundle_negativeNormalGauge hn hε (P := P)]
  exact mem_negativeSphereBundle_iff_apply_le hΘf
    ((mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 hv)

omit [FiniteDimensional ℝ E] in
/-- If `Θ` is continuous and injective on the negative disc bundle of size `ε > 0`, and the disc
bundle of the gauge of size `ε` is compact, then `v ↦ Θ v` embeds the disc bundle of the gauge
into `M` as a closed subset. -/
theorem isClosedEmbedding_domRestrict_negativeNormalGauge [T2Space M] (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘi : InjOn Θ (h.negativeDiscBundle hn P g ε)) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    CompactSpace (gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) →
      IsClosedEmbedding ((gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)).domRestrict
        fun v ↦ Θ ⟨v.proj, v.snd⟩) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro _
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :=
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε (P := P)).1 v.property
  exact (hΘc.comp_continuous ((isEmbedding_totalSpace_subbundle P F'
    (h.negativeNormalSpace hn g)).continuous.comp continuous_subtypeVal) hD).isClosedEmbedding
      fun v w hvw ↦ Subtype.ext (injective_totalSpace_subbundle P F' _ (hΘi (hD v) (hD w) hvw))

/-- The **characteristic map of the negative disc bundle with values in a set `U`.** Let `Θ` be a
map from the total space of the normal bundle of a critical submanifold to `M` which is continuous
on the negative disc bundle `D_ε`, `ε > 0`, and puts `f` in the Morse–Bott normal form
`f (Θ v) = c + ½ Hessₛ (v, v)` there, and let `U` be a set containing the lower sublevel
`{f ≤ c - ε}` and the image `Θ (D_ε)`. Give the negative normal spaces the topology of a subspace
of the normal bundle. Then `v ↦ Θ v` is the map of pairs `(D_ρ(ν⁻), S_ρ(ν⁻)) ⟶ (U, {f ≤ c - ε})`
from the disc-sphere pair of the gauge `ρ = IsCriticalSubmanifold.negativeNormalGauge` of size
`ε`, whose disc and sphere bundles are `D_ε` and `S_ε`: the normal form puts the boundary `S_ε` on
the level `c - ε`. Such maps attach the negative disc bundles to `{f ≤ c - ε}` inside `U`.

For `U = {f ≤ c + ε}` it is the characteristic map of `Θ`
(`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), and enlarging `U` composes it with the
inclusion (`IsCriticalSubmanifold.negativeDiscAttachingMap_comp_ofInclusionMap`). -/
def negativeDiscAttachingMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
      TopPair.ofInclusion (X := TopCat.of M) hXU :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeDiscBundle hn P g ε :=
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨Θ ⟨v.val.proj, v.val.snd⟩, hDU (mem_image_of_mem Θ (hD v))⟩,
      (hΘc.comp_continuous ((isEmbedding_totalSpace_subbundle P F'
        (h.negativeNormalSpace hn g)).continuous.comp continuous_subtypeVal) hD).subtype_mk _⟩
    fun v hv ↦ (mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le hn hε hΘf v.property).1 hv

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coe_negativeDiscAttachingMap_fst_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ := by
  simp [negativeDiscAttachingMap]

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coe_negativeDiscAttachingMap_snd_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.snd (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ := by
  simp [negativeDiscAttachingMap]

omit [FiniteDimensional ℝ E] in
/-- A map of pairs `(D_ρ(ν⁻), S_ρ(ν⁻)) ⟶ (U, {f ≤ c - ε})` which is `Θ` on the disc bundle is the
characteristic map of `Θ` with values in `U`. -/
theorem eq_negativeDiscAttachingMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
        TopPair.ofInclusion (X := TopCat.of M) hXU,
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
        (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, v.val.snd⟩) →
      ψ = h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro ψ hψ
  refine TopPair.hom_ext_of_fst _ ?_
  ext v
  exact Subtype.ext ((hψ v).trans
    (h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU v).symm)

omit [FiniteDimensional ℝ E] in
/-- Followed by the inclusion `(U, {f ≤ c - ε}) ⟶ (U', {f ≤ c - ε})` into a larger set `U'`, the
characteristic map of `Θ` with values in `U` is the one with values in `U'`. -/
@[simp, reassoc]
theorem negativeDiscAttachingMap_comp_ofInclusionMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U U' : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U)
    (hUU' : U ⊆ U') :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU ≫
        TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M) hXU (hXU.trans hUU')
          (ContinuousMap.inclusion hUU') (fun _ hx ↦ hx) =
      h.negativeDiscAttachingMap hn g F' hε hΘc hΘf (hXU.trans hUU') (hDU.trans hUU') := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  refine h.eq_negativeDiscAttachingMap hn g F' hε hΘc hΘf _ _ _ fun v ↦ ?_
  rw [TopPair.Hom.fst_comp]
  exact (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply (X := TopCat.of M)
    (Y := TopCat.of M) (hst := hXU) (hst' := hXU.trans hUU') _ _ _)).trans
      (h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU v)

omit [FiniteDimensional ℝ E] in
/-- The range of `IsCriticalSubmanifold.negativeDiscAttachingMap` is the image of the negative
disc bundle under `Θ`. -/
theorem range_negativeDiscAttachingMap_fst (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    range (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU)) =
      Subtype.val ⁻¹' (Θ '' h.negativeDiscBundle hn P g ε) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  ext u
  have hφ := h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU
  refine ⟨?_, fun ⟨x, hx, hxu⟩ ↦ ⟨⟨⟨x.proj,
    ⟨x.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx⟩⟩,
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε).2 hx⟩, Subtype.ext ((hφ _).trans hxu)⟩⟩
  rintro ⟨v, rfl⟩
  exact ⟨_, (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property, (hφ v).symm⟩

omit [FiniteDimensional ℝ E] in
/-- If `Θ` is injective on the negative disc bundle, and the disc bundle of the gauge is compact,
then `IsCriticalSubmanifold.negativeDiscAttachingMap` is a closed embedding of it. -/
theorem isClosedEmbedding_negativeDiscAttachingMap_fst [T2Space M] (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘi : InjOn Θ (h.negativeDiscBundle hn P g ε))
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    CompactSpace (gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) →
      IsClosedEmbedding
        (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU)) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro hc
  -- Followed by the inclusion of `U` into `M`, the map is `v ↦ Θ v`.
  have hM : Subtype.val ∘ TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) =
      (gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)).domRestrict fun v ↦ Θ ⟨v.proj, v.snd⟩ :=
    funext (h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU)
  exact .of_comp .subtypeVal
    (hM ▸ h.isClosedEmbedding_domRestrict_negativeNormalGauge hn g F' hε hΘc hΘi hc)

/-- The **characteristic map of the negative disc bundle** through a Morse–Bott normal form. Let
`Θ` be a map from the total space of the normal bundle of a critical submanifold to `M` which is
continuous on the negative disc bundle `D_ε`, `ε > 0`, and puts `f` in the Morse–Bott normal form
`f (Θ v) = c + ½ Hessₛ (v, v)` there. Give the negative normal spaces the topology of a subspace
of the normal bundle. Then `v ↦ Θ v` is the map of pairs
`(D_ρ(ν⁻), S_ρ(ν⁻)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` from the disc-sphere pair of the gauge
`ρ = IsCriticalSubmanifold.negativeNormalGauge` of size `ε`, whose disc and sphere bundles are
`D_ε` and `S_ε`: the normal form puts `D_ε` below the level `c` and its boundary `S_ε` on the
level `c - ε`. It is `IsCriticalSubmanifold.negativeDiscAttachingMap` with values in
`{f ≤ c + ε}`.

For a smooth normal form across the level of a compact Morse–Bott submanifold there is an
`ε₀ > 0` such that for `0 < ε < ε₀` with the band `f⁻¹[c - ε, c + ε]` compact and all its critical
points on `i`, it is an isomorphism on relative singular homology and cohomology
(`exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap` and
`exists_isIso_singularCohomologyMap_negativeDiscCharacteristicMap`, in the namespace
`IsNondegenerateCriticalSubmanifold`). -/
def negativeDiscCharacteristicMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
      sublevelPair f (a := c - ε) (b := c + ε) (by linarith) :=
  h.negativeDiscAttachingMap hn g F' hε hΘc hΘf (sublevel_mono f (by linarith))
    (image_subset_iff.2 fun _ hx ↦ (apply_le_of_mem_negativeDiscBundle hΘf hx).trans (by linarith))

@[simp]
theorem coe_negativeDiscCharacteristicMap_fst_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.fst (h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ :=
  h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf _ _

@[simp]
theorem coe_negativeDiscCharacteristicMap_snd_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.snd (h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ :=
  h.coe_negativeDiscAttachingMap_snd_apply hn g F' hε hΘc hΘf _ _

/-- A map of pairs `(D_ρ(ν⁻), S_ρ(ν⁻)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` which is `Θ` on the disc
bundle is the characteristic map of `Θ`. -/
theorem eq_negativeDiscCharacteristicMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
        sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
        (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, v.val.snd⟩) →
      ψ = h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf :=
  h.eq_negativeDiscAttachingMap hn g F' hε hΘc hΘf _ _

omit [FiniteDimensional ℝ E] in
/-- The gauge of the negative disc bundle does not see the model fibre labelling the total space
of the negative normal spaces. -/
theorem negativeNormalGauge_mk' (F₁ F₂ : Type*) (ε : ℝ)
    (v : TotalSpace F₁ fun s ↦ h.negativeNormalSpace hn g s) :
    h.negativeNormalGauge hn g F₂ ε (TotalSpace.mk' F₂ v.proj v.snd) =
      h.negativeNormalGauge hn g F₁ ε v := by
  simp only [negativeNormalGauge_apply]

omit [FiniteDimensional ℝ E] in
variable (P) in
/-- **The negative disc-sphere pair does not depend on the model fibre.** For two model fibres
`F₁` and `F₂` labelling the total space of the negative normal spaces, each with the topology of a
subspace of the normal bundle, the identity on vectors
(`TauCeti.subbundleTotalSpaceModelHomeomorph`) is an isomorphism between the disc-sphere pairs
`(D_ρ(ν⁻), S_ρ(ν⁻))` of the gauges `ρ = IsCriticalSubmanifold.negativeNormalGauge` of size `ε`:
the isomorphism of disc-sphere pairs (`TauCeti.gaugeDiscSpherePairIsoOfFiberwise`) of the identity
of every fibre.
It carries the characteristic map of a Morse–Bott normal form for the label `F₁` to the one for
`F₂`
(`IsCriticalSubmanifold.negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap`).
So a statement about characteristic maps proved for one label, such as `Fin r → ℝ`, holds for
every other, for instance for a model fibre in the universe of the manifold, as the
orientation-twisted homology of disc-sphere pairs requires
(`TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair`). -/
def negativeDiscSpherePairModelIso (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F₁ ε) ≅
      gaugeDiscSpherePair (h.negativeNormalGauge hn g F₂ ε) :=
  letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  -- The hypotheses are elaborated against their expected types, which mention
  -- `ContinuousLinearEquiv.refl`, so that the `_hom` and `_inv` simp lemmas of
  -- `gaugeDiscSpherePairIsoOfFiberwise` match this isomorphism.
  gaugeDiscSpherePairIsoOfFiberwise (φ := fun _ ↦ ContinuousLinearEquiv.refl ℝ _)
    ((subbundleTotalSpaceModelHomeomorph P F₁ F₂ _).continuous.congr
      (subbundleTotalSpaceModelHomeomorph_apply P F₁ F₂ _))
    ((subbundleTotalSpaceModelHomeomorph P F₂ F₁ _).continuous.congr
      (subbundleTotalSpaceModelHomeomorph_apply P F₂ F₁ _))
    (fun v ↦ Eq.trans rfl (h.negativeNormalGauge_mk' hn g F₁ F₂ ε v))
    (fun v ↦ Eq.trans rfl (h.negativeNormalGauge_mk' hn g F₂ F₁ ε v))

omit [FiniteDimensional ℝ E] in
variable (P) in
@[simp]
theorem coe_negativeDiscSpherePairModelIso_hom_fst_apply (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F₁ ε),
      (TopPair.Hom.fst (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).hom v).val =
        TotalSpace.mk' F₂ v.val.proj v.val.snd := by
  let := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  let := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  intro v
  rw [negativeDiscSpherePairModelIso, gaugeDiscSpherePairIsoOfFiberwise_hom]
  exact coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply _ _ v

omit [FiniteDimensional ℝ E] in
variable (P) in
@[simp]
theorem coe_negativeDiscSpherePairModelIso_hom_snd_apply (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g F₁ ε),
      (TopPair.Hom.snd (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).hom v).val =
        TotalSpace.mk' F₂ v.val.proj v.val.snd := by
  let := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  let := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  intro v
  rw [negativeDiscSpherePairModelIso, gaugeDiscSpherePairIsoOfFiberwise_hom]
  exact coe_gaugeDiscSpherePairMapOfFiberwise_snd_apply _ _ v

omit [FiniteDimensional ℝ E] in
variable (P) in
/-- The inverse morphism of the relabelling `F₁ → F₂` of the negative disc-sphere pair is the
relabelling `F₂ → F₁`, so the component lemmas of the relabelling apply to it. -/
@[simp]
theorem negativeDiscSpherePairModelIso_inv (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).inv =
      (h.negativeDiscSpherePairModelIso hn P g F₂ F₁ ε).hom := by
  let := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  let := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  simp only [negativeDiscSpherePairModelIso, gaugeDiscSpherePairIsoOfFiberwise_inv,
    gaugeDiscSpherePairIsoOfFiberwise_hom, ContinuousLinearEquiv.refl_symm]

omit [FiniteDimensional ℝ E] in
variable (P) in
/-- The inverse of the relabelling `F₁ → F₂` of the negative disc-sphere pair is the relabelling
`F₂ → F₁`. -/
@[simp]
theorem negativeDiscSpherePairModelIso_symm (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).symm =
      h.negativeDiscSpherePairModelIso hn P g F₂ F₁ ε :=
  Iso.ext (h.negativeDiscSpherePairModelIso_inv hn P g F₁ F₂ ε)

/-- **The characteristic map of a normal form for two model fibres.** The relabelling of the
negative disc-sphere pair from the model fibre `F₁` to `F₂`
(`IsCriticalSubmanifold.negativeDiscSpherePairModelIso`) followed by the characteristic map of `Θ`
for `F₂` is the characteristic map of `Θ` for `F₁`. -/
@[reassoc (attr := simp)]
theorem negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap (F₁ F₂ : Type*)
    (hε : 0 < ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).hom ≫
        h.negativeDiscCharacteristicMap hn g F₂ hε hΘc hΘf =
      h.negativeDiscCharacteristicMap hn g F₁ hε hΘc hΘf := by
  let := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  let := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  refine h.eq_negativeDiscCharacteristicMap hn g F₁ hε hΘc hΘf _ fun v ↦ ?_
  rw [TopPair.Hom.fst_comp]
  refine (h.coe_negativeDiscCharacteristicMap_fst_apply hn g F₂ hε hΘc hΘf
    (TopPair.Hom.fst (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).hom v)).trans ?_
  rw [coe_negativeDiscSpherePairModelIso_hom_fst_apply]

/-- On relative singular homology, the characteristic map of `Θ` for the model fibre `F₁` is the
relabelling isomorphism to `F₂` (`IsCriticalSubmanifold.negativeDiscSpherePairModelIso`) followed
by the characteristic map of `Θ` for `F₂`. -/
@[reassoc]
theorem singularHomologyMap_negativeDiscCharacteristicMap_eq_comp (F₁ F₂ : Type*)
    (hε : 0 < ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type*} [Category C] [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (k : ℕ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g F₁ hε hΘc hΘf) R k =
      (TopPair.singularHomologyMapIso R (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε) k).hom ≫
        TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g F₂ hε hΘc hΘf) R k := by
  rw [TopPair.singularHomologyMapIso_hom, ← TopPair.singularHomologyMap_comp,
    negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap]

/-- On relative singular cohomology, the characteristic map of `Θ` for the model fibre `F₁` is the
characteristic map of `Θ` for `F₂` followed by the relabelling isomorphism from `F₂`
(`IsCriticalSubmanifold.negativeDiscSpherePairModelIso`). -/
@[reassoc]
theorem singularCohomologyMap_negativeDiscCharacteristicMap_eq_comp (F₁ F₂ : Type*)
    (hε : 0 < ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type*} [Category C] [Limits.HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (h.negativeDiscCharacteristicMap hn g F₁ hε hΘc hΘf) k =
      TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
          (h.negativeDiscCharacteristicMap hn g F₂ hε hΘc hΘf) k ≫
        (TopPair.singularCohomologyMapIso R K N
          (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε) k).hom := by
  rw [TopPair.singularCohomologyMapIso_hom, ← TopPair.singularCohomologyMap_comp,
    negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap]

/-- **Normal forms joined by a homotopy fixing `f` have homotopic characteristic maps.** Let `Θ`
and `Θ'` be maps from the total space of the normal bundle to `M` which are continuous on the
negative disc bundle `D_ε`, `ε > 0`, and put `f` in the Morse–Bott normal form
`f (Θ v) = c + ½ Hessₛ (v, v)` there. Let `H` be a homotopy from `Θ` to `Θ'` on a set `W`
containing `D_ε`, along which `f` keeps its value at each point: `f (H (t, v)) = f (Θ v)`. Then the
characteristic maps `(D_ρ(ν⁻), S_ρ(ν⁻)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of `Θ` and `Θ'` are
homotopic as maps of pairs: along `H`, the disc bundle stays below the level `c` and its boundary
on the level `c - ε`. -/
theorem nonempty_homotopy_negativeDiscCharacteristicMap_of_homotopy
    {Θ' : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ'c : ContinuousOn Θ' (h.negativeDiscBundle hn P g ε))
    (hΘ'f : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ' x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {W : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hW : h.negativeDiscBundle hn P g ε ⊆ W) (H : C(unitInterval × W, M))
    (hH₀ : ∀ v, H (0, v) = Θ v) (hH₁ : ∀ v, H (1, v) = Θ' v)
    (hHf : ∀ t v, f (H (t, v)) = f (Θ v)) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    Nonempty (TopPair.Homotopy (h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf)
      (h.negativeDiscCharacteristicMap hn g F' hε hΘ'c hΘ'f)) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  -- The vectors of the disc bundle of the gauge, read in the normal bundle, lie in `D_ε ⊆ W`.
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeDiscBundle hn P g ε :=
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  have hι : Continuous fun v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε) ↦
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :=
    (isEmbedding_totalSpace_subbundle P F' _).continuous.comp continuous_subtypeVal
  -- Along `H` the disc bundle of the gauge stays below the level `c`.
  have hGm (p : unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
      H (p.1, ⟨_, hW (hD p.2)⟩) ∈ {y | f y ≤ c + ε} := by
    rw [mem_ofPred_eq, hHf]
    exact (apply_le_of_mem_negativeDiscBundle hΘf (hD p.2)).trans (by linarith)
  let G : C(unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε), {y | f y ≤ c + ε}) :=
    ⟨fun p ↦ ⟨H (p.1, ⟨_, hW (hD p.2)⟩), hGm p⟩, (H.continuous.comp (continuous_fst.prodMk
      ((hι.comp continuous_snd).subtype_mk fun p ↦ hW (hD p.2)))).subtype_mk hGm⟩
  -- It keeps the sphere bundle in the lower sublevel `{f ≤ c - ε}`.
  have hGs (τ : unitInterval) (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε))
      (hv : (v : TotalSpace F' _) ∈ gaugeSphereBundle (h.negativeNormalGauge hn g F' ε)) :
      (G (τ, v) : M) ∈ {y | f y ≤ c - ε} := by
    rw [mem_ofPred_eq]
    exact (hHf τ _).trans_le
      ((mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le hn hε hΘf v.property).1 hv)
  let F : ContinuousMap.Homotopy (G.curry 0) (G.curry 1) := ⟨G, fun _ ↦ rfl, fun _ ↦ rfl⟩
  -- The ends of the homotopy of pairs are the two characteristic maps, by their values on `D_ε`.
  have e₀ := h.eq_negativeDiscCharacteristicMap hn g F' hε hΘc hΘf
    (TopPair.ofInclusionMap (gaugeSphereBundle_subset_gaugeDiscBundle _)
      (sublevel_mono f (by linarith : c - ε ≤ c + ε)) (G.curry 0) fun x hx ↦ hGs 0 x hx)
    fun v ↦ (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply
      (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s))
      (Y := TopCat.of M) _ _ v)).trans (hH₀ _)
  have e₁ := h.eq_negativeDiscCharacteristicMap hn g F' hε hΘ'c hΘ'f
    (TopPair.ofInclusionMap (gaugeSphereBundle_subset_gaugeDiscBundle _)
      (sublevel_mono f (by linarith : c - ε ≤ c + ε)) (G.curry 1) fun x hx ↦ hGs 1 x hx)
    fun v ↦ (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply
      (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s))
      (Y := TopCat.of M) _ _ v)).trans (hH₁ _)
  rw [← e₀, ← e₁]
  exact ⟨TopPair.ofInclusionHomotopy (F := F) fun τ x hx ↦ hGs τ x hx⟩

end IsCriticalSubmanifold

end CharacteristicMap

section Compact

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsNondegenerateCriticalSubmanifold

/-- **The disc bundle of the gauge of the negative disc bundle is compact** over a compact
Morse–Bott submanifold. Let `i : S → M` be a nondegenerate critical submanifold of a smooth
function, with `S` compact and Hausdorff, let `g` be a smooth fibre metric on its normal bundle,
and give the negative normal spaces the topology of a subspace of the normal bundle. Then for
`ε > 0` the disc bundle of the gauge `IsCriticalSubmanifold.negativeNormalGauge` of size `ε`,
which is the negative disc bundle `D_ε` (`isCompact_negativeDiscBundle`), is compact. -/
theorem compactSpace_gaugeDiscBundle_negativeNormalGauge [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    CompactSpace (gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε)) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  refine isCompact_iff_compactSpace.1 <|
    (isEmbedding_totalSpace_subbundle P F' _).isCompact_iff.2 ?_
  rw [IsCriticalSubmanifold.image_gaugeDiscBundle_negativeNormalGauge hn _ _ hε]
  exact h.isCompact_negativeDiscBundle hn hfs hdim g ε

end IsNondegenerateCriticalSubmanifold

end Compact

end SmoothEmbedding

end TauCeti
