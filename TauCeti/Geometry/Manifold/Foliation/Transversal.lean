/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import TauCeti.Geometry.Manifold.Foliation.Chart
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.SmoothEmbedding.PartialDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Slice
import TauCeti.LinearAlgebra.Prod.Graph
import TauCeti.Topology.OpenPartialHomeomorph.SecondCountable

/-!
# Transversals of a foliation

A transversal of a foliation `F` of `M` is a `C^m` embedding `ι : N → M` whose differential at
every point `z` of `N` has image complementary to the tangent space of `F` at `ι z`:
`T_{ι z} M = dι (T_z N) ⊕ F_{ι z}`. A transversal is identified with its image, a submanifold
of `M` crossing every leaf it meets transversally, and it is *complete* when it meets every
leaf.

Transversals are where the transverse structure of a foliation is read: holonomy is a germ of a
map between two transversals, obtained by sliding a leafwise path along the leaves, the holonomy
pseudogroup of a foliation acts on a transversal, and a complete transversal is a model for the
space of leaves. This file sets up the notion and its basic properties. Transversality makes sense
for a foliation of a manifold over any nontrivially normed field; completeness refers to the leaves,
which are defined for real manifolds.

* A transversal has injective differential (`TauCeti.Foliation.IsTransversal.mfderiv_injective`),
  and a nonzero tangent vector of it is never tangent to the foliation
  (`TauCeti.Foliation.IsTransversal.mfderiv_mem_distribution_iff`).
* A transversal of a foliation of rank `k` of a manifold modelled on a finite-dimensional space
  `E` has the complementary dimension: its model space `G` has `finrank G + k = finrank E`
  (`TauCeti.Foliation.IsTransversal.finrank_add_eq`). Conversely, an embedding of that dimension
  whose differential meets the tangent spaces of `F` only in `0` is a transversal
  (`TauCeti.Foliation.isTransversal_iff_disjoint`).
* Precomposing a transversal with a local diffeomorphism that is a topological embedding gives a
  transversal (`TauCeti.Foliation.IsTransversal.comp_isLocalDiffeomorph`); in particular so does
  restricting it to an open subset (`TauCeti.Foliation.IsTransversal.comp_subtypeVal`).
* For the foliation of a finite-dimensional space `E` by the translates of a subspace `S`, an
  injective linear map `L` whose range is complementary to `S` is a complete transversal, each
  leaf meeting it exactly once (`TauCeti.Foliation.existsUnique_apply_mem_leaf_ofSubmodule`), and
  its restriction to an open set `U` is complete only if `U` is everything
  (`TauCeti.Foliation.isCompleteTransversal_ofSubmodule_comp_subtypeVal_iff`). For the horizontal
  lines of `ℝ²`, the vertical axis is thus a complete transversal and the segment `{0} × (0, 1)` a
  transversal that is not complete.
* On a `C^m` manifold whose model has no boundary, transverse slices `v ↦ φ.symm (p, v)` of a `C^m`
  foliation chart with `m ≠ 0` are transversals
  (`TauCeti.Foliation.IsFoliationChart.isTransversal_slice`), so on a foliated manifold modelled on
  a finite-dimensional space without boundary every point lies on a transversal
  (`TauCeti.Foliation.exists_isTransversal`, `TauCeti.Foliation.exists_isTransversal_fin`). It is
  not enough that the manifold has no boundary: in codimension `0` a transversal is a map from a
  discrete space, and a map from a point to an interior point of a half-space is not an immersion
  in Mathlib's sense.
* More generally every affine map `z ↦ c + L z`, with `L` injective and with range complementary
  to `S`, is a transversal (`TauCeti.Foliation.isTransversal_ofSubmodule_const_add`); for the lines
  of slope `θ` in `ℝ²` this makes every vertical line `{c} × ℝ` a transversal
  (`TauCeti.Foliation.isTransversal_slope`).

The closed transversals of `TauCeti.Foliation.IsClosedTransversal` are a different notion: they
are periodic curves, not required to be embedded, and their velocity is complementary to the
leaves only in codimension one.

## Main definitions

* `TauCeti.Foliation.IsTransversal F J m ι`: `ι` is a `C^m` transversal of `F`.
* `TauCeti.Foliation.IsCompleteTransversal F J m ι`: `ι` is a `C^m` transversal of `F` meeting
  every leaf.

## References

* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 1.
* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Y. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), Section 2.
* M. Hilsum, G. Skandalis, *Stabilité des C*-algèbres de feuilletages*, Ann. Inst. Fourier 33
  (1983), 201–208.
-/

public section

noncomputable section

open Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace Foliation

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  (F : Foliation I n M k)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {HN : Type*} [TopologicalSpace HN] (J : ModelWithCorners 𝕜 G HN) (m : ℕ∞ω)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The map `ι : N → M` is a `C^m` transversal of the foliation `F`: a `C^m` embedding whose
differential at every point `z` has range complementary to the tangent space of `F` at `ι z`, so
that `T_{ι z} M = dι (T_z N) ⊕ F_{ι z}`. -/
structure IsTransversal (ι : N → M) : Prop where
  /-- A transversal is a `C^m` embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding J I m ι
  /-- At every point, the differential of a transversal has range complementary to the tangent
  space of the foliation. -/
  isCompl (z : N) : IsCompl (LinearMap.range (mfderiv J I ι z).toLinearMap) (F.distribution (ι z))

variable {F J m} {ι : N → M}

/-- A `C^m` transversal is a `C^m'` transversal for every `m' ≤ m`. -/
theorem IsTransversal.of_le {m' : ℕ∞ω} (h : F.IsTransversal J m ι) (hm : m' ≤ m) :
    F.IsTransversal J m' ι :=
  ⟨h.isSmoothEmbedding.of_le hm, h.isCompl⟩

/-- A transversal is injective. -/
theorem IsTransversal.injective (h : F.IsTransversal J m ι) : Injective ι :=
  h.isSmoothEmbedding.isEmbedding.injective

/-- A transversal is continuous. -/
theorem IsTransversal.continuous (h : F.IsTransversal J m ι) : Continuous ι :=
  h.isSmoothEmbedding.isEmbedding.continuous

/-- The differential of a transversal meets the tangent space of the foliation only in `0`. -/
theorem IsTransversal.disjoint (h : F.IsTransversal J m ι) (z : N) :
    Disjoint (LinearMap.range (mfderiv J I ι z).toLinearMap) (F.distribution (ι z)) :=
  (h.isCompl z).disjoint

/-- A `C^m` transversal, `m ≠ 0`, has injective differential. -/
theorem IsTransversal.mfderiv_injective (h : F.IsTransversal J m ι) (hm : m ≠ 0) (z : N) :
    Injective (mfderiv J I ι z) :=
  h.isSmoothEmbedding.isImmersion.mfderiv_injective hm z

/-- A tangent vector of a `C^m` transversal, `m ≠ 0`, is tangent to the foliation only if it is
`0`. -/
theorem IsTransversal.mfderiv_mem_distribution_iff (h : F.IsTransversal J m ι) (hm : m ≠ 0)
    {z : N} {v : TangentSpace J z} : mfderiv J I ι z v ∈ F.distribution (ι z) ↔ v = 0 := by
  refine ⟨fun hv ↦ h.mfderiv_injective hm z ?_, fun hv ↦ by simp [hv]⟩
  rw [map_zero]
  exact (Submodule.disjoint_def.mp (h.disjoint z)) _ (LinearMap.mem_range_self _ v) hv

/-- **The dimension of a transversal is the codimension of the foliation.** If `M` is modelled on a
finite-dimensional space `E` and `F` has rank `k`, the model space `G` of a `C^m` transversal,
`m ≠ 0`, with nonempty source has `finrank G + k = finrank E`. -/
theorem IsTransversal.finrank_add_eq [FiniteDimensional 𝕜 E] (h : F.IsTransversal J m ι)
    (hm : m ≠ 0) (z : N) : finrank 𝕜 G + k = finrank 𝕜 E := by
  have hrange := LinearMap.finrank_range_of_inj (h.mfderiv_injective hm z)
  have hsum := Submodule.finrank_add_eq_of_isCompl (h.isCompl z)
  rw [hrange, F.finrank_distribution] at hsum
  -- The tangent spaces `TangentSpace J z` and `TangentSpace I (ι z)` are `G` and `E` by
  -- definition.
  exact hsum

/-- On a manifold modelled on a finite-dimensional space, the model space of a `C^m` transversal,
`m ≠ 0`, with nonempty source is finite-dimensional. -/
theorem IsTransversal.finiteDimensional [FiniteDimensional 𝕜 E] (h : F.IsTransversal J m ι)
    (hm : m ≠ 0) (z : N) : FiniteDimensional 𝕜 G :=
  FiniteDimensional.of_injective (mfderiv J I ι z).toLinearMap (h.mfderiv_injective hm z)

/-- The dimension count `finrank (Fin k → 𝕜) + finrank G = finrank E` of a `C^m` transversal,
`m ≠ 0`, with nonempty source, in the form taken by foliation charts with leaf model `Fin k → 𝕜`
and transverse model `G`. -/
theorem IsTransversal.finrank_fin_fun_add_eq [FiniteDimensional 𝕜 E] (h : F.IsTransversal J m ι)
    (hm : m ≠ 0) (z : N) : finrank 𝕜 (Fin k → 𝕜) + finrank 𝕜 G = finrank 𝕜 E := by
  rw [finrank_fin_fun, add_comm]
  exact h.finrank_add_eq hm z

/-- **Transversality is a disjointness condition in the complementary dimension.** On a
manifold modelled on a finite-dimensional space `E`, a `C^m` embedding `ι`, `m ≠ 0`, of a
manifold modelled on `G` with `finrank G + k = finrank E` is a transversal of the foliation `F` of
rank `k` exactly when the range of its differential at every point meets the tangent space of `F`
only in `0`. -/
theorem isTransversal_iff_disjoint [FiniteDimensional 𝕜 E]
    (hι : Manifold.IsSmoothEmbedding J I m ι) (hm : m ≠ 0)
    (hdim : finrank 𝕜 G + k = finrank 𝕜 E) :
    F.IsTransversal J m ι ↔
      ∀ z, Disjoint (LinearMap.range (mfderiv J I ι z).toLinearMap) (F.distribution (ι z)) := by
  refine ⟨IsTransversal.disjoint, fun hdisj ↦ ⟨hι, fun z ↦ ?_⟩⟩
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr (hdisj z)
  rw [LinearMap.finrank_range_of_inj (hι.isImmersion.mfderiv_injective hm z),
    F.finrank_distribution]
  -- The tangent spaces `TangentSpace J z` and `TangentSpace I (ι z)` are `G` and `E` by
  -- definition.
  exact hdim.ge

variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace HN N']

/-- Precomposing a `C^m` transversal, `m ≠ 0`, with a `C^m` local diffeomorphism which is a
topological embedding gives a `C^m` transversal: the differential of the local diffeomorphism is
onto, so the composite has the same tangent spaces. -/
theorem IsTransversal.comp_isLocalDiffeomorph [IsManifold J m N'] {e : N' → N}
    (h : F.IsTransversal J m ι) (hm : m ≠ 0) (he : IsLocalDiffeomorph J J m e)
    (hee : Topology.IsEmbedding e) : F.IsTransversal J m (ι ∘ e) := by
  refine ⟨isSmoothEmbedding_comp_isLocalDiffeomorph he hee h.isSmoothEmbedding, fun z ↦ ?_⟩
  rw [mfderiv_comp z (h.isSmoothEmbedding.contMDiff.mdifferentiableAt hm)
    (he.contMDiff.mdifferentiableAt hm), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (he.isInvertible_mfderiv hm z).surjective)]
  exact h.isCompl (e z)

/-- Restricting a `C^m` transversal, `m ≠ 0`, to an open subset of its source gives a `C^m`
transversal. -/
theorem IsTransversal.comp_subtypeVal (h : F.IsTransversal J m ι) (hm : m ≠ 0)
    (U : TopologicalSpace.Opens N) : F.IsTransversal J m (ι ∘ (Subtype.val : U → N)) :=
  have := h.isSmoothEmbedding.isImmersion.isManifold
  h.comp_isLocalDiffeomorph hm isLocalDiffeomorph_subtype_val Topology.IsEmbedding.subtypeVal

end NormedField

section FoliationChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {ι : N → M}
  {m m' : ℕ∞ω} {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}

open TopologicalSpace in
/-- If countably many charts into a real normed space cover the ambient manifold,
every transversal with finite-dimensional model is second countable. -/
theorem IsTransversal.secondCountableTopology_of_iUnion_source [FiniteDimensional ℝ G]
    (hι : F.IsTransversal J m ι) {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Countable α] {ψ : α → OpenPartialHomeomorph M V} (hcov : ⋃ i, (ψ i).source = univ) :
    SecondCountableTopology N := by
  rcases isEmpty_or_nonempty N with h | h
  · infer_instance
  obtain ⟨z⟩ := h
  let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
  obtain ⟨U, -, hz, X, hX⟩ := isContMDiffDistribution_iff.mp F.isContMDiffDistribution (ι z)
  have := (hX.isSubbundleFrameOn.basis hz).finiteDimensional_of_finite
  have := (Submodule.prodEquivOfIsCompl _ _ (hι.isCompl z)).finiteDimensional
  let L := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) (ι z)
  have : FiniteDimensional ℝ E := L.toLinearEquiv.finiteDimensional
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := TauCeti.secondCountableTopology_of_iUnion_source hcov
  exact hι.isSmoothEmbedding.isEmbedding.secondCountableTopology

-- The local transverse injectivity proof adapts Tau Ceti PR #56723:
-- https://github.com/TauCetiProject/TauCeti/pull/56723
/-- The transverse coordinate of a foliation chart is injective on a neighbourhood of any point
of a transversal lying in the chart source. -/
theorem IsFoliationChart.exists_mem_nhds_injOn_snd_comp [FiniteDimensional ℝ G]
    (hφ : F.IsFoliationChart φ) (hι : F.IsTransversal J m' ι)
    (hm : m ≠ 0) (hm' : m' ≠ 0) {z : N} (hz : ι z ∈ φ.source) :
    ∃ W ∈ 𝓝 z, InjOn (Prod.snd ∘ φ ∘ ι) W := by
  have hιs : ContMDiffAt J I 1 ι z :=
    hι.isSmoothEmbedding.contMDiff.contMDiffAt.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hm')
  have hφs : ContMDiffAt I 𝓘(ℝ, P × Q) 1 φ (ι z) :=
    (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hz)).of_le
      (ENat.one_le_iff_ne_zero_withTop.mpr hm)
  have hsd : ContMDiffAt 𝓘(ℝ, P × Q) 𝓘(ℝ, Q) 1 Prod.snd (φ (ι z)) :=
    (ContinuousLinearMap.snd ℝ P Q).contDiff.contMDiff.contMDiffAt
  refine (hsd.comp z (hφs.comp z hιs)).exists_mem_nhds_injOn one_ne_zero ?_
  have hsnd : mfderiv 𝓘(ℝ, P × Q) 𝓘(ℝ, Q) (Prod.snd : P × Q → Q) (φ (ι z)) =
      ContinuousLinearMap.snd ℝ P Q := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.snd ℝ P Q).fderiv
  rw [mfderiv_comp z (hsd.mdifferentiableAt one_ne_zero)
      ((hφs.comp z hιs).mdifferentiableAt one_ne_zero),
    mfderiv_comp z (hφs.mdifferentiableAt one_ne_zero) (hιs.mdifferentiableAt one_ne_zero)]
  simp only [Function.comp_apply, hsnd]
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    (hι.mfderiv_mem_distribution_iff hm').1 ?_
  exact (hφ.mem_distribution_iff hm hz).2 hv

/-- Let `φ` be a foliation chart and `ι` a transversal, and let `h g : N₀ → N` be continuous at
`z₀` with `h z₀ = g z₀` and `ι (h z₀)` in the chart source. If, for all points near `z₀`,
`ι (h z)` and `ι (g z)` lie in the same plaque of `φ`, then `h` and `g` have the same germ at
`z₀`: the transverse coordinate of `φ` is injective on `ι` near `h z₀`. -/
theorem IsFoliationChart.germ_eq_of_eventually_snd_eq [FiniteDimensional ℝ G]
    {N₀ : Type*} [TopologicalSpace N₀] {z₀ : N₀} {h g : N₀ → N}
    (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    (hι : F.IsTransversal J m' ι) (hm' : m' ≠ 0) (hh : ContinuousAt h z₀)
    (hg : ContinuousAt g z₀) (hbase : h z₀ = g z₀) (hφ₁ : ι (h z₀) ∈ φ.source)
    (he : ∀ᶠ z in 𝓝 z₀, (φ (ι (h z))).2 = (φ (ι (g z))).2) :
    (h : Germ (𝓝 z₀) N) = (g : Germ (𝓝 z₀) N) := by
  obtain ⟨W, hW, hinj⟩ := hφ.exists_mem_nhds_injOn_snd_comp hι hm hm' hφ₁
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [he, hh hW, hg (hbase ▸ hW)] with z he hhz hgz
  exact hinj hhz hgz he

/-- **Transverse slices of a foliation chart are transversals.** In a `C^m` foliation chart `φ`
of `F` (`m ≠ 0`) on a `C^m` manifold whose model has no boundary, fixing the horizontal coordinate
`p` on an open subset `U` of transverse coordinates with `{p} × U ⊆ φ.target` gives a `C^m`
transversal `v ↦ φ.symm (p, v)`. -/
theorem IsFoliationChart.isTransversal_slice [I.Boundaryless] [IsManifold I m M]
    (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) (p : P) (U : TopologicalSpace.Opens Q)
    (hU : ∀ v : U, (p, v.val) ∈ φ.target) :
    F.IsTransversal 𝓘(ℝ, Q) m (fun v : U ↦ φ.symm (p, v.val)) := by
  have hslice : Manifold.IsSmoothEmbedding 𝓘(ℝ, Q) 𝓘(ℝ, P × Q) m (fun v : Q ↦ (p, v)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact isSmoothEmbedding_prodMkRight (I := 𝓘(ℝ, P)) (I' := 𝓘(ℝ, Q)) p
  refine ⟨φ.symm.isSmoothEmbedding_comp (hslice.comp_subtypeVal U) hm hU, fun v ↦ ?_⟩
  have hy : φ.symm (p, v.val) ∈ φ.source := φ.map_target (hU v)
  let dφ := mfderiv I 𝓘(ℝ, P × Q) φ (φ.symm (p, v.val))
  -- The slice is the restriction to `U` of the map `φ.symm ∘ Prod.mk p` on `Q`; this
  -- composition form is the shape that `Manifold.mfderiv_comp_subtype_val_apply` rewrites.
  have hres : (fun v : U ↦ φ.symm (p, v.val)) = ((φ.symm : P × Q → M) ∘ Prod.mk p) ∘ Subtype.val :=
    rfl
  have hcomp (q : Q) : dφ (mfderiv 𝓘(ℝ, Q) I (fun v : U ↦ φ.symm (p, v.val)) v q) = (0, q) := by
    have hhd := hasFDerivAt_prodMk_right (𝕜 := ℝ) p v.val
    have hsub := Manifold.mfderiv_comp_subtype_val_apply (I := I) (J := 𝓘(ℝ, Q)) (U := U)
      (f := (φ.symm : P × Q → M) ∘ Prod.mk p) (x := v) q
    rw [hres, hsub,
      mfderiv_comp v.val (φ.symm.mdifferentiableAt hm (hU v)) hhd.hasMFDerivAt.mdifferentiableAt,
      hhd.hasMFDerivAt.mfderiv]
    exact φ.mfderiv_apply_mfderiv_symm_apply hm (hU v) ((0 : P), q)
  -- The distribution is the kernel of the transverse component of `dφ`, which is a left inverse
  -- of the differential of the slice.
  let π : TangentSpace I (φ.symm (p, v.val)) →L[ℝ] Q := (ContinuousLinearMap.snd ℝ P Q).comp dφ
  have hker : F.distribution (φ.symm (p, v.val)) =
      LinearMap.ker (π : TangentSpace I (φ.symm (p, v.val)) →ₗ[ℝ] Q) :=
    Submodule.ext fun _ ↦ hφ.mem_distribution_iff hm hy
  rw [hker]
  exact (ContinuousLinearMap.isTopCompl_range_ker_of_leftInverse _ _
    fun q ↦ congrArg Prod.snd (hcomp q)).isCompl

end FoliationChart

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  (F : Foliation I n M k)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] (J : ModelWithCorners ℝ G HN) (m : ℕ∞ω)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The map `ι : N → M` is a complete `C^m` transversal of the foliation `F`: a `C^m` transversal
meeting every leaf of `F`. -/
structure IsCompleteTransversal (ι : N → M) : Prop extends F.IsTransversal J m ι where
  /-- A complete transversal meets every leaf. -/
  exists_mem_leaf (x : M) : ∃ z, ι z ∈ F.leaf x

variable {F J m} {ι : N → M}

/-- A complete transversal is a transversal meeting every leaf. -/
theorem isCompleteTransversal_iff :
    F.IsCompleteTransversal J m ι ↔ F.IsTransversal J m ι ∧ ∀ x, ∃ z, ι z ∈ F.leaf x :=
  ⟨fun h ↦ ⟨h.toIsTransversal, h.exists_mem_leaf⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A transversal is complete exactly when the leaves through its points cover `M`. -/
theorem IsTransversal.isCompleteTransversal_iff_iUnion_leaf_eq_univ
    (h : F.IsTransversal J m ι) :
    F.IsCompleteTransversal J m ι ↔ ⋃ z, F.leaf (ι z) = univ := by
  simp only [isCompleteTransversal_iff, h, true_and, eq_univ_iff_forall, mem_iUnion, mem_leaf]
  exact forall_congr' fun x ↦ exists_congr fun z ↦ sameLeaf_comm

/-- A complete `C^m` transversal is a complete `C^m'` transversal for every `m' ≤ m`. -/
theorem IsCompleteTransversal.of_le {m' : ℕ∞ω} (h : F.IsCompleteTransversal J m ι)
    (hm : m' ≤ m) : F.IsCompleteTransversal J m' ι :=
  ⟨h.toIsTransversal.of_le hm, h.exists_mem_leaf⟩

/-- **Transversals exist through every point.** On a manifold modelled on a finite-dimensional
real space without boundary, every point `x` lies on a `C^m` transversal (`m ≤ n`) modelled on
an open subset of any space `Q` whose dimension is the codimension of `F`. -/
theorem exists_isTransversal [FiniteDimensional ℝ E] [I.Boundaryless]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (F : Foliation I n M k) {m : ℕ∞} (hmn : (m : ℕ∞ω) ≤ n)
    (hQ : k + finrank ℝ Q = finrank ℝ E) (x : M) :
    ∃ (U : TopologicalSpace.Opens Q) (ι : U → M) (z : U),
      F.IsTransversal 𝓘(ℝ, Q) m ι ∧ ι z = x := by
  let m' : ℕ∞ := max 1 m
  have hm'1 : 1 ≤ m' := le_max_left 1 m
  have hm'n : (m' : ℕ∞ω) ≤ n := by
    simpa only [m', WithTop.coe_max, WithTop.coe_one] using max_le F.one_le hmn
  have : IsManifold I m' M := .of_le (n := n + 1) (hm'n.trans le_self_add)
  have hm'0 : (m' : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hm'1 : (1 : ℕ∞ω) ≤ m')).ne'
  obtain ⟨φ, -, hφ, hx, -⟩ := F.exists_isFoliationChart (P := Fin k → ℝ) (Q := Q) hm'1 hm'n
    (finrank_fin_fun ℝ) (by simpa [finrank_fin_fun] using hQ)
    (BoundarylessManifold.isInteriorPoint (x := x))
  let U : TopologicalSpace.Opens Q :=
    ⟨{v | ((φ x).1, v) ∈ φ.target}, φ.open_target.preimage (continuous_const.prodMk continuous_id)⟩
  refine ⟨U, fun v : U ↦ φ.symm ((φ x).1, v.val), ⟨(φ x).2, φ.map_source hx⟩,
    (hφ.isTransversal_slice hm'0 _ U (fun v ↦ v.property)).of_le
      (by exact_mod_cast le_max_right 1 m), ?_⟩
  exact φ.left_inv hx

/-- **`C¹` transversals modelled on `Fin c → ℝ` exist through every point.** On a manifold
modelled on a finite-dimensional real space without boundary, every point lies on a `C¹`
transversal parametrized by an open subset of `Fin (finrank ℝ E - k) → ℝ`, the standard model of
the codimension of `F`. -/
theorem exists_isTransversal_fin [FiniteDimensional ℝ E] [I.Boundaryless]
    (F : Foliation I n M k) (x : M) :
    ∃ (U : TopologicalSpace.Opens (Fin (finrank ℝ E - k) → ℝ)) (ι : U → M) (z : U),
      F.IsTransversal 𝓘(ℝ, Fin (finrank ℝ E - k) → ℝ) 1 ι ∧ ι z = x := by
  have hk : k ≤ finrank ℝ E := F.finrank_distribution x ▸ Submodule.finrank_le (F.distribution x)
  exact F.exists_isTransversal (Q := Fin (finrank ℝ E - k) → ℝ) (m := 1) F.one_le
    (by rw [finrank_fin_fun, Nat.add_sub_of_le hk]) x

section ofSubmodule

variable (S : Submodule ℝ E) (hn : 1 ≤ n) {L : G →L[ℝ] E}

/-- For the foliation of `E` by the translates of a finite-dimensional subspace `S`, the leaf
through any point meets the range of an injective linear map `L` complementary to `S` exactly
once. -/
theorem existsUnique_apply_mem_leaf_ofSubmodule [FiniteDimensional ℝ S] (hL : Injective L)
    (hc : IsCompl (LinearMap.range L.toLinearMap) S) (x : E) :
    ∃! z, L z ∈ (ofSubmodule S hn).leaf x := by
  simp only [leaf_ofSubmodule]
  obtain ⟨_, ⟨z, rfl⟩, s, hs, rfl⟩ :=
    Submodule.mem_sup.mp (hc.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
  refine ⟨z, by simpa using S.neg_mem hs, fun z' hz' ↦ hL ?_⟩
  have hmem : L (z' - z) ∈ S := by
    rw [map_sub, show L z' - L z = L z' - (L z + s) + s by abel]
    exact S.add_mem hz' hs
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.disjoint_def.mp hc.disjoint) _ (LinearMap.mem_range_self _ _) hmem

variable [FiniteDimensional ℝ E]

/-- **Linear complete transversals.** For the foliation of a finite-dimensional space `E` by the
translates of a subspace `S`, an injective linear map `L : G → E` whose range is complementary to
`S` is a complete transversal, of every order of smoothness. -/
theorem isCompleteTransversal_ofSubmodule (hL : Injective L)
    (hc : IsCompl (LinearMap.range L.toLinearMap) S) :
    (ofSubmodule S hn).IsCompleteTransversal 𝓘(ℝ, G) m L :=
  ⟨⟨L.isSmoothEmbedding_of_injective hL, fun z ↦ by
      rw [ContinuousLinearMap.mfderiv_eq, ofSubmodule_distribution]
      exact hc⟩,
    fun x ↦ (existsUnique_apply_mem_leaf_ofSubmodule S hn hL hc x).exists⟩

/-- For the foliation of a finite-dimensional space `E` by the translates of a subspace `S`, and
an injective linear map `L : G → E` whose range is complementary to `S`, the restriction of `L`
to an open subset `U` of `G` is a complete transversal only when `U` is all of `G`: every leaf
meets the range of `L` in a single point. -/
theorem isCompleteTransversal_ofSubmodule_comp_subtypeVal_iff (hm : m ≠ 0) (hL : Injective L)
    (hc : IsCompl (LinearMap.range L.toLinearMap) S) (U : TopologicalSpace.Opens G) :
    (ofSubmodule S hn).IsCompleteTransversal 𝓘(ℝ, G) m (L ∘ (Subtype.val : U → G)) ↔
      U = ⊤ := by
  have hL' := isCompleteTransversal_ofSubmodule (m := m) S hn hL hc
  rw [isCompleteTransversal_iff, and_iff_right (hL'.toIsTransversal.comp_subtypeVal hm U)]
  constructor
  · -- The leaf through `L g` meets the range of `L` only at `L g`, so `g` lies in `U`.
    refine fun h ↦ eq_top_iff.mpr fun g _ ↦ ?_
    obtain ⟨z, hz⟩ := h (L g)
    obtain ⟨w, -, hw⟩ := existsUnique_apply_mem_leaf_ofSubmodule S hn hL hc (L g)
    have hzg : (z : G) = g := (hw z hz).trans (hw g (mem_leaf_self _ _)).symm
    exact hzg ▸ z.property
  · rintro rfl x
    obtain ⟨z, hz⟩ := hL'.exists_mem_leaf x
    exact ⟨⟨z, TopologicalSpace.Opens.mem_top z⟩, hz⟩

/-- **Affine transversals.** In the foliation of a finite-dimensional normed space `E` by the
translates of a subspace `S`, the affine map `z ↦ c + L z` is a transversal, of every order of
smoothness, when the linear map `L` is injective with range complementary to `S`. -/
theorem isTransversal_ofSubmodule_const_add (c : E) (hL : Injective L)
    (hc : IsCompl (LinearMap.range L.toLinearMap) S) :
    (ofSubmodule S hn).IsTransversal 𝓘(ℝ, G) m (fun z ↦ c + L z) := by
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective L.toLinearMap hL
  have hderiv (z : G) : mfderiv 𝓘(ℝ, G) 𝓘(ℝ, E) (fun z ↦ c + L z) z = L :=
    (L.hasFDerivAt.const_add c).hasMFDerivAt.mfderiv
  have hemb : Topology.IsEmbedding fun z ↦ c + L z :=
    (Homeomorph.addLeft c).isEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hL)).isEmbedding
  -- The affine map is analytic, so it is enough to treat the top order of smoothness.
  refine IsTransversal.of_le (m := ω) ⟨⟨?_, hemb⟩, fun z ↦ ?_⟩ le_top
  · refine (contDiff_const.add L.contDiff).contMDiff.isImmersion_of_injective_mfderiv
      (by simp) fun z ↦ ?_
    rw [hderiv z]
    exact hL
  · rw [hderiv z, ofSubmodule_distribution]
    exact hc

end ofSubmodule

section slope

variable (hn : 1 ≤ n)

/-- For the lines of slope `θ` in `ℝ²`, every vertical line `{c} × ℝ` is a transversal, of every
order of smoothness. -/
theorem isTransversal_slope (θ c : ℝ) :
    (ofSubmodule (Submodule.span ℝ {((1 : ℝ), θ)}) hn).IsTransversal 𝓘(ℝ, ℝ) m
      (fun v : ℝ ↦ (c, v)) := by
  have hL : Injective (ContinuousLinearMap.inr ℝ ℝ ℝ) := LinearMap.inr_injective
  -- The line spanned by `(1, θ)` is the graph of `a ↦ a • θ`, a complement of `0 × ℝ`.
  have hgraph : Submodule.span ℝ {((1 : ℝ), θ)} = (LinearMap.toSpanSingleton ℝ ℝ θ).graph := by
    ext ⟨a, b⟩
    simp [Submodule.mem_span_singleton, LinearMap.mem_graph_iff, eq_comm]
  have hcompl : IsCompl (LinearMap.range (ContinuousLinearMap.inr ℝ ℝ ℝ).toLinearMap)
      (Submodule.span ℝ {((1 : ℝ), θ)}) := by
    rw [ContinuousLinearMap.coe_inr, LinearMap.range_inr, hgraph]
    exact (LinearMap.isCompl_graph_ker_fst _).symm
  convert isTransversal_ofSubmodule_const_add _ hn (c, 0) hL hcompl using 2
  ext <;> simp

end slope

end Real

end Foliation

end TauCeti
