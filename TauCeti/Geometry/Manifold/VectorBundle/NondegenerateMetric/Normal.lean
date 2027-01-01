/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.DefiningFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Topology.VectorBundle.Smul

/-!
# Normals of a map for a nondegenerate metric

Let `g` be a nondegenerate metric of any signature and any class `C^k`, continuous metrics
included, on a manifold `M`, and let `F : S → M` be a map from a manifold `S`. A *normal* of `F` on
a set `s ⊆ S` is a section `L` of the ambient tangent bundle along `F` that is continuous on `s`,
vanishes nowhere on `s`, and is orthogonal there to the tangent image `dF_y(T_y S)`. Normals
restrict to subsets and to the interior of a manifold `S` with boundary or corners, and can be
rescaled by continuous nowhere vanishing functions. The metric
gradient of a `C¹` function with nonzero differential that is locally constant along a continuous
`F` is a normal of `F`. A codimension-one immersion has normals locally, and two of them differ by a
continuous nowhere vanishing factor. The results on gradients and on codimension one assume that `M`
is finite-dimensional.

For a null hypersurface the normals are its null normals; see
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullHypersurface`.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn`: normals of a map on a subset of its
  source.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn.mem_orthogonal`: a normal lies in the
  orthogonal complement of the tangent image.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn.smul`: rescaling a normal.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn.comp_subtypeVal_interior`: a normal of a
  map restricts to a normal of its restriction to the interior.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isNormalOn_gradient`: the gradient of a `C¹`
  function with nonzero differential that is locally constant along a continuous map is a normal.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_gradient_self_eq_of_normal`: the square of a
  gradient along a hypersurface with non-null normal, in terms of the normal derivative and the
  gradient for the induced metric.
* `Manifold.IsImmersion.exists_isNormalOn`: local existence of normals of a codimension-one
  immersion.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn.orthogonal_eq_span` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn.exists_continuousOn_eq_smul`: a normal
  of a codimension-one immersion spans the normal line, and is unique up to a continuous nowhere
  vanishing factor.
-/

public section

noncomputable section

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

variable (J) in
/-- A **normal** on `s` of a map `F : S → M`: a section `L` of the ambient tangent bundle along `F`
that is continuous on `s`, vanishes nowhere on `s` and is orthogonal there to the tangent image of
`F`. For a null hypersurface it is a *null normal*, a null vector tangent to `F`; see
`IsNormalOn.isNull` and `IsNormalOn.mem_range_mfderiv`. The notion is meant for `F` differentiable
at every point of `s`: at a point where `F` is not differentiable, `mfderiv` is `0` by convention
and the orthogonality condition is empty. -/
structure IsNormalOn (F : S → M) (L : (y : S) → TangentSpace I (F y)) (s : Set S) : Prop where
  /-- The section is continuous on `s`. -/
  continuousOn : ContinuousOn (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) s
  /-- The section vanishes nowhere on `s`. -/
  ne_zero : ∀ y ∈ s, L y ≠ 0
  /-- The section is orthogonal to the tangent image. -/
  apply_mfderiv : ∀ y ∈ s, ∀ v : TangentSpace J y, g (F y) (L y) (mfderiv J I F y v) = 0

variable {g} {F : S → M}

namespace IsNormalOn

variable {L : (y : S) → TangentSpace I (F y)} {s : Set S}

/-- A normal on a set is one on every subset. -/
theorem mono {t : Set S} (hL : g.IsNormalOn J F L s) (hts : t ⊆ s) : g.IsNormalOn J F L t :=
  ⟨hL.continuousOn.mono hts, fun y hy ↦ hL.ne_zero y (hts hy),
    fun y hy ↦ hL.apply_mfderiv y (hts hy)⟩

/-- A tangent vector whose image is the value of a normal is not zero. -/
theorem ne_zero_of_mfderiv_eq (hL : g.IsNormalOn J F L s) {y : S} (hy : y ∈ s)
    {x : TangentSpace J y} (hx : mfderiv J I F y x = L y) : x ≠ 0 := fun h ↦
  hL.ne_zero y hy (by rw [← hx, h, map_zero])

/-- A normal lies in the orthogonal complement of the tangent image. -/
theorem mem_orthogonal (hL : g.IsNormalOn J F L s) {y : S} (hy : y ∈ s) :
    L y ∈ (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]
  exact hL.apply_mfderiv y hy v

/-- Rescaling a normal by a continuous nowhere vanishing function gives a normal. -/
theorem smul {c : S → ℝ} (hL : g.IsNormalOn J F L s) (hc : ContinuousOn c s)
    (hc0 : ∀ y ∈ s, c y ≠ 0) : g.IsNormalOn J F (fun y ↦ c y • L y) s :=
  ⟨(VectorBundle.continuous_smul ℝ E (TangentSpace I : M → Type _)).comp_continuousOn
      (hc.prodMk hL.continuousOn),
    fun y hy ↦ smul_ne_zero (hc0 y hy) (hL.ne_zero y hy), fun y hy v ↦ by
      rw [map_smul, smul_apply, hL.apply_mfderiv y hy v, smul_zero]⟩

/-- A normal of a map restricts to a normal of its restriction to the interior. -/
theorem comp_subtypeVal_interior [FiniteDimensional ℝ E'] (hL : g.IsNormalOn J F L s) :
    g.IsNormalOn 𝓘(ℝ, E') (F ∘ (Subtype.val : J.interior S → S)) (fun y ↦ L y)
      (Subtype.val ⁻¹' s) where
  continuousOn := hL.continuousOn.comp continuous_subtypeVal.continuousOn fun _ hy ↦ hy
  ne_zero y hy := hL.ne_zero y hy
  apply_mfderiv y hy v := by
    rw [J.mfderiv_comp_subtypeVal_interior]
    -- The tangent spaces of the interior and of `S` at `y` are both `E'` by definition.
    exact hL.apply_mfderiv y hy v

end IsNormalOn

variable [FiniteDimensional ℝ E]

/-- **Gradients are normals.** Let `F` be continuous on `s` and `M` finite-dimensional. If `u` is
`C¹` with nonzero differential at the points of `F(s)` and is locally constant along `F` near each
point of `s`, then `grad u` is a normal of `F` on `s`. -/
theorem isNormalOn_gradient {u : M → ℝ} {s : Set S} (hF : ContinuousOn F s)
    (hu : ∀ y ∈ s, ContMDiffAt I 𝓘(ℝ) 1 u (F y)) (hdu : ∀ y ∈ s, mvfderiv I u (F y) ≠ 0)
    (hconst : ∀ y ∈ s, ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) :
    g.IsNormalOn J F (fun y ↦ g.gradient u (F y)) s := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ g.gradient_eq_zero_iff.not.mpr (hdu y hy), fun y hy v ↦ ?_⟩
  · exact (g.continuousAt_gradient (hu y hy)).comp_continuousWithinAt (f := F) (hF y hy)
  · have h : mfderiv J I F y v ∈ (mvfderiv I u (F y)).ker := by
      rw [ker_mvfderiv]
      exact range_mfderiv_le_ker_mfderiv_of_eventually_eq (hconst y hy) ⟨v, rfl⟩
    rw [apply_gradient_left]
    exact LinearMap.mem_ker.mp h

/-- The square of the gradient of `φ` along a hypersurface `F : S → M` with non-null normal `ν` and
induced metric `γ` is `g⁻¹(dφ, dφ) = dφ(ν)² / g(ν, ν) + γ⁻¹(dΨ, dΨ)`, where `Ψ = φ ∘ F`. -/
theorem apply_gradient_self_eq_of_normal [FiniteDimensional ℝ E'] [IsManifold J ∞ S] {l : ℕ∞ω}
    {γ : ContMDiffNondegenerateMetric (I := J) (M := S) l} {φ : M → ℝ} {y : S}
    {ν : TangentSpace I (F y)} (hφ : MDiffAt φ (F y))
    (hγ : ∀ v w : TangentSpace J y, γ y v w = g (F y) (mfderiv J I F y v) (mfderiv J I F y w))
    (hν : g (F y) ν ν ≠ 0)
    (horth : (g (F y)).toBilinForm.orthogonal (Submodule.span ℝ {ν}) = (mfderiv J I F y).range) :
    g (F y) (g.gradient φ (F y)) (g.gradient φ (F y)) =
      mvfderiv I φ (F y) ν ^ 2 / g (F y) ν ν +
        γ y (γ.gradient (φ ∘ F) y) (γ.gradient (φ ∘ F) y) := by
  -- The tangential part `grad φ - (dφ(ν) / g(ν, ν)) ν` of the gradient is the image of `grad Ψ`.
  have hmem : g.gradient φ (F y) - (mvfderiv I φ (F y) ν / g (F y) ν ν) • ν ∈
      (mfderiv J I F y).range := by
    rw [← horth, LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
    simp [hν]
  obtain ⟨v, hv⟩ := hmem
  have hv' : mfderiv J I F y v =
      g.gradient φ (F y) - (mvfderiv I φ (F y) ν / g (F y) ν ν) • ν := hv
  have hνF (w : TangentSpace J y) : g (F y) ν (mfderiv J I F y w) = 0 := by
    have hw : mfderiv J I F y w ∈
        (g (F y)).toBilinForm.orthogonal (Submodule.span ℝ {ν}) := horth ▸ ⟨w, rfl⟩
    exact hw ν (Submodule.mem_span_singleton_self ν)
  have hvΨ : v = γ.gradient (φ ∘ F) y := γ.eq_gradient_iff.mpr fun w ↦ by
    by_cases hF : MDiffAt F y
    · rw [hγ, hv', mvfderiv_comp_apply y hφ hF]
      simp [hνF]
    · -- Then `dF = 0`, so the tangent space of `S` is trivial since `γ` is nondegenerate.
      have hw : w = 0 := (γ.nondegenerate y).2 w fun z ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, hγ, mfderiv_zero_of_not_mdifferentiableAt hF]
        simp
      simp [hw]
  rw [← hvΨ, hγ, hv']
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, apply_gradient_left,
    apply_gradient_right]
  field_simp
  ring

namespace IsNormalOn

variable {L L' : (y : S) → TangentSpace I (F y)} {s : Set S}

/-- Let `M` be finite-dimensional. At a point where the differential of `F` is injective with image
of codimension one, the orthogonal complement of that image is the line spanned by any normal. -/
theorem orthogonal_eq_span (hL : g.IsNormalOn J F L s) {y : S}
    (hinj : Injective (mfderiv J I F y)) (hdim : finrank ℝ E' + 1 = finrank ℝ E) (hy : y ∈ s) :
    (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range = Submodule.span ℝ {L y} := by
  refine eq_span_singleton_of_mem_of_finrank_eq_one ?_ (hL.mem_orthogonal hy) (hL.ne_zero y hy)
  rw [LinearMap.BilinForm.finrank_orthogonal (g.nondegenerate (F y)),
    LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_tangentSpace, ← hdim,
    Nat.add_sub_cancel_left]

/-- **Uniqueness of normals.** Let `M` be finite-dimensional. Two normals of a codimension-one
immersion into `M` on a set differ there by a continuous nowhere vanishing factor. -/
theorem exists_continuousOn_eq_smul (hL : g.IsNormalOn J F L s)
    (hL' : g.IsNormalOn J F L' s) (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ c : S → ℝ, ContinuousOn c s ∧ (∀ y ∈ s, c y ≠ 0) ∧ ∀ y ∈ s, L' y = c y • L y := by
  have hex (y : S) (hy : y ∈ s) : ∃ c : ℝ, c • L y = L' y :=
    Submodule.mem_span_singleton.mp
      (hL.orthogonal_eq_span (hF.mfderiv_injective one_ne_zero y) hdim hy ▸ hL'.mem_orthogonal hy)
  choose! c hc using hex
  refine ⟨c, fun y hy ↦ ?_, fun y hy h0 ↦ hL'.ne_zero y hy ?_, fun y hy ↦ (hc y hy).symm⟩
  · -- Read both sections in the trivialization `e` at `F y`, and pair them there with a covector
    -- `φ` that does not vanish on the first one: near `y`, `c` is the quotient of the pairings.
    set e := trivializationAt E (TangentSpace I : M → Type _) (F y)
    have hcoord {K : (z : S) → TangentSpace I (F z)} (hK : g.IsNormalOn J F K s) :
        ContinuousWithinAt (fun z ↦ (e ⟨F z, K z⟩).2) s y :=
      ((FiberBundle.continuousWithinAt_totalSpace E _).mp (hK.continuousOn y hy)).2
    have hlin (z : S) (hz : F z ∈ e.baseSet) (v : TangentSpace I (F z)) :
        (e ⟨F z, v⟩).2 = e.continuousLinearEquivAt ℝ (F z) hz v :=
      (e.continuousLinearEquivAt_apply' (R := ℝ) ⟨F z, v⟩ (e.mem_source.mpr hz)).symm
    have hbase : ∀ᶠ z in 𝓝[s] y, F z ∈ e.baseSet :=
      hF.contMDiff.continuous.continuousAt.continuousWithinAt.eventually_mem
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (F y)))
    have hy0 : (e ⟨F y, L y⟩).2 ≠ 0 := by
      rw [hlin y (mem_baseSet_trivializationAt E _ (F y))]
      exact (e.continuousLinearEquivAt ℝ (F y) _).map_ne_zero_iff.mpr (hL.ne_zero y hy)
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hy0
    have hφL := φ.continuous.continuousAt.comp_continuousWithinAt (hcoord hL)
    have hφL' := φ.continuous.continuousAt.comp_continuousWithinAt (hcoord hL')
    refine (hφL'.div hφL hφ).congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [hbase, hφL.eventually_ne hφ, self_mem_nhdsWithin] with z hz hz0 hzs
    rw [Pi.div_apply, eq_div_iff hz0, comp_apply, comp_apply, ← hc z hzs, hlin z hz, hlin z hz,
      map_smul, map_smul, smul_eq_mul]
  · rw [← hc y hy, h0, zero_smul]

end IsNormalOn

/-- **Local existence of normals.** Let `M` be finite-dimensional. Every point of the source of a
codimension-one immersion into `M` has an open neighbourhood on which the immersion has a normal. -/
theorem _root_.Manifold.IsImmersion.exists_isNormalOn (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) (y : S) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ L : (z : S) → TangentSpace I (F z), g.IsNormalOn J F L U := by
  obtain ⟨U, hU, hyU, u, hu, hconst, hreg⟩ :=
    (hF.isImmersionAt y).exists_definingFunction (P := ℝ) one_ne_zero (by simpa using hdim)
  exact ⟨U, hU, hyU, _, isNormalOn_gradient hF.contMDiff.continuous.continuousOn hu
    (fun z hz ↦ isRegularPoint_iff_mvfderiv_ne_zero.mp (hreg z hz)) hconst⟩

end TauCeti.Manifold.ContMDiffNondegenerateMetric
