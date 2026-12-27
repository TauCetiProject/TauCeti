/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import TauCeti.Analysis.Calculus.FDeriv.AlmostComplexType
import TauCeti.Analysis.Calculus.DifferentialForm.AlmostComplexPoincare
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace

/-!
# The Dolbeault operators on a complex manifold

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)`, regarded as a real manifold modelled on
`𝓘(ℝ, E)` with the same charts, and let `J = ofComplexManifold E M` be its almost complex
structure, multiplication by `i` on every tangent space. On an arbitrary almost complex manifold
the exterior derivative of a form of type `(p,q)` has components of the four types `(p+2,q-1)`,
`(p+1,q)`, `(p,q+1)` and `(p-1,q+2)`. On a complex manifold the outer two vanish, so that
`d = ∂ + ∂bar` on complex-valued smooth forms of every degree. Taking the components of
`d² = 0` of the three possible types, as in
`TauCeti.SmoothAlmostComplexStructure.del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar` and its
companions, then gives

* `∂² = 0`,
* `∂bar² = 0`,
* `∂ ∂bar + ∂bar ∂ = 0`,

so that `∂bar` is the differential of the Dolbeault complexes of a complex manifold.

The vanishing is checked in the holomorphic chart at each point. There the tangent coordinates are
related by the derivatives of holomorphic coordinate changes, which are complex linear, so the
coordinate expression of a form of type `(p,q)` has type `(p,q)` for the constant structure given
by multiplication by `i`, and so do its derivatives. The pointwise statement
`ContinuousAlternatingMap.typeProjection_alternatizeUncurryFin_eq_zero_of_forall_isOfType` then
shows that the alternation of the derivative, the exterior derivative, has components of the types
`(p+1,q)` and `(p,q+1)` only. No finite-dimensionality of `E` is needed.

## Main declarations

* `TauCeti.SmoothForm.IsOfType.inChartAt_ofComplexManifold`: holomorphic chart coordinates
  preserve the bidegree of a smooth form.
* `TauCeti.SmoothForm.IsOfType.typeProjection_mextDerivₗ_eq_zero_ofComplexManifold`: on a complex
  manifold, the exterior derivative of a form of type `(p,q)` has components of the types
  `(p+1,q)` and `(p,q+1)` only.
* `TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold`:
  `d = ∂ + ∂bar` on a complex manifold.
* `TauCeti.SmoothAlmostComplexStructure.del_del_ofComplexManifold`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_delBar_ofComplexManifold`,
  `TauCeti.SmoothAlmostComplexStructure.del_delBar_add_delBar_del_ofComplexManifold`:
  `∂² = 0`, `∂bar² = 0` and `∂ ∂bar + ∂bar ∂ = 0` on a complex manifold.
* `TauCeti.SmoothAlmostComplexStructure.delBarType_delBarType_ofComplexManifold`: `∂bar² = 0` on
  forms of type `(p,q)`.
* `TauCeti.holomorphicPoincare`: closed holomorphic forms of positive degree have local
  holomorphic primitives.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.3 and 2.6.
* Pierre Deligne, *Théorie de Hodge II*, Publications Mathématiques de l’IHÉS 40 (1971),
  I.2.19 and I.2.23.
* The holomorphic Poincaré argument is motivated by
  [HodgeConjecture](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/Analysis/Calculus/DifferentialForm/HolomorphicPoincare.lean).
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

open SmoothAlmostComplexStructure

namespace SmoothForm

variable {φ : SmoothForm 𝓘(ℝ, E) M F k} {p q P Q : ℕ}

/-- In the chart at `x`, the coordinate expression of a form of type `(p,q)` has type `(p,q)` for
multiplication by `i`. -/
theorem IsOfType.inChartAt_ofComplexManifold (hφ : φ.IsOfType (ofComplexManifold E M) p q) (x : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (RoughForm.inChartAt φ.val x z).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p q := by
  rw [← SmoothAlmostComplexStructure.inChart_ofComplexManifold (x := x) (z := z) hz]
  exact hφ.inChartAt x hz

/-- **`d` has two bidegrees on a complex manifold.** The exterior derivative of a smooth form of
type `(p,q)` on a complex manifold has no component of type `(P,Q)` other than `(p+1,q)` and
`(p,q+1)`. -/
theorem IsOfType.typeProjection_mextDerivₗ_eq_zero_ofComplexManifold
    (hφ : φ.IsOfType (ofComplexManifold E M) p q) (h₁ : (P, Q) ≠ (p + 1, q))
    (h₂ : (P, Q) ≠ (p, q + 1)) :
    (ofComplexManifold E M).typeProjection P Q (mextDerivₗ 𝓘(ℝ, E) k φ) = 0 :=
  Subtype.ext <| funext fun x ↦ by
    -- In the chart at `x`, the almost complex structure is the constant structure `L`, and the
    -- coordinate expression `f` of `φ` has type `(p,q)` for `L`, so every derivative of `f` has
    -- type `(p,q)` for `L`.
    set L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
    set f := RoughForm.inChartAt φ.val x
    have hL (v : E) : L (L v) = -v := by
      simp [L, smul_smul]
    have hη (v : E) :
        (fderivWithin ℝ f (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) v).IsOfType L p q :=
      ContinuousAlternatingMap.isOfType_fderivWithin
        (𝓘(ℝ, E).uniqueDiffOn.uniqueDiffWithinAt (mem_range_self _)) (mem_range_self _)
        (Filter.mem_of_superset (extChartAt_target_mem_nhdsWithin x)
          fun _ hz ↦ hφ.inChartAt_ofComplexManifold x hz) v
    simp only [coe_typeProjection, mextDerivₗ_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    rw [mextDeriv_def, extDerivWithin, toEndomorphism_ofComplexManifold]
    exact ContinuousAlternatingMap.typeProjection_alternatizeUncurryFin_eq_zero_of_forall_isOfType
      (J := L) hL hη h₁ h₂

/-- On a smooth form of type `(p,q)` on a complex manifold, `d = ∂ + ∂bar`. -/
private theorem IsOfType.mextDerivₗ_eq_del_add_delBar_ofComplexManifold
    (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    mextDerivₗ 𝓘(ℝ, E) k φ = (ofComplexManifold E M).del φ + (ofComplexManifold E M).delBar φ := by
  rw [hφ.mextDerivₗ_eq_add_del_add_delBar_add,
    hφ.typeProjection_mextDerivₗ_eq_zero_ofComplexManifold (by grind) (by grind),
    hφ.typeProjection_mextDerivₗ_eq_zero_ofComplexManifold (by grind) (by grind)]
  abel

end SmoothForm

namespace SmoothAlmostComplexStructure

/-- **`d = ∂ + ∂bar` on a complex manifold.** On the complex-valued smooth forms of every degree
on a complex manifold, the exterior derivative is the sum of `∂` and `∂bar`. -/
theorem mextDerivₗ_eq_del_add_delBar_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    mextDerivₗ 𝓘(ℝ, E) k φ = (ofComplexManifold E M).del φ + (ofComplexManifold E M).delBar φ :=
  (ofComplexManifold E M).map_eq_of_forall_isOfType
    (g := (ofComplexManifold E M).del + (ofComplexManifold E M).delBar)
    (fun _ _ _ _ hψ ↦ hψ.mextDerivₗ_eq_del_add_delBar_ofComplexManifold) φ

/-- **`∂² = 0` on a complex manifold.** -/
@[simp]
theorem del_del_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).del ((ofComplexManifold E M).del φ) = 0 :=
  del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar mextDerivₗ_eq_del_add_delBar_ofComplexManifold
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

/-- **`∂bar² = 0` on a complex manifold.** This is the identity making the forms of types `(p,•)`
with the operator `∂bar` the Dolbeault complex. -/
@[simp]
theorem delBar_delBar_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).delBar ((ofComplexManifold E M).delBar φ) = 0 :=
  delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

/-- `∂bar² = 0` on the forms of type `(p,q)` of a complex manifold. -/
@[simp]
theorem delBarType_delBarType_ofComplexManifold (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    (ofComplexManifold E M).delBarType p (q + 1) ((ofComplexManifold E M).delBarType p q φ) = 0 :=
  Subtype.ext <| by
    rw [coe_delBarType, coe_delBarType, delBar_delBar_ofComplexManifold, Submodule.coe_zero]

/-- **`∂` and `∂bar` anticommute on a complex manifold**: `∂ ∂bar φ + ∂bar ∂φ = 0`. -/
theorem del_delBar_add_delBar_del_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ) +
      (ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ) = 0 :=
  del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

/-- On a complex manifold, `∂bar ∂φ = -∂ ∂bar φ`. -/
theorem delBar_del_ofComplexManifold (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ) =
      -(ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ) :=
  delBar_del_of_mextDerivₗ_eq_del_add_delBar mextDerivₗ_eq_del_add_delBar_ofComplexManifold
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ

end SmoothAlmostComplexStructure

namespace SmoothForm

/-- A closed form of type `(k+1,0)` on an open star-convex subset of a complex normed
space has a `∂bar`-closed primitive of type `(k,0)` on the same subset. -/
theorem exists_isOfType_mextDeriv_eq_of_starConvex {U : Opens E} {c : E} {k : ℕ}
    (hs : StarConvex ℝ c (U : Set E))
    (α : SmoothForm 𝓘(ℝ, E) U ℂ (k + 1))
    (hα : α.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E U) (k + 1) 0)
    (hc : mextDerivₗ 𝓘(ℝ, E) (k + 1) α = 0) :
    ∃ β : SmoothForm 𝓘(ℝ, E) U ℂ k,
      β.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E U) k 0 ∧
      (SmoothAlmostComplexStructure.ofComplexManifold E U).delBar β = 0 ∧
      mextDerivₗ 𝓘(ℝ, E) k β = α := by
  obtain ⟨a, ha, hae⟩ := α.isSmoothForm.exists_contDiffOn_opens
  have hac : ∀ x ∈ U, extDeriv a x = 0 := by
    apply (mextDeriv_opens_eq_zero_iff hae).1
    rw [← mextDerivₗ_apply]
    exact congrArg Subtype.val hc
  have htype : ∀ x ∈ U, (a x).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ E) (k + 1) 0 := by
    intro x hx
    have ht := hα.apply (⟨x, hx⟩ : U)
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at ht
    exact (hae ⟨x, hx⟩) ▸ ht
  have hJ (v : E) : (Complex.I • ContinuousLinearMap.id ℝ E)
      ((Complex.I • ContinuousLinearMap.id ℝ E) v) = -v := by
    change Complex.I • (Complex.I • v) = -v
    rw [← mul_smul, Complex.I_mul_I, neg_one_smul]
  obtain ⟨b, hb, -, hbd⟩ := hs.exists_contDiffOn_forall_extDeriv_eq_isOfType
    U.isOpen (by simp : 1 ≤ (⊤ : ℕ∞)) hJ ha hac htype
  let β₀ : RoughForm 𝓘(ℝ, E) U ℂ k := fun x ↦ b x
  have hb₀ : IsSmoothForm 𝓘(ℝ, E) ∞ β₀ :=
    (isSmoothForm_opens_iff (fun _ ↦ rfl)).2 hb
  let β : SmoothForm 𝓘(ℝ, E) U ℂ k := ⟨β₀, hb₀.mem_smoothBundleForms⟩
  have hβ : β.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E U) k 0 := by
    refine isOfType_iff_forall.2 ⟨by simp, fun x ↦ ?_⟩
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
    exact (hbd x x.property).2
  have hd : mextDerivₗ 𝓘(ℝ, E) k β = α := by
    apply Subtype.ext
    funext x
    simp only [mextDerivₗ_apply]
    change mextDeriv β₀ x = α.val x
    rw [mextDeriv_opens_eq_extDeriv (ω₀ := b) (fun _ ↦ rfl) x, (hbd x x.property).1, hae]
  refine ⟨β, hβ, ?_, hd⟩
  rw [hβ.delBar_eq, hd]
  -- Projection to type (k,1) of a form of type (k+1,0) vanishes.
  refine (ofComplexManifold E U).typeProjection_eq_zero_of_alternatingDerivation_eq_smul
    (isOfType_iff.mp hα).2 ?_
  intro h
  have h' := mul_right_cancel₀ Complex.I_ne_zero h
  push_cast at h'
  have hh : (1 : ℂ) = 0 := by linear_combination h' / 2
  exact one_ne_zero hh

end SmoothForm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **The holomorphic Poincaré lemma.** A closed smooth form of type `(k+1,0)` on a
complex manifold has, near every point, a `∂bar`-closed primitive of type `(k,0)`.
The type condition and closedness imply that `∂bar α = 0`. -/
theorem holomorphicPoincare {k : ℕ}
    (α : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1))
    (hα : α.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) (k + 1) 0)
    (hc : mextDerivₗ 𝓘(ℝ, E) (k + 1) α = 0) (x : M) :
    ∃ U : Opens M, x ∈ U ∧ ∃ β : SmoothForm 𝓘(ℝ, E) U ℂ k,
      β.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E U) k 0 ∧
      (SmoothAlmostComplexStructure.ofComplexManifold E U).delBar β = 0 ∧
      mextDerivₗ 𝓘(ℝ, E) k β = SmoothForm.mpullback Subtype.val contMDiff_subtypeVal α := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x) _ (mem_extChartAt_target (I := 𝓘(ℂ, E)) x)
  let B : Opens E := ⟨Metric.ball (extChartAt 𝓘(ℂ, E) x x) r, Metric.isOpen_ball⟩
  have hB' : (B : Set E) ⊆ (extChartAt 𝓘(ℂ, E) x).target := hB
  let U : Opens M := ⟨(chartAt E x).source ∩ (extChartAt 𝓘(ℂ, E) x) ⁻¹' B,
    isOpen_extChartAt_preimage (I := 𝓘(ℂ, E)) x B.isOpen⟩
  have hx : x ∈ U := ⟨mem_chart_source E x, Metric.mem_ball_self hr⟩
  let e := extChartAtRestrictDiffeomorph (I := 𝓘(ℂ, E)) ∞ x hB' (show
    (U : Set M) = (chartAt E x).source ∩ (extChartAt 𝓘(ℂ, E) x) ⁻¹' B from rfl)
  let er := e.restrictScalarsSelf ℝ
  have he : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E U)
      (SmoothAlmostComplexStructure.ofComplexManifold E B) er := by
    apply isPseudoholomorphic_ofComplexManifold_iff.mpr
    simpa only [er, Diffeomorph.coe_restrictScalarsSelf] using
      e.contMDiff.mdifferentiable (by simp)
  have hes : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E B)
      (SmoothAlmostComplexStructure.ofComplexManifold E U) er.symm := by
    apply isPseudoholomorphic_ofComplexManifold_iff.mpr
    simpa only [er, Diffeomorph.restrictScalarsSelf_symm, Diffeomorph.coe_restrictScalarsSelf] using
      e.symm.contMDiff.mdifferentiable (by simp)
  let αU := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal α
  have hαU : αU.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E U) (k + 1) 0 :=
    hα.mpullback contMDiff_subtypeVal (isPseudoholomorphic_ofComplexManifold_subtype_val U)
  let αB := SmoothForm.mpullback er.symm er.symm.contMDiff αU
  have hαB : αB.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E B) (k + 1) 0 :=
    hαU.mpullback er.symm.contMDiff hes
  have hcU : mextDerivₗ 𝓘(ℝ, E) (k + 1) αU = 0 := by
    rw [show αU = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal α from rfl,
      SmoothForm.mextDerivₗ_mpullback, hc, map_zero]
  have hcB : mextDerivₗ 𝓘(ℝ, E) (k + 1) αB = 0 := by
    rw [show αB = SmoothForm.mpullback er.symm er.symm.contMDiff αU from rfl,
      SmoothForm.mextDerivₗ_mpullback, hcU, map_zero]
  have hs : StarConvex ℝ (extChartAt 𝓘(ℂ, E) x x) (B : Set E) :=
    (convex_ball _ _).starConvex (Metric.mem_ball_self hr)
  obtain ⟨βB, hβB, hbarB, hdB⟩ :=
    SmoothForm.exists_isOfType_mextDeriv_eq_of_starConvex hs αB hαB hcB
  refine ⟨U, hx, SmoothForm.mpullback er er.contMDiff βB, hβB.mpullback er.contMDiff he, ?_, ?_⟩
  · rw [← SmoothAlmostComplexStructure.mpullback_delBar _ er.contMDiff he βB, hbarB, map_zero]
  · rw [SmoothForm.mextDerivₗ_mpullback, hdB]
    exact SmoothForm.mpullback_mpullback_symm er αU

end TauCeti
