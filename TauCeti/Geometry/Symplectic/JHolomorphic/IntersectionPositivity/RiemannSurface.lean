/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.HomologicalDegree
public import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity
public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
public import TauCeti.Topology.VectorBundle.Thom.Tube.Intersection
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Positivity of intersections of pseudoholomorphic curves on Riemann surfaces

Let `N` be a manifold of dimension four with a smooth almost complex structure `J`, not
necessarily integrable, let `u₀ : S₀ → N` be a pseudoholomorphic map from a Riemann surface,
immersed at `a₀`, and let `u : S → N` be a second pseudoholomorphic map from a Riemann surface
with `u z₀ = u₀ a₀`. Intersections of `u` with `u₀` near `u₀ a₀` are counted through a normal
coordinate of `u₀`: a complex-valued function `ν` near `u₀ a₀`, of class `C¹`, vanishing along
`u₀` near `a₀`, whose derivative orients the normal directions of `u₀` like `J`, that is
`Im (conj (dν n) dν (J n)) > 0` for some tangent vector `n`. The local intersection number of `u`
with `u₀` at `z₀` is the local index at `z₀` of `ν ∘ u`, for the canonical homological
orientations of `S` and of `ℂ` (`TauCeti.complexHomologicalOrientation`). It is positive unless
`ν ∘ u` vanishes near `z₀`
(`TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`), and `z₀` is then
an isolated zero of `ν ∘ u` (`TauCeti.eventually_nhdsNE_ne_zero_of_isPseudoholomorphic`). It is `1`
exactly when `u` is immersed at `z₀` and transverse to `u₀`, so a tangency or a critical point of
`u` counts at least twice
(`TauCeti.localIndex_complexHomologicalOrientation_eq_one_iff_of_isPseudoholomorphic`).

This is the global form of the positivity of intersections of pseudoholomorphic discs in a
normed space (`TauCeti.localIndex_pos_of_cauchyRiemann`), as
`TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface` globalizes the local theory of
coincidences. Both curves are read in the charts of `S₀` and `S` at `a₀` and `z₀` and in the
chart `ψ` of `N` at their common value, where they solve the Cauchy–Riemann equation for the
structure `J` read in `ψ`
(`TauCeti.exists_cauchyRiemann_extChartAt_of_isPseudoholomorphic_of_apply_eq`). The normal
coordinate is read as `ν ∘ ψ⁻¹`, strictly differentiable at the chart point with derivative the
manifold derivative of `ν` (`mvfderiv`), and at the chart point the structure read in `ψ` is
`J (u₀ a₀)`, so the orientation condition holds in coordinates. The local index of `ν ∘ u` on `S`
is the local index on `ℂ` of its coordinate expression
(`TauCeti.RiemannSurface.exists_eventuallyEq_and_localIndex_complexHomologicalOrientation_eq`).

**Tubes.** Let `Φ` be a tube around `f : B → N` on an oriented plane bundle, and let `g : S → N`
meet the core `f(B)` at an isolated point `z`. The evaluation of the tubular extension of the Thom
class on `g_*[S]` is a sum of local terms at the intersection points
(`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`), and each
term is the local index of the coordinate `c` of a lift of `g` into the tube, in a frame carrying
the complex orientation to that of the bundle
(`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex`). When
`g` is pseudoholomorphic, the core is traced near `g z` by an immersed pseudoholomorphic curve, and
`c` is near `z` a normal coordinate `ν ∘ g` as above, that local term is positive
(`TauCeti.localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic`). This is the
positivity hypothesis of
`TauCeti.HomologicalOrientation.card_le_evalFundamentalClass_tubeExtension`, by which the evaluation
bounds the number of intersection points. Whether a given tube has a
frame coordinate of this kind, of class `C¹` and oriented by `J` along the core, is a property of
the tube that is not discussed here.

## Main results

* `TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`: the local
  intersection number of a pseudoholomorphic curve with an immersed one, measured by a normal
  coordinate oriented by `J`, is positive unless the curve lies in the zero set of the coordinate
  near the point.
* `TauCeti.localIndex_complexHomologicalOrientation_eq_one_iff_of_isPseudoholomorphic`: it is `1` if
  and only if the curves are transverse at the point.
* `TauCeti.eventually_nhdsNE_ne_zero_of_isPseudoholomorphic`: if the curve does not lie in the zero
  set of the coordinate near the point, the intersection point is an isolated zero of the normal
  coordinate along the curve.
* `TauCeti.localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic`: the local
  intersection number of a pseudoholomorphic curve with the pseudoholomorphic core of a tube is
  positive when the frame coordinate is such a normal coordinate.
* `TauCeti.localEval_tubeCohomologyIso_inv_thomClass_eq_one_iff_of_isPseudoholomorphic`: it is
  `1` if and only if the curve is transverse to the core at the point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 and Appendix E.2 (positivity of
  intersections).
-/

public section

open Bundle Set Filter Topology Function Module ComplexConjugate
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S₀ : Type*} {S : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) ∞ S₀]
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Curve

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N}

omit [IsManifold 𝓘(ℂ) ∞ S₀] [IsManifold I ∞ N] [I.Boundaryless] in
/-- The range of the manifold derivative of `u` at `z` is that of the derivative of its expression
in the preferred charts at `z` and at `y = u z`. -/
private theorem range_mfderiv_eq_range_fderiv {u : S₀ → N} {z : S₀} {y : N}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z) (hy : u z = y) :
    ((mfderiv 𝓘(ℝ, ℂ) I u z).range : Submodule ℝ E) =
      (fderiv ℝ (extChartAt I y ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) z).symm)
        (extChartAt 𝓘(ℝ, ℂ) z z)).range := by
  subst hy
  rw [hu.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  -- The identifications of the tangent spaces with their models are the identity.
  rfl

omit [T2Space S] in
/-- The core of `TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`, read
in the charts `φ` of `S` at `z₀` and `ψ` of `N` at `u₀ a₀`: a continuous `G : ℂ → ℂ` agreeing near
`φ z₀` with the coordinate expression `ν ∘ ψ⁻¹ ∘ ψ ∘ u ∘ φ⁻¹` of `ν ∘ u`, and not vanishing
identically there, has positive local index at `φ z₀`. The index is `1` exactly when `u₀` and `u`
are transverse. -/
private theorem localIndex_pos_and_eq_one_iff_of_eventually_eq_comp_extChartAt_symm
    (hE : finrank ℝ E = 4) {u₀ : S₀ → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀) {a₀ : S₀}
    (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S} (huz₀ : u z₀ = u₀ a₀)
    {ν : N → ℂ} (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    {G : C(ℂ, ℂ)}
    (hG : ∀ᶠ ζ in 𝓝 (extChartAt 𝓘(ℝ, ℂ) z₀ z₀), G ζ = ((ν ∘ (extChartAt I (u₀ a₀)).symm) ∘
      (extChartAt I (u₀ a₀) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) z₀).symm)) ζ) :
    ((∃ᶠ ζ in 𝓝 (extChartAt 𝓘(ℝ, ℂ) z₀ z₀), G ζ ≠ 0) →
      0 < (complexHomologicalOrientation ℂ).localIndex (complexHomologicalOrientation ℂ) G
        (extChartAt 𝓘(ℝ, ℂ) z₀ z₀)) ∧
      ((complexHomologicalOrientation ℂ).localIndex (complexHomologicalOrientation ℂ) G
          (extChartAt 𝓘(ℝ, ℂ) z₀ z₀) = 1 ↔
        IsCompl ((mfderiv 𝓘(ℝ, ℂ) I u₀ a₀).range : Submodule ℝ E)
          ((mfderiv 𝓘(ℝ, ℂ) I u z₀).range : Submodule ℝ E)) := by
  -- By elliptic regularity, the `C¹` curve `u₀` is of class `C²`.
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ S₀›
  have hu₀2 := hJu₀.contMDiff_two hu₀
  -- Read both curves in the preferred charts at `a₀`, at `z₀` and at their common image point.
  obtain ⟨B₀, B, hB₀o, ha₀B, -, hB₀s, hmaps₀, hcd₀, hCR₀, hdw₀, hBo, hz₀B, -, hcd, hCR⟩ :=
    exists_cauchyRiemann_extChartAt_of_isPseudoholomorphic_of_apply_eq hu₀2 hJu₀ hu hJu hdu₀ huz₀
  set ψ := extChartAt I (u₀ a₀)
  set φ₀ := extChartAt 𝓘(ℝ, ℂ) a₀
  -- The normal coordinate read in the chart of `N` is strictly differentiable at the chart point,
  -- with derivative the manifold derivative of `ν`, and it vanishes along `u₀` near `a₀`.
  have hνs : HasStrictFDerivAt (ν ∘ ψ.symm) (mvfderiv I ν (u₀ a₀))
      ((ψ ∘ u₀ ∘ φ₀.symm) (φ₀ a₀)) := by
    rw [comp_apply, comp_apply, extChartAt_to_inv, mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact hν.contDiffAt_comp_extChartAt_symm.hasStrictFDerivAt_fderiv one_ne_zero
  have hLn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) *
      mvfderiv I ν (u₀ a₀) (J.inChart (u₀ a₀) ((ψ ∘ u₀ ∘ φ₀.symm) (φ₀ a₀)) n)).im := by
    rwa [comp_apply, comp_apply, extChartAt_to_inv, J.inChart_extChartAt_self]
  have hν₀' : ∀ᶠ a in 𝓝 (φ₀ a₀), (ν ∘ ψ.symm) ((ψ ∘ u₀ ∘ φ₀.symm) a) = 0 := by
    have ht := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) a₀).tendsto
    rw [extChartAt_to_inv] at ht
    filter_upwards [ht.eventually hν₀, hB₀o.mem_nhds ha₀B] with a ha haB
    rwa [comp_apply, comp_apply, comp_apply, ψ.left_inv (hB₀s a haB)]
  have huz₀' : (ψ ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) z₀).symm) (extChartAt 𝓘(ℝ, ℂ) z₀ z₀) =
      (ψ ∘ u₀ ∘ φ₀.symm) (φ₀ a₀) := by
    simp only [comp_apply, φ₀, extChartAt_to_inv, huz₀]
  have hJψ := (J.contDiffOn_inChart (u₀ a₀)).of_le (m := 2) (by simp)
  have hsq := fun z (hz : z ∈ B₀) v ↦ J.inChart_inChart (u₀ a₀) (hmaps₀ hz) v
  refine ⟨localIndex_pos_of_cauchyRiemann hE (complexHomologicalOrientation ℂ) hB₀o
    (isOpen_extChartAt_target (u₀ a₀)) ha₀B le_rfl hcd₀ hJψ hmaps₀ hsq hCR₀ hdw₀ hBo hz₀B hcd hCR
    huz₀' hνs hν₀' hLn hG, ?_⟩
  rw [range_mfderiv_eq_range_fderiv (hu₀.mdifferentiable one_ne_zero a₀) rfl,
    range_mfderiv_eq_range_fderiv (hu.mdifferentiable one_ne_zero z₀) huz₀]
  exact localIndex_eq_one_iff_of_cauchyRiemann hE (complexHomologicalOrientation ℂ) hB₀o
    (isOpen_extChartAt_target (u₀ a₀)) ha₀B le_rfl hcd₀ hJψ hmaps₀ hsq hCR₀ hdw₀ hBo hz₀B hcd hCR
    huz₀' hνs hν₀' hLn hG

/-- The two theorems below on the local intersection number, whose hypotheses are stated and
explained there. -/
private theorem localIndex_pos_and_eq_one_iff_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {u₀ : S₀ → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀) {a₀ : S₀}
    (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S} (huz₀ : u z₀ = u₀ a₀)
    {ν : N → ℂ} (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    {f : C(S, ℂ)} (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) :
    ((∃ᶠ z in 𝓝 z₀, f z ≠ 0) →
      0 < (complexHomologicalOrientation S).localIndex (complexHomologicalOrientation ℂ) f z₀) ∧
      ((complexHomologicalOrientation S).localIndex (complexHomologicalOrientation ℂ) f z₀ = 1 ↔
        IsCompl ((mfderiv 𝓘(ℝ, ℂ) I u₀ a₀).range : Submodule ℝ E)
          ((mfderiv 𝓘(ℝ, ℂ) I u z₀).range : Submodule ℝ E)) := by
  set ψ := extChartAt I (u₀ a₀)
  set φ := extChartAt 𝓘(ℝ, ℂ) z₀
  -- The local index of `f` on `S` is the local index on `ℂ` of a continuous map `G` agreeing with
  -- the coordinate expression `ν ∘ ψ⁻¹ ∘ ψ ∘ u ∘ φ⁻¹` of `ν ∘ u` near the chart image of `z₀`.
  have hφc : ⇑φ = ⇑(chartAt ℂ z₀) := by simp [φ]
  have hcoord : ∀ᶠ y in 𝓝 z₀, ((ν ∘ ψ.symm) ∘ (ψ ∘ u ∘ φ.symm)) (chartAt ℂ z₀ y) = f y := by
    have hus : ψ.source ∈ 𝓝 (u z₀) := by rw [huz₀]; exact extChartAt_source_mem_nhds (u₀ a₀)
    filter_upwards [hf, hu.continuous.continuousAt.preimage_mem_nhds hus,
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) z₀] with y hfy hy hys
    rw [← hφc, comp_apply, comp_apply, comp_apply, comp_apply, φ.left_inv hys, ψ.left_inv hy,
      hfy]
  obtain ⟨G, hG, hGi⟩ :=
    RiemannSurface.exists_eventuallyEq_and_localIndex_complexHomologicalOrientation_eq f hcoord
  rw [hφc.symm] at hG
  rw [hGi, ← hφc]
  obtain ⟨hpos, hone⟩ := localIndex_pos_and_eq_one_iff_of_eventually_eq_comp_extChartAt_symm hE hu₀
    hJu₀ hdu₀ hu hJu huz₀ hν hν₀ hn hG
  refine ⟨fun hne ↦ hpos ?_, hone⟩
  -- `f` does not vanish identically near `z₀`, and `G ∘ φ` agrees with it there.
  have hGf : ∀ᶠ y in 𝓝 z₀, G (φ y) = f y := by
    filter_upwards [(continuousAt_extChartAt z₀).eventually hG, hcoord] with y hy hy'
    rw [hy, ← hy', hφc]
  exact (continuousAt_extChartAt z₀).tendsto.frequently
    (hne.and_eventually hGf |>.mono fun y ⟨hy, hy'⟩ ↦ hy' ▸ hy)

/-- **Positivity of intersections of pseudoholomorphic curves.** Let `N` be a manifold of
dimension four with a smooth almost complex structure `J`, let `u₀ : S₀ → N` be a
pseudoholomorphic map of class `C¹` from a Riemann surface, immersed at `a₀`, and let `u : S → N`
be a pseudoholomorphic map of class `C¹` from a Hausdorff Riemann surface with `u z₀ = u₀ a₀`.
Let `ν : N → ℂ` be of class `C¹` at `u₀ a₀` and vanish along `u₀` near `a₀`, with derivative
`L = dν` orienting the normal directions like `J`: `Im (conj (L n) L (J n)) > 0` for some `n`.
If `f : S → ℂ` is continuous and agrees with `ν ∘ u` near `z₀`, and does not vanish identically
near `z₀`, then its local index at `z₀`, for the canonical homological orientations of `S` and
of `ℂ`, is positive. This is the local intersection number of `u` with `u₀` at `z₀`, measured by
the normal coordinate `ν`. -/
theorem localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {u₀ : S₀ → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀) {a₀ : S₀}
    (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S} (huz₀ : u z₀ = u₀ a₀)
    {ν : N → ℂ} (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    {f : C(S, ℂ)} (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) (hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0) :
    0 < (complexHomologicalOrientation S).localIndex (complexHomologicalOrientation ℂ) f z₀ :=
  (localIndex_pos_and_eq_one_iff_of_isPseudoholomorphic hE hu₀ hJu₀ hdu₀ hu hJu huz₀ hν hν₀ hn
    hf).1 hne

/-- **The local intersection number is `1` exactly at a transverse intersection.** In the setting of
`TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`, except that the
normal coordinate `f` of `u` may vanish identically near `z₀`, the local index of `f` at `z₀` is `1`
if and only if the tangent plane of `u₀` at `a₀` and the range of `du (z₀)` are complementary. So
the local intersection number of `u` with `u₀` at an isolated intersection is at least `2` if the
curves are tangent there, or if `z₀` is a critical point of `u`. -/
theorem localIndex_complexHomologicalOrientation_eq_one_iff_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {u₀ : S₀ → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀) {a₀ : S₀}
    (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S} (huz₀ : u z₀ = u₀ a₀)
    {ν : N → ℂ} (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    {f : C(S, ℂ)} (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) :
    (complexHomologicalOrientation S).localIndex (complexHomologicalOrientation ℂ) f z₀ = 1 ↔
      IsCompl ((mfderiv 𝓘(ℝ, ℂ) I u₀ a₀).range : Submodule ℝ E)
        ((mfderiv 𝓘(ℝ, ℂ) I u z₀).range : Submodule ℝ E) :=
  (localIndex_pos_and_eq_one_iff_of_isPseudoholomorphic hE hu₀ hJu₀ hdu₀ hu hJu huz₀ hν hν₀ hn hf).2

/-- **Intersections of pseudoholomorphic curves are isolated.** Under the hypotheses of
`TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`, the intersection
point `z₀` is an isolated zero of the normal coordinate `f` of `u`: a pseudoholomorphic curve which
does not lie in the zero set of the normal coordinate near `z₀` meets it near `z₀` only at `z₀`. -/
theorem eventually_nhdsNE_ne_zero_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {u₀ : S₀ → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀) {a₀ : S₀}
    (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S} (huz₀ : u z₀ = u₀ a₀)
    {ν : N → ℂ} (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    {f : C(S, ℂ)} (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) (hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
  have hpos := localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic hE hu₀ hJu₀
    hdu₀ hu hJu huz₀ hν hν₀ hn hf hne
  have hfz₀ : f z₀ = 0 := by rw [hf.self_of_nhds, huz₀, hν₀.self_of_nhds]
  by_contra h
  rw [(complexHomologicalOrientation S).localIndex_of_frequently_eq _ f
    (by simpa [hfz₀] using h)] at hpos
  exact hpos.false

end Curve

/-! ### Intersections with the core of a tube -/

section Tube

variable {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N}

omit [ChartedSpace H N] in
/-- The local evaluation of the Thom class at an isolated intersection point is the local index of
the frame coordinate `c`, for the canonical orientations, and `c` does not vanish identically near
that point. -/
private theorem localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex_and_frequently_ne
    {B : Type} [TopologicalSpace B] {F : B → Type}
    [TopologicalSpace (TotalSpace ℂ F)] [∀ b, AddCommMonoid (F b)] [∀ b, Module ℝ (F b)]
    [∀ b, TopologicalSpace (F b)] [FiberBundle ℂ F] [VectorBundle ℝ ℂ F]
    (oF : VectorBundleOrientation ℂ F (Fin 2)) {f : C(B, N)} {Φ : C(TotalSpace ℂ F, N)}
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection ℂ F b) = f b) (hf : IsClosed (range f))
    (g : C(S, N)) {z : S} (hgz : g z ∈ range f)
    (U : TopologicalSpace.Opens S) (hz : z ∈ U) (hUz : ∀ x ∈ U, g x ∈ range f → x = z)
    (h : C(U, TotalSpace ℂ F)) (hh : ∀ x, Φ (h x) = g x) (φ : ∀ x, ℂ ≃L[ℝ] F (h x).proj)
    (hφ : Continuous fun q : U × ℂ ↦ TotalSpace.mk' ℂ (h q.1).proj (φ q.1 q.2))
    (hoφ : ∀ x, Complex.orientation.map (Fin 2) (φ x).toLinearEquiv = oF (h x).proj)
    (c : C(U, ℂ)) (hc : ∀ x, φ x (c x) = (h x).snd) :
    ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ F hΦ
        hΦf hf 2).inv (oF.thomClass Complex.finrank_real_complex)) g z).down =
        (complexHomologicalOrientation U).localIndex (complexHomologicalOrientation ℂ) c ⟨z, hz⟩ ∧
      ∃ᶠ x in 𝓝 (⟨z, hz⟩ : U), c x ≠ 0 := by
  refine ⟨by rw [HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex oF
    (complexHomologicalOrientation S) hΦ hΦf hf Complex.finrank_real_complex
    (complexHomologicalOrientation ℂ) complexHomologicalOrientation_complex_zero g hgz U hz hUz h
    hh φ hφ hoφ c hc, comap_subtypeVal_complexHomologicalOrientation], ?_⟩
  -- The frame coordinate vanishes only at `z`, and `z` is not isolated in `U`.
  have hcS : ∀ x ∉ ({⟨z, hz⟩} : Set U), c x ≠ 0 := fun x hx h0 ↦
    snd_ne_zero_of_tube_apply_eq hΦf g hz hUz hh x hx (by rw [← hc x, h0, map_zero])
  have := ChartedSpace.perfectSpace (H := ℂ) (X := U)
  exact (eventually_nhdsWithin_of_forall (s := {⟨z, hz⟩}ᶜ)
    fun x hx ↦ hcS x hx).frequently.filter_mono nhdsWithin_le_nhds

/-- **Local intersection numbers with the pseudoholomorphic core of a tube are positive.** Let
`Φ` be a tube around `f : B → N` on an oriented plane bundle `F` with model fibre `ℂ`, in a
manifold `N` of dimension four with a smooth almost complex structure `J`, and let `g : S → N` be
a pseudoholomorphic map of class `C¹` from a Hausdorff Riemann surface meeting the core `f(B)` at
`z`. Let `U` be an open neighbourhood of `z` that `g` maps into `f(B)` only at `z`, `h : U → F` a
lift of `g` through `Φ`, and `c : U → ℂ` the coordinate of `h` in a continuous frame carrying the
complex orientation to the orientation of `F`. Suppose that near `g z` the core is traced by a
pseudoholomorphic map `u₀`, of class `C¹` and immersed at `a₀`, and that near `z` the frame
coordinate is `ν ∘ g` for a function `ν : N → ℂ` of class `C¹` at `g z`, vanishing along `u₀` near
`a₀`, whose derivative orients the normal directions like `J`. Then the local evaluation along `g`
at `z` of the Thom class of `F`, the local intersection number of `g` with `f` at `z` for the
canonical homological orientation of `S`, is positive. -/
theorem localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {B : Type} [TopologicalSpace B] {F : B → Type}
    [TopologicalSpace (TotalSpace ℂ F)] [∀ b, AddCommMonoid (F b)] [∀ b, Module ℝ (F b)]
    [∀ b, TopologicalSpace (F b)] [FiberBundle ℂ F] [VectorBundle ℝ ℂ F]
    (oF : VectorBundleOrientation ℂ F (Fin 2)) {f : C(B, N)} {Φ : C(TotalSpace ℂ F, N)}
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection ℂ F b) = f b) (hf : IsClosed (range f))
    (g : C(S, N)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {z : S} (hgz : g z ∈ range f)
    (U : TopologicalSpace.Opens S) (hz : z ∈ U) (hUz : ∀ x ∈ U, g x ∈ range f → x = z)
    (h : C(U, TotalSpace ℂ F)) (hh : ∀ x, Φ (h x) = g x) (φ : ∀ x, ℂ ≃L[ℝ] F (h x).proj)
    (hφ : Continuous fun q : U × ℂ ↦ TotalSpace.mk' ℂ (h q.1).proj (φ q.1 q.2))
    (hoφ : ∀ x, Complex.orientation.map (Fin 2) (φ x).toLinearEquiv = oF (h x).proj)
    (c : C(U, ℂ)) (hc : ∀ x, φ x (c x) = (h x).snd) {u₀ : S₀ → N}
    (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₀) (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀)
    {a₀ : S₀} (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) (hga₀ : g z = u₀ a₀) {ν : N → ℂ}
    (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    (hcν : ∀ᶠ x in 𝓝 (⟨z, hz⟩ : U), c x = ν (g x)) :
    0 < ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ F hΦ
        hΦf hf 2).inv (oF.thomClass Complex.finrank_real_complex)) g z).down := by
  obtain ⟨h_eq, hne⟩ := localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex_and_frequently_ne oF
    hΦ hΦf hf g hgz U hz hUz h hh φ hφ hoφ c hc
  rw [h_eq]
  exact localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic hE hu₀ hJu₀ hdu₀
    (hg.comp contMDiff_subtypeVal)
    (hJg.comp (isPseudoholomorphic_ofComplexManifold_subtype_val U)) (z₀ := ⟨z, hz⟩) hga₀ hν hν₀
    hn hcν hne

/-- **The local intersection number with the pseudoholomorphic core of a tube is `1` exactly at a
transverse intersection.** In the setting of
`TauCeti.localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic`, the local
intersection number of `g` with `f` at `z` is `1` if and only if the tangent plane of the core,
traced by `u₀`, and the range of `dg (z)` are complementary. So it is at least `2` if `g` is tangent
to the core at `z`, or if `z` is a critical point of `g`. -/
theorem localEval_tubeCohomologyIso_inv_thomClass_eq_one_iff_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {B : Type} [TopologicalSpace B] {F : B → Type}
    [TopologicalSpace (TotalSpace ℂ F)] [∀ b, AddCommMonoid (F b)] [∀ b, Module ℝ (F b)]
    [∀ b, TopologicalSpace (F b)] [FiberBundle ℂ F] [VectorBundle ℝ ℂ F]
    (oF : VectorBundleOrientation ℂ F (Fin 2)) {f : C(B, N)} {Φ : C(TotalSpace ℂ F, N)}
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection ℂ F b) = f b) (hf : IsClosed (range f))
    (g : C(S, N)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {z : S} (hgz : g z ∈ range f)
    (U : TopologicalSpace.Opens S) (hz : z ∈ U) (hUz : ∀ x ∈ U, g x ∈ range f → x = z)
    (h : C(U, TotalSpace ℂ F)) (hh : ∀ x, Φ (h x) = g x) (φ : ∀ x, ℂ ≃L[ℝ] F (h x).proj)
    (hφ : Continuous fun q : U × ℂ ↦ TotalSpace.mk' ℂ (h q.1).proj (φ q.1 q.2))
    (hoφ : ∀ x, Complex.orientation.map (Fin 2) (φ x).toLinearEquiv = oF (h x).proj)
    (c : C(U, ℂ)) (hc : ∀ x, φ x (c x) = (h x).snd) {u₀ : S₀ → N}
    (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₀) (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀)
    {a₀ : S₀} (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) (hga₀ : g z = u₀ a₀) {ν : N → ℂ}
    (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    (hcν : ∀ᶠ x in 𝓝 (⟨z, hz⟩ : U), c x = ν (g x)) :
    ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ F hΦ
        hΦf hf 2).inv (oF.thomClass Complex.finrank_real_complex)) g z).down = 1 ↔
      IsCompl ((mfderiv 𝓘(ℝ, ℂ) I u₀ a₀).range : Submodule ℝ E)
        ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E) := by
  rw [(localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex_and_frequently_ne oF
    hΦ hΦf hf g hgz U hz hUz h hh φ hφ hoφ c hc).1]
  have key := localIndex_complexHomologicalOrientation_eq_one_iff_of_isPseudoholomorphic hE hu₀ hJu₀
    hdu₀ (hg.comp contMDiff_subtypeVal)
    (hJg.comp (isPseudoholomorphic_ofComplexManifold_subtype_val U)) (z₀ := ⟨z, hz⟩) hga₀ hν hν₀
    hn hcν
  rwa [Manifold.range_mfderiv_comp_subtype_val] at key

end Tube

end TauCeti
