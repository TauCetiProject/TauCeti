/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Basic
public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Sequence
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The Cartan form of a first-jet bundle

Let `V → M` be a `C¹` vector bundle with model fibre `F` over a manifold modelled on `E`. The
total space of its first-jet bundle `J¹V` is a manifold, and the chart of the total space at a
first jet `j` over `x` gives coordinates `(q, z, A)`: the base point read in the chart of `M` at
`x`, and the value and the derivative coordinates in the trivialization of `J¹V` at `x`. The
**Cartan form** of `J¹V` (`TauCeti.FirstJetBundle.cartanForm`) is the `Vₓ`-valued covector on
`T_j J¹V` which reads `dz - A dq` in this chart: it sends a tangent vector `(u, w, B)` to `w - A u`,
read back in `Vₓ`, where `A` is the derivative coordinate of `j`. Its kernel is the **Cartan
distribution** (`TauCeti.FirstJetBundle.cartanDistribution`), the hyperplane field `dz = A dq`
(`TauCeti.FirstJetBundle.mem_cartanDistribution_iff`). The Cartan form is onto `Vₓ`
(`TauCeti.FirstJetBundle.cartanForm_surjective`).

The definition reads each point in its own chart, so the content of this file is that the Cartan
form is the same in every chart: read in the trivialization of `V` at any `b₀` whose first-jet
chart domain contains the base point of `j`, it is the coordinate form `dz' - A' dq'` of the chart
at `b₀` (`TauCeti.FirstJetBundle.continuousLinearMapAt_cartanForm`). The coordinates of the two
charts are related by the first-jet transition maps: `q' = φ(q)` for the change of charts `φ`,
`z' = g(q) z` for the coordinate change `g` of `V`, and `A' ∘ dφ = dg(·) z + g A` by the product
rule (`TauCeti.Manifold.mvfderiv_extChartAt_proj_apply`,
`TauCeti.FirstJetBundle.mvfderiv_trivializationAt_snd_fst_apply`,
`TauCeti.FirstJetBundle.trivializationAt_snd_snd_tangentCoordChange`). So

`dz' - A' dq' = dg(dq) z + g dz - dg(dq) z - g A dq = g (dz - A dq)`,

and the Cartan hyperplanes defined in the two charts agree. In the charts of the total space of
`J¹V` this says that near each first jet `j₀` the Cartan distribution is the preimage, under the
derivative of the chart at `j₀`, of the kernel of the coordinate form `dz - A dq`
(`TauCeti.FirstJetBundle.coordCartanForm_mvfderiv_extChartAt`,
`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mvfderiv_extChartAt`).

The Cartan distribution is the distribution of the first jets of sections. A differentiable
section `σ` of `J¹V` is tangent to it at `x` exactly when `σ x` is the first jet at `x` of its
value section `y ↦ value (σ y)` (`TauCeti.FirstJetBundle.mfderiv_mem_cartanDistribution_iff`):
read in the trivialization at `x`, the tangent vector `(u, dz(u), dA(u))` of the graph lies in
`dz = A dq` exactly when the derivative of the value coordinate is the derivative coordinate. So
the sections of `J¹V` horizontal for the Cartan distribution are exactly the first-jet extensions
of sections of `V` (`TauCeti.FirstJetBundle.isHorizontalMap_cartanDistribution_iff`), and in
particular the graph of the first jet `y ↦ j¹s(y)` of a section is tangent to it
(`TauCeti.FirstJetBundle.mfderiv_jet_mem_cartanDistribution`).

## Main definitions

* `TauCeti.FirstJetBundle.coordCartanForm A`: the coordinate Cartan form `(u, w, B) ↦ w - A u`.
* `TauCeti.FirstJetBundle.cartanForm`: the `V`-valued Cartan form of `J¹V`.
* `TauCeti.FirstJetBundle.cartanDistribution`: its kernel.

## Main results

* `TauCeti.FirstJetBundle.continuousLinearMapAt_cartanForm`: the Cartan form in an arbitrary
  first-jet chart.
* `TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mvfderiv_extChartAt`: the Cartan
  distribution in the charts of the total space of `J¹V`.
* `TauCeti.FirstJetBundle.mfderiv_mem_cartanDistribution_iff`: the graph criterion, a section of
  `J¹V` is tangent to the Cartan distribution at a point exactly when it is there the first jet of
  its value section.
* `TauCeti.FirstJetBundle.isHorizontalMap_cartanDistribution_iff`: the horizontal sections of
  `J¹V` are the first-jet extensions of sections of `V`.
* `TauCeti.FirstJetBundle.mfderiv_jet_mem_cartanDistribution`: first jets of sections are tangent
  to the Cartan distribution.
* `TauCeti.FirstJetBundle.zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff`: the Cartan
  distribution along the zero section, in the canonical splitting `TₓM × J¹Vₓ`.
* `TauCeti.FirstJetBundle.exists_eq_zeroSectionTangentEquiv_symm_ofDeriv`: every vector of the
  Cartan distribution at a zero jet is `(a, B)` for a tangent vector `a` and a homomorphism `B`.
* `TauCeti.FirstJetBundle.mvfderiv_trivializationAt_snd_fst_zeroSection`: along the zero section,
  the differential of the value coordinate of a first-jet chart is the Cartan form.

## References

* D. J. Saunders, *The Geometry of Jet Bundles*, London Math. Soc. Lecture Note Series 142,
  Chapter 4 (first-order jet bundles and their contact structure).
* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.16–12.17.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology

namespace TauCeti

namespace FirstJetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The **coordinate Cartan form** at a point of a first-jet chart whose derivative coordinate is
`A`: the linear map `(u, w, B) ↦ w - A u` on the model `E × (F × (E →L[𝕜] F))` of the tangent
spaces of `J¹V`. Its kernel is the Cartan hyperplane `dz = A dq`, where `q`, `z` and `A` are the
base, value and derivative coordinates. -/
def coordCartanForm (A : E →L[𝕜] F) : E × (F × (E →L[𝕜] F)) →L[𝕜] F :=
  (ContinuousLinearMap.fst 𝕜 F (E →L[𝕜] F)).comp (ContinuousLinearMap.snd 𝕜 E _) -
    A.comp (ContinuousLinearMap.fst 𝕜 E (F × (E →L[𝕜] F)))

/-- The coordinate Cartan form is the value projection minus `A` composed with the base
projection. -/
theorem coordCartanForm_def (A : E →L[𝕜] F) :
    coordCartanForm A = (ContinuousLinearMap.fst 𝕜 F (E →L[𝕜] F)).comp
      (ContinuousLinearMap.snd 𝕜 E _) - A.comp (ContinuousLinearMap.fst 𝕜 E (F × (E →L[𝕜] F))) :=
  (rfl)

/-- The coordinate Cartan form sends `(u, w, B)` to `w - A u`. -/
@[simp]
theorem coordCartanForm_apply (A : E →L[𝕜] F) (w : E × (F × (E →L[𝕜] F))) :
    coordCartanForm A w = w.2.1 - A w.1 :=
  (rfl)

variable (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

variable (I F) in
/-- The **Cartan form** of the first-jet bundle `J¹V`, at a first jet `j` over `x`: the
`Vₓ`-valued covector on `T_j J¹V` which, read in the chart at `j`, sends `(u, w, B)` to
`w - A u`, where `A` is the derivative coordinate of `j`. It measures how far a tangent vector is
from being tangent to the graph of the first jet of a section: its kernel is the Cartan
hyperplane `dz = A dq`. -/
def cartanForm (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j →L[𝕜] V j.proj :=
  (trivializationAt F V j.proj).symmL 𝕜 j.proj ∘L coordCartanForm j.snd.2

variable {V} in
/-- The Cartan form at `j` sends a tangent vector `(u, w, B)`, read in the chart at `j`, to
`w - A u`, for the derivative coordinate `A` of `j`, read back in `V` through the trivialization
at the base point. -/
@[simp]
theorem cartanForm_apply (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V))
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    cartanForm I F V j v = (trivializationAt F V j.proj).symmL 𝕜 j.proj (v.2.1 - j.snd.2 v.1) :=
  (rfl)

variable {V} in
/-- The Cartan form at a first jet `j` over `x` is onto `Vₓ`: it takes every value on vertical
vectors `(0, w, 0)`. So it identifies the quotient of `T_j J¹V` by the Cartan hyperplane with
`Vₓ`. -/
theorem cartanForm_surjective (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    Function.Surjective (cartanForm I F V j) := fun y ↦ by
  -- The vertical vector is named as a tangent vector through an equation `he`, which exposes the
  -- model vector across the `TangentSpace` type synonym when rewriting.
  obtain ⟨e, he⟩ : ∃ e : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j,
      e = ((0, (trivializationAt F V j.proj).continuousLinearMapAt 𝕜 j.proj y, 0) :
        E × (F × (E →L[𝕜] F))) := ⟨_, rfl⟩
  refine ⟨e, ?_⟩
  rw [cartanForm_apply, he]
  simpa using (trivializationAt F V j.proj).symmL_continuousLinearMapAt (R := 𝕜)
    (mem_baseSet_trivializationAt F V j.proj) y

/-- On a trivial bundle `M × F`, the Cartan form at a first jet `j` sends a tangent vector
`(u, w, B)`, read in the chart at `j`, to `w - A u` for the derivative coordinate `A` of `j`, with
no trivialization to read it back through. -/
theorem cartanForm_trivial_apply
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F (Trivial M F)))
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    cartanForm I F (Trivial M F) j v = v.2.1 - j.snd.2 v.1 := by
  rw [cartanForm_apply]
  simp only [Trivial.fiberBundle_trivializationAt']
  exact (Trivialization.symmL_apply (R := 𝕜) _ (mem_univ _) _).trans
    (Trivial.trivialization_symm_apply M F _ _)

variable {V}

/-- The value coordinate change of `V` from the trivialization at `b` to the one at `b₀`, as a
function of the base point, has as derivative at `b` the derivative of `fiberCoordChange` composed
with the tangent coordinate change from the chart at `b` to the chart at `b₀`. -/
theorem mvfderiv_coordChangeL_apply {b b₀ : M} (hb : b ∈ baseSet (H := H) F V b₀)
    (u : TangentSpace I b) :
    mvfderiv I (fun x ↦ ((trivializationAt F V b).coordChangeL 𝕜 (trivializationAt F V b₀) x :
        F →L[𝕜] F)) b u =
      fderivWithin 𝕜 (fiberCoordChange I F V b b₀) (range I) (extChartAt I b₀ b)
        (tangentCoordChange I b b₀ b u) := by
  have hbb := mem_baseSet_trivializationAt F V b
  have hsrc : b ∈ (chartAt H b₀).source := ((mem_baseSet_iff F V).1 hb).2
  -- Near `b` the coordinate change is `fiberCoordChange` read through the chart at `b₀`.
  have hev : (fun x ↦ ((trivializationAt F V b).coordChangeL 𝕜 (trivializationAt F V b₀) x :
      F →L[𝕜] F)) =ᶠ[𝓝 b] fiberCoordChange I F V b b₀ ∘ extChartAt I b₀ := by
    filter_upwards [(chartAt H b₀).open_source.mem_nhds hsrc] with x hx
    exact (fiberCoordChange_extChartAt hx).symm
  have hf : HasMFDerivWithinAt 𝓘(𝕜, E) 𝓘(𝕜, F →L[𝕜] F) (fiberCoordChange I F V b b₀) (range I)
      (extChartAt I b₀ b) (fderivWithin 𝕜 (fiberCoordChange I F V b b₀) (range I)
        (extChartAt I b₀ b)) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (hasFDerivWithinAt_fiberCoordChange hbb hb)
  have hcomp := (hf.comp b (hasMFDerivAt_extChartAt (I := I) hsrc).hasMFDerivWithinAt
    fun x _ ↦ mem_range_self _).hasMFDerivAt (s := univ) univ_mem
  rw [hev.mvfderiv_eq, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, hcomp.mfderiv,
    ← mfderiv_chartAt_eq_tangentCoordChange hsrc]
  -- This is `ContinuousLinearMap.comp_apply`, which does not rewrite here because the tangent
  -- spaces are type synonyms of the model spaces `E` and `F →L[𝕜] F`.
  rfl

/-- **The derivative of the value coordinate at the base point.** In the chart at a first jet `j`,
the value coordinate in the trivialization of `J¹V` at the base point of `j` has as derivative the
value component of the tangent vector. -/
theorem mvfderiv_trivializationAt_proj_snd_fst_apply
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V))
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
        (fun z ↦ (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) j.proj z).2.1) j v =
      v.2.1 := by
  have he := (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := 1) (IB := I)
    (F := F × (E →L[𝕜] F)) (E := FirstJetBundle I F V) j).mdifferentiableAt one_ne_zero
  rw [he.mvfderiv_fst_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, Bundle.TotalSpace.mfderiv_trivializationAt_snd]
  exact congrArg Prod.fst
    (congrFun (ContinuousLinearMap.coe_snd' (R := 𝕜) (M₁ := E) (M₂ := F × (E →L[𝕜] F))) v)

/-- **The derivative of the value coordinate.** At a first jet `j` over a point of the first-jet
chart domain at `b₀`, the value coordinate `z` in the trivialization at `b₀` has as derivative, by
the product rule, the coordinate change `g` of `V` from the trivialization at the base point of `j`
to the one at `b₀` applied to the value component of the tangent vector, plus the derivative of `g`
applied to the value coordinate of `j`. -/
theorem mvfderiv_trivializationAt_snd_fst_apply {b₀ : M}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hj : j.proj ∈ baseSet (H := H) F V b₀) (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
        (fun z ↦ (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) b₀ z).2.1) j v =
      (trivializationAt F V j.proj).coordChangeL 𝕜 (trivializationAt F V b₀) j.proj v.2.1 +
        mvfderiv I (fun x ↦ ((trivializationAt F V j.proj).coordChangeL 𝕜
          (trivializationAt F V b₀) x : F →L[𝕜] F)) j.proj v.1 j.snd.1 := by
  set b := j.proj
  set e := trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) b
  set g : M → F →L[𝕜] F := fun x ↦
    ((trivializationAt F V b).coordChangeL 𝕜 (trivializationAt F V b₀) x : F →L[𝕜] F)
  have hb : b ∈ baseSet (H := H) F V b := mem_baseSet_self F V b
  have hproj : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) I
      (π (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) j :=
    mdifferentiableAt_proj _
  -- Near `j`, the value coordinate at `b₀` is the value coordinate at `b` followed by `g`.
  have hev : (fun z ↦ (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) b₀ z).2.1)
      =ᶠ[𝓝 j] (fun p : (F →L[𝕜] F) × F ↦ p.1 p.2) ∘ fun z ↦ (g z.proj, (e z).2.1) := by
    have hU : baseSet (H := H) F V b ∩ baseSet (H := H) F V b₀ ∈ 𝓝 b :=
      inter_mem ((isOpen_baseSet F V b).mem_nhds hb) ((isOpen_baseSet F V b₀).mem_nhds hj)
    filter_upwards [(FiberBundle.continuous_proj (F × (E →L[𝕜] F))
      (FirstJetBundle I F V)).continuousAt.preimage_mem_nhds hU] with z hz
    rw [Function.comp_apply, trivializationAt_apply_snd, trivializationAt_apply_snd,
      ← coordChange_comp_apply (I := I) (mem_baseSet_self F V z.proj) hz.1 hz.2 z.snd,
      coordChange_apply I F V b b₀ z.proj]
    simp only [g, ContinuousLinearEquiv.coe_coe]
  have hg : MDifferentiableAt I 𝓘(𝕜, F →L[𝕜] F) g b :=
    (contMDiffAt_coordChangeL (n := 1) (mem_baseSet_trivializationAt F V b)
      ((mem_baseSet_iff F V).1 hj).1).mdifferentiableAt one_ne_zero
  have hgπ : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, F →L[𝕜] F)
      (fun z ↦ g z.proj) j :=
    hg.comp j hproj
  have he : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, F × (E →L[𝕜] F))
      (fun z ↦ (e z).2) j :=
    (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := 1) j).mdifferentiableAt one_ne_zero
  have he₁ : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, F) (fun z ↦ (e z).2.1) j :=
    (ContinuousLinearMap.fst 𝕜 F (E →L[𝕜] F)).mdifferentiableAt.comp j he
  -- In the chart at `j`, the value coordinate at `b` has derivative the value component.
  have hde₁ := mvfderiv_trivializationAt_proj_snd_fst_apply j v
  -- The base coordinate change `g ∘ π` has the derivative of `g` on the base component.
  have hdg : mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (fun z ↦ g z.proj) j v =
      mvfderiv I g b v.1 :=
    (mvfderiv_comp_apply (g := g) (f := π (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) j hg hproj
      v).trans (by rw [Bundle.mfderiv_proj_apply])
  have hej : (e j).2 = j.snd := trivializationAt_self_apply_snd I F j
  rw [hev.mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt
    (isBoundedBilinearMap_apply.differentiableAt _) (hgπ.prodMk_space he₁),
    isBoundedBilinearMap_apply.fderiv, IsBoundedBilinearMap.deriv_apply,
    hgπ.mvfderiv_prodMk_apply he₁, hde₁, hdg, hej]
  simp only [g, b, ContinuousLinearEquiv.coe_coe]

/-- On a trivial bundle `M × F`, the value of a first jet has as derivative at `j` the value
component of a tangent vector read in the chart at `j`: the coordinate changes of `M × F` are the
identity, so the value is a coordinate of every first-jet chart. -/
theorem mvfderiv_snd_fst_trivial_apply
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F (Trivial M F)))
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
      (fun z : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F (Trivial M F)) ↦ z.snd.1) j v =
        v.2.1 := by
  have hval : (fun z : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F (Trivial M F)) ↦
      z.snd.1) = fun z ↦
        (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F (Trivial M F)) j.proj z).2.1 := by
    funext z
    -- The first-jet coordinate change acts on the value by the coordinate change of `M × F`,
    -- which is the identity.
    have h := congrArg Prod.fst (coordChange_apply I F (Trivial M F) z.proj j.proj z.proj z.snd)
    simpa [trivializationAt_apply_snd, Trivial.trivialization.coordChangeL] using h.symm
  rw [hval, mvfderiv_trivializationAt_snd_fst_apply (mem_baseSet_self F (Trivial M F) j.proj) v]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization.coordChangeL,
    ContinuousLinearEquiv.refl_apply, mvfderiv_const]
  -- The derivative of the constant coordinate change is the zero map, whose value is `0`.
  exact add_zero _

/-- **The derivative coordinate in another chart.** At a first jet `j` over a point of the
first-jet chart domain at `b₀`, the derivative coordinate `A'` of `j` in the chart at `b₀`, applied
to the image of `w` under the tangent coordinate change to the chart at `b₀`, is the derivative of
the coordinate change `g` of `V` applied to the value coordinate of `j`, plus `g` applied to the
derivative coordinate `A` of `j` on `w`: the product rule for `z' = g z`. -/
theorem trivializationAt_snd_snd_tangentCoordChange {b₀ : M}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hj : j.proj ∈ baseSet (H := H) F V b₀) (w : E) :
    (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) b₀ j).2.2
        (tangentCoordChange I j.proj b₀ j.proj w) =
      mvfderiv I (fun x ↦ ((trivializationAt F V j.proj).coordChangeL 𝕜
          (trivializationAt F V b₀) x : F →L[𝕜] F)) j.proj w j.snd.1 +
        (trivializationAt F V j.proj).coordChangeL 𝕜 (trivializationAt F V b₀) j.proj
          (j.snd.2 w) := by
  have hbb : j.proj ∈ (extChartAt I j.proj).source := mem_extChartAt_source j.proj
  have hbb₀ : j.proj ∈ (extChartAt I b₀).source := by
    rw [extChartAt_source]
    exact ((mem_baseSet_iff F V).1 hj).2
  rw [trivializationAt_apply_snd, coordChange_apply I F V j.proj b₀ j.proj j.snd,
    mvfderiv_coordChangeL_apply hj w]
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨hbb, hbb₀⟩, hbb⟩, tangentCoordChange_self hbb]
  simp only [ContinuousLinearEquiv.coe_coe]

/-- **The Cartan form in an arbitrary first-jet chart.** Let `j` be a first jet over a point of the
first-jet chart domain at `b₀`. Read the Cartan form at `j` in the trivialization of `V` at `b₀`.
Then it is the coordinate Cartan form `dz - A dq` of the chart at `b₀`: the derivative of the
value coordinate `z` minus the derivative coordinate `A` of `j` applied to the derivative of the
base coordinate `q`. So the Cartan form does not depend on the chart through which it is defined
at each point. -/
theorem continuousLinearMapAt_cartanForm {b₀ : M}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hj : j.proj ∈ baseSet (H := H) F V b₀)
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    (trivializationAt F V b₀).continuousLinearMapAt 𝕜 j.proj (cartanForm I F V j v) =
      mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (fun z ↦ (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) b₀ z).2.1) j v -
        (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) b₀ j).2.2
          (mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (fun z ↦ extChartAt I b₀ z.proj) j v) := by
  have hb₀ := ((mem_baseSet_iff F V).1 hj).1
  have hbb := mem_baseSet_trivializationAt F V j.proj
  -- Reading back in `V` through the trivialization at `j.proj` and out through the one at `b₀`
  -- is the coordinate change of `V`.
  have hL (y : F) : (trivializationAt F V b₀).continuousLinearMapAt 𝕜 j.proj
      ((trivializationAt F V j.proj).symmL 𝕜 j.proj y) =
        (trivializationAt F V j.proj).coordChangeL 𝕜 (trivializationAt F V b₀) j.proj y := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hb₀,
      Trivialization.symmL_apply _ hbb,
      ← Trivialization.coordChangeL_apply (R := 𝕜) _ _ ⟨hbb, hb₀⟩]
  rw [mvfderiv_trivializationAt_snd_fst_apply hj,
    Manifold.mvfderiv_extChartAt_proj_apply ((mem_baseSet_iff F V).1 hj).2,
    trivializationAt_snd_snd_tangentCoordChange hj, cartanForm_apply, hL, map_sub]
  abel

/-- **The Cartan form in the charts of `J¹V`.** In the chart of the total space of `J¹V` at `j₀`,
the Cartan form at a nearby first jet `j` is the coordinate Cartan form `dz - A dq` at the chart
image of `j`, read in `V` through the trivialization at the base point of `j₀`. The chart has to
be differentiable at `j`, as it is when `V` and `M` are `C²`. -/
theorem coordCartanForm_mvfderiv_extChartAt
    {j₀ j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hj : j.proj ∈ baseSet (H := H) F V j₀.proj)
    (hκ : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, E × (F × (E →L[𝕜] F)))
      (extChartAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j₀) j)
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    coordCartanForm (extChartAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j₀ j).2.2
        (mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (extChartAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j₀) j v) =
      (trivializationAt F V j₀.proj).continuousLinearMapAt 𝕜 j.proj (cartanForm I F V j v) := by
  have hκ' : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, F × (E →L[𝕜] F))
      (fun z ↦ (extChartAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j₀ z).2) j :=
    (ContinuousLinearMap.snd 𝕜 E (F × (E →L[𝕜] F))).mdifferentiableAt.comp j hκ
  rw [continuousLinearMapAt_cartanForm hj, coordCartanForm_apply, ← hκ.mvfderiv_fst_apply,
    ← hκ.mvfderiv_snd_apply, ← hκ'.mvfderiv_fst_apply]
  simp only [extChartAt_totalSpace_apply]

/-- **The Cartan form on vertical chart vectors.** Let `j` be a first jet over a point of the
first-jet chart domain at `j₀`. The tangent vector at `j` with coordinates `(0, y, 0)` in the chart
at `j₀`, a vertical vector, has Cartan form `y`, read in `V` through the trivialization at the base
point of `j₀`. -/
theorem continuousLinearMapAt_cartanForm_symmL
    [IsManifold (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 1
      (TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V))]
    {j₀ j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hj : j.proj ∈ baseSet (H := H) F V j₀.proj) (y : F) :
    (trivializationAt F V j₀.proj).continuousLinearMapAt 𝕜 j.proj
      (cartanForm I F V j
        ((trivializationAt (E × (F × (E →L[𝕜] F))) (TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))))
          j₀).symmL 𝕜 j (0, y, 0))) = y := by
  have hs : j ∈ (chartAt (ModelProd H (F × (E →L[𝕜] F))) j₀).source := by
    rw [FiberBundle.chartedSpace_chartAt]
    simp only [mfld_simps]
    refine ⟨?_, ((mem_baseSet_iff F V).1 hj).2⟩
    rw [Trivialization.mem_source, baseSet_trivializationAt]
    exact hj
  rw [← coordCartanForm_mvfderiv_extChartAt hj (mdifferentiableAt_extChartAt hs),
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hs]
  -- `erw`: the derivative of the chart lands in the tangent space of the model space, which is the
  -- model space itself only through the `TangentSpace` synonym.
  erw [Trivialization.continuousLinearMapAt_symmL _
    (by rwa [TangentBundle.trivializationAt_baseSet])]
  rw [coordCartanForm_apply]
  simp

variable (I F V) in
/-- The **Cartan distribution** of the first-jet bundle `J¹V`: the kernel of the Cartan form. In
the chart at a first jet with derivative coordinate `A` it is the hyperplane field `dz = A dq`
(`TauCeti.FirstJetBundle.mem_cartanDistribution_iff`), and it contains the tangent spaces of the
graphs of first jets of sections (`TauCeti.FirstJetBundle.mfderiv_jet_mem_cartanDistribution`). -/
def cartanDistribution (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    Submodule 𝕜 (TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :=
  LinearMap.ker
    (cartanForm I F V j : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j →ₗ[𝕜] V j.proj)

/-- The Cartan distribution at `j` is the kernel of the Cartan form at `j`. -/
theorem cartanDistribution_def (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    cartanDistribution I F V j =
      LinearMap.ker
        (cartanForm I F V j : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j →ₗ[𝕜] V j.proj) :=
  (rfl)

/-- A tangent vector lies in the Cartan distribution exactly when the Cartan form vanishes on it. -/
theorem mem_cartanDistribution_iff_cartanForm_eq_zero
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    {v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j} :
    v ∈ cartanDistribution I F V j ↔ cartanForm I F V j v = 0 := by
  rw [cartanDistribution, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- A tangent vector `(u, w, B)` at a first jet with derivative coordinate `A`, read in the chart
at that jet, lies in the Cartan distribution exactly when `w = A u`. -/
@[simp]
theorem mem_cartanDistribution_iff {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    {v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j} :
    v ∈ cartanDistribution I F V j ↔ v.2.1 = j.snd.2 v.1 := by
  have hb := mem_baseSet_trivializationAt F V j.proj
  rw [cartanDistribution, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, cartanForm_apply,
    ← sub_eq_zero (a := v.2.1)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← (trivializationAt F V j.proj).continuousLinearMapAt_symmL (R := 𝕜) hb (v.2.1 - _), h,
    map_zero]

/-- **The Cartan distribution along the zero section.** At the zero jet over `x`, a tangent vector
`(a, J)` of `J¹V`, in the canonical splitting `TₓM × J¹Vₓ` along the zero section, lies in the
Cartan distribution exactly when the value of the jet `J` vanishes, that is, when `J` is the first
jet `TauCeti.FirstJetBundle.ofDeriv x B` of a homomorphism `B : TₓM →L Vₓ`
(`TauCeti.FirstJetBundle.range_ofDeriv`). -/
theorem zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff (x : M) (a : TangentSpace I x)
    (J : FirstJetBundle I F V x) :
    (Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, J) ∈
        cartanDistribution I F V (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x) ↔
      value I F x J = 0 := by
  have hx := mem_baseSet_trivializationAt F V x
  rw [mem_cartanDistribution_iff, Bundle.zeroSectionTangentEquiv_symm_apply,
    continuousLinearMapAt_trivializationAt_self, value_apply]
  -- The zero jet has derivative coordinate `0`, so the Cartan condition is `J.1 = 0`. This holds
  -- by unfolding the zero jet and the zero map: `simp` cannot rewrite `0 a` here, since `a` lives
  -- in the type synonym `TangentSpace I x` of the domain `E` of the zero map.
  refine (Iff.rfl : _ ↔ J.1 = 0).trans
    ⟨fun h ↦ by rw [h, ← Trivialization.symmL_apply (R := 𝕜) _ hx, map_zero], fun h ↦ ?_⟩
  rw [← (trivializationAt F V x).continuousLinearMapAt_symmL (R := 𝕜) hx J.1,
    Trivialization.symmL_apply _ hx, h, map_zero]

/-- The tangent vector `(a, B)` of `J¹V` at the zero jet over `x`, for `a ∈ TₓM` and a vertical
vector given by the first jet of a homomorphism `B : TₓM →L Vₓ`, lies in the Cartan
distribution. -/
theorem zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] (x : M)
    (a : TangentSpace I x) (B : TangentSpace I x →L[𝕜] V x) :
    (Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, ofDeriv I F x B) ∈
      cartanDistribution I F V (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x) :=
  (zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff x a _).2
    (congrArg (fun T ↦ T B) (value_comp_ofDeriv I F x))

/-- Every tangent vector of the Cartan distribution at the zero jet over `x` is `(a, B)`, in the
canonical splitting `TₓM × J¹Vₓ` along the zero section, for a tangent vector `a` of `M` and the
first jet of a homomorphism `B : TₓM →L Vₓ`. -/
theorem exists_eq_zeroSectionTangentEquiv_symm_ofDeriv [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul 𝕜 (V x)] {x : M}
    {u : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
      (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x)}
    (hu : u ∈ cartanDistribution I F V (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x)) :
    ∃ (a : TangentSpace I x) (B : TangentSpace I x →L[𝕜] V x),
      u = (Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, ofDeriv I F x B) := by
  set p := Bundle.zeroSectionTangentEquiv (I := I) x u
  have hp : u = (Bundle.zeroSectionTangentEquiv (I := I) x).symm (p.1, p.2) :=
    ((Bundle.zeroSectionTangentEquiv (I := I) x).symm_apply_apply u).symm
  rw [hp, zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff] at hu
  obtain ⟨B, hB⟩ : p.2 ∈ LinearMap.range (ofDeriv I F (V := V) x).toLinearMap := by
    rw [range_ofDeriv, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hu
  rw [ContinuousLinearMap.coe_coe] at hB
  exact ⟨p.1, B, hp.trans (by rw [hB])⟩

/-- Along the zero section of `J¹V`, the differential of the value coordinate in the first-jet
chart at `b₀` is the Cartan form read in the trivialization of `V` at `b₀`. -/
theorem mvfderiv_trivializationAt_snd_fst_zeroSection {b₀ x : M}
    (hx : x ∈ baseSet (H := H) F V b₀)
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
      (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x)) :
    mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
        (fun z ↦ (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) b₀ z).2.1)
        (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x) v =
      (trivializationAt F V b₀).continuousLinearMapAt 𝕜 x
        (cartanForm I F V (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x) v) := by
  have h := continuousLinearMapAt_cartanForm (I := I) (V := V) (b₀ := b₀)
    (j := zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x) hx v
  -- The zero jet has derivative coordinate `0` in every trivialization.
  have h0 : (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) b₀
      (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x)).2 = 0 := by
    rw [Trivialization.zeroSection (R := 𝕜) _ (by rw [baseSet_trivializationAt]; exact hx)]
  rw [h0, Prod.snd_zero, zero_apply, sub_zero] at h
  exact h.symm

/-- **The Cartan distribution in the charts of `J¹V`.** Near a first jet `j₀`, the Cartan
distribution is the preimage, under the derivative of the chart at `j₀`, of the kernel of the
coordinate Cartan form `dz - A dq`. -/
theorem cartanDistribution_eq_comap_mvfderiv_extChartAt
    {j₀ j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hj : j.proj ∈ baseSet (H := H) F V j₀.proj)
    (hκ : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, E × (F × (E →L[𝕜] F)))
      (extChartAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j₀) j) :
    cartanDistribution I F V j =
      (LinearMap.ker (coordCartanForm (extChartAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j₀ j).2.2 :
        E × (F × (E →L[𝕜] F)) →ₗ[𝕜] F)).comap
        (mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (extChartAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j₀) j).toLinearMap := by
  ext v
  have hb₀ : j.proj ∈ (trivializationAt F V j₀.proj).baseSet := ((mem_baseSet_iff F V).1 hj).1
  rw [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, coordCartanForm_mvfderiv_extChartAt hj hκ, cartanDistribution,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  rw [← (trivializationAt F V j₀.proj).symmL_continuousLinearMapAt (R := 𝕜) hb₀
    (cartanForm I F V j v), h, map_zero]

/-- **The graph criterion for sections of `J¹V`.** Let `σ` be a section of the first-jet bundle
whose graph `y ↦ σ y` is differentiable at `x`. Its tangent images at `x` lie in the Cartan
distribution exactly when `σ x` is the first jet at `x` of the value section
`y ↦ value (σ y)`: the derivative of the value coordinate of `σ` is its derivative coordinate. -/
theorem mfderiv_mem_cartanDistribution_iff {σ : Π x, FirstJetBundle I F V x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
      (fun y ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) y (σ y)) x) :
    (∀ u, mfderiv I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
        (fun y ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) y (σ y)) x u ∈
      cartanDistribution I F V (TotalSpace.mk' (F × (E →L[𝕜] F)) x (σ x))) ↔
      σ x = jet I F (fun y ↦ value I F y (σ y)) x := by
  have h := Manifold.hasMFDerivAt_totalSpace_iff.1 hσ.hasMFDerivAt
  set L := mfderiv I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
    (fun y ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) y (σ y)) x
  set s : Π y, V y := fun y ↦ value I F y (σ y)
  -- The base map is the identity, so the base component of `L u` is `u`.
  have hL₁ : ContinuousLinearMap.fst 𝕜 (TangentSpace I x) (F × (E →L[𝕜] F)) ∘L L =
      ContinuousLinearMap.id 𝕜 (TangentSpace I x) :=
    h.1.mfderiv.symm.trans (mfderiv_id (I := I))
  have e₁ (u : TangentSpace I x) : (L u).1 = u := congrArg (fun T ↦ T u) hL₁
  -- The fibre coordinate of `σ y` is read in the trivialization at `x`.
  set φ : M → F × (E →L[𝕜] F) := fun y ↦ (trivializationAt (F × (E →L[𝕜] F))
    (FirstJetBundle I F V) x (TotalSpace.mk' (F × (E →L[𝕜] F)) y (σ y))).2
  have e₂ (u : TangentSpace I x) : (L u).2 = mfderiv I 𝓘(𝕜, F × (E →L[𝕜] F)) φ x u :=
    (congrArg (fun T ↦ T u) h.2.mfderiv).symm
  -- Near `x`, the value coordinate of `σ y` in the trivialization at `x` is the value section.
  have hev : (fun y ↦ (φ y).1) =ᶠ[𝓝 x] fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2 := by
    filter_upwards [(isOpen_baseSet (H := H) F V x).mem_nhds (mem_baseSet_self F V x)]
      with y hyx
    exact (trivializationAt_value hyx (σ y)).symm
  have hφ : MDifferentiableAt I 𝓘(𝕜, F × (E →L[𝕜] F)) φ x := h.2.mdifferentiableAt
  -- The value component of the fibre derivative is the derivative coordinate of `j¹s(x)`.
  have hval (u : TangentSpace I x) :
      (mfderiv I 𝓘(𝕜, F × (E →L[𝕜] F)) φ x u).1 = (jet I F s x).2 u :=
    calc (mfderiv I 𝓘(𝕜, F × (E →L[𝕜] F)) φ x u).1 = (mvfderiv I φ x u).1 :=
          congrArg Prod.fst ((NormedSpace.fromTangentSpace_apply _ _).symm.trans
            (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply φ x u).symm)
      _ = mvfderiv I (fun y ↦ (φ y).1) x u := (hφ.mvfderiv_fst_apply u).symm
      _ = (jet I F s x).2 u := by
          rw [hev.mvfderiv_eq]
          exact (congrArg (fun T ↦ T u) (jet_snd_eq_mvfderiv I F s x)).symm
  -- The value coordinates of `σ x` and of `j¹s(x)` agree.
  have hfst : (σ x).1 = (jet I F s x).1 := by
    have hx := mem_baseSet_self (H := H) F V x
    rw [jet_fst, trivializationAt_value hx, trivializationAt_apply_snd]
    exact congrArg Prod.fst (coordChange_self_apply hx (σ x)).symm
  simp only [mem_cartanDistribution_iff, e₂, hval, e₁]
  exact ⟨fun h' ↦ Prod.ext hfst (ContinuousLinearMap.ext fun u ↦ (h' u).symm),
    fun h' u ↦ congrArg (fun j : FirstJetBundle I F V x ↦ j.2 u) h'.symm⟩

/-- **First jets of sections are tangent to the Cartan distribution.** If the first-jet extension
`y ↦ j¹s(y)` of a section `s` is differentiable at `x`, then every tangent vector of its graph at
`x` lies in the Cartan distribution at `j¹s(x)`. -/
theorem mfderiv_jet_mem_cartanDistribution {s : Π x, V x} {x : M}
    (hjet : MDifferentiableAt I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
      (fun y ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) y (jet I F s y)) x)
    (u : TangentSpace I x) :
    mfderiv I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
        (fun y ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) y (jet I F s y)) x u ∈
      cartanDistribution I F V (TotalSpace.mk' (F × (E →L[𝕜] F)) x (jet I F s x)) :=
  (mfderiv_mem_cartanDistribution_iff hjet).2 (by simp only [value_jet]) u

/-- **Horizontal sections of `J¹V` are first jets.** A section `σ` of the first-jet bundle with
differentiable graph is horizontal for the Cartan distribution exactly when it is the first-jet
extension of its value section `y ↦ value (σ y)`. -/
theorem isHorizontalMap_cartanDistribution_iff {σ : Π x, FirstJetBundle I F V x}
    (hσ : MDifferentiable I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
      (fun y ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) y (σ y))) :
    IsHorizontalMap I (cartanDistribution I F V)
        (fun y ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) y (σ y)) ↔
      σ = jet I F (fun y ↦ value I F y (σ y)) := by
  rw [isHorizontalMap_iff, funext_iff]
  exact forall_congr' fun x ↦ mfderiv_mem_cartanDistribution_iff (hσ x)

end FirstJetBundle

end TauCeti
