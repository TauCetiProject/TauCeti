/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Manifold.Complex.CoordinateDisc
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.ModelProd
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Transverse intersections of pseudoholomorphic curves have index one

Let `X` be a four-manifold with an almost complex structure `J`, oriented by `J`, and let
`f : S₁ → X` and `g : S₂ → X` be continuous maps from Riemann surfaces with `f a = g b`. If `f` is
`J`-holomorphic at `a`, `g` is `J`-holomorphic at `b`, and the two tangent planes `df(T_a S₁)` and
`dg(T_b S₂)` together span the tangent space of `X`, then the intersection index
(`TauCeti.HomologicalOrientation.intersectionIndex`) of `f` and `g` at `(a, b)` is `1`
(`TauCeti.intersectionIndex_eq_one_of_isPseudoholomorphicAt`). The two maps need only be
differentiable at the one point. With `g = f` and `a ≠ b` this computes the index of a transverse
double point of one curve.

**The proof.** Read the maps in coordinate discs `ℂ → S₁` and `ℂ → S₂` about `a` and `b` and in a
chart of `X` at `f a`, where the structure `J` at that point becomes a constant structure `K` on the
model space `E`. The two curves become maps `A, B : ℂ → E` with derivatives at `0` complex linear
for `K`, and the index is the local index at `0` of `(z, w) ↦ A z - B w`. The derivative
`(z, w) ↦ A' z - B' w` of this map is complex linear, and by transversality it is an isomorphism, so
it preserves the complex orientations.

## Main results

* `TauCeti.intersectionIndex_eq_one_of_isPseudoholomorphicAt`: a transverse intersection of two
  pseudoholomorphic curves in dimension four has intersection index `1`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 and Appendix E.
-/

public section

noncomputable section

open Filter Module Set Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure TauCeti.Manifold

section Model

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The product of the complex orientation of `ℂ` and the constant orientation given by
multiplication by `i` induces the product of the canonical homological orientations. -/
private theorem toHomologicalOrientation_prod_model_ofComplexModule :
    (((ofComplexManifold ℂ ℂ).orientation Complex.finrank_real_complex).prod
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ))
        ((AlmostComplexStructure.ofComplexModule ℂ).orientation Complex.finrank_real_complex)
          (by simp))).toHomologicalOrientation (n := 3) (by simp) =
      (complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
        (complexHomologicalOrientation ℂ) := by
  have h : Manifold.Orientation.model (I := 𝓘(ℝ, ℂ))
      ((AlmostComplexStructure.ofComplexModule ℂ).orientation Complex.finrank_real_complex)
        (by simp) = (ofComplexManifold ℂ ℂ).orientation Complex.finrank_real_complex := by
    ext x
    rw [orientationAt_orientation, Manifold.Orientation.orientationAt_model,
      ofComplexManifold_self_eq_constSmooth,
      AlmostComplexStructure.constSmooth_almostComplexStructureAt]
    -- The two sides differ only in reading `ℂ` as its own tangent space at `x`.
    rfl
  rw [h, Manifold.Orientation.toHomologicalOrientation_prod Complex.finrank_real_complex
    Complex.finrank_real_complex, toHomologicalOrientation_orientation_ofComplexManifold]

/-- **The difference of two transverse complex discs has local index one.** Let `A, B : ℂ → E` be
continuous maps into a real four-dimensional space with a complex structure `K`, differentiable at
`0` with complex linear derivatives whose ranges span `E`. Then `(z, w) ↦ A z - B w` has local index
`1` at the origin, for the complex orientations. -/
private theorem localIndex_sub_eq_one (hE : finrank ℝ E = 4) (K : AlmostComplexStructure E)
    {A B : C(ℂ, E)} (hA : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) K.constSmooth A 0)
    (hB : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) K.constSmooth B 0)
    (h : (fderiv ℝ A 0).range ⊔ (fderiv ℝ B 0).range = ⊤) :
    ((complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
      (complexHomologicalOrientation ℂ)).localIndex
        ((K.constSmooth.orientation hE).toHomologicalOrientation hE)
        (A.comp .fst - B.comp .snd) 0 = 1 := by
  let D : C(ℂ × ℂ, E) := A.comp .fst - B.comp .snd
  -- The derivatives `A'` and `B'` of the two discs are complex linear.
  rw [ofComplexManifold_self_eq_constSmooth, isPseudoholomorphicAt_constSmooth_iff,
    isConstStructureJHolomorphicAt_iff] at hA hB
  obtain ⟨A', hA', hAK⟩ := hA
  obtain ⟨B', hB', hBK⟩ := hB
  rw [hA'.fderiv, hB'.fderiv] at h
  have hD : HasFDerivAt D (A'.coprod (-B')) ((0 : ℂ), (0 : ℂ)) := by
    refine ((hA'.comp ((0 : ℂ), (0 : ℂ)) hasFDerivAt_fst).sub
      (hB'.comp ((0 : ℂ), (0 : ℂ)) hasFDerivAt_snd)).congr_fderiv ?_
    ext <;> simp
  have hD₁ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z ↦ D (z, 0)) 0 = A' := by
    rw [mfderiv_eq_fderiv]
    exact (hA'.sub_const (B 0)).fderiv
  have hD₂ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z ↦ D (0, z)) 0 = -B' := by
    rw [mfderiv_eq_fderiv]
    exact (hB'.const_sub (A 0)).fderiv
  -- By transversality the derivative of the difference is onto, hence injective.
  have hinj : Function.Injective (A'.coprod (-B')) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (A'.coprod (-B')).toLinearMap) (by simp [hE])).2
        ((ContinuousLinearMap.surjective_coprod_neg_iff _ _).2 h)
  have ho := (ofComplexManifold ℂ ℂ).isOrientationPreservingAt_prod_model_orientation
    Complex.finrank_real_complex (AlmostComplexStructure.ofComplexModule ℂ)
    Complex.finrank_real_complex (J₂ := K.constSmooth) (show finrank ℝ E = 2 + 2 from hE) (τ := D)
    (x := 0) (v := 0) (fun w ↦ ?_) (fun ν ↦ ⟨0, ?_⟩) ?_
  · rw [← toHomologicalOrientation_prod_model_ofComplexModule]
    exact (Manifold.Orientation.localIndex_toHomologicalOrientation _ hE _ _ D
      ho.isInvertible_mfderiv).trans
        (Manifold.Orientation.orientationSign_of_isOrientationPreservingAt ho)
  · rw [hD₁]
    exact (congrArg A' (ofComplexManifold_apply (E := ℂ) (0 : ℂ) w)).trans
      ((congrArg A' (AlmostComplexStructure.ofComplexModule_apply (V := ℂ) w).symm).trans
        (((isComplexLinearMap_iff_apply _ _ _).1 hAK w).trans (K.constSmooth_apply _ _).symm))
  · rw [hD₂, map_zero, eq_comm, sub_eq_zero]
    refine (K.constSmooth_apply _ _).trans (((map_neg K.toLinearMap _).trans ?_))
    exact congrArg Neg.neg ((isComplexLinearMap_iff_apply _ _ _).1 hBK ν).symm
  · rw [mfderiv_modelProd_eq_fderiv, hD.fderiv]
    exact hinj

end Model

section Index

variable {E X : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [ChartedSpace E X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}
  {S₁ S₂ : Type} [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ∞ S₁]
  [TopologicalSpace S₂] [T2Space S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) ∞ S₂]
  [ChartedSpace (ℂ × ℂ) (S₁ × S₂)]

omit [I.Boundaryless] [ChartedSpace E X] in
/-- The preferred chart of `X` at `x`, cut off away from `x`: a continuous map `X → E` which near
`x` is the chart. It is pseudoholomorphic at `x` for the constant structure given by `J` at `x`, and
its derivative there is the identity. -/
private theorem exists_eventuallyEq_extChartAt (J : SmoothAlmostComplexStructure I X) (x : X) :
    ∃ Φ : C(X, E), Φ =ᶠ[𝓝 x] extChartAt I x ∧
      HasMFDerivAt I 𝓘(ℝ, E) Φ x (ContinuousLinearMap.id ℝ E) ∧
      IsPseudoholomorphicAt J
        (AlmostComplexStructure.constSmooth (V := E) (J.almostComplexStructureAt x)) Φ x := by
  let χ : SmoothBumpFunction I x := Classical.arbitrary _
  let Φ : C(X, E) := ⟨fun y ↦ χ y • extChartAt I x y,
    (χ.contMDiff_smul (contMDiffOn_extChartAt (n := ∞))).continuous⟩
  have hΦ : Φ =ᶠ[𝓝 x] extChartAt I x := χ.eventuallyEq_one.mono fun y hy ↦ by simp [Φ, hy]
  have hd : HasMFDerivAt I 𝓘(ℝ, E) Φ x (ContinuousLinearMap.id ℝ E) :=
    (hasMFDerivAt_extChartAt_self x).congr_of_eventuallyEq hΦ
  refine ⟨Φ, hΦ, hd, isPseudoholomorphicAt_of_hasMFDerivAt hd fun w ↦ ?_⟩
  -- Both sides are `J x w`, read in `E`.
  exact ((J.almostComplexStructureAt_apply x w).symm.trans
    (AlmostComplexStructure.constSmooth_apply (V := E) (J.almostComplexStructureAt x) (Φ x) w).symm)

omit [T2Space X] [ChartedSpace E X] [IsManifold I ∞ X] [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Reading a map from a surface in a coordinate disc `ψ` and in a chart of the target whose
derivative is the identity does not change the range of its derivative. -/
private theorem range_fderiv_comp_disc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {u : S → X} {ψ : ℂ → S} {Φ : X → E}
    (hΦ : HasMFDerivAt I 𝓘(ℝ, E) Φ (u (ψ 0)) (ContinuousLinearMap.id ℝ E))
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (ψ 0)) (hψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0)) :
    (fderiv ℝ (Φ ∘ u ∘ ψ) 0).range = ((mfderiv 𝓘(ℝ, ℂ) I u (ψ 0)).range : Submodule ℝ E) := by
  let u' : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I u (ψ 0)
  let ψ' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0
  have h : HasFDerivAt (Φ ∘ u ∘ ψ) (u' ∘L ψ') 0 :=
    (HasMFDerivAt.comp (I' := I) (g := Φ) (0 : ℂ) hΦ
      (hu.hasMFDerivAt.comp (0 : ℂ) hψ.hasMFDerivAt)).hasFDerivAt
  have hs : Function.Surjective ψ' :=
    (LinearMap.injective_iff_surjective (f := ψ'.toLinearMap)).1 hi
  rw [h.fderiv]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hs)

/-- **The intersection index in the preferred chart.** Let `f` and `g` agree at `p`, and let
`Φ : X → E` be a continuous map which near `f p` is the preferred chart there. The intersection
index of `f` and `g` at `p` is the local index of `Φ ∘ f - Φ ∘ g`, where `X` has the complex
orientation and `E` that of the constant structure `J (f p)`. -/
private theorem intersectionIndex_eq_localIndex_comp_sub (hE : finrank ℝ E = 4) {P F : Type}
    [TopologicalSpace P] [T2Space P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F P] (o : HomologicalOrientation P F 4) {f g : C(P, X)}
    {p : P} (hfg : f p = g p) {Φ : C(X, E)} (hΦ : Φ =ᶠ[𝓝 (f p)] extChartAt I (f p))
    (hJΦ : IsPseudoholomorphicAt J
      (AlmostComplexStructure.constSmooth (V := E) (J.almostComplexStructureAt (f p))) Φ (f p))
    (hdΦ : HasMFDerivAt I 𝓘(ℝ, E) Φ (f p) (ContinuousLinearMap.id ℝ E)) :
    o.intersectionIndex ((J.orientation hE).toHomologicalOrientation hE) f g p =
      o.localIndex (((AlmostComplexStructure.constSmooth (V := E)
        (J.almostComplexStructureAt (f p))).orientation hE).toHomologicalOrientation hE)
          (Φ.comp f - Φ.comp g) p := by
  let oX := (J.orientation hE).toHomologicalOrientation hE
  let oE := ((AlmostComplexStructure.constSmooth (V := E)
    (J.almostComplexStructureAt (f p))).orientation hE).toHomologicalOrientation hE
  -- The chart preserves the complex orientations at its centre.
  have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) Φ (f p)) := by
    rw [hdΦ.mfderiv]
    exact Function.injective_id
  have ho := J.isOrientationPreservingAt_orientation hE hE hJΦ.mfderiv_apply_commute hinj
  have hΦ₁ : oX.localIndex oE Φ (f p) = 1 :=
    (Manifold.Orientation.localIndex_toHomologicalOrientation hE hE _ _ Φ
      ho.isInvertible_mfderiv).trans
        (Manifold.Orientation.orientationSign_of_isOrientationPreservingAt ho)
  -- An open set `S` on which `Φ` is the chart `φ`.
  let φ : OpenPartialHomeomorph X E := (chartAt H (f p)).transHomeomorph I.toHomeomorph
  have hφ : ⇑φ = extChartAt I (f p) := by ext; simp [φ]
  obtain ⟨T, hT, hTo, hpT⟩ := _root_.eventually_nhds_iff.1 hΦ
  let S : Opens X := ⟨T ∩ φ.source, hTo.inter φ.open_source⟩
  have hpS : f p ∈ S := ⟨hpT, by simp [φ]⟩
  let φS : C(S, E) := Φ.comp ⟨Subtype.val, continuous_subtypeVal⟩
  have hφS : (oX.comap S.isOpenEmbedding').localIndex oE φS ⟨f p, hpS⟩ = 1 := by
    have h := oX.localIndex_comap oE hE S.isOpenEmbedding' .id (f := φS) (g := Φ)
      (x := ⟨f p, hpS⟩) (.of_forall fun _ ↦ rfl)
    rw [HomologicalOrientation.comap_id] at h
    exact h.trans hΦ₁
  have ev : ∀ᶠ q : (⊤ : Opens P) in 𝓝 ⟨p, mem_univ p⟩,
      (Φ.comp f - Φ.comp g) q = φ (f q) - φ (g q) := by
    refine (continuous_subtypeVal.tendsto (⟨p, mem_univ p⟩ : (⊤ : Opens P))).eventually
      (p := fun q ↦ (Φ.comp f - Φ.comp g) q = φ (f q) - φ (g q)) ?_
    have hΦφ : ∀ᶠ y in 𝓝 (f p), Φ y = φ y := hΦ.mono fun y hy ↦ hy.trans (congrFun hφ y).symm
    filter_upwards [f.continuous.continuousAt.eventually hΦφ,
      g.continuous.continuousAt.eventually (p := fun y ↦ Φ y = φ y) (hfg ▸ hΦφ)] with q h₁ h₂
    simp [h₁, h₂]
  rw [o.intersectionIndex_eq_localIndex_sub oX f g hE oE (φ := φ) (S := S) inter_subset_right
    (φS := φS) (fun x ↦ (hT x x.property.1).trans (congrFun hφ x).symm) hpS hφS hfg (W := ⊤)
    (mem_univ p) (δ := (Φ.comp f - Φ.comp g).comp ⟨Subtype.val, continuous_subtypeVal⟩) ev]
  have h := o.localIndex_comap oE hE (⊤ : Opens P).isOpenEmbedding' .id
    (f := (Φ.comp f - Φ.comp g).comp ⟨Subtype.val, continuous_subtypeVal⟩)
    (g := Φ.comp f - Φ.comp g) (x := ⟨p, mem_univ _⟩) (.of_forall fun _ ↦ rfl)
  rwa [HomologicalOrientation.comap_id] at h

/-- **A transverse intersection of pseudoholomorphic curves has index one.** Let `X` be a
four-manifold with an almost complex structure `J`, and let `f` and `g` be continuous maps from
Riemann surfaces to `X` with `f a = g b`. Suppose that `f` is `J`-holomorphic at `a` and `g` at `b`,
and that the ranges of the two derivatives together span the tangent space of `X`. Then the
intersection index of `f` and `g` at `(a, b)`, for the complex orientations, is `1`. -/
theorem intersectionIndex_eq_one_of_isPseudoholomorphicAt (hE : finrank ℝ E = 4) {f : C(S₁, X)}
    {g : C(S₂, X)} {a : S₁} {b : S₂} (hab : f a = g b)
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S₁) J f a)
    (hg : IsPseudoholomorphicAt (ofComplexManifold ℂ S₂) J g b)
    (h : ((mfderiv 𝓘(ℝ, ℂ) I f a).range : Submodule ℝ E) ⊔ (mfderiv 𝓘(ℝ, ℂ) I g b).range = ⊤) :
    ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
      (complexHomologicalOrientation S₂)).intersectionIndex
        ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) (a, b) =
      1 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S₁ := .restrictScalars ℝ (𝕜' := ℂ) inferInstance
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S₂ := .restrictScalars ℝ (𝕜' := ℂ) inferInstance
  obtain ⟨ψ₁, hψ₁, rfl, -, hJψ₁, hi₁⟩ :=
    exists_isOpenEmbedding_isPseudoholomorphicAt_zero a univ_mem
  obtain ⟨ψ₂, hψ₂, rfl, -, hJψ₂, hi₂⟩ :=
    exists_isOpenEmbedding_isPseudoholomorphicAt_zero b univ_mem
  let K : AlmostComplexStructure E := J.almostComplexStructureAt (f (ψ₁ 0))
  obtain ⟨Φ, hΦ, hdΦ, hJΦ⟩ := exists_eventuallyEq_extChartAt J (f (ψ₁ 0))
  have hdΦ₂ : HasMFDerivAt I 𝓘(ℝ, E) Φ (g (ψ₂ 0)) (ContinuousLinearMap.id ℝ E) := hab ▸ hdΦ
  have hJΦ₂ : IsPseudoholomorphicAt J K.constSmooth Φ (g (ψ₂ 0)) := hab ▸ hJΦ
  -- The two curves, read in the discs and in the chart of `X`.
  have hA : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) K.constSmooth (Φ.comp (f.comp ψ₁)) 0 :=
    IsPseudoholomorphicAt.comp (v := Φ) (u := f ∘ ψ₁) hJΦ (hf.comp hJψ₁)
  have hB : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) K.constSmooth (Φ.comp (g.comp ψ₂)) 0 :=
    IsPseudoholomorphicAt.comp (v := Φ) (u := g ∘ ψ₂) hJΦ₂ (hg.comp hJψ₂)
  have hspan : (fderiv ℝ (Φ.comp (f.comp ψ₁)) 0).range ⊔
      (fderiv ℝ (Φ.comp (g.comp ψ₂)) 0).range = ⊤ :=
    (congrArg₂ _ (range_fderiv_comp_disc hdΦ hf.mdifferentiableAt hJψ₁.mdifferentiableAt hi₁)
      (range_fderiv_comp_disc hdΦ₂ hg.mdifferentiableAt hJψ₂.mdifferentiableAt hi₂)).trans h
  -- Compute in the discs.
  have hdisc := ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
    (complexHomologicalOrientation S₂)).intersectionIndex_comap
    ((J.orientation hE).toHomologicalOrientation hE) hE (hψ₁.prodMap hψ₂) .id
    (f := f.comp .fst) (g := g.comp .snd) (f' := (f.comp ψ₁).comp .fst)
    (g' := (g.comp ψ₂).comp .snd) (w := (0, 0)) (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  rw [HomologicalOrientation.comap_id, HomologicalOrientation.comap_prodMap_prod hψ₁ hψ₂,
    comap_complexHomologicalOrientation_of_isPseudoholomorphicAt hψ₁ hJψ₁ hi₁,
    comap_complexHomologicalOrientation_of_isPseudoholomorphicAt hψ₂ hJψ₂ hi₂] at hdisc
  exact hdisc.symm.trans ((intersectionIndex_eq_localIndex_comp_sub hE _
    (f := (f.comp ψ₁).comp .fst) (g := (g.comp ψ₂).comp .snd) (p := (0, 0)) hab hΦ hJΦ hdΦ).trans
      (localIndex_sub_eq_one hE K hA hB hspan))

end Index

end TauCeti
