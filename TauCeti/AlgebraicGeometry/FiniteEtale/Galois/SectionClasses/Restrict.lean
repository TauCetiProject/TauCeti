/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.Map
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Clopen
import TauCeti.AlgebraicGeometry.Geometrically.Connected

/-!
# Restriction of classes of Galois sections along an extension of the base field

Let `k'/k` be an extension of fields, `X` a scheme over `k` and `X'` a scheme over `k'` with a
morphism `g : X' ⟶ X` over `Spec k' ⟶ Spec k`; the main example is `X' = X ×_k k'`. Let `K` and `K'`
be separably closed algebraic extensions of `k` and `k'`, and `ι : K → K'` an embedding over
`k → k'`. If the homomorphism of geometric fundamental groups

`π₁(X'_K') → π₁(X_K)`

induced by `g` and `ι` is bijective, the arithmetic fundamental group of `X'` is the fibre product
of `π₁(X)` and `π₁(Spec k')` over `π₁(Spec k)`, and a Galois section `s` of `X` restricts to the
Galois section `σ ↦ (s(σ), σ)` of `X'`. This gives a map of classes of Galois sections

`TauCeti.FiniteEtaleScheme.SectionClasses.restrict : Sect(X/k) → Sect(X'/k')`.

It is defined for arbitrary geometric base points of `X_K` and `X'_K'`, and it does not depend on
the étale path used to compare them, nor on the embedding `ι`
(`TauCeti.FiniteEtaleScheme.SectionClasses.restrict_eq_restrictOfPullback`,
`TauCeti.FiniteEtaleScheme.SectionClasses.restrict_congr`).

The kernel condition holds if `X' = X ×_k k'` and `ι` is bijective, in particular if `k'` is an
extension of `k` inside `K`, for instance a finite separable extension, and `K' = K`
(`TauCeti.FiniteEtaleScheme.mapAutFiber_geometricMap_bijective_of_isPullback`). This case is
`TauCeti.FiniteEtaleScheme.SectionClasses.baseChange`. When `X' = X ×_k k'` and `ι` is arbitrary,
the condition says that the fundamental group of `X_K` does not change under the extension
`K → K'` of separably closed fields. It is a hypothesis here.

## Main definitions

* `TauCeti.FiniteEtaleScheme.geometricMap`: the morphism `X'_K' ⟶ X_K` induced by `g` and `ι`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict`: restriction of classes of Galois sections.
* `TauCeti.FiniteEtaleScheme.SectionClasses.baseChange`: restriction to `X ×_k k'` for an
  extension `k'` of `k` in `K`.

## Main results

* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_mk_eq_mk_iff`: the class of `s` restricts to
  the class of `t` if and only if `s` and `t` agree in `π₁(X)`, up to conjugation by `π₁(X_K)`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_sectionClass`: restriction is compatible with
  the classes of rational points.
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_map`: restriction is compatible with the maps
  induced by morphisms.
  `TauCeti.FiniteEtaleScheme.SectionClasses.baseChange_map` is the case of base changes.
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_restrict`: restriction in stages.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 1.1.
* D. Harari and J. Stix, *Descent obstruction and fundamental exact sequence*, Introduction.
-/

public section

open CategoryTheory AlgebraicGeometry GroupExtension

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω Ω' Ω'' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω'] [Field Ω'']
  [IsSepClosed Ω''] {k k' K K' : Type u} [Field k] [Field k'] [Algebra k k'] [Field K]
  [Algebra k K] [Field K'] [Algebra k' K']

section GeometricMap

variable {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} {p' : X' ⟶ Spec (.of k')} {g : X' ⟶ X}
  (hg : g ≫ p = p' ≫ Spec.algebraMap k k') (ι : K →+* K')
  (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))

include hι in
/-- The square of spectra of a commutative square of field extensions. -/
theorem specMap_comp_algebraMap_eq : Spec.map (CommRingCat.ofHom ι) ≫ Spec.algebraMap k K =
    Spec.algebraMap k' K' ≫ Spec.algebraMap k k' := by
  rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hι]

/-- **The comparison of geometric fibres** `X'_K' ⟶ X_K` induced by a morphism `g : X' ⟶ X` over
`Spec k' ⟶ Spec k` and an embedding `ι : K → K'` over `k → k'`. -/
noncomputable def geometricMap : Limits.pullback p' (Spec.algebraMap k' K') ⟶
    Limits.pullback p (Spec.algebraMap k K) :=
  Limits.pullback.map _ _ _ _ g (Spec.map (CommRingCat.ofHom ι)) (Spec.algebraMap k k') hg.symm
    (specMap_comp_algebraMap_eq ι hι).symm

@[reassoc (attr := simp)]
theorem geometricMap_fst : geometricMap hg ι hι ≫ Limits.pullback.fst p (Spec.algebraMap k K) =
    Limits.pullback.fst p' (Spec.algebraMap k' K') ≫ g :=
  Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem geometricMap_snd : geometricMap hg ι hι ≫ Limits.pullback.snd p (Spec.algebraMap k K) =
    Limits.pullback.snd p' (Spec.algebraMap k' K') ≫ Spec.map (CommRingCat.ofHom ι) :=
  Limits.pullback.lift_snd _ _ _

/-- If `X' = X ×_k k'`, then `X'_K' = X_K ×_K K'`. -/
theorem isPullback_geometricMap (sq : IsPullback g p' p (Spec.algebraMap k k')) :
    IsPullback (geometricMap sq.w ι hι) (Limits.pullback.snd p' (Spec.algebraMap k' K'))
      (Limits.pullback.snd p (Spec.algebraMap k K)) (Spec.map (CommRingCat.ofHom ι)) := by
  refine IsPullback.of_right ?_ (geometricMap_snd sq.w ι hι)
    (IsPullback.of_hasPullback p (Spec.algebraMap k K))
  rw [geometricMap_fst, specMap_comp_algebraMap_eq ι hι]
  exact (IsPullback.of_hasPullback p' (Spec.algebraMap k' K')).paste_horiz sq

/-- If `X' = X ×_k k'` and `ι : K → K'` is bijective, then `X'_K' ⟶ X_K` is an isomorphism. -/
theorem isIso_geometricMap (sq : IsPullback g p' p (Spec.algebraMap k k'))
    (hbij : Function.Bijective ι) : IsIso (geometricMap sq.w ι hι) := by
  have : IsIso (CommRingCat.ofHom ι) :=
    inferInstanceAs (IsIso (RingEquiv.ofBijective ι hbij).toCommRingCatIso.hom)
  exact (isPullback_geometricMap ι hι sq).isIso_fst_of_isIso

/-- **Invariance of the geometric fundamental group, trivial case.** If `X' = X ×_k k'` and
`ι : K → K'` is bijective, then `π₁(X'_K') → π₁(X_K)` is bijective. In particular this holds if `k'`
is an extension of `k` in `K`, and `K' = K`. -/
theorem mapAutFiber_geometricMap_bijective_of_isPullback
    (sq : IsPullback g p' p (Spec.algebraMap k k')) (hbij : Function.Bijective ι)
    {w : Spec (.of Ω') ⟶ Limits.pullback p' (Spec.algebraMap k' K')}
    {v : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
    (hv : w ≫ geometricMap sq.w ι hι = v) :
    Function.Bijective (mapAutFiber (geometricMap sq.w ι hι) hv) :=
  have := isIso_geometricMap ι hι sq hbij
  mapAutFiber_bijective_of_mono _ hv

include hι in
/-- If `X' = X ×_k k'` and `ι : K → K'` is bijective, then `X'_K'` is connected if `X_K` is. -/
theorem connectedSpace_pullback_of_isPullback (sq : IsPullback g p' p (Spec.algebraMap k k'))
    (hbij : Function.Bijective ι) [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))] :
    ConnectedSpace ↥(Limits.pullback p' (Spec.algebraMap k' K')) :=
  have := isIso_geometricMap ι hι sq hbij
  (geometricMap sq.w ι hι).homeomorph.symm.surjective.connectedSpace (Homeomorph.continuous _)

end GeometricMap

namespace SectionClasses

variable [IsSepClosed K] [Algebra.IsAlgebraic k K] [IsSepClosed K'] [Algebra.IsAlgebraic k' K']
  {X X' : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace X']
  [QuasiSeparatedSpace X'] {p : X ⟶ Spec (.of k)} {p' : X' ⟶ Spec (.of k')}
  [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
  [ConnectedSpace ↥(Limits.pullback p' (Spec.algebraMap k' K'))]
  {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}
  {hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x'} {hy : x' ≫ p = y}
  {w : Spec (.of Ω') ⟶ Limits.pullback p' (Spec.algebraMap k' K')} {w' : Spec (.of Ω') ⟶ X'}
  {z : Spec (.of Ω') ⟶ Spec (.of k')}
  (hw : w ≫ Limits.pullback.fst p' (Spec.algebraMap k' K') = w') (hz : w' ≫ p' = z)
  {g : X' ⟶ X} (hg : g ≫ p = p' ≫ Spec.algebraMap k k')

section Comparison

variable {v : Spec (.of Ω') ⟶ X} {v₁ : Spec (.of Ω') ⟶ Spec (.of k)} (hv : w' ≫ g = v)
  (hv₁ : v ≫ p = v₁) (hzv : z ≫ Spec.algebraMap k k' = v₁) (γ : fiber v ≅ fiber x')

include hg in
/-- The homomorphisms of arithmetic fundamental groups of `X'` and `X` and of `k'` and `k`, for an
étale path `γ` in `X` and its image in `Spec k`, are compatible with the projections. -/
theorem rightHom_comp_mapAutFiberPath :
    (arithmeticExtension p hx hy).rightHom.comp (mapAutFiberPath g hv γ).toMonoidHom =
      (mapAutFiberPath (Spec.algebraMap k k') hzv (mapFiberIso p hv₁ hy γ)).toMonoidHom.comp
        (arithmeticExtension p' hw hz).rightHom := by
  have h : w' ≫ p' ≫ Spec.algebraMap k k' = v₁ := by rw [reassoc_of% hz, hzv]
  refine MonoidHom.ext fun σ ↦ ?_
  have h₁ := mapAutFiber_mapAutFiberPath g hv hg hv₁ hy h γ σ
  have h₂ := mapAutFiber_mapAutFiber (rfl : p' ≫ Spec.algebraMap k k' = _) hz hzv h σ
  simp only [MonoidHom.comp_apply, arithmeticExtension_rightHom]
  refine h₁.trans ?_
  rw [← h₂, ← mapAutFiberPath_apply]
  -- Coercing a continuous homomorphism to a homomorphism does not change its values.
  rfl

variable {ι : K →+* K'} {hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k')}
  {v₀ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
  {hv₀ : w ≫ geometricMap hg ι hι = v₀}

/-- If `π₁(X'_K') → π₁(X_K)` is bijective, then for every étale path `γ` in `X` the homomorphism
`π₁(X') → π₁(X)` given by `g` and `γ` restricts to an isomorphism of the geometric fundamental
groups. -/
theorem exists_mulEquiv_mapAutFiberPath_comp_inl
    (H : Function.Bijective (mapAutFiber (geometricMap hg ι hι) hv₀)) :
    ∃ e : Aut (fiber w) ≃* Aut (fiber x),
      (mapAutFiberPath g hv γ).toMonoidHom.comp (arithmeticExtension p' hw hz).inl =
        (arithmeticExtension p hx hy).inl.comp e.toMonoidHom := by
  have hv₀v : v₀ ≫ Limits.pullback.fst p (Spec.algebraMap k K) = v := by
    rw [← hv₀, Category.assoc, geometricMap_fst, reassoc_of% hw, hv]
  have hwv : w ≫ Limits.pullback.fst p' (Spec.algebraMap k' K') ≫ g = v := by
    rw [reassoc_of% hw, hv]
  obtain ⟨δ⟩ := nonempty_fiber_iso v₀ x
  -- Compare `γ` with the image `δ'` in `X` of a path `δ` in `X_K`.
  let δ' := mapFiberIso (Limits.pullback.fst p (Spec.algebraMap k K)) hv₀v hx δ
  let b : Aut (fiber x') := .of (δ'.symm ≪≫ γ)
  refine ⟨((MulEquiv.ofBijective _ H).trans δ.conjAut).trans
    ((arithmeticExtension p hx hy).conjAct b), MonoidHom.ext fun σ ↦ ?_⟩
  have h₁ : mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx
      (δ.conjAut (mapAutFiber (geometricMap hg ι hι) hv₀ σ)) =
        mapAutFiberPath g hv δ' (mapAutFiber _ hw σ) := by
    rw [mapAutFiber_conjAut _ hv₀v hx, mapAutFiberPath_apply,
      mapAutFiber_mapAutFiber (geometricMap_fst hg ι hι) hv₀ hv₀v hwv,
      mapAutFiber_mapAutFiber rfl hw hv hwv]
  have h₂ := (arithmeticExtension p hx hy).inl_conjAct_comm (e := b)
    (n := δ.conjAut (mapAutFiber (geometricMap hg ι hι) hv₀ σ))
  rw [arithmeticExtension_inl] at h₂
  simp only [MonoidHom.comp_apply, arithmeticExtension_inl]
  refine (mapAutFiberPath_eq_conj g hv δ' γ _).trans (Eq.trans ?_ h₂.symm)
  exact congrArg (b * · * b⁻¹) h₁.symm

end Comparison

variable (ι : K →+* K') (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))
  {v₀ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
  (hv₀ : w ≫ geometricMap hg ι hι = v₀)
  (H : Function.Bijective (mapAutFiber (geometricMap hg ι hι) hv₀))

/-- **Restriction of classes of Galois sections along an extension `k'/k` of the base field**, for a
morphism `g : X' ⟶ X` over `Spec k' ⟶ Spec k` such that the homomorphism `π₁(X'_K') → π₁(X_K)` of
geometric fundamental groups is bijective. The class of `s` goes to the class of the unique section
`t` of `X'` for which the homomorphism `π₁(X') → π₁(X)` carries `t σ` to the value of `s` at the
image of `σ` in `π₁(Spec k)`. The base points are arbitrary, and are compared by any étale path in
`X` (`TauCeti.FiniteEtaleScheme.SectionClasses.restrict_eq_restrictOfPullback`). -/
noncomputable def restrict : SectionClasses p hx hy → SectionClasses p' hw hz :=
  have : ConnectedSpace X := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  let γ := (nonempty_fiber_iso (w' ≫ g) x').some
  have hzv : z ≫ Spec.algebraMap k k' = (w' ≫ g) ≫ p := by rw [Category.assoc, hg, reassoc_of% hz]
  ContinuousConjClasses.restrictOfPullback
    (mapAutFiberPath (Spec.algebraMap k k') hzv (mapFiberIso p rfl hy γ)).toMonoidHom
    (arithmeticExtension p' hw hz) (mapAutFiberPath g rfl γ).toMonoidHom
    (exists_mulEquiv_mapAutFiberPath_comp_inl hw hz hg rfl γ H).choose
    (exists_mulEquiv_mapAutFiberPath_comp_inl hw hz hg rfl γ H).choose_spec
    (rightHom_comp_mapAutFiberPath hw hz hg rfl rfl hzv γ)
    (by rw [arithmeticExtension_rightHom]; exact (mapAutFiber p' hz).continuous)
    (mapAutFiberPath g rfl γ).continuous (mapAutFiberPath _ hzv _).continuous

variable {v : Spec (.of Ω') ⟶ X} {v₁ : Spec (.of Ω') ⟶ Spec (.of k)} (hv : w' ≫ g = v)
  (hv₁ : v ≫ p = v₁) (hzv : z ≫ Spec.algebraMap k k' = v₁) (γ : fiber v ≅ fiber x')

/-- **Independence of the path.** The restriction of classes of Galois sections can be computed with
any étale path `γ` in `X` from the image of the base point of `X'` to the base point of `X`, and any
isomorphism `e` of geometric fundamental groups compatible with it. Such an `e` exists by
`TauCeti.FiniteEtaleScheme.SectionClasses.exists_mulEquiv_mapAutFiberPath_comp_inl`. -/
theorem restrict_eq_restrictOfPullback (e : Aut (fiber w) ≃* Aut (fiber x))
    (he : (mapAutFiberPath g hv γ).toMonoidHom.comp (arithmeticExtension p' hw hz).inl =
      (arithmeticExtension p hx hy).inl.comp e.toMonoidHom) :
    restrict (hx := hx) (hy := hy) hw hz hg ι hι hv₀ H =
      ContinuousConjClasses.restrictOfPullback
        (mapAutFiberPath (Spec.algebraMap k k') hzv (mapFiberIso p hv₁ hy γ)).toMonoidHom
        (arithmeticExtension p' hw hz) (mapAutFiberPath g hv γ).toMonoidHom e he
        (rightHom_comp_mapAutFiberPath hw hz hg hv hv₁ hzv γ)
        (by rw [arithmeticExtension_rightHom]; exact (mapAutFiber p' hz).continuous)
        (mapAutFiberPath g hv γ).continuous (mapAutFiberPath _ hzv _).continuous := by
  subst hv hv₁
  exact ContinuousConjClasses.restrictOfPullback_eq_of_conj _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (mapAutFiberPath_eq_conj g rfl γ _)

/-- **Independence of the embedding.** The restriction of classes of Galois sections does not depend
on the embedding `ι : K → K'` over `k → k'`. -/
theorem restrict_congr (ι₂ : K →+* K')
    (hι₂ : ι₂.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))
    {v₂ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
    (hv₂ : w ≫ geometricMap hg ι₂ hι₂ = v₂)
    (H₂ : Function.Bijective (mapAutFiber (geometricMap hg ι₂ hι₂) hv₂)) :
    restrict (hx := hx) (hy := hy) hw hz hg ι hι hv₀ H = restrict hw hz hg ι₂ hι₂ hv₂ H₂ :=
  restrict_eq_restrictOfPullback hw hz hg ι hι hv₀ H _ _ _ _ _ _

/-- **Characterisation of the restriction.** For any étale path `γ`, the class of a Galois section
`s` of `X` restricts to the class of the Galois section `t` of `X'` if and only if one element `n`
of `π₁(X_K)` conjugates the image of `t σ` in `π₁(X)` to the value of `s` at the image of `σ` in
`π₁(Spec k)`, for all `σ`. -/
theorem restrict_mk_eq_mk_iff (s : (arithmeticExtension p hx hy).Splitting) (hs : Continuous s)
    (t : (arithmeticExtension p' hw hz).Splitting) (ht : Continuous t) :
    restrict hw hz hg ι hι hv₀ H (ContinuousConjClasses.mk s hs) = ContinuousConjClasses.mk t ht ↔
      ∃ n : Aut (fiber x), ∀ σ : Aut (fiber z),
        s (mapAutFiberPath (Spec.algebraMap k k') hzv (mapFiberIso p hv₁ hy γ) σ) =
          mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx n *
            mapAutFiberPath g hv γ (t σ) *
              (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx n)⁻¹ := by
  obtain ⟨e, he⟩ := exists_mulEquiv_mapAutFiberPath_comp_inl (hx := hx) (hy := hy) hw hz hg hv γ H
  rw [restrict_eq_restrictOfPullback hw hz hg ι hι hv₀ H hv hv₁ hzv γ e he,
    ContinuousConjClasses.restrictOfPullback_mk_eq_mk_iff, arithmeticExtension_inl]
  -- Coercing continuous homomorphisms to homomorphisms does not change their values.
  rfl

/-- **Restriction is compatible with rational points.** If `a` is a `k`-rational point of `X` and
`a'` a `k'`-rational point of `X'` over it, the class `κ_X(a)` restricts to `κ_X'(a')`. -/
theorem restrict_sectionClass (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) (a' : Spec (.of k') ⟶ X')
    (ha' : a' ≫ p' = 𝟙 _) (haa' : a' ≫ g = Spec.algebraMap k k' ≫ a) :
    restrict hw hz hg ι hι hv₀ H (sectionClass p hx hy a ha) = sectionClass p' hw hz a' ha' := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  have := connectedSpace_of_connectedSpace_pullback p' (Spec.algebraMap k' K')
  let y₀ : Spec (.of K') ⟶ Spec (.of k') := Spec.algebraMap k' K'
  have hy₀ : (y₀ ≫ a') ≫ p' = y₀ := by rw [Category.assoc, ha', Category.comp_id]
  have hy₁ : ((y₀ ≫ a') ≫ g) ≫ p = y₀ ≫ Spec.algebraMap k k' := by
    rw [Category.assoc, hg, ← Category.assoc, hy₀]
  have hs : (y₀ ≫ Spec.algebraMap k k') ≫ a = (y₀ ≫ a') ≫ g := by simp only [Category.assoc, haa']
  have hzv : z ≫ Spec.algebraMap k k' = (w' ≫ g) ≫ p := by rw [Category.assoc, hg, reassoc_of% hz]
  obtain ⟨α⟩ := nonempty_fiber_iso (y₀ ≫ a') w'
  obtain ⟨γ⟩ := nonempty_fiber_iso (w' ≫ g) x'
  -- Compute the class of `a` with the image of the path `α`, followed by `γ`.
  rw [sectionClass_eq_mk_pathSplitting p' hw hz a' ha' rfl hy₀ α,
    sectionClass_eq_mk_pathSplitting p hx hy a ha hs hy₁ (mapFiberIso g rfl rfl α ≪≫ γ),
    restrict_mk_eq_mk_iff hw hz hg ι hι hv₀ H rfl rfl hzv γ]
  refine ⟨1, fun σ ↦ ?_⟩
  rw [map_one, one_mul, inv_one, mul_one, coe_pathSplitting, coe_pathSplitting]
  exact (mapAutFiberPath_mapAutFiberSection hg haa' rfl hy₀ rfl rfl hs hy₁ hz rfl hzv rfl hy α γ
    σ).symm

section Map

variable {Y Y' : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Y']
  [QuasiSeparatedSpace Y'] {q : Y ⟶ Spec (.of k)} {q' : Y' ⟶ Spec (.of k')}
  [ConnectedSpace ↥(Limits.pullback q (Spec.algebraMap k K))]
  [ConnectedSpace ↥(Limits.pullback q' (Spec.algebraMap k' K'))]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
  {s : Spec (.of Ω₁) ⟶ Limits.pullback q (Spec.algebraMap k K)} {s' : Spec (.of Ω₁) ⟶ Y}
  {b : Spec (.of Ω₁) ⟶ Spec (.of k)}
  (hs : s ≫ Limits.pullback.fst q (Spec.algebraMap k K) = s') (hb : s' ≫ q = b)
  {t : Spec (.of Ω₂) ⟶ Limits.pullback q' (Spec.algebraMap k' K')} {t' : Spec (.of Ω₂) ⟶ Y'}
  {c : Spec (.of Ω₂) ⟶ Spec (.of k')}
  (ht : t ≫ Limits.pullback.fst q' (Spec.algebraMap k' K') = t') (hc : t' ≫ q' = c)
  {h : Y' ⟶ Y} (hh : h ≫ q = q' ≫ Spec.algebraMap k k')
  {u₀ : Spec (.of Ω₂) ⟶ Limits.pullback q (Spec.algebraMap k K)}
  (hu₀ : t ≫ geometricMap hh ι hι = u₀)
  (Hh : Function.Bijective (mapAutFiber (geometricMap hh ι hι) hu₀))

/-- **Restriction is compatible with the maps induced by morphisms.** For morphisms `f : X ⟶ Y` over
`k` and `f' : X' ⟶ Y'` over `k'` that are compatible with `X' ⟶ X` and `Y' ⟶ Y`, restricting the
image of a class under `f` gives the image under `f'` of the restricted class. -/
theorem restrict_map (f : X ⟶ Y) (hf : f ≫ q = p) (f' : X' ⟶ Y') (hf' : f' ≫ q' = p')
    (hff' : f' ≫ h = g ≫ f) (d : SectionClasses p hx hy) :
    restrict ht hc hh ι hι hu₀ Hh (map hs hb f hf d) =
      map ht hc f' hf' (restrict hw hz hg ι hι hv₀ H d) := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  have := connectedSpace_of_connectedSpace_pullback q (Spec.algebraMap k K)
  have := connectedSpace_of_connectedSpace_pullback q' (Spec.algebraMap k' K')
  obtain ⟨γ⟩ := nonempty_fiber_iso (w' ≫ g) x'
  obtain ⟨δ⟩ := nonempty_fiber_iso (x' ≫ f) s'
  obtain ⟨δ'⟩ := nonempty_fiber_iso (w' ≫ f') t'
  have hzv : z ≫ Spec.algebraMap k k' = (w' ≫ g) ≫ p := by rw [Category.assoc, hg, reassoc_of% hz]
  have hcv : c ≫ Spec.algebraMap k k' = (t' ≫ h) ≫ q := by rw [Category.assoc, hh, reassoc_of% hc]
  have hw₁ : (w' ≫ f') ≫ h = (w' ≫ g) ≫ f := by simp only [Category.assoc, hff']
  have hw₂ : w' ≫ f' ≫ h = (w' ≫ g) ≫ f := by simp only [Category.assoc, hff']
  -- Choose the path in `Y` such that the square of homomorphisms commutes.
  let ε := (mapFiberIso h hw₁ rfl δ').symm ≪≫ mapFiberIso f rfl rfl γ ≪≫ δ
  obtain ⟨e, he⟩ := exists_mulEquiv_mapAutFiberPath_comp_inl (hx := hx) (hy := hy) hw hz hg rfl γ H
  obtain ⟨e', he'⟩ :=
    exists_mulEquiv_mapAutFiberPath_comp_inl (hx := hs) (hy := hb) ht hc hh rfl ε Hh
  rw [map_eq_mapOfEquiv hs hb f hf rfl (by rw [Category.assoc, hf, hy]) δ,
    map_eq_mapOfEquiv ht hc f' hf' rfl (by rw [Category.assoc, hf', hz]) δ',
    restrict_eq_restrictOfPullback hw hz hg ι hι hv₀ H rfl rfl hzv γ e he,
    restrict_eq_restrictOfPullback ht hc hh ι hι hu₀ Hh rfl rfl hcv ε e' he']
  refine ContinuousConjClasses.restrictOfPullback_mapOfEquiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun σ ↦ ?_) d
  have h₁ := mapAutFiberPath_mapAutFiberPath f' rfl (rfl : f' ≫ h = _) hw₁ rfl hw₂ δ' ε σ
  have h₂ := mapAutFiberPath_mapAutFiberPath g rfl hff'.symm rfl rfl hw₂ γ δ σ
  have hε : mapFiberIso h hw₁ rfl δ' ≪≫ ε = mapFiberIso f rfl rfl γ ≪≫ δ :=
    Iso.self_symm_id_assoc _ _
  rw [hε] at h₁
  exact h₁.trans h₂.symm

end Map

section Stages

variable {k'' K'' : Type u} [Field k''] [Field K''] [Algebra k' k''] [Algebra k k'']
  [Algebra k'' K''] [IsSepClosed K''] [Algebra.IsAlgebraic k'' K'']
  {X'' : Scheme.{u}} [CompactSpace X''] [QuasiSeparatedSpace X''] {p'' : X'' ⟶ Spec (.of k'')}
  [ConnectedSpace ↥(Limits.pullback p'' (Spec.algebraMap k'' K''))]
  {t : Spec (.of Ω'') ⟶ Limits.pullback p'' (Spec.algebraMap k'' K'')} {t' : Spec (.of Ω'') ⟶ X''}
  {c : Spec (.of Ω'') ⟶ Spec (.of k'')}
  (ht : t ≫ Limits.pullback.fst p'' (Spec.algebraMap k'' K'') = t') (hc : t' ≫ p'' = c)
  {g' : X'' ⟶ X'} (hg' : g' ≫ p' = p'' ≫ Spec.algebraMap k' k'') (ι' : K' →+* K'')
  (hι' : ι'.comp (algebraMap k' K') = (algebraMap k'' K'').comp (algebraMap k' k''))
  {u₀ : Spec (.of Ω'') ⟶ Limits.pullback p' (Spec.algebraMap k' K')}
  (hu₀ : t ≫ geometricMap hg' ι' hι' = u₀)
  (H' : Function.Bijective (mapAutFiber (geometricMap hg' ι' hι') hu₀))
  {g'' : X'' ⟶ X} (hgg' : g' ≫ g = g'') (hg'' : g'' ≫ p = p'' ≫ Spec.algebraMap k k'')
  (ι'' : K →+* K'')
  (hι'' : ι''.comp (algebraMap k K) = (algebraMap k'' K'').comp (algebraMap k k''))
  {u₁ : Spec (.of Ω'') ⟶ Limits.pullback p (Spec.algebraMap k K)}
  (hu₁ : t ≫ geometricMap hg'' ι'' hι'' = u₁)
  (H'' : Function.Bijective (mapAutFiber (geometricMap hg'' ι'' hι'') hu₁))

include hgg' in
/-- **Restriction in stages.** For extensions `k''/k'/k`, restricting classes of Galois sections to
`k'` and then to `k''` is restricting them to `k''`. -/
theorem restrict_restrict (d : SectionClasses p hx hy) :
    restrict ht hc hg' ι' hι' hu₀ H' (restrict hw hz hg ι hι hv₀ H d) =
      restrict ht hc hg'' ι'' hι'' hu₁ H'' d := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  have := connectedSpace_of_connectedSpace_pullback p' (Spec.algebraMap k' K')
  obtain ⟨γ⟩ := nonempty_fiber_iso (w' ≫ g) x'
  obtain ⟨δ⟩ := nonempty_fiber_iso (t' ≫ g') w'
  have hzv : z ≫ Spec.algebraMap k k' = (w' ≫ g) ≫ p := by rw [Category.assoc, hg, reassoc_of% hz]
  have hcv : c ≫ Spec.algebraMap k' k'' = (t' ≫ g') ≫ p' := by
    rw [Category.assoc, hg', reassoc_of% hc]
  have hcv' : c ≫ Spec.algebraMap k k'' = ((t' ≫ g') ≫ g) ≫ p := by
    rw [Category.assoc, Category.assoc, reassoc_of% hgg', hg'', reassoc_of% hc]
  have ht₁ : t' ≫ g'' = (t' ≫ g') ≫ g := by rw [Category.assoc, hgg']
  obtain ⟨e, he⟩ := exists_mulEquiv_mapAutFiberPath_comp_inl (hx := hx) (hy := hy) hw hz hg rfl γ H
  obtain ⟨e', he'⟩ :=
    exists_mulEquiv_mapAutFiberPath_comp_inl (hx := hw) (hy := hz) ht hc hg' rfl δ H'
  obtain ⟨e'', he''⟩ := exists_mulEquiv_mapAutFiberPath_comp_inl (hx := hx) (hy := hy) ht hc hg''
    ht₁ (mapFiberIso g rfl rfl δ ≪≫ γ) H''
  rw [restrict_eq_restrictOfPullback hw hz hg ι hι hv₀ H rfl rfl hzv γ e he,
    restrict_eq_restrictOfPullback ht hc hg' ι' hι' hu₀ H' rfl rfl hcv δ e' he',
    restrict_eq_restrictOfPullback ht hc hg'' ι'' hι'' hu₁ H'' ht₁ rfl hcv' _ e'' he'']
  exact ContinuousConjClasses.restrictOfPullback_restrictOfPullback _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun σ ↦ (mapAutFiberPath_mapAutFiberPath g' rfl hgg' rfl rfl ht₁ δ γ σ).symm) d

end Stages

section BaseChange

variable [Algebra k' K] [IsScalarTower k k' K] [Algebra.IsAlgebraic k' K]
  {X₁ : Scheme.{u}} [CompactSpace X₁] [QuasiSeparatedSpace X₁] {p₁ : X₁ ⟶ Spec (.of k')}
  [ConnectedSpace ↥(Limits.pullback p₁ (Spec.algebraMap k' K))]
  {w₁ : Spec (.of Ω') ⟶ Limits.pullback p₁ (Spec.algebraMap k' K)} {w₁' : Spec (.of Ω') ⟶ X₁}
  {z₁ : Spec (.of Ω') ⟶ Spec (.of k')}
  (hw₁ : w₁ ≫ Limits.pullback.fst p₁ (Spec.algebraMap k' K) = w₁') (hz₁ : w₁' ≫ p₁ = z₁)
  {g₁ : X₁ ⟶ X} (sq : IsPullback g₁ p₁ p (Spec.algebraMap k k'))

/-- **Restriction of classes of Galois sections to an extension of the base field in `K`.** Let `k'`
be an extension of `k` contained in the separably closed algebraic extension `K` of `k`, for
instance a finite separable extension, and let `X₁` be the base change of `X` to `k'`. This is the
map `Sect(X/k) → Sect(X₁/k')`, with no condition on fundamental groups. The hypothesis that `X₁` is
geometrically connected holds by
`TauCeti.FiniteEtaleScheme.connectedSpace_pullback_of_isPullback`. -/
noncomputable def baseChange : SectionClasses p hx hy → SectionClasses p₁ hw₁ hz₁ :=
  restrict hw₁ hz₁ sq.w (RingHom.id K) (IsScalarTower.algebraMap_eq k k' K) rfl
    (mapAutFiber_geometricMap_bijective_of_isPullback _ _ sq Function.bijective_id rfl)

/-- `TauCeti.FiniteEtaleScheme.SectionClasses.baseChange` is a case of
`TauCeti.FiniteEtaleScheme.SectionClasses.restrict`. -/
theorem baseChange_def (c : SectionClasses p hx hy) :
    baseChange hw₁ hz₁ sq c =
      restrict hw₁ hz₁ sq.w (RingHom.id K) (IsScalarTower.algebraMap_eq k k' K) rfl
        (mapAutFiber_geometricMap_bijective_of_isPullback _ _ sq Function.bijective_id rfl) c :=
  (rfl)

/-- Restriction to an extension of the base field in `K` sends the class of a rational point `a` of
`X` to the class of the `k'`-rational point of the base change given by `a`. -/
@[simp]
theorem baseChange_sectionClass (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) :
    baseChange hw₁ hz₁ sq (sectionClass p hx hy a ha) =
      sectionClass p₁ hw₁ hz₁ (sq.lift (Spec.algebraMap k k' ≫ a) (𝟙 _) (by simp [ha]))
        (sq.lift_snd _ _ _) :=
  restrict_sectionClass hw₁ hz₁ sq.w _ _ rfl _ a ha _ _ (sq.lift_fst _ _ _)

/-- **Restriction to an extension of the base field in `K` is natural**: for morphisms `f : X ⟶ Y`
over `k` and `f' : X₁ ⟶ Y₁` over `k'` that are compatible with the projections of the base changes,
restricting the image of a class under `f` gives the image under `f'` of the restricted class. -/
theorem baseChange_map {Y Y₁ : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace Y₁] [QuasiSeparatedSpace Y₁] {q : Y ⟶ Spec (.of k)} {q₁ : Y₁ ⟶ Spec (.of k')}
    [ConnectedSpace ↥(Limits.pullback q (Spec.algebraMap k K))]
    [ConnectedSpace ↥(Limits.pullback q₁ (Spec.algebraMap k' K))]
    {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
    {s : Spec (.of Ω₁) ⟶ Limits.pullback q (Spec.algebraMap k K)} {s' : Spec (.of Ω₁) ⟶ Y}
    {b : Spec (.of Ω₁) ⟶ Spec (.of k)}
    (hs : s ≫ Limits.pullback.fst q (Spec.algebraMap k K) = s') (hb : s' ≫ q = b)
    {t : Spec (.of Ω₂) ⟶ Limits.pullback q₁ (Spec.algebraMap k' K)} {t' : Spec (.of Ω₂) ⟶ Y₁}
    {c : Spec (.of Ω₂) ⟶ Spec (.of k')}
    (ht : t ≫ Limits.pullback.fst q₁ (Spec.algebraMap k' K) = t') (hc : t' ≫ q₁ = c)
    {h₁ : Y₁ ⟶ Y} (sqY : IsPullback h₁ q₁ q (Spec.algebraMap k k')) (f : X ⟶ Y) (hf : f ≫ q = p)
    (f' : X₁ ⟶ Y₁) (hf' : f' ≫ q₁ = p₁) (hff' : f' ≫ h₁ = g₁ ≫ f) (d : SectionClasses p hx hy) :
    baseChange ht hc sqY (map hs hb f hf d) = map ht hc f' hf' (baseChange hw₁ hz₁ sq d) :=
  restrict_map hw₁ hz₁ sq.w _ _ rfl _ hs hb ht hc sqY.w rfl _ f hf f' hf' hff' d

end BaseChange

end SectionClasses

end TauCeti.FiniteEtaleScheme
