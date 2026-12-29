/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FieldExtension
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.Map
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.AlgebraicGeometry.Geometrically.Connected

/-!
# Restriction of classes of Galois sections along an extension of the base field

Let `k'/k` be an extension of fields, `X` a scheme over `k` and `X'` a scheme over `k'` with a
morphism `g : X' ⟶ X` over `Spec k' ⟶ Spec k`; the main example is `X' = X ×_k k'`. Let `K` and `K'`
be separably closed algebraic extensions of `k` and `k'`, and `ι : K → K'` an embedding over
`k → k'`. If the homomorphism of geometric fundamental groups

`π₁(X'_K') → π₁(X_K)`

induced by `g` and `ι` (`TauCeti.geometricMap`) is bijective, the arithmetic fundamental group of
`X'` is the fibre product of `π₁(X)` and `π₁(Spec k')` over `π₁(Spec k)`, and a Galois section `s`
of `X` restricts to the Galois section `σ ↦ (s(σ), σ)` of `X'`. This gives a map of classes of
Galois sections

`TauCeti.FiniteEtaleScheme.SectionClasses.restrict : Sect(X/k) → Sect(X'/k')`.

It is defined for arbitrary geometric base points of `X_K` and `X'_K'`, and it does not depend on
the étale path used to compare them, nor on the embedding `ι`
(`TauCeti.FiniteEtaleScheme.SectionClasses.restrict_eq_restrictOfPullback`,
`TauCeti.FiniteEtaleScheme.SectionClasses.restrict_congr`).

The homomorphism `π₁(X'_K') → π₁(X_K)` is bijective if `X' = X ×_k k'` and `ι` is bijective, in
particular if `k'` is an extension of `k` inside `K`, for instance a finite separable extension, and
`K' = K` (`TauCeti.FiniteEtaleScheme.mapAutFiber_geometricMap_bijective_of_isPullback`). This case
is `TauCeti.FiniteEtaleScheme.SectionClasses.baseChange`. When `X' = X ×_k k'` and `ι` is arbitrary,
the bijectivity says that the fundamental group of `X_K` does not change under the extension
`K → K'` of separably closed fields. It is a hypothesis here.

## Main definitions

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
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_basePointEquiv`,
  `TauCeti.FiniteEtaleScheme.SectionClasses.baseChange_basePointEquiv`: restriction is compatible
  with the change of base points.
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_id`,
  `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_restrict`: restriction to `k` itself, and
  restriction in stages. `TauCeti.FiniteEtaleScheme.SectionClasses.baseChange_id` and
  `TauCeti.FiniteEtaleScheme.SectionClasses.baseChange_baseChange` are the cases of base changes.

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
theorem arithmeticExtension_rightHom_comp_mapAutFiberPath :
    (arithmeticExtension p hx hy).rightHom.comp (mapAutFiberPath g hv γ).toMonoidHom =
      (mapAutFiberPath (Spec.algebraMap k k') hzv (mapFiberIso p hv₁ hy γ)).toMonoidHom.comp
        (arithmeticExtension p' hw hz).rightHom := by
  have h : w' ≫ p' ≫ Spec.algebraMap k k' = v₁ := by rw [reassoc_of% hz, hzv]
  refine MonoidHom.ext fun σ ↦ ?_
  have h₁ := mapAutFiber_mapAutFiberPath g hv hg hv₁ hy h γ σ
  have h₂ := mapAutFiber_mapAutFiber (rfl : p' ≫ Spec.algebraMap k k' = _) hz hzv h σ
  simp only [MonoidHom.comp_apply, arithmeticExtension_rightHom_apply,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]
  rw [h₁, ← h₂, mapAutFiberPath_apply]

variable {ι : K →+* K'} {hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k')}
  {v₀ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
  {hv₀ : w ≫ geometricMap hg ι hι = v₀}

/-- If `π₁(X'_K') → π₁(X_K)` is bijective, then for every étale path `γ` in `X` the homomorphism
`π₁(X') → π₁(X)` given by `g` and `γ` restricts to an isomorphism of the geometric fundamental
groups. -/
theorem exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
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
  simp only [arithmeticExtension_inl_apply] at h₂
  simp only [MonoidHom.comp_apply, arithmeticExtension_inl_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.trans_apply, MulEquiv.ofBijective_apply]
  refine (mapAutFiberPath_eq_conj g hv δ' γ _).trans (Eq.trans ?_ h₂.symm)
  exact congrArg (b * · * b⁻¹) h₁.symm

end Comparison

namespace SectionClasses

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
    (exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl hw hz hg rfl γ H).choose
    (exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl hw hz hg rfl γ H).choose_spec
    (arithmeticExtension_rightHom_comp_mapAutFiberPath hw hz hg rfl rfl hzv γ)
    (by rw [arithmeticExtension_rightHom]; exact (mapAutFiber p' hz).continuous)
    (mapAutFiberPath g rfl γ).continuous (mapAutFiberPath _ hzv _).continuous

variable {v : Spec (.of Ω') ⟶ X} {v₁ : Spec (.of Ω') ⟶ Spec (.of k)} (hv : w' ≫ g = v)
  (hv₁ : v ≫ p = v₁) (hzv : z ≫ Spec.algebraMap k k' = v₁) (γ : fiber v ≅ fiber x')

/-- **Independence of the path.** The restriction of classes of Galois sections can be computed with
any étale path `γ` in `X` from the image of the base point of `X'` to the base point of `X`, and any
isomorphism `e` of geometric fundamental groups compatible with it. Such an `e` exists by
`TauCeti.FiniteEtaleScheme.exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl`. -/
theorem restrict_eq_restrictOfPullback (e : Aut (fiber w) ≃* Aut (fiber x))
    (he : (mapAutFiberPath g hv γ).toMonoidHom.comp (arithmeticExtension p' hw hz).inl =
      (arithmeticExtension p hx hy).inl.comp e.toMonoidHom) :
    restrict (hx := hx) (hy := hy) hw hz hg ι hι hv₀ H =
      ContinuousConjClasses.restrictOfPullback
        (mapAutFiberPath (Spec.algebraMap k k') hzv (mapFiberIso p hv₁ hy γ)).toMonoidHom
        (arithmeticExtension p' hw hz) (mapAutFiberPath g hv γ).toMonoidHom e he
        (arithmeticExtension_rightHom_comp_mapAutFiberPath hw hz hg hv hv₁ hzv γ)
        (by rw [arithmeticExtension_rightHom]; exact (mapAutFiber p' hz).continuous)
        (mapAutFiberPath g hv γ).continuous (mapAutFiberPath _ hzv _).continuous := by
  subst hv hv₁
  rw [restrict]
  exact ContinuousConjClasses.restrictOfPullback_eq_of_conj _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (mapAutFiberPath_eq_conj g rfl γ _)

/-- **Independence of the embedding.** The restriction of classes of Galois sections does not depend
on the embedding `ι : K → K'` over `k → k'`. -/
theorem restrict_congr (ι₂ : K →+* K')
    (hι₂ : ι₂.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))
    {v₂ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
    (hv₂ : w ≫ geometricMap hg ι₂ hι₂ = v₂)
    (H₂ : Function.Bijective (mapAutFiber (geometricMap hg ι₂ hι₂) hv₂)) :
    restrict (hx := hx) (hy := hy) hw hz hg ι hι hv₀ H = restrict hw hz hg ι₂ hι₂ hv₂ H₂ := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  obtain ⟨γ⟩ := nonempty_fiber_iso (w' ≫ g) x'
  have hzv : z ≫ Spec.algebraMap k k' = (w' ≫ g) ≫ p := by rw [Category.assoc, hg, reassoc_of% hz]
  -- Compute both restrictions with the same path and the same isomorphism of geometric groups.
  obtain ⟨e, he⟩ := exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
    (hx := hx) (hy := hy) hw hz hg rfl γ H
  rw [restrict_eq_restrictOfPullback hw hz hg ι hι hv₀ H rfl rfl hzv γ e he,
    restrict_eq_restrictOfPullback hw hz hg ι₂ hι₂ hv₂ H₂ rfl rfl hzv γ e he]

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
  obtain ⟨e, he⟩ := exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
    (hx := hx) (hy := hy) hw hz hg hv γ H
  rw [restrict_eq_restrictOfPullback hw hz hg ι hι hv₀ H hv hv₁ hzv γ e he,
    ContinuousConjClasses.restrictOfPullback_mk_eq_mk_iff]
  simp only [arithmeticExtension_inl_apply, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass]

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
  rw [sectionClass_eq_mk_rationalPointPathSplitting p' hw hz a' ha' rfl hy₀ α,
    sectionClass_eq_mk_rationalPointPathSplitting p hx hy a ha hs hy₁
      (mapFiberIso g rfl rfl α ≪≫ γ),
    restrict_mk_eq_mk_iff hw hz hg ι hι hv₀ H rfl rfl hzv γ]
  refine ⟨1, fun σ ↦ ?_⟩
  rw [map_one, one_mul, inv_one, mul_one, coe_rationalPointPathSplitting,
    coe_rationalPointPathSplitting]
  exact (mapAutFiberPath_mapAutFiberSection hg haa' rfl hy₀ rfl rfl hs hy₁ hz rfl hzv rfl hy α γ
    σ).symm

/-- Restriction along the trivial extension `k/k` and the identity of `X` is the identity. The
embedding `ι : K → K` over `k` is arbitrary. -/
theorem restrict_id (hg : 𝟙 X ≫ p = p ≫ Spec.algebraMap k k) (ι : K →+* K)
    (hι : ι.comp (algebraMap k K) = (algebraMap k K).comp (algebraMap k k))
    {v₀ : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)}
    (hv₀ : x ≫ geometricMap hg ι hι = v₀)
    (H : Function.Bijective (mapAutFiber (geometricMap hg ι hι) hv₀)) (c : SectionClasses p hx hy) :
    restrict hx hy hg ι hι hv₀ H c = c := by
  have hy' : y ≫ Spec.algebraMap k k = y := by rw [Spec.algebraMap_self, Category.comp_id]
  -- The constant path in `X` induces the identity of `π₁(X)` and of `π₁(Spec k)`.
  have hk (σ : Aut (fiber y)) : mapAutFiberPath (Spec.algebraMap k k) hy'
      (mapFiberIso p hy hy (Iso.refl (fiber x'))) σ = σ := by
    rw [mapFiberIso_refl, mapAutFiberPath_refl]
    ext1
    rw [mapAutFiber_apply_asIso, mapFiberIso_of_eq_id (Spec.algebraMap_self k)]
  induction c using ContinuousConjClasses.induction_on with
  | mk s hs =>
    refine (restrict_mk_eq_mk_iff hx hy hg ι hι hv₀ H (Category.comp_id x') hy hy' (Iso.refl _)
      s hs s hs).2 ⟨1, fun σ ↦ ?_⟩
    rw [hk, mapAutFiberPath_refl, mapAutFiber_id]
    simp

section Map

variable {L L' : Type u} [Field L] [IsSepClosed L] [Algebra k L] [Algebra.IsAlgebraic k L]
  [Field L'] [IsSepClosed L'] [Algebra k' L'] [Algebra.IsAlgebraic k' L'] (κ : L →+* L')
  (hκ : κ.comp (algebraMap k L) = (algebraMap k' L').comp (algebraMap k k'))
  {Y Y' : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Y']
  [QuasiSeparatedSpace Y'] {q : Y ⟶ Spec (.of k)} {q' : Y' ⟶ Spec (.of k')}
  [ConnectedSpace ↥(Limits.pullback q (Spec.algebraMap k L))]
  [ConnectedSpace ↥(Limits.pullback q' (Spec.algebraMap k' L'))]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
  {s : Spec (.of Ω₁) ⟶ Limits.pullback q (Spec.algebraMap k L)} {s' : Spec (.of Ω₁) ⟶ Y}
  {b : Spec (.of Ω₁) ⟶ Spec (.of k)}
  (hs : s ≫ Limits.pullback.fst q (Spec.algebraMap k L) = s') (hb : s' ≫ q = b)
  {t : Spec (.of Ω₂) ⟶ Limits.pullback q' (Spec.algebraMap k' L')} {t' : Spec (.of Ω₂) ⟶ Y'}
  {c : Spec (.of Ω₂) ⟶ Spec (.of k')}
  (ht : t ≫ Limits.pullback.fst q' (Spec.algebraMap k' L') = t') (hc : t' ≫ q' = c)
  {h : Y' ⟶ Y} (hh : h ≫ q = q' ≫ Spec.algebraMap k k')
  {u₀ : Spec (.of Ω₂) ⟶ Limits.pullback q (Spec.algebraMap k L)}
  (hu₀ : t ≫ geometricMap hh κ hκ = u₀)
  (Hh : Function.Bijective (mapAutFiber (geometricMap hh κ hκ) hu₀))

/-- **Restriction is compatible with the maps induced by morphisms.** For morphisms `f : X ⟶ Y` over
`k` and `f' : X' ⟶ Y'` over `k'` that are compatible with `X' ⟶ X` and `Y' ⟶ Y`, restricting the
image of a class under `f` gives the image under `f'` of the restricted class. The base points of
`X` and `Y`, and of `X'` and `Y'`, may lie over different separably closed algebraic extensions. -/
theorem restrict_map (f : X ⟶ Y) (hf : f ≫ q = p) (f' : X' ⟶ Y') (hf' : f' ≫ q' = p')
    (hff' : f' ≫ h = g ≫ f) (d : SectionClasses p hx hy) :
    restrict ht hc hh κ hκ hu₀ Hh (map hs hb f hf d) =
      map ht hc f' hf' (restrict hw hz hg ι hι hv₀ H d) := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  have := connectedSpace_of_connectedSpace_pullback q (Spec.algebraMap k L)
  have := connectedSpace_of_connectedSpace_pullback q' (Spec.algebraMap k' L')
  obtain ⟨γ⟩ := nonempty_fiber_iso (w' ≫ g) x'
  obtain ⟨δ⟩ := nonempty_fiber_iso (x' ≫ f) s'
  obtain ⟨δ'⟩ := nonempty_fiber_iso (w' ≫ f') t'
  have hzv : z ≫ Spec.algebraMap k k' = (w' ≫ g) ≫ p := by rw [Category.assoc, hg, reassoc_of% hz]
  have hcv : c ≫ Spec.algebraMap k k' = (t' ≫ h) ≫ q := by rw [Category.assoc, hh, reassoc_of% hc]
  have hw₁ : (w' ≫ f') ≫ h = (w' ≫ g) ≫ f := by simp only [Category.assoc, hff']
  have hw₂ : w' ≫ f' ≫ h = (w' ≫ g) ≫ f := by simp only [Category.assoc, hff']
  -- Choose the path in `Y` such that the square of homomorphisms commutes.
  let ε := (mapFiberIso h hw₁ rfl δ').symm ≪≫ mapFiberIso f rfl rfl γ ≪≫ δ
  obtain ⟨e, he⟩ := exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
    (hx := hx) (hy := hy) hw hz hg rfl γ H
  obtain ⟨e', he'⟩ := exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
    (hx := hs) (hy := hb) ht hc hh rfl ε Hh
  rw [map_eq_mapOfMulEquiv hs hb f hf rfl (by rw [Category.assoc, hf, hy]) δ,
    map_eq_mapOfMulEquiv ht hc f' hf' rfl (by rw [Category.assoc, hf', hz]) δ',
    restrict_eq_restrictOfPullback hw hz hg ι hι hv₀ H rfl rfl hzv γ e he,
    restrict_eq_restrictOfPullback ht hc hh κ hκ hu₀ Hh rfl rfl hcv ε e' he']
  refine ContinuousConjClasses.restrictOfPullback_mapOfMulEquiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun σ ↦ ?_) d
  have h₁ := mapAutFiberPath_mapAutFiberPath f' rfl (rfl : f' ≫ h = _) hw₁ rfl hw₂ δ' ε σ
  have h₂ := mapAutFiberPath_mapAutFiberPath g rfl hff'.symm rfl rfl hw₂ γ δ σ
  have hε : mapFiberIso h hw₁ rfl δ' ≪≫ ε = mapFiberIso f rfl rfl γ ≪≫ δ :=
    Iso.self_symm_id_assoc _ _
  rw [hε] at h₁
  exact h₁.trans h₂.symm

/-- **Restriction is compatible with the change of base points**, also of base points over different
separably closed algebraic extensions of `k` and `k'`. -/
theorem restrict_basePointEquiv [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k L))]
    [ConnectedSpace ↥(Limits.pullback p' (Spec.algebraMap k' L'))]
    {x₂ : Spec (.of Ω₁) ⟶ Limits.pullback p (Spec.algebraMap k L)} {x₂' : Spec (.of Ω₁) ⟶ X}
    {y₂ : Spec (.of Ω₁) ⟶ Spec (.of k)}
    (hx₂ : x₂ ≫ Limits.pullback.fst p (Spec.algebraMap k L) = x₂') (hy₂ : x₂' ≫ p = y₂)
    {w₂ : Spec (.of Ω₂) ⟶ Limits.pullback p' (Spec.algebraMap k' L')} {w₂' : Spec (.of Ω₂) ⟶ X'}
    {z₂ : Spec (.of Ω₂) ⟶ Spec (.of k')}
    (hw₂ : w₂ ≫ Limits.pullback.fst p' (Spec.algebraMap k' L') = w₂') (hz₂ : w₂' ≫ p' = z₂)
    {v₂ : Spec (.of Ω₂) ⟶ Limits.pullback p (Spec.algebraMap k L)}
    (hv₂ : w₂ ≫ geometricMap hg κ hκ = v₂)
    (H₂ : Function.Bijective (mapAutFiber (geometricMap hg κ hκ) hv₂))
    (d : SectionClasses p hx hy) :
    restrict hw₂ hz₂ hg κ hκ hv₂ H₂ (basePointEquiv hx hy hx₂ hy₂ d) =
      basePointEquiv hw hz hw₂ hz₂ (restrict hw hz hg ι hι hv₀ H d) := by
  rw [basePointEquiv_apply, basePointEquiv_apply]
  exact restrict_map hw hz hg ι hι hv₀ H κ hκ hx₂ hy₂ hw₂ hz₂ hg hv₂ H₂ _ _ _ _ (by simp) d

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
  obtain ⟨e, he⟩ := exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
    (hx := hx) (hy := hy) hw hz hg rfl γ H
  obtain ⟨e', he'⟩ := exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
    (hx := hw) (hy := hz) ht hc hg' rfl δ H'
  obtain ⟨e'', he''⟩ := exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
    (hx := hx) (hy := hy) ht hc hg'' ht₁ (mapFiberIso g rfl rfl δ ≪≫ γ) H''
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
geometrically connected holds by `TauCeti.connectedSpace_pullback_of_isPullback`. -/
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
        (sq.lift_snd _ _ _) := by
  rw [baseChange_def]
  exact restrict_sectionClass hw₁ hz₁ sq.w _ _ rfl _ a ha _ _ (sq.lift_fst _ _ _)

/-- **Restriction to an extension of the base field in `K` is natural**: for morphisms `f : X ⟶ Y`
over `k` and `f' : X₁ ⟶ Y₁` over `k'` that are compatible with the projections of the base changes,
restricting the image of a class under `f` gives the image under `f'` of the restricted class. The
base points of `Y` and `Y₁` may lie over another separably closed algebraic extension `L` of `k`
that contains `k'`. -/
theorem baseChange_map {L : Type u} [Field L] [IsSepClosed L] [Algebra k L]
    [Algebra.IsAlgebraic k L] [Algebra k' L] [IsScalarTower k k' L] [Algebra.IsAlgebraic k' L]
    {Y Y₁ : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace Y₁] [QuasiSeparatedSpace Y₁] {q : Y ⟶ Spec (.of k)} {q₁ : Y₁ ⟶ Spec (.of k')}
    [ConnectedSpace ↥(Limits.pullback q (Spec.algebraMap k L))]
    [ConnectedSpace ↥(Limits.pullback q₁ (Spec.algebraMap k' L))]
    {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
    {s : Spec (.of Ω₁) ⟶ Limits.pullback q (Spec.algebraMap k L)} {s' : Spec (.of Ω₁) ⟶ Y}
    {b : Spec (.of Ω₁) ⟶ Spec (.of k)}
    (hs : s ≫ Limits.pullback.fst q (Spec.algebraMap k L) = s') (hb : s' ≫ q = b)
    {t : Spec (.of Ω₂) ⟶ Limits.pullback q₁ (Spec.algebraMap k' L)} {t' : Spec (.of Ω₂) ⟶ Y₁}
    {c : Spec (.of Ω₂) ⟶ Spec (.of k')}
    (ht : t ≫ Limits.pullback.fst q₁ (Spec.algebraMap k' L) = t') (hc : t' ≫ q₁ = c)
    {h₁ : Y₁ ⟶ Y} (sqY : IsPullback h₁ q₁ q (Spec.algebraMap k k')) (f : X ⟶ Y) (hf : f ≫ q = p)
    (f' : X₁ ⟶ Y₁) (hf' : f' ≫ q₁ = p₁) (hff' : f' ≫ h₁ = g₁ ≫ f) (d : SectionClasses p hx hy) :
    baseChange ht hc sqY (map hs hb f hf d) = map ht hc f' hf' (baseChange hw₁ hz₁ sq d) := by
  rw [baseChange_def, baseChange_def]
  exact restrict_map hw₁ hz₁ sq.w _ _ rfl _ _ _ hs hb ht hc sqY.w rfl _ f hf f' hf' hff' d

/-- Restriction to an extension of the base field in `K` is compatible with the change of base
points, also of base points over another separably closed algebraic extension `L` of `k` that
contains `k'`. -/
theorem baseChange_basePointEquiv {L : Type u} [Field L] [IsSepClosed L] [Algebra k L]
    [Algebra.IsAlgebraic k L] [Algebra k' L] [IsScalarTower k k' L] [Algebra.IsAlgebraic k' L]
    [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k L))]
    [ConnectedSpace ↥(Limits.pullback p₁ (Spec.algebraMap k' L))]
    {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
    {x₂ : Spec (.of Ω₁) ⟶ Limits.pullback p (Spec.algebraMap k L)} {x₂' : Spec (.of Ω₁) ⟶ X}
    {y₂ : Spec (.of Ω₁) ⟶ Spec (.of k)}
    (hx₂ : x₂ ≫ Limits.pullback.fst p (Spec.algebraMap k L) = x₂') (hy₂ : x₂' ≫ p = y₂)
    {w₂ : Spec (.of Ω₂) ⟶ Limits.pullback p₁ (Spec.algebraMap k' L)} {w₂' : Spec (.of Ω₂) ⟶ X₁}
    {z₂ : Spec (.of Ω₂) ⟶ Spec (.of k')}
    (hw₂ : w₂ ≫ Limits.pullback.fst p₁ (Spec.algebraMap k' L) = w₂') (hz₂ : w₂' ≫ p₁ = z₂)
    (d : SectionClasses p hx hy) :
    baseChange hw₂ hz₂ sq (basePointEquiv hx hy hx₂ hy₂ d) =
      basePointEquiv hw₁ hz₁ hw₂ hz₂ (baseChange hw₁ hz₁ sq d) := by
  rw [baseChange_def, baseChange_def]
  exact restrict_basePointEquiv hw₁ hz₁ sq.w _ _ rfl _ _ _ hx₂ hy₂ hw₂ hz₂ rfl _ d

/-- Restriction to `k` itself is the identity. -/
@[simp]
theorem baseChange_id (sq : IsPullback (𝟙 X) p p (Spec.algebraMap k k))
    (c : SectionClasses p hx hy) : baseChange hx hy sq c = c := by
  rw [baseChange_def]
  exact restrict_id sq.w _ _ rfl _ c

/-- **Restriction to extensions of the base field in `K`, in stages.** For extensions `k''/k'/k` in
`K`, restricting classes of Galois sections to `k'` and then to `k''` is restricting them to
`k''`. -/
theorem baseChange_baseChange {k'' : Type u} [Field k''] [Algebra k' k''] [Algebra k k'']
    [Algebra k'' K] [IsScalarTower k' k'' K] [IsScalarTower k k'' K] [Algebra.IsAlgebraic k'' K]
    {X₂ : Scheme.{u}} [CompactSpace X₂] [QuasiSeparatedSpace X₂] {p₂ : X₂ ⟶ Spec (.of k'')}
    [ConnectedSpace ↥(Limits.pullback p₂ (Spec.algebraMap k'' K))]
    {t : Spec (.of Ω'') ⟶ Limits.pullback p₂ (Spec.algebraMap k'' K)} {t' : Spec (.of Ω'') ⟶ X₂}
    {c : Spec (.of Ω'') ⟶ Spec (.of k'')}
    (ht : t ≫ Limits.pullback.fst p₂ (Spec.algebraMap k'' K) = t') (hc : t' ≫ p₂ = c)
    {g₂ : X₂ ⟶ X₁} (sq₂ : IsPullback g₂ p₂ p₁ (Spec.algebraMap k' k'')) {g₃ : X₂ ⟶ X}
    (hg₃ : g₂ ≫ g₁ = g₃) (sq₃ : IsPullback g₃ p₂ p (Spec.algebraMap k k''))
    (d : SectionClasses p hx hy) :
    baseChange ht hc sq₂ (baseChange hw₁ hz₁ sq d) = baseChange ht hc sq₃ d := by
  rw [baseChange_def, baseChange_def, baseChange_def]
  exact restrict_restrict hw₁ hz₁ sq.w _ _ rfl _ ht hc sq₂.w _ _ rfl _ hg₃ sq₃.w _ _ rfl _ d

end BaseChange

end SectionClasses

end TauCeti.FiniteEtaleScheme
