/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.PUnit
public import TauCeti.Algebra.AlgebraicGroup.FrobeniusTorsor.Pullback
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Cofree

import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.Trivial

/-!
# The trivial torsors with a Frobenius

Let `G = Spec H` be a flat affine group over `k`, and let `σ` be an endomorphism of a commutative
`k`-algebra `L`. A point `b` of `G` with values in `L` defines a Frobenius `b σ` on the trivial
`G`-torsor over `L`: the isomorphism from `σ^* (Spec L × G) = Spec L × G` to `Spec L × G` is the
left translation by `b`. This file defines this torsor with a Frobenius,
`TauCeti.FrobeniusTorsor.ofPoint σ b`.

A map between the torsors of `b` and `c` is the left translation by a point `g` of `G` with
`g * b * (σ g)⁻¹ = c`. So the torsors `ofPoint σ b` form a full subcategory of all torsors with a
Frobenius, equivalent to the groupoid of `σ`-twisted conjugation on `G(L)`, and their isomorphism
classes are the `σ`-conjugacy classes. A torsor with a Frobenius belongs to this subcategory if and
only if it has a section over `L`.

## Main definitions

* `TauCeti.FrobeniusTorsor.ofPoint σ b`: the trivial torsor with Frobenius `b σ`.
* `TauCeti.FrobeniusTorsor.ofPointHom`: the maps between these torsors given by translations.
* `TauCeti.FrobeniusTorsor.ofPointFunctor σ`: the functor `b ↦ ofPoint σ b` from the groupoid of
  `σ`-twisted conjugation. It is fully faithful.
* `TauCeti.FrobeniusTorsor.pullbackOfPoint`: the pullback of the torsor of `b` along `θ` is the
  torsor of `θ(b)`. This is natural by `TauCeti.FrobeniusTorsor.ofPointFunctorCompPullbackIso`.

## Main results

* `TauCeti.FrobeniusTorsor.nonempty_iso_ofPoint_iff`: the torsors of `b` and `c` are isomorphic if
  and only if `b` and `c` are `σ`-conjugate.
* `TauCeti.FrobeniusTorsor.exists_nonempty_iso_ofPoint_iff`: a torsor with a Frobenius is isomorphic
  to the torsor of a point if and only if it has a section.
* `TauCeti.FrobeniusTorsor.nonempty_equivalence_punit`: for the trivial group the groupoid of
  torsors with a Frobenius is terminal.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1 and §3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.2.
-/

public section

open CategoryTheory WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open MonoidHom.TwistedConjGroupoid (conjugator conjugator_homMk conjugator_map
  conjugator_mul_mul_inv homMk objEquiv objEquiv_symm_map_obj)
open scoped TensorProduct

namespace TauCeti

universe u v w

namespace FrobeniusTorsor

open ComoduleAlgebra (cofree cofreeLift translate)

variable {k : Type w} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {L L' : Type u} [CommRing L] [Algebra k L] [CommRing L'] [Algebra k L']

/-! ### The torsor of a point -/

section OfPoint

variable [Module.Flat k H] {σ : L →ₐ[k] L} {σ' : L' →ₐ[k] L'}

/-- **The trivial torsor with Frobenius `b σ`**, for a point `b` of `G` with values in `L`: the
torsor `Spec L × G` with the left translation by `b` as isomorphism from its pullback along `σ`. The
`σ`-semilinear map of coordinate rings belongs to the inverse of this isomorphism, so it is the
translation by `b⁻¹`. -/
noncomputable def ofPoint (σ : L →ₐ[k] L) (b : WithConv (H →ₐ[k] L)) : FrobeniusTorsor H σ :=
  letI := cofree k H L
  { carrier := L ⊗[k] H
    isTorsor := ComoduleAlgebra.isTorsor_cofree k H L
    frob := translate σ b⁻¹
    frob_algebraMap := ComoduleAlgebra.translate_algebraMap σ b⁻¹
    coact_frob := ComoduleAlgebra.coact_translate σ b⁻¹ }

/-- The coordinate ring of the trivial torsor is `L ⊗[k] H`. -/
noncomputable def ofPointEquiv (σ : L →ₐ[k] L) (b : WithConv (H →ₐ[k] L)) :
    L ⊗[k] H ≃ₐ[L] (ofPoint σ b).carrier :=
  AlgEquiv.refl

/-- The Frobenius of the torsor of `b` is the translation by `b⁻¹` on the coordinate ring. -/
@[simp]
theorem frob_ofPointEquiv (b : WithConv (H →ₐ[k] L)) (x : L ⊗[k] H) :
    (ofPoint σ b).frob (ofPointEquiv σ b x) = ofPointEquiv σ b (translate σ b⁻¹ x) :=
  (rfl)

/-- The coaction on the coordinate ring of the trivial torsor is that of the cofree comodule. -/
theorem coact_ofPointEquiv (b : WithConv (H →ₐ[k] L)) (x : L ⊗[k] H) :
    Comodule.coact (R := k) (C := H) (ofPointEquiv σ b x) =
      Algebra.TensorProduct.map ((ofPointEquiv σ b : _ →ₐ[L] _).restrictScalars k) (AlgHom.id k H)
        (Comodule.cofreeCoact k H L x) :=
  -- `ofPointEquiv σ b` is by definition the identity of `L ⊗[k] H`.
  (DFunLike.congr_fun (Algebra.TensorProduct.map_id (R := k) (A := L ⊗[k] H) (B := H)) _).symm

omit [Module.Flat k H] in
/-- The intertwining equation of the translation by `g`, in terms of inverses. -/
private theorem mapValue_inv_mul_eq {θ : L →ₐ[k] L'} {b : WithConv (H →ₐ[k] L)}
    {c g : WithConv (H →ₐ[k] L')} :
    AlgHom.mapValue θ b⁻¹ * g = AlgHom.mapValue σ' g * c⁻¹ ↔
      g * c * (AlgHom.mapValue σ' g)⁻¹ = AlgHom.mapValue θ b := by
  rw [map_inv, inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]

/-- **The translation by `g`**, as a map over `θ` from the coordinate ring of the torsor of `b` to
that of the torsor of `c`. It commutes with the Frobenii if `g * c * (σ' g)⁻¹` is the image `θ(b)`
of `b`. On points it is `x ↦ g * x`, from the torsor of `c` to that of `b`. -/
noncomputable def ofPointHom (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')} (g : WithConv (H →ₐ[k] L'))
    (h : g * c * (AlgHom.mapValue σ' g)⁻¹ = AlgHom.mapValue θ b) :
    SemilinearHom θ (ofPoint σ b) (ofPoint σ' c) where
  toAlgHom := translate θ g
  map_algebraMap := ComoduleAlgebra.translate_algebraMap θ g
  coact_map := ComoduleAlgebra.coact_translate θ g
  map_frob := DFunLike.congr_fun <| show (translate θ g).comp (translate σ b⁻¹) =
      (translate σ' c⁻¹).comp (translate θ g) by
    rw [ComoduleAlgebra.translate_comp_translate, ComoduleAlgebra.translate_comp_translate,
      mapValue_inv_mul_eq.2 h, hθ]

@[simp]
theorem ofPointHom_ofPointEquiv (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')} (g : WithConv (H →ₐ[k] L'))
    (h : g * c * (AlgHom.mapValue σ' g)⁻¹ = AlgHom.mapValue θ b) (x : L ⊗[k] H) :
    (ofPointHom θ hθ g h).toAlgHom (ofPointEquiv σ b x) =
      ofPointEquiv σ' c (translate θ g x) :=
  (rfl)

/-- Two maps out of the coordinate ring of the torsor of a point are equal if they agree on the
elements of `L ⊗[k] H`. -/
theorem SemilinearHom.ofPoint_ext {θ : L →ₐ[k] L'} {b : WithConv (H →ₐ[k] L)}
    {Q : FrobeniusTorsor H σ'} {φ ψ : SemilinearHom θ (ofPoint σ b) Q}
    (h : ∀ x, φ.toAlgHom (ofPointEquiv σ b x) = ψ.toAlgHom (ofPointEquiv σ b x)) : φ = ψ :=
  SemilinearHom.ext <| (ofPointEquiv σ b).surjective.forall.2 h

/-- The translations by two points are equal if and only if the points are. -/
@[simp]
theorem ofPointHom_inj {θ : L →ₐ[k] L'} {hθ : σ'.comp θ = θ.comp σ}
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')} {g g' : WithConv (H →ₐ[k] L')}
    {h : g * c * (AlgHom.mapValue σ' g)⁻¹ = AlgHom.mapValue θ b}
    {h' : g' * c * (AlgHom.mapValue σ' g')⁻¹ = AlgHom.mapValue θ b} :
    ofPointHom θ hθ g h = ofPointHom θ hθ g' h' ↔ g = g' := by
  refine ⟨fun e ↦ ComoduleAlgebra.translate_injective θ (AlgHom.ext fun x ↦ ?_), by rintro rfl; rfl⟩
  refine (ofPointEquiv σ' c).injective ?_
  rw [← ofPointHom_ofPointEquiv θ hθ g h, ← ofPointHom_ofPointEquiv θ hθ g' h', e]

/-- **The maps between the torsors of points are the translations** by the points that intertwine
the Frobenii. -/
theorem SemilinearHom.exists_eq_ofPointHom {θ : L →ₐ[k] L'} (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')}
    (φ : SemilinearHom θ (ofPoint σ b) (ofPoint σ' c)) : ∃ g h, φ = ofPointHom θ hθ g h := by
  obtain ⟨g, hg, -⟩ :=
    ComoduleAlgebra.existsUnique_eq_translate (φ := φ.toAlgHom) φ.map_algebraMap φ.coact_map
  have h : (translate θ g).comp (translate σ b⁻¹) = (translate σ' c⁻¹).comp (translate θ g) := by
    rw [← hg]
    exact AlgHom.ext φ.map_frob
  rw [ComoduleAlgebra.translate_comp_translate, ComoduleAlgebra.translate_comp_translate, hθ] at h
  exact ⟨g, mapValue_inv_mul_eq.1 (ComoduleAlgebra.translate_injective _ h),
    SemilinearHom.ext (DFunLike.congr_fun hg)⟩

/-! ### Pullback -/

/-- **The pullback of the torsor of `b`** along `θ` is the torsor of the image `c = θ(b)`. -/
noncomputable def pullbackOfPoint (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')} (hc : AlgHom.mapValue θ b = c) :
    ofPoint σ' c ≅ (ofPoint σ b).pullback θ hθ :=
  isoPullback (ofPointHom θ hθ 1 (by rw [map_one, inv_one, mul_one, one_mul, hc])) hθ

@[simp]
theorem pullbackOfPoint_hom_toPullback (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')} (hc : AlgHom.mapValue θ b = c)
    (x : L ⊗[k] H) :
    (pullbackOfPoint θ hθ hc).hom.comorphism.toAlgHom
        (((ofPoint σ b).toPullback θ hθ).toAlgHom (ofPointEquiv σ b x)) =
      ofPointEquiv σ' c (Algebra.TensorProduct.map θ (AlgHom.id k H) x) := by
  simp [pullbackOfPoint]

@[simp]
theorem pullbackOfPoint_inv_ofPointEquiv (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')} (hc : AlgHom.mapValue θ b = c)
    (x : L ⊗[k] H) :
    (pullbackOfPoint θ hθ hc).inv.comorphism.toAlgHom
        (ofPointEquiv σ' c (Algebra.TensorProduct.map θ (AlgHom.id k H) x)) =
      ((ofPoint σ b).toPullback θ hθ).toAlgHom (ofPointEquiv σ b x) := by
  rw [← pullbackOfPoint_hom_toPullback θ hθ hc, inv_comorphism_hom_comorphism_apply]

/-! ### The functor from the groupoid of twisted conjugation -/

/-- The morphism from the torsor of `b` to that of `c` given on points by `x ↦ g * x`, for a point
`g` with `g * b * (σ g)⁻¹ = c`. -/
noncomputable def ofPointMap {b c : WithConv (H →ₐ[k] L)} (g : WithConv (H →ₐ[k] L))
    (h : g * b * (AlgHom.mapValue σ g)⁻¹ = c) : ofPoint σ b ⟶ ofPoint σ c :=
  ⟨ofPointHom (AlgHom.id k L) ((AlgHom.comp_id σ).trans (AlgHom.id_comp σ).symm) g
    (by rw [h, AlgHom.mapValue_id, MonoidHom.id_apply])⟩

@[simp]
theorem ofPointMap_comorphism_ofPointEquiv {b c : WithConv (H →ₐ[k] L)} (g : WithConv (H →ₐ[k] L))
    (h : g * b * (AlgHom.mapValue σ g)⁻¹ = c) (x : L ⊗[k] H) :
    (ofPointMap g h).comorphism.toAlgHom (ofPointEquiv σ c x) =
      ofPointEquiv σ b (translate (AlgHom.id k L) g x) := by
  rw [ofPointMap, ofPointHom_ofPointEquiv]

/-- Two morphisms to the torsor of a point are equal if they agree on the elements of
`L ⊗[k] H`. -/
theorem hom_ofPoint_ext {P : FrobeniusTorsor H σ} {c : WithConv (H →ₐ[k] L)}
    {f f' : P ⟶ ofPoint σ c}
    (h : ∀ x, f.comorphism.toAlgHom (ofPointEquiv σ c x) =
      f'.comorphism.toAlgHom (ofPointEquiv σ c x)) : f = f' :=
  Hom.ext (SemilinearHom.ofPoint_ext h)

/-- The isomorphism of the pullback of the torsor of a point with the torsor of the image point is
natural for left translations. -/
theorem pullbackOfPoint_hom_naturality (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b₁ b₂ : WithConv (H →ₐ[k] L)} {c₁ c₂ : WithConv (H →ₐ[k] L')}
    (h₁ : AlgHom.mapValue θ b₁ = c₁) (h₂ : AlgHom.mapValue θ b₂ = c₂) (g : WithConv (H →ₐ[k] L))
    (hg : g * b₁ * (AlgHom.mapValue σ g)⁻¹ = b₂)
    (hg' : AlgHom.mapValue θ g * c₁ * (AlgHom.mapValue σ' (AlgHom.mapValue θ g))⁻¹ = c₂) :
    ofPointMap (AlgHom.mapValue θ g) hg' ≫ (pullbackOfPoint θ hθ h₂).hom =
      (pullbackOfPoint θ hθ h₁).hom ≫ pullbackMap (ofPointMap g hg) θ hθ := by
  refine Hom.ext (SemilinearHom.pullback_ext ((ofPointEquiv σ b₂).surjective.forall.2 fun x ↦ ?_))
  have h : (translate (AlgHom.id k L') (AlgHom.mapValue θ g)).comp (translate θ 1) =
      (translate θ 1).comp (translate (AlgHom.id k L) g) := by
    rw [ComoduleAlgebra.translate_comp_translate, ComoduleAlgebra.translate_comp_translate,
      AlgHom.id_comp, AlgHom.comp_id, map_one, one_mul, mul_one]
  simpa using DFunLike.congr_fun h x

/-- The left translations by two points are equal if and only if the points are. -/
@[simp]
theorem ofPointMap_inj {b c g g' : WithConv (H →ₐ[k] L)}
    {h : g * b * (AlgHom.mapValue σ g)⁻¹ = c} {h' : g' * b * (AlgHom.mapValue σ g')⁻¹ = c} :
    ofPointMap g h = ofPointMap g' h' ↔ g = g' := by
  rw [ofPointMap, ofPointMap, Hom.mk.injEq, ofPointHom_inj]

/-- **The morphisms from the torsor of `b` to that of `c`** are the left translations by the points
`g` with `g * b * (σ g)⁻¹ = c`. -/
theorem exists_eq_ofPointMap {b c : WithConv (H →ₐ[k] L)} (f : ofPoint σ b ⟶ ofPoint σ c) :
    ∃ g h, f = ofPointMap g h := by
  obtain ⟨g, h, hg⟩ := f.comorphism.exists_eq_ofPointHom
    ((AlgHom.comp_id σ).trans (AlgHom.id_comp σ).symm)
  exact ⟨g, by rwa [AlgHom.mapValue_id, MonoidHom.id_apply] at h, Hom.ext hg⟩

-- The body is exposed because the lemma of `@[simps]` on `map` does not typecheck otherwise.
/-- **From points to torsors with a Frobenius.** The functor from the groupoid of `σ`-twisted
conjugation on `G(L)` that sends `b` to the trivial torsor with Frobenius `b σ`, and the arrow
`g : b ⟶ g * b * (σ g)⁻¹` to the left translation by `g`. -/
@[simps, expose]
noncomputable def ofPointFunctor (σ : L →ₐ[k] L) :
    σ.TwistedConjGroupoid H ⥤ FrobeniusTorsor H σ where
  obj b := ofPoint σ ((objEquiv _).symm b)
  map g := ofPointMap (conjugator g) (conjugator_mul_mul_inv g)
  map_id b := hom_ofPoint_ext fun x ↦ by simp
  map_comp f g := hom_ofPoint_ext fun x ↦ by
    simp [← AlgHom.comp_apply, ComoduleAlgebra.translate_comp_translate]

instance : (ofPointFunctor (H := H) σ).Faithful where
  map_injective {_ _ g g'} h := MonoidHom.TwistedConjGroupoid.hom_ext <|
    (ofPointMap_inj (h := conjugator_mul_mul_inv g) (h' := conjugator_mul_mul_inv g')).1 h

instance : (ofPointFunctor (H := H) σ).Full where
  map_surjective {b c} f := by
    obtain ⟨g, h, rfl⟩ := exists_eq_ofPointMap f
    obtain ⟨b, rfl⟩ := (objEquiv _).surjective b
    obtain ⟨c, rfl⟩ := (objEquiv _).surjective c
    let g' : objEquiv _ b ⟶ objEquiv _ c :=
      homMk g (by simpa only [Equiv.symm_apply_apply] using h)
    exact ⟨g', (ofPointMap_inj (h := conjugator_mul_mul_inv g') (h' := h)).2 (conjugator_homMk g _)⟩

/-- **The torsors of two points are isomorphic if and only if the points are `σ`-conjugate.** -/
theorem nonempty_iso_ofPoint_iff {b c : WithConv (H →ₐ[k] L)} :
    Nonempty (ofPoint σ b ≅ ofPoint σ c) ↔
      MonoidHom.TwistedConjClasses.mk (AlgHom.mapValue σ) b = .mk (AlgHom.mapValue σ) c := by
  rw [← MonoidHom.TwistedConjGroupoid.isIsomorphic_objEquiv_iff]
  have h (b : WithConv (H →ₐ[k] L)) : ofPoint σ b = (ofPointFunctor σ).obj (objEquiv _ b) := by
    rw [ofPointFunctor_obj, Equiv.symm_apply_apply]
  rw [h b, h c]
  exact (Functor.FullyFaithful.ofFullyFaithful (ofPointFunctor σ)).isoEquiv.symm.nonempty_congr

/-- **The torsors of points are compatible with pullback**: the pullback along `θ` of the torsor of
`b` is the torsor of `θ(b)`, naturally in `b`. -/
noncomputable def ofPointFunctorCompPullbackIso (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    (h : (AlgHom.mapValue (H := H) θ).comp (AlgHom.mapValue σ) =
      (AlgHom.mapValue σ').comp (AlgHom.mapValue θ)) :
    MonoidHom.TwistedConjGroupoid.map (AlgHom.mapValue θ) h ⋙ ofPointFunctor σ' ≅
      ofPointFunctor σ ⋙ pullbackFunctor θ hθ :=
  NatIso.ofComponents
    (fun b ↦ pullbackOfPoint θ hθ (objEquiv_symm_map_obj (AlgHom.mapValue θ) h b).symm)
    fun {b c} g ↦ by
      let g' := (MonoidHom.TwistedConjGroupoid.map (AlgHom.mapValue θ) h).map g
      have hg' : conjugator g' = AlgHom.mapValue θ (conjugator g) := conjugator_map _ h g
      have e : ofPointMap (conjugator g') (conjugator_mul_mul_inv g') =
          ofPointMap (AlgHom.mapValue θ (conjugator g)) (hg' ▸ conjugator_mul_mul_inv g') :=
        ofPointMap_inj.2 hg'
      exact (congrArg (· ≫ _) e).trans
        (pullbackOfPoint_hom_naturality θ hθ _ _ (conjugator g) (conjugator_mul_mul_inv g) _)

/-! ### Torsors with a section -/

omit [Module.Flat k H] in
/-- The orbit map `(l, x) ↦ s(l) * x` of a section `s` of a torsor is a map over `L`. -/
private theorem cofreeLift_algebraMap (P : FrobeniusTorsor H σ) (s : P.carrier →ₐ[L] L) (l : L) :
    cofreeLift (s.restrictScalars k) (algebraMap L P.carrier l) = algebraMap L (L ⊗[k] H) l := by
  rw [ComoduleAlgebra.cofreeLift_apply_of_mem_coinvariants _ (P.isTorsor.algebraMap_mem l)]
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- The isomorphism `Spec L × G ≅ P` of torsors, `(l, x) ↦ s(l) * x`, that is given by a section `s`
of `P`. -/
private noncomputable def sectionEquiv (P : FrobeniusTorsor H σ) (s : P.carrier →ₐ[L] L) :
    P.carrier ≃ₐ[L] L ⊗[k] H :=
  letI := cofree k H L
  let φ : P.carrier →ₐ[L] L ⊗[k] H :=
    { (cofreeLift (s.restrictScalars k)).toRingHom with
      commutes' := P.cofreeLift_algebraMap s }
  .ofBijective φ <| (ComoduleAlgebra.isTorsor_cofree k H L).bijective_of_coact_eq
    P.isTorsor.bijective_galoisMap φ (ComoduleAlgebra.coact_cofreeLift (s.restrictScalars k))

private theorem restrictScalars_sectionEquiv (P : FrobeniusTorsor H σ) (s : P.carrier →ₐ[L] L) :
    (P.sectionEquiv s).toAlgHom.restrictScalars k = cofreeLift (s.restrictScalars k) :=
  rfl

/-- A section identifies the Frobenius of a torsor with a translation. -/
private theorem exists_cofreeLift_comp_frob_eq (P : FrobeniusTorsor H σ)
    (s : P.carrier →ₐ[L] L) : ∃ g : WithConv (H →ₐ[k] L),
      (cofreeLift (s.restrictScalars k)).comp P.frob =
        (translate σ g).comp (cofreeLift (s.restrictScalars k)) := by
  let := cofree k H L
  let e := P.sectionEquiv s
  -- The Frobenius moves the section `s` to `s ∘ frob`, which is over `σ`.
  let q : L ⊗[k] H →ₐ[k] L :=
    (s.restrictScalars k).comp (P.frob.comp (e.symm.toAlgHom.restrictScalars k))
  have hq : Algebra.TensorProduct.lift σ (q.comp includeRight) (fun _ _ ↦ .all _ _) = q := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun l ↦ ?_) (by simp [AlgHom.restrictScalars_self])
    have hl : e.symm (l ⊗ₜ 1) = algebraMap L P.carrier l := by
      rw [← e.symm.commutes l, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply]
    simp [q, hl]
  have hqe : q.comp (cofreeLift (s.restrictScalars k)) = (s.restrictScalars k).comp P.frob := by
    rw [← restrictScalars_sectionEquiv]
    ext a
    simp [q, e]
  refine ⟨toConv (q.comp includeRight), ?_⟩
  rw [ComoduleAlgebra.cofreeLift_comp _ _ P.coact_frob, ComoduleAlgebra.translate_def,
    ComoduleAlgebra.cofreeLift_comp _ _ (ComoduleAlgebra.coact_cofreeLift _), ofConv_toConv, hq,
    hqe]

/-- **A torsor with a Frobenius comes from a point if and only if it has a section**: it is
isomorphic to the trivial torsor with Frobenius `b σ`, for some point `b` of `G` with values in `L`,
if and only if there is an algebra map over `L` from its coordinate ring to `L`. -/
theorem exists_nonempty_iso_ofPoint_iff {P : FrobeniusTorsor H σ} :
    (∃ b, Nonempty (P ≅ ofPoint σ b)) ↔ Nonempty (P.carrier →ₐ[L] L) := by
  constructor
  · rintro ⟨b, ⟨e⟩⟩
    exact ⟨(Bialgebra.counitAlgHom L (L ⊗[k] H)).comp <|
      (ofPointEquiv σ b).symm.toAlgHom.comp e.inv.comorphism.toAlgHomOver⟩
  · rintro ⟨s⟩
    obtain ⟨g, hg⟩ := P.exists_cofreeLift_comp_frob_eq s
    let φ : SemilinearHom (AlgHom.id k L) P (ofPoint σ g⁻¹) :=
      { toAlgHom := ((ofPointEquiv σ g⁻¹).toAlgHom.restrictScalars k).comp
          (cofreeLift (s.restrictScalars k))
        map_algebraMap l := by
          rw [AlgHom.comp_apply, cofreeLift_algebraMap]
          exact (ofPointEquiv σ g⁻¹).commutes l
        coact_map := ComoduleAlgebra.coact_cofreeLift _
        map_frob a := by
          simpa using congrArg (ofPointEquiv σ g⁻¹) (DFunLike.congr_fun hg a) }
    exact ⟨g⁻¹, ⟨((Groupoid.isoEquivHom (ofPoint σ g⁻¹) P).symm (Hom.mk φ)).symm⟩⟩

/-- The essential image of the functor `ofPointFunctor σ` consists of the torsors with a section. -/
theorem essImage_ofPointFunctor_iff {P : FrobeniusTorsor H σ} :
    (ofPointFunctor σ).essImage P ↔ Nonempty (P.carrier →ₐ[L] L) := by
  rw [← exists_nonempty_iso_ofPoint_iff, ← (objEquiv _).symm.exists_congr_right]
  exact exists_congr fun b ↦ ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

end OfPoint

/-! ### The trivial group -/

/-- **For the trivial group the groupoid of torsors with a Frobenius is terminal**: there is exactly
one morphism between any two torsors under `Spec k` with a Frobenius. -/
theorem nonempty_equivalence_punit (σ : L →ₐ[k] L) :
    Nonempty (FrobeniusTorsor k σ ≌ Discrete PUnit.{u + 1}) := by
  have h (P : FrobeniusTorsor k σ) : Nonempty (P ≅ ofPoint σ 1) := by
    let e := AlgEquiv.ofBijective (Algebra.ofId L P.carrier) P.isTorsor.bijective_algebraMap
    obtain ⟨b, hb⟩ := exists_nonempty_iso_ofPoint_iff.2 ⟨e.symm.toAlgHom⟩
    rwa [WithConv.convPoint_eq_one b] at hb
  refine (equiv_punit_iff_unique _).2 ⟨⟨ofPoint σ 1⟩, fun P Q ↦ ?_⟩
  obtain ⟨e⟩ := h P
  obtain ⟨e'⟩ := h Q
  refine ⟨⟨⟨e.hom ≫ e'.inv⟩, fun f ↦ ?_⟩⟩
  obtain ⟨g, _, hg⟩ := exists_eq_ofPointMap (e.inv ≫ f ≫ e'.hom)
  obtain ⟨g', _, hg'⟩ := exists_eq_ofPointMap (𝟙 (ofPoint σ (1 : WithConv (k →ₐ[k] L))))
  have : e.inv ≫ f ≫ e'.hom = 𝟙 _ := by
    rw [hg, hg', ofPointMap_inj, WithConv.convPoint_eq_one g, WithConv.convPoint_eq_one g']
  rwa [Iso.inv_comp_eq, Category.comp_id, ← Iso.eq_comp_inv] at this

end FrobeniusTorsor

end TauCeti
