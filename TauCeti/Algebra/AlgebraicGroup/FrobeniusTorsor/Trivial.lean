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
import TauCeti.CategoryTheory.Functor.Basic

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
* `TauCeti.FrobeniusTorsor.twistedConjClass P hP`: the `σ`-conjugacy class of a torsor `P` with a
  Frobenius that has a section.

## Main results

* `TauCeti.FrobeniusTorsor.ofPointHom_comp`: the composite of two translations is a translation.
* `TauCeti.FrobeniusTorsor.nonempty_iso_ofPoint_iff`: the torsors of `b` and `c` are isomorphic if
  and only if `b` and `c` are `σ`-conjugate.
* `TauCeti.FrobeniusTorsor.exists_nonempty_iso_ofPoint_iff`: a torsor with a Frobenius is isomorphic
  to the torsor of a point if and only if it has a section.
* `TauCeti.FrobeniusTorsor.twistedConjClass_eq_iff_nonempty_iso`: two torsors that have sections are
  isomorphic if and only if they have the same class.
* `TauCeti.FrobeniusTorsor.twistedConjClass_pullback`: the class of a pullback along `θ` is the image
  of the class under `θ`.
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

variable {k : Type w} [CommSemiring k] {H : Type v} [CommSemiring H] [HopfAlgebra k H]
  {L L' L'' : Type u} [CommRing L] [Algebra k L] [CommRing L'] [Algebra k L']
  [CommRing L''] [Algebra k L'']

/-! ### The torsor of a point -/

section OfPoint

variable [Module.Flat k H] {σ : L →ₐ[k] L} {σ' : L' →ₐ[k] L'} {σ'' : L'' →ₐ[k] L''}

attribute [local instance] cofree

/-- **The trivial torsor with Frobenius `b σ`**, for a point `b` of `G` with values in `L`: the
torsor `Spec L × G` with the left translation by `b` as isomorphism from its pullback along `σ`. The
`σ`-semilinear map of coordinate rings belongs to the inverse of this isomorphism, so it is the
translation by `b⁻¹`. -/
noncomputable def ofPoint (σ : L →ₐ[k] L) (b : WithConv (H →ₐ[k] L)) : FrobeniusTorsor H σ :=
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
      Algebra.TensorProduct.map ((ofPointEquiv σ b : L ⊗[k] H →ₐ[L] _).restrictScalars k)
        (AlgHom.id k H) (Comodule.coact (R := k) (C := H) x) :=
  -- `ofPointEquiv σ b` is by definition the identity of `L ⊗[k] H`.
  (DFunLike.congr_fun (Algebra.TensorProduct.map_id (R := k) (A := L ⊗[k] H) (B := H)) _).symm

/-- The inverse of `ofPointEquiv` respects the coactions. -/
theorem coact_ofPointEquiv_symm (b : WithConv (H →ₐ[k] L)) (y : (ofPoint σ b).carrier) :
    Comodule.coact (R := k) (C := H) ((ofPointEquiv σ b).symm y) =
      Algebra.TensorProduct.map (((ofPointEquiv σ b).symm : _ →ₐ[L] L ⊗[k] H).restrictScalars k)
        (AlgHom.id k H) (Comodule.coact (R := k) (C := H) y) :=
  ComoduleAlgebra.coact_symm_apply (e := (ofPointEquiv σ b).restrictScalars k)
    (coact_ofPointEquiv b) y

/-- **The translation by `g`**, as a map over `θ` from the coordinate ring of the torsor of `b` to
that of the torsor of `c`. It commutes with the Frobenii if `g * c * (σ' g)⁻¹` is the image `θ(b)`
of `b`. On points it is `x ↦ g * x`, from the torsor of `c` to that of `b`. -/
noncomputable def ofPointHom (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')} (g : WithConv (H →ₐ[k] L'))
    (h : g * c * (AlgHom.mapValue σ' g)⁻¹ = AlgHom.mapValue θ b) :
    SemilinearHom θ (ofPoint σ b) (ofPoint σ' c) where
  toAlgHom := ((ofPointEquiv σ' c : L' ⊗[k] H →ₐ[L'] _).restrictScalars k).comp <|
    (translate θ g).comp
      (((ofPointEquiv σ b).symm : (ofPoint σ b).carrier →ₐ[L] L ⊗[k] H).restrictScalars k)
  map_algebraMap l := by
    simp [ComoduleAlgebra.translate_algebraMap, -Algebra.TensorProduct.algebraMap_apply]
  coact_map := ComoduleAlgebra.coact_comp_apply (coact_ofPointEquiv c) <|
    ComoduleAlgebra.coact_comp_apply (ComoduleAlgebra.coact_translate θ g)
      (coact_ofPointEquiv_symm b)
  map_frob a := by
    obtain ⟨x, rfl⟩ := (ofPointEquiv σ b).surjective a
    have hx := DFunLike.congr_fun ((ComoduleAlgebra.translate_comp_translate_inv_eq_iff hθ).2 h) x
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at hx
    simpa using hx

@[simp]
theorem ofPointHom_ofPointEquiv (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[k] L)} {c : WithConv (H →ₐ[k] L')} (g : WithConv (H →ₐ[k] L'))
    (h : g * c * (AlgHom.mapValue σ' g)⁻¹ = AlgHom.mapValue θ b) (x : L ⊗[k] H) :
    (ofPointHom θ hθ g h).toAlgHom (ofPointEquiv σ b x) =
      ofPointEquiv σ' c (translate θ g x) := by
  simp [ofPointHom]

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

/-- The translation by the unit point over the identity of `L` is the identity. -/
@[simp]
theorem ofPointHom_one (b : WithConv (H →ₐ[k] L)) :
    ofPointHom (b := b) (c := b) (AlgHom.id k L)
        ((AlgHom.comp_id σ).trans (AlgHom.id_comp σ).symm) 1
        (by rw [map_one, inv_one, mul_one, one_mul, AlgHom.mapValue_id, MonoidHom.id_apply]) =
      .id (ofPoint σ b) :=
  SemilinearHom.ofPoint_ext fun x ↦ by simp

/-- **The composite of two translations** over `θ` and `θ'`, by `g` and by `g'`, is the translation
by `θ'(g) * g'`. -/
@[simp]
theorem ofPointHom_comp {θ : L →ₐ[k] L'} {θ' : L' →ₐ[k] L''} {θ'' : L →ₐ[k] L''}
    (hθ : σ'.comp θ = θ.comp σ) (hθ' : σ''.comp θ' = θ'.comp σ') (e : θ'.comp θ = θ'')
    {b : WithConv (H →ₐ[k] L)} {c g : WithConv (H →ₐ[k] L')} {d g' : WithConv (H →ₐ[k] L'')}
    (h : g * c * (AlgHom.mapValue σ' g)⁻¹ = AlgHom.mapValue θ b)
    (h' : g' * d * (AlgHom.mapValue σ'' g')⁻¹ = AlgHom.mapValue θ' c) :
    (ofPointHom θ' hθ' g' h').comp (ofPointHom θ hθ g h) e =
      ofPointHom θ'' (by rw [← e, ← AlgHom.comp_assoc, hθ', AlgHom.comp_assoc, hθ,
        AlgHom.comp_assoc]) (AlgHom.mapValue θ' g * g') (by
          rw [← e, AlgHom.mapValue_comp, MonoidHom.comp_apply,
            ← MonoidHom.map_mul_map_mul_inv_eq_map (AlgHom.mapValue_comp_mapValue_eq hθ'.symm) h,
            ← h', map_mul, mul_inv_rev]
          simp only [mul_assoc]) :=
  SemilinearHom.ofPoint_ext fun x ↦ by
    simp [e]

/-- The inverse of the translation by `g` over the identity of `L` is the translation by `g⁻¹`. -/
@[simp]
theorem ofPointHom_symm {b c g : WithConv (H →ₐ[k] L)}
    (h : g * c * (AlgHom.mapValue σ g)⁻¹ = AlgHom.mapValue (AlgHom.id k L) b) :
    (ofPointHom (AlgHom.id k L) ((AlgHom.comp_id σ).trans (AlgHom.id_comp σ).symm) g h).symm =
      ofPointHom (AlgHom.id k L) ((AlgHom.comp_id σ).trans (AlgHom.id_comp σ).symm) g⁻¹ (by
        rw [AlgHom.mapValue_id, MonoidHom.id_apply] at h ⊢
        rw [← h, map_inv]
        group) :=
  SemilinearHom.ofPoint_ext fun x ↦ (ofPointHom (AlgHom.id k L) _ g h).bijective.injective <| by
    rw [SemilinearHom.toAlgHom_symm_toAlgHom_apply, ← AlgHom.comp_apply,
      ← SemilinearHom.toAlgHom_comp _ _ (AlgHom.id_comp _), ofPointHom_comp]
    simp [AlgHom.mapValue_id]

/-- The Frobenius of the torsor of `b` is the translation by `b⁻¹` over `σ`. -/
theorem frobenius_ofPoint (b : WithConv (H →ₐ[k] L)) :
    SemilinearHom.frobenius (ofPoint σ b) = ofPointHom σ rfl b⁻¹
      (by rw [map_inv, inv_inv, inv_mul_cancel, one_mul]) :=
  SemilinearHom.ofPoint_ext fun x ↦ by simp

/-- **The maps between the torsors of points are the translations** by the points that intertwine
the Frobenii. -/
theorem SemilinearHom.exists_eq_ofPointHom {θ : L →ₐ[k] L'} {b : WithConv (H →ₐ[k] L)}
    {c : WithConv (H →ₐ[k] L')} (φ : SemilinearHom θ (ofPoint σ b) (ofPoint σ' c)) :
    ∃ g h, φ = ofPointHom θ φ.comp_eq_comp g h := by
  -- `ψ` is the map `φ` between the coordinate rings, read as a map between tensor products.
  let ψ : L ⊗[k] H →ₐ[k] L' ⊗[k] H :=
    (((ofPointEquiv σ' c).symm : _ →ₐ[L'] L' ⊗[k] H).restrictScalars k).comp <|
      φ.toAlgHom.comp ((ofPointEquiv σ b : L ⊗[k] H →ₐ[L] _).restrictScalars k)
  have hψ (x) : ofPointEquiv σ' c (ψ x) = φ.toAlgHom (ofPointEquiv σ b x) := by simp [ψ]
  have hψ_coact (x : L ⊗[k] H) : Comodule.coact (R := k) (C := H) (ψ x) =
      Algebra.TensorProduct.map ψ (AlgHom.id k H) (Comodule.coact (R := k) (C := H) x) :=
    ComoduleAlgebra.coact_comp_apply (coact_ofPointEquiv_symm c)
      (ComoduleAlgebra.coact_comp_apply φ.coact_map (coact_ofPointEquiv b)) x
  clear_value ψ
  obtain ⟨g, hg, -⟩ := ComoduleAlgebra.existsUnique_eq_translate (θ := θ) (φ := ψ)
    (fun l ↦ (ofPointEquiv σ' c).injective (by
      rw [hψ, AlgEquiv.commutes, φ.map_algebraMap, AlgEquiv.commutes]))
    hψ_coact
  refine ⟨g, (ComoduleAlgebra.translate_comp_translate_inv_eq_iff φ.comp_eq_comp).1 ?_,
    SemilinearHom.ofPoint_ext fun x ↦ by rw [ofPointHom_ofPointEquiv, ← hg, hψ]⟩
  refine AlgHom.ext fun x ↦ (ofPointEquiv σ' c).injective ?_
  rw [← hg, AlgHom.comp_apply, AlgHom.comp_apply, hψ, ← frob_ofPointEquiv, φ.map_frob, ← hψ,
    frob_ofPointEquiv]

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

/-- The map of coordinate rings of the left translation by `g`. -/
@[simp]
theorem comorphism_ofPointMap {b c : WithConv (H →ₐ[k] L)} (g : WithConv (H →ₐ[k] L))
    (h : g * b * (AlgHom.mapValue σ g)⁻¹ = c) :
    (ofPointMap g h).comorphism =
      ofPointHom (AlgHom.id k L) ((AlgHom.comp_id σ).trans (AlgHom.id_comp σ).symm) g
        (by rw [h, AlgHom.mapValue_id, MonoidHom.id_apply]) :=
  (rfl)

/-- Two morphisms to the torsor of a point are equal if they agree on the elements of
`L ⊗[k] H`. -/
theorem hom_ofPoint_ext {P : FrobeniusTorsor H σ} {c : WithConv (H →ₐ[k] L)}
    {f f' : P ⟶ ofPoint σ c}
    (h : ∀ x, f.comorphism.toAlgHom (ofPointEquiv σ c x) =
      f'.comorphism.toAlgHom (ofPointEquiv σ c x)) : f = f' :=
  Hom.ext (SemilinearHom.ofPoint_ext h)

/-- The isomorphism of the pullback of the torsor of a point with the torsor of the image point is
natural for left translations. -/
@[reassoc]
theorem pullbackOfPoint_hom_naturality (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b₁ b₂ : WithConv (H →ₐ[k] L)} {c₁ c₂ : WithConv (H →ₐ[k] L')}
    (h₁ : AlgHom.mapValue θ b₁ = c₁) (h₂ : AlgHom.mapValue θ b₂ = c₂) (g : WithConv (H →ₐ[k] L))
    (hg : g * b₁ * (AlgHom.mapValue σ g)⁻¹ = b₂) :
    ofPointMap (AlgHom.mapValue θ g) (by
        rw [← h₁, ← h₂,
          MonoidHom.map_mul_map_mul_inv_eq_map (AlgHom.mapValue_comp_mapValue_eq hθ.symm) hg]) ≫
        (pullbackOfPoint θ hθ h₂).hom =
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
  rw [Hom.ext_iff, comorphism_ofPointMap, comorphism_ofPointMap, ofPointHom_inj]

/-- The left translation by the unit point is the identity. -/
@[simp]
theorem ofPointMap_one (b : WithConv (H →ₐ[k] L)) :
    ofPointMap 1 (by rw [map_one, one_mul, inv_one, mul_one]) = 𝟙 (ofPoint σ b) :=
  Hom.ext (ofPointHom_one b)

/-- The composite of the left translations by `g` and by `g'` is the left translation by
`g' * g`. -/
@[reassoc (attr := simp)]
theorem ofPointMap_comp {b c d g g' : WithConv (H →ₐ[k] L)}
    (h : g * b * (AlgHom.mapValue σ g)⁻¹ = c) (h' : g' * c * (AlgHom.mapValue σ g')⁻¹ = d) :
    ofPointMap g h ≫ ofPointMap g' h' =
      ofPointMap (g' * g) (by rw [← h', ← h, map_mul, mul_inv_rev]; simp only [mul_assoc]) :=
  Hom.ext <| by
    simp only [comorphism_ofPointMap, comorphism_comp, ofPointHom_comp, AlgHom.mapValue_id,
      MonoidHom.id_apply]

/-- The inverse of the left translation by `g` is the left translation by `g⁻¹`. -/
@[simp]
theorem ofPointMap_inv {b c g : WithConv (H →ₐ[k] L)}
    (h : g * b * (AlgHom.mapValue σ g)⁻¹ = c) :
    inv (ofPointMap g h) = ofPointMap g⁻¹ (by rw [← h, map_inv]; group) :=
  Hom.ext <| by
    rw [comorphism_inv, comorphism_ofPointMap, ofPointHom_symm, comorphism_ofPointMap]

/-- Equal points define equal morphisms, up to the identifications of the torsors of equal
points. -/
theorem ofPointMap_congr {b b' c c' g g' : WithConv (H →ₐ[k] L)} (hb : b = b') (hc : c = c')
    (hg : g = g') (h : g * b * (AlgHom.mapValue σ g)⁻¹ = c) :
    ofPointMap g h = eqToHom (congrArg (ofPoint σ) hb) ≫
      ofPointMap g' (by rw [← hb, ← hc, ← hg, h]) ≫ eqToHom (congrArg (ofPoint σ) hc).symm := by
  subst hb hc hg
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- **The morphisms from the torsor of `b` to that of `c`** are the left translations by the points
`g` with `g * b * (σ g)⁻¹ = c`. -/
theorem exists_eq_ofPointMap {b c : WithConv (H →ₐ[k] L)} (f : ofPoint σ b ⟶ ofPoint σ c) :
    ∃ g h, f = ofPointMap g h := by
  obtain ⟨g, h, hg⟩ := f.comorphism.exists_eq_ofPointHom
  exact ⟨g, by rwa [AlgHom.mapValue_id, MonoidHom.id_apply] at h, Hom.ext hg⟩

/-- **From points to torsors with a Frobenius.** The functor from the groupoid of `σ`-twisted
conjugation on `G(L)` that sends `b` to the trivial torsor with Frobenius `b σ`, and the arrow
`g : b ⟶ g * b * (σ g)⁻¹` to the left translation by `g`. -/
noncomputable def ofPointFunctor (σ : L →ₐ[k] L) :
    σ.TwistedConjGroupoid H ⥤ FrobeniusTorsor H σ where
  obj b := ofPoint σ ((objEquiv _).symm b)
  map g := ofPointMap (conjugator g) (conjugator_mul_mul_inv g)
  map_id b := by simp
  map_comp f g := by simp

/-- The functor sends the object of `b` to the torsor of `b`. -/
@[simp]
theorem ofPointFunctor_obj (b : σ.TwistedConjGroupoid H) :
    (ofPointFunctor σ).obj b = ofPoint σ ((objEquiv _).symm b) :=
  (rfl)

/-- The functor sends an arrow to the left translation by its conjugator. -/
@[simp]
theorem ofPointFunctor_map {b c : σ.TwistedConjGroupoid H} (g : b ⟶ c) :
    (ofPointFunctor σ).map g = eqToHom (ofPointFunctor_obj b) ≫
      ofPointMap (conjugator g) (conjugator_mul_mul_inv g) ≫
      eqToHom (ofPointFunctor_obj c).symm :=
  -- By definition the functor has the values `ofPoint` and `ofPointMap`.
  ofPointMap_congr rfl rfl rfl (conjugator_mul_mul_inv g)

instance : (ofPointFunctor (H := H) σ).Faithful where
  map_injective {_ _ g g'} h := MonoidHom.TwistedConjGroupoid.hom_ext <|
    ofPointMap_inj.1 <| by
      rwa [ofPointFunctor_map, ofPointFunctor_map, cancel_epi, cancel_mono] at h

instance : (ofPointFunctor (H := H) σ).Full where
  map_surjective {b c} f := by
    obtain ⟨b, rfl⟩ := (objEquiv _).surjective b
    obtain ⟨c, rfl⟩ := (objEquiv _).surjective c
    obtain ⟨g, h, hg⟩ := exists_eq_ofPointMap
      (eqToHom (ofPointFunctor_obj _).symm ≫ f ≫ eqToHom (ofPointFunctor_obj _))
    let g' : objEquiv _ b ⟶ objEquiv _ c :=
      homMk g (by simpa only [Equiv.symm_apply_apply] using h)
    refine ⟨g', ?_⟩
    rw [ofPointFunctor_map, (ofPointMap_inj (h' := h)).2 (conjugator_homMk g _), ← hg]
    simp

/-- **The torsors of two points are isomorphic if and only if the points are `σ`-conjugate.** -/
theorem nonempty_iso_ofPoint_iff {b c : WithConv (H →ₐ[k] L)} :
    Nonempty (ofPoint σ b ≅ ofPoint σ c) ↔
      MonoidHom.TwistedConjClasses.mk (AlgHom.mapValue σ) b = .mk (AlgHom.mapValue σ) c := by
  rw [← MonoidHom.TwistedConjGroupoid.isIsomorphic_objEquiv_iff]
  have h (b : WithConv (H →ₐ[k] L)) : ofPoint σ b = (ofPointFunctor σ).obj (objEquiv _ b) := by
    rw [ofPointFunctor_obj, Equiv.symm_apply_apply]
  rw [h b, h c]
  exact (Functor.FullyFaithful.ofFullyFaithful (ofPointFunctor σ)).nonempty_iso_obj_iff

/-- The composite of `ofPointFunctor σ` with a pullback functor sends `b` to the pullback of the
torsor of `b`. -/
theorem ofPointFunctor_comp_pullbackFunctor_obj (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    (b : σ.TwistedConjGroupoid H) : (ofPointFunctor σ ⋙ pullbackFunctor θ hθ).obj b =
      (ofPoint σ ((objEquiv _).symm b)).pullback θ hθ := by
  simp

/-- The composite of `ofPointFunctor σ` with a pullback functor sends an arrow to the pullback of
the left translation by its conjugator. -/
theorem ofPointFunctor_comp_pullbackFunctor_map (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    {b c : σ.TwistedConjGroupoid H} (g : b ⟶ c) :
    (ofPointFunctor σ ⋙ pullbackFunctor θ hθ).map g =
      eqToHom (ofPointFunctor_comp_pullbackFunctor_obj θ hθ b) ≫
        pullbackMap (ofPointMap (conjugator g) (conjugator_mul_mul_inv g)) θ hθ ≫
        eqToHom (ofPointFunctor_comp_pullbackFunctor_obj θ hθ c).symm := by
  dsimp only [Functor.comp_map, pullbackFunctor_obj]
  rw [ofPointFunctor_map, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  dsimp only [pullbackFunctor]

/-- **The torsors of points are compatible with pullback**: the pullback along `θ` of the torsor of
`b` is the torsor of `θ(b)`, naturally in `b`. -/
noncomputable def ofPointFunctorCompPullbackIso (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ) :
    MonoidHom.TwistedConjGroupoid.map (AlgHom.mapValue θ)
        (AlgHom.mapValue_comp_mapValue_eq hθ.symm) ⋙ ofPointFunctor σ' ≅
      ofPointFunctor (H := H) σ ⋙ pullbackFunctor θ hθ :=
  NatIso.ofComponents
    (fun b ↦ eqToIso (ofPointFunctor_obj _) ≪≫
      pullbackOfPoint θ hθ (objEquiv_symm_map_obj _ _ b).symm ≪≫
      eqToIso (ofPointFunctor_comp_pullbackFunctor_obj θ hθ b).symm)
    fun {b c} g ↦ by
      rw [Functor.comp_map, ofPointFunctor_map, ofPointFunctor_comp_pullbackFunctor_map]
      simp only [conjugator_map, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp,
        pullbackOfPoint_hom_naturality_assoc θ hθ (objEquiv_symm_map_obj _ _ b).symm
          (objEquiv_symm_map_obj _ _ c).symm (conjugator g) (conjugator_mul_mul_inv g)]

/-- The component at `b` of the isomorphism `ofPointFunctorCompPullbackIso` is `pullbackOfPoint`. -/
@[simp]
theorem ofPointFunctorCompPullbackIso_hom_app (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    (b : σ.TwistedConjGroupoid H) :
    (ofPointFunctorCompPullbackIso θ hθ).hom.app b = eqToHom (ofPointFunctor_obj _) ≫
      (pullbackOfPoint θ hθ (objEquiv_symm_map_obj _ _ b).symm).hom ≫
      eqToHom (ofPointFunctor_comp_pullbackFunctor_obj θ hθ b).symm := by
  simp [ofPointFunctorCompPullbackIso]

/-- The component at `b` of the inverse of `ofPointFunctorCompPullbackIso` is the inverse of
`pullbackOfPoint`. -/
@[simp]
theorem ofPointFunctorCompPullbackIso_inv_app (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ)
    (b : σ.TwistedConjGroupoid H) :
    (ofPointFunctorCompPullbackIso θ hθ).inv.app b =
      eqToHom (ofPointFunctor_comp_pullbackFunctor_obj θ hθ b) ≫
      (pullbackOfPoint θ hθ (objEquiv_symm_map_obj _ _ b).symm).inv ≫
      eqToHom (ofPointFunctor_obj _).symm := by
  simp [ofPointFunctorCompPullbackIso]

/-! ### Torsors with a section -/

omit [Module.Flat k H] in
/-- A section identifies the Frobenius of a torsor with a translation. -/
private theorem exists_cofreeLift_comp_frob_eq (P : FrobeniusTorsor H σ)
    (s : P.carrier →ₐ[L] L) : ∃ g : WithConv (H →ₐ[k] L),
      (cofreeLift (s.restrictScalars k)).comp P.frob =
        (translate σ g).comp (cofreeLift (s.restrictScalars k)) := by
  let e := ComoduleAlgebra.equivCofree P.isTorsor.bijective_galoisMap s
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
    have he : cofreeLift (s.restrictScalars k) = (e : _ →ₐ[L] L ⊗[k] H).restrictScalars k :=
      (ComoduleAlgebra.restrictScalars_equivCofree P.isTorsor.bijective_galoisMap s).symm
    rw [he]
    ext a
    simp [q]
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
      { toAlgHom := ((ofPointEquiv σ g⁻¹ : L ⊗[k] H →ₐ[L] _).restrictScalars k).comp
          (cofreeLift (s.restrictScalars k))
        map_algebraMap l := by
          simp [← ComoduleAlgebra.equivCofree_apply P.isTorsor.bijective_galoisMap,
            -Algebra.TensorProduct.algebraMap_apply]
        coact_map := ComoduleAlgebra.coact_comp_apply (coact_ofPointEquiv g⁻¹)
          (ComoduleAlgebra.coact_cofreeLift _)
        map_frob a := by
          simpa using congrArg (ofPointEquiv σ g⁻¹) (DFunLike.congr_fun hg a) }
    exact ⟨g⁻¹, ⟨((Groupoid.isoEquivHom (ofPoint σ g⁻¹) P).symm (Hom.mk φ)).symm⟩⟩

/-- The essential image of the functor `ofPointFunctor σ` consists of the torsors with a section. -/
theorem essImage_ofPointFunctor_iff {P : FrobeniusTorsor H σ} :
    (ofPointFunctor σ).essImage P ↔ Nonempty (P.carrier →ₐ[L] L) := by
  rw [← exists_nonempty_iso_ofPoint_iff, ← (objEquiv _).symm.exists_congr_right]
  exact exists_congr fun b ↦ by
    rw [ofPointFunctor_obj]
    exact ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- If a torsor has a section, so does its pullback. -/
theorem nonempty_algHom_pullback {P : FrobeniusTorsor H σ} (hP : Nonempty (P.carrier →ₐ[L] L))
    (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ) :
    Nonempty ((P.pullback θ hθ).carrier →ₐ[L'] L') := by
  obtain ⟨b, ⟨e⟩⟩ := exists_nonempty_iso_ofPoint_iff.2 hP
  exact exists_nonempty_iso_ofPoint_iff.1
    ⟨_, ⟨(pullbackFunctor θ hθ).mapIso e ≪≫ (pullbackOfPoint θ hθ rfl).symm⟩⟩

/-- **The `σ`-conjugacy class of a torsor with a Frobenius that has a section**: the class of every
point `b` of `G` with values in `L` such that the torsor is isomorphic to the trivial torsor with
Frobenius `b σ` (`twistedConjClass_eq_mk_iff`). -/
noncomputable def twistedConjClass (P : FrobeniusTorsor H σ) (hP : Nonempty (P.carrier →ₐ[L] L)) :
    σ.TwistedConjClasses H :=
  .mk _ (exists_nonempty_iso_ofPoint_iff.2 hP).choose

/-- The class of a torsor is the class of `b` if and only if the torsor is isomorphic to that of
`b`. -/
theorem twistedConjClass_eq_mk_iff {P : FrobeniusTorsor H σ} (hP : Nonempty (P.carrier →ₐ[L] L))
    {b : WithConv (H →ₐ[k] L)} :
    P.twistedConjClass hP = .mk _ b ↔ Nonempty (P ≅ ofPoint σ b) := by
  obtain ⟨e⟩ := (exists_nonempty_iso_ofPoint_iff.2 hP).choose_spec
  rw [twistedConjClass, ← nonempty_iso_ofPoint_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨e ≪≫ f⟩, fun ⟨f⟩ ↦ ⟨e.symm ≪≫ f⟩⟩

/-- The class of the torsor of `b` is the class of `b`. -/
@[simp]
theorem twistedConjClass_ofPoint (b : WithConv (H →ₐ[k] L)) :
    (ofPoint σ b).twistedConjClass (exists_nonempty_iso_ofPoint_iff.1 ⟨b, ⟨Iso.refl _⟩⟩) =
      .mk _ b :=
  (twistedConjClass_eq_mk_iff _).2 ⟨Iso.refl _⟩

/-- **Two torsors that have sections are isomorphic if and only if they have the same class.** -/
theorem twistedConjClass_eq_iff_nonempty_iso {P Q : FrobeniusTorsor H σ}
    (hP : Nonempty (P.carrier →ₐ[L] L)) (hQ : Nonempty (Q.carrier →ₐ[L] L)) :
    P.twistedConjClass hP = Q.twistedConjClass hQ ↔ Nonempty (P ≅ Q) := by
  obtain ⟨b, ⟨e⟩⟩ := exists_nonempty_iso_ofPoint_iff.2 hQ
  rw [(twistedConjClass_eq_mk_iff hQ).2 ⟨e⟩, twistedConjClass_eq_mk_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨f ≪≫ e.symm⟩, fun ⟨f⟩ ↦ ⟨f ≪≫ e⟩⟩

/-- The class of the pullback along `θ` is the image of the class under `θ`. -/
theorem twistedConjClass_pullback {P : FrobeniusTorsor H σ} (hP : Nonempty (P.carrier →ₐ[L] L))
    (θ : L →ₐ[k] L') (hθ : σ'.comp θ = θ.comp σ) :
    (P.pullback θ hθ).twistedConjClass (nonempty_algHom_pullback hP θ hθ) =
      MonoidHom.TwistedConjClasses.map (AlgHom.mapValue θ)
        (AlgHom.mapValue_comp_mapValue_eq hθ.symm) (P.twistedConjClass hP) := by
  obtain ⟨b, ⟨e⟩⟩ := exists_nonempty_iso_ofPoint_iff.2 hP
  rw [(twistedConjClass_eq_mk_iff hP).2 ⟨e⟩, MonoidHom.TwistedConjClasses.map_mk,
    twistedConjClass_eq_mk_iff]
  exact ⟨(pullbackFunctor θ hθ).mapIso e ≪≫ (pullbackOfPoint θ hθ rfl).symm⟩

end OfPoint

/-! ### The trivial group -/

/-- **For the trivial group the groupoid of torsors with a Frobenius is terminal**: there is exactly
one morphism between any two torsors under `Spec k` with a Frobenius. -/
theorem nonempty_equivalence_punit (σ : L →ₐ[k] L) :
    Nonempty (FrobeniusTorsor k σ ≌ Discrete PUnit.{u + 1}) := by
  have h (P : FrobeniusTorsor k σ) : Nonempty (P ≅ ofPoint σ 1) := by
    let e := AlgEquiv.ofBijective (Algebra.ofId L P.carrier)
      P.isTorsor.bijective_algebraMap_of_trivial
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
