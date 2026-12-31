/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.Isogeny
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Monoid
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Mumford classes under isogeny pullback

For an isogeny between proper geometrically integral group schemes, a class on a field
fibre with trivial isogeny pullback has trivial Mumford class. This gives the fibrewise
criterion used to prove that the bundles descended from kernel characters are in `Pic⁰`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite

universe u

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

attribute [local instance] baseChangeMonObj

private theorem mumfordClass_eq_one_over_field {k : Type u} [Field k]
    {X Y : Over (Spec (.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [GeometricallyIntegral X.hom] [IsProper Y.hom] [GeometricallyIntegral Y.hom]
    {g : X ⟶ Y} [IsMonHom g] (hfin : IsFinite g.left) (hsurj : Surjective g.left)
    {c : LineBundleClass Y.left} (hc : LineBundleClass.pullback g.left c = 1) :
    mumfordClass Y c = 1 := by
  let A : AbelianVariety k := ⟨X, inferInstance, inferInstance, inferInstance⟩
  let B : AbelianVariety k := ⟨Y, inferInstance, inferInstance, inferInstance⟩
  let i : A ⟶ B := AbelianVariety.Hom.mk' g (IsMonHom.one_hom g) (IsMonHom.mul_hom g)
  have hi : AbelianVariety.Hom.toSchemeHom i = g.left :=
    AbelianVariety.Hom.toSchemeHom_mk' (A := A) (B := B) g
      (IsMonHom.one_hom g) (IsMonHom.mul_hom g)
  have h : AbelianVariety.IsIsogeny i := (AbelianVariety.isIsogeny_iff i).2
    ⟨hi.symm ▸ hfin, hi.symm ▸ hsurj⟩
  have hc' : LineBundleClass.pullback (AbelianVariety.Hom.toSchemeHom i) c = 1 := by rwa [hi]
  exact AbelianVariety.mem_picZero_of_isIsogeny_of_pullback_eq_one (f := i) (c := c) h hc'

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]
  [IsProper G.hom] [GeometricallyIntegral G.hom] [IsProper H.hom] [GeometricallyIntegral H.hom]
  {f : G ⟶ H} [IsMonHom f]

private theorem mumfordClass_right_eq_one_of_isIsogeny_of_pullback_eq_one
    (hf : IsIsogeny (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f))
    {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    {c : LineBundleClass ((Over.pullback s).obj H).left}
    (hc : LineBundleClass.pullback ((Over.pullback s).map f).left c = 1) :
    let : GrpObj ((Over.pullback s).obj H) := Functor.grpObjObj
    mumfordClass ((Over.pullback s).obj H) c = 1 := by
  let F := Over.pullback s
  have : IsProper (F.obj G).hom := inferInstanceAs (IsProper ((Over.pullback s).obj G).hom)
  have : IsProper (F.obj H).hom := inferInstanceAs (IsProper ((Over.pullback s).obj H).hom)
  have : GeometricallyIntegral (F.obj G).hom :=
    inferInstanceAs (GeometricallyIntegral ((Over.pullback s).obj G).hom)
  have : GeometricallyIntegral (F.obj H).hom :=
    inferInstanceAs (GeometricallyIntegral ((Over.pullback s).obj H).hom)
  let : GrpObj (F.obj G) := Functor.grpObjObj
  let : GrpObj (F.obj H) := Functor.grpObjObj
  let fg := F.mapGrp.map (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f)
  have : IsMonHom (F.map f) := fg.hom.isMonHom_hom
  have hi : IsIsogeny fg := hf.baseChange s
  exact mumfordClass_eq_one_over_field (g := F.map f) hi.isFinite hi.surjective hc

/-- A class on a field fibre killed by the base-changed isogeny has trivial Mumford class.
The pullback functor puts the group factor first, while the Picard functor puts the base first. -/
theorem mumfordClass_eq_one_of_isIsogeny_of_pullback_eq_one
    (hf : IsIsogeny (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f))
    {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    {c : LineBundleClass (pullback s H.hom)}
    (hc : LineBundleClass.pullback (Over.pullbackLeftMap s f) c = 1) :
    mumfordClass (Over.mk (pullback.fst s H.hom)) c = 1 := by
  let F := Over.pullback s
  let : GrpObj (F.obj H) := Functor.grpObjObj
  let e : F.obj H ≅ Over.mk (pullback.fst s H.hom) :=
    Over.isoMk (pullbackSymmetry _ _) (pullbackSymmetry_hom_comp_fst _ _)
  have : IsMonHom e.hom := isMonHom_pullbackSymmetryOver (H := H) s
  have he : (F.map f).left ≫ e.hom.left =
      (pullbackSymmetry G.hom s).hom ≫ Over.pullbackLeftMap s f := by
    exact baseChangeMap_comp_pullbackSymmetry_hom (Over.mk s) f
  have hp : LineBundleClass.pullback (F.map f).left
      (LineBundleClass.pullback e.hom.left c) = 1 := by
    rw [LineBundleClass.pullback_comp, he,
      ← LineBundleClass.pullback_comp, hc, LineBundleClass.pullback_one]
  have hm : LineBundleClass.pullback e.hom.left c ∈ (mumfordClass (F.obj H)).ker :=
    mumfordClass_right_eq_one_of_isIsogeny_of_pullback_eq_one hf s hp
  have h := pullback_mem_ker_mumfordClass e.inv hm
  rw [LineBundleClass.pullback_comp, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
    LineBundleClass.pullback_id] at h
  exact h

end TauCeti.GroupScheme
