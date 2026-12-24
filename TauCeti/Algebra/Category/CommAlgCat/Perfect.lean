/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
public import TauCeti.RingTheory.Perfect.Basic
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Perfect algebras and connected colimits

For a prime `p` and a commutative ring `S` in which `p = 0`, `TauCeti.PerfectAlgCat p S` is the
full subcategory of commutative `S`-algebras on which `x ↦ x ^ p` is bijective. Frobenius is a
natural endomorphism of the forgetful functor to rings, and a colimit of a connected diagram of
isomorphisms is an isomorphism, so connected colimits of perfect algebras are perfect. This is
the category on which almost descent is stated: its wide pushouts are the Čech objects of a
map of perfect algebras.

* `TauCeti.PerfectAlgCat.isClosedUnderColimitsOfShape`: perfect algebras are closed under
  connected colimits.
* `TauCeti.PerfectAlgCat.hasColimitsOfShape`: the subcategory has every connected colimit that
  the category of all algebras has.

## Provenance

Adapted from `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape` in
`src/Lib/General/Algebra/PerfectAlgebras.lean` of `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v w

open CategoryTheory Limits ObjectProperty

namespace TauCeti

/-- The full subcategory of commutative algebras on which the `p`-power map is bijective. -/
abbrev PerfectAlgCat (p : ℕ) (S : Type u) [CommRing S] :=
  ObjectProperty.FullSubcategory (fun A : CommAlgCat.{u} S ↦ PerfectRing A p)

/-- The underlying algebra of an object of `PerfectAlgCat p S` is perfect. -/
instance {p : ℕ} {S : Type u} [CommRing S] (A : PerfectAlgCat p S) :
    PerfectRing A.obj p := A.property

/-- A connected colimit of perfect algebras is perfect. -/
theorem PerfectAlgCat.isClosedUnderColimitsOfShape {p : ℕ} [Fact p.Prime] {S : Type u}
    [CommRing S] (hp : (p : S) = 0) (J : Type v) [Category.{w} J] [IsConnected J] :
    IsClosedUnderColimitsOfShape (fun A : CommAlgCat.{u} S ↦ PerfectRing A p) J := by
  refine ⟨fun A ⟨c⟩ ↦ ?_⟩
  have hp_alg (B : CommAlgCat.{u} S) : (p : B) = 0 := by
    rw [← map_natCast (algebraMap S B), hp, map_zero]
  let F := forget₂ (CommAlgCat.{u} S) CommRingCat.{u}
  let τ : F ⟶ F := {
    app B := CommRingCat.ofHom (powRingHom B p (hp_alg B))
    naturality B D f := by
      apply CommRingCat.hom_ext
      ext x
      change powRingHom D p (hp_alg D) (f.hom x) = f.hom (powRingHom B p (hp_alg B) x)
      simp only [powRingHom_apply, map_pow] }
  have hF (B : CommAlgCat.{u} S) : ∀ x : B, τ.app B x = x ^ p :=
    fun x ↦ powRingHom_apply (hp_alg B) x
  let E (j : J) : F.obj (c.diag.obj j) ≅ F.obj (c.diag.obj j) :=
    (RingEquiv.ofBijective (τ.app (c.diag.obj j)).hom (by
      let _ : PerfectRing (c.diag.obj j) p := c.prop_diag_obj j
      change Function.Bijective (fun x : c.diag.obj j ↦ τ.app (c.diag.obj j) x)
      simpa only [hF] using
        (PerfectRing.bijective_frobenius (p := p) (R := c.diag.obj j)))).toCommRingCatIso
  have hE (j : J) : (E j).hom = τ.app (c.diag.obj j) := by
    apply CommRingCat.hom_ext
    ext x
    rfl
  let e : c.diag ⋙ F ≅ c.diag ⋙ F := NatIso.ofComponents E fun {X Y} f ↦ by
    rw [hE, hE]
    exact τ.naturality (c.diag.map f)
  have he : e.hom = c.diag.whiskerLeft τ := NatTrans.ext (funext hE)
  have : IsIso (c.diag.whiskerLeft τ) := he ▸ e.isIso_hom
  have : IsIso (τ.app A) := isIso_app_coconePt_of_preservesColimit _ τ _ c.isColimit
  have hA : Function.Bijective (fun x : A ↦ τ.app A x) :=
    (asIso (τ.app A)).commRingCatIsoToRingEquiv.bijective
  exact ⟨by simpa only [hF] using hA⟩


/-- The full subcategory of perfect algebras has every connected colimit that exists in the
ambient category. -/
theorem PerfectAlgCat.hasColimitsOfShape {p : ℕ} [Fact p.Prime] {S : Type u}
    [CommRing S] (hp : (p : S) = 0) (J : Type v) [Category.{w} J] [IsConnected J]
    [HasColimitsOfShape J (CommAlgCat.{u} S)] : HasColimitsOfShape J (PerfectAlgCat p S) where
  has_colimit F := by
    let P : ObjectProperty (CommAlgCat.{u} S) := fun A ↦ PerfectRing A p
    let G := F ⋙ P.ι
    let := PerfectAlgCat.isClosedUnderColimitsOfShape hp J
    let A : PerfectAlgCat p S := ⟨colimit G, P.prop_colimit G fun j ↦ (F.obj j).property⟩
    let c : Cocone F :=
      { pt := A
        ι :=
          { app j := ⟨colimit.ι G j⟩
            naturality _ _ f := ObjectProperty.hom_ext _ (colimit.w G f) } }
    have hc : IsColimit (P.ι.mapCocone c) := colimit.isColimit G
    exact ⟨⟨c, isColimitOfReflects P.ι hc⟩⟩

end TauCeti
