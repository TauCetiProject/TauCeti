/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import TauCeti.Algebra.Category.Ring.WittVector

/-!
# The sheaves `WO_X` and `WₙO_X` of Witt vectors on a scheme

For a scheme `X` and a prime `p`, the presheaves `U ↦ W(Γ(X, U))` of `p`-typical Witt vectors and
`U ↦ Wₙ(Γ(X, U))` of Witt vectors of length `n` are sheaves of commutative rings on the
underlying space of `X`, since the Witt vector functors preserve limits
(`CommRingCat.wittVector`, `CommRingCat.truncatedWittVector`). These are the sheaves `WO_X` and
`WₙO_X`, whose cohomology, as sheaves of abelian groups, is the Witt vector cohomology of `X`; when
`p` vanishes on `X`, `WₙO_X` is the structure sheaf of the Witt scheme `WₙX`. No hypothesis on `X`
is needed to define them. Serre introduced the sheaves `WₙO_X` on algebraic varieties, and defined
his infinite cohomology groups as the limits of the cohomology groups of the `WₙO_X`, not as the
cohomology of the sheaf `WO_X`.

This file defines both sheaves, also as sheaves of abelian groups, and computes their sections. It
provides the Witt vector Frobenius
`F : WO_X → WO_X` and the truncations `WO_X → WₙO_X` and `WₘO_X → WₙO_X` (also as maps of sheaves of
abelian groups), the identification of the
tower and cone of `CategoryTheory.Sheaf.isLimitWittVectorCone p X.sheaf` with these sheaves and
truncations (so that this limit statement, which is not restated here, exhibits `WO_X` as the limit
of the `WₙO_X`), the identification of `W₁O_X` with `O_X`, and the comorphism `WO_Y → f_* WO_X`
induced by a morphism of schemes `f : X ⟶ Y`.

## Main definitions

* `AlgebraicGeometry.Scheme.wittVectorSheaf`: the sheaf `WO_X : U ↦ W(Γ(X, U))`.
* `AlgebraicGeometry.Scheme.truncatedWittVectorSheaf`: the sheaf `WₙO_X : U ↦ Wₙ(Γ(X, U))`.
* `AlgebraicGeometry.Scheme.wittVectorAddCommGrpSheaf`,
  `AlgebraicGeometry.Scheme.truncatedWittVectorAddCommGrpSheaf`: `WO_X` and `WₙO_X` as sheaves of
  abelian groups, whose cohomology is Witt vector cohomology.
* `AlgebraicGeometry.Scheme.wittVectorSheafFrobenius`,
  `AlgebraicGeometry.Scheme.wittVectorSheafTruncate`,
  `AlgebraicGeometry.Scheme.truncatedWittVectorSheafTruncate`: Frobenius and the truncations.
* `AlgebraicGeometry.Scheme.wittVectorAddCommGrpSheafFrobenius`,
  `AlgebraicGeometry.Scheme.wittVectorAddCommGrpSheafTruncate`,
  `AlgebraicGeometry.Scheme.truncatedWittVectorAddCommGrpSheafTruncate`: Frobenius and the
  truncations as maps of sheaves of abelian groups.
* `AlgebraicGeometry.Scheme.wittVectorCone_sheaf_pt`,
  `AlgebraicGeometry.Scheme.wittVectorCone_sheaf_π_app`,
  `AlgebraicGeometry.Scheme.truncatedWittVectorTower_sheaf_obj`,
  `AlgebraicGeometry.Scheme.truncatedWittVectorTower_sheaf_map`: the cone
  `CategoryTheory.Sheaf.wittVectorCone p X.sheaf`, a limit cone by
  `CategoryTheory.Sheaf.isLimitWittVectorCone`, is `WO_X` with its truncations to the `WₙO_X`.
* `AlgebraicGeometry.Scheme.truncatedWittVectorSheafOneIso`: `W₁O_X ≅ O_X`.
* `AlgebraicGeometry.Scheme.wittVectorSheafΓSpecIso`,
  `AlgebraicGeometry.Scheme.truncatedWittVectorSheafΓSpecIso`: the global sections of `WO` and
  `WₙO` on `Spec A` are `W(A)` and `Wₙ(A)`.
* `AlgebraicGeometry.Scheme.Hom.wittVectorSheafMap`,
  `AlgebraicGeometry.Scheme.Hom.truncatedWittVectorSheafMap`: the maps `WO_Y → f_* WO_X` and
  `WₙO_Y → f_* WₙO_X` induced by `f : X ⟶ Y`.

## References

* J.-P. Serre, *Sur la topologie des variétés algébriques en caractéristique p*, Symposium
  internacional de topología algebraica (1958), 24–53, §1, nos. 2 and 5.
* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), §2.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

namespace Scheme

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u})

-- The body is exposed so that the sections of `X.wittVectorSheaf p` are seen to be Witt vectors.
/-- The sheaf `WO_X : U ↦ W(Γ(X, U))` of `p`-typical Witt vectors of regular functions on a
scheme `X`. -/
@[expose]
noncomputable def wittVectorSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  (sheafCompose _ (CommRingCat.wittVector.{u} p)).obj X.sheaf

-- The body is exposed so that the sections of `X.truncatedWittVectorSheaf p n` are seen to be
-- Witt vectors of length `n`.
/-- The sheaf `WₙO_X : U ↦ Wₙ(Γ(X, U))` of `p`-typical Witt vectors of length `n` of regular
functions on a scheme `X`. -/
@[expose]
noncomputable def truncatedWittVectorSheaf (n : ℕ) : TopCat.Sheaf CommRingCat.{u} X :=
  (sheafCompose _ (CommRingCat.truncatedWittVector.{u} p n)).obj X.sheaf

/-- The sections of `WO_X` over `U` are the Witt vectors `W(Γ(X, U))`. -/
@[simp]
theorem wittVectorSheaf_obj_obj (U : X.Opens) :
    (X.wittVectorSheaf p).obj.obj (op U) = (CommRingCat.wittVector p).obj Γ(X, U) :=
  (rfl)

/-- The restriction maps of `WO_X` are the Witt vectors of the restriction maps of `O_X`. -/
@[simp]
theorem wittVectorSheaf_obj_map {U V : X.Opens} (i : U ⟶ V) :
    (X.wittVectorSheaf p).obj.map i.op = (CommRingCat.wittVector p).map (X.presheaf.map i.op) :=
  (rfl)

/-- The sections of `WₙO_X` over `U` are the Witt vectors `Wₙ(Γ(X, U))` of length `n`. -/
@[simp]
theorem truncatedWittVectorSheaf_obj_obj (n : ℕ) (U : X.Opens) :
    (X.truncatedWittVectorSheaf p n).obj.obj (op U) =
      (CommRingCat.truncatedWittVector p n).obj Γ(X, U) :=
  (rfl)

/-- The restriction maps of `WₙO_X` are the Witt vectors of length `n` of the restriction maps of
`O_X`. -/
@[simp]
theorem truncatedWittVectorSheaf_obj_map (n : ℕ) {U V : X.Opens} (i : U ⟶ V) :
    (X.truncatedWittVectorSheaf p n).obj.map i.op =
      (CommRingCat.truncatedWittVector p n).map (X.presheaf.map i.op) :=
  (rfl)

-- The body is exposed so that the sections of `X.wittVectorAddCommGrpSheaf p` are seen to be Witt
-- vectors.
/-- The sheaf `WO_X` as a sheaf of abelian groups, forgetting multiplication. Witt vector
cohomology is the sheaf cohomology of this sheaf. -/
@[expose]
noncomputable def wittVectorAddCommGrpSheaf : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).obj
    (X.wittVectorSheaf p)

/-- The sections of `WO_X`, as a sheaf of abelian groups, over `U` are the Witt vectors
`W(Γ(X, U))`. -/
@[simp]
theorem wittVectorAddCommGrpSheaf_obj_obj (U : X.Opens) :
    (X.wittVectorAddCommGrpSheaf p).obj.obj (op U) = AddCommGrpCat.of (WittVector p Γ(X, U)) :=
  (rfl)

/-- The restriction maps of `WO_X`, as a sheaf of abelian groups, are the Witt vectors of the
restriction maps of `O_X`, as additive maps. -/
@[simp]
theorem wittVectorAddCommGrpSheaf_obj_map {U V : X.Opens} (i : U ⟶ V) :
    (X.wittVectorAddCommGrpSheaf p).obj.map i.op =
      AddCommGrpCat.ofHom (WittVector.map (X.presheaf.map i.op).hom).toAddMonoidHom :=
  (rfl)

-- The body is exposed so that the sections of `X.truncatedWittVectorAddCommGrpSheaf p n` are seen
-- to be Witt vectors of length `n`.
/-- The sheaf `WₙO_X` as a sheaf of abelian groups, forgetting multiplication. -/
@[expose]
noncomputable def truncatedWittVectorAddCommGrpSheaf (n : ℕ) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).obj
    (X.truncatedWittVectorSheaf p n)

/-- The sections of `WₙO_X`, as a sheaf of abelian groups, over `U` are the Witt vectors
`Wₙ(Γ(X, U))` of length `n`. -/
@[simp]
theorem truncatedWittVectorAddCommGrpSheaf_obj_obj (n : ℕ) (U : X.Opens) :
    (X.truncatedWittVectorAddCommGrpSheaf p n).obj.obj (op U) =
      AddCommGrpCat.of (TruncatedWittVector p n Γ(X, U)) :=
  (rfl)

/-- The restriction maps of `WₙO_X`, as a sheaf of abelian groups, are the Witt vectors of length
`n` of the restriction maps of `O_X`, as additive maps. -/
@[simp]
theorem truncatedWittVectorAddCommGrpSheaf_obj_map (n : ℕ) {U V : X.Opens} (i : U ⟶ V) :
    (X.truncatedWittVectorAddCommGrpSheaf p n).obj.map i.op =
      AddCommGrpCat.ofHom (TruncatedWittVector.map n (X.presheaf.map i.op).hom).toAddMonoidHom :=
  (rfl)

/-- The Witt vector Frobenius `F : WO_X → WO_X`, an endomorphism of sheaves of rings. -/
noncomputable def wittVectorSheafFrobenius : X.wittVectorSheaf p ⟶ X.wittVectorSheaf p :=
  (sheafCompose_map _ (CommRingCat.wittVectorFrobenius.{u} p)).app X.sheaf

@[simp]
theorem wittVectorSheafFrobenius_hom_app (U : X.Opens) :
    (X.wittVectorSheafFrobenius p).hom.app (op U) =
      (CommRingCat.wittVectorFrobenius p).app Γ(X, U) :=
  (rfl)

/-- The truncation `WO_X → WₙO_X`, a map of sheaves of rings. -/
noncomputable def wittVectorSheafTruncate (n : ℕ) :
    X.wittVectorSheaf p ⟶ X.truncatedWittVectorSheaf p n :=
  (sheafCompose_map _ (CommRingCat.wittVectorTruncate.{u} p n)).app X.sheaf

@[simp]
theorem wittVectorSheafTruncate_hom_app (n : ℕ) (U : X.Opens) :
    (X.wittVectorSheafTruncate p n).hom.app (op U) =
      (CommRingCat.wittVectorTruncate p n).app Γ(X, U) :=
  (rfl)

/-- The restriction `WₘO_X → WₙO_X` for `n ≤ m`, a map of sheaves of rings. -/
noncomputable def truncatedWittVectorSheafTruncate {m n : ℕ} (h : n ≤ m) :
    X.truncatedWittVectorSheaf p m ⟶ X.truncatedWittVectorSheaf p n :=
  (sheafCompose_map _ (CommRingCat.truncatedWittVectorTruncate.{u} p h)).app X.sheaf

@[simp]
theorem truncatedWittVectorSheafTruncate_hom_app {m n : ℕ} (h : n ≤ m) (U : X.Opens) :
    (X.truncatedWittVectorSheafTruncate p h).hom.app (op U) =
      (CommRingCat.truncatedWittVectorTruncate p h).app Γ(X, U) :=
  (rfl)

/-- The truncation `WₘO_X → WₙO_X` for `n ≤ m`, as a map of sheaves of abelian groups. -/
noncomputable def truncatedWittVectorAddCommGrpSheafTruncate {m n : ℕ} (h : n ≤ m) :
    X.truncatedWittVectorAddCommGrpSheaf p m ⟶ X.truncatedWittVectorAddCommGrpSheaf p n :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).map
    (X.truncatedWittVectorSheafTruncate p h)

/-- On sections over `U`, the truncation `WₘO_X → WₙO_X` is the truncation of `Wₘ(Γ(X, U))`. -/
@[simp]
theorem truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply {m n : ℕ} (h : n ≤ m)
    (U : X.Opens) (x : TruncatedWittVector p m Γ(X, U)) :
    (X.truncatedWittVectorAddCommGrpSheafTruncate p h).hom.app (op U) x =
      TruncatedWittVector.truncate h x :=
  (rfl)

/-- The truncation `WO_X → WₙO_X`, as a map of sheaves of abelian groups. -/
noncomputable def wittVectorAddCommGrpSheafTruncate (n : ℕ) :
    X.wittVectorAddCommGrpSheaf p ⟶ X.truncatedWittVectorAddCommGrpSheaf p n :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).map
    (X.wittVectorSheafTruncate p n)

/-- On sections over `U`, the truncation `WO_X → WₙO_X` is the truncation of `W(Γ(X, U))`. -/
@[simp]
theorem wittVectorAddCommGrpSheafTruncate_hom_app_apply (n : ℕ) (U : X.Opens)
    (x : WittVector p Γ(X, U)) :
    (X.wittVectorAddCommGrpSheafTruncate p n).hom.app (op U) x = WittVector.truncate n x :=
  (rfl)

/-- The Witt vector Frobenius `F : WO_X → WO_X`, as an endomorphism of sheaves of abelian groups.
It induces the Frobenius on Witt vector cohomology. -/
noncomputable def wittVectorAddCommGrpSheafFrobenius :
    X.wittVectorAddCommGrpSheaf p ⟶ X.wittVectorAddCommGrpSheaf p :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).map
    (X.wittVectorSheafFrobenius p)

/-- The Frobenius of `WO_X` as a sheaf of abelian groups is the Frobenius of `WO_X` as a sheaf of
rings, forgetting multiplication. -/
theorem wittVectorAddCommGrpSheafFrobenius_eq :
    X.wittVectorAddCommGrpSheafFrobenius p =
      (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)).map
        (X.wittVectorSheafFrobenius p) :=
  (rfl)

/-- On sections over `U`, the Frobenius of `WO_X` is the Witt vector Frobenius of `W(Γ(X, U))`. -/
@[simp]
theorem wittVectorAddCommGrpSheafFrobenius_hom_app_apply (U : X.Opens)
    (x : WittVector p Γ(X, U)) :
    (X.wittVectorAddCommGrpSheafFrobenius p).hom.app (op U) x = WittVector.frobenius x :=
  (rfl)

/-! ### `WO_X` as the limit of the `WₙO_X`

For `𝒪 = O_X`, the tower `CategoryTheory.Sheaf.truncatedWittVectorTower p X.sheaf` and the cone
`CategoryTheory.Sheaf.wittVectorCone p X.sheaf` consist of the sheaves `WₙO_X` and `WO_X` and their
truncations, so `CategoryTheory.Sheaf.isLimitWittVectorCone p X.sheaf` exhibits `WO_X` as the limit
of the `WₙO_X`. The lemmas below record these identifications. They are not `@[simp]`, since the
`@[simps]` lemmas of the tower and the cone unfold the same terms to `sheafCompose`. -/

/-- The objects of the tower of sheaves of truncated Witt vectors of `O_X` are the `WₙO_X`. -/
theorem truncatedWittVectorTower_sheaf_obj (n : ℕᵒᵖ) :
    (CategoryTheory.Sheaf.truncatedWittVectorTower p X.sheaf).obj n =
      X.truncatedWittVectorSheaf p n.unop :=
  (rfl)

/-- The maps of the tower of sheaves of truncated Witt vectors of `O_X` are the truncations
`WₘO_X → WₙO_X`. -/
theorem truncatedWittVectorTower_sheaf_map {m n : ℕᵒᵖ} (f : m ⟶ n) :
    (CategoryTheory.Sheaf.truncatedWittVectorTower p X.sheaf).map f =
      X.truncatedWittVectorSheafTruncate p (leOfHom f.unop) :=
  (rfl)

/-- The point of the cone exhibiting `WO_X` as the limit of the `WₙO_X` is `WO_X`. -/
theorem wittVectorCone_sheaf_pt :
    (CategoryTheory.Sheaf.wittVectorCone p X.sheaf).pt = X.wittVectorSheaf p :=
  (rfl)

/-- The legs of the cone exhibiting `WO_X` as the limit of the `WₙO_X` are the truncations
`WO_X → WₙO_X`. -/
theorem wittVectorCone_sheaf_π_app (n : ℕᵒᵖ) :
    (CategoryTheory.Sheaf.wittVectorCone p X.sheaf).π.app n = X.wittVectorSheafTruncate p n.unop :=
  (rfl)

/-- The truncation `WₙO_X → WₙO_X` of sheaves of abelian groups is the identity: the image of the
identity map of the tower `(WₙO_X)ₙ`. -/
@[simp]
theorem truncatedWittVectorAddCommGrpSheafTruncate_refl (n : ℕ) :
    X.truncatedWittVectorAddCommGrpSheafTruncate p (le_refl n) = 𝟙 _ :=
  -- the maps of the tower are the truncations (`truncatedWittVectorTower_sheaf_map`, by `rfl`)
  (congrArg (sheafCompose _ _).map
    ((CategoryTheory.Sheaf.truncatedWittVectorTower p X.sheaf).map_id (op n))).trans
    ((sheafCompose _ _).map_id _)

/-- The truncations `WₗO_X → WₘO_X → WₙO_X` of sheaves of abelian groups compose to the
truncation `WₗO_X → WₙO_X`: the image of the composition law of the tower `(WₙO_X)ₙ`. -/
@[reassoc (attr := simp)]
theorem truncatedWittVectorAddCommGrpSheafTruncate_comp {l m n : ℕ} (h₁ : m ≤ l) (h₂ : n ≤ m) :
    X.truncatedWittVectorAddCommGrpSheafTruncate p h₁ ≫
        X.truncatedWittVectorAddCommGrpSheafTruncate p h₂ =
      X.truncatedWittVectorAddCommGrpSheafTruncate p (h₂.trans h₁) :=
  -- the maps of the tower are the truncations (`truncatedWittVectorTower_sheaf_map`, by `rfl`)
  ((sheafCompose _ _).map_comp _ _).symm.trans (congrArg (sheafCompose _ _).map
    ((CategoryTheory.Sheaf.truncatedWittVectorTower p X.sheaf).map_comp (homOfLE h₁).op
      (homOfLE h₂).op).symm)

/-- The truncations `WO_X → WₘO_X → WₙO_X` of sheaves of abelian groups compose to the truncation
`WO_X → WₙO_X`: the image of the compatibility of the cone `WO_X` over the tower `(WₙO_X)ₙ`. -/
@[reassoc (attr := simp)]
theorem wittVectorAddCommGrpSheafTruncate_truncatedWittVectorAddCommGrpSheafTruncate {m n : ℕ}
    (h : n ≤ m) :
    X.wittVectorAddCommGrpSheafTruncate p m ≫ X.truncatedWittVectorAddCommGrpSheafTruncate p h =
      X.wittVectorAddCommGrpSheafTruncate p n :=
  -- the legs of the cone and the maps of the tower are the truncations
  -- (`wittVectorCone_sheaf_π_app`, `truncatedWittVectorTower_sheaf_map`, by `rfl`)
  ((sheafCompose _ _).map_comp _ _).symm.trans (congrArg (sheafCompose _ _).map
    ((CategoryTheory.Sheaf.wittVectorCone p X.sheaf).w (homOfLE h).op))

/-- Witt vectors of length one recover the structure sheaf: `W₁O_X ≅ O_X` by the zeroth Witt
coordinate. -/
noncomputable def truncatedWittVectorSheafOneIso : X.truncatedWittVectorSheaf p 1 ≅ X.sheaf :=
  ObjectProperty.isoMk _
    (Functor.isoWhiskerLeft X.presheaf (CommRingCat.truncatedWittVectorOneIso p) ≪≫
      X.presheaf.rightUnitor)

-- The component of the right unitor is an identity, which is absorbed by definition.
/-- On sections over `U`, the isomorphism `W₁O_X ≅ O_X` is `W₁(Γ(X, U)) ≅ Γ(X, U)`. -/
theorem truncatedWittVectorSheafOneIso_hom_hom_app (U : X.Opens) :
    (X.truncatedWittVectorSheafOneIso p).hom.hom.app (op U) =
      (CommRingCat.truncatedWittVectorOneIso p).hom.app Γ(X, U) :=
  (rfl)

-- The component of the right unitor is an identity, which is absorbed by definition.
/-- On sections over `U`, the inverse of `W₁O_X ≅ O_X` is the inverse of
`W₁(Γ(X, U)) ≅ Γ(X, U)`. -/
theorem truncatedWittVectorSheafOneIso_inv_hom_app (U : X.Opens) :
    (X.truncatedWittVectorSheafOneIso p).inv.hom.app (op U) =
      (CommRingCat.truncatedWittVectorOneIso p).inv.app Γ(X, U) :=
  (rfl)

@[simp]
theorem truncatedWittVectorSheafOneIso_hom_hom_app_apply (U : X.Opens)
    (x : TruncatedWittVector p 1 Γ(X, U)) :
    (X.truncatedWittVectorSheafOneIso p).hom.hom.app (op U) x = x.coeff 0 := by
  rw [truncatedWittVectorSheafOneIso_hom_hom_app]
  exact CommRingCat.truncatedWittVectorOneIso_hom_app_apply p _ x

@[simp]
theorem truncatedWittVectorSheafOneIso_inv_hom_app_apply_coeff (U : X.Opens) (a : Γ(X, U)) :
    TruncatedWittVector.coeff (p := p) 0
      ((X.truncatedWittVectorSheafOneIso p).inv.hom.app (op U) a) = a := by
  rw [truncatedWittVectorSheafOneIso_inv_hom_app]
  exact CommRingCat.truncatedWittVectorOneIso_inv_app_apply_coeff p _ a

/-- The global sections of `WO` on `Spec A` are the Witt vectors `W(A)`. -/
noncomputable def wittVectorSheafΓSpecIso (A : CommRingCat.{u}) :
    ((Spec A).wittVectorSheaf p).obj.obj (op ⊤) ≅ (CommRingCat.wittVector p).obj A :=
  (CommRingCat.wittVector p).mapIso (ΓSpecIso A)

/-- The isomorphism `Γ(Spec A, WO) ≅ W(A)` is `W` applied to `Γ(Spec A, O) ≅ A`. -/
@[simp]
theorem wittVectorSheafΓSpecIso_hom (A : CommRingCat.{u}) :
    (wittVectorSheafΓSpecIso p A).hom = (CommRingCat.wittVector p).map (ΓSpecIso A).hom :=
  (rfl)

/-- The global sections of `WₙO` on `Spec A` are the Witt vectors `Wₙ(A)` of length `n`. -/
noncomputable def truncatedWittVectorSheafΓSpecIso (n : ℕ) (A : CommRingCat.{u}) :
    ((Spec A).truncatedWittVectorSheaf p n).obj.obj (op ⊤) ≅
      (CommRingCat.truncatedWittVector p n).obj A :=
  (CommRingCat.truncatedWittVector p n).mapIso (ΓSpecIso A)

/-- The isomorphism `Γ(Spec A, WₙO) ≅ Wₙ(A)` is `Wₙ` applied to `Γ(Spec A, O) ≅ A`. -/
@[simp]
theorem truncatedWittVectorSheafΓSpecIso_hom (n : ℕ) (A : CommRingCat.{u}) :
    (truncatedWittVectorSheafΓSpecIso p n A).hom =
      (CommRingCat.truncatedWittVector p n).map (ΓSpecIso A).hom :=
  (rfl)

variable {X} {Y : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` induces the map of sheaves of rings `WO_Y → f_* WO_X`,
which is `W(f^♯) : W(Γ(Y, U)) → W(Γ(X, f⁻¹ U))` on sections over `U`. -/
noncomputable def Hom.wittVectorSheafMap (f : X ⟶ Y) :
    Y.wittVectorSheaf p ⟶ (TopCat.Sheaf.pushforward _ f.base).obj (X.wittVectorSheaf p) :=
  ObjectProperty.homMk (Functor.whiskerRight f.c (CommRingCat.wittVector p))

@[simp]
theorem Hom.wittVectorSheafMap_hom_app (f : X ⟶ Y) (U : Y.Opens) :
    (f.wittVectorSheafMap p).hom.app (op U) = (CommRingCat.wittVector p).map (f.app U) :=
  (rfl)

/-- The identity of `X` induces the identity of `WO_X`. -/
@[simp]
theorem Hom.wittVectorSheafMap_id : Hom.wittVectorSheafMap p (𝟙 X) = 𝟙 (X.wittVectorSheaf p) := by
  ext ⟨U⟩ : 3
  -- Over `U`, this is `W(𝟙) = 𝟙`, since `(𝟙 X).app U = 𝟙` by definition (`Scheme.Hom.id_app`).
  exact (CommRingCat.wittVector p).map_id _

/-- The map `WO_Z → (f ≫ g)_* WO_X` induced by a composite `f ≫ g` is the map induced by `g`
followed by the pushforward along `g` of the map induced by `f`, as for `Scheme.Hom.app`. -/
theorem Hom.wittVectorSheafMap_comp {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).wittVectorSheafMap p =
      g.wittVectorSheafMap p ≫
        (TopCat.Sheaf.pushforward _ g.base).map (f.wittVectorSheafMap p) := by
  ext ⟨U⟩ : 3
  -- Over `U`, this is `W` applied to `(f ≫ g).app U = g.app U ≫ f.app (g⁻¹ U)`, which holds by
  -- definition (`Scheme.Hom.comp_app`).
  exact (CommRingCat.wittVector p).map_comp _ _

/-- The map `WO_Y → f_* WO_X` induced by a morphism of schemes `f : X ⟶ Y` commutes with the
Witt vector Frobenius. -/
@[reassoc]
theorem Hom.wittVectorSheafFrobenius_comp_wittVectorSheafMap (f : X ⟶ Y) :
    Y.wittVectorSheafFrobenius p ≫ f.wittVectorSheafMap p =
      f.wittVectorSheafMap p ≫
        (TopCat.Sheaf.pushforward _ f.base).map (X.wittVectorSheafFrobenius p) := by
  ext U : 3
  -- Over `U`, both sides are by definition the two sides of the naturality square of the Witt
  -- vector Frobenius at `f^♯ : Γ(Y, U) → Γ(X, f⁻¹ U)`.
  exact ((CommRingCat.wittVectorFrobenius p).naturality (f.app U.unop)).symm

/-- A morphism of schemes `f : X ⟶ Y` induces the map of sheaves of rings `WₙO_Y → f_* WₙO_X`,
which is `Wₙ(f^♯) : Wₙ(Γ(Y, U)) → Wₙ(Γ(X, f⁻¹ U))` on sections over `U`. -/
noncomputable def Hom.truncatedWittVectorSheafMap (n : ℕ) (f : X ⟶ Y) :
    Y.truncatedWittVectorSheaf p n ⟶
      (TopCat.Sheaf.pushforward _ f.base).obj (X.truncatedWittVectorSheaf p n) :=
  ObjectProperty.homMk (Functor.whiskerRight f.c (CommRingCat.truncatedWittVector p n))

@[simp]
theorem Hom.truncatedWittVectorSheafMap_hom_app (n : ℕ) (f : X ⟶ Y) (U : Y.Opens) :
    (f.truncatedWittVectorSheafMap p n).hom.app (op U) =
      (CommRingCat.truncatedWittVector p n).map (f.app U) :=
  (rfl)

end Scheme

end AlgebraicGeometry
