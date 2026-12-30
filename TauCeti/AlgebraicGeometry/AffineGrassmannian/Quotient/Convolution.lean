/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# The convolution Grassmannian

The twisted product `LG ×^{L⁺G} Gr_G` classifies two successive modifications. We sheafify
the quotient by the balancing relation `(gh, x) ~ (g, hx)` for positive loops `h`.
The first projection and convolution together identify this fpqc sheaf with
`Gr_G × Gr_G`, recording the intermediate and final positions. Given both positions,
one need only lift the first locally to a loop `g` and translate the second by `g⁻¹`.

The construction uses the fibres and local surjectivity of `loopGrassmannianProjection`
and the loop action on the entire sheaf, including sections without a global representative.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  (1.2.12)–(1.2.15).
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.HopfAlgebra

universe u v

noncomputable section

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

private abbrev Pairs (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) :=
  (loopGroup k H).obj A.unop.unop × (loopGrassmannian k H).obj.obj A

private def balanced (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (p q : Pairs k H A) : Prop :=
  ∃ h : (positiveLoopGroup k H).obj A.unop.unop,
    p.1 * (positiveLoopToLoop k H).app A.unop.unop h = q.1 ∧
      (positiveLoopToLoop k H).app A.unop.unop h • q.2 = p.2

private def positions (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (p : Pairs k H A) :
    ((loopGrassmannian k H).obj ⊗ (loopGrassmannian k H).obj).obj A :=
  ((loopGrassmannianProjection k H).app A (ULift.up p.1), p.1 • p.2)

private theorem positions_eq_iff (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (p q : Pairs k H A) :
    positions k H A p = positions k H A q ↔ balanced k H A p q := by
  rw [positions, positions, Prod.mk.injEq, loopGrassmannianProjection_app_eq_iff]
  constructor
  · rintro ⟨⟨h, hh⟩, he⟩
    refine ⟨h, ?_, ?_⟩
    · rw [hh, mul_inv_cancel_left]
    · rw [hh, mul_smul, ← he, inv_smul_smul]
  · rintro ⟨h, hg, hx⟩
    exact ⟨⟨h, by rw [← hg, inv_mul_cancel_left]⟩, by rw [← hg, mul_smul, hx]⟩

private def restrictPair {A B : (CommAlgCat.{u} k)ᵒᵖᵒᵖ} (f : A ⟶ B) (p : Pairs k H A) :
    Pairs k H B :=
  ((loopGroup k H).map f.unop.unop p.1, (loopGrassmannian k H).obj.map f p.2)

private theorem positions_restrictPair {A B : (CommAlgCat.{u} k)ᵒᵖᵒᵖ} (f : A ⟶ B)
    (p : Pairs k H A) :
    positions k H B (restrictPair k H f p) =
      ((loopGrassmannian k H).obj ⊗ (loopGrassmannian k H).obj).map f (positions k H A p) :=
  Prod.ext (loopGrassmannian_map_projection_app k H f p.1).symm
    (loopGrassmannian_map_smul k H f p.1 p.2).symm

private def twistedProduct : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (max (u + 1) v) where
  obj A := Quot (balanced k H A)
  map {A B} f := TypeCat.ofHom <| Quot.map (restrictPair k H f) fun p q hpq ↦ by
    rw [← positions_eq_iff, positions_restrictPair, positions_restrictPair,
      (positions_eq_iff k H A p q).mpr hpq]
  map_id A := by
    ext x
    induction x using Quot.ind with | _ p =>
    apply congrArg (Quot.mk _)
    simp [restrictPair]
  map_comp f g := by
    ext x
    induction x using Quot.ind with | _ p =>
    apply congrArg (Quot.mk _)
    refine Prod.ext (ConcreteCategory.congr_hom
      ((loopGroup k H).map_comp f.unop.unop g.unop.unop) p.1) ?_
    simp [restrictPair]

private def toProduct : twistedProduct k H ⟶
    (loopGrassmannian k H ⊗ loopGrassmannian k H).obj where
  app A := TypeCat.ofHom <| Quot.lift (positions k H A) fun p q ↦
    (positions_eq_iff k H A p q).mpr
  naturality A B f := by
    ext x
    induction x using Quot.ind with | _ p =>
    exact positions_restrictPair k H f p

private theorem toProduct_injective (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) :
    Function.Injective ((toProduct k H).app A) := by
  intro x y
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  exact fun h ↦ Quot.sound ((positions_eq_iff k H A p q).mp h)

private theorem toProduct_locallySurjective :
    Presheaf.IsLocallySurjective (CommAlgCat.fpqcTopology k) (toProduct k H) := by
  constructor
  rintro A ⟨x, y⟩
  refine (CommAlgCat.fpqcTopology k).superset_covering ?_
    (Presheaf.imageSieve_mem _ (loopGrassmannianProjection k H) x)
  rintro B f ⟨⟨g₀⟩, hg⟩
  let g : (loopGroup k H).obj (op B).unop.unop := g₀
  let z : (loopGrassmannian k H).obj.obj (op B) := (loopGrassmannian k H).obj.map f.op y
  let := instMulActionLoopGrassmannian k H (op B)
  exact ⟨Quot.mk (balanced k H (op B)) (g, g⁻¹ • z), Prod.ext hg (smul_inv_smul g z)⟩

/-- The two-factor convolution Grassmannian, the fpqc sheafification of the balanced
quotient of `LG × Gr_G` by positive loops. -/
def convolutionGrassmannian : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v)) :=
  (presheafToSheaf _ _).obj (twistedProduct k H)

/-- The class of a loop and a relative position in the twisted product. -/
def convolutionGrassmannianMk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannian k H).obj.obj A :=
  (toSheafify (CommAlgCat.fpqcTopology k) (twistedProduct k H)).app A
    (Quot.mk (balanced k H A) (g, x))

/-- The intermediate and final positions identify the twisted product with the ordinary
product of two loop Grassmannians as fpqc sheaves. -/
def convolutionGrassmannianIso :
    convolutionGrassmannian k H ≅ loopGrassmannian k H ⊗ loopGrassmannian k H := by
  let J := CommAlgCat.fpqcTopology k
  let F := loopGrassmannian k H ⊗ loopGrassmannian k H
  have : J.WEqualsLocallyBijective (Type (max (u + 1) v)) :=
    CommAlgCat.wEqualsLocallyBijective_fpqcTopology.{u, v} k
  have := Presheaf.isLocallyInjective_of_injective J (toProduct k H) (toProduct_injective k H)
  have := toProduct_locallySurjective k H
  have := isIso_homMk_sheafifyLift J (F := F) (toProduct k H)
  exact @asIso _ _ _ _ _ this

/-- On a representative `(g,x)`, the two positions are the class of `g` and `g • x`. -/
@[simp]
theorem convolutionGrassmannianIso_hom_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    dsimp% (convolutionGrassmannianIso k H).hom.hom.app A (convolutionGrassmannianMk k H A g x) =
      ((loopGrassmannianProjection k H).app A (ULift.up g), g • x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_sheafifyLift (CommAlgCat.fpqcTopology k) (toProduct k H)
      (loopGrassmannian k H ⊗ loopGrassmannian k H).property) A)
    (Quot.mk (balanced k H A) (g, x))

/-- Restriction acts on both entries of a representative. -/
@[simp]
theorem convolutionGrassmannian_map_mk {A B : (CommAlgCat.{u} k)ᵒᵖᵒᵖ} (f : A ⟶ B)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannian k H).obj.map f (convolutionGrassmannianMk k H A g x) =
      convolutionGrassmannianMk k H B ((loopGroup k H).map f.unop.unop g)
        ((loopGrassmannian k H).obj.map f x) :=
  (NatTrans.naturality_apply (toSheafify (CommAlgCat.fpqcTopology k) (twistedProduct k H))
    f (Quot.mk (balanced k H A) (g, x))).symm

/-- Two representatives determine the same section precisely when they differ by a positive
loop, acting on the right on the first entry and inversely on the second. -/
theorem convolutionGrassmannianMk_eq_iff (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g g' : (loopGroup k H).obj A.unop.unop) (x x' : (loopGrassmannian k H).obj.obj A) :
    convolutionGrassmannianMk k H A g x = convolutionGrassmannianMk k H A g' x' ↔
      ∃ h : (positiveLoopGroup k H).obj A.unop.unop,
        g * (positiveLoopToLoop k H).app A.unop.unop h = g' ∧
          (positiveLoopToLoop k H).app A.unop.unop h • x' = x := by
  have hi : Function.Injective ((convolutionGrassmannianIso k H).hom.hom.app A) :=
    ((sheafToPresheaf _ _).mapIso (convolutionGrassmannianIso k H)).app A |>.toEquiv.injective
  rw [← hi.eq_iff,
    convolutionGrassmannianIso_hom_app_mk, convolutionGrassmannianIso_hom_app_mk]
  exact positions_eq_iff k H A (g, x) (g', x')

/-- Recover a twisted pair from its two positions when the first position lifts to `g`. -/
@[simp]
theorem convolutionGrassmannianIso_inv_app_projection (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (y : (loopGrassmannian k H).obj.obj A) :
    dsimp% (convolutionGrassmannianIso k H).inv.hom.app A
        ((loopGrassmannianProjection k H).app A (ULift.up g), y) =
      convolutionGrassmannianMk k H A g (g⁻¹ • y) := by
  let e := (sheafToPresheaf _ _).mapIso (convolutionGrassmannianIso k H)
  refine (congrArg (e.inv.app A) ?_).trans
    (e.hom_inv_id_app_apply A (convolutionGrassmannianMk k H A g (g⁻¹ • y)))
  exact (convolutionGrassmannianIso_hom_app_mk k H A g (g⁻¹ • y) |>.trans
    (congrArg (_, ·) (smul_inv_smul g y))).symm

/-- First projection from the convolution Grassmannian. -/
def convolutionGrassmannianFst : convolutionGrassmannian k H ⟶ loopGrassmannian k H :=
  (convolutionGrassmannianIso k H).hom ≫ fst _ _

/-- Convolution records the final position of the two successive modifications. -/
def convolutionGrassmannianMul : convolutionGrassmannian k H ⟶ loopGrassmannian k H :=
  (convolutionGrassmannianIso k H).hom ≫ snd _ _

/-- The intermediate position is the class of the first loop. -/
@[simp]
theorem convolutionGrassmannianFst_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannianFst k H).hom.app A (convolutionGrassmannianMk k H A g x) =
      (loopGrassmannianProjection k H).app A (ULift.up g) :=
  congrArg Prod.fst (convolutionGrassmannianIso_hom_app_mk k H A g x)

/-- Convolution translates the second entry by the first loop. -/
@[simp]
theorem convolutionGrassmannianMul_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannianMul k H).hom.app A (convolutionGrassmannianMk k H A g x) = g • x :=
  congrArg Prod.snd (convolutionGrassmannianIso_hom_app_mk k H A g x)

/-- The product isomorphism is the pairing of the first projection and convolution. -/
theorem convolutionGrassmannianIso_hom :
    (convolutionGrassmannianIso k H).hom =
      lift (convolutionGrassmannianFst k H) (convolutionGrassmannianMul k H) := by
  simp [convolutionGrassmannianFst, convolutionGrassmannianMul]

/-- The quotient map from loops paired with sections of the Grassmannian. -/
def convolutionGrassmannianProjection :
    (((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) ⋙ uliftFunctor.{u + 1}) ⊗
      (loopGrassmannian k H).obj ⟶ (convolutionGrassmannian k H).obj where
  app A := TypeCat.ofHom fun p ↦ convolutionGrassmannianMk k H A p.1.down p.2
  naturality A B f := by
    ext p
    exact (convolutionGrassmannian_map_mk k H f p.1.down p.2).symm

/-- The quotient map sends a pair to its class. -/
@[simp]
theorem convolutionGrassmannianProjection_app (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    dsimp% (convolutionGrassmannianProjection k H).app A (ULift.up g, x) =
      convolutionGrassmannianMk k H A g x :=
  (rfl)

/-- Every twisted pair is fpqc locally represented by a loop and a section of the
Grassmannian. -/
instance isLocallySurjective_convolutionGrassmannianProjection :
    Presheaf.IsLocallySurjective (CommAlgCat.fpqcTopology k)
      (convolutionGrassmannianProjection k H) := by
  have : (CommAlgCat.fpqcTopology k).WEqualsLocallyBijective (Type (max (u + 1) v)) :=
    CommAlgCat.wEqualsLocallyBijective_fpqcTopology.{u, v} k
  constructor
  intro A x
  refine (CommAlgCat.fpqcTopology k).superset_covering ?_
    (Presheaf.imageSieve_mem _ (toSheafify (CommAlgCat.fpqcTopology k) (twistedProduct k H)) x)
  rintro B f ⟨q, hq⟩
  induction q using Quot.ind with | _ p =>
  exact ⟨(ULift.up p.1, p.2), hq⟩

section Descent

variable {F : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v))}
  (φ : (((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) ⋙ uliftFunctor.{u + 1}) ⊗
    (loopGrassmannian k H).obj ⟶ F.obj)
  (hφ : ∀ (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (g : (loopGroup k H).obj A.unop.unop)
    (h : (positiveLoopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A),
    φ.app A (ULift.up (g * (positiveLoopToLoop k H).app A.unop.unop h), x) =
      φ.app A (ULift.up g, (positiveLoopToLoop k H).app A.unop.unop h • x))

private def twistedProductDesc : twistedProduct k H ⟶ F.obj where
  app A := TypeCat.ofHom <| Quot.lift (fun p : Pairs k H A ↦ φ.app A (ULift.up p.1, p.2)) <| by
    rintro p q ⟨h, hg, hx⟩
    rw [← hg, ← hx]
    exact (hφ A p.1 h q.2).symm
  naturality A B f := by
    ext q
    induction q using Quot.ind with | _ p =>
    exact congr($(φ.naturality f) (ULift.up p.1, p.2))

/-- Descend a balanced map on `LG × Gr_G` to the convolution Grassmannian. -/
def convolutionGrassmannianDesc : convolutionGrassmannian k H ⟶ F :=
  ObjectProperty.homMk (sheafifyLift (CommAlgCat.fpqcTopology k)
    (twistedProductDesc k H (F := F) φ hφ) F.property)

/-- Evaluating a descended map on a representative recovers the given balanced map. -/
@[simp]
theorem convolutionGrassmannianDesc_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannianDesc k H (F := F) φ hφ).hom.app A
      (convolutionGrassmannianMk k H A g x) = φ.app A (ULift.up g, x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_sheafifyLift (CommAlgCat.fpqcTopology k)
      (twistedProductDesc k H (F := F) φ hφ) F.property) A)
    (Quot.mk (balanced k H A) (g, x))

/-- Maps out of the convolution Grassmannian are determined by their values on pairs. -/
theorem convolutionGrassmannian_hom_ext {f g : convolutionGrassmannian k H ⟶ F}
    (h : ∀ (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (a : (loopGroup k H).obj A.unop.unop)
      (x : (loopGrassmannian k H).obj.obj A),
      f.hom.app A (convolutionGrassmannianMk k H A a x) =
        g.hom.app A (convolutionGrassmannianMk k H A a x)) : f = g := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (CommAlgCat.fpqcTopology k) (P := twistedProduct k H) _ _ F.property
  ext A q
  induction q using Quot.ind with | _ p =>
  exact h A p.1 p.2

end Descent

end

end TauCeti.HopfAlgebra
