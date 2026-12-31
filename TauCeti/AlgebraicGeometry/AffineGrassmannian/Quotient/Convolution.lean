/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Sheaf
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.TwistedProduct

/-!
# The convolution Grassmannian

The twisted product `LG ×^{L⁺G} Gr_G` classifies two successive modifications. We sheafify
the quotient by the balancing relation `(gh, x) ~ (g, hx)` for positive loops `h`.
The first projection and convolution together identify this fpqc sheaf with
`Gr_G × Gr_G`, recording the intermediate and final positions. Given both positions,
one need only lift the first locally to a loop `g` and translate the second by `g⁻¹`.

The twisted product and balanced descent require only a positive-loop action.
The comparison `twistedProductIso` allows any fpqc sheaf with an action of `LG` as the
second factor. It uses the orbit sheaf of the diagonal action, the fibres and
local surjectivity of `loopGrassmannianProjection`, and the loop action on all sections,
including those without a global representative.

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

open Sheaf Sheaf.MulActionSheaf

/-- The fpqc group sheaf of loops, lifted to the universe of the Grassmannian. -/
@[expose] def loopGroupSheaf : Sheaf (CommAlgCat.fpqcTopology k) GrpCat.{max (u + 1) v} where
  obj := (unopUnop _ ⋙ loopGroup k H) ⋙ GrpCat.uliftFunctor.{u + 1}
  property := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
    (Presheaf.isSheaf_comp_of_isSheaf _ _ uliftFunctor (isSheaf_loopGroup_fpqcTopology k H))

/-- The fpqc group sheaf of positive loops in the same universe as the loop sheaf. -/
@[expose] def positiveLoopGroupSheaf :
    Sheaf (CommAlgCat.fpqcTopology k) GrpCat.{max (u + 1) v} where
  obj := (unopUnop _ ⋙ positiveLoopGroup k H) ⋙ GrpCat.uliftFunctor.{u + 1}
  property := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
    (Presheaf.isSheaf_comp_of_isSheaf _ _ uliftFunctor
      (isSheaf_positiveLoopGroup_fpqcTopology k H))

/-- The inclusion of positive loops as a morphism of fpqc group sheaves. -/
abbrev positiveLoopToLoopSheaf : positiveLoopGroupSheaf k H ⟶ loopGroupSheaf k H :=
  ObjectProperty.homMk (Functor.whiskerRight (positiveLoopToLoopPresheaf k H)
    GrpCat.uliftFunctor)

/-- The Grassmannian with its left action by the loop sheaf. -/
abbrev loopGrassmannianAction : MulActionSheaf (loopGroupSheaf k H) where
  sheaf := loopGrassmannian k H
  mulAction _ := ULift.mulAction
  map_smul _ _ f g x := loopGrassmannian_map_smul k H f g.down x

/-- The Grassmannian with its action restricted to positive loops. -/
abbrev positiveLoopGrassmannianAction : MulActionSheaf (positiveLoopGroupSheaf k H) :=
  compHom (positiveLoopToLoopSheaf k H) (loopGrassmannianAction k H)

/-- Two loops have equal Grassmannian classes precisely when their difference is locally
a positive loop. -/
theorem loopGrassmannianProjection_app_eq_iff_locally (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g g' : (loopGroupSheaf k H).obj.obj A) :
    (loopGrassmannianProjection k H).app A g = (loopGrassmannianProjection k H).app A g' ↔
      Presheaf.imageSieve (positiveLoopToLoopSheaf k H).hom (g⁻¹ * g') ∈
        CommAlgCat.fpqcTopology k A.unop := by
  constructor
  · intro e
    obtain ⟨h, hh⟩ := (loopGrassmannianProjection_app_eq_iff k H A g.down g'.down).1 e
    have he : (positiveLoopToLoopSheaf k H).hom.app A (ULift.up h) = g⁻¹ * g' :=
      congrArg ULift.up hh
    rw [← he, Presheaf.imageSieve_app (positiveLoopToLoopSheaf k H).hom
      (U := A.unop) (ULift.up h)]
    exact GrothendieckTopology.top_mem _ _
  · intro hS
    refine (((isSheaf_iff_isSheaf_of_type _ _).1 (loopGrassmannian k H).property) _
      hS).isSeparatedFor.ext fun B f ⟨h, hh⟩ ↦ ?_
    let π := loopGrassmannianProjection k H
    refine (NatTrans.naturality_apply π f.op g).symm.trans
      (Eq.trans ?_ (NatTrans.naturality_apply π f.op g'))
    let G := loopGroupSheaf k H
    change (positiveLoopToLoopSheaf k H).hom.app _ h = (G.obj.map f.op).hom (g⁻¹ * g') at hh
    rw [map_mul, map_inv] at hh
    exact (loopGrassmannianProjection_app_eq_iff k H _ (G.obj.map f.op g).down
      (G.obj.map f.op g').down).2 ⟨h.down, congrArg ULift.down hh⟩

/-- The two-factor convolution Grassmannian, the fpqc sheafification of the balanced
quotient of `LG × Gr_G` by positive loops. -/
def convolutionGrassmannian : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v)) :=
  twistedProduct (positiveLoopToLoopSheaf k H) (positiveLoopGrassmannianAction k H)

/-- The convolution Grassmannian is the twisted product for the restricted loop action. -/
theorem convolutionGrassmannian_def :
    convolutionGrassmannian k H =
      twistedProduct (positiveLoopToLoopSheaf k H) (positiveLoopGrassmannianAction k H) :=
  (rfl)

/-- The class of a loop and a Grassmannian section representing the second modification
in the trivialization given by the loop. -/
def convolutionGrassmannianMk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannian k H).obj.obj A :=
  (twistedProductProjection (positiveLoopToLoopSheaf k H)
    (positiveLoopGrassmannianAction k H)).hom.app A (ULift.up g, x)

/-- Transport to the twisted product takes a representative to its balanced class. -/
@[simp↓]
theorem convolutionGrassmannian_eqToHom_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (eqToHom (convolutionGrassmannian_def k H)).hom.app A (convolutionGrassmannianMk k H A g x) =
      (twistedProductProjection (positiveLoopToLoopSheaf k H)
        (positiveLoopGrassmannianAction k H)).hom.app A (ULift.up g, x) :=
  (rfl)

/-- The intermediate and final positions identify the twisted product with the ordinary
product of two loop Grassmannians as fpqc sheaves. -/
def convolutionGrassmannianIso :
    convolutionGrassmannian k H ≅ loopGrassmannian k H ⊗ loopGrassmannian k H :=
  twistedProductIso (positiveLoopToLoopSheaf k H)
    (loopGrassmannianAction k H) (Q := loopGrassmannian k H)
    (hlocal := isLocallySurjective_loopGrassmannianProjection k H)
    (loopGrassmannianProjection k H) (loopGrassmannianProjection_app_eq_iff_locally k H)

/-- On a representative `(g,x)`, the two positions are the class of `g` and `g • x`. -/
@[simp]
theorem convolutionGrassmannianIso_hom_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    dsimp% (convolutionGrassmannianIso k H).hom.hom.app A (convolutionGrassmannianMk k H A g x) =
      ((loopGrassmannianProjection k H).app A (ULift.up g), g • x) :=
  twistedProductIso_hom_app_projection (positiveLoopToLoopSheaf k H)
    (loopGrassmannianAction k H) (Q := loopGrassmannian k H)
    (hlocal := isLocallySurjective_loopGrassmannianProjection k H)
    (loopGrassmannianProjection k H) (loopGrassmannianProjection_app_eq_iff_locally k H) A
    (ULift.up g) x

/-- Restriction acts on both entries of a representative. -/
@[simp]
theorem convolutionGrassmannian_map_mk {A B : (CommAlgCat.{u} k)ᵒᵖᵒᵖ} (f : A ⟶ B)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannian k H).obj.map f (convolutionGrassmannianMk k H A g x) =
      convolutionGrassmannianMk k H B ((loopGroup k H).map f.unop.unop g)
        ((loopGrassmannian k H).obj.map f x) := by
  let p : ((mulRight (positiveLoopToLoopSheaf k H)).prod
      (positiveLoopGrassmannianAction k H)).sheaf.obj.obj A := (ULift.up g, x)
  exact (NatTrans.naturality_apply
    (twistedProductProjection (positiveLoopToLoopSheaf k H)
      (positiveLoopGrassmannianAction k H)).hom f p).symm

/-- Two representatives determine the same section precisely when they differ by a positive
loop, acting on the right on the first entry and inversely on the second. -/
theorem convolutionGrassmannianMk_eq_iff (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g g' : (loopGroup k H).obj A.unop.unop) (x x' : (loopGrassmannian k H).obj.obj A) :
    convolutionGrassmannianMk k H A g x = convolutionGrassmannianMk k H A g' x' ↔
      ∃ h : (positiveLoopGroup k H).obj A.unop.unop,
        g * (positiveLoopToLoop k H).app A.unop.unop h = g' ∧
          (positiveLoopToLoop k H).app A.unop.unop h • x' = x := by
  exact (twistedProductProjection_app_eq_iff (positiveLoopToLoopSheaf k H)
    (positiveLoopGrassmannianAction k H)
    (fun _ _ _ e ↦ ULift.ext (positiveLoopToLoop_app_injective k H _ (congrArg ULift.down e))) A
    (ULift.up g) (ULift.up g') x x').trans
      ⟨fun ⟨h, hg, hx⟩ ↦ ⟨h.down, congrArg ULift.down hg, hx⟩,
        fun ⟨h, hg, hx⟩ ↦ ⟨ULift.up h, congrArg ULift.up hg, hx⟩⟩

/-- Recover a twisted pair from its two positions when the first position lifts to `g`. -/
@[simp]
theorem convolutionGrassmannianIso_inv_app_projection (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (y : (loopGrassmannian k H).obj.obj A) :
    dsimp% (convolutionGrassmannianIso k H).inv.hom.app A
        ((loopGrassmannianProjection k H).app A (ULift.up g), y) =
      convolutionGrassmannianMk k H A g (g⁻¹ • y) := by
  exact twistedProductIso_inv_app_projection (positiveLoopToLoopSheaf k H)
    (loopGrassmannianAction k H) (Q := loopGrassmannian k H)
    (hlocal := isLocallySurjective_loopGrassmannianProjection k H)
    (loopGrassmannianProjection k H) (loopGrassmannianProjection_app_eq_iff_locally k H) A
    (ULift.up g) y

/-- Over the base point the inverse uses the identity trivialization. -/
@[simp]
theorem convolutionGrassmannianIso_inv_app_basePoint (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (y : (loopGrassmannian k H).obj.obj A) :
    dsimp% (convolutionGrassmannianIso k H).inv.hom.app A
        (loopGrassmannianBasePoint k H A, y) = convolutionGrassmannianMk k H A 1 y := by
  simpa only [loopGrassmannianProjection_app_one, inv_one, one_smul] using
    convolutionGrassmannianIso_inv_app_projection k H A 1 y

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
      (loopGrassmannian k H).obj ⟶ (convolutionGrassmannian k H).obj :=
  (twistedProductProjection (positiveLoopToLoopSheaf k H)
    (positiveLoopGrassmannianAction k H)).hom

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
      (convolutionGrassmannianProjection k H) :=
  isLocallySurjective_toOrbitSheaf _ _

section Descent

variable {F : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v))}
  (φ : (((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) ⋙ uliftFunctor.{u + 1}) ⊗
    (loopGrassmannian k H).obj ⟶ F.obj)
  (hφ : ∀ (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (g : (loopGroup k H).obj A.unop.unop)
    (h : (positiveLoopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A),
    φ.app A (ULift.up (g * (positiveLoopToLoop k H).app A.unop.unop h), x) =
      φ.app A (ULift.up g, (positiveLoopToLoop k H).app A.unop.unop h • x))

/-- Descend a balanced map on `LG × Gr_G` to the convolution Grassmannian. -/
def convolutionGrassmannianDesc : convolutionGrassmannian k H ⟶ F :=
  twistedProductDesc (positiveLoopToLoopSheaf k H) (positiveLoopGrassmannianAction k H)
    (ObjectProperty.homMk φ)
    fun A g h x ↦ hφ A g.down h.down x

/-- The quotient projection followed by descent recovers the balanced map. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianProjection_desc :
    convolutionGrassmannianProjection k H ≫
      (convolutionGrassmannianDesc k H (F := F) φ hφ).hom = φ :=
  congrArg (·.hom) (twistedProductProjection_desc (positiveLoopToLoopSheaf k H)
    (positiveLoopGrassmannianAction k H)
    (F := F) (ObjectProperty.homMk φ) fun A g h x ↦ hφ A g.down h.down x)

/-- Evaluating a descended map on a representative recovers the given balanced map. -/
@[simp]
theorem convolutionGrassmannianDesc_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannianDesc k H (F := F) φ hφ).hom.app A
      (convolutionGrassmannianMk k H A g x) = φ.app A (ULift.up g, x) := by
  exact twistedProductDesc_app_projection (positiveLoopToLoopSheaf k H)
    (positiveLoopGrassmannianAction k H) (F := F)
    (ObjectProperty.homMk φ) (fun A g h x ↦ hφ A g.down h.down x) A (ULift.up g) x

/-- Maps out of the convolution Grassmannian are determined by their values on pairs. -/
theorem convolutionGrassmannian_hom_ext {f g : convolutionGrassmannian k H ⟶ F}
    (h : ∀ (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (a : (loopGroup k H).obj A.unop.unop)
      (x : (loopGrassmannian k H).obj.obj A),
      f.hom.app A (convolutionGrassmannianMk k H A a x) =
        g.hom.app A (convolutionGrassmannianMk k H A a x)) : f = g := by
  refine orbitSheaf_hom_ext (X := (mulRight (positiveLoopToLoopSheaf k H)).prod
    (positiveLoopGrassmannianAction k H)) (i := 𝟙 _) fun A p ↦ ?_
  rw [← toOrbitSheaf_hom_app]
  exact h A p.1.down p.2

end Descent

end

end TauCeti.HopfAlgebra
