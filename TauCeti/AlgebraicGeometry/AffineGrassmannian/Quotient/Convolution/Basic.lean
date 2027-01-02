/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Action
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.TwistedProduct
import TauCeti.CategoryTheory.Sites.Limits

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
      ⟨fun ⟨h, hg, hx⟩ ↦ ⟨h.down, congrArg ULift.down hg,
        (positiveLoopGrassmannianAction_smul k H h x').symm.trans hx⟩,
        fun ⟨h, hg, hx⟩ ↦ ⟨ULift.up h, congrArg ULift.up hg,
          (positiveLoopGrassmannianAction_smul k H (ULift.up h) x').trans hx⟩⟩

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

/-- The first projection recovers the intermediate position of the inverse image. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianIso_inv_fst :
    (convolutionGrassmannianIso k H).inv ≫ convolutionGrassmannianFst k H = fst _ _ := by
  rw [Iso.inv_comp_eq, convolutionGrassmannianIso_hom, lift_fst]

/-- Convolution recovers the final position of the inverse image. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianIso_inv_mul :
    (convolutionGrassmannianIso k H).inv ≫ convolutionGrassmannianMul k H = snd _ _ := by
  rw [Iso.inv_comp_eq, convolutionGrassmannianIso_hom, lift_snd]

/-- A twisted pair is determined by its intermediate and final positions. -/
theorem convolutionGrassmannian_ext {T : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v))}
    {a b : T ⟶ convolutionGrassmannian k H}
    (hf : a ≫ convolutionGrassmannianFst k H = b ≫ convolutionGrassmannianFst k H)
    (hm : a ≫ convolutionGrassmannianMul k H = b ≫ convolutionGrassmannianMul k H) : a = b := by
  rw [← cancel_mono (convolutionGrassmannianIso k H).hom, convolutionGrassmannianIso_hom]
  simp [hf, hm]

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

include hφ in
private lemma convolution_balanced (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroupSheaf k H).obj.obj A) (h : (positiveLoopGroupSheaf k H).obj.obj A)
    (x : (positiveLoopGrassmannianAction k H).sheaf.obj.obj A) :
    φ.app A (g * (positiveLoopToLoopSheaf k H).hom.app A h, x) = φ.app A (g, h • x) := by
  rw [positiveLoopGrassmannianAction_smul]
  exact hφ A g.down h.down x

/-- Descend a balanced map on `LG × Gr_G` to the convolution Grassmannian. -/
def convolutionGrassmannianDesc : convolutionGrassmannian k H ⟶ F :=
  twistedProductDesc (positiveLoopToLoopSheaf k H) (positiveLoopGrassmannianAction k H)
    (ObjectProperty.homMk φ)
    (convolution_balanced k H (F := F) φ hφ)

/-- The quotient projection followed by descent recovers the balanced map. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianProjection_desc :
    convolutionGrassmannianProjection k H ≫
      (convolutionGrassmannianDesc k H (F := F) φ hφ).hom = φ :=
  congrArg (·.hom) (twistedProductProjection_desc (positiveLoopToLoopSheaf k H)
    (positiveLoopGrassmannianAction k H)
    (F := F) (ObjectProperty.homMk φ) (convolution_balanced k H (F := F) φ hφ))

/-- Evaluating a descended map on a representative recovers the given balanced map. -/
@[simp]
theorem convolutionGrassmannianDesc_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannianDesc k H (F := F) φ hφ).hom.app A
      (convolutionGrassmannianMk k H A g x) = φ.app A (ULift.up g, x) := by
  exact twistedProductDesc_app_projection (positiveLoopToLoopSheaf k H)
    (positiveLoopGrassmannianAction k H) (F := F)
    (ObjectProperty.homMk φ) (convolution_balanced k H (F := F) φ hφ) A (ULift.up g) x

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

namespace CommHopfAlgCat.Hom

open TauCeti.HopfAlgebra

noncomputable section

variable {k : Type u} [CommRing k] {H K L : CommHopfAlgCat.{v} k}

/-- A group homomorphism acts on both positions of a convolution pair. The map is
contravariant in the coordinate Hopf algebra. -/
def convolutionGrassmannianMap (φ : H ⟶ K) :
    convolutionGrassmannian k K ⟶ convolutionGrassmannian k H :=
  (convolutionGrassmannianIso k K).hom ≫ (loopGrassmannianMap φ ⊗ₘ loopGrassmannianMap φ) ≫
    (convolutionGrassmannianIso k H).inv

/-- The two-position description is natural in the group. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianMap_iso_hom (φ : H ⟶ K) :
    convolutionGrassmannianMap φ ≫ (convolutionGrassmannianIso k H).hom =
      (convolutionGrassmannianIso k K).hom ≫ (loopGrassmannianMap φ ⊗ₘ loopGrassmannianMap φ) := by
  simp [convolutionGrassmannianMap]

/-- On balanced representatives the homomorphism acts on the loop and the relative position. -/
@[simp]
theorem convolutionGrassmannianMap_app_mk (φ : H ⟶ K) (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k K).obj A.unop.unop) (x : (loopGrassmannian k K).obj.obj A) :
    (convolutionGrassmannianMap φ).hom.app A (convolutionGrassmannianMk k K A g x) =
      convolutionGrassmannianMk k H A
        (((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app A.unop.unop g)
        ((loopGrassmannianMap φ).hom.app A x) := by
  simp only [convolutionGrassmannianMap, Sheaf.comp_hom_app_apply, Sheaf.tensorHom_hom_app_apply]
  rw [convolutionGrassmannianIso_hom_app_mk k K A g x]
  dsimp only
  rw [loopGrassmannianMap_app_projection_app, loopGrassmannianMap_app_smul]
  -- Give the mapped loop its section type so inv_smul_smul finds the loop action.
  let g' : (loopGroup k H).obj A.unop.unop :=
    ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app A.unop.unop g
  rw [convolutionGrassmannianIso_inv_app_projection k H A g', inv_smul_smul g']

/-- First projection commutes with change of group. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianMap_fst (φ : H ⟶ K) :
    convolutionGrassmannianMap φ ≫ convolutionGrassmannianFst k H =
      convolutionGrassmannianFst k K ≫ loopGrassmannianMap φ := by
  simp only [convolutionGrassmannianFst, convolutionGrassmannianMap_iso_hom_assoc,
    Category.assoc]
  exact congrArg ((convolutionGrassmannianIso k K).hom ≫ ·)
    (tensorHom_fst (loopGrassmannianMap φ) (loopGrassmannianMap φ))

/-- Convolution commutes with change of group. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianMap_mul (φ : H ⟶ K) :
    convolutionGrassmannianMap φ ≫ convolutionGrassmannianMul k H =
      convolutionGrassmannianMul k K ≫ loopGrassmannianMap φ := by
  simp only [convolutionGrassmannianMul, convolutionGrassmannianMap_iso_hom_assoc,
    Category.assoc]
  exact congrArg ((convolutionGrassmannianIso k K).hom ≫ ·)
    (tensorHom_snd (loopGrassmannianMap φ) (loopGrassmannianMap φ))

/-- The identity acts trivially on convolution pairs. -/
@[simp]
theorem convolutionGrassmannianMap_id :
    convolutionGrassmannianMap (𝟙 H) = 𝟙 (convolutionGrassmannian k H) := by
  simp [convolutionGrassmannianMap]

/-- Change of group for convolution pairs respects composition. -/
@[simp]
theorem convolutionGrassmannianMap_comp (φ : H ⟶ K) (ψ : K ⟶ L) :
    convolutionGrassmannianMap (φ ≫ ψ) =
      convolutionGrassmannianMap ψ ≫ convolutionGrassmannianMap φ := by
  simp only [convolutionGrassmannianMap, loopGrassmannianMap_comp, Category.assoc,
    Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc]

end

end CommHopfAlgCat.Hom
