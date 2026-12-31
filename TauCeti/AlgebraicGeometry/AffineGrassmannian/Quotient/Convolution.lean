/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Sheaf
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Orbit
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Prod

/-!
# The convolution Grassmannian

The twisted product `LG ×^{L⁺G} Gr_G` classifies two successive modifications. We sheafify
the quotient by the balancing relation `(gh, x) ~ (g, hx)` for positive loops `h`.
The first projection and convolution together identify this fpqc sheaf with
`Gr_G × Gr_G`, recording the intermediate and final positions. Given both positions,
one need only lift the first locally to a loop `g` and translate the second by `g⁻¹`.

The twisted product and balanced descent require only a positive-loop action.
The general comparison `loopTwistedProductIso` allows any fpqc sheaf with an action of
`LG` as the second factor. It uses the orbit sheaf of the diagonal action, the fibres and
local surjectivity of `loopGrassmannianProjection`,
and the loop action on all sections,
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

section PositiveLoops

variable (X : MulActionSheaf (positiveLoopGroupSheaf k H))

/-- The twisted product of loops with an equivariant sheaf, modulo positive loops acting
by `h • (g,x) = (g h⁻¹, h • x)`. -/
abbrev loopTwistedProduct : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v)) :=
  ((mulRight (positiveLoopToLoopSheaf k H)).prod X).orbitSheaf (𝟙 _)

/-- Projection of pairs to the twisted product. -/
abbrev loopTwistedProductProjection :
    ((mulRight (positiveLoopToLoopSheaf k H)).prod X).sheaf ⟶ loopTwistedProduct k H X :=
  ((mulRight (positiveLoopToLoopSheaf k H)).prod X).toOrbitSheaf (𝟙 _)

section Descent

variable {F : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v))}
  (φ : ((mulRight (positiveLoopToLoopSheaf k H)).prod X).sheaf ⟶ F)
  (hφ : ∀ (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (g : (loopGroupSheaf k H).obj.obj A)
    (h : (positiveLoopGroupSheaf k H).obj.obj A) (x : X.sheaf.obj.obj A),
    φ.hom.app A (g * (positiveLoopToLoopSheaf k H).hom.app A h, x) =
      φ.hom.app A (g, h • x))

/-- Descend a balanced morphism from `LG × X` to the twisted product. -/
def loopTwistedProductDesc : loopTwistedProduct k H X ⟶ F :=
  orbitSheafDesc (i := 𝟙 _) φ fun A h p ↦ by
    let g : (loopGroupSheaf k H).obj.obj A := p.1
    have e := hφ A (g * ((positiveLoopToLoopSheaf k H).hom.app A h)⁻¹) h p.2
    rw [inv_mul_cancel_right] at e
    exact e.symm

/-- The descended map factors the balanced map through the projection. -/
@[reassoc (attr := simp)]
theorem loopTwistedProductProjection_desc :
    loopTwistedProductProjection k H X ≫ loopTwistedProductDesc k H X φ hφ = φ := by
  unfold loopTwistedProductProjection loopTwistedProductDesc
  exact toOrbitSheaf_orbitSheafDesc _ _

/-- On the class of a pair, descent evaluates the original balanced morphism. -/
@[simp]
theorem loopTwistedProductDesc_app_projection (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroupSheaf k H).obj.obj A) (x : X.sheaf.obj.obj A) :
    (loopTwistedProductDesc k H X φ hφ).hom.app A
      ((loopTwistedProductProjection k H X).hom.app A (g, x)) = φ.hom.app A (g, x) := by
  let p : ((mulRight (positiveLoopToLoopSheaf k H)).prod X).sheaf.obj.obj A := (g, x)
  exact congrArg (fun ψ ↦ ψ.hom.app A p) (loopTwistedProductProjection_desc k H X φ hφ)

end Descent

/-- Two pairs have the same class precisely when a single positive loop relates them.
The first coordinates determine the local balancing loops uniquely, so they agree with
the global loop supplied by the Grassmannian fibre criterion. -/
theorem loopTwistedProductProjection_app_eq_iff (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g g' : (loopGroupSheaf k H).obj.obj A) (x x' : X.sheaf.obj.obj A) :
    (loopTwistedProductProjection k H X).hom.app A (g, x) =
        (loopTwistedProductProjection k H X).hom.app A (g', x') ↔
      ∃ h : (positiveLoopGroupSheaf k H).obj.obj A,
        g * (positiveLoopToLoopSheaf k H).hom.app A h = g' ∧ h • x' = x := by
  let P := (mulRight (positiveLoopToLoopSheaf k H)).prod X
  let i := positiveLoopToLoopSheaf k H
  let G := loopGroupSheaf k H
  let K := positiveLoopGroupSheaf k H
  let p : P.sheaf.obj.obj A := (g, x)
  let q : P.sheaf.obj.obj A := (g', x')
  rw [toOrbitSheaf_hom_app (𝟙 K) p, toOrbitSheaf_hom_app (𝟙 K) q]
  constructor
  · intro e
    obtain ⟨S, hS, hs⟩ := (orbitSheafMk_eq_orbitSheafMk_iff _ _).mp e.symm
    have localEq : ∀ ⦃B⦄ (f : B ⟶ A.unop), S f → ∃ h : K.obj.obj (op B),
        i.hom.app _ h = (G.obj.map f.op g)⁻¹ * G.obj.map f.op g' ∧
          h • X.sheaf.obj.map f.op x' = X.sheaf.obj.map f.op x := by
      intro B f hf
      obtain ⟨h, he⟩ := hs f hf
      have hg : G.obj.map f.op g' * (i.hom.app _ h)⁻¹ = G.obj.map f.op g :=
        congrArg Prod.fst he.symm
      exact ⟨h, by rw [mul_inv_eq_iff_eq_mul.mp hg, inv_mul_cancel_left],
        congrArg Prod.snd he.symm⟩
    have eq : (loopGrassmannianProjection k H).app A (ULift.up g.down) =
        (loopGrassmannianProjection k H).app A (ULift.up g'.down) := by
      apply (((isSheaf_iff_isSheaf_of_type _ _).1
        (loopGrassmannian k H).property) S hS).isSeparatedFor.ext
      intro B f hf
      obtain ⟨h, hh, _⟩ := localEq f hf
      rw [loopGrassmannian_map_projection_app, loopGrassmannian_map_projection_app,
        loopGrassmannianProjection_app_eq_iff]
      exact ⟨h.down, congrArg ULift.down hh⟩
    obtain ⟨a, ha⟩ := (loopGrassmannianProjection_app_eq_iff k H A _ _).mp eq
    let h : K.obj.obj A := ULift.up a
    have eh : i.hom.app A h = g⁻¹ * g' := congrArg ULift.up ha
    refine ⟨h, by change g * i.hom.app A h = g'; rw [eh, mul_inv_cancel_left], ?_⟩
    apply (((isSheaf_iff_isSheaf_of_type _ _).1 X.sheaf.property) S hS).isSeparatedFor.ext
    intro B f hf
    obtain ⟨b, hb, hx⟩ := localEq f hf
    have eb : K.obj.map f.op h = b := by
      have hi : i.hom.app _ (K.obj.map f.op h) = i.hom.app _ b := by
        rw [NatTrans.naturality_apply i.hom, eh, map_mul, map_inv, hb]
      exact ULift.ext (positiveLoopToLoop_app_injective k H _ (congrArg ULift.down hi))
    rw [X.map_smul, eb, hx]
  · rintro ⟨h, hg, hx⟩
    have he : h • (show P.sheaf.obj.obj A from (g', x')) = (g, x) :=
      Prod.ext (mul_inv_eq_iff_eq_mul.mpr hg.symm) hx
    exact (congrArg (P.orbitSheafMk (𝟙 _)) he.symm).trans (orbitSheafMk_id_smul h _)

end PositiveLoops

variable (X : MulActionSheaf (loopGroupSheaf k H))

/-- Restrict a loop action along the inclusion of positive loops. -/
abbrev restrictToPositiveLoops : MulActionSheaf (positiveLoopGroupSheaf k H) where
  sheaf := X.sheaf
  mulAction A := MulAction.compHom _ ((positiveLoopToLoopSheaf k H).hom.app A).hom
  map_smul _ _ f h x := (X.map_smul f _ x).trans
    (congrArg (· • X.sheaf.obj.map f x)
      (NatTrans.naturality_apply (positiveLoopToLoopSheaf k H).hom f h).symm)

-- The first coordinate of the product is typed as a section of the underlying set sheaf.
-- Give it the group type explicitly so Lean selects the action on X.
private def positions :
    ((mulRight (positiveLoopToLoopSheaf k H)).prod (restrictToPositiveLoops k H X)).sheaf ⟶
    loopGrassmannian k H ⊗ X.sheaf where
  hom :=
    { app A := ↾fun p ↦ ((loopGrassmannianProjection k H).app A p.1,
        (show (loopGroupSheaf k H).obj.obj A from p.1) • p.2)
      naturality A B f := by
        ext p
        exact Prod.ext (loopGrassmannian_map_projection_app k H f p.1.down).symm
          (X.map_smul f p.1 p.2).symm }

private theorem positions_eq_iff (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (p q : ((mulRight (positiveLoopToLoopSheaf k H)).prod
        (restrictToPositiveLoops k H X)).sheaf.obj.obj A) :
    (positions k H X).hom.app A p = (positions k H X).hom.app A q ↔
      ∃ h : (positiveLoopGroupSheaf k H).obj.obj A,
        h • q = p := by
  let g : (loopGroupSheaf k H).obj.obj A := p.1
  let g' : (loopGroupSheaf k H).obj.obj A := q.1
  -- Expand the diagonal action on pairs and display the lifts needed by the fibre lemma.
  change ((loopGrassmannianProjection k H).app A (ULift.up p.1.down), g • p.2) =
    ((loopGrassmannianProjection k H).app A (ULift.up q.1.down), g' • q.2) ↔
      ∃ h : (positiveLoopGroupSheaf k H).obj.obj A,
        (g' * ((positiveLoopToLoopSheaf k H).hom.app A h)⁻¹,
          (positiveLoopToLoopSheaf k H).hom.app A h • q.2) = (g, p.2)
  rw [Prod.mk.injEq, loopGrassmannianProjection_app_eq_iff k H A p.1.down q.1.down]
  constructor
  · rintro ⟨⟨h, hh⟩, he⟩
    have e : (positiveLoopToLoopSheaf k H).hom.app A (ULift.up h) = g⁻¹ * g' :=
      congrArg ULift.up hh
    exact ⟨ULift.up h, Prod.ext (by dsimp only; rw [e, mul_inv_rev, inv_inv, mul_inv_cancel_left])
      (by dsimp only; rw [e, mul_smul, ← he, inv_smul_smul])⟩
  · rintro ⟨h, e⟩
    rw [Prod.mk.injEq, mul_inv_eq_iff_eq_mul] at e
    refine ⟨⟨h.down, ?_⟩, ?_⟩
    · exact congrArg ULift.down (show (positiveLoopToLoopSheaf k H).hom.app A h =
        g⁻¹ * g' by rw [e.1, inv_mul_cancel_left])
    · rw [e.1, mul_smul, e.2]

private def toProduct :
    loopTwistedProduct k H (restrictToPositiveLoops k H X) ⟶ loopGrassmannian k H ⊗ X.sheaf :=
  orbitSheafDesc
    (X := (mulRight (positiveLoopToLoopSheaf k H)).prod (restrictToPositiveLoops k H X))
    (i := 𝟙 _) (positions k H X)
    fun A h p ↦ (positions_eq_iff k H X A _ p).2 ⟨h, rfl⟩

private theorem toProduct_app (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (p : ((mulRight (positiveLoopToLoopSheaf k H)).prod
        (restrictToPositiveLoops k H X)).sheaf.obj.obj A) :
    (toProduct k H X).hom.app A
      ((loopTwistedProductProjection k H (restrictToPositiveLoops k H X)).hom.app A p) =
      (positions k H X).hom.app A p := by
  simp only [toProduct, loopTwistedProductProjection, toOrbitSheaf_hom_app,
    orbitSheafDesc_hom_app_orbitSheafMk]

-- As in MulActionSheaf.isIso_latticeDesc, compare local representatives on a common cover.
private theorem isIso_toProduct : IsIso (toProduct k H X) := by
  let J := CommAlgCat.fpqcTopology k
  let π := loopTwistedProductProjection k H (restrictToPositiveLoops k H X)
  have : Presheaf.IsLocallySurjective J π.hom :=
    isLocallySurjective_toOrbitSheaf _ _
  refine (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨⟨fun {A} x y h ↦ ?_⟩, ⟨?_⟩⟩
  · refine J.superset_covering (fun B f hf ↦ ?_) (J.intersection_covering
      (Presheaf.imageSieve_mem J π.hom x) (Presheaf.imageSieve_mem J π.hom y))
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hf
    have e := congrArg ((loopGrassmannian k H ⊗ X.sheaf).obj.map f.op) h
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hp, ← hq,
      toProduct_app k H X _ p, toProduct_app k H X _ q] at e
    obtain ⟨a, ha⟩ := (positions_eq_iff k H X _ p q).1 e
    apply hp.symm.trans
    apply Eq.trans _ hq
    rw [← ha]
    simp only [π, loopTwistedProductProjection, toOrbitSheaf_hom_app, orbitSheafMk_id_smul]
  · rintro A ⟨x, y⟩
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J (loopGrassmannianProjection k H) x)
    rintro B f ⟨g₀, hg⟩
    let g : (loopGroupSheaf k H).obj.obj (op B) := g₀
    let z := X.sheaf.obj.map f.op y
    exact ⟨π.hom.app _ (g, g⁻¹ • z), (toProduct_app k H X _ _).trans
      (Prod.ext hg (smul_inv_smul g z))⟩

/-- Translation identifies the twisted product with the ordinary product for any sheaf
whose action extends to all loops. -/
def loopTwistedProductIso :
    loopTwistedProduct k H (restrictToPositiveLoops k H X) ≅ loopGrassmannian k H ⊗ X.sheaf :=
  have := isIso_toProduct k H X
  asIso (toProduct k H X)

/-- The comparison sends the class of `(g,x)` to `([g],g • x)`. -/
@[simp]
theorem loopTwistedProductIso_hom_app_projection (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroupSheaf k H).obj.obj A) (x : X.sheaf.obj.obj A) :
    dsimp% (loopTwistedProductIso k H X).hom.hom.app A
        ((loopTwistedProductProjection k H (restrictToPositiveLoops k H X)).hom.app A (g, x)) =
      ((loopGrassmannianProjection k H).app A g, g • x) :=
  toProduct_app k H X A (g, x)

/-- If the first position lifts to a loop, translate the second section back by its inverse. -/
@[simp]
theorem loopTwistedProductIso_inv_app_projection (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroupSheaf k H).obj.obj A) (y : X.sheaf.obj.obj A) :
    dsimp% (loopTwistedProductIso k H X).inv.hom.app A
        ((loopGrassmannianProjection k H).app A g, y) =
      (loopTwistedProductProjection k H (restrictToPositiveLoops k H X)).hom.app A
        (g, g⁻¹ • y) := by
  let e := (sheafToPresheaf _ _).mapIso (loopTwistedProductIso k H X)
  refine (congrArg (e.inv.app A) ?_).trans (e.hom_inv_id_app_apply A _)
  exact (loopTwistedProductIso_hom_app_projection k H X A g (g⁻¹ • y) |>.trans
    (congrArg (_, ·) (smul_inv_smul g y))).symm

/-- The two-factor convolution Grassmannian, the fpqc sheafification of the balanced
quotient of `LG × Gr_G` by positive loops. -/
def convolutionGrassmannian : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v)) :=
  loopTwistedProduct k H (restrictToPositiveLoops k H (loopGrassmannianAction k H))

/-- The class of a loop and a Grassmannian section representing the second modification
in the trivialization given by the loop. -/
def convolutionGrassmannianMk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannian k H).obj.obj A :=
  (loopTwistedProductProjection k H
    (restrictToPositiveLoops k H (loopGrassmannianAction k H))).hom.app A (ULift.up g, x)

/-- The intermediate and final positions identify the twisted product with the ordinary
product of two loop Grassmannians as fpqc sheaves. -/
def convolutionGrassmannianIso :
    convolutionGrassmannian k H ≅ loopGrassmannian k H ⊗ loopGrassmannian k H :=
  loopTwistedProductIso k H (loopGrassmannianAction k H)

/-- On a representative `(g,x)`, the two positions are the class of `g` and `g • x`. -/
@[simp]
theorem convolutionGrassmannianIso_hom_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    dsimp% (convolutionGrassmannianIso k H).hom.hom.app A (convolutionGrassmannianMk k H A g x) =
      ((loopGrassmannianProjection k H).app A (ULift.up g), g • x) :=
  loopTwistedProductIso_hom_app_projection k H (loopGrassmannianAction k H) A (ULift.up g) x

/-- Restriction acts on both entries of a representative. -/
@[simp]
theorem convolutionGrassmannian_map_mk {A B : (CommAlgCat.{u} k)ᵒᵖᵒᵖ} (f : A ⟶ B)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannian k H).obj.map f (convolutionGrassmannianMk k H A g x) =
      convolutionGrassmannianMk k H B ((loopGroup k H).map f.unop.unop g)
        ((loopGrassmannian k H).obj.map f x) := by
  let p : ((mulRight (positiveLoopToLoopSheaf k H)).prod
      (restrictToPositiveLoops k H (loopGrassmannianAction k H))).sheaf.obj.obj A := (ULift.up g, x)
  exact (NatTrans.naturality_apply
    (loopTwistedProductProjection k H
      (restrictToPositiveLoops k H (loopGrassmannianAction k H))).hom f p).symm

/-- Two representatives determine the same section precisely when they differ by a positive
loop, acting on the right on the first entry and inversely on the second. -/
theorem convolutionGrassmannianMk_eq_iff (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g g' : (loopGroup k H).obj A.unop.unop) (x x' : (loopGrassmannian k H).obj.obj A) :
    convolutionGrassmannianMk k H A g x = convolutionGrassmannianMk k H A g' x' ↔
      ∃ h : (positiveLoopGroup k H).obj A.unop.unop,
        g * (positiveLoopToLoop k H).app A.unop.unop h = g' ∧
          (positiveLoopToLoop k H).app A.unop.unop h • x' = x := by
  exact (loopTwistedProductProjection_app_eq_iff k H
    (restrictToPositiveLoops k H (loopGrassmannianAction k H)) A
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
  exact loopTwistedProductIso_inv_app_projection k H (loopGrassmannianAction k H) A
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
  (loopTwistedProductProjection k H (restrictToPositiveLoops k H (loopGrassmannianAction k H))).hom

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
  loopTwistedProductDesc k H (restrictToPositiveLoops k H (loopGrassmannianAction k H))
    (ObjectProperty.homMk φ)
    fun A g h x ↦ hφ A g.down h.down x

/-- The quotient projection followed by descent recovers the balanced map. -/
@[reassoc (attr := simp)]
theorem convolutionGrassmannianProjection_desc :
    convolutionGrassmannianProjection k H ≫
      (convolutionGrassmannianDesc k H (F := F) φ hφ).hom = φ :=
  congrArg (·.hom) (loopTwistedProductProjection_desc k H
    (restrictToPositiveLoops k H (loopGrassmannianAction k H))
    (F := F) (ObjectProperty.homMk φ) fun A g h x ↦ hφ A g.down h.down x)

/-- Evaluating a descended map on a representative recovers the given balanced map. -/
@[simp]
theorem convolutionGrassmannianDesc_app_mk (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) (x : (loopGrassmannian k H).obj.obj A) :
    (convolutionGrassmannianDesc k H (F := F) φ hφ).hom.app A
      (convolutionGrassmannianMk k H A g x) = φ.app A (ULift.up g, x) := by
  exact loopTwistedProductDesc_app_projection k H
    (restrictToPositiveLoops k H (loopGrassmannianAction k H)) (F := F)
    (ObjectProperty.homMk φ) (fun A g h x ↦ hφ A g.down h.down x) A (ULift.up g) x

/-- Maps out of the convolution Grassmannian are determined by their values on pairs. -/
theorem convolutionGrassmannian_hom_ext {f g : convolutionGrassmannian k H ⟶ F}
    (h : ∀ (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ) (a : (loopGroup k H).obj A.unop.unop)
      (x : (loopGrassmannian k H).obj.obj A),
      f.hom.app A (convolutionGrassmannianMk k H A a x) =
        g.hom.app A (convolutionGrassmannianMk k H A a x)) : f = g := by
  refine orbitSheaf_hom_ext (X := (mulRight (positiveLoopToLoopSheaf k H)).prod
    (restrictToPositiveLoops k H (loopGrassmannianAction k H))) (i := 𝟙 _) fun A p ↦ ?_
  rw [← toOrbitSheaf_hom_app]
  exact h A p.1.down p.2

end Descent

end

end TauCeti.HopfAlgebra
