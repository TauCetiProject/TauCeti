/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.CosetSheaf.Basic
public import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Lattice.Quotient
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# The quotient of the trivial torsor is the coset sheaf

Let `i : K ⟶ G` be a monomorphism of sheaves of groups on a site. The coset sheaf
`TauCeti.CategoryTheory.cosetSheaf` is the sheafification of the presheaf of left cosets
`U ↦ G(U) / K(U)`. This file identifies it with the sheaf of `K`-lattices in the trivial
`G`-torsor. As `G` acts on its torsors on the left, a lattice is a right coset `K · g` locally, and
the isomorphism sends it to the left coset `g⁻¹ K`.

The coset sheaf is defined for every morphism of presheaves of groups, and the sheaf of lattices for
every free action of `G`, without sheafification.

## Main definitions

* `CategoryTheory.Sheaf.MulActionSheaf.trivialToCosetSheaf i`: the morphism `g ↦ g⁻¹ K` from the
  trivial torsor to the coset sheaf.
* `CategoryTheory.Sheaf.MulActionSheaf.latticeSheafTrivialIsoCosetSheaf i`: the isomorphism
  `K · g ↦ g⁻¹ K` from the sheaf of `K`-lattices in the trivial torsor to the coset sheaf.

## Main results

* `TauCeti.CategoryTheory.cosetPresheaf.isSeparated_of_mono`: the presheaf of left cosets of a
  monomorphism of sheaves of groups is separated.
-/

public noncomputable section

open CategoryTheory Opposite TauCeti.CategoryTheory

universe w w' v u

open CategoryTheory.Sheaf in
/-- If `i : K ⟶ G` is a monomorphism of sheaves of groups, then the presheaf of left cosets is
separated, because sections of the trivial `G`-torsor which differ by a section of `K` locally do so
globally. -/
theorem TauCeti.CategoryTheory.cosetPresheaf.isSeparated_of_mono {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {K G : Sheaf J GrpCat.{w}} (i : K ⟶ G) [Mono i] :
    Presieve.IsSeparated J (cosetPresheaf.{w'} i.hom) :=
  (cosetPresheaf.isSeparated_iff J i.hom).2 fun V S hS g hg ↦ by
    obtain ⟨k, hk⟩ := MulActionSheaf.exists_smul_eq_of_locally
      (X := (Torsor.toMulActionSheaf G).obj (Torsor.trivial G)) i
      (x := (1 : G.obj.obj (op V))) (y := g) hS fun W f hf ↦ by
        obtain ⟨k, hk⟩ := hg f hf
        have h₁ := (Torsor.trivial_sheaf_obj_map_apply f.op (1 : G.obj.obj (op V))).trans
          (map_one (G.obj.map f.op).hom)
        exact ⟨k, (Torsor.trivial_smul _ _).trans <|
          (congrArg (i.hom.app (op W) k * ·) h₁).trans <| (mul_one _).trans <|
            hk.trans (Torsor.trivial_sheaf_obj_map_apply f.op g).symm⟩
    exact ⟨k, (mul_one (M := G.obj.obj (op V)) _).symm.trans <|
      (Torsor.trivial_smul _ _).symm.trans hk⟩

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{max u v w}} {i : K ⟶ G}

-- Without these two, instance search tries the instances for `Type (max u v)` first and fails to
-- unify the universes, instead of using the general instances.
local instance : HasWeakSheafify J (Type (max u v w)) := inferInstance

local instance : J.WEqualsLocallyBijective (Type (max u v w)) := inferInstance

variable (i) in
/-- The morphism from the trivial torsor to the coset sheaf `G / K` sending `g` to `g⁻¹ K`. -/
def trivialToCosetSheaf :
    ((Torsor.toMulActionSheaf G).obj (Torsor.trivial G)).sheaf ⟶ cosetSheaf.{0} J i.hom where
  hom :=
    -- The sections of `Torsor.trivial G` are, by its exposed definition, those of `G`.
    { app U := ↾fun g : G.obj.obj U ↦ (cosetSheaf.π J i.hom).app U (ULift.up g⁻¹)
      naturality U V a := ConcreteCategory.hom_ext _ _ fun g : G.obj.obj U ↦ by
        have h := cosetSheaf.map_π_app.{0} J i.hom a g⁻¹
        rw [map_inv] at h
        exact (congrArg (fun b : G.obj.obj V ↦ (cosetSheaf.π J i.hom).app V (ULift.up b⁻¹))
          (Torsor.trivial_sheaf_obj_map_apply a g)).trans h.symm }

/-- The morphism `trivialToCosetSheaf i` sends a section `g` of `G` to the class of `g⁻¹`. The
source is given explicitly to put the left-hand side in simp normal form. -/
@[simp]
lemma trivialToCosetSheaf_hom_app {U : Cᵒᵖ} (g : G.obj.obj U) :
    (InducedCategory.Hom.hom (X := (Torsor.trivial G).sheaf) (trivialToCosetSheaf i)).app U g =
      (cosetSheaf.π J i.hom).app U (ULift.up g⁻¹) :=
  (rfl)

/-- Two sections of `G` have the same image in the coset sheaf under `trivialToCosetSheaf i` if and
only if they differ by the action of a section of `K` on the trivial torsor. -/
lemma trivialToCosetSheaf_hom_app_eq_iff [Mono i] {U : Cᵒᵖ}
    {g g' : ((Torsor.toMulActionSheaf G).obj (Torsor.trivial G)).sheaf.obj.obj U} :
    (trivialToCosetSheaf i).hom.app U g = (trivialToCosetSheaf i).hom.app U g' ↔
      ∃ k : K.obj.obj U, i.hom.app U k • g = g' := by
  have key (a b : G.obj.obj U) : (cosetSheaf.π.{0} J i.hom).app U (ULift.up a⁻¹) =
      (cosetSheaf.π J i.hom).app U (ULift.up b⁻¹) ↔ ∃ k : K.obj.obj U, i.hom.app U k * a = b := by
    rw [cosetSheaf.π_app_eq_iff J i.hom (cosetPresheaf.isSeparated_of_mono i), ← inv_mem_iff,
      mul_inv_rev, inv_inv, inv_inv, MonoidHom.mem_range]
    exact exists_congr fun k ↦ eq_mul_inv_iff_mul_eq
  exact ((trivialToCosetSheaf_hom_app g).congr (trivialToCosetSheaf_hom_app g')).trans <|
    (key g g').trans <| exists_congr fun k ↦ (Torsor.trivial_smul _ g).symm.congr_left

/-- The morphism from the trivial torsor to the coset sheaf is locally surjective. -/
instance isLocallySurjective_trivialToCosetSheaf : IsLocallySurjective (trivialToCosetSheaf i) where
  imageSieve_mem z := by
    refine J.superset_covering (fun V f ↦ ?_)
      (Presheaf.imageSieve_mem J (cosetSheaf.π.{0} J i.hom) z)
    rintro ⟨⟨g⟩, hg⟩
    exact ⟨(g⁻¹ : G.obj.obj (op V)), (trivialToCosetSheaf_hom_app g⁻¹).trans (by rw [inv_inv, hg])⟩

variable [Mono i]

variable (i) in
/-- **The quotient of the trivial torsor is the coset sheaf.** The isomorphism sends the lattice
`K · g` to `g⁻¹ K`. -/
def latticeSheafTrivialIsoCosetSheaf :
    latticeSheaf i ((Torsor.toMulActionSheaf G).obj (Torsor.trivial G)) ≅ cosetSheaf.{0} J i.hom :=
  latticeDescIso.{w} (trivialToCosetSheaf i) fun _ _ _ ↦ trivialToCosetSheaf_hom_app_eq_iff

/-- The isomorphism `latticeSheafTrivialIsoCosetSheaf` is induced by `trivialToCosetSheaf`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeSheafTrivialIsoCosetSheaf_hom :
    toLatticeSheaf i ((Torsor.toMulActionSheaf G).obj (Torsor.trivial G)) ≫
      (latticeSheafTrivialIsoCosetSheaf i).hom = trivialToCosetSheaf i :=
  toLatticeSheaf_latticeDescIso_hom _ _

/-- The inverse of `latticeSheafTrivialIsoCosetSheaf` is induced by the projection
`toLatticeSheaf`. -/
@[reassoc (attr := simp)]
lemma trivialToCosetSheaf_latticeSheafTrivialIsoCosetSheaf_inv :
    trivialToCosetSheaf i ≫ (latticeSheafTrivialIsoCosetSheaf i).inv =
      toLatticeSheaf i ((Torsor.toMulActionSheaf G).obj (Torsor.trivial G)) :=
  comp_latticeDescIso_inv _ _

/-- The isomorphism `latticeSheafTrivialIsoCosetSheaf` sends the lattice generated by `g` to the
class of `g⁻¹`. -/
@[simp]
lemma latticeSheafTrivialIsoCosetSheaf_hom_hom_app_ofSection {U : Cᵒᵖ} (g : G.obj.obj U) :
    (latticeSheafTrivialIsoCosetSheaf i).hom.hom.app U
        (Lattice.ofSection (X := (Torsor.toMulActionSheaf G).obj (Torsor.trivial G)) i g) =
      (cosetSheaf.π J i.hom).app U (ULift.up g⁻¹) :=
  (latticeDescIso_hom_hom_app_ofSection.{w}
    (X := (Torsor.toMulActionSheaf G).obj (Torsor.trivial G))
    (trivialToCosetSheaf i) _ g).trans
    (trivialToCosetSheaf_hom_app g)

/-- The inverse of `latticeSheafTrivialIsoCosetSheaf` sends the class of `g` to the lattice
generated by `g⁻¹`. -/
@[simp]
lemma latticeSheafTrivialIsoCosetSheaf_inv_hom_app_π_app {U : Cᵒᵖ} (g : G.obj.obj U) :
    dsimp% (latticeSheafTrivialIsoCosetSheaf i).inv.hom.app U
      ((cosetSheaf.π J i.hom).app U (ULift.up g)) =
        Lattice.ofSection (X := (Torsor.toMulActionSheaf G).obj (Torsor.trivial G)) i
          (g⁻¹ : G.obj.obj U) := by
  have hg := trivialToCosetSheaf_hom_app (i := i) g⁻¹
  rw [inv_inv] at hg
  exact (congrArg _ hg.symm).trans
    (latticeDescIso_inv_hom_app_apply.{w} (X := (Torsor.toMulActionSheaf G).obj (Torsor.trivial G))
      (trivialToCosetSheaf i) _ _)

end CategoryTheory.Sheaf.MulActionSheaf
