/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.CosetSheaf.Basic
public import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Lattice.Quotient

/-!
# The quotient of the trivial torsor is the coset sheaf

Let `i : K ⟶ G` be a monomorphism of sheaves of groups on a site. The coset sheaf
`TauCeti.CategoryTheory.cosetSheaf` is the sheafification of the presheaf of left cosets
`U ↦ G(U) / K(U)`. This file identifies it with the sheaf of `K`-lattices in the trivial
`G`-torsor. As `G` acts on its torsors on the left, a lattice is a right coset `K · g` locally, and
the isomorphism sends it to the left coset `g⁻¹ K`.

The coset sheaf is defined for every morphism of presheaves of groups, and the sheaf of lattices for
every torsor, without sheafification.

## Main definitions

* `CategoryTheory.Sheaf.Torsor.trivialToCosetSheaf i`: the morphism `g ↦ g⁻¹ K` from the trivial
  torsor to the coset sheaf.
* `CategoryTheory.Sheaf.Torsor.latticeSheafTrivialIsoCosetSheaf i`: the isomorphism `K · g ↦ g⁻¹ K`
  from the sheaf of `K`-lattices in the trivial torsor to the coset sheaf.
-/

public noncomputable section

open CategoryTheory Opposite TauCeti.CategoryTheory

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{max u v w}} {i : K ⟶ G}

-- Without these two, instance search tries the instances for `Type (max u v)` first and fails to
-- unify the universes, instead of using the general instances.
local instance : HasWeakSheafify J (Type (max u v w)) := inferInstance

local instance : J.WEqualsLocallyBijective (Type (max u v w)) := inferInstance

variable (i) in
/-- The morphism from the trivial torsor to the coset sheaf `G / K` sending `g` to `g⁻¹ K`. -/
def trivialToCosetSheaf : (trivial G).sheaf ⟶ cosetSheaf.{0} J i.hom where
  hom :=
    -- The sections of `trivial G` are, by its exposed definition, those of `G`.
    { app U := ↾fun g : G.obj.obj U ↦ (cosetSheaf.π J i.hom).app U (ULift.up g⁻¹)
      naturality U V a := ConcreteCategory.hom_ext _ _ fun g : G.obj.obj U ↦ by
        have h := cosetSheaf.map_π_app.{0} J i.hom a g⁻¹
        rw [map_inv] at h
        exact h.symm }

/-- The morphism `trivialToCosetSheaf i` sends a section `g` of `G` to the class of `g⁻¹`. -/
@[simp]
lemma trivialToCosetSheaf_hom_app {U : Cᵒᵖ} (g : G.obj.obj U) :
    (trivialToCosetSheaf i).hom.app U g = (cosetSheaf.π J i.hom).app U (ULift.up g⁻¹) :=
  (rfl)

/-- Two sections of `G` have the same image in the coset sheaf under `trivialToCosetSheaf i` if and
only if they differ by the action of a section of `K` on the trivial torsor. -/
lemma trivialToCosetSheaf_hom_app_eq_iff [Mono i] {U : Cᵒᵖ}
    {g g' : (trivial G).sheaf.obj.obj U} :
    (trivialToCosetSheaf i).hom.app U g = (trivialToCosetSheaf i).hom.app U g' ↔
      ∃ k : K.obj.obj U, i.hom.app U k • g = g' := by
  have key (a b : G.obj.obj U) : (cosetSheaf.π.{0} J i.hom).app U (ULift.up a⁻¹) =
      (cosetSheaf.π J i.hom).app U (ULift.up b⁻¹) ↔ ∃ k : K.obj.obj U, i.hom.app U k * a = b := by
    rw [cosetSheaf.π_app_eq_iff J i.hom (cosetPresheaf.isSeparated_of_mono i), ← inv_mem_iff,
      mul_inv_rev, inv_inv, inv_inv, MonoidHom.mem_range]
    exact exists_congr fun k ↦ eq_mul_inv_iff_mul_eq
  rw [trivialToCosetSheaf_hom_app g, trivialToCosetSheaf_hom_app g']
  simp_rw [trivial_smul]
  exact key g g'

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
    latticeSheaf i (trivial G) ≅ cosetSheaf.{0} J i.hom :=
  have := isIso_latticeDesc.{w} (i := i) (trivialToCosetSheaf i)
    fun _ _ _ ↦ trivialToCosetSheaf_hom_app_eq_iff
  asIso (latticeDesc.{w} (trivialToCosetSheaf i) _)

/-- The isomorphism `latticeSheafTrivialIsoCosetSheaf` is induced by `trivialToCosetSheaf`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeSheafTrivialIsoCosetSheaf_hom :
    toLatticeSheaf i (trivial G) ≫ (latticeSheafTrivialIsoCosetSheaf i).hom =
      trivialToCosetSheaf i :=
  toLatticeSheaf_latticeDesc _ _

/-- The inverse of `latticeSheafTrivialIsoCosetSheaf` is induced by the projection
`toLatticeSheaf`. -/
@[reassoc (attr := simp)]
lemma trivialToCosetSheaf_latticeSheafTrivialIsoCosetSheaf_inv :
    trivialToCosetSheaf i ≫ (latticeSheafTrivialIsoCosetSheaf i).inv =
      toLatticeSheaf i (trivial G) := by
  rw [Iso.comp_inv_eq, toLatticeSheaf_latticeSheafTrivialIsoCosetSheaf_hom]

/-- The isomorphism `latticeSheafTrivialIsoCosetSheaf` sends the lattice generated by `g` to the
class of `g⁻¹`. -/
@[simp]
lemma latticeSheafTrivialIsoCosetSheaf_hom_hom_app_ofSection {U : Cᵒᵖ} (g : G.obj.obj U) :
    (latticeSheafTrivialIsoCosetSheaf i).hom.hom.app U (Lattice.ofSection (P := trivial G) i g) =
      (cosetSheaf.π J i.hom).app U (ULift.up g⁻¹) :=
  (latticeDesc_hom_app_ofSection.{w} (trivialToCosetSheaf i) _ g).trans
    (trivialToCosetSheaf_hom_app g)

/-- The inverse of `latticeSheafTrivialIsoCosetSheaf` sends the class of `g` to the lattice
generated by `g⁻¹`. -/
@[simp]
lemma latticeSheafTrivialIsoCosetSheaf_inv_hom_app_π_app {U : Cᵒᵖ} (g : G.obj.obj U) :
    dsimp% (latticeSheafTrivialIsoCosetSheaf i).inv.hom.app U
      ((cosetSheaf.π J i.hom).app U (ULift.up g)) =
        Lattice.ofSection (P := trivial G) i (g⁻¹ : G.obj.obj U) := by
  have h (x : (trivial G).sheaf.obj.obj U) : (latticeSheafTrivialIsoCosetSheaf i).inv.hom.app U
      ((trivialToCosetSheaf i).hom.app U x) = Lattice.ofSection i x := by
    rw [← NatTrans.comp_app_apply, ← ObjectProperty.FullSubcategory.comp_hom,
      trivialToCosetSheaf_latticeSheafTrivialIsoCosetSheaf_inv, toLatticeSheaf_hom_app_apply]
  have hg := trivialToCosetSheaf_hom_app (i := i) g⁻¹
  rw [inv_inv] at hg
  exact (congrArg _ hg.symm).trans (h _)

end CategoryTheory.Sheaf.Torsor
