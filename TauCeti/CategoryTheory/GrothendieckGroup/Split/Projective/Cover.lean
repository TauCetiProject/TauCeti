/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.CategoryTheory.Abelian.Projective.Cover.FiniteLength
public import TauCeti.CategoryTheory.Functor.LocalEnd
public import TauCeti.CategoryTheory.GrothendieckGroup.Split.KrullSchmidt
public import TauCeti.CategoryTheory.GrothendieckGroup.Split.Projective.Basic
import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# A split Grothendieck basis from projective covers

If every projective has finite length and a complete, irredundant family of simple
objects has chosen projective covers, their classes form an integral basis for the
split Grothendieck group of projectives.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w

namespace TauCeti.ProjectiveK0

variable {C : Type*} [Category* C] [Abelian C]

local instance : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
local instance : HasFiniteBiproducts (isProjective C).FullSubcategory :=
  hasFiniteBiproducts_of_hasBinaryBiproducts

variable {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
  (P : ι → (isProjective C).FullSubcategory) (π : ∀ i, (P i).obj ⟶ S i)
  (hπ : ∀ i, IsEssentialEpi (π i))
  (hfin : ∀ X : (isProjective C).FullSubcategory, CategoryTheory.length X.obj ≠ ⊤)
  (hs : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i))
  (hd : ∀ i j, Nonempty (S i ≅ S j) → i = j)

include hπ in
private theorem localEnd_cover (i : ι) : IsLocalRing (End (P i)) := by
  let : Projective (P i).obj := (P i).property
  exact ((isProjective C).ι.isLocalRing_end_obj_iff (P i)).1
    ((hπ i).isLocalRing_end_of_simple)

include hπ hd in
private theorem coverDistinct (i j : ι) (e : Nonempty (P i ≅ P j)) : i = j :=
  hd i j ((hπ i).nonempty_iso_of_iso_source (hπ j) ((isProjective C).ι.mapIso e.some))

private noncomputable def liftBiproductIso {I : Type*} [Fintype I]
    {X : (isProjective C).FullSubcategory} (f : I → (isProjective C).FullSubcategory)
    (e : X.obj ≅ ⨁ fun i => (f i).obj) : X ≅ ⨁ f :=
  (isProjective C).fullyFaithfulι.preimageIso (e ≪≫ ((isProjective C).ι.mapBiproduct f).symm)

include hπ hfin hs in
private theorem exists_coverDecomposition (X : (isProjective C).FullSubcategory) :
    ∃ (n : ℕ) (a : Fin n → ι), Nonempty (X ≅ ⨁ fun k => P (a k)) := by
  obtain ⟨n, a, ⟨e⟩⟩ := exists_biproduct_iso_of_projective_covers S P π hπ hfin hs X
  exact ⟨n, a, ⟨liftBiproductIso _ e⟩⟩

variable [EssentiallySmall.{w} (isProjective C).FullSubcategory]

/-- The split projective Grothendieck group has coordinates given by cover multiplicities
when all projectives have finite length and the simple heads are complete and irredundant. -/
noncomputable def coverCoordinates : ProjectiveK0.{w} C ≃+ (ι →₀ ℤ) :=
  SplitK0.krullSchmidtCoordinates P (localEnd_cover S P π hπ) (coverDistinct S P π hπ hd)
    (exists_coverDecomposition S P π hπ hfin hs)

/-- Compute the coordinates from a finite biproduct decomposition in the ambient category. -/
theorem coverCoordinates_of_iso_biproduct {I : Type*} [Fintype I]
    {X : (isProjective C).FullSubcategory} (a : I → ι)
    (e : X.obj ≅ ⨁ fun k => (P (a k)).obj) :
    coverCoordinates S P π hπ hfin hs hd (SplitK0.of X : ProjectiveK0.{w} C) =
      ∑ k, Finsupp.single (a k) 1 :=
  SplitK0.krullSchmidtCoordinates_of_iso_biproduct _ _ _ _ a (liftBiproductIso _ e)

/-- A chosen cover has precisely its own coordinate equal to one. -/
@[simp]
theorem coverCoordinates_of_cover (j : ι) :
    coverCoordinates S P π hπ hfin hs hd (SplitK0.of (P j)) = Finsupp.single j 1 :=
  SplitK0.krullSchmidtCoordinates_of_family _ _ _ _ j

/-- The integral basis of projective split K₀ indexed by the chosen simple heads. -/
noncomputable def coverBasis : Module.Basis ι ℤ (ProjectiveK0.{w} C) :=
  Module.Basis.ofRepr (coverCoordinates S P π hπ hfin hs hd).toIntLinearEquiv

/-- The basis representation is the same as the cover coordinate equivalence. -/
@[simp]
theorem coverBasis_repr (x : ProjectiveK0.{w} C) :
    (coverBasis S P π hπ hfin hs hd).repr x = coverCoordinates S P π hπ hfin hs hd x := by
  rfl

/-- The basis vectors are the classes of the chosen covers. -/
@[simp]
theorem coverBasis_apply (j : ι) :
    coverBasis S P π hπ hfin hs hd j = SplitK0.of (P j) := by
  apply (coverCoordinates S P π hπ hfin hs hd).injective
  rw [coverCoordinates_of_cover, ← coverBasis_repr]
  exact (coverBasis S P π hπ hfin hs hd).repr_self j

end TauCeti.ProjectiveK0
