/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.SimplexFamily.Extension
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutProduct

/-!
# Extending paths of compatible families

An objectwise monic weak homotopy equivalence of families over the simplices
has the extension property into a simplicial space with matching lifts, also
with parameters relative to a subcomplex. For the interval relative to its
boundary, this extends a natural family of paths with prescribed endpoints.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

noncomputable section

namespace SimplexFamilyPath

variable {D : Type*} [Category* D] {N M T : D ⥤ SSet.{u}} {B C : SSet.{u}}
    (i : N ⟶ M) (j : B ⟶ C)

private def diagram : D ⥤ SSet.{u} where
  obj x := pushout (i.app x ▷ B) (N.obj x ◁ j)
  map {x y} f := pushout.map _ _ _ _ (M.map f ▷ B) (N.map f ▷ C) (N.map f ▷ B)
    (by rw [← comp_whiskerRight, i.naturality, comp_whiskerRight]) (whisker_exchange _ _).symm
  map_id _ := by apply pushout.hom_ext <;> simp
  map_comp _ _ := by apply pushout.hom_ext <;> simp

private def comparison : diagram i j ⟶ M ⋙ tensorRight C where
  app x := pushout.desc (M.obj x ◁ j) (i.app x ▷ C) (whisker_exchange _ _).symm
  naturality x y f := by
    apply pushout.hom_ext
    · simp [diagram, whisker_exchange]
    · simp [diagram, ← comp_whiskerRight, i.naturality]

private def desc (g : M ⋙ tensorRight B ⟶ T) (H : N ⋙ tensorRight C ⟶ T)
    (h : ∀ x, i.app x ▷ B ≫ g.app x = N.obj x ◁ j ≫ H.app x) : diagram i j ⟶ T where
  app x := pushout.desc (g.app x) (H.app x) (h x)
  naturality x y f := by
    apply pushout.hom_ext
    · simpa [diagram] using g.naturality f
    · simpa [diagram] using H.naturality f

variable {U V : SSet.{u}}

private lemma boundary_ext {g h : U ⊗ (∂Δ[1] : SSet.{u}) ⟶ V}
    (h₀ : U ◁ boundary.ι 1 ≫ g = U ◁ boundary.ι 1 ≫ h)
    (h₁ : U ◁ boundary.ι 0 ≫ g = U ◁ boundary.ι 0 ≫ h) : g = h :=
  ((tensorLeft U).map_isPushout boundary.isPushout_ι_one_ι_zero).hom_ext h₀ h₁

private def pair (g g' : U ⟶ V) : U ⊗ (∂Δ[1] : SSet.{u}) ⟶ V :=
  ((tensorLeft U).map_isPushout boundary.isPushout_ι_one_ι_zero).desc
    (fst U Δ[0] ≫ g) (fst U Δ[0] ≫ g')
    ((IsInitial.isInitialObj (tensorLeft U) _ Subcomplex.isInitialBot).hom_ext _ _)

@[reassoc]
private lemma pair_zero (g g' : U ⟶ V) :
    U ◁ boundary.ι 1 ≫ pair g g' = fst U Δ[0] ≫ g :=
  ((tensorLeft U).map_isPushout boundary.isPushout_ι_one_ι_zero).inl_desc _ _ _

@[reassoc]
private lemma pair_one (g g' : U ⟶ V) :
    U ◁ boundary.ι 0 ≫ pair g g' = fst U Δ[0] ≫ g' :=
  ((tensorLeft U).map_isPushout boundary.isPushout_ι_one_ι_zero).inr_desc _ _ _

private def endpoints (g g' : M ⟶ T) : M ⋙ tensorRight (∂Δ[1] : SSet.{u}) ⟶ T where
  app x := pair (g.app x) (g'.app x)
  naturality x y f := by
    apply boundary_ext
    · dsimp
      rw [whisker_exchange_assoc, pair_zero, pair_zero_assoc, whiskerRight_fst_assoc, g.naturality]
    · dsimp
      rw [whisker_exchange_assoc, pair_one, pair_one_assoc, whiskerRight_fst_assoc, g'.naturality]

end SimplexFamilyPath

open SimplexFamilyPath

variable {K : SSet.{u}} {N M : K.Elements ⥤ SSet.{u}} {A : SimplicialObject SSet.{u}}

/-- Extend a family with parameters in `C`, preserving its prescribed restriction to `B`. -/
public theorem exists_extension_tensor_simplexFamily (ha : A.HasMatchingLifts) (i : N ⟶ M)
    [Mono i] (hi : ∀ x, IsWeakHomotopyEquivalence (i.app x)) {B C : SSet.{u}}
    (j : B ⟶ C) [Mono j] (g : M ⋙ tensorRight B ⟶ Functor.Elements.π K ⋙ A)
    (H : N ⋙ tensorRight C ⟶ Functor.Elements.π K ⋙ A)
    (h : ∀ x, i.app x ▷ B ≫ g.app x = N.obj x ◁ j ≫ H.app x) :
    ∃ G : M ⋙ tensorRight C ⟶ Functor.Elements.π K ⋙ A,
      (∀ x, M.obj x ◁ j ≫ G.app x = g.app x) ∧ ∀ x, i.app x ▷ C ≫ G.app x = H.app x := by
  have (x : K.Elements) : Mono ((comparison i j).app x) := mono_pushoutProduct (i.app x) j
  have : Mono (comparison i j) := NatTrans.mono_of_mono_app _
  have hw (x : K.Elements) : IsWeakHomotopyEquivalence ((comparison i j).app x) := by
    have := hi x
    exact isWeakHomotopyEquivalence_pushoutProduct (i.app x) j
  obtain ⟨G, hG⟩ := exists_extension_simplexFamily ha (comparison i j) hw (desc i j g H h)
  refine ⟨G, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa [diagram, comparison, desc] using
      pushout.inl (i.app x ▷ B) (N.obj x ◁ j) ≫= NatTrans.congr_app hG x
  · simpa [diagram, comparison, desc] using
      pushout.inr (i.app x ▷ B) (N.obj x ◁ j) ≫= NatTrans.congr_app hG x

/-- A path on `N` between the restrictions of two maps on `M` extends to a path
on `M` between the given maps, naturally over the simplices of `K`. -/
public theorem exists_path_simplexFamily (ha : A.HasMatchingLifts) (i : N ⟶ M)
    [Mono i] (hi : ∀ x, IsWeakHomotopyEquivalence (i.app x))
    (g g' : M ⟶ Functor.Elements.π K ⋙ A)
    (H : N ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ A)
    (h₀ : ∀ x, ι₀ ≫ H.app x = i.app x ≫ g.app x)
    (h₁ : ∀ x, ι₁ ≫ H.app x = i.app x ≫ g'.app x) :
    ∃ G : M ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ A,
      (∀ x, ι₀ ≫ G.app x = g.app x) ∧ (∀ x, ι₁ ≫ G.app x = g'.app x) ∧
        ∀ x, i.app x ▷ Δ[1] ≫ G.app x = H.app x := by
  have h (x : K.Elements) :
      i.app x ▷ (∂Δ[1] : SSet.{u}) ≫ (endpoints g g').app x = N.obj x ◁ ∂Δ[1].ι ≫ H.app x := by
    apply boundary_ext
    · dsimp [endpoints]
      rw [whisker_exchange_assoc, pair_zero, whiskerRight_fst_assoc, ← whiskerLeft_comp_assoc,
        boundary.ι_ι, whiskerLeft_stdSimplex_δ_one, Category.assoc, h₀]
    · dsimp [endpoints]
      rw [whisker_exchange_assoc, pair_one, whiskerRight_fst_assoc, ← whiskerLeft_comp_assoc,
        boundary.ι_ι, whiskerLeft_stdSimplex_δ_zero, Category.assoc, h₁]
  obtain ⟨G, hG, hH⟩ :=
    exists_extension_tensor_simplexFamily ha i hi ∂Δ[1].ι (endpoints g g') H h
  refine ⟨G, fun x ↦ ?_, fun x ↦ ?_, hH⟩
  · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← boundary.ι_ι,
      whiskerLeft_comp_assoc, hG]
    dsimp [endpoints]
    rw [pair_zero, ← fstStdSimplexZeroIso_hom, Iso.inv_hom_id_assoc]
  · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, ← boundary.ι_ι,
      whiskerLeft_comp_assoc, hG]
    dsimp [endpoints]
    rw [pair_one, ← fstStdSimplexZeroIso_hom, Iso.inv_hom_id_assoc]

end

end SSet
