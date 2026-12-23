/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.CategoryTheory.Preadditive.VonNeumannRegular

import Mathlib.Basic.Countable.Small
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.CountablyPresented
import TauCeti.CategoryTheory.Preadditive.ModCat.VonNeumannRegular

/-!
# Countably generated submodules over a von Neumann regular category

**Kaplansky's theorem**: over an essentially small von Neumann regular preadditive category `C`,
every countably generated submodule of a projective module is projective
(`TauCeti.ModCat.Submodule.projective_toModCat_iSup_spanSingleton`). For a ring, this says that
countably generated left ideals of a von Neumann regular ring, and more generally countably
generated submodules of its projective modules, are projective.

The proof reduces to a countable free module. A projective module `P` is a retract of a coproduct
`∐ⱼ Hom(-, Zⱼ)` of representables (`TauCeti.ModCat.exists_retract_coproduct_yoneda`), and each of
the countably many generators lies in a finite subcoproduct. So the submodule is isomorphic to a
countably generated submodule `S` of a countable coproduct `Q` of representables. Every module over
a von Neumann regular category is flat, so `Q ⧸ S` is a countably presented flat module. By Jensen's
lemma it has projective dimension at most `1`, and `S` is projective
(`TauCeti.ModCat.Submodule.projective_toModCat_range_of_flat`).

## References

* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 37.12, Exercise
  (2), p. 320.
* I. Kaplansky, *On the dimension of modules and algebras X*, Nagoya Math. J. 13 (1958), 85–88,
  as cited by R. S. Pierce, *The global dimension of Boolean rings*, J. Algebra 7 (1967), 91–99,
  proof of Corollary 2.2, p. 92.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat.Submodule

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Composing a morphism with a monomorphism does not change its range, up to isomorphism. -/
private noncomputable def rangeCompIso {A B F : ModCat.{v} C} (φ : A ⟶ B) (m : B ⟶ F) [Mono m] :
    (range (φ ≫ m)).toModCat ≅ (range φ).toModCat :=
  Subobject.isoOfMkEqMk (range (φ ≫ m)).ι ((range φ).ι ≫ m) <| by
    have := strongEpi_of_epi ((range φ).lift φ le_rfl)
    rw [mk_range_ι_eq_imageSubobject]
    exact (Subobject.mk_eq_imageSubobject_of_mono ((range φ).lift φ le_rfl) _).symm

/-- Kaplansky's theorem for the image of a morphism from a countable coproduct of representables. -/
private theorem projective_toModCat_range [EssentiallySmall.{v} C] [IsVonNeumannRegularCategory C]
    {κ : Type} [Countable κ] {Y : κ → C} {P : ModCat.{v} C} [Projective P]
    (g : (∐ fun k ↦ (yoneda C).obj (Y k)) ⟶ P) : Projective (range g).toModCat := by
  obtain ⟨J, Z, ⟨r⟩⟩ := exists_retract_coproduct_yoneda P
  let B (j : J) := (yoneda C).obj (Z j)
  choose U gU hgU using fun k ↦
    exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor B
      (isFinitelyGeneratedFunctor_preadditiveYoneda_obj (Y k)) (Sigma.ι _ k ≫ g ≫ r.i)
  -- The countably many finite sets `U k` lie in the range of an injection `p` from a type in
  -- `Type`, so `g ≫ r.i` factors through the countable subcoproduct indexed by `p`.
  let J' : Set J := ⋃ k, (U k : Set J)
  have : Countable J' := (Set.countable_iUnion fun k ↦ (U k).countable_toSet).to_subtype
  let e := equivShrink.{0} J'
  have : Countable (Shrink.{0} J') := Countable.of_equiv _ e
  let p (j : Shrink.{0} J') : J := (e.symm j).val
  have hpU (k : κ) (u : U k) : u.val ∈ Set.range p :=
    ⟨e ⟨u.val, Set.mem_iUnion.2 ⟨k, u.property⟩⟩, by simp [p]⟩
  let m := Sigma.map' p fun j ↦ 𝟙 (B (p j))
  have : IsSplitMono m :=
    isSplitMono_sigmaMap' B p (Subtype.val_injective.comp e.symm.injective)
  have hm (j : J) (hj : j ∈ Set.range p) : Sigma.ι B j ≫ retraction m ≫ m = Sigma.ι B j := by
    obtain ⟨j, rfl⟩ := hj
    have hι : Sigma.ι B (p j) = Sigma.ι (fun j ↦ B (p j)) j ≫ m := by simp [m]
    rw [hι, Category.assoc, IsSplitMono.id_assoc]
  let h := g ≫ r.i ≫ retraction m
  have hh : h ≫ m = g ≫ r.i := Sigma.hom_ext _ _ fun k ↦ by
    have hU : Sigma.map' Subtype.val (fun a : U k ↦ 𝟙 (B a.val)) ≫ retraction m ≫ m =
        Sigma.map' Subtype.val fun a : U k ↦ 𝟙 (B a.val) :=
      Sigma.hom_ext _ _ fun u ↦ by
        rw [Sigma.ι_comp_map'_assoc, Category.id_comp, hm _ (hpU k u), Sigma.ι_comp_map',
          Category.id_comp]
    calc Sigma.ι _ k ≫ h ≫ m = (Sigma.ι _ k ≫ g ≫ r.i) ≫ retraction m ≫ m := by
          simp only [h, Category.assoc]
      _ = Sigma.ι _ k ≫ g ≫ r.i := by rw [← hgU k, Category.assoc, hU]
  have : (cokernel h).Flat := flat_of_isVonNeumannRegularCategory _
  have : Projective (range h).toModCat := projective_toModCat_range_of_flat h
  exact Projective.of_iso ((rangeCompIso h m).symm ≪≫
    eqToIso (congrArg (fun φ ↦ (range φ).toModCat) hh) ≪≫ rangeCompIso g r.i) this

/-- **Kaplansky's theorem**: over an essentially small von Neumann regular preadditive category,
a countably generated submodule of a projective module is projective. Here the submodule is
generated by countably many elements `x k ∈ P(Y k)`. -/
theorem projective_toModCat_iSup_spanSingleton [EssentiallySmall.{v} C]
    [IsVonNeumannRegularCategory C] {P : ModCat.{v} C} [Projective P] {κ : Type*} [Countable κ]
    {Y : κ → C} (x : ∀ k, P.obj.obj (op (Y k))) :
    Projective (⨆ k, spanSingleton (x k)).toModCat := by
  let e := equivShrink.{0} κ
  have : Countable (Shrink.{0} κ) := Countable.of_equiv _ e
  let g : (∐ fun k ↦ (yoneda C).obj (Y (e.symm k))) ⟶ P :=
    Sigma.desc fun k ↦ yonedaHomEquiv.symm (x (e.symm k))
  have hg : range g = ⨆ k, spanSingleton (x k) := by
    rw [range_sigma, ← e.symm.iSup_comp]
    refine iSup_congr fun k ↦ ?_
    rw [Sigma.ι_comp_desc, range_yoneda, AddEquiv.apply_symm_apply]
  exact hg ▸ projective_toModCat_range g

end TauCeti.ModCat.Submodule
