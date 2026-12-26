/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Types.Sym
import TauCeti.CategoryTheory.Sites.LocallyBijective
import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Symmetric powers of a sheaf of sets

Let `J` be a Grothendieck topology on `C` and let `F` be a presheaf of sets on `C`. The
*symmetric power* `Fᵈ/Σ_d` is the `J`-sheafification of the presheaf `X ↦ Sym (F(X)) d` of
unordered `d`-tuples of sections, with multiplicities. It is the quotient, in sheaves of sets, of
the `d`-fold product of `F` by the symmetric group `Σ_d`: maps from `Fᵈ/Σ_d` to a sheaf are the
natural maps from `Fᵈ` that are invariant under permutations of the entries.

If the morphisms inverted by sheafification are the locally bijective ones
(`J.WEqualsLocallyBijective (Type w)`), then every section of `Fᵈ/Σ_d` comes locally from an ordered
tuple, and two ordered tuples have the same image in `Fᵈ/Σ_d` exactly when, locally, one is a
reindexing of the other; the permutation can vary over the covering.

For the v-topology and `F = Spd E/φ^ℤ` this is the sheaf `Div^d` of Fargues and Scholze.

## Main definitions

* `TauCeti.CategoryTheory.symmetricPowerSheaf J F d`: the sheaf `Fᵈ/Σ_d`, with the projection
  `symmetricPowerSheaf.π` from `Fᵈ`.
* `TauCeti.CategoryTheory.symmetricPowerSheaf.homEquiv`: the universal property.
* `TauCeti.CategoryTheory.symmetricPowerSheaf.map`: the map induced by a map `F ⟶ F'`.

## Main results

* `TauCeti.CategoryTheory.symmetricPowerSheaf.isLocallySurjective_π`: the projection is locally
  surjective, under `J.WEqualsLocallyBijective (Type w)`.
* `TauCeti.CategoryTheory.symmetricPowerSheaf.π_app_eq_iff`: the fibres of the projection, under
  the same hypothesis.
* `TauCeti.CategoryTheory.symmetricPowerSheaf.isTerminalZero`: the sheaf `F⁰/Σ_0` is terminal.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VI.1.1.
* The library `formal-math-library/quantum-topology`
  (Copyright 2026 Anthropic PBC, Apache 2.0 license), path
  `library/Canon/AlgebraicGeometry/FarguesFontaine/BeilinsonDrinfeld/Divisor`, whose construction
  by sheafification of the presheaf of unordered tuples is followed here.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The symmetric power `Fᵈ/Σ_d`: the `J`-sheafification of the presheaf `X ↦ Sym (F(X)) d` of
unordered `d`-tuples of sections. -/
abbrev symmetricPowerSheaf [HasWeakSheafify J (Type w)] (F : Cᵒᵖ ⥤ Type w) (d : ℕ) :
    Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (F ⋙ symFunctor d)

namespace symmetricPowerSheaf

section

variable [HasWeakSheafify J (Type w)] (F : Cᵒᵖ ⥤ Type w) (d : ℕ)

/-- The projection `Fᵈ ⟶ Fᵈ/Σ_d`, sending an ordered tuple to its class. -/
def π : F ⋙ tupleFunctor d ⟶ (symmetricPowerSheaf J F d).obj :=
  Functor.whiskerLeft F (symFunctor.π d) ≫ toSheafify J (F ⋙ symFunctor d)

/-- The projection forgets the order of a tuple and then applies the unit of sheafification. -/
theorem π_def :
    π J F d = Functor.whiskerLeft F (symFunctor.π d) ≫ toSheafify J (F ⋙ symFunctor d) :=
  (rfl)

/-- The projection sends an ordered tuple to the image of its unordered tuple in the
sheafification. -/
theorem π_app_apply (X : Cᵒᵖ) (x : Fin d → F.obj X) :
    (π J F d).app X x = (toSheafify J (F ⋙ symFunctor d)).app X (Sym.ofFn x) :=
  congrArg ((toSheafify J (F ⋙ symFunctor d)).app X) (symFunctor.π_app_apply x)

/-- Permuting the entries of a tuple does not change its class. -/
@[simp]
theorem π_app_comp_perm (X : Cᵒᵖ) (x : Fin d → F.obj X) (σ : Equiv.Perm (Fin d)) :
    dsimp% (π J F d).app X (x ∘ σ) = (π J F d).app X x := by
  have h : (π J F d).app X (x ∘ σ) = (π J F d).app X x := by
    rw [π_app_apply, π_app_apply, Sym.ofFn_comp_perm]
  exact h

/-- Restricting the class of an ordered tuple restricts each entry. -/
@[simp]
theorem map_π_app {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : Fin d → F.obj X) :
    dsimp% (symmetricPowerSheaf J F d).obj.map f ((π J F d).app X x) =
      (π J F d).app Y (F.map f ∘ x) :=
  (NatTrans.naturality_apply (π J F d) f x).symm.trans
    (congrArg ((π J F d).app Y) (tupleFunctor_map_apply (F.map f) x))

/-- **The universal property of the symmetric power.** Maps from `Fᵈ/Σ_d` to a sheaf are the
natural maps from `Fᵈ` that are invariant under permutations of the entries. -/
def homEquiv (G : Sheaf J (Type w)) :
    (symmetricPowerSheaf J F d ⟶ G) ≃
      {f : F ⋙ tupleFunctor d ⟶ G.obj //
        ∀ (X : Cᵒᵖ) (x : Fin d → F.obj X) (σ : Equiv.Perm (Fin d)),
          f.app X (x ∘ σ) = f.app X x} :=
  ((sheafificationAdjunction J (Type w)).homEquiv _ G).trans (symFunctor.homEquiv F G.obj d)

variable {F d}

/-- The universal property restricts a map along the projection. -/
@[simp]
theorem homEquiv_apply_coe {G : Sheaf J (Type w)} (f : symmetricPowerSheaf J F d ⟶ G) :
    (homEquiv J F d G f).val = π J F d ≫ f.hom := by
  rw [homEquiv, Equiv.trans_apply, symFunctor.homEquiv_apply_coe, Adjunction.homEquiv_unit,
    sheafificationAdjunction_unit_app, π_def, Category.assoc, ObjectProperty.ι_map]

variable {J} in
/-- A map out of the symmetric power is determined by its restriction to ordered tuples. -/
theorem hom_ext {G : Sheaf J (Type w)} {f g : symmetricPowerSheaf J F d ⟶ G}
    (h : π J F d ≫ f.hom = π J F d ≫ g.hom) : f = g :=
  (homEquiv J F d G).injective (Subtype.ext (by simpa only [homEquiv_apply_coe] using h))

/-- Descending an invariant map to the symmetric power and restricting it along the projection
recovers the map. -/
@[reassoc (attr := simp)]
theorem π_homEquiv_symm {G : Sheaf J (Type w)}
    (f : {f : F ⋙ tupleFunctor d ⟶ G.obj //
      ∀ (X : Cᵒᵖ) (x : Fin d → F.obj X) (σ : Equiv.Perm (Fin d)),
        f.app X (x ∘ σ) = f.app X x}) :
    π J F d ≫ ((homEquiv J F d G).symm f).hom = f.val := by
  rw [← homEquiv_apply_coe, Equiv.apply_symm_apply]

section map

variable {F F' F'' : Cᵒᵖ ⥤ Type w}

/-- The map `Fᵈ/Σ_d ⟶ F'ᵈ/Σ_d` induced by a map `F ⟶ F'` of presheaves. -/
def map (φ : F ⟶ F') (d : ℕ) : symmetricPowerSheaf J F d ⟶ symmetricPowerSheaf J F' d :=
  (presheafToSheaf J (Type w)).map (Functor.whiskerRight φ (symFunctor d))

/-- The induced map is the sheafification of the map of presheaves of unordered tuples. -/
theorem map_def (φ : F ⟶ F') (d : ℕ) :
    map J φ d = (presheafToSheaf J (Type w)).map (Functor.whiskerRight φ (symFunctor d)) :=
  (rfl)

/-- The unit of sheafification is compatible with the induced maps. -/
@[reassoc (attr := simp)]
theorem toSheafify_map (φ : F ⟶ F') (d : ℕ) :
    toSheafify J (F ⋙ symFunctor d) ≫ (map J φ d).hom =
      Functor.whiskerRight φ (symFunctor d) ≫ toSheafify J (F' ⋙ symFunctor d) := by
  rw [map_def, toSheafify_naturality]

/-- The induced map applies `φ` to each entry of an ordered tuple. -/
@[reassoc (attr := simp)]
theorem π_map (φ : F ⟶ F') (d : ℕ) :
    π J F d ≫ (map J φ d).hom = Functor.whiskerRight φ (tupleFunctor d) ≫ π J F' d := by
  rw [π_def, π_def, Category.assoc, toSheafify_map,
    Functor.whiskerLeft_comp_whiskerRight_assoc]

/-- The induced map sends the class of an ordered tuple to the class of its image under `φ`. -/
@[simp]
theorem map_app_π_app (φ : F ⟶ F') (d : ℕ) (X : Cᵒᵖ) (x : Fin d → F.obj X) :
    dsimp% (map J φ d).hom.app X ((π J F d).app X x) = (π J F' d).app X (φ.app X ∘ x) :=
  congr($(π_map J φ d).app X x)

variable (F) in
/-- The identity of `F` induces the identity. -/
@[simp]
theorem map_id (d : ℕ) : map J (𝟙 F) d = 𝟙 (symmetricPowerSheaf J F d) := by
  rw [map_def, Functor.whiskerRight_id', CategoryTheory.Functor.map_id]

/-- Induced maps of symmetric powers compose. -/
@[reassoc]
theorem map_comp (φ : F ⟶ F') (ψ : F' ⟶ F'') (d : ℕ) :
    map J (φ ≫ ψ) d = map J φ d ≫ map J ψ d := by
  rw [map_def, map_def, map_def, Functor.whiskerRight_comp, Functor.map_comp]

end map

variable (F d) [J.WEqualsLocallyBijective (Type w)]

/-- Every section of the symmetric power comes locally from an ordered tuple. -/
instance isLocallySurjective_π : Presheaf.IsLocallySurjective J (π J F d) := by
  have := Presheaf.isLocallySurjective_of_surjective J
    (Functor.whiskerLeft F (symFunctor.π d)) fun _ ↦ symFunctor.π_app_surjective d _
  rw [π_def]
  infer_instance

variable {F d}

/-- **Fibres of the projection.** Two ordered tuples have the same class in `Fᵈ/Σ_d` exactly when,
on each member of a covering sieve, one is a reindexing of the other. -/
theorem π_app_eq_iff {X : Cᵒᵖ} {x y : Fin d → F.obj X} :
    (π J F d).app X x = (π J F d).app X y ↔
      ∃ S ∈ J X.unop, ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f →
        ∃ σ : Equiv.Perm (Fin d), ∀ i, F.map f.op (x (σ i)) = F.map f.op (y i) := by
  have key {Y : C} (f : Y ⟶ X.unop) :
      Presheaf.equalizerSieve (F := F ⋙ symFunctor d) (Sym.ofFn x) (Sym.ofFn y) f ↔
        ∃ σ : Equiv.Perm (Fin d), ∀ i, F.map f.op (x (σ i)) = F.map f.op (y i) := by
    -- `rw` cannot use `equalizerSieve_apply` and `Sym.ofFn_eq_ofFn_iff` here: the type
    -- `(F ⋙ symFunctor d).obj X` is `Sym (F.obj X) d` only after `symFunctor` unfolds.
    refine (Presheaf.equalizerSieve_apply _ _ _ f).to_iff.trans ?_
    rw [symFunctor.comp_map_ofFn, symFunctor.comp_map_ofFn]
    exact Sym.ofFn_eq_ofFn_iff.trans <| by simp only [funext_iff, Function.comp_apply]
  rw [π_app_apply, π_app_apply]
  exact (Presheaf.app_eq_iff_equalizerSieve_mem J (toSheafify J (F ⋙ symFunctor d))
    ((symmetricPowerSheaf J F d).isSheaf_obj_comp (forget (Type w))).isSeparated _ _).trans
      ⟨fun h ↦ ⟨_, h, fun _ f ↦ (key f).1⟩,
        fun ⟨S, hS, h⟩ ↦ J.superset_covering (fun _ f hf ↦ (key f).2 (h f hf)) hS⟩

end

/-- The sheaf `F⁰/Σ_0` is terminal. -/
def isTerminalZero [HasWeakSheafify J (Type w)] (F : Cᵒᵖ ⥤ Type w) :
    IsTerminal (symmetricPowerSheaf J F 0) :=
  IsTerminal.ofIso (Sheaf.isTerminalTerminal J Types.isTerminalPUnit) <|
    sheafificationIso (Sheaf.terminal J Types.isTerminalPUnit) ≪≫
      (presheafToSheaf J (Type w)).mapIso
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).uniqueUpToIso
          (symFunctor.isTerminalZero F))

end symmetricPowerSheaf

end

end TauCeti.CategoryTheory
