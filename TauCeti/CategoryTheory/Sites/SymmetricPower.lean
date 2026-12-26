/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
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
* `TauCeti.CategoryTheory.symmetricPowerSheaf.concat`: concatenation
  `Fᵈ/Σ_d × Fᵉ/Σ_e ⟶ Fᵈ⁺ᵉ/Σ_{d+e}`, when `J` has sheafification.

## Main results

* `TauCeti.CategoryTheory.symmetricPowerSheaf.isLocallySurjective_π`: the projection is locally
  surjective, under `J.WEqualsLocallyBijective (Type w)`.
* `TauCeti.CategoryTheory.symmetricPowerSheaf.π_app_eq_iff`: the fibres of the projection, under
  the same hypothesis.
* `TauCeti.CategoryTheory.symmetricPowerSheaf.isTerminalZero`: the sheaf `F⁰/Σ_0` is terminal.
* `TauCeti.CategoryTheory.symmetricPowerSheaf.concat_app_π`: concatenation appends ordered tuples;
  it is associative, commutative and unital.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VI.1.1.
* The library `formal-math-library/quantum-topology`
  (Copyright 2026 Anthropic PBC, Apache 2.0 license), path
  `library/Canon/AlgebraicGeometry/FarguesFontaine/BeilinsonDrinfeld/Divisor`, whose construction
  by sheafification of the presheaf of unordered tuples is followed here.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.CategoryTheory

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The symmetric power `Fᵈ/Σ_d`: the `J`-sheafification of the presheaf `X ↦ Sym (F(X)) d` of
unordered `d`-tuples of sections. -/
abbrev symmetricPowerSheaf [HasWeakSheafify J (Type w)] (F : Cᵒᵖ ⥤ Type w) (d : ℕ) :
    Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (F ⋙ symFunctor d)

/-- Transporting unordered tuples along an equality of lengths is `Sym.cast`. -/
private theorem eqToHom_symFunctor_app_apply {F : Cᵒᵖ ⥤ Type w} {m n : ℕ} (h : m = n)
    (X : Cᵒᵖ) (s : Sym (F.obj X) m) :
    (eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) h)).app X s = Sym.cast h s := by
  subst h
  rfl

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

/-- A functor which preserves finite products carries the inverses of its product comparisons
through the associators. -/
private theorem associator_hom_comp_inv_prodComparison {C₁ D₁ : Type*} [Category* C₁]
    [Category* D₁] [CartesianMonoidalCategory C₁] [CartesianMonoidalCategory D₁] (L : C₁ ⥤ D₁)
    [PreservesFiniteProducts L] (A B E : C₁) :
    (α_ _ _ _).hom ≫ (L.obj A ◁ inv (CartesianMonoidalCategory.prodComparison L B E)) ≫
        inv (CartesianMonoidalCategory.prodComparison L A (B ⊗ E)) =
      (inv (CartesianMonoidalCategory.prodComparison L A B) ▷ L.obj E) ≫
        inv (CartesianMonoidalCategory.prodComparison L (A ⊗ B) E) ≫ L.map (α_ A B E).hom := by
  rw [← cancel_mono (CartesianMonoidalCategory.prodComparison L
      A
    (B ⊗ E))]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      associator_hom_fst]
    rw [whiskerLeft_fst, associator_hom_fst, Functor.map_comp,
      CartesianMonoidalCategory.inv_prodComparison_map_fst_assoc, whiskerRight_fst_assoc,
      CartesianMonoidalCategory.inv_prodComparison_map_fst]
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd]
    rw [whiskerLeft_snd]
    rw [← cancel_mono (CartesianMonoidalCategory.prodComparison L
      B E)]
    simp only [Category.assoc]
    rw [IsIso.inv_hom_id, Category.comp_id]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
        associator_hom_snd_fst]
      rw [Functor.map_comp, CartesianMonoidalCategory.inv_prodComparison_map_fst_assoc,
        whiskerRight_fst_assoc, CartesianMonoidalCategory.inv_prodComparison_map_snd]
    · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
        associator_hom_snd_snd]
      rw [CartesianMonoidalCategory.inv_prodComparison_map_snd, whiskerRight_snd]

section concat

variable [HasSheafify J (Type w)] (F : Cᵒᵖ ⥤ Type w) (d e f : ℕ)

/-- **Concatenation** `Fᵈ/Σ_d × Fᵉ/Σ_e ⟶ Fᵈ⁺ᵉ/Σ_{d+e}` of symmetric powers. Sheafification
preserves finite products, and concatenation is the sheafification of `symFunctor.append`. -/
def concat : symmetricPowerSheaf J F d ⊗ symmetricPowerSheaf J F e ⟶
    symmetricPowerSheaf J F (d + e) :=
  inv (CartesianMonoidalCategory.prodComparison (presheafToSheaf J (Type w)) (F ⋙ symFunctor d)
      (F ⋙ symFunctor e)) ≫
    (presheafToSheaf J (Type w)).map (symFunctor.append F d e)

/-- The unit of sheafification turns appending of unordered tuples into concatenation. -/
@[reassoc]
theorem toSheafify_tensorHom_concat :
    (toSheafify J (F ⋙ symFunctor d) ⊗ₘ toSheafify J (F ⋙ symFunctor e)) ≫
        (concat J F d e).hom =
      symFunctor.append F d e ≫ toSheafify J (F ⋙ symFunctor (d + e)) := by
  have h : toSheafify J (F ⋙ symFunctor d) ⊗ₘ toSheafify J (F ⋙ symFunctor e) =
      toSheafify J ((F ⋙ symFunctor d) ⊗ (F ⋙ symFunctor e)) ≫
        (CartesianMonoidalCategory.prodComparison (presheafToSheaf J (Type w)) (F ⋙ symFunctor d)
          (F ⋙ symFunctor e)).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [tensorHom_fst, Category.assoc]
      exact (toSheafify_naturality J _).trans (congrArg (fun k ↦ toSheafify J _ ≫ k.hom)
        (CartesianMonoidalCategory.prodComparison_fst (presheafToSheaf J (Type w)) _ _)).symm
    · rw [tensorHom_snd, Category.assoc]
      exact (toSheafify_naturality J _).trans (congrArg (fun k ↦ toSheafify J _ ≫ k.hom)
        (CartesianMonoidalCategory.prodComparison_snd (presheafToSheaf J (Type w)) _ _)).symm
  rw [h, concat, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    IsIso.hom_inv_id_assoc, ← toSheafify_naturality]

/-- Concatenation sends the classes of two ordered tuples to the class of the appended tuple. -/
@[simp]
theorem concat_app_π (X : Cᵒᵖ) (x : Fin d → F.obj X) (y : Fin e → F.obj X) :
    dsimp% (concat J F d e).hom.app X ((π J F d).app X x, (π J F e).app X y) =
      (π J F (d + e)).app X (Fin.append x y) := by
  rw [π_app_apply, π_app_apply, π_app_apply, Sym.ofFn_fin_append]
  exact congr($(toSheafify_tensorHom_concat J F d e).app X (Sym.ofFn x, Sym.ofFn y))

/-- Concatenation is natural in the presheaf. -/
@[reassoc]
theorem concat_map {F' : Cᵒᵖ ⥤ Type w} (φ : F ⟶ F') :
    concat J F d e ≫ map J φ (d + e) = (map J φ d ⊗ₘ map J φ e) ≫ concat J F' d e := by
  have h : symFunctor.append F d e ≫ Functor.whiskerRight φ (symFunctor (d + e)) =
      (Functor.whiskerRight φ (symFunctor d) ⊗ₘ Functor.whiskerRight φ (symFunctor e)) ≫
        symFunctor.append F' d e := by
    ext X ⟨s, t⟩
    exact Sym.map_append (φ.app X) s t
  simp only [concat, map_def, Category.assoc]
  rw [← Functor.map_comp, h, Functor.map_comp,
    reassoc_of% (CartesianMonoidalCategory.prodComparison_inv_natural (presheafToSheaf J (Type w))
      (Functor.whiskerRight φ (symFunctor d)) (Functor.whiskerRight φ (symFunctor e)))]
  rfl

/-- Concatenation is associative. -/
theorem concat_assoc :
    (α_ _ _ _).hom ≫ (symmetricPowerSheaf J F d ◁ concat J F e f) ≫ concat J F d (e + f) =
      (concat J F d e ▷ symmetricPowerSheaf J F f) ≫ concat J F (d + e) f ≫
        eqToHom (congrArg (symmetricPowerSheaf J F) (add_assoc d e f)) := by
  have h : (α_ _ _ _).hom ≫ ((F ⋙ symFunctor d) ◁ symFunctor.append F e f) ≫
        symFunctor.append F d (e + f) =
      (symFunctor.append F d e ▷ (F ⋙ symFunctor f)) ≫ symFunctor.append F (d + e) f ≫
        eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (add_assoc d e f)) := by
    ext X ⟨⟨s, t⟩, u⟩
    -- `change`: the values of the functors are types of unordered tuples only by unfolding.
    change s.append (t.append u) =
      (eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (add_assoc d e f))).app X
        ((s.append t).append u)
    rw [eqToHom_symFunctor_app_apply]
    · exact Sym.coe_injective (add_assoc _ _ _).symm
    · exact add_assoc d e f
  have hcast : (presheafToSheaf J (Type w)).map
        (eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (add_assoc d e f))) =
      eqToHom (congrArg (symmetricPowerSheaf J F) (add_assoc d e f)) :=
    eqToHom_map _ _
  have hα := associator_hom_comp_inv_prodComparison (presheafToSheaf J (Type w))
    (F ⋙ symFunctor d) (F ⋙ symFunctor e) (F ⋙ symFunctor f)
  simp only [concat, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  -- `erw`: these sheaf tensor products are only definitionally the cartesian ones.
  erw [← reassoc_of% (CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft
      (presheafToSheaf J (Type w))
      (A := F ⋙ symFunctor d) (symFunctor.append F e f)),
    ← reassoc_of% (CartesianMonoidalCategory.prodComparison_inv_natural_whiskerRight
        (presheafToSheaf J (Type w))
      (B := F ⋙ symFunctor f) (symFunctor.append F d e)),
    reassoc_of% hα, ← hcast]
  simp only [← Functor.map_comp, h]
  rfl

/-- Concatenation is commutative. -/
theorem lift_snd_fst_concat :
    lift (snd _ _) (fst _ _) ≫ concat J F e d =
      concat J F d e ≫ eqToHom (congrArg (symmetricPowerSheaf J F) (add_comm d e)) := by
  have h : lift (snd _ _) (fst _ _) ≫ symFunctor.append F e d =
      symFunctor.append F d e ≫
        eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (add_comm d e)) := by
    ext X ⟨s, t⟩
    -- `change`: the values of the functors are types of unordered tuples only by unfolding.
    change t.append s =
      (eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (add_comm d e))).app X (s.append t)
    rw [eqToHom_symFunctor_app_apply]
    · exact Sym.coe_injective (add_comm _ _)
    · exact add_comm d e
  have hswap : lift (snd _ _) (fst _ _) ≫
        inv (CartesianMonoidalCategory.prodComparison (presheafToSheaf J (Type w))
            (F ⋙ symFunctor e) (F ⋙ symFunctor d)) =
      inv (CartesianMonoidalCategory.prodComparison (presheafToSheaf J (Type w))
          (F ⋙ symFunctor d) (F ⋙ symFunctor e)) ≫
        (presheafToSheaf J (Type w)).map (lift (snd _ _) (fst _ _)) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [← Functor.map_comp]
  have hcast : (presheafToSheaf J (Type w)).map
        (eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (add_comm d e))) =
      eqToHom (congrArg (symmetricPowerSheaf J F) (add_comm d e)) :=
    eqToHom_map _ _
  rw [concat, concat, reassoc_of% hswap, ← Functor.map_comp, h, Functor.map_comp, hcast,
    Category.assoc]

/-- The empty tuple is a right unit of concatenation. -/
@[simp]
theorem concat_zero : concat J F d 0 = fst _ _ := by
  have h : symFunctor.append F d 0 = fst (F ⋙ symFunctor d) (F ⋙ symFunctor 0) := by
    ext X ⟨s, t⟩
    -- `change`: the values of the functors are types of unordered tuples only by unfolding.
    change s.append t = s
    obtain rfl := Sym.eq_nil_of_card_zero t
    exact Sym.coe_injective (add_zero _)
  rw [concat, h, CartesianMonoidalCategory.inv_prodComparison_map_fst]

/-- The empty tuple is a left unit of concatenation. -/
@[simp]
theorem zero_concat :
    concat J F 0 d =
      snd _ _ ≫ eqToHom (congrArg (symmetricPowerSheaf J F) (zero_add d).symm) := by
  have h : symFunctor.append F 0 d = snd (F ⋙ symFunctor 0) (F ⋙ symFunctor d) ≫
      eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (zero_add d).symm) := by
    ext X ⟨s, t⟩
    -- `change`: the values of the functors are types of unordered tuples only by unfolding.
    change s.append t =
      (eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (zero_add d).symm)).app X t
    refine Eq.trans ?_ (eqToHom_symFunctor_app_apply (zero_add d).symm X t).symm
    obtain rfl : s = Sym.nil := Sym.eq_nil_of_card_zero s
    exact Sym.coe_injective (zero_add _)
  have hcast : (presheafToSheaf J (Type w)).map
        (eqToHom (congrArg (fun n ↦ F ⋙ symFunctor n) (zero_add d).symm)) =
      eqToHom (congrArg (symmetricPowerSheaf J F) (zero_add d).symm) :=
    eqToHom_map _ _
  rw [concat, h, Functor.map_comp, hcast,
      CartesianMonoidalCategory.inv_prodComparison_map_snd_assoc]

end concat

end symmetricPowerSheaf

end

end TauCeti.CategoryTheory
