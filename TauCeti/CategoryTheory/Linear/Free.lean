/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.CategoryTheory.Functor.OfSequence
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Morphisms of the `R`-linearization of a thin category

For a commutative ring `R` and a category `C`, Mathlib's `CategoryTheory.Free R C` has the objects
of `C` and the formal `R`-linear combinations of morphisms of `C` as morphisms, with `C` embedded
by `CategoryTheory.Free.embedding R C`. Every morphism of `Free R C` is a linear combination of
embedded morphisms, so a property closed under linear combinations holds for every morphism once
it holds for the embedded ones (`CategoryTheory.Free.hom_induction`). A scalar multiple `r • g`
of an embedded morphism `g` vanishes only when `r = 0`
(`CategoryTheory.Free.smul_embedding_map_eq_zero_iff`), and if `C` has no morphisms `X ⟶ Y`, then
neither does `Free R C` apart from zero; for a preorder, a nonzero morphism `X ⟶ Y` thus forces
`X ≤ Y` (`CategoryTheory.Free.le_of_ne_zero`). Over a nontrivial ring, no composite of embedded
morphisms vanishes, which we record for the transitions of sequence functors and their opposites
(`CategoryTheory.Free.ofSequence_embedding_map_ne_zero`,
`CategoryTheory.Free.ofSequence_op_embedding_map_ne_zero`).

When `C` is thin, for instance a preorder, and `C` has a (unique) morphism `g : X ⟶ Y`, each
morphism `X ⟶ Y` of `Free R C` is a scalar multiple of `g`
(`CategoryTheory.Free.exists_eq_smul_embedding_map`); when `C` has no morphism `X ⟶ Y`, the
morphism group `X ⟶ Y` of `Free R C` is zero. So each morphism group is zero or a copy of `R`. In
particular the structure map `R → End X` is an isomorphism of `R`-algebras
(`CategoryTheory.Free.endAlgEquiv`), so `End X` is local when `R` is
(`CategoryTheory.Free.isLocalRing_end`), and every embedded morphism is both a monomorphism and an
epimorphism (`CategoryTheory.Free.mono_embedding_map`, `CategoryTheory.Free.epi_embedding_map`).
This description of the morphisms computes the radical of `Free k α` for a field `k` and a
preorder `α` in `TauCeti.CategoryTheory.Preadditive.Radical.Free`.

A functor from `C` to an `R`-linear category extends linearly to `Free R C`
(`CategoryTheory.Free.liftOfUniverse`), with no restriction on universe levels. Identities between
`R`-linear functors on `Free R C`, and naturality of families of morphisms between them, can be
checked on the embedded morphisms of `C` (`CategoryTheory.Free.hom_induction_on`,
`CategoryTheory.Free.naturality_of_embedding`, `CategoryTheory.Free.map_eq_conj_of_embedding`).

The *augmentation* `CategoryTheory.Free.augmentation` of a morphism of `Free R C` is the sum of
its coefficients; it is multiplicative (`CategoryTheory.Free.augmentation_comp`). For a preorder,
a morphism `a ⟶ b` of `Free R β` is recovered from its augmentation by
`CategoryTheory.Free.homOfScalar` (`CategoryTheory.Free.homOfScalar_augmentation`), which is
additive and `R`-linear in the scalar (`CategoryTheory.Free.homOfScalar_add`,
`CategoryTheory.Free.homOfScalar_smul`).
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory.Free

variable (R : Type*) [CommRing R] {C : Type u} [Category.{v} C]

section Lift

/-- The linear extension agrees with the original functor on embedded morphisms. -/
theorem lift_map_embedding_map {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D]
    (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    (lift R F).map ((embedding R C).map f) = F.map f := by
  rw [embedding_map]
  -- The hom between embedded objects reduces to a Finsupp type only after unfolding
  -- the Free category instance, so rw cannot match the endpoints of lift_map_single.
  exact (lift_map_single R F f 1).trans (one_smul R _)

universe v' u'

/-- To prove a property of the morphisms of `Free R C`, it suffices to prove it for zero and
for the embedded morphisms of `C`, and to prove that it is preserved by sums and scalar
multiples. -/
@[elab_as_elim]
theorem hom_induction_on {X Y : C}
    {P : ((embedding R C).obj X ⟶ (embedding R C).obj Y) → Prop}
    (f : (embedding R C).obj X ⟶ (embedding R C).obj Y)
    (zero : P 0) (embedding_map : ∀ f : X ⟶ Y, P ((embedding R C).map f))
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (r : R) f, P f → P (r • f)) : P f := by
  -- Morphisms of `Free R C` are finitely supported functions on morphisms of `C`.
  exact Finsupp.induction_linear (motive := P) f zero (fun f g ↦ add f g) fun f r ↦
    Finsupp.smul_single_one f r ▸ smul r _ (embedding_map f)

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]

-- Free morphisms are finitely supported functions; embedding.map f is Finsupp.single f 1.
private theorem linearCombination_map_embedding (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    Finsupp.linearCombination R F.map ((embedding R C).map f) = F.map f :=
  (Finsupp.linearCombination_single R 1 f).trans (one_smul R _)

private theorem linearCombination_map_comp (F : C ⥤ D) {X Y Z : C}
    (f : (embedding R C).obj X ⟶ (embedding R C).obj Y)
    (g : (embedding R C).obj Y ⟶ (embedding R C).obj Z) :
    Finsupp.linearCombination R F.map (f ≫ g) =
      Finsupp.linearCombination R F.map f ≫ Finsupp.linearCombination R F.map g := by
  induction f using hom_induction_on with
  | zero => simp only [Limits.zero_comp, map_zero]
  | add f f' hf hf' => simp only [Preadditive.add_comp, map_add, hf, hf']
  | smul r f hf => simp only [Linear.smul_comp, map_smul, hf]
  | embedding_map f =>
    induction g using hom_induction_on with
    | zero => simp only [Limits.comp_zero, map_zero]
    | add g g' hg hg' => simp only [Preadditive.comp_add, map_add, hg, hg']
    | smul r g hg => simp only [Linear.comp_smul, map_smul, hg]
    | embedding_map g =>
      rw [← Functor.map_comp]
      simp only [linearCombination_map_embedding]
      exact F.map_comp f g

/-- The `R`-linear extension to `Free R C` of a functor from `C` to an `R`-linear category `D`.
Unlike for Mathlib's `CategoryTheory.Free.lift`, the universe levels of `D` are not required to be
those of `C`. -/
-- The object map must compute for the statements about the action on morphisms to typecheck.
@[expose]
noncomputable def liftOfUniverse (F : C ⥤ D) : Free R C ⥤ D where
  obj X := F.obj X
  -- The hom modules of Free are definitionally the corresponding Finsupp modules.
  map {X Y} f := Finsupp.linearCombination R (F.map (X := X) (Y := Y)) f
  map_id X := by
    exact (linearCombination_map_embedding R F (X := X) (𝟙 _)).trans (F.map_id X)
  map_comp _ _ := by exact linearCombination_map_comp R F _ _

@[simp]
theorem liftOfUniverse_obj (F : C ⥤ D) (X : C) :
    (liftOfUniverse R F).obj ((embedding R C).obj X) = F.obj X := rfl

/-- The linear extension of `F` takes the values of `F` on the embedded morphisms of `C`. -/
theorem liftOfUniverse_map_embedding_map (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    (liftOfUniverse R F).map ((embedding R C).map f) = F.map f :=
  linearCombination_map_embedding R F f

/-- The linear extension sends a single supported coefficient to the corresponding multiple. -/
@[simp]
theorem liftOfUniverse_map_single (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) (r : R) :
    (liftOfUniverse R F).map (Finsupp.single f r) = r • F.map f := by
  -- The hom module of Free is the Finsupp module, and the lift is its linear combination.
  change Finsupp.linearCombination R F.map (Finsupp.single f r) = r • F.map f
  exact Finsupp.linearCombination_single R r f

/-- Restricting the linear extension to the original category recovers the functor. -/
noncomputable def embeddingLiftOfUniverseIso (F : C ⥤ D) :
    embedding R C ⋙ liftOfUniverse R F ≅ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    -- Composition evaluates componentwise, and the reflexive isomorphisms are identities.
    change (liftOfUniverse R F).map ((embedding R C).map f) ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
    rw [Category.comp_id, Category.id_comp, liftOfUniverse_map_embedding_map])

@[simp]
theorem embeddingLiftOfUniverseIso_hom_app (F : C ⥤ D) (X : C) :
    (embeddingLiftOfUniverseIso R F).hom.app X = 𝟙 (F.obj X) := (rfl)

@[simp]
theorem embeddingLiftOfUniverseIso_inv_app (F : C ⥤ D) (X : C) :
    (embeddingLiftOfUniverseIso R F).inv.app X = 𝟙 (F.obj X) := (rfl)

instance liftOfUniverse_additive (F : C ⥤ D) : (liftOfUniverse R F).Additive where
  map_add {_ _ f g} := (Finsupp.linearCombination R F.map).map_add f g

instance liftOfUniverse_linear (F : C ⥤ D) : (liftOfUniverse R F).Linear R where
  map_smul f r := (Finsupp.linearCombination R F.map).map_smul r f

variable {F G : Free R C ⥤ D} [F.Additive] [F.Linear R] [G.Additive] [G.Linear R]

/-- A family of morphisms between the values of two `R`-linear functors out of `Free R C` is natural
as soon as it is natural for the embedded morphisms of `C`. -/
theorem naturality_of_embedding
    (α : ∀ X : C, F.obj ((embedding R C).obj X) ⟶ G.obj ((embedding R C).obj X))
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map ((embedding R C).map f) ≫ α Y =
      α X ≫ G.map ((embedding R C).map f))
    {X Y : C} (f : (embedding R C).obj X ⟶ (embedding R C).obj Y) :
    F.map f ≫ α Y = α X ≫ G.map f := by
  induction f using hom_induction_on with
  | zero => simp only [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  | embedding_map f => exact h f
  | add f g hf hg => simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  | smul r f hf => simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, hf]

/-- If two `R`-linear functors out of `Free R C` are conjugate by a family of isomorphisms on the
embedded morphisms of `C`, then they are so on all morphisms. -/
theorem map_eq_conj_of_embedding
    (α : ∀ X : C, F.obj ((embedding R C).obj X) ≅ G.obj ((embedding R C).obj X))
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map ((embedding R C).map f) =
      (α X).hom ≫ G.map ((embedding R C).map f) ≫ (α Y).inv)
    {X Y : C} (f : (embedding R C).obj X ⟶ (embedding R C).obj Y) :
    F.map f = (α X).hom ≫ G.map f ≫ (α Y).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact naturality_of_embedding R (fun X ↦ (α X).hom) (fun f ↦ by simp [h f, -embedding_map]) f

/-- A linear functor extending `F` is naturally isomorphic to its linear extension. -/
noncomputable def liftOfUniverseUnique (F : C ⥤ D) (L : Free R C ⥤ D) [L.Additive] [L.Linear R]
    (α : embedding R C ⋙ L ≅ F) : L ≅ liftOfUniverse R F :=
  NatIso.ofComponents (fun X ↦ α.app X) (fun f ↦
    naturality_of_embedding R (F := L) (G := liftOfUniverse R F) (fun X ↦ (α.app X).hom)
      (fun g ↦ by
        rw [liftOfUniverse_map_embedding_map]
        exact α.hom.naturality g) f)

@[simp]
theorem liftOfUniverseUnique_hom_app (F : C ⥤ D) (L : Free R C ⥤ D) [L.Additive] [L.Linear R]
    (α : embedding R C ⋙ L ≅ F) (X : C) :
    (liftOfUniverseUnique R F L α).hom.app ((embedding R C).obj X) = α.hom.app X := (rfl)

@[simp]
theorem liftOfUniverseUnique_inv_app (F : C ⥤ D) (L : Free R C ⥤ D) [L.Additive] [L.Linear R]
    (α : embedding R C ⋙ L ≅ F) (X : C) :
    (liftOfUniverseUnique R F L α).inv.app ((embedding R C).obj X) = α.inv.app X := (rfl)

end Lift

/-- A scalar multiple of an embedded morphism of `C` vanishes in `Free R C` exactly when the scalar
is zero. -/
theorem smul_embedding_map_eq_zero_iff {X Y : C} (g : X ⟶ Y) (r : R) :
    r • (embedding R C).map g = 0 ↔ r = 0 := by
  rw [embedding_map]
  -- Morphisms of `Free R C` are finitely supported functions on morphisms of `C`.
  exact (congrArg (· = (0 : (X ⟶ Y) →₀ R)) (Finsupp.smul_single_one g r)).to_iff.trans
    Finsupp.single_eq_zero

/-- Over a nontrivial ring, the embedded morphisms of `C` are nonzero in `Free R C`. -/
theorem embedding_map_ne_zero [Nontrivial R] {X Y : C} (g : X ⟶ Y) :
    (embedding R C).map g ≠ 0 := by
  rw [← one_smul R ((embedding R C).map g)]
  exact (smul_embedding_map_eq_zero_iff R g 1).not.2 one_ne_zero

/-- Over a nontrivial ring, the transitions of the sequence functor of embedded morphisms of `C`
are nonzero in `Free R C`, being themselves embedded morphisms. -/
theorem ofSequence_embedding_map_ne_zero [Nontrivial R] {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1))
    {i j : ℕ} (φ : i ⟶ j) :
    (Functor.ofSequence fun n ↦ (embedding R C).map (f n)).map φ ≠ 0 := fun h ↦
  embedding_map_ne_zero R _ (((embedding R C).map_ofSequence_map f φ).trans h)

/-- Over a nontrivial ring, the transitions of the sequence functor in `(Free R C)ᵒᵖ` of the
opposites of embedded morphisms `X (n + 1) ⟶ X n` of `C` are nonzero. -/
theorem ofSequence_op_embedding_map_ne_zero [Nontrivial R] {X : ℕ → C}
    (f : ∀ n, X (n + 1) ⟶ X n) {i j : ℕ} (φ : i ⟶ j) :
    (Functor.ofSequence fun n ↦ ((embedding R C).map (f n)).op).map φ ≠ 0 := fun h ↦
  -- The arrows are the images under `(embedding R C).op` of the arrows `(f n).op` of `Cᵒᵖ`.
  embedding_map_ne_zero R _ <| Quiver.Hom.op_inj <|
    ((embedding R C).op.map_ofSequence_map (fun n ↦ (f n).op) φ).trans
      (h.trans (Limits.op_zero _ _).symm)

/-- If `C` has no morphisms `X ⟶ Y`, then `Free R C` has only the zero morphism `X ⟶ Y`. -/
instance subsingleton_hom_of_isEmpty {X Y : C} [IsEmpty (X ⟶ Y)] :
    Subsingleton ((embedding R C).obj X ⟶ (embedding R C).obj Y) :=
  inferInstanceAs (Subsingleton ((X ⟶ Y) →₀ R))

/-- In the linearization of a preorder, the morphisms `X ⟶ Y` vanish unless `X ≤ Y`. -/
theorem eq_zero_of_not_le {β : Type*} [Preorder β] {X Y : β} (h : ¬X ≤ Y)
    (f : (embedding R β).obj X ⟶ (embedding R β).obj Y) : f = 0 :=
  have : IsEmpty (X ⟶ Y) := ⟨fun g ↦ h g.le⟩
  Subsingleton.elim _ _

/-- A nonzero morphism `X ⟶ Y` of the linearization of a preorder forces `X ≤ Y`. -/
theorem le_of_ne_zero {β : Type*} [Preorder β] {X Y : β}
    {f : (embedding R β).obj X ⟶ (embedding R β).obj Y} (hf : f ≠ 0) : X ≤ Y :=
  not_not.1 fun h ↦ hf (eq_zero_of_not_le R h f)

variable {R} in
/-- **Induction on morphisms of `Free R C`.** A property of morphisms of `Free R C` that holds for
the embedded morphisms of `C` and is closed under `0`, `+` and scalar multiplication holds for every
morphism. -/
@[elab_as_elim]
theorem hom_induction {X Y : C} {P : ((embedding R C).obj X ⟶ (embedding R C).obj Y) → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (r : R) f, P f → P (r • f))
    (map : ∀ f : X ⟶ Y, P ((embedding R C).map f))
    (f : (embedding R C).obj X ⟶ (embedding R C).obj Y) : P f := by
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f g hf hg => exact add f g hf hg
  | single f r =>
    -- Morphisms of `Free R C` are finitely supported functions on morphisms of `C`, and
    -- `(embedding R C).map f` is `Finsupp.single f 1`.
    rw [← Finsupp.smul_single_one]
    exact smul r _ (map f)

variable [Quiver.IsThin C]

/-- **Morphisms of the linearization of a thin category.** Every morphism `X ⟶ Y` of `Free R C`
is a scalar multiple of the unique morphism `g : X ⟶ Y` of `C`. -/
theorem exists_eq_smul_embedding_map {X Y : C}
    (f : (embedding R C).obj X ⟶ (embedding R C).obj Y) (g : X ⟶ Y) :
    ∃ r : R, f = r • (embedding R C).map g := by
  let : Unique (X ⟶ Y) := uniqueOfSubsingleton g
  -- The scalar is the coefficient of `g` in the finitely supported function `f`.
  let r := DFunLike.coe (F := (X ⟶ Y) →₀ R) f g
  refine ⟨r, ?_⟩
  rw [embedding_map]
  exact (Finsupp.unique_single (α := X ⟶ Y) f).trans (Finsupp.smul_single_one g r).symm

/-- Over a field, the embedded morphism `g : X ⟶ Y` of a thin category is a scalar multiple of
every nonzero morphism `X ⟶ Y` of `Free k C`. -/
theorem exists_embedding_map_eq_smul (k : Type*) [Field k] {X Y : C}
    {f : (embedding k C).obj X ⟶ (embedding k C).obj Y} (hf : f ≠ 0) (g : X ⟶ Y) :
    ∃ r : k, (embedding k C).map g = r • f := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_embedding_map k f g
  have hr : r ≠ 0 := mt (smul_embedding_map_eq_zero_iff k g r).2 hf
  exact ⟨r⁻¹, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

/-- In the linearization of a thin category, the structure map `R → End X` is bijective: every
endomorphism is a unique scalar multiple of the identity. -/
theorem bijective_algebraMap (X : C) :
    Function.Bijective (algebraMap R (End ((embedding R C).obj X))) := by
  refine ⟨fun r s h ↦ ?_, fun f ↦ ?_⟩
  · have h' := congrArg End.asHom h
    rw [End.algebraMap_asHom, End.algebraMap_asHom, ← (embedding R C).map_id] at h'
    rw [← sub_eq_zero, ← smul_embedding_map_eq_zero_iff R (𝟙 X), sub_smul, h', sub_self]
  · obtain ⟨r, hr⟩ := exists_eq_smul_embedding_map R f.asHom (𝟙 X)
    exact ⟨r, End.ext (by rw [End.algebraMap_asHom, hr, (embedding R C).map_id])⟩

/-- In the linearization of a thin category, every embedded morphism is a monomorphism: a morphism
`W ⟶ X` is a scalar multiple `r • h` of an embedded morphism, and its composite with the embedded
`g : X ⟶ Y` is the multiple `r • (h ≫ g)`, which vanishes only when `r = 0`. -/
instance mono_embedding_map {X Y : C} (g : X ⟶ Y) : Mono ((embedding R C).map g) := by
  refine Preadditive.mono_of_cancel_zero _ fun {W} f hf ↦ ?_
  -- The objects of `Free R C` are those of `C`.
  obtain ⟨W, rfl⟩ : ∃ W' : C, (embedding R C).obj W' = W := ⟨W, rfl⟩
  by_cases hW : Nonempty (W ⟶ X)
  · obtain ⟨h⟩ := hW
    obtain ⟨r, rfl⟩ := exists_eq_smul_embedding_map R f h
    rw [Linear.smul_comp, ← Functor.map_comp, smul_embedding_map_eq_zero_iff] at hf
    rw [hf, zero_smul]
  · have : IsEmpty (W ⟶ X) := not_nonempty_iff.1 hW
    exact Subsingleton.elim _ _

/-- In the linearization of a thin category, every embedded morphism is an epimorphism. -/
instance epi_embedding_map {X Y : C} (g : X ⟶ Y) : Epi ((embedding R C).map g) := by
  refine Preadditive.epi_of_cancel_zero _ fun {Z} f hf ↦ ?_
  obtain ⟨Z, rfl⟩ : ∃ Z' : C, (embedding R C).obj Z' = Z := ⟨Z, rfl⟩
  by_cases hZ : Nonempty (Y ⟶ Z)
  · obtain ⟨h⟩ := hZ
    obtain ⟨r, rfl⟩ := exists_eq_smul_embedding_map R f h
    rw [Linear.comp_smul, ← Functor.map_comp, smul_embedding_map_eq_zero_iff] at hf
    rw [hf, zero_smul]
  · have : IsEmpty (Y ⟶ Z) := not_nonempty_iff.1 hZ
    exact Subsingleton.elim _ _

/-- **The endomorphism algebra of an object of the linearization of a thin category is the ring
of scalars**: the structure map `R → End X` is an isomorphism of `R`-algebras. -/
noncomputable def endAlgEquiv (X : C) : R ≃ₐ[R] End ((embedding R C).obj X) :=
  AlgEquiv.ofBijective (Algebra.ofId R _) (bijective_algebraMap R X)

@[simp]
theorem endAlgEquiv_apply (X : C) (r : R) : endAlgEquiv R X r = algebraMap R _ r :=
  (rfl)

/-- In the linearization of a thin category over a local ring, every object has a local
endomorphism ring, isomorphic to the ring of scalars. -/
instance isLocalRing_end [IsLocalRing R] (X : C) : IsLocalRing (End ((embedding R C).obj X)) :=
  (endAlgEquiv R X).toRingEquiv.isLocalRing

end CategoryTheory.Free

/-! ### Finitely many objects and the augmentation -/

namespace CategoryTheory.Free

variable (R : Type*) {C : Type u}

/-- The linearization of a category with finitely many objects has finitely many objects. -/
instance [Finite C] : Finite (Free R C) :=
  inferInstanceAs (Finite C)

variable [CommRing R] [Category.{v} C]

/-- The *augmentation* of a morphism of `Free R C`, a finitely supported formal combination of
morphisms of `C`, is the sum of its coefficients. It sends every embedded morphism to `1`
(`CategoryTheory.Free.augmentation_embedding_map`) and composites to products
(`CategoryTheory.Free.augmentation_comp`). -/
noncomputable def augmentation {X Y : Free R C} : (X ⟶ Y) →ₗ[R] R :=
  -- The morphisms `X ⟶ Y` of `Free R C` are by definition the finitely supported functions
  -- `(X ⟶ Y) →₀ R` on the morphisms of `C`.
  Finsupp.linearCombination R fun _ ↦ (1 : R)

theorem augmentation_embedding_map {X Y : C} (g : X ⟶ Y) :
    augmentation R ((embedding R C).map g) = 1 := by
  rw [augmentation, embedding_map]
  exact (Finsupp.linearCombination_single R 1 g).trans (one_smul R 1)

/-- The augmentation of the morphism of `Free R C` with the single coefficient `r` is `r`. -/
@[simp]
theorem augmentation_single {X Y : C} (g : X ⟶ Y) (r : R) :
    augmentation R (Finsupp.single g r : (embedding R C).obj X ⟶ (embedding R C).obj Y) = r := by
  rw [augmentation]
  exact (Finsupp.linearCombination_single R r g).trans (mul_one r)

@[simp]
theorem augmentation_id (X : Free R C) : augmentation R (𝟙 X) = 1 :=
  -- The identity of `X` in `Free R C` is the embedded identity of `X` in `C`.
  augmentation_embedding_map R (@CategoryStruct.id C _ X)

/-- The augmentation is multiplicative: the coefficient sum of a composite is the product of the
coefficient sums. -/
@[simp]
theorem augmentation_comp {X Y Z : Free R C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    augmentation R (f ≫ g) = augmentation R f * augmentation R g := by
  -- Both sides are additive in `f` and `g`, so it suffices to treat single coefficients, where
  -- `Free.single_comp_single` computes the composite.
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [Preadditive.add_comp, map_add, map_add, h₁, h₂, add_mul]
  | single f' r =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [Preadditive.comp_add, map_add, map_add, h₁, h₂, mul_add]
    | single g' s =>
      exact (congrArg (augmentation R) (single_comp_single R C f' g' r s)).trans <|
        (augmentation_single R (f' ≫ g') (r * s)).trans <|
          congrArg₂ (· * ·) (augmentation_single R f' r).symm (augmentation_single R g' s).symm

/-! ### Morphisms of the linearization of a preorder from scalars -/

variable {β : Type*} [Preorder β]

/-- The morphism `a ⟶ b` of `Free R β` with augmentation `c`, for `a ≤ b`, and `0` otherwise.
Every morphism `a ⟶ b` arises this way from its augmentation
(`CategoryTheory.Free.homOfScalar_augmentation`). -/
noncomputable def homOfScalar (a b : β) (c : R) :
    (embedding R β).obj a ⟶ (embedding R β).obj b :=
  open Classical in
  if h : a ≤ b then c • (embedding R β).map (homOfLE h) else 0

theorem homOfScalar_of_le {a b : β} (h : a ≤ b) (c : R) :
    homOfScalar R a b c = c • (embedding R β).map (homOfLE h) :=
  dite_eq_left h

@[simp]
theorem homOfScalar_of_not_le {a b : β} (h : ¬a ≤ b) (c : R) : homOfScalar R a b c = 0 :=
  eq_zero_of_not_le R h _

@[simp]
theorem homOfScalar_zero (a b : β) : homOfScalar R a b 0 = 0 := by
  by_cases h : a ≤ b
  · rw [homOfScalar_of_le R h, zero_smul]
  · exact homOfScalar_of_not_le R h 0

theorem homOfScalar_add (a b : β) (c d : R) :
    homOfScalar R a b (c + d) = homOfScalar R a b c + homOfScalar R a b d := by
  by_cases h : a ≤ b
  · rw [homOfScalar_of_le R h, homOfScalar_of_le R h, homOfScalar_of_le R h, add_smul]
  · rw [homOfScalar_of_not_le R h, homOfScalar_of_not_le R h, homOfScalar_of_not_le R h, add_zero]

theorem homOfScalar_smul (a b : β) (r c : R) :
    homOfScalar R a b (r • c) = r • homOfScalar R a b c := by
  by_cases h : a ≤ b
  · rw [homOfScalar_of_le R h, homOfScalar_of_le R h, smul_assoc]
  · rw [homOfScalar_of_not_le R h, homOfScalar_of_not_le R h, smul_zero]

@[simp]
theorem augmentation_homOfScalar {a b : β} (h : a ≤ b) (c : R) :
    augmentation R (homOfScalar R a b c) = c := by
  rw [homOfScalar_of_le R h, map_smul, augmentation_embedding_map, smul_eq_mul, mul_one]

/-- A morphism `a ⟶ b` of `Free R β` is determined by its augmentation. -/
@[simp]
theorem homOfScalar_augmentation (a b : β) (f : (embedding R β).obj a ⟶ (embedding R β).obj b) :
    homOfScalar R a b (augmentation R f) = f := by
  by_cases h : a ≤ b
  · rw [homOfScalar_of_le R h]
    obtain ⟨r, rfl⟩ := exists_eq_smul_embedding_map R f (homOfLE h)
    rw [map_smul, augmentation_embedding_map, smul_eq_mul, mul_one]
  · rw [homOfScalar_of_not_le R h, eq_zero_of_not_le R h f]

end CategoryTheory.Free
