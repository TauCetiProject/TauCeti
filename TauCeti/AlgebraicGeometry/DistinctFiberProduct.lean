/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import TauCeti.AlgebraicGeometry.EqualizerCarrier
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.SectionTupleScheme

/-!
# Schemes of ordered tuples of distinct branches

Given a separated morphism `ν : Y ⟶ X` and a finite index type `J`,
`TauCeti.AlgebraicGeometry.distinctFiberProduct ν J` is the open subscheme of
`sectionTupleScheme ν J = Y ×_X ⋯ ×_X Y` obtained by removing all partial diagonals `Δ_{i, j}`
(`i ≠ j`), constructing `\tilde{D}_m` (Deligne, *Théorie de Hodge II*, (3.1.4)) for `J = Fin m`.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

section DistinctLocus

variable {X Y : Scheme.{u}} (ν : Y ⟶ X) (J : Type) [Fintype J]

/-- Projection of `sectionTupleScheme ν J` onto the `(i, j)` pair of factors in `Y ×_X Y`. -/
noncomputable def sectionTuplePair (i j : J) : sectionTupleScheme ν J ⟶ pullback ν ν :=
  pullback.lift (WidePullback.π _ i) (WidePullback.π _ j) (by simp [WidePullback.π_arrow])

@[reassoc (attr := simp)]
theorem sectionTuplePair_fst (i j : J) :
    sectionTuplePair ν J i j ≫ pullback.fst ν ν = WidePullback.π _ i := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sectionTuplePair_snd (i j : J) :
    sectionTuplePair ν J i j ≫ pullback.snd ν ν = WidePullback.π _ j := pullback.lift_snd _ _ _

/-- The `(i, j)`-partial diagonal in `sectionTupleScheme ν J`. -/
noncomputable def partialDiagonalSet (i j : J) : Set (sectionTupleScheme ν J) :=
  sectionTuplePair ν J i j ⁻¹' Set.range (pullback.diagonal ν)

@[simp]
theorem mem_partialDiagonalSet_iff (i j : J) (x : sectionTupleScheme ν J) :
    x ∈ partialDiagonalSet ν J i j ↔
      sectionTuplePair ν J i j x ∈ Set.range (pullback.diagonal ν) := Iff.rfl

/-- Each partial diagonal is closed when `ν` is separated. -/
theorem isClosed_partialDiagonalSet [IsSeparated ν] (i j : J) :
    IsClosed (partialDiagonalSet ν J i j) :=
  (pullback.diagonal ν).isClosedEmbedding.isClosed_range.preimage
    (sectionTuplePair ν J i j).continuous

/-- Each partial diagonal is open when the diagonal of `ν` is an open immersion. -/
theorem isOpen_partialDiagonalSet [IsOpenImmersion (pullback.diagonal ν)] (i j : J) :
    IsOpen (partialDiagonalSet ν J i j) :=
  (pullback.diagonal ν).isOpenEmbedding.isOpen_range.preimage
    (sectionTuplePair ν J i j).continuous

variable [IsSeparated ν]

/-- The open locus in `sectionTupleScheme ν J` avoiding all partial diagonals `i ≠ j`. -/
noncomputable def distinctLocus : (sectionTupleScheme ν J).Opens where
  carrier := ⋂ (i : J) (j : J) (_ : i ≠ j), (partialDiagonalSet ν J i j)ᶜ
  is_open' := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ (isClosed_partialDiagonalSet ν J i j).isOpen_compl

@[simp]
theorem mem_distinctLocus_iff (x : sectionTupleScheme ν J) :
    x ∈ distinctLocus ν J ↔ ∀ i j : J, i ≠ j → x ∉ partialDiagonalSet ν J i j := by
  simp [distinctLocus]

/-- When `ν` has an open diagonal, `distinctLocus ν J` is closed in `sectionTupleScheme ν J`. -/
theorem isClosed_distinctLocus [IsOpenImmersion (pullback.diagonal ν)] :
    IsClosed (distinctLocus ν J : Set (sectionTupleScheme ν J)) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    (isOpen_partialDiagonalSet ν J _ _).isClosed_compl

/-- **The scheme of ordered `J`-tuples of distinct branches** over `ν : Y ⟶ X`. -/
noncomputable abbrev distinctFiberProduct : Scheme.{u} := (distinctLocus ν J).toScheme

/-- The canonical open immersion `distinctFiberProduct ν J ⟶ sectionTupleScheme ν J`. -/
noncomputable abbrev distinctFiberProductToTuple :
    distinctFiberProduct ν J ⟶ sectionTupleScheme ν J := (distinctLocus ν J).ι

instance : IsOpenImmersion (distinctFiberProductToTuple ν J) :=
  inferInstanceAs (IsOpenImmersion (distinctLocus ν J).ι)

instance [IsOpenImmersion (pullback.diagonal ν)] :
    IsClosedImmersion (distinctFiberProductToTuple ν J) :=
  (distinctLocus ν J).isClosedImmersion_ι_iff.mpr (isClosed_distinctLocus ν J)

theorem toTuple_mem_distinctLocus (x : distinctFiberProduct ν J) :
    distinctFiberProductToTuple ν J x ∈ distinctLocus ν J := by
  rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩

/-- The structure morphism `distinctFiberProduct ν J ⟶ X`. -/
noncomputable def distinctFiberProductBase : distinctFiberProduct ν J ⟶ X :=
  distinctFiberProductToTuple ν J ≫ WidePullback.base _

/-- The `j`-th projection `distinctFiberProduct ν J ⟶ Y`. -/
noncomputable def distinctFiberProductπ (j : J) : distinctFiberProduct ν J ⟶ Y :=
  distinctFiberProductToTuple ν J ≫ WidePullback.π _ j

@[reassoc (attr := simp)]
theorem distinctFiberProductπ_comp (j : J) :
    distinctFiberProductπ ν J j ≫ ν = distinctFiberProductBase ν J := by
  simp [distinctFiberProductπ, distinctFiberProductBase, WidePullback.π_arrow]

/-- Two morphisms into `distinctFiberProduct ν J` agree if they agree on the base and factors. -/
@[ext]
theorem distinctFiberProduct.hom_ext {T : Scheme.{u}} {f g : T ⟶ distinctFiberProduct ν J}
    (hb : f ≫ distinctFiberProductBase ν J = g ≫ distinctFiberProductBase ν J)
    (hπ : ∀ j : J, f ≫ distinctFiberProductπ ν J j = g ≫ distinctFiberProductπ ν J j) :
    f = g := by
  rw [← cancel_mono (distinctFiberProductToTuple ν J)]
  exact WidePullback.hom_ext _ _ _ (fun j ↦ by simpa [distinctFiberProductπ] using hπ j)
    (by simpa [distinctFiberProductBase] using hb)

section Lift

variable {T : Scheme.{u}} (b : T ⟶ X) (y : J → (T ⟶ Y)) (hb : ∀ j : J, y j ≫ ν = b)
  (hsep : Set.range (WidePullback.lift b y hb) ⊆ (distinctLocus ν J : Set _))

/-- Lift a `T`-point of `sectionTupleScheme ν J` landing in `distinctLocus ν J`. -/
noncomputable def distinctFiberProduct.lift : T ⟶ distinctFiberProduct ν J :=
  IsOpenImmersion.lift (distinctLocus ν J).ι (WidePullback.lift b y hb)
    ((distinctLocus ν J).range_ι.symm ▸ hsep)

@[reassoc (attr := simp)]
theorem distinctFiberProduct.lift_toTuple :
    distinctFiberProduct.lift ν J b y hb hsep ≫ distinctFiberProductToTuple ν J =
      WidePullback.lift b y hb := IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem distinctFiberProduct.lift_base :
    distinctFiberProduct.lift ν J b y hb hsep ≫ distinctFiberProductBase ν J = b := by
  rw [distinctFiberProductBase, ← Category.assoc, lift_toTuple, WidePullback.lift_base]

@[reassoc (attr := simp)]
theorem distinctFiberProduct.lift_π (j : J) :
    distinctFiberProduct.lift ν J b y hb hsep ≫ distinctFiberProductπ ν J j = y j := by
  rw [distinctFiberProductπ, ← Category.assoc, lift_toTuple, WidePullback.lift_π]

end Lift

/-- A morphism into `distinctFiberProduct ν J` equalizing distinct coordinates has empty source. -/
theorem isEmpty_of_comp_distinctFiberProductπ_eq {T : Scheme.{u}}
    (f : T ⟶ distinctFiberProduct ν J) {i j : J} (hij : i ≠ j)
    (heq : f ≫ distinctFiberProductπ ν J i = f ≫ distinctFiberProductπ ν J j) : IsEmpty T := by
  refine ⟨fun t ↦ (mem_distinctLocus_iff ν J _).mp (toTuple_mem_distinctLocus ν J (f t)) i j hij
    ⟨(f ≫ distinctFiberProductπ ν J i) t, ?_⟩⟩
  have hfac : f ≫ distinctFiberProductToTuple ν J ≫ sectionTuplePair ν J i j =
      f ≫ distinctFiberProductπ ν J i ≫ pullback.diagonal ν := by
    ext <;> [simp [distinctFiberProductπ]; simpa [distinctFiberProductπ] using heq.symm]
  simpa [Scheme.Hom.comp_apply] using (congrArg (fun k ↦ k t) hfac).symm

/-- For an empty index type, `distinctFiberProduct ν J` is isomorphic to the base `X`. -/
noncomputable def distinctFiberProductEmptyIso [IsEmpty J] : distinctFiberProduct ν J ≅ X where
  hom := distinctFiberProductBase ν J
  inv := distinctFiberProduct.lift ν J (𝟙 X) (fun j ↦ IsEmpty.elim ‹_› j)
    (fun j ↦ IsEmpty.elim ‹_› j)
    (by rintro _ ⟨_, rfl⟩; rw [SetLike.mem_coe, mem_distinctLocus_iff]; exact IsEmpty.elim ‹_›)
  hom_inv_id := by
    ext1 <;> [simp [distinctFiberProduct.lift, distinctFiberProductBase];
      exact (IsEmpty.false ‹J›).elim]
  inv_hom_id := by simp [distinctFiberProduct.lift, distinctFiberProductBase]

@[simp]
theorem distinctFiberProductEmptyIso_hom [IsEmpty J] :
    (distinctFiberProductEmptyIso ν J).hom = distinctFiberProductBase ν J := by
  simp [distinctFiberProductEmptyIso]

/-- For a singleton index type, `distinctFiberProduct ν J` is isomorphic to `Y`. -/
noncomputable def distinctFiberProductUniqueIso [Unique J] : distinctFiberProduct ν J ≅ Y where
  hom := distinctFiberProductπ ν J default
  inv := distinctFiberProduct.lift ν J ν (fun _ ↦ 𝟙 Y) (fun _ ↦ Category.id_comp ν) (by
    rintro _ ⟨_, rfl⟩; rw [SetLike.mem_coe, mem_distinctLocus_iff]
    exact fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  hom_inv_id := by
    ext1
    · simp [distinctFiberProduct.lift, distinctFiberProductBase]
    · rename_i j; rw [Subsingleton.elim j default]
      simp [distinctFiberProduct.lift, distinctFiberProductπ]
  inv_hom_id := by simp [distinctFiberProduct.lift, distinctFiberProductπ]

@[simp]
theorem distinctFiberProductUniqueIso_hom [Unique J] :
    (distinctFiberProductUniqueIso ν J).hom = distinctFiberProductπ ν J default := by
  simp [distinctFiberProductUniqueIso]

@[reassoc (attr := simp)]
theorem distinctFiberProductUniqueIso_inv_base [Unique J] :
    (distinctFiberProductUniqueIso ν J).inv ≫ distinctFiberProductBase ν J = ν := by
  simp [distinctFiberProductUniqueIso, distinctFiberProduct.lift, distinctFiberProductBase]

/-- If `Y` is empty and `J` is nonempty, `distinctFiberProduct ν J` is empty. -/
theorem isEmpty_distinctFiberProduct_of_isEmpty [IsEmpty Y] [Nonempty J] :
    IsEmpty (distinctFiberProduct ν J) :=
  Function.isEmpty (distinctFiberProductπ ν J (Classical.arbitrary J))

end DistinctLocus

section Functoriality

variable {X Y : Scheme.{u}} (ν : Y ⟶ X) {J J' J'' : Type} [Fintype J] [Fintype J'] [Fintype J'']

/-- Contravariant map on `sectionTupleScheme ν` induced by `f : J' → J`. -/
noncomputable def sectionTupleMapOfFun (f : J' → J) :
    sectionTupleScheme ν J ⟶ sectionTupleScheme ν J' :=
  WidePullback.lift (WidePullback.base _) (fun j' ↦ WidePullback.π _ (f j'))
    (fun j' ↦ WidePullback.π_arrow _ (f j'))

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_base (f : J' → J) :
    sectionTupleMapOfFun ν f ≫ WidePullback.base _ = WidePullback.base _ := by
  simp [sectionTupleMapOfFun]

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_π (f : J' → J) (j' : J') :
    sectionTupleMapOfFun ν f ≫ WidePullback.π _ j' = WidePullback.π _ (f j') := by
  simp [sectionTupleMapOfFun]

@[simp]
theorem sectionTupleMapOfFun_id :
    sectionTupleMapOfFun ν (id : J → J) = 𝟙 (sectionTupleScheme ν J) := by ext <;> simp

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_comp (f : J' → J) (g : J'' → J') :
    sectionTupleMapOfFun ν f ≫ sectionTupleMapOfFun ν g = sectionTupleMapOfFun ν (f ∘ g) := by
  ext <;> simp

section Separated

variable [IsSeparated ν]

/-- Forgetting branches along an injection `e : J' ↪ J`. -/
noncomputable def distinctFiberProductMap (e : J' ↪ J) :
    distinctFiberProduct ν J ⟶ distinctFiberProduct ν J' :=
  IsOpenImmersion.lift (distinctLocus ν J').ι
    (distinctFiberProductToTuple ν J ≫ sectionTupleMapOfFun ν e) (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, mem_distinctLocus_iff]; intro i j hij hmem
      rw [mem_partialDiagonalSet_iff] at hmem
      have hcomp : sectionTupleMapOfFun ν e ≫ sectionTuplePair ν J' i j =
          sectionTuplePair ν J (e i) (e j) := by ext <;> simp
      have hpt : sectionTuplePair ν J' i j
          ((distinctFiberProductToTuple ν J ≫ sectionTupleMapOfFun ν e) x) =
          sectionTuplePair ν J (e i) (e j) (distinctFiberProductToTuple ν J x) := by
        rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcomp]
      rw [hpt] at hmem; exact (mem_distinctLocus_iff ν J _).mp (toTuple_mem_distinctLocus ν J x)
        (e i) (e j) (e.injective.ne hij) hmem)

@[reassoc (attr := simp)]
theorem distinctFiberProductMap_toTuple (e : J' ↪ J) :
    distinctFiberProductMap ν e ≫ distinctFiberProductToTuple ν J' =
      distinctFiberProductToTuple ν J ≫ sectionTupleMapOfFun ν e :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem distinctFiberProductMap_base (e : J' ↪ J) :
    distinctFiberProductMap ν e ≫ distinctFiberProductBase ν J' =
      distinctFiberProductBase ν J := by
  rw [distinctFiberProductBase, ← Category.assoc, distinctFiberProductMap_toTuple, Category.assoc]
  simp [distinctFiberProductBase]

@[reassoc (attr := simp)]
theorem distinctFiberProductMap_π (e : J' ↪ J) (j' : J') :
    distinctFiberProductMap ν e ≫ distinctFiberProductπ ν J' j' =
      distinctFiberProductπ ν J (e j') := by
  rw [distinctFiberProductπ, ← Category.assoc, distinctFiberProductMap_toTuple, Category.assoc]
  simp [distinctFiberProductπ]

@[simp]
theorem distinctFiberProductMap_id :
    distinctFiberProductMap ν (Function.Embedding.refl J) = 𝟙 (distinctFiberProduct ν J) := by
  ext <;> simp

@[reassoc (attr := simp)]
theorem distinctFiberProductMap_comp (e : J' ↪ J) (e' : J'' ↪ J') :
    distinctFiberProductMap ν e ≫ distinctFiberProductMap ν e' =
      distinctFiberProductMap ν (e'.trans e) := by ext1 <;> simp

/-- The automorphism of `distinctFiberProduct ν J` associated to `σ : Equiv.Perm J`. -/
noncomputable def distinctFiberProductPermIso (J : Type) [Fintype J] (σ : Equiv.Perm J) :
    distinctFiberProduct ν J ≅ distinctFiberProduct ν J where
  hom := distinctFiberProductMap ν σ.symm.toEmbedding
  inv := distinctFiberProductMap ν σ.toEmbedding
  hom_inv_id := by
    rw [distinctFiberProductMap_comp]; convert distinctFiberProductMap_id ν; ext; simp
  inv_hom_id := by
    rw [distinctFiberProductMap_comp]; convert distinctFiberProductMap_id ν; ext; simp

@[reassoc (attr := simp)]
theorem distinctFiberProductPermIso_hom_base (J : Type) [Fintype J] (σ : Equiv.Perm J) :
    (distinctFiberProductPermIso ν J σ).hom ≫ distinctFiberProductBase ν J =
      distinctFiberProductBase ν J := by simp [distinctFiberProductPermIso]

@[reassoc (attr := simp)]
theorem distinctFiberProductPermIso_hom_π (J : Type) [Fintype J] (σ : Equiv.Perm J) (j : J) :
    (distinctFiberProductPermIso ν J σ).hom ≫ distinctFiberProductπ ν J j =
      distinctFiberProductπ ν J (σ.symm j) := by simp [distinctFiberProductPermIso]

/-- Non-identity permutations have empty equalizer with the identity on `distinctFiberProduct`. -/
theorem isEmpty_equalizer_distinctFiberProductPermIso {σ : Equiv.Perm J} (hσ : σ ≠ 1) :
    IsEmpty ↑(equalizer (distinctFiberProductPermIso ν J σ).hom
      (𝟙 (distinctFiberProduct ν J))) := by
  obtain ⟨j, hj⟩ : ∃ j : J, σ.symm j ≠ j := by
    by_contra h; push Not at h; exact hσ (Equiv.symm_bijective.injective (Equiv.ext h))
  refine isEmpty_of_comp_distinctFiberProductπ_eq ν J
    (equalizer.ι (distinctFiberProductPermIso ν J σ).hom (𝟙 _)) hj ?_
  rw [← distinctFiberProductPermIso_hom_π, ← Category.assoc, equalizer.condition, Category.assoc,
    Category.id_comp]

/-- No `T`-point of `distinctFiberProduct ν J` with nonempty `T` is fixed by `σ ≠ 1`. -/
theorem eq_one_of_comp_distinctFiberProductPermIso_eq {T : Scheme.{u}} [Nonempty T]
    {f : T ⟶ distinctFiberProduct ν J} {σ : Equiv.Perm J}
    (h : f ≫ (distinctFiberProductPermIso ν J σ).hom = f) : σ = 1 := by
  by_contra hσ; have := isEmpty_equalizer_distinctFiberProductPermIso ν hσ
  exact (Function.isEmpty (equalizer.lift f (h.trans (Category.comp_id f).symm))).false
    (Classical.arbitrary T)

end Separated

end Functoriality

section MorphismProperties

variable {X Y : Scheme.{u}} (ν : Y ⟶ X)

/-- Adding one factor to `sectionTupleScheme ν I` gives `pullback (WidePullback.base _) ν`. -/
noncomputable def sectionTupleOptionIso (I : Type) [Fintype I] :
    sectionTupleScheme ν (Option I) ≅ pullback (WidePullback.base (fun _ : I ↦ ν)) ν where
  hom := pullback.lift (sectionTupleMapOfFun ν Option.some) (WidePullback.π _ none) (by simp)
  inv := WidePullback.lift (pullback.fst _ _ ≫ WidePullback.base _)
    (Option.rec (pullback.snd _ _) (fun i ↦ pullback.fst _ _ ≫ WidePullback.π _ i))
    (fun j ↦ by cases j with
      | none => exact pullback.condition.symm
      | some i => simp [WidePullback.π_arrow])
  hom_inv_id := by ext1 <;> [ (rename_i j; cases j <;> simp); simp ]
  inv_hom_id := by ext1 <;> [ ext1 <;> simp; simp ]

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_hom_fst (I : Type) [Fintype I] :
    (sectionTupleOptionIso ν I).hom ≫ pullback.fst _ ν = sectionTupleMapOfFun ν Option.some :=
  pullback.lift_fst _ _ _

private theorem sectionTupleMapOfEmbedding_subtype_ne (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (hν : P ν)
    {J : Type} [Fintype J] [DecidableEq J] (j₀ : J) :
    P (sectionTupleMapOfFun ν (Function.Embedding.subtype (fun j : J ↦ j ≠ j₀))) := by
  let J'' := {j : J // j ≠ j₀}
  let eqv : Option J'' ≃ J :=
    { toFun := Option.rec j₀ Subtype.val
      invFun := fun j ↦ if h : j = j₀ then none else some ⟨j, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.property]
      right_inv := fun j ↦ by by_cases h : j = j₀ <;> simp [h] }
  let iso : sectionTupleScheme ν J ≅ sectionTupleScheme ν (Option J'') :=
    { hom := sectionTupleMapOfFun ν eqv, inv := sectionTupleMapOfFun ν eqv.symm
      hom_inv_id := by rw [sectionTupleMapOfFun_comp]; convert sectionTupleMapOfFun_id ν; ext; simp
      inv_hom_id := by
        rw [sectionTupleMapOfFun_comp]; convert sectionTupleMapOfFun_id ν; ext; simp }
  -- `eqv ∘ Option.some = Subtype.val` holds definitionally on `Option J''`.
  have heq : sectionTupleMapOfFun ν (Function.Embedding.subtype (fun j : J ↦ j ≠ j₀)) =
      iso.hom ≫ (sectionTupleOptionIso ν J'').hom ≫ pullback.fst _ ν := by
    rw [sectionTupleOptionIso_hom_fst]; exact (sectionTupleMapOfFun_comp ν eqv Option.some).symm
  rw [heq]; have : IsIso iso.hom := ⟨iso.inv, iso.hom_inv_id, iso.inv_hom_id⟩
  exact P.comp_mem _ _ (P.of_isIso iso.hom) (P.comp_mem _ _ (P.of_isIso _) (P.pullback_fst _ ν hν))

/-- Any multiplicative morphism property stable under base change passes from `ν` to every
forgetful map `sectionTupleMapOfFun ν e` along an injection `e : J' ↪ J`. -/
theorem morphismProperty_sectionTupleMapOfEmbedding (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (hν : P ν) :
    ∀ {n : ℕ} {J J' : Type} [Fintype J] [Fintype J'] (e : J' ↪ J),
      Fintype.card J - Fintype.card J' = n → P (sectionTupleMapOfFun ν e)
  | 0, J, J', _, _, e, hn => by
    let eqv := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, le_antisymm (Fintype.card_le_of_injective e e.injective)
        (Nat.sub_eq_zero_iff_le.mp hn)⟩)
    have : IsIso (sectionTupleMapOfFun ν e) := ⟨sectionTupleMapOfFun ν eqv.symm, by
      rw [sectionTupleMapOfFun_comp]; convert sectionTupleMapOfFun_id ν
      ext j; exact Equiv.ofBijective_apply_symm_apply _ _ _, by
      rw [sectionTupleMapOfFun_comp]; convert sectionTupleMapOfFun_id ν
      ext j'; exact Equiv.ofBijective_symm_apply_apply _ _ _⟩
    exact P.of_isIso _
  | n + 1, J, J', _, _, e, hn => by
    have : DecidableEq J := Classical.decEq J
    have hlt : Fintype.card J' < Fintype.card J := by omega
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, j₀ ∉ Set.range e := by
      by_contra h; push Not at h
      exact absurd (Fintype.card_le_of_surjective e fun j ↦ h j) (not_le_of_gt hlt)
    let e₁ : J' ↪ {j : J // j ≠ j₀} := ⟨fun j' ↦ ⟨e j', fun h ↦ hj₀ ⟨j', h⟩⟩,
      fun a b h ↦ e.injective (congrArg Subtype.val h)⟩
    have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
    have hcardJ'' : Fintype.card {j : J // j ≠ j₀} = Fintype.card J - 1 := by
      simp [Fintype.card_subtype_compl]
    have hP₁ := morphismProperty_sectionTupleMapOfEmbedding P hν (n := n) e₁ (by omega)
    have he : e = e₁.trans (Function.Embedding.subtype _) := rfl
    rw [he, Function.Embedding.coe_trans, ← sectionTupleMapOfFun_comp]
    exact P.comp_mem _ _ (sectionTupleMapOfEmbedding_subtype_ne ν P hν j₀) hP₁

instance [IsSeparated ν] [IsFinite ν] [Unramified ν] {J J' : Type} [Fintype J] [Fintype J']
    (e : J' ↪ J) : IsFinite (distinctFiberProductMap ν e) := by
  have := morphismProperty_sectionTupleMapOfEmbedding ν @IsFinite inferInstance e rfl
  have : IsFinite (distinctFiberProductMap ν e ≫ distinctFiberProductToTuple ν J') :=
    distinctFiberProductMap_toTuple ν e ▸ inferInstance
  exact IsFinite.of_comp _ (distinctFiberProductToTuple ν J')

instance [IsSeparated ν] [Unramified ν] {J J' : Type} [Fintype J] [Fintype J'] (e : J' ↪ J) :
    Unramified (distinctFiberProductMap ν e) := by
  have := morphismProperty_sectionTupleMapOfEmbedding ν @Unramified inferInstance e rfl
  have : Unramified (distinctFiberProductMap ν e ≫ distinctFiberProductToTuple ν J') :=
    distinctFiberProductMap_toTuple ν e ▸ inferInstance
  exact Unramified.of_comp _ (distinctFiberProductToTuple ν J')

instance [IsSeparated ν] [IsFinite ν] [Unramified ν] (J : Type) [Fintype J] :
    IsFinite (distinctFiberProductBase ν J) := by
  let e : Empty ↪ J := ⟨isEmptyElim, fun a ↦ a.elim⟩
  rw [← (by simp : distinctFiberProductMap ν e ≫ (distinctFiberProductEmptyIso ν Empty).hom =
    distinctFiberProductBase ν J)]; infer_instance

instance [IsSeparated ν] [Unramified ν] (J : Type) [Fintype J] :
    Unramified (distinctFiberProductBase ν J) := by
  let e : Empty ↪ J := ⟨isEmptyElim, fun a ↦ a.elim⟩
  rw [← (by simp : distinctFiberProductMap ν e ≫ (distinctFiberProductEmptyIso ν Empty).hom =
    distinctFiberProductBase ν J)]; infer_instance

end MorphismProperties

section SigmaDecomposition

variable {X : Scheme.{u}} {ι : Type u} (D : ι → Scheme.{u}) (f : ∀ a : ι, D a ⟶ X)

private noncomputable abbrev desc : (∐ D) ⟶ X := Sigma.desc f

private noncomputable def sigmaPairMap (a b : ι) :
    pullback (f a) (f b) ⟶ pullback (desc D f) (desc D f) :=
  pullback.map (f a) (f b) (desc D f) (desc D f) (Sigma.ι D a) (Sigma.ι D b) (𝟙 X)
    (by simp [desc]) (by simp [desc])

private instance (a b : ι) : IsOpenImmersion (sigmaPairMap D f a b) :=
  Scheme.pullback_map_isOpenImmersion (f a) (f b) (desc D f) (desc D f)
    (Sigma.ι D a) (Sigma.ι D b) (𝟙 X) (by simp [desc]) (by simp [desc])

private theorem disjoint_opensRange_sigmaPairMap {a b a' b' : ι} (h : (a, b) ≠ (a', b')) :
    Disjoint (sigmaPairMap D f a b).opensRange (sigmaPairMap D f a' b').opensRange := by
  intro U hU hU' z hz; obtain ⟨_, hz₁⟩ := hU hz; obtain ⟨_, hz₂⟩ := hU' hz
  by_cases ha : a = a'
  · have hb : b ≠ b' := fun hb' ↦ h (Prod.ext ha hb')
    have heq := congrArg (pullback.snd (desc D f) (desc D f)) (hz₁.trans hz₂.symm)
    simp only [sigmaPairMap, ← Scheme.Hom.comp_apply, pullback.lift_snd] at heq
    exact (disjoint_opensRange_sigmaι D b b' hb).le_bot ⟨⟨_, rfl⟩, ⟨_, heq.symm⟩⟩
  · have heq := congrArg (pullback.fst (desc D f) (desc D f)) (hz₁.trans hz₂.symm)
    simp only [sigmaPairMap, ← Scheme.Hom.comp_apply, pullback.lift_fst] at heq
    exact (disjoint_opensRange_sigmaι D a a' ha).le_bot ⟨⟨_, rfl⟩, ⟨_, heq.symm⟩⟩

private theorem mem_range_sigmaPairMap_of_eq (z : ↑(pullback (desc D f) (desc D f)))
    {a b : ι} {x : D a} {y : D b} (hx : (pullback.fst (desc D f) (desc D f)) z = Sigma.ι D a x)
    (hy : (pullback.snd (desc D f) (desc D f)) z = Sigma.ι D b y) :
    z ∈ Set.range (sigmaPairMap D f a b) := by
  rw [sigmaPairMap, Scheme.Pullback.range_map]; exact ⟨⟨x, hx.symm⟩, ⟨y, hy.symm⟩⟩

private theorem diag_comp_sigmaPairMap (a : ι) :
    pullback.diagonal (f a) ≫ sigmaPairMap D f a a =
      Sigma.ι D a ≫ pullback.diagonal (desc D f) := by ext <;> simp [sigmaPairMap]

private noncomputable def sigmaPairDiagOpen : (pullback (desc D f) (desc D f)).Opens :=
  ⨆ a : ι, (sigmaPairMap D f a a).opensRange

private theorem isClosed_sigmaPairDiagOpen :
    IsClosed (sigmaPairDiagOpen D f : Set ↑(pullback (desc D f) (desc D f))) := by
  have hcompl : (sigmaPairDiagOpen D f : Set ↑(pullback (desc D f) (desc D f)))ᶜ =
      ⋃ (a : ι) (b : ι) (_ : a ≠ b), Set.range (sigmaPairMap D f a b) := by
    ext z; refine ⟨fun hz ↦ ?_, fun hz hmem ↦ ?_⟩
    · obtain ⟨⟨a, x⟩, hx⟩ := (sigmaMk D).surjective ((pullback.fst (desc D f) (desc D f)) z)
      obtain ⟨⟨b, y⟩, hy⟩ := (sigmaMk D).surjective ((pullback.snd (desc D f) (desc D f)) z)
      rw [sigmaMk_mk] at hx hy; have hz' := mem_range_sigmaPairMap_of_eq D f z hx.symm hy.symm
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr
        ⟨fun h ↦ hz (Opens.mem_iSup.mpr ⟨a, h ▸ hz'⟩), hz'⟩⟩⟩
    · obtain ⟨a, b, hab, hz'⟩ := by simpa only [Set.mem_iUnion] using hz
      obtain ⟨c, hc⟩ := Opens.mem_iSup.mp hmem
      exact (disjoint_opensRange_sigmaPairMap D f (fun h ↦
        hab ((Prod.ext_iff.mp h).1.symm.trans (Prod.ext_iff.mp h).2))).le_bot ⟨hc, hz'⟩
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦
    (sigmaPairMap D f a b).isOpenEmbedding.isOpen_range

section Monomorphisms

variable [∀ a : ι, Mono (f a)]

private noncomputable def sigmaDiagSummand (a : ι) : D a ⟶ (sigmaPairDiagOpen D f).toScheme :=
  pullback.diagonal (f a) ≫ IsOpenImmersion.lift (sigmaPairDiagOpen D f).ι (sigmaPairMap D f a a)
    (by rw [Scheme.Opens.range_ι]; exact le_iSup (fun b ↦ (sigmaPairMap D f b b).opensRange) a)

private instance (a : ι) : IsOpenImmersion (sigmaDiagSummand D f a) := IsOpenImmersion.comp _ _

omit [∀ a : ι, Mono (f a)] in
private theorem sigmaDiagSummand_comp (a : ι) : sigmaDiagSummand D f a ≫
    (sigmaPairDiagOpen D f).ι = pullback.diagonal (f a) ≫ sigmaPairMap D f a a := by
  simp [sigmaDiagSummand]

private theorem isIso_sigmaDesc_sigmaDiagSummand : IsIso (Sigma.desc (sigmaDiagSummand D f)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun a ↦ Set.range (sigmaDiagSummand D f a)) := by
    intro a b hab; refine Set.disjoint_left.mpr fun z ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
    have hzx : (sigmaDiagSummand D f a ≫ (sigmaPairDiagOpen D f).ι) x =
        (sigmaDiagSummand D f b ≫ (sigmaPairDiagOpen D f).ι) y := by
      simp only [Scheme.Hom.comp_apply, hx, hy]
    rw [sigmaDiagSummand_comp, sigmaDiagSummand_comp] at hzx
    exact (disjoint_opensRange_sigmaPairMap D f (by simp [hab])).le_bot ⟨⟨_, rfl⟩, ⟨_, hzx.symm⟩⟩
  have : IsOpenImmersion (Sigma.desc (sigmaDiagSummand D f)) := isOpenImmersion_sigmaDesc _ _ hdisj
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top; rw [eq_top_iff]; intro z _
  obtain ⟨a, w, hw⟩ := Opens.mem_iSup.mp ((sigmaPairDiagOpen D f).range_ι.subset ⟨z, rfl⟩)
  refine ⟨Sigma.ι D a ((asIso (pullback.diagonal (f a))).inv w), ?_⟩
  apply (sigmaPairDiagOpen D f).ι.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply (Sigma.ι D a), Sigma.ι_comp_desc, ← Scheme.Hom.comp_apply,
    sigmaDiagSummand_comp, Scheme.Hom.comp_apply,
    (by rw [← Scheme.Hom.comp_apply]; simp :
      pullback.diagonal (f a) ((asIso (pullback.diagonal (f a))).inv w) = w), hw]

omit [∀ a : ι, Mono (f a)] in
private theorem diagonal_sigmaDesc_fac :
    haveI := isIso_sigmaDesc_sigmaDiagSummand D f
    pullback.diagonal (Sigma.desc f : (∐ D) ⟶ X) =
      Sigma.desc (sigmaDiagSummand D f) ≫ (sigmaPairDiagOpen D f).ι := by
  apply Sigma.hom_ext; intro a
  rw [← Category.assoc, Sigma.ι_comp_desc, sigmaDiagSummand_comp, diag_comp_sigmaPairMap]

instance isOpenImmersion_diagonal_sigmaDesc :
    IsOpenImmersion (pullback.diagonal (Sigma.desc f : (∐ D) ⟶ X)) := by
  have := isIso_sigmaDesc_sigmaDiagSummand D f; rw [diagonal_sigmaDesc_fac]
  exact IsOpenImmersion.comp _ _

/-- For a family of monomorphisms `f a : D a ⟶ X`, `Sigma.desc f : (∐ D) ⟶ X` is separated. -/
instance isSeparated_sigmaDesc : IsSeparated (Sigma.desc f : (∐ D) ⟶ X) := by
  refine ⟨?_⟩; have := isIso_sigmaDesc_sigmaDiagSummand D f; rw [diagonal_sigmaDesc_fac]
  have : IsClosedImmersion (sigmaPairDiagOpen D f).ι :=
    (sigmaPairDiagOpen D f).isClosedImmersion_ι_iff.mpr (isClosed_sigmaPairDiagOpen D f)
  exact IsClosedImmersion.comp _ _

section BranchDecomposition

variable (J : Type) [Fintype J]

private noncomputable def branchSummandToTuple (c : J ↪ ι) :
    widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j)) ⟶ sectionTupleScheme (desc D f) J :=
  WidePullback.lift (WidePullback.base _) (fun j ↦ WidePullback.π _ j ≫ Sigma.ι D (c j))
    (fun j ↦ by simp [WidePullback.π_arrow, desc])

private noncomputable def branchSummandOpen (c : J ↪ ι) :
    (sectionTupleScheme (desc D f) J).Opens where
  carrier := ⋂ j : J, (WidePullback.π (fun _ : J ↦ desc D f) j) ⁻¹' Set.range (Sigma.ι D (c j))
  is_open' := isOpen_iInter_of_finite fun j ↦
    (Sigma.ι D (c j)).isOpenEmbedding.isOpen_range.preimage
      (Scheme.Hom.continuous (WidePullback.π (fun _ : J ↦ desc D f) j))

private noncomputable def branchSummandIsoOpen (c : J ↪ ι) :
    widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j)) ≅ (branchSummandOpen D f J c).toScheme :=
  let U := branchSummandOpen D f J c
  let α := IsOpenImmersion.lift U.ι (branchSummandToTuple D f J c) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨w, rfl⟩
    refine Set.mem_iInter.mpr fun j ↦ ⟨WidePullback.π (fun j ↦ f (c j)) j w, ?_⟩
    simp only [← Scheme.Hom.comp_apply, branchSummandToTuple, WidePullback.lift_π])
  let u : ∀ j : J, U.toScheme ⟶ D (c j) := fun j ↦
    IsOpenImmersion.lift (Sigma.ι D (c j)) (U.ι ≫ WidePullback.π _ j) (by
      rintro _ ⟨t, rfl⟩
      simpa [Scheme.Hom.comp_apply] using Set.mem_iInter.mp (U.range_ι.subset ⟨t, rfl⟩) j)
  have hu (j : J) : u j ≫ Sigma.ι D (c j) = U.ι ≫ WidePullback.π _ j :=
    IsOpenImmersion.lift_fac _ _ _
  let β := WidePullback.lift (U.ι ≫ WidePullback.base _) u (fun j ↦ by
    calc u j ≫ f (c j) = u j ≫ Sigma.ι D (c j) ≫ desc D f := by simp [desc]
      _ = U.ι ≫ WidePullback.base _ := by
        rw [← Category.assoc, hu j, Category.assoc, WidePullback.π_arrow])
  ⟨α, β, by
    ext j <;> [rw [← cancel_mono (Sigma.ι D (c j))]; skip] <;>
      simp [β, α, hu, branchSummandToTuple],
    by rw [← cancel_mono U.ι]; ext j <;> simp [α, β, branchSummandToTuple, hu]⟩

omit [∀ a : ι, Mono (f a)] in
private theorem isOpenImmersion_branchSummandToTuple (c : J ↪ ι) :
    IsOpenImmersion (branchSummandToTuple D f J c) := by
  have hfac : branchSummandToTuple D f J c =
      (branchSummandIsoOpen D f J c).hom ≫ (branchSummandOpen D f J c).ι :=
    (IsOpenImmersion.lift_fac _ _ _).symm
  rw [hfac]; exact IsOpenImmersion.comp _ _

private theorem range_branchSummandToTuple_subset_distinctLocus (c : J ↪ ι) :
    Set.range (branchSummandToTuple D f J c) ⊆ (distinctLocus (desc D f) J : Set _) := by
  rintro _ ⟨w, rfl⟩; rw [SetLike.mem_coe, mem_distinctLocus_iff]; intro i j hij hmem
  rw [mem_partialDiagonalSet_iff] at hmem; obtain ⟨y, hy⟩ := hmem
  have hcomp (k : J) (p : pullback (desc D f) (desc D f) ⟶ ∐ D)
      (hp : pullback.diagonal (desc D f) ≫ p = 𝟙 _)
      (hp2 : sectionTuplePair (desc D f) J i j ≫ p = WidePullback.π _ k) :
      y = Sigma.ι D (c k) (WidePullback.π (fun j ↦ f (c j)) k w) := by
    have h1 := congrArg p hy
    rw [← Scheme.Hom.comp_apply, hp, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp2,
      branchSummandToTuple, WidePullback.lift_π] at h1
    simpa [Scheme.Hom.comp_apply] using h1
  exact (disjoint_opensRange_sigmaι D (c i) (c j) (c.injective.ne hij)).le_bot
    ⟨⟨_, (hcomp i (pullback.fst _ _) (pullback.diagonal_fst _)
        (sectionTuplePair_fst _ _ _ _)).symm⟩,
     ⟨_, (hcomp j (pullback.snd _ _) (pullback.diagonal_snd _)
        (sectionTuplePair_snd _ _ _ _)).symm⟩⟩

private noncomputable def branchSummandToDistinct (c : J ↪ ι) :
    widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j)) ⟶ distinctFiberProduct (desc D f) J :=
  IsOpenImmersion.lift (distinctLocus (desc D f) J).ι (branchSummandToTuple D f J c)
    ((distinctLocus (desc D f) J).range_ι.symm ▸
      range_branchSummandToTuple_subset_distinctLocus D f J c)

private instance (c : J ↪ ι) : IsOpenImmersion (branchSummandToDistinct D f J c) := by
  have := isOpenImmersion_branchSummandToTuple D f J c
  have : IsOpenImmersion (branchSummandToDistinct D f J c ≫
      distinctFiberProductToTuple (desc D f) J) :=
    (IsOpenImmersion.lift_fac _ _ _ :
      branchSummandToDistinct D f J c ≫ distinctFiberProductToTuple (desc D f) J =
        branchSummandToTuple D f J c) ▸ ‹_›
  exact IsOpenImmersion.of_comp _ (distinctFiberProductToTuple (desc D f) J)

private theorem pairwise_disjoint_branchSummandToDistinct :
    Pairwise (Function.onFun Disjoint fun c : J ↪ ι ↦
      Set.range (branchSummandToDistinct D f J c)) := by
  intro c₁ c₂ hc; refine Set.disjoint_left.mpr fun z ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ?_
  obtain ⟨j, hj⟩ : ∃ j : J, c₁ j ≠ c₂ j := by
    by_contra h; push Not at h; exact hc (DFunLike.ext c₁ c₂ h)
  have hcomp (c : J ↪ ι) (w) : distinctFiberProductπ (desc D f) J j
      (branchSummandToDistinct D f J c w) =
      Sigma.ι D (c j) (WidePullback.π (fun k ↦ f (c k)) j w) := by
    rw [← Scheme.Hom.comp_apply, distinctFiberProductπ, ← Category.assoc,
      branchSummandToDistinct, IsOpenImmersion.lift_fac, branchSummandToTuple, WidePullback.lift_π,
      Scheme.Hom.comp_apply]
  have hπ := (hcomp c₁ w₁).symm.trans ((congrArg _ (hw₁.trans hw₂.symm)).trans (hcomp c₂ w₂))
  exact (disjoint_opensRange_sigmaι D (c₁ j) (c₂ j) hj).le_bot ⟨⟨_, rfl⟩, ⟨_, hπ.symm⟩⟩

private theorem branchSummand_injective (z : distinctFiberProduct (desc D f) J) (a : J → ι)
    (ha : ∀ j : J, distinctFiberProductπ (desc D f) J j z ∈ Set.range (Sigma.ι D (a j))) :
    Function.Injective a := by
  intro i j h_eq; by_contra hij; obtain ⟨y₁, hy₁⟩ := ha i; obtain ⟨y₂, hy₂⟩ := h_eq ▸ ha j
  obtain ⟨w, hw⟩ := mem_range_sigmaPairMap_of_eq D f
    ((distinctFiberProductToTuple (desc D f) J ≫ sectionTuplePair (desc D f) J i j) z)
    (by rw [← Scheme.Hom.comp_apply, Category.assoc, sectionTuplePair_fst,
      ← distinctFiberProductπ, hy₁])
    (by rw [← Scheme.Hom.comp_apply, Category.assoc, sectionTuplePair_snd,
      ← distinctFiberProductπ, hy₂])
  refine (mem_distinctLocus_iff (desc D f) J _).mp (toTuple_mem_distinctLocus (desc D f) J z)
    i j hij ⟨Sigma.ι D (a i) ((asIso (pullback.diagonal (f (a i)))).inv w), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← diag_comp_sigmaPairMap D f (a i), Scheme.Hom.comp_apply,
    (by rw [← Scheme.Hom.comp_apply]; simp :
      pullback.diagonal (f (a i)) ((asIso (pullback.diagonal (f (a i)))).inv w) = w), hw,
    Scheme.Hom.comp_apply]

private theorem isIso_sigmaDesc_branchSummandToDistinct :
    IsIso (Sigma.desc (branchSummandToDistinct D f J)) := by
  have : IsOpenImmersion (Sigma.desc (branchSummandToDistinct D f J)) :=
    isOpenImmersion_sigmaDesc _ _ (pairwise_disjoint_branchSummandToDistinct D f J)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top; rw [eq_top_iff]; intro z _
  have hmem (j : J) : ∃ a : ι, distinctFiberProductπ (desc D f) J j z ∈ Set.range (Sigma.ι D a) :=
    let ⟨⟨a, y⟩, hy⟩ := (sigmaMk D).surjective (distinctFiberProductπ (desc D f) J j z)
    ⟨a, y, by rw [← sigmaMk_mk, hy]⟩
  choose a ha using hmem; let c : J ↪ ι := ⟨a, branchSummand_injective D f J z a ha⟩
  obtain ⟨u, hu⟩ : distinctFiberProductToTuple (desc D f) J z ∈
      Set.range (branchSummandOpen D f J c).ι := by
    rw [Scheme.Opens.range_ι]; exact Set.mem_iInter.mpr fun j ↦ ha j
  let σι := Sigma.ι (fun c : J ↪ ι ↦ widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j))) c
  refine ⟨σι ((branchSummandIsoOpen D f J c).inv u), ?_⟩
  apply (distinctFiberProductToTuple (desc D f) J).isOpenEmbedding.injective
  have hfac : (branchSummandIsoOpen D f J c).hom ≫ (branchSummandOpen D f J c).ι =
      branchSummandToTuple D f J c := IsOpenImmersion.lift_fac _ _ _
  have hinv : (branchSummandIsoOpen D f J c).inv ≫ branchSummandToTuple D f J c =
      (branchSummandOpen D f J c).ι := by rw [← hfac, Iso.inv_hom_id_assoc]
  rw [← Scheme.Hom.comp_apply σι, Sigma.ι_comp_desc,
    ← Scheme.Hom.comp_apply _ (distinctFiberProductToTuple (desc D f) J),
    branchSummandToDistinct, IsOpenImmersion.lift_fac, ← Scheme.Hom.comp_apply, hinv, hu]

/-- For a family of monomorphisms `f a : D a ⟶ X`, `distinctFiberProduct (Sigma.desc f) J` is
the disjoint union over injections `c : J ↪ ι` of the fiber products of `D (c j)` over `X`. -/
noncomputable def distinctFiberProductSigmaIso :
    (∐ fun c : J ↪ ι ↦ widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j))) ≅
      distinctFiberProduct (Sigma.desc f : (∐ D) ⟶ X) J :=
  have := isIso_sigmaDesc_branchSummandToDistinct D f J
  asIso (Sigma.desc (branchSummandToDistinct D f J))

@[reassoc (attr := simp)]
theorem sigmaι_distinctFiberProductSigmaIso_hom_π (c : J ↪ ι) (j : J) :
    Sigma.ι _ c ≫ (distinctFiberProductSigmaIso D f J).hom ≫
        distinctFiberProductπ (Sigma.desc f : (∐ D) ⟶ X) J j =
      WidePullback.π _ j ≫ Sigma.ι D (c j) := by
  rw [distinctFiberProductSigmaIso, asIso_hom, ← Category.assoc, Sigma.ι_comp_desc,
    distinctFiberProductπ, ← Category.assoc, branchSummandToDistinct, IsOpenImmersion.lift_fac,
    branchSummandToTuple, WidePullback.lift_π]

@[reassoc (attr := simp)]
theorem sigmaι_distinctFiberProductSigmaIso_hom_base (c : J ↪ ι) :
    Sigma.ι _ c ≫ (distinctFiberProductSigmaIso D f J).hom ≫
        distinctFiberProductBase (Sigma.desc f : (∐ D) ⟶ X) J = WidePullback.base _ := by
  rw [distinctFiberProductSigmaIso, asIso_hom, ← Category.assoc, Sigma.ι_comp_desc,
    distinctFiberProductBase, ← Category.assoc, branchSummandToDistinct, IsOpenImmersion.lift_fac,
    branchSummandToTuple, WidePullback.lift_base]

/-- When `ι` is finite with `#ι < #J`, there are no `J`-tuples of distinct branches. -/
theorem isEmpty_distinctFiberProduct_sigmaDesc_of_card_lt [Fintype ι]
    (hcard : Fintype.card ι < Fintype.card J) :
    IsEmpty (distinctFiberProduct (Sigma.desc f : (∐ D) ⟶ X) J) := by
  have : IsEmpty (J ↪ ι) := ⟨fun c ↦ absurd (Fintype.card_le_of_injective c c.injective)
    (not_le_of_gt hcard)⟩
  exact ⟨fun x ↦ let ⟨⟨c, _⟩, _⟩ := (sigmaMk (fun c : J ↪ ι ↦ widePullback X (fun j ↦ D (c j))
    (fun j ↦ (f (c j) : D (c j) ⟶ X)))).surjective ((distinctFiberProductSigmaIso D f J).inv x)
    IsEmpty.false c⟩

end BranchDecomposition

end Monomorphisms

end SigmaDecomposition

end TauCeti.AlgebraicGeometry
