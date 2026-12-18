/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.SectionTupleScheme
public import TauCeti.Logic.Small.Embedding
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Limits.WidePullback
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer

/-!
# Schemes of ordered tuples of distinct branches

Given a separated morphism `ν : Y ⟶ X` and a finite index type `J`,
`TauCeti.AlgebraicGeometry.distinctFiberProduct ν J` is the open subscheme of
`sectionTupleScheme ν J = Y ×_X ⋯ ×_X Y` obtained by removing all partial diagonals `Δ_{i, j}`
(`i ≠ j`), constructing `\tilde{D}_m` (Deligne, *Théorie de Hodge II*, (3.1.4)) for `J = Fin m`.

## Main results

* `distinctFiberProduct.map` forgets factors along an injection. The forgetful and structure
  maps are finite and unramified when `ν` is finite and unramified.
* `distinctFiberProductIsoOfEquiv` and `distinctFiberProductPermIso` reindex and permute the
  factors, with freeness on scheme-valued points expressed by
  `isEmpty_equalizer_distinctFiberProductPermIso`.
* `distinctFiberProductSigmaIso` decomposes the tuples for a coproduct of universally injective
  (hence separated) morphisms into a coproduct of fibre products indexed by injections.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TauCeti.CategoryTheory.Limits

universe u v

namespace TauCeti.AlgebraicGeometry

section DistinctLocus

variable {X Y : Scheme.{u}} (ν : Y ⟶ X) (J : Type) [Finite J]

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
noncomputable abbrev distinctFiberProduct.toTuple :
    distinctFiberProduct ν J ⟶ sectionTupleScheme ν J := (distinctLocus ν J).ι

instance : IsOpenImmersion (distinctFiberProduct.toTuple ν J) :=
  inferInstanceAs (IsOpenImmersion (distinctLocus ν J).ι)

instance [IsOpenImmersion (pullback.diagonal ν)] :
    IsClosedImmersion (distinctFiberProduct.toTuple ν J) :=
  (distinctLocus ν J).isClosedImmersion_ι_iff.mpr (isClosed_distinctLocus ν J)

/-- The image in the full tuple scheme of a distinct tuple lies in the distinct locus. -/
theorem distinctFiberProduct.toTuple_apply_mem_distinctLocus (x : distinctFiberProduct ν J) :
    distinctFiberProduct.toTuple ν J x ∈ distinctLocus ν J := by
  rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩

/-- The structure morphism `distinctFiberProduct ν J ⟶ X`. -/
noncomputable def distinctFiberProduct.base : distinctFiberProduct ν J ⟶ X :=
  distinctFiberProduct.toTuple ν J ≫ WidePullback.base _

/-- The `j`-th projection `distinctFiberProduct ν J ⟶ Y`. -/
noncomputable def distinctFiberProduct.π (j : J) : distinctFiberProduct ν J ⟶ Y :=
  distinctFiberProduct.toTuple ν J ≫ WidePullback.π _ j

@[reassoc (attr := simp)]
theorem distinctFiberProduct.toTuple_base :
    distinctFiberProduct.toTuple ν J ≫ WidePullback.base _ = distinctFiberProduct.base ν J :=
  (rfl)

@[reassoc (attr := simp)]
theorem distinctFiberProduct.toTuple_π (j : J) :
    distinctFiberProduct.toTuple ν J ≫ WidePullback.π _ j = distinctFiberProduct.π ν J j :=
  (rfl)

@[reassoc (attr := simp)]
theorem distinctFiberProduct.π_comp (j : J) :
    distinctFiberProduct.π ν J j ≫ ν = distinctFiberProduct.base ν J := by
  simp only [π, Category.assoc, WidePullback.π_arrow, toTuple_base]

/-- Two morphisms into `distinctFiberProduct ν J` agree if they agree on the base and factors. -/
@[ext]
theorem distinctFiberProduct.hom_ext {T : Scheme.{u}} {f g : T ⟶ distinctFiberProduct ν J}
    (hb : f ≫ distinctFiberProduct.base ν J = g ≫ distinctFiberProduct.base ν J)
    (hπ : ∀ j : J, f ≫ distinctFiberProduct.π ν J j = g ≫ distinctFiberProduct.π ν J j) :
    f = g := by
  rw [← cancel_mono (distinctFiberProduct.toTuple ν J)]
  exact WidePullback.hom_ext _ _ _ (fun j ↦ by simpa only [Category.assoc, toTuple_π] using hπ j)
    (by simpa only [Category.assoc, toTuple_base] using hb)

section Lift

variable {T : Scheme.{u}} (b : T ⟶ X) (y : J → (T ⟶ Y)) (hb : ∀ j : J, y j ≫ ν = b)
  (hsep : Set.range (WidePullback.lift b y hb) ⊆ (distinctLocus ν J : Set _))

/-- Lift a `T`-point of `sectionTupleScheme ν J` landing in `distinctLocus ν J`. -/
noncomputable def distinctFiberProduct.lift : T ⟶ distinctFiberProduct ν J :=
  IsOpenImmersion.lift (distinctLocus ν J).ι (WidePullback.lift b y hb)
    ((distinctLocus ν J).range_ι.symm ▸ hsep)

@[reassoc (attr := simp)]
theorem distinctFiberProduct.lift_toTuple :
    distinctFiberProduct.lift ν J b y hb hsep ≫ distinctFiberProduct.toTuple ν J =
      WidePullback.lift b y hb := IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem distinctFiberProduct.lift_base :
    distinctFiberProduct.lift ν J b y hb hsep ≫ distinctFiberProduct.base ν J = b := by
  rw [distinctFiberProduct.base, ← Category.assoc, lift_toTuple, WidePullback.lift_base]

@[reassoc (attr := simp)]
theorem distinctFiberProduct.lift_π (j : J) :
    distinctFiberProduct.lift ν J b y hb hsep ≫ distinctFiberProduct.π ν J j = y j := by
  rw [distinctFiberProduct.π, ← Category.assoc, lift_toTuple, WidePullback.lift_π]

end Lift

/-- A morphism into `distinctFiberProduct ν J` equalizing distinct coordinates has empty source. -/
theorem distinctFiberProduct.isEmpty_of_comp_π_eq {T : Scheme.{u}}
    (f : T ⟶ distinctFiberProduct ν J) {i j : J} (hij : i ≠ j)
    (heq : f ≫ distinctFiberProduct.π ν J i = f ≫ distinctFiberProduct.π ν J j) : IsEmpty T := by
  refine ⟨fun t ↦ (mem_distinctLocus_iff ν J _).mp (toTuple_apply_mem_distinctLocus ν J (f t))
    i j hij ⟨(f ≫ distinctFiberProduct.π ν J i) t, ?_⟩⟩
  have hfac : f ≫ distinctFiberProduct.toTuple ν J ≫ sectionTuplePair ν J i j =
      f ≫ distinctFiberProduct.π ν J i ≫ pullback.diagonal ν := by
    ext1
    · simp
    · simpa using heq.symm
  have hpt := congrArg (fun k ↦ k t) hfac
  simpa only [Scheme.Hom.comp_apply] using hpt.symm

/-- A `T`-point of `sectionTupleScheme ν J` lands in `distinctLocus ν J` if and only if
the equalizer of any two distinct coordinates is empty. -/
theorem range_lift_subset_distinctLocus_iff {T : Scheme.{u}} (b : T ⟶ X) (y : J → (T ⟶ Y))
    (hb : ∀ j : J, y j ≫ ν = b) :
    Set.range (WidePullback.lift b y hb) ⊆ (distinctLocus ν J : Set _) ↔
      ∀ i j : J, i ≠ j → IsEmpty ↑(equalizer (y i) (y j)) := by
  refine ⟨fun hsep i j hij ↦ ?_, fun hempty ↦ Set.range_subset_iff.mpr fun t ↦ ?_⟩
  · refine distinctFiberProduct.isEmpty_of_comp_π_eq ν J
      (equalizer.ι (y i) (y j) ≫ distinctFiberProduct.lift ν J b y hb hsep) hij ?_
    rw [Category.assoc, Category.assoc, distinctFiberProduct.lift_π, distinctFiberProduct.lift_π]
    exact equalizer.condition (y i) (y j)
  · rw [SetLike.mem_coe, mem_distinctLocus_iff]
    intro i j hij hmem
    rw [mem_partialDiagonalSet_iff] at hmem
    have hpair : WidePullback.lift b y hb ≫ sectionTuplePair ν J i j =
        pullback.lift (y i) (y j) ((hb i).trans (hb j).symm) := by
      ext1 <;> simp
    have hpt := congrArg (fun k ↦ k t) hpair
    rw [Scheme.Hom.comp_apply] at hpt
    rw [hpt] at hmem
    have hmem_fst : t ∈ Set.range
        (pullback.fst (pullback.lift (y i) (y j) ((hb i).trans (hb j).symm))
          (pullback.diagonal ν)) := by
      rw [Scheme.Pullback.range_fst]
      exact hmem
    obtain ⟨w, _⟩ := hmem_fst
    have hp := isPullback_equalizer_diagonal ν ((hb i).trans (hb j).symm)
    exact (hempty i j hij).false (hp.isoPullback.inv w)

private theorem range_lift_subset_distinctLocus [Subsingleton J] {T : Scheme.{u}}
    (b : T ⟶ X) (y : J → (T ⟶ Y)) (hb : ∀ j, y j ≫ ν = b) :
    Set.range (WidePullback.lift b y hb) ⊆ (distinctLocus ν J : Set _) :=
  fun x _ ↦ (mem_distinctLocus_iff ν J x).mpr fun i j hij ↦ (hij (Subsingleton.elim i j)).elim

/-- For an empty index type, `distinctFiberProduct ν J` is isomorphic to the base `X`. -/
noncomputable def distinctFiberProductEmptyIso [IsEmpty J] : distinctFiberProduct ν J ≅ X where
  hom := distinctFiberProduct.base ν J
  inv := distinctFiberProduct.lift ν J (𝟙 X) (fun j ↦ IsEmpty.elim ‹_› j)
    (fun j ↦ IsEmpty.elim ‹_› j) (range_lift_subset_distinctLocus ν J _ _ _)
  hom_inv_id := by
    ext1
    · rw [Category.assoc, distinctFiberProduct.lift_base, Category.comp_id, Category.id_comp]
    · exact (IsEmpty.false ‹J›).elim
  inv_hom_id := distinctFiberProduct.lift_base ..

@[simp]
theorem distinctFiberProductEmptyIso_hom [IsEmpty J] :
    (distinctFiberProductEmptyIso ν J).hom = distinctFiberProduct.base ν J := by
  simp [distinctFiberProductEmptyIso]

@[reassoc (attr := simp)]
theorem distinctFiberProductEmptyIso_inv_base [IsEmpty J] :
    (distinctFiberProductEmptyIso ν J).inv ≫ distinctFiberProduct.base ν J = 𝟙 X :=
  (distinctFiberProductEmptyIso ν J).inv_hom_id

/-- For a singleton index type, `distinctFiberProduct ν J` is isomorphic to `Y`. -/
noncomputable def distinctFiberProductUniqueIso [Unique J] : distinctFiberProduct ν J ≅ Y where
  hom := distinctFiberProduct.π ν J default
  inv := distinctFiberProduct.lift ν J ν (fun _ ↦ 𝟙 Y) (fun _ ↦ Category.id_comp ν)
    (range_lift_subset_distinctLocus ν J _ _ _)
  hom_inv_id := by
    ext1
    · rw [Category.assoc, distinctFiberProduct.lift_base, distinctFiberProduct.π_comp,
        Category.id_comp]
    · rename_i j
      rw [Subsingleton.elim j default, Category.assoc, distinctFiberProduct.lift_π,
        Category.comp_id, Category.id_comp]
  inv_hom_id := distinctFiberProduct.lift_π ..

@[simp]
theorem distinctFiberProductUniqueIso_hom [Unique J] :
    (distinctFiberProductUniqueIso ν J).hom = distinctFiberProduct.π ν J default := by
  simp [distinctFiberProductUniqueIso]

@[reassoc (attr := simp)]
theorem distinctFiberProductUniqueIso_inv_base [Unique J] :
    (distinctFiberProductUniqueIso ν J).inv ≫ distinctFiberProduct.base ν J = ν :=
  distinctFiberProduct.lift_base ν J ν _ _ (range_lift_subset_distinctLocus ν J _ _ _)

@[reassoc (attr := simp)]
theorem distinctFiberProductUniqueIso_inv_π [Unique J] (j : J) :
    (distinctFiberProductUniqueIso ν J).inv ≫ distinctFiberProduct.π ν J j = 𝟙 Y :=
  distinctFiberProduct.lift_π ν J ν _ _ (range_lift_subset_distinctLocus ν J _ _ _) j

/-- If `Y` is empty and `J` is nonempty, `distinctFiberProduct ν J` is empty. -/
theorem isEmpty_distinctFiberProduct_of_isEmpty [IsEmpty Y] [Nonempty J] :
    IsEmpty (distinctFiberProduct ν J) :=
  Function.isEmpty (distinctFiberProduct.π ν J (Classical.arbitrary J))

end DistinctLocus

/-- A non-identity permutation moves some point under its inverse. -/
private theorem exists_symm_apply_ne {J : Type} {σ : Equiv.Perm J} (hσ : σ ≠ 1) :
    ∃ j, σ.symm j ≠ j := by
  obtain ⟨j, hj⟩ := not_forall.mp (mt Equiv.Perm.ext_iff.mpr (inv_ne_one.mpr hσ))
  exact ⟨j, by rwa [Equiv.Perm.inv_def, Equiv.Perm.one_apply] at hj⟩

section Functoriality

variable {X Y : Scheme.{u}} (ν : Y ⟶ X) {J J' J'' : Type} [Finite J] [Finite J'] [Finite J'']

variable [IsSeparated ν]

/-- Forgetting branches along an injection `e : J' ↪ J`. -/
noncomputable def distinctFiberProduct.map (e : J' ↪ J) :
    distinctFiberProduct ν J ⟶ distinctFiberProduct ν J' :=
  IsOpenImmersion.lift (distinctLocus ν J').ι
    (distinctFiberProduct.toTuple ν J ≫ sectionTupleMapOfFun ν e) (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, mem_distinctLocus_iff]; intro i j hij hmem
      rw [mem_partialDiagonalSet_iff] at hmem
      have hcomp : (distinctFiberProduct.toTuple ν J ≫ sectionTupleMapOfFun ν e) ≫
          sectionTuplePair ν J' i j =
          distinctFiberProduct.toTuple ν J ≫ sectionTuplePair ν J (e i) (e j) := by
        ext1 <;> simp
      have hpt := congrArg (fun k ↦ k x) hcomp
      simp only [Scheme.Hom.comp_apply] at hpt hmem
      rw [hpt] at hmem
      exact (mem_distinctLocus_iff ν J _).mp (toTuple_apply_mem_distinctLocus ν J x)
        (e i) (e j) (e.injective.ne hij) hmem)

@[reassoc (attr := simp)]
theorem distinctFiberProduct.map_toTuple (e : J' ↪ J) :
    distinctFiberProduct.map ν e ≫ distinctFiberProduct.toTuple ν J' =
      distinctFiberProduct.toTuple ν J ≫ sectionTupleMapOfFun ν e :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem distinctFiberProduct.map_base (e : J' ↪ J) :
    distinctFiberProduct.map ν e ≫ distinctFiberProduct.base ν J' =
      distinctFiberProduct.base ν J := by
  rw [← toTuple_base, map_toTuple_assoc, sectionTupleMapOfFun_base, toTuple_base]

@[reassoc (attr := simp)]
theorem distinctFiberProduct.map_π (e : J' ↪ J) (j' : J') :
    distinctFiberProduct.map ν e ≫ distinctFiberProduct.π ν J' j' =
      distinctFiberProduct.π ν J (e j') := by
  rw [← toTuple_π, map_toTuple_assoc, sectionTupleMapOfFun_π, toTuple_π]

@[simp]
theorem distinctFiberProduct.map_id :
    distinctFiberProduct.map ν (Function.Embedding.refl J) = 𝟙 (distinctFiberProduct ν J) := by
  ext <;> simp

@[reassoc (attr := simp)]
theorem distinctFiberProduct.map_comp (e : J' ↪ J) (e' : J'' ↪ J') :
    distinctFiberProduct.map ν e ≫ distinctFiberProduct.map ν e' =
      distinctFiberProduct.map ν (e'.trans e) := by ext1 <;> simp

/-- Reindexing the factors of `distinctFiberProduct ν` along an equivalence `e : J' ≃ J`. -/
noncomputable def distinctFiberProductIsoOfEquiv (e : J' ≃ J) :
    distinctFiberProduct ν J ≅ distinctFiberProduct ν J' where
  hom := distinctFiberProduct.map ν e.toEmbedding
  inv := distinctFiberProduct.map ν e.symm.toEmbedding
  hom_inv_id := by ext1 <;> simp
  inv_hom_id := by ext1 <;> simp

@[simp]
theorem distinctFiberProductIsoOfEquiv_hom (e : J' ≃ J) :
    (distinctFiberProductIsoOfEquiv ν e).hom = distinctFiberProduct.map ν e.toEmbedding :=
  (rfl)

@[simp]
theorem distinctFiberProductIsoOfEquiv_inv (e : J' ≃ J) :
    (distinctFiberProductIsoOfEquiv ν e).inv = distinctFiberProduct.map ν e.symm.toEmbedding :=
  (rfl)

/-- The automorphism of `distinctFiberProduct ν J` associated to `σ : Equiv.Perm J`. -/
noncomputable def distinctFiberProductPermIso (σ : Equiv.Perm J) :
    distinctFiberProduct ν J ≅ distinctFiberProduct ν J :=
  distinctFiberProductIsoOfEquiv ν σ.symm

/-- The automorphism `distinctFiberProductPermIso ν σ` is reindexing along `σ.symm`. This is not a
simp lemma: simp keeps the automorphism and evaluates its projections instead. -/
theorem distinctFiberProductPermIso_hom (σ : Equiv.Perm J) :
    (distinctFiberProductPermIso ν σ).hom = distinctFiberProduct.map ν σ.symm.toEmbedding :=
  (rfl)

/-- The inverse of `distinctFiberProductPermIso ν σ` is reindexing along `σ`. -/
theorem distinctFiberProductPermIso_inv (σ : Equiv.Perm J) :
    (distinctFiberProductPermIso ν σ).inv = distinctFiberProduct.map ν σ.toEmbedding :=
  (rfl)

@[reassoc (attr := simp)]
theorem distinctFiberProductPermIso_hom_base (σ : Equiv.Perm J) :
    (distinctFiberProductPermIso ν σ).hom ≫ distinctFiberProduct.base ν J =
      distinctFiberProduct.base ν J := by simp [distinctFiberProductPermIso]

@[reassoc (attr := simp)]
theorem distinctFiberProductPermIso_hom_π (σ : Equiv.Perm J) (j : J) :
    (distinctFiberProductPermIso ν σ).hom ≫ distinctFiberProduct.π ν J j =
      distinctFiberProduct.π ν J (σ.symm j) := by simp [distinctFiberProductPermIso]

@[reassoc (attr := simp)]
theorem distinctFiberProductPermIso_inv_base (σ : Equiv.Perm J) :
    (distinctFiberProductPermIso ν σ).inv ≫ distinctFiberProduct.base ν J =
      distinctFiberProduct.base ν J := by simp [distinctFiberProductPermIso]

@[reassoc (attr := simp)]
theorem distinctFiberProductPermIso_inv_π (σ : Equiv.Perm J) (j : J) :
    (distinctFiberProductPermIso ν σ).inv ≫ distinctFiberProduct.π ν J j =
      distinctFiberProduct.π ν J (σ j) := by simp [distinctFiberProductPermIso]

@[simp]
theorem distinctFiberProductPermIso_one :
    distinctFiberProductPermIso ν (1 : Equiv.Perm J) = Iso.refl _ := by
  apply Iso.ext
  ext1 <;> simp [Equiv.Perm.one_def]

/-- The factor permutations compose in the order of the left action on tuples. -/
theorem distinctFiberProductPermIso_mul (σ τ : Equiv.Perm J) :
    distinctFiberProductPermIso ν (σ * τ) =
      distinctFiberProductPermIso ν τ ≪≫ distinctFiberProductPermIso ν σ := by
  apply Iso.ext
  ext1 <;> simp [Equiv.Perm.mul_def]

/-- Non-identity permutations have empty equalizer with the identity on `distinctFiberProduct`. -/
theorem isEmpty_equalizer_distinctFiberProductPermIso {σ : Equiv.Perm J} (hσ : σ ≠ 1) :
    IsEmpty ↑(equalizer (distinctFiberProductPermIso ν σ).hom
      (𝟙 (distinctFiberProduct ν J))) := by
  obtain ⟨j, hj⟩ := exists_symm_apply_ne hσ
  refine distinctFiberProduct.isEmpty_of_comp_π_eq ν J
    (equalizer.ι (distinctFiberProductPermIso ν σ).hom (𝟙 _)) hj ?_
  rw [← distinctFiberProductPermIso_hom_π, ← Category.assoc, equalizer.condition, Category.assoc,
    Category.id_comp]

/-- No `T`-point of `distinctFiberProduct ν J` with nonempty `T` is fixed by `σ ≠ 1`. -/
theorem eq_one_of_comp_distinctFiberProductPermIso_eq {T : Scheme.{u}} [Nonempty T]
    {f : T ⟶ distinctFiberProduct ν J} {σ : Equiv.Perm J}
    (h : f ≫ (distinctFiberProductPermIso ν σ).hom = f) : σ = 1 := by
  by_contra hσ; have := isEmpty_equalizer_distinctFiberProductPermIso ν hσ
  exact (Function.isEmpty (equalizer.lift f (h.trans (Category.comp_id f).symm))).false
    (Classical.arbitrary T)

end Functoriality

section MorphismProperties

variable {X Y : Scheme.{u}} (ν : Y ⟶ X)

/-- A multiplicative morphism property stable under base change passes to every forgetful map
`distinctFiberProduct.map ν e` once `ν` and the open immersion
`distinctFiberProduct.toTuple ν J` have it. -/
theorem distinctFiberProduct.map_mem [IsSeparated ν] {J J' : Type} [Finite J] [Finite J']
    (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    (hν : P ν) (hι : P (distinctFiberProduct.toTuple ν J)) (e : J' ↪ J) :
    P (distinctFiberProduct.map ν e) := by
  refine P.of_postcomp (W' := @IsOpenImmersion) _ (distinctFiberProduct.toTuple ν J')
    inferInstance ?_
  rw [distinctFiberProduct.map_toTuple]
  exact P.comp_mem _ _ hι (sectionTupleMapOfFun_mem_of_injective ν P hν e)

/-- A multiplicative morphism property stable under base change passes to the structure morphism
`distinctFiberProduct.base ν J` once `ν` and the open immersion
`distinctFiberProduct.toTuple ν J` have it. -/
theorem distinctFiberProduct.base_mem [IsSeparated ν] {J : Type} [Finite J]
    (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    (hν : P ν) (hι : P (distinctFiberProduct.toTuple ν J)) : P (distinctFiberProduct.base ν J) := by
  let e : Empty ↪ J := Function.Embedding.ofIsEmpty
  simpa using P.comp_mem _ _ (distinctFiberProduct.map_mem ν P hν hι e)
    (P.of_isIso (distinctFiberProductEmptyIso ν Empty).hom)

/-- If `ν` is finite and unramified, then forgetting branches is finite. -/
instance [IsFinite ν] [Unramified ν] {J J' : Type} [Finite J] [Finite J']
    (e : J' ↪ J) : IsFinite (distinctFiberProduct.map ν e) :=
  distinctFiberProduct.map_mem ν @IsFinite inferInstance inferInstance e

instance [IsSeparated ν] [Unramified ν] {J J' : Type} [Finite J] [Finite J'] (e : J' ↪ J) :
    Unramified (distinctFiberProduct.map ν e) :=
  distinctFiberProduct.map_mem ν @Unramified inferInstance inferInstance e

/-- If `ν` is finite and unramified, then the distinct tuple scheme is finite over the base. -/
instance [IsFinite ν] [Unramified ν] (J : Type) [Finite J] :
    IsFinite (distinctFiberProduct.base ν J) :=
  distinctFiberProduct.base_mem ν @IsFinite inferInstance inferInstance

instance [IsSeparated ν] [Unramified ν] (J : Type) [Finite J] :
    Unramified (distinctFiberProduct.base ν J) :=
  distinctFiberProduct.base_mem ν @Unramified inferInstance inferInstance

end MorphismProperties

section SigmaDecomposition

variable {X : Scheme.{u}} {ι : Type v} [Small.{u} ι] (D : ι → Scheme.{u})
  (f : ∀ a : ι, D a ⟶ X)

private noncomputable abbrev desc : (∐ D) ⟶ X := Sigma.desc f

variable (J : Type) [Finite J]

private noncomputable abbrev branchSummandToTuple (c : J ↪ ι) :
    widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j)) ⟶ sectionTupleScheme (desc D f) J :=
  widePullbackMap (fun j ↦ f (c j)) (fun _ : J ↦ desc D f) (fun j ↦ Sigma.ι D (c j))
    (fun j ↦ Sigma.ι_comp_desc f (c j))

section Separated

variable [∀ a : ι, IsSeparated (f a)]

private theorem range_branchSummandToTuple_subset_distinctLocus (c : J ↪ ι) :
    Set.range (branchSummandToTuple D f J c) ⊆ (distinctLocus (desc D f) J : Set _) := by
  rintro _ ⟨w, rfl⟩; rw [SetLike.mem_coe, mem_distinctLocus_iff]; intro i j hij hmem
  rw [mem_partialDiagonalSet_iff] at hmem; obtain ⟨y, hy⟩ := hmem
  have hcomp (k : J) (p : pullback (desc D f) (desc D f) ⟶ ∐ D)
      (hp : pullback.diagonal (desc D f) ≫ p = 𝟙 _)
      (hp2 : sectionTuplePair (desc D f) J i j ≫ p = WidePullback.π _ k) :
      y = Sigma.ι D (c k) (WidePullback.π (fun j ↦ f (c j)) k w) := by
    have h1 : y = (pullback.diagonal (desc D f) ≫ p) y := by simp [hp]
    have h2 : (pullback.diagonal (desc D f) ≫ p) y =
        (branchSummandToTuple D f J c ≫ sectionTuplePair (desc D f) J i j ≫ p) w := by
      rw [Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    have h3 : branchSummandToTuple D f J c ≫ sectionTuplePair (desc D f) J i j ≫ p =
        WidePullback.π (fun j ↦ f (c j)) k ≫ Sigma.ι D (c k) := by
      rw [hp2, widePullbackMap_π]
    rw [h1, h2, h3, Scheme.Hom.comp_apply]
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

@[reassoc]
private theorem branchSummandToDistinct_toTuple (c : J ↪ ι) :
    branchSummandToDistinct D f J c ≫ distinctFiberProduct.toTuple (desc D f) J =
      branchSummandToTuple D f J c := IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
private theorem branchSummandToDistinct_π (c : J ↪ ι) (j : J) :
    branchSummandToDistinct D f J c ≫ distinctFiberProduct.π (desc D f) J j =
      WidePullback.π _ j ≫ Sigma.ι D (c j) := by
  rw [← distinctFiberProduct.toTuple_π, branchSummandToDistinct_toTuple_assoc, widePullbackMap_π]

@[reassoc (attr := simp)]
private theorem branchSummandToDistinct_base (c : J ↪ ι) :
    branchSummandToDistinct D f J c ≫ distinctFiberProduct.base (desc D f) J =
      WidePullback.base _ := by
  rw [← distinctFiberProduct.toTuple_base, branchSummandToDistinct_toTuple_assoc,
    widePullbackMap_base]

private instance (c : J ↪ ι) : IsOpenImmersion (branchSummandToDistinct D f J c) := by
  have : IsOpenImmersion (branchSummandToDistinct D f J c ≫
      distinctFiberProduct.toTuple (desc D f) J) := by
    rw [branchSummandToDistinct_toTuple]; infer_instance
  exact IsOpenImmersion.of_comp _ (distinctFiberProduct.toTuple (desc D f) J)

/-- A distinct tuple lies in the summand indexed by `c` exactly when each `j`-th factor lies in
the summand `D (c j)`. -/
private theorem mem_range_branchSummandToDistinct_iff (c : J ↪ ι)
    (z : distinctFiberProduct (desc D f) J) :
    z ∈ Set.range (branchSummandToDistinct D f J c) ↔
      ∀ j : J, distinctFiberProduct.π (desc D f) J j z ∈ Set.range (Sigma.ι D (c j)) := by
  have hrange : distinctFiberProduct.toTuple (desc D f) J z ∈
      Set.range (branchSummandToTuple D f J c) ↔
      distinctFiberProduct.toTuple (desc D f) J z ∈
        widePullbackOpensRange (fun _ : J ↦ desc D f) (fun j ↦ Sigma.ι D (c j)) := by
    rw [← opensRange_widePullbackMap (fun j ↦ f (c j)) _ _ (fun j ↦ Sigma.ι_comp_desc f (c j))]
    rfl
  rw [mem_widePullbackOpensRange_iff, ← branchSummandToDistinct_toTuple,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (distinctFiberProduct.toTuple (desc D f) J).isOpenEmbedding.injective.mem_set_image]
    at hrange
  simpa only [← Scheme.Hom.comp_apply, distinctFiberProduct.toTuple_π] using hrange

private theorem pairwise_disjoint_branchSummandToDistinct :
    Pairwise (Function.onFun Disjoint fun c : J ↪ ι ↦
      Set.range (branchSummandToDistinct D f J c)) := by
  intro c₁ c₂ hc; refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  obtain ⟨j, hj⟩ : ∃ j : J, c₁ j ≠ c₂ j := by
    by_contra h; push Not at h; exact hc (DFunLike.ext c₁ c₂ h)
  exact (disjoint_opensRange_sigmaι D (c₁ j) (c₂ j) hj).le_bot
    ⟨(mem_range_branchSummandToDistinct_iff D f J c₁ z).mp hz₁ j,
      (mem_range_branchSummandToDistinct_iff D f J c₂ z).mp hz₂ j⟩

end Separated

variable [∀ a : ι, UniversallyInjective (f a)]

private theorem branchSummand_injective (z : distinctFiberProduct (desc D f) J) (a : J → ι)
    (ha : ∀ j : J, distinctFiberProduct.π (desc D f) J j z ∈ Set.range (Sigma.ι D (a j))) :
    Function.Injective a := by
  intro i j h_eq; by_contra hij; obtain ⟨y₁, hy₁⟩ := ha i; obtain ⟨y₂, hy₂⟩ := h_eq ▸ ha j
  let m := pullback.map (f (a i)) (f (a i)) (desc D f) (desc D f) (Sigma.ι D (a i))
    (Sigma.ι D (a i)) (𝟙 X) (by simp [desc]) (by simp [desc])
  have hfst : distinctFiberProduct.toTuple (desc D f) J ≫ sectionTuplePair (desc D f) J i j ≫
      pullback.fst (desc D f) (desc D f) = distinctFiberProduct.π (desc D f) J i := by
    rw [sectionTuplePair_fst, distinctFiberProduct.toTuple_π]
  have hsnd : distinctFiberProduct.toTuple (desc D f) J ≫ sectionTuplePair (desc D f) J i j ≫
      pullback.snd (desc D f) (desc D f) = distinctFiberProduct.π (desc D f) J j := by
    rw [sectionTuplePair_snd, distinctFiberProduct.toTuple_π]
  have hm : sectionTuplePair (desc D f) J i j (distinctFiberProduct.toTuple (desc D f) J z) ∈
      Set.range m := by
    rw [Scheme.Pullback.range_map]
    refine ⟨⟨y₁, ?_⟩, ⟨y₂, ?_⟩⟩
    · have h1 := congrArg (fun k ↦ k z) hfst
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
      exact hy₁.trans h1.symm
    · have h2 := congrArg (fun k ↦ k z) hsnd
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
      exact hy₂.trans h2.symm
  obtain ⟨w, hw⟩ := hm
  have := (UniversallyInjective.iff_diagonal (f (a i))).mp inferInstance
  obtain ⟨y, rfl⟩ := (pullback.diagonal (f (a i))).surjective w
  have hdiag : pullback.diagonal (f (a i)) ≫ m =
      Sigma.ι D (a i) ≫ pullback.diagonal (desc D f) := by ext <;> simp [m]
  have hpt := congrArg (fun k ↦ k y) hdiag
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hpt
  refine (mem_distinctLocus_iff (desc D f) J _).mp
    (distinctFiberProduct.toTuple_apply_mem_distinctLocus (desc D f) J z)
      i j hij ⟨Sigma.ι D (a i) y, hpt.symm.trans hw⟩

private theorem isIso_sigmaDesc_branchSummandToDistinct :
    IsIso (Sigma.desc (branchSummandToDistinct D f J)) := by
  have : IsOpenImmersion (Sigma.desc (branchSummandToDistinct D f J)) :=
    isOpenImmersion_sigmaDesc _ _ (pairwise_disjoint_branchSummandToDistinct D f J)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top; rw [eq_top_iff]; intro z _
  have hmem (j : J) : ∃ a : ι, distinctFiberProduct.π (desc D f) J j z ∈ Set.range (Sigma.ι D a) :=
    let ⟨a, y, hy⟩ := sigmaι_jointly_surjective D (distinctFiberProduct.π (desc D f) J j z)
    ⟨a, y, hy⟩
  choose a ha using hmem; let c : J ↪ ι := ⟨a, branchSummand_injective D f J z a ha⟩
  obtain ⟨w, hw⟩ := (mem_range_branchSummandToDistinct_iff D f J c z).mpr ha
  exact ⟨Sigma.ι (fun c : J ↪ ι ↦ widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j))) c w,
    by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hw]⟩

/-- For a family of universally injective (hence separated) morphisms `f a : D a ⟶ X`,
`distinctFiberProduct (Sigma.desc f) J` is the disjoint union over injections `c : J ↪ ι` of
the fiber products of `D (c j)` over `X`. -/
noncomputable def distinctFiberProductSigmaIso :
    (∐ fun c : J ↪ ι ↦ widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j))) ≅
      distinctFiberProduct (Sigma.desc f : (∐ D) ⟶ X) J :=
  have := isIso_sigmaDesc_branchSummandToDistinct D f J
  asIso (Sigma.desc (branchSummandToDistinct D f J))

@[reassoc (attr := simp)]
theorem sigmaι_distinctFiberProductSigmaIso_hom_π (c : J ↪ ι) (j : J) :
    Sigma.ι _ c ≫ (distinctFiberProductSigmaIso D f J).hom ≫
        distinctFiberProduct.π (Sigma.desc f : (∐ D) ⟶ X) J j =
      WidePullback.π _ j ≫ Sigma.ι D (c j) := by
  simp [distinctFiberProductSigmaIso]

@[reassoc (attr := simp)]
theorem sigmaι_distinctFiberProductSigmaIso_hom_base (c : J ↪ ι) :
    Sigma.ι _ c ≫ (distinctFiberProductSigmaIso D f J).hom ≫
        distinctFiberProduct.base (Sigma.desc f : (∐ D) ⟶ X) J = WidePullback.base _ := by
  simp [distinctFiberProductSigmaIso]

/-- Every distinct tuple has its factors in distinct summands of the coproduct. -/
theorem exists_distinctFiberProduct_π_eq_sigmaι
    (x : distinctFiberProduct (Sigma.desc f : (∐ D) ⟶ X) J) :
    ∃ (c : J ↪ ι) (w : ↑(widePullback X (fun j ↦ D (c j)) (fun j ↦ f (c j)))),
      ∀ j, distinctFiberProduct.π (Sigma.desc f : (∐ D) ⟶ X) J j x =
        Sigma.ι D (c j) (WidePullback.π (fun k ↦ f (c k)) j w) := by
  let e := distinctFiberProductSigmaIso D f J
  obtain ⟨y, rfl⟩ := e.hom.surjective x
  obtain ⟨c, w, rfl⟩ := sigmaι_jointly_surjective _ y
  refine ⟨c, w, fun j ↦ ?_⟩
  simpa only [Scheme.Hom.comp_apply] using
    congrArg (fun g : _ ⟶ ∐ D ↦ g w) (sigmaι_distinctFiberProductSigmaIso_hom_π D f J c j)

/-- Non-identity permutations fix no underlying points of distinct tuples for a coproduct of
universally injective morphisms. -/
theorem distinctFiberProductPermIso_ne_self {σ : Equiv.Perm J} (hσ : σ ≠ 1)
    (x : distinctFiberProduct (Sigma.desc f : (∐ D) ⟶ X) J) :
    (distinctFiberProductPermIso (Sigma.desc f : (∐ D) ⟶ X) σ).hom x ≠ x := by
  intro hx
  obtain ⟨j, hj⟩ := exists_symm_apply_ne hσ
  obtain ⟨c, w, hπ⟩ := exists_distinctFiberProduct_π_eq_sigmaι D f J x
  have hcomp := congrArg (fun k ↦ k x) (distinctFiberProductPermIso_hom_π (desc D f) σ j)
  rw [Scheme.Hom.comp_apply] at hcomp
  have hπj := congrArg (distinctFiberProduct.π (desc D f) J j) hx
  have h : Sigma.ι D (c (σ.symm j)) (WidePullback.π (fun k ↦ f (c k)) (σ.symm j) w) =
      Sigma.ι D (c j) (WidePullback.π (fun k ↦ f (c k)) j w) := by
    rw [← hπ (σ.symm j), ← hcomp, hπj, hπ j]
  exact c.injective.ne hj (Sigma.mk.inj_iff.mp ((sigmaι_eq_iff ..).mp h)).1

/-- When `ι` is finite with `#ι < #J`, there are no `J`-tuples of distinct branches. -/
theorem isEmpty_distinctFiberProduct_sigmaDesc_of_card_lt [Finite ι]
    (hcard : Nat.card ι < Nat.card J) :
    IsEmpty (distinctFiberProduct (Sigma.desc f : (∐ D) ⟶ X) J) := by
  cases nonempty_fintype ι
  cases nonempty_fintype J
  simp only [Nat.card_eq_fintype_card] at hcard
  have : IsEmpty (J ↪ ι) := ⟨fun c ↦ absurd (Fintype.card_le_of_injective c c.injective)
    (not_le_of_gt hcard)⟩
  exact ⟨fun x ↦
    let ⟨c, _, _⟩ := sigmaι_jointly_surjective _ ((distinctFiberProductSigmaIso D f J).inv x)
    IsEmpty.false c⟩

end SigmaDecomposition

end TauCeti.AlgebraicGeometry
