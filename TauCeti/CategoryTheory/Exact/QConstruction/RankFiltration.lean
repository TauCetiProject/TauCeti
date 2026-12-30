/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
public import TauCeti.CategoryTheory.Exact.QConstruction
public import TauCeti.CategoryTheory.Exact.RankFunction
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Colimit
import TauCeti.CategoryTheory.Core
import TauCeti.CategoryTheory.Groupoid.Basic
import TauCeti.CategoryTheory.Groupoid.SingleObj
import TauCeti.CategoryTheory.Skeletal
import TauCeti.CategoryTheory.Skeletal.UniqueRepresentatives

/-!
# The rank filtration of the Q-construction

Let `ρ` be a rank function on an exact category, such as the rank of finitely generated projective
modules over a commutative domain. A morphism `X ⟶ Y` of Quillen's category `Q(E)` is a span
`X ↞ M ↣ Y`, so the rank of `X` is at most that of `Y`, with equality exactly when the morphism is
an isomorphism. Hence the objects of rank at most `m` form an increasing and exhaustive sequence of
full subcategories of `Q(E)`, the *rank filtration*, each of which is a sieve.

* The zeroth stage consists of the zero objects. It is equivalent to the terminal category, so its
  classifying space is contractible.
* The nerves of the stages are an increasing sequence of subcomplexes of the nerve of `Q(E)` with
  union the whole nerve; a chain of morphisms lies in the `m`-th one exactly when its last object
  has rank at most `m`. The inclusions between the stages are monomorphisms of nerves, by
  `CategoryTheory.ObjectProperty.mono_nerveMap_ιOfLE`. The homology of `Q(E)` is the filtered
  colimit of the homology of the stages.
* The `m`-th stratum, on the objects of rank exactly `m`, is a groupoid. It is equivalent to the
  groupoid of objects of `C` of rank `m` and their isomorphisms, and so to the disjoint union of the
  automorphism groups `Aut X`, for `X` running through representatives of the isomorphism classes
  of objects of rank `m`.

Quillen used this filtration to prove that the K-groups of a ring of algebraic integers are finitely
generated.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.rankFiltration ρ m`: the objects of rank at most `m`.
* `TauCeti.ExactStructure.QConstruction.isTerminalRankFiltrationZero`: every object of the zeroth
  stage is terminal.
* `TauCeti.ExactStructure.QConstruction.rankFiltrationZeroEquivalence`: the zeroth stage is the
  terminal category.
* `TauCeti.ExactStructure.QConstruction.nerveRankFiltration ρ`: the filtration of the nerve by
  subcomplexes.
* `TauCeti.ExactStructure.QConstruction.rankStratum ρ m`: the objects of rank `m`.
* `TauCeti.ExactStructure.QConstruction.rankStratumEquivalence`: the `m`-th stratum is the groupoid
  of objects of rank `m` and their isomorphisms.
* `TauCeti.ExactStructure.QConstruction.sigmaRankStratumEquivalence`: the `m`-th stratum is the
  disjoint union of the automorphism groups of representatives.
* `TauCeti.ExactStructure.QConstruction.equivSkeletonRankStratum`: such representatives also
  represent the isomorphism classes of the `m`-th stratum.
* `TauCeti.ExactStructure.QConstruction.uniqueSkeletonRankStratumZero`: the zeroth stratum has
  exactly one isomorphism class.

## Main results

* `TauCeti.ExactStructure.QConstruction.rank_le_of_hom`: Q-morphisms weakly increase the rank.
* `TauCeti.ExactStructure.QConstruction.isIso_iff_rank_eq`: a Q-morphism is an isomorphism exactly
  when its source and target have the same rank.
* `TauCeti.ExactStructure.QConstruction.iSup_rankFiltration` and
  `TauCeti.ExactStructure.QConstruction.iSup_nerveRankFiltration`: the filtrations are exhaustive.
* `TauCeti.ExactStructure.QConstruction.contractibleSpace_classifyingSpace_rankFiltration_zero`: the
  zeroth stage is contractible.
* `TauCeti.ExactStructure.QConstruction.mem_nerveRankFiltration_iff`: membership in a stage of the
  filtration of the nerve is tested on the last vertex.
* `TauCeti.ExactStructure.QConstruction.isColimitHomologyNerveRankFiltration`: the homology of the
  Q-construction is the colimit of the homology of the stages.

## References

* Daniel Quillen, *Finite generation of the groups `K_i` of rings of algebraic integers*, in
  *Algebraic K-theory I*, Lecture Notes in Mathematics **341** (1973), 179--198.
* Bruno Kahn, *Around Quillen's theorem A*, §4.1.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV, §6.
-/

public section

open CategoryTheory Limits ZeroObject Simplicial TauCeti.CategoryTheory

universe v u v' u'

namespace TauCeti.ExactStructure.QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} (ρ : E.RankFunction)

/-! ### Ranks along Q-morphisms -/

/-- **Every Q-morphism weakly increases the rank.** -/
theorem rank_le_of_hom {X Y : E.QConstruction} (f : X ⟶ Y) : ρ X.obj ≤ ρ Y.obj := by
  obtain ⟨X, rfl⟩ := mk_surjective E X
  obtain ⟨Y, rfl⟩ := mk_surjective E Y
  obtain ⟨M, p, hp, i, hi, -⟩ := homMk_surjective f
  exact (ρ.le_of_isDeflation hp).trans (ρ.le_of_isInflation hi)

/-- **A Q-morphism is an isomorphism exactly when its source and target have the same rank.** -/
theorem isIso_iff_rank_eq {X Y : E.QConstruction} (f : X ⟶ Y) :
    IsIso f ↔ ρ X.obj = ρ Y.obj := by
  refine ⟨fun _ ↦ (rank_le_of_hom ρ f).antisymm (rank_le_of_hom ρ (inv f)), fun h ↦ ?_⟩
  obtain ⟨X, rfl⟩ := mk_surjective E X
  obtain ⟨Y, rfl⟩ := mk_surjective E Y
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  simp only [obj_mk] at h
  have h₁ := ρ.le_of_isDeflation hp
  have h₂ := ρ.le_of_isInflation hi
  exact isIso_homMk_iff.2
    ⟨ρ.isIso_of_isDeflation_of_eq hp (by lia), ρ.isIso_of_isInflation_of_eq hi (by lia)⟩

/-! ### The stages -/

/-- The `m`-th stage of the **rank filtration** of the Q-construction: the objects of rank at
most `m`. -/
def rankFiltration (m : ℕ) : ObjectProperty E.QConstruction := fun X ↦ ρ X.obj ≤ m

variable {ρ} in
@[simp]
theorem rankFiltration_iff {m : ℕ} {X : E.QConstruction} :
    rankFiltration ρ m X ↔ ρ X.obj ≤ m :=
  Iff.rfl

/-- The stages of the rank filtration increase. -/
theorem rankFiltration_mono : Monotone (rankFiltration ρ) :=
  fun _ _ h _ hX ↦ le_trans hX h

variable {ρ} in
/-- The stages of the rank filtration are sieves: an object with a Q-morphism to an object of the
`m`-th stage lies in the `m`-th stage. -/
theorem rankFiltration_of_hom {m : ℕ} {X Y : E.QConstruction} (f : X ⟶ Y)
    (hY : rankFiltration ρ m Y) : rankFiltration ρ m X :=
  rankFiltration_iff.2 ((rank_le_of_hom ρ f).trans (rankFiltration_iff.1 hY))

instance (m : ℕ) : (rankFiltration ρ m).IsClosedUnderIsomorphisms where
  of_iso e hX := rankFiltration_of_hom e.inv hX

/-- **The rank filtration is exhaustive.** -/
@[simp]
theorem iSup_rankFiltration : ⨆ m, rankFiltration ρ m = ⊤ := by
  ext X
  simpa using ⟨ρ X.obj, le_rfl⟩

/-- **The zeroth stage of the rank filtration** consists of the zero objects. -/
theorem rankFiltration_zero : rankFiltration ρ 0 = fun X ↦ IsZero X.obj := by
  ext X
  simp

/-- **Every object of the zeroth stage of the rank filtration is terminal**: any two zero objects
are joined by exactly one Q-morphism. -/
noncomputable def isTerminalRankFiltrationZero (X : (rankFiltration ρ 0).FullSubcategory) :
    IsTerminal X :=
  have hzero (Y : (rankFiltration ρ 0).FullSubcategory) : IsZero Y.obj.obj := by
    simpa using rankFiltration_iff.1 Y.property
  -- `mk E Z.obj = Z` holds by definition (`mk_obj`).
  IsTerminal.ofUniqueHom
    (fun Y ↦ ObjectProperty.homMk (ofIso ((hzero Y).iso (hzero X))).hom) fun Y _ ↦
      ObjectProperty.hom_ext _ ((subsingleton_hom_of_isZero Y.obj.obj (hzero X)).elim _ _)

/-- **The zeroth stage of the rank filtration is the terminal category**, embedded as the zero
object. -/
noncomputable def rankFiltrationZeroEquivalence :
    (rankFiltration ρ 0).FullSubcategory ≌ Discrete PUnit.{u' + 1} where
  functor := Functor.star _
  inverse := Functor.fromPUnit ⟨mk E 0, by simpa using isZero_zero C⟩
  unitIso := NatIso.ofComponents
    (fun X ↦ (isTerminalRankFiltrationZero ρ X).uniqueUpToIso (isTerminalRankFiltrationZero ρ _))
    fun _ ↦ (isTerminalRankFiltrationZero ρ _).hom_ext _ _
  counitIso := Functor.punitExt _ _
  functor_unitIso_comp _ := Subsingleton.elim _ _

@[simp]
theorem rankFiltrationZeroEquivalence_functor :
    (rankFiltrationZeroEquivalence.{v, u, u'} ρ).functor = Functor.star _ :=
  (rfl)

@[simp]
theorem rankFiltrationZeroEquivalence_inverse :
    (rankFiltrationZeroEquivalence.{v, u, u'} ρ).inverse =
      Functor.fromPUnit ⟨mk E 0, by simpa using isZero_zero C⟩ :=
  (rfl)

/-- **The zeroth stage of the rank filtration is contractible**, since it has a terminal object. -/
instance contractibleSpace_classifyingSpace_rankFiltration_zero :
    ContractibleSpace (classifyingSpace (rankFiltration ρ 0).FullSubcategory) :=
  (isTerminalRankFiltrationZero ρ ⟨mk E 0, by simpa using isZero_zero C⟩)
    |>.contractibleSpace_classifyingSpace

/-! ### The filtration of the nerve -/

/-- The **rank filtration of the nerve** of the Q-construction by subcomplexes: the `m`-th
subcomplex consists of the chains of Q-morphisms between objects of rank at most `m`. -/
noncomputable def nerveRankFiltration : ℕ →o (nerve E.QConstruction).Subcomplex where
  toFun m := (nerve E.QConstruction).fullEnhancedSubcategory
    fun x ↦ rankFiltration ρ m (nerveEquiv x)
  monotone' _ _ h := SSet.fullEnhancedSubcategory_mono fun _ ↦ rankFiltration_mono ρ h _

/-- A chain `X₀ ⟶ ⋯ ⟶ Xₙ` of Q-morphisms lies in the `m`-th stage of the rank filtration exactly
when its last object has rank at most `m`. -/
@[simp]
theorem mem_nerveRankFiltration_iff {m n : ℕ} (x : (nerve E.QConstruction) _⦋n⦌) :
    x ∈ (nerveRankFiltration ρ m).obj _ ↔ ρ (x.obj (Fin.last n)).obj ≤ m := by
  -- The `i`-th vertex of a simplex `x` of the nerve is `x.obj i` by definition.
  refine (SSet.mem_fullEnhancedSubcategory_obj_iff_forall_fin _ x).trans
    ⟨fun h ↦ h (Fin.last n), fun h i ↦ ?_⟩
  exact rankFiltration_of_hom (x.map (homOfLE (Fin.le_last i))) h

/-- The rank filtration of the nerve is exhaustive. -/
@[simp]
theorem iSup_nerveRankFiltration : ⨆ m, nerveRankFiltration ρ m = ⊤ := by
  refine top_le_iff.1 fun ⟨n⟩ x _ ↦ ?_
  induction n using SimplexCategory.rec with | _ n =>
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨_, (mem_nerveRankFiltration_iff ρ x).2 le_rfl⟩

/-- The `m`-th stage of the rank filtration of the nerve is the nerve of the `m`-th stage. -/
noncomputable def nerveRankFiltrationIso (m : ℕ) :
    nerve (rankFiltration ρ m).FullSubcategory ≅ (nerveRankFiltration ρ m : SSet) :=
  (rankFiltration ρ m).nerveFullSubcategoryIso

/-- Under `nerveRankFiltrationIso`, the inclusion of a stage of the rank filtration of the nerve is
the nerve of the inclusion of the stage. -/
@[reassoc (attr := simp)]
theorem nerveRankFiltrationIso_hom_ι (m : ℕ) :
    (nerveRankFiltrationIso ρ m).hom ≫ (nerveRankFiltration ρ m).ι =
      nerveMap (rankFiltration ρ m).ι :=
  (rankFiltration ρ m).nerveFullSubcategoryIso_hom_ι

/-- Under `nerveRankFiltrationIso`, the inclusions between the stages of the rank filtration of the
nerve are the nerves of the inclusions between the stages. -/
@[reassoc]
theorem nerveRankFiltrationIso_hom_homOfLE {m n : ℕ} (h : m ≤ n) :
    (nerveRankFiltrationIso ρ m).hom ≫
        SSet.Subcomplex.homOfLE ((nerveRankFiltration ρ).monotone h) =
      nerveMap (ObjectProperty.ιOfLE (rankFiltration_mono ρ h)) ≫
        (nerveRankFiltrationIso ρ n).hom :=
  ObjectProperty.nerveFullSubcategoryIso_hom_homOfLE (rankFiltration_mono ρ h)

/-- The nerve of the Q-construction is the colimit of the stages of its rank filtration. -/
noncomputable def isColimitNerveRankFiltration :
    IsColimit (SSet.Subcomplex.ιCocone (nerveRankFiltration ρ)) :=
  SSet.Subcomplex.isColimitιCocone (iSup_nerveRankFiltration ρ)

/-- **The homology of the Q-construction is the filtered colimit of the homology of the stages** of
its rank filtration. -/
noncomputable def isColimitHomologyNerveRankFiltration {A : Type u'} [Category.{v'} A] [Abelian A]
    [HasCoproducts.{max u v} A] [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    (R : A) (n : ℕ) :
    IsColimit ((SSet.homologyFunctor R n).mapCocone
      (SSet.Subcomplex.ιCocone (nerveRankFiltration ρ))) :=
  isColimitOfPreserves _ (isColimitNerveRankFiltration ρ)

/-! ### The strata -/

/-- The `m`-th **stratum** of the rank filtration: the objects of rank `m`. -/
def rankStratum (m : ℕ) : ObjectProperty E.QConstruction := fun X ↦ ρ X.obj = m

variable {ρ} in
@[simp]
theorem rankStratum_iff {m : ℕ} {X : E.QConstruction} : rankStratum ρ m X ↔ ρ X.obj = m :=
  Iff.rfl

instance (m : ℕ) : (rankStratum ρ m).IsClosedUnderIsomorphisms where
  of_iso e hX := ((isIso_iff_rank_eq ρ e.hom).1 inferInstance).symm.trans hX

/-- The strata are the successive differences of the rank filtration. -/
theorem rankFiltration_succ (m : ℕ) :
    rankFiltration ρ (m + 1) = rankFiltration ρ m ⊔ rankStratum ρ (m + 1) := by
  ext X
  simp [Nat.le_succ_iff]

/-- A stage of the rank filtration is disjoint from the later strata. -/
theorem disjoint_rankFiltration_rankStratum {m n : ℕ} (h : m < n) :
    Disjoint (rankFiltration ρ m) (rankStratum ρ n) := by
  refine Pi.disjoint_iff.2 fun X ↦ Prop.disjoint_iff.2 ?_
  simp only [rankFiltration_iff, rankStratum_iff]
  lia

/-- **The strata of the rank filtration are groupoids.** -/
instance isGroupoid_rankStratum (m : ℕ) : IsGroupoid (rankStratum ρ m).FullSubcategory where
  all_isIso {X Y} f := by
    have : IsIso ((rankStratum ρ m).ι.map f) :=
      (isIso_iff_rank_eq ρ f.hom).2 (X.property.trans Y.property.symm)
    exact isIso_of_reflects_iso f (rankStratum ρ m).ι

/-- The functor from the groupoid of objects of `C` of rank `m` and their isomorphisms to the
`m`-th stratum of the rank filtration. -/
@[expose, simps! obj_obj map_hom]
-- Exposed since the type of `coreToRankStratum_map_hom` is only correct up to unfolding objects.
noncomputable def coreToRankStratum (m : ℕ) :
    Core (ρ.objectsOfRank m).FullSubcategory ⥤ (rankStratum ρ m).FullSubcategory :=
  (rankStratum ρ m).lift ((ρ.objectsOfRank m).ι.core ⋙ QConstruction.coreFunctor E) fun X ↦
    rankStratum_iff.2 (ρ.objectsOfRank_iff.1 X.of.property)

instance (m : ℕ) : (coreToRankStratum ρ m).IsEquivalence where
  faithful := .of_comp_iso (H := (ρ.objectsOfRank m).ι.core ⋙ QConstruction.coreFunctor E)
    ((rankStratum ρ m).liftCompιIso _ _)
  full.map_surjective {X Y} f := by
    obtain ⟨e, he⟩ := (isIso_iff_exists_iso (X := X.of.obj) (Y := Y.of.obj) f.hom).1
      ((ObjectProperty.isIso_hom_iff f).2 inferInstance)
    refine ⟨.mk ((ρ.objectsOfRank m).fullyFaithfulι.preimageIso e), ObjectProperty.hom_ext _ ?_⟩
    rw [coreToRankStratum_map_hom, he, ofIso_hom]
    -- Both sides are the Q-morphism of the inflation `e.hom`; their types agree by
    -- `coreToRankStratum_obj_obj`, which holds by definition.
    rfl
  -- The functor sends the object `Z` to `mk E Z`, and `mk E Y.obj = Y`, both by definition
  -- (`coreToRankStratum_obj_obj`, `mk_obj`).
  essSurj.mem_essImage X :=
    ⟨.mk ⟨X.obj.obj, ρ.objectsOfRank_iff.2 (rankStratum_iff.1 X.property)⟩, ⟨Iso.refl _⟩⟩

/-- **The `m`-th stratum of the rank filtration is the groupoid of objects of rank `m`** and their
isomorphisms. -/
noncomputable def rankStratumEquivalence (m : ℕ) :
    Core (ρ.objectsOfRank m).FullSubcategory ≌ (rankStratum ρ m).FullSubcategory :=
  (coreToRankStratum ρ m).asEquivalence

@[simp]
theorem rankStratumEquivalence_functor (m : ℕ) :
    (rankStratumEquivalence ρ m).functor = coreToRankStratum ρ m :=
  (rfl)

section Sigma

variable {ρ} {m : ℕ} {ι : Type*} (X : ι → C) {G : ι → Type*} [∀ i, Group (G i)]
  (φ : ∀ i, G i ≃* Aut (X i)) (hm : ∀ i, ρ (X i) = m)
  (hX : ∀ Y : C, ρ Y = m → ∃! i, Nonempty (X i ≅ Y))

/-- Representatives `X i` of the isomorphism classes of objects of rank `m`, in the groupoid of
these objects. -/
private abbrev coreMk (i : ι) : Core (ρ.objectsOfRank m).FullSubcategory :=
  .mk ⟨X i, ρ.objectsOfRank_iff.2 (hm i)⟩

/-- The identification of `G i` with the vertex group at `X i`. -/
private noncomputable def mulEquivEndCoreMk (i : ι) : G i ≃* End (coreMk X hm i) :=
  (φ i).trans (((ρ.objectsOfRank m).fullyFaithfulι.autMulEquivOfFullyFaithful _).symm.trans
    ((Core.autMulEquiv (coreMk X hm i)).symm.trans (CategoryTheory.Groupoid.autMulEquivEnd _)))

private theorem mulEquivEndCoreMk_apply {i : ι} (g : G i) :
    (mulEquivEndCoreMk X φ hm i g).asHom.iso.hom.hom = (φ i g).asIso.hom := by
  -- `simp` alone replaces `(coreMk X hm i).of.obj` by `X i` inside the types, and then the lemmas
  -- on the factors no longer apply. So the factors are evaluated one by one.
  rw [mulEquivEndCoreMk, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
    CategoryTheory.Groupoid.autMulEquivEnd_apply, Core.autMulEquiv_symm_apply_asIso]
  simp only [Core.isoMk_hom_iso]
  rw [Functor.FullyFaithful.autMulEquivOfFullyFaithful_symm_apply_asIso_hom]
  simp

include hX in
private theorem existsUnique_nonempty_coreMk_iso (Y : Core (ρ.objectsOfRank m).FullSubcategory) :
    ∃! i, Nonempty (coreMk X hm i ≅ Y) :=
  (existsUnique_congr fun _ ↦ ⟨fun ⟨e⟩ ↦ ⟨(Core.inclusion _ ⋙ ObjectProperty.ι _).mapIso e⟩,
    fun ⟨e⟩ ↦ ⟨Core.isoMk ((ρ.objectsOfRank m).fullyFaithfulι.preimageIso e)⟩⟩).2
    (hX Y.of.obj (ρ.objectsOfRank_iff.1 Y.of.property))

/-- **The `m`-th stratum of the rank filtration is the disjoint union of the one-object categories
of the automorphism groups `Aut X`**, for `X` running through representatives of the isomorphism
classes of objects of rank `m`. The groups are given up to isomorphisms `φ i : G i ≃* Aut (X i)`.
The equivalence sends the object of index `i` to `X i`
(`sigmaRankStratumEquivalence_functor_obj`) and `g : G i` to the automorphism `φ i g`
(`sigmaRankStratumEquivalence_functor_map`). -/
noncomputable def sigmaRankStratumEquivalence :
    (Σ i, SingleObj (G i)) ≌ (rankStratum ρ m).FullSubcategory :=
  (Groupoid.sigmaSingleObjEquivalence (coreMk X hm) (mulEquivEndCoreMk X φ hm)
    (existsUnique_nonempty_coreMk_iso X hm hX)).trans (rankStratumEquivalence ρ m)

private theorem sigmaRankStratumEquivalence_functor :
    (sigmaRankStratumEquivalence X φ hm hX).functor =
      (Sigma.desc fun i ↦ SingleObj.functor (mulEquivEndCoreMk X φ hm i).toMonoidHom) ⋙
        coreToRankStratum ρ m := by
  rw [sigmaRankStratumEquivalence, Equivalence.trans_functor,
    Groupoid.sigmaSingleObjEquivalence_functor, rankStratumEquivalence_functor]

@[simp]
theorem sigmaRankStratumEquivalence_functor_obj (i : ι) (a : SingleObj (G i)) :
    ((sigmaRankStratumEquivalence X φ hm hX).functor.obj ⟨i, a⟩).obj = mk E (X i) := by
  simp [sigmaRankStratumEquivalence_functor]

/-- The equivalence `sigmaRankStratumEquivalence` sends `g : G i` to the automorphism `φ i g`. -/
theorem sigmaRankStratumEquivalence_functor_map (i : ι) (g : G i) :
    ((sigmaRankStratumEquivalence X φ hm hX).functor.map
        (.mk (C := fun i ↦ SingleObj (G i)) (SingleObj.toEnd (G i) g).asHom)).hom =
      eqToHom (sigmaRankStratumEquivalence_functor_obj X φ hm hX i _) ≫
        (ofIso (φ i g).asIso).hom ≫
          eqToHom (sigmaRankStratumEquivalence_functor_obj X φ hm hX i _).symm := by
  refine (Functor.congr_hom (congrArg (· ⋙ (rankStratum ρ m).ι)
    (sigmaRankStratumEquivalence_functor X φ hm hX)) _).trans ?_
  congr 2
  -- On the summand of index `i` the functor is `SingleObj.functor` of `mulEquivEndCoreMk X φ hm i`,
  -- followed by `coreToRankStratum ρ m`. Both are evaluated on morphisms by definition, down to
  -- `coreFunctor E`, which `coreFunctor_map` evaluates.
  exact (coreFunctor_map _).trans
    (congrArg (fun e ↦ (ofIso e).hom) (Iso.ext (mulEquivEndCoreMk_apply X φ hm g)))

/-- Representatives `X i` of the isomorphism classes of objects of rank `m` also represent the
isomorphism classes of the `m`-th stratum of the rank filtration. -/
noncomputable def equivSkeletonRankStratum : ι ≃ Skeleton (rankStratum ρ m).FullSubcategory :=
  (equivSkeletonOfExistsUnique (coreMk X hm) (existsUnique_nonempty_coreMk_iso X hm hX)).trans
    (rankStratumEquivalence ρ m).skeletonIsoCat.objEquiv

@[simp]
theorem equivSkeletonRankStratum_apply (i : ι) :
    equivSkeletonRankStratum X hm hX i =
      toSkeleton ⟨mk E (X i), rankStratum_iff.2 (hm i)⟩ := by
  rw [equivSkeletonRankStratum, Equiv.trans_apply, equivSkeletonOfExistsUnique_apply]
  -- For an equivalence `e`, `e.skeletonIsoCat` is `e.functor.mapSkeleton` on objects by definition.
  refine ((rankStratumEquivalence ρ m).functor.mapSkeleton_obj_toSkeleton _).trans ?_
  rw [rankStratumEquivalence_functor]
  exact congrArg toSkeleton (ObjectProperty.FullSubcategory.ext (coreToRankStratum_obj_obj ..))

/-- The class of an object `P` of the `m`-th stratum corresponds to the index `i` with `X i ≅ P`. -/
@[simp]
theorem equivSkeletonRankStratum_symm_toSkeleton_eq_iff {P : (rankStratum ρ m).FullSubcategory}
    {i : ι} : (equivSkeletonRankStratum X hm hX).symm (toSkeleton P) = i ↔
      Nonempty (X i ≅ P.obj.obj) := by
  rw [Equiv.symm_apply_eq, equivSkeletonRankStratum_apply, eq_comm,
    ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ P.property]
  obtain ⟨Y, hY⟩ := mk_surjective E P.obj
  rw [← hY, obj_mk]
  exact ⟨fun ⟨e⟩ ↦ ((isIso_iff_exists_iso e.hom).1 e.isIso_hom).nonempty,
    fun ⟨e⟩ ↦ ⟨ofIso e⟩⟩

end Sigma

/-- The zeroth stratum has exactly one isomorphism class, that of the zero object. -/
noncomputable instance uniqueSkeletonRankStratumZero :
    Unique (Skeleton (rankStratum ρ 0).FullSubcategory) :=
  (equivSkeletonRankStratum (ρ := ρ) (fun _ : Unit ↦ (0 : C))
    (fun _ ↦ ρ.map_eq_zero_iff.2 (isZero_zero C)) fun _ hY ↦
      ⟨(), ⟨(ρ.map_eq_zero_iff.1 hY).isoZero.symm⟩, fun _ _ ↦ rfl⟩).symm.unique

end TauCeti.ExactStructure.QConstruction
