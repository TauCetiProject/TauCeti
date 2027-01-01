/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Basis
public import TauCeti.LinearAlgebra.Basis.SumCoords
public import TauCeti.LinearAlgebra.Charpoly.Quotient
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Rep.Tensor.ShortExact
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.RepresentationTheory.Rep.Ihom

/-!
# The augmentation subrepresentation of a free-module action

For a monoid action on `X`, the augmentation subrepresentation of `k[X]` consists of the vectors
whose coefficients sum to zero. For a group action on finite `X`, the sum of the standard basis
vectors spans an invariant subrepresentation, called the invariant line. Both constructions are
defined over any semiring. If `X` is nonempty, the invariant line is equivalent to the trivial
representation on `k`: every coordinate of a vector in the line is its scalar coefficient.

Over a ring, the coefficient sum is a morphism from the permutation representation to the
trivial representation. When `X` is nonempty its kernel inclusion gives the short exact sequence
`0 → ker(sum) → k[X] → k → 0`, whether or not it splits equivariantly. Over a commutative ring
and for a group action, multiplying by the coefficient sum gives the constant cochains
`M ⟶ Homₖ(k[X], M)` of any representation `M`.

The augmentation subrepresentation is free over any ring. For finite `X` over a ring satisfying
the strong rank condition, it has rank `|X| - 1`.
Over any ring where `|X|` is a unit, the invariant line complements it. The equivalence
`TauCeti.ofMulActionEquivProdAugmentation` expresses this splitting: its first component is the
average of the coefficients, and its second subtracts that multiple of the sum of the standard
basis. For empty `X`, both subrepresentations are zero and are still complementary.

For finite nonempty `X` over a commutative ring, the trivial quotient in the augmentation
sequence contributes a factor `X - 1` to the characteristic polynomial of each action on `k[X]`.
Reading off the trace gives the character of the augmentation subrepresentation as the character
of `k[X]` minus `1`, even when `|X|` is not a unit in `k`.
These constructions underlie the standard representation of the symmetric group.

## Main definitions and results

* `TauCeti.augmentationSubrepresentation`: the kernel of the coefficient sum.
* `TauCeti.permutationAugmentation`: the coefficient sum as a representation morphism.
* `TauCeti.permutationAugmentationTensor`: the projection `k[X] ⊗ A ⟶ A` for a representation `A`.
* `TauCeti.permutationAugmentationSequence_shortExact`: the augmentation sequence is short exact
  when the permutation set is nonempty.
* `TauCeti.constCochain`: the constant cochains `M ⟶ Homₖ(k[X], M)`, `m ↦ (x ↦ ε(x) • m)`.
* `TauCeti.permutationSum` and `TauCeti.invariantLine`: the sum of the standard basis and its span.
* `TauCeti.invariantLineEquivTrivial`: the invariant line as the trivial representation on `k`.
* `TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`: the two subrepresentations
  are complementary exactly when `X` is empty or its cardinality is a unit in the coefficient ring.
* `TauCeti.ofMulActionEquivProdAugmentation`: the explicit splitting as trivial plus augmentation.
* `TauCeti.augmentationProjectionOfIsUnit`: the equivariant projection onto the augmentation
  subrepresentation along the invariant line.
* `TauCeti.augmentationLinearCombination`: the combinations `∑ₓ cₓ • s x` of a family `s`, with
  coefficients summing to zero; `TauCeti.range_augmentationLinearCombination` shows that they are
  all combinations of `s` when `s` sums to zero and `|X|` is a unit.
* `TauCeti.dualRestrict_augmentationSubrepresentation_eq_zero_iff`: the linear forms vanishing on
  the augmentation subrepresentation are the multiples of the coefficient sum.
* `TauCeti.finrank_augmentationSubrepresentation`: the dimension is `|X| - 1`.
* `TauCeti.character_augmentationSubrepresentation`: the character is the free-module character
  minus `1`.
* `TauCeti.charpoly_augmentationSubrepresentation_mul_X_sub_one`: the characteristic polynomial
  times `X - 1` is the free-module characteristic polynomial.

## Implementation notes

The augmentation is `Module.Basis.sumCoords` for `MonoidAlgebra.basis X k`. This linear map
requires no multiplication on `X`, unlike the ring homomorphism augmenting a monoid algebra.
The two maps agree when `X` is a monoid: both send `single x a` to `a`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.3.
-/

public section

namespace TauCeti

open CategoryTheory

/-! ### The augmentation subrepresentation -/

section Subrep

variable (k : Type*) [Semiring k] (G X : Type*) [Monoid G] [MulAction G X]

/-- The coefficient sum is invariant under the induced action on the free module. -/
@[simp]
theorem sumCoords_basis_ofMulAction (g : G) (v : MonoidAlgebra k X) :
    (MonoidAlgebra.basis X k).sumCoords (Representation.ofMulAction k G X g v) =
      (MonoidAlgebra.basis X k).sumCoords v := by
  have hcoeff : (Representation.ofMulAction k G X g v).coeff =
      Finsupp.mapDomain (g • ·) v.coeff := by
    simp [Representation.ofMulAction_def]
  simp only [Module.Basis.coe_sumCoords, MonoidAlgebra.basis_repr, hcoeff]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- The **augmentation subrepresentation** of `k[X]`: the elements whose coefficients sum to
zero. -/
noncomputable def augmentationSubrepresentation :
    Subrepresentation (Representation.ofMulAction k G X) where
  toSubmodule := LinearMap.ker (MonoidAlgebra.basis X k).sumCoords
  apply_mem_toSubmodule g v hv := by
    simpa only [LinearMap.mem_ker, sumCoords_basis_ofMulAction] using hv

@[simp]
theorem toSubmodule_augmentationSubrepresentation :
    (augmentationSubrepresentation k G X).toSubmodule =
      LinearMap.ker (MonoidAlgebra.basis X k).sumCoords :=
  -- `(rfl)`, not `rfl`: the body of `augmentationSubrepresentation` is not `@[expose]`d, so this
  -- must not be inferred `@[defeq]`.
  (rfl)

variable {k G X}

@[simp]
theorem mem_augmentationSubrepresentation_iff {v : MonoidAlgebra k X} :
    v ∈ augmentationSubrepresentation k G X ↔ (MonoidAlgebra.basis X k).sumCoords v = 0 :=
  Iff.rfl

/-- For finite `X`, a vector lies in the augmentation subrepresentation exactly when its
coordinates sum to zero. -/
theorem mem_augmentationSubrepresentation_iff_sum_coeff [Fintype X] {v : MonoidAlgebra k X} :
    v ∈ augmentationSubrepresentation k G X ↔ ∑ x, v.coeff x = 0 := by
  simp

end Subrep

section AugmentationMap

universe u

variable (k : Type u) [Ring k] (G : Type*) (X : Type u) [Monoid G] [MulAction G X]

/-- The coefficient sum as a morphism from the permutation representation to the trivial
representation on the scalars. -/
noncomputable def permutationAugmentation :
    Rep.ofMulAction k G X ⟶ Rep.trivial k G k :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (MonoidAlgebra.basis X k).sumCoords fun g v => sumCoords_basis_ofMulAction k G X g v

/-- The permutation augmentation evaluates to the sum of the coefficients. -/
@[simp]
theorem permutationAugmentation_apply (v : MonoidAlgebra k X) :
    (permutationAugmentation k G X).hom v = (MonoidAlgebra.basis X k).sumCoords v :=
  (rfl)

/-- The permutation augmentation sends `r` times the basis vector at `x` to `r`. -/
@[simp]
theorem permutationAugmentation_hom_single (x : X) (r : k) :
    (dsimp% only ((permutationAugmentation k G X).hom (MonoidAlgebra.single x r))) = r := by
  rw [permutationAugmentation_apply]
  simp only [Module.Basis.coe_sumCoords, MonoidAlgebra.basis_repr, MonoidAlgebra.coeff_single,
    id_eq, Finsupp.sum_single_index]

/-- Read on coefficients, the permutation augmentation sums the coefficients. -/
theorem forget₂_map_permutationAugmentation :
    (forget₂ (Rep k G) (ModuleCat k)).map (permutationAugmentation k G X) =
      (MonoidAlgebra.coeffLinearEquiv k).toModuleIso.hom ≫
        ModuleCat.ofHom (Finsupp.linearCombination k fun _ ↦ (1 : k)) := by
  refine ModuleCat.hom_ext ((MonoidAlgebra.basis X k).ext fun x ↦ ?_)
  simp only [Rep.forget₂_moduleCat_map, ModuleCat.hom_ofHom, ModuleCat.hom_comp,
    LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
  rw [permutationAugmentation_apply]
  simp

/-- For a nonempty permutation set, augmentation is surjective. -/
instance permutationAugmentation_epi [Nonempty X] : Epi (permutationAugmentation k G X) :=
  (Rep.epi_iff_surjective _).2 (MonoidAlgebra.basis X k).sumCoords_surjective

end AugmentationMap

section AugmentationTensor

open MonoidalCategory TensorProduct

universe u

variable {k : Type u} {G : Type*} [CommRing k] [Monoid G]

/-- The projection `k[X] ⊗ A ⟶ A`, `[x] ⊗ a ↦ a`: the permutation augmentation tensored with a
representation `A`. -/
noncomputable def permutationAugmentationTensor (X : Type u) [MulAction G X] (A : Rep.{u} k G) :
    Rep.ofMulAction k G X ⊗ A ⟶ A :=
  permutationAugmentation k G X ▷ A ≫ (λ_ A).hom

/-- The projection `k[X] ⊗ A ⟶ A` multiplies `a` by the sum of the coefficients of `v`. The coercion
is stated at `simp`'s normal form of the action on `k[X] ⊗ A`, so that `simp` can use this lemma. -/
@[simp]
theorem permutationAugmentationTensor_hom_tmul {X : Type u} [MulAction G X] (A : Rep.{u} k G)
    (v : MonoidAlgebra k X) (a : A) :
    @DFunLike.coe
        (Representation.IntertwiningMap ((Representation.ofMulAction k G X).tprod A.ρ) A.ρ) _ _ _
        (permutationAugmentationTensor X A).hom (v ⊗ₜ[k] a) =
      (MonoidAlgebra.basis X k).sumCoords v • a := by
  rw [← permutationAugmentation_apply k G X v]
  simp [permutationAugmentationTensor]

/-- The linear map underlying the projection `k[X] ⊗ A ⟶ A` is `v ⊗ a ↦ (∑ₓ vₓ) • a`. -/
@[simp]
theorem permutationAugmentationTensor_hom_toLinearMap {X : Type u} [MulAction G X]
    (A : Rep.{u} k G) :
    (permutationAugmentationTensor X A).hom.toLinearMap =
      TensorProduct.lift (LinearMap.lsmul k A ∘ₗ (MonoidAlgebra.basis X k).sumCoords) :=
  TensorProduct.ext' fun v a ↦ by simp

/-- The projection `k[X] ⊗ A ⟶ A` is natural in `A`. -/
@[reassoc]
theorem whiskerLeft_comp_permutationAugmentationTensor {X : Type u} [MulAction G X]
    {A B : Rep.{u} k G} (f : A ⟶ B) :
    Rep.ofMulAction k G X ◁ f ≫ permutationAugmentationTensor X B =
      permutationAugmentationTensor X A ≫ f := by
  rw [permutationAugmentationTensor, permutationAugmentationTensor, whisker_exchange_assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) (leftUnitor_naturality f)

/-- For a nonempty permutation set, the projection `k[X] ⊗ A ⟶ A` is surjective. -/
instance epi_permutationAugmentationTensor {X : Type u} [MulAction G X] [Nonempty X]
    (A : Rep.{u} k G) : Epi (permutationAugmentationTensor X A) :=
  (Rep.epi_iff_surjective _).2 fun a ↦
    ⟨MonoidAlgebra.basis X k (Classical.arbitrary X) ⊗ₜ[k] a, by simp⟩

end AugmentationTensor

section SubrepRing

variable {k : Type*} [Ring k] {G X : Type*} [Monoid G] [MulAction G X]

/-- A difference of two standard basis vectors has vanishing augmentation. -/
theorem single_sub_single_mem_augmentationSubrepresentation (x y : X) :
    (MonoidAlgebra.single x 1 - MonoidAlgebra.single y 1 : MonoidAlgebra k X) ∈
      augmentationSubrepresentation k G X := by
  rw [mem_augmentationSubrepresentation_iff, map_sub]
  simp

/-- The augmentation subrepresentation is free over any ring, even when `X` is empty. -/
instance : Module.Free k (augmentationSubrepresentation k G X).toSubmodule := by
  rw [toSubmodule_augmentationSubrepresentation]
  infer_instance

/-- The augmentation subrepresentation on a finite set is finitely generated over any ring. -/
instance [Finite X] :
    Module.Finite k (augmentationSubrepresentation k G X).toSubmodule := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hbot : (augmentationSubrepresentation k G X).toSubmodule = ⊥ :=
      Submodule.eq_bot_iff _ |>.mpr fun v _ =>
        MonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext fun x => isEmptyElim x)
    rw [hbot]
    infer_instance
  · rw [toSubmodule_augmentationSubrepresentation,
      (MonoidAlgebra.basis X k).ker_sumCoords_eq_span (Classical.arbitrary X)]
    exact Module.Finite.span_of_finite k (Set.finite_range _)

end SubrepRing

/-! ### Linear forms on the augmentation subrepresentation -/

section DualRestrict

variable {k : Type*} [CommRing k] {G X : Type*} [Monoid G] [MulAction G X]

/-- The coefficient sum vanishes on the augmentation subrepresentation. -/
@[simp]
theorem dualRestrict_augmentationSubrepresentation_sumCoords :
    (augmentationSubrepresentation k G X).toSubmodule.dualRestrict
      (MonoidAlgebra.basis X k).sumCoords = 0 :=
  LinearMap.ext fun v ↦ by
    rw [Submodule.dualRestrict_apply, LinearMap.zero_apply]
    exact mem_augmentationSubrepresentation_iff.1 v.property

/-- A linear form on `k[X]` vanishes on the augmentation subrepresentation exactly when it is a
multiple of the coefficient sum. No hypothesis on `k` or `X` is needed. -/
theorem dualRestrict_augmentationSubrepresentation_eq_zero_iff
    {φ : Module.Dual k (MonoidAlgebra k X)} :
    (augmentationSubrepresentation k G X).toSubmodule.dualRestrict φ = 0 ↔
      φ ∈ k ∙ (MonoidAlgebra.basis X k).sumCoords := by
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩
  · rcases isEmpty_or_nonempty X with hX | hX
    · exact Submodule.mem_span_singleton.2 ⟨0, (MonoidAlgebra.basis X k).ext fun x ↦ hX.elim x⟩
    -- `φ` takes the same value on every standard basis vector, since it kills their differences.
    refine Submodule.mem_span_singleton.2
      ⟨φ (MonoidAlgebra.single hX.some 1), (MonoidAlgebra.basis X k).ext fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hφ
      ⟨_, single_sub_single_mem_augmentationSubrepresentation (G := G) x hX.some⟩
    rw [Submodule.dualRestrict_apply, LinearMap.zero_apply, map_sub, sub_eq_zero] at hx
    simp [hx]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    rw [map_smul, dualRestrict_augmentationSubrepresentation_sumCoords, smul_zero]

end DualRestrict

/-! ### The augmentation sequence -/

section Sequence

universe u

variable (k : Type u) [Ring k] (G : Type*) (X : Type u) [Monoid G] [MulAction G X]

/-- The permutation augmentation sequence `ker(sum) → k[X] → k`. -/
noncomputable def permutationAugmentationSequence : ShortComplex (Rep k G) :=
  ShortComplex.mk (Rep.ofHom (augmentationSubrepresentation k G X).subtype)
    (permutationAugmentation k G X) (by
      ext v
      simpa [permutationAugmentation_apply k G X] using
        (mem_augmentationSubrepresentation_iff (k := k) (G := G)).mp v.property)

/-- The permutation augmentation sequence consists of the inclusion and coefficient sum. -/
theorem permutationAugmentationSequence_def :
    permutationAugmentationSequence k G X =
      ShortComplex.mk (Rep.ofHom (augmentationSubrepresentation k G X).subtype)
        (permutationAugmentation k G X) (by
          ext v
          simpa [permutationAugmentation_apply k G X] using
            (mem_augmentationSubrepresentation_iff (k := k) (G := G)).mp v.property) :=
  (rfl)

/-- The first term of the permutation augmentation sequence is the augmentation
subrepresentation. -/
@[simp]
theorem permutationAugmentationSequence_X₁ :
    (permutationAugmentationSequence k G X).X₁ =
      Rep.of (augmentationSubrepresentation k G X).toRepresentation :=
  (rfl)

/-- The middle term of the permutation augmentation sequence is the permutation representation. -/
@[simp]
theorem permutationAugmentationSequence_X₂ :
    (permutationAugmentationSequence k G X).X₂ = Rep.ofMulAction k G X :=
  (rfl)

/-- The last term of the permutation augmentation sequence is the trivial representation on `k`. -/
@[simp]
theorem permutationAugmentationSequence_X₃ :
    (permutationAugmentationSequence k G X).X₃ = Rep.trivial k G k :=
  (rfl)

/-- The first map of the permutation augmentation sequence is the kernel inclusion. -/
@[simp]
theorem permutationAugmentationSequence_f :
    HEq (permutationAugmentationSequence k G X).f
      (Rep.ofHom (augmentationSubrepresentation k G X).subtype) :=
  (HEq.rfl)

/-- The second map of the permutation augmentation sequence is the coefficient sum. -/
@[simp]
theorem permutationAugmentationSequence_g :
    HEq (permutationAugmentationSequence k G X).g (permutationAugmentation k G X) :=
  (HEq.rfl)

/-- The augmentation sequence on a nonempty permutation set is short exact. It need not
split equivariantly when the cardinality of the set is not invertible. -/
theorem permutationAugmentationSequence_shortExact [Nonempty X] :
    (permutationAugmentationSequence k G X).ShortExact := by
  rw [permutationAugmentationSequence_def]
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 ?_)
    ((Rep.mono_iff_injective _).2 (augmentationSubrepresentation k G X).subtype_injective)
    (permutationAugmentation_epi k G X)
  intro v
  -- `Function.Exact` hides the range predicate; spell it out to use the kernel membership API.
  change (permutationAugmentation k G X).hom v = 0 ↔
    ∃ w, (augmentationSubrepresentation k G X).subtype w = v
  rw [permutationAugmentation_apply]
  have h := (MonoidAlgebra.basis X k).sumCoords.exact_subtype_ker_map v
  rw [← toSubmodule_augmentationSubrepresentation k G X] at h
  simpa only [Subrepresentation.coe_subtype, Set.mem_range, Submodule.coe_subtype] using h

end Sequence

/-! ### Constant cochains -/

section ConstCochain

universe u

variable (k : Type u) [CommRing k] {G : Type u} [Group G] (X : Type u) [MulAction G X]

/-- The constant cochains `M ⟶ Homₖ(k[X], M)`: the identification `M ≅ Homₖ(k, M)` followed by
precomposition with the augmentation `ε : k[X] ⟶ k`. It sends `m` to `x ↦ ε(x) • m`; on basis
vectors, `m` goes to the cochain with value `m` at every point. -/
noncomputable def constCochain (M : Rep.{u} k G) :
    M ⟶ (Rep.ihom (Rep.ofMulAction k G X)).obj M :=
  MonoidalClosed.unitNatIso.hom.app M ≫
    (MonoidalClosed.pre (permutationAugmentation k G X)).app M

/-- The constant cochains are the `k`-dual of the augmentation, with `Homₖ(k, M) ≅ M`. -/
theorem constCochain_def (M : Rep.{u} k G) :
    constCochain k X M = MonoidalClosed.unitNatIso.hom.app M ≫
      (MonoidalClosed.pre (permutationAugmentation k G X)).app M :=
  (rfl)

@[simp]
theorem constCochain_hom_apply (M : Rep.{u} k G) (m : M) (x : MonoidAlgebra k X) :
    DFunLike.coe (F := MonoidAlgebra k X →ₗ[k] M) ((constCochain k X M).hom m) x =
      (MonoidAlgebra.basis X k).sumCoords x • m :=
  (Rep.pre_app_hom_apply (permutationAugmentation k G X) M
    ((MonoidalClosed.unitNatIso.hom.app M).hom m) x).trans <|
    (Rep.unitNatIso_hom_app_hom_apply M m _).trans <|
      congrArg (· • m) (permutationAugmentation_apply k G X x)

/-- Precomposition with a map of permutation representations that preserves the augmentation
sends constant cochains to constant cochains. -/
theorem constCochain_comp_pre_app {Y : Type u} [MulAction G Y]
    (φ : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y)
    (hφ : φ ≫ permutationAugmentation k G Y = permutationAugmentation k G X) (M : Rep.{u} k G) :
    constCochain k Y M ≫ (MonoidalClosed.pre φ).app M = constCochain k X M := by
  rw [constCochain_def, constCochain_def]
  -- The composites below are type-correct only after unfolding `Rep.ihom` to `ihom`, so
  -- `Category.assoc` and `NatTrans.comp_app` are applied as terms rather than rewritten.
  refine (Category.assoc _ _ _).trans (congrArg (MonoidalClosed.unitNatIso.hom.app M ≫ ·) ?_)
  refine (NatTrans.comp_app _ _ M).symm.trans ?_
  rw [← MonoidalClosed.pre_map, hφ]

end ConstCochain

/-! ### The invariant line -/

section PermutationSum

variable (k : Type*) [Semiring k] (X : Type*) [Fintype X]

/-- The sum of the standard basis of `k[X]`, for a finite index type. -/
noncomputable def permutationSum : MonoidAlgebra k X := ∑ x : X, MonoidAlgebra.single x (1 : k)

variable {k X}

@[simp]
theorem coeff_permutationSum (x : X) : (permutationSum k X).coeff x = 1 := by
  classical
  simp [permutationSum, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The augmentation of the sum of the standard basis is the cardinality of the index type.

Deliberately not `@[simp]`: `simp` already proves this from `TauCeti.coeff_permutationSum` and the
generic basis API, so tagging it would be a `simpNF` violation. -/
theorem sumCoords_basis_permutationSum :
    (MonoidAlgebra.basis X k).sumCoords (permutationSum k X) = Fintype.card X := by
  simp

/-- For nonempty `X` and nontrivial coefficients, the sum of the standard basis is nonzero. -/
theorem permutationSum_ne_zero [Nonempty X] [Nontrivial k] : permutationSum k X ≠ 0 := by
  intro h
  have hone := coeff_permutationSum (k := k) (Classical.arbitrary X)
  rw [h] at hone
  simp at hone

end PermutationSum

section InvariantLine

variable (k : Type*) [Semiring k] (G X : Type*) [Group G] [MulAction G X] [Fintype X]

/-- The sum of the standard basis is fixed by the group action. -/
@[simp]
theorem ofMulAction_permutationSum (g : G) :
    Representation.ofMulAction k G X g (permutationSum k X) = permutationSum k X := by
  rw [permutationSum, map_sum]
  simp only [Representation.ofMulAction_single]
  exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ => rfl

/-- The **invariant line** of `k[X]`: the line spanned by the sum of the standard basis, as a
subrepresentation. -/
noncomputable def invariantLine : Subrepresentation (Representation.ofMulAction k G X) :=
  Subrepresentation.spanSingleton (permutationSum k X) fun g => ⟨1, by simp⟩

@[simp]
theorem toSubmodule_invariantLine :
    (invariantLine k G X).toSubmodule = Submodule.span k {permutationSum k X} :=
  Subrepresentation.toSubmodule_spanSingleton _ _

/-- The group acts trivially on the invariant line. -/
@[simp]
theorem toRepresentation_invariantLine :
    (invariantLine k G X).toRepresentation = Representation.trivial k G _ := by
  refine DFunLike.ext _ _ fun g => LinearMap.ext fun w => Subtype.ext ?_
  have hw : (w : MonoidAlgebra k X) ∈ Submodule.span k {permutationSum k X} := by
    rw [← toSubmodule_invariantLine k G X]; exact w.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
  -- both sides act on the underlying element of `k[X]`: `Subrepresentation.toRepresentation` is
  -- the restriction of the ambient action, and the trivial representation is the identity
  simp only [Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
    Representation.trivial_apply]
  rw [← hc, map_smul, ofMulAction_permutationSum]

variable {k G X}

/-- The elements of the invariant line are exactly the multiples of the sum of the standard
basis. -/
@[simp]
theorem mem_invariantLine_iff {v : MonoidAlgebra k X} :
    v ∈ invariantLine k G X ↔ ∃ c : k, c • permutationSum k X = v :=
  Subrepresentation.mem_spanSingleton

end InvariantLine

/-! ### The invariant line as the trivial representation -/

section InvariantLineTrivial

variable (k : Type*) [Semiring k] (G X : Type*) [Group G] [MulAction G X] [Fintype X]
  [Nonempty X]

/-- For a nonempty index type, the invariant line is the trivial representation on the scalars.
The inverse sends a scalar to that multiple of the sum of the standard basis. -/
noncomputable def invariantLineEquivTrivial :
    (invariantLine k G X).toRepresentation.Equiv (Representation.trivial k G k) :=
  Representation.Equiv.mk
    { toFun := fun v => (v : MonoidAlgebra k X).coeff (Classical.arbitrary X)
      invFun := fun c => ⟨c • permutationSum k X, mem_invariantLine_iff.mpr ⟨c, rfl⟩⟩
      left_inv := fun v => by
        obtain ⟨c, hc⟩ := mem_invariantLine_iff.mp v.property
        apply Subtype.ext
        simp [← hc]
      right_inv := fun c => by simp
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }
    fun g => by rw [toRepresentation_invariantLine]; rfl

/-- The scalar `c` names the multiple `c • permutationSum k X` of the sum of the standard basis. -/
@[simp]
theorem coe_invariantLineEquivTrivial_symm_apply (c : k) :
    (((invariantLineEquivTrivial k G X).symm c : (invariantLine k G X).toSubmodule) :
      MonoidAlgebra k X) = c • permutationSum k X :=
  (rfl)

/-- Conversely, the scalar naming a vector of the invariant line is its coordinate along the sum of
the standard basis: that multiple of the sum is the vector again. -/
@[simp]
theorem invariantLineEquivTrivial_apply_smul (v : (invariantLine k G X).toSubmodule) :
    invariantLineEquivTrivial k G X v • permutationSum k X = (v : MonoidAlgebra k X) := by
  rw [← coe_invariantLineEquivTrivial_symm_apply k G X (invariantLineEquivTrivial k G X v),
    (invariantLineEquivTrivial k G X).symm_apply_apply]

/-- Every coordinate of a vector in the invariant line is its corresponding scalar. -/
@[simp]
theorem coeff_eq_invariantLineEquivTrivial (v : (invariantLine k G X).toSubmodule) (x : X) :
    (v : MonoidAlgebra k X).coeff x = invariantLineEquivTrivial k G X v := by
  simpa only [MonoidAlgebra.coeff_smul_apply, coeff_permutationSum, smul_eq_mul, mul_one]
    using (congrArg (fun w : MonoidAlgebra k X => w.coeff x)
      (invariantLineEquivTrivial_apply_smul k G X v)).symm

/-- The invariant line has rank one over a semiring satisfying the strong rank condition. -/
@[simp]
theorem finrank_invariantLine [StrongRankCondition k] :
    Module.finrank k (invariantLine k G X).toSubmodule = 1 := by
  rw [LinearEquiv.finrank_eq (invariantLineEquivTrivial k G X).toLinearEquiv]
  simp

end InvariantLineTrivial

/-! ### The dimension of the augmentation subrepresentation -/

section Dimension

variable {k : Type*} [Ring k] [StrongRankCondition k] {G X : Type*}
  [Monoid G] [MulAction G X] [Fintype X]

/-- The augmentation subrepresentation has dimension one less than the cardinality of `X`.  For an
empty `X` both sides are zero, the subtraction being truncated. -/
@[simp]
theorem finrank_augmentationSubrepresentation :
    Module.finrank k (augmentationSubrepresentation k G X).toSubmodule = Fintype.card X - 1 := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have hbot : (augmentationSubrepresentation k G X).toSubmodule = ⊥ :=
      Submodule.eq_bot_iff _ |>.mpr fun v _ =>
        MonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext fun x => isEmptyElim x)
    rw [hbot, finrank_bot, Fintype.card_eq_zero]
  rw [toSubmodule_augmentationSubrepresentation,
    Module.finrank_eq_card_basis ((MonoidAlgebra.basis X k).sumCoordsKerBasis hX.some)]
  simp

end Dimension

/-! ### The splitting -/

section RingScalars

variable (k : Type*) [Ring k] (G X : Type*) [Group G] [MulAction G X] [Fintype X]

variable {k G X}

/-- The invariant line and augmentation subrepresentation are complementary when the index
set is empty or its cardinality is a unit in the coefficient ring. -/
theorem isCompl_invariantLine_augmentationSubrepresentation
    (h : IsEmpty X ∨ IsUnit (Fintype.card X : k)) :
    IsCompl (invariantLine k G X) (augmentationSubrepresentation k G X) := by
  rcases h with hX | h
  · -- `k[X]` is the zero module, so it has only one subrepresentation
    have : Subsingleton (MonoidAlgebra k X) :=
      ⟨fun v w => MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun x => hX.elim x)⟩
    have : Subsingleton (Subrepresentation (Representation.ofMulAction k G X)) :=
      Subrepresentation.toSubmodule_injective.subsingleton
    exact ⟨disjoint_iff.mpr (Subsingleton.elim _ _), codisjoint_iff.mpr (Subsingleton.elim _ _)⟩
  have hsub : IsCompl (Submodule.span k {permutationSum k X})
      (LinearMap.ker (MonoidAlgebra.basis X k).sumCoords) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro v hv hv'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [LinearMap.mem_ker, map_smul, sumCoords_basis_permutationSum, smul_eq_mul] at hv'
      have hc : c = 0 := by
        calc
          c = (c * (Fintype.card X : k)) * Ring.inverse (Fintype.card X : k) :=
            (Ring.mul_inverse_cancel_right _ _ h).symm
          _ = 0 := by rw [hv', zero_mul]
      rw [hc, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      refine Submodule.mem_sup.mpr
        ⟨((MonoidAlgebra.basis X k).sumCoords v * Ring.inverse (Fintype.card X : k)) •
            permutationSum k X,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
        v - ((MonoidAlgebra.basis X k).sumCoords v * Ring.inverse (Fintype.card X : k)) •
          permutationSum k X,
        ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, map_smul, sumCoords_basis_permutationSum, smul_eq_mul,
        Ring.inverse_mul_cancel_right _ _ h, sub_self]
  rw [← toSubmodule_invariantLine k G X, ← toSubmodule_augmentationSubrepresentation k G X] at hsub
  exact Subrepresentation.isCompl_toSubmodule.mp hsub

/-- The invariant line complements the augmentation subrepresentation exactly when the index
set is empty or its cardinality is a unit in the coefficient ring. -/
theorem isCompl_invariantLine_augmentationSubrepresentation_iff :
    IsCompl (invariantLine k G X) (augmentationSubrepresentation k G X) ↔
      IsEmpty X ∨ IsUnit (Fintype.card X : k) := by
  refine ⟨fun h => ?_, isCompl_invariantLine_augmentationSubrepresentation⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Or.inl hX
  right
  let x := Classical.arbitrary X
  have hmem : MonoidAlgebra.single x (1 : k) ∈
      (invariantLine k G X).toSubmodule ⊔ (augmentationSubrepresentation k G X).toSubmodule := by
    rw [(Subrepresentation.isCompl_toSubmodule.mpr h).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, heq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨c, rfl⟩ := mem_invariantLine_iff.mp hy
  have hc := congrArg (MonoidAlgebra.basis X k).sumCoords heq
  rw [map_add, map_smul, sumCoords_basis_permutationSum, smul_eq_mul,
    mem_augmentationSubrepresentation_iff.mp hz, add_zero] at hc
  have hcn : c * (Fintype.card X : k) = 1 := by simpa using hc
  exact isUnit_iff_exists.mpr ⟨c, by rw [Nat.cast_comm]; exact hcn, hcn⟩

/-! ### The splitting as trivial plus augmentation -/

section Splitting

variable (k G X)

/-- When `|X|` is a unit in a ring, the permutation representation splits as the
trivial representation on the scalars and the augmentation subrepresentation. The scalar
component multiplies the sum of the standard basis. -/
noncomputable def ofMulActionEquivProdAugmentation (h : IsUnit (Fintype.card X : k)) :
    (Representation.ofMulAction k G X).Equiv
      ((Representation.trivial k G k).prod
        (augmentationSubrepresentation k G X).toRepresentation) := by
  classical
  exact
    if hX : Nonempty X then
      letI := hX
      (Subrepresentation.equivProdOfIsCompl
          (isCompl_invariantLine_augmentationSubrepresentation (Or.inr h))).trans
        (Representation.Equiv.mk
          (LinearEquiv.prodCongr (invariantLineEquivTrivial k G X).toLinearEquiv
            (LinearEquiv.refl k _))
          fun g => by
            refine LinearMap.ext fun v => Prod.ext ?_ rfl
            simp)
    else by
      haveI : IsEmpty X := not_nonempty_iff.mp hX
      haveI : Subsingleton k := subsingleton_of_zero_eq_one
        (isUnit_zero_iff.mp (by simpa using h))
      exact .ofSubsingleton _ _

/-- The splitting adds a multiple of the sum of the standard basis to a vector of the augmentation
subrepresentation. -/
@[simp]
theorem ofMulActionEquivProdAugmentation_symm_apply (h : IsUnit (Fintype.card X : k))
    (v : k × (augmentationSubrepresentation k G X).toSubmodule) :
    (ofMulActionEquivProdAugmentation k G X h).symm v =
      v.1 • permutationSum k X + (v.2 : MonoidAlgebra k X) := by
  nontriviality k
  have hX : Nonempty X :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun h0 => h.ne_zero (by simp [h0]))
  let := hX
  -- On a nonempty index type, unfold the composite equivalence to expose its two inverses.
  have hcomp : (ofMulActionEquivProdAugmentation k G X h).symm v =
      (Subrepresentation.equivProdOfIsCompl
          (isCompl_invariantLine_augmentationSubrepresentation (Or.inr h))).symm
        ((invariantLineEquivTrivial k G X).symm v.1, v.2) := by
    simp only [ofMulActionEquivProdAugmentation, dite_eq_left hX]
    rfl
  rw [hcomp, Subrepresentation.equivProdOfIsCompl_symm_apply,
    coe_invariantLineEquivTrivial_symm_apply]

/-- The scalar component is the coefficient sum times the ring inverse of the cardinality. -/
@[simp]
theorem ofMulActionEquivProdAugmentation_apply_fst (h : IsUnit (Fintype.card X : k))
    (v : MonoidAlgebra k X) :
    (ofMulActionEquivProdAugmentation k G X h v).1 =
      (MonoidAlgebra.basis X k).sumCoords v * Ring.inverse (Fintype.card X : k) := by
  have hrec : (ofMulActionEquivProdAugmentation k G X h v).1 • permutationSum k X +
      ((ofMulActionEquivProdAugmentation k G X h v).2 : MonoidAlgebra k X) = v := by
    rw [← ofMulActionEquivProdAugmentation_symm_apply k G X h,
      (ofMulActionEquivProdAugmentation k G X h).symm_apply_apply]
  have haug := congrArg (MonoidAlgebra.basis X k).sumCoords hrec
  rw [map_add, map_smul, sumCoords_basis_permutationSum, smul_eq_mul,
    mem_augmentationSubrepresentation_iff.mp (ofMulActionEquivProdAugmentation k G X h
        v).2.property,
    add_zero] at haug
  rw [← haug, Ring.mul_inverse_cancel_right _ _ h]

/-- The augmentation component subtracts the average coefficient from every coordinate. -/
@[simp]
theorem coe_ofMulActionEquivProdAugmentation_apply_snd (h : IsUnit (Fintype.card X : k))
    (v : MonoidAlgebra k X) :
    ((ofMulActionEquivProdAugmentation k G X h v).2 : MonoidAlgebra k X) =
      v - ((MonoidAlgebra.basis X k).sumCoords v * Ring.inverse (Fintype.card X : k)) •
        permutationSum k X := by
  rw [← ofMulActionEquivProdAugmentation_apply_fst k G X h v, eq_sub_iff_add_eq, add_comm,
    ← ofMulActionEquivProdAugmentation_symm_apply k G X h,
    (ofMulActionEquivProdAugmentation k G X h).symm_apply_apply]

/-- When `|X|` is a unit in a ring, the **projection of `k[X]` onto the augmentation
subrepresentation** along the invariant line: the second component of the splitting
`TauCeti.ofMulActionEquivProdAugmentation`. Unlike `TauCeti.augmentationProjection`, which
projects along the line of a chosen basis vector, it is equivariant. -/
noncomputable def augmentationProjectionOfIsUnit (h : IsUnit (Fintype.card X : k)) :
    MonoidAlgebra k X →ₗ[k] (augmentationSubrepresentation k G X).toSubmodule :=
  LinearMap.snd k k _ ∘ₗ (ofMulActionEquivProdAugmentation k G X h).toLinearMap

/-- The equivariant projection is the augmentation component of the splitting. -/
theorem augmentationProjectionOfIsUnit_apply (h : IsUnit (Fintype.card X : k))
    (v : MonoidAlgebra k X) :
    augmentationProjectionOfIsUnit k G X h v = (ofMulActionEquivProdAugmentation k G X h v).2 :=
  (rfl)

/-- The projection onto the augmentation subrepresentation subtracts the average coefficient
from every coordinate. -/
@[simp]
theorem coe_augmentationProjectionOfIsUnit_apply (h : IsUnit (Fintype.card X : k))
    (v : MonoidAlgebra k X) :
    (augmentationProjectionOfIsUnit k G X h v : MonoidAlgebra k X) =
      v - ((MonoidAlgebra.basis X k).sumCoords v * Ring.inverse (Fintype.card X : k)) •
        permutationSum k X := by
  rw [augmentationProjectionOfIsUnit_apply, coe_ofMulActionEquivProdAugmentation_apply_snd]

/-- The projection onto the augmentation subrepresentation is a retraction of its inclusion. -/
@[simp]
theorem augmentationProjectionOfIsUnit_coe (h : IsUnit (Fintype.card X : k))
    (v : (augmentationSubrepresentation k G X).toSubmodule) :
    augmentationProjectionOfIsUnit k G X h v = v :=
  Subtype.ext <| by
    rw [coe_augmentationProjectionOfIsUnit_apply, mem_augmentationSubrepresentation_iff.1
        v.property,
      zero_mul, zero_smul, sub_zero]

/-- The projection onto the augmentation subrepresentation is equivariant. -/
theorem isIntertwiningMap_augmentationProjectionOfIsUnit (h : IsUnit (Fintype.card X : k)) :
    Representation.IsIntertwiningMap (Representation.ofMulAction k G X)
      (augmentationSubrepresentation k G X).toRepresentation
      (augmentationProjectionOfIsUnit k G X h) :=
  ⟨fun g v ↦ by
    rw [augmentationProjectionOfIsUnit_apply, augmentationProjectionOfIsUnit_apply,
      ← Representation.Equiv.coe_toIntertwiningMap, Representation.IntertwiningMap.isIntertwining]
    rfl⟩

end Splitting

end RingScalars

/-! ### Linear combinations with coefficients summing to zero -/

section LinearCombination

variable (k : Type*) [CommSemiring k] (G : Type*) {X M : Type*} [Monoid G] [MulAction G X]
  [AddCommMonoid M] [Module k M]

/-- The linear combinations `c ↦ ∑ₓ cₓ • s x` of a family `s : X → M`, on the augmentation
subrepresentation of `k[X]`: the linear extension of `s` along the standard basis, restricted to
the vectors whose coefficients sum to zero. -/
noncomputable def augmentationLinearCombination (s : X → M) :
    (augmentationSubrepresentation k G X).toSubmodule →ₗ[k] M :=
  (MonoidAlgebra.basis X k).constr k s ∘ₗ (augmentationSubrepresentation k G X).toSubmodule.subtype

variable {k G}

/-- The linear combination of `s` with the coefficients of `v`. -/
theorem augmentationLinearCombination_apply [Fintype X] (s : X → M)
    (v : (augmentationSubrepresentation k G X).toSubmodule) :
    augmentationLinearCombination k G s v = ∑ x, (v : MonoidAlgebra k X).coeff x • s x := by
  simp [augmentationLinearCombination, Module.Basis.constr_apply_fintype]

end LinearCombination

/-- **The combinations of a family summing to zero, with coefficients summing to zero**, are all of
its combinations, when `|X|` is a unit: `s y` is the image of `δ_y - |X|⁻¹ ∑ₓ δₓ`. The hypothesis
`∑ₓ s x = 0` cannot be dropped: a constant nonzero family has only the zero combination. -/
theorem range_augmentationLinearCombination {k G X M : Type*} [CommRing k] [Monoid G]
    [MulAction G X] [Fintype X] [AddCommGroup M] [Module k M] (h : IsUnit (Fintype.card X : k))
    {s : X → M} (hs : ∑ x, s x = 0) :
    LinearMap.range (augmentationLinearCombination k G s) = Submodule.span k (Set.range s) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    rw [augmentationLinearCombination_apply]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  rintro _ ⟨y, rfl⟩
  let v := MonoidAlgebra.single y 1 - (↑h.unit⁻¹ : k) • permutationSum k X
  have hv : v ∈ augmentationSubrepresentation k G X := by
    rw [mem_augmentationSubrepresentation_iff, map_sub, map_smul, sumCoords_basis_permutationSum,
      smul_eq_mul, h.val_inv_mul]
    simp
  refine ⟨⟨v, hv⟩, ?_⟩
  simp [v, augmentationLinearCombination_apply, sub_smul, Finset.sum_sub_distrib,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_smul, ← Finset.smul_sum, hs]

/-! ### The characteristic polynomial and character of the augmentation subrepresentation -/

section Character

variable {k : Type*} [CommRing k] {G X : Type*} [Monoid G] [MulAction G X] [Finite X] [Nonempty X]

/-- **The characteristic polynomial of the augmentation subrepresentation** times `X - 1` is the
characteristic polynomial of `g` on `k[X]`. The coefficient sum identifies the quotient with `k`,
on which `g` acts as the identity. No equivariant splitting or invertibility of `|X|` is needed. -/
theorem charpoly_augmentationSubrepresentation_mul_X_sub_one (g : G) :
    ((augmentationSubrepresentation k G X).toRepresentation g).charpoly * (Polynomial.X - 1) =
      (Representation.ofMulAction k G X g).charpoly := by
  nontriviality k
  let b := MonoidAlgebra.basis X k
  let A := augmentationSubrepresentation k G X
  have h := LinearMap.charpoly_eq_mul_of_exact A.toSubmodule.injective_subtype
    b.sumCoords_surjective b.sumCoords.exact_subtype_ker_map
    (f := Representation.ofMulAction k G X g) (fN := A.toRepresentation g) (fQ := 1)
    (LinearMap.ext fun v ↦ (A.coe_toRepresentation_apply g v).symm)
    (LinearMap.ext (sumCoords_basis_ofMulAction k G X g))
  simpa only [LinearMap.charpoly_one, Module.finrank_self, pow_one] using h.symm

/-- **The character of the augmentation subrepresentation** is the character of `k[X]` less `1`.
The `1` is the trace on the trivial quotient `k`, so no equivariant splitting is needed.
For a monoid action this gives the number of fixed points of `g` minus one. -/
@[simp]
theorem character_augmentationSubrepresentation (g : G) :
    (augmentationSubrepresentation k G X).toRepresentation.character g =
      (Representation.ofMulAction k G X).character g - 1 := by
  have h := LinearMap.nextCoeff_charpoly_mul_prod_X_sub_C
    ((augmentationSubrepresentation k G X).toRepresentation g) ({1} : Finset k) id
  simp [charpoly_augmentationSubrepresentation_mul_X_sub_one] at h
  simp only [Representation.character,
    LinearMap.trace_eq_neg_charpoly_nextCoeff (Representation.ofMulAction k G X g), h]
  ring

end Character

end TauCeti

namespace MulActionHom

universe u

open CategoryTheory

/-- Linear extension of an equivariant map preserves the coefficient-sum augmentation. -/
@[reassoc (attr := simp)]
theorem toRepRes_comp_permutationAugmentation {k : Type u} [Ring k]
    {G H : Type*} [Monoid G] [Monoid H] {X Y : Type u}
    [MulAction G X] [MulAction H Y] {φ : G →* H} (f : X →ₑ[φ] Y) :
    f.toRepRes (k := k) ≫ (Rep.resFunctor φ).map (TauCeti.permutationAugmentation k H Y) =
      TauCeti.permutationAugmentation k G X := by
  apply Rep.ofMulAction_hom_ext
  intro x
  -- Evaluate the coefficient sums here: restriction and the trivial representation give
  -- definitionally equal target actions with different implicit arguments to Rep.Hom.hom.
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [Rep.resMap_hom_apply, toRepRes_hom_single, TauCeti.permutationAugmentation_apply]
  exact (by simp : (MonoidAlgebra.basis Y k).sumCoords (MonoidAlgebra.single (f x) 1) = 1).trans
    ((TauCeti.permutationAugmentation_apply k G X (MonoidAlgebra.single x 1)).trans (by simp)).symm

end MulActionHom
