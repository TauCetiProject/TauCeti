/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude. -/

public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Representability
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorStrength
public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Detecting exact module categories by all module functors

For a rigid acting category with simple unit and a nonzero target module category, exactness
of every linear left-exact module functor detects projectivity of all projective action objects.
The general result uses supplied action adjunctions. Finite linear representability constructs
those adjunctions without assuming that the source module category is exact.

The evaluation at a nonzero target object reflects zero objects by simple-unit duality.
Homology and cokernels then reflect exactness and epimorphisms. The representing right adjoints
are linear by their counit transpose and left-linear by the native rigid adjunction construction.

The source-form corollary retains both nonzero module categories from the original statement;
the stronger chosen-object results need no nonzero-source hypothesis. The generation hypothesis
of reconstruction is separate from this exactness criterion.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS 2015,
  Definitions 7.3.1 and 7.5.1, Corollary 7.9.5 and Proposition 7.9.7(2), pp.135, 138, 148–149.
* Author corrections dated 2026-12-17, p.6: Proposition 7.9.7(2) assumes a tensor category.

The tensor-category correction matters. For coordinatewise `Vect × Vect`, let the first
coordinate act on finite modules over the dual numbers and the second on `Vect`. The action
of `(k, 0)` forces every module functor between these disjoint module categories to be zero.
Nevertheless the augmentation module over the dual numbers is not projective, although
`(k, 0)` is projective. This excludes the uncorrected multitensor conclusion.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction
open MonoidalCategory.MonoidalLeftAction

universe u₁ u₂ u₃ v₁ v₂ v₃ s

namespace TauCeti.IsExactModule

section Reflection

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N]

private theorem reflectExact (E : C ⥤ N) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] (hE : ∀ X, IsZero (E.obj X) → IsZero X)
    (S : ShortComplex C) (hS : (S.map E).Exact) : S.Exact := by
  rw [S.exact_iff_isZero_homology]
  exact hE _ (((S.map E).exact_iff_isZero_homology.mp hS).of_iso
    (S.mapHomologyIso E).symm)

private theorem reflectEpi (E : C ⥤ N) [PreservesFiniteColimits E]
    (hE : ∀ X, IsZero (E.obj X) → IsZero X) {X Y : C} (f : X ⟶ Y) [Epi (E.map f)] :
    Epi f := by
  apply Preadditive.epi_of_cokernel_zero
  exact (hE _ ((isZero_cokernel_of_epi (E.map f)).of_iso
    (PreservesCokernel.iso E f))).eq_of_tgt _ _

private theorem reflectFiniteColimits (F : M ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] (E : C ⥤ N) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] (hE : ∀ X, IsZero (E.obj X) → IsZero X)
    [PreservesFiniteColimits (F ⋙ E)] : PreservesFiniteColimits F := by
  have h := (Functor.exact_tfae F).out 1 4
  refine (h.mp ?_).right
  intro S hS
  have hMapped := hS.map_of_exact (F ⋙ E)
  have := hS.mono_f
  have : Epi (E.map (F.map S.g)) := hMapped.epi_g
  exact {
    exact := reflectExact E hE (S.map F) hMapped.exact
    mono_f := by change Mono (F.map S.f); infer_instance
    epi_g := reflectEpi E hE (F.map S.g) }

end Reflection

section Detection

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [MonoidalCategory C]
  [RigidCategory C] [Simple (𝟙_ C)]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [MonoidalLeftAction C N]

private theorem actionReflectsZero (m : N) (hm : ¬ IsZero m)
    [(actionRight C m).PreservesMonomorphisms]
    [∀ X : C, (actionLeft N X).PreservesZeroMorphisms]
    (X : C) (hX : IsZero ((actionRight C m).obj X)) : IsZero X := by
  by_contra hx
  have hdual : ¬ IsZero (ᘁ X : C) := fun h ↦ hx (TauCeti.isZero_right_of_isZero_left h)
  let f : 𝟙_ C ⟶ (ᘁ X) ⊗ X := η_ (ᘁ X) X
  have : Mono f := mono_of_ne_zero_from_simple (TauCeti.coevaluation_ne_zero hdual)
  have hTarget : IsZero ((actionRight C m).obj ((ᘁ X : C) ⊗ X)) :=
    ((actionLeft N (ᘁ X : C)).map_isZero hX).of_iso (αₗ (ᘁ X : C) X m)
  have : Mono ((actionRight C m).map f) := (actionRight C m).map_mono f
  have hUnit : IsZero ((actionRight C m).obj (𝟙_ C)) :=
    IsZero.of_mono_eq_zero ((actionRight C m).map f) (hTarget.eq_of_tgt _ _)
  exact hm (hUnit.of_iso (λₗ[C] m).symm)

end Detection

section Linearity

variable {k : Type s} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]

private theorem rightAdjointLinear {L : C ⥤ M} {R : M ⥤ C}
    [L.Linear k] (adj : L ⊣ R) : R.Linear k where
  map_smul {X Y} f r := by
    apply (adj.homEquiv (R.obj X) Y).symm.injective
    have transpose (g : X ⟶ Y) :
        (adj.homEquiv (R.obj X) Y).symm (R.map g) = adj.counit.app X ≫ g := by
      simpa only [Category.id_comp, adj.homEquiv_symm_id] using
        adj.homEquiv_naturality_right_symm (𝟙 (R.obj X)) g
    calc
      _ = adj.counit.app X ≫ (r • f) := transpose (r • f)
      _ = r • (adj.counit.app X ≫ f) := by rw [Linear.comp_smul]
      _ = r • ((adj.homEquiv (R.obj X) Y).symm (R.map f)) := by rw [transpose]
      _ = (adj.homEquiv (R.obj X) Y).symm (r • R.map f) := by
        simp only [Adjunction.homEquiv_counit, Functor.map_smul, Linear.smul_comp]

end Linearity

section GeneralCriterion

variable {k : Type s} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [Simple (𝟙_ C)]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [∀ X : C, (actionLeft N X).PreservesZeroMorphisms]

omit [Simple (𝟙_ C)] [∀ X : C, (actionLeft N X).PreservesZeroMorphisms] in
private theorem compositeExact (x : M) (R : M ⥤ C) (adj : actionRight C x ⊣ R)
    [(actionRight C x).Linear k] [(actionRight C x).Additive]
    (m : N) [(actionRight C m).Linear k] [(actionRight C m).Additive]
    [PreservesFiniteLimits (actionRight C m)]
    (allExact : ∀ (F : M ⥤ N) [F.Additive] [F.Linear k] [F.LeftLinear C]
      [PreservesFiniteLimits F], PreservesFiniteColimits F) :
    PreservesFiniteColimits (R ⋙ actionRight C m) := by
  let : (actionRight C x).LeftLinear C := actionRightLeftLinear x
  let : R.LeftLinear C := adj.rightAdjointLeftLinear C
  let : (actionRight C m).LeftLinear C := actionRightLeftLinear m
  let : R.Linear k := rightAdjointLinear adj
  let : R.Additive := adj.right_adjoint_additive
  let : R.IsRightAdjoint := adj.isRightAdjoint
  exact allExact (R ⋙ actionRight C m)

/-- Supplied representing action adjunctions detect exactness from all additive, linear
left-exact module functors to a target with a nonzero object. The source need not be abelian. -/
theorem of_exact_moduleFunctors_of_adjunction
    (m : N) (hm : ¬ IsZero m) [(actionRight C m).Linear k]
    [PreservesFiniteLimits (actionRight C m)] [PreservesFiniteColimits (actionRight C m)]
    (R : M → M ⥤ C) (adj : ∀ x, actionRight C x ⊣ R x)
    [∀ x : M, (actionRight C x).Linear k] [∀ x : M, (actionRight C x).Additive]
    (allExact : ∀ (F : M ⥤ N) [F.Additive] [F.Linear k] [F.LeftLinear C]
      [PreservesFiniteLimits F], PreservesFiniteColimits F) : IsExactModule C M where
  projective_actionObj P hP x := by
    let : (actionRight C m).Additive :=
      Functor.additive_of_preserves_binary_products (actionRight C m)
    let : PreservesFiniteColimits (R x ⋙ actionRight C m) :=
      compositeExact x (R x) (adj x) m allExact
    let : (R x).PreservesEpimorphisms := ⟨fun {X Y} f _ => by
      have : Epi ((actionRight C m).map ((R x).map f)) :=
        (R x ⋙ actionRight C m).map_epi f
      exact reflectEpi (actionRight C m) (actionReflectsZero m hm) ((R x).map f)⟩
    exact (adj x).map_projective P hP

end GeneralCriterion

section FiniteCriterion

variable {k : Type s} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [Simple (𝟙_ C)]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [∀ X : C, (actionLeft N X).PreservesZeroMorphisms]

/-- Finite linear representability supplies the adjunctions for the exactness criterion.
Right exactness of the source action in the actor variable is sufficient. -/
theorem of_exact_moduleFunctors
    (hC : IsFiniteLinear k C) (hM : IsFiniteLinear k M)
    [∀ x : M, (actionRight C x).Linear k]
    [∀ x : M, PreservesFiniteColimits (actionRight C x)]
    (m : N) (hm : ¬ IsZero m) [(actionRight C m).Linear k]
    [PreservesFiniteLimits (actionRight C m)] [PreservesFiniteColimits (actionRight C m)]
    (allExact : ∀ (F : M ⥤ N) [F.Additive] [F.Linear k] [F.LeftLinear C]
      [PreservesFiniteLimits F], PreservesFiniteColimits F) : IsExactModule C M := by
  let : ∀ x : M, (actionRight C x).IsLeftAdjoint :=
    fun x ↦ hC.isLeftAdjoint_of_preservesFiniteColimits hM (actionRight C x)
  refine ⟨fun P hP x ↦ ?_⟩
  let R := Functor.rightAdjoint (actionRight C x)
  let adj : actionRight C x ⊣ R := Adjunction.ofIsLeftAdjoint (actionRight C x)
  let : PreservesBinaryBiproducts (actionRight C x) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (actionRight C x)
  let : (actionRight C x).Additive :=
    Functor.additive_of_preservesBinaryBiproducts (actionRight C x)
  let : R.Additive := adj.right_adjoint_additive
  let : R.IsRightAdjoint := adj.isRightAdjoint
  let : (actionRight C m).Additive :=
    Functor.additive_of_preserves_binary_products (actionRight C m)
  let : PreservesFiniteColimits (R ⋙ actionRight C m) := compositeExact x R adj m allExact
  let : PreservesFiniteColimits R :=
    reflectFiniteColimits R (actionRight C m) (actionReflectsZero m hm)
  exact adj.map_projective P hP

/-- The source form of corrected EGNO Proposition 7.9.7(2), with both module categories
nonzero. The preceding stronger criterion does not require the source to be nonzero. -/
theorem of_exact_moduleFunctors_of_nonzero
    (hC : IsFiniteLinear k C) (hM : IsFiniteLinear k M)
    [∀ x : M, (actionRight C x).Linear k]
    [∀ x : M, PreservesFiniteColimits (actionRight C x)]
    [∀ m : N, (actionRight C m).Linear k]
    [∀ m : N, PreservesFiniteLimits (actionRight C m)]
    [∀ m : N, PreservesFiniteColimits (actionRight C m)]
    (hNonzero : (∃ x : M, ¬ IsZero x) ∧ ∃ m : N, ¬ IsZero m)
    (allExact : ∀ (F : M ⥤ N) [F.Additive] [F.Linear k] [F.LeftLinear C]
      [PreservesFiniteLimits F], PreservesFiniteColimits F) : IsExactModule C M := by
  obtain ⟨m, hm⟩ := hNonzero.2
  exact of_exact_moduleFunctors hC hM m hm allExact

end FiniteCriterion


end TauCeti.IsExactModule
