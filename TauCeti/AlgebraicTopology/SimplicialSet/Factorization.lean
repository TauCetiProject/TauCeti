/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Presentable.Finite

public import TauCeti.CategoryTheory.MorphismProperty.IsSmall
public import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.Types.Colimits
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# The Kan–Quillen weak factorization systems

Boundary inclusions permit the small object argument because their domains are finite
simplicial sets. The resulting functorial factorization has a monomorphism as its first
map and a map lifting against all monomorphisms as its second map. Together with the
horn factorization, this gives the two weak factorization systems used in the
Kan–Quillen model structure:

* monomorphisms and maps lifting against all boundary inclusions;
* anodyne extensions and Kan fibrations.

We also show that every anodyne extension is a monomorphism. No identification with
geometric weak equivalences is asserted here.

The constructions reuse Mathlib's small object argument and its horn smallness proof
by Joël Riou, and its skeletal description of simplicial monomorphisms. The native
`MorphismProperty.functorialFactorizationData` exposes the factors, their functoriality,
and their lifting properties for both systems.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Chapter I, Section 11.
-/

public section

universe u

open CategoryTheory MorphismProperty HomotopicalAlgebra Limits
open scoped Simplicial

namespace SSet

namespace modelCategoryQuillen

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

/-- The family of boundary inclusions is small in the universe of its simplices. -/
instance isSmall_I : MorphismProperty.IsSmall.{u} I.{u} :=
  isSmall_ofHoms ..

/-- Boundary inclusions together with folds of pairs of simplices. -/
def simplexIsoTests : MorphismProperty SSet.{u} :=
  I.{u} ⊔ ofHoms fun m : ℕ ↦ codiag (Δ[m] : SSet.{u})

/-- Membership in the simplex tests splits into the boundary and fold families. -/
@[simp]
lemma simplexIsoTests_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    simplexIsoTests p ↔ I p ∨ (ofHoms fun m : ℕ ↦ codiag (Δ[m] : SSet.{u})) p :=
  Iff.rfl

/-- Each boundary inclusion is a simplex test. -/
lemma boundary_ι_mem_simplexIsoTests (n : ℕ) : simplexIsoTests (boundary.{u} n).ι :=
  Or.inl (boundary_ι_mem_I n)

/-- Each fold of two standard simplices is a simplex test. -/
lemma codiag_mem_simplexIsoTests (n : ℕ) :
    simplexIsoTests (codiag (Δ[n] : SSet.{u})) :=
  Or.inr ⟨n⟩

instance : IsSmall.{u} simplexIsoTests.{u} := by
  rw [simplexIsoTests]
  infer_instance

/-- Right lifting against the simplex tests detects isomorphisms. -/
theorem rlp_simplexIsoTests : simplexIsoTests.rlp = isomorphisms SSet.{u} := by
  ext X Y p
  constructor
  · intro hp
    -- The folds give injectivity on simplices, so the boundary test applies to p itself.
    have hm : Mono p := by
      rw [NatTrans.mono_iff_mono_app]
      intro n
      rw [mono_iff_injective]
      intro x y he
      obtain ⟨a, rfl⟩ := (@SSet.yonedaEquiv _ n.unop).surjective x
      obtain ⟨b, rfl⟩ := (@SSet.yonedaEquiv _ n.unop).surjective y
      have h : a ≫ p = b ≫ p := SSet.yonedaEquiv.injective he
      let g := codiag (Δ[n.unop.len] : SSet.{u})
      have := hp g (codiag_mem_simplexIsoTests n.unop.len)
      have sq : CommSq (coprod.desc a b) g p (b ≫ p) := by
        constructor
        apply coprod.hom_ext <;> simp [g, h]
      have h₁ := coprod.inl ≫= sq.fac_left
      have h₂ := coprod.inr ≫= sq.fac_left
      simp only [g, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp,
        coprod.inl_desc, coprod.inr_desc] at h₁ h₂
      exact congrArg SSet.yonedaEquiv (h₁.symm.trans h₂)
    have h : (monomorphisms SSet.{u}).rlp p := by
      rw [SSet.rlp_monomorphisms]
      exact fun _ _ i hi ↦ hp i (Or.inl hi)
    have := h p (monomorphisms.infer_property _)
    have sq : CommSq (𝟙 X) p p (𝟙 Y) := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro (hp : IsIso p) A B i _
    infer_instance

/-- The extra tests for injectivity still have finitely presentable domains. -/
lemma isFinitelyPresentable_simplexIsoTests {X Y : SSet.{u}} {i : X ⟶ Y} (hi : simplexIsoTests i) :
    IsFinitelyPresentable.{u} X := by
  rw [simplexIsoTests, sup_iff] at hi
  rcases hi with h | h
  · obtain ⟨n⟩ := h
    infer_instance
  · obtain ⟨n⟩ := h
    infer_instance

/-- Finite boundary domains make countable cell attachment sufficient for the small
object argument. -/
instance isCardinalForSmallObjectArgument_I :
    IsCardinalForSmallObjectArgument I.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      obtain ⟨n⟩ := hi
      infer_instance
    infer_instance

/-- Boundary inclusions admit the small object argument. -/
instance hasSmallObjectArgument_I : HasSmallObjectArgument.{u} I.{u} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- The left class generated by boundary inclusions consists exactly of monomorphisms. -/
lemma llp_rlp_I : I.rlp.llp = monomorphisms SSet.{u} := by
  apply le_antisymm
  · rw [llp_rlp_of_hasSmallObjectArgument.{u}]
    simp only [retracts_le_iff, transfiniteCompositions_le_iff, pushouts_le_iff,
      coproducts_le_iff (Q := monomorphisms SSet.{u}), I_le_monomorphisms]
  · rw [← rlp_monomorphisms]
    exact le_llp_rlp _

/-- Every simplicial map factors functorially as a monomorphism followed by a map
lifting against all boundary inclusions. -/
instance hasFunctorialFactorization_monomorphisms :
    HasFunctorialFactorization (monomorphisms SSet.{u}) I.rlp := by
  rw [← llp_rlp_I]
  infer_instance

/-- Monomorphisms and maps lifting against boundary inclusions form a weak
factorization system. -/
instance isWeakFactorizationSystem_monomorphisms :
    IsWeakFactorizationSystem (monomorphisms SSet.{u}) I.rlp where
  rlp := rlp_monomorphisms
  llp := llp_rlp_I

/-- The sources of the generating trivial cofibrations `J`, which are horns, are finite simplicial
sets. -/
lemma finite_source_of_J {A B : SSet.{u}} {j : A ⟶ B} (hj : J.{u} j) : A.Finite := by
  simp only [J, iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  infer_instance

/-- Every simplicial map factors functorially as an anodyne extension followed by
a Kan fibration, using Mathlib's horn small object construction. -/
instance hasFunctorialFactorization_anodyneExtensions :
    HasFunctorialFactorization anodyneExtensions.{u} (fibrations SSet.{u}) := by
  rw [anodyneExtensions_eq_llp_rlp, fibrations_eq]
  infer_instance

/-- Kan fibrations are stable under base change, being defined by a right lifting property. -/
instance : (fibrations SSet.{u}).IsStableUnderBaseChange := by
  rw [fibrations_eq]
  infer_instance

/-- Anodyne extensions and Kan fibrations form a weak factorization system. -/
instance isWeakFactorizationSystem_anodyneExtensions :
    IsWeakFactorizationSystem anodyneExtensions.{u} (fibrations SSet.{u}) where
  rlp := by simp only [anodyneExtensions_eq_llp_rlp, fibrations_eq, rlp_llp_rlp]
  llp := rfl

end modelCategoryQuillen

/-- Anodyne extensions are monomorphisms. -/
lemma anodyneExtensions_le_monomorphisms :
    anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
  rw [anodyneExtensions_eq_llp_rlp, ← modelCategoryQuillen.llp_rlp_I, llp_rlp_le_llp_iff,
    modelCategoryQuillen.llp_rlp_I]
  exact modelCategoryQuillen.J_le_monomorphisms

end SSet
