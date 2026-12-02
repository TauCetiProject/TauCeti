/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Generator.Cogenerator
import Mathlib.RingTheory.Morita.Matrix
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Morita
import TauCeti.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Category.ModuleCat.End

/-!
# Tests: generator-cogenerators and the Morita-Tachikawa correspondence

This file checks the statements of the Morita-Tachikawa correspondence on small examples.

* For an Artin algebra `A`, `A ⊕ D A` is a generator-cogenerator of `mod A`.
* The Artin hypothesis of the description of generator-cogenerators through indecomposable
  objects (`TauCeti.isGeneratorCogenerator_iff_forall_indecomposable`) is needed. In `mod ℤ` every
  indecomposable projective object is isomorphic to `ℤ`
  (`FGModuleCat.nonempty_retract_of_projective`), and there is no nonzero injective object
  (`FGModuleCat.subsingleton_of_injective`). But `ℤ` is not a cogenerator of `mod ℤ`.
* The pairs `(k, k)` and `(k, k²)` are different classes for the correspondence, although both
  are generator-cogenerators with `add k = add k² = mod k`: their endomorphism algebras `k` and
  `Mat₂(k)` have dimensions `1` and `4`.
* The pairs `(k, k)` and `(Mat₂(k), k²)` are the same class: the Morita equivalence
  `mod k ≌ mod Mat₂(k)` carries `k` to the simple module `k²`, whose endomorphism algebra is `k`.

## References

* B. J. Müller, *The classification of algebras by dominant dimension*, Canad. J. Math. 20
  (1968), 398–409, Theorem 2.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

section Artin

variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {f : R ⧸ Ring.jacobson R →ₗ[R] E} {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]

/-- *isGeneratorCogenerator_regular_biprod_dual*: for an Artin algebra `A`, the module
`A ⊕ D A` is a generator-cogenerator of `mod A`. -/
example (hf : IsInjectiveEnvelope f) :
    IsGeneratorCogenerator (FGModuleCat.of A A ⊞ hf.fgModuleCatMatlisDualRegular (A := A)) :=
  hf.isGeneratorCogenerator_regular_biprod_fgModuleCatMatlisDualRegular

end Artin

section Int

/-- *isGeneratorCogenerator_iff_forall_indecomposable_int*: the Artin hypothesis of
`TauCeti.isGeneratorCogenerator_iff_forall_indecomposable` is needed. Every indecomposable
projective and every indecomposable injective object of `mod ℤ` is a direct summand of `ℤ` (there
is no nonzero injective object), but `ℤ` is not a generator-cogenerator of `mod ℤ`. -/
example : (∀ P : FGModuleCat.{0} ℤ, Projective P → Indecomposable P.obj →
      Nonempty (Retract P (FGModuleCat.of ℤ ℤ))) ∧
    (∀ I : FGModuleCat.{0} ℤ, Injective I → Indecomposable I.obj →
      Nonempty (Retract I (FGModuleCat.of ℤ ℤ))) ∧
    ¬ IsGeneratorCogenerator (FGModuleCat.of ℤ ℤ) := by
  refine ⟨fun P _ hP ↦ FGModuleCat.nonempty_retract_of_projective P
    ((FGModuleCat.indecomposable_obj_iff P).1 hP), fun I _ hI ↦ ?_,
    fun h ↦ FGModuleCat.not_isCoseparator_int h.isCoseparator⟩
  have := FGModuleCat.subsingleton_of_injective Int.not_isField I
  exact absurd (FGModuleCat.isZero_iff_subsingleton.2 this)
    ((FGModuleCat.indecomposable_obj_iff I).1 hI).1

end Int

section Field

variable (k : Type u) [Field k]

/-- *pairs_field_field_sq*: the pairs `(k, k)` and `(k, k²)` are different classes of the
Morita-Tachikawa correspondence. Both `k` and `k²` are generator-cogenerators of `mod k`, with the
same additive closure, all of `mod k`; but their endomorphism algebras `k` and `Mat₂(k)` have
dimensions `1` and `4`, so they are not isomorphic. -/
example : IsGeneratorCogenerator (FGModuleCat.of k k) ∧
    IsGeneratorCogenerator (FGModuleCat.of k (Fin 2 → k)) ∧
    additiveClosure (FGModuleCat.of k k) = ⊤ ∧
    additiveClosure (FGModuleCat.of k (Fin 2 → k)) = ⊤ ∧
    Module.finrank k (Module.End k k) = 1 ∧
    Module.finrank k (Module.End k (Fin 2 → k)) = 4 ∧
    IsEmpty (Module.End k k ≃ₐ[k] Module.End k (Fin 2 → k)) := by
  have h₁ : Module.finrank k (Module.End k k) = 1 := by simp
  have h₄ : Module.finrank k (Module.End k (Fin 2 → k)) = 4 := by simp [Module.finrank_linearMap]
  -- Every nonzero object is an additive generator: a generator, and all objects are projective.
  have hgen (M : FGModuleCat.{u} k) [Nontrivial M] : IsAdditiveGenerator M :=
    isAdditiveGenerator_def.2 fun X ↦
      have := FGModuleCat.projective k X
      FGModuleCat.additiveClosure_of_isGenerator_of_projective M X
  have hk := hgen (FGModuleCat.of k k)
  have hk₂ := hgen (FGModuleCat.of k (Fin 2 → k))
  exact ⟨hk.isGeneratorCogenerator, hk₂.isGeneratorCogenerator, hk.additiveClosure_eq_top,
    hk₂.additiveClosure_eq_top, h₁, h₄,
    ⟨fun e ↦ by simpa [h₁, h₄] using e.toLinearEquiv.finrank_eq⟩⟩

open Matrix.Module in
open scoped ModuleCat.Algebra in
/-- *pairs_field_matrix*: the pairs `(k, k)` and `(Mat₂(k), k²)` are the same class of the
Morita-Tachikawa correspondence. The `k`-linear Morita equivalence `mod k ≌ mod Mat₂(k)` carries
the generator-cogenerator `k` to the column module `k²`, which is therefore a generator-cogenerator
of `mod Mat₂(k)`, and the endomorphism `k`-algebra of `k²` over `Mat₂(k)` is `k`. -/
example : ∃ e : FGModuleCat.{u} k ≌ FGModuleCat.{u} (Matrix (Fin 2) (Fin 2) k),
      e.functor.Linear k ∧
      (e.functor.obj (FGModuleCat.of k k)).obj =
        ModuleCat.of (Matrix (Fin 2) (Fin 2) k) (Fin 2 → k) ∧
      IsGeneratorCogenerator (e.functor.obj (FGModuleCat.of k k)) ∧
      Nonempty (Module.End (Matrix (Fin 2) (Fin 2) k)
        ((moritaEquivalenceMatrix k k (0 : Fin 2)).eqv.functor.obj (ModuleCat.of k k)) ≃ₐ[k]
          k) := by
  let m := moritaEquivalenceMatrix k k (0 : Fin 2)
  have := m.linear
  let e := m.eqv.finiteModulesEquivalence
  -- Every nonzero object is an additive generator: a generator, and all objects are projective.
  have hgen (M : FGModuleCat.{u} k) [Nontrivial M] : IsAdditiveGenerator M :=
    isAdditiveGenerator_def.2 fun X ↦
      have := FGModuleCat.projective k X
      FGModuleCat.additiveClosure_of_isGenerator_of_projective M X
  refine ⟨e, inferInstance, (m.eqv.finiteModulesEquivalence_functor_obj_obj _).trans rfl,
    (hgen _).isGeneratorCogenerator.of_equivalence e, ⟨?_⟩⟩
  exact (m.eqv.fullyFaithfulFunctor.moduleEndAlgEquiv k (ModuleCat.of k k)).symm.trans
    ((AlgEquiv.moduleEndSelf (R := k) (A := k)).symm.trans (AlgEquiv.toOpposite k k).symm)

end Field

end TauCeti
