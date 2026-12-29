/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.TensorFiltration
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Filtration
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.TensorFiltration

/-!
# Tensor filtrations of the general linear group

Over a field, every decreasing, exhaustive, separated ℤ-filtration of the standard
representation of GLₙ extends uniquely to a tensor filtration of the forgetful functor.
A basis adapted to the filtration gives a splitting cocharacter. Faithfulness of the
standard representation gives uniqueness of the extension.

## References

* P. Ziegler, *Graded and Filtered Fiber Functors on Tannakian Categories*,
  arXiv:1111.1981v4, §4.3, p. 24, after Theorem 4.14, discusses the extension for GLₙ
  over schemes up to isomorphism. Here we fix the underlying forgetful functor over a
  field and obtain equality of tensor filtrations.
-/

public section

namespace TauCeti

open GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ}

attribute [local instance] standardComodule

namespace GeneralLinear

/-- Every decreasing, exhaustive, separated ℤ-filtration of the standard representation of
GLₙ over a field extends uniquely to a tensor filtration of the forgetful functor. -/
theorem existsUnique_tensorFiltration_step_eq (E : ℤ → Submodule k (Fin n → k))
    (hE : Antitone E) (hex : ⨆ a, E a = ⊤) (hsep : ⨅ a, E a = ⊥) :
    ∃! F : TensorFiltration k (coordinateHopfAlgebra k n),
      ∀ a, F.step (FGComoduleCat.of (Fin n → k)) a = E a := by
  obtain ⟨μ, hμ⟩ := exists_cocharacter_weightFiltration_eq E hE hex hsep
  have hstep (a : ℤ) : (TensorFiltration.ofCocharacter μ).step
      (FGComoduleCat.of (Fin n → k)) a = E a :=
    (TensorFiltration.step_ofCocharacter μ (FGComoduleCat.of (Fin n → k)) a).trans (hμ a)
  refine ⟨TensorFiltration.ofCocharacter μ, hstep, ?_⟩
  intro F hF
  exact TensorFiltration.ext_of_isFaithful (M := FGComoduleCat.of (Fin n → k))
    (isFaithful_standardComodule k n) fun a ↦ (hF a).trans (hstep a).symm

end GeneralLinear

/-- Every tensor filtration of the forgetful functor for GLₙ over a field splits over that
field. -/
theorem TensorFiltration.isSplit_generalLinear
    (F : TensorFiltration k (coordinateHopfAlgebra k n)) : F.IsSplit := by
  obtain ⟨μ, hμ⟩ := exists_cocharacter_weightFiltration_eq
    (F.step (FGComoduleCat.of (Fin n → k))) (F.step_antitone _) (F.iSup_step _) (F.iInf_step _)
  refine TensorFiltration.isSplit_iff.mpr ⟨μ, ?_⟩
  exact TensorFiltration.ext_of_isFaithful (M := FGComoduleCat.of (Fin n → k))
    (isFaithful_standardComodule k n) fun a ↦
      (TensorFiltration.step_ofCocharacter μ (FGComoduleCat.of (Fin n → k)) a).trans (hμ a)

end TauCeti
