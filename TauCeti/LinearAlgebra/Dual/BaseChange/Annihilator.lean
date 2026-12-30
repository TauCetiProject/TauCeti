/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Dual annihilators after scalar extension

Let `A` be an `R`-algebra and `L` a submodule of an `R`-module `M`. The scalar-extended evaluation
map `A ⊗[R] M^* → (A ⊗[R] M)^*` (`TauCeti.Module.Dual.baseChangeEvaluation`) carries the scalar
extension `A L^⊥` of the dual annihilator of `L` into the dual annihilator `(A L)^⊥` of the scalar
extension of `L` (`TauCeti.Module.Dual.map_baseChange_dualAnnihilator_le`), since the pairing of
`1 ⊗ φ` with `1 ⊗ x` is `φ x`.

When `M` is finite projective and `L` has a complement `T`, the isomorphism
`A ⊗[R] M^* ≅ (A ⊗[R] M)^*` (`TauCeti.Module.Dual.baseChangeEvaluationEquiv`) carries `A L^⊥`
onto `(A L)^⊥` (`TauCeti.Module.Dual.map_baseChange_dualAnnihilator`): both `(A L^⊥, A T^⊥)` and
`((A L)^⊥, (A T)^⊥)` are complementary pairs, and the isomorphism carries each member of the first
into the corresponding member of the second, so the modular law gives equality.
-/

public section

open Module Submodule
open scoped TensorProduct

namespace TauCeti.Module.Dual

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]

/-- The scalar-extended evaluation map carries the scalar extension `A L^⊥` of the dual annihilator
of `L` into the dual annihilator `(A L)^⊥` of the scalar extension of `L`. -/
theorem map_baseChange_dualAnnihilator_le (L : Submodule R M) :
    (L.dualAnnihilator.baseChange A).map (baseChangeEvaluation (R := R) (M := M) (A := A)) ≤
      (L.baseChange A).dualAnnihilator := by
  rw [baseChange_eq_span, map_span, span_le]
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  refine (mem_dualAnnihilator _).mpr fun w hw ↦ LinearMap.mem_ker.mp
    ((span_le.mpr ?_ : _ ≤ LinearMap.ker (baseChangeEvaluation (TensorProduct.mk R A _ 1 φ))) <|
      baseChange_eq_span (A := A) L ▸ hw)
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.mk_apply, TensorProduct.mk_apply,
    baseChangeEvaluation_tmul, (mem_dualAnnihilator φ).mp hφ x hx, map_zero, mul_zero]

/-- For a finite projective module `M` and complementary submodules `L` and `T`, the isomorphism
`A ⊗[R] M^* ≅ (A ⊗[R] M)^*` carries the scalar extension `A L^⊥` of the dual annihilator of `L`
onto the dual annihilator `(A L)^⊥` of the scalar extension of `L`. -/
theorem map_baseChange_dualAnnihilator [Module.Finite R M] [Module.Projective R M]
    {L T : Submodule R M} (h : IsCompl L T) :
    (L.dualAnnihilator.baseChange A).map
        (baseChangeEvaluationEquiv (R := R) (M := M) (A := A)).toLinearMap =
      (L.baseChange A).dualAnnihilator := by
  rw [baseChangeEvaluationEquiv_toLinearMap]
  refine le_antisymm (map_baseChange_dualAnnihilator_le L) fun χ hχ ↦ ?_
  set e := baseChangeEvaluation (R := R) (M := M) (A := A) with he
  have htop : (L.dualAnnihilator.baseChange A).map e ⊔ (T.dualAnnihilator.baseChange A).map e =
      ⊤ := by
    rw [← Submodule.map_sup, ((isCompl_dualAnnihilator _ _ h).baseChange A).sup_eq_top,
      Submodule.map_top, he, ← baseChangeEvaluationEquiv_toLinearMap, LinearEquiv.range]
  have hbot : (T.dualAnnihilator.baseChange A).map e ⊓ (L.baseChange A).dualAnnihilator = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (map_baseChange_dualAnnihilator_le T)).trans
      (inf_comm (T.baseChange A).dualAnnihilator _ ▸
        (isCompl_dualAnnihilator _ _ (h.baseChange A)).inf_eq_bot.le))
  -- the modular law
  have hχ' : χ ∈ ((L.dualAnnihilator.baseChange A).map e ⊔
      (T.dualAnnihilator.baseChange A).map e) ⊓ (L.baseChange A).dualAnnihilator :=
    ⟨htop ▸ mem_top, hχ⟩
  rwa [sup_inf_assoc_of_le _ (map_baseChange_dualAnnihilator_le L), hbot, sup_bot_eq] at hχ'

end TauCeti.Module.Dual
