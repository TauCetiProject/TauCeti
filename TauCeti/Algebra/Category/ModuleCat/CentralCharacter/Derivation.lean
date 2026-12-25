/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Lie.Derivation.Continuous
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Annihilator

/-!
# Derivation actions on discrete modules with strict central character

For a continuous center-linear family `D` of continuous derivations and a discrete module
of strict character `χ`, the operator `D ξ a` on the module is unchanged if `ξ` changes by
an element of the closure of `(ker χ) • Ω`. In particular, for a family on continuous
differentials this gives independence of cotangent lifts whose difference lies in that closure.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [SeparatelyContinuousMul A]
  [ContinuousConstSMul R A] {Ω : Type*} [TopologicalSpace Ω] {χ : Subalgebra.center R A →ₐ[R] R}

namespace discreteCentralCharacterModules

variable {M : ModuleCat.{v} A} (hM : discreteCentralCharacterModules χ M)

include hM

variable [AddCommMonoid Ω] [Module (Subalgebra.center R A) Ω]
  (D : Ω →L[Subalgebra.center R A] continuousDerivationLieAlgebra R A) in
/-- Parameters in the closed span of multiples by the character kernel give operators
annihilating the module, even when the algebraic span is not closed. -/
theorem derivation_apply_smul_eq_zero_of_mem_closure {ξ : Ω}
    (hξ : ξ ∈ closure ↑(RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)))
    (a : A) (m : M) : ((D ξ : derivationLieAlgebra R A) : Module.End R A) a • m = 0 := by
  obtain ⟨hd, hc⟩ := (discreteCentralCharacterModules_iff χ M).mp hM
  let F : Ω →L[Subalgebra.center R A] A :=
    { toFun x := ((D x : derivationLieAlgebra R A) : Module.End R A) a
      map_add' x y := by simp only [map_add, AddMemClass.coe_add, LinearMap.add_apply]
      map_smul' z x := by simp [Subalgebra.smul_def]
      cont := continuousDerivationLieAlgebra.continuous_iff.mp D.continuous a }
  have hz := (centralCharacterModules_iff_ker_smul_eq_zero χ M).mp hc
  have hker : RingHom.ker (χ : _ →+* R) ≤ Module.annihilator (Subalgebra.center R A) M :=
    fun z h => Module.mem_annihilator.mpr fun n => (Subalgebra.smul_def z n).trans (hz z h n)
  exact Module.mem_annihilator.mp (F.apply_mem_annihilator_of_mem_closure_smul_top hker
    (M.isClosed_annihilator_of_discreteModules hd) hξ) m

variable [AddCommGroup Ω] [Module (Subalgebra.center R A) Ω]
  (D : Ω →L[Subalgebra.center R A] continuousDerivationLieAlgebra R A)

/-- Two global parameters with the same value in the fiber at `χ` give exactly the same
off-diagonal action on every discrete module of strict character `χ`. -/
theorem derivation_apply_smul_eq_of_sub_mem_closure {ξ η : Ω}
    (hξη : ξ - η ∈ closure ↑(RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)))
    (a : A) (m : M) :
    ((D ξ : derivationLieAlgebra R A) : Module.End R A) a • m =
      ((D η : derivationLieAlgebra R A) : Module.End R A) a • m := by
  simpa only [map_sub, AddSubgroupClass.coe_sub, LinearMap.sub_apply, sub_smul, sub_eq_zero] using
    derivation_apply_smul_eq_zero_of_mem_closure hM D hξη a m

end discreteCentralCharacterModules

end TauCeti
