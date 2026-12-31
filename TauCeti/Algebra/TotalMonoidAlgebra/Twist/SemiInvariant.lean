/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.TotalMonoidAlgebra.Twist.Basic
import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Semi-invariant formal series

For a family of changes of exponents `α γ` and characters `φ γ`, the coefficient relation
`f (α γ p) = c γ • φ γ p • f p` describes expansions of weight multiplier `c` at a cusp.
The character is part of the coordinate change and is shared by all weights.
No group structure on the indexing type is necessary.

* `TotalAddMonoidAlgebra.semiInvariants` is the submodule of coefficient families
  satisfying the relation, equivalently the common eigenspace
  of the twists for the inverse multipliers.
* `TotalAddMonoidAlgebra.convolution_mem_semiInvariants` multiplies weights under convolution.
* `TotalAddMonoidAlgebra.invariants` is the subalgebra of scalar series fixed by all twists.
  Its convolution action preserves each weight space.
-/

public section

open Finset Multiplicative

namespace TotalAddMonoidAlgebra

variable {Γ R P N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]

section Coefficients

variable [AddZeroClass P] (α : Γ → P ≃+ P) (φ : Γ → Multiplicative P →* Rˣ) (c : Γ → Rˣ)

variable (N) in
/-- Module-valued series satisfying the transformation law with multiplier `c`. -/
def semiInvariants : Submodule R (P → N) :=
  ⨅ γ, LinearMap.eqLocus (twistLinearEquiv (α γ) (φ γ)).toLinearMap
    (DistribMulAction.toLinearEquiv R (P → N) (c γ)⁻¹).toLinearMap

variable {α φ c} {d : Γ → Rˣ} {f : P → N} {x : R⟦P⟧}

/-- The pullback eigenvalue is the inverse of the coefficient multiplier. -/
theorem mem_semiInvariants_iff_twistLinearEquiv :
    f ∈ semiInvariants N α φ c ↔
      ∀ γ, twistLinearEquiv (α γ) (φ γ) f = (c γ)⁻¹ • f := by
  simp [semiInvariants, Submodule.mem_iInf, LinearMap.mem_eqLocus]

/-- Membership is equivalent to the coefficient transformation law. The weight multiplier
`c γ` acts directly on the coefficient after the phase, while its inverse is the eigenvalue
of the twist. -/
theorem mem_semiInvariants :
    f ∈ semiInvariants N α φ c ↔ ∀ γ p, f (α γ p) = c γ • φ γ (ofAdd p) • f p := by
  rw [mem_semiInvariants_iff_twistLinearEquiv]
  refine forall_congr' fun γ ↦ ?_
  conv_lhs => rw [funext_iff, (α γ).surjective.forall]
  simp [inv_smul_eq_iff, eq_comm]

/-- At the constant coefficient only the weight multiplier remains. -/
theorem smul_apply_zero_of_mem_semiInvariants (hf : f ∈ semiInvariants N α φ c) (γ : Γ) :
    c γ • f 0 = f 0 := by
  simpa using (mem_semiInvariants.mp hf γ 0).symm

variable [HasAntidiagonal P]

/-- Multiplication of a scalar expansion and a module-valued expansion multiplies their
weight multipliers, with the same phase on the resulting expansion. -/
theorem convolution_mem_semiInvariants (hx : x.coeff ∈ semiInvariants R α φ c)
    (hf : f ∈ semiInvariants N α φ d) :
    convolution x f ∈ semiInvariants N α φ (c * d) := by
  rw [mem_semiInvariants_iff_twistLinearEquiv] at hx hf ⊢
  intro γ
  rw [twistLinearEquiv_convolution, hx, hf]
  funext p
  simp [convolution_apply, Finset.smul_sum, Units.smul_def, ← mul_smul,
    mul_assoc, mul_comm, mul_left_comm]

end Coefficients

variable [AddMonoid P] [HasAntidiagonal P] [DecidableEq P]
  {α : Γ → P ≃+ P} {φ : Γ → Multiplicative P →* Rˣ} {c : Γ → Rˣ} {x : R⟦P⟧}

/-- The scalar version of the transformation law on the algebra of series. -/
theorem coeff_mem_semiInvariants_iff :
    x.coeff ∈ semiInvariants R α φ c ↔
      ∀ γ, twistAlgEquiv (α γ) (φ γ) x = (c γ)⁻¹ • x := by
  simp [mem_semiInvariants_iff_twistLinearEquiv, ← coeff_inj, funext_iff, Units.smul_def]

variable (α φ) in
/-- The scalar series fixed by every coordinate change. -/
def invariants : Subalgebra R R⟦P⟧ :=
  ⨅ γ, AlgHom.equalizer (twistAlgEquiv (α γ) (φ γ)).toAlgHom (AlgHom.id R _)

theorem mem_invariants :
    x ∈ invariants α φ ↔ ∀ γ, twistAlgEquiv (α γ) (φ γ) x = x := by
  simp [invariants]

/-- Invariant series are precisely the scalar semi-invariants of trivial multiplier. -/
@[simp]
theorem coeff_mem_semiInvariants_one :
    x.coeff ∈ semiInvariants R α φ 1 ↔ x ∈ invariants α φ := by
  simp [coeff_mem_semiInvariants_iff, mem_invariants]

/-- Invariant scalar series act on every space of semi-invariants by convolution. -/
instance instModuleInvariantsSemiInvariants :
    Module (invariants α φ) (semiInvariants N α φ c) := by
  letI := convolutionModule R P N
  -- Restriction along the inclusion acts by convolution with the underlying series.
  letI := Module.compHom (P → N) (invariants α φ).val.toRingHom
  letI : SMul (invariants α φ) (semiInvariants N α φ c) :=
    ⟨fun x f ↦ ⟨convolution x.val f.val, by
      simpa using convolution_mem_semiInvariants (coeff_mem_semiInvariants_one.mpr x.property)
        f.property⟩⟩
  exact Function.Injective.module _ (semiInvariants N α φ c).subtype.toAddMonoidHom
    (semiInvariants N α φ c).subtype_injective fun x f ↦
      (convolutionModule_smul x.val f.val).symm

@[simp]
theorem coe_invariants_smul (x : invariants α φ) (f : semiInvariants N α φ c) :
    (↑(x • f) : P → N) = convolution x.val f.val := (rfl)

/-- The convolution action extends the original coefficientwise scalar action. -/
instance instIsScalarTowerInvariantsSemiInvariants :
    IsScalarTower R (invariants α φ) (semiInvariants N α φ c) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r f
  apply Subtype.ext
  rw [coe_invariants_smul, Subalgebra.coe_algebraMap, algebraMap_apply, single_zero_convolution]
  simp

end TotalAddMonoidAlgebra
