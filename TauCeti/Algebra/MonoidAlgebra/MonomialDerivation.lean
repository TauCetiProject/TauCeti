/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.MonoidAlgebra.WeightDerivation

/-!
# Monomial logarithmic derivations

Multiplying the weight derivation of an additive character by a monomial gives a homogeneous
logarithmic derivation. The commutator is again a monomial derivation, of degree the sum of the
input degrees. This is the bracket of logarithmic vector fields used by Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*, Example 2.1(i).

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/MonoidAlgebra/Derivation.lean` at commit `b8e87a259d4a511370e5f8365cc9bc604614d979`
(Apache 2.0). Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace AddMonoidAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M]

/-- The weight derivation associated to `m`, multiplied by the monomial of degree `n`. -/
noncomputable def monomialDerivation (n : M) : (M →+ R) →ₗ[R] Derivation R R[M] R[M] where
  toFun m := (single n 1 : R[M]) • weightDerivation m
  map_add' m m' := by
    have h : weightDerivation (m + m') = weightDerivation m + weightDerivation m' := by
      apply Derivation.ext
      intro x
      ext p
      simp [add_mul]
    rw [h, smul_add]
  map_smul' c m := by
    have h : weightDerivation (c • m) = c • weightDerivation m := by
      apply Derivation.ext
      intro x
      ext p
      simp [mul_assoc]
    simpa only [h, RingHom.id_apply] using
      (smul_comm (single n 1 : R[M]) c (weightDerivation m))

/-- A monomial derivation sends a monomial to the shifted monomial times its weight. -/
@[simp]
theorem monomialDerivation_single (n : M) (m : M →+ R) (p : M) (r : R) :
    monomialDerivation n m (single p r) = single (n + p) (m p * r) := by
  simp [monomialDerivation, smul_eq_mul, single_mul_single]

/-- The commutator weights are obtained by evaluating each character on the other degree. -/
theorem lie_monomialDerivation {S : Type*} [CommRing S] (n n' : M) (m m' : M →+ S) :
    ⁅monomialDerivation n m, monomialDerivation n' m'⁆ =
      monomialDerivation (n + n') (m n' • m' - m' n • m) := by
  apply Derivation.coe_injective
  refine congrArg (fun f : S[M] →ₗ[S] S[M] ↦ (f : S[M] → S[M])) (lhom_ext' ?_)
  intro p
  apply LinearMap.ext
  intro r
  simp only [LinearMap.comp_apply, lsingle_apply, Derivation.coeFn_coe,
    Derivation.commutator_apply, monomialDerivation_single, map_add, AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply, smul_eq_mul, add_assoc, add_left_comm n' n p, ← single_sub]
  congr 1
  ring

end AddMonoidAlgebra
