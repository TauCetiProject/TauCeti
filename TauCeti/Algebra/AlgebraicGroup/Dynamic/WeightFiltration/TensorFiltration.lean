/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.TensorFiltration
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison

/-!
# Cocharacters with the same tensor filtration

Let `G = Spec H` be an affine group over a field `k`. Two cocharacters `μ` and `ν` of `G` define the
same tensor filtration of the finite representations of `G` exactly when a rational point of the
dynamic parabolic of `μ` conjugates `μ` to `ν`.

This is `BialgHom.forall_weightFiltration_eq_iff_exists_mem_parabolic_conjCocharacter_eq`, stated
for tensor filtrations.

## Main results

* `TauCeti.TensorFiltration.ofCocharacter_eq_ofCocharacter_iff`: the criterion.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, §5.8.2. They attribute the criterion to N. Saavedra Rivano, *Catégories
  Tannakiennes*, IV §2.2.4.
-/

public section

open TauCeti.Cocharacter

namespace TauCeti.TensorFiltration

universe u v

/-- **When two cocharacters define the same tensor filtration.** This holds exactly when a rational
point of the dynamic parabolic of `μ` conjugates `μ` to `ν`. -/
theorem ofCocharacter_eq_ofCocharacter_iff {k : Type u} {H : Type v} [Field k] [CommSemiring H]
    [HopfAlgebra k H] {μ ν : H →ₐc[k] LaurentPolynomial k} :
    ofCocharacter μ = ofCocharacter ν ↔ ∃ p ∈ parabolic k μ, μ.conjCocharacter p = ν := by
  -- As a vector space over `k`, the Hopf algebra `H` is an additive group, hence projective.
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  have : Module.Projective k H := inferInstance
  refine ⟨fun h ↦ (μ.forall_weightFiltration_eq_iff_exists_mem_parabolic_conjCocharacter_eq ν).mp
    fun M a ↦ weightFiltration_eq_of_ofCocharacter_eq h M a, ?_⟩
  rintro ⟨p, hp, rfl⟩
  ext1
  funext M a
  rw [step_ofCocharacter, step_ofCocharacter,
    μ.weightFiltration_conjCocharacter_of_mem_parabolic hp]

end TauCeti.TensorFiltration
