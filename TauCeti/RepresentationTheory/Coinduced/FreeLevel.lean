/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Coinduced character levels with trivial stabilizers

When the inducing homomorphism is injective and the class stabilizers are trivial, each class
representative can be assigned an arbitrary coefficient vector. The stabilizer criterion for
evaluation extends these assignments equivariantly, even when the set of classes is infinite.
This is the evaluation description used for free levels of algebraic modular forms
(Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6).
-/

public section

open TauCeti

namespace TauCeti

/-- At a point `g` with trivial stabilizer `mackeySubgroup g K φ.range`, for an injective `φ`,
`φ h · g · k = g` with `k ∈ K` forces `h = 1` and `k = 1`. -/
theorem eq_one_of_map_mul_mul_eq_of_mackeySubgroup_eq_bot {H G : Type*} [Group H] [Group G]
    {φ : H →* G} (hφ : Function.Injective φ) {K : Subgroup G} {g : G}
    (hfree : mackeySubgroup g K φ.range = ⊥) {h : H} {k : K} (he : φ h * g * k = g) :
    h = 1 ∧ k = 1 := by
  have hconj : g⁻¹ * φ h * g = (k : G)⁻¹ := by
    rw [mul_assoc, eq_mul_inv_of_mul_eq he, inv_mul_cancel_left]
  have hm : φ h ∈ mackeySubgroup g K φ.range :=
    mem_mackeySubgroup_iff.mpr ⟨⟨h, rfl⟩, hconj ▸ K.inv_mem k.property⟩
  rw [hfree, Subgroup.mem_bot] at hm
  refine ⟨(map_eq_one_iff φ hφ).mp hm, Subtype.ext ?_⟩
  simpa [hm] using hconj.symm

end TauCeti

namespace Representation

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)
  (c : DoubleCoset.Quotient (φ.range : Set G) K → G)

/-- If the inducing homomorphism is injective and the class stabilizers are trivial, then every
assignment of values to the double coset representatives extends to a coinduced character-level
function. No finiteness assumption on the class set is needed. -/
theorem weightSpaceCoindEval_surjective (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥) :
    Function.Surjective (weightSpaceCoindEval ρ φ χ c) := by
  intro m
  apply (mem_range_weightSpaceCoindEval_iff ρ φ χ hc).mpr
  intro q h k he
  obtain ⟨rfl, rfl⟩ := eq_one_of_map_mul_mul_eq_of_mackeySubgroup_eq_bot hφ (hfree q) he
  simp

/-- If the inducing homomorphism is injective and the class stabilizers are trivial, evaluation
on representatives identifies the coinduced character level with one copy of the coefficient
module per double coset, taken as a product. -/
noncomputable def weightSpaceCoindEvalEquiv (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥) :
    weightSpace ((coind φ ρ).comp K.subtype) χ ≃ₗ[R]
      (DoubleCoset.Quotient (φ.range : Set G) K → V) :=
  LinearEquiv.ofBijective (weightSpaceCoindEval ρ φ χ c)
    ⟨weightSpaceCoindEval_injective ρ φ χ c hc, weightSpaceCoindEval_surjective ρ φ χ c hφ hc hfree⟩

/-- The equivalence evaluates the underlying function at the chosen representative. -/
-- Evaluate before `MonoidHom.coe_range` normalizes the dependent index type.
@[simp↓]
theorem weightSpaceCoindEvalEquiv_apply (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥)
    (f : weightSpace ((coind φ ρ).comp K.subtype) χ)
    (q : DoubleCoset.Quotient (φ.range : Set G) K) :
    weightSpaceCoindEvalEquiv ρ φ χ c hφ hc hfree f q = f.val.val (c q) :=
  weightSpaceCoindEval_apply ρ φ χ c f q

end Representation
