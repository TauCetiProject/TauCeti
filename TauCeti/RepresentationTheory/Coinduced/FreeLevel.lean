/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.GroupTheory.DoubleCoset.DeltaForm

/-!
# Coinduced character levels with trivial stabilizers

When the inducing homomorphism is injective and the class stabilizers are trivial, each class
representative can be assigned an arbitrary coefficient vector. The delta form on that class
extends the assignment equivariantly, even when the set of classes is infinite. This is the
evaluation description used for free levels of algebraic modular forms (Gross, *Algebraic modular
forms*, Israel J. Math. 113 (1999), §§4–6).
-/

public section

open TauCeti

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
  let ρ' := ρ.comp (MonoidHom.ofInjective hφ).symm.toMonoidHom
  let : DistribMulAction φ.range V := .compHom V ρ'
  have hsmul (a : φ.range) (w : V) : a • w = ρ' a w := by
    rw [MulAction.compHom_smul_def ρ', Module.End.smul_def]
  let : SMulCommClass R φ.range V := ⟨fun r a w ↦ by
    simp only [hsmul, LinearMap.map_smul]⟩
  intro v
  let f (g : G) :=
    deltaForm φ.range χ (c (DoubleCoset.mk φ.range K g)) (v (DoubleCoset.mk φ.range K g)) g
  have hleft (h : H) (g : G) : f (φ h * g) = ρ h (f g) := by
    let a := MonoidHom.ofInjective hφ h
    have ha : (a : G) = φ h := MonoidHom.ofInjective_apply hφ
    have hact : a • f g = ρ h (f g) := by
      simp only [hsmul, ρ', a, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
    rw [← ha]
    simpa only [f, DoubleCoset.mk_mem_mul a g, deltaForm_mul_left] using hact
  have hright (u : K) (g : G) : f (g * u) = χ u • f g := by
    dsimp only [f]
    rw [DoubleCoset.mk_mul_mem u g, deltaForm_mul_right (hk := fun _ ↦ Commute.all _ _)]
  let F : coindV φ ρ := ⟨f, (mem_coindV φ ρ f).2 hleft⟩
  refine ⟨⟨F, mem_weightSpace_coind_comp_subtype_iff.mpr hright⟩, ?_⟩
  funext q
  have hval : f (c q) = v q := by
    dsimp only [f]
    rw [hc q, deltaForm_self_of_eq_bot χ _ (hfree q)]
  rw [weightSpaceCoindEval_apply]
  exact hval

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
