/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.GroupTheory.DoubleCoset.DeltaForm

/-!
# Evaluation at free character levels

For an embedded subgroup and a level with trivial class stabilizers, every choice of
coefficient vectors at representatives of the double cosets extends to a coinduced function
at that character level. This is the free-level case of the class description of algebraic
modular forms in Gross, *Algebraic modular forms*, §§4–6. The proof uses Tau Ceti's
`deltaForm` at the representative of each class and does not require finitely many classes.
-/

public section

namespace Representation

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)
  (c : DoubleCoset.Quotient (φ.range : Set G) K → G)

/-- When the rational subgroup embeds and its class stabilizers are trivial, evaluation at
representatives realizes every family of coefficient vectors. -/
theorem weightSpaceCoindEval_surjective_of_mackeySubgroup_eq_bot
    (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, TauCeti.mackeySubgroup (c q) K φ.range = ⊥) :
    Function.Surjective (weightSpaceCoindEval ρ φ χ c) := by
  let e := φ.ofInjective hφ
  let τ : Representation R φ.range V := ρ.comp e.symm.toMonoidHom
  let : DistribMulAction φ.range V := DistribMulAction.compHom V τ
  let : SMulCommClass R φ.range V := ⟨fun r a v ↦ ((τ a).map_smul r v).symm⟩
  intro v
  -- On each class use just the delta form with base point its representative.
  let d q := TauCeti.deltaForm φ.range χ (c q) (v q)
  let f : G → V := fun g ↦ d (DoubleCoset.mk φ.range K g) g
  have hf : f ∈ coindV φ ρ := by
    rw [mem_coindV]
    intro h g
    have he : (e h : G) = φ h := MonoidHom.ofInjective_apply hφ
    simp only [f, ← he, DoubleCoset.mk_mem_mul, d, TauCeti.deltaForm_mul_left]
    -- The transported action evaluates `ρ` on the inverse image of the translating element.
    change ρ (e.symm (e h)) _ = ρ h _
    rw [e.symm_apply_apply]
  refine ⟨⟨⟨f, hf⟩, mem_weightSpace_coind_comp_subtype_iff.mpr fun k g ↦ ?_⟩, ?_⟩
  · simp only [f, DoubleCoset.mk_mul_mem, d,
      TauCeti.deltaForm_mul_right χ _ _ _ k (fun _ ↦ Commute.all _ _)]
  · funext q
    simpa only [weightSpaceCoindEval_apply, f, hc, d] using
      TauCeti.deltaForm_self_of_eq_bot χ (v q) (hfree q)

end Representation
