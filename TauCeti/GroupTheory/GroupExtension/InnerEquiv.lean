/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.EquivCocycles

/-!
# Inner equivalences of group extensions

For two equivalences of group extensions with abelian kernel, assume the target induces
the given action. Then `GroupExtension.InducesAction.isMulCoboundary₁_equivCocycles_iff`
detects conjugacy by the kernel. With the identity as reference it detects inner
automorphisms by kernel elements.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §§2.8–2.9.
-/

public section

open groupCohomology

namespace GroupExtension.InducesAction

variable {Γ B E E' : Type*} [Group Γ] [CommGroup B] [Group E] [Group E']
  [MulDistribMulAction Γ B] {S : GroupExtension B E Γ} {T : GroupExtension B E' Γ}

/-- If the target induces the given action, conjugating `f` by `T.inl a` gives `g`
exactly when their comparison cocycle takes the value `a / (γ • a)` at every `γ`. -/
-- This changes a condition on the quotient into one on the total group, not a simp rule.
theorem equivCocycles_eq_div_smul_iff (hT : T.InducesAction) (f g : S.Equiv T) (a : B) :
    (∀ γ, (hT.equivCocycles f g).val γ = a / (γ • a)) ↔
      ∀ e, g e = MulAut.conj (T.inl a) (f e) := by
  rw [S.rightHom_surjective.forall]
  refine forall_congr' fun e ↦ ?_
  rw [← T.inl_injective.eq_iff, inl_equivCocycles_apply, map_div]
  rw [← f.rightHom_map e, ← (T.inducesAction_iff.mp hT) (f e) a, inl_conjAct_comm]
  simp only [MulAut.conj_apply, div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc,
    mul_left_inj]

/-- If the target induces the given action, two extension equivalences differ by
conjugation by a kernel element exactly when their comparison cocycle is a coboundary.
The coboundary witness for conjugation by `T.inl a` is `a⁻¹`. -/
-- Expanding to an existential would make the expression larger.
theorem isMulCoboundary₁_equivCocycles_iff (hT : T.InducesAction) (f g : S.Equiv T) :
    IsMulCoboundary₁ (hT.equivCocycles f g).val ↔
      ∃ a : B, ∀ e, g e = MulAut.conj (T.inl a) (f e) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, (hT.equivCocycles_eq_div_smul_iff f g a⁻¹).mp ?_⟩
    intro γ
    rw [smul_inv', inv_div_inv, ha]
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, fun γ ↦ ?_⟩
    rw [smul_inv', inv_div_inv, (hT.equivCocycles_eq_div_smul_iff f g a).mpr ha γ]

end GroupExtension.InducesAction
