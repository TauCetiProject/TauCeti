/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Conjugation of the lifts of a monoid homomorphism

The kernel of a group homomorphism acts by conjugation on the lifts through it, the subtype
`MonoidHom.LiftThrough`.
-/

public section

namespace MonoidHom

namespace LiftThrough

variable {Γ G E : Type*} [Monoid Γ] [MulOneClass G] [Group E]
  {π : E →* G} {φ : Γ →* G}

/-- Conjugation by a subgroup of the kernel preserves lifts. -/
@[instance_reducible]
def conjugation {K : Subgroup E} (hK : K ≤ π.ker) : MulAction K (LiftThrough π φ) :=
  let _ : MulAction K (Γ →* E) :=
    MulAction.compHom _ (ConjAct.toConjAct.toMonoidHom.comp K.subtype)
  let _ : SMul K (LiftThrough π φ) := ⟨fun t σ ↦ ⟨t • σ.val, by
    ext1 γ
    have ht : π t.val = 1 := MonoidHom.mem_ker.mp (hK t.property)
    have hi : π t.val⁻¹ = 1 := MonoidHom.mem_ker.mp (π.ker.inv_mem (hK t.property))
    rw [MulAction.compHom_smul_def]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      MonoidHom.conjAct_smul_def, ConjAct.ofConjAct_toConjAct, MulAut.conj_apply, map_mul, ht, hi,
      mul_one, one_mul, apply_coe]⟩⟩
  Function.Injective.mulAction Subtype.val Subtype.val_injective (fun _ _ ↦ rfl)

/-- The value of a lift conjugated by an element of any subgroup of the reduction kernel. -/
theorem conjugation_coe_smul_apply {K : Subgroup E} (hK : K ≤ π.ker)
    (t : K) (σ : LiftThrough π φ) (γ : Γ) :
    letI := conjugation (φ := φ) hK
    (t • σ).val γ = t.val * σ.val γ * t.val⁻¹ :=
  (rfl)

instance : MulAction π.ker (LiftThrough π φ) := conjugation le_rfl

/-- The action of the reduction kernel on a lift is conjugation of its values. -/
@[simp]
theorem coe_smul_apply (t : π.ker) (σ : LiftThrough π φ) (γ : Γ) :
    (t • σ).val γ = t.val * σ.val γ * t.val⁻¹ :=
  conjugation_coe_smul_apply le_rfl t σ γ

/-- Lifts up to conjugation by a subgroup of the reduction kernel. -/
abbrev ConjClasses (π : E →* G) (φ : Γ →* G) {K : Subgroup E} (hK : K ≤ π.ker) :=
  letI := conjugation (φ := φ) hK
  MulAction.orbitRel.Quotient K (LiftThrough π φ)

end LiftThrough

end MonoidHom
