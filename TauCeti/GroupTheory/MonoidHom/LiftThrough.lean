/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Lifts of a monoid homomorphism

The kernel of a group homomorphism acts by conjugation on the lifts through it.
-/

public section

namespace MonoidHom

section Basic

variable {Γ G E : Type*} [MulOne Γ] [MulOne G] [MulOne E]

/-- A homomorphism lifting `φ` through `π`. -/
structure LiftThrough (π : E →* G) (φ : Γ →* G) where
  /-- The homomorphism to the source of the reduction. -/
  toHom : Γ →* E
  /-- The homomorphism reduces to `φ`. -/
  comp_toHom : π.comp toHom = φ

namespace LiftThrough

variable {π : E →* G} {φ : Γ →* G}

@[simp]
theorem apply_toHom (σ : LiftThrough π φ) (γ : Γ) : π (σ.toHom γ) = φ γ :=
  DFunLike.congr_fun σ.comp_toHom γ

@[ext]
theorem ext {σ τ : LiftThrough π φ} (h : ∀ γ, σ.toHom γ = τ.toHom γ) : σ = τ := by
  cases σ
  cases τ
  congr
  exact MonoidHom.ext h

end LiftThrough

end Basic

namespace LiftThrough

variable {Γ G E : Type*} [Monoid Γ] [MulOneClass G] [Group E]
  {π : E →* G} {φ : Γ →* G}

/-- Conjugation by a subgroup of the kernel preserves lifts. -/
@[instance_reducible]
def conjugation {K : Subgroup E} (hK : K ≤ π.ker) : MulAction K (LiftThrough π φ) :=
  let _ : MulAction K (Γ →* E) :=
    MulAction.compHom _ (ConjAct.toConjAct.toMonoidHom.comp K.subtype)
  let _ : SMul K (LiftThrough π φ) := ⟨fun t σ ↦ ⟨t • σ.toHom, by
    ext1 γ
    have ht : π t.val = 1 := MonoidHom.mem_ker.mp (hK t.property)
    have hi : π t.val⁻¹ = 1 := MonoidHom.mem_ker.mp (π.ker.inv_mem (hK t.property))
    change π ((ConjAct.toConjAct t.val • σ.toHom) γ) = φ γ
    rw [MonoidHom.conjAct_smul_def, ConjAct.ofConjAct_toConjAct]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      ht, hi, mul_one, one_mul, apply_toHom]⟩⟩
  Function.Injective.mulAction toHom
    (fun _ _ h ↦ ext fun γ ↦ DFunLike.congr_fun h γ) (fun _ _ ↦ rfl)

/-- The value of a lift conjugated by an element of any subgroup of the reduction kernel. -/
theorem conjugation_toHom_smul {K : Subgroup E} (hK : K ≤ π.ker)
    (t : K) (σ : LiftThrough π φ) (γ : Γ) :
    letI := conjugation (φ := φ) hK
    (t • σ).toHom γ = t.val * σ.toHom γ * t.val⁻¹ :=
  (rfl)

instance : MulAction π.ker (LiftThrough π φ) := conjugation le_rfl

@[simp]
theorem toHom_smul (t : π.ker) (σ : LiftThrough π φ) (γ : Γ) :
    (t • σ).toHom γ = t.val * σ.toHom γ * t.val⁻¹ :=
  conjugation_toHom_smul le_rfl t σ γ

/-- Lifts up to conjugation by a subgroup of the reduction kernel. -/
abbrev ConjClasses (π : E →* G) (φ : Γ →* G) {K : Subgroup E} (hK : K ≤ π.ker) :=
  letI := conjugation (φ := φ) hK
  MulAction.orbitRel.Quotient K (LiftThrough π φ)

end LiftThrough

end MonoidHom
