/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Lift

/-!
# Equivariant homomorphisms on the kernel of a group extension

Let `1 → N → E → Q → 1` be an extension of groups, with `N` not necessarily abelian, and let
`s : Q → E` be a section with `s 1 = 1`. Put `φ_q(n) = s_q n s_q⁻¹`, and let
`c_(q,r) = s_q s_r s_(qr)⁻¹ ∈ N` be the factor set of `s`
(`TauCeti.GroupExtension.factorSetFun`).

A homomorphism from `E` to a monoid `M` is the same as a homomorphism `π : N → M` with elements
`u_q` of `M` such that `u_1 = 1`, `u_q π(n) = π(φ_q(n)) u_q` and `u_q u_r = π(c_(q,r)) u_(qr)`: the
homomorphism is `n s_q ↦ π(n) u_q`, which is `GroupExtension.Section.lift`. For `M` the
endomorphisms of a vector space these are the objects of the equivariantization of the
representations of `N` under `Q`. For the extension `C₂ → C₄ → C₂` and the nontrivial element `q`
of the quotient, `c_(q,q)` is not `1`, and so a strict action of `Q` is not enough.

## Main definitions

* `GroupExtension.Section.EquivariantHom`: the pairs `(π, u)`.
* `GroupExtension.Section.equivariantHomEquiv`: the bijection with the homomorphisms `E →* M`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Exercise 4.15.3.
-/

public section

namespace GroupExtension.Section

open TauCeti.GroupExtension

variable {N E Q : Type*} [Group N] [Group E] [Group Q] {S : GroupExtension N E Q}

/-- **An equivariant homomorphism** from `N` to a monoid `M`, with respect to a section `s`: a
homomorphism `π` with elements `u_q` that satisfy `u_1 = 1`, `u_q π(n) = π(φ_q(n)) u_q` and
`u_q u_r = π(c_(q,r)) u_(qr)`. -/
@[ext]
structure EquivariantHom (σ : S.Section) (M : Type*) [Monoid M] where
  /-- The homomorphism `π` on the kernel. -/
  toMonoidHom : N →* M
  /-- The element `u_q`. -/
  op : Q → M
  op_one : op 1 = 1
  op_mul_map (q : Q) (n : N) : op q * toMonoidHom n = toMonoidHom (S.conjAct (σ q) n) * op q
  op_mul_op (q r : Q) : op q * op r = toMonoidHom (factorSetFun σ (q, r)) * op (q * r)

attribute [simp] EquivariantHom.op_one

variable {σ : S.Section} {M : Type*} [Monoid M]

/-- **Homomorphisms from an extension.** For a section `s` with `s 1 = 1`, the homomorphisms
`ρ : E →* M` correspond to the equivariant homomorphisms: `π` is the restriction of `ρ` to `N`, and
`u_q = ρ(s_q)`. The inverse is `GroupExtension.Section.lift`. -/
noncomputable def equivariantHomEquiv (hσ : σ 1 = 1) : (E →* M) ≃ σ.EquivariantHom M where
  toFun ρ :=
    { toMonoidHom := ρ.comp S.inl
      op q := ρ (σ q)
      op_one := by rw [hσ, map_one]
      op_mul_map q n := by
        simp only [MonoidHom.comp_apply, inl_conjAct_comm, ← map_mul, inv_mul_cancel_right]
      op_mul_op q r := by
        simp only [MonoidHom.comp_apply, ← map_mul, section_mul] }
  invFun π := σ.lift hσ π.toMonoidHom π.op π.op_one π.op_mul_map π.op_mul_op
  left_inv ρ := σ.hom_ext (by simp) (by simp)
  right_inv π := by ext <;> simp

@[simp]
theorem equivariantHomEquiv_apply_toMonoidHom (hσ : σ 1 = 1) (ρ : E →* M) :
    (equivariantHomEquiv hσ ρ).toMonoidHom = ρ.comp S.inl :=
  (rfl)

@[simp]
theorem equivariantHomEquiv_apply_op (hσ : σ 1 = 1) (ρ : E →* M) (q : Q) :
    (equivariantHomEquiv hσ ρ).op q = ρ (σ q) :=
  (rfl)

@[simp]
theorem equivariantHomEquiv_symm_apply (hσ : σ 1 = 1) (π : σ.EquivariantHom M) :
    (equivariantHomEquiv hσ).symm π =
      σ.lift hσ π.toMonoidHom π.op π.op_one π.op_mul_map π.op_mul_op :=
  (rfl)

end GroupExtension.Section
