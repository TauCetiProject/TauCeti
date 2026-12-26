/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Tactic.Group

/-!
# Homomorphisms out of a group extension through a section

Let `1 → N → E → Q → 1` be an extension of groups, with `N` not necessarily abelian, and let
`s : Q → E` be a section with `s 1 = 1`. Put `φ_q(n) = s_q n s_q⁻¹` and
`c_(q,r) = s_q s_r s_(qr)⁻¹ ∈ N`. In general neither `φ` nor `s` is a homomorphism. They satisfy

`φ_q φ_r = Ad(c_(q,r)) φ_(qr)` and `c_(q,r) c_(qr,t) = φ_q(c_(r,t)) c_(q,rt)`.

A homomorphism from `E` to a monoid `M` is the same as a homomorphism `π : N → M` with elements
`u_q` of `M` such that `u_1 = 1`, `u_q π(n) = π(φ_q(n)) u_q` and `u_q u_r = π(c_(q,r)) u_(qr)`: the
homomorphism is `n s_q ↦ π(n) u_q`. For `M` the endomorphisms of a vector space these are the
objects of the equivariantization of the representations of `N` under `Q`. For the extension
`C₂ → C₄ → C₂` the element `c_(q,q)` is not `1`, and so a strict action of `Q` is not enough.

## Main definitions

* `GroupExtension.Section.cocycle`: the element `c_(q,r)` of `N`.
* `GroupExtension.Section.EquivariantHom`: the pairs `(π, u)`.
* `GroupExtension.Section.equivariantHomEquiv`: the bijection with the homomorphisms `E →* M`.

## Main results

* `GroupExtension.Section.conjAct_mul_conjAct` and `GroupExtension.Section.cocycle_mul_cocycle`:
  the two identities.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Exercise 4.15.3.
-/

public section

namespace GroupExtension.Section

variable {N E Q : Type*} [Group N] [Group E] [Group Q] {S : GroupExtension N E Q} (σ : S.Section)

/-- The element `c_(q,r) = s_q s_r s_(qr)⁻¹` of `N`. -/
noncomputable def cocycle (q r : Q) : N :=
  (σ.mul_mul_mul_inv_mem_range_inl q r).choose

@[simp]
theorem inl_cocycle (q r : Q) : S.inl (σ.cocycle q r) = σ q * σ r * (σ (q * r))⁻¹ :=
  (σ.mul_mul_mul_inv_mem_range_inl q r).choose_spec

/-- Conjugation by `s` is multiplicative up to conjugation by the cocycle. -/
theorem conjAct_mul_conjAct (q r : Q) :
    S.conjAct (σ q) * S.conjAct (σ r) =
      MulAut.conj (σ.cocycle q r) * S.conjAct (σ (q * r)) := by
  ext n
  apply S.inl_injective
  simp only [MulAut.mul_apply, inl_conjAct_comm, MulAut.conj_apply, map_mul, map_inv, inl_cocycle]
  group

/-- The cocycle identity for coefficients that need not commute. -/
theorem cocycle_mul_cocycle (q r t : Q) :
    σ.cocycle q r * σ.cocycle (q * r) t =
      S.conjAct (σ q) (σ.cocycle r t) * σ.cocycle q (r * t) := by
  apply S.inl_injective
  simp only [map_mul, inl_cocycle, inl_conjAct_comm, mul_assoc q r t]
  group

/-- The part in `N` of an element `e = n s_q` of `E`. -/
noncomputable def left (e : E) : N :=
  (S.range_inl_eq_ker_rightHom.ge (show e * (σ (S.rightHom e))⁻¹ ∈ S.rightHom.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, σ.rightHom_section, mul_inv_cancel])).choose

@[simp]
theorem inl_left (e : E) : S.inl (σ.left e) = e * (σ (S.rightHom e))⁻¹ :=
  (S.range_inl_eq_ker_rightHom.ge (show e * (σ (S.rightHom e))⁻¹ ∈ S.rightHom.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, σ.rightHom_section, mul_inv_cancel])).choose_spec

/-- Every element of `E` is a product `n s_q`. -/
theorem inl_left_mul_section (e : E) : S.inl (σ.left e) * σ (S.rightHom e) = e := by
  rw [inl_left, inv_mul_cancel_right]

/-- The multiplication `(n s_q) (m s_r) = n φ_q(m) c_(q,r) s_(qr)`. -/
theorem left_mul (e f : E) :
    σ.left (e * f) = σ.left e * S.conjAct (σ (S.rightHom e)) (σ.left f) *
      σ.cocycle (S.rightHom e) (S.rightHom f) := by
  apply S.inl_injective
  simp only [map_mul, inl_left, inl_conjAct_comm, inl_cocycle]
  group

theorem left_section (q : Q) : σ.left (σ q) = 1 := by
  apply S.inl_injective
  rw [inl_left, σ.rightHom_section, mul_inv_cancel, map_one]

variable {σ} in
theorem left_inl (hσ : σ 1 = 1) (n : N) : σ.left (S.inl n) = n := by
  apply S.inl_injective
  rw [inl_left, S.rightHom_inl, hσ, inv_one, mul_one]

variable (M : Type*) [Monoid M]

/-- **An equivariant homomorphism** from `N` to a monoid `M`, with respect to a section `s`: a
homomorphism `π` with elements `u_q` that satisfy `u_1 = 1`, `u_q π(n) = π(φ_q(n)) u_q` and
`u_q u_r = π(c_(q,r)) u_(qr)`. -/
@[ext]
structure EquivariantHom extends N →* M where
  /-- The element `u_q`. -/
  op : Q → M
  op_one : op 1 = 1
  op_mul_map (q : Q) (n : N) : op q * toFun n = toFun (S.conjAct (σ q) n) * op q
  op_mul_op (q r : Q) : op q * op r = toFun (σ.cocycle q r) * op (q * r)

variable {M σ}

/-- The homomorphism `n s_q ↦ π(n) u_q` of an equivariant homomorphism. -/
noncomputable def EquivariantHom.extend (π : σ.EquivariantHom M) (hσ : σ 1 = 1) : E →* M where
  toFun e := π.toMonoidHom (σ.left e) * π.op (S.rightHom e)
  map_one' := by
    rw [← map_one S.inl, left_inl hσ, S.rightHom_inl, π.op_one, map_one, mul_one]
  map_mul' e f := by
    have h₁ (q : Q) (n : N) : π.op q * π.toMonoidHom n =
      π.toMonoidHom (S.conjAct (σ q) n) * π.op q := π.op_mul_map q n
    have h₂ (q r : Q) : π.op q * π.op r = π.toMonoidHom (σ.cocycle q r) * π.op (q * r) :=
      π.op_mul_op q r
    rw [left_mul, map_mul, map_mul, map_mul, mul_assoc, ← h₂, mul_assoc,
      ← mul_assoc _ (π.op _) (π.op _), ← h₁, mul_assoc, mul_assoc]

theorem EquivariantHom.extend_apply (π : σ.EquivariantHom M) (hσ : σ 1 = 1) (e : E) :
    π.extend hσ e = π.toMonoidHom (σ.left e) * π.op (S.rightHom e) :=
  (rfl)

@[simp]
theorem EquivariantHom.extend_inl (π : σ.EquivariantHom M) (hσ : σ 1 = 1) (n : N) :
    π.extend hσ (S.inl n) = π.toMonoidHom n := by
  rw [extend_apply, left_inl hσ, S.rightHom_inl, π.op_one, mul_one]

@[simp]
theorem EquivariantHom.extend_section (π : σ.EquivariantHom M) (hσ : σ 1 = 1) (q : Q) :
    π.extend hσ (σ q) = π.op q := by
  rw [extend_apply, left_section, σ.rightHom_section, map_one, one_mul]

/-- **Homomorphisms from an extension.** For a section `s` with `s 1 = 1`, the homomorphisms
`ρ : E →* M` correspond to the equivariant homomorphisms: `π` is the restriction of `ρ` to `N`, and
`u_q = ρ(s_q)`. -/
noncomputable def equivariantHomEquiv (hσ : σ 1 = 1) : (E →* M) ≃ σ.EquivariantHom M where
  toFun ρ :=
    { ρ.comp S.inl with
      op q := ρ (σ q)
      op_one := by rw [hσ, map_one]
      op_mul_map q n := by
        simp only [OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.comp_apply,
          inl_conjAct_comm, ← map_mul, inv_mul_cancel_right]
      op_mul_op q r := by
        simp only [OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.comp_apply,
          inl_cocycle, ← map_mul, inv_mul_cancel_right] }
  invFun π := π.extend hσ
  left_inv ρ := MonoidHom.ext fun e ↦
    (map_mul ρ _ _).symm.trans (congrArg ρ (σ.inl_left_mul_section e))
  right_inv π := EquivariantHom.ext (funext (π.extend_inl hσ)) (funext (π.extend_section hσ))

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
    (equivariantHomEquiv hσ).symm π = π.extend hσ :=
  (rfl)

end GroupExtension.Section
