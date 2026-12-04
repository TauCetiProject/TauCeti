/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.NormOne

/-!
# The unitary group of a signed hermitian line

Let `K` be a field with an involution `σ`. The **norm-one units** `{c ∈ Kˣ | σ c * c = 1}`
(`TauCeti.normOneSubgroup`) act on every `σ`-sesquilinear form by scalar multiplication, through
isometries (`LinearMap.normOneSubgroupToIsometryGroup`). On a line, a space of dimension one,
these are all the isometries: the unitary group of a signed hermitian line, of either sign, is
the group of norm-one units (`TauCeti.SignedHermitianSpace.normOneSubgroupEquivIsometryGroup`).
Every endomorphism of a line is a scalar `c`, and it preserves the form exactly when
`σ c * c = 1`, since a nondegenerate form does not vanish on a nonzero vector of a line.

For a quadratic extension of finite fields `E/F` with its nontrivial automorphism `σ`, there are
`q + 1` norm-one units, where `|F| = q` (`TauCeti.FiniteField.card_normOneSubgroup`). This gives
`|U₁(𝔽_q)| = q + 1` (`TauCeti.SignedHermitianSpace.card_isometryGroup_of_finrank_eq_one`), against
`|GL₁(𝔽_q)| = q - 1`.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K} {ε : ℤˣ}
  (H : SignedHermitianSpace K V σ ε)

/-- On a line, the form does not vanish on a nonzero vector. -/
theorem form_self_ne_zero_of_finrank_eq_one (hV : finrank K V = 1) {v : V} (hv : v ≠ 0) :
    H.form v v ≠ 0 := fun h ↦ hv <| H.separatingLeft v fun w ↦ by
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hV hv w
  rw [map_smul, smul_eq_mul, h, mul_zero]

/-- **The unitary group of a line.** On a signed hermitian space of dimension one, scalar
multiplication identifies the norm-one units `{c | σ c * c = 1}` with the isometry group. -/
noncomputable def normOneSubgroupEquivIsometryGroup (hV : finrank K V = 1) :
    normOneSubgroup σ ≃* H.form.isometryGroup :=
  MulEquiv.ofBijective H.form.normOneSubgroupToIsometryGroup <| by
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨fun a b hab ↦ ?_, fun e ↦ ?_⟩
    · have := congrArg (fun e : H.form.isometryGroup ↦ (e : V ≃ₗ[K] V) v) hab
      simp only [LinearMap.coe_normOneSubgroupToIsometryGroup_apply] at this
      exact Subtype.ext (Units.ext (smul_left_injective K hv this))
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hV hv ((e : V ≃ₗ[K] V) v)
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact hv ((e : V ≃ₗ[K] V).map_eq_zero_iff.1 (by rw [← hc, zero_smul]))
    have hnorm : σ c * c = 1 := by
      have h := LinearMap.mem_isometryGroup_iff.1 e.property v v
      simp only [← hc, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h
      have h2 : (σ c * c - 1) * H.form v v = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right
        (H.form_self_ne_zero_of_finrank_eq_one hV hv))
    refine ⟨⟨Units.mk0 c hc₀, mem_normOneSubgroup.2 hnorm⟩,
      Subtype.ext (LinearEquiv.ext fun w ↦ ?_)⟩
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hV hv w
    rw [LinearMap.coe_normOneSubgroupToIsometryGroup_apply, LinearEquiv.map_smul, ← hc]
    exact smul_comm _ _ _

/-- `normOneSubgroupEquivIsometryGroup` is scalar multiplication by the norm-one unit. -/
@[simp]
theorem normOneSubgroupEquivIsometryGroup_apply (hV : finrank K V = 1) (c : normOneSubgroup σ) :
    H.normOneSubgroupEquivIsometryGroup hV c = H.form.normOneSubgroupToIsometryGroup c := by
  rw [normOneSubgroupEquivIsometryGroup, MulEquiv.ofBijective_apply]

/-- The inverse of `normOneSubgroupEquivIsometryGroup` sends an isometry of a line to the scalar
by which it acts. -/
theorem normOneSubgroupEquivIsometryGroup_symm_apply_smul (hV : finrank K V = 1)
    (e : H.form.isometryGroup) (x : V) :
    (((H.normOneSubgroupEquivIsometryGroup hV).symm e : Kˣ) : K) • x = (e : V ≃ₗ[K] V) x := by
  conv_rhs => rw [← (H.normOneSubgroupEquivIsometryGroup hV).apply_symm_apply e]
  rw [normOneSubgroupEquivIsometryGroup_apply,
    LinearMap.coe_normOneSubgroupToIsometryGroup_apply]

end Field

section FiniteField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {σ : E ≃ₐ[F] E}

/-- **`|U₁(𝔽_q)| = q + 1`.** For a quadratic extension `E/F` of finite fields, with `|F| = q` and
its nontrivial automorphism `σ`, the unitary group of a signed hermitian line over `E` has
`q + 1` elements. -/
theorem card_isometryGroup_of_finrank_eq_one [Finite E] (hσ : σ ≠ 1) {ε : ℤˣ} {V : Type*}
    [AddCommGroup V] [Module E V] (H : SignedHermitianSpace E V (σ : E →+* E) ε)
    (hV : finrank E V = 1) : Nat.card H.form.isometryGroup = Nat.card F + 1 := by
  rw [← Nat.card_congr (H.normOneSubgroupEquivIsometryGroup hV).toEquiv,
    FiniteField.card_normOneSubgroup hσ]

end FiniteField

end TauCeti.SignedHermitianSpace
