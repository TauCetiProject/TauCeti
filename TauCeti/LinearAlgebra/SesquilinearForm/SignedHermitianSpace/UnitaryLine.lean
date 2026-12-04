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
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The unitary group of a signed hermitian line

Let `K` be a field with an involution `σ`. The **norm-one units** `{c ∈ Kˣ | σ c * c = 1}`
(`TauCeti.SignedHermitianSpace.normOneSubgroup`) act on every signed hermitian space by scalar
multiplication, through isometries. On a line, a space of dimension one, these are all the
isometries: the unitary group of a signed hermitian line, of either sign, is the group of norm-one
units (`TauCeti.SignedHermitianSpace.normOneSubgroupEquivIsometryGroup`). Every endomorphism of a
line is a scalar `c`, and it preserves the form exactly when `σ c * c = 1`, since a nondegenerate
form does not vanish on a nonzero vector of a line.

For a quadratic extension of finite fields `E/F` with its nontrivial automorphism `σ`, the norm-one
units are the kernel of the norm `Eˣ → Fˣ`, which is surjective. With `|F| = q` and `|E| = q²` this
gives `|U₁(𝔽_q)| = (q² - 1) / (q - 1) = q + 1`
(`TauCeti.SignedHermitianSpace.card_isometryGroup_of_finrank_eq_one`), against
`|GL₁(𝔽_q)| = q - 1`.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K} {ε : ℤˣ}

variable (σ) in
/-- The **norm-one units** `{c ∈ Kˣ | σ c * c = 1}` of a field with an endomorphism `σ`. For the
conjugation of a quadratic extension `E/F` this is the norm-one torus `E¹`. -/
def normOneSubgroup : Subgroup Kˣ where
  carrier := {c | σ c * c = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change σ a * a = 1 at ha
    change σ b * b = 1 at hb
    change σ ↑(a * b) * ↑(a * b) = 1
    rw [Units.val_mul, map_mul, show σ a * σ b * (a * b) = σ a * a * (σ b * b) by ring, ha, hb,
      one_mul]
  inv_mem' {a} ha := by
    change σ a * a = 1 at ha
    change σ ↑a⁻¹ * ↑a⁻¹ = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, ← mul_inv, ha, inv_one]

/-- A unit lies in `normOneSubgroup σ` exactly when `σ c * c = 1`. -/
@[simp]
theorem mem_normOneSubgroup {c : Kˣ} : c ∈ normOneSubgroup σ ↔ σ c * c = 1 :=
  Iff.rfl

variable (H : SignedHermitianSpace K V σ ε)

/-- Multiplication by a norm-one unit is an isometry of a signed hermitian space. -/
theorem smulOfUnit_mem_isometryGroup {c : Kˣ} (hc : c ∈ normOneSubgroup σ) :
    LinearEquiv.smulOfUnit c ∈ H.form.isometryGroup :=
  LinearMap.mem_isometryGroup_iff.2 fun x y ↦ by
    change H.form ((c : K) • x) ((c : K) • y) = H.form x y
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    linear_combination H.form x y * mem_normOneSubgroup.1 hc

/-- Scalar multiplication by norm-one units, as a homomorphism into the unitary group. -/
def normOneSubgroupToIsometryGroup : normOneSubgroup σ →* H.form.isometryGroup where
  toFun c := ⟨LinearEquiv.smulOfUnit c, H.smulOfUnit_mem_isometryGroup c.property⟩
  map_one' := by ext; simp [LinearEquiv.smulOfUnit]
  map_mul' a b := by ext; simp [LinearEquiv.smulOfUnit, mul_smul]

/-- `normOneSubgroupToIsometryGroup` multiplies by the unit. -/
@[simp]
theorem coe_normOneSubgroupToIsometryGroup_apply (c : normOneSubgroup σ) (x : V) :
    ((H.normOneSubgroupToIsometryGroup c : V ≃ₗ[K] V) : V → V) x = ((c : Kˣ) : K) • x := by
  simp [normOneSubgroupToIsometryGroup, LinearEquiv.smulOfUnit, Units.smul_def]

/-- On a line, the form does not vanish on a nonzero vector. -/
theorem form_self_ne_zero_of_finrank_eq_one (hV : finrank K V = 1) {v : V} (hv : v ≠ 0) :
    H.form v v ≠ 0 := fun h ↦ hv <| H.separatingLeft v fun w ↦ by
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hV hv w
  rw [map_smul, smul_eq_mul, h, mul_zero]

/-- **The unitary group of a line.** On a signed hermitian space of dimension one, scalar
multiplication identifies the norm-one units `{c | σ c * c = 1}` with the isometry group. -/
noncomputable def normOneSubgroupEquivIsometryGroup (hV : finrank K V = 1) :
    normOneSubgroup σ ≃* H.form.isometryGroup :=
  MulEquiv.ofBijective H.normOneSubgroupToIsometryGroup <| by
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨fun a b hab ↦ ?_, fun e ↦ ?_⟩
    · have := congrArg (fun e : H.form.isometryGroup ↦ (e : V ≃ₗ[K] V) v) hab
      simp only [coe_normOneSubgroupToIsometryGroup_apply] at this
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
    refine ⟨⟨Units.mk0 c hc₀, hnorm⟩, Subtype.ext (LinearEquiv.ext fun w ↦ ?_)⟩
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hV hv w
    rw [coe_normOneSubgroupToIsometryGroup_apply, LinearEquiv.map_smul, ← hc]
    exact smul_comm _ _ _

end Field

section FiniteField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {σ : E ≃ₐ[F] E}

/-- For a quadratic extension `E/F` with nontrivial automorphism `σ`, the norm-one units are the
kernel of the norm `Eˣ → Fˣ`. -/
theorem normOneSubgroup_eq_ker (hσ : σ ≠ 1) :
    normOneSubgroup (σ : E →+* E) = (Units.map (Algebra.norm F : E →* F)).ker := by
  ext c
  rw [mem_normOneSubgroup, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  change _ ↔ Algebra.norm F (c : E) = 1
  rw [← (algebraMap F E).injective.eq_iff,
    Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ, map_one, mul_comm]
  rfl

/-- **`|E¹| = q + 1`.** For a quadratic extension `E/F` of finite fields, with `|F| = q` and its
nontrivial automorphism `σ`, there are `q + 1` units of norm one. -/
theorem card_normOneSubgroup [Finite E] (hσ : σ ≠ 1) :
    Nat.card (normOneSubgroup (σ : E →+* E)) = Nat.card F + 1 := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  let f := Units.map (Algebra.norm F : E →* F)
  have hf : Function.Surjective f := FiniteField.unitsMap_norm_surjective F E
  have hE : Nat.card Eˣ = Fintype.card F ^ 2 - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := E),
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have hF : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  have hcard := f.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv, hE, hF] at hcard
  rw [normOneSubgroup_eq_ker hσ, Nat.card_eq_fintype_card (α := F)]
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 2 :=
    ⟨Fintype.card F - 2, by have := Fintype.one_lt_card (α := F); lia⟩
  rw [hr] at hcard ⊢
  have h : (r + 2) ^ 2 - 1 = (r + 2 - 1) * (r + 2 + 1) := by
    rw [show (r + 2) ^ 2 = (r + 1) * (r + 3) + 1 by ring]
    simp
  exact (Nat.eq_of_mul_eq_mul_left (by lia : 0 < r + 2 - 1) (h.symm.trans hcard)).symm

/-- **`|U₁(𝔽_q)| = q + 1`.** For a quadratic extension `E/F` of finite fields, with `|F| = q` and
its nontrivial automorphism `σ`, the unitary group of a signed hermitian line over `E` has
`q + 1` elements. -/
theorem card_isometryGroup_of_finrank_eq_one [Finite E] (hσ : σ ≠ 1) {ε : ℤˣ} {V : Type*}
    [AddCommGroup V] [Module E V] (H : SignedHermitianSpace E V (σ : E →+* E) ε)
    (hV : finrank E V = 1) : Nat.card H.form.isometryGroup = Nat.card F + 1 := by
  rw [← Nat.card_congr (H.normOneSubgroupEquivIsometryGroup hV).toEquiv, card_normOneSubgroup hσ]

end FiniteField

end TauCeti.SignedHermitianSpace
