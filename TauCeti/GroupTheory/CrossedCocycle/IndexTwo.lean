/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Int.Order.Units
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.Group

/-!
# Crossed cocycles for an action through a quadratic character

Let `β : Q →* MulAut H` be an action and `η : Γ →* Q` a homomorphism, and let `Γ` act on `H` through
`η`. A crossed cocycle `c` of `Γ` restricts to a homomorphism `TauCeti.CrossedCocycle.kerHom` from
the kernel `N` of `η` to `H`.

For `Q = {±1}` the restriction to `N` and the value at one element `s` with `η s = -1` determine
`c`. A homomorphism `r : N →* H` and an element `h : H` come from a crossed cocycle exactly when

* `r(s n s⁻¹) h = h θ(r(n))` for all `n ∈ N`, and
* `r(s²) = h θ(h)`,

where `θ` is the action of `-1`. For example, a parameter of a unitary group over a local field
`F`, split by a quadratic extension `E`, has an underlying crossed cocycle for an action through the
character of `E`, and this describes the cocycle by its restriction to the kernel of that character.
A parameter is moreover continuous, semisimple and algebraic on `SL₂`; these conditions are not part
of the group theory here.

## Main definitions

* `TauCeti.CrossedCocycle.ofKerHom`: the crossed cocycle with given restriction to the kernel of a
  homomorphism to `{±1}` and given value at `s`.

## Main results

* `TauCeti.CrossedCocycle.ext_of_kerHom_eq`: the restriction and the value at `s` determine the
  crossed cocycle.
* `TauCeti.CrossedCocycle.ofKerHom_apply_coe`, `TauCeti.CrossedCocycle.ofKerHom_apply_coe_mul`: the
  values of `ofKerHom` on the kernel and on its other coset.
-/

public section

namespace TauCeti.CrossedCocycle

section Quadratic

variable {Γ H : Type*} [Group Γ] [Group H] {β : ℤˣ →* MulAut H} {χ : Γ →* ℤˣ} {s : Γ}

/-- The restriction to the kernel of `χ` and the value at an element `s` with `χ s = -1` determine
a crossed cocycle. -/
theorem ext_of_kerHom_eq (hs : χ s = -1) {c c' : CrossedCocycle (β.comp χ)}
    (hker : c.kerHom = c'.kerHom) (h : c s = c' s) : c = c' := by
  have hker' {n : Γ} (hn : n ∈ χ.ker) : c n = c' n := by
    simpa using DFunLike.congr_fun hker ⟨n, hn⟩
  ext γ
  by_cases hγ : χ γ = 1
  · exact hker' hγ
  · have hγs : γ * s⁻¹ ∈ χ.ker := div_eq_mul_inv γ s ▸
      χ.div_mem_ker_iff.mpr ((Int.units_ne_iff_eq_neg.mp hγ).trans hs.symm)
    rw [← inv_mul_cancel_right γ s, c.apply_mul, c'.apply_mul, hker' hγs, h]

section OfKerHom

variable (hs : χ s = -1) (r : χ.ker →* H) (h : H)
  (hconj : ∀ n, r (MulAut.conjNormal s n) * h = h * β (-1) (r n))
  (hsq : ∀ n : χ.ker, (n : Γ) = s * s → r n = h * β (-1) h)

/-- The crossed cocycle whose restriction to the kernel of `χ` is `r` and whose value at `s`
is `h`. -/
noncomputable def ofKerHom : CrossedCocycle (β.comp χ) where
  toFun γ := if χ γ = 1 then Function.extend Subtype.val r 1 γ
    else Function.extend Subtype.val r 1 (γ * s⁻¹) * h
  map_mul' γ δ := by
    -- Extending `r` by `1` avoids proofs of membership in the kernel below.
    set r' : Γ → H := Function.extend Subtype.val r 1
    have hr_coe (n : χ.ker) : r' n = r n := Subtype.val_injective.extend_apply r 1 n
    have hr_mul {m n : Γ} (hm : χ m = 1) (hn : χ n = 1) : r' (m * n) = r' m * r' n := by
      simpa only [← hr_coe, Subgroup.coe_mul] using map_mul r ⟨m, hm⟩ ⟨n, hn⟩
    have hr_conj {n : Γ} (hn : χ n = 1) : r' (s * n * s⁻¹) * h = h * β (-1) (r' n) := by
      simpa only [← hr_coe, MulAut.conjNormal_apply] using hconj ⟨n, hn⟩
    have hr_sq : r' (s * s) = h * β (-1) h := by
      simpa only [← hr_coe] using hsq ⟨s * s, by simp [hs]⟩ rfl
    rcases Int.units_eq_one_or (χ γ) with hγ | hγ <;> rcases Int.units_eq_one_or (χ δ) with hδ | hδ
    · simp [hγ, hδ, hr_mul]
    · have hδ' : χ (δ * s⁻¹) = 1 := by simp [hs, hδ]
      simp [hγ, hδ, neg_units_ne_self, mul_assoc γ, hr_mul hγ hδ', mul_assoc (r' γ)]
    · have hγ' : χ (γ * s⁻¹) = 1 := by simp [hs, hγ]
      have hδ' : χ (s * δ * s⁻¹) = 1 := by simp [hδ]
      have hγδ : γ * δ * s⁻¹ = γ * s⁻¹ * (s * δ * s⁻¹) := by group
      simp only [map_mul, hγ, hδ, neg_units_ne_self, MonoidHom.comp_apply, mul_one, ↓reduceIte]
      rw [hγδ, hr_mul hγ' hδ', mul_assoc, hr_conj hδ, mul_assoc]
    · have hγ' : χ (γ * s⁻¹) = 1 := by simp [hs, hγ]
      have hδ' : χ (δ * s⁻¹) = 1 := by simp [hs, hδ]
      have hδs : χ (s * (δ * s⁻¹) * s⁻¹) = 1 := by simp [hs, hδ]
      have hss : χ (s * s) = 1 := by simp [hs]
      have hγδ : γ * δ = γ * s⁻¹ * (s * (δ * s⁻¹) * s⁻¹ * (s * s)) := by group
      simp only [map_mul, hγ, hδ, neg_units_ne_self, MonoidHom.comp_apply, neg_mul_neg, mul_one,
        ↓reduceIte]
      rw [hγδ, hr_mul hγ' (by rw [map_mul, hδs, hss, one_mul]), hr_mul hδs hss, hr_sq,
        ← mul_assoc (r' (s * _ * _)), hr_conj hδ']
      simp only [mul_assoc]

@[simp]
theorem kerHom_ofKerHom : (ofKerHom hs r h hconj hsq).kerHom = r := by
  ext n
  rw [kerHom_apply, ofKerHom, coe_mk, ite_eq_left (MonoidHom.mem_ker.mp n.property),
    Subtype.val_injective.extend_apply]

@[simp]
theorem ofKerHom_apply_self : ofKerHom hs r h hconj hsq s = h := by
  have h1 : Function.extend Subtype.val r 1 (1 : Γ) = 1 := by
    simpa using Subtype.val_injective.extend_apply r 1 1
  rw [ofKerHom, coe_mk, hs, ite_eq_right (neg_units_ne_self 1), mul_inv_cancel, h1, one_mul]

/-- The value of `ofKerHom` on the kernel of `χ`. -/
@[simp]
theorem ofKerHom_apply_coe (n : χ.ker) : ofKerHom hs r h hconj hsq n = r n := by
  rw [← kerHom_apply, kerHom_ofKerHom]

/-- The value of `ofKerHom` on the coset of `s`. -/
@[simp]
theorem ofKerHom_apply_coe_mul (n : χ.ker) : ofKerHom hs r h hconj hsq (n * s) = r n * h := by
  simp [apply_mul, MonoidHom.mem_ker.mp n.property]

end OfKerHom

end Quadratic

end TauCeti.CrossedCocycle
