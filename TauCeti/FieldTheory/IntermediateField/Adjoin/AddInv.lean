/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Dickson
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The quadratic character of `k(x) / k(x + x⁻¹)`

Let `Ω / k` be a field extension and `x ∈ Ω`. Every automorphism `g` of `Ω` fixing
`L = k(x + x⁻¹)` sends `x` to a root of `X² - (x + x⁻¹) X + 1`, that is to `x` or to `x⁻¹`.
Recording which one gives a character `δ : Aut(Ω / L) → {±1}` with `g x = x ^ δ(g)`. If `x`
generates `Ω` over `k`, then `Ω` has degree at most `2` over `L`, with equality exactly when
`x ∉ L`.

For a primitive `n`-th root of unity `ζ`, this is the quadratic character of the real cyclotomic
data `(k(μₙ), k(ζ + ζ⁻¹), δ)` of `(k, n)`:

* The field `k(ζ + ζ⁻¹)` does not depend on the choice of `ζ`: for every `n`-th root of unity `ξ`,
  `ξ + ξ⁻¹` is the value at `ζ + ζ⁻¹` of a Dickson polynomial with integer coefficients.
* Every `g` fixing `k(ζ + ζ⁻¹)` acts on all `n`-th roots of unity as `ξ ↦ ξ ^ δ(g)`. In particular,
  for a divisor `d` of `n`, it acts on the primitive `d`-th root of unity `ζ ^ (n / d)` through the
  same sign `δ(g)`.
* The kernel of `δ` is the group of automorphisms fixing `k(ζ)`, and for a normal extension `Ω / k`
  the character `δ` is trivial exactly when `ζ ∈ k(ζ + ζ⁻¹)`, that is when `k(ζ) = k(ζ + ζ⁻¹)`.

Over a totally real base `k`, `k(ζ + ζ⁻¹)` is the maximal real subfield of the CM field `k(μₙ)`
(`IsPrimitiveRoot.toSubfield_adjoin_add_inv_eq_maximalRealSubfield`), and `δ` is the character of
this CM extension: for `n > 2` it takes the value `-1` at complex conjugations
(`IsPrimitiveRoot.addInvCharacter_apply_eq_neg_one_of_isConj`).

## Main definitions

* `TauCeti.IntermediateField.addInvCharacter k x`: the character `δ` of `Aut(Ω / k(x + x⁻¹))`.

## Main results

* `TauCeti.IntermediateField.aeval_sq_sub_add_div_mul_add_eq_zero_iff`: for `x ≠ 0` and `a : k`,
  the roots of the quadratic `X² - (x + a / x) X + a` over `k(x + a / x)` are exactly `x` and
  `a / x`.
* `TauCeti.IntermediateField.aeval_sq_sub_add_inv_mul_add_one_eq_zero_iff`: for `x ≠ 0`, the roots
  of the quadratic `X² - (x + x⁻¹) X + 1` over `k(x + x⁻¹)` are exactly `x` and `x⁻¹`.
* `TauCeti.IntermediateField.finrank_adjoin_add_div_le_two`,
  `TauCeti.IntermediateField.finrank_adjoin_add_inv_le_two`: if `x` generates `Ω` over `k`, then
  `Ω` has degree at most `2` over `k(x + a / x)` for every `a : k`, in particular over
  `k(x + x⁻¹)`.
* `TauCeti.IntermediateField.finrank_adjoin_add_inv_eq_two_iff`: if `x` generates `Ω` over `k`,
  then `Ω` is quadratic over `k(x + x⁻¹)` exactly when `x ∉ k(x + x⁻¹)`.
* `TauCeti.IntermediateField.pow_add_inv_pow_mem_adjoin_add_inv`: `x ^ m + (x ^ m)⁻¹ ∈ k(x + x⁻¹)`.
* `TauCeti.IntermediateField.finrank_eq_two_of_apply_eq_inv` and
  `TauCeti.IntermediateField.algebraMap_norm_eq_mul_of_apply_eq_inv`: if `x` generates `E` over a
  field `F` containing `x + x⁻¹` and some `σ ∈ Aut(E / F)` sends `x` to `x⁻¹ ≠ x`, then `E` is
  quadratic over `F` and the norm is `y ↦ y * σ y`.
* `TauCeti.IntermediateField.finrank_eq_one_of_inv_eq_self` and
  `TauCeti.IntermediateField.algebraMap_norm_eq_self_of_inv_eq_self`: if `x = x⁻¹` generates `E`
  over `F`, then `E = F` and the norm is the identity.
* `IsPrimitiveRoot.adjoin_add_inv_eq`: `k(ζ + ζ⁻¹)` is the same for all primitive `n`-th roots of
  unity `ζ`.
* `TauCeti.IntermediateField.apply_eq_zpow_addInvCharacter`: `g x = x ^ δ(g)`.
* `IsPrimitiveRoot.apply_eq_zpow_addInvCharacter`: `g ξ = ξ ^ δ(g)` for every `n`-th root of unity
  `ξ`.
* `TauCeti.IntermediateField.addInvCharacter_apply_eq_one_iff_forall_mem_adjoin`: the kernel of `δ`
  fixes `k(x)` pointwise.
* `TauCeti.IntermediateField.addInvCharacter_eq_one_iff`: for `Ω / k` normal, `δ` is trivial exactly
  when `x ∈ k(x + x⁻¹)`.

## References

* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  §3.2.
-/

public section

open IntermediateField Polynomial

namespace TauCeti.IntermediateField

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **The roots of `X ^ 2 - (x + a / x) X + a`.** For `x ≠ 0` and `a : k`, the quadratic
`X ^ 2 - (x + a / x) X + a = (X - x) (X - a / x)` over `k(x + a / x)` has exactly the roots `x`
and `a / x` in `Ω`. -/
theorem aeval_sq_sub_add_div_mul_add_eq_zero_iff {x : Ω} (hx : x ≠ 0) (a : k) (y : Ω) :
    aeval y (X ^ 2 - C ⟨x + algebraMap k Ω a / x, mem_adjoin_simple_self k _⟩ * X +
        C (algebraMap k _ a) : k⟮x + algebraMap k Ω a / x⟯[X]) = 0 ↔
      y = x ∨ y = algebraMap k Ω a / x :=
  aeval_X_sq_sub_C_mul_X_add_C_eq_zero_iff rfl
    (by rw [← IsScalarTower.algebraMap_apply, mul_div_cancel₀ _ hx]) y

/-- **The roots of `X ^ 2 - (x + x⁻¹) X + 1`.** For `x ≠ 0`, the quadratic
`X ^ 2 - (x + x⁻¹) X + 1 = (X - x) (X - x⁻¹)` over `k(x + x⁻¹)` has exactly the roots `x` and
`x⁻¹` in `Ω`. -/
theorem aeval_sq_sub_add_inv_mul_add_one_eq_zero_iff {x : Ω} (hx : x ≠ 0) (y : Ω) :
    aeval y (X ^ 2 - C ⟨x + x⁻¹, mem_adjoin_simple_self k _⟩ * X + 1 : k⟮x + x⁻¹⟯[X]) = 0 ↔
      y = x ∨ y = x⁻¹ := by
  rw [← C_1]
  exact aeval_X_sq_sub_C_mul_X_add_C_eq_zero_iff rfl (by rw [map_one, mul_inv_cancel₀ hx]) y

/-- A monic polynomial of degree at most `2` over `k(x + a / x)` with roots `x` and `a / x`: the
quadratic `X ^ 2 - (x + a / x) X + a` for `x ≠ 0`, and `X` for `x = 0`, where `a / x = 0`. -/
private theorem exists_monic_natDegree_le_two_aeval_add_div_eq_zero (x : Ω) (a : k) :
    ∃ p : k⟮x + algebraMap k Ω a / x⟯[X], p.Monic ∧ p.natDegree ≤ 2 ∧ aeval x p = 0 ∧
      aeval (algebraMap k Ω a / x) p = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨X, monic_X, natDegree_X_le.trans one_le_two, by simp, by simp⟩
  set F := k⟮x + algebraMap k Ω a / x⟯
  refine ⟨X ^ 2 - C ⟨_, mem_adjoin_simple_self k _⟩ * X + C (algebraMap k F a), by monicity!,
    by compute_degree, ?_, ?_⟩
  · exact (aeval_sq_sub_add_div_mul_add_eq_zero_iff k hx a x).2 (.inl rfl)
  · exact (aeval_sq_sub_add_div_mul_add_eq_zero_iff k hx a _).2 (.inr rfl)

variable {k} in
/-- If `x` generates `Ω` over `k` and `a : k`, then `Ω` has degree at most `2` over `k(x + a / x)`:
`x` is a root of a monic polynomial of degree at most `2` over `k(x + a / x)`, and it generates `Ω`
over this larger field as well. -/
theorem finrank_adjoin_add_div_le_two {x : Ω} (hx : k⟮x⟯ = ⊤) (a : k) :
    Module.finrank k⟮x + algebraMap k Ω a / x⟯ Ω ≤ 2 := by
  set F := k⟮x + algebraMap k Ω a / x⟯
  have htop : F⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top k hx
  obtain ⟨p, hmonic, hdeg, hroot, -⟩ := exists_monic_natDegree_le_two_aeval_add_div_eq_zero k x a
  rw [← finrank_top', ← htop, adjoin.finrank ⟨_, hmonic, hroot⟩]
  exact (natDegree_le_of_dvd (minpoly.dvd F x hroot) hmonic.ne_zero).trans hdeg

variable {k} in
/-- If `x` generates `Ω` over `k`, then `Ω` has degree at most `2` over `k(x + x⁻¹)`. -/
theorem finrank_adjoin_add_inv_le_two {x : Ω} (hx : k⟮x⟯ = ⊤) :
    Module.finrank k⟮x + x⁻¹⟯ Ω ≤ 2 := by
  have h := finrank_adjoin_add_div_le_two hx 1
  rwa [map_one, one_div] at h

variable {k} in
/-- An element whose sum with its inverse belongs to the base field generates an extension
of degree at most two. -/
theorem finrank_adjoin_le_two_of_add_inv_mem_range {x : Ω}
    (ht : x + x⁻¹ ∈ Set.range (algebraMap k Ω)) : Module.finrank k k⟮x⟯ ≤ 2 := by
  let E := k⟮x⟯
  let z := AdjoinSimple.gen k x
  have h := finrank_adjoin_add_inv_le_two (adjoin_adjoinSimple_gen_eq_top (F := k) x)
  have hbot : k⟮z + z⁻¹⟯ = ⊥ := by
    obtain ⟨t, ht⟩ := ht
    refine adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨t, ?_⟩)
    apply_fun E.val using E.val.injective
    rw [AlgHom.commutes, map_add, map_inv₀, ht]
    rfl
  rwa [hbot, finrank_bot'] at h

variable {k} in
/-- If `x` generates `Ω` over `k`, then `Ω` is quadratic over `k(x + x⁻¹)` exactly when `x` does
not lie in `k(x + x⁻¹)`; otherwise `Ω = k(x + x⁻¹)`. -/
theorem finrank_adjoin_add_inv_eq_two_iff {x : Ω} (hx : k⟮x⟯ = ⊤) :
    Module.finrank k⟮x + x⁻¹⟯ Ω = 2 ↔ x ∉ k⟮x + x⁻¹⟯ := by
  set F := k⟮x + x⁻¹⟯
  have htop : F⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top k hx
  refine ⟨fun h2 hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have := finrank_eq_one_of_adjoin_eq_top_of_mem_bot htop
      (IntermediateField.mem_bot_iff_mem.2 hmem)
    omega
  have h := exists_monic_natDegree_le_two_aeval_add_div_eq_zero k x 1
  rw [map_one, one_div] at h
  obtain ⟨p, hmonic, -, hroot, -⟩ := h
  have hint : IsIntegral F x := ⟨p, hmonic, hroot⟩
  have hpos : 0 < Module.finrank F Ω := by
    rw [← finrank_top', ← htop, adjoin.finrank hint]
    exact minpoly.natDegree_pos hint
  have hne : Module.finrank F Ω ≠ 1 := fun h1 ↦ hnot <| by
    refine IntermediateField.mem_bot_iff_mem.1 ?_
    rw [bot_eq_top_iff_finrank_eq_one.2 h1]
    exact mem_top
  have hle : Module.finrank F Ω ≤ 2 := finrank_adjoin_add_inv_le_two hx
  omega

/-- **Dickson's identity in `k(x + x⁻¹)`.** For every `m`, the element `x ^ m + (x ^ m)⁻¹` lies in
`k(x + x⁻¹)`: it is the value at `x + x⁻¹` of the Dickson polynomial `D_m(X, 1)`. -/
theorem pow_add_inv_pow_mem_adjoin_add_inv (x : Ω) (m : ℕ) :
    x ^ m + (x ^ m)⁻¹ ∈ k⟮x + x⁻¹⟯ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases m.eq_zero_or_pos with rfl | hm
    · simpa using add_mem (one_mem k⟮(0 : Ω) + 0⁻¹⟯) (one_mem _)
    · simp [zero_pow hm.ne']
  have hD : aeval (x + x⁻¹) (dickson 1 (1 : k) m) = x ^ m + (x ^ m)⁻¹ := by
    rw [aeval_def, eval₂_eq_eval_map, map_dickson, map_one, ← inv_pow,
      dickson_one_one_eval_add_inv x x⁻¹ (mul_inv_cancel₀ hx)]
  rw [← hD]
  exact algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k (x + x⁻¹))

section Generator

/-! ### Extensions generated by `x` over a field containing `x + x⁻¹`

Let `E / F` be a field extension and `x ∈ E` with `x + x⁻¹ ∈ F`, for instance
`F = k(x + x⁻¹)`. Every `F`-automorphism of `E` sends `x` to `x` or to `x⁻¹`. If moreover `x`
generates `E` over `F`, then `E / F` is quadratic with norm `y ↦ y * σ y` when some `σ` sends `x`
to `x⁻¹ ≠ x`, and `E = F` when `x = x⁻¹`. -/

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {x : E}

/-- If `x + x⁻¹ ∈ F`, an automorphism of `E / F` sends `x` to `x` or to `x⁻¹`. -/
theorem apply_eq_self_or_eq_inv_of_add_inv_mem (hmem : x + x⁻¹ ∈ Set.range (algebraMap F E))
    (g : E ≃ₐ[F] E) : g x = x ∨ g x = x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact .inl (map_zero g)
  refine (add_inv_eq_add_inv_iff hx ((map_ne_zero g).2 hx)).1 ?_
  obtain ⟨a, ha⟩ := hmem
  rw [← map_inv₀, ← map_add, ← ha, AlgEquiv.commutes]

/-- **`E / F` is quadratic** if `x` generates `E` over `F`, `x + x⁻¹ ∈ F`, and some automorphism
of `E / F` sends `x` to `x⁻¹ ≠ x`. -/
theorem finrank_eq_two_of_apply_eq_inv (hgen : F⟮x⟯ = ⊤)
    (hmem : x + x⁻¹ ∈ Set.range (algebraMap F E)) {σ : E ≃ₐ[F] E} (hσ : σ x = x⁻¹)
    (hx : x⁻¹ ≠ x) : Module.finrank F E = 2 := by
  have h := finrank_adjoin_add_inv_eq_two_iff hgen
  rw [adjoin_simple_eq_bot_iff.2 (mem_bot.2 hmem), finrank_bot'] at h
  refine h.2 fun hbot ↦ hx ?_
  obtain ⟨a, rfl⟩ := mem_bot.1 hbot
  rw [← hσ, AlgEquiv.commutes]

/-- **The norm of `E / F` is `y ↦ y * σ y`** if `x` generates `E` over `F`, `x + x⁻¹ ∈ F`, and
`σ ∈ Aut(E / F)` sends `x` to `x⁻¹ ≠ x`. -/
theorem algebraMap_norm_eq_mul_of_apply_eq_inv (hgen : F⟮x⟯ = ⊤)
    (hmem : x + x⁻¹ ∈ Set.range (algebraMap F E)) {σ : E ≃ₐ[F] E} (hσ : σ x = x⁻¹)
    (hx : x⁻¹ ≠ x) (y : E) : algebraMap F E (Algebra.norm F y) = y * σ y := by
  have : Algebra.IsQuadraticExtension F E :=
    { finrank_eq_two' := finrank_eq_two_of_apply_eq_inv hgen hmem hσ hx }
  refine Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E (fun h1 ↦ hx ?_) y
  rw [← hσ, h1, AlgEquiv.one_apply]

/-- If `x = x⁻¹` generates `E` over `F`, then `E = F`: such an `x` is `0` or `±1`. -/
theorem finrank_eq_one_of_inv_eq_self (hgen : F⟮x⟯ = ⊤) (hx : x⁻¹ = x) :
    Module.finrank F E = 1 := by
  refine finrank_eq_one_of_adjoin_eq_top_of_mem_bot hgen ?_
  rcases inv_eq_self₀.1 hx with rfl | rfl | rfl
  · exact neg_mem (one_mem _)
  · exact zero_mem _
  · exact one_mem _

/-- If `x = x⁻¹` generates `E` over `F`, the norm of `E / F` is the identity. -/
theorem algebraMap_norm_eq_self_of_inv_eq_self (hgen : F⟮x⟯ = ⊤) (hx : x⁻¹ = x) (y : E) :
    algebraMap F E (Algebra.norm F y) = y := by
  have h1 := finrank_eq_one_of_inv_eq_self hgen hx
  obtain ⟨a, rfl⟩ : y ∈ Set.range (algebraMap F E) := by
    rw [← mem_bot, bot_eq_top_iff_finrank_eq_one.2 h1]
    exact mem_top
  rw [Algebra.norm_algebraMap, h1, pow_one]

end Generator

variable {k}

/-- An automorphism of `Ω` fixing `k(x + x⁻¹)` sends `x` to `x` or to `x⁻¹`. -/
theorem apply_eq_self_or_eq_inv {x : Ω} (g : Ω ≃ₐ[k⟮x + x⁻¹⟯] Ω) :
    g x = x ∨ g x = x⁻¹ :=
  apply_eq_self_or_eq_inv_of_add_inv_mem ⟨⟨x + x⁻¹, mem_adjoin_simple_self k _⟩, rfl⟩ g

variable (k) in
/-- **The quadratic character of `k(x) / k(x + x⁻¹)`.** An automorphism `g` of `Ω` fixing
`k(x + x⁻¹)` sends `x` to `x ^ δ(g)` with `δ(g) = ±1` (`apply_eq_zpow_addInvCharacter`); this
defines a character `δ` of `Aut(Ω / k(x + x⁻¹))` with values in `ℤˣ = {±1}`.

For a primitive `n`-th root of unity `x`, `g` acts on every `n`-th root of unity by `ξ ↦ ξ ^ δ(g)`
(`IsPrimitiveRoot.apply_eq_zpow_addInvCharacter`). -/
noncomputable def addInvCharacter (x : Ω) : (Ω ≃ₐ[k⟮x + x⁻¹⟯] Ω) →* ℤˣ := by
  classical
  exact
  { toFun g := if g x = x then 1 else -1
    map_one' := by simp
    map_mul' g h := by
      rcases apply_eq_self_or_eq_inv h with hh | hh
      · simp [hh]
      rcases apply_eq_self_or_eq_inv g with hg | hg
      · simp [hh, hg]
      · simp only [AlgEquiv.mul_apply, hh, map_inv₀, hg, inv_inv, ↓reduceIte]
        split_ifs <;> simp }

variable {x : Ω} (g : Ω ≃ₐ[k⟮x + x⁻¹⟯] Ω)

@[simp]
theorem addInvCharacter_apply_eq_one_iff : addInvCharacter k x g = 1 ↔ g x = x := by
  classical
  simp only [addInvCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h <;> simp [h, ← Units.val_inj]

@[simp]
theorem addInvCharacter_apply_eq_neg_one_iff : addInvCharacter k x g = -1 ↔ g x ≠ x :=
  Int.units_ne_iff_eq_neg.symm.trans (addInvCharacter_apply_eq_one_iff g).not

/-- **`g x = x ^ δ(g)`.** -/
theorem apply_eq_zpow_addInvCharacter : g x = x ^ (addInvCharacter k x g : ℤ) := by
  rcases Int.units_eq_one_or (addInvCharacter k x g) with h | h
  · rw [h, Units.val_one, zpow_one, ← addInvCharacter_apply_eq_one_iff, h]
  · rw [h, Units.val_neg, Units.val_one, zpow_neg_one]
    exact (apply_eq_self_or_eq_inv g).resolve_left
      ((addInvCharacter_apply_eq_neg_one_iff g).1 h)

/-- **The kernel of `δ` fixes `k(x)`.** An automorphism fixing `k(x + x⁻¹)` has trivial
character exactly when it fixes every element of `k(x)`. -/
theorem addInvCharacter_apply_eq_one_iff_forall_mem_adjoin :
    addInvCharacter k x g = 1 ↔ ∀ y ∈ k⟮x⟯, g y = y := by
  rw [addInvCharacter_apply_eq_one_iff]
  refine ⟨fun hg y hy ↦ ?_, fun h ↦ h x (mem_adjoin_simple_self k x)⟩
  -- `g` and the identity agree on the generator `x` of `k(x)`, hence on all of `k(x)`.
  have hext := adjoin_algHom_ext k
    (φ₁ := ((g : Ω →ₐ[k⟮x + x⁻¹⟯] Ω).restrictScalars k).comp k⟮x⟯.val) (φ₂ := k⟮x⟯.val)
    (by rintro _ rfl; exact hg)
  simpa using DFunLike.congr_fun hext ⟨y, hy⟩

/-- If `x` already lies in `k(x + x⁻¹)`, the character `δ` is trivial. -/
theorem addInvCharacter_eq_one_of_mem (hx : x ∈ k⟮x + x⁻¹⟯) : addInvCharacter k x = 1 :=
  MonoidHom.ext fun g ↦ (addInvCharacter_apply_eq_one_iff g).2 (g.commutes ⟨x, hx⟩)

/-- **`δ` is the character of `k(x) / k(x + x⁻¹)`.** For a normal extension `Ω / k`, the character
`δ` is trivial exactly when `x ∈ k(x + x⁻¹)`, that is when `k(x) = k(x + x⁻¹)`. Otherwise `x` and
`x⁻¹` are the two roots of the minimal polynomial `X² - (x + x⁻¹) X + 1` of `x` over
`k(x + x⁻¹)`, and an automorphism exchanging them has character `-1`. -/
theorem addInvCharacter_eq_one_iff [Normal k Ω] :
    addInvCharacter k x = 1 ↔ x ∈ k⟮x + x⁻¹⟯ := by
  refine ⟨fun h ↦ ?_, addInvCharacter_eq_one_of_mem⟩
  by_contra hx
  set L := k⟮x + x⁻¹⟯
  have := Normal.tower_top_of_normal k L Ω
  -- `x` and `x⁻¹` are roots of a monic polynomial `p` of degree at most `2` over `L`.
  have h := exists_monic_natDegree_le_two_aeval_add_div_eq_zero k x 1
  rw [map_one, one_div] at h
  obtain ⟨p, hp, hpdeg, hroot, hroot'⟩ := h
  have hint : IsIntegral L x := ⟨p, hp, hroot⟩
  -- Since `x ∉ L`, the minimal polynomial of `x` over `L` has degree `2`, so it is `p`.
  have hmin : p = minpoly L x := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp
      (minpoly.dvd L x hroot) ?_
    have h1 : (minpoly L x).natDegree ≠ 1 := fun h1 ↦ hx <| by
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h1
      rw [← hy]
      exact y.property
    have h0 := minpoly.natDegree_pos hint
    omega
  have hconj : minpoly L x = minpoly L x⁻¹ :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint)
      (hmin ▸ hroot') (minpoly.monic hint)
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).1 hconj.symm
  have hgx : g x = x⁻¹ := by simpa only [AlgEquiv.smul_def] using hg
  have hxx : x⁻¹ = x :=
    hgx.symm.trans ((addInvCharacter_apply_eq_one_iff g).1 (by rw [h, one_apply]))
  rcases inv_eq_self₀.1 hxx with rfl | rfl | rfl
  · exact hx (neg_mem (one_mem L))
  · exact hx (zero_mem L)
  · exact hx (one_mem L)

end TauCeti.IntermediateField

namespace IsPrimitiveRoot

open TauCeti.IntermediateField

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} {ζ : Ω}

/-- **`k(ζ + ζ⁻¹)` contains `ξ + ξ⁻¹` for every `n`-th root of unity `ξ`.** Writing `ξ = ζ ^ i`,
the element `ξ + ξ⁻¹` is a Dickson polynomial in `ζ + ζ⁻¹`. -/
theorem adjoin_add_inv_le [NeZero n] (hζ : IsPrimitiveRoot ζ n) {ξ : Ω} (hξ : ξ ^ n = 1) :
    k⟮ξ + ξ⁻¹⟯ ≤ k⟮ζ + ζ⁻¹⟯ := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  exact adjoin_simple_le_iff.2 (pow_add_inv_pow_mem_adjoin_add_inv k ζ i)

/-- **`k(ζ + ζ⁻¹)` does not depend on the primitive root `ζ`.** -/
theorem adjoin_add_inv_eq [NeZero n] (hζ : IsPrimitiveRoot ζ n) {ζ' : Ω}
    (hζ' : IsPrimitiveRoot ζ' n) : k⟮ζ' + ζ'⁻¹⟯ = k⟮ζ + ζ⁻¹⟯ :=
  le_antisymm (hζ.adjoin_add_inv_le hζ'.pow_eq_one) (hζ'.adjoin_add_inv_le hζ.pow_eq_one)

/-- **An automorphism fixing `k(ζ + ζ⁻¹)` acts on the `n`-th roots of unity by `ξ ↦ ξ ^ δ(g)`.**
In particular, for a divisor `d` of `n` it acts on the primitive `d`-th root of unity `ζ ^ (n / d)`
through the same sign `δ(g)`. -/
theorem apply_eq_zpow_addInvCharacter [NeZero n] (hζ : IsPrimitiveRoot ζ n)
    (g : Ω ≃ₐ[k⟮ζ + ζ⁻¹⟯] Ω) {ξ : Ω} (hξ : ξ ^ n = 1) :
    g ξ = ξ ^ (addInvCharacter k ζ g : ℤ) := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  rw [map_pow, TauCeti.IntermediateField.apply_eq_zpow_addInvCharacter g, ← zpow_natCast,
    ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

end IsPrimitiveRoot
