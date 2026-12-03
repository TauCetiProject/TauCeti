/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Dickson
import TauCeti.Algebra.Field.Basic

/-!
# The quadratic character of `k(x) / k(x + x⁻¹)`

Let `Ω / k` be a field extension and `x ∈ Ω`. Every automorphism `g` of `Ω` fixing
`L = k(x + x⁻¹)` sends `x` to a root of `X² - (x + x⁻¹) X + 1`, that is to `x` or to `x⁻¹`.
Recording which one gives a character `δ : Aut(Ω / L) → {±1}` with `g x = x ^ δ(g)`.

For a primitive `n`-th root of unity `ζ`, this is the quadratic character of the real cyclotomic
data `(k(μₙ), k(ζ + ζ⁻¹), δ)` of `(k, n)`:

* The field `k(ζ + ζ⁻¹)` does not depend on the choice of `ζ`: for every `n`-th root of unity `ξ`,
  `ξ + ξ⁻¹` is the value at `ζ + ζ⁻¹` of a Dickson polynomial with integer coefficients.
* Every `g` fixing `k(ζ + ζ⁻¹)` acts on all `n`-th roots of unity as `ξ ↦ ξ ^ δ(g)`. In particular,
  for a divisor `d` of `n`, it acts on the primitive `d`-th root of unity `ζ ^ (n / d)` through the
  same sign `δ(g)`.
* The kernel of `δ` is the group of automorphisms fixing `k(ζ)`, and for a normal extension `Ω / k`
  the character `δ` is trivial exactly when `ζ ∈ k(ζ + ζ⁻¹)`, that is when `k(ζ) = k(ζ + ζ⁻¹)`.
* For `n > 2`, `δ` takes the value `-1` at every automorphism of `Ω / k(ζ + ζ⁻¹)` that is complex
  conjugation for some complex embedding of `Ω`.

Over a totally real base `k`, `k(ζ + ζ⁻¹)` is the maximal real subfield of the CM field `k(μₙ)`
(`IsPrimitiveRoot.toSubfield_adjoin_add_inv_eq_maximalRealSubfield`), and `δ` is the character of
this CM extension.

## Main definitions

* `TauCeti.IntermediateField.addInvCharacter k x`: the character `δ` of `Aut(Ω / k(x + x⁻¹))`.

## Main results

* `TauCeti.IntermediateField.pow_add_inv_pow_mem_adjoin_add_inv`: `x ^ m + (x ^ m)⁻¹ ∈ k(x + x⁻¹)`.
* `IsPrimitiveRoot.adjoin_add_inv_eq`: `k(ζ + ζ⁻¹)` is the same for all primitive `n`-th roots of
  unity `ζ`.
* `TauCeti.IntermediateField.apply_eq_zpow_addInvCharacter`: `g x = x ^ δ(g)`.
* `IsPrimitiveRoot.apply_eq_zpow_addInvCharacter`: `g ξ = ξ ^ δ(g)` for every `n`-th root of unity
  `ξ`.
* `TauCeti.IntermediateField.addInvCharacter_apply_eq_one_iff_forall_mem_adjoin`: the kernel of `δ`
  fixes `k(x)` pointwise.
* `TauCeti.IntermediateField.addInvCharacter_eq_one_iff`: for `Ω / k` normal, `δ` is trivial exactly
  when `x ∈ k(x + x⁻¹)`.
* `IsPrimitiveRoot.addInvCharacter_eq_neg_one_of_isConj`: `δ(c) = -1` at a complex conjugation `c`.

## References

* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  §3.2.
-/

public section

open IntermediateField Polynomial

namespace TauCeti.IntermediateField

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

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

variable {k}

/-- An automorphism of `Ω` fixing `k(x + x⁻¹)` sends `x` to `x` or to `x⁻¹`. -/
theorem apply_eq_self_or_eq_inv {x : Ω} (g : Ω ≃ₐ[k⟮x + x⁻¹⟯] Ω) :
    g x = x ∨ g x = x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact .inl (map_zero g)
  refine (add_inv_eq_add_inv_iff hx ((map_ne_zero g).2 hx)).1 ?_
  rw [← map_inv₀, ← map_add]
  exact g.commutes ⟨x + x⁻¹, mem_adjoin_simple_self k _⟩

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
  exact congr($hext ⟨y, hy⟩)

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
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_mem L)
  -- `x` and `x⁻¹` are roots of `p = X² - (x + x⁻¹) X + 1` over `L`.
  obtain ⟨p, hp, hpdeg, hroot⟩ : ∃ p : L[X], p.Monic ∧ p.natDegree ≤ 2 ∧
      ∀ {y : Ω}, y = x ∨ y = x⁻¹ → aeval y p = 0 := by
    refine ⟨X ^ 2 - C ⟨x + x⁻¹, mem_adjoin_simple_self k _⟩ * X + 1, by monicity!,
      by compute_degree, fun hy ↦ ?_⟩
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one,
      IntermediateField.algebraMap_apply]
    rcases hy with rfl | rfl <;> field_simp <;> ring
  have hint : IsIntegral L x := ⟨p, hp, hroot (.inl rfl)⟩
  -- Since `x ∉ L`, the minimal polynomial of `x` over `L` has degree `2`, so it is `p`.
  have hmin : p = minpoly L x := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp
      (minpoly.dvd L x (hroot (.inl rfl))) ?_
    have h1 : (minpoly L x).natDegree ≠ 1 := fun h1 ↦ hx <| by
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h1
      rw [← hy]
      exact y.property
    have h0 := minpoly.natDegree_pos hint
    omega
  have hconj : minpoly L x = minpoly L x⁻¹ :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint)
      (hmin ▸ hroot (.inr rfl)) (minpoly.monic hint)
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).1 hconj.symm
  have hgx : g x = x⁻¹ := hg
  have hxx : x⁻¹ = x := hgx.symm.trans ((addInvCharacter_apply_eq_one_iff g).1 (h ▸ rfl))
  have hxx' : x * x = 1 := by
    nth_rw 1 [← hxx]
    exact inv_mul_cancel₀ hx0
  rcases mul_self_eq_one_iff.1 hxx' with rfl | rfl
  · exact hx (one_mem L)
  · exact hx (neg_mem (one_mem L))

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

/-- **`δ` is `-1` at complex conjugation.** For `n > 2`, an automorphism of `Ω` fixing
`k(ζ + ζ⁻¹)` that is complex conjugation for a complex embedding `φ` of `Ω` has character `-1`:
it sends `ζ` to the complex conjugate `ζ⁻¹ ≠ ζ`. -/
theorem addInvCharacter_eq_neg_one_of_isConj (hn : 2 < n) (hζ : IsPrimitiveRoot ζ n)
    {φ : Ω →+* ℂ} {σ : Ω ≃ₐ[k⟮ζ + ζ⁻¹⟯] Ω} (hσ : NumberField.ComplexEmbedding.IsConj φ σ) :
    addInvCharacter k ζ σ = -1 := by
  rw [addInvCharacter_apply_eq_neg_one_iff]
  have hσζ : σ ζ = ζ⁻¹ := φ.injective <| by
    have hφ : φ ζ ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    rw [hσ.eq, map_inv₀, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hφ (by omega)),
      Complex.star_def]
  rw [hσζ]
  intro h
  have h2 : ζ ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← h]
    exact inv_mul_cancel₀ (hζ.ne_zero (by omega))
  have := Nat.le_of_dvd two_pos (hζ.dvd_of_pow_eq_one 2 h2)
  omega

end IsPrimitiveRoot
