/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Group.Subgroup.MapMul
import TauCeti.Algebra.Module.ZMod.PrimePowerSurjective
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Separating maps twisted by a character

Let `χ : G →* (ℤ/n)ˣ` be a character of a group with kernel `K`, and call `ψ : G → ℤ/n` a map of
exponent `d` if it is additive on `K` and `ψ(h a h⁻¹) = χ(h) ^ (d + 1) ψ(a)` for `a ∈ K`.

* `MonoidHom.exists_apply_eq_prod_mul`: conjugation separates the exponents; for `g ∈ K`, `γ ∈ G`
  and a finite set `s` there is `g' ∈ K` with `ψ g' = ∏_{a ∈ s} (χ(γ) ^ d - χ(γ) ^ a) ψ g` for every
  map `ψ` of any exponent `d`.
* `MonoidHom.exists_forall_apply_eq_zero_and_apply_eq_prod`, the separating element for
  `n = ℓ ^ ν` with `ℓ` prime: let `ψ i` be a finite family of maps of exponents below `t` and `ψ₀` a
  map of exponent `e`. If the reductions modulo `ℓ` on `K` of the `ψ i` of exponent `e` are
  linearly independent and that of `ψ₀` is not in their span, some `u ∈ K` kills every `ψ i` and
  has `ψ₀ u = ∏_{k < t, k ≠ e} (χ(γ) ^ e - χ(γ) ^ k)`. The surjectivity modulo `ℓ ^ ν` behind it is
  `LinearIndependent.surjective_pi_of_cast`.

## Provenance

Adapted from `New.Selmer.exists_apply_eq_prod_mul` and `New.Selmer.exists_separating_element` in
`src/New/Congruences/FirstOrder/TrianglePrimes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean. There `G` is the absolute Galois group of
a CM field and `χ` the cyclotomic character.
-/

public section

variable {G : Type*} [Group G]

/-- **Conjugation separates the exponents.** Let `χ : G →* (ℤ/n)ˣ` be a character and `γ ∈ G`.
For `g` in the kernel of `χ` and a finite set `s` of exponents there is `g'` in the kernel at which
every map `ψ` that is additive on the kernel and satisfies `ψ(h a h⁻¹) = χ(h) ^ (d + 1) ψ(a)` there
takes the value `∏_{a ∈ s} (χ(γ) ^ d - χ(γ) ^ a) · ψ(g)`. -/
theorem MonoidHom.exists_apply_eq_prod_mul {n : ℕ} [NeZero n] (χ : G →* (ZMod n)ˣ) (γ : G)
    {g : G} (hg : χ g = 1) (s : Finset ℕ) :
    ∃ g' : G, χ g' = 1 ∧ ∀ {d : ℕ} {ψ : G → ZMod n},
      (∀ {a b}, χ a = 1 → χ b = 1 → ψ (a * b) = ψ a + ψ b) →
      (∀ h {a}, χ a = 1 → ψ (h * a * h⁻¹) = (χ h : ZMod n) ^ (d + 1) * ψ a) →
        ψ g' = (∏ a ∈ s, ((χ γ : ZMod n) ^ d - (χ γ : ZMod n) ^ a)) * ψ g := by
  set u := χ γ with hu
  induction s using Finset.induction with
  | empty => exact ⟨g, hg, by simp⟩
  | insert a s ha ih =>
    -- Conjugating by `γ` and raising to the power `u⁻¹` multiplies a map of exponent `d` by
    -- `u ^ d`; dividing by the power `u ^ a` of the old element leaves `u ^ d - u ^ a`.
    obtain ⟨b, hb, hbψ⟩ := ih
    refine ⟨(γ * b * γ⁻¹) ^ (u⁻¹ : (ZMod n)ˣ).val.val * b ^ (-(u : ZMod n) ^ a).val,
      by simp [hb], fun {d ψ} hmul hconj ↦ ?_⟩
    have hγb : χ (γ * b * γ⁻¹) = 1 := by simp [hb]
    have hker : ∀ a ∈ χ.ker, ∀ b ∈ χ.ker, ψ (a * b) = ψ a + ψ b :=
      fun a ha b hb ↦ hmul (χ.mem_ker.1 ha) (χ.mem_ker.1 hb)
    calc ψ ((γ * b * γ⁻¹) ^ (u⁻¹ : (ZMod n)ˣ).val.val * b ^ (-(u : ZMod n) ^ a).val)
        = (u⁻¹ : (ZMod n)ˣ) * ((u : ZMod n) ^ (d + 1) * ψ b) + -(u : ZMod n) ^ a * ψ b := by
          rw [hmul (by simp [hb]) (by simp [hb]),
            TauCeti.apply_pow_of_apply_mul hker (χ.mem_ker.2 hγb),
            TauCeti.apply_pow_of_apply_mul hker (χ.mem_ker.2 hb), nsmul_eq_mul, nsmul_eq_mul,
            hconj γ hb, ← hu, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      _ = ((u : ZMod n) ^ d - (u : ZMod n) ^ a) * ψ b := by
          linear_combination ((u : ZMod n) ^ d * ψ b) * u.inv_mul
      _ = (∏ a' ∈ insert a s, ((u : ZMod n) ^ d - (u : ZMod n) ^ a')) * ψ g := by
          rw [hbψ hmul hconj, Finset.prod_insert ha, mul_assoc]

/-- **The separating element.** Let `χ : G →* (ℤ/ℓ^ν)ˣ` be a character with kernel `K`, `γ ∈ G`, and
let `ψ i` be a finite family of maps of exponents `ty i < t` and `ψ₀` one of exponent `e`: maps
`G → ℤ/ℓ^ν` additive on `K` with `ψ(h a h⁻¹) = χ(h) ^ (d + 1) ψ(a)` for `a ∈ K`, `d` the exponent.
Suppose the reductions modulo `ℓ` on `K` of the `ψ i` with `ty i = e` are linearly independent and
that of `ψ₀` is not in their span. Then some `u ∈ K` has `ψ i u = 0` for all `i` and
`ψ₀ u = ∏_{k < t, k ≠ e} (χ(γ) ^ e - χ(γ) ^ k)`. -/
theorem MonoidHom.exists_forall_apply_eq_zero_and_apply_eq_prod {ℓ ν t : ℕ} [Fact ℓ.Prime]
    (χ : G →* (ZMod (ℓ ^ ν))ˣ) (γ : G) (e : ℕ) {I : Type*} [Finite I] {ty : I → ℕ}
    (hty : ∀ i, ty i < t) {ψ : I → G → ZMod (ℓ ^ ν)}
    (hψ_mul : ∀ i {a b}, χ a = 1 → χ b = 1 → ψ i (a * b) = ψ i a + ψ i b)
    (hψ_conj : ∀ i h {a}, χ a = 1 →
      ψ i (h * a * h⁻¹) = (χ h : ZMod (ℓ ^ ν)) ^ (ty i + 1) * ψ i a)
    (h_indep : LinearIndependent (ZMod ℓ) fun i : {i : I // ty i = e} ↦
      fun g : χ.ker ↦ ((ψ i g).cast : ZMod ℓ))
    {ψ₀ : G → ZMod (ℓ ^ ν)} (hψ₀_mul : ∀ {a b}, χ a = 1 → χ b = 1 → ψ₀ (a * b) = ψ₀ a + ψ₀ b)
    (hψ₀_conj : ∀ h {a}, χ a = 1 → ψ₀ (h * a * h⁻¹) = (χ h : ZMod (ℓ ^ ν)) ^ (e + 1) * ψ₀ a)
    (h_notMem : (fun g : χ.ker ↦ ((ψ₀ g).cast : ZMod ℓ)) ∉
      Submodule.span (ZMod ℓ) (Set.range fun i : {i : I // ty i = e} ↦
        fun g : χ.ker ↦ ((ψ i g).cast : ZMod ℓ))) :
    ∃ u : G, χ u = 1 ∧ (∀ i, ψ i u = 0) ∧
      ψ₀ u = ∏ k ∈ (Finset.range t).erase e,
        ((χ γ : ZMod (ℓ ^ ν)) ^ e - (χ γ : ZMod (ℓ ^ ν)) ^ k) := by
  have : NeZero (ℓ ^ ν) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  -- `ψ₀` and the maps of exponent `e` are additive on the kernel, and together onto `ℤ/ℓ^ν`.
  let Φ (o : Option {i : I // ty i = e}) : Additive χ.ker →+ ZMod (ℓ ^ ν) :=
    AddMonoidHom.mk' (fun a ↦ o.elim (ψ₀ a.toMul) fun i ↦ ψ i a.toMul) fun a b ↦ by
      cases o with
      | none => exact hψ₀_mul a.toMul.property b.toMul.property
      | some i => exact hψ_mul i a.toMul.property b.toMul.property
  have h_onto : Function.Surjective fun a o ↦ Φ o a := by
    -- the ascription reads functions on `Additive χ.ker` as functions on `χ.ker`: `Additive` is a
    -- type synonym, so the two function spaces and their `ZMod ℓ`-module structures agree
    refine LinearIndependent.surjective_pi_of_cast (ψ := Φ) (?_ : LinearIndependent (ZMod ℓ)
      fun o (a : χ.ker) ↦ ((Φ o (.ofMul a)).cast : ZMod ℓ))
    convert h_indep.option h_notMem using 1
    -- both families are, at each index, the same reduction of the same map
    funext o
    cases o <;> rfl
  obtain ⟨g, hg⟩ := h_onto fun o ↦ o.elim 1 fun _ ↦ 0
  have hg₀ : ψ₀ g.toMul = 1 := congrFun hg none
  have hg_zero (i : I) (hi : ty i = e) : ψ i g.toMul = 0 := congrFun hg (some ⟨i, hi⟩)
  -- Conjugation removes the other exponents.
  obtain ⟨u, hu, huψ⟩ := χ.exists_apply_eq_prod_mul γ g.toMul.property ((Finset.range t).erase e)
  refine ⟨u, hu, fun i ↦ ?_, by rw [huψ hψ₀_mul hψ₀_conj, hg₀, mul_one]⟩
  rw [huψ (hψ_mul i) (hψ_conj i)]
  by_cases hi : ty i = e
  · exact mul_eq_zero_of_right _ (hg_zero i hi)
  · exact mul_eq_zero_of_left (Finset.prod_eq_zero (i := ty i)
      (Finset.mem_erase.2 ⟨hi, Finset.mem_range.2 (hty i)⟩) (sub_self _)) _
