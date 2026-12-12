/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.NumberTheory.StickelbergerSystem
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# The valuation of a Stickelberger element at one place

Let `v` be an additive valuation on a field `K`, and let `b` have valuation `0`, with `a ≡ b` and
`q ≡ 1` up to valuation `M`, that is, `M ≤ v (a - b)` and `M ≤ v (q - 1)`. If `v (b - 1) < M`,
each factor `1 - a ^ (±1) * q ^ (-e)` of the symmetric Euler factor
`TauCeti.symmetricEulerFactor exps a q` has the valuation of `b - 1`, so the Euler factor has
valuation `(2 r) • v (b - 1)`, where `r` is the length of `exps`.

For a Stickelberger system with twisting character `ϑ`, base element `g₀` and `r` exponents, the
norm relation at one auxiliary place `P₀` with Frobenius element `φ` gives
`1(Θ_{P₀}) = 1(Θ_∅) * Eul(ϑ(φ), q(P₀))` for the trivial character `1`. When `ϑ(φ) ≡ ϑ(g₀)` and
`q(P₀) ≡ 1` up to valuation `M`, and `v(ϑ(g₀) - 1) < M`, this gives
`v(1(Θ_{P₀})) = v(1(Θ_∅)) + (2 r) • v(ϑ(g₀) - 1)`. If moreover `v` is nonnegative on the
coefficients of `Θ_∅`, the weaker hypothesis `β = v(1(Θ_∅)) + (2 r) • v(ϑ(g₀) - 1) < M` gives
`v(1(Θ_{P₀})) ≤ β`. This is typically applied with `v` an `ℓ`-adic valuation and a place `P₀`
with `q(P₀) ≡ 1` modulo `ℓ ^ N` for some `N ≥ M`.

## Main results

* `TauCeti.addValuation_symmetricEulerFactor`: the valuation `(2 r) • v (b - 1)` of a symmetric
  Euler factor at `a ≡ b` and a parameter `q ≡ 1` up to valuation `M > v (b - 1)`.
* `TauCeti.IsStickelbergerSystem.evalMonoidAlgebra_element_singleton`: the norm relation
  `1(Θ_{P₀}) = 1(Θ_∅) * Eul(ϑ(φ), q(P₀))` at one place.
* `TauCeti.IsStickelbergerSystem.addValuation_evalMonoidAlgebra_element_singleton`: the valuation
  of `1(Θ_{P₀})` is `v(1(Θ_∅)) + (2 r) • v(ϑ(g₀) - 1)` under the congruences above.
* `TauCeti.IsStickelbergerSystem.addValuation_evalMonoidAlgebra_element_singleton_le`:
  `v(1(Θ_{P₀})) ≤ β` when `β < M` and `v` is nonnegative on the coefficients.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Congruences/Selmer/StickelbergerLine.lean`, declarations
`New.Selmer.StickelbergerSystem.ellVal_one_element_singleton_le`,
`New.Selmer.ellVal_eulerFactor_le`, `New.Selmer.ellVal_one_sub_mul_one_sub_inv_le`,
`New.Selmer.ellVal_one_sub_mul_eq` and `New.Selmer.ellVal_inv_sub_inv`, stated there for the
valuation of an algebraic closure of `ℚ_ℓ`.
-/

public section

namespace TauCeti

variable {K Γ : Type*} [Field K] [LinearOrderedAddCommMonoidWithTop Γ] (v : AddValuation K Γ)

/-- Let `b` have valuation `0`, with `a ≡ b` and `q ≡ 1` up to valuation `M`, and let
`v (b - 1) < M`. Then each factor `1 - a ^ (±1) * q ^ (-e)` of the symmetric Euler factor has the
valuation of `b - 1`, so the symmetric Euler factor has valuation `(2 r) • v (b - 1)`, where `r` is
the length of `exps`. -/
theorem addValuation_symmetricEulerFactor (exps : List ℤ) {a b q : K} {M : Γ} (hb : v b = 0)
    (hab : M ≤ v (a - b)) (hqM : M ≤ v (q - 1)) (hbM : v (b - 1) < M) :
    v (symmetricEulerFactor exps a q) = (2 * exps.length) • v (b - 1) := by
  have hM : 0 < M := (by simpa [hb] using v.map_sub b 1 : 0 ≤ v (b - 1)).trans_lt hbM
  have ha : v a = 0 := (v.map_eq_of_lt_sub (by rw [hb]; exact hM.trans_le hab)).trans hb
  have hq : v q = 0 :=
    (v.map_eq_of_lt_sub (by rw [v.map_one]; exact hM.trans_le hqM)).trans v.map_one
  have hab' : M ≤ v (a⁻¹ - b⁻¹) := hab.trans_eq (v.map_inv_sub_inv ha hb).symm
  have hb' : v (b⁻¹ - 1) = v (b - 1) := by simpa using v.map_inv_sub_inv hb v.map_one
  induction exps with
  | nil => simp
  | cons e exps ih =>
    have hqe : M ≤ v (q ^ (-e) - 1) := hqM.trans (v.map_sub_one_le_map_zpow_sub_one hq _)
    rw [symmetricEulerFactor_cons, v.map_mul, v.map_mul, ih,
      v.map_one_sub_mul_eq ha.ge hab hqe hbM,
      v.map_one_sub_mul_eq (v.map_inv_of_map_eq_zero ha).ge hab' hqe (hb'.trans_lt hbM), hb',
      List.length_cons, mul_add, add_nsmul]
    abel

namespace IsStickelbergerSystem

variable {O ι G : Type*} [DecidableEq ι] [CommSemiring O] [Algebra O K] [Monoid G]
  {C : Finset ι → Type*} {lift : ∀ Q : Finset ι, C Q → G}
  {IsAux : Finset ι → Prop} {HasModulus : Finset ι → (G →* K) → Prop}
  {q : ι → K} {IsFrob : ι → G → Prop} {g₀ : G} {twistChar : G →* Kˣ} {exponents : List ℤ}
  {element : ∀ Q : Finset ι, MonoidAlgebra O (C Q)}

/-- **Norm relation at one place.** For a place `P₀` with `IsAux {P₀}` and Frobenius element `φ`,
at which the trivial character has modulus `∅`, `1(Θ_{P₀}) = 1(Θ_∅) * Eul(ϑ(φ), q(P₀))`. -/
theorem evalMonoidAlgebra_element_singleton
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {P₀ : ι} {φ : G} (hAux : IsAux {P₀}) (hMod : HasModulus ∅ 1) (hφ : IsFrob P₀ φ) :
    evalMonoidAlgebra (lift {P₀}) (1 : G →* K) (element {P₀}) =
      evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅) *
        symmetricEulerFactor exponents (twistChar φ : K) (q P₀) := by
  have h_rel := h.evalMonoidAlgebra_element_insert ∅ P₀ (Finset.notMem_empty P₀)
    (by simpa using hAux) 1 hMod φ hφ
  rwa [MonoidHom.one_apply, mul_one, insert_empty_eq] at h_rel

/-- **The valuation of a Stickelberger element at one place.** Let `P₀` be a place with
`IsAux {P₀}` and Frobenius element `φ`, at which the trivial character has modulus `∅`. Suppose
that `ϑ(g₀)` has valuation `0`, that `ϑ(φ) ≡ ϑ(g₀)` and `q(P₀) ≡ 1` up to valuation `M`, and that
`v(ϑ(g₀) - 1) < M`. Then `v(1(Θ_{P₀})) = v(1(Θ_∅)) + (2 r) • v(ϑ(g₀) - 1)`, where `r` is the
number of exponents. -/
theorem addValuation_evalMonoidAlgebra_element_singleton
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {P₀ : ι} {φ : G} {M : Γ} (hAux : IsAux {P₀}) (hMod : HasModulus ∅ 1) (hφ : IsFrob P₀ φ)
    (hg₀ : v (twistChar g₀ : K) = 0) (hφM : M ≤ v ((twistChar φ : K) - twistChar g₀))
    (hqM : M ≤ v (q P₀ - 1)) (hg₀M : v ((twistChar g₀ : K) - 1) < M) :
    v (evalMonoidAlgebra (lift {P₀}) (1 : G →* K) (element {P₀})) =
      v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) := by
  rw [h.evalMonoidAlgebra_element_singleton hAux hMod hφ, v.map_mul,
    addValuation_symmetricEulerFactor v exponents hg₀ hφM hqM hg₀M]

/-- **The `≤` bound under nonnegative coefficients.** In the setting of
`IsStickelbergerSystem.addValuation_evalMonoidAlgebra_element_singleton`, let `v` be nonnegative
on the image of `O`, and let `β = v(1(Θ_∅)) + (2 r) • v(ϑ(g₀) - 1) < M`. Then
`v(1(Θ_{P₀})) ≤ β`. -/
theorem addValuation_evalMonoidAlgebra_element_singleton_le
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {P₀ : ι} {φ : G} {M : Γ} (hAux : IsAux {P₀}) (hMod : HasModulus ∅ 1) (hφ : IsFrob P₀ φ)
    (hO : ∀ o : O, 0 ≤ v (algebraMap O K o)) (hg₀ : v (twistChar g₀ : K) = 0)
    (hφM : M ≤ v ((twistChar φ : K) - twistChar g₀)) (hqM : M ≤ v (q P₀ - 1))
    (hβ : v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) < M) :
    v (evalMonoidAlgebra (lift {P₀}) (1 : G →* K) (element {P₀})) ≤
      v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) := by
  by_cases hne : exponents = []
  · subst hne
    simp [h.evalMonoidAlgebra_element_singleton hAux hMod hφ]
  obtain ⟨o, ho⟩ := evalMonoidAlgebra_const_one_mem_range (K := K) (lift ∅) (element ∅)
  have h_nonneg : 0 ≤ v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) :=
    (hO o).trans_eq (congrArg v ho)
  have h_unit : 0 ≤ v ((twistChar g₀ : K) - 1) := by
    simpa [hg₀] using v.map_sub (twistChar g₀ : K) 1
  have hg₀M : v ((twistChar g₀ : K) - 1) < M :=
    calc v ((twistChar g₀ : K) - 1)
        ≤ (2 * exponents.length) • v ((twistChar g₀ : K) - 1) :=
          le_self_nsmul h_unit (by simpa using hne)
      _ ≤ _ := le_add_of_nonneg_left h_nonneg
      _ < M := hβ
  exact (h.addValuation_evalMonoidAlgebra_element_singleton v hAux hMod hφ hg₀ hφM hqM hg₀M).le

end IsStickelbergerSystem

end TauCeti
