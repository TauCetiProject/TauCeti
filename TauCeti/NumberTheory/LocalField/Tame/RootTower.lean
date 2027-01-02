/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RingTheory.Perfection

/-!
# Inertia and towers of roots of a uniformizer

Let `K` be a nonarchimedean local field with uniformizer `π` and residue characteristic `p`. An
*`a`-power root tower* of `π` is a sequence `x₀ = π, x₁, x₂, …` in the algebraic closure of `K`
with `xₙ₊₁ ^ a = xₙ`; for `a = p` it generates the Kummer tower `K(π^{1/p^∞})`. Inertia moves any
`a`-power root tower to any other, because it is transitive on the `m`-th roots of `π` for every
`m`, also when `p ∣ m`. If `a` is prime to a prime `ℓ ≠ p`, an element of inertia can do so with
any prescribed value of the `ℓ`-adic tame character, which describes the action on the `ℓ`-power
roots of `π`: the polynomials `X ^ (a ^ n ℓ ^ n) − π` are irreducible over the maximal unramified
extension.

So the subgroup of the absolute Galois group fixing an `a`-power root tower surjects onto the
Galois group of the maximal unramified extension, and its inertia has the full image under the
`ℓ`-adic tame character. For `a = ℓ` this fails: an element of inertia that fixes an `ℓ`-power root
tower has trivial `ℓ`-adic tame character.

## Main results

* `TauCeti.exists_inertiaPadicTameCharacter_eq_and_forall_apply_eq`: an element of inertia with
  prescribed `ℓ`-adic tame character that moves one `a`-power root tower to another, for `a` prime
  to `ℓ`.
* `TauCeti.exists_mem_inertiaSubgroup_forall_apply_eq`: inertia is transitive on the `a`-power root
  towers of a uniformizer, for every `a`.
* `TauCeti.inertiaPadicTameCharacter_eq_iff_forall_apply_eq`,
  `TauCeti.inertiaPadicTameCharacter_eq_one_iff_forall_apply_eq`: the `ℓ`-adic tame character is
  determined by the action on one sequence of `ℓ ^ n`-th roots of a uniformizer, for example an
  `ℓ`-power root tower, and is trivial exactly on the elements of inertia that fix it.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §9, proof of Theorem 9.6.
-/

public section

namespace TauCeti

open PadicTateTwist _root_.ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ℓ : ℕ} {π : Kˣ}

/-- **The `ℓ`-adic tame character is determined by one sequence of `ℓ ^ n`-th roots** `s n` of a
uniformizer: two elements of inertia have the same `ℓ`-adic tame character exactly when they agree
on `s`. The roots need not be compatible; an `ℓ`-power root tower is an example. -/
theorem inertiaPadicTameCharacter_eq_iff_forall_apply_eq {hℓ : ℓ.Coprime (ringChar 𝓀[K])}
    (hπ : IsUniformizer K π) {s : ℕ → AlgebraicClosure K}
    (hs : ∀ n, s n ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π)
    {σ τ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) (hτ : τ ∈ inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ = inertiaPadicTameCharacter K hℓ ⟨τ, hτ⟩ ↔
      ∀ n, σ (s n) = τ (s n) := by
  have hs' (n : ℕ) : s n ≠ 0 :=
    ne_zero_pow (pow_ne_zero n (ne_zero_of_coprime_ringChar hℓ)) (by simp [hs])
  refine ⟨fun h n ↦ (div_left_inj₀ (hs' n)).1 ?_, fun h ↦ Multiplicative.toAdd.injective <|
    PadicTateTwist.ext fun n ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
  · rw [← coe_proj_inertiaPadicTameCharacter_apply (hℓ := hℓ) hσ hπ n (hs n), h,
      coe_proj_inertiaPadicTameCharacter_apply hτ hπ n (hs n)]
  · rw [coe_proj_inertiaPadicTameCharacter_apply hσ hπ n (hs n),
      coe_proj_inertiaPadicTameCharacter_apply hτ hπ n (hs n), h]

/-- **The kernel of the `ℓ`-adic tame character on one sequence of roots**: an element of inertia
has trivial `ℓ`-adic tame character exactly when it fixes one given `ℓ ^ n`-th root of a uniformizer
for every `n`, for example an `ℓ`-power root tower. -/
theorem inertiaPadicTameCharacter_eq_one_iff_forall_apply_eq {hℓ : ℓ.Coprime (ringChar 𝓀[K])}
    (hπ : IsUniformizer K π) {s : ℕ → AlgebraicClosure K}
    (hs : ∀ n, s n ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ = 1 ↔ ∀ n, σ (s n) = s n := by
  rw [← map_one (inertiaPadicTameCharacter K hℓ)]
  exact inertiaPadicTameCharacter_eq_iff_forall_apply_eq hπ hs hσ (one_mem _)

/-- **Inertia moves root towers with prescribed tame character.** Let `x` and `x'` be `a`-power root
towers of a uniformizer `π`, with `a` prime to `ℓ`. For every `σ` in inertia there is `τ` in inertia
with the same `ℓ`-adic tame character as `σ` and `τ(xₙ) = x'ₙ` for every `n`. -/
theorem exists_inertiaPadicTameCharacter_eq_and_forall_apply_eq
    (hℓ : ℓ.Coprime (ringChar 𝓀[K])) (hπ : IsUniformizer K π) {a : ℕ} (ha : a.Coprime ℓ)
    {x x' : ℕ → AlgebraicClosure K} (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π)
    (hx : ∀ n, x (n + 1) ^ a = x n) (hx'0 : x' 0 = algebraMap K (AlgebraicClosure K) π)
    (hx' : ∀ n, x' (n + 1) ^ a = x' n) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) :
    ∃ (τ : Gal(AlgebraicClosure K/K)) (hτ : τ ∈ inertiaSubgroup K),
      inertiaPadicTameCharacter K hℓ ⟨τ, hτ⟩ = inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ ∧
        ∀ n, τ (x n) = x' n := by
  -- Choose an `ℓ`-power root tower `s` of `π`; the tame character of `σ` is read off on it.
  obtain ⟨⟨s, hs⟩, hs0⟩ := Perfection.coeffMonoidHom_surjective (p := ℓ)
    (fun y : AlgebraicClosure K ↦ IsAlgClosed.exists_pow_nat_eq y
      (Nat.pos_of_ne_zero (ne_zero_of_coprime_ringChar hℓ))) 0 (algebraMap K _ π)
  have hxpow (n : ℕ) : x n ^ a ^ n = algebraMap K (AlgebraicClosure K) π :=
    (Perfection.coeffMonoidHom_pow_p_pow_self ⟨x, hx⟩ n).trans hx0
  have hx'pow (n : ℕ) : x' n ^ a ^ n = algebraMap K (AlgebraicClosure K) π :=
    (Perfection.coeffMonoidHom_pow_p_pow_self ⟨x', hx'⟩ n).trans hx'0
  have hspow (n : ℕ) : s n ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π :=
    (Perfection.coeffMonoidHom_pow_p_pow_self ⟨s, hs⟩ n).trans hs0
  -- The conditions on `τ` at level `n` define decreasing nonempty closed subsets of inertia.
  let t (n : ℕ) : Set Gal(AlgebraicClosure K/K) :=
    {τ | τ ∈ inertiaSubgroup K ∧ τ (x n) = x' n ∧ τ (s n) = σ (s n)}
  have hclosed (y z : AlgebraicClosure K) :
      IsClosed {τ : Gal(AlgebraicClosure K/K) | τ y = z} :=
    (Algebra.IsIntegral.isIntegral (R := K) y).isLocallyConstant_apply.isClosed_fiber z
  have ht (n : ℕ) : IsClosed (t n) :=
    (isClosed_inertiaSubgroup K).inter ((hclosed _ _).inter (hclosed _ _))
  have : CompactSpace Gal(AlgebraicClosure K/K) :=
    inferInstanceAs (CompactSpace (Field.absoluteGaloisGroup K))
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun n τ ⟨h, h₁, h₂⟩ ↦ ⟨h, by rw [← hx, ← hx', map_pow, h₁],
      by rw [← hs n, map_pow, map_pow, h₂]⟩)
    (fun n ↦ exists_mem_inertiaSubgroup_apply_eq_and_apply_eq_of_pow_eq_uniformizer hπ
      (ha.pow n n) (hxpow n) (hx'pow n) (hspow n) (by rw [← map_pow, hspow, AlgEquiv.commutes]))
    (ht 0).isCompact ht
  rw [Set.mem_iInter] at hτ
  exact ⟨τ, (hτ 0).1, (inertiaPadicTameCharacter_eq_iff_forall_apply_eq hπ hspow _ hσ).2
    fun n ↦ (hτ n).2.2, fun n ↦ (hτ n).2.1⟩

/-- **Inertia is transitive on the `a`-power root towers of a uniformizer** `π`, for every `a`. -/
theorem exists_mem_inertiaSubgroup_forall_apply_eq (hπ : IsUniformizer K π) {a : ℕ}
    {x x' : ℕ → AlgebraicClosure K} (hx0 : x 0 = algebraMap K (AlgebraicClosure K) π)
    (hx : ∀ n, x (n + 1) ^ a = x n) (hx'0 : x' 0 = algebraMap K (AlgebraicClosure K) π)
    (hx' : ∀ n, x' (n + 1) ^ a = x' n) :
    ∃ τ : Gal(AlgebraicClosure K/K), τ ∈ inertiaSubgroup K ∧ ∀ n, τ (x n) = x' n :=
  -- For `ℓ = 1` the tame character imposes no condition, and every `a` is prime to `ℓ`.
  have ⟨τ, hτ, _, h⟩ := exists_inertiaPadicTameCharacter_eq_and_forall_apply_eq
    (Nat.coprime_one_left _) hπ (Nat.coprime_one_right a) hx0 hx hx'0 hx' (one_mem _)
  ⟨τ, hτ, h⟩

end TauCeti
