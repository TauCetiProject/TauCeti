/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Algebra.PeriodicSequences

import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.RootsOfUnity.NNRat

/-!
# Ring and algebra homomorphisms out of periodic sequences

For a commutative semiring `R`, an `R`-algebra `S`, and the subalgebra
`TauCeti.periodicSequences R S` of periodic sequences `ℕ → S`, this file studies homomorphisms out
of `periodicSequences R S` into semirings without zero divisors.

Any ring homomorphism `ψ` from `periodicSequences R S` to a semiring `D` with no zero divisors
agrees on every finite family of periodic sequences with evaluation at a single index `k : ℕ`
followed by the restriction of `ψ` to constants (`TauCeti.periodicSequences.exists_eq_eval`).
Dually, any sequence of indices `a : ℕ → ℕ` such that, for every `n : ℕ`, `a m ≡ a n [MOD n !]` for
all sufficiently large `m` defines a limit evaluation `R`-algebra homomorphism
`TauCeti.periodicSequences.limEval a ha : periodicSequences R S →ₐ[R] S` evaluating each
`n !`-periodic sequence at `a n` (`TauCeti.periodicSequences.limEval_apply_of_periodic`).

Combining these with the character index-sequence construction
`TauCeti.exists_eventually_mod_of_isPrimitiveRoot` gives the Kummer-torsor universal property:
given a ring homomorphism `f : S →+* D`, a map `s : D → E` into an integral domain `E`,
multiplicative characters `ζ, r, u : Multiplicative ℚ≥0 →* E` with `ζ a` a primitive `a.den`-th
root of unity, `r (ofAdd 1) ≠ 0`, and `u (ofAdd 1) = r (ofAdd 1)`, and periodic sequences `x n`
lifting `k ↦ (ζ ^ k * r) n` along `s ∘ f`, there is a unique ring homomorphism
`ϕ : periodicSequences R S →+* D` extending `f` on constants with `s (ϕ (x n)) = u n`
(`TauCeti.periodicSequences.existsUnique_ringHom`). The same holds for `R`-algebra homomorphisms
(`TauCeti.periodicSequences.existsUnique_algHom`).

These results provide the Kummer-torsor universal property of periodic sequences used to identify
compatible root systems of units with points of `periodicSequences` in the toric-tower argument.

## Main definitions

* `TauCeti.periodicSequences.limEval`: given `a : ℕ → ℕ` with `a m ≡ a n [MOD n !]` eventually for
  every `n : ℕ`, the limit evaluation `R`-algebra homomorphism `periodicSequences R S →ₐ[R] S`.

## Main results

* `TauCeti.periodicSequences.exists_eq_eval`: a ring homomorphism `ψ` from `periodicSequences R S`
  into a semiring without zero divisors agrees on any finite family of periodic sequences with
  evaluation at a single index `k : ℕ` followed by the restriction of `ψ` to constants.
* `TauCeti.periodicSequences.eventuallyEq_apply_of_periodic`,
  `TauCeti.periodicSequences.limEval_apply_of_periodic`,
  `TauCeti.periodicSequences.limEval_const`, `TauCeti.periodicSequences.limEval_comp_const`:
  eventual stabilization of periodic sequences along eventually congruent indices and evaluation of
  `limEval a ha` on `n !`-periodic sequences and on constant sequences.
* `TauCeti.periodicSequences.existsUnique_ringHom`: the Kummer-torsor universal property for ring
  homomorphisms `periodicSequences R S →+* D`.
* `TauCeti.periodicSequences.existsUnique_algHom`: the corresponding universal property for
  `R`-algebra homomorphisms `periodicSequences R S →ₐ[R] D`.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013),
  Lemmas 4.5 and 5.5.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemma 7.3.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq.exists_eq_eval`,
  `New.Variety.periodicSeq.existsUnique_hom`).
-/

public section

open Filter Nat NNRat Multiplicative

namespace TauCeti.periodicSequences

section Eval

variable {R S D F : Type*} {ι : Sort*} [CommSemiring R] [Semiring S] [Algebra R S] [Semiring D]
  [NoZeroDivisors D] [FunLike F (periodicSequences R S) D]
  [RingHomClass F (periodicSequences R S) D]

/-- Any ring homomorphism `ψ` from `periodicSequences R S` into a semiring `D` without zero
divisors agrees on every finite family `w : ι → periodicSequences R S` with evaluation at a single
index `k : ℕ` followed by the restriction of `ψ` to constants. -/
theorem exists_eq_eval [Finite ι] (ψ : F) (w : ι → periodicSequences R S) :
    ∃ k : ℕ, ∀ i : ι, ψ (w i) = ψ (const R S ((w i).val k)) := by
  by_cases hD : Nontrivial D
  · obtain ⟨N, hN_pos, hN_per⟩ := exists_periodic_of_finite w
    let ιN : (Fin N → S) →+* periodicSequences R S :=
      { toFun g := ⟨fun n ↦ g ⟨n % N, Nat.mod_lt n hN_pos⟩,
          (mem_periodicSequences_iff ..).mpr ⟨N, hN_pos, fun n ↦ by simp [Nat.add_mod_right]⟩⟩
        map_one' := rfl
        map_mul' _ _ := rfl
        map_zero' := rfl
        map_add' _ _ := rfl }
    obtain ⟨k, f, hf⟩ :=
      ((RingHomClass.toRingHom ψ).comp ιN).toNatAlgHom.exists_eq_comp_piEvalAlgHom
    refine ⟨k.val, fun i ↦ ?_⟩
    have hw : ιN (fun j ↦ (w i).val j.val) = w i :=
      Subtype.ext (funext fun n ↦ (hN_per i).map_mod_nat n)
    have hc : ιN (Function.const (Fin N) ((w i).val k.val)) = const R S ((w i).val k.val) :=
      Subtype.ext (funext fun n ↦ by simp [ιN])
    have h1 := AlgHom.congr_fun hf (fun j ↦ (w i).val j.val)
    have h2 := AlgHom.congr_fun hf (Function.const (Fin N) ((w i).val k.val))
    simp only [RingHom.toNatAlgHom_apply, RingHom.coe_comp, RingHom.coe_coe,
      Function.comp_apply] at h1 h2
    simpa [hw, hc] using h1.trans h2.symm
  · rw [not_nontrivial_iff_subsingleton] at hD
    exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩

end Eval

/-- If `f : ℕ → α` is `d`-periodic and `a m ≡ a k [MOD d]` eventually, then `f (a m)` is
eventually equal to `f (a k)`. -/
theorem eventuallyEq_apply_of_periodic {α : Type*} {f : ℕ → α} {a : ℕ → ℕ} {d k : ℕ}
    (ha : ∀ᶠ m in atTop, a m % d = a k % d) (hd : Function.Periodic f d) :
    (fun _ ↦ f (a k)) =ᶠ[atTop] fun m ↦ f (a m) :=
  ha.mono fun m hm ↦ by dsimp only; rw [← hd.map_mod_nat (a k), ← hd.map_mod_nat (a m), hm]

section Limit

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]

private theorem eventuallyEq_choose_apply {a : ℕ → ℕ}
    (ha : ∀ n : ℕ, ∀ᶠ m in atTop, a m % n ! = a n % n !) (y : periodicSequences R S) :
    (fun _ ↦ y.val (a (exists_periodic_factorial y).choose)) =ᶠ[atTop] fun m ↦ y.val (a m) :=
  eventuallyEq_apply_of_periodic (ha _) (exists_periodic_factorial y).choose_spec

/-- The limit evaluation `R`-algebra homomorphism `periodicSequences R S →ₐ[R] S` associated to a
sequence of indices `a : ℕ → ℕ` such that, for every `n : ℕ`, `a m ≡ a n [MOD n !]` for all
sufficiently large `m`. It evaluates each `n !`-periodic sequence at `a n`
(`TauCeti.periodicSequences.limEval_apply_of_periodic`). -/
noncomputable def limEval (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, ∀ᶠ m in atTop, a m % n ! = a n % n !) :
    periodicSequences R S →ₐ[R] S where
  toFun y := y.val (a (exists_periodic_factorial y).choose)
  map_one' := rfl
  map_zero' := rfl
  map_mul' y y' := eventually_const.mp <|
    (eventuallyEq_choose_apply ha (y * y')).trans
      ((eventuallyEq_choose_apply ha y).mul (eventuallyEq_choose_apply ha y')).symm
  map_add' y y' := eventually_const.mp <|
    (eventuallyEq_choose_apply ha (y + y')).trans
      ((eventuallyEq_choose_apply ha y).add (eventuallyEq_choose_apply ha y')).symm
  commutes' _ := rfl

/-- For an `n !`-periodic sequence `y`, `limEval a ha y` equals `y.val (a n)`. -/
theorem limEval_apply_of_periodic (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, ∀ᶠ m in atTop, a m % n ! = a n % n !)
    {y : periodicSequences R S} {n : ℕ} (hn : Function.Periodic y.val n !) :
    limEval a ha y = y.val (a n) :=
  eventually_const.mp <|
    (eventuallyEq_choose_apply ha y).trans (eventuallyEq_apply_of_periodic (ha n) hn).symm

@[simp]
theorem limEval_const (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, ∀ᶠ m in atTop, a m % n ! = a n % n !) (c : S) :
    limEval a ha (const R S c) = c := by
  simpa using limEval_apply_of_periodic a ha (n := 0) (y := const R S c) (fun _ ↦ by simp)

@[simp]
theorem limEval_comp_const (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, ∀ᶠ m in atTop, a m % n ! = a n % n !) :
    (limEval a ha).comp (const R S) = AlgHom.id R S :=
  AlgHom.ext (limEval_const a ha)

end Limit

section Kummer

variable {R S D E : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Semiring D]
  [NoZeroDivisors D] [CommRing E] [IsDomain E]

/-- The Kummer-torsor universal property of `periodicSequences R S` for ring homomorphisms.
Let `ζ`, `r`, `u` be multiplicative characters of `(ℚ≥0, +)` into an integral domain `E`, with
`ζ a` a primitive `a.den`-th root of unity for every `a : ℚ≥0`, `r (ofAdd 1) ≠ 0`, and
`u (ofAdd 1) = r (ofAdd 1)`. Given a ring homomorphism `f : S →+* D` into a semiring `D` without
zero divisors, any map `s : D → E`, and periodic sequences `x n` satisfying
`s (f ((x n).val k)) = (ζ ^ k * r) n` for all `n` and `k`, there is a unique ring homomorphism
`ϕ : periodicSequences R S →+* D` extending `f` on constants with `s (ϕ (x n)) = u n` for all `n`.
-/
theorem existsUnique_ringHom (f : S →+* D) (s : D → E) (ζ r u : Multiplicative ℚ≥0 →* E)
    (x : Multiplicative ℚ≥0 → periodicSequences R S)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ), s (f ((x n).val k)) = (ζ ^ k * r) n)
    (hr_ne : r (ofAdd 1) ≠ 0)
    (hζ : ∀ a : Multiplicative ℚ≥0, IsPrimitiveRoot (ζ a) a.toAdd.den)
    (hu : u (ofAdd 1) = r (ofAdd 1)) :
    ∃! ϕ : periodicSequences R S →+* D,
      ϕ.comp (const R S : S →+* periodicSequences R S) = f ∧
        ∀ n : Multiplicative ℚ≥0, s (ϕ (x n)) = u n := by
  obtain ⟨a, h_large, ha_mod, h_mod⟩ :=
    TauCeti.exists_eventually_mod_of_isPrimitiveRoot hr_ne hζ hu
  refine ⟨f.comp (limEval a ha_mod).toRingHom,
    ⟨RingHom.ext fun c ↦ by simp, fun t ↦ ?_⟩,
    fun ψ ⟨hψ_comp, hψ⟩ ↦ ?_⟩
  · obtain ⟨n, hper⟩ := exists_periodic_factorial (x t)
    obtain ⟨m, hm1, hm2⟩ := ((h_large (ofAdd (n ! : ℚ≥0)⁻¹)).and (h_large t)).exists
    have hval : limEval a ha_mod (x t) = (x t).val (a m) := by
      rw [limEval_apply_of_periodic a ha_mod hper, h_mod n (a m) hm1, hper.map_mod_nat]
    simpa [hval, hx] using hm2
  · subst hψ_comp
    ext y
    obtain ⟨n, hper⟩ := exists_periodic_factorial y
    obtain ⟨k, hk⟩ := exists_eq_eval ψ ![y, x (ofAdd (n ! : ℚ≥0)⁻¹)]
    have hk0 : ψ y = ψ (const R S (y.val k)) := by simpa using hk 0
    have hk1 : ψ (x (ofAdd (n ! : ℚ≥0)⁻¹)) =
        ψ (const R S ((x (ofAdd (n ! : ℚ≥0)⁻¹)).val k)) := by simpa using hk 1
    have h_exp : (ζ ^ k * r) (ofAdd (n ! : ℚ≥0)⁻¹) = u (ofAdd (n ! : ℚ≥0)⁻¹) := by
      simp [← hx, ← hψ, hk1]
    have hval : limEval a ha_mod y = y.val k := by
      rw [limEval_apply_of_periodic a ha_mod hper, h_mod n k h_exp, hper.map_mod_nat]
    simpa [hval] using hk0

/-- The Kummer-torsor universal property of `periodicSequences R S` for `R`-algebra homomorphisms:
under the hypotheses of `existsUnique_ringHom`, an `R`-algebra homomorphism `f : S →ₐ[R] D` extends
uniquely to an `R`-algebra homomorphism `ϕ : periodicSequences R S →ₐ[R] D` satisfying
`s (ϕ (x n)) = u n` for all `n`. -/
theorem existsUnique_algHom [Algebra R D] (f : S →ₐ[R] D) (s : D → E)
    (ζ r u : Multiplicative ℚ≥0 →* E) (x : Multiplicative ℚ≥0 → periodicSequences R S)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ), s (f ((x n).val k)) = (ζ ^ k * r) n)
    (hr_ne : r (ofAdd 1) ≠ 0)
    (hζ : ∀ a : Multiplicative ℚ≥0, IsPrimitiveRoot (ζ a) a.toAdd.den)
    (hu : u (ofAdd 1) = r (ofAdd 1)) :
    ∃! ϕ : periodicSequences R S →ₐ[R] D,
      ϕ.comp (const R S) = f ∧ ∀ n : Multiplicative ℚ≥0, s (ϕ (x n)) = u n := by
  obtain ⟨ϕ, ⟨hϕ_comp, hϕ_x⟩, hϕ_uniq⟩ :=
    existsUnique_ringHom (f : S →+* D) s ζ r u x hx hr_ne hζ hu
  refine ⟨{ ϕ with commutes' := fun r ↦ ?_ },
    ⟨AlgHom.ext fun c ↦ RingHom.congr_fun hϕ_comp c, hϕ_x⟩,
    fun ψ ⟨hψ_comp, hψ_x⟩ ↦ AlgHom.toRingHom_injective <|
      hϕ_uniq ψ.toRingHom ⟨RingHom.ext fun c ↦ AlgHom.congr_fun hψ_comp c, hψ_x⟩⟩
  calc ϕ (algebraMap R (periodicSequences R S) r)
      = ϕ (const R S (algebraMap R S r)) := by rw [(const R S).commutes]
    _ = f (algebraMap R S r) := RingHom.congr_fun hϕ_comp _
    _ = algebraMap R D r := f.commutes r

end Kummer

end TauCeti.periodicSequences
