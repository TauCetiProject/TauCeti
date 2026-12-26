/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.RayClass
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Sextic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three

/-!
# Finite families of sextic fixed-numerator characters over `ℚ(ω)`

Let `K = ℚ(ω)` and fix a finite set `S` of primes of `𝓞 K` containing those above `2` and `3`,
together with finitely many nonzero numerators `π i` whose prime factors lie in `S` (for
instance a generator of each prime of `S`). For a unit `u` and exponents `e`, the sextic symbol
`χ_A(u ∏ π i ^ e i)`, as a function of the denominator `A`, is a ray class character. All these
characters live on one modulus supported on `S`, depend only on `u` and the residues of the
exponents modulo six, and are at most `6 ^ (#β + 1)` in number.

These are the characters by which sums over primary denominators prime to `S` are twisted when
the numerator varies only over `S`-units: every such twist is one of finitely many characters of
a single ray class group. The construction is the general finite-family theorem
`RingHom.exists_rayClassCharacter_prod_pow_powerResidueSymbolIdeal` with one extra generator
`-ω`, a primitive sixth root of unity, whose powers are all the units of `𝓞 K`.

## Main results

* `TauCeti.exists_rayClassCharacter_sexticResidueSymbol_unit_mul_prod_pow`: the common modulus
  and the finite family of characters.

## References

* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8*, Lemma 4.1.
-/

public section

open NumberField Ideal IsDedekindDomain TauCeti.GlobalNumberFields

namespace TauCeti

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

-- Each of the six units `±1, ±ω, ±ω²` is a power of the primitive sixth root `-ω`.
private theorem exists_coe_unit_eq_neg_pow {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (u : (𝓞 K)ˣ) :
    ∃ k : ℕ, (u : 𝓞 K) = (-hζ.toInteger) ^ k := by
  have h := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  have h3 := hζ.toInteger_cube_eq_one
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one, IsUnit.unit_spec]
  · exact ⟨0, by simp⟩
  · exact ⟨3, by linear_combination h3⟩
  · exact ⟨4, by linear_combination -hζ.toInteger * h3⟩
  · exact ⟨1, by ring⟩
  · exact ⟨2, by ring⟩
  · exact ⟨5, by linear_combination hζ.toInteger ^ 2 * h3⟩

/-- **Finite families of sextic fixed-numerator characters over `ℚ(ω)`.** Let `S` be a finite set
of primes containing every prime above `2` and `3`, and let `π i` be finitely many nonzero
elements of `𝓞 K` whose prime factors lie in `S`. There are a modulus `𝔪` supported on `S` and
ray class characters `Ψ (u, r)`, indexed by a unit `u` and exponents `r` modulo six, such that
for every unit `u` and exponents `e` the sextic symbol `χ_I(u ∏ π i ^ e i)` is the value of
`Ψ (u, e mod 6)` at every ideal `I` prime to `𝔪`. These characters number at most
`6 ^ (#β + 1)`. -/
theorem exists_rayClassCharacter_sexticResidueSymbol_unit_mul_prod_pow (ι : 𝓞 K →+* ℂ)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (6 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    {β : Type*} [Fintype β] {π : β → 𝓞 K} (hπ : ∀ i, π i ≠ 0)
    (hπS : ∀ i (v : HeightOneSpectrum (𝓞 K)), π i ∈ v.asIdeal → v ∈ S) :
    ∃ (𝔪 : Modulus K) (Ψ : (𝓞 K)ˣ × (β → ZMod 6) → RayClassCharacter 𝔪),
      𝔪.support ⊆ S ∧ Nat.card (Set.range Ψ) ≤ 6 ^ (Fintype.card β + 1) ∧
      ∀ (u : (𝓞 K)ˣ) (e : β → ℕ) (I : integralIdealsPrimeTo 𝔪),
        (Ψ (u, fun i ↦ (e i : ZMod 6)) (idealClass 𝔪 I) : ℂ) =
          sexticResidueSymbol (I : Ideal (𝓞 K)) ι
            (Ideal.Quotient.mk _ ((u : 𝓞 K) * ∏ i, π i ^ e i)) := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  -- The generators: `-ω` at `none` and `π i` at `some i`.
  let g : Option β → 𝓞 K := fun o ↦ o.elim (-hζ.toInteger) π
  have hg (o : Option β) : g o ≠ 0 := by
    cases o with
    | none => exact neg_ne_zero.mpr (hζ.toInteger_isPrimitiveRoot.ne_zero (by decide))
    | some i => exact hπ i
  obtain ⟨𝔪, Ψ, hs, -, hΨ⟩ :=
    ι.exists_rayClassCharacter_prod_pow_powerResidueSymbolIdeal (n := 6) hg
  choose k hk using exists_coe_unit_eq_neg_pow hζ
  refine ⟨𝔪, fun p ↦ Ψ fun o ↦ o.elim (k p.1 : ZMod 6) p.2, fun v hv ↦ ?_, ?_, fun u e I ↦ ?_⟩
  · have hvp := v.isPrime
    rw [hs, Fintype.prod_option, Nat.cast_ofNat] at hv
    rcases hvp.mem_or_mem hv with h6 | hv
    · exact hS v h6
    rcases hvp.mem_or_mem hv with hω | hv
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ hω
        (hζ.toInteger_isPrimitiveRoot.isUnit (by decide)).neg) hvp.ne_top
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hvp)).mp hv
    exact hπS i v hi
  · calc Nat.card (Set.range fun p : (𝓞 K)ˣ × (β → ZMod 6) ↦ Ψ fun o ↦ o.elim (k p.1) p.2)
        ≤ Nat.card (Set.range Ψ) :=
          Nat.card_mono (Set.toFinite _) (Set.range_comp_subset_range _ Ψ)
      _ ≤ Nat.card (Option β → ZMod 6) := Finite.card_range_le Ψ
      _ = 6 ^ (Fintype.card β + 1) := by
        rw [Nat.card_fun, Nat.card_zmod, Finite.card_option, Nat.card_eq_fintype_card]
  · have he := hΨ (fun o ↦ o.elim (k u) e) I
    have hfun : (fun o : Option β ↦ ((o.elim (k u) e : ℕ) : ZMod 6)) =
        fun o ↦ o.elim (k u : ZMod 6) fun i ↦ (e i : ZMod 6) := by
      funext o
      cases o <;> rfl
    simp only [hfun, Fintype.prod_option, g, Option.elim_none, Option.elim_some] at he
    rw [sexticResidueSymbol_apply, hk u, ← he]

end TauCeti
