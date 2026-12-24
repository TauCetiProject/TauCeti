/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Frobenius and nilpotent thickenings

Suppose `f : R →+* S` has a ring section `s` and nilpotent kernel. In positive characteristic
`p > 1`, every sufficiently high Frobenius iterate on `R` is `s ∘ F_S ∘ f`.
An explicit version takes a bound on the nilpotence exponent, and the existence version gives
one bound for all larger iterates. This factorization makes Frobenius base changes of families
over nilpotent thickenings descend to the quotient base when a section is given.

Similarly, if a ring map `g : P →+* A` sends a finitely generated ideal `I` to nilpotent elements,
then a single power of Frobenius on `A` kills `g` on all of `I`.

Without a section, `RingHom.exists_comp_eq_iterateFrobenius_iff` characterizes the ring maps
`f : R →+* S` that are invertible up to Frobenius: there is `g : S →+* R` with `g ∘ f` and
`f ∘ g` both `p ^ N`-th power maps exactly when, for one exponent `N`, every `p ^ N`-th power of
`S` lies in the range of `f` and every element of the kernel of `f` has vanishing `p ^ N`-th
power.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, proof of 5.3.6.
-/

public section

namespace RingHom

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [ExpChar R p] [ExpChar S p]

/-- Frobenius factors through a split reduction once its exponent exceeds the nilpotence
bound of the kernel. The formula includes Frobenius on the quotient. -/
theorem iterateFrobenius_eq_of_ker_pow_eq_zero (f : R →+* S) (s : S →+* R)
    (hs : f.comp s = RingHom.id S) {N n : ℕ} (hN : RingHom.ker f ^ N = 0)
    (hn : N ≤ p ^ n) :
    iterateFrobenius R p n = s.comp ((iterateFrobenius S p n).comp f) := by
  ext x
  have hx : x - s (f x) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hs, RingHom.id_apply, sub_self]
  have hpow := Ideal.pow_eq_zero_of_mem hN hn hx
  rw [sub_pow_expChar_pow, sub_eq_zero] at hpow
  simpa only [RingHom.comp_apply, iterateFrobenius_def, map_pow] using hpow

/-- For a split reduction with nilpotent kernel in positive characteristic, high Frobenius iterates
factor through the quotient, with one bound working for all elements. -/
theorem exists_iterateFrobenius_eq_of_isNilpotent_ker (f : R →+* S) (s : S →+* R)
    (hs : f.comp s = RingHom.id S) (hp : 1 < p) (h : IsNilpotent (RingHom.ker f)) :
    ∃ N : ℕ, ∀ n ≥ N,
      iterateFrobenius R p n = s.comp ((iterateFrobenius S p n).comp f) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn ↦ f.iterateFrobenius_eq_of_ker_pow_eq_zero p s hs hN ?_⟩
  exact hn.trans (Nat.lt_pow_self hp).le

/-- If a ring map `g` sends a finitely generated ideal `I` to nilpotent elements, then `I` is
killed by `g` followed by a power of Frobenius. -/
theorem exists_le_ker_iterateFrobenius_comp {P A : Type*} [CommRing P] [CommRing A] (p : ℕ)
    [ExpChar A p] (hp : 1 < p) (g : P →+* A) {I : Ideal P} (hI : I.FG)
    (h : ∀ x ∈ I, g x ∈ nilradical A) :
    ∃ m : ℕ, I ≤ RingHom.ker ((iterateFrobenius A p m).comp g) := by
  -- a power of the image of `I` vanishes, as `I` is finitely generated
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I.map g) (J := ⊥)
    (Ideal.map_le_iff_le_comap.mpr h) (hI.map g)
  refine ⟨n, fun x hx ↦ RingHom.mem_ker.mpr ?_⟩
  rw [RingHom.comp_apply, iterateFrobenius_def]
  exact pow_eq_zero_of_le (Nat.lt_pow_self hp).le
    (Ideal.mem_bot.mp (hn (Ideal.pow_mem_pow (Ideal.mem_map_of_mem g hx) n)))

/-- **Frobenius quasi-inverses.** In exponential characteristic `p`, a ring map `f : R →+* S`
has a ring map `g : S →+* R` with `g ∘ f` and `f ∘ g` both `p ^ N`-th power maps if and only if,
for a single exponent `N`, every `p ^ N`-th power of `S` lies in the range of `f` and every
element of the kernel of `f` has vanishing `p ^ N`-th power. The two exponents `N` may differ. -/
theorem exists_comp_eq_iterateFrobenius_iff (f : R →+* S) :
    (∃ (N : ℕ) (g : S →+* R), g.comp f = iterateFrobenius R p N ∧
        f.comp g = iterateFrobenius S p N) ↔
      ∃ N : ℕ, (∀ b : S, b ^ p ^ N ∈ f.range) ∧ ∀ a ∈ ker f, a ^ p ^ N = 0 := by
  refine ⟨fun ⟨N, g, hgf, hfg⟩ ↦ ⟨N, fun b ↦ ⟨g b, ?_⟩, fun a ha ↦ ?_⟩, ?_⟩
  · simpa [iterateFrobenius_def] using congr($hfg b)
  · simpa [iterateFrobenius_def, mem_ker.1 ha] using congr($hgf a).symm
  rintro ⟨N, hr, hk⟩
  -- The `p ^ N`-th power map of `R` descends along `R ↠ f.range` to `φ`; precompose it with the
  -- `p ^ N`-th power map of `S`, which lands in `f.range`.
  let φ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨iterateFrobenius R p N, fun a ha ↦ by
      simpa [iterateFrobenius_def] using hk a (ker_rangeRestrict f ▸ ha)⟩
  have hφ (a : R) : φ (f.rangeRestrict a) = a ^ p ^ N := by
    simp only [φ, liftOfSurjective_comp_apply, iterateFrobenius_def]
  let ψ := (iterateFrobenius S p N).codRestrict f.range fun b ↦ by
    simpa [iterateFrobenius_def] using hr b
  have hψ (b : S) : (ψ b : S) = b ^ p ^ N := by simp [ψ, iterateFrobenius_def]
  refine ⟨N + N, φ.comp ψ, RingHom.ext fun a ↦ ?_, RingHom.ext fun b ↦ ?_⟩
  · rw [comp_apply, comp_apply, show ψ (f a) = f.rangeRestrict (a ^ p ^ N) from
      Subtype.ext (by simp [hψ]), hφ]
    simp [iterateFrobenius_def, pow_add, pow_mul]
  · obtain ⟨c, hc⟩ := hr b
    rw [comp_apply, comp_apply, show ψ b = f.rangeRestrict c from Subtype.ext (by simp [hψ, hc]),
      hφ]
    simp [iterateFrobenius_def, hc, pow_add, pow_mul]

end RingHom
