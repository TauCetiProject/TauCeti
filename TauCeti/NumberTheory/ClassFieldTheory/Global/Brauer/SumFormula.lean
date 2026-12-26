/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.LocalizationKernel
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Compositum
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SecondInequality
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# The sum of the local invariants of a Brauer class

Let `K` be a number field. The global Brauer sequence

```text
0 → Br K → ⨁_v Br K_v → ℚ/ℤ → 0
```

has zero composite `Br K → ℚ/ℤ` exactly when the local invariants of every global Brauer class
sum to zero; this is the inclusion of the image of `Br K` in the kernel of the sum, one half of
exactness in the middle. This file proves that sum formula for every class of `Br K`
(`sumLocalInv_brLocalization_eq_zero`) from the Hasse principle, injectivity of
`Br E → ⨁_w Br E_w`, over the finite extensions `E` of `K`. The Hasse principle
(`brLocalization_injective`) follows from the vanishing of idele-class `H¹`
(`TauCeti.ClassFieldTheory.brLocalization_injective_of_subsingleton_h1_globalFormation`), which
comes with the second fundamental inequality
(`TauCeti.ClassFieldTheory.subsingleton_h1_globalFormation`).

The argument is Milne's Lemma 8.6. A Brauer class is torsion, so it is a sum of classes killed by
powers of primes, and the sum of the local invariants is additive. Let `x` be killed by a power
of a prime `ℓ`. For `r` large, the cyclotomic field `K(μ_{ℓ^r})` contains a cyclic extension `E`
of `K` that kills every localization of `x`
(`TauCeti.ClassFieldTheory.eventually_exists_isCyclic_brLocalization_eq_zero`). By the Hasse
principle over `E`, the class `x` itself dies in `E`, so it is inflated from
`H²(Gal(E/K), Eˣ)` (`TauCeti.ClassFieldTheory.mem_range_relBrInfl_iff_brBaseChange_eq_zero`).
For classes split by a cyclic subextension of a cyclotomic extension, the sum formula comes from
the product formula for the local Artin symbols on cyclotomic extensions
(`TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_relBrInfl_eq_zero_of_le_adjoin_nth_roots`).

## Main results

* `TauCeti.ClassFieldTheory.brLocalization_injective`: the Hasse principle: a Brauer class of `K`
  with trivial localizations at all places is zero.
* `TauCeti.ClassFieldTheory.br_ext_of_finiteInvAt_of_infiniteInvAt`: two classes with
  the same invariants at the finite and the real places are equal.
* `TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_eq_zero`: the local invariants of every
  Brauer class of `K` sum to zero.
* `TauCeti.ClassFieldTheory.finsum_finiteInvAt_add_sum_infiniteInvAt_eq_zero`: the same, written
  as a `finsum` over the finite places plus a sum over the infinite places.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, Lemma 8.6 and Theorem 8.1, and
  Chapter VIII, Theorem 4.2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.IntermediateField IsDedekindDomain _root_.NumberField

variable (K : Type) [Field K] [NumberField K]

/-- **The Hasse principle for the Brauer group** (Albert–Brauer–Hasse–Noether). A Brauer class of
the number field `K` whose localizations at all places vanish is zero: `Br K → ⨁_v Br K_v` is
injective. -/
theorem brLocalization_injective : Function.Injective (brLocalization K) :=
  brLocalization_injective_of_subsingleton_h1_globalFormation K fun _ ↦
    subsingleton_h1_globalFormation _

variable {K} in
/-- **A global Brauer class is determined by its invariants at the finite and the real places.** -/
theorem br_ext_of_finiteInvAt_of_infiniteInvAt {x y : Br K}
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), finiteInvAt K v x = finiteInvAt K v y)
    (hreal : ∀ w : InfinitePlace K, w.IsReal → infiniteInvAt K w x = infiniteInvAt K w y) :
    x = y := by
  have hv (v : HeightOneSpectrum (𝓞 K)) : finiteInvAt K v (x - y) = 0 := by
    rw [map_sub, hfin, sub_self]
  have hw (w : InfinitePlace K) : infiniteInvAt K w (x - y) = 0 := by
    rcases w.isReal_or_isComplex with h | h
    · rw [map_sub, hreal w h, sub_self]
    · exact infiniteInvAt_eq_zero_of_isComplex K w h _
  simp only [finiteInvAt_eq_zero_iff, infiniteInvAt_eq_zero_iff] at hv hw
  refine sub_eq_zero.1 ((map_eq_zero_iff _ (brLocalization_injective K)).1 ?_)
  rw [Prod.ext_iff, DFinsupp.ext_iff, funext_iff]
  exact ⟨fun v ↦ by simpa using hv v, fun w ↦ by simpa using hw w⟩

/-- The sum formula for a class killed by a power of a prime, from the Hasse principle over the
finite extensions of `K`. -/
private theorem sumLocalInv_brLocalization_eq_zero_of_pow_nsmul_eq_zero
    {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℕ} (x : Br K) (hx : ℓ ^ k • x = 0) :
    sumLocalInv K (brLocalization K x) = 0 := by
  obtain ⟨r, hr⟩ := (eventually_exists_isCyclic_brLocalization_eq_zero K hℓ x hx).exists
  have : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓ.ne_zero⟩
  -- The cyclotomic field `C = K(μ_{ℓ^r})` inside `Kˢ`.
  let C : IntermediateField K (SeparableClosure K) := adjoin K {b | b ^ (ℓ ^ r) = 1}
  have : IsCyclotomicExtension {ℓ ^ r} K C :=
    (HasEnoughRootsOfUnity.prim (M := SeparableClosure K) (n := ℓ ^ r)).choose_spec
      |>.isCyclotomicExtension_adjoin_nth_roots
  have : FiniteDimensional K C := IsCyclotomicExtension.finiteDimensional {ℓ ^ r} K C
  have : NumberField C := NumberField.of_module_finite K C
  obtain ⟨E, _, _, hE⟩ := hr C
  -- By the Hasse principle over `E`, the class `x` dies in `E`, hence in its copy `E'` in `Kˢ`.
  have hxE : brBaseChange K E x = 0 := brLocalization_injective E (hE.trans (map_zero _).symm)
  let E' : IntermediateField K (SeparableClosure K) := lift E
  let e : E ≃ₐ[K] E' := liftAlgEquiv E
  have : FiniteDimensional K E' := e.toLinearEquiv.finiteDimensional
  have : IsGalois K E' := IsGalois.of_algEquiv e
  have : IsCyclic Gal(E'/K) := isCyclic_of_surjective e.autCongr e.autCongr.surjective
  obtain ⟨y, rfl⟩ := (mem_range_relBrInfl_iff_brBaseChange_eq_zero K E' E'.val x).2
    (brBaseChange_eq_zero_of_algHom e.toAlgHom hxE)
  exact sumLocalInv_brLocalization_relBrInfl_eq_zero_of_le_adjoin_nth_roots E' (NeZero.ne _)
    (lift_le E) y

/-- **The sum formula.** The local invariants of every Brauer class of the number field `K` sum
to zero. -/
@[simp]
theorem sumLocalInv_brLocalization_eq_zero (x : Br K) :
    sumLocalInv K (brLocalization K x) = 0 := by
  -- Induction on an exponent `n` killing `x`, splitting `x` along coprime factors of `n`.
  suffices H : ∀ n : ℕ, 0 < n → ∀ x : Br K, n • x = 0 → sumLocalInv K (brLocalization K x) = 0 by
    obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      (ContinuousCohomology.isAddTorsion_continuousCohomology (X := unitsRep K) 1 x)
    exact H n hn x hx
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow ℓ k hℓ _ =>
    exact fun _ x hx ↦ sumLocalInv_brLocalization_eq_zero_of_pow_nsmul_eq_zero K hℓ x hx
  | zero => exact fun h0 ↦ absurd h0 (lt_irrefl 0)
  | one =>
    intro _ x hx
    rw [one_nsmul] at hx
    rw [hx, map_zero, map_zero]
  | coprime a b ha hb hab iha ihb =>
    intro _ x hx
    -- With `u a + v b = 1`, the class `x` is `(u a) x + (v b) x`, killed by `b` and `a`.
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hab
    have hx' : ((a : ℤ) * b) • x = 0 := by exact_mod_cast hx
    have hxa : a • ((v * b) • x) = 0 := by
      rw [← natCast_zsmul, smul_smul, show (a : ℤ) * (v * b) = v * (a * b) by ring, mul_zsmul,
        hx', zsmul_zero]
    have hxb : b • ((u * a) • x) = 0 := by
      rw [← natCast_zsmul, smul_smul, show (b : ℤ) * (u * a) = u * (a * b) by ring, mul_zsmul,
        hx', zsmul_zero]
    rw [show x = (u * a) • x + (v * b) • x by rw [← add_zsmul, huv, one_zsmul], map_add, map_add,
      ihb (by omega) _ hxb, iha (by omega) _ hxa, add_zero]

/-- **The sum formula over all places.** The finite-place local invariants of a Brauer class of
the number field `K` have finite support (`hasFiniteSupport_finiteInvAt`), so their `finsum` is
an honest finite sum; together with the archimedean invariants it is zero. -/
theorem finsum_finiteInvAt_add_sum_infiniteInvAt_eq_zero (x : Br K) :
    ∑ᶠ v, finiteInvAt K v x + ∑ w, infiniteInvAt K w x = 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := brauerSupport K x)
      fun v hv ↦ (mem_brauerSupport K).2 hv,
    ← sumLocalInv_brLocalization K x subset_rfl, sumLocalInv_brLocalization_eq_zero]

end TauCeti.ClassFieldTheory
