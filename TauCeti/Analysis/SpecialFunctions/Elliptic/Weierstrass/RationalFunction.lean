/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Parallelogram.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.EvenFunctions

/-!
# Elliptic functions are rational in `℘` and `℘'`

Every elliptic function `f` for a period pair `L` is a rational function of the Weierstrass
function `℘` and its derivative `℘'`: off a discrete set,
`f = P₁(℘) / Q₁(℘) + ℘' · P₂(℘) / Q₂(℘)` for polynomials `Pᵢ`, `Qᵢ` with `Qᵢ ≠ 0`
(`PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_add_mul_div`), and an even one is a
rational function of `℘` alone (`PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_of_even`).
So the field of elliptic functions for `L` is `ℂ(℘, ℘')`.

The proof is classical. Multiplying an elliptic function `f` by `Q(℘)`, where `Q` has the root
`℘(a)` with multiplicity the pole order of `f` at `a` for each pole `a` of `f` in the period
parallelogram, clears every pole of `f` off the lattice
(`PeriodPair.IsEllipticFunction.exists_meromorphicOrderAt_mul_eval_weierstrassP_nonneg`), because
`℘ - ℘(a)` vanishes at `a` and every pole of `f` is a lattice translate of one in the
parallelogram. If `f` is even, so is `f · Q(℘)`, which then has poles only on the lattice and is a
polynomial `P(℘)` (`PeriodPair.IsEllipticFunction.exists_eventuallyEq_eval_weierstrassP_of_even`,
from `PeriodPair.exists_eval_weierstrassP_of_even`). In general `f` is the sum of its even part
`(f(z) + f(-z)) / 2` and of `℘'` times the even elliptic function `(f(z) - f(-z)) / (2 ℘'(z))`.

A nonzero polynomial in `℘` vanishes only on a discrete set, since `℘` tends to infinity at its
pole `0` (`PeriodPair.eventually_codiscrete_eval_weierstrassP_ne_zero`), and so does `℘'`, whose
square is the polynomial `4 ℘³ - g₂ ℘ - g₃` in `℘`
(`PeriodPair.eventually_codiscrete_derivWeierstrassP_ne_zero`). Equalities of meromorphic
functions hold off a discrete set, as in `PeriodPair.IsEllipticFunction.exists_eventuallyEq_const`,
since the values at poles are not meaningful.

## Main results

* `PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_of_even`: an even elliptic function is
  `P(℘) / Q(℘)` off a discrete set.
* `PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_add_mul_div`: every elliptic function is
  `P₁(℘) / Q₁(℘) + ℘' · P₂(℘) / Q₂(℘)` off a discrete set.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Theorem VI.3.2.
* S. Lang, *Elliptic Functions*, 2nd ed., Chapter 1, §2.
-/

open Filter Polynomial Set
open scoped Topology

public section

namespace PeriodPair

variable {L : PeriodPair}

/-- A function meromorphic at `z` of order at least `-m`, multiplied by a function analytic at `z`
of order at least `m`, has nonnegative order at `z`. -/
private theorem meromorphicOrderAt_mul_nonneg {f g : ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hf : MeromorphicAt f z) (hg : AnalyticAt ℂ g z)
    (hfm : ((-m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z) (hgm : (m : ℕ∞) ≤ analyticOrderAt g z) :
    0 ≤ meromorphicOrderAt (fun w ↦ f w * g w) z := by
  rw [fun_meromorphicOrderAt_mul hf hg.meromorphicAt, hg.meromorphicOrderAt_eq]
  cases h : meromorphicOrderAt f z with
  | top => simp
  | coe a =>
    cases h' : analyticOrderAt g z with
    | top => simp
    | coe k =>
      rw [h] at hfm
      rw [h'] at hgm
      have h₁ : -(m : ℤ) ≤ a := WithTop.coe_le_coe.1 hfm
      have h₂ : m ≤ k := by exact_mod_cast hgm
      simp only [ENat.map_natCast, ← WithTop.coe_add, WithTop.coe_nonneg]
      omega

/-- Near the pole `0` of `℘`, a nonzero polynomial in `℘` does not vanish: `℘` tends to infinity
there, so it avoids the finitely many roots of the polynomial. -/
theorem eventually_eval_weierstrassP_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Q.eval (L.weierstrassP z) ≠ 0 := by
  have hinf : Tendsto L.weierstrassP (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg (by
      rw [L.order_weierstrassP 0 (zero_mem _)]
      decide)
  filter_upwards [(eventually_all_finset Q.roots.toFinset).2
    fun r _ ↦ hinf.eventually_ne_cobounded r] with z hz hQz
  exact hz _ (Multiset.mem_toFinset.2 ((mem_roots hQ).2 hQz)) rfl

/-- A function meromorphic on `ℂ` that does not vanish on a punctured neighbourhood of `0`
vanishes only on a discrete set. -/
private theorem eventually_codiscrete_ne_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf
  exact hmo.eventually_codiscreteWithin_apply_ne_zero fun x _ ↦
    hmo.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ x)
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf 0)).2 h₀)

/-- A nonzero polynomial in `℘` vanishes only on a discrete set. -/
theorem eventually_codiscrete_eval_weierstrassP_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, Q.eval (L.weierstrassP z) ≠ 0 :=
  eventually_codiscrete_ne_zero (L.isEllipticFunction_weierstrassP.polynomial_eval Q).meromorphic
    (eventually_eval_weierstrassP_ne_zero hQ)

/-- The derivative `℘'` of the Weierstrass function vanishes only on a discrete set: its square is
`4 ℘³ - g₂ ℘ - g₃`, a nonzero polynomial in `℘`. -/
theorem eventually_codiscrete_derivWeierstrassP_ne_zero :
    ∀ᶠ z in codiscrete ℂ, L.derivWeierstrassP z ≠ 0 := by
  set C₃ : ℂ[X] := C 4 * X ^ 3 - C L.g₂ * X - C L.g₃
  have hC₃ : C₃ ≠ 0 := fun h ↦ by
    simpa [C₃, coeff_X, coeff_C] using congrArg (fun p : ℂ[X] ↦ p.coeff 3) h
  refine eventually_codiscrete_ne_zero L.meromorphic_derivWeierstrassP ?_
  filter_upwards [eventually_eval_weierstrassP_ne_zero hC₃, L.eventually_notMem_lattice 0]
    with z hz hzl h
  refine hz ?_
  simpa [C₃, h] using (L.derivWeierstrassP_sq z hzl).symm

namespace IsEllipticFunction

variable {f : ℂ → ℂ}

/-- The order of an elliptic function is invariant under translation by the lattice. -/
theorem meromorphicOrderAt_add_of_mem_lattice (hf : L.IsEllipticFunction f) {l : ℂ}
    (hl : l ∈ L.lattice) (z : ℂ) : meromorphicOrderAt f (z + l) = meromorphicOrderAt f z := by
  rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  exact congrArg (meromorphicOrderAt · z) (funext (hf.periodic l hl))

/-- **Clearing the poles off the lattice.** For an elliptic function `f` there is a nonzero
polynomial `Q` such that `f · Q(℘)` has no pole off the lattice: for each pole `a` of `f` in the
period parallelogram, `Q` has the root `℘(a)` with multiplicity the pole order of `f` at `a`. -/
theorem exists_meromorphicOrderAt_mul_eval_weierstrassP_nonneg (hf : L.IsEllipticFunction f) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ z ∉ L.lattice,
      0 ≤ meromorphicOrderAt (fun w ↦ f w * Q.eval (L.weierstrassP w)) z := by
  classical
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  set S := (L.finite_support_divisor_inter_periodParallelogram f 0).toFinset
  refine ⟨∏ a ∈ S, (X - C (L.weierstrassP a)) ^ (-MeromorphicOn.divisor f univ a).toNat,
    (monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C _).pow _).ne_zero, fun z hz ↦ ?_⟩
  -- the representative `a` of `z` in the period parallelogram, with `a - z ∈ L.lattice`
  set a := 0 + ZSpan.fract L.basis (z - 0)
  have haz : a - z ∈ L.lattice := L.add_fract_sub_sub_mem_lattice 0 z
  set m := (-MeromorphicOn.divisor f univ a).toNat
  obtain ⟨R, hR⟩ : (X - C (L.weierstrassP a)) ^ m ∣
      ∏ b ∈ S, (X - C (L.weierstrassP b)) ^ (-MeromorphicOn.divisor f univ b).toNat := by
    by_cases ha : a ∈ S
    · exact Finset.dvd_prod_of_mem _ ha
    · -- `a` is not a pole of `f`, so the factor at `a` is `1`
      have : MeromorphicOn.divisor f univ a = 0 := by
        by_contra h
        exact ha ((Finite.mem_toFinset _).2 ⟨h, L.add_fract_sub_mem_periodParallelogram 0 z⟩)
      simp [m, this]
  have hpa : L.weierstrassP a = L.weierstrassP z := by
    simpa using L.weierstrassP_add_coe z ⟨a - z, haz⟩
  have hp : AnalyticAt ℂ L.weierstrassP z := L.analyticOnNhd_weierstrassP z hz
  set g₀ : ℂ → ℂ := fun w ↦ L.weierstrassP w - L.weierstrassP a
  have hg₀ : AnalyticAt ℂ g₀ z := hp.sub analyticAt_const
  have hR' : AnalyticAt ℂ (fun w ↦ R.eval (L.weierstrassP w)) z :=
    (AnalyticOnNhd.eval_polynomial R _ (mem_univ _)).comp hp
  rw [hR]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  refine meromorphicOrderAt_mul_nonneg (m := m) (g := g₀ ^ m * fun w ↦ R.eval (L.weierstrassP w))
    (hf.meromorphic z) ((hg₀.pow m).mul hR') ?_ ?_
  · -- the order of `f` at `z` is its order at `a`, at least `-m`
    have hfa : meromorphicOrderAt f z = meromorphicOrderAt f a := by
      simpa using (hf.meromorphicOrderAt_add_of_mem_lattice haz z).symm
    rw [hfa]
    simp only [m, MeromorphicOn.divisor_apply hmo (mem_univ a)]
    cases meromorphicOrderAt f a with
    | top => exact le_top
    | coe k =>
      refine WithTop.coe_le_coe.2 ?_
      simp only [WithTop.untop₀_coe]
      omega
  · -- `℘ - ℘(a)` vanishes at `z`, so its `m`-th power has order at least `m`
    have h₁ : 1 ≤ analyticOrderAt g₀ z :=
      Order.one_le_iff_ne_zero.2 <| analyticOrderAt_ne_zero.2 ⟨hg₀, by simp [g₀, hpa]⟩
    rw [analyticOrderAt_mul (hg₀.pow m) hR', analyticOrderAt_pow hg₀]
    calc (m : ℕ∞) = m • 1 := by simp
      _ ≤ m • analyticOrderAt g₀ z := nsmul_le_nsmul_right h₁ m
      _ ≤ _ := le_self_add

/-- An even elliptic function without poles off the lattice is a polynomial in `℘` off a discrete
set. -/
theorem exists_eventuallyEq_eval_weierstrassP_of_even (hf : L.IsEllipticFunction f)
    (he : ∀ z, f (-z) = f z) (hpole : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) :
    ∃ P : ℂ[X], f =ᶠ[codiscrete ℂ] fun z ↦ P.eval (L.weierstrassP z) := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  -- the normal form `F` of `f` is analytic off the lattice and periodic
  set F := toMeromorphicNFOn f univ
  have hfF : f =ᶠ[codiscrete ℂ] F := toMeromorphicNFOn_eqOn_codiscrete hmo
  have hnf (z : ℂ) : MeromorphicNFAt F z := meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
  have hord (z : ℂ) : meromorphicOrderAt F z = meromorphicOrderAt f z :=
    meromorphicOrderAt_toMeromorphicNFOn hmo (mem_univ z)
  have ha : AnalyticOnNhd ℂ F (L.lattice : Set ℂ)ᶜ := fun z hz ↦
    (hnf z).meromorphicOrderAt_nonneg_iff_analyticAt.1 ((hord z).symm ▸ hpole z hz)
  have hper (l : L.lattice) : EqOn (fun z ↦ F (z + l)) F (L.lattice : Set ℂ)ᶜ := fun z _ ↦ by
    simpa [show f ∘ (· + (l : ℂ)) = f from funext (hf.periodic l l.property)] using
      (TauCeti.toMeromorphicNFOn_comp_add_const_apply f univ l z).symm
  -- the germ of `F` at `0` is even, since `f` is even and agrees with `F` near `0`
  have h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = F z := nhdsNE_le_codiscrete 0 hfF
  have hneg : Tendsto (fun z : ℂ ↦ -z) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz ↦ by simpa using hz⟩
  have he' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (-z) = F z := by
    filter_upwards [h₀, hneg.eventually h₀] with z hz hz'
    rw [← hz', he, hz]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (↑(-2 * (n : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt F 0 := by
    cases meromorphicOrderAt F 0 with
    | top => exact ⟨0, le_top⟩
    | coe k => exact ⟨k.natAbs, WithTop.coe_le_coe.2 (by omega)⟩
  obtain ⟨P, -, hP⟩ := L.exists_eval_weierstrassP_of_even ha (hnf 0).meromorphicAt hper he' hn
  refine ⟨P, hfF.trans ?_⟩
  filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.2 L.eventually_notMem_lattice] with z hz
    using hP hz

/-- **Even elliptic functions are rational in `℘`.** An even elliptic function is `P(℘) / Q(℘)`
off a discrete set, for polynomials `P` and `Q ≠ 0`. -/
theorem exists_eventuallyEq_div_of_even (hf : L.IsEllipticFunction f) (he : ∀ z, f (-z) = f z) :
    ∃ P Q : ℂ[X], Q ≠ 0 ∧
      f =ᶠ[codiscrete ℂ] fun z ↦ P.eval (L.weierstrassP z) / Q.eval (L.weierstrassP z) := by
  obtain ⟨Q, hQ, hpole⟩ := hf.exists_meromorphicOrderAt_mul_eval_weierstrassP_nonneg
  obtain ⟨P, hP⟩ := (hf.mul (L.isEllipticFunction_weierstrassP.polynomial_eval Q))
    |>.exists_eventuallyEq_eval_weierstrassP_of_even
      (fun z ↦ by simp only [Pi.mul_apply, he, weierstrassP_neg]) hpole
  refine ⟨P, Q, hQ, ?_⟩
  filter_upwards [hP, eventually_codiscrete_eval_weierstrassP_ne_zero hQ] with z hz hQz
  rw [eq_div_iff hQz, ← hz, Pi.mul_apply]

/-- **Elliptic functions are rational in `℘` and `℘'`.** Every elliptic function is
`P₁(℘) / Q₁(℘) + ℘' · P₂(℘) / Q₂(℘)` off a discrete set, for polynomials `Pᵢ` and `Qᵢ ≠ 0`: the
first term is its even part, and the second its odd part. -/
theorem exists_eventuallyEq_div_add_mul_div (hf : L.IsEllipticFunction f) :
    ∃ P₁ Q₁ P₂ Q₂ : ℂ[X], Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun z ↦
      P₁.eval (L.weierstrassP z) / Q₁.eval (L.weierstrassP z) +
        L.derivWeierstrassP z * (P₂.eval (L.weierstrassP z) / Q₂.eval (L.weierstrassP z)) := by
  have h₁ : L.IsEllipticFunction fun z ↦ (f z + f (-z)) / 2 := by
    convert (hf.add hf.comp_neg).div (IsEllipticFunction.const L 2) using 1
  have h₂ : L.IsEllipticFunction fun z ↦ (f z - f (-z)) / 2 / L.derivWeierstrassP z := by
    convert ((hf.sub hf.comp_neg).div (IsEllipticFunction.const L 2)).div
      L.isEllipticFunction_derivWeierstrassP using 1
  obtain ⟨P₁, Q₁, hQ₁, hP₁⟩ := h₁.exists_eventuallyEq_div_of_even fun z ↦ by
    rw [neg_neg, add_comm]
  obtain ⟨P₂, Q₂, hQ₂, hP₂⟩ := h₂.exists_eventuallyEq_div_of_even fun z ↦ by
    rw [neg_neg, derivWeierstrassP_neg, ← neg_sub, neg_div, neg_div_neg_eq]
  refine ⟨P₁, Q₁, P₂, Q₂, hQ₁, hQ₂, ?_⟩
  filter_upwards [hP₁, hP₂, eventually_codiscrete_derivWeierstrassP_ne_zero] with z hz₁ hz₂ hz
  rw [← hz₁, ← hz₂]
  field_simp
  ring

end IsEllipticFunction

end PeriodPair
