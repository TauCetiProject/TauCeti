/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Cyclic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.CyclicClass
import TauCeti.RingTheory.Norm.Complex
import TauCeti.RingTheory.Norm.Equiv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Cup products of Kummer classes and norms

Let `K` be a field containing a primitive `n`-th root of unity `ζ`, with `n` invertible in `K`,
and let `a, b ∈ Kˣ`. Through `ζ`, the cup product of the Kummer classes `(a), (b) ∈ H¹(G_K, μₙ)`
along `kummerCupPairing ζ` lies in `H²(G_K, μₙ)`, which injects into the Brauer group `Br K`
(`h2MuToBr_injective`).

Let `L = K(s)` with `sⁿ = b`, of degree `d ∣ n`. Some `g` generating `Gal(L/K)` satisfies
`g s = ζ ^ (n / d) • s` (`TauCeti.exists_forall_mem_zpowers_apply_eq`), and then `(a) ∪ (b)` is
minus the inflation to `Br K` of the cyclic class `TauCeti.cyclicClass` of `a` at `g`
(`kummerBrauerClass_eq_neg_relBrInfl_cyclicClass`). Since inflation into `Br K` is
injective (`relBrInfl_injective`) and the cyclic class of `a` vanishes exactly when `a` is a norm
from `L` (`TauCeti.cyclicClass_eq_zero_iff`), the cup product `(a) ∪ (b)`, and with it the local
symbol `(a, b)`, vanishes exactly when `a` is a norm from `K(ⁿ√b)`
(`cup_kummerClass_eq_zero_iff_mem_normGroup`, `localSymbol_eq_zero_iff_mem_normGroup`). Nothing
here uses local class field theory, and `K` need not be a local field. For a field isomorphic to
`ℝ`, such as the completion of a field at a real place, `K(√b)` is `ℂ` when `b < 0`, whose norms are
the positive reals, so the mod-two cup product `(a) ∪ (b)` vanishes exactly when `a > 0` or `b > 0`
(`cup_kummerClass_eq_zero_iff_of_ringEquiv_real`).

## Main results

* `TauCeti.ClassFieldTheory.cup_kummerClass_eq_zero_iff_mem_normGroup`,
  `TauCeti.ClassFieldTheory.localSymbol_eq_zero_iff_mem_normGroup`: the cup product and the local
  symbol `(a, b)` along `kummerCupPairing ζ` vanish exactly when `a` is a norm from `K(ⁿ√b)`.
* `TauCeti.ClassFieldTheory.cup_kummerClass_eq_zero_iff_of_ringEquiv_real`: over a field
  isomorphic to `ℝ`, the mod-two cup product `(a) ∪ (b)` vanishes exactly when `a > 0` or `b > 0`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §2.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §4.7.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology IntermediateField Module

variable {K : Type} [Field K] {n : ℕ}

/-! ### The symbol–norm criterion -/

variable [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
  (tr : continuousCohomology 2 (muNRep n K) ≃+ ZMod n) (hn : IsUnit (n : K))
  {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The cup–norm criterion.** Let `ζ ∈ K` be a primitive `n`-th root of unity, with `n`
invertible in `K`, and let `L = K(s)` with `sⁿ = b`. Then the cup product `(a) ∪ (b)` of the
Kummer classes along `kummerCupPairing ζ hζ` vanishes exactly when `a` is a norm from `L`. `K` need
not be a local field. -/
theorem cup_kummerClass_eq_zero_iff_mem_normGroup (a b : Kˣ) {s : L}
    (hs : s ^ n = algebraMap K L b) (hgen : K⟮s⟯ = ⊤) :
    (kummerCupPairing ζ hζ).cup 1 1 (kummerClass K hn a) (kummerClass K hn b) = 0 ↔
      a ∈ normGroup K L := by
  have := isGalois_of_pow_eq_of_adjoin_eq_top hζ hs hgen
  obtain ⟨g, hg, hd, hgs⟩ := exists_forall_mem_zpowers_apply_eq hζ hs hgen
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [← map_eq_zero_iff _ (h2MuToBr_injective n K hn), ← kummerBrauerClass_def ζ hζ,
    kummerBrauerClass_eq_neg_relBrInfl_cyclicClass hζ a b hs hg hd hgs ι, neg_eq_zero,
    map_eq_zero_iff _ (relBrInfl_injective K L ι), cyclicClass_eq_zero_iff]

/-- **The symbol–norm criterion.** Let `ζ ∈ K` be a primitive `n`-th root of unity, with `n`
invertible in `K`, and let `L = K(s)` with `sⁿ = b`. Then the local symbol `(a, b)` along
`kummerCupPairing ζ hζ` vanishes exactly when `a` is a norm from `L`. The identification
`tr : H²(G_K, μₙ) ≃+ ZMod n` is arbitrary, and `K` need not be a local field. -/
theorem localSymbol_eq_zero_iff_mem_normGroup (a b : Kˣ) {s : L}
    (hs : s ^ n = algebraMap K L b) (hgen : K⟮s⟯ = ⊤) :
    localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hn a) (kummerClass K hn b) = 0 ↔
      a ∈ normGroup K L := by
  rw [localSymbol_apply, AddEquiv.map_eq_zero_iff,
    cup_kummerClass_eq_zero_iff_mem_normGroup hζ hn a b hs hgen]

/-! ### Fields isomorphic to the reals -/

/-- **The real quadratic symbol.** Let `K` be a field isomorphic to `ℝ` through `e`, such as the
completion of a field at a real place. The cup product `(a) ∪ (b)` of the mod-two Kummer classes of
`a, b ∈ Kˣ` along the pairing of `-1` vanishes exactly when `a` or `b` is positive. -/
theorem cup_kummerClass_eq_zero_iff_of_ringEquiv_real (a b : Kˣ) (e : K ≃+* ℝ)
    (hζ : IsPrimitiveRoot (-1 : K) 2) (hn : IsUnit ((2 : ℕ) : K)) :
    (kummerCupPairing (-1) hζ).cup 1 1 (kummerClass K hn a) (kummerClass K hn b) = 0 ↔
      0 < e a ∨ 0 < e b := by
  by_cases hb : 0 < e b
  · -- a positive `b` is a square, so its Kummer class vanishes
    have hsq : b ∈ powerSubgroup Kˣ 2 := (mem_powerSubgroup_iff _).2
      ⟨Units.mk0 (e.symm √(e b)) ((map_ne_zero e.symm).2 (Real.sqrt_pos.2 hb).ne'),
        Units.ext <| e.injective <| by simp [Real.sq_sqrt hb.le]⟩
    simp [(kummerClass_eq_zero_iff K hn).2 hsq, hb]
  · -- for a negative `b`, the extension `K(√b)` is `ℂ` with `K` acting through `e`
    have hb' : e b < 0 := lt_of_le_of_ne (not_lt.1 hb) (by simp)
    let : Algebra K ℂ := (Complex.ofRealHom.comp (e : K →+* ℝ)).toAlgebra
    have he : (algebraMap ℝ ℂ).comp (e : K →+* ℝ) =
        ((RingEquiv.refl ℂ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp (algebraMap K ℂ) := rfl
    have : Module.Finite K ℂ := .of_equiv_equiv e.symm (RingEquiv.refl ℂ) <| by
      ext x
      simp [RingHom.algebraMap_toAlgebra]
    have hr : √(-e b) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hb')).ne'
    set s : ℂ := √(-e b) * Complex.I
    have hs : s ^ 2 = algebraMap K ℂ b := by
      simp [s, RingHom.algebraMap_toAlgebra, mul_pow, ← Complex.ofReal_pow,
        Real.sq_sqrt (neg_nonneg.2 hb'.le)]
    have hgen : K⟮s⟯ = ⊤ := by
      refine eq_top_iff.2 fun z _ ↦ ?_
      have hz : z = algebraMap K ℂ (e.symm z.re) +
          algebraMap K ℂ (e.symm (z.im / √(-e b))) * s := by
        apply Complex.ext <;> simp [s, RingHom.algebraMap_toAlgebra, hr]
      rw [hz]
      exact add_mem (IntermediateField.algebraMap_mem _ _)
        (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self K s))
    rw [cup_kummerClass_eq_zero_iff_mem_normGroup hζ hn a b hs hgen,
      e.normGroup_eq_comap_of_equiv_equiv (RingEquiv.refl ℂ) he, Subgroup.mem_comap,
      normGroup_real_complex, Units.mem_posSubgroup]
    simp [hb]

end TauCeti.ClassFieldTheory
