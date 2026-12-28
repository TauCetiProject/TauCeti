/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.Data.Finsupp.UpperSet
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar

import Mathlib.RingTheory.Ideal.Nonunits
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic.Basic
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass.Card

/-!
# PEL data and good primes

Let `E` be a CM field with ring of integers `𝓞_E`, complex conjugation `conj`, finite adeles
`𝔸_f` and integral finite adeles `Ô`, and let `ψ_f` be the standard additive character of `𝔸_f`
(`TauCeti.GlobalNumberFields.finiteAdeleAddChar`). Fix a CM type `Φ` of `E` with a base embedding
`φ₀ ∈ Φ`, and a nonempty finite index set `n`, whose size is the rank. Write
`T_n = (𝔸_f/Ô)ⁿ` and `[y] ∈ T_n` for the class of `y ∈ 𝔸_fⁿ`.

*PEL data* `D` over `E` (`TauCeti.PELData Φ φ₀ n`) consist of an integer `β ∈ 𝓞_E` with
`conj β = 1 - β`, a level `𝔑 ∈ 𝓞_E` with `𝔑 ≠ 0`, an element `ξ ∈ E` whose image under every
`φ ∈ Φ` is purely imaginary with positive imaginary part, integers `r ≥ 3` and `i ≥ 0`, and
subgroups `Λ ⊆ T ⊆ T_n` such that:
* `T` is the set of classes `[y]` with `ψ_f(ξ zᴴ y) = 1` for every integral `z ∈ Ôⁿ`, and `#T` is
  odd;
* `Λ` is its own annihilator, `[y] ∈ Λ` if and only if `ψ_f(ξ zᴴ y) = 1` for every `z` with
  `[z] ∈ Λ`, and `Λ` contains every class killed by `r`;
* (*degree bound*) `i` is a degree bound (`TauCeti.IsDegreeBound`) for monomial ideals in
  variables indexed by `T`, with the degrees `r ^ j` and the counts
  `σ_j = ⌊√#{y ∈ T_n : r ^ j y ∈ T}⌋` (`AddSubgroup.thetaRank`);
* for `j ≤ i`, every `y ∈ T_n` with `r ^ j y ∈ T` is killed by `𝔑`;
* (*paddings*) for `c = 1` and `c = β`, `r = conj c * c + 3 + ∑_{l=1}^{r-3} conj a_l * a_l` for
  some `a_l ∈ 𝓞_E` spanning `𝓞_E` over `ℤ` (`TauCeti.HasPadding`);
* `φ(β) = φ₀(conj β)` for every `φ ∈ Φ` other than `φ₀`, and `φ₀(conj β) ≠ φ₀(β)`.

They describe theta-embedded families of abelian varieties with an action of `𝓞_E` of signature
`(1, n - 1)` at `φ₀` and definite at the other embeddings of `Φ`, with a theta structure on the
finite group `T` of odd order, together with the numerical conditions of their construction. The
data fix no hermitian space. For `y, z ∈ Eⁿ` the pairing `ψ_f(ξ zᴴ y)` is
`exp(2πi Tr_{E/ℚ}(ξ zᴴ y))`, and `T` is the dual of `Ôⁿ` for this pairing, modulo `Ôⁿ`.

`D` is *good* at an ideal `w` of `𝓞_E` (`TauCeti.PELData.IsGoodAt`) if neither `r` nor `#T` lies
in `w`, and there are a prime number `p ∈ w` and `b ∈ ℤ` with `β - b ∈ w`, `β - b` and
`conj β - b` coprime, `(𝔑) + w (p, conj β - b) = 𝓞_E`, and some nonzero prime `v ≠ w` of `𝓞_E`
containing `p` and `β - b`. For a subring `R ⊆ E` containing `𝓞_E`, `D` is *good over `R`*
(`TauCeti.PELData.IsGoodOver`) if it is good at the contraction to `𝓞_E` of every maximal ideal of
`R`.

PEL data with a given `β` satisfying the conditions above exist once an element `ξ` with the
right signs is given (`TauCeti.exists_forall_dvd_exists_pelData`). Let `ξ ∈ E` lie in the
inverse different, with `conj ξ = -ξ` and `Im φ(ξ) > 0` for `φ ∈ Φ`, let `κ = m ξ` with `m` in
the different and `N(κ)` odd, and let `r` be odd and a padded norm of `1` and of `β`.
Replacing `ξ` by `r² ξ`, the dual `T` of the integral vectors is killed by `r² κ`, so `#T`
divides the odd number `N(r² κ) ^ #n`. The pairing `ψ_f(r² ξ zᴴ y)` is alternating, as `ψ_f` is
trivial on skew-adjoint finite adeles, and the classes killed by `r` are isotropic for it, so
they lie in a subgroup `Λ` that is its own annihilator
(`AddMonoidHom.exists_subset_addSubgroup_mem_iff_forall_apply_eq_zero`). With a degree bound
`i` for `T` (`TauCeti.eventually_isDegreeBound`), every level `𝔑 ≠ 0` divisible by `r ^ i #T`
carries PEL data, and the prime factors of `r ^ i #T` divide `r N(κ)`.

## Main definitions

* `TauCeti.HasPadding E r c`: `r` is a padded norm of `c ∈ 𝓞_E`.
* `AddSubgroup.thetaRank T r j`: the count `⌊√#{y : r ^ j y ∈ T}⌋`.
* `TauCeti.PELData Φ φ₀ n`: PEL data of rank `#n`.
* `TauCeti.PELData.levelTorsion`: the classes of `T_n` killed by the level `𝔑`.
* `TauCeti.PELData.rTorsion`: the `r`-torsion `T[r]` of `T`.
* `TauCeti.PELData.rescaledBeta`: the integer `β₁ = #T β - ⌊#T / 2⌋`.
* `TauCeti.PELData.IsGoodAt`, `TauCeti.PELData.IsGoodOver`: goodness at an ideal of `𝓞_E` and
  over a subring of `E`.

## Main results

* `TauCeti.eventually_hasPadding`: every large enough natural number is a padded norm of `c`.
* `TauCeti.PELData.one_lt_paddedNorm`, `TauCeti.PELData.paddedNorm_ne_zero`: `1 < r` and `r ≠ 0`.
* `TauCeti.PELData.lagrangian_le_dualTorsion`: `Λ ⊆ T`.
* `TauCeti.PELData.smul_mem_dualTorsion`: `T` is stable under `𝓞_E`, so it is an `𝓞_E`-module.
* `TauCeti.PELData.dualTorsion_le_levelTorsion`: `𝔑` kills `T`.
* `TauCeti.PELData.rTorsion_le_lagrangian`: `T[r] ⊆ Λ`.
* `TauCeti.PELData.conj_rescaledBeta`: `conj β₁ = 1 - β₁`.
* `TauCeti.PELData.star_xi`, `TauCeti.PELData.algebraMap_xi_mem_skewAdjoint`: `ξ` is purely
  imaginary, `conj ξ = -ξ`, so its image in the finite adeles is skew-adjoint.
* `TauCeti.PELData.map_star_beta`: `φ(conj β) = φ₀(β)` for every `φ ∈ Φ` other than `φ₀`.
* `TauCeti.PELData.IsGoodAt.level_notMem`: the level does not lie in an ideal at which `D` is
  good.
* `TauCeti.PELData.IsGoodAt.prime_ringChar_and_exists_isCoprime`: goodness at the kernel of a
  map `ρ` from `𝓞_E` to a nontrivial ring, read in the characteristic of the ring.
* `TauCeti.PELData.IsGoodOver.isUnit_of_forall_notMem`: if `D` is good over `R`, an element of
  `𝓞_E` lying in no ideal at which `D` is good is a unit of `R`.
* `TauCeti.PELData.IsGoodOver.isUnit_level`, `TauCeti.PELData.IsGoodOver.isUnit_paddedNorm`,
  `TauCeti.PELData.IsGoodOver.isUnit_natCard_dualTorsion`: if `D` is good over `R`, then `𝔑`, `r`
  and `#T` are units of `R`.
* `TauCeti.exists_forall_dvd_exists_pelData`: given `β`, `ξ`, `κ` and `r` as above, PEL data
  exist at every nonzero level divisible by some `N > 0` whose prime factors divide `r N(κ)`.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, files `Lib/Shimura/ThetaModuli/PELThetaTori.lean`
  (`New.PEL`, `New.Variety.HasPadding`, `New.PEL.levelTorsion`, `New.PEL.IsGoodAt`,
  `New.PEL.dualTorsion_le_levelTorsion`, `New.PEL.rescaledBeta`),
  `Lib/Shimura/ThetaModuli/FlatClosure.lean`
  (`New.Variety.ThetaNull.thetaRanks`), `Lib/Shimura/ThetaModuli/UniversalFamily.lean`
  (`New.Variety.ThetaNull.IsGoodOver`), `Lib/Shimura/IntegralModel/PELDataExistence.lean`
  (`New.Variety.eventually_hasPadding`) and `Lib/Shimura/ThetaNormality/RiemannRelation.lean`
  (the instance `Module (𝓞 E) D.dualTorsion`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  definitions follow those declarations, with the rank given by a finite index type, the CM type
  as a set of embeddings with a base embedding, and goodness over a subring read through its
  `𝓞_E`-algebra structure. The construction of
  `TauCeti.exists_forall_dvd_exists_pelData` follows the part of
  `New.Variety.exists_forall_dvd_exists_isSafeGoodPEL` in `PELDataExistence.lean` that builds
  the data from `ξ`, with its steps `New.Variety.exists_lagrangian_xiForm`,
  `New.Variety.ψf_xiForm_eq_one_of_torsionClass_eq_zero`, `New.Variety.dualOfIntegral` and
  `New.Variety.map_dualOfIntegral_le_torsionBySet`; the order of `T` is controlled here by the
  norm of `κ` rather than by its residue modulo an integer `s`.
* `TauCeti.PELData.IsGoodAt.prime_ringChar_and_exists_isCoprime` is adapted from part of
  `New.Variety.ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker` in
  `src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0); the rest of that lemma is
  `IsDedekindDomain.exists_ne_zero_and_exists_sub_one_mem_and_smul_le_span`.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

/-- The count `⌊√#{y : r ^ j • y ∈ T}⌋` attached to a subgroup `T` of an additive group: for the
group `T` of PEL data (`TauCeti.PELData`), these are the counts `σ_j` of its degree bound. -/
def AddSubgroup.thetaRank {G : Type*} [AddGroup G] (T : AddSubgroup G) (r j : ℕ) : ℕ :=
  (Nat.card {y : G // r ^ j • y ∈ T}).sqrt

theorem AddSubgroup.thetaRank_def {G : Type*} [AddGroup G] (T : AddSubgroup G) (r j : ℕ) :
    T.thetaRank r j = (Nat.card {y : G // r ^ j • y ∈ T}).sqrt :=
  (rfl)

namespace TauCeti

universe u v

variable (E : Type u) [Field E] [NumberField E] [IsCMField E]

/-! ### Paddings -/

/-- `r` is a **padded norm** of `c ∈ 𝓞_E`: `r = conj c * c + 3 + ∑_{l=1}^{r-3} conj a_l * a_l` in
`𝓞_E` for some `r - 3` integers `a_l` of `E` that span `𝓞_E` over `ℤ`, where `conj` is complex
conjugation. -/
def HasPadding (r : ℕ) (c : 𝓞 E) : Prop :=
  ∃ a : Fin (r - 3) → 𝓞 E, Submodule.span ℤ (Set.range a) = ⊤ ∧
    ringOfIntegersComplexConj E c * c + 3 + ∑ l, ringOfIntegersComplexConj E (a l) * a l = r

variable {E}

theorem hasPadding_iff {r : ℕ} {c : 𝓞 E} :
    HasPadding E r c ↔ ∃ a : Fin (r - 3) → 𝓞 E, Submodule.span ℤ (Set.range a) = ⊤ ∧
      ringOfIntegersComplexConj E c * c + 3 + ∑ l, ringOfIntegersComplexConj E (a l) * a l = r :=
  Iff.rfl

/-- A padding may be indexed by any finite type with `r - 3` elements. -/
theorem hasPadding_of_fintype {ι : Type*} [Fintype ι] {r : ℕ} {c : 𝓞 E} (a : ι → 𝓞 E)
    (hr : Fintype.card ι + 3 = r) (hspan : Submodule.span ℤ (Set.range a) = ⊤)
    (hsum : ringOfIntegersComplexConj E c * c + 3 + ∑ l, ringOfIntegersComplexConj E (a l) * a l =
      r) :
    HasPadding E r c := by
  let e : ι ≃ Fin (r - 3) := Fintype.equivFinOfCardEq (by omega)
  refine ⟨a ∘ e.symm, by rwa [Set.range_comp, e.symm.range_eq_univ, Set.image_univ], ?_⟩
  rw [← hsum]
  simp only [Function.comp_apply]
  congr 1
  exact e.symm.sum_comp fun l ↦ ringOfIntegersComplexConj E (a l) * a l

/-- Every padded norm satisfies `3 ≤ r`, since `r - 3` elements span `𝓞_E` over `ℤ`. -/
theorem HasPadding.three_le {r : ℕ} {c : 𝓞 E} (h : HasPadding E r c) : 3 ≤ r := by
  obtain ⟨a, hspan, -⟩ := h
  by_contra hr
  have h1 : (1 : 𝓞 E) ∈ Submodule.span ℤ (Set.range a) := hspan ▸ Submodule.mem_top
  have hrange : Set.range a = ∅ := Set.range_eq_empty_iff.mpr ⟨fun i ↦ absurd i.isLt (by omega)⟩
  rw [hrange, Submodule.span_empty, Submodule.mem_bot] at h1
  exact one_ne_zero h1

variable (E) in
/-- **Existence of paddings.** Every large enough natural number is a padded norm of `c ∈ 𝓞_E`. -/
theorem eventually_hasPadding (c : 𝓞 E) : ∀ᶠ r in atTop, HasPadding E r c := by
  classical
  let κ := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b : Module.Basis κ ℤ (𝓞 E) := Module.Free.chooseBasis ℤ (𝓞 E)
  let σ := ringOfIntegersComplexConj E
  -- the real element `w = 1 + #κ - conj c * c - ∑ conj b_k * b_k` and its coordinates `n_k`
  let w : 𝓞 E := (1 + Fintype.card κ : ℕ) - (σ c * c + ∑ k, σ (b k) * b k)
  have hσw : σ w = w := by
    simp only [w, map_sub, map_add, map_sum, map_mul, map_natCast, σ,
      ringOfIntegersComplexConj_apply_apply, mul_comm (ringOfIntegersComplexConj E _)]
  let n : κ → ℤ := b.repr w
  have hn : ∑ k, (n k : 𝓞 E) * b k = w := by
    simpa only [n, zsmul_eq_mul] using b.sum_repr w
  have hσn : ∑ k, (n k : 𝓞 E) * σ (b k) = w := by
    simpa only [map_sum, map_mul, map_intCast, hσw] using congrArg σ hn
  -- the norms of the `b_k + n_k` add up to `∑ conj b_k * b_k + 2 w + ∑ n_k ^ 2`
  have hnorm : ∑ k, σ (b k + n k) * (b k + n k) =
      ∑ k, σ (b k) * b k + 2 * w + ((∑ k, (n k).natAbs ^ 2 : ℕ) : 𝓞 E) := by
    have h (k : κ) : σ (b k + n k) * (b k + n k) =
        σ (b k) * b k + (n k * b k + n k * σ (b k)) + ((n k).natAbs ^ 2 : ℕ) := by
      have hsq : (((n k).natAbs ^ 2 : ℕ) : 𝓞 E) = (n k : 𝓞 E) ^ 2 := by
        rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
      rw [map_add, map_intCast, hsq]
      ring
    simp only [h, Finset.sum_add_distrib, hn, hσn, Nat.cast_sum]
    ring
  let z : ℕ := ∑ k, (n k).natAbs ^ 2 + 1
  refine eventually_atTop.mpr ⟨Fintype.card κ + Fintype.card κ + z + 4, fun r hr ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  -- the padding: `c`, the `b_k`, the `b_k + n_k`, `m` ones and `z` zeros
  let a : (Unit ⊕ κ) ⊕ κ ⊕ Fin m ⊕ Fin z → 𝓞 E :=
    Sum.elim (Sum.elim (fun _ ↦ c) b) (Sum.elim (fun k ↦ b k + n k) (Sum.elim 1 0))
  refine hasPadding_of_fintype a ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  · refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨.inl (.inr k), rfl⟩
  · have hsum : ∑ l, σ (a l) * a l =
        σ c * c + ∑ k, σ (b k) * b k + ∑ k, σ (b k + n k) * (b k + n k) + m := by
      simp [a, Fintype.sum_sum_type, add_assoc]
    rw [hsum, hnorm]
    simp only [w, z]
    push_cast
    ring

/-! ### PEL data -/

variable (E) in
/-- **PEL data** of rank `#n` over the CM field `E`, for the CM type `Φ` with base embedding `φ₀`.
They consist of an integer `β` with `conj β = 1 - β`, a level `𝔑 ≠ 0`, an element `ξ ∈ E` with
purely imaginary images of positive imaginary part under `Φ`, natural numbers `r ≥ 3`
(`paddedNorm`) and `i` (`exponentBound`), and subgroups `T` (`dualTorsion`) and `Λ`
(`lagrangian`) of `T_n = (𝔸_f/Ô)ⁿ`. Here `T` is the set of classes `[y]` with `ψ_f(ξ zᴴ y) = 1` for
every integral `z`, of odd order, and `Λ` is its own annihilator for this pairing and contains the
classes killed by `r`. Moreover `i` is a degree bound for monomial ideals in variables indexed by
`T` with the degrees `r ^ j` and the counts `T.thetaRank r j`, `𝔑` kills every `y` with
`r ^ j y ∈ T` for some `j ≤ i`, `r` is a padded norm of `1` and of `β`, and
`φ(β) = φ₀(conj β) ≠ φ₀(β)` for every `φ ∈ Φ` other than `φ₀`. -/
structure PELData (Φ : CMType E) (φ₀ : Φ) (n : Type v) [Fintype n] where
  /-- The integer `β` of `E`, with `conj β = 1 - β`. -/
  beta : 𝓞 E
  /-- The level `𝔑`. -/
  level : 𝓞 E
  /-- The element `ξ` of `E` that defines the pairing `ψ_f(ξ zᴴ y)`. -/
  xi : E
  /-- The natural number `r` to which the norms are padded. -/
  paddedNorm : ℕ
  /-- The bound `i` on the exponents `j` of the degrees `r ^ j` that are read. -/
  exponentBound : ℕ
  /-- The group `T` of classes that pair trivially with every integral vector. -/
  dualTorsion : AddSubgroup (n → AdeleQuotient (𝓞 E) E)
  /-- The subgroup `Λ` of `T` that is its own annihilator. -/
  lagrangian : AddSubgroup (n → AdeleQuotient (𝓞 E) E)
  /-- The conjugate of `β` is `1 - β`. -/
  conj_beta : ringOfIntegersComplexConj E beta = 1 - beta
  /-- The level is not zero. -/
  level_ne_zero : level ≠ 0
  /-- `ξ` is purely imaginary under every embedding of `Φ`. -/
  re_xi : ∀ φ : Φ, ((φ : E →+* ℂ) xi).re = 0
  /-- `ξ` has positive imaginary part under every embedding of `Φ`. -/
  im_xi_pos : ∀ φ : Φ, 0 < ((φ : E →+* ℂ) xi).im
  /-- The rank is not zero. -/
  nonempty : Nonempty n
  /-- `r ≥ 3`. -/
  three_le_paddedNorm : 3 ≤ paddedNorm
  /-- The class of `y` lies in `T` exactly when `ψ_f(ξ zᴴ y) = 1` for every integral `z`. -/
  mem_dualTorsion_iff (y : n → 𝔸ᶠ[E]) :
    Submodule.Quotient.mk ∘ y ∈ dualTorsion ↔ ∀ z : n → 𝔸ᶠ[E],
      (∀ k, z k ∈ integralAdeles (𝓞 E) E) →
        finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] xi * (star z ⬝ᵥ y)) = 1
  /-- `T` has odd order, in particular it is finite. -/
  odd_natCard_dualTorsion : Odd (Nat.card dualTorsion)
  /-- `Λ` is its own annihilator: the class of `y` lies in `Λ` exactly when `ψ_f(ξ zᴴ y) = 1` for
  every `z` whose class lies in `Λ`. -/
  mem_lagrangian_iff (y : n → 𝔸ᶠ[E]) :
    Submodule.Quotient.mk ∘ y ∈ lagrangian ↔ ∀ z : n → 𝔸ᶠ[E],
      Submodule.Quotient.mk ∘ z ∈ lagrangian →
        finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] xi * (star z ⬝ᵥ y)) = 1
  /-- `Λ` contains every class killed by `r`. -/
  mem_lagrangian_of_nsmul_eq_zero (s : n → AdeleQuotient (𝓞 E) E) :
    paddedNorm • s = 0 → s ∈ lagrangian
  /-- The degree bound: `i` is a degree bound for monomial ideals in variables indexed by `T`, with
  the degrees `r ^ j` and the counts `T.thetaRank r j`. -/
  isDegreeBound :
    IsDegreeBound dualTorsion paddedNorm (dualTorsion.thetaRank paddedNorm) exponentBound
  /-- The level kills every `y` with `r ^ j y ∈ T` for some `j ≤ i`. -/
  level_smul_eq_zero (j : ℕ) (y : n → AdeleQuotient (𝓞 E) E) :
    j ≤ exponentBound → paddedNorm ^ j • y ∈ dualTorsion → level • y = 0
  /-- `r` is a padded norm of `1`. -/
  hasPadding_one : HasPadding E paddedNorm 1
  /-- `r` is a padded norm of `β`. -/
  hasPadding_beta : HasPadding E paddedNorm beta
  /-- Away from the base embedding, the embeddings of `Φ` take `β` to the image of `conj β` under
  the base embedding. -/
  map_beta (φ : Φ) : φ ≠ φ₀ → (φ : E →+* ℂ) beta = (φ₀ : E →+* ℂ) (ringOfIntegersComplexConj E beta)
  /-- The base embedding separates `β` and `conj β`. -/
  map_conj_beta_ne : (φ₀ : E →+* ℂ) (ringOfIntegersComplexConj E beta) ≠ (φ₀ : E →+* ℂ) beta

namespace PELData

variable {Φ : CMType E} {φ₀ : Φ} {n : Type v} [Fintype n] (D : PELData E Φ φ₀ n)

/-- `1 < r`, as `r ≥ 3`. -/
theorem one_lt_paddedNorm : 1 < D.paddedNorm :=
  Nat.lt_of_lt_of_le (by decide) D.three_le_paddedNorm

/-- `r ≠ 0`, as `r ≥ 3`. -/
theorem paddedNorm_ne_zero : D.paddedNorm ≠ 0 :=
  Nat.ne_zero_of_lt D.one_lt_paddedNorm

/-- `Λ ⊆ T`. -/
theorem lagrangian_le_dualTorsion : D.lagrangian ≤ D.dualTorsion := by
  -- a class pairing trivially with `Λ` pairs trivially with the integral vectors, of class `0 ∈ Λ`
  intro s hs
  obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
  refine (D.mem_dualTorsion_iff y).2 fun z hz ↦ (D.mem_lagrangian_iff y).1 hs z ?_
  have hz0 : (Submodule.Quotient.mk ∘ z : n → AdeleQuotient (𝓞 E) E) = 0 :=
    funext fun k ↦ (Submodule.Quotient.mk_eq_zero _).2 (hz k)
  exact hz0 ▸ D.lagrangian.zero_mem

/-- **`T` is stable under `𝓞_E`.** -/
theorem smul_mem_dualTorsion (c : 𝓞 E) {s : n → AdeleQuotient (𝓞 E) E} (hs : s ∈ D.dualTorsion) :
    c • s ∈ D.dualTorsion := by
  -- `ψ_f(ξ zᴴ (c y)) = ψ_f(ξ (conj c z)ᴴ y)`, and `conj c z` is integral with `z`
  obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
  have hc : c • (Submodule.Quotient.mk ∘ y : n → AdeleQuotient (𝓞 E) E) =
      Submodule.Quotient.mk ∘ (c • y) :=
    funext fun k ↦ by
      have hk := (integralAdeles (𝓞 E) E).toSubmodule.mkQ.map_smul c (y k)
      simp only [Submodule.mkQ_apply] at hk
      simp only [Pi.smul_apply, Function.comp_apply]
      exact hk.symm
  refine hc ▸ (D.mem_dualTorsion_iff (c • y)).2 fun z hz ↦ ?_
  have h := (D.mem_dualTorsion_iff y).1 hs (star (algebraMap (𝓞 E) E c) • z) fun k ↦ by
    rw [Pi.smul_apply, ← star_mem_integralAdeles_iff, star_smul, star_star, algebraMap_smul E]
    exact Subalgebra.smul_mem _ (star_mem_integralAdeles_iff.2 (hz k)) c
  simpa only [star_smul, star_star, smul_dotProduct, dotProduct_smul, algebraMap_smul E] using h

instance instSMulDualTorsion : SMul (𝓞 E) D.dualTorsion :=
  ⟨fun c s ↦ ⟨c • (s : n → AdeleQuotient (𝓞 E) E), D.smul_mem_dualTorsion c s.property⟩⟩

@[simp, norm_cast]
theorem coe_smul_dualTorsion (c : 𝓞 E) (s : D.dualTorsion) :
    ((c • s : D.dualTorsion) : n → AdeleQuotient (𝓞 E) E) = c • (s : n → AdeleQuotient (𝓞 E) E) :=
  (rfl)

/-- `T` is an `𝓞_E`-module. -/
instance instModuleDualTorsion : Module (𝓞 E) D.dualTorsion :=
  D.dualTorsion.subtype_injective.module (𝓞 E) D.dualTorsion.subtype D.coe_smul_dualTorsion

instance : Finite D.dualTorsion :=
  Nat.finite_of_card_ne_zero D.odd_natCard_dualTorsion.pos.ne'

/-- The classes of `T_n` killed by the level `𝔑`. -/
def levelTorsion : Submodule (𝓞 E) (n → AdeleQuotient (𝓞 E) E) :=
  Submodule.torsionBy (𝓞 E) _ D.level

@[simp]
theorem mem_levelTorsion_iff {s : n → AdeleQuotient (𝓞 E) E} :
    s ∈ D.levelTorsion ↔ D.level • s = 0 :=
  Submodule.mem_torsionBy_iff _ _

/-- The level `𝔑` kills `T`. -/
theorem dualTorsion_le_levelTorsion : D.dualTorsion ≤ D.levelTorsion.toAddSubgroup :=
  fun s hs ↦ (Submodule.mem_toAddSubgroup _).2 <|
    D.mem_levelTorsion_iff.2 (D.level_smul_eq_zero 0 s (Nat.zero_le _) (by simpa using hs))

/-- The `r`-torsion `T[r]` of `T`. -/
def rTorsion : AddSubgroup (n → AdeleQuotient (𝓞 E) E) :=
  D.dualTorsion ⊓ (Submodule.torsionBy (𝓞 E) _ (D.paddedNorm : 𝓞 E)).toAddSubgroup

@[simp]
theorem mem_rTorsion_iff {s : n → AdeleQuotient (𝓞 E) E} :
    s ∈ D.rTorsion ↔ s ∈ D.dualTorsion ∧ D.paddedNorm • s = 0 := by
  rw [rTorsion, AddSubgroup.mem_inf, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff,
    Nat.cast_smul_eq_nsmul]

/-- `T[r] ⊆ Λ`. -/
theorem rTorsion_le_lagrangian : D.rTorsion ≤ D.lagrangian :=
  fun _ hs ↦ D.mem_lagrangian_of_nsmul_eq_zero _ (D.mem_rTorsion_iff.1 hs).2

/-- `T[r]` is the kernel of multiplication by `r`, as `Λ ⊆ T` contains every class killed by `r`. -/
theorem rTorsion_eq_ker_nsmulAddMonoidHom :
    D.rTorsion = (nsmulAddMonoidHom (α := n → AdeleQuotient (𝓞 E) E) D.paddedNorm).ker :=
  le_antisymm (fun _ hs ↦ (D.mem_rTorsion_iff.1 hs).2) fun _ hs ↦ D.mem_rTorsion_iff.2
    ⟨D.lagrangian_le_dualTorsion (D.mem_lagrangian_of_nsmul_eq_zero _ hs), hs⟩

/-- `r` divides `#T`, since `T[r] ⊆ T` has `r ^ ([E : ℚ] * #n)` elements and `n` is nonempty. -/
theorem paddedNorm_dvd_natCard_dualTorsion : D.paddedNorm ∣ Nat.card D.dualTorsion := by
  have hle : (Submodule.torsionBy ℤ (n → AdeleQuotient (𝓞 E) E)
      (D.paddedNorm : ℤ)).toAddSubgroup ≤ D.dualTorsion := fun s hs ↦
    D.lagrangian_le_dualTorsion <| D.mem_lagrangian_of_nsmul_eq_zero s <| by
      simpa only [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, natCast_zsmul] using hs
  have hcard := AddSubgroup.card_dvd_of_le hle
  have heq : Nat.card (Submodule.torsionBy ℤ (n → AdeleQuotient (𝓞 E) E)
      (D.paddedNorm : ℤ)).toAddSubgroup =
      D.paddedNorm ^ (Module.finrank ℚ E * Fintype.card n) :=
    natCard_torsionBy_pi_adeleQuotient D.paddedNorm
  have : Nonempty n := D.nonempty
  have hpos : Module.finrank ℚ E * Fintype.card n ≠ 0 :=
    mul_ne_zero Module.finrank_pos.ne' Fintype.card_ne_zero
  exact (dvd_pow_self D.paddedNorm hpos).trans (heq ▸ hcard)

/-- The integer `β₁ = #T β - ⌊#T / 2⌋` of `E`. As `#T` is odd, `conj β₁ = 1 - β₁`
(`TauCeti.PELData.conj_rescaledBeta`), like `β`. -/
def rescaledBeta : 𝓞 E :=
  Nat.card D.dualTorsion • D.beta - (Nat.card D.dualTorsion / 2 : ℕ)

theorem rescaledBeta_def :
    D.rescaledBeta = Nat.card D.dualTorsion • D.beta - (Nat.card D.dualTorsion / 2 : ℕ) :=
  (rfl)

/-- `conj β₁ = 1 - β₁`: with `#T = 2 τ + 1`, `β₁ = (2 τ + 1) β - τ`, and `conj β = 1 - β`. -/
theorem conj_rescaledBeta : ringOfIntegersComplexConj E D.rescaledBeta = 1 - D.rescaledBeta := by
  obtain ⟨τ, hτ⟩ := D.odd_natCard_dualTorsion
  have h_half : Nat.card D.dualTorsion / 2 = τ := by omega
  rw [rescaledBeta_def, h_half, hτ, map_sub, map_nsmul, D.conj_beta]
  simp only [map_natCast, nsmul_eq_mul]
  push_cast
  ring

/-- The element `ξ` of PEL data is purely imaginary: `conj ξ = -ξ`, as `φ₀(ξ)` has real part
`0`. -/
theorem star_xi : star D.xi = -D.xi := by
  refine (φ₀ : E →+* ℂ).injective ?_
  rw [star_eq_complexConj, complexEmbedding_complexConj, map_neg]
  exact Complex.ext (by simp [D.re_xi φ₀]) (by simp)

/-- Away from the base embedding, the embeddings of `Φ` take `conj β` to `φ₀(β)`: the conjugate
form of `TauCeti.PELData.map_beta`. -/
theorem map_star_beta {φ : Φ} (hφ : φ ≠ φ₀) :
    (φ : E →+* ℂ) (star (D.beta : E)) = (φ₀ : E →+* ℂ) (D.beta : E) := by
  rw [complexEmbedding_star, D.map_beta φ hφ, ← star_eq_ringOfIntegersComplexConj,
    coe_star_ringOfIntegers, ← complexEmbedding_star, star_star]

/-- The image of `ξ` in the finite adeles is skew-adjoint, so the pairing `ψ_f(ξ zᴴ y)` of PEL
data is alternating. -/
theorem algebraMap_xi_mem_skewAdjoint : algebraMap E 𝔸ᶠ[E] D.xi ∈ skewAdjoint 𝔸ᶠ[E] := by
  rw [skewAdjoint.mem_iff, ← algebraMap_star_comm, D.star_xi, map_neg]

open GlobalNumberFields in
/-- `ψ_f (ξ wᴴ v) = 1` for integral vectors `w` and `v`. -/
theorem finiteAdeleAddChar_xi_mul_dotProduct_eq_one {w v : n → 𝔸ᶠ[E]}
    (hw : ∀ k, w k ∈ integralAdeles (𝓞 E) E) (hv : ∀ k, v k ∈ integralAdeles (𝓞 E) E) :
    finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi * (star w ⬝ᵥ v)) = 1 := by
  refine (D.mem_dualTorsion_iff v).1 ?_ w hw
  convert D.dualTorsion.zero_mem
  ext k
  exact (Submodule.Quotient.mk_eq_zero _).2 (hv k)

open GlobalNumberFields in
/-- **Changing representatives in the pairing.** For an integral `u`, vectors `y`, `z` with
`m • y` and `m • z` integral, and integral `p`, `q`, the value `ψ_f (u m ξ zᴴ y)` does not change
when `y` and `z` are replaced by `y + p` and `z + q`. -/
theorem finiteAdeleAddChar_mul_xi_dotProduct_add {u : 𝔸ᶠ[E]} (hu : u ∈ integralAdeles (𝓞 E) E)
    (m : ℕ) {y z p q : n → 𝔸ᶠ[E]} (hy : ∀ k, m • y k ∈ integralAdeles (𝓞 E) E)
    (hz : ∀ k, m • z k ∈ integralAdeles (𝓞 E) E) (hp : ∀ k, p k ∈ integralAdeles (𝓞 E) E)
    (hq : ∀ k, q k ∈ integralAdeles (𝓞 E) E) :
    finiteAdeleAddChar E (u * (m * (algebraMap E 𝔸ᶠ[E] D.xi * (star (z + q) ⬝ᵥ (y + p))))) =
      finiteAdeleAddChar E (u * (m * (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ y)))) := by
  have key : u * (m * (algebraMap E 𝔸ᶠ[E] D.xi * (star (z + q) ⬝ᵥ (y + p)))) =
      u * (m * (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ y))) +
        algebraMap E 𝔸ᶠ[E] D.xi * (star (m • z) ⬝ᵥ u • p) +
        algebraMap E 𝔸ᶠ[E] D.xi * (star q ⬝ᵥ u • (m • y)) +
        algebraMap E 𝔸ᶠ[E] D.xi * (star q ⬝ᵥ (m • u) • p) := by
    simp only [star_add, star_nsmul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    simp only [nsmul_eq_mul]
    ring
  have hint {u' : 𝔸ᶠ[E]} (hu' : u' ∈ integralAdeles (𝓞 E) E) {w v : n → 𝔸ᶠ[E]}
      (hw : ∀ k, w k ∈ integralAdeles (𝓞 E) E) (hv : ∀ k, v k ∈ integralAdeles (𝓞 E) E) :
      finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi * (star w ⬝ᵥ u' • v)) = 1 :=
    D.finiteAdeleAddChar_xi_mul_dotProduct_eq_one hw fun k ↦ mul_mem hu' (hv k)
  rw [key]
  simp only [AddChar.map_add_eq_mul, hint hu (w := m • z) hz hp, hint hu (v := m • y) hq hy,
    hint (nsmul_mem hu m) hq hp, mul_one]

/-! ### Good ideals -/

/-- PEL data `D` are **good** at an ideal `w` of `𝓞_E` if neither `r` nor `#T` lies in `w`, and
there are a prime number `p ∈ w` and `b ∈ ℤ` with `β - b ∈ w`, `β - b` and `conj β - b` coprime,
`(𝔑) + w (p, conj β - b) = 𝓞_E`, and some nonzero prime `v ≠ w` of `𝓞_E` containing `p` and
`β - b`. -/
structure IsGoodAt (w : Ideal (𝓞 E)) : Prop where
  /-- `r ∉ w`. -/
  paddedNorm_notMem : (D.paddedNorm : 𝓞 E) ∉ w
  /-- `#T ∉ w`. -/
  natCard_dualTorsion_notMem : (Nat.card D.dualTorsion : 𝓞 E) ∉ w
  /-- The prime number `p` and the integer `b`. -/
  exists_prime : ∃ (p : ℕ) (b : ℤ), p.Prime ∧ (p : 𝓞 E) ∈ w ∧ D.beta - b ∈ w ∧
    IsCoprime (D.beta - b) (ringOfIntegersComplexConj E D.beta - b) ∧
    Ideal.span {D.level} ⊔ w * Ideal.span {(p : 𝓞 E), ringOfIntegersComplexConj E D.beta - b} =
      ⊤ ∧
    ∃ v : HeightOneSpectrum (𝓞 E), v.asIdeal ≠ w ∧ (p : 𝓞 E) ∈ v.asIdeal ∧ D.beta - b ∈ v.asIdeal

variable {D}

/-- An ideal at which `D` is good is proper. -/
theorem IsGoodAt.ne_top {w : Ideal (𝓞 E)} (h : D.IsGoodAt w) : w ≠ ⊤ :=
  fun hw ↦ h.paddedNorm_notMem (hw ▸ Submodule.mem_top)

/-- The level does not lie in an ideal at which `D` is good. -/
theorem IsGoodAt.level_notMem {w : Ideal (𝓞 E)} (h : D.IsGoodAt w) : D.level ∉ w := by
  -- otherwise `(𝔑) + w (p, conj β - b) ⊆ w`, which is a proper ideal
  intro hl
  obtain ⟨p, b, -, -, -, -, htop, -⟩ := h.exists_prime
  refine h.ne_top (top_le_iff.1 (htop ▸ sup_le ?_ Ideal.mul_le_left))
  exact (Ideal.span_singleton_le_iff_mem w).2 hl

/-- An ideal at which `D` is good is nonzero: it contains a prime number. -/
theorem IsGoodAt.ne_bot {w : Ideal (𝓞 E)} (h : D.IsGoodAt w) : w ≠ ⊥ := by
  obtain ⟨p, b, hp, hpw, -⟩ := h.exists_prime
  rintro rfl
  exact hp.ne_zero (by simpa using hpw)

/-- **Goodness at the kernel of a map to a nontrivial ring.** Let `ρ : 𝓞_E → k` be a map to a
nontrivial ring whose kernel is good for `D`. Then the characteristic `p` of `k` is prime, and for
some `b ∈ ℤ` the element `β - b` lies in the kernel, `β - b` and `conj β - b` are coprime, and
`(𝔑) + ker ρ · (p, conj β - b) = 𝓞_E`. -/
theorem IsGoodAt.prime_ringChar_and_exists_isCoprime {k : Type*} [CommRing k] [Nontrivial k]
    {ρ : 𝓞 E →+* k} (h : D.IsGoodAt (RingHom.ker ρ)) :
    (ringChar k).Prime ∧ ∃ b : ℤ, ρ (D.beta - b) = 0 ∧
      IsCoprime (D.beta - b) (ringOfIntegersComplexConj E D.beta - b) ∧
      Ideal.span {D.level} ⊔ RingHom.ker ρ *
        Ideal.span {((ringChar k : ℕ) : 𝓞 E), ringOfIntegersComplexConj E D.beta - b} = ⊤ := by
  obtain ⟨p, b, hp, hpw, hβ, h_coprime, h_level, -⟩ := h.exists_prime
  obtain rfl : ringChar k = p := CharP.ringChar_of_prime_eq_zero hp (by simpa using hpw)
  exact ⟨hp, b, hβ, h_coprime, h_level⟩

variable (D) in
/-- PEL data `D` are **good over** a subring `R` of `E` containing `𝓞_E` (an `𝓞_E`-subalgebra) if
they are good at the contraction to `𝓞_E` of every maximal ideal of `R`. -/
def IsGoodOver (R : Subalgebra (𝓞 E) E) : Prop :=
  ∀ m : Ideal R, m.IsMaximal → D.IsGoodAt (m.comap (algebraMap (𝓞 E) R))

theorem isGoodOver_iff {R : Subalgebra (𝓞 E) E} :
    D.IsGoodOver R ↔ ∀ m : Ideal R, m.IsMaximal → D.IsGoodAt (m.comap (algebraMap (𝓞 E) R)) :=
  Iff.rfl

/-- If `D` is good over `R`, every element of `𝓞_E` that lies in no ideal at which `D` is good
is a unit of `R`. -/
theorem IsGoodOver.isUnit_of_forall_notMem {R : Subalgebra (𝓞 E) E} (h : D.IsGoodOver R)
    {x : 𝓞 E} (hx : ∀ w : Ideal (𝓞 E), D.IsGoodAt w → x ∉ w) : IsUnit (algebraMap (𝓞 E) R x) := by
  by_contra hu
  obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hu
  exact hx _ (h m hm) hxm

/-- If `D` is good over `R`, the level `𝔑` is a unit of `R`. -/
theorem IsGoodOver.isUnit_level {R : Subalgebra (𝓞 E) E} (h : D.IsGoodOver R) :
    IsUnit (algebraMap (𝓞 E) R D.level) :=
  h.isUnit_of_forall_notMem fun _ hw ↦ hw.level_notMem

/-- If `D` is good over `R`, then `r` is a unit of `R`. -/
theorem IsGoodOver.isUnit_paddedNorm {R : Subalgebra (𝓞 E) E} (h : D.IsGoodOver R) :
    IsUnit (D.paddedNorm : R) := by
  simpa using h.isUnit_of_forall_notMem fun _ hw ↦ hw.paddedNorm_notMem

/-- If `D` is good over `R`, then `#T` is a unit of `R`. -/
theorem IsGoodOver.isUnit_natCard_dualTorsion {R : Subalgebra (𝓞 E) E} (h : D.IsGoodOver R) :
    IsUnit (Nat.card D.dualTorsion : R) := by
  simpa using h.isUnit_of_forall_notMem fun _ hw ↦ hw.natCard_dualTorsion_notMem

end PELData

/-! ### Existence from a skew element -/

section Existence

variable {n : Type v} [Fintype n]

/-- The pairing `(z, y) ↦ ψ_f(a zᴴ y)` on `𝔸_fⁿ`, with values in the circle written additively. -/
private def xiPairing (a : 𝔸ᶠ[E]) : (n → 𝔸ᶠ[E]) →+ (n → 𝔸ᶠ[E]) →+ Additive Circle :=
  AddMonoidHom.mk'
    (fun z ↦ AddMonoidHom.mk' (fun y ↦ .ofMul (finiteAdeleAddChar E (a * (star z ⬝ᵥ y))))
      fun y y' ↦ by rw [dotProduct_add, mul_add, AddChar.map_add_eq_mul, ofMul_mul])
    fun z z' ↦ by
      ext y
      simp [star_add, add_dotProduct, mul_add, AddChar.map_add_eq_mul, ofMul_mul]

private theorem xiPairing_eq_zero_iff (a : 𝔸ᶠ[E]) (z y : n → 𝔸ᶠ[E]) :
    xiPairing a z y = 0 ↔ finiteAdeleAddChar E (a * (star z ⬝ᵥ y)) = 1 :=
  ofMul_eq_zero

omit [IsCMField E] in
private theorem algebraMap_natCast_sq_mul (r : ℕ) (ξ : E) (u : 𝔸ᶠ[E]) :
    algebraMap E 𝔸ᶠ[E] (r ^ 2 * ξ) * u = algebraMap E 𝔸ᶠ[E] ξ * ((r ^ 2 : ℕ) * u) := by
  rw [map_mul, map_pow, map_natCast]
  push_cast
  ring

/-- **The Lagrangian of PEL data.** Let `conj ξ = -ξ` with `ξ` in the inverse different. For the
pairing `ψ_f(r² ξ zᴴ y)` some subgroup `Λ ⊆ T_n` is its own annihilator and contains every class
killed by `r`: the classes killed by `r` are isotropic, as `r y` and `r z` are integral, and the
pairing is alternating. -/
private theorem exists_lagrangian {ξ : E} (hξ : complexConj E ξ = -ξ)
    (hξ_int : ∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] ξ * u) = 1)
    (r : ℕ) :
    ∃ Λ : AddSubgroup (n → AdeleQuotient (𝓞 E) E),
      (∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ Λ ↔ ∀ z : n → 𝔸ᶠ[E],
        Submodule.Quotient.mk ∘ z ∈ Λ →
          finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (r ^ 2 * ξ) * (star z ⬝ᵥ y)) = 1) ∧
      ∀ s : n → AdeleQuotient (𝓞 E) E, r • s = 0 → s ∈ Λ := by
  set S : Set (n → 𝔸ᶠ[E]) := {x | ∀ k, r • x k ∈ integralAdeles (𝓞 E) E}
  have hiso : ∀ x ∈ S, ∀ y ∈ S, xiPairing (algebraMap E 𝔸ᶠ[E] (r ^ 2 * ξ)) x y = 0 := by
    intro x hx y hy
    have h : ((r ^ 2 : ℕ) : 𝔸ᶠ[E]) * (star x ⬝ᵥ y) = star (r • x) ⬝ᵥ r • y := by
      rw [star_nsmul, smul_dotProduct, dotProduct_smul, smul_smul, nsmul_eq_mul, sq]
    rw [xiPairing_eq_zero_iff, algebraMap_natCast_sq_mul, h]
    exact hξ_int _ (dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 hx) hy)
  have halt (x : n → 𝔸ᶠ[E]) : xiPairing (algebraMap E 𝔸ᶠ[E] (r ^ 2 * ξ)) x x = 0 := by
    -- `r² ξ xᴴ x` is skew-adjoint, as `conj (r² ξ) = -r² ξ`, and `ψ_f` is trivial on it
    have hc : complexConj E (r ^ 2 * ξ) = -(r ^ 2 * ξ) := by simp [hξ]
    refine (xiPairing_eq_zero_iff _ x x).mpr
      (finiteAdeleAddChar_eq_one_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr ?_))
    rw [star_mul, ← star_dotProduct, ← FiniteAdeleRing.algebraMap_complexConj, hc, map_neg, mul_neg,
      mul_comm]
  obtain ⟨H, hSH, hH⟩ :=
    AddMonoidHom.exists_subset_addSubgroup_mem_iff_forall_apply_eq_zero _ halt hiso
  obtain ⟨Λ, hΛ⟩ := exists_addSubgroup_mk_comp_mem_iff H fun z hz ↦ hSH fun k ↦ nsmul_mem (hz k) r
  refine ⟨Λ, fun y ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hΛ, hH]
    simp only [hΛ, xiPairing_eq_zero_iff]
  · -- a class `[y]` killed by `r` has `r y` integral
    obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
    have hy : (Submodule.Quotient.mk ∘ (r • y) : n → AdeleQuotient (𝓞 E) E) = 0 := by
      rw [← hs]
      ext k
      -- `mkQ` evaluates to `Submodule.Quotient.mk`, coordinatewise
      exact map_nsmul (Submodule.mkQ _) r (y k)
    exact (hΛ y).mpr (hSH (mk_comp_eq_zero_iff.mp hy))

/-- **The dual torsion group of PEL data.** Let `ξ ∈ E` lie in the inverse different `𝔇⁻¹`, and
let `κ = m ξ` with `m` in the different `𝔇`. Then the classes `[y] ∈ T_n` with
`ψ_f(r² ξ zᴴ y) = 1` for all integral `z` form a subgroup, killed by `r² κ`: pairing `y` with the
integral vectors supported at one index shows that `r² ξ y` lies in `(𝔇⁻¹ Ô)ⁿ`. -/
private theorem exists_dualTorsion {ξ : E}
    (hξ_int : ∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] ξ * u) = 1)
    {m κ : 𝓞 E} (hm : m ∈ differentIdeal ℤ (𝓞 E))
    (hκ : algebraMap (𝓞 E) E κ = algebraMap (𝓞 E) E m * ξ) (r : ℕ) :
    ∃ T : AddSubgroup (n → AdeleQuotient (𝓞 E) E),
      (∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ T ↔ ∀ z : n → 𝔸ᶠ[E],
        (∀ k, z k ∈ integralAdeles (𝓞 E) E) →
          finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (r ^ 2 * ξ) * (star z ⬝ᵥ y)) = 1) ∧
      ∀ s ∈ T, (κ * (r ^ 2 : ℕ)) • s = 0 := by
  classical
  set a := algebraMap E 𝔸ᶠ[E] (r ^ 2 * ξ)
  have ha (u : 𝔸ᶠ[E]) (hu : u ∈ integralAdeles (𝓞 E) E) : finiteAdeleAddChar E (a * u) = 1 := by
    rw [algebraMap_natCast_sq_mul]
    exact hξ_int _ (mul_mem (natCast_mem _ (r ^ 2)) hu)
  have hκ' : algebraMap (𝓞 E) 𝔸ᶠ[E] (κ * (r ^ 2 : ℕ)) = algebraMap (𝓞 E) 𝔸ᶠ[E] m * a := by
    rw [IsScalarTower.algebraMap_apply (𝓞 E) E 𝔸ᶠ[E],
      IsScalarTower.algebraMap_apply (𝓞 E) E 𝔸ᶠ[E] m, ← map_mul]
    congr 1
    rw [map_mul, hκ, map_natCast]
    push_cast
    ring
  set T₀ : AddSubgroup (n → 𝔸ᶠ[E]) :=
    ⨅ (z : n → 𝔸ᶠ[E]) (_ : ∀ k, z k ∈ integralAdeles (𝓞 E) E), (xiPairing a z).ker
  have hmem (y : n → 𝔸ᶠ[E]) : y ∈ T₀ ↔ ∀ z : n → 𝔸ᶠ[E],
      (∀ k, z k ∈ integralAdeles (𝓞 E) E) → finiteAdeleAddChar E (a * (star z ⬝ᵥ y)) = 1 := by
    simp only [T₀, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, xiPairing_eq_zero_iff]
  have hint (w : n → 𝔸ᶠ[E]) (hw : ∀ k, w k ∈ integralAdeles (𝓞 E) E) : w ∈ T₀ :=
    (hmem w).mpr fun z hz ↦ ha _ (dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 hz) hw)
  obtain ⟨T, hT⟩ := exists_addSubgroup_mk_comp_mem_iff T₀ hint
  refine ⟨T, fun y ↦ (hT y).trans (hmem y), fun s hs ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
  have hy := (hT y).mp hs
  -- pairing `y` with the integral vectors `star u` at one index shows `a y_k ∈ 𝔇⁻¹ Ô`
  refine funext fun k ↦ (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have hk : ∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E (a * y k * u) = 1 := by
    intro u hu
    have h := (hmem y).mp hy (Pi.single k (star u)) fun l ↦ by
      rcases eq_or_ne l k with rfl | hl
      · simpa using star_mem_integralAdeles_iff.mpr hu
      · simp [hl]
    rwa [← Pi.single_star, star_star, single_dotProduct, mul_comm u, ← mul_assoc] at h
  have h := algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal hk hm
  rwa [← mul_assoc, ← hκ', ← Algebra.smul_def] at h

/-- **PEL data from a skew element.** Let `β ∈ 𝓞_E` with `conj β = 1 - β` and
`φ(β) = φ₀(conj β)` for `φ ∈ Φ` other than `φ₀`. Let `ξ ∈ E` lie in the inverse different, with
`conj ξ = -ξ` and `Im φ(ξ) > 0` for every `φ ∈ Φ`, and let `κ = m ξ` with `m` in the different,
of odd norm `N(κ)`. Let `r` be odd and a padded norm of `1` and of `β`. Then there is `N > 0`
whose prime factors divide `r N(κ)` such that every level `𝔑 ≠ 0` divisible by `N` carries PEL
data of rank `#n` with this `β`, the element `r² ξ` and the padded norm `r`, for which `#T`
divides `N(r² κ) ^ #n = (N(κ) (r²) ^ [E : ℚ]) ^ #n`.

The group `T` of the data is the dual of the integral vectors for `ψ_f(r² ξ zᴴ y)`, and it is
killed by `r² κ`, so `#T` divides the odd number `N(r² κ) ^ #n`. The Lagrangian `Λ` is a subgroup
through the classes killed by `r` that is its own annihilator, `i` is a degree bound for `T`, and
`N = r ^ i #T`. -/
theorem exists_forall_dvd_exists_pelData {Φ : CMType E} {φ₀ : Φ} (n : Type v) [Fintype n]
    [Nonempty n] {β : 𝓞 E} (hβ : ringOfIntegersComplexConj E β = 1 - β)
    (hβΦ : ∀ φ : Φ, φ ≠ φ₀ →
      (φ : E →+* ℂ) β = (φ₀ : E →+* ℂ) (ringOfIntegersComplexConj E β)) {ξ : E}
    (hξ : complexConj E ξ = -ξ) (hξΦ : ∀ φ : Φ, 0 < ((φ : E →+* ℂ) ξ).im)
    (hξ_int : ∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] ξ * u) = 1)
    {m κ : 𝓞 E} (hm : m ∈ differentIdeal ℤ (𝓞 E))
    (hκ : algebraMap (𝓞 E) E κ = algebraMap (𝓞 E) E m * ξ)
    (hκ_odd : Odd (Ideal.absNorm (Ideal.span {κ}))) {r : ℕ} (hr_odd : Odd r)
    (hr_one : HasPadding E r 1) (hr_beta : HasPadding E r β) :
    ∃ N : ℕ, 0 < N ∧ N.primeFactors ⊆ (r * Ideal.absNorm (Ideal.span {κ})).primeFactors ∧
      ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → (N : 𝓞 E) ∣ 𝔑 → ∃ D : PELData E Φ φ₀ n,
        D.beta = β ∧ D.level = 𝔑 ∧ D.xi = r ^ 2 * ξ ∧ D.paddedNorm = r ∧
          Nat.card D.dualTorsion ∣ (Ideal.absNorm (Ideal.span {κ}) *
            (r ^ 2) ^ Module.finrank ℤ (𝓞 E)) ^ Fintype.card n := by
  have hr : 3 ≤ r := hr_one.three_le
  have hβφ₀ : (φ₀ : E →+* ℂ) (ringOfIntegersComplexConj E β) ≠ (φ₀ : E →+* ℂ) β := fun heq ↦
    ringOfIntegersComplexConj_ne_self_of_eq_one_sub hβ
      (FaithfulSMul.algebraMap_injective (𝓞 E) E ((φ₀ : E →+* ℂ).injective heq))
  obtain ⟨T, hT, hTκ⟩ := exists_dualTorsion (n := n) hξ_int hm hκ r
  obtain ⟨Λ, hΛ, hΛr⟩ := exists_lagrangian (n := n) hξ hξ_int r
  -- `T` is killed by `r² κ`, so `#T` divides `N(r² κ) ^ #n`
  have hcard : Nat.card T ∣ (Ideal.absNorm (Ideal.span {κ}) *
      (r ^ 2) ^ Module.finrank ℤ (𝓞 E)) ^ Fintype.card n := by
    rw [← Ideal.absNorm_span_natCast, ← map_mul, Ideal.span_singleton_mul_span_singleton]
    exact natCard_dvd_absNorm_pow_of_forall_smul_eq_zero hTκ
  have hodd : Odd (Nat.card T) := ((hκ_odd.mul (hr_odd.pow.pow)).pow).of_dvd_nat hcard
  have : Finite T := Nat.finite_of_card_ne_zero hodd.pos.ne'
  obtain ⟨j, hj⟩ := (eventually_isDegreeBound (σ := T) r (T.thetaRank r)).exists
  -- each embedding scales `r² ξ` by the real number `r²`
  have hφ (φ : Φ) : (φ : E →+* ℂ) (r ^ 2 * ξ) = ((r ^ 2 : ℝ) : ℂ) * (φ : E →+* ℂ) ξ := by
    simp
  refine ⟨r ^ j * Nat.card T, Nat.mul_pos (pow_pos (by omega) j) hodd.pos, ?_,
    fun 𝔑 h𝔑 hN ↦ ⟨
      { beta := β, level := 𝔑, xi := r ^ 2 * ξ, paddedNorm := r, exponentBound := j
        dualTorsion := T, lagrangian := Λ, conj_beta := hβ, level_ne_zero := h𝔑
        re_xi := fun φ ↦ ?_, im_xi_pos := fun φ ↦ ?_, nonempty := inferInstance
        three_le_paddedNorm := hr, mem_dualTorsion_iff := hT, odd_natCard_dualTorsion := hodd
        mem_lagrangian_iff := hΛ, mem_lagrangian_of_nsmul_eq_zero := hΛr, isDegreeBound := hj
        level_smul_eq_zero := fun l y hl hy ↦ ?_, hasPadding_one := hr_one
        hasPadding_beta := hr_beta, map_beta := hβΦ, map_conj_beta_ne := hβφ₀ },
      rfl, rfl, rfl, rfl, hcard⟩⟩
  · -- the prime factors of `r ^ j #T` divide `r` or `N(r² κ)`
    intro p hp
    obtain ⟨hp, hpN, -⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, (Nat.mul_pos (by omega) hκ_odd.pos).ne'⟩
    rcases hp.dvd_mul.mp hpN with h | h
    · exact (hp.dvd_of_dvd_pow h).mul_right _
    rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow (h.trans hcard)) with h | h
    · exact h.mul_left _
    · exact (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h)).mul_right _
  · rw [hφ, Complex.re_ofReal_mul, re_complexEmbedding_eq_zero_of_complexConj_eq_neg hξ,
      mul_zero]
  · rw [hφ, Complex.im_ofReal_mul]
    exact mul_pos (by positivity) (hξΦ φ)
  · -- `#T` kills `r ^ l y ∈ T`, so `r ^ j #T` kills `y`, and it divides `𝔑`
    obtain ⟨c, rfl⟩ := hN
    have h1 : Nat.card T • r ^ l • y = 0 := by
      have h0 := card_nsmul_eq_zero' (x := (⟨_, hy⟩ : T))
      simpa only [Subtype.ext_iff, AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h0
    have h2 : ((r ^ j * Nat.card T : ℕ) : 𝓞 E) • y = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← pow_sub_mul_pow r hl, mul_assoc, mul_comm (r ^ l), mul_smul,
        mul_smul, h1, smul_zero]
    rw [mul_comm, mul_smul, h2, smul_zero]

end Existence

end TauCeti
