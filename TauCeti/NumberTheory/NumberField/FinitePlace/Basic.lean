/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Hom.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Finite places of number fields

This file records general facts about the finite places of a number field.

The nonzero values of a finite place are exactly the integer powers of its prime norm
(`apply_eq_absNorm_zpow`, `exists_ne_zero_apply_eq_absNorm_zpow`), using Mathlib's
`HeightOneSpectrum.valuation_surjective` for attainment. Hence an element of the completion of norm
greater than `1` has norm at least the prime norm (`FinitePlace.absNorm_le_norm_of_one_lt_norm`).

The valuation dictionary `FinitePlace.mk_apply_le_one_iff` and
`FinitePlace.mk_apply_eq_one_iff` compares the finite-place absolute value with the adic valuation.
These comparisons follow Ralf Stephan's `ArithmeticHeights/SUnit.lean` in
`rwst/Subspace-Theorems` at `e443c2479e19f7665b31d8e94e2317c8ced1ca06` (Apache 2.0).
`FinitePlace.mk_apply_le_one_iff_algebraMap_mem` reads integrality in the adic completion instead,
and `FinitePlace.exists_apply_eq_one_forall_mul_mem_range` clears denominators of a finite
`v`-integral tuple by a single algebraic integer of `v`-adic absolute value `1`.

The file also records that a number field has infinitely many finite places: contraction
`HeightOneSpectrum (𝓞 K) → HeightOneSpectrum ℤ` is surjective and `HeightOneSpectrum ℤ` corresponds
to the rational primes. Recording `Infinite` instances for `HeightOneSpectrum (𝓞 K)` (for any
characteristic-zero field `K`) and `FinitePlace K`—and hence `Nonempty`—lets local-global arguments
pick a finite place with `Classical.arbitrary` (or `Finset.exists_notMem` outside a finite
exceptional set) whenever an invariant that is the same at every place must be read off at one
place.

The residue field at a finite place has nonzero cardinality,
`IsDedekindDomain.HeightOneSpectrum.natCard_quotient_ne_zero`, read off from Mathlib's
`Ideal.one_lt_absNorm`.

When `K` contains a primitive `n`-th root of unity, the algebra map to the completion induces
`IsDedekindDomain.HeightOneSpectrum.adicCompletionRootsOfUnityEquiv`, identifying the `n`-th
roots of unity of `K` with those of the completion.

Two finite places are equal exactly when their absolute values are equivalent,
`NumberField.FinitePlace.eq_iff_isEquiv`, and the absolute value of a finite place is nontrivial,
`NumberField.FinitePlace.isNontrivial`, as Mathlib has for infinite places. For a prime `w` of a
finite extension over a prime `v`, Mathlib's
`equivHeightOneSpectrum_symm_apply_algebraMap` shows that on the base, the finite place of `w` is
the `e * f`-th power of that of `v`.

`NumberField.HeightOneSpectrum.log_adicAbv` reads the logarithm of the `v`-adic absolute value
as minus the `v`-adic order times `log N(v)`, the form in which valuations enter height estimates.

`NumberField.FinitePlace.finprod_comp_mk` reindexes a product over the finite places by the
height one primes of the ring of integers, and `NumberField.FinitePlace.mk_injective` records that
distinct primes give distinct places, so that a finite product over primes is one over places.

Finally, `NumberField.FinitePlace.hasFiniteMulSupport_iSup` records that the maximum of the
finite-place absolute values of the coordinates of a nonzero finite tuple is `1` at all but
finitely many finite places, and `NumberField.FinitePlace.hasFiniteMulSupport_max_one` and
`NumberField.FinitePlace.hasFiniteMulSupport_min_one` record the same for the absolute value of an
element truncated from below or above at `1`.

An algebraic integer is at most `1` at every finite place, `NumberField.FinitePlace.apply_le_one`,
and `NumberField.FinitePlace.exists_ne_zero_forall_apply_le` produces a nonzero algebraic integer
which is as small as prescribed at finitely many finite places. Its form
`NumberField.FinitePlace.exists_ne_zero_forall_mul_apply_le` clears prescribed bounds `R v` at
those places: `v d * R v ≤ 1`. When a finite place `u` lies outside that finite set,
`NumberField.FinitePlace.exists_apply_eq_one_forall_apply_le` and
`NumberField.FinitePlace.exists_apply_eq_one_forall_mul_apply_le` choose `d` to have `u d = 1` as
well. These follow Ralf Stephan's `DiophantineApproximation/FinitePlaceValues.lean` in
`rwst/Subspace-Theorems`, snapshot `c26d909dc48cf7fe` (Apache 2.0). Globally,
`NumberField.FinitePlace.exists_ne_zero_smul_apply_le_one` scales any finite tuple over `K` by a
nonzero scalar so that its coordinates are at most `1` at every finite place simultaneously.

When an embedding `σ` of `K` into a normed division ring satisfies `w(z) ^ ρ ≤ ‖σ z‖` for a
finite place `w`, `NumberField.FinitePlace.pos_of_forall_rpow_le_norm` shows that `ρ > 0`, and
`NumberField.FinitePlace.neg_mul_le_log_norm_of_neg_log_le` turns a bound `-log w(D y) ≤ B` from
Liouville's inequality into the lower bound `-ρ B ≤ log ‖σ y‖`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

variable {K : Type*} [Field K]

/-- The ring of integers of a field of characteristic zero has infinitely many height-one primes:
every rational prime lies under one. -/
instance [CharZero K] : Infinite (HeightOneSpectrum (𝓞 K)) :=
  Infinite.of_surjective (HeightOneSpectrum.under ℤ) (HeightOneSpectrum.under_surjective ℤ (𝓞 K))

/-- A number field has infinitely many finite places. -/
instance [NumberField K] : Infinite (FinitePlace K) :=
  Infinite.of_surjective (FinitePlace.equivHeightOneSpectrum (K := K))
    (FinitePlace.equivHeightOneSpectrum (K := K)).surjective

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

/-- The residue field at a finite place `w` of a number field is finite and nonempty: its
cardinality `N(w)` is nonzero, as it exceeds `1`
(`Ideal.one_lt_absNorm`). -/
theorem natCard_quotient_ne_zero {K : Type*} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) : Nat.card (𝓞 K ⧸ w.asIdeal) ≠ 0 := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  exact Nat.ne_zero_of_lt (Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top)

/-- The square root of the residue cardinality of a finite place is nonzero. -/
theorem sqrt_natCard_quotient_ne_zero {K : Type*} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) : (Real.sqrt (Nat.card (𝓞 K ⧸ w.asIdeal)) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero w.natCard_quotient_ne_zero)))

/-- The residue cardinality of a finite place is the square of its square root. -/
theorem natCard_quotient_eq_sqrt_sq {K : Type*} [Field K]
    (w : HeightOneSpectrum (𝓞 K)) :
    (Nat.card (𝓞 K ⧸ w.asIdeal) : ℂ) = (Real.sqrt (Nat.card (𝓞 K ⧸ w.asIdeal)) : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
  (v : HeightOneSpectrum (𝓞 K))

/-- The algebra map identifies the `n`-th roots of unity of `K` with those of its completion. -/
def adicCompletionRootsOfUnityEquiv : rootsOfUnity n K ≃* rootsOfUnity n (v.adicCompletion K) :=
  rootsOfUnityEquivOfPrimitiveRoots (algebraMap K (v.adicCompletion K)).injective
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty K n)

/-- The forward map of the completion equivalence is the algebra map restricted to roots of
unity. -/
@[simp]
theorem adicCompletionRootsOfUnityEquiv_apply (ζ : rootsOfUnity n K) :
    v.adicCompletionRootsOfUnityEquiv ζ =
      restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ :=
  Subtype.ext (Units.ext (val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe _ _ ζ))

/-- The inverse of the completion equivalence sends a root of unity to its preimage under the
algebra map. -/
@[simp]
theorem restrictRootsOfUnity_adicCompletionRootsOfUnityEquiv_symm_apply
    (ζ : rootsOfUnity n (v.adicCompletion K)) :
    restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n
      (v.adicCompletionRootsOfUnityEquiv.symm ζ) = ζ := by
  rw [← v.adicCompletionRootsOfUnityEquiv_apply, MulEquiv.apply_symm_apply]

/-- A primitive root of unity in a number field remains primitive in a finite completion. -/
instance hasEnoughRootsOfUnity_adicCompletion : HasEnoughRootsOfUnity (v.adicCompletion K) n :=
  (v.adicCompletionRootsOfUnityEquiv (n := n)).hasEnoughRootsOfUnity

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.FinitePlace

/-- The norm of a nonzero element of the `v`-adic completion is the norm of `v` raised to the
logarithm of its valuation. In particular a uniformizer, of valuation `exp (-1)`, has norm
`N(v)⁻¹`. -/
theorem norm_adicCompletion_eq_absNorm_zpow {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) {x : v.adicCompletion K} (hx : x ≠ 0) :
    ‖x‖ = (v.asIdeal.absNorm : ℝ) ^ WithZero.log (Valued.v x) := by
  rw [norm_def, WithZeroMulInt.toNNReal_neg_apply _ ((Valued.v).ne_zero_iff.mpr hx),
    NNReal.coe_zpow, NNReal.coe_natCast]

variable {K : Type*} [Field K] [NumberField K]

/-- The product of powers of the prime norms over a finite set of finite places is positive. -/
theorem prod_absNorm_pow_pos (S : Finset (FinitePlace K)) (n : ℕ) :
    0 < ∏ v ∈ S, (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ n :=
  Finset.prod_pos fun v _ ↦ pow_pos (by
    exact_mod_cast (Ideal.one_lt_absNorm v.maximalIdeal.ne_bot v.maximalIdeal.isPrime.ne_top).pos) _

/-- Every nonzero finite-place value is an integer power of the norm of its prime. -/
theorem apply_eq_absNorm_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    v x = (v.maximalIdeal.asIdeal.absNorm : ℝ) ^
      WithZero.log (v.maximalIdeal.valuation K x) := by
  rw [← norm_embedding_eq, norm_embedding, HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ ((v.maximalIdeal.valuation K).ne_zero_iff.mpr hx),
    NNReal.coe_zpow, NNReal.coe_natCast]

/-- An element of the `v`-adic completion of norm greater than `1` has norm at least the norm of
`v`. -/
theorem absNorm_le_norm_of_one_lt_norm (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K}
    (hx : 1 < ‖x‖) : (v.asIdeal.absNorm : ℝ) ≤ ‖x‖ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx.not_ge (by simp)
  have hN : (1 : ℝ) < v.asIdeal.absNorm :=
    mod_cast Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top
  rw [norm_adicCompletion_eq_absNorm_zpow v hx0] at hx ⊢
  simpa using zpow_le_zpow_right₀ hN.le (Int.add_one_le_iff.2 ((one_lt_zpow_iff_right₀ hN).1 hx))

/-- Every integer power of the prime norm occurs as a nonzero finite-place value. -/
theorem exists_ne_zero_apply_eq_absNorm_zpow (v : FinitePlace K) (n : ℤ) :
    ∃ x : K, x ≠ 0 ∧ v x = (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ n := by
  obtain ⟨x, hx⟩ := v.maximalIdeal.valuation_surjective K (WithZero.exp n)
  have hx0 : x ≠ 0 := (v.maximalIdeal.valuation K).ne_zero_iff.mp (by
    rw [hx]
    exact WithZero.exp_ne_zero)
  refine ⟨x, hx0, ?_⟩
  rw [v.apply_eq_absNorm_zpow hx0, hx, WithZero.log_exp]

/-- An element is integral at a prime iff its finite-place absolute value is at most one. -/
theorem mk_apply_le_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def]
  norm_cast
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)

/-- An element is integral at a prime iff its finite-place absolute value is at most one, read in
the completion: its image lies in the ring of integers of the adic completion. -/
theorem mk_apply_le_one_iff_algebraMap_mem (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x ≤ 1 ↔ algebraMap K (v.adicCompletion K) x ∈ v.adicCompletionIntegers K := by
  rw [mk_apply_le_one_iff, HeightOneSpectrum.mem_adicCompletionIntegers]
  simp [HeightOneSpectrum.algebraMap_adicCompletion]

/-- An element has valuation one at a prime iff its finite-place absolute value is one. -/
theorem mk_apply_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x = 1 ↔ v.valuation K x = 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def]
  norm_cast
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (HeightOneSpectrum.absNorm_ne_zero_nnreal v)
    (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'

/-- The norm on the adic completion `K_v` of an element of `K` is its absolute value at the finite
place `v`. -/
@[simp]
theorem norm_algebraMap_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    ‖algebraMap K (v.adicCompletion K) x‖ = mk v x := by
  simp [mk_apply, embedding_apply, HeightOneSpectrum.algebraMap_adicCompletion]

/-- The norm on the adic completion `K_v` of an element of `K` is its `v`-adic absolute value. -/
theorem norm_algebraMap_adicCompletion_eq_adicAbv (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    ‖algebraMap K (v.adicCompletion K) x‖ = NumberField.HeightOneSpectrum.adicAbv K v x := by
  rw [norm_algebraMap_adicCompletion, mk_apply, norm_embedding]

/-- An algebraic integer has absolute value `1` at a prime iff it lies outside that prime. -/
theorem mk_apply_coe_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    mk v (x : K) = 1 ↔ x ∉ v.asIdeal := by
  rw [mk_apply, RingOfIntegers.coe_eq_algebraMap, norm_eq_one_iff_notMem]

/-- An algebraic integer has absolute value less than `1` at a prime iff it lies in that prime. -/
theorem mk_apply_coe_lt_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    mk v (x : K) < 1 ↔ x ∈ v.asIdeal := by
  rw [mk_apply, RingOfIntegers.coe_eq_algebraMap, norm_lt_one_iff_mem]

/-- **Clearing denominators away from a finite place.** If every coordinate of a finite tuple
`u : ι → K` lies in the unit ball of `v`, some `d ∈ 𝓞 K` outside `v.maximalIdeal` (so with
`v d = 1`) clears all denominators simultaneously so that `(d : K) * u j` lies in `𝓞 K` for every
`j`. -/
theorem exists_apply_eq_one_forall_mul_mem_range {ι : Type*} [Finite ι] (v : FinitePlace K)
    {u : ι → K} (hu : ∀ j, v (u j) ≤ 1) :
    ∃ d : 𝓞 K, v (d : K) = 1 ∧ ∀ j, (d : K) * u j ∈ Set.range (algebraMap (𝓞 K) K) := by
  classical
  cases nonempty_fintype ι
  set 𝔭 := v.maximalIdeal
  have hval (j : ι) : 𝔭.valuation K (u j) ≤ 1 := by
    rw [← mk_apply_le_one_iff, mk_maximalIdeal]
    exact hu j
  choose n d hnd using fun j ↦ 𝔭.exists_primeCompl_mul_eq_of_integer (u j) (hval j)
  let D : 𝔭.asIdeal.primeCompl := ∏ j : ι, d j
  refine ⟨D, ?_, fun j ↦ ?_⟩
  · rw [← v.norm_embedding_eq, norm_eq_one_iff_notMem]
    exact D.property
  · let q : 𝓞 K := ∏ j' ∈ Finset.univ.erase j, (d j' : 𝓞 K)
    have hD_split : ((D : 𝓞 K) : K) = (q : K) * ((d j : 𝓞 K) : K) := by
      have hD_coe : (D : 𝓞 K) = ∏ j' : ι, (d j' : 𝓞 K) :=
        map_prod (Submonoid.subtype _) d Finset.univ
      rw [hD_coe, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      dsimp only [q]
      push_cast
      ring
    refine ⟨q * n j, ?_⟩
    calc algebraMap (𝓞 K) K (q * n j)
        = (q : K) * (u j * ((d j : 𝓞 K) : K)) := by rw [map_mul, ← hnd j]
      _ = ((D : 𝓞 K) : K) * u j := by rw [hD_split]; ring

/-- Two finite places of a number field are equal if and only if their absolute values are
equivalent. This is the finite counterpart of Mathlib's `InfinitePlace.eq_iff_isEquiv`. -/
theorem eq_iff_isEquiv {w v : FinitePlace K} : w = v ↔ w.val.IsEquiv v.val := by
  refine ⟨fun h ↦ h ▸ .rfl, fun h ↦ ?_⟩
  rw [← maximalIdeal_inj]
  refine HeightOneSpectrum.ext (Ideal.ext fun y ↦ ?_)
  rw [← norm_lt_one_iff_mem K, ← norm_lt_one_iff_mem K, ← mk_apply, ← mk_apply,
    mk_maximalIdeal, mk_maximalIdeal]
  exact h.lt_one_iff

/-- The absolute value of a finite place of a number field is nontrivial: it is less than `1` at
the nonzero elements of its prime. This is the finite counterpart of Mathlib's
`InfinitePlace.isNontrivial`. -/
theorem isNontrivial (w : FinitePlace K) : w.val.IsNontrivial := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (maximalIdeal w).ne_bot
  refine ⟨(a : K), RingOfIntegers.coe_ne_zero_iff.2 ha0, fun h ↦ ?_⟩
  have hlt := (mk_apply_coe_lt_one_iff (maximalIdeal w) a).2 ha
  rw [mk_maximalIdeal] at hlt
  exact hlt.ne h

/-- Distinct height one primes of the ring of integers give distinct finite places. -/
theorem mk_injective : Function.Injective (mk : HeightOneSpectrum (𝓞 K) → FinitePlace K) :=
  equivHeightOneSpectrum.symm.injective

/-- A product over the finite places of a number field, reindexed by the height one primes of its
ring of integers. -/
theorem finprod_comp_mk {M : Type*} [CommMonoid M] (f : FinitePlace K → M) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), f (mk v) = ∏ᶠ w, f w :=
  finprod_comp_equiv equivHeightOneSpectrum.symm

/-- For a nonzero tuple over a number field, the maximum of the finite-place absolute values of
its coordinates is `1` at all but finitely many finite places. -/
-- This proof adapts the private `Height.hasFiniteMulSupport_iSup_nonarchAbsVal` from Mathlib.
theorem hasFiniteMulSupport_iSup {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (fun v : FinitePlace K ↦ ⨆ i, v (y i)).HasFiniteMulSupport := by
  have : Nonempty {i // y i ≠ 0} := nonempty_subtype.mpr (Function.ne_iff.mp hy)
  simp_rw [Finite.iSup_eq_iSup_subtype hy]
  exact .iSup fun i ↦ FinitePlace.hasFiniteMulSupport i.property

/-- Truncating the finite places of `x` from below keeps finite multiplicative support. For
`x = 0` the family is constantly `1`. -/
theorem hasFiniteMulSupport_max_one (x : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  · exact Function.HasFiniteMulSupport.fun_comp (FinitePlace.hasFiniteMulSupport hx)
      (g := fun t ↦ max t 1) (max_self 1)

/-- Truncating the finite places of a nonzero `x` from above keeps finite multiplicative
support. -/
theorem hasFiniteMulSupport_min_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ min 1 (v x) :=
  Function.HasFiniteMulSupport.fun_comp (FinitePlace.hasFiniteMulSupport hx) (min_self 1)

/-- An algebraic integer has absolute value at most `1` at every finite place. -/
theorem apply_le_one (v : FinitePlace K) (x : 𝓞 K) : v (x : K) ≤ 1 :=
  norm_embedding_eq v x ▸ norm_le_one K v.maximalIdeal x

/-- Given `p w ∈ 𝔭_w` for each `w ∈ T`, some power of `∏ w ∈ T.attach, p w` has absolute value at
most `ε v` at every `v ∈ T`. -/
private theorem exists_pow_prod_forall_apply_le {T : Finset (FinitePlace K)}
    (p : {w // w ∈ T} → 𝓞 K) (hp : ∀ w, p w ∈ w.val.maximalIdeal.asIdeal)
    {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) :
    ∃ m : ℕ, ∀ v ∈ T, v (((∏ w ∈ T.attach, p w) ^ m : 𝓞 K) : K) ≤ ε v := by
  set t : 𝓞 K := ∏ w ∈ T.attach, p w
  have ht (v : FinitePlace K) (hv : v ∈ T) : v (t : K) < 1 := by
    rw [← norm_embedding_eq, norm_lt_one_iff_mem]
    obtain ⟨c, hc⟩ : p ⟨v, hv⟩ ∣ t := Finset.dvd_prod_of_mem p (Finset.mem_attach T ⟨v, hv⟩)
    rw [hc]
    exact Ideal.mul_mem_right _ _ (hp ⟨v, hv⟩)
  have hpow (v : FinitePlace K) (hv : v ∈ T) :
      ∀ᶠ m : ℕ in Filter.atTop, v ((t ^ m : 𝓞 K) : K) ≤ ε v := by
    simp_rw [map_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v _) (ht v hv)).eventually
      (ge_mem_nhds (hε v hv))
  exact ((Filter.eventually_all_finset T).2 hpow).exists

/-- Some nonzero algebraic integer is as small as prescribed at every place of a finite set of
finite places. -/
theorem exists_ne_zero_forall_apply_le (T : Finset (FinitePlace K)) {ε : FinitePlace K → ℝ}
    (hε : ∀ v ∈ T, 0 < ε v) : ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ T, v (d : K) ≤ ε v := by
  choose p hp hp0 using fun w : {w : FinitePlace K // w ∈ T} ↦
    Submodule.exists_mem_ne_zero_of_ne_bot w.val.maximalIdeal.ne_bot
  obtain ⟨m, hm⟩ := exists_pow_prod_forall_apply_le p hp hε
  exact ⟨(∏ w ∈ T.attach, p w) ^ m,
    pow_ne_zero m (Finset.prod_ne_zero_iff.2 fun w _ ↦ hp0 w), hm⟩

/-- Some nonzero algebraic integer clears prescribed nonnegative bounds at every place of a finite
set of finite places: `v d * R v ≤ 1` there. -/
theorem exists_ne_zero_forall_mul_apply_le (T : Finset (FinitePlace K)) {R : FinitePlace K → ℝ}
    (hR : ∀ v ∈ T, 0 ≤ R v) : ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ T, v (d : K) * R v ≤ 1 := by
  obtain ⟨d, hd0, hd⟩ := exists_ne_zero_forall_apply_le T (ε := fun v ↦ (1 + R v)⁻¹)
    fun v hv ↦ by have := hR v hv; positivity
  exact ⟨d, hd0, fun v hv ↦ TauCeti.mul_le_one_of_le_inv_one_add (hR v hv) (hd v hv)⟩

/-- Given a finite place `u` outside a finite set `T` of finite places, some algebraic integer has
absolute value `1` at `u` and is as small as prescribed at every place of `T`. -/
theorem exists_apply_eq_one_forall_apply_le (u : FinitePlace K) {T : Finset (FinitePlace K)}
    (hu : u ∉ T) {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) :
    ∃ d : 𝓞 K, u (d : K) = 1 ∧ ∀ v ∈ T, v (d : K) ≤ ε v := by
  -- For each `w ∈ T`, its prime is maximal and distinct from that of `u`, so it contains an
  -- element outside the prime of `u`.
  have hp (w : {w // w ∈ T}) :
      ∃ x : 𝓞 K, x ∈ w.val.maximalIdeal.asIdeal ∧ x ∉ u.maximalIdeal.asIdeal := by
    have hne : w.val.maximalIdeal ≠ u.maximalIdeal :=
      (maximalIdeal_inj w.val u).not.mpr (ne_of_mem_of_not_mem w.property hu)
    by_contra! H
    exact hne <| HeightOneSpectrum.ext_iff.mpr <|
      Ideal.IsMaximal.eq_of_le w.val.maximalIdeal.isMaximal Ideal.IsPrime.ne_top' H
  choose p hp_mem hp_notMem using hp
  obtain ⟨m, hm⟩ := exists_pow_prod_forall_apply_le p hp_mem hε
  have hut : u (((∏ w ∈ T.attach, p w) ^ m : 𝓞 K) : K) = 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow, map_prod, map_prod,
      Finset.prod_eq_one, one_pow]
    intro w _
    rw [← RingOfIntegers.coe_eq_algebraMap, ← mk_maximalIdeal u, mk_apply_coe_eq_one_iff]
    exact hp_notMem w
  exact ⟨(∏ w ∈ T.attach, p w) ^ m, hut, hm⟩

/-- Given a finite place `u` outside a finite set `T` of finite places, some algebraic integer has
absolute value `1` at `u` and clears prescribed nonnegative bounds `R v` at every place of `T`:
`v d * R v ≤ 1` there. -/
theorem exists_apply_eq_one_forall_mul_apply_le (u : FinitePlace K) {T : Finset (FinitePlace K)}
    (hu : u ∉ T) {R : FinitePlace K → ℝ} (hR : ∀ v ∈ T, 0 ≤ R v) :
    ∃ d : 𝓞 K, u (d : K) = 1 ∧ ∀ v ∈ T, v (d : K) * R v ≤ 1 := by
  obtain ⟨d, hdu, hd⟩ := u.exists_apply_eq_one_forall_apply_le hu (ε := fun v ↦ (1 + R v)⁻¹)
    fun v hv ↦ by have := hR v hv; positivity
  exact ⟨d, hdu, fun v hv ↦ TauCeti.mul_le_one_of_le_inv_one_add (hR v hv) (hd v hv)⟩

/-- Every finite tuple over a number field has a nonzero scalar multiple whose coordinates have
absolute value at most `1` at every finite place. -/
theorem exists_ne_zero_smul_apply_le_one {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ d : K, d ≠ 0 ∧ ∀ (v : FinitePlace K) (i : ι), v ((d • x) i) ≤ 1 := by
  obtain ⟨⟨b, hb⟩, hbx⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hbx
  refine ⟨(b : K), by simpa using nonZeroDivisors.ne_zero hb, fun v i ↦ ?_⟩
  have hbi : (b : K) * x i = (y i : K) := by simpa [Algebra.smul_def] using (hy i).symm
  rw [Pi.smul_apply, smul_eq_mul, hbi]
  exact v.apply_le_one (y i)

/-- **Comparing a finite place with a norm.** If `w(z) ^ ρ ≤ ‖σ z‖` for every `z`, where `σ`
embeds `K` into a normed division ring, then `ρ > 0`. This fixes the sign of the exponent in
any such comparison of `w` with `‖σ ·‖`. -/
theorem pos_of_forall_rpow_le_norm {L : Type*} [NormedDivisionRing L] (w : FinitePlace K)
    (σ : K →+* L) {ρ : ℝ} (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) : 0 < ρ := by
  -- At `z = 0` the inequality excludes `ρ = 0`. If `ρ < 0`, pick a nonzero `d` with
  -- `w(d) ^ ρ ≥ 3`; then `w(1 + d) = 1`, so the inequality at `(1 + d)⁻¹` gives
  -- `‖σ (1 + d)‖ ≤ 1`, and `‖σ d‖ ≤ 2` contradicts the inequality at `d`.
  rcases lt_trichotomy ρ 0 with hρ | rfl | hρ
  · obtain ⟨d, hd0, hd⟩ := exists_ne_zero_forall_apply_le {w} (ε := fun _ ↦ (3 : ℝ) ^ ρ⁻¹)
      fun _ _ ↦ by positivity
    have hdw : w (d : K) ≤ (3 : ℝ) ^ ρ⁻¹ := hd w (Finset.mem_singleton_self w)
    have hdpos : 0 < w (d : K) := pos_iff.2 (by exact_mod_cast hd0)
    have hd1 : w (d : K) < 1 :=
      hdw.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (inv_lt_zero.2 hρ))
    have h3 : 3 ≤ w (d : K) ^ ρ := by
      calc (3 : ℝ) = ((3 : ℝ) ^ ρ⁻¹) ^ ρ := by
            rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hρ.ne, Real.rpow_one]
        _ ≤ w (d : K) ^ ρ := Real.rpow_le_rpow_of_nonpos hdpos hdw hρ.le
    -- `w(1 + d) = 1`, read as `1 ≤ w(1 + d)`, since `w(d) < 1`.
    have hw1 : 1 ≤ w (1 + d : K) := by
      have := w.add_le (1 + d : K) (-d)
      rw [add_neg_cancel_right, map_one, map_neg_eq_map] at this
      exact le_of_not_gt fun h ↦ (max_lt h hd1).not_ge this
    have hne : (1 + d : K) ≠ 0 := pos_iff.1 (zero_lt_one.trans_le hw1)
    have hσ1 : ‖σ (1 + d : K)‖ ≤ 1 := by
      have h := hσ (1 + d : K)⁻¹
      rw [map_inv₀, map_inv₀, norm_inv] at h
      have h1 : 1 ≤ (w (1 + d : K))⁻¹ ^ ρ :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (inv_le_one_of_one_le₀ hw1)
          hρ.le
      have hpos : 0 < ‖σ (1 + d : K)‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hne)
      exact (one_le_inv₀ hpos).1 (h1.trans h)
    have hσd : ‖σ (d : K)‖ ≤ 2 := by
      calc ‖σ (d : K)‖ = ‖σ (1 + d : K) - 1‖ := by rw [map_add, map_one, add_sub_cancel_left]
        _ ≤ ‖σ (1 + d : K)‖ + ‖(1 : L)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    linarith [h3.trans (hσ d)]
  · have h := hσ 0
    norm_num at h
  · exact hρ

/-- **Liouville's inequality through an embedding.** Let `σ` embed `K` into a normed division ring
with `w(z) ^ ρ ≤ ‖σ z‖` for every `z`. If `-log w(D y) ≤ B` for a natural number `D ≠ 0`,
then `-ρ B ≤ log ‖σ y‖`, since `w(D) ≤ 1`. -/
theorem neg_mul_le_log_norm_of_neg_log_le {L : Type*} [NormedDivisionRing L]
    (w : FinitePlace K) (σ : K →+* L) {ρ : ℝ} (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {D : ℕ} (hD : D ≠ 0)
    {y : K} {B : ℝ} (hB : -Real.log (w ((D : K) * y)) ≤ B) : -(ρ * B) ≤ Real.log ‖σ y‖ := by
  have hρ := w.pos_of_forall_rpow_le_norm σ hσ
  rcases eq_or_ne y 0 with rfl | hy
  · have hB0 : 0 ≤ B := by simpa using hB
    simpa using mul_nonneg hρ.le hB0
  have hwy : 0 < w y := pos_iff.2 hy
  have hle : -Real.log (w y) ≤ B := by
    refine le_trans ?_ hB
    rw [neg_le_neg_iff, map_mul]
    refine Real.log_le_log (mul_pos (pos_iff.2 (Nat.cast_ne_zero.2 hD)) hwy) ?_
    exact mul_le_of_le_one_left (apply_nonneg w y) (by simpa using apply_le_one w D)
  refine le_trans ?_ (Real.log_le_log (Real.rpow_pos_of_pos hwy ρ) (hσ y))
  rw [Real.log_rpow hwy, neg_mul_eq_mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le.1 hle) hρ.le

end NumberField.FinitePlace

namespace NumberField.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithm of the `v`-adic absolute value of `x` is `-ord_v(x)` times the logarithm of the
norm of `v`, where `ord_v(x) = -WithZero.log (v.valuation K x)` is the `v`-adic order of `x`.
Both sides vanish at `x = 0`. -/
theorem log_adicAbv (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    Real.log (adicAbv K v x) =
      WithZero.log (v.valuation K x) * Real.log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ ((v.valuation K).ne_zero_iff.mpr hx),
    NNReal.coe_zpow, NNReal.coe_natCast, Real.log_zpow]

end NumberField.HeightOneSpectrum
