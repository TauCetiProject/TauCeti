/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Valuation.LocalizationAtCenter

/-!
# Places of a fixed closure above a prime

Let `K` be a number field, `Ω` a field over `K` (for instance a fixed algebraic closure
`Ω` of `ℚ`, with every number field read as a subfield of `Ω`), and `A` a valuation
subring of `Ω`. This file sets up the vocabulary of places of `Ω` *above* a finite place
`v` of `K` (a nonzero prime of `𝓞 K`, bundled as a `HeightOneSpectrum`):

* `A.LiesOver v`: `A` lies over `v`, that is `𝓞 K ∩ 𝔪_A = v`. This is the centred
  valuation subring predicate `ValuationSubring.IsCenteredAt` for `𝓞 K` and `v.asIdeal`,
  so its calculus (uniqueness of the centre, the valuation criteria, equivariance) is the
  `IsCenteredAt` API.

The number-field statements proved here are: membership in `LiesOver` only needs the
nonunit condition on the integers of `K` (`ValuationSubring.liesOver_iff`); a place of
`Ω` lies over at most one `v` (`ValuationSubring.LiesOver.unique`); on `K`, the valuation
of a place over `v` is equivalent to the `v`-adic valuation (`ValuationSubring.LiesOver.isEquiv`),
so `A ∩ K` is the valuation ring of `v` (`ValuationSubring.LiesOver.comap_eq`): an element of
`K` lies in `A`, is a unit of `A`, or lies in the maximal ideal of `A` exactly when it does so
at `v`
(`ValuationSubring.LiesOver.algebraMap_mem_iff`,
`ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff`,
`ValuationSubring.LiesOver.algebraMap_mem_nonunits_iff`), its uniformisers are those of `v`
(`ValuationSubring.LiesOver.irreducible_iff`), and the order at `v` can be read off the valuation
of `A` (`ValuationSubring.LiesOver.ord_eq_of_valuation_eq_zpow`); every `v` has a
place of `Ω` above it (`IsDedekindDomain.HeightOneSpectrum.exists_liesOver`); a
valuation subring whose valuation is nontrivial on `K` lies over some `v`
(`ValuationSubring.exists_liesOver`), so for `Ω` algebraic over `K` every valuation subring
`A ≠ Ω`, that is every finite place of `Ω`, lies over some `v`
(`ValuationSubring.exists_liesOver_of_ne_top`), and a place at which a natural number `n ≠ 0` is a
nonunit lies over some `v` containing `n`
(`ValuationSubring.exists_liesOver_of_valuation_natCast_lt_one`); translating a place by an
automorphism fixing `K` keeps it over the same `v` (`ValuationSubring.LiesOver.smul_algEquiv`); the
centre of a place over `v` on the integral closure of `𝓞 K` in `Ω` contracts to `v`
(`ValuationSubring.LiesOver.under_centerIdeal_integralClosure`), and the reduction map of
`𝓞 K` at `v` extends to a reduction map at `A` with values in any algebraically closed field over
the residue field of `v` (`ValuationSubring.LiesOver.exists_algHom_apply_eq_zero`); and a place
over a prime of an extension field `L` lies over the prime of `K` below it
(`ValuationSubring.LiesOver.under`).

What is *not* in this file: the transitivity of the Galois action on the places above
`v` is already in the library for the algebraic closure
(`TauCeti.GaloisRep.exists_smul_eq_of_isCenteredAt`), and the `efg` formula for finite
Galois extensions is `Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`; the
prime induced by an embedding into a `p`-adic field, with its extension to completions, is
`RingHom.padicPrime` and `RingHom.adicCompletionExtension` in
`TauCeti/NumberTheory/NumberField/FinitePlace/Padic/Embedding.lean`; the
finiteness of the ramification set (an open subgroup contains almost all inertia
groups) needs the profinite topology and open subgroups of the Galois group.

## Provenance

The definition and statements follow `New.IsPlaceOver`, `New.IsPlaceOver.unique`,
`New.IsPlaceOver.smul`, `New.FinPlace.isPlaceOver_placeOver` and
`New.exists_isPlaceOver_of_val_ne_one` in `src/Lib/ClassField/Places/ValuationSubrings.lean`
and `src/Lib/ClassField/Places/GaloisDefs.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
restated with Tau Ceti's centred valuation subrings (`ValuationSubring.IsCenteredAt`)
in place of the file's own `FinPlace` type.
`ValuationSubring.LiesOver.exists_algHom_apply_eq_zero` is adapted from
`New.GaloisRep.exists_ringHom_centrePrime_le_ker` in
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ValuationSubring

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω)
  {v w : HeightOneSpectrum (𝓞 K)}

/-- An integer of `K` maps into every valuation subring of `Ω`. -/
@[simp]
theorem algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap (𝓞 K) Ω x ∈ A :=
  A.mem_of_isIntegral_int (Algebra.IsIntegral.isIntegral (R := ℤ) x).algebraMap

/-- **A place of `Ω` above a prime of `K`.** The valuation subring `A` of `Ω` *lies over*
the finite place `v` of `K` if it is centred at `v`: an integer of `K` is a nonunit of `A`
exactly when it lies in `v`, that is `𝓞 K ∩ 𝔪_A = v`. -/
abbrev LiesOver (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  A.IsCenteredAt v.asIdeal

/-- `A` lies over `v` exactly when an integer of `K` is a nonunit of `A` precisely when it
lies in `v`; the other condition of `IsCenteredAt`, that `A` contains the integers of `K`,
always holds (`ValuationSubring.algebraMap_ringOfIntegers_mem`). -/
theorem liesOver_iff :
    A.LiesOver v ↔ ∀ x : 𝓞 K, algebraMap (𝓞 K) Ω x ∈ A.nonunits ↔ x ∈ v.asIdeal :=
  ⟨fun h ↦ h.algebraMap_mem_nonunits_iff, fun h ↦ ⟨A.algebraMap_ringOfIntegers_mem, h⟩⟩

/-- **A place of `Ω` lies over at most one prime of `K`.** -/
theorem LiesOver.unique (h : A.LiesOver v) (h' : A.LiesOver w) : v = w :=
  HeightOneSpectrum.ext (IsCenteredAt.unique h h')

/-- **`A ∩ K` is the valuation ring of `v`.** If `A` lies over `v`, the valuation subring
`A ∩ K` of `K` is the valuation ring of the `v`-adic valuation: both are centred at `v`, and
`𝓞 K` localized at `v` is a valuation ring. -/
theorem LiesOver.comap_eq [NumberField K] (h : A.LiesOver v) :
    A.comap (algebraMap K Ω) = (v.valuation K).valuationSubring :=
  h.comap.eq v.isCenteredAt_valuationSubring

/-- **On `K`, a place over `v` is the `v`-adic place.** The valuation of `A`, restricted to
`K`, is equivalent to the `v`-adic valuation: `A ∩ K` is the localization of `𝓞 K` at `v`, so
an element of `K` lies in `A`, is a unit of `A`, or lies in its maximal ideal exactly when it
does so at `v`. -/
theorem LiesOver.isEquiv [NumberField K] (h : A.LiesOver v) :
    (A.valuation.comap (algebraMap K Ω)).IsEquiv (v.valuation K) := by
  rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap,
    valuationSubring_valuation]
  exact h.comap_eq

/-- **Integrality at a place over `v`.** If `A` lies over `v`, an element of `K` lies in `A`
exactly when it is integral at `v`, that is `v x ≤ 1`. -/
theorem LiesOver.algebraMap_mem_iff [NumberField K] (h : A.LiesOver v) (x : K) :
    algebraMap K Ω x ∈ A ↔ v.valuation K x ≤ 1 := by
  rw [← A.valuation_le_one_iff]
  exact h.isEquiv.le_one_iff_le_one

/-- **Units at a place over `v`.** If `A` lies over `v`, an element of `K` is a unit of `A`,
that is has valuation `1`, exactly when it is a unit at `v`. -/
theorem LiesOver.valuation_algebraMap_eq_one_iff [NumberField K] (h : A.LiesOver v) (x : K) :
    A.valuation (algebraMap K Ω x) = 1 ↔ v.valuation K x = 1 :=
  h.isEquiv.eq_one_iff_eq_one

/-- **The maximal ideal at a place over `v`.** If `A` lies over `v`, an element of `K` is a
nonunit of `A`, that is lies in the maximal ideal of `A`, exactly when `v x < 1`. -/
theorem LiesOver.algebraMap_mem_nonunits_iff [NumberField K] (h : A.LiesOver v) (x : K) :
    algebraMap K Ω x ∈ A.nonunits ↔ v.valuation K x < 1 := by
  rw [A.mem_nonunits_iff]
  exact h.isEquiv.lt_one_iff_lt_one

/-- **Uniformisers at a place over `v`.** If `A` lies over `v`, an element `π` of `A ∩ K` is a
uniformiser (an irreducible element) of the discrete valuation ring `A ∩ K` exactly when it is a
uniformiser at `v`, that is `v π = exp (-1)`. -/
theorem LiesOver.irreducible_iff [NumberField K] (h : A.LiesOver v) {π : K}
    (hπ : π ∈ A.comap (algebraMap K Ω)) :
    Irreducible (⟨π, hπ⟩ : A.comap (algebraMap K Ω)) ↔ v.valuation K π = WithZero.exp (-1) :=
  v.irreducible_iff_valuation_eq_exp_neg_one_of_eq h.comap_eq _

/-- **The order at `v`, read at a place over `v`.** If `A` lies over `v`, `π` is a uniformiser at
`v` and `x ∈ K` has the valuation of `π ^ k` at `A`, then `x` has order `k` at `v`. -/
theorem LiesOver.ord_eq_of_valuation_eq_zpow [NumberField K] (h : A.LiesOver v) {x π : K}
    (hπ : v.valuation K π = WithZero.exp (-1)) {k : ℤ}
    (hk : A.valuation (algebraMap K Ω x) = A.valuation (algebraMap K Ω π) ^ k) :
    (v.valuation K).ord x = k := by
  have hvx : v.valuation K x = WithZero.exp (-k) := calc
    v.valuation K x = v.valuation K (π ^ k) := (h.isEquiv.eq_iff (r := x)).mp (by
        rw [Valuation.comap_apply, Valuation.comap_apply, map_zpow₀, map_zpow₀, hk])
    _ = WithZero.exp (-1) ^ k := by rw [map_zpow₀, hπ]
    _ = WithZero.exp (-k) := by rw [← WithZero.exp_zsmul, smul_neg, zsmul_one, Int.cast_id]
  exact (Valuation.ord_eq_iff_valuation_eq_exp_neg _ (hvx.trans_ne WithZero.exp_ne_zero)).mpr hvx

/-- **A valuation subring nontrivial on `K` lies over some prime of `K`**: the centre of its
valuation on `𝓞 K` is a nonzero prime, bundled as a `HeightOneSpectrum`. -/
theorem exists_liesOver [NumberField K]
    (hnt : ∃ x : K, x ≠ 0 ∧ A.valuation (algebraMap K Ω x) < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), A.LiesOver v := by
  have hR : ∀ b : 𝓞 K, (A.valuation.comap (algebraMap K Ω)) (algebraMap (𝓞 K) K b) ≤ 1 :=
    fun b ↦ (A.valuation_le_one_iff _).mpr <|
      IsScalarTower.algebraMap_apply (𝓞 K) K Ω b ▸ A.algebraMap_ringOfIntegers_mem b
  have : (A.valuation.comap (algebraMap K Ω)).IsNontrivial :=
    (Valuation.isNontrivial_iff_exists_lt_one _).mpr (by simpa [Valuation.comap_apply] using hnt)
  refine ⟨Valuation.heightOneSpectrum (𝓞 K) _ hR, (A.liesOver_iff).mpr fun b ↦ ?_⟩
  rw [Valuation.asIdeal_heightOneSpectrum, ValuationSubring.mem_nonunits_iff,
    Valuation.mem_centerIdeal, Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]

/-- **A place above a rational prime lies over a prime of `K` above it.** If a natural number
`n ≠ 0`, for instance a prime number, is a nonunit of `A`, then `A` lies over some prime `v` of
`𝓞 K` containing `n`. -/
theorem exists_liesOver_of_valuation_natCast_lt_one [NumberField K] {n : ℕ} (hn : n ≠ 0)
    (hA : A.valuation (n : Ω) < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), A.LiesOver v ∧ (n : 𝓞 K) ∈ v.asIdeal := by
  obtain ⟨v, hv⟩ := A.exists_liesOver (K := K)
    ⟨n, Nat.cast_ne_zero.mpr hn, by rwa [map_natCast]⟩
  exact ⟨v, hv, (hv.valuation_algebraMap_lt_one_iff _).mp (by rwa [map_natCast])⟩

/-- **Every finite place of an algebraic extension lies over a prime of `K`.** For `Ω` algebraic
over the number field `K`, a valuation subring `A ≠ Ω` lies over some prime `v` of `𝓞 K`: its
valuation is nontrivial on `K` by `ValuationSubring.eq_top_of_forall_algebraMap_mem`, so
`exists_liesOver` applies. -/
theorem exists_liesOver_of_ne_top [NumberField K] [Algebra.IsAlgebraic K Ω] (hA : A ≠ ⊤) :
    ∃ v : HeightOneSpectrum (𝓞 K), A.LiesOver v := by
  refine A.exists_liesOver (not_forall_not.1 fun hnt ↦
    hA (A.eq_top_of_forall_algebraMap_mem (k := K) fun x ↦ ?_))
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    exact A.zero_mem
  -- `x⁻¹` has valuation at least `1`, so `x` has valuation at most `1`.
  have h1 : 1 ≤ A.valuation (algebraMap K Ω x⁻¹) :=
    not_lt.1 fun hlt ↦ hnt x⁻¹ ⟨inv_ne_zero hx, hlt⟩
  rw [map_inv₀, map_inv₀, one_le_inv₀ (A.valuation.pos_iff.2 ((map_ne_zero _).2 hx))] at h1
  exact (A.valuation_le_one_iff _).1 h1

/-- **Translates of a place over `v` by `K`-automorphisms of `Ω` lie over `v`.** An
automorphism of `Ω` over `K` fixes the image of `K`, so `g • A` lies over the same prime
as `A`. -/
theorem LiesOver.smul_algEquiv (h : A.LiesOver v) (g : Ω ≃ₐ[K] Ω) :
    (g • A).LiesOver v :=
  h.smul_of_forall_smul_algebraMap fun x ↦ by
    rw [AlgEquiv.smul_def, IsScalarTower.algebraMap_apply (𝓞 K) K Ω, g.commutes]

/-- The centre of a place `A` above `v`, on the integral closure of `𝓞 K` in `Ω`, lies over
`v`: its contraction to `𝓞 K` is `v`. -/
theorem LiesOver.under_centerIdeal_integralClosure (h : A.LiesOver v) :
    (A.valuation.centerIdeal (integralClosure (𝓞 K) Ω)
      A.valuation_algebraMap_integralClosure_le_one).under (𝓞 K) = v.asIdeal :=
  (A.isCenteredAt_centerIdeal _).under.unique h

/-- **Reductions at a place exist.** Let `A` be a place of `Ω` over the finite place `v` of `K`, and
`F` an algebraically closed field with a homomorphism `𝓞 K → F` that vanishes on `v`. It extends to
a homomorphism from the integers of `Ω` to `F` that vanishes on the maximal ideal of `A`. -/
theorem LiesOver.exists_algHom_apply_eq_zero (h : A.LiesOver v) {F : Type*}
    [Field F] [IsAlgClosed F] [Algebra (𝓞 K) F]
    (hF : v.asIdeal ≤ RingHom.ker (algebraMap (𝓞 K) F)) :
    ∃ φ : integralClosure (𝓞 K) Ω →ₐ[𝓞 K] F,
      ∀ u : integralClosure (𝓞 K) Ω, A.valuation (u : Ω) < 1 → φ u = 0 := by
  set P := A.valuation.centerIdeal (integralClosure (𝓞 K) Ω)
    A.valuation_algebraMap_integralClosure_le_one
  have : P.IsPrime := Valuation.isPrime_centerIdeal _
  have : P.LiesOver v.asIdeal := ⟨h.under_centerIdeal_integralClosure.symm⟩
  have : Ring.DimensionLEOne (𝓞 K) := .of_isIntegral ℤ (𝓞 K)
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let := Ideal.Quotient.field v.asIdeal
  let : Algebra (𝓞 K ⧸ v.asIdeal) F :=
    (Ideal.Quotient.lift v.asIdeal (algebraMap (𝓞 K) F) fun _ hx ↦ hF hx).toAlgebra
  have : IsScalarTower (𝓞 K) (𝓞 K ⧸ v.asIdeal) F := .of_algebraMap_eq fun _ ↦ rfl
  let j : (integralClosure (𝓞 K) Ω ⧸ P) →ₐ[𝓞 K ⧸ v.asIdeal] F := IsAlgClosed.lift
  refine ⟨(j.restrictScalars (𝓞 K)).comp (Ideal.Quotient.mkₐ (𝓞 K) P), fun t ht ↦ ?_⟩
  have ht' : Ideal.Quotient.mk P t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Valuation.mem_centerIdeal.mpr ht)
  simp [ht']

section Tower

variable {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
  {u : HeightOneSpectrum (𝓞 L)}

/-- **A place over a prime of an extension lies over the prime below it.** If `A` lies
over the prime `u` of `L`, then `A` lies over the prime of `K` below `u`. -/
theorem LiesOver.under (h : A.LiesOver u) : A.LiesOver (u.under (𝓞 K)) := by
  -- The integers of `K` reach `Ω` through `K → L → Ω`, hence through those of `L`.
  have : IsScalarTower (𝓞 K) (𝓞 L) Ω := .of_algebraMap_eq fun b ↦ by
    simp only [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, IsScalarTower.algebraMap_apply K L Ω,
      IsScalarTower.algebraMap_apply (𝓞 L) L Ω, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
  exact IsCenteredAt.under h

end Tower

end ValuationSubring

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- **Every prime of `K` has a place of `Ω` above it.** -/
theorem exists_liesOver (v : HeightOneSpectrum (𝓞 K)) :
    ∃ A : ValuationSubring Ω, A.LiesOver v := by
  have hinj : Function.Injective (algebraMap (𝓞 K) Ω) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K Ω]
    exact (algebraMap K Ω).injective.comp RingOfIntegers.coe_injective
  obtain ⟨A, hmem, hnon⟩ := (algebraMap (𝓞 K) Ω).exists_valuationSubring_mem_and_mem_nonunits_iff
    v.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  exact ⟨A, hmem, hnon⟩

end IsDedekindDomain.HeightOneSpectrum
