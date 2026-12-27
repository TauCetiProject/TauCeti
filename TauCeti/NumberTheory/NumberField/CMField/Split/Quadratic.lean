/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RingTheory.Valuation.Ramification.Group
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.NumberTheory.NumberField.CMField.SimpleExtension
import TauCeti.NumberTheory.WeilNumber.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# A quadratic CM extension in which a place splits

Let `E` be a CM field inside a field `Ω`, `n ≥ 1` a natural number and `η ∈ Ω` a root of
`X² - X + n`, that is `η (1 - η) = n`. The complex roots `r` of this polynomial are not real, so
`star r = 1 - r`. Hence `E⟮η⟯` is again a CM field, of degree at most `2` over `E`, and its complex
conjugation swaps `η` and `1 - η`.

At a place `A` of `Ω` above `n` (`n` a nonunit of `A`), exactly one of `η` and `1 - η` is a
nonunit, since their sum is `1` and their product is `n`. Hence:

* every element of the decomposition group of `A` over `E` fixes `η`, so it is `E⟮η⟯`-linear;
* the place `u` of `E⟮η⟯` below `A` is not self-conjugate, since complex conjugation swaps `η`
  and `1 - η`;
* if the place `w` of `E` below `u` is self-conjugate, then `u` and its conjugate are two places
  of `E⟮η⟯` over `w`, so `[E⟮η⟯_u : E_w] = 1`.

This reduces statements at self-conjugate places of CM fields, such as the local conditions of the
`ℓ`-adic character of an algebraic Hecke character at places above `ℓ`, to places that split,
without changing the decomposition group or the local field.

## Main results

* `ValuationSubring.apply_eq_self_of_mul_one_sub_eq` and
  `ValuationSubring.exists_restrictScalars_eq_of_mul_one_sub_eq`: the decomposition group of a
  place above `n` fixes `η`.
* `TauCeti.NumberField.isCMField_adjoin_of_mul_one_sub_eq`: `E⟮η⟯` is a CM field.
* `TauCeti.NumberField.complexConj_of_mul_one_sub_eq` and
  `TauCeti.NumberField.conjPlace_ne_of_mul_one_sub_eq`: in a CM field containing a root `x` of
  `X² - X + n`, complex conjugation sends `x` to `1 - x`, and no place above `n` is
  self-conjugate.
* `TauCeti.NumberField.conjPlace_ne_of_liesOver_of_mul_one_sub_eq`: the place of `E⟮η⟯` below a
  place above `n` is not self-conjugate.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_one_of_conjPlace_ne`: in an
  extension of CM fields of degree at most `2`, a place that is not self-conjugate over a
  self-conjugate place has local degree `1`.

## Provenance

The strategy, passing to a quadratic CM extension in which the place splits and whose decomposition
group is unchanged, follows grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.GaloisRep.exists_isQuadraticStep` in `grh/src/Lib/GaloisRep/Main/QuadraticStep.lean` constructs
the extension, and `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` in
`grh/src/Lib/ClassField/Avatar/LocalGlobalCompatibility.lean` uses it for the `ℓ`-adic character of
an algebraic Hecke character. The splitting argument corresponds to
`New.GaloisRep.IsSplitPrimeToDisc.of_mem` in the first file, which uses that `β = (1 + √-D) / 2`
satisfies `β (1 - β) = (D + 1) / 4` and has conjugate `1 - β`.

The construction here is different: the source assumes that `E` contains the `5040`-th roots of
unity and obtains the extension from a quadratic character, with `D` chosen by congruences, while
here a root of `X² - X + n` is adjoined to an arbitrary CM field.
-/

public section

noncomputable section

open IntermediateField Polynomial IsDedekindDomain

namespace TauCeti

variable {R : Type*} [Ring R] {n : ℕ} {η : R}

/-- A root of `X² - X + n` is integral over `ℤ`. -/
theorem isIntegral_of_mul_one_sub_eq (hη : η * (1 - η) = n) : IsIntegral ℤ η :=
  .of_sq_add_mul_add_eq_zero isIntegral_one.neg (isIntegral_natCast n) (.neg_one_left _) <| by
    rw [← hη]; noncomm_ring

/-- A root `η` of `X² - X + n`, stated as `η (1 - η) = n`, is a zero of that polynomial over any
base ring. -/
theorem aeval_eq_zero_of_mul_one_sub_eq (S : Type*) [CommRing S] [Algebra S R]
    (hη : η * (1 - η) = n) : aeval η (X ^ 2 - X + C (n : S)) = 0 := by
  simp only [map_add, map_sub, map_pow, aeval_X, map_natCast]
  rw [← hη]; noncomm_ring

end TauCeti

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] {A : ValuationSubring Ω} {K : Type*} [Field K] [Algebra K Ω]
  {n : ℕ} {η : Ω}

/-- **The decomposition group of a place above `n` fixes a root `η` of `X² - X + n`**: it permutes
the roots `η` and `1 - η`, and exactly one of them is a nonunit. -/
theorem apply_eq_self_of_mul_one_sub_eq (hη : η * (1 - η) = n) (hn : (n : Ω) ∈ A.nonunits)
    {g : Ω ≃ₐ[K] Ω} (hg : g ∈ A.decompositionSubgroup K) : g η = η := by
  have hgη : g η * (1 - g η) = n := by simpa using congrArg g hη
  have : (g η - η) * (g η - (1 - η)) = 0 := by linear_combination hη - hgη
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · have h1 := A.one_sub_mem_nonunits_iff (hη ▸ hn)
    have h2 := apply_mem_nonunits_iff_of_mem_decompositionSubgroup hg η
    rw [sub_eq_zero.1 h, h1] at h2
    exact (iff_not_self h2.symm).elim

/-- The decomposition group over `K` of a place above `n` consists of `K⟮η⟯`-linear
automorphisms, for a root `η` of `X² - X + n`. -/
theorem exists_restrictScalars_eq_of_mul_one_sub_eq (hη : η * (1 - η) = n)
    (hn : (n : Ω) ∈ A.nonunits) :
    ∀ g ∈ A.decompositionSubgroup K, ∃ g' : Ω ≃ₐ[K⟮η⟯] Ω, g'.restrictScalars K = g := by
  intro g hg
  have hg' : g ∈ K⟮η⟯.fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff,
      AlgEquiv.smul_def, apply_eq_self_of_mul_one_sub_eq hη hn hg]
  exact ⟨K⟮η⟯.fixingSubgroupEquiv ⟨g, hg'⟩, K⟮η⟯.restrictScalars_fixingSubgroupEquiv ⟨g, hg'⟩⟩

end ValuationSubring

namespace TauCeti.NumberField

open _root_.NumberField _root_.NumberField.IsCMField

variable {Ω : Type*} [Field Ω] {n : ℕ} {η : Ω} (E : Type*) [Field E] [Algebra E Ω]

/-- `E⟮η⟯` is finite-dimensional over `E`, for a root `η` of `X² - X + n`. -/
theorem finiteDimensional_adjoin_of_mul_one_sub_eq (hη : η * (1 - η) = n) :
    FiniteDimensional E E⟮η⟯ :=
  adjoin.finiteDimensional (isIntegral_of_mul_one_sub_eq hη).tower_top

/-- `E⟮η⟯` has degree at most `2` over `E`, for a root `η` of `X² - X + n`. -/
theorem finrank_adjoin_le_two_of_mul_one_sub_eq (hη : η * (1 - η) = n) :
    Module.finrank E E⟮η⟯ ≤ 2 := by
  have hp : (X ^ 2 - X + C (n : E)).natDegree = 2 := by compute_degree!
  have hp0 : X ^ 2 - X + C (n : E) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  exact (TauCeti.IntermediateField.finrank_adjoin_simple_le_natDegree hp0
    (aeval_eq_zero_of_mul_one_sub_eq E hη)).trans_eq hp

/-- `E⟮η⟯` is a number field when `E` is, for a root `η` of `X² - X + n`. -/
theorem numberField_adjoin_of_mul_one_sub_eq [NumberField E] (hη : η * (1 - η) = n) :
    NumberField E⟮η⟯ :=
  have := finiteDimensional_adjoin_of_mul_one_sub_eq E hη
  .of_module_finite E _

/-- A complex root `z` of `X² - X + n`, `n ≥ 1`, has absolute value `√n`, so its conjugate is the
other root `1 - z`. -/
theorem star_eq_one_sub_of_mul_one_sub_eq (hn : 0 < n) {z : ℂ} (hz : z * (1 - z) = n) :
    star z = 1 - z := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnorm : ‖z‖ = √n := norm_eq_sqrt_of_sq_sub_mul_add_eq_zero (t := 1) (by linarith)
    (by push_cast; linear_combination -hz)
  have hz0 : z ≠ 0 := left_ne_zero_of_mul (hz ▸ Nat.cast_ne_zero.2 hn.ne')
  apply mul_left_cancel₀ hz0
  rw [hz, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm,
    Real.sq_sqrt n.cast_nonneg, Complex.ofReal_natCast]

/-- **`E⟮η⟯` is a CM field** for a CM field `E`, algebraic over `ℚ`, and a root `η` of
`X² - X + n`, `n ≥ 1`: the complex roots `r` of this polynomial satisfy `star r * r = n`. -/
theorem isCMField_adjoin_of_mul_one_sub_eq [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
    (hn : 0 < n) (hη : η * (1 - η) = n) : IsCMField E⟮η⟯ := by
  have hint : IsIntegral E η := (isIntegral_of_mul_one_sub_eq hη).tower_top
  have hgen : Algebra.adjoin E {AdjoinSimple.gen E η} = ⊤ := by
    simpa only [adjoin.powerBasis_gen] using (adjoin.powerBasis hint).adjoin_gen_eq_top
  have hp0 : X ^ 2 - X + C (n : E) ≠ 0 := Monic.ne_zero (by monicity!)
  refine .of_aeval_eq_zero_of_forall_star_mul_self_eq hp0 (α := AdjoinSimple.gen E η) ?_ hgen
    (a := n) fun σ r hr ↦ ?_
  · exact ZeroMemClass.coe_eq_zero.1
      (by rw [AdjoinSimple.coe_aeval_gen_apply, aeval_eq_zero_of_mul_one_sub_eq E hη])
  · have hr' := (mem_roots'.1 hr).2
    simp only [IsRoot.def, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
      map_natCast, Polynomial.map_natCast, eval_add, eval_sub, eval_pow, eval_X,
      eval_natCast] at hr'
    have hz : r * (1 - r) = n := by linear_combination -hr'
    rw [star_eq_one_sub_of_mul_one_sub_eq hn hz, mul_comm, hz, map_natCast]

section CMField

variable {L : Type*} [Field L] {x : L}

/-- Complex conjugation of a CM field sends a root `x` of `X² - X + n`, `n ≥ 1`, to the other root
`1 - x`. -/
theorem complexConj_of_mul_one_sub_eq [CharZero L] [Algebra.IsIntegral ℚ L] [IsCMField L]
    (hn : 0 < n) (hx : x * (1 - x) = n) : complexConj L x = 1 - x := by
  let φ : L →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  rw [complexEmbedding_complexConj, starRingEnd_apply, map_sub, map_one]
  exact star_eq_one_sub_of_mul_one_sub_eq hn (by simpa using congrArg φ hx)

/-- **A place `u` above `n` of a CM field containing a root `x` of `X² - X + n`, `n ≥ 1`, is not
self-conjugate**: exactly one of `x` and `1 - x` has valuation less than `1` at `u`, and complex
conjugation swaps them. -/
theorem conjPlace_ne_of_mul_one_sub_eq [NumberField L] [IsCMField L]
    (hn : 0 < n) (hx : x * (1 - x) = n) {u : HeightOneSpectrum (𝓞 L)}
    (hu : u.valuation L (n : L) < 1) : u.conjPlace ≠ u := by
  intro hu'
  have hv := u.valuation_conjPlace x
  rw [hu', complexConj_of_mul_one_sub_eq hn hx] at hv
  have hlt (y : L) : y ∈ (u.valuation L).valuationSubring.nonunits ↔ u.valuation L y < 1 :=
    (u.valuation L).isEquiv_valuation_valuationSubring.symm.lt_one_iff_lt_one
  have h := (u.valuation L).valuationSubring.one_sub_mem_nonunits_iff (hx ▸ (hlt n).2 hu)
  rw [hlt, hlt, hv] at h
  exact iff_not_self h

end CMField

/-- The generator of `E⟮η⟯` is a root of `X² - X + n` when `η` is. -/
theorem gen_mul_one_sub_gen_eq (hη : η * (1 - η) = n) :
    AdjoinSimple.gen E η * (1 - AdjoinSimple.gen E η) = n :=
  Subtype.ext (by simpa)

/-- **The place of `E⟮η⟯` below a place above `n` is not self-conjugate**, for a root `η` of
`X² - X + n`, `n ≥ 1`. -/
theorem conjPlace_ne_of_liesOver_of_mul_one_sub_eq [NumberField E⟮η⟯] [IsCMField E⟮η⟯]
    (hn : 0 < n) (hη : η * (1 - η) = n)
    {A : ValuationSubring Ω} (hA : (n : Ω) ∈ A.nonunits)
    {u : HeightOneSpectrum (𝓞 E⟮η⟯)} (hu : A.LiesOver u) : u.conjPlace ≠ u :=
  conjPlace_ne_of_mul_one_sub_eq hn (gen_mul_one_sub_gen_eq E hη)
    ((hu.algebraMap_mem_nonunits_iff A n).1 (by rwa [map_natCast]))

end TauCeti.NumberField

namespace IsDedekindDomain.HeightOneSpectrum

open _root_.NumberField
open scoped AdicCompletionExtension

variable {E L : Type*} [Field E] [Field L] [Algebra E L]
  [NumberField E] [IsCMField E] [NumberField L] [IsCMField L]

/-- **Local degree one.** If `[L : E] ≤ 2`, a place `u` of `L` with `conj u ≠ u` over a place `w`
of `E` with `conj w = w` has `[L_u : E_w] = 1`: `u` and `conj u` are two places over `w`, and the
local degrees above `w` add up to `[L : E]`. -/
theorem finrank_adicCompletion_eq_one_of_conjPlace_ne (hL : Module.finrank E L ≤ 2)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace = w) (u : HeightOneSpectrum (𝓞 L))
    [u.asIdeal.LiesOver w.asIdeal] (hu : u.conjPlace ≠ u) :
    Module.finrank (w.adicCompletion E) (u.adicCompletion L) = 1 := by
  have : u.conjPlace.asIdeal.LiesOver w.asIdeal := by
    simpa only [hw] using liesOver_conjPlace_of_liesOver (v := u) (u := w)
  exact w.finrank_adicCompletion_eq_one_of_ne hL hu.symm

end IsDedekindDomain.HeightOneSpectrum
