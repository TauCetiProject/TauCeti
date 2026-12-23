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
* `TauCeti.NumberField.conjPlace_ne_of_mul_one_sub_eq`: the place of `E⟮η⟯` below a place above
  `n` is not self-conjugate.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_one_of_conjPlace_ne`: in an
  extension of CM fields of degree at most `2`, a place that is not self-conjugate over a
  self-conjugate place has local degree `1`.
-/

public section

noncomputable section

open IntermediateField Polynomial IsDedekindDomain

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ} {η : R}

/-- A root of `X² - X + n` is integral over `ℤ`. -/
theorem isIntegral_of_mul_one_sub_eq (hη : η * (1 - η) = n) : IsIntegral ℤ η := by
  refine ⟨X ^ 2 - X + C (n : ℤ), by monicity!, ?_⟩
  rw [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, map_natCast]
  linear_combination -hη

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
  have haev : aeval η (X ^ 2 - X + C (n : E)) = 0 := by
    simp only [map_add, map_sub, map_pow, aeval_X, map_natCast]
    linear_combination -hη
  exact (TauCeti.IntermediateField.finrank_adjoin_simple_le_natDegree hp0 haev).trans_eq hp

/-- `E⟮η⟯` is a number field when `E` is, for a root `η` of `X² - X + n`. -/
theorem numberField_adjoin_of_mul_one_sub_eq [NumberField E] (hη : η * (1 - η) = n) :
    NumberField E⟮η⟯ :=
  have := finiteDimensional_adjoin_of_mul_one_sub_eq E hη
  .of_module_finite E _

/-- A complex root `z` of `X² - X + n`, `n ≥ 1`, is not real, so its conjugate is the other root
`1 - z`. -/
theorem star_eq_one_sub_of_mul_one_sub_eq (hn : 0 < n) {z : ℂ} (hz : z * (1 - z) = n) :
    star z = 1 - z := by
  have hz' : star z * (1 - star z) = n := by simpa using congrArg star hz
  have : (star z - z) * (star z - (1 - z)) = 0 := by linear_combination hz - hz'
  refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun h ↦ ?_)
  have him : z.im = 0 := Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h)
  have hre := congrArg Complex.re hz
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, him,
    Complex.natCast_re] at hre
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg (z.re - 1 / 2)]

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
  · refine Subtype.ext ?_
    simp only [map_add, map_sub, map_pow, aeval_X, map_natCast]
    push_cast [AdjoinSimple.coe_gen]
    linear_combination -hη
  · have hr' := (mem_roots'.1 hr).2
    simp only [IsRoot.def, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
      map_natCast, Polynomial.map_natCast, eval_add, eval_sub, eval_pow, eval_X,
      eval_natCast] at hr'
    have hz : r * (1 - r) = n := by linear_combination -hr'
    rw [star_eq_one_sub_of_mul_one_sub_eq hn hz, mul_comm, hz, map_natCast]

/-- Complex conjugation of `E⟮η⟯` sends `η` to `1 - η`. -/
theorem complexConj_gen_of_mul_one_sub_eq [CharZero E⟮η⟯] [Algebra.IsIntegral ℚ E⟮η⟯]
    [IsCMField E⟮η⟯] (hn : 0 < n) (hη : η * (1 - η) = n) :
    complexConj E⟮η⟯ (AdjoinSimple.gen E η) = 1 - AdjoinSimple.gen E η := by
  have hgen : AdjoinSimple.gen E η * (1 - AdjoinSimple.gen E η) = n := Subtype.ext (by simpa)
  let φ : E⟮η⟯ →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  rw [complexEmbedding_complexConj, starRingEnd_apply, map_sub, map_one]
  exact star_eq_one_sub_of_mul_one_sub_eq hn (by simpa using congrArg φ hgen)

/-- **The place of `E⟮η⟯` below a place above `n` is not self-conjugate**: exactly one of `η` and
`1 - η` is a nonunit there, and complex conjugation swaps them. -/
theorem conjPlace_ne_of_mul_one_sub_eq [NumberField E⟮η⟯] [IsCMField E⟮η⟯]
    (hn : 0 < n) (hη : η * (1 - η) = n)
    {A : ValuationSubring Ω} (hA : (n : Ω) ∈ A.nonunits)
    {u : HeightOneSpectrum (𝓞 E⟮η⟯)} (hu : A.LiesOver u) : u.conjPlace ≠ u := by
  intro hu'
  have hv := u.valuation_conjPlace (AdjoinSimple.gen E η)
  rw [hu', complexConj_gen_of_mul_one_sub_eq E hn hη] at hv
  have h1 := A.one_sub_mem_nonunits_iff (hη ▸ hA)
  have e1 : 1 - η ∈ A.nonunits ↔ u.valuation E⟮η⟯ (1 - AdjoinSimple.gen E η) < 1 := by
    simpa only [map_sub, map_one, AdjoinSimple.algebraMap_gen] using
      ValuationSubring.LiesOver.algebraMap_mem_nonunits_iff A hu (1 - AdjoinSimple.gen E η)
  have e2 : η ∈ A.nonunits ↔ u.valuation E⟮η⟯ (AdjoinSimple.gen E η) < 1 := by
    simpa only [AdjoinSimple.algebraMap_gen] using
      ValuationSubring.LiesOver.algebraMap_mem_nonunits_iff A hu (AdjoinSimple.gen E η)
  rw [e1, e2, hv] at h1
  exact iff_not_self h1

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
