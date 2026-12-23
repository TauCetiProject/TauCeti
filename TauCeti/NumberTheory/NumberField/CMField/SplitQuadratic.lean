/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RingTheory.Valuation.Ramification.Group
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# A quadratic CM extension in which a place splits

Let `E` be a CM field inside an algebraically closed field `Ω` of characteristic zero, `n ≥ 1` a
natural number and `η ∈ Ω` a root of `X² - X + n`, that is `η (1 - η) = n`. The roots `η` and
`1 - η` are not real, so every complex conjugation of `Ω` swaps them, and `E⟮η⟯` is again a CM
field, of degree at most `2` over `E`.

At a place `A` of `Ω` above `n` (`n` a nonunit of `A`), exactly one of `η` and `1 - η` is a
nonunit, since their sum is `1` and their product is `n`. Hence:

* every element of the decomposition group of `A` over `E` fixes `η`, so it is `E⟮η⟯`-linear;
* the place `u` of `E⟮η⟯` below `A` is not self-conjugate, since complex conjugation swaps `η`
  and `1 - η`;
* if the place `w` of `E` below `u` is self-conjugate, then `u` and its conjugate are two places
  of `E⟮η⟯` over `w`, so `[E⟮η⟯_u : E_w] = 1`.

This reduces statements at self-conjugate places of CM fields, such as the local conditions of the
`ℓ`-adic character of an algebraic Hecke character at places above `ℓ`
(`ShortGRH/GaloisRepresentationsOfUnitaryEigenforms` 6.4 (e)), to places that split, without
changing the decomposition group or the local field.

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

variable {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)

/-- An element is a nonunit of `A` exactly when it is zero or its inverse is not in `A`. -/
theorem mem_nonunits_iff_eq_zero_or_inv_notMem (x : Ω) : x ∈ A.nonunits ↔ x = 0 ∨ x⁻¹ ∉ A := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [mem_nonunits_iff, ← A.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx))]
  simp [hx]

/-- If `x ∈ A` and `x (1 - x)` is a nonunit, exactly one of `x` and `1 - x` is a nonunit. -/
theorem one_sub_mem_nonunits_iff {x : Ω} (hx : x ∈ A) (h : x * (1 - x) ∈ A.nonunits) :
    1 - x ∈ A.nonunits ↔ x ∉ A.nonunits := by
  rw [mem_nonunits_iff] at h ⊢
  rw [mem_nonunits_iff]
  refine ⟨fun h1 h2 ↦ ?_, fun h2 ↦ ?_⟩
  · have := lt_of_le_of_lt (A.valuation.map_add x (1 - x)) (max_lt h2 h1)
    simp at this
  · rwa [map_mul, le_antisymm ((A.valuation_le_one_iff _).2 hx) (not_lt.1 h2), one_mul] at h

variable {A} {K : Type*} [Field K] [Algebra K Ω]

/-- Elements of the decomposition group of `A` preserve the nonunits of `A`. -/
theorem apply_mem_nonunits_iff_of_mem_decompositionSubgroup {g : Ω ≃ₐ[K] Ω}
    (hg : g ∈ A.decompositionSubgroup K) (x : Ω) : g x ∈ A.nonunits ↔ x ∈ A.nonunits := by
  rw [mem_nonunits_iff_eq_zero_or_inv_notMem, mem_nonunits_iff_eq_zero_or_inv_notMem,
    map_eq_zero_iff _ g.injective, ← map_inv₀, (mem_decompositionSubgroup_iff A g).1 hg]

variable {n : ℕ} {η : Ω}

/-- **The decomposition group of a place above `n` fixes a root `η` of `X² - X + n`**: it permutes
the roots `η` and `1 - η`, and exactly one of them is a nonunit. -/
theorem apply_eq_self_of_mul_one_sub_eq (hη : η * (1 - η) = n) (hn : (n : Ω) ∈ A.nonunits)
    {g : Ω ≃ₐ[K] Ω} (hg : g ∈ A.decompositionSubgroup K) : g η = η := by
  have hgη : g η * (1 - g η) = n := by simpa using congrArg g hη
  have : (g η - η) * (g η - (1 - η)) = 0 := by linear_combination hη - hgη
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · have h1 := A.one_sub_mem_nonunits_iff (A.mem_of_isIntegral_int
      (TauCeti.isIntegral_of_mul_one_sub_eq hη)) (hη ▸ hn)
    have h2 := apply_mem_nonunits_iff_of_mem_decompositionSubgroup hg η
    rw [sub_eq_zero.1 h, h1] at h2
    exact (iff_not_self h2.symm).elim

/-- The decomposition group over `K` of a place above `n` consists of `K⟮η⟯`-linear
automorphisms, for a root `η` of `X² - X + n`. -/
theorem exists_restrictScalars_eq_of_mul_one_sub_eq (hη : η * (1 - η) = n)
    (hn : (n : Ω) ∈ A.nonunits) :
    ∀ g ∈ A.decompositionSubgroup K, ∃ g' : Ω ≃ₐ[K⟮η⟯] Ω, g'.restrictScalars K = g := by
  intro g hg
  have hφ := adjoin_algHom_ext (F := K) (s := {η}) (φ₁ := (g : Ω →ₐ[K] Ω).comp K⟮η⟯.val)
    (φ₂ := K⟮η⟯.val) (by rintro _ rfl; simpa using apply_eq_self_of_mul_one_sub_eq hη hn hg)
  exact ⟨AlgEquiv.ofCommutes g.toRingEquiv fun x ↦ by simpa using DFunLike.congr_fun hφ x,
    AlgEquiv.ext fun _ ↦ rfl⟩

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
  have hint := (isIntegral_of_mul_one_sub_eq (R := Ω) hη).tower_top (A := E)
  rw [adjoin.finrank hint]
  have hp : (X ^ 2 - X + C (n : E)).natDegree = 2 := by compute_degree!
  have hp0 : X ^ 2 - X + C (n : E) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have haev : aeval η (X ^ 2 - X + C (n : E)) = 0 := by
    simp only [map_add, map_sub, map_pow, aeval_X, map_natCast]
    linear_combination -hη
  have := minpoly.degree_le_of_ne_zero E η hp0 haev
  rw [degree_eq_natDegree (minpoly.ne_zero hint), degree_eq_natDegree hp0, hp] at this
  exact_mod_cast this

/-- `E⟮η⟯` is a number field when `E` is, for a root `η` of `X² - X + n`. -/
theorem numberField_adjoin_of_mul_one_sub_eq [NumberField E] (hη : η * (1 - η) = n) :
    NumberField E⟮η⟯ :=
  have := finiteDimensional_adjoin_of_mul_one_sub_eq E hη
  .of_module_finite E _

variable [CharZero Ω]

/-- A complex conjugation of `Ω` sends a root `η` of `X² - X + n`, `n ≥ 1`, to `1 - η`: the roots
are not real. -/
theorem apply_eq_one_sub_of_mul_one_sub_eq (hn : 0 < n) (hη : η * (1 - η) = n) {c : Gal(Ω/ℚ)}
    (hc : c ∈ complexConjugations Ω) : c η = 1 - η := by
  have hcη : c η * (1 - c η) = n := by simpa using congrArg c hη
  have : (c η - η) * (c η - (1 - η)) = 0 := by linear_combination hη - hcη
  refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun h ↦ ?_)
  obtain ⟨ι, hι⟩ := mem_complexConjugations_iff.1 hc
  have hstar : star (ι η) = ι η := by rw [← hι.eq, sub_eq_zero.1 h]
  have him : (ι η).im = 0 := Complex.conj_eq_iff_im.1 hstar
  have hre := congrArg Complex.re (congrArg ι hη)
  simp only [map_mul, map_sub, map_one, map_natCast, Complex.mul_re, Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im, him, Complex.natCast_re] at hre
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg ((ι η).re - 1 / 2)]

/-- **`E⟮η⟯` is a CM field** for a CM field `E` and a root `η` of `X² - X + n`, `n ≥ 1`: complex
conjugations agree on `E` and send `η` to `1 - η`. -/
theorem isCMField_adjoin_of_mul_one_sub_eq [Normal ℚ Ω] [NumberField E] [IsCMField E]
    (hn : 0 < n) (hη : η * (1 - η) = n) : IsCMField E⟮η⟯ := by
  have := numberField_adjoin_of_mul_one_sub_eq E hη
  have : IsTotallyComplex E⟮η⟯ := isTotallyComplex_of_algebra (F := E) E⟮η⟯
  refine ((isTotallyReal_or_isCMField_iff E⟮η⟯.val.toRingHom).2
    fun c₁ hc₁ c₂ hc₂ x ↦ ?_).resolve_left IsTotallyComplex.not_isTotallyReal
  let d : Ω ≃ₐ[E] Ω := AlgEquiv.ofCommutes ((c₂ : Ω ≃+* Ω).trans (c₁ : Ω ≃+* Ω)) fun e ↦ by
    simp [apply_eq_complexConj_of_isCMField hc₂ (algebraMap E Ω),
      apply_eq_complexConj_of_isCMField hc₁ (algebraMap E Ω)]
  have hφ := adjoin_algHom_ext (F := E) (s := {η}) (φ₁ := (d : Ω →ₐ[E] Ω).comp E⟮η⟯.val)
    (φ₂ := E⟮η⟯.val) (by
      rintro _ rfl
      simp [d, apply_eq_one_sub_of_mul_one_sub_eq hn hη hc₂,
        apply_eq_one_sub_of_mul_one_sub_eq hn hη hc₁])
  simpa [d] using DFunLike.congr_fun hφ x

variable [Normal ℚ Ω] [NumberField E⟮η⟯] [IsCMField E⟮η⟯]

/-- Complex conjugation of `E⟮η⟯` sends `η` to `1 - η`. -/
theorem complexConj_gen_of_mul_one_sub_eq (hn : 0 < n) (hη : η * (1 - η) = n) :
    complexConj E⟮η⟯ (AdjoinSimple.gen E η) = 1 - AdjoinSimple.gen E η := by
  obtain ⟨c, hc⟩ := complexConjugations_nonempty Ω
  have := apply_eq_complexConj_of_isCMField hc E⟮η⟯.val.toRingHom (AdjoinSimple.gen E η)
  refine Subtype.ext ?_
  simpa [apply_eq_one_sub_of_mul_one_sub_eq hn hη hc] using this.symm

/-- **The place of `E⟮η⟯` below a place above `n` is not self-conjugate**: exactly one of `η` and
`1 - η` is a nonunit there, and complex conjugation swaps them. -/
theorem conjPlace_ne_of_mul_one_sub_eq (hn : 0 < n) (hη : η * (1 - η) = n)
    {A : ValuationSubring Ω} (hA : (n : Ω) ∈ A.nonunits)
    {u : HeightOneSpectrum (𝓞 E⟮η⟯)} (hu : A.LiesOver u) : u.conjPlace ≠ u := by
  intro hu'
  have hv := u.valuation_conjPlace (AdjoinSimple.gen E η)
  rw [hu', complexConj_gen_of_mul_one_sub_eq E hn hη] at hv
  have h1 := A.one_sub_mem_nonunits_iff (A.mem_of_isIntegral_int
    (isIntegral_of_mul_one_sub_eq hη)) (hη ▸ hA)
  have e1 : 1 - η ∈ A.nonunits ↔ u.valuation E⟮η⟯ (1 - AdjoinSimple.gen E η) < 1 := by
    simpa using ValuationSubring.LiesOver.algebraMap_mem_nonunits_iff A hu
      (1 - AdjoinSimple.gen E η)
  have e2 : η ∈ A.nonunits ↔ u.valuation E⟮η⟯ (AdjoinSimple.gen E η) < 1 :=
    ValuationSubring.LiesOver.algebraMap_mem_nonunits_iff A hu (AdjoinSimple.gen E η)
  rw [e1, e2, hv] at h1
  exact iff_not_self h1

end TauCeti.NumberField

namespace IsDedekindDomain.HeightOneSpectrum

open _root_.NumberField
open scoped AdicCompletionExtension

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

/-- The place below `u` is `w` when `u` lies over `w`. -/
theorem under_eq_of_liesOver {w : HeightOneSpectrum (𝓞 E)} (u : HeightOneSpectrum (𝓞 L))
    [h : u.asIdeal.LiesOver w.asIdeal] : u.under (𝓞 E) = w :=
  HeightOneSpectrum.ext h.over.symm

variable [NumberField E] [IsCMField E] [NumberField L] [IsCMField L]

/-- The conjugate of a place over a self-conjugate place lies over it. -/
theorem liesOver_conjPlace {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace = w)
    (u : HeightOneSpectrum (𝓞 L)) [u.asIdeal.LiesOver w.asIdeal] :
    u.conjPlace.asIdeal.LiesOver w.asIdeal := by
  have h := u.under_conjPlace_eq_conjPlace_under (K := E)
  rw [under_eq_of_liesOver (w := w) u, hw] at h
  exact ⟨congrArg HeightOneSpectrum.asIdeal h.symm⟩

/-- **Local degree one.** If `[L : E] ≤ 2`, a place `u` of `L` with `conj u ≠ u` over a place `w`
of `E` with `conj w = w` has `[L_u : E_w] = 1`: `u` and `conj u` are two places over `w`, and the
local degrees above `w` add up to `[L : E]`. -/
theorem finrank_adicCompletion_eq_one_of_conjPlace_ne (hL : Module.finrank E L ≤ 2)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace = w) (u : HeightOneSpectrum (𝓞 L))
    [u.asIdeal.LiesOver w.asIdeal] (hu : u.conjPlace ≠ u) :
    Module.finrank (w.adicCompletion E) (u.adicCompletion L) = 1 := by
  classical
  let _ : Fintype {x : HeightOneSpectrum (𝓞 L) // x.asIdeal.LiesOver w.asIdeal} :=
    Fintype.ofFinite _
  have hsum := w.sum_finrank_adicCompletion_of_finite (K := E) (B := 𝓞 L) (L := L)
  have := liesOver_conjPlace hw u
  have hpos (x : HeightOneSpectrum (𝓞 L)) [x.asIdeal.LiesOver w.asIdeal] :
      0 < Module.finrank (w.adicCompletion E) (x.adicCompletion L) := by
    rw [w.finrank_adicCompletion_of_finite (K := E) (L := L) x]
    exact Nat.mul_pos (Ideal.ramificationIdx_pos_of_isDedekindDomain' x.asIdeal w.ne_bot)
      (Ideal.inertiaDeg_pos x.asIdeal (𝓞 E))
  have hle := Finset.add_le_sum (f := fun x : {x : HeightOneSpectrum (𝓞 L) //
      x.asIdeal.LiesOver w.asIdeal} ↦ Module.finrank (w.adicCompletion E) (x.val.adicCompletion L))
    (s := Finset.univ) (i := ⟨u, inferInstance⟩) (j := ⟨u.conjPlace, this⟩)
    (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ _) (Finset.mem_univ _) (fun h ↦ hu (congrArg Subtype.val h).symm)
  have h1 := hpos u
  have h2 := hpos u.conjPlace
  simp only at hle
  omega

end IsDedekindDomain.HeightOneSpectrum
