/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

/-!
# Places above a split place of an imaginary quadratic subfield

Let `K ⊆ E` be CM fields with `K` imaginary quadratic (`[K : ℚ] = 2`), and let `u` be a finite
place of `K` that splits, `u ≠ conj u`, over the rational prime below it. The places of `E` over
that prime are those over `u` and those over `conj u`, and complex conjugation exchanges the two
kinds (`IsDedekindDomain.HeightOneSpectrum.under_conjPlace_eq_iff_under_ne_of_finrank_eq_two`).
Since `E` is a quadratic extension of its maximal real subfield `E⁺` with Galois group generated
by complex conjugation, the places of `E` over `u` are therefore in bijection with the places of
`E⁺` over the rational prime below `u`, by contraction
(`IsDedekindDomain.HeightOneSpectrum.underMaximalRealSubfieldEquiv`).

For a rational prime `p = u · conj u` split in `K`, the places of `E` over `p` are therefore the
places `𝔭ᵢ` over `u` and their conjugates `conj 𝔭ᵢ`, with the `𝔭ᵢ` indexed by the places of `E⁺`
over `p`. This underlies the local structure of a unitary group at a prime split in `K`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.under_eq_or_under_eq_conjPlace_of_finrank_eq_two`: a place
  of `E` over the rational prime below `u` lies over `u` or over `conj u`.
* `IsDedekindDomain.HeightOneSpectrum.under_conjPlace_eq_iff_under_ne_of_finrank_eq_two`: if `u`
  is split, such a place `v` has `conj v` over `u` exactly when `v` is not over `u`.
* `IsDedekindDomain.HeightOneSpectrum.underMaximalRealSubfieldEquiv`: if `u` is split,
  contraction is a bijection from the places of `E` over `u` onto the places of `E⁺` over the
  rational prime below `u`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), §5.4, p. 740.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter I, §9.
-/

public section

open NumberField NumberField.IsCMField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K E : Type*} [Field K] [NumberField K] [IsCMField K]
  [Field E] [NumberField E] [IsCMField E] [Algebra K E]

omit [NumberField E] [IsCMField E] in
/-- **Places above a place of an imaginary quadratic subfield.** Let `K ⊆ E` be CM fields with
`[K : ℚ] = 2`. A finite place of `E` over the rational prime below a finite place `u` of `K` lies
over `u` or over `conj u`. -/
theorem under_eq_or_under_eq_conjPlace_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    (u : HeightOneSpectrum (𝓞 K)) {v : HeightOneSpectrum (𝓞 E)}
    [v.asIdeal.LiesOver (u.asIdeal.under ℤ)] :
    v.under (𝓞 K) = u ∨ v.under (𝓞 K) = u.conjPlace :=
  (eq_or_eq_conjPlace_of_finrank_eq_two hK u (Q := v.asIdeal.under (𝓞 K))).imp
    (fun h ↦ HeightOneSpectrum.ext h) (fun h ↦ HeightOneSpectrum.ext h)

/-- **Conjugation exchanges the places above a split place and above its conjugate.** Let
`K ⊆ E` be CM fields with `[K : ℚ] = 2` and `u` a finite place of `K` with `conj u ≠ u`. For a
finite place `v` of `E` over the rational prime below `u`, the conjugate `conj v` lies over `u`
exactly when `v` does not. -/
theorem under_conjPlace_eq_iff_under_ne_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    {u : HeightOneSpectrum (𝓞 K)} (hu : u.conjPlace ≠ u) {v : HeightOneSpectrum (𝓞 E)}
    [v.asIdeal.LiesOver (u.asIdeal.under ℤ)] :
    v.conjPlace.under (𝓞 K) = u ↔ v.under (𝓞 K) ≠ u := by
  rw [under_conjPlace_eq_conjPlace_under]
  have : (v.under (𝓞 K)).asIdeal.LiesOver (u.asIdeal.under ℤ) :=
    Ideal.LiesOver.tower_bot v.asIdeal _ _
  exact conjPlace_eq_iff_ne_of_finrank_eq_two hK hu

/-- **The places above a split place of an imaginary quadratic subfield.** Let `K ⊆ E` be CM
fields with `[K : ℚ] = 2`, `E⁺` the maximal real subfield of `E`, and `u` a finite place of `K`
with `conj u ≠ u`. Contraction `v ↦ v ∩ E⁺` is a bijection from the finite places of `E` over `u`
onto the finite places of `E⁺` over the rational prime below `u`. -/
noncomputable def underMaximalRealSubfieldEquiv (hK : Module.finrank ℚ K = 2)
    {u : HeightOneSpectrum (𝓞 K)} (hu : u.conjPlace ≠ u) :
    {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = u} ≃
      {w : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) //
        w.asIdeal.LiesOver (u.asIdeal.under ℤ)} :=
  Equiv.ofBijective
    (fun v ↦ ⟨v.val.under (𝓞 (maximalRealSubfield E)),
      by
        obtain ⟨v, rfl⟩ := v
        exact Ideal.LiesOver.tower_bot v.asIdeal _ _⟩) <| by
    refine ⟨fun v v' h ↦ Subtype.ext ?_, fun w ↦ ?_⟩
    · -- two places of `E` over the same place of `E⁺` are equal or conjugate, and conjugate
      -- places lie over `u` and `conj u ≠ u`
      refine (under_eq_under_iff_eq_or_eq_conjPlace.mp (congrArg Subtype.val h)).resolve_right
        fun hvv' ↦ hu ?_
      calc u.conjPlace = (v'.val.under (𝓞 K)).conjPlace := by rw [v'.property]
        _ = v'.val.conjPlace.under (𝓞 K) := (under_conjPlace_eq_conjPlace_under _).symm
        _ = u := by rw [← hvv', v.property]
    · -- a place of `E` over `w` lies over `u` or `conj u`; in the second case take its conjugate
      obtain ⟨w, hw⟩ := w
      obtain ⟨v₀, rfl⟩ := under_surjective (𝓞 (maximalRealSubfield E)) (𝓞 E) w
      have : v₀.asIdeal.LiesOver (u.asIdeal.under ℤ) :=
        .trans v₀.asIdeal (v₀.under (𝓞 (maximalRealSubfield E))).asIdeal _
      rcases under_eq_or_under_eq_conjPlace_of_finrank_eq_two hK u (v := v₀) with h | h
      · exact ⟨⟨v₀, h⟩, rfl⟩
      · refine ⟨⟨v₀.conjPlace, ?_⟩, Subtype.ext (under_conjPlace v₀)⟩
        rw [under_conjPlace_eq_conjPlace_under, h, conjPlace_conjPlace]

/-- `underMaximalRealSubfieldEquiv` is contraction to the maximal real subfield. -/
@[simp]
theorem coe_underMaximalRealSubfieldEquiv_apply (hK : Module.finrank ℚ K = 2)
    {u : HeightOneSpectrum (𝓞 K)} (hu : u.conjPlace ≠ u)
    (v : {v : HeightOneSpectrum (𝓞 E) // v.under (𝓞 K) = u}) :
    (underMaximalRealSubfieldEquiv hK hu v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) =
      v.val.under (𝓞 (maximalRealSubfield E)) :=
  (rfl)

/-- The inverse of `underMaximalRealSubfieldEquiv` sends a place `w` of `E⁺` to the place of `E`
over `u` lying over `w`. -/
@[simp]
theorem under_coe_underMaximalRealSubfieldEquiv_symm_apply (hK : Module.finrank ℚ K = 2)
    {u : HeightOneSpectrum (𝓞 K)} (hu : u.conjPlace ≠ u)
    (w : {w : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) //
      w.asIdeal.LiesOver (u.asIdeal.under ℤ)}) :
    ((underMaximalRealSubfieldEquiv hK hu).symm w).val.under (𝓞 (maximalRealSubfield E)) =
      w.val := by
  rw [← coe_underMaximalRealSubfieldEquiv_apply hK hu, Equiv.apply_symm_apply]

end IsDedekindDomain.HeightOneSpectrum
