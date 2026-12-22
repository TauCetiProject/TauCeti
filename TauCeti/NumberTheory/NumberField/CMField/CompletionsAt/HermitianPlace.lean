/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.NormedField
import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Borel
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The completions of a CM field at finitely many places as a finite place

Let `E` be a CM field, `S` a finite set of finite places of `E` and `T = S ∪ conj S`. The product
`E_T` of the completions of `E` at the places of `T`
(`NumberField.IsCMField.CompletionsAt E S`) is a locally compact ring with an involution, and
`O_T = ∏_{w ∈ T} 𝒪_w` is a compact open subring stable under the involution. This file shows that
`E_T` is a finite place with ring of integers `O_T`
(`TauCeti.HermitianPlace.IsFinitePlace`), which makes hermitian analysis available over `E_T`.

The involution can exchange two factors of `E_T`, so `E_T` is treated as one ring with zero
divisors. Almost every element is a unit, as each component is almost everywhere nonzero, and the
modulus of a unit is the product of the norms of its components. A character `ψ` of the finite
adeles for which the integral finite adeles are self-dual gives a character of `E_T` for which `O_T`
is self-dual: extend an element of `E_T` by zero and apply `ψ`. For Weil data of `E`
(`TauCeti.WeilData`) there is such a character, and the algebraic integer `(1 - j⁻¹)/2` is an
element of trace one. The remaining data are an integral element of norm `-1` and an integral
skew square root of `-1`. They exist when `E` contains a primitive fourth root of unity `ζ₄` and a
primitive seventh one, for instance when it contains a primitive `5040`-th root of unity: `-1` is
then a norm from the integral finite adeles, and `ζ₄` is the square root, which also serves as the
skew unit of the place.

## Main definitions

* `NumberField.IsCMField.CompletionsAt.integers S`: the ring of integers `O_T` of `E_T`.

## Main results

* `NumberField.IsCMField.CompletionsAt.isOpen_integers`,
  `NumberField.IsCMField.CompletionsAt.isCompact_integers`,
  `NumberField.IsCMField.CompletionsAt.star_mem_integers`,
  `NumberField.IsCMField.CompletionsAt.isValuationPair_integers`: `O_T` is open, compact, stable
  under conjugation and a valuation pair in `E_T`.
* `NumberField.IsCMField.CompletionsAt.ae_isUnit`: almost every element of `E_T` is a unit.
* `NumberField.IsCMField.CompletionsAt.forall_extendByZero_mul_eq_one_iff`: `O_T` is self-dual for
  the character induced by a character for which the integral finite adeles are self-dual.
* `NumberField.IsCMField.CompletionsAt.exists_isFinitePlace`,
  `NumberField.IsCMField.CompletionsAt.exists_isFinitePlace_of_weilData`: `E_T` is a finite place.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory* (1967), §2.2.

The statement follows `New.Filling.exists_integralPlace` in
`src/New/Spanning/MainTerm/FillingLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory NumberField TauCeti
open scoped NNReal NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  (S : Finset (HeightOneSpectrum (𝓞 E)))

/-! ### The integers -/

/-- The ring of integers `O_T = ∏_{w ∈ T} 𝒪_w` of `E_T`. -/
def integers : Subring (CompletionsAt E S) :=
  (FiniteAdeleRing.piIntegers E (conjClosure S)).comap (equivPi S).toRingHom

variable {S}

/-- An element of `E_T` is integral when all its components are. -/
@[simp]
theorem mem_integers {y : CompletionsAt E S} :
    y ∈ integers S ↔ ∀ w, y w ∈ w.val.adicCompletionIntegers E := by
  simp [integers]

/-- The extension by zero of `y` is an integral finite adele exactly when `y` is integral. -/
theorem extendByZero_mem_integralAdeles_iff {y : CompletionsAt E S} :
    extendByZero S y ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ↔ y ∈ integers S := by
  rw [FiniteAdeleRing.mem_integralAdeles, mem_integers]
  refine ⟨fun h w ↦ by simpa using h w.val, fun h w ↦ ?_⟩
  by_cases hw : w ∈ conjClosure S
  · simpa [hw] using h ⟨w, hw⟩
  · simp [hw]

/-- The restriction of an integral finite adele is integral. -/
theorem restrict_mem_integers {a : 𝔸ᶠ[E]} (ha : a ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    restrict S a ∈ integers S :=
  mem_integers.2 fun w ↦ by simpa using FiniteAdeleRing.mem_integralAdeles.1 ha w.val

/-- Conjugation preserves the integers of `E_T`. -/
theorem star_mem_integers {y : CompletionsAt E S} (hy : y ∈ integers S) : star y ∈ integers S := by
  rw [star_def]
  exact restrict_mem_integers
    (star_mem_integralAdeles_iff.2 (extendByZero_mem_integralAdeles_iff.2 hy))

variable (S)

/-- The integers of `E_T` are the preimage of the integers of the product of the completions. -/
theorem coe_integers : (integers S : Set (CompletionsAt E S)) = continuousAddEquivPi S ⁻¹'
    (FiniteAdeleRing.piIntegers E (conjClosure S) :
      Set (∀ w : ↥(conjClosure S), w.val.adicCompletion E)) := by
  ext y
  simp

/-- The integers of `E_T` are open. -/
theorem isOpen_integers : IsOpen (integers S : Set (CompletionsAt E S)) := by
  rw [coe_integers]
  exact (FiniteAdeleRing.isOpen_piIntegers E (finite_conjClosure S)).preimage
    (continuousAddEquivPi S).continuous

/-- The integers of `E_T` are compact. -/
theorem isCompact_integers : IsCompact (integers S : Set (CompletionsAt E S)) := by
  have (w : ↥(conjClosure S)) : CompactSpace (w.val.adicCompletionIntegers E) :=
    w.val.compactSpace_adicCompletionIntegers
  rw [coe_integers]
  exact (continuousAddEquivPi S).toHomeomorph.isCompact_preimage.2
    (FiniteAdeleRing.isCompact_piIntegers E (conjClosure S))

/-- The integers of `E_T` are a valuation pair. -/
theorem isValuationPair_integers : (integers S).IsValuationPair :=
  (FiniteAdeleRing.isValuationPair_piIntegers E (conjClosure S)).comap (equivPi S).injective
    fun x _ ↦ (equivPi S).surjective x

/-- Some topologically nilpotent integer of `E_T` is a unit. -/
theorem exists_unit_mem_integers_isTopologicallyNilpotent :
    ∃ ϖ : (CompletionsAt E S)ˣ, (ϖ : CompletionsAt E S) ∈ integers S ∧
      IsTopologicallyNilpotent (ϖ : CompletionsAt E S) := by
  choose x hx using fun w : ↥(conjClosure S) ↦
    @NormedField.exists_one_lt_norm _
      (Valued.toNontriviallyNormedField (w.val.adicCompletion E) (WithZero (Multiplicative ℤ)))
  have hx₀ (w) : x w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (hx w))
  let u : (∀ w : ↥(conjClosure S), w.val.adicCompletion E)ˣ :=
    MulEquiv.piUnits.symm fun w ↦ (Units.mk0 (x w) (hx₀ w))⁻¹
  refine ⟨Units.map (equivPi S).symm.toMonoidHom u, mem_integers.2 fun w ↦ ?_, ?_⟩
  · have h : Valued.v (x w)⁻¹ ≤ 1 := Valued.toNormedField.norm_le_one_iff.1 <| by
      simpa using inv_le_one_of_one_le₀ (hx w).le
    simpa [u, mem_adicCompletionIntegers] using h
  · have h : IsTopologicallyNilpotent (u : ∀ w : ↥(conjClosure S), w.val.adicCompletion E) :=
      tendsto_pi_nhds.2 fun w ↦ by
        simpa [u] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (x := (x w)⁻¹) (by simpa using inv_lt_one_of_one_lt₀ (hx w))
    exact h.map (φ := (equivPi S).symm) (continuous_equivPi_symm S)

/-! ### The Haar measure -/

/-- Almost every element of `E_T` is a unit, for Haar measure. -/
theorem ae_isUnit [MeasurableSpace (CompletionsAt E S)] [BorelSpace (CompletionsAt E S)]
    (μ : Measure (CompletionsAt E S)) [μ.IsAddHaarMeasure] : ∀ᵐ y ∂μ, IsUnit y := by
  have := (finite_conjClosure S).to_subtype
  let e := continuousAddEquivPi (E := E) S
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  filter_upwards [ae_of_ae_map e.continuous.aemeasurable (ae_isUnit_pi (μ.map e))] with y hy
  have hy' : IsUnit (equivPi S y) := by rwa [← coe_continuousAddEquivPi]
  exact (MulEquiv.isUnit_map (equivPi S)).1 hy'

/-- The inverse modulus of a unit `u` of `E_T` is at most `g(u)²` for a locally integrable `g`. -/
theorem exists_locallyIntegrable_inv_distribHaarChar_le [MeasurableSpace (CompletionsAt E S)]
    [BorelSpace (CompletionsAt E S)] (μ : Measure (CompletionsAt E S)) [μ.IsAddHaarMeasure] :
    ∃ g : CompletionsAt E S → ℝ, LocallyIntegrable g μ ∧
      ∀ u : (CompletionsAt E S)ˣ, (distribHaarChar (CompletionsAt E S) u)⁻¹ ≤ ‖g u‖₊ ^ 2 := by
  have := (finite_conjClosure S).to_subtype
  let e := continuousAddEquivPi (E := E) S
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨g, hg, hgu⟩ := exists_locallyIntegrable_inv_distribHaarChar_le_pi
    (fun w : ↥(conjClosure S) ↦ w.val.distribHaarChar_adicCompletion_eq_nnnorm (K := E))
    (μ.map e)
  refine ⟨g ∘ e, (locallyIntegrable_map_homeomorph e.toHomeomorph).1 hg, fun u ↦ ?_⟩
  have he (y : CompletionsAt E S) : e y = equivPi S y := congrFun (coe_continuousAddEquivPi S) y
  let v : (∀ w : ↥(conjClosure S), w.val.adicCompletion E)ˣ :=
    Units.map (equivPi S).toMonoidHom u
  have hv : e u = v := he u
  have h_char := e.distribHaarChar_eq u v fun x ↦ by
    rw [he, he]
    exact map_mul (equivPi S) _ _
  rw [h_char, Function.comp_apply, hv]
  exact hgu v

/-! ### Characters -/

variable {S}

/-- Let `Ô` be self-dual for the character `ψ` of the finite adeles. Then `O_T` is self-dual for the
character `y ↦ ψ(y)` of `E_T`, where `y` is extended by zero. -/
theorem forall_extendByZero_mul_eq_one_iff {ψ : AddChar 𝔸ᶠ[E] Circle}
    (hψ : ∀ z, (∀ u ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E, ψ (z * u) = 1) ↔
      z ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (a : CompletionsAt E S) :
    (∀ r ∈ integers S, ψ (extendByZero S (r * a)) = 1) ↔ a ∈ integers S := by
  rw [← extendByZero_mem_integralAdeles_iff, ← hψ]
  refine ⟨fun h u hu ↦ ?_, fun h r hr ↦ ?_⟩
  · rw [← h _ (restrict_mem_integers hu)]
    congr 1
    ext w
    by_cases hw : w ∈ conjClosure S <;> simp [hw, mul_comm]
  · rw [map_mul, mul_comm]
    exact h _ (extendByZero_mem_integralAdeles_iff.2 hr)

/-! ### The finite place -/

section Place

variable [MeasureSpace (CompletionsAt E S)] [BorelSpace (CompletionsAt E S)]
  [(volume : Measure (CompletionsAt E S)).IsAddHaarMeasure]

/-- **The completions at `T` form a finite place.** Let Haar measure on `E_T` give the integers
`O_T` volume one, and let `O_T` be self-dual for the character `ψ`. Suppose that `O_T` contains an
element `τ` of trace one, a skew unit `δ` and its inverse, an element of norm `-1` and a skew square
root of `-1`. Then `E_T` is a finite place with integers `O_T`, character `ψ` and these `τ` and
`δ`. -/
theorem exists_isFinitePlace (hvol : volume (integers S : Set (CompletionsAt E S)) = 1)
    {τ : CompletionsAt E S} (hτ : τ + star τ = 1) (hτO : τ ∈ integers S)
    {δ : (CompletionsAt E S)ˣ} (hδ : star (δ : CompletionsAt E S) = -δ)
    (hδO : (δ : CompletionsAt E S) ∈ integers S) (hδO' : (↑δ⁻¹ : CompletionsAt E S) ∈ integers S)
    {ψ : AddChar (CompletionsAt E S) Circle}
    (hψ : ∀ a, (∀ r ∈ integers S, ψ (r * a) = 1) ↔ a ∈ integers S)
    (hc : ∃ c ∈ integers S, star c * c = -1)
    (hi : ∃ i ∈ integers S, star i = -i ∧ i * i = -1) :
    ∃ P : HermitianPlace (CompletionsAt E S),
      P.IsFinitePlace (integers S) ∧ P.ψ = ψ ∧ P.τ = τ ∧ P.δ = δ :=
  HermitianPlace.exists_isFinitePlace (isOpen_integers S) (isCompact_integers S) hvol
    (fun _ ↦ star_mem_integers) (isValuationPair_integers S) hτ hτO hδ hδO hδO' hψ
    (ae_isUnit S volume) (exists_locallyIntegrable_inv_distribHaarChar_le S volume)
    (exists_unit_mem_integers_isTopologicallyNilpotent S) hc hi

/-- **Weil data make the completions at `T` a finite place.** Let `W` be Weil data for the CM field
`E`, and let `E` contain a primitive fourth root of unity `ζ₄` and a primitive seventh one, for
instance a primitive `5040`-th root of unity. If Haar measure gives `O_T` volume one, then `E_T` is
a finite place with integers `O_T`. Its character is the self-dual character of `W` on the extension
by zero, its element of trace one is the image of `W.traceOne`, and its skew unit is the image of
`ζ₄`. -/
theorem exists_isFinitePlace_of_weilData {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hvol : volume (integers S : Set (CompletionsAt E S)) = 1) :
    ∃ P : HermitianPlace (CompletionsAt E S), P.IsFinitePlace (integers S) ∧
      (∀ y, P.ψ y = W.selfDualAddChar (extendByZero S y)) ∧
      P.τ = algebraMap E _ W.traceOne ∧ (P.δ : CompletionsAt E S) = algebraMap E _ ζ₄ := by
  -- `ζ₄` is an integral skew square root of `-1`, as conjugation inverts roots of unity
  let i := algebraMap E (CompletionsAt E S) ζ₄
  have hζ : star ζ₄ = -ζ₄ := by
    rw [star_eq_complexConj, complexConj_eq_inv_of_pow_eq_one four_ne_zero h₄.pow_eq_one]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, h₄.sq_eq_neg_one, neg_neg])
  have hi : star i = -i := by rw [← algebraMap_star_comm, hζ, map_neg]
  have hi' : i * i = -1 := by rw [← map_mul, ← sq, h₄.sq_eq_neg_one, map_neg, map_one]
  have hiO : i ∈ integers S := restrict_mem_integers <|
    (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff _).2
      ⟨⟨ζ₄, h₄.isIntegral four_pos⟩, rfl⟩
  -- `-1` is the norm of an integral finite adele
  obtain ⟨ν, hν⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  let c : CompletionsAt E S := restrict S (ν : FiniteAdeleRing.integralAdeles (𝓞 E) E)
  have hc : star c * c = -1 := by
    rw [← restrict_star, ← map_mul, coe_star_mul_self_eq_neg_one hν, map_neg, map_one]
  have hcO : c ∈ integers S :=
    restrict_mem_integers (ν : FiniteAdeleRing.integralAdeles (𝓞 E) E).property
  let δ : (CompletionsAt E S)ˣ :=
    ⟨i, -i, by rw [mul_neg, hi', neg_neg], by rw [neg_mul, hi', neg_neg]⟩
  let ψ : AddChar (CompletionsAt E S) Circle :=
    W.selfDualAddChar.compAddMonoidHom (extendByZero S : CompletionsAt E S →+ 𝔸ᶠ[E])
  obtain ⟨P, hP, hPψ, hPτ, hPδ⟩ := exists_isFinitePlace hvol (δ := δ) (ψ := ψ)
    (τ := algebraMap E _ W.traceOne)
    (by rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one])
    (by rw [algebraMap_def]; exact restrict_mem_integers W.algebraMap_traceOne_mem_integralAdeles)
    hi hiO (neg_mem hiO)
    (forall_extendByZero_mul_eq_one_iff W.forall_selfDualAddChar_mul_eq_one_iff)
    ⟨c, hcO, hc⟩ ⟨i, hiO, hi, hi'⟩
  exact ⟨P, hP, fun y ↦ by simp [hPψ, ψ], hPτ, by rw [hPδ]⟩

end Place

end NumberField.IsCMField.CompletionsAt
