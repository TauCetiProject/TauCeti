/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt.HaarChar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.NormedField
import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SelfAdjoint
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Borel
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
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
modulus of a unit is the product of the norms of its components. The restriction of finite adeles to
`T` reads the places of `T` (`TauCeti.ReadsAt`), with extension by zero as section. Hence `O_T` is
open and compact, and a character `ψ` of the finite adeles for which the integral finite adeles are
self-dual gives a character of `E_T` for which `O_T` is self-dual: extend an element of `E_T` by
zero and apply `ψ`. If `ϖ` generates the different of
`E`, then `x ↦ ψ_f(-x/ϖ)` is such a character, where `ψ_f` is the standard character of the finite
adeles. If moreover `ϖ` is purely imaginary, the character is trivial on the traces `x + conj x`.

The remaining data are an integral element of trace one, one of norm `-1` and an integral skew
square root of `-1`. Weil data of `E` (`TauCeti.WeilData`) give the first, the algebraic integer
`(1 - j⁻¹)/2`. The other two exist when `E` contains a primitive fourth root of unity `ζ₄` and a
primitive seventh one, for instance when it contains a primitive `5040`-th root of unity: `-1` is
then a norm from the integral finite adeles, and `ζ₄` is the square root, which also serves as the
skew unit of the place.

## Main definitions

* `NumberField.IsCMField.CompletionsAt.integers S`: the ring of integers `O_T` of `E_T`.

## Main results

* `NumberField.IsCMField.CompletionsAt.readsAt_restrict`: the restriction `𝔸_f → E_T` reads the
  places of `T`, with integers `O_T`.
* `NumberField.IsCMField.CompletionsAt.isOpen_integers`,
  `NumberField.IsCMField.CompletionsAt.isCompact_integers`,
  `NumberField.IsCMField.CompletionsAt.star_mem_integers`,
  `NumberField.IsCMField.CompletionsAt.isValuationPair_integers`: `O_T` is open, compact, stable
  under conjugation and a valuation pair in `E_T`.
* `NumberField.IsCMField.CompletionsAt.ae_isUnit`: almost every element of `E_T` is a unit.
* `NumberField.IsCMField.CompletionsAt.forall_extendByZero_mul_eq_one_iff`: `O_T` is self-dual for
  the character induced by a character for which the integral finite adeles are self-dual.
* `NumberField.IsCMField.CompletionsAt.ψ_add_star_eq_one`: the character `x ↦ ψ_f(-x/ϖ)`, for a
  purely imaginary `ϖ`, is trivial on the traces `x + conj x`.
* `NumberField.IsCMField.CompletionsAt.finiteAdeleAddChar_inv_two_smul_mul_eq`: for this character
  `ψ_T`, an element `τ` of trace one, a skew `b ∈ E_T` and a self-adjoint `y ∈ 𝔸_f`,
  `ψ_f((-b/ϖ) y / 2) = ψ_T(τ b y_T)`.
* `NumberField.IsCMField.CompletionsAt.exists_isFinitePlace`: `E_T` is a finite place, given the
  character and the elements that a finite place needs.
* `NumberField.IsCMField.CompletionsAt.exists_isFinitePlace_of_isPrimitiveRoot`: if `E` contains
  primitive fourth and seventh roots of unity, then `E_T` is a finite place for every element of
  trace one in `O_T` and every character of the finite adeles for which the integral ones are
  self-dual.
* `NumberField.IsCMField.CompletionsAt.exists_isFinitePlace_of_weilData`: for Weil data of such a
  field and a purely imaginary generator `ϖ` of the different, `E_T` is a finite place with
  character `x ↦ ψ_f(-x/ϖ)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory* (1967), §2.2.

The statement follows `New.Filling.exists_integralPlace` in
`src/New/Spanning/MainTerm/FillingLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). `finiteAdeleAddChar_inv_two_smul_mul_eq` is
adapted from `New.Filling.ψf_adelicFrequency_mul` in
`src/New/Spanning/MainTerm/SiegelTopBound.lean` there.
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

variable (S) in
/-- The restriction `𝔸_f → E_T` reads the places of `T`, with the integers `O_T` and extension by
zero as section: the restriction of `a` is integral exactly when `a` is integral at `T`. -/
theorem readsAt_restrict : ReadsAt (integers S) (conjClosure S) (restrict S) where
  mem_iff a := by
    rw [mem_integers, FiniteAdeleRing.indicatorOne_mul_mem_integralAdeles_iff]
    simp
  continuous := continuous_restrict S
  exists_section := ⟨(extendByZero S : CompletionsAt E S →+ 𝔸ᶠ[E]), continuous_extendByZero S,
    restrict_extendByZero, extendByZero_restrict⟩

/-- The restriction of an integral finite adele is integral. -/
theorem restrict_mem_integers {a : 𝔸ᶠ[E]} (ha : a ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    restrict S a ∈ integers S :=
  (readsAt_restrict S).map_mem_of_mem ha

/-- Conjugation preserves the integers of `E_T`. -/
theorem star_mem_integers {y : CompletionsAt E S} (hy : y ∈ integers S) : star y ∈ integers S := by
  rw [star_def]
  exact restrict_mem_integers
    (star_mem_integralAdeles_iff.2 (extendByZero_mem_integralAdeles_iff.2 hy))

variable (S)

/-- The integers of `E_T` are open. -/
theorem isOpen_integers : IsOpen (integers S : Set (CompletionsAt E S)) :=
  (readsAt_restrict S).isOpen

/-- The integers of `E_T` are compact. -/
theorem isCompact_integers : IsCompact (integers S : Set (CompletionsAt E S)) := by
  have (w : HeightOneSpectrum (𝓞 E)) : CompactSpace (w.adicCompletionIntegers E) :=
    w.compactSpace_adicCompletionIntegers
  exact (readsAt_restrict S).isCompact

/-- The integers of `E_T` are a valuation pair. -/
theorem isValuationPair_integers : (integers S).IsValuationPair :=
  (FiniteAdeleRing.isValuationPair_piIntegers E (conjClosure S)).comap (equivPi S).injective
    fun x _ ↦ (equivPi S).surjective x

/-- Some topologically nilpotent integer of `E_T` is a unit. -/
theorem exists_unit_mem_integers_isTopologicallyNilpotent :
    ∃ ϖ : (CompletionsAt E S)ˣ, (ϖ : CompletionsAt E S) ∈ integers S ∧
      IsTopologicallyNilpotent (ϖ : CompletionsAt E S) := by
  choose x hx using fun w : ↥(conjClosure S) ↦ exists_unit_valued_eq_exp E w.val (-1)
  have hx₁ (w) : Valued.v (x w : w.val.adicCompletion E) < 1 := by simp [hx, ← WithZero.exp_zero]
  let u : (CompletionsAt E S)ˣ :=
    Units.mapEquiv (equivPi S).symm.toMulEquiv (MulEquiv.piUnits.symm x)
  have hu (w) : (u : CompletionsAt E S) w = x w := by simp [u]
  refine ⟨u, mem_integers.2 fun w ↦ ?_, ?_⟩
  · rw [hu, mem_adicCompletionIntegers]
    exact (hx₁ w).le
  · have h : IsTopologicallyNilpotent (equivPi S u) := by
      rw [IsTopologicallyNilpotent, tendsto_pi_nhds]
      intro w
      simpa [hu] using Valued.tendsto_zero_pow_of_v_lt_one (hx₁ w)
    simpa using h.map (φ := (equivPi S).symm) (continuous_equivPi_symm S)

/-! ### The Haar measure -/

/-- Almost every element of `E_T` is a unit, for Haar measure. -/
theorem ae_isUnit [MeasurableSpace (CompletionsAt E S)] [BorelSpace (CompletionsAt E S)]
    (μ : Measure (CompletionsAt E S)) [μ.IsAddHaarMeasure] : ∀ᵐ y ∂μ, IsUnit y := by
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
  let e := continuousAddEquivPi (E := E) S
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨g, hg, hgu⟩ := exists_locallyIntegrable_inv_distribHaarChar_le_pi
    (fun w : ↥(conjClosure S) ↦ w.val.distribHaarChar_adicCompletion_eq_nnnorm (K := E))
    (μ.map e)
  refine ⟨g ∘ e, (locallyIntegrable_map_homeomorph e.toHomeomorph).1 hg, fun u ↦ ?_⟩
  have hv : e u = (Units.map (equivPi S).toMonoidHom u : _) := by
    simp [e, coe_continuousAddEquivPi]
  rw [distribHaarChar_eq_distribHaarChar_equivPi, Function.comp_apply, hv]
  exact hgu _

/-! ### Characters -/

variable {S}

/-- Let `Ô` be self-dual for the character `ψ` of the finite adeles. Then `O_T` is self-dual for the
character `y ↦ ψ(y)` of `E_T`, where `y` is extended by zero. -/
theorem forall_extendByZero_mul_eq_one_iff {ψ : AddChar 𝔸ᶠ[E] Circle}
    (hψ : ∀ z, (∀ u ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E, ψ (z * u) = 1) ↔
      z ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (a : CompletionsAt E S) :
    (∀ r ∈ integers S, ψ (extendByZero S (r * a)) = 1) ↔ a ∈ integers S := by
  have h (y : CompletionsAt E S) :
      ψ (extendByZero S y) = (readsAt_restrict S).addChar ψ y := by
    rw [← (readsAt_restrict S).compAddMonoidHom_eq_addChar ψ
      (extendByZero S : CompletionsAt E S →+ 𝔸ᶠ[E]) extendByZero_restrict]
    simp
  simp only [h, mul_comm _ a]
  exact (readsAt_restrict S).forall_addChar_mul_eq_one_iff ψ hψ a

/-- If the character of the place `P` on `E_T` is `ψ_T(x) = ψ_f(-x/ϖ)` for a purely imaginary
`ϖ ∈ E`, `x` extended by zero, then `ψ_T` is trivial on the traces `x + conj x`. -/
theorem ψ_add_star_eq_one [MeasureSpace (CompletionsAt E S)]
    {P : HermitianPlace (CompletionsAt E S)} {ϖ : E} (hϖ : star ϖ = -ϖ)
    (hψ : ∀ x, P.ψ x =
      GlobalNumberFields.finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    (x : CompletionsAt E S) : P.ψ (x + star x) = 1 := by
  rw [hψ]
  refine GlobalNumberFields.finiteAdeleAddChar_eq_one_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 ?_)
  rw [map_add, extendByZero_star, star_mul', star_neg, star_add, star_star,
    TauCeti.NumberField.IsCMField.star_algebraMap_inv_of_star_eq_neg hϖ, add_comm (star _)]
  ring

/-- **The adelic frequency of a skew element.** Let `P` be a place structure on `E_T` whose
character is `ψ_T(x) = ψ_f(-x/ϖ)` for a purely imaginary `ϖ ∈ E`, `x` extended by zero. For a skew
`b ∈ E_T` and a self-adjoint `y ∈ 𝔸_f`, `ψ_f((-b/ϖ) y / 2) = ψ_T(τ b y_T)`, where `-b/ϖ` is
extended by zero and `τ = P.τ` has trace one. -/
theorem finiteAdeleAddChar_inv_two_smul_mul_eq [MeasureSpace (CompletionsAt E S)]
    {P : HermitianPlace (CompletionsAt E S)} {ϖ : E} (hϖ : star ϖ = -ϖ)
    (hψ : ∀ x, P.ψ x =
      GlobalNumberFields.finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ ϖ⁻¹))
    {b : CompletionsAt E S} (hb : star b = -b) {y : 𝔸ᶠ[E]} (hy : star y = y) :
    GlobalNumberFields.finiteAdeleAddChar E
        ((2 : E)⁻¹ • (-extendByZero S b * algebraMap E _ ϖ⁻¹ * y)) =
      P.ψ (P.τ * b * restrict S y) := by
  have key : extendByZero S (P.τ * b * restrict S y) +
      extendByZero S (star P.τ * b * restrict S y) = extendByZero S b * y := by
    rw [← map_add, ← add_mul, ← add_mul, P.τ_add_star, one_mul, extendByZero_mul_restrict]
  have hs : star (-extendByZero S (P.τ * b * restrict S y) * algebraMap E _ ϖ⁻¹) =
      -extendByZero S (star P.τ * b * restrict S y) * algebraMap E _ ϖ⁻¹ := by
    rw [star_mul', star_neg, ← extendByZero_star, star_mul', star_mul', hb, ← restrict_star, hy,
      TauCeti.NumberField.IsCMField.star_algebraMap_inv_of_star_eq_neg hϖ]
    simp only [mul_neg, neg_mul, map_neg, neg_neg]
  have hsum : -extendByZero S b * algebraMap E _ ϖ⁻¹ * y =
      -extendByZero S (P.τ * b * restrict S y) * algebraMap E _ ϖ⁻¹ +
        star (-extendByZero S (P.τ * b * restrict S y) * algebraMap E _ ϖ⁻¹) := by
    rw [hs]
    linear_combination algebraMap E 𝔸ᶠ[E] ϖ⁻¹ * key
  rw [hsum, GlobalNumberFields.finiteAdeleAddChar_inv_two_smul_add_star, hψ]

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

/-- **Roots of unity make the completions at `T` a finite place.** Let the CM field `E` contain a
primitive fourth root of unity `ζ₄` and a primitive seventh one, let `Ô` be self-dual for the
character `ψ` of the finite adeles, and let `τ ∈ O_T` have trace one. If Haar measure gives `O_T`
volume one, then `E_T` is a finite place with integers `O_T`. Its character is `ψ` on the extension
by zero, its element of trace one is `τ`, and its skew unit is the image of `ζ₄`. -/
theorem exists_isFinitePlace_of_isPrimitiveRoot {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hvol : volume (integers S : Set (CompletionsAt E S)) = 1)
    {τ : CompletionsAt E S} (hτ : τ + star τ = 1) (hτO : τ ∈ integers S)
    {ψ : AddChar 𝔸ᶠ[E] Circle}
    (hψ : ∀ z, (∀ u ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E, ψ (z * u) = 1) ↔
      z ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    ∃ P : HermitianPlace (CompletionsAt E S), P.IsFinitePlace (integers S) ∧
      (∀ y, P.ψ y = ψ (extendByZero S y)) ∧ P.τ = τ ∧
      (P.δ : CompletionsAt E S) = algebraMap E _ ζ₄ := by
  -- `ζ₄` is an integral skew square root of `-1`, as conjugation inverts roots of unity
  let i := algebraMap E (CompletionsAt E S) ζ₄
  have hζ : star ζ₄ = -ζ₄ := by
    rw [star_eq_complexConj, complexConj_eq_inv_of_pow_eq_one four_ne_zero h₄.pow_eq_one]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, h₄.sq_eq_neg_one, neg_neg])
  have hi : star i = -i := by rw [← algebraMap_star_comm, hζ, map_neg]
  have hi' : i * i = -1 := by rw [← map_mul, ← sq, h₄.sq_eq_neg_one, map_neg, map_one]
  have hiO : algebraMap E (CompletionsAt E S) ζ₄ ∈ integers S := by
    rw [algebraMap_def]
    exact restrict_mem_integers <| (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff _).2
      ⟨⟨ζ₄, h₄.isIntegral four_pos⟩, RingOfIntegers.map_mk _ _⟩
  -- `-1` is the norm of an integral finite adele
  obtain ⟨ν, hν⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  let c : CompletionsAt E S := restrict S (ν : FiniteAdeleRing.integralAdeles (𝓞 E) E)
  have hc : star c * c = -1 := by
    rw [← restrict_star, ← map_mul, coe_star_mul_self_eq_neg_one hν, map_neg, map_one]
  have hcO : c ∈ integers S :=
    restrict_mem_integers (ν : FiniteAdeleRing.integralAdeles (𝓞 E) E).property
  let δ : (CompletionsAt E S)ˣ :=
    ⟨i, -i, by rw [mul_neg, hi', neg_neg], by rw [neg_mul, hi', neg_neg]⟩
  obtain ⟨P, hP, hPψ, hPτ, hPδ⟩ := exists_isFinitePlace hvol hτ hτO (δ := δ)
    (ψ := ψ.compAddMonoidHom (extendByZero S : CompletionsAt E S →+ 𝔸ᶠ[E]))
    hi hiO (neg_mem hiO) (forall_extendByZero_mul_eq_one_iff hψ) ⟨c, hcO, hc⟩ ⟨i, hiO, hi, hi'⟩
  exact ⟨P, hP, fun y ↦ by simp [hPψ], hPτ, by rw [hPδ, Units.val_mk]⟩

/-- **The completions at `T` as a finite place with character `x ↦ ψ_f(-x/ϖ)`.** Let `W` be Weil
data for the CM field `E`, let `E` contain a primitive fourth root of unity `ζ₄` and a primitive
seventh one, for instance a primitive `5040`-th root of unity, and let `ϖ` be a purely imaginary
generator of the different of `E`. If Haar measure gives `O_T` volume one, then `E_T` is a finite
place with integers `O_T`. Its character is `x ↦ ψ_f(-x/ϖ)` on the extension by zero, where `ψ_f` is
the standard character of the finite adeles; it is trivial on the traces `x + conj x`, as `ϖ` is
purely imaginary. The element of trace one is the image of `W.traceOne`, and the skew unit is the
image of `ζ₄`. -/
theorem exists_isFinitePlace_of_weilData {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {ϖ : 𝓞 E}
    (hϖ : ringOfIntegersComplexConj E ϖ = -ϖ) (h_diff : differentIdeal ℤ (𝓞 E) = Ideal.span {ϖ})
    (hvol : volume (integers S : Set (CompletionsAt E S)) = 1) :
    ∃ P : HermitianPlace (CompletionsAt E S), P.IsFinitePlace (integers S) ∧
      (∀ x, P.ψ x =
        GlobalNumberFields.finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ (ϖ : E)⁻¹)) ∧
      (∀ x, P.ψ (x + star x) = 1) ∧
      P.τ = algebraMap E _ W.traceOne ∧ (P.δ : CompletionsAt E S) = algebraMap E _ ζ₄ := by
  let ψ : AddChar 𝔸ᶠ[E] Circle :=
    (GlobalNumberFields.finiteAdeleAddChar E).mulShift (-algebraMap E _ (ϖ : E)⁻¹)
  have hψ (z : 𝔸ᶠ[E]) : ψ z =
      GlobalNumberFields.finiteAdeleAddChar E (-z * algebraMap E _ (ϖ : E)⁻¹) := by
    rw [AddChar.mulShift_apply, neg_mul_comm, mul_comm]
  obtain ⟨P, hP, hPψ, hPτ, hPδ⟩ := exists_isFinitePlace_of_isPrimitiveRoot (S := S) h₄ h₇ hvol
    (τ := algebraMap E _ W.traceOne) (ψ := ψ)
    (by rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one])
    (by rw [algebraMap_def]; exact restrict_mem_integers W.algebraMap_traceOne_mem_integralAdeles)
    (by simpa only [hψ] using
      GlobalNumberFields.forall_finiteAdeleAddChar_neg_mul_inv_eq_one_iff h_diff)
  have hϖ' : star (ϖ : E) = -ϖ := by
    rw [star_eq_complexConj, ← coe_ringOfIntegersComplexConj, hϖ, RingOfIntegers.coe_eq_algebraMap,
      map_neg]
  have hPϖ (x : CompletionsAt E S) : P.ψ x =
      GlobalNumberFields.finiteAdeleAddChar E (-extendByZero S x * algebraMap E _ (ϖ : E)⁻¹) := by
    rw [hPψ, hψ]
  exact ⟨P, hP, hPϖ, ψ_add_star_eq_one hϖ' hPϖ, hPτ, hPδ⟩

end Place

end NumberField.IsCMField.CompletionsAt
