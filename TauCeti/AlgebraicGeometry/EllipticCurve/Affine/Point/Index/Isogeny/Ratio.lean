/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.KummerRatio
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# The product of local Kummer ratios

For an isogeny `φ : E₁ → E₂` over a fraction field `K`, its finite local Kummer ratio at `v` is
`[E₂(K_v) : φ E₁(K_v)] / #E₁(K_v)[φ]`. It is positive when the residue field is finite and the
degree is nonzero in the base Dedekind domain. With finite residue fields and degree nonzero
in `K`, the factors are one almost everywhere; over a number field this also holds for the Kummer
ratios over the completions at all places
(`TauCeti.Isogeny.hasFiniteMulSupport_kummerRatio_baseChange_place`). If the residue field at `v`
is finite and `n = deg φ` is nonzero in the Dedekind domain, the local Kummer ratios of `φ` and
its dual `φ̂` at `v` multiply to `#(𝒪_v ⧸ n 𝒪_v)`
(`TauCeti.Isogeny.kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_adicCompletion`).

Over `ℚ`, the product including the real factor is a positive rational number,
`TauCeti.Isogeny.kummerRatioProduct`. This is the local product that enters the global Selmer
ratio formula, not the Kummer ratio on global rational points. No equality with orders of
global Selmer groups is asserted here.

The product is multiplicative under composition. This follows from the kernel–cokernel
index identity at each place; in particular it does not require choices of minimal equations,
differentials, or embeddings of separable closures. A finite set containing the nontrivial
factors computes the product exactly.

The local ratios only depend on the completions up to isomorphism. So the product is also the
finitary product, over all places `v` of `ℚ`, of the Kummer ratios over Mathlib's completions
`ℚ_v` (`TauCeti.Isogeny.kummerRatioProduct_eq_finprod_place`). Families of local conditions over
all places, such as those of the Selmer groups of `φ`, are indexed in that way.

## References

* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* E. F. Schaefer, *Class groups and Selmer groups*, J. Number Theory 56 (1996), §3.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve ValuativeRel NumberField

namespace TauCeti.Isogeny

section Finite

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {W₁ W₂ W₃ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]

/-- The Kummer ratio at a finite prime, using the canonical map to the completion. -/
def finiteKummerRatio (φ : Isogeny W₁.toAffine W₂.toAffine) (v : HeightOneSpectrum R) : ℚ :=
  (φ.map (algebraMap K (v.adicCompletion K))).kummerRatio

/-- The finite local ratio is the Kummer ratio after base change to the completion.
Any completion algebra compatible with the fraction-field tower gives the same map. -/
theorem finiteKummerRatio_def (φ : Isogeny W₁.toAffine W₂.toAffine)
    (v : HeightOneSpectrum R) [Algebra K (v.adicCompletion K)]
    [IsScalarTower R K (v.adicCompletion K)] :
    φ.finiteKummerRatio v = (φ.map (algebraMap K (v.adicCompletion K))).kummerRatio := by
  unfold finiteKummerRatio
  apply congrArg (fun σ : K →+* v.adicCompletion K => (φ.map σ).kummerRatio)
  apply IsFractionRing.ringHom_ext (A := R)
  intro x
  trans algebraMap R (v.adicCompletion K) x
  -- Infer the canonical completion algebra from the goal before synthesizing its tower.
  · refine (@IsScalarTower.algebraMap_apply R K (v.adicCompletion K) _ _ _ _ ?_ _ ?_ x).symm
    infer_instance
  · exact IsScalarTower.algebraMap_apply R K (v.adicCompletion K) x

/-- Each finite local factor is positive when the residue field is finite and the degree
is nonzero in the base domain. -/
theorem finiteKummerRatio_pos (φ : Isogeny W₁.toAffine W₂.toAffine)
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] (hφ : (φ.degree : R) ≠ 0) :
    0 < φ.finiteKummerRatio v := by
  classical
  have := Hom.finiteIndex_range_pointMapHom_of_degree_ne_zero
    (A := R) (F := K) v
    (f := Hom.ofIsogeny (φ.map (algebraMap K (v.adicCompletion K)))) (by
      rwa [Hom.degree_ofIsogeny, degree_map])
  rw [finiteKummerRatio_def]
  exact kummerRatio_pos _

/-- The finite local factor is one when the residue field `R ⧸ v.asIdeal` is finite,
`W₁` and `W₂` themselves have elliptic integral models over `𝒪[v.adicCompletion K]`, and
`v` does not divide the degree. The integral-model hypotheses concern the given equations,
not equations obtained by a change of variables. -/
theorem finiteKummerRatio_eq_one_of_isElliptic_integralModel
    (φ : Isogeny W₁.toAffine W₂.toAffine) (v : HeightOneSpectrum R)
    [Finite (R ⧸ v.asIdeal)] [Algebra K (v.adicCompletion K)]
    [IsScalarTower R K (v.adicCompletion K)]
    [hI₁ : IsIntegral 𝒪[v.adicCompletion K] (W₁.baseChange (v.adicCompletion K))]
    [hE₁ : (integralModel 𝒪[v.adicCompletion K]
      (W₁.baseChange (v.adicCompletion K))).IsElliptic]
    [hI₂ : IsIntegral 𝒪[v.adicCompletion K] (W₂.baseChange (v.adicCompletion K))]
    [hE₂ : (integralModel 𝒪[v.adicCompletion K]
      (W₂.baseChange (v.adicCompletion K))).IsElliptic]
    (hφ : (φ.degree : R) ∉ v.asIdeal) : φ.finiteKummerRatio v = 1 := by
  classical
  -- Base change is map along the algebra map, with the completion algebra quantified above.
  simp only [WeierstrassCurve.baseChange] at hI₁ hI₂ hE₁ hE₂
  have heq := Hom.index_range_eq_card_ker_of_isElliptic_integralModel_of_localField
    (f := Hom.ofIsogeny (φ.map (algebraMap K (v.adicCompletion K)))) (by
      rw [Hom.degree_ofIsogeny, degree_map]
      exact v.natCast_residueField_adicCompletion_eq_zero_iff.not.mpr hφ)
  have := (Hom.ofIsogeny (φ.map (algebraMap K (v.adicCompletion K)))).finite_ker_pointMapHom
    (Hom.ofIsogeny_ne_zero _)
  rw [finiteKummerRatio_def, kummerRatio_def, heq,
    div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

/-- With finite residue fields and degree nonzero in `K`, only finitely many finite primes
have nontrivial local Kummer factor. -/
theorem hasFiniteMulSupport_finiteKummerRatio [Ring.HasFiniteQuotients R]
    (φ : Isogeny W₁.toAffine W₂.toAffine) (hφ : (φ.degree : K) ≠ 0) :
    (φ.finiteKummerRatio (R := R)).HasFiniteMulSupport := by
  classical
  obtain ⟨T, -, hT, hdeg⟩ := exists_finset_isElliptic_integralModel_adicCompletion R W₁ hφ ∅
  apply Filter.eventually_cofinite.mp
  filter_upwards [T.eventually_cofinite_notMem,
    eventually_isElliptic_integralModel_adicCompletion R W₂] with v hv ⟨hI₂, hE₂⟩
  obtain ⟨hI₁, hE₁⟩ := hT v hv
  have : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact finiteKummerRatio_eq_one_of_isElliptic_integralModel φ v (hdeg v hv)

/-- Finite local Kummer ratios multiply under composition. -/
@[simp]
theorem finiteKummerRatio_comp (ψ : Isogeny W₂.toAffine W₃.toAffine)
    (φ : Isogeny W₁.toAffine W₂.toAffine) (v : HeightOneSpectrum R) :
    (ψ.comp φ).finiteKummerRatio v = ψ.finiteKummerRatio v * φ.finiteKummerRatio v := by
  simp only [finiteKummerRatio_def, comp_map, kummerRatio_comp]

/-- The identity isogeny has finite local Kummer ratio one. -/
@[simp]
theorem finiteKummerRatio_id (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum R) : (Isogeny.id W.toAffine).finiteKummerRatio v = 1 := by
  simp only [finiteKummerRatio_def, id_map, kummerRatio_id]

/-- An isogeny of degree one has finite local Kummer ratio one. -/
theorem finiteKummerRatio_eq_one_of_degree_eq_one (φ : Isogeny W₁.toAffine W₂.toAffine)
    (v : HeightOneSpectrum R) (hφ : φ.degree = 1) : φ.finiteKummerRatio v = 1 := by
  rw [finiteKummerRatio_def]
  exact kummerRatio_eq_one_of_degree_eq_one _ (by rw [degree_map, hφ])

/-- A change of variables has finite local Kummer ratio one. -/
@[simp]
theorem finiteKummerRatio_variableChangeIsogeny (C : VariableChange K)
    (h : C • W₁.toAffine = W₂.toAffine) (v : HeightOneSpectrum R) :
    (variableChangeIsogeny C h).finiteKummerRatio v = 1 :=
  finiteKummerRatio_eq_one_of_degree_eq_one _ v (degree_variableChangeIsogeny C h)

/-- **The finite local Kummer ratio depends only on the place of `K`**: if `e : R ≃+* R'` is an
isomorphism of Dedekind domains with fraction field `K`, compatible with the maps to `K`, then
the local ratio at a height one prime `v` of `R` equals the one at its image in `R'`. -/
theorem finiteKummerRatio_equivOfRingEquiv {R' : Type*} [CommRing R'] [IsDedekindDomain R']
    [Algebra R' K] [IsFractionRing R' K] (e : R ≃+* R')
    (he : ∀ r, algebraMap R' K (e r) = algebraMap R K r)
    (φ : Isogeny W₁.toAffine W₂.toAffine) (v : HeightOneSpectrum R) :
    φ.finiteKummerRatio (equivOfRingEquiv e v) = φ.finiteKummerRatio v := by
  set w := equivOfRingEquiv e v
  set σ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
  -- `e` is compatible with the maps to `K`, so the induced automorphism of `K` is the identity
  have hσ (x : K) : σ x = x := by
    have h : (σ : K →+* K) = RingHom.id K := IsFractionRing.ringHom_ext (A := R) fun r ↦ by
      simp [σ, he]
    exact congr($h x)
  let c : v.adicCompletion K ≃ₐ[K] w.adicCompletion K :=
    AlgEquiv.ofCommutes (e := adicCompletionCongr v w σ
      (valuation_ringEquivOfRingEquiv e (asIdeal_equivOfRingEquiv e v))) fun x ↦ by
      rw [adicCompletionCongr_algebraMap, hσ]
  rw [finiteKummerRatio, finiteKummerRatio, ← kummerRatio_baseChange, ← kummerRatio_baseChange]
  exact (kummerRatio_baseChange_congr φ c).symm

/-- **The local Kummer ratios of `φ` and `φ̂` at a finite place**: for an isogeny `φ` of degree `n`
over the fraction field `K` of a Dedekind domain `R` and a height-one prime `v` of `R` with finite
residue field, if `n` is nonzero in `R`, then the Kummer ratios of the base changes of `φ` and `φ̂`
to the completion `K_v` multiply to `#(𝒪_v ⧸ n 𝒪_v)`. -/
theorem kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_adicCompletion
    (φ : Isogeny W₁.toAffine W₂.toAffine) (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]
    (hn : (φ.degree : R) ≠ 0) :
    (φ.baseChange (v.adicCompletion K)).kummerRatio *
        (φ.dual.baseChange (v.adicCompletion K)).kummerRatio =
      Nat.card (v.adicCompletionIntegers K ⧸
        Ideal.span {algebraMap R (v.adicCompletionIntegers K) φ.degree}) := by
  classical
  set ψ := φ.baseChange (v.adicCompletion K)
  have hdeg : ψ.degree = φ.degree := degree_baseChange φ
  have h := Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul (A := R) v
    (f := Hom.ofIsogeny ψ) (by rwa [Hom.degree_ofIsogeny, hdeg])
  rw [Hom.dual_ofIsogeny, Hom.degree_ofIsogeny, hdeg] at h
  have hψ : φ.dual.baseChange (v.adicCompletion K) = ψ.dual := dual_map φ _
  have h₁ := (Hom.ofIsogeny ψ).natCard_ker_pointMapHom_pos (Hom.ofIsogeny_ne_zero ψ)
  have h₂ := (Hom.ofIsogeny ψ.dual).natCard_ker_pointMapHom_pos (Hom.ofIsogeny_ne_zero ψ.dual)
  rw [hψ, kummerRatio_def, kummerRatio_def, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.2 h₁.ne') (Nat.cast_ne_zero.2 h₂.ne')), map_natCast]
  exact_mod_cast h.trans (by ring)

end Finite

section Place

variable {K : Type*} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic]

/-- **The local Kummer ratios are `1` at almost every place**: for an isogeny `φ` over a number
field `K`, the Kummer ratio `[E₂(K_v) : φ E₁(K_v)] / #E₁(K_v)[φ]` of its base change to the
completion `K_v` is `1` at all but finitely many places `v` of `K`. -/
theorem hasFiniteMulSupport_kummerRatio_baseChange_place (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Function.HasFiniteMulSupport fun v : GlobalNumberFields.Place K ↦
      (φ.baseChange v.Completion).kummerRatio := by
  refine hasFiniteMulSupport_sum_type ?_ (Set.toFinite _)
  -- at a finite place, the Kummer ratio over the completion is the finite local Kummer ratio
  have h : (fun v : GlobalNumberFields.Place K ↦ (φ.baseChange v.Completion).kummerRatio) ∘
      Sum.inl = φ.finiteKummerRatio (R := 𝓞 K) :=
    funext fun v ↦ (kummerRatio_baseChange φ).trans (finiteKummerRatio_def φ v).symm
  rw [h]
  exact φ.hasFiniteMulSupport_finiteKummerRatio (Nat.cast_ne_zero.mpr φ.degree_ne_zero)

end Place

section Rational

variable {W₁ W₂ W₃ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]

/-- Finite local Kummer ratios over `ℚ` are positive at every finite prime. -/
theorem finiteKummerRatio_pos_rat (φ : Isogeny W₁.toAffine W₂.toAffine)
    (v : HeightOneSpectrum ℤ) : 0 < φ.finiteKummerRatio v := by
  have : Finite (ℤ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact φ.finiteKummerRatio_pos v (Nat.cast_ne_zero.mpr φ.degree_pos.ne')

/-- Only finitely many finite primes have nontrivial local Kummer factor over `ℚ`. -/
theorem hasFiniteMulSupport_finiteKummerRatio_rat (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (φ.finiteKummerRatio (R := ℤ)).HasFiniteMulSupport :=
  φ.hasFiniteMulSupport_finiteKummerRatio (Nat.cast_ne_zero.mpr φ.degree_pos.ne')

/-- The real local Kummer ratio. -/
def realKummerRatio (φ : Isogeny W₁.toAffine W₂.toAffine) : ℚ :=
  (φ.map (algebraMap ℚ ℝ)).kummerRatio

/-- The real local ratio is the Kummer ratio after base change to `ℝ`. -/
theorem realKummerRatio_def (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.realKummerRatio = (φ.map (algebraMap ℚ ℝ)).kummerRatio :=
  (rfl)

/-- The real local factor is positive. -/
theorem realKummerRatio_pos (φ : Isogeny W₁.toAffine W₂.toAffine) :
    0 < φ.realKummerRatio := by
  classical
  have := (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).finiteIndex_range_pointMapHom_real
    (Hom.ofIsogeny_ne_zero _)
  rw [realKummerRatio_def]
  exact kummerRatio_pos _

/-- Real local Kummer ratios multiply under composition. -/
@[simp]
theorem realKummerRatio_comp (ψ : Isogeny W₂.toAffine W₃.toAffine)
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (ψ.comp φ).realKummerRatio = ψ.realKummerRatio * φ.realKummerRatio := by
  simp only [realKummerRatio_def, comp_map, kummerRatio_comp]

/-- The identity isogeny has real local Kummer ratio one. -/
@[simp]
theorem realKummerRatio_id (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (Isogeny.id W.toAffine).realKummerRatio = 1 := by
  simp only [realKummerRatio_def, id_map, kummerRatio_id]

/-- An isogeny of degree one has real local Kummer ratio one. -/
theorem realKummerRatio_eq_one_of_degree_eq_one (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hφ : φ.degree = 1) : φ.realKummerRatio = 1 := by
  rw [realKummerRatio_def]
  exact kummerRatio_eq_one_of_degree_eq_one _ (by rw [degree_map, hφ])

/-- A change of variables has real local Kummer ratio one. -/
@[simp]
theorem realKummerRatio_variableChangeIsogeny (C : VariableChange ℚ)
    (h : C • W₁.toAffine = W₂.toAffine) :
    (variableChangeIsogeny C h).realKummerRatio = 1 :=
  realKummerRatio_eq_one_of_degree_eq_one _ (degree_variableChangeIsogeny C h)

/-- **The real local Kummer ratio is the Kummer ratio at the infinite place of `ℚ`**: it may be
computed over Mathlib's completion `w.Completion` of `ℚ` at its infinite place `w` instead of
over `ℝ`. -/
theorem realKummerRatio_eq_kummerRatio_baseChange_completion
    (φ : Isogeny W₁.toAffine W₂.toAffine) (w : InfinitePlace ℚ) :
    φ.realKummerRatio = (φ.baseChange w.Completion).kummerRatio := by
  have hw : w.IsReal := Subsingleton.elim Rat.infinitePlace w ▸ Rat.isReal_infinitePlace
  let c : w.Completion ≃ₐ[ℚ] ℝ :=
    AlgEquiv.ofCommutes (e := InfinitePlace.Completion.ringEquivRealOfIsReal hw) fun x ↦ by
      rw [eq_ratCast (algebraMap ℚ w.Completion), map_ratCast, eq_ratCast (algebraMap ℚ ℝ)]
  rw [realKummerRatio_def, ← kummerRatio_baseChange]
  exact (kummerRatio_baseChange_congr φ c).symm

/-- The product of local Kummer ratios, including the real place and every finite prime. -/
def kummerRatioProduct (φ : Isogeny W₁.toAffine W₂.toAffine) : ℚ :=
  φ.realKummerRatio * ∏ᶠ v : HeightOneSpectrum ℤ, φ.finiteKummerRatio v

/-- The defining product, including the real place. -/
theorem kummerRatioProduct_def (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.kummerRatioProduct =
      φ.realKummerRatio * ∏ᶠ v : HeightOneSpectrum ℤ, φ.finiteKummerRatio v :=
  (rfl)

/-- A finite exceptional set computes the product, independently of the extra primes included. -/
theorem kummerRatioProduct_eq_mul_prod (φ : Isogeny W₁.toAffine W₂.toAffine)
    (S : Finset (HeightOneSpectrum ℤ)) (hS : ∀ v ∉ S, φ.finiteKummerRatio v = 1) :
    φ.kummerRatioProduct = φ.realKummerRatio * ∏ v ∈ S, φ.finiteKummerRatio v := by
  rw [kummerRatioProduct_def, finprod_eq_prod_of_mulSupport_subset]
  exact fun v hv => by_contra fun h => hv (hS v h)

/-- **The product of local Kummer ratios over all places of `ℚ`**: `φ.kummerRatioProduct` is the
finitary product, over the finite and infinite places `v` of `ℚ`, of the Kummer ratios
`[E₂(ℚ_v) : φ E₁(ℚ_v)] / #E₁(ℚ_v)[φ]` over the completions `ℚ_v` of
`TauCeti.GlobalNumberFields.Place.Completion`. -/
theorem kummerRatioProduct_eq_finprod_place (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.kummerRatioProduct =
      ∏ᶠ v : GlobalNumberFields.Place ℚ, (φ.baseChange v.Completion).kummerRatio := by
  set g := fun v : GlobalNumberFields.Place ℚ ↦ (φ.baseChange v.Completion).kummerRatio
  -- at a finite place `v`, `Place.Completion` and its `ℚ`-algebra reduce by their defining matches
  -- to `v.adicCompletion ℚ` and its own algebra (named below, since `ℚ` has a second algebra
  -- instance); `kummerRatio_baseChange` turns the factor into a map of `φ` along a ring map out of
  -- `ℚ`, and such maps are unique, so it is `finiteKummerRatio` for the primes of `𝓞 ℚ`
  have hfin (v : HeightOneSpectrum (𝓞 ℚ)) : g (.inl v) = φ.finiteKummerRatio v := by
    rw [finiteKummerRatio]
    exact (@kummerRatio_baseChange _ _ _ _
      (GlobalNumberFields.Place.instAlgebraCompletion (K := ℚ) (.inl v)) _ _ _ _ φ).trans
      (congrArg (fun σ ↦ (φ.map σ).kummerRatio) (RingHom.ext_rat _ _))
  -- and at the infinite place it is `realKummerRatio`
  have hinf (w : InfinitePlace ℚ) : g (.inr w) = φ.realKummerRatio :=
    (realKummerRatio_eq_kummerRatio_baseChange_completion φ w).symm
  have hsupp : (φ.finiteKummerRatio (R := 𝓞 ℚ)).HasFiniteMulSupport :=
    φ.hasFiniteMulSupport_finiteKummerRatio (Nat.cast_ne_zero.mpr φ.degree_pos.ne')
  rw [finprod_sum_type g (by rwa [show g ∘ Sum.inl = _ from funext hfin]) (Set.toFinite _),
    finprod_unique (α := InfinitePlace ℚ), hinf, kummerRatioProduct_def, mul_comm,
    finprod_congr hfin]
  -- the finite places of `ℚ` are the height one primes of `ℤ` or of `𝓞 ℚ`
  rw [← finprod_comp_equiv (equivOfRingEquiv Rat.ringOfIntegersEquiv.symm)]
  exact congrArg (· * _) (finprod_congr fun v ↦
    (φ.finiteKummerRatio_equivOfRingEquiv _ (fun r ↦ by simp) v).symm)

/-- The product of local Kummer ratios over `ℚ` is positive. -/
theorem kummerRatioProduct_pos (φ : Isogeny W₁.toAffine W₂.toAffine) :
    0 < φ.kummerRatioProduct := by
  classical
  rw [kummerRatioProduct_def]
  refine mul_pos φ.realKummerRatio_pos ?_
  rw [finprod_eq_prod _ φ.hasFiniteMulSupport_finiteKummerRatio_rat]
  exact Finset.prod_pos fun v _ => φ.finiteKummerRatio_pos_rat v

/-- The product of local Kummer ratios is multiplicative under composition. -/
@[simp]
theorem kummerRatioProduct_comp (ψ : Isogeny W₂.toAffine W₃.toAffine)
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (ψ.comp φ).kummerRatioProduct = ψ.kummerRatioProduct * φ.kummerRatioProduct := by
  classical
  simp only [kummerRatioProduct_def, realKummerRatio_comp, finiteKummerRatio_comp]
  rw [finprod_mul_distrib ψ.hasFiniteMulSupport_finiteKummerRatio_rat
    φ.hasFiniteMulSupport_finiteKummerRatio_rat]
  ring

/-- The identity isogeny has product of local Kummer ratios one. -/
@[simp]
theorem kummerRatioProduct_id (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (Isogeny.id W.toAffine).kummerRatioProduct = 1 := by
  simp only [kummerRatioProduct_def, realKummerRatio_id, finiteKummerRatio_id,
    finprod_one, mul_one]

/-- An isogeny of degree one has product of local Kummer ratios one. -/
theorem kummerRatioProduct_eq_one_of_degree_eq_one (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hφ : φ.degree = 1) : φ.kummerRatioProduct = 1 := by
  simp only [kummerRatioProduct_def, realKummerRatio_eq_one_of_degree_eq_one φ hφ,
    finiteKummerRatio_eq_one_of_degree_eq_one φ _ hφ, finprod_one, mul_one]

/-- A change of variables has product of local Kummer ratios one. -/
@[simp]
theorem kummerRatioProduct_variableChangeIsogeny (C : VariableChange ℚ)
    (h : C • W₁.toAffine = W₂.toAffine) :
    (variableChangeIsogeny C h).kummerRatioProduct = 1 :=
  kummerRatioProduct_eq_one_of_degree_eq_one _ (degree_variableChangeIsogeny C h)

end Rational

end TauCeti.Isogeny
