/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Cuspidal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel

/-!
# Inflation of cuspidal residue test functions

A group-algebra element on the integral adelic unitary group gives a test function by
convolution with the indicator of the simultaneous reduction kernel. On the integral subgroup
this reads its reduced coefficients; off the subgroup it vanishes. Thus cancellation over
unipotent cosets in a single residue factor gives cuspidality at the corresponding split place.

This is the inflation step of `New.isCuspidalAt_convIndicator_tupleIdem` in
`grh/src/Lib/Adelic/TraceFormula/CuspidalType.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/Lib/Adelic/TraceFormula).
-/

public section

noncomputable section

open IsDedekindDomain NumberField Matrix Multiplicative IsLocalRing MonoidAlgebra

namespace TauCeti

open integralAdelicUnitaryGroup

/-- Suppose the reduction of `a` has zero coefficient sum over every two-sided translate of a
proper coordinate unipotent radical at the selected factor `j`, counted with the multiplicities
of `radicalHom`. Then the test function of `a` at the simultaneous reduction kernel is cuspidal
at `w j`, as is the test function after left multiplication by any group-algebra element `b`.
The compact open subgroup `U` has underlying subgroup `residueLevel E ι w ⊥`.
Only the chosen place and its conjugate need be separated from the other selected places. -/
theorem isCuspidalAt_convIndicator_residuePi
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Type*} [DecidableEq σ] {w : σ → HeightOneSpectrum (𝓞 E)} (j : σ)
    (hw : ∀ i, i ≠ j → w i ≠ w j) (hconj : ∀ i, (w j).conjPlace ≠ w i)
    {U : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    (hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)))
    (hUeq : (U : Subgroup _) = residueLevel E ι w ⊥)
    {R : Type*} [Semiring R] (a : R[integralAdelicUnitaryGroup E ι])
    (hcancel : ∀ (T : Set ι), T.Nonempty → T ≠ Set.univ →
      ∀ (q : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
        (t : GL ι (ResidueField ((w j).adicCompletionIntegers E))),
        ∑ᶠ Z, (mapDomain (residuePi E ι w) a).coeff
          (q * Pi.mulSingle j ((isIdempotentElem_diagonal_indicator_one T).radicalHom
            (ofAdd Z) * t)) = 0)
    (b : R[finiteAdelicUnitaryGroup E ι]) :
    IsCuspidalAt (hconj j) ⇑(convIndicator R U hU
      (b * mapDomain (integralAdelicUnitaryGroup E ι).subtype a)).val := by
  refine IsCuspidalAt.convIndicator_mul (a := mapDomain (integralAdelicUnitaryGroup E ι).subtype a)
    ?_ b
  refine isCuspidalAt_iff.mpr fun T hT hT' t ℓ hℓ g ↦ ?_
  let K := integralAdelicUnitaryGroup E ι
  let k := integralAdelicUnitaryGroup.ofSplitPlace E ι (w j) (hconj j)
  have he (Z) : g * finiteAdelicUnitaryGroup.ofSplitPlace E ι (w j) (hconj j)
      (GeneralLinearGroup.map ((w j).adicCompletionIntegers E).subtype (ℓ Z)) =
        g * (k (ℓ Z) : finiteAdelicUnitaryGroup E ι) := by
    rw [coe_ofSplitPlace_integral]
  simp only [he]
  by_cases hg : g ∈ K
  · have hker : (U : Subgroup _) = (residuePi E ι w).ker.map K.subtype :=
      hUeq.trans residueLevel_bot_eq_map_ker
    let g₀ : K := ⟨g, hg⟩
    refine (finsum_congr fun Z ↦ ?_).trans (hcancel T hT hT' (residuePi E ι w g₀) t)
    have he' : g * (k (ℓ Z) : finiteAdelicUnitaryGroup E ι) = ↑(g₀ * k (ℓ Z)) :=
      (Subgroup.coe_mul K g₀ (k (ℓ Z))).symm
    rw [he', convIndicator_mapDomain_subtype_apply _ hker, map_mul,
      residuePi_ofSplitPlace j hw hconj, hℓ]
  · have hUK : (U : Subgroup _) ≤ K := by
      rw [hUeq]
      exact residueLevel_le_integralAdelicUnitaryGroup E ι w ⊥
    refine (finsum_congr fun Z ↦ convIndicator_mapDomain_subtype_apply_of_notMem
      hUK a ?_).trans finsum_zero
    intro h
    apply hg
    simpa using K.mul_mem h (K.inv_mem (k (ℓ Z)).property)

/-- For a reduction whose coefficients factor over a finite tuple of places, cancellation of
the factor at `j` alone implies cuspidality of the inflated test function (also after any left
multiplication). As in `isCuspidalAt_convIndicator_residuePi`, `U` is the compact open subgroup
with underlying subgroup `residueLevel E ι w ⊥`. No cancellation is needed at the other places. -/
theorem isCuspidalAt_convIndicator_residuePi_of_coeff_eq_prod
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Type*} [Fintype σ] {w : σ → HeightOneSpectrum (𝓞 E)} (j : σ)
    (hw : ∀ i, i ≠ j → w i ≠ w j) (hconj : ∀ i, (w j).conjPlace ≠ w i)
    {U : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    (hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)))
    (hUeq : (U : Subgroup _) = residueLevel E ι w ⊥)
    {R : Type*} [CommSemiring R] (a : R[integralAdelicUnitaryGroup E ι])
    (c : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)) → R)
    (hcoeff : ∀ q, (mapDomain (residuePi E ι w) a).coeff q = ∏ i, c i (q i))
    (hcancel : ∀ (T : Set ι), T.Nonempty → T ≠ Set.univ →
      ∀ (q t : GL ι (ResidueField ((w j).adicCompletionIntegers E))),
        ∑ᶠ Z, c j (q * (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) = 0)
    (b : R[finiteAdelicUnitaryGroup E ι]) :
    IsCuspidalAt (hconj j) ⇑(convIndicator R U hU
      (b * mapDomain (integralAdelicUnitaryGroup E ι).subtype a)).val := by
  classical
  refine isCuspidalAt_convIndicator_residuePi j hw hconj hU hUeq a ?_ b
  intro T hT hT' q t
  let r (Z : Matrix ι ι (ResidueField ((w j).adicCompletionIntegers E))) :=
    (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z)
  have he (Z) : (mapDomain (residuePi E ι w) a).coeff (q * Pi.mulSingle j (r Z * t)) =
      c j (q j * r Z * t) * ∏ i ∈ Finset.univ.erase j, c i (q i) := by
    rw [hcoeff, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Pi.mul_apply,
      Pi.mulSingle_eq_same, mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi), mul_one]
  rw [finsum_congr he, ← finsum_mul' _ _ (Set.toFinite _), hcancel T hT hT' (q j) t, zero_mul]

end TauCeti
