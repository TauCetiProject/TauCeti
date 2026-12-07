/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Cuspidal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.Algebra.MonoidAlgebra.FactorAverage
import TauCeti.RepresentationTheory.Smooth.CompactSupport.Inflation

/-!
# Cuspidality of inflated test functions

A finite residue-level coefficient function whose unipotent coset sums vanish in one factor
inflates to a test function cuspidal at that split place. For a tensor of coefficient functions,
only the factor at the selected place needs to have vanishing coset sums. This gives test
functions for trace comparison, and left multiplication by the ambient group algebra preserves
the cuspidality condition.

The adelic transfer is that of `New.isCuspidalAt_convIndicator_tupleIdem` in
`Lib/Adelic/TraceFormula/CuspidalType.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/TraceFormula/CuspidalType.lean
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix Multiplicative IsLocalRing
  MonoidAlgebra

namespace TauCeti

open integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {σ : Type*} [DecidableEq σ] {w : σ → HeightOneSpectrum (𝓞 E)}

/-- Vanishing finite coset sums give a cuspidal test function after pulling back through
reduction, extending by zero and multiplying on the left in the ambient group algebra. The
caller supplies the simultaneous reduction kernel as a compact open subgroup `U`. -/
theorem isCuspidalAt_convIndicator_residueLevel {R : Type*} [Semiring R] {x : σ}
    (hw : ∀ j ≠ x, w j ≠ w x) (hc : ∀ j, (w x).conjPlace ≠ w j)
    {U : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    (hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)))
    (hUeq : (U : Subgroup _) = residueLevel E ι w ⊥)
    (a : R[integralAdelicUnitaryGroup E ι]) (b : R[finiteAdelicUnitaryGroup E ι])
    (hvan : ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
      ∀ (t : GL ι (ResidueField ((w x).adicCompletionIntegers E)))
        (y : ∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E))),
        ∑ᶠ Z, (mapDomain (residuePi E ι w) a).coeff
          (y * Pi.mulSingle x
            ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t)) = 0) :
    IsCuspidalAt (hc x) ⇑(convIndicator R U hU
      (b * mapDomain (integralAdelicUnitaryGroup E ι).subtype a)).val := by
  classical
  apply IsCuspidalAt.convIndicator_mul
  rw [isCuspidalAt_iff]
  intro T hT hT' t ℓ hℓ g
  let K := integralAdelicUnitaryGroup E ι
  let q := residuePi E ι w
  let u := ofSplitPlace E ι (w x) (hc x)
  have hred (Z) : q (u (ℓ Z)) =
      Pi.mulSingle x ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) := by
    rw [← hℓ Z]
    exact residuePi_eq_mulSingle_ofSplitPlace hw hc (coe_ofSplitPlace_integral _ _ _)
  have hker : (U : Subgroup _) = q.ker.map K.subtype := hUeq.trans residueLevel_bot_eq_map_ker
  simp only [← coe_ofSplitPlace_integral]
  by_cases hg : g ∈ K
  · let g₀ : K := ⟨g, hg⟩
    refine (finsum_congr fun Z ↦ ?_).trans (hvan T hT hT' t (q g₀))
    have he : g * (u (ℓ Z) : finiteAdelicUnitaryGroup E ι) = ↑(g₀ * u (ℓ Z)) :=
      (Subgroup.coe_mul K g₀ (u (ℓ Z))).symm
    rw [he, q.convIndicator_mapDomain_subtype_apply hU hker,
      dite_eq_left (g₀ * u (ℓ Z)).property, Subtype.coe_eta, map_mul, hred]
  · refine (finsum_congr fun Z ↦ ?_).trans finsum_zero
    have hUK : (U : Subgroup _) ≤ K := hker.symm ▸ Subgroup.map_subtype_le _
    exact convIndicator_mapDomain_subtype_apply_of_notMem hUK a fun h ↦
      hg ((K.mul_mem_cancel_right (u (ℓ Z)).property).mp h)

omit [DecidableEq σ] in
/-- If the reduced coefficients factor over a finite family of places, vanishing of the
sum over every two-sided translate of each proper coordinate unipotent radical in factor `x`
is enough for cuspidality after convolution at the reduction kernel and left multiplication. -/
theorem isCuspidalAt_convIndicator_residueLevel_of_coeff_eq_prod
    {R : Type*} [CommSemiring R] [Fintype σ] {x : σ}
    (hw : ∀ j ≠ x, w j ≠ w x) (hc : ∀ j, (w x).conjPlace ≠ w j)
    {U : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    (hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)))
    (hUeq : (U : Subgroup _) = residueLevel E ι w ⊥)
    (a : R[integralAdelicUnitaryGroup E ι]) (b : R[finiteAdelicUnitaryGroup E ι])
    (c : (j : σ) → GL ι (ResidueField ((w j).adicCompletionIntegers E)) → R)
    (he : ∀ y, (mapDomain (residuePi E ι w) a).coeff y = ∏ j, c j (y j))
    (hvan : ∀ T : Set ι, T.Nonempty → T ≠ Set.univ → ∀ y t,
      ∑ᶠ Z, c x (y * (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) = 0) :
    IsCuspidalAt (hc x) ⇑(convIndicator R U hU
      (b * mapDomain (integralAdelicUnitaryGroup E ι).subtype a)).val := by
  classical
  refine isCuspidalAt_convIndicator_residueLevel hw hc hU hUeq a b ?_
  intro T hT hT' t y
  rw [(mapDomain (residuePi E ι w) a).finsum_coeff_mul_mulSingle c he
    (fun Z ↦ (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) y]
  simp only [← mul_assoc, hvan T hT hT' (y x) t, zero_mul]

omit [DecidableEq σ] in
/-- Lift the coefficients of a residue tensor by any section of reduction. If one factor's
coefficient is cyclically invariant and has zero unipotent coset sums, the associated adelic
level-kernel test function is cuspidal there, including after any left group-algebra multiple. -/
theorem isCuspidalAt_convIndicator_tuple {R : Type*} [CommSemiring R] [Fintype σ] {x : σ}
    (hw : ∀ j ≠ x, w j ≠ w x) (hc : ∀ j, (w x).conjPlace ≠ w j)
    {s : ((j : σ) → GL ι (ResidueField ((w j).adicCompletionIntegers E))) →
      integralAdelicUnitaryGroup E ι} (hs : Function.RightInverse s (residuePi E ι w))
    (e : R[(j : σ) → GL ι (ResidueField ((w j).adicCompletionIntegers E))])
    (c : (j : σ) → GL ι (ResidueField ((w j).adicCompletionIntegers E)) → R)
    (he : ∀ y, e.coeff y = ∏ j, c j (y j))
    (hcyc : ∀ u v, c x (u * v) = c x (v * u))
    (hvan : ∀ T : Set ι, T.Nonempty → T ≠ Set.univ → ∀ t,
      ∑ᶠ Z, c x ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) = 0)
    (b : R[finiteAdelicUnitaryGroup E ι]) :
    let hU := isUnitaryLevel_residueLevel (E := E) (ι := ι) (H := ⊥) (Set.finite_range w)
    let U : OpenSubgroup (finiteAdelicUnitaryGroup E ι) := ⟨residueLevel E ι w ⊥, hU.isOpen⟩
    IsCuspidalAt (hc x) ⇑(convIndicator R U hU.isCompact
      (b * mapDomain ((integralAdelicUnitaryGroup E ι).subtype ∘ s) e)).val := by
  classical
  have hlift : mapDomain ((integralAdelicUnitaryGroup E ι).subtype ∘ s) e =
      mapDomain (integralAdelicUnitaryGroup E ι).subtype (mapDomain s e) :=
    coeff_injective (by simp only [coeff_mapDomain, Finsupp.mapDomain_comp])
  dsimp only
  rw [hlift]
  refine isCuspidalAt_convIndicator_residueLevel hw hc
    (isUnitaryLevel_residueLevel (Set.finite_range w)).isCompact rfl _ _ ?_
  intro T hT hT' t y
  simp only [coeff_mapDomain, ← Finsupp.mapDomain_comp, hs.id, Finsupp.mapDomain_id]
  exact e.finsum_coeff_mul_mulSingle_eq_zero c he
    (fun Z ↦ (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z))
    hcyc (hvan T hT hT') y t

end TauCeti
