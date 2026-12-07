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

open finiteAdelicUnitaryGroup integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {σ : Type*} [DecidableEq σ] {w : σ → HeightOneSpectrum (𝓞 E)}

/-- Vanishing finite coset sums give a cuspidal test function after pulling back through
reduction, extending by zero and multiplying on the left in the ambient group algebra. -/
theorem isCuspidalAt_convIndicator_residueLevel {R : Type*} [Semiring R] {x : σ}
    (hw : ∀ j ≠ x, w j ≠ w x) (hc : ∀ j, (w x).conjPlace ≠ w j)
    (hfin : (Set.range w).Finite)
    (a : R[integralAdelicUnitaryGroup E ι]) (b : R[finiteAdelicUnitaryGroup E ι])
    (hvan : ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
      ∀ (t : GL ι (ResidueField ((w x).adicCompletionIntegers E)))
        (y : ∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E))),
        ∑ᶠ Z, (mapDomain (residuePi E ι w) a).coeff
          (y * Pi.mulSingle x
            ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t)) = 0) :
    let hU := isUnitaryLevel_residueLevel (E := E) (ι := ι) (H := ⊥) hfin
    let U : OpenSubgroup (finiteAdelicUnitaryGroup E ι) := ⟨residueLevel E ι w ⊥, hU.isOpen⟩
    IsCuspidalAt (hc x) ⇑(convIndicator R U hU.isCompact
      (b * mapDomain (integralAdelicUnitaryGroup E ι).subtype a)).val := by
  classical
  dsimp only
  apply IsCuspidalAt.convIndicator_mul
  rw [isCuspidalAt_iff]
  intro T hT hT' t ℓ hℓ g
  let K := integralAdelicUnitaryGroup E ι
  let q := residuePi E ι w
  let u (Z : Matrix ι ι (ResidueField ((w x).adicCompletionIntegers E))) : K :=
    ⟨ofSplitPlace E ι (w x) (hc x)
      (GeneralLinearGroup.map ((w x).adicCompletionIntegers E).subtype (ℓ Z)),
      (ofSplitPlace_mem_integralAdelicUnitaryGroup_iff (hw := hc x)).mpr ⟨ℓ Z, rfl⟩⟩
  have hred (Z) : q (u Z) =
      Pi.mulSingle x ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) := by
    rw [← hℓ Z]
    exact residuePi_eq_mulSingle_ofSplitPlace hw hc (k := ℓ Z) (g := u Z) rfl
  have hker : residueLevel E ι w ⊥ = q.ker.map K.subtype := by
    calc
      _ = ((residueLevel E ι w ⊥).subgroupOf K).map K.subtype :=
        (Subgroup.map_subgroupOf_eq_of_le (residueLevel_le_integralAdelicUnitaryGroup E ι w ⊥)).symm
      _ = _ := by
        congr 1
        ext z
        rw [Subgroup.mem_subgroupOf, coe_mem_residueLevel_iff, Subgroup.mem_bot, MonoidHom.mem_ker]
  have hpoint (Z) := q.convIndicator_mapDomain_subtype_apply
    (isUnitaryLevel_residueLevel (E := E) (ι := ι) (H := ⊥) hfin).isCompact
    (U := ⟨residueLevel E ι w ⊥, (isUnitaryLevel_residueLevel hfin).isOpen⟩) hker a (g * (u Z : _))
  by_cases hg : g ∈ K
  · refine (finsum_congr fun Z ↦ ?_).trans (hvan T hT hT' t (q ⟨g, hg⟩))
    have hgu : g * (u Z : _) ∈ K := K.mul_mem hg (u Z).property
    have heq : (⟨g * (u Z : _), hgu⟩ : K) = (⟨g, hg⟩ : K) * u Z := Subtype.ext rfl
    rw [hpoint Z, dite_eq_left hgu, heq, map_mul, hred]
  · refine (finsum_congr fun Z ↦ ?_).trans finsum_zero
    have hgu : g * (u Z : _) ∉ K := fun h ↦ hg ((K.mul_mem_cancel_right (u Z).property).mp h)
    rw [hpoint Z, dite_eq_right hgu]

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
  refine isCuspidalAt_convIndicator_residueLevel hw hc (Set.finite_range w) _ _ ?_
  intro T hT hT' t y
  simp only [coeff_mapDomain, ← Finsupp.mapDomain_comp, hs.id, Finsupp.mapDomain_id]
  exact e.finsum_coeff_mul_mulSingle_eq_zero c he
    (fun Z ↦ (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z))
    hcyc (hvan T hT hT') y t

end TauCeti
