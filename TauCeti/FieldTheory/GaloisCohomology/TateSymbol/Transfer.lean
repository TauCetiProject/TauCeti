/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.BaseChange
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.OpenEmbedding
public import TauCeti.RingTheory.MilnorK.Transfer.Finite
import Mathlib.FieldTheory.PurelyInseparable.Tower
import TauCeti.FieldTheory.GaloisCohomology.Corestriction.AdicKummer
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
import TauCeti.RingTheory.MilnorK.Transfer.DegreeTwo

/-!
# The adic Tate symbol and the norm on `K₂`

Let `L / K` be a finite extension of fields and `ℓ` a prime. This file constructs the corestriction

`cor : H²(G_L, ℤ_ℓ(2)) → H²(G_K, ℤ_ℓ(2))`

and proves that, for `ℓ` invertible in `K`, the square with the adic Tate symbols and the norm
`N : K₂(L) → K₂(K)` commutes: `h_K (N x) = cor (h_L x)`.

The extension need not be separable. An embedding `τ : Kˢ → Lˢ` over `K` identifies `G_L` with an
open subgroup of `G_K`, of index the separable degree `[L : K]_s`, and it identifies the two
coefficient modules `ℤ_ℓ(2)`. The corestriction of this subgroup is the map which belongs to the
separable closure of `K` in `L`; `cor` is its multiple by the inseparable degree `[L : K]_i`. With
this factor, `cor ∘ res = [L : K]`, the maps `cor` are transitive in towers, and
`cor ((a) ⌣ (b)) = (a) ⌣ (N b)` for `a ∈ Kˣ` and `b ∈ Lˣ`. The last formula reduces
to the corresponding statement for adic Kummer classes
(`TauCeti.tateTwistCor_padicTateTwistKummerMap`).

The transfer square follows from the last two properties alone, because the norm on `K₂` is
determined by them (`TauCeti.SymbolGroup.apply_transfer_of_apply_symbol_algebraMap`).

## Main definitions

* `TauCeti.tateTwistTwoCor ℓ K L`: the map `H²(G_L, ℤ_ℓ(2)) → H²(G_K, ℤ_ℓ(2))`.

## Main results

* `TauCeti.tateTwistTwoCor_eq_finInsepDegree_nsmul_explicitCorMap2`: every embedding `Kˢ → Lˢ`
  computes it.
* `TauCeti.tateTwistTwoCor_tateTwistTwoBaseChange`: `cor ∘ res` is multiplication by `[L : K]`.
* `TauCeti.finrank_nsmul_eq_zero_of_tateTwistTwoBaseChange_eq_zero`,
  `TauCeti.tateTwistTwoBaseChange_injective`: a class that dies in `L` is killed by `[L : K]`, and
  change of field is injective if `ℓ` does not divide `[L : K]`.
* `TauCeti.tateTwistTwoCor_self`, `TauCeti.tateTwistTwoCor_tateTwistTwoCor`: functoriality.
* `TauCeti.tateTwistTwoCor_adicKummerCup`: the projection formula for Kummer classes.
* `TauCeti.adicTateSymbol_transfer`: **the transfer square** `h_K (N x) = cor (h_L x)`.
* `TauCeti.adicTateSymbol_transfer_of_eq_tateTwistTwoBaseChange`: if `h_L x` is the image of a class
  `y` over `K`, then `h_K (N x) = [L : K] y`.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §3,
  where the square is proved for separable extensions.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5, for
  corestriction and `cor ∘ res`.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology Topology

universe u v

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-! ### Corestriction on `H²(G, ℤ_ℓ(2))` -/

section DegreeTwo

/-- The corestriction `H²(G_L, ℤ_ℓ(2)) → H²(G_K, ℤ_ℓ(2))` of the open subgroup `G_L` of `G_K`, along
an embedding `τ : Kˢ → Lˢ`, without the inseparable degree. -/
private def tateTwistTwoCorAlong (ℓ : ℕ) [Fact ℓ.Prime] [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    H2 (AbsoluteGaloisGroup L) (PadicTateTwistTwo ℓ (SeparableClosure L)) →+
      H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K)) :=
  explicitCorMap2 (absoluteGaloisGroupMap τ) τ.isOpenEmbedding_absoluteGaloisGroupMap
    (tateTwistTwoCoeffEquiv ℓ τ).symm (tateTwistTwoCoeffEquiv ℓ τ).symm.continuous
    (tateTwistTwoCoeffEquiv_symm_smul ℓ τ)

variable [FiniteDimensional K L]

/-- The corestriction along an embedding `Kˢ → Lˢ` does not depend on the embedding. -/
private theorem tateTwistTwoCorAlong_eq (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    tateTwistTwoCorAlong ℓ τ' = tateTwistTwoCorAlong ℓ τ := by
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  refine explicitCorMap2_eq_of_conj _ _ _ _ _ _ _ _ _ _ h⁻¹ (fun g ↦ ?_) fun z ↦ ?_
  · rw [absoluteGaloisGroupMap_comp, inv_inv]
  · refine (ContinuousAddEquiv.symm_apply_eq _).2 ?_
    rw [tateTwistTwoCoeffEquiv_apply, tateTwistTwoCoeffBaseChange_comp, AddMonoidHom.coe_ofClass,
      smul_inv_smul, tateTwistTwoCoeffBaseChange_tateTwistTwoCoeffEquiv_symm]

variable (ℓ K L) in
/-- **Corestriction** `H²(G_L, ℤ_ℓ(2)) → H²(G_K, ℤ_ℓ(2))` for a finite extension `L / K`, separable
or not: `[L : K]_i` times the corestriction of `G_L`, as an open subgroup of `G_K` along an
embedding `Kˢ → Lˢ`. It does not depend on the embedding
(`TauCeti.tateTwistTwoCor_eq_finInsepDegree_nsmul_explicitCorMap2`). -/
def tateTwistTwoCor :
    H2 (AbsoluteGaloisGroup L) (PadicTateTwistTwo ℓ (SeparableClosure L)) →+
      H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K)) :=
  Field.finInsepDegree K L •
    tateTwistTwoCorAlong ℓ (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- **Every embedding of separable closures computes the corestriction.** -/
theorem tateTwistTwoCor_eq_finInsepDegree_nsmul_explicitCorMap2
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    tateTwistTwoCor ℓ K L = Field.finInsepDegree K L •
      explicitCorMap2 (absoluteGaloisGroupMap τ) τ.isOpenEmbedding_absoluteGaloisGroupMap
        ((tateTwistTwoCoeffEquiv ℓ τ).symm : PadicTateTwistTwo ℓ (SeparableClosure L) →+
          PadicTateTwistTwo ℓ (SeparableClosure K)) (tateTwistTwoCoeffEquiv ℓ τ).symm.continuous
        (tateTwistTwoCoeffEquiv_symm_smul ℓ τ) := by
  rw [tateTwistTwoCor, tateTwistTwoCorAlong_eq τ, tateTwistTwoCorAlong]

/-- **Corestriction after change of field is multiplication by `[L : K]`.** -/
@[simp]
theorem tateTwistTwoCor_tateTwistTwoBaseChange
    (x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))) :
    tateTwistTwoCor ℓ K L (tateTwistTwoBaseChange ℓ K L x) = Module.finrank K L • x := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  rw [tateTwistTwoCor_eq_finInsepDegree_nsmul_explicitCorMap2 τ,
    tateTwistTwoBaseChange_eq_explicitMap2 τ, smul_apply,
    explicitCorMap2_explicitMap2 _ _ _ _ _ _ _ _
      (tateTwistTwoCoeffEquiv_symm_tateTwistTwoCoeffBaseChange ℓ τ),
    τ.index_range_absoluteGaloisGroupMap, smul_smul, mul_comm,
    Field.finSepDegree_mul_finInsepDegree]

omit [FiniteDimensional K L] in
/-- **A class that dies in a finite extension `L / K`, separable or not, is killed by
`[L : K]`.** For an infinite extension the statement is empty, as `Module.finrank K L = 0`. -/
theorem finrank_nsmul_eq_zero_of_tateTwistTwoBaseChange_eq_zero
    {x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))}
    (hx : tateTwistTwoBaseChange ℓ K L x = 0) : Module.finrank K L • x = 0 := by
  by_cases hfin : FiniteDimensional K L
  swap; · rw [Module.finrank_of_not_finite hfin, zero_nsmul]
  rw [← tateTwistTwoCor_tateTwistTwoBaseChange, hx, map_zero]

omit [FiniteDimensional K L] in
/-- **Change of field is injective on `H²(G_K, ℤ_ℓ(2))`** for a finite extension of degree prime
to `ℓ`, separable or not. Finiteness is part of the hypothesis on `Module.finrank K L`, which is `0`
for an infinite extension. -/
theorem tateTwistTwoBaseChange_injective (h : ¬ ℓ ∣ Module.finrank K L) :
    Function.Injective (tateTwistTwoBaseChange ℓ K L) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hu : IsUnit (Module.finrank K L : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.2 h
  refine hu.smul_left_cancel.1 ?_
  rw [Nat.cast_smul_eq_nsmul, smul_zero, finrank_nsmul_eq_zero_of_tateTwistTwoBaseChange_eq_zero hx]

/-- The corestriction of the trivial extension `K / K` is the identity. -/
@[simp]
theorem tateTwistTwoCor_self : tateTwistTwoCor ℓ K K = .id _ :=
  AddMonoidHom.ext fun x ↦ by
    simpa using tateTwistTwoCor_tateTwistTwoBaseChange (L := K) x

/-- **Corestriction is transitive** in a tower `K → L → E`. -/
@[simp]
theorem tateTwistTwoCor_tateTwistTwoCor (E : Type*) [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [FiniteDimensional L E] [FiniteDimensional K E]
    (x : H2 (AbsoluteGaloisGroup E) (PadicTateTwistTwo ℓ (SeparableClosure E))) :
    tateTwistTwoCor ℓ K L (tateTwistTwoCor ℓ L E x) = tateTwistTwoCor ℓ K E x := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let τ' : SeparableClosure L →ₐ[L] SeparableClosure E := IsSepClosed.lift
  rw [tateTwistTwoCor_eq_finInsepDegree_nsmul_explicitCorMap2 τ,
    tateTwistTwoCor_eq_finInsepDegree_nsmul_explicitCorMap2 τ',
    tateTwistTwoCor_eq_finInsepDegree_nsmul_explicitCorMap2 (compSeparableClosure τ τ'),
    smul_apply, smul_apply, smul_apply, map_nsmul, smul_smul,
    Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic]
  congr 1
  refine explicitCorMap2_explicitCorMap2 _ _ _ _ _ _ _ _ _ _ _ _
    (absoluteGaloisGroupMap_compSeparableClosure τ τ') _ _ _ (fun z ↦ ?_) x
  refine (ContinuousAddEquiv.symm_apply_eq _).2 ?_
  simp [tateTwistTwoCoeffEquiv_apply, tateTwistTwoCoeffBaseChange_compSeparableClosure]

-- Not a `simp` lemma: on the left `hℓ` occurs only inside a proof, so `simp` cannot find it, and
-- the `simpNF` linter rejects `IsUnit (ℓ : K)` as a side condition.
/-- **The projection formula for Kummer classes**: `cor ((a) ⌣ (b)) = (a) ⌣ (N b)` for `a ∈ Kˣ` and
`b ∈ Lˣ`. -/
theorem tateTwistTwoCor_adicKummerCup (hℓ : IsUnit (ℓ : K)) (a : Kˣ) (b : Lˣ) :
    tateTwistTwoCor ℓ K L (adicKummerCup ℓ L (by simpa using hℓ.map (algebraMap K L))
        (Units.map (algebraMap K L) a) b) =
      adicKummerCup ℓ K hℓ a (Algebra.normUnits K b) := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  rw [tateTwistTwoCor_eq_finInsepDegree_nsmul_explicitCorMap2 τ, smul_apply, adicKummerCup_def,
    adicKummerCup_def, ← explicitMap1_padicTateTwistKummerMap τ hℓ,
    ← tateTwistCor_padicTateTwistKummerMap hℓ b,
    tateTwistCor_eq_finInsepDegree_nsmul_explicitCorMap1 τ, smul_apply, map_nsmul]
  congr 1
  refine explicitCorMap2_explicitCup11_explicitMap1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun x y ↦ ?_) _ _
  refine (ContinuousAddEquiv.symm_apply_eq _).2 ?_
  simp

end DegreeTwo

/-! ### The transfer square -/

section Square

variable {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The adic Tate symbol commutes with the norm on `K₂`**: for a finite extension `L / K`,
separable or not, `h_K (N x) = cor (h_L x)` for every `x ∈ K₂(L)`. -/
theorem adicTateSymbol_transfer (hℓ : IsUnit (ℓ : K)) (x : MilnorK.degree L 2) :
    adicTateSymbol ℓ K hℓ (MilnorK.degreeTwoEquiv K (MilnorK.transfer K L 2 x)) =
      tateTwistTwoCor ℓ K L (adicTateSymbol ℓ L (by simpa using hℓ.map (algebraMap K L))
        (MilnorK.degreeTwoEquiv L x)) := by
  have := SymbolGroup.apply_transfer_of_apply_symbol_algebraMap (F := K)
    (T := fun E _ _ _ ↦ (tateTwistTwoCor ℓ K E).comp
      (adicTateSymbol ℓ E (by simpa using hℓ.map (algebraMap K E)))) ?_ L x
  · simpa using this
  · intro M E _ _ _ _ _ _ _ _ a b
    have : FiniteDimensional M E := .right K M E
    have hM : IsUnit (ℓ : M) := by simpa using hℓ.map (algebraMap K M)
    simp only [AddMonoidHom.comp_apply, adicTateSymbol_symbol]
    rw [← tateTwistTwoCor_adicKummerCup hM, tateTwistTwoCor_tateTwistTwoCor]

omit [FiniteDimensional K L] in
/-- If the Tate symbol of `x ∈ K₂(L)` is the image of a class `y` over `K`, then the Tate symbol of
the norm of `x` is `[L : K] y`. If `L / K` is infinite, both are `0`. -/
theorem adicTateSymbol_transfer_of_eq_tateTwistTwoBaseChange (hℓ : IsUnit (ℓ : K))
    {x : MilnorK.degree L 2}
    {y : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))}
    (hxy : adicTateSymbol ℓ L (by simpa using hℓ.map (algebraMap K L))
      (MilnorK.degreeTwoEquiv L x) = tateTwistTwoBaseChange ℓ K L y) :
    adicTateSymbol ℓ K hℓ (MilnorK.degreeTwoEquiv K (MilnorK.transfer K L 2 x)) =
      Module.finrank K L • y := by
  by_cases hfin : FiniteDimensional K L
  swap
  · rw [MilnorK.transfer_of_not_finiteDimensional hfin, Module.finrank_of_not_finite hfin]
    simp
  rw [adicTateSymbol_transfer, hxy, tateTwistTwoCor_tateTwistTwoBaseChange]

end Square

end TauCeti
