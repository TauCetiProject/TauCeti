/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration

/-!
# Weights of a representation induced from a character of a dynamic parabolic

Let `l` be a cocharacter of a smooth connected affine group `G` over a field, let `χ` be a character
of its dynamic parabolic `P(l)`, and let `n` be the weight of `l` on `χ`. This file shows that every
weight of `l` on the induced representation `Ind_{P(l)}^G χ`, the functions `F` on `G` with
`F(b g) = χ(b) F(g)`, is at least `n`.

For a split reductive group and a cocharacter `l` that is negative on the positive roots, `P(l)` is
the Borel subgroup `B⁻` opposite to the positive one. The statement then says that the weights of
`∇(χ) = Ind_{B⁻}^G χ` are bounded above by `χ` when paired with `-l`.

If moreover a rational point of `G` conjugates `l` to its opposite `t ↦ l(t⁻¹)`, then the weights
of `l` on every representation of `G` are symmetric about zero. So the weights of `l` on
`Ind_{P(l)}^G χ` lie between `n` and `-n`. For a split reductive group, a representative of the
longest element `w₀` of the Weyl group is such a point for `l = -2ρ^∨`.

## Main results

* `BialgHom.weightFiltration_leftWeightSubcomodule_eq_top`: the lower bound for the weights of
  functions of a given left weight under a subgroup `B`, if a function on `G` is determined by its
  values on the products of points of `B` and of the opposite dynamic parabolic `P(l⁻¹)`.
* `BialgHom.weightFiltration_leftWeightSubcomodule_parabolic_eq_top`: the lower bound for a
  character of `P(l)`.
* `BialgHom.weightFiltration_eq_bot_of_conjCocharacter_eq_oppositeCocharacter`: if a rational point
  conjugates `l` to its opposite, a lower bound `a` for the weights gives the upper bound `-a`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.2.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.Comodule
open scoped TensorProduct

namespace BialgHom

section Ring

variable {R H D E : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  [Semiring D] [Bialgebra R D] [AddCommMonoid E] [Module R E]

/-- **A lower bound for the weights of an induced representation.** Let `f : H → D` be the
restriction of functions to a subgroup `B` of `G` through which the cocharacter `l` factors, as `m`,
and let `χ` be a character of `B` of weight `n` for `m`. Let `g` be a linear map which kills the
functions vanishing on the opposite dynamic parabolic `P(l⁻¹)`, for example the restriction to a
subgroup of `P(l⁻¹)`. If `(f ⊗ g) ∘ Δ` is injective, then every weight of `l` on the functions `F`
on `G` with `F(b g) = χ(b) F(g)` is at least `n`. -/
theorem weightFiltration_leftWeightSubcomodule_eq_top {l : H →ₐc[R] LaurentPolynomial R}
    (f : H →ₐc[R] D) (m : D →ₐc[R] LaurentPolynomial R) (hl : m.comp f = l) (g : H →ₗ[R] E)
    (hg : ∀ h ∈ parabolicDefiningHopfIdeal l.oppositeCocharacter, g h = 0)
    (hfg : Function.Injective
      (TensorProduct.map (f.toCoalgHom : H →ₗ[R] D) g ∘ₗ Coalgebra.comul))
    {χ : GroupLike R D} {n : ℤ} (hχ : m χ = LaurentPolynomial.T n) :
    l.weightFiltration (χ.leftWeightSubcomodule f.toCoalgHom) n = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ l.mem_weightFiltration_iff.mpr fun i hi ↦ ?_
  set t := l.cocharacterWeightProj (χ.leftWeightSubcomodule f.toCoalgHom) i v
  have ht : (t : H) ∈ l.oppositeCocharacter.cocharacterWeightSpace H (-i) := by
    rw [cocharacterWeightSpace_oppositeCocharacter, neg_neg]
    rw [← Subcomodule.subtype_apply]
    exact l.map_mem_cocharacterWeightSpace (Subcomodule.subtype _)
      (l.cocharacterWeightProj_mem i v)
  have hχt := GroupLike.mem_leftWeightSubcomodule.mp t.property
  -- The function `t` has weight `-n` for the left translations by the opposite of `l`.
  have hleft : l.oppositeCocharacter.toLinearMap.rTensor H (Coalgebra.comul (t : H)) =
      LaurentPolynomial.T (-n) ⊗ₜ[R] (t : H) := by
    have hcomp : l.oppositeCocharacter.toLinearMap =
        (LaurentPolynomial.invert.toLinearMap ∘ₗ m.toLinearMap) ∘ₗ
          (f.toCoalgHom : H →ₗ[R] D) := by
      ext x
      simp [← hl]
    rw [hcomp, LinearMap.rTensor_comp_apply, hχt, LinearMap.rTensor_tmul]
    simp [hχ]
  -- So `t` is a coefficient of negative degree of its conjugates and vanishes on `P(l⁻¹)`.
  have hgt : g t = 0 := hg _ <| by
    have hc := l.oppositeCocharacter.conjugationCoeff_of_mem_cocharacterWeightSpace_self ht hleft
      (i - n)
    rw [ite_eq_left (by ring), conjugationCoeff_apply] at hc
    rw [← hc]
    exact coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal _ _ (sub_neg.mpr hi)
  refine Subtype.ext (hfg ?_)
  rw [ZeroMemClass.coe_zero, map_zero, LinearMap.comp_apply, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, hχt, LinearMap.lTensor_tmul, hgt, TensorProduct.tmul_zero]

end Ring

section Reversal

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R} {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **Symmetry of the weights.** If a rational point of `G` conjugates the cocharacter `l` to its
opposite and every weight of `l` on a representation `V` of `G` is at least `a`, then every weight
is at most `-a`. -/
theorem weightFiltration_eq_bot_of_conjCocharacter_eq_oppositeCocharacter
    {g : WithConv (H →ₐ[R] R)} (hg : l.conjCocharacter g = l.oppositeCocharacter) {a b : ℤ}
    (ha : l.weightFiltration V a = ⊤) (hb : -a < b) : l.weightFiltration V b = ⊥ := by
  rw [weightFiltration_def, iSup₂_eq_bot]
  refine fun i hi ↦ (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  have htop : l.oppositeCocharacter.weightFiltration V a = ⊤ := by
    rw [← hg, ← map_weightFiltration_basePointsRepresentation, ha, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (Representation.apply_bijective (basePointsRepresentation V) g).surjective
  -- A vector of weight `i` for `l` has weight `-i < a` for the opposite of `l`.
  have hv' : v ∈ l.oppositeCocharacter.cocharacterWeightSpace V (-i) := by
    rwa [cocharacterWeightSpace_oppositeCocharacter, neg_neg]
  rw [← l.oppositeCocharacter.cocharacterWeightProj_of_mem hv']
  exact l.oppositeCocharacter.mem_weightFiltration_iff.mp (htop ▸ Submodule.mem_top) (-i)
    (by omega)

end Reversal

section Parabolic

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] LaurentPolynomial k)

/-- **The weights of a representation induced from a dynamic parabolic.** Let `G` be smooth and
connected over a field, and let `χ` be a character of `P(l)` of weight `n` for `l`. Then every
weight of `l` on `Ind_{P(l)}^G χ` is at least `n`. -/
theorem weightFiltration_leftWeightSubcomodule_parabolic_eq_top
    {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)} {n : ℤ}
    (hχ : l.parabolicCocharacter χ = LaurentPolynomial.T n) :
    l.weightFiltration (χ.leftWeightSubcomodule (Bialgebra.Quotient.mkBialgHom
      (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom) n = ⊤ := by
  refine weightFiltration_leftWeightSubcomodule_eq_top _ l.parabolicCocharacter
    l.parabolicCocharacter_comp_mkBialgHom
    (Ideal.Quotient.mkₐ k l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal).toLinearMap
    (fun h hh ↦ ?_) ?_ hχ
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (l.oppositeCocharacter.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal hh)
  · have h := l.oppositeCocharacter.injective_map_parabolic_oppositeCocharacter_unipotent_comp_comul
    rw [oppositeCocharacter_oppositeCocharacter] at h
    exact h

end Parabolic

end BialgHom
