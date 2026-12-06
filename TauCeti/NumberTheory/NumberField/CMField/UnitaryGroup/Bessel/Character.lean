/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.RootSum
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMType.AddChar

/-!
# The finite and archimedean Bessel characters

For a rational Bessel element, the product of its archimedean waves can be evaluated at a
finite adelic lift of its reduction, even when the congruence is in coordinates conjugated by
a class representative. The inverse different ensures that dividing by the level in the
finite character does not distinguish lifts with the same reduction.

The comparison is that of `New.Filling.prod_wave_eq_star_unipotentChar` in
[grh-lean, BesselLevelStructure.lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean
-/

public section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped BigOperators ComplexConjugate NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The finite Bessel character with shift `c` in the inverse different and level parameter `g`
only depends on the conjugated reduction. Here the argument of the standard additive character
is `c * σ / g`, with `σ` the Bessel simple-root sum. -/
theorem finiteAdeleAddChar_besselSimpleRootSum_eq_of_conj_congruent
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝔸ᶠ[E]} {g : 𝔸ᶠ[E]ˣ}
    {u k h : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselS ϱ T) (hk : k ∈ besselS ϱ T)
    (hh : h ∈ besselS ϱ T)
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈
      besselCongruenceSubgroup ϱ T (integralAdeles (𝓞 E) E).toSubring g)
    {c : E} (hc : c ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E)) :
    finiteAdeleAddChar E (algebraMap E _ c * ((↑g⁻¹ : 𝔸ᶠ[E]) * besselSimpleRootSum u)) =
      finiteAdeleAddChar E (algebraMap E _ c * ((↑g⁻¹ : 𝔸ᶠ[E]) * besselSimpleRootSum k)) := by
  have hint := inv_mul_sub_besselSimpleRootSum_mem_of_conj_congruent hu hk hh hcong
  have hdual := (algebraMap_mem_finiteAdelicIdeal_iff
    (Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) c).mpr hc
  have hz := (forall_finiteAdeleAddChar_mul_eq_one_iff _).mpr hdual _ hint
  rw [mul_sub, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv] at hz
  exact mul_inv_eq_one.mp hz

/-- **The Bessel character on a rational term.** Take a generator `δ` of the different and a
level parameter `M`. The product of the waves of the simple-root sums after level dilation
by `φ(Mδ)/(2πi)` is the conjugate of the finite character `ψ_f(−σ(k)/(Mδ))`. The finite adelic
matrix `u` is the diagonal image of the rational matrix `γ`, and `k` has the same reduction as
`h⁻¹ u h` at level `M`. The element `h` may in particular be a representative in the Bessel Levi
subgroup. -/
theorem prod_exp_besselSimpleRootSum_eq_conj_of_conj_congruent
    (Φ : CMType E) (M δ : Eˣ)
    (hδ : (↑(differentIdeal ℤ (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (δ : E))
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) E} {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝔸ᶠ[E]}
    {γ : unitaryGroupOf (splitGram ϱ T)} (hγ : γ ∈ besselS ϱ T)
    {u k h : unitaryGroupOf (splitGram ϱ T')}
    (hmat : ((u : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) _ 𝔸ᶠ[E]) =
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map
        (algebraMap E 𝔸ᶠ[E]))
    (hk : k ∈ besselS ϱ T') (hh : h ∈ besselS ϱ T')
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈ besselCongruenceSubgroup ϱ T'
      (integralAdeles (𝓞 E) E).toSubring (unitEmbedding (𝓞 E) E M)) :
    (∏ φ ∈ (Φ : Set (E →+* ℂ)).toFinite.toFinset,
      let w := 2 * (Real.pi : ℂ) * I * φ (((M * δ)⁻¹ : Eˣ) * besselSimpleRootSum γ)
      exp (w - conj w)) =
      conj (finiteAdeleAddChar E (algebraMap E _ (-((↑(M * δ)⁻¹ : E))) *
        besselSimpleRootSum k) : ℂ) := by
  have hu : u ∈ besselS ϱ T' := by
    refine mem_partialUnitriangularSubgroup.mpr fun i j hji hj ↦ ?_
    rw [hmat, Matrix.map_apply, mem_partialUnitriangularSubgroup.mp hγ i j hji hj]
    simp [Matrix.one_apply]
  have hσ : algebraMap E 𝔸ᶠ[E] (besselSimpleRootSum γ) = besselSimpleRootSum u := by
    simp only [besselSimpleRootSum_def, map_sum, hmat, Matrix.map_apply]
  have hgen : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (↑δ⁻¹ : E) := by
    rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, ← hδ,
      coeIdeal_differentIdeal ℤ ℚ E, inv_inv]
  have hδmem : -(↑δ⁻¹ : E) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [hgen, FractionalIdeal.mem_spanSingleton]
    exact ⟨-1, by simp⟩
  have hfin := finiteAdeleAddChar_besselSimpleRootSum_eq_of_conj_congruent hu hk hh hcong hδmem
  have hprod := Φ.prod_exp_sub_conj_mul_eq_conj_finiteAdeleAddChar
    (-((↑(M * δ)⁻¹ : E) * besselSimpleRootSum γ))
  simp only [map_neg, mul_neg, neg_mul, neg_neg] at hprod
  have hscale : algebraMap E 𝔸ᶠ[E] (-(↑(M * δ)⁻¹ : E)) =
      algebraMap E _ (-(↑δ⁻¹ : E)) * (↑(unitEmbedding (𝓞 E) E M)⁻¹ : 𝔸ᶠ[E]) := by
    rw [← map_inv (unitEmbedding (𝓞 E) E), unitEmbedding_apply, ← map_mul, _root_.mul_inv_rev,
      Units.val_mul, neg_mul]
  rw [hprod]
  apply congrArg (fun z : Circle ↦ conj (z : ℂ))
  rw [← map_neg, ← neg_mul, map_mul, hσ, hscale, mul_assoc, mul_assoc]
  exact hfin

end TauCeti
