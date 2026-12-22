/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Local
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Archimedean
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ProductFormula

/-!
# The product formula for the local factors of an isogeny and its dual

Let `φ : E₁ → E₂` be an isogeny of degree `n` of elliptic curves over a number field `K`, with
dual `φ̂`. At a place `v` of `K` with completion `K_v`, write

`z_v(φ) = [E₂(K_v) : φ E₁(K_v)] / #E₁(K_v)[φ]`

for the local Kummer ratio, `TauCeti.Isogeny.kummerRatio` of the base change of `φ` to `K_v`. It
is also `#H¹_φ(K_v) / #E₁(K_v)[φ]`, where `H¹_φ(K_v)` is the local condition at `v` of the
`φ`-Selmer group
(`TauCeti.Isogeny.kummerRatio_baseChange_eq_natCard_localCondition_selmerStructure_div`): this is
the local factor at `v` in Cassels' formula

`#Sel_φ / #Sel_φ̂ = (#E₁(K)[φ] / #E₂(K)[φ̂]) · ∏_v z_v(φ)`

for the ratio of the orders of the Selmer groups of `φ` and `φ̂`. The local factors of `φ` and `φ̂`
at `v` multiply to the inverse of the normalised absolute value of `n` at `v`:

* at a finite place, `z_v(φ) · z_v(φ̂) = #(𝒪_v ⧸ n 𝒪_v)`, from the local index identity
  `index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul_of_localField` (in the
  namespace `TauCeti.Isogeny.Hom`);
* at an infinite place `w`, `z_w(φ) · z_w(φ̂) = n ^ (-m_w)`, where `m_w` is `1` at a real and `2`
  at a complex place
  (`TauCeti.Isogeny.degree_pow_mult_mul_natCard_range_kummerMap_mul_dual_completion`).

This file proves the **product formula**

`∏_v z_v(φ) · z_v(φ̂) = 1`,

the product running over all places of `K`, finite and infinite. The finite places contribute
`∏_v #(𝒪_v ⧸ n 𝒪_v) = N_{K/ℚ}(n) = n ^ [K : ℚ]`
(`TauCeti.finprod_natCard_quotient_span_natCast`), and the infinite places `n ^ (-∑_w m_w)`, with
`∑_w m_w = [K : ℚ]` (`NumberField.InfinitePlace.sum_mult_eq`). The local Kummer ratios of `φ` are
`1` at all but finitely many places, so the formula also reads `(∏_v z_v(φ)) · (∏_v z_v(φ̂)) = 1`:
the product of local factors in Cassels' formula for `φ̂` is the inverse of that for `φ`. Over `ℚ`
this is also a consequence of the
relation of the local factors with periods and Tamagawa numbers
(`TauCeti.Isogeny.kummerRatioProduct_mul_kummerRatioProduct`); the argument here uses only the local
indices and holds over every number field.

By local Tate duality, `#H¹(K_v, E₁[φ]) = #H¹_φ(K_v) · #H¹_φ̂(K_v)`
(`TauCeti.Isogeny.natCard_localKummerCondition_mul_dual_eq_natCard_H1_placeCompletion`), so the
product formula is equivalently the product formula

`∏_v #H¹(K_v, E₁[φ]) / (#H⁰(K_v, E₁[φ]) · #H⁰(K_v, E₂[φ̂])) = 1`

for the local Euler characteristics of the kernel `E₁[φ]` and of its Cartier dual `E₂[φ̂]`, which
is the form in which local Euler characteristics enter the comparison of Selmer groups of dual
finite Galois modules through global duality.

## Main results

* `TauCeti.Isogeny.hasFiniteMulSupport_kummerRatio_baseChange_place`: the local Kummer ratios of `φ`
  are `1` at all but finitely many places.
* `TauCeti.Isogeny.finprod_kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_eq_one`: the
  product formula `∏_v z_v(φ) · z_v(φ̂) = 1`.
* `finprod_kummerRatio_baseChange_mul_finprod_kummerRatio_dual_baseChange_eq_one` (in the namespace
  `TauCeti.Isogeny`): `(∏_v z_v(φ)) · (∏_v z_v(φ̂)) = 1`.
* `finprod_natCard_localCondition_selmerStructure_div_mul_finprod_dual_eq_one` (in the namespace
  `TauCeti.Isogeny`): the same for the local factors `#H¹_φ(K_v) / #E₁(K_v)[φ]` and
  `#H¹_φ̂(K_v) / #E₂(K_v)[φ̂]` of the Selmer groups of `φ` and `φ̂`.
* `finprod_natCard_H1_kerCoeff_div_natCard_ker_mul_natCard_ker_dual_eq_one` (in the namespace
  `TauCeti.Isogeny`): the product formula for the local Euler characteristics of `E₁[φ]`.

## References

* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, §§2, 5 and 7.
-/

public section

noncomputable section

open IsDedekindDomain NumberField ValuativeRel

namespace TauCeti.Isogeny

open Hom

section KummerRatio

variable {K : Type*} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- At a finite place `v`, the local Kummer ratios of `φ` and `φ̂` multiply to `#(𝒪_v ⧸ n 𝒪_v)`. -/
private theorem kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_adicCompletion
    (v : HeightOneSpectrum (𝓞 K)) :
    (φ.baseChange (v.adicCompletion K)).kummerRatio *
        (φ.dual.baseChange (v.adicCompletion K)).kummerRatio =
      Nat.card (𝒪[v.adicCompletion K] ⧸ Ideal.span {(φ.degree : 𝒪[v.adicCompletion K])}) := by
  classical
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  set ψ := φ.baseChange (v.adicCompletion K)
  have hdeg : ψ.degree = φ.degree := degree_baseChange φ
  have hn : ((ofIsogeny ψ).degree : v.adicCompletion K) ≠ 0 := by
    rw [degree_ofIsogeny]
    exact (isUnit_natCast_of_ne_zero ℚ ψ.degree_ne_zero).ne_zero
  have h :=
    Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul_of_localField _ hn
  rw [dual_ofIsogeny, degree_ofIsogeny, hdeg] at h
  have := (ofIsogeny ψ).finite_ker_pointMapHom (ofIsogeny_ne_zero ψ)
  have := (ofIsogeny ψ.dual).finite_ker_pointMapHom (ofIsogeny_ne_zero ψ.dual)
  have hψ : φ.dual.baseChange (v.adicCompletion K) = ψ.dual := dual_map φ _
  rw [hψ, kummerRatio_def, kummerRatio_def, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))]
  exact_mod_cast h.trans (by ring)

omit [NumberField K] in
/-- At an infinite place `w`, the local Kummer ratios of `φ` and `φ̂` multiply to `n ^ (-m_w)`. -/
private theorem kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_completion
    (w : InfinitePlace K) :
    (φ.baseChange w.Completion).kummerRatio * (φ.dual.baseChange w.Completion).kummerRatio =
      ((φ.degree : ℚ) ^ w.mult)⁻¹ := by
  classical
  set ψ := φ.baseChange w.Completion
  have hdeg : ψ.degree = φ.degree := degree_baseChange φ
  obtain ⟨_, _⟩ := ψ.isSeparable_dual_and_self_iff.2
    (isUnit_natCast_of_ne_zero ℚ ψ.degree_ne_zero).ne_zero
  have h := ψ.degree_pow_mult_mul_natCard_range_kummerMap_mul_dual_completion
  rw [natCard_range_kummerMap, natCard_range_kummerMap, hdeg] at h
  have := (ofIsogeny ψ).finite_ker_pointMapHom (ofIsogeny_ne_zero ψ)
  have := (ofIsogeny ψ.dual).finite_ker_pointMapHom (ofIsogeny_ne_zero ψ.dual)
  have hψ : φ.dual.baseChange w.Completion = ψ.dual := dual_map φ _
  have hn : (φ.degree : ℚ) ^ w.mult ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr φ.degree_ne_zero)
  rw [hψ, kummerRatio_def, kummerRatio_def, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')), eq_comm, inv_mul_eq_iff_eq_mul₀ hn]
  exact_mod_cast h.symm

/-- **The local Kummer ratios are `1` at almost every place**: for an isogeny `φ` over a number
field `K`, the Kummer ratio `[E₂(K_v) : φ E₁(K_v)] / #E₁(K_v)[φ]` of its base change to the
completion `K_v` is `1` at all but finitely many places `v` of `K`. -/
theorem hasFiniteMulSupport_kummerRatio_baseChange_place :
    Function.HasFiniteMulSupport fun v : GlobalNumberFields.Place K ↦
      (φ.baseChange v.Completion).kummerRatio := by
  refine hasFiniteMulSupport_sum_type ?_ (Set.toFinite _)
  -- at a finite place, the Kummer ratio over the completion is the finite local Kummer ratio
  have h : (fun v : GlobalNumberFields.Place K ↦ (φ.baseChange v.Completion).kummerRatio) ∘
      Sum.inl = φ.finiteKummerRatio (R := 𝓞 K) :=
    funext fun v ↦ (kummerRatio_baseChange φ).trans (finiteKummerRatio_def φ v).symm
  rw [h]
  exact φ.hasFiniteMulSupport_finiteKummerRatio (Nat.cast_ne_zero.mpr φ.degree_ne_zero)

/-- **The product formula for the local Kummer ratios of an isogeny and its dual**: for an isogeny
`φ` over a number field `K`, the product over all places `v` of `K`, finite and infinite, of
`z_v(φ) · z_v(φ̂)` is `1`, where `z_v(φ) = [E₂(K_v) : φ E₁(K_v)] / #E₁(K_v)[φ]` is the Kummer ratio
of the base change of `φ` to the completion `K_v`. -/
theorem finprod_kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_eq_one :
    ∏ᶠ v : GlobalNumberFields.Place K,
      (φ.baseChange v.Completion).kummerRatio * (φ.dual.baseChange v.Completion).kummerRatio =
        1 := by
  have hn : (φ.degree : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hfin := hasFiniteMulSupport_natCard_quotient_span_natCast K hn
  rw [finprod_sum_type _ ?hl (Set.toFinite _)]
  case hl =>
    refine (hfin.fun_comp (g := ((↑) : ℕ → ℚ)) Nat.cast_one).subset fun v hv ↦ ?_
    simpa only [Function.mem_mulSupport, Function.comp_apply,
      kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_adicCompletion] using hv
  simp_rw [kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_adicCompletion,
    kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_completion, ← Nat.cast_finprod',
    finprod_natCard_quotient_span_natCast K hn, finprod_eq_prod_of_fintype,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr φ.degree_ne_zero))

/-- **The product formula for the local Kummer ratios of an isogeny and its dual**, as a product
of two finitary products: for an isogeny `φ` over a number field `K`,
`(∏_v z_v(φ)) · (∏_v z_v(φ̂)) = 1`, the products running over all places `v` of `K`, where
`z_v(φ) = [E₂(K_v) : φ E₁(K_v)] / #E₁(K_v)[φ]`. -/
theorem finprod_kummerRatio_baseChange_mul_finprod_kummerRatio_dual_baseChange_eq_one :
    (∏ᶠ v : GlobalNumberFields.Place K, (φ.baseChange v.Completion).kummerRatio) *
      ∏ᶠ v : GlobalNumberFields.Place K, (φ.dual.baseChange v.Completion).kummerRatio = 1 := by
  rw [← finprod_mul_distrib φ.hasFiniteMulSupport_kummerRatio_baseChange_place
    φ.dual.hasFiniteMulSupport_kummerRatio_baseChange_place]
  exact φ.finprod_kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_eq_one

/-- **The product formula for the local factors of the Selmer groups of an isogeny and its dual**:
for an isogeny `φ` over a number field `K` and embeddings `τ v` of separable closures at the places
`v` of `K`,

`(∏_v #H¹_φ(K_v) / #E₁(K_v)[φ]) · (∏_v #H¹_φ̂(K_v) / #E₂(K_v)[φ̂]) = 1`,

the products running over all places of `K`, where `H¹_φ(K_v)` and `H¹_φ̂(K_v)` are the local
conditions at `v` of the `φ`- and `φ̂`-Selmer structures. These are the products of local factors
in Cassels' formulas for `#Sel_φ / #Sel_φ̂` and for `#Sel_φ̂ / #Sel_φ`. -/
theorem finprod_natCard_localCondition_selmerStructure_div_mul_finprod_dual_eq_one
    [∀ v : GlobalNumberFields.Place K, DecidableEq v.Completion]
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    (∏ᶠ v : GlobalNumberFields.Place K, (Nat.card ((φ.selmerStructure τ).localCondition v) /
        Nat.card (ofIsogeny (φ.baseChange v.Completion)).pointMapHom.ker : ℚ)) *
      ∏ᶠ v : GlobalNumberFields.Place K, (Nat.card ((φ.dual.selmerStructure τ).localCondition v) /
        Nat.card (ofIsogeny (φ.dual.baseChange v.Completion)).pointMapHom.ker : ℚ) = 1 := by
  obtain ⟨_, _⟩ := φ.isSeparable_dual_and_self_iff.2 (Nat.cast_ne_zero.mpr φ.degree_ne_zero)
  simp_rw [← kummerRatio_baseChange_eq_natCard_localCondition_selmerStructure_div]
  exact φ.finprod_kummerRatio_baseChange_mul_finprod_kummerRatio_dual_baseChange_eq_one

end KummerRatio

section EulerCharacteristic

open TauCeti.ContCohomology

variable {K : Type} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- **The product formula for the local Euler characteristics of `E₁[φ]`**: for an isogeny `φ` over
a number field `K`, the product over all places `v` of `K`, finite and infinite, of

`#H¹(K_v, E₁[φ]) / (#E₁(K_v)[φ] · #E₂(K_v)[φ̂])`

is `1`. By local duality the numerator is `#H¹_φ(K_v) · #H¹_φ̂(K_v)`
(`TauCeti.Isogeny.natCard_localKummerCondition_mul_dual_eq_natCard_H1_placeCompletion`), so the
factor at `v` is `z_v(φ) · z_v(φ̂)`. -/
theorem finprod_natCard_H1_kerCoeff_div_natCard_ker_mul_natCard_ker_dual_eq_one
    [∀ v : GlobalNumberFields.Place K, DecidableEq v.Completion] :
    ∏ᶠ v : GlobalNumberFields.Place K,
      (Nat.card (H1 (AbsoluteGaloisGroup v.Completion)
          (ofIsogeny (φ.baseChange v.Completion)).KerCoeff) /
        (Nat.card (ofIsogeny (φ.baseChange v.Completion)).pointMapHom.ker *
          Nat.card (ofIsogeny (φ.dual.baseChange v.Completion)).pointMapHom.ker) : ℚ) = 1 := by
  refine (finprod_congr fun v ↦ ?_).trans
    φ.finprod_kummerRatio_baseChange_mul_kummerRatio_dual_baseChange_eq_one
  set ψ := φ.baseChange v.Completion
  have hn : (ψ.degree : v.Completion) ≠ 0 := by
    rw [degree_baseChange, ← map_natCast (algebraMap K v.Completion)]
    exact (map_ne_zero_iff _ (algebraMap K v.Completion).injective).mpr
      (Nat.cast_ne_zero.mpr φ.degree_ne_zero)
  obtain ⟨_, _⟩ := ψ.isSeparable_dual_and_self_iff.2 hn
  have hψ : φ.dual.baseChange v.Completion = ψ.dual := dual_map φ _
  rw [← φ.natCard_localKummerCondition_mul_dual_eq_natCard_H1_placeCompletion v, hψ,
    ← range_kummerMap, ← range_kummerMap, natCard_range_kummerMap, natCard_range_kummerMap,
    kummerRatio_def, kummerRatio_def, div_mul_div_comm, Nat.cast_mul]

end EulerCharacteristic

end TauCeti.Isogeny
