/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CoherentSigns.Multipointed
public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic
public import TauCeti.LinearAlgebra.Finsupp.BaseChange
public import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# The signed full multi-pointed differential of a Heegaard diagram

The full complex of a multi-pointed Heegaard diagram
(`TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic`) has one variable `X_z` for each basepoint `z`,
and its differential records the multiplicity `n_z(φ)` of each counted Whitney disk `φ` at each
basepoint as the power `X_z ^ n_z(φ)`. Over the integers the counted disks carry signs from an
orientation system. This file sets up the signed version for the abstract region incidence data
`TauCeti.HeegaardRegionSystem`, counting nonnegative domains in place of holomorphic disks as the
other differentials do. For a sign `ε(x, y, D) ∈ ℤˣ` on domains:

* the **signed full coefficient** `H.signedFullCoefficient ε χ x y : MvPolynomial Basepoint ℤ` is
  the sum of `ε(x, y, D) ∏_z X_z ^ n_z(D)` over the domains `D ∈ H.minusDomains χ x y`; its
  coefficient of a monomial is the signed count of the domains with these multiplicities
  (`coeff_signedFullCoefficient`);
* the **signed full differential** `H.signedFullDifferential ε χ` is the endomorphism of the free
  module on the generators over `ℤ[X_z : z]` with these coefficients.

The other differentials are its specializations.

* **Reduction modulo two** forgets the signs and gives the full differential
  (`mapRange_map_signedFullDifferential`).
* **Setting every variable to `U`** gives the signed minus differential
  (`mapRange_aeval_X_signedFullDifferential`), which records only the total multiplicity at the
  basepoints; it is the base change of the signed full differential along this evaluation
  (`signedMinusDifferential_eq_finsuppBaseChange`).
* **Setting every variable to `0`** gives the signed hat differential when the counts are finite
  (`mapRange_constantCoeff_signedFullDifferential`).

If the signed full differential squares to zero, so do these three.

**Dependence on the coherent orientations.** Two orientation systems differ by a coherent sign
system through the basepoints `s`, an element of `H.unpointed.CoherentSigns`
(`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Unpointed`), and the signs change from `ε` to
`ε * s.sign`. Let `A z`, one for each basepoint `z`, be domains from every generator to itself,
periodic once the basepoints are forgotten, with multiplicity one at `z` and zero at the other
basepoints, such as the components of `Σ - α` in a diagram whose basepoints lie in distinct
components (`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Multipointed`). There are two kinds of
change whose effect on the differential is undone by an invertible change of the chains, which is
`ℤ[X_z : z]`-linear for the first and only semilinear for the second:

* a **gauge transformation** `coboundary H.unpointed g` multiplies the coefficient from `x` to `y`
  by `g(x) g(y)`, so it conjugates the differential by the diagonal isomorphism `x ↦ g(x) x`
  (`signedFullDifferential_mul_coboundary`);
* the system `extendFamily hA hA' (1, c)` which gives each `A z` the sign `c z` and is trivial on
  the domains avoiding the basepoints multiplies the term of a domain `D` by `∏_z (c z) ^ n_z(D)`,
  so it **rescales the variables** `X_z ↦ c z • X_z` (`MvPolynomial.rescale`): the differential
  changes only by this substitution of the variables, a ring automorphism of `ℤ[X_z : z]`, so the
  two complexes are isomorphic semilinearly along it rather than `ℤ[X_z : z]`-linearly
  (`signedFullCoefficient_mul_sign_extendFamily_one`,
  `signedFullDifferential_mul_sign_extendFamily_one_mapRange`).

When every generator is joined by a domain to a fixed generator, two coherent sign systems through
the basepoints whose restrictions to the domains avoiding the basepoints have the same characters
differ by a product of these two kinds of change. Hence their signed full differentials are
intertwined by a gauge transformation following a
rescaling of the variables (`exists_signedFullDifferential_mul_sign_signEquiv_mapRange`), and one
squares to zero exactly when the other does
(`signedFullDifferential_mul_sign_comp_self_eq_zero_iff`). So, up to this semilinear isomorphism,
the signed full complex depends on the coherent orientations only through the class of their
restriction, a character of the periodic domains with values in `ℤˣ`
(`CoherentSigns.quotientRangeCoboundaryFamilySignEquiv`); the signs of the components `A z` are
absorbed by the variables. For a balanced diagram this applies to the components of `Σ - α`
(`exists_signedFullDifferential_mul_sign_signEquiv_mapRange_of_sameAlphaComponent`).

As for the other signed differentials, no sign `ε` for which the signed full differential squares to
zero is constructed here: on a genuine diagram it comes from coherent orientations of the moduli
spaces of holomorphic disks, which are not formalized. The statements hold for every sign `ε`, and
carry `∂ ∘ ∂ = 0` and the finiteness of the counts as hypotheses where they need them.

## Main definitions

* `TauCeti.HeegaardRegionSystem.signedFullCoefficient`: the sum of `ε(x, y, D) ∏_z X_z ^ n_z(D)`
  over the nonnegative domains of Maslov index one from `x` to `y`.
* `TauCeti.HeegaardRegionSystem.signedFullDifferential`: the signed full multi-pointed
  differential over `ℤ[X_z : z]`.

## Main results

* `TauCeti.HeegaardRegionSystem.coeff_signedFullCoefficient`: the coefficients are signed counts of
  domains by their multiplicities at the basepoints.
* `TauCeti.HeegaardRegionSystem.exists_mem_minusDomains_of_coeff_signedFullCoefficient_ne_zero`: a
  nonzero coefficient comes from a counted domain with these multiplicities.
* `TauCeti.HeegaardRegionSystem.mapRange_map_signedFullDifferential`,
  `TauCeti.HeegaardRegionSystem.mapRange_aeval_X_signedFullDifferential` and
  `TauCeti.HeegaardRegionSystem.mapRange_constantCoeff_signedFullDifferential`: the full, signed
  minus and signed hat differentials are specializations.
* `TauCeti.HeegaardRegionSystem.signedFullDifferential_mul_coboundary`: gauge transformations
  conjugate the differential.
* `TauCeti.HeegaardRegionSystem.signedFullDifferential_mul_sign_extendFamily_one_mapRange`: the
  signs of the family `A` rescale the variables.
* `TauCeti.HeegaardRegionSystem.exists_signedFullDifferential_mul_sign_signEquiv_mapRange` and
  `TauCeti.HeegaardRegionSystem.signedFullDifferential_mul_sign_comp_self_eq_zero_iff`: coherent
  sign systems whose restrictions have the same characters give signed full complexes that are
  isomorphic up to the rescaling `X_z ↦ c z • X_z` of the scalars (a semilinear isomorphism).

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems and
  their classification).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (multi-pointed diagrams, with one
  variable for each basepoint).
* I. Zemke, *Link cobordisms and functoriality in link Floer homology*, J. Topol. **12** (2019),
  [arXiv:1610.05207](https://arxiv.org/abs/1610.05207) (the full link Floer complex over the
  integers, with one variable for each basepoint).
-/

public section

open MvPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]

section Coefficient

variable (H) in
/-- The coefficient of the generator `y` in the signed full multi-pointed differential of the
generator `x`, for signs `ε(x, y, D) ∈ ℤˣ` on domains: the sum of `ε(x, y, D) ∏_z X_z ^ n_z(D)` over
the nonnegative domains `D` of Maslov index one from `x` to `y`
(`TauCeti.HeegaardRegionSystem.minusDomains`). For an infinite set of domains the coefficient is
`0`, matching the convention of `TauCeti.HeegaardRegionSystem.fullCoefficient`. -/
noncomputable def signedFullCoefficient (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ)
    (χ : Region → ℤ) (x y : H.Generator) : MvPolynomial Basepoint ℤ :=
  ∑ᶠ D ∈ H.minusDomains χ x y, C (ε x y D : ℤ) * ∏ z, X z ^ (D (H.basepoint z)).toNat

variable {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ} {x y : H.Generator}

theorem signedFullCoefficient_def : H.signedFullCoefficient ε χ x y =
    ∑ᶠ D ∈ H.minusDomains χ x y, C (ε x y D : ℤ) * ∏ z, X z ^ (D (H.basepoint z)).toNat :=
  (rfl)

/-- When finitely many domains are counted, the signed full coefficient is a finite sum. -/
theorem signedFullCoefficient_eq_sum (hfin : (H.minusDomains χ x y).Finite) :
    H.signedFullCoefficient ε χ x y =
      ∑ D ∈ hfin.toFinset, C (ε x y D : ℤ) * ∏ z, X z ^ (D (H.basepoint z)).toNat :=
  finsum_mem_eq_finite_toFinset_sum _ hfin

/-- When infinitely many domains are counted, the signed full coefficient is `0`. -/
theorem signedFullCoefficient_eq_zero_of_infinite (h : (H.minusDomains χ x y).Infinite) :
    H.signedFullCoefficient ε χ x y = 0 :=
  finsum_mem_eq_zero_of_infinite <| by
    rwa [Set.inter_eq_left.mpr fun D _ => Function.mem_support.mpr <| by
      rw [prod_X_pow, C_mul_monomial, mul_one, Ne, monomial_eq_zero]
      exact Units.ne_zero _]

/-- The coefficient of the monomial `∏_z X_z ^ m z` in the signed full coefficient from `x` to `y`
is the sum of the signs of the counted domains from `x` to `y` with multiplicity `m z` at each
basepoint `z`. -/
theorem coeff_signedFullCoefficient (hfin : (H.minusDomains χ x y).Finite)
    (m : Basepoint →₀ ℕ) :
    (H.signedFullCoefficient ε χ x y).coeff m =
      ∑ D ∈ hfin.toFinset with ∀ z, D (H.basepoint z) = (m z : ℤ), (ε x y D : ℤ) := by
  classical
  rw [signedFullCoefficient_eq_sum hfin, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hb := basepoint_nonneg_of_mem_minusDomains (hfin.mem_toFinset.mp hD)
  rw [prod_X_pow, C_mul_monomial, mul_one, coeff_monomial]
  refine if_congr ?_ rfl rfl
  rw [DFunLike.ext_iff]
  refine forall_congr' fun z => ?_
  simp only [Finsupp.indicator_apply, Finset.mem_univ, dite_true]
  have := hb z
  omega

/-- A nonzero coefficient of the monomial `∏_z X_z ^ m z` in the signed full coefficient from `x` to
`y` comes from a counted domain from `x` to `y` with multiplicity `m z` at each basepoint `z`. -/
theorem exists_mem_minusDomains_of_coeff_signedFullCoefficient_ne_zero {m : Basepoint →₀ ℕ}
    (h : (H.signedFullCoefficient ε χ x y).coeff m ≠ 0) :
    ∃ D ∈ H.minusDomains χ x y, ∀ z, D (H.basepoint z) = m z := by
  by_cases hfin : (H.minusDomains χ x y).Finite
  · rw [coeff_signedFullCoefficient hfin] at h
    obtain ⟨D, hD, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hD
    exact ⟨D, hD⟩
  · simp [signedFullCoefficient_eq_zero_of_infinite hfin] at h

/-- **The signed full coefficient modulo two** is the full coefficient: every sign reduces to
`1`. -/
@[simp]
theorem map_signedFullCoefficient :
    map (Int.castRingHom (ZMod 2)) (H.signedFullCoefficient ε χ x y) =
      H.fullCoefficient χ x y := by
  rcases (H.minusDomains χ x y).finite_or_infinite with hfin | hinf
  · rw [signedFullCoefficient_eq_sum hfin, fullCoefficient_eq_sum hfin, map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hε : ((ε x y D : ℤ) : ZMod 2) = 1 := by
      rcases Int.units_eq_one_or (ε x y D) with h | h <;> rw [h] <;> decide
    rw [map_mul, map_C, eq_intCast, hε, C_1, one_mul]
    simp only [map_prod, map_pow, map_X]
  · rw [signedFullCoefficient_eq_zero_of_infinite hinf, fullCoefficient_eq_zero_of_infinite hinf,
      map_zero]

/-- **Setting every variable to `U` gives the signed minus coefficient.** Evaluating every variable
at `X`, the signed full coefficient becomes the signed minus coefficient, which records the total
multiplicity of a domain at the basepoints. -/
@[simp]
theorem aeval_X_signedFullCoefficient :
    aeval (fun _ => Polynomial.X) (H.signedFullCoefficient ε χ x y) =
      H.signedMinusCoefficient ε χ x y := by
  rcases (H.minusDomains χ x y).finite_or_infinite with hfin | hinf
  · rw [signedFullCoefficient_eq_sum hfin, signedMinusCoefficient_eq_sum hfin, map_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hb := basepoint_nonneg_of_mem_minusDomains (hfin.mem_toFinset.mp hD)
    have h : (∑ z, D (H.basepoint z)).toNat = ∑ z, (D (H.basepoint z)).toNat := by
      rw [← Int.toNat_natCast (∑ z, (D (H.basepoint z)).toNat)]
      push_cast
      exact congrArg Int.toNat (Finset.sum_congr rfl fun z _ => (Int.toNat_of_nonneg (hb z)).symm)
    simp [h, Finset.prod_pow_eq_pow_sum]
  · rw [signedFullCoefficient_eq_zero_of_infinite hinf,
      signedMinusCoefficient_eq_zero_of_infinite hinf, map_zero]

/-- **Setting every variable to `0` gives the signed hat coefficient.** When finitely many domains
are counted, the constant coefficient of the signed full coefficient is the signed hat coefficient:
the counted domains with multiplicity zero at every basepoint are those counted by the hat
differential. -/
theorem constantCoeff_signedFullCoefficient (hfin : (H.minusDomains χ x y).Finite) :
    constantCoeff (H.signedFullCoefficient ε χ x y) = H.signedHatCoefficient ε χ x y := by
  have hhat := hfin.subset hatDomains_subset_minusDomains
  have := hhat.fintype
  rw [constantCoeff_eq, coeff_signedFullCoefficient hfin, signedHatCoefficient_def,
    finsum_set_coe_eq_finsum_mem (f := fun D => (ε x y D : ℤ)),
    finsum_mem_eq_finite_toFinset_sum _ hhat]
  refine Finset.sum_congr (Finset.ext fun D => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hatDomains_eq_setOf_mem_minusDomains,
    Set.mem_ofPred_eq, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero]

end Coefficient

variable {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ}

section Differential

variable (H) in
/-- The **signed full multi-pointed differential** for signs `ε(x, y, D) ∈ ℤˣ` on domains: the
linear endomorphism of the free module on the generators over `MvPolynomial Basepoint ℤ` whose
coefficient from `x` to `y` is the signed full coefficient
`TauCeti.HeegaardRegionSystem.signedFullCoefficient`. -/
noncomputable def signedFullDifferential (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ)
    (χ : Region → ℤ) :
    (H.Generator →₀ MvPolynomial Basepoint ℤ) →ₗ[MvPolynomial Basepoint ℤ]
      H.Generator →₀ MvPolynomial Basepoint ℤ :=
  Finsupp.linearCombination _ fun x => Finsupp.equivFunOnFinite.symm (H.signedFullCoefficient ε χ x)

/-- The matrix coefficients of the signed full differential are the signed full coefficients. -/
@[simp]
theorem signedFullDifferential_single_apply (x y : H.Generator) (a : MvPolynomial Basepoint ℤ) :
    H.signedFullDifferential ε χ (Finsupp.single x a) y = a * H.signedFullCoefficient ε χ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of `y` in the signed full differential of a chain `c`. -/
theorem signedFullDifferential_apply (c : H.Generator →₀ MvPolynomial Basepoint ℤ)
    (y : H.Generator) :
    H.signedFullDifferential ε χ c y = c.sum fun x a => a * H.signedFullCoefficient ε χ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

/-- The signed full differential vanishes exactly when all of its coefficients vanish. -/
theorem signedFullDifferential_eq_zero_iff :
    H.signedFullDifferential ε χ = 0 ↔ ∀ x y, H.signedFullCoefficient ε χ x y = 0 :=
  Finsupp.linearCombination_equivFunOnFinite_symm_eq_zero_iff

/-- **Changing the coefficients of the signed full differential.** Applying a ring homomorphism `f`
to the coefficients of a chain, the coefficient of `y` in the image of the signed full differential
is the sum of the coefficients of the image of the chain, multiplied by the images under `f` of the
signed full coefficients. -/
theorem mapRange_signedFullDifferential_apply {S F : Type*} [CommSemiring S]
    [FunLike F (MvPolynomial Basepoint ℤ) S] [RingHomClass F (MvPolynomial Basepoint ℤ) S] (f : F)
    (c : H.Generator →₀ MvPolynomial Basepoint ℤ) (y : H.Generator) :
    Finsupp.mapRange f (map_zero f) (H.signedFullDifferential ε χ c) y =
      (Finsupp.mapRange f (map_zero f) c).sum fun x a =>
        a * f (H.signedFullCoefficient ε χ x y) := by
  rw [Finsupp.mapRange_apply, signedFullDifferential_apply, map_finsuppSum,
    Finsupp.sum_mapRange_index fun _ => zero_mul _]
  simp only [map_mul]

/-- **The signed full differential modulo two is the full differential.** Reducing the
coefficients of chains modulo two turns the signed full differential into the full
differential. -/
theorem mapRange_map_signedFullDifferential (c : H.Generator →₀ MvPolynomial Basepoint ℤ) :
    Finsupp.mapRange (map (Int.castRingHom (ZMod 2))) (map_zero _)
        (H.signedFullDifferential ε χ c) =
      H.fullDifferential χ (Finsupp.mapRange (map (Int.castRingHom (ZMod 2))) (map_zero _) c) := by
  ext y
  rw [mapRange_signedFullDifferential_apply, fullDifferential_apply]
  simp only [map_signedFullCoefficient]

/-- **Setting every variable to `U` gives the signed minus differential.** Evaluating every variable
at `X` in the coefficients of a chain intertwines the signed full differential with the signed minus
differential. -/
theorem mapRange_aeval_X_signedFullDifferential (c : H.Generator →₀ MvPolynomial Basepoint ℤ) :
    Finsupp.mapRange (aeval fun _ => (Polynomial.X : Polynomial ℤ)) (map_zero _)
        (H.signedFullDifferential ε χ c) =
      H.signedMinusDifferential ε χ
        (Finsupp.mapRange (aeval fun _ => (Polynomial.X : Polynomial ℤ)) (map_zero _) c) := by
  ext y
  rw [mapRange_signedFullDifferential_apply, signedMinusDifferential_apply]
  simp only [aeval_X_signedFullCoefficient]

/-- **The signed minus differential is a base change of the signed full differential**, along the
evaluation `X_z ↦ U` of every variable. -/
theorem signedMinusDifferential_eq_finsuppBaseChange :
    H.signedMinusDifferential ε χ = (H.signedFullDifferential ε χ).finsuppBaseChange
      (aeval fun _ => (Polynomial.X : Polynomial ℤ)).toRingHom := by
  refine Finsupp.lhom_ext fun x a => ?_
  rw [LinearMap.finsuppBaseChange_single, ← Finsupp.smul_single_one, map_smul]
  congr 1
  have h := mapRange_aeval_X_signedFullDifferential (ε := ε) (χ := χ) (Finsupp.single x 1)
  rw [Finsupp.mapRange_single, map_one] at h
  exact h.symm

/-- **Setting every variable to `0` gives the signed hat differential.** When the counts are finite,
taking constant coefficients of a chain intertwines the signed full differential with the signed
hat differential. -/
theorem mapRange_constantCoeff_signedFullDifferential (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
    (c : H.Generator →₀ MvPolynomial Basepoint ℤ) :
    Finsupp.mapRange constantCoeff (map_zero _) (H.signedFullDifferential ε χ c) =
      H.signedHatDifferential ε χ (Finsupp.mapRange constantCoeff (map_zero _) c) := by
  ext y
  rw [mapRange_signedFullDifferential_apply, signedHatDifferential_apply]
  simp only [constantCoeff_signedFullCoefficient (hfin _ y)]

end Differential

/-! ### Square-zero transfers to the specializations -/

section SquareZero

/-- **Integral `∂ ∘ ∂ = 0` gives it modulo two.** If the signed full differential squares to zero,
so does the full differential: every chain modulo two lifts to an integral chain, and reduction
modulo two intertwines the differentials. -/
theorem fullDifferential_comp_self_eq_zero_of_signedFullDifferential
    (h : H.signedFullDifferential ε χ ∘ₗ H.signedFullDifferential ε χ = 0) :
    H.fullDifferential χ ∘ₗ H.fullDifferential χ = 0 :=
  LinearMap.comp_self_eq_zero_of_comp_mapRange _ (map_surjective _ ZMod.intCast_surjective)
    (LinearMap.ext fun c => (mapRange_map_signedFullDifferential c).symm) h

/-- If the signed full differential squares to zero, so does the signed minus differential: the
signed minus differential is its base change along `X_z ↦ U`. -/
theorem signedMinusDifferential_comp_self_eq_zero_of_signedFullDifferential
    (h : H.signedFullDifferential ε χ ∘ₗ H.signedFullDifferential ε χ = 0) :
    H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0 := by
  rw [signedMinusDifferential_eq_finsuppBaseChange]
  exact LinearMap.finsuppBaseChange_comp_self_eq_zero _ h

/-- If the signed full differential squares to zero and the counts are finite, the signed hat
differential squares to zero: it is the reduction of the signed full differential modulo all the
variables. -/
theorem signedHatDifferential_comp_self_eq_zero_of_signedFullDifferential
    (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
    (h : H.signedFullDifferential ε χ ∘ₗ H.signedFullDifferential ε χ = 0) :
    H.signedHatDifferential ε χ ∘ₗ H.signedHatDifferential ε χ = 0 :=
  LinearMap.comp_self_eq_zero_of_comp_mapRange (constantCoeff (R := ℤ) (σ := Basepoint))
    (fun a => ⟨C a, constantCoeff_C _ a⟩)
    (LinearMap.ext fun c => (mapRange_constantCoeff_signedFullDifferential hfin c).symm) h

end SquareZero

/-! ### Changes of the coherent orientations -/

section Gauge

/-- A gauge transformation through the basepoints multiplies the signed full coefficient from `x`
to `y` by `g(x) g(y)`. -/
theorem signedFullCoefficient_mul_coboundary (g : H.Generator → ℤˣ) (x y : H.Generator) :
    H.signedFullCoefficient (ε * (coboundary H.unpointed g).sign) χ x y =
      C ((g x * g y : ℤˣ) : ℤ) * H.signedFullCoefficient ε χ x y := by
  rcases (H.minusDomains χ x y).finite_or_infinite with hfin | hinf
  · rw [signedFullCoefficient_eq_sum hfin, signedFullCoefficient_eq_sum hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    simp only [Pi.mul_apply]
    rw [sign_coboundary_of_isDomainBetween (H := H.unpointed) g
      (H.isDomainBetween_unpointed.mpr (mem_minusDomains_iff.mp (hfin.mem_toFinset.mp hD)).1)
      isEmptyElim]
    simp only [Units.val_mul, map_mul]
    ring
  · rw [signedFullCoefficient_eq_zero_of_infinite hinf, signedFullCoefficient_eq_zero_of_infinite
      hinf, mul_zero]

/-- **Gauge invariance of the signed full differential.** Changing the signs by the gauge
transformation of `g` through the basepoints conjugates the signed full differential by the
diagonal isomorphism `x ↦ g(x) x`. -/
theorem signedFullDifferential_mul_coboundary (g : H.Generator → ℤˣ) :
    H.signedFullDifferential (ε * (coboundary H.unpointed g).sign) χ =
      (Finsupp.signEquiv (MvPolynomial Basepoint ℤ) g).conj (H.signedFullDifferential ε χ) := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun y => ?_
  simp only [signedFullDifferential_single_apply, signedFullCoefficient_mul_coboundary,
    Units.val_mul, LinearEquiv.conj_apply_apply, Finsupp.signEquiv_symm, Finsupp.signEquiv_single,
    Finsupp.signEquiv_apply, map_mul, zsmul_eq_mul, eq_intCast]
  ring

end Gauge

section Family

open CoherentSigns

variable [DecidableEq Basepoint] {A : Basepoint → Region → ℤ}
  (hA : ∀ z, A z ∈ H.unpointed.periodicDomains)
  (hA' : ∀ z z', A z (H.basepoint z') = if z' = z then 1 else 0)
include hA hA'

/-- **The signs of the family rescale the variables.** Changing the signs by the coherent sign
system which is trivial on the domains avoiding the basepoints and gives each domain `A z` of the
family the sign `c z` multiplies the term of a counted domain `D` by `∏_z (c z) ^ n_z(D)`: it
substitutes `c z • X_z` for each variable `X_z` in the signed full coefficients. -/
theorem signedFullCoefficient_mul_sign_extendFamily_one (c : Basepoint → ℤˣ)
    (x y : H.Generator) :
    H.signedFullCoefficient (ε * (extendFamily hA hA' (1, c)).sign) χ x y =
      rescale (fun z => (c z : ℤ)) (H.signedFullCoefficient ε χ x y) := by
  rcases (H.minusDomains χ x y).finite_or_infinite with hfin | hinf
  · rw [signedFullCoefficient_eq_sum hfin, signedFullCoefficient_eq_sum hfin, map_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hD := hfin.mem_toFinset.mp hD
    have hb := basepoint_nonneg_of_mem_minusDomains hD
    -- The multiplicities at the basepoints are nonnegative, so the integer powers of the signs
    -- are the natural powers that the substitution produces.
    have hc : ∀ z, c z ^ D (H.basepoint z) = c z ^ (D (H.basepoint z)).toNat := fun z => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hb z)]
    simp only [Pi.mul_apply]
    rw [sign_extendFamily_of_isDomainBetween hA hA' _ (mem_minusDomains_iff.mp hD).1]
    simp only [sign_one, Pi.one_apply, one_mul, hc, Units.val_mul, Units.coe_prod,
      Units.val_pow_eq_pow_val, map_mul, map_prod, map_pow, rescale_X, eq_intCast, map_intCast,
      mul_pow, Finset.prod_mul_distrib]
    ring
  · rw [signedFullCoefficient_eq_zero_of_infinite hinf, signedFullCoefficient_eq_zero_of_infinite
      hinf, map_zero]

/-- **The signs of the family rescale the variables of the signed full differential.** Changing the
signs by the coherent sign system which is trivial on the domains avoiding the basepoints and gives
each domain `A z` the sign `c z` intertwines the signed full differentials through the substitution
`X_z ↦ c z • X_z` in the coefficients of chains, an involution of `ℤ[X_z : z]`. -/
theorem signedFullDifferential_mul_sign_extendFamily_one_mapRange (c : Basepoint → ℤˣ)
    (v : H.Generator →₀ MvPolynomial Basepoint ℤ) :
    H.signedFullDifferential (ε * (extendFamily hA hA' (1, c)).sign) χ
        (Finsupp.mapRange (rescale fun z => (c z : ℤ)) (map_zero _) v) =
      Finsupp.mapRange (rescale fun z => (c z : ℤ)) (map_zero _)
        (H.signedFullDifferential ε χ v) := by
  ext y
  rw [mapRange_signedFullDifferential_apply, signedFullDifferential_apply]
  simp only [signedFullCoefficient_mul_sign_extendFamily_one hA hA']

/-- **Classification of the signed full complexes by coherent orientations.** Let `s` and `t` be
coherent sign systems through the basepoints whose restrictions to the domains avoiding the
basepoints have the same characters, and suppose every generator is joined to `x₀` by a domain.
Then the signed full differentials for the signs `ε * s.sign` and `ε * t.sign` are intertwined by
the substitution `X_z ↦ c z • X_z` in the coefficients followed by the diagonal isomorphism
`x ↦ g(x) x`, for some signs `c z` and `g(x)`: `t` is `s` changed by the gauge transformation of
`g` and by the system giving the domain `A z` of the family the sign `c z`. -/
theorem exists_signedFullDifferential_mul_sign_signEquiv_mapRange
    {s t : H.unpointed.CoherentSigns}
    (h : ∀ x, character x (restrict s) = character x (restrict t)) (x₀ : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x₀ y D) :
    ∃ (g : H.Generator → ℤˣ) (c : Basepoint → ℤˣ), ∀ v : H.Generator →₀ MvPolynomial Basepoint ℤ,
      H.signedFullDifferential (ε * t.sign) χ (Finsupp.signEquiv (MvPolynomial Basepoint ℤ) g
          (Finsupp.mapRange (rescale fun z => (c z : ℤ)) (map_zero _) v)) =
        Finsupp.signEquiv (MvPolynomial Basepoint ℤ) g
          (Finsupp.mapRange (rescale fun z => (c z : ℤ)) (map_zero _)
            (H.signedFullDifferential (ε * s.sign) χ v)) := by
  obtain ⟨g, hg⟩ := exists_eq_mul_coboundary h
  -- The change from `s` to `t` with the gauge transformation removed is trivial on the domains
  -- avoiding the basepoints, so it is determined by the signs of the family, which are the same
  -- at every generator.
  set w := s⁻¹ * t * (coboundary H.unpointed g)⁻¹ with hw_def
  have hw : w = extendFamily hA hA' (1, familySign A w x₀) := by
    refine eq_of_restrict_eq_of_familySign_eq hA hA' ?_ ?_
    · rw [restrict_extendFamily, hw_def, map_mul, map_mul, map_inv, map_inv, restrict_coboundary,
        hg]
      group
    · rw [familySign_extendFamily]
      funext y
      obtain ⟨D, hD⟩ := hx y
      exact (familySign_eq_of_isDomainBetween w hA hD).symm
  refine ⟨g, familySign A w x₀, fun v => ?_⟩
  have ht : t = s * extendFamily hA hA' (1, familySign A w x₀) * coboundary H.unpointed g := by
    rw [← hw, hw_def]
    group
  rw [ht, sign_mul, sign_mul, ← mul_assoc, ← mul_assoc, signedFullDifferential_mul_coboundary,
    LinearEquiv.conj_apply_apply, Finsupp.signEquiv_symm, Finsupp.signEquiv_signEquiv,
    signedFullDifferential_mul_sign_extendFamily_one_mapRange hA hA']

/-- **The square-zero condition depends on the coherent orientations only through the character
of their restriction.** Under the hypotheses of
`exists_signedFullDifferential_mul_sign_signEquiv_mapRange`, the signed full differential for the
signs `ε * t.sign` squares to zero exactly when the one for `ε * s.sign` does. -/
theorem signedFullDifferential_mul_sign_comp_self_eq_zero_iff {s t : H.unpointed.CoherentSigns}
    (h : ∀ x, character x (restrict s) = character x (restrict t)) (x₀ : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x₀ y D) :
    H.signedFullDifferential (ε * t.sign) χ ∘ₗ H.signedFullDifferential (ε * t.sign) χ = 0 ↔
      H.signedFullDifferential (ε * s.sign) χ ∘ₗ H.signedFullDifferential (ε * s.sign) χ = 0 := by
  obtain ⟨g, c, hgc⟩ := exists_signedFullDifferential_mul_sign_signEquiv_mapRange (ε := ε)
    (χ := χ) hA hA' h x₀ hx
  -- The intertwining map is `signEquiv g` after the rescaling `X_z ↦ c z • X_z` of the
  -- coefficients, a semilinear automorphism along the rescaling automorphism of `ℤ[X_z : z]`.
  have := RingHomInvPair.of_ringEquiv (rescaleEquiv c).toRingEquiv
  have := RingHomInvPair.of_ringEquiv_symm (rescaleEquiv c).toRingEquiv
  have hφ : ⇑(rescaleEquiv c).toRingEquiv.toSemilinearEquiv = rescale fun z => (c z : ℤ) :=
    funext fun p => by
      rw [RingEquiv.toSemilinearEquiv_apply, AlgEquiv.coe_toRingEquiv, rescaleEquiv_apply]
  exact ((Finsupp.mapRange.linearEquiv (rescaleEquiv c).toRingEquiv.toSemilinearEquiv).trans
    (Finsupp.signEquiv (MvPolynomial Basepoint ℤ) g)).comp_self_eq_zero_iff_of_comp_eq
      (LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
          Finsupp.mapRange.linearEquiv_apply, hφ]
        exact (hgc v).symm)

end Family

/-- **Classification of the signed full complexes of a balanced diagram.** When distinct basepoints
lie in distinct components of `Σ - α`, as in a balanced diagram, the family of these components
applies in `exists_signedFullDifferential_mul_sign_signEquiv_mapRange`: coherent sign systems
through the basepoints whose restrictions have the same characters give signed full differentials
intertwined by a rescaling of the variables followed by a gauge transformation. -/
theorem exists_signedFullDifferential_mul_sign_signEquiv_mapRange_of_sameAlphaComponent
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    {s t : H.unpointed.CoherentSigns}
    (h : ∀ x, CoherentSigns.character x (CoherentSigns.restrict s) =
      CoherentSigns.character x (CoherentSigns.restrict t))
    (x₀ : H.Generator) (hx : ∀ y, ∃ D, H.IsDomainBetween x₀ y D) :
    ∃ (g : H.Generator → ℤˣ) (c : Basepoint → ℤˣ), ∀ v : H.Generator →₀ MvPolynomial Basepoint ℤ,
      H.signedFullDifferential (ε * t.sign) χ (Finsupp.signEquiv (MvPolynomial Basepoint ℤ) g
          (Finsupp.mapRange (rescale fun z => (c z : ℤ)) (map_zero _) v)) =
        Finsupp.signEquiv (MvPolynomial Basepoint ℤ) g
          (Finsupp.mapRange (rescale fun z => (c z : ℤ)) (map_zero _)
            (H.signedFullDifferential (ε * s.sign) χ v)) := by
  classical
  exact exists_signedFullDifferential_mul_sign_signEquiv_mapRange
    (fun z => H.alphaComponentDomain_mem_periodicDomains_unpointed (H.basepoint z))
    (H.alphaComponentDomain_basepoint_apply_basepoint hz) h x₀ hx

end HeegaardRegionSystem

end TauCeti
