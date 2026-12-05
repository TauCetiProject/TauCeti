/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
public import TauCeti.LowDimTopology.Heegaard.CoherentSigns
public import TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence
import TauCeti.LinearAlgebra.Finsupp.BaseChange

/-!
# The signed minus, infinity and plus differentials of a Heegaard diagram

Over the integers the Heegaard Floer differentials count holomorphic disks with signs coming from
an orientation system. The signed hat differential
(`TauCeti.HeegaardRegionSystem.signedHatDifferential`) does this for the domains avoiding the
basepoints. This file does the same for the other flavors, which count all nonnegative domains of
Maslov index one and record the multiplicity `n_z(D)` at the basepoints as a power of `U`. For a
sign `ε(x, y, D) ∈ ℤˣ` on domains, standing for the signs of the counted disks in an orientation
system:

* the **signed minus coefficient** `H.signedMinusCoefficient ε χ x y : ℤ[X]` is the sum of
  `ε(x, y, D) U ^ n_z(D)` over the domains `D ∈ H.minusDomains χ x y`, with `U = X`;
* the **signed minus differential** `H.signedMinusDifferential ε χ` is the `ℤ[X]`-linear
  endomorphism of the free `ℤ[X]`-module `CF⁻` on the generators with these coefficients;
* the **signed infinity differential** `H.signedInfinityDifferential ε χ` is the same matrix on the
  free module `CF^∞` over the Laurent polynomials `ℤ[T;T⁻¹]`. It preserves the copy
  `H.minusLattice ℤ` of `CF⁻` (`signedInfinityDifferential_mapRange_toLaurent`), and descends to
  `CF⁺ = CF^∞ / CF⁻` as the **signed plus differential** `H.signedPlusDifferential ε χ`.

These are related to the other differentials as follows.

* **Reduction modulo two.** Reducing the coefficients modulo two forgets the signs: the signed minus
  and infinity differentials become the minus and infinity differentials
  (`mapRange_map_signedMinusDifferential`, `mapRange_map_signedInfinityDifferential`). So if the
  signed minus differential squares to zero, so does the minus differential
  (`minusDifferential_comp_self_eq_zero_of_signedMinusDifferential`).
* **Setting `U = 0`.** When the counts are finite, the signed minus differential reduces modulo `U`
  to the signed hat differential (`mapRange_constantCoeff_signedMinusDifferential`): the counted
  domains with `n_z(D) = 0` are those counted by the signed hat differential
  (`coeff_zero_signedMinusCoefficient`).
* **Change of the orientations of the generators.** Multiplying the signs by `g(x) g(y)` for a sign
  `g(x)` on each generator conjugates the signed minus and infinity differentials by the diagonal
  isomorphism `x ↦ g(x) x` (`signedMinusDifferential_mul_eq_conj`,
  `signedInfinityDifferential_mul_eq_conj`). So whether they square to zero does not depend on this
  choice (`signedMinusDifferential_mul_comp_self_eq_zero_iff`,
  `signedInfinityDifferential_mul_comp_self_eq_zero_iff`). Unlike the gauge transformations
  `TauCeti.HeegaardRegionSystem.coboundary` of the signed hat differential, these change the signs
  of the domains through the basepoints too.
* **The subcomplex and the quotient.** If the signed minus differential squares to zero, so do the
  signed infinity, plus and, for finite counts, hat differentials. The inclusion of `CF⁻` into
  `CF^∞` and the reduction modulo `U` intertwine the signed differentials
  (`signedInfinityDifferential_mapRange_toLaurent`,
  `mapRange_constantCoeff_signedMinusDifferential`), so the short exact sequences
  `0 → CF⁻ → CF^∞ → CF⁺ → 0` and `0 → CF⁻ --U--> CF⁻ → CF̂ → 0` of differential groups over `ℤ` are
  the instances `isShortExactDifferential_mapRange_toLaurent_mkQ
  signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk h` and
  `isShortExactDifferential_X_smul_mapRange_constantCoeff
  (mapRange_constantCoeff_signedMinusDifferential hfin) h`, and so is
  `0 → CF̂ → CF⁺ --U--> CF⁺ → 0`: it is `isShortExactDifferential_hatToPlus_X_smul
  signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
  (mapRange_constantCoeff_signedMinusDifferential hfin) h`. These are
  results of `TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence`, which hold for any
  coefficients, and they also give the transfers of `∂ ∘ ∂ = 0` here. The long exact sequences of
  their homologies are in `TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`.

As for the signed hat differential, domains are counted in place of holomorphic disks, and no sign
`ε` for which the signed minus differential squares to zero is constructed here: on a genuine
diagram it comes from coherent orientations of the moduli spaces of holomorphic disks, which are not
formalized. The statements above hold for every sign `ε`, and carry `∂ ∘ ∂ = 0` and the finiteness
of the counts as hypotheses where they need them.

## Main definitions

* `TauCeti.HeegaardRegionSystem.signedMinusCoefficient`: the sum of `ε(x, y, D) U ^ n_z(D)` over
  the nonnegative domains of Maslov index one from `x` to `y`.
* `TauCeti.HeegaardRegionSystem.signedMinusDifferential`: the differential of `CF⁻` over `ℤ[U]`.
* `TauCeti.HeegaardRegionSystem.signedInfinityDifferential`: the differential of `CF^∞` over
  `ℤ[U, U⁻¹]`.
* `TauCeti.HeegaardRegionSystem.signedPlusDifferential`: the differential of `CF⁺ = CF^∞ / CF⁻`.

## Main results

* `TauCeti.HeegaardRegionSystem.mapRange_map_signedMinusDifferential` and
  `TauCeti.HeegaardRegionSystem.mapRange_map_signedInfinityDifferential`: reduction modulo two.
* `TauCeti.HeegaardRegionSystem.mapRange_constantCoeff_signedMinusDifferential`: setting `U = 0`
  gives the signed hat differential.
* `TauCeti.HeegaardRegionSystem.signedMinusDifferential_mul_eq_conj` and
  `TauCeti.HeegaardRegionSystem.signedInfinityDifferential_mul_eq_conj`: changing the orientations
  of the generators conjugates the differentials.
* `TauCeti.HeegaardRegionSystem.signedInfinityDifferential_mapRange_toLaurent` and
  `TauCeti.HeegaardRegionSystem.mapRange_constantCoeff_signedMinusDifferential`: the inclusion of
  `CF⁻` into `CF^∞` and setting `U = 0` intertwine the differentials, which gives the short exact
  sequences `0 → CF⁻ → CF^∞ → CF⁺ → 0` and `0 → CF⁻ --U--> CF⁻ → CF̂ → 0` over `ℤ`.
* `TauCeti.HeegaardRegionSystem.signedInfinityDifferential_comp_self_eq_zero_iff`: `∂ ∘ ∂ = 0` on
  `CF^∞` exactly when it holds on `CF⁻`.
* `TauCeti.HeegaardRegionSystem.mapRange_linearMap_comp_signedMinusDifferential`,
  `TauCeti.HeegaardRegionSystem.mkQ_comp_signedInfinityDifferential`,
  `TauCeti.HeegaardRegionSystem.hatToPlus_comp_signedHatDifferential`,
  `TauCeti.HeegaardRegionSystem.reduceU_comp_signedMinusDifferential` and
  `TauCeti.HeegaardRegionSystem.plusXSMul_comp_signedPlusDifferential`: the maps of the three short
  exact sequences are chain maps for the signed differentials.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems and
  their changes by the orientations of the generators) and §4.1 (the complexes `CF^∞`, `CF⁻`,
  `CF⁺` and `CF̂`, and the action of `U`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]

section Coefficient

variable (H) in
/-- The coefficient of the generator `y` in the signed minus differential of the generator `x`,
for signs `ε(x, y, D) ∈ ℤˣ` on domains: the sum of `ε(x, y, D) U ^ n_z(D)`, with `U = X`, over the
nonnegative domains `D` of Maslov index one from `x` to `y`
(`TauCeti.HeegaardRegionSystem.minusDomains`), where `n_z(D)` is the total multiplicity of `D` at
the basepoints. For an infinite set of domains the coefficient is `0`, matching the convention of
`TauCeti.HeegaardRegionSystem.minusCoefficient`. -/
noncomputable def signedMinusCoefficient (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ)
    (χ : Region → ℤ) (x y : H.Generator) : ℤ[X] :=
  ∑ᶠ D ∈ H.minusDomains χ x y, Polynomial.C (ε x y D : ℤ) * X ^ (∑ z, D (H.basepoint z)).toNat

variable {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ}
  {x y : H.Generator}

theorem signedMinusCoefficient_def : H.signedMinusCoefficient ε χ x y =
    ∑ᶠ D ∈ H.minusDomains χ x y, Polynomial.C (ε x y D : ℤ) * X ^ (∑ z, D (H.basepoint z)).toNat :=
  (rfl)

/-- When finitely many domains are counted, the signed minus coefficient is a finite sum. -/
theorem signedMinusCoefficient_eq_sum (hfin : (H.minusDomains χ x y).Finite) :
    H.signedMinusCoefficient ε χ x y =
      ∑ D ∈ hfin.toFinset, Polynomial.C (ε x y D : ℤ) * X ^ (∑ z, D (H.basepoint z)).toNat :=
  finsum_mem_eq_finite_toFinset_sum _ hfin

/-- When infinitely many domains are counted, the signed minus coefficient is `0`. -/
theorem signedMinusCoefficient_eq_zero_of_infinite (h : (H.minusDomains χ x y).Infinite) :
    H.signedMinusCoefficient ε χ x y = 0 :=
  finsum_mem_eq_zero_of_infinite <| by
    rwa [Set.inter_eq_left.mpr fun D _ => Function.mem_support.mpr <|
      mul_ne_zero (C_ne_zero.mpr (Units.ne_zero _)) (pow_ne_zero _ X_ne_zero)]

/-- The coefficient of `U ^ k` in the signed minus coefficient from `x` to `y` is the sum of the
signs of the counted domains from `x` to `y` with total multiplicity `k` at the basepoints. -/
theorem coeff_signedMinusCoefficient (hfin : (H.minusDomains χ x y).Finite) (k : ℕ) :
    (H.signedMinusCoefficient ε χ x y).coeff k =
      ∑ D ∈ hfin.toFinset with ∑ z, D (H.basepoint z) = (k : ℤ), (ε x y D : ℤ) := by
  rw [signedMinusCoefficient_eq_sum hfin, finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D hD => ?_
  have h := sum_basepoint_nonneg_of_mem_minusDomains (hfin.mem_toFinset.mp hD)
  rw [coeff_C_mul_X_pow]
  exact if_congr (by omega) rfl rfl

/-- The constant coefficient of the signed minus coefficient is the signed hat coefficient: the
counted domains with multiplicity zero at the basepoints are those counted by the hat
differential. -/
theorem coeff_zero_signedMinusCoefficient (hfin : (H.minusDomains χ x y).Finite) :
    (H.signedMinusCoefficient ε χ x y).coeff 0 = H.signedHatCoefficient ε χ x y := by
  have hhat := hfin.subset hatDomains_subset_minusDomains
  have := hhat.fintype
  rw [coeff_signedMinusCoefficient hfin, signedHatCoefficient_def,
    finsum_set_coe_eq_finsum_mem (f := fun D => (ε x y D : ℤ)),
    finsum_mem_eq_finite_toFinset_sum _ hhat]
  refine Finset.sum_congr (Finset.ext fun D => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hatDomains_eq_setOf_mem_minusDomains,
    Set.mem_ofPred_eq, Nat.cast_zero]
  refine and_congr_right fun hD => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun z _ => basepoint_nonneg_of_mem_minusDomains hD z]
  simp

/-- **The signed minus coefficient modulo two** is the minus coefficient: every sign reduces to
`1`. -/
@[simp]
theorem map_signedMinusCoefficient :
    (H.signedMinusCoefficient ε χ x y).map (Int.castRingHom (ZMod 2)) =
      H.minusCoefficient χ x y := by
  rcases (H.minusDomains χ x y).finite_or_infinite with hfin | hinf
  · rw [signedMinusCoefficient_eq_sum hfin, minusCoefficient_eq_sum hfin, Polynomial.map_sum]
    exact Finset.sum_congr rfl fun D _ => by simp
  · rw [signedMinusCoefficient_eq_zero_of_infinite hinf, minusCoefficient_eq_zero_of_infinite hinf,
      Polynomial.map_zero]

/-- Multiplying the signs by `g(x) g(y)`, for a sign `g` on each generator, multiplies the signed
minus coefficient from `x` to `y` by `g(x) g(y)`. -/
theorem signedMinusCoefficient_mul_eq_C_mul (g : H.Generator → ℤˣ) :
    H.signedMinusCoefficient (ε * fun x y _ => g x * g y) χ x y =
      Polynomial.C ((g x * g y : ℤˣ) : ℤ) * H.signedMinusCoefficient ε χ x y := by
  rcases (H.minusDomains χ x y).finite_or_infinite with hfin | hinf
  · rw [signedMinusCoefficient_eq_sum hfin, signedMinusCoefficient_eq_sum hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [Pi.mul_apply, Units.val_mul, map_mul]
    ring
  · rw [signedMinusCoefficient_eq_zero_of_infinite hinf, signedMinusCoefficient_eq_zero_of_infinite
      hinf, mul_zero]

end Coefficient

variable {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ}

section Minus

variable (H) in
/-- The **signed minus differential** for signs `ε(x, y, D) ∈ ℤˣ` on domains: the `ℤ[X]`-linear
endomorphism of the free `ℤ[X]`-module on the generators whose coefficient from `x` to `y` is the
signed minus coefficient `TauCeti.HeegaardRegionSystem.signedMinusCoefficient`. -/
noncomputable def signedMinusDifferential (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ)
    (χ : Region → ℤ) : (H.Generator →₀ ℤ[X]) →ₗ[ℤ[X]] H.Generator →₀ ℤ[X] :=
  Finsupp.linearCombination ℤ[X] fun x =>
    Finsupp.equivFunOnFinite.symm (H.signedMinusCoefficient ε χ x)

/-- The matrix coefficients of the signed minus differential are the signed minus
coefficients. -/
@[simp]
theorem signedMinusDifferential_single_apply (x y : H.Generator) (a : ℤ[X]) :
    H.signedMinusDifferential ε χ (Finsupp.single x a) y =
      a * H.signedMinusCoefficient ε χ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of `y` in the signed minus differential of a chain `c`. -/
theorem signedMinusDifferential_apply (c : H.Generator →₀ ℤ[X]) (y : H.Generator) :
    H.signedMinusDifferential ε χ c y = c.sum fun x a => a * H.signedMinusCoefficient ε χ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

/-- The signed minus differential vanishes exactly when all of its coefficients vanish. -/
theorem signedMinusDifferential_eq_zero_iff :
    H.signedMinusDifferential ε χ = 0 ↔ ∀ x y, H.signedMinusCoefficient ε χ x y = 0 :=
  Finsupp.linearCombination_equivFunOnFinite_symm_eq_zero_iff

/-- **The signed minus differential modulo two is the minus differential.** Reducing the
coefficients of chains modulo two turns the signed minus differential into the minus
differential. -/
theorem mapRange_map_signedMinusDifferential (c : H.Generator →₀ ℤ[X]) :
    (H.signedMinusDifferential ε χ c).mapRange (mapRingHom (Int.castRingHom (ZMod 2)))
        (map_zero _) =
      H.minusDifferential χ (c.mapRange (mapRingHom (Int.castRingHom (ZMod 2))) (map_zero _)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.mapRange_add (map_add _), hc, hd]
  | single x a =>
    ext y
    simp

/-- **Setting `U = 0` gives the signed hat differential.** When the counts are finite, reducing the
coefficients of a chain of `CF⁻` modulo `U` intertwines the signed minus differential with the
signed hat differential. -/
theorem mapRange_constantCoeff_signedMinusDifferential
    (hfin : ∀ x y, (H.minusDomains χ x y).Finite) (c : H.Generator →₀ ℤ[X]) :
    Finsupp.mapRange constantCoeff (map_zero _) (H.signedMinusDifferential ε χ c) =
      H.signedHatDifferential ε χ (Finsupp.mapRange constantCoeff (map_zero _) c) := by
  ext y
  rw [Finsupp.mapRange_apply, signedMinusDifferential_apply, signedHatDifferential_apply,
    Finsupp.sum_mapRange_index fun _ => zero_mul _, map_finsuppSum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [map_mul, constantCoeff_apply (p := H.signedMinusCoefficient ε χ x y),
    coeff_zero_signedMinusCoefficient (hfin x y)]

/-- **Changing the orientations of the generators.** Multiplying the signs by `g(x) g(y)`, for a
sign `g` on each generator, conjugates the signed minus differential by the diagonal isomorphism
`x ↦ g(x) x`. -/
theorem signedMinusDifferential_mul_eq_conj (g : H.Generator → ℤˣ) :
    H.signedMinusDifferential (ε * fun x y _ => g x * g y) χ =
      (Finsupp.signEquiv ℤ[X] g).conj (H.signedMinusDifferential ε χ) := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun y => ?_
  simp only [signedMinusDifferential_single_apply, signedMinusCoefficient_mul_eq_C_mul,
    Units.val_mul, LinearEquiv.conj_apply_apply, Finsupp.signEquiv_symm, Finsupp.signEquiv_single,
    Finsupp.signEquiv_apply, Int.cast_mul, eq_intCast, zsmul_eq_mul]
  ring

/-- The signed minus differential squares to zero after the orientations of the generators are
changed by `g` exactly when it does before. -/
theorem signedMinusDifferential_mul_comp_self_eq_zero_iff (g : H.Generator → ℤˣ) :
    H.signedMinusDifferential (ε * fun x y _ => g x * g y) χ ∘ₗ
        H.signedMinusDifferential (ε * fun x y _ => g x * g y) χ = 0 ↔
      H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0 := by
  rw [signedMinusDifferential_mul_eq_conj, ← LinearEquiv.conj_comp, LinearEquiv.map_eq_zero_iff]

end Minus

section Infinity

variable (H) in
/-- The **signed infinity differential** for signs `ε(x, y, D) ∈ ℤˣ` on domains: the
`ℤ[T;T⁻¹]`-linear endomorphism of the free module on the generators over the Laurent polynomials
in `U = T 1` with the same coefficients as the signed minus differential
(`TauCeti.HeegaardRegionSystem.signedMinusCoefficient`). -/
noncomputable def signedInfinityDifferential (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ)
    (χ : Region → ℤ) : (H.Generator →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] H.Generator →₀ ℤ[T;T⁻¹] :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun x =>
    Finsupp.equivFunOnFinite.symm fun y => toLaurent (H.signedMinusCoefficient ε χ x y)

/-- The matrix coefficients of the signed infinity differential are the signed minus
coefficients, viewed as Laurent polynomials. -/
@[simp]
theorem signedInfinityDifferential_single_apply (x y : H.Generator) (a : ℤ[T;T⁻¹]) :
    H.signedInfinityDifferential ε χ (Finsupp.single x a) y =
      a * toLaurent (H.signedMinusCoefficient ε χ x y) :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of `y` in the signed infinity differential of a chain `c`. -/
theorem signedInfinityDifferential_apply (c : H.Generator →₀ ℤ[T;T⁻¹]) (y : H.Generator) :
    H.signedInfinityDifferential ε χ c y =
      c.sum fun x a => a * toLaurent (H.signedMinusCoefficient ε χ x y) :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

/-- The signed infinity differential vanishes exactly when all of the signed minus coefficients
vanish, that is exactly when the signed minus differential vanishes
(`signedMinusDifferential_eq_zero_iff`). -/
theorem signedInfinityDifferential_eq_zero_iff :
    H.signedInfinityDifferential ε χ = 0 ↔ ∀ x y, H.signedMinusCoefficient ε χ x y = 0 :=
  Finsupp.linearCombination_equivFunOnFinite_symm_eq_zero_iff.trans (by simp)

/-- When the signed minus differential vanishes, so does the signed infinity differential. -/
theorem signedInfinityDifferential_eq_zero_of_signedMinusDifferential_eq_zero
    (h : H.signedMinusDifferential ε χ = 0) : H.signedInfinityDifferential ε χ = 0 :=
  signedInfinityDifferential_eq_zero_iff.mpr (signedMinusDifferential_eq_zero_iff.mp h)

/-- On chains with polynomial coefficients the signed infinity differential is the signed minus
differential: including `CF⁻` into `CF^∞` intertwines the two differentials. -/
theorem signedInfinityDifferential_mapRange_toLaurent (c : H.Generator →₀ ℤ[X]) :
    H.signedInfinityDifferential ε χ (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (H.signedMinusDifferential ε χ c) := by
  rw [signedMinusDifferential, signedInfinityDifferential, Finsupp.mapRange_linearCombination]
  congr 2 with x y
  simp

/-- **The signed infinity differential modulo two is the infinity differential.** -/
theorem mapRange_map_signedInfinityDifferential (c : H.Generator →₀ ℤ[T;T⁻¹]) :
    (H.signedInfinityDifferential ε χ c).mapRange
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 2))) (map_zero _) =
      H.infinityDifferential χ
        (c.mapRange (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 2))) (map_zero _)) := by
  have hmap (p : ℤ[X]) : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 2)) (toLaurent p) =
      toLaurent (p.map (Int.castRingHom (ZMod 2))) :=
    (RingHom.congr_fun (toLaurent_comp_mapRingHom _) p).symm
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.mapRange_add (map_add _), hc, hd]
  | single x a =>
    ext y
    simp [hmap]

/-- **Changing the orientations of the generators.** Multiplying the signs by `g(x) g(y)`, for a
sign `g` on each generator, conjugates the signed infinity differential by the diagonal
isomorphism `x ↦ g(x) x`. -/
theorem signedInfinityDifferential_mul_eq_conj (g : H.Generator → ℤˣ) :
    H.signedInfinityDifferential (ε * fun x y _ => g x * g y) χ =
      (Finsupp.signEquiv ℤ[T;T⁻¹] g).conj (H.signedInfinityDifferential ε χ) := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun y => ?_
  simp only [signedInfinityDifferential_single_apply, signedMinusCoefficient_mul_eq_C_mul, map_mul,
    Units.val_mul, LinearEquiv.conj_apply_apply, Finsupp.signEquiv_symm, Finsupp.signEquiv_single,
    Finsupp.signEquiv_apply, zsmul_eq_mul, eq_intCast, map_intCast]
  ring

/-- The signed infinity differential squares to zero after the orientations of the generators are
changed by `g` exactly when it does before. -/
theorem signedInfinityDifferential_mul_comp_self_eq_zero_iff (g : H.Generator → ℤˣ) :
    H.signedInfinityDifferential (ε * fun x y _ => g x * g y) χ ∘ₗ
        H.signedInfinityDifferential (ε * fun x y _ => g x * g y) χ = 0 ↔
      H.signedInfinityDifferential ε χ ∘ₗ H.signedInfinityDifferential ε χ = 0 := by
  rw [signedInfinityDifferential_mul_eq_conj, ← LinearEquiv.conj_comp,
    LinearEquiv.map_eq_zero_iff]

variable (H) in
/-- The **signed plus differential** for signs `ε(x, y, D) ∈ ℤˣ` on domains: the `ℤ[X]`-linear
endomorphism of `CF⁺ = CF^∞ / CF⁻` induced by the signed infinity differential, which preserves
`CF⁻` since it restricts there to the signed minus differential
(`signedInfinityDifferential_mapRange_toLaurent`). -/
noncomputable def signedPlusDifferential (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ)
    (χ : Region → ℤ) :
    ((H.Generator →₀ ℤ[T;T⁻¹]) ⧸ H.minusLattice ℤ) →ₗ[ℤ[X]]
      (H.Generator →₀ ℤ[T;T⁻¹]) ⧸ H.minusLattice ℤ :=
  (H.minusLattice ℤ).mapQ (H.minusLattice ℤ)
    ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X])
    (minusLattice_le_comap_of_apply_mapRange_toLaurent
      signedInfinityDifferential_mapRange_toLaurent)

/-- The signed plus differential of the class of a chain is the class of its signed infinity
differential. -/
@[simp]
theorem signedPlusDifferential_mk (c : H.Generator →₀ ℤ[T;T⁻¹]) :
    H.signedPlusDifferential ε χ (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (H.signedInfinityDifferential ε χ c) :=
  Submodule.mapQ_apply _ _ _ c

end Infinity

section SquareZero

/-- **Integral `∂ ∘ ∂ = 0` gives it modulo two.** If the signed minus differential squares to zero
for some signs, so does the minus differential: every chain modulo two lifts to an integral chain,
and reduction modulo two intertwines the differentials. -/
theorem minusDifferential_comp_self_eq_zero_of_signedMinusDifferential
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0 := by
  have hsurj : Function.Surjective (mapRingHom (Int.castRingHom (ZMod 2))) := by
    rw [coe_mapRingHom]
    exact map_surjective _ ZMod.intCast_surjective
  exact LinearMap.comp_self_eq_zero_of_comp_mapRange _ hsurj
    (LinearMap.ext fun c => (mapRange_map_signedMinusDifferential c).symm) h

/-- The signed infinity differential squares to zero exactly when the signed minus differential
does: `CF^∞` is `CF⁻` with `U` inverted. -/
theorem signedInfinityDifferential_comp_self_eq_zero_iff :
    H.signedInfinityDifferential ε χ ∘ₗ H.signedInfinityDifferential ε χ = 0 ↔
      H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0 :=
  comp_self_eq_zero_iff_of_apply_mapRange_toLaurent signedInfinityDifferential_mapRange_toLaurent

/-- If the signed minus differential squares to zero, so does the signed plus differential. -/
theorem signedPlusDifferential_comp_self_eq_zero
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    H.signedPlusDifferential ε χ ∘ₗ H.signedPlusDifferential ε χ = 0 :=
  comp_self_eq_zero_of_apply_mk signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk h

/-- If the signed minus differential squares to zero and the counts are finite, the signed hat
differential squares to zero: it is the reduction of the signed minus differential modulo `U`. -/
theorem signedHatDifferential_comp_self_eq_zero (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    H.signedHatDifferential ε χ ∘ₗ H.signedHatDifferential ε χ = 0 :=
  comp_self_eq_zero_of_mapRange_constantCoeff_apply
    (mapRange_constantCoeff_signedMinusDifferential hfin) h

end SquareZero

/-! ### The maps of the short exact sequences are chain maps -/

section ChainMaps

variable (H ε χ) in
/-- The inclusion `CF⁻ → CF^∞` of the chains with polynomial coefficients is a chain map: it
intertwines the signed minus differential with the signed infinity differential. -/
theorem mapRange_linearMap_comp_signedMinusDifferential :
    Finsupp.mapRange.linearMap (Algebra.linearMap ℤ[X] ℤ[T;T⁻¹]) ∘ₗ
        H.signedMinusDifferential ε χ =
      (H.signedInfinityDifferential ε χ).restrictScalars ℤ[X] ∘ₗ
        Finsupp.mapRange.linearMap (Algebra.linearMap ℤ[X] ℤ[T;T⁻¹]) :=
  mapRange_linearMap_comp signedInfinityDifferential_mapRange_toLaurent

variable (H ε χ) in
/-- The quotient map `CF^∞ → CF⁺` is a chain map: it intertwines the signed infinity differential
with the signed plus differential. -/
theorem mkQ_comp_signedInfinityDifferential :
    (H.minusLattice ℤ).mkQ ∘ₗ (H.signedInfinityDifferential ε χ).restrictScalars ℤ[X] =
      H.signedPlusDifferential ε χ ∘ₗ (H.minusLattice ℤ).mkQ :=
  mkQ_comp signedPlusDifferential_mk

/-- When the signed minus differential squares to zero, so does the signed infinity differential
viewed as a `ℤ[X]`-linear map. -/
theorem restrictScalars_signedInfinityDifferential_comp_self_eq_zero
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    (H.signedInfinityDifferential ε χ).restrictScalars ℤ[X] ∘ₗ
        (H.signedInfinityDifferential ε χ).restrictScalars ℤ[X] = 0 :=
  restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent
    signedInfinityDifferential_mapRange_toLaurent h

/-- When the signed minus differential squares to zero, so does the signed plus differential viewed
as a `ℤ`-linear map. -/
theorem restrictScalars_signedPlusDifferential_comp_self_eq_zero
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    (H.signedPlusDifferential ε χ).restrictScalars ℤ ∘ₗ
        (H.signedPlusDifferential ε χ).restrictScalars ℤ = 0 :=
  restrictScalars_comp_self_eq_zero_of_apply_mk signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk h

/-- **The inclusion of `CF̂` into `CF⁺` intertwines the signed differentials.** When the counts are
finite, the signed plus differential of the class of `U⁻¹ x` is the class of `U⁻¹` times the signed
hat differential of `x`. -/
theorem signedPlusDifferential_hatToPlus (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
    (c : H.Generator →₀ ℤ) :
    H.signedPlusDifferential ε χ (H.hatToPlus c) = H.hatToPlus (H.signedHatDifferential ε χ c) :=
  apply_hatToPlus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin) c

/-- The inclusion of `CF̂` into `CF⁺` is a chain map for the signed differentials, as a composition
of `ℤ`-linear maps. -/
theorem hatToPlus_comp_signedHatDifferential (hfin : ∀ x y, (H.minusDomains χ x y).Finite) :
    H.hatToPlus ∘ₗ H.signedHatDifferential ε χ =
      (H.signedPlusDifferential ε χ).restrictScalars ℤ ∘ₗ H.hatToPlus :=
  hatToPlus_comp signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin)

/-- Setting `U = 0` is a chain map from `CF⁻` to `CF̂` for the signed differentials when the counts
are finite, as a composition of semilinear maps. -/
theorem reduceU_comp_signedMinusDifferential (hfin : ∀ x y, (H.minusDomains χ x y).Finite) :
    H.reduceU ∘ₛₗ H.signedMinusDifferential ε χ = H.signedHatDifferential ε χ ∘ₛₗ H.reduceU :=
  reduceU_comp (mapRange_constantCoeff_signedMinusDifferential hfin)

/-- Multiplication by `U` on `CF⁺` is a chain map for the signed plus differential, as a semilinear
map from `CF⁺` regarded as an abelian group. -/
theorem plusXSMul_comp_signedPlusDifferential :
    H.plusXSMul ∘ₛₗ (H.signedPlusDifferential ε χ).restrictScalars ℤ =
      H.signedPlusDifferential ε χ ∘ₛₗ H.plusXSMul :=
  plusXSMul_comp _

end ChainMaps

end HeegaardRegionSystem

end TauCeti
