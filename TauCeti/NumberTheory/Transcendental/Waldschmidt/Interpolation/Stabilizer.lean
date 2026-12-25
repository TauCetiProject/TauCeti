/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.DifferentialIdeal
public import TauCeti.RingTheory.Derivation.Logarithmic
public import TauCeti.RingTheory.MvPolynomial.Line.Derivation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.PolynomialFamily
import TauCeti.RingTheory.Derivation.Flow
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Stabilizers of ideals in the additive group times the torus

The multiplicity estimate in the rank argument of Waldschmidt's proof (W00 §9.2.3) takes place on
`G = 𝔾ₐᵐ × 𝔾ₘ`, written on the ambient polynomial ring `K[z₀, …, z_{m-1}, Y]` with torus
coordinate `Y` (the variable `none`). A point `(u, a)` of `G` acts on polynomials by pullback along
translation, `F(z, Y) ↦ F(z + u, a Y)` (`TauCeti.waldschmidtGroupTranslate`); the grid
translations `TauCeti.waldschmidtTranslate` are the translations by the grid points
`(s · y, α^s)`. The stabilizer of an ideal `I` is the set of points `(u, a)`, `a ≠ 0`, whose
translation maps `I` onto itself: for the ideal of a subvariety `Z`, the points with
`Z + (u, a) = Z`.
The argument of the zero estimate replaces a component of the zero locus of the auxiliary ideals
by its stabilizer, an algebraic subgroup of `G`.

This file computes the `K`-points of these stabilizers. Over a field `K` of characteristic zero,
the points `(u, a)` of `G(K)` stabilizing an ideal `I` form a product `U × μ_N(K)` of a subspace
`U ⊆ Kᵐ` and the group `μ_N(K)` of `N`-th roots of unity in `K`, with the convention
`μ₀(K) = Kˣ` (`TauCeti.comap_waldschmidtGroupTranslate_eq_iff`,
`Ideal.waldschmidtTorusStabilizer_eq_rootsOfUnity`): here `U` is
`Ideal.waldschmidtStabilizerDirections I` and `μ_N(K)` is `Ideal.waldschmidtTorusStabilizer I`,
with `N` its cardinality (`0` when it is infinite). Over a general `K` this `N` counts only the
roots of unity lying in `K`, so it need not determine the algebraic stabilizer.

Remark (not formalized here): when `K` is algebraically closed of characteristic zero, the
stabilizer is a reduced algebraic group by Cartier's theorem, so it is determined by its `K`-points
and is the algebraic subgroup `U × μ_N` of `G`, with `μ₀ = 𝔾ₘ`. It is then one of the subgroups
whose cosets have the ideals `Submodule.waldschmidtCosetIdeal`, in accordance with the description
of the algebraic subgroups of `G` (compare W00, Proposition 5.6, for one torus factor).

Moreover a translation already stabilizes `I` as soon as it maps `I` into itself
(`TauCeti.le_comap_waldschmidtGroupTranslate_iff`), and the invariant
derivation `D = ∂/∂z₀ + Y ∂/∂Y` (`TauCeti.waldschmidtDerivation`) maps `I` into itself, that is it
is logarithmic along `I` (`Derivation.logarithmic`), exactly when `(e₀, 1)` is tangent to the
stabilizer, that is `e₀ ∈ U` and `N = 0` (`TauCeti.waldschmidtDerivation_mem_logarithmic_iff`).
This is the dichotomy between the multiplicity factors `ℓ = 0` and `ℓ = 1` in the zero estimate:
a prime ideal not mapped into itself by `D` is transverse to the invariant direction, as in
`TauCeti.add_one_le_length_localization_quotient_waldschmidtDifferentialTranslateIdeal_nsmul`,
exactly when `(e₀, 1)` is not tangent to its stabilizer, as in
`TauCeti.exists_waldschmidtDerivation_sub_one_mem_waldschmidtCosetIdeal_iff`.

The subspace `U` consists of the directions `u` whose derivative `∂_u = ∑ⱼ uⱼ ∂/∂zⱼ` maps `I` into
itself, and `N = 0` exactly when `I` contains the homogeneous components in `Y` of its elements,
that is when `I` is homogeneous for the grading by the degree in `Y`
(`Ideal.natCard_waldschmidtTorusStabilizer_eq_zero_iff`).
The proof writes each `F ∈ I` as the sum of its homogeneous components `Fⱼ(z) Yʲ` in `Y`, its
weighted homogeneous components for the weight `1` on `Y` and `0` on each `zᵢ`
(`TauCeti.waldschmidtTorusWeight`). By the
Taylor formula for the locally nilpotent derivation `∂_u`, the directional derivative
`MvPolynomial.lineDerivation` in the direction `u` of the additive coordinates, whose flow is the
Taylor shift (`MvPolynomial.taylorExpAt_lineDerivation`), the `k`-th power of the translation by
`(u, a)` sends `F` to

`F(z + k u, aᵏ Y) = ∑ⱼ ∑ᵢ (kⁱ (aʲ)ᵏ / i!) (∂_uⁱ Fⱼ)(z) Yʲ`,

an exponential polynomial in `k` with bases `aʲ`, and its coefficients lie in `I` when all its
values do (`TauCeti.mem_of_forall_sum_sum_pow_mul_pow_smul_mem`). The coefficient of `k (aʲ)ᵏ`
summed over the bases gives `∂_u F ∈ I`. Translation by `(0, b)` sends `F` to `∑ⱼ bʲ Fⱼ Yʲ`, and
if this lies in `I` for infinitely many `b`, so do the components `Fⱼ Yʲ`
(`TauCeti.mem_of_forall_sum_range_pow_smul_mem`). So either `I` contains all the homogeneous
components of its elements, or every `a` whose translation `(0, a)` maps `I` into itself has finite
order, and then these `a` form a finite subgroup of `Kˣ`, which is the group of roots of unity of
its order. For the derivation `D`, the components `Fⱼ Yʲ` are generalized
eigenvectors with the distinct eigenvalues `j`, so a `D`-stable ideal contains them
(`Submodule.mem_of_sum_mem_maxGenEigenspace`).

## Main definitions

* `TauCeti.waldschmidtTorusWeight`: the weights `1` on `Y` and `0` on the `zᵢ`, whose weighted
  homogeneous components are the homogeneous components in `Y`.
* `Ideal.waldschmidtStabilizerDirections I`: the subspace `U` of directions `u` whose
  derivative `∂_u` maps `I` into itself.
* `Ideal.waldschmidtTorusStabilizer I`: the subgroup of units `a` whose translation `(0, a)`
  maps `I` onto itself.

## Main results

* `Ideal.waldschmidtTorusStabilizer_eq_rootsOfUnity`,
  `Ideal.mem_waldschmidtTorusStabilizer_iff_pow_eq_one`: over any field, the torus part of the
  stabilizer is the group `μ_N` of `N`-th roots of unity.

Over a field `K` of characteristic zero:

* `TauCeti.le_comap_waldschmidtGroupTranslate_iff`: for `a ≠ 0`, translation by `(u, a)` maps `I`
  into itself exactly when `u ∈ U` and `a ^ N = 1`.
* `TauCeti.comap_waldschmidtGroupTranslate_eq_iff`: for `a ≠ 0`, translation by `(u, a)` maps `I`
  onto itself exactly when `u ∈ U` and `a ^ N = 1`, so the `K`-points of the stabilizer of `I`
  form `U × μ_N(K)`.
* `Ideal.mem_waldschmidtStabilizerDirections_iff_le_comap`: `U` consists of the `u` whose
  translation `(u, 1)` maps `I` into itself.
* `Ideal.natCard_waldschmidtTorusStabilizer_eq_zero_iff`: `N = 0` exactly when `I` is
  homogeneous in `Y`.
* `TauCeti.waldschmidtDerivation_mem_logarithmic_iff`: `D` maps `I` into itself exactly when
  `e₀ ∈ U` and `N = 0`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  Chapter 5 (by D. Roy), Proposition 5.6, Chapter 8 and §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial Finset

namespace TauCeti

variable {n : ℕ}

section Field

variable {K : Type*} [Field K]

local notation "𝔸" => MvPolynomial (Option (Fin (n + 1))) K

/-! ### Homogeneous components in the torus coordinate -/

/-- The weights of the variables giving the degree in the torus coordinate: `1` on `Y` and `0` on
the additive coordinates `zᵢ`. Its weighted homogeneous components are the homogeneous components
in `Y`. -/
def waldschmidtTorusWeight : Option (Fin (n + 1)) → ℕ := fun i ↦ i.elim 1 fun _ ↦ 0

/-- The torus coordinate `Y` has weight `1`. -/
@[simp]
theorem waldschmidtTorusWeight_none : waldschmidtTorusWeight (n := n) none = 1 := by
  simp [waldschmidtTorusWeight]

/-- The additive coordinates `zᵢ` have weight `0`. -/
@[simp]
theorem waldschmidtTorusWeight_some (i : Fin (n + 1)) : waldschmidtTorusWeight (some i) = 0 := by
  simp [waldschmidtTorusWeight]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- An ideal is homogeneous in `Y` exactly when it contains the homogeneous components in `Y` of
its elements. -/
private theorem isHomogeneous_waldschmidtTorusWeight_iff {I : Ideal 𝔸} :
    I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight) ↔
      ∀ F ∈ I, ∀ j, weightedHomogeneousComponent waldschmidtTorusWeight j F ∈ I :=
  ⟨fun hI _ hF j ↦ weightedHomogeneousComponent_mem_of_mem K _ hI hF j, fun h j F hF ↦ by
    -- the decomposition of the weighted graded algebra is by weighted homogeneous components
    change ((weightedDecomposition K waldschmidtTorusWeight).decompose' F j : 𝔸) ∈ I
    rw [weightedDecomposition.decompose'_apply]
    exact h F hF j⟩

/-- On polynomials homogeneous of degree `j` in `Y`, translation by `(u, a)` is `aʲ` times
translation by `(u, 1)`. -/
private theorem waldschmidtGroupTranslate_of_isWeightedHomogeneous (u : Fin (n + 1) → K) (a : K)
    {j : ℕ} {F : 𝔸} (hF : F.IsWeightedHomogeneous waldschmidtTorusWeight j) :
    waldschmidtGroupTranslate u a F = a ^ j • waldschmidtGroupTranslate u 1 F := by
  have h : waldschmidtGroupTranslate u a =
      aeval fun i ↦ C a ^ waldschmidtTorusWeight i * waldschmidtGroupTranslate u 1 (X i) := by
    ext i : 1
    cases i <;> simp
  have h1 : aeval (fun i ↦ waldschmidtGroupTranslate u 1 (X i)) = waldschmidtGroupTranslate u 1 :=
    (aeval_unique _).symm
  rw [h, hF.aeval_pow_mul, h1, smul_eq_C_mul, map_pow]

/-! ### Derivatives in the additive directions -/

/-- The Taylor flow of `∂_u` is translation along `u`. -/
private theorem taylorExpAt_lineDerivation_elim [CharZero K] (u : Fin (n + 1) → K) (t : K) :
    (lineDerivation (Option.elim · 0 u)).taylorExpAt
        (exists_iterate_lineDerivation_eq_zero (σ := Option (Fin (n + 1))) _) t =
      waldschmidtGroupTranslate (t • u) 1 := by
  rw [taylorExpAt_lineDerivation, waldschmidtGroupTranslate_one_eq_taylor]
  congr 1
  funext i
  cases i <;> simp

/-- If `∂_u` maps an ideal into itself, so does translation by `(u, 1)`. -/
private theorem waldschmidtGroupTranslate_mem_of_lineDerivation [CharZero K] {I : Ideal 𝔸}
    {u : Fin (n + 1) → K} (hu : lineDerivation (Option.elim · 0 u) ∈ Derivation.logarithmic K I)
    {x : 𝔸} (hx : x ∈ I) : waldschmidtGroupTranslate u 1 x ∈ I := by
  have h := taylorExpAt_lineDerivation_elim u 1
  rw [one_smul, Derivation.taylorExpAt_one] at h
  rw [← h]
  exact Derivation.taylorExp_apply_mem _ _ (Derivation.mem_logarithmic_iff.mp hu) hx

/-! ### The torus and additive parts of a stabilizing translation -/

/-- **The core computation.** If translation by `(u, a)`, with `a ≠ 0`, maps an ideal `I` into
itself, then so does `∂_u`. -/
private theorem lineDerivation_mem_of_waldschmidtGroupTranslate_mem [CharZero K]
    {I : Ideal 𝔸} {u : Fin (n + 1) → K} {a : K} (ha : a ≠ 0)
    (hI : ∀ x ∈ I, waldschmidtGroupTranslate u a x ∈ I) {F : 𝔸} (hF : F ∈ I) :
    lineDerivation (Option.elim · 0 u) F ∈ I := by
  classical
  set S := range (weightedTotalDegree waldschmidtTorusWeight F + 1)
  set c : ℕ → 𝔸 := fun j ↦ weightedHomogeneousComponent waldschmidtTorusWeight j F
  -- a common nilpotency exponent for `∂_u` on the components, at least `2`
  choose l hl using fun j ↦ exists_iterate_lineDerivation_eq_zero _ (c j)
  set L := S.sup l + 2
  have hL (j : ℕ) (hj : j ∈ S) : (lineDerivation (Option.elim · 0 u))^[L] (c j) = 0 := by
    have hle : l j ≤ L := (le_sup hj).trans (Nat.le_add_right _ _)
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hl j, iterate_map_zero]
  set v : K → ℕ → 𝔸 := fun θ i ↦ ∑ j ∈ S with a ^ j = θ,
    (i.factorial : ℚ)⁻¹ • (lineDerivation (Option.elim · 0 u))^[i] (c j)
  -- the `k`-th iterate of the translation is an exponential polynomial in `k`
  have hk (k : ℕ) :
      ∑ θ ∈ S.image (a ^ ·), ∑ i ∈ range L, ((k : K) ^ i * θ ^ k) • v θ i ∈ I := by
    have hmem : (⇑(waldschmidtGroupTranslate u a))^[k] F ∈ I :=
      Set.MapsTo.iterate (s := (I : Set 𝔸)) hI k hF
    convert hmem using 1
    rw [iterate_waldschmidtGroupTranslate,
      ← sum_range_weightedHomogeneousComponent waldschmidtTorusWeight F, map_sum,
      ← sum_fiberwise_of_maps_to (s := S) (t := S.image (a ^ ·)) (g := (a ^ ·))
        fun j hj ↦ mem_image_of_mem _ hj]
    refine sum_congr rfl fun θ _ ↦ ?_
    simp only [v, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨-, rfl⟩ := mem_filter.mp hj
    rw [waldschmidtGroupTranslate_of_isWeightedHomogeneous _ _
      (weightedHomogeneousComponent_isWeightedHomogeneous j F),
      ← Nat.cast_smul_eq_nsmul K k u, ← taylorExpAt_lineDerivation_elim,
      Derivation.taylorExpAt_apply_eq_sum _ _ _ (hL j (mem_filter.mp hj).1), smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    -- both sides are `(i!)⁻¹ • (kⁱ aʲᵏ) • ∂_uⁱ Fⱼ`
    rw [smul_comm _ ((i.factorial : ℚ)⁻¹), smul_comm _ ((i.factorial : ℚ)⁻¹), smul_smul]
    congr 2
    ring
  -- its coefficients of `k (aʲ)ᵏ` lie in `I`
  have hsum := I.sum_mem fun θ (hθ : θ ∈ S.image (a ^ ·)) ↦
    mem_of_forall_sum_sum_pow_mul_pow_smul_mem (W := I.restrictScalars K) (fun θ hθ ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hθ
      exact pow_ne_zero j ha) hk hθ (show 1 < L by omega)
  simp only [v, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Function.iterate_one] at hsum
  rwa [sum_fiberwise_of_maps_to fun j hj ↦ mem_image_of_mem (a ^ ·) hj, ← map_sum,
    sum_range_weightedHomogeneousComponent] at hsum

/-- Translation by `(0, a)` multiplies the component of degree `j` in `Y` by `aʲ`. -/
private theorem waldschmidtGroupTranslate_zero_eq_sum (a : K) (F : 𝔸) :
    waldschmidtGroupTranslate 0 a F =
      ∑ j ∈ range (weightedTotalDegree waldschmidtTorusWeight F + 1),
        a ^ j • weightedHomogeneousComponent waldschmidtTorusWeight j F := by
  conv_lhs => rw [← sum_range_weightedHomogeneousComponent waldschmidtTorusWeight F]
  rw [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [waldschmidtGroupTranslate_of_isWeightedHomogeneous _ _
      (weightedHomogeneousComponent_isWeightedHomogeneous j F),
    waldschmidtGroupTranslate_zero_one, AlgHom.id_apply]

/-- Translation by `(0, a)` maps an ideal homogeneous in `Y` into itself. -/
private theorem waldschmidtGroupTranslate_zero_mem {I : Ideal 𝔸}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight)) (a : K) {F : 𝔸}
    (hF : F ∈ I) : waldschmidtGroupTranslate 0 a F ∈ I := by
  rw [waldschmidtGroupTranslate_zero_eq_sum]
  exact I.sum_mem fun j _ ↦
    I.smul_of_tower_mem _ (weightedHomogeneousComponent_mem_of_mem K _ hI hF j)

/-- If translation by `(0, b)` maps `F` into `I` for infinitely many `b`, then `I` contains the
homogeneous components in `Y` of `F`: the values `∑ⱼ bʲ (Fⱼ Yʲ)` at more distinct points `b` than
the degree of `F` in `Y` lie in `I`, so the coefficients `Fⱼ Yʲ` do. -/
private theorem weightedHomogeneousComponent_mem_of_infinite {I : Ideal 𝔸} {F : 𝔸} {S : Set K}
    (hS : S.Infinite) (hF : ∀ b ∈ S, waldschmidtGroupTranslate 0 b F ∈ I) (j : ℕ) :
    weightedHomogeneousComponent waldschmidtTorusWeight j F ∈ I := by
  by_cases hj : weightedTotalDegree waldschmidtTorusWeight F < j
  · rw [weightedHomogeneousComponent_eq_zero j F hj]
    exact I.zero_mem
  refine mem_of_forall_sum_range_pow_smul_mem (I.restrictScalars K)
    (x := fun i : Fin (weightedTotalDegree waldschmidtTorusWeight F + 1) ↦
      (hS.natEmbedding S i : K))
    (Subtype.val_injective.comp ((hS.natEmbedding S).injective.comp Fin.val_injective))
    (u := fun i ↦ weightedHomogeneousComponent waldschmidtTorusWeight i F) (fun i ↦ ?_) (m := j)
    (by omega)
  rw [← waldschmidtGroupTranslate_zero_eq_sum]
  exact hF _ (hS.natEmbedding S i).property

/-! ### The invariant derivation -/

/-- The invariant derivation acts on polynomials homogeneous of degree `j` in `Y` as
`∂/∂z₀ + j`: its Euler part `Y ∂/∂Y` multiplies them by `j`. -/
private theorem waldschmidtDerivation_of_isWeightedHomogeneous {j : ℕ} {F : 𝔸}
    (hF : F.IsWeightedHomogeneous waldschmidtTorusWeight j) :
    waldschmidtDerivation F = pderiv (some 0) F + (j : K) • F := by
  have hE : ((X none : 𝔸) • pderiv none) F = j • F :=
    hF.derivation_eq_nsmul _ fun i ↦ by cases i <;> simp [pderiv_X]
  rw [waldschmidtDerivation_apply, ← smul_eq_mul, ← smul_apply, hE,
    Nat.cast_smul_eq_nsmul]

/-- A polynomial homogeneous of degree `j` in `Y` is a generalized eigenvector of the invariant
derivation for the eigenvalue `j`. -/
private theorem mem_maxGenEigenspace_waldschmidtDerivation {j : ℕ} {F : 𝔸}
    (hF : F.IsWeightedHomogeneous waldschmidtTorusWeight j) :
    F ∈ Module.End.maxGenEigenspace (waldschmidtDerivation (n := n) (K := K)).toLinearMap
      (j : K) := by
  have hpart (G : 𝔸) (hG : G.IsWeightedHomogeneous waldschmidtTorusWeight j) :
      ((waldschmidtDerivation (n := n) (K := K)).toLinearMap - (j : K) • 1) G =
        pderiv (some 0) G := by
    simp [waldschmidtDerivation_of_isWeightedHomogeneous hG]
  have hiter (k : ℕ) (G : 𝔸) (hG : G.IsWeightedHomogeneous waldschmidtTorusWeight j) :
      (((waldschmidtDerivation (n := n) (K := K)).toLinearMap - (j : K) • 1) ^ k) G =
        (pderiv (some 0))^[k] G := by
    induction k generalizing G with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, hpart G hG, ih _ (hG.pderiv (n' := j) (by simp)),
        Function.iterate_succ_apply]
  obtain ⟨k, hk⟩ := exists_iterate_lineDerivation_eq_zero (Pi.single (some 0) (1 : K)) F
  rw [lineDerivation_single] at hk
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, by rw [hiter k F hF, hk]⟩

/-- An ideal mapped into itself by the invariant derivation is homogeneous in `Y`. -/
private theorem isHomogeneous_of_waldschmidtDerivation_mem_logarithmic [CharZero K]
    {I : Ideal 𝔸} (hD : waldschmidtDerivation ∈ Derivation.logarithmic K I) :
    I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight) := by
  classical
  refine isHomogeneous_waldschmidtTorusWeight_iff.mpr fun F hF j ↦ ?_
  set S := range (weightedTotalDegree waldschmidtTorusWeight F + 1)
  by_cases hj : j ∈ S
  · exact (I.restrictScalars K).mem_of_sum_mem_maxGenEigenspace
      (f := (waldschmidtDerivation (n := n) (K := K)).toLinearMap)
      (Derivation.mem_logarithmic_iff.mp hD)
      (g := fun i : ℕ ↦ (i : K)) Nat.cast_injective.injOn
      (fun i _ ↦ mem_maxGenEigenspace_waldschmidtDerivation
        (weightedHomogeneousComponent_isWeightedHomogeneous i F))
      (by rw [sum_range_weightedHomogeneousComponent]; exact hF) hj
  · rw [weightedHomogeneousComponent_eq_zero j F (by simpa [S, Nat.lt_succ_iff] using hj)]
    exact I.zero_mem

/-- The invariant derivation is `∂/∂z₀` plus the Euler operator `Y ∂/∂Y`, which multiplies the
component of degree `j` in `Y` by `j`. -/
private theorem waldschmidtDerivation_eq_add_sum (F : 𝔸) :
    waldschmidtDerivation F = pderiv (some 0) F +
      ∑ j ∈ range (weightedTotalDegree waldschmidtTorusWeight F + 1),
        (j : K) • weightedHomogeneousComponent waldschmidtTorusWeight j F := by
  set S := range (weightedTotalDegree waldschmidtTorusWeight F + 1)
  calc waldschmidtDerivation F
      = ∑ j ∈ S,
          waldschmidtDerivation (weightedHomogeneousComponent waldschmidtTorusWeight j F) := by
        rw [← map_sum, sum_range_weightedHomogeneousComponent]
    _ = ∑ j ∈ S, (pderiv (some 0) (weightedHomogeneousComponent waldschmidtTorusWeight j F) +
          (j : K) • weightedHomogeneousComponent waldschmidtTorusWeight j F) :=
        sum_congr rfl fun j _ ↦ waldschmidtDerivation_of_isWeightedHomogeneous
          (weightedHomogeneousComponent_isWeightedHomogeneous j F)
    _ = _ := by rw [sum_add_distrib, ← map_sum, sum_range_weightedHomogeneousComponent]

/-! ### The stabilizer -/

private theorem mem_comap_iff_apply_mem {I : Ideal 𝔸} {f : 𝔸 →ₐ[K] 𝔸} {x : 𝔸} :
    x ∈ I.comap f ↔ f x ∈ I := by
  rw [Ideal.mem_comap, AlgHom.coe_toRingHom]

private theorem le_comap_iff_forall_mem {I : Ideal 𝔸} {f : 𝔸 →ₐ[K] 𝔸} :
    I ≤ I.comap f ↔ ∀ x ∈ I, f x ∈ I :=
  ⟨fun h _ hx ↦ mem_comap_iff_apply_mem.mp (h hx),
    fun h x hx ↦ mem_comap_iff_apply_mem.mpr (h x hx)⟩

/-- A translation maps `I` onto itself as soon as it and its inverse map `I` into itself. -/
private theorem comap_waldschmidtGroupTranslate_eq_of_le {I : Ideal 𝔸} {u : Fin (n + 1) → K}
    {a : K} (ha : a ≠ 0) (h : I ≤ I.comap (waldschmidtGroupTranslate u a))
    (h' : I ≤ I.comap (waldschmidtGroupTranslate (-u) a⁻¹)) :
    I.comap (waldschmidtGroupTranslate u a) = I := by
  refine le_antisymm (fun x hx ↦ ?_) h
  have hx' := mem_comap_iff_apply_mem.mp (h' (mem_comap_iff_apply_mem.mp hx))
  rwa [waldschmidtGroupTranslate_waldschmidtGroupTranslate, neg_add_cancel, inv_mul_cancel₀ ha,
    waldschmidtGroupTranslate_zero_one, AlgHom.id_apply] at hx'

/-- The derivative `∂_u` in a direction `u` of the additive coordinates, linear in `u`. -/
private noncomputable def lineDerivationLinearMap :
    (Fin (n + 1) → K) →ₗ[K] Derivation K 𝔸 𝔸 where
  toFun u := lineDerivation (Option.elim · 0 u)
  map_add' u v := derivation_ext fun i ↦ by cases i <;> simp
  map_smul' c u := derivation_ext fun i ↦ by cases i <;> simp [smul_eq_C_mul]

/-- **The directions of the stabilizer of an ideal.** The subspace of the directions `u` whose
derivative `∂_u = ∑ⱼ uⱼ ∂/∂zⱼ` (`MvPolynomial.lineDerivation`) maps the ideal `I` into itself, that
is lies in the logarithmic derivations `Derivation.logarithmic K I`.
In characteristic zero these are the `u` whose translation `(u, 1)` maps `I` into itself
(`Ideal.mem_waldschmidtStabilizerDirections_iff_le_comap`). -/
noncomputable def _root_.Ideal.waldschmidtStabilizerDirections (I : Ideal 𝔸) :
    Submodule K (Fin (n + 1) → K) :=
  ((Derivation.logarithmic K I).restrictScalars K).comap lineDerivationLinearMap

/-- Membership in the directions of the stabilizer, by definition: `∂_u` is logarithmic along
`I`. -/
theorem _root_.Ideal.mem_waldschmidtStabilizerDirections {I : Ideal 𝔸} {u : Fin (n + 1) → K} :
    u ∈ I.waldschmidtStabilizerDirections ↔
      lineDerivation (Option.elim · 0 u) ∈ Derivation.logarithmic K I :=
  Iff.rfl

/-- **The torus part of the stabilizer of an ideal.** The subgroup of the units `a` whose
translation `(0, a)` maps the ideal `I` onto itself. Its elements are the units `a` with
`a ^ N = 1`, for `N` its cardinality, which is `0` when it is infinite, so it is the group `μ_N` of
`N`-th roots of unity (`Ideal.waldschmidtTorusStabilizer_eq_rootsOfUnity`). -/
noncomputable def _root_.Ideal.waldschmidtTorusStabilizer (I : Ideal 𝔸) : Subgroup Kˣ where
  carrier := {a | I.comap (waldschmidtGroupTranslate (0 : Fin (n + 1) → K) (a : K)) = I}
  mul_mem' := fun {a b} (ha : I.comap _ = I) (hb : I.comap _ = I) ↦ Ideal.ext fun x ↦ by
    have hab : waldschmidtGroupTranslate 0 ((a * b : Kˣ) : K) x =
        waldschmidtGroupTranslate 0 (a : K) (waldschmidtGroupTranslate 0 (b : K) x) := by
      simp
    rw [mem_comap_iff_apply_mem, hab, ← mem_comap_iff_apply_mem, ha, ← mem_comap_iff_apply_mem, hb]
  one_mem' := Ideal.ext fun x ↦ by simp
  inv_mem' := fun {a} (ha : I.comap _ = I) ↦ Ideal.ext fun x ↦ by
    have hx : waldschmidtGroupTranslate 0 (a : K) (waldschmidtGroupTranslate 0 ((a⁻¹ : Kˣ) : K) x)
        = x := by
      simp
    rw [mem_comap_iff_apply_mem, ← SetLike.ext_iff.mp ha, mem_comap_iff_apply_mem, hx]

/-- Membership in the torus part of the stabilizer, by definition. -/
theorem _root_.Ideal.mem_waldschmidtTorusStabilizer {I : Ideal 𝔸} {a : Kˣ} :
    a ∈ I.waldschmidtTorusStabilizer ↔
      I.comap (waldschmidtGroupTranslate (0 : Fin (n + 1) → K) (a : K)) = I :=
  Iff.rfl

/-- A translation maps `I` into itself exactly when its additive part `(u, 1)` and its torus part
`(0, a)` do. -/
private theorem forall_waldschmidtGroupTranslate_mem_iff [CharZero K] {I : Ideal 𝔸}
    {u : Fin (n + 1) → K} {a : K} (ha : a ≠ 0) :
    (∀ x ∈ I, waldschmidtGroupTranslate u a x ∈ I) ↔
      u ∈ I.waldschmidtStabilizerDirections ∧ ∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I := by
  constructor
  · intro h
    have hu : u ∈ I.waldschmidtStabilizerDirections :=
      Ideal.mem_waldschmidtStabilizerDirections.mpr <| Derivation.mem_logarithmic_iff.mpr
        fun x hx ↦ lineDerivation_mem_of_waldschmidtGroupTranslate_mem ha h hx
    refine ⟨hu, fun x hx ↦ ?_⟩
    have hneg := Ideal.mem_waldschmidtStabilizerDirections.mp
      (I.waldschmidtStabilizerDirections.neg_mem hu)
    have := h _ (waldschmidtGroupTranslate_mem_of_lineDerivation hneg hx)
    rwa [waldschmidtGroupTranslate_waldschmidtGroupTranslate, add_neg_cancel, mul_one] at this
  · rintro ⟨hu, ha'⟩ x hx
    have := ha' _ (waldschmidtGroupTranslate_mem_of_lineDerivation
      (Ideal.mem_waldschmidtStabilizerDirections.mp hu) hx)
    rwa [waldschmidtGroupTranslate_waldschmidtGroupTranslate, zero_add, mul_one] at this

private theorem waldschmidtGroupTranslate_zero_pow_mem {I : Ideal 𝔸} {a : K}
    (ha : ∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I) (k : ℕ) {x : 𝔸} (hx : x ∈ I) :
    waldschmidtGroupTranslate 0 (a ^ k) x ∈ I := by
  have := Set.MapsTo.iterate (s := (I : Set 𝔸)) ha k hx
  rwa [iterate_waldschmidtGroupTranslate, smul_zero] at this

/-- If the ideal is homogeneous in `Y`, every unit lies in the torus part of its stabilizer. -/
private theorem waldschmidtTorusStabilizer_eq_top {I : Ideal 𝔸}
    (hP : I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight)) :
    I.waldschmidtTorusStabilizer = ⊤ := by
  refine eq_top_iff.mpr fun a _ ↦ Ideal.mem_waldschmidtTorusStabilizer.mpr <|
    comap_waldschmidtGroupTranslate_eq_of_le a.ne_zero
    (le_comap_iff_forall_mem.mpr fun x hx ↦ waldschmidtGroupTranslate_zero_mem hP _ hx) ?_
  rw [neg_zero]
  exact le_comap_iff_forall_mem.mpr fun x hx ↦ waldschmidtGroupTranslate_zero_mem hP _ hx

/-- If infinitely many units stabilize `I`, then `I` is homogeneous in `Y`. -/
private theorem isHomogeneous_of_infinite_waldschmidtTorusStabilizer
    {I : Ideal 𝔸} [Infinite I.waldschmidtTorusStabilizer] :
    I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight) := by
  refine isHomogeneous_waldschmidtTorusWeight_iff.mpr fun F hF j ↦
    weightedHomogeneousComponent_mem_of_infinite
    ((Set.infinite_coe_iff.mp ‹Infinite I.waldschmidtTorusStabilizer›).image
      Units.val_injective.injOn) ?_ j
  rintro _ ⟨a, ha, rfl⟩
  exact le_comap_iff_forall_mem.mp (Ideal.mem_waldschmidtTorusStabilizer.mp ha).ge F hF

/-- **The torus part of the stabilizer is `μ_N`.** Over any field, the torus part of the
stabilizer of `I` is the group of `N`-th roots of unity, for `N` its cardinality, with the
convention `μ₀ = Kˣ` when it is infinite. -/
theorem _root_.Ideal.waldschmidtTorusStabilizer_eq_rootsOfUnity (I : Ideal 𝔸) :
    I.waldschmidtTorusStabilizer = rootsOfUnity (Nat.card I.waldschmidtTorusStabilizer) K := by
  -- a finite group of units is the group of roots of unity of its order; if infinitely many units
  -- stabilize `I`, then `I` contains the homogeneous components in `Y` of its elements, so every
  -- unit stabilizes it
  by_cases hT : Finite I.waldschmidtTorusStabilizer
  · exact I.waldschmidtTorusStabilizer.eq_rootsOfUnity_natCard
  have : Infinite I.waldschmidtTorusStabilizer := not_finite_iff_infinite.mp hT
  rw [Nat.card_eq_zero_of_infinite, rootsOfUnity_zero]
  exact waldschmidtTorusStabilizer_eq_top isHomogeneous_of_infinite_waldschmidtTorusStabilizer

/-- A unit `a` lies in the torus part of the stabilizer of `I` exactly when `a ^ N = 1`, for `N`
the cardinality of the torus part (`0` when it is infinite). -/
theorem _root_.Ideal.mem_waldschmidtTorusStabilizer_iff_pow_eq_one {I : Ideal 𝔸} {a : Kˣ} :
    a ∈ I.waldschmidtTorusStabilizer ↔ (a : K) ^ Nat.card I.waldschmidtTorusStabilizer = 1 := by
  rw [← mem_rootsOfUnity', ← Ideal.waldschmidtTorusStabilizer_eq_rootsOfUnity]

/-- If `I` does not contain the homogeneous components in `Y` of all its elements, the torus part
of its stabilizer is finite, and the units `a` with translation by `(0, a)` mapping `I` into itself
are the roots of unity of its order. -/
private theorem natCard_waldschmidtTorusStabilizer_ne_zero {I : Ideal 𝔸} {F : 𝔸}
    (hF : F ∈ I) {j₀ : ℕ} (hj₀ : weightedHomogeneousComponent waldschmidtTorusWeight j₀ F ∉ I) :
    Nat.card I.waldschmidtTorusStabilizer ≠ 0 ∧ ∀ a : K, a ≠ 0 →
      ((∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I) ↔
        a ^ Nat.card I.waldschmidtTorusStabilizer = 1) := by
  -- every such `a` has finite order, so its inverse is a power of it
  have hmem (a : Kˣ) : a ∈ I.waldschmidtTorusStabilizer ↔
      ∀ x ∈ I, waldschmidtGroupTranslate 0 (a : K) x ∈ I := by
    refine ⟨fun h ↦ le_comap_iff_forall_mem.mp (Ideal.mem_waldschmidtTorusStabilizer.mp h).ge,
      fun h ↦ Ideal.mem_waldschmidtTorusStabilizer.mpr <|
        comap_waldschmidtGroupTranslate_eq_of_le a.ne_zero (le_comap_iff_forall_mem.mpr h)
        (le_comap_iff_forall_mem.mpr fun x hx ↦ ?_)⟩
    have hfin : IsOfFinOrder a := by
      by_contra hfin
      refine hj₀ (weightedHomogeneousComponent_mem_of_infinite
        ((infinite_powers.mpr hfin).image Units.val_injective.injOn) ?_ j₀)
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [Units.val_pow_eq_pow_val]
      exact waldschmidtGroupTranslate_zero_pow_mem h k hF
    obtain ⟨m, hm, ham⟩ := hfin.exists_pow_eq_one
    have hinv : (a : K)⁻¹ = (a : K) ^ (m - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ a.ne_zero, ← pow_succ, Nat.sub_add_cancel hm,
        ← Units.val_pow_eq_pow_val, ham, Units.val_one]
    rw [neg_zero, hinv]
    exact waldschmidtGroupTranslate_zero_pow_mem h _ hx
  have : Finite I.waldschmidtTorusStabilizer := by
    by_contra hT
    have := not_finite_iff_infinite.mp hT
    exact hj₀ (weightedHomogeneousComponent_mem_of_mem K _
      isHomogeneous_of_infinite_waldschmidtTorusStabilizer hF j₀)
  refine ⟨Nat.card_pos.ne', fun a ha ↦ ?_⟩
  rw [← Units.val_mk0 ha, ← hmem]
  exact Ideal.mem_waldschmidtTorusStabilizer_iff_pow_eq_one

/-- The torus part of the stabilizer of `I` is `μ_N`, for `N` its cardinality, with `N = 0`
exactly when `I` is homogeneous in `Y`. -/
private theorem forall_waldschmidtGroupTranslate_zero_mem_iff [CharZero K] (I : Ideal 𝔸) :
    (∀ a : K, a ≠ 0 → ((∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I) ↔
        a ^ Nat.card I.waldschmidtTorusStabilizer = 1)) ∧
      (Nat.card I.waldschmidtTorusStabilizer = 0 ↔
        I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight)) := by
  by_cases hP : I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight)
  · -- in characteristic zero there are infinitely many units
    have : Infinite Kˣ := Infinite.of_injective
      (fun m : ℕ ↦ Units.mk0 ((m : K) + 1) (Nat.cast_add_one_ne_zero m))
      fun m m' h ↦ by simpa using congrArg Units.val h
    have h0 : Nat.card I.waldschmidtTorusStabilizer = 0 := by
      rw [waldschmidtTorusStabilizer_eq_top hP, Subgroup.card_top, Nat.card_eq_zero_of_infinite]
    exact ⟨fun a _ ↦ by simpa [h0] using fun x hx ↦ waldschmidtGroupTranslate_zero_mem hP a hx,
      iff_of_true h0 hP⟩
  obtain ⟨hN, hTN⟩ : Nat.card I.waldschmidtTorusStabilizer ≠ 0 ∧ _ := by
    simp only [isHomogeneous_waldschmidtTorusWeight_iff, not_forall] at hP
    obtain ⟨F, hF, j₀, hj₀⟩ := hP
    exact natCard_waldschmidtTorusStabilizer_ne_zero hF hj₀
  exact ⟨hTN, iff_of_false hN hP⟩

/-- **The infinite torus stabilizer.** In characteristic zero, the torus part of the stabilizer of
`I` is infinite, so that its cardinality `N` vanishes, exactly when `I` is homogeneous in `Y`, that
is when `I` contains the homogeneous components in `Y` of its elements. -/
theorem _root_.Ideal.natCard_waldschmidtTorusStabilizer_eq_zero_iff [CharZero K] {I : Ideal 𝔸} :
    Nat.card I.waldschmidtTorusStabilizer = 0 ↔
      I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight) :=
  (forall_waldschmidtGroupTranslate_zero_mem_iff I).2

/-- The invariant derivation maps `I` into itself exactly when `∂/∂z₀` does and `I` is homogeneous
in `Y`. -/
private theorem waldschmidtDerivation_mem_logarithmic_iff_pderiv_mem_logarithmic [CharZero K]
    {I : Ideal 𝔸} :
    waldschmidtDerivation ∈ Derivation.logarithmic K I ↔
      pderiv (some 0) ∈ Derivation.logarithmic K I ∧
        I.IsHomogeneous (weightedHomogeneousSubmodule K waldschmidtTorusWeight) := by
  constructor
  · intro hD
    have hP := isHomogeneous_of_waldschmidtDerivation_mem_logarithmic hD
    refine ⟨Derivation.mem_logarithmic_iff.mpr fun x hx ↦ ?_, hP⟩
    have h := I.sub_mem (Derivation.mem_logarithmic_iff.mp hD x hx) (I.sum_mem fun j (_ : j ∈ range
      (weightedTotalDegree waldschmidtTorusWeight x + 1)) ↦
        I.smul_of_tower_mem (j : K) (weightedHomogeneousComponent_mem_of_mem K _ hP hx j))
    rwa [waldschmidtDerivation_eq_add_sum, add_sub_cancel_right] at h
  · rintro ⟨h0, hP⟩
    refine Derivation.mem_logarithmic_iff.mpr fun x hx ↦ ?_
    rw [waldschmidtDerivation_eq_add_sum]
    exact I.add_mem (Derivation.mem_logarithmic_iff.mp h0 x hx) (I.sum_mem fun j _ ↦
      I.smul_of_tower_mem _ (weightedHomogeneousComponent_mem_of_mem K _ hP hx j))

/-- **Translations mapping an ideal into itself.** Over a field of characteristic zero, translation
by `(u, a)`, with `a ≠ 0`, maps an ideal `I` of `K[z₀, …, zₙ, Y]` into itself exactly when `u` lies
in the directions `U` of the stabilizer of `I` and `a ^ N = 1`, for `N` the cardinality of the
torus part of the stabilizer (`0` when it is infinite). -/
theorem le_comap_waldschmidtGroupTranslate_iff [CharZero K] {I : Ideal 𝔸} {u : Fin (n + 1) → K}
    {a : K} (ha : a ≠ 0) :
    I ≤ I.comap (waldschmidtGroupTranslate u a) ↔
      u ∈ I.waldschmidtStabilizerDirections ∧ a ^ Nat.card I.waldschmidtTorusStabilizer = 1 := by
  rw [le_comap_iff_forall_mem, forall_waldschmidtGroupTranslate_mem_iff ha,
    (forall_waldschmidtGroupTranslate_zero_mem_iff I).1 a ha]

/-- **The stabilizer of an ideal in the additive group times the torus.** Over a field of
characteristic zero, translation by `(u, a)`, with `a ≠ 0`, maps an ideal `I` of
`K[z₀, …, zₙ, Y]` onto itself exactly when `u ∈ U` and `a ^ N = 1`, for `U` the directions of the
stabilizer and `N` the cardinality of its torus part. So the `K`-points of the stabilizer of `I`
form the group `U × μ_N(K)`, with `μ_N(K)` the `N`-th roots of unity in `K` and `μ₀(K) = Kˣ`.
By `TauCeti.le_comap_waldschmidtGroupTranslate_iff`, a translation mapping `I` into itself
already stabilizes it. -/
theorem comap_waldschmidtGroupTranslate_eq_iff [CharZero K] {I : Ideal 𝔸} {u : Fin (n + 1) → K}
    {a : K} (ha : a ≠ 0) :
    I.comap (waldschmidtGroupTranslate u a) = I ↔
      u ∈ I.waldschmidtStabilizerDirections ∧ a ^ Nat.card I.waldschmidtTorusStabilizer = 1 := by
  rw [← le_comap_waldschmidtGroupTranslate_iff ha]
  refine ⟨fun h ↦ h.ge, fun h ↦ comap_waldschmidtGroupTranslate_eq_of_le ha h ?_⟩
  -- the inverse translation `(-u, a⁻¹)` also maps `I` into itself
  obtain ⟨hu, haN⟩ := (le_comap_waldschmidtGroupTranslate_iff ha).mp h
  exact (le_comap_waldschmidtGroupTranslate_iff (inv_ne_zero ha)).mpr
    ⟨I.waldschmidtStabilizerDirections.neg_mem hu, by rw [inv_pow, haN, inv_one]⟩

/-- In characteristic zero, the directions of the stabilizer of `I` are the `u` whose translation
`(u, 1)` maps `I` into itself. -/
theorem _root_.Ideal.mem_waldschmidtStabilizerDirections_iff_le_comap [CharZero K] {I : Ideal 𝔸}
    {u : Fin (n + 1) → K} :
    u ∈ I.waldschmidtStabilizerDirections ↔ I ≤ I.comap (waldschmidtGroupTranslate u 1) := by
  rw [le_comap_waldschmidtGroupTranslate_iff one_ne_zero, one_pow, eq_self, and_true]

/-- **Tangency of the invariant direction.** In characteristic zero, the invariant derivation
`D = ∂/∂z₀ + Y ∂/∂Y` maps an ideal `I` into itself, that is it is logarithmic along `I`, exactly
when `(e₀, 1)` is tangent to its stabilizer `U × μ_N`, that is `e₀ ∈ U` and `N = 0`. -/
theorem waldschmidtDerivation_mem_logarithmic_iff [CharZero K] {I : Ideal 𝔸} :
    waldschmidtDerivation ∈ Derivation.logarithmic K I ↔
      Pi.single 0 1 ∈ I.waldschmidtStabilizerDirections ∧
        Nat.card I.waldschmidtTorusStabilizer = 0 := by
  have h0 : (Option.elim · 0 (Pi.single 0 1 : Fin (n + 1) → K)) = Pi.single (some 0) 1 := by
    funext i
    cases i <;> simp [Pi.single_apply]
  rw [Ideal.natCard_waldschmidtTorusStabilizer_eq_zero_iff,
    Ideal.mem_waldschmidtStabilizerDirections, h0, lineDerivation_single]
  exact waldschmidtDerivation_mem_logarithmic_iff_pderiv_mem_logarithmic

end Field

end TauCeti
