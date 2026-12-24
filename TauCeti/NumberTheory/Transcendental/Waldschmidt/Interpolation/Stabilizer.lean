/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.DifferentialIdeal
import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.LinearAlgebra.Eigenspace.Invariant
import TauCeti.RingTheory.Derivation.Flow
import TauCeti.RingTheory.Derivation.LocallyNilpotent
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

This file computes these stabilizers. Over a field `K` of characteristic zero, the stabilizer of
every ideal `I` is a product `U × μ_N` of a subspace `U ⊆ Kᵐ` and the group `μ_N` of `N`-th roots
of unity, with the convention `μ₀ = 𝔾ₘ`
(`TauCeti.exists_forall_comap_waldschmidtGroupTranslate_eq_iff`). These are the subgroups whose
cosets have the ideals `Submodule.waldschmidtCosetIdeal`, in accordance with the description of
the algebraic subgroups of `G` (compare W00, Proposition 5.6, for one torus factor). Moreover a
translation already stabilizes `I` as soon as it maps `I` into itself, and the invariant
derivation `D = ∂/∂z₀ + Y ∂/∂Y` (`TauCeti.waldschmidtDerivation`) maps `I` into itself exactly when
`(e₀, 1)` is tangent to the stabilizer, that is `e₀ ∈ U` and `N = 0`. This is the dichotomy
between the multiplicity factors `ℓ = 0` and `ℓ = 1` in the zero estimate: a prime ideal not
mapped into itself by `D` is transverse to the invariant direction, as in
`TauCeti.add_one_le_length_localization_quotient_waldschmidtDifferentialTranslateIdeal_nsmul`,
exactly when `(e₀, 1)` is not tangent to its stabilizer, as in
`TauCeti.exists_waldschmidtDerivation_sub_one_mem_waldschmidtCosetIdeal_iff`.

The subspace `U` consists of the directions `u` whose derivative `∂_u = ∑ⱼ uⱼ ∂/∂zⱼ` maps `I` into
itself, and `N = 0` exactly when `I` contains the homogeneous components in `Y` of its elements.
The proof writes each `F ∈ I` as the sum of its homogeneous components `Fⱼ(z) Yʲ` in `Y`. By the
Taylor formula for the locally nilpotent derivation `∂_u`, the `k`-th power of the translation by
`(u, a)` sends `F` to

`F(z + k u, aᵏ Y) = ∑ⱼ ∑ᵢ (kⁱ (aʲ)ᵏ / i!) (∂_uⁱ Fⱼ)(z) Yʲ`,

an exponential polynomial in `k` with bases `aʲ`, and its coefficients lie in `I` when all its
values do (`TauCeti.mem_of_forall_sum_sum_pow_mul_pow_smul_mem`). The coefficient of `k (aʲ)ᵏ`
summed over the bases gives `∂_u F ∈ I`; the constant coefficients give the sums of the components
`Fⱼ Yʲ` over the exponents `j` with a common value of `aʲ`. So either `I` contains all the
homogeneous components of its elements, or every `a` occurring in the stabilizer is a root of
unity of bounded order, and then these `a` form a finite subgroup of `Kˣ`, which is the group of
roots of unity of its order. For the derivation `D`, the components `Fⱼ Yʲ` are generalized
eigenvectors with the distinct eigenvalues `j`, so a `D`-stable ideal contains them
(`Submodule.mem_of_sum_mem_maxGenEigenspace`).

## Main definitions

* `TauCeti.waldschmidtGroupTranslate u a`: pullback by translation by `(u, a)`,
  `F(z, Y) ↦ F(z + u, a Y)`.

## Main results

* `TauCeti.waldschmidtGroupTranslate_comp`: translations compose by the group law of `G`.
* `TauCeti.waldschmidtTranslate_eq_waldschmidtGroupTranslate`: the grid translations are
  translations by the grid points.
* `TauCeti.exists_forall_comap_waldschmidtGroupTranslate_eq_iff`: in characteristic zero, the
  stabilizer of an ideal is `U × μ_N`, a translation maps the ideal into itself only if it
  stabilizes it, and `D` maps the ideal into itself exactly when `e₀ ∈ U` and `N = 0`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  Chapter 5 (by D. Roy), Proposition 5.6, Chapter 8 and §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial Finset

namespace TauCeti

variable {n : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-- Pullback by translation by `(u, a)` in the additive group times the torus: it sends `zᵢ` to
`zᵢ + uᵢ` and `Y` to `a Y`, so that `F(z, Y) ↦ F(z + u, a Y)`. -/
noncomputable def waldschmidtGroupTranslate (u : Fin (n + 1) → R) (a : R) :
    MvPolynomial (Option (Fin (n + 1))) R →ₐ[R] MvPolynomial (Option (Fin (n + 1))) R :=
  aeval fun i ↦ i.elim (C a * X none) fun j ↦ X (some j) + C (u j)

/-- Translation by `(u, a)` multiplies the torus coordinate by `a`. -/
@[simp]
theorem waldschmidtGroupTranslate_X_none (u : Fin (n + 1) → R) (a : R) :
    waldschmidtGroupTranslate u a (X none) = C a * X none := by
  simp [waldschmidtGroupTranslate]

/-- Translation by `(u, a)` adds `uᵢ` to the additive coordinate `zᵢ`. -/
@[simp]
theorem waldschmidtGroupTranslate_X_some (u : Fin (n + 1) → R) (a : R) (i : Fin (n + 1)) :
    waldschmidtGroupTranslate u a (X (some i)) = X (some i) + C (u i) := by
  simp [waldschmidtGroupTranslate]

/-- The grid translation by `(s · y, α^s)` is the translation by this point of the group. -/
theorem waldschmidtTranslate_eq_waldschmidtGroupTranslate (α : Fin (n + 1) → Rˣ)
    (b : Fin (n + 1) → R) (s : Fin (n + 1) → ℤ) :
    waldschmidtTranslate α b s =
      waldschmidtGroupTranslate (waldschmidtPoint b s) (↑(∏ j, α j ^ s j) : R) := by
  ext i : 1
  cases i <;> simp

/-- Translations compose by the group law of the additive group times the torus. -/
theorem waldschmidtGroupTranslate_comp (u u' : Fin (n + 1) → R) (a a' : R) :
    (waldschmidtGroupTranslate u a).comp (waldschmidtGroupTranslate u' a') =
      waldschmidtGroupTranslate (u + u') (a * a') := by
  ext i : 1
  cases i with
  | none => simp [mul_left_comm, mul_comm]
  | some i => simp [add_assoc]

/-- Translation by the identity `(0, 1)` is the identity. -/
@[simp]
theorem waldschmidtGroupTranslate_zero_one :
    waldschmidtGroupTranslate (0 : Fin (n + 1) → R) 1 = AlgHom.id R _ := by
  ext i : 1
  cases i <;> simp

/-- On polynomials in the additive coordinates, translation by `(u, a)` is the Taylor shift by
`u`. -/
theorem waldschmidtGroupTranslate_rename_some (u : Fin (n + 1) → R) (a : R)
    (g : MvPolynomial (Fin (n + 1)) R) :
    waldschmidtGroupTranslate u a (rename some g) = rename some (MvPolynomial.taylor u g) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  ext i : 1
  simp

/-- The iterates of a translation are the translations by the multiples of the point. -/
theorem iterate_waldschmidtGroupTranslate (u : Fin (n + 1) → R) (a : R) (k : ℕ) :
    (⇑(waldschmidtGroupTranslate u a))^[k] = waldschmidtGroupTranslate (k • u) (a ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', ih, ← AlgHom.coe_comp, waldschmidtGroupTranslate_comp,
      succ_nsmul', pow_succ']

end CommRing

section Field

variable {K : Type*} [Field K]

local notation "𝔸" => MvPolynomial (Option (Fin (n + 1))) K

/-! ### Homogeneous components in the torus coordinate -/

/-- The polynomials `G(z) Yʲ`, homogeneous of degree `j` in the torus coordinate. -/
private noncomputable def torusPart (j : ℕ) : Submodule K 𝔸 :=
  LinearMap.range ((LinearMap.mulRight K (X none ^ j)).comp (rename some).toLinearMap)

private theorem rename_mul_pow_mem_torusPart (j : ℕ) (g : MvPolynomial (Fin (n + 1)) K) :
    rename some g * X none ^ j ∈ torusPart (n := n) j :=
  ⟨g, rfl⟩

/-- The component `Fⱼ(z) Yʲ` of `F` of degree `j` in the torus coordinate. -/
private noncomputable def torusComponent (j : ℕ) (F : 𝔸) : 𝔸 :=
  rename some ((optionEquivLeft K _ F).coeff j) * X none ^ j

private theorem torusComponent_mem_torusPart (j : ℕ) (F : 𝔸) :
    torusComponent j F ∈ torusPart j :=
  rename_mul_pow_mem_torusPart j _

/-- A polynomial is the sum of its homogeneous components in the torus coordinate. -/
private theorem sum_torusComponent (F : 𝔸) :
    ∑ j ∈ range ((optionEquivLeft K _ F).natDegree + 1), torusComponent j F = F := by
  apply (optionEquivLeft K (Fin (n + 1))).injective
  simp only [torusComponent, map_sum, map_mul, map_pow, optionEquivLeft_rename_some,
    optionEquivLeft_X_none]
  exact (Polynomial.as_sum_range_C_mul_X_pow _).symm

/-- The components of degree beyond the degree in the torus coordinate vanish. -/
private theorem torusComponent_eq_zero {F : 𝔸} {j : ℕ}
    (hj : j ∉ range ((optionEquivLeft K _ F).natDegree + 1)) : torusComponent j F = 0 := by
  rw [mem_range, not_lt, Nat.succ_le_iff] at hj
  simp [torusComponent, Polynomial.coeff_eq_zero_of_natDegree_lt hj]

/-- On polynomials homogeneous of degree `j` in `Y`, translation by `(u, a)` is `aʲ` times
translation by `(u, 1)`. -/
private theorem waldschmidtGroupTranslate_of_mem_torusPart (u : Fin (n + 1) → K) (a : K)
    {j : ℕ} {F : 𝔸} (hF : F ∈ torusPart j) :
    waldschmidtGroupTranslate u a F = a ^ j • waldschmidtGroupTranslate u 1 F := by
  obtain ⟨g, rfl⟩ := hF
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, map_mul, map_pow, waldschmidtGroupTranslate_rename_some,
    waldschmidtGroupTranslate_X_none, map_one, one_mul, smul_eq_C_mul, mul_pow]
  ring

/-! ### Derivatives in the additive directions -/

/-- The derivative `∂_u = ∑ⱼ uⱼ ∂/∂zⱼ` in the additive direction `u`. -/
private noncomputable def addDeriv (u : Fin (n + 1) → K) : Derivation K 𝔸 𝔸 :=
  ∑ j, u j • pderiv (some j)

private theorem addDeriv_apply (u : Fin (n + 1) → K) (F : 𝔸) :
    addDeriv u F = ∑ j, u j • pderiv (some j) F := by
  simp [addDeriv]

private theorem addDeriv_X_none (u : Fin (n + 1) → K) : addDeriv u (X none : 𝔸) = 0 := by
  simp [addDeriv_apply, pderiv_X]

private theorem addDeriv_X_some (u : Fin (n + 1) → K) (i : Fin (n + 1)) :
    addDeriv u (X (some i) : 𝔸) = C (u i) := by
  simp [addDeriv_apply, pderiv_X, Pi.single_apply, smul_eq_C_mul]

private theorem addDeriv_add (u v : Fin (n + 1) → K) :
    addDeriv (u + v) = addDeriv (n := n) u + addDeriv v := by
  simp [addDeriv, add_smul, sum_add_distrib]

private theorem addDeriv_smul (c : K) (u : Fin (n + 1) → K) :
    addDeriv (c • u) = c • addDeriv (n := n) u := by
  simp [addDeriv, smul_sum, smul_smul]

private theorem addDeriv_single_zero :
    addDeriv (Pi.single 0 1) = pderiv (some 0 : Option (Fin (n + 1))) (R := K) := by
  simp [addDeriv, Pi.single_apply]

/-- The derivatives in the additive directions are locally nilpotent. -/
private theorem exists_iterate_addDeriv_eq_zero (u : Fin (n + 1) → K) (F : 𝔸) :
    ∃ k, (addDeriv u)^[k] F = 0 := by
  refine (addDeriv u).exists_iterate_eq_zero_of_adjoin_eq_top (adjoin_range_X (R := K))
    ?_ F
  rintro _ ⟨i, rfl⟩
  cases i with
  | none => exact ⟨1, by simp [addDeriv_X_none]⟩
  | some i => exact ⟨2, by simp [addDeriv_X_some]⟩

/-- The derivatives in the additive directions preserve the homogeneous components in `Y`. -/
private theorem addDeriv_mem_torusPart (u : Fin (n + 1) → K) {j : ℕ} {F : 𝔸}
    (hF : F ∈ torusPart j) : addDeriv u F ∈ torusPart j := by
  obtain ⟨g, rfl⟩ := hF
  refine ⟨∑ i, u i • pderiv i g, ?_⟩
  have hY : addDeriv u (X none ^ j : 𝔸) = 0 := by
    simp [Derivation.leibniz_pow, addDeriv_X_none]
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, Derivation.leibniz, hY, addDeriv_apply,
    pderiv_rename (Option.some_injective _), map_sum, map_smul, smul_eq_mul]
  rw [mul_zero, zero_add, Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, mul_comm]

/-- The Taylor flow of `∂_u` is translation along `u`. -/
private theorem taylorExpAt_addDeriv [CharZero K] (u : Fin (n + 1) → K) (t : K) :
    (addDeriv u).taylorExpAt (exists_iterate_addDeriv_eq_zero u) t =
      waldschmidtGroupTranslate (t • u) 1 := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  cases i with
  | none =>
    rw [Derivation.taylorExpAt_apply_eq_sum _ _ t (n := 1)
      (by rw [Function.iterate_one, addDeriv_X_none])]
    simp
  | some i =>
    rw [Derivation.taylorExpAt_apply_eq_sum _ _ t (n := 2)
      (by rw [Function.iterate_succ_apply, Function.iterate_one, addDeriv_X_some,
        derivation_C])]
    simp [sum_range_succ, addDeriv_X_some, smul_eq_C_mul]

/-- If `∂_u` maps an ideal into itself, so does translation by `(u, 1)`. -/
private theorem waldschmidtGroupTranslate_mem_of_addDeriv [CharZero K] {I : Ideal 𝔸}
    {u : Fin (n + 1) → K} (hu : ∀ x ∈ I, addDeriv u x ∈ I) {x : 𝔸} (hx : x ∈ I) :
    waldschmidtGroupTranslate u 1 x ∈ I := by
  have h := taylorExpAt_addDeriv u 1
  rw [one_smul, Derivation.taylorExpAt_one] at h
  rw [← h]
  exact Derivation.taylorExp_apply_mem _ _ hu hx

/-! ### The torus and additive parts of a stabilizing translation -/

/-- **The core computation.** If translation by `(u, a)`, with `a ≠ 0`, maps an ideal `I` into
itself, then `∂_u` maps `I` into itself, and for every `F ∈ I` and `θ`, the sum of the homogeneous
components `Fⱼ Yʲ` of `F` with `aʲ = θ` lies in `I`. -/
private theorem addDeriv_mem_and_sum_torusComponent_mem [CharZero K] [DecidableEq K]
    {I : Ideal 𝔸}
    {u : Fin (n + 1) → K} {a : K} (ha : a ≠ 0)
    (hI : ∀ x ∈ I, waldschmidtGroupTranslate u a x ∈ I) {F : 𝔸} (hF : F ∈ I) :
    addDeriv u F ∈ I ∧ ∀ θ, ∑ j ∈ range ((optionEquivLeft K _ F).natDegree + 1) with a ^ j = θ,
      torusComponent j F ∈ I := by
  set S := range ((optionEquivLeft K _ F).natDegree + 1)
  set c : ℕ → 𝔸 := fun j ↦ torusComponent j F
  -- a common nilpotency exponent for `∂_u` on the components, at least `2`
  choose l hl using fun j ↦ exists_iterate_addDeriv_eq_zero u (c j)
  set L := S.sup l + 2
  have hL (j : ℕ) (hj : j ∈ S) : (addDeriv u)^[L] (c j) = 0 := by
    have hle : l j ≤ L := (le_sup hj).trans (Nat.le_add_right _ _)
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hl j, iterate_map_zero]
  set v : K → ℕ → 𝔸 := fun θ i ↦
    ∑ j ∈ S with a ^ j = θ, (i.factorial : ℚ)⁻¹ • (addDeriv u)^[i] (c j)
  -- the `k`-th iterate of the translation is an exponential polynomial in `k`
  have hk (k : ℕ) :
      ∑ θ ∈ S.image (a ^ ·), ∑ i ∈ range L, ((k : K) ^ i * θ ^ k) • v θ i ∈ I := by
    have hmem : (⇑(waldschmidtGroupTranslate u a))^[k] F ∈ I :=
      Set.MapsTo.iterate (s := (I : Set 𝔸)) hI k hF
    convert hmem using 1
    rw [iterate_waldschmidtGroupTranslate, ← sum_torusComponent F, map_sum,
      ← sum_fiberwise_of_maps_to (s := S) (t := S.image (a ^ ·)) (g := (a ^ ·))
        fun j hj ↦ mem_image_of_mem _ hj]
    refine sum_congr rfl fun θ _ ↦ ?_
    simp only [v, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨-, rfl⟩ := mem_filter.mp hj
    rw [waldschmidtGroupTranslate_of_mem_torusPart _ _ (torusComponent_mem_torusPart j F),
      ← Nat.cast_smul_eq_nsmul K k u, ← taylorExpAt_addDeriv,
      Derivation.taylorExpAt_apply_eq_sum _ _ _ (hL j (mem_filter.mp hj).1), smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm _ ((i.factorial : ℚ)⁻¹), smul_comm ((a ^ k) ^ j) ((i.factorial : ℚ)⁻¹),
      smul_smul, ← pow_mul, ← pow_mul, mul_comm j k, mul_comm ((k : K) ^ i)]
  have hv (θ : K) (i : ℕ) (hi : i < L) : v θ i ∈ I := by
    by_cases hθ : θ ∈ S.image (a ^ ·)
    · exact mem_of_forall_sum_sum_pow_mul_pow_smul_mem
        (W := I.restrictScalars K) (fun θ hθ ↦ by
          obtain ⟨j, -, rfl⟩ := mem_image.mp hθ
          exact pow_ne_zero j ha) hk hθ hi
    · have h0 : v θ i = 0 := sum_eq_zero fun j hj ↦
        absurd (mem_image.mpr ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩) hθ
      rw [h0]
      exact I.zero_mem
  refine ⟨?_, fun θ ↦ by simpa [v] using hv θ 0 (by omega)⟩
  have hsum := I.sum_mem fun θ (_ : θ ∈ S.image (a ^ ·)) ↦ hv θ 1 (by omega)
  simp only [v, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Function.iterate_one] at hsum
  rwa [sum_fiberwise_of_maps_to fun j hj ↦ mem_image_of_mem (a ^ ·) hj, ← map_sum,
    sum_torusComponent] at hsum

/-- Translation by `(0, a)` maps an ideal into itself when the ideal contains the homogeneous
components in `Y` of its elements. -/
private theorem waldschmidtGroupTranslate_zero_mem {I : Ideal 𝔸}
    (hI : ∀ F ∈ I, ∀ j, torusComponent j F ∈ I) (a : K) {F : 𝔸} (hF : F ∈ I) :
    waldschmidtGroupTranslate 0 a F ∈ I := by
  rw [← sum_torusComponent F, map_sum]
  refine I.sum_mem fun j _ ↦ ?_
  rw [waldschmidtGroupTranslate_of_mem_torusPart _ _ (torusComponent_mem_torusPart j F),
    waldschmidtGroupTranslate_zero_one, AlgHom.id_apply]
  exact I.smul_of_tower_mem _ (hI F hF j)

/-- If the ideal does not contain the homogeneous components in `Y` of some `F ∈ I`, of degree at
most `M` in `Y`, every `a ≠ 0` with translation by `(0, a)` mapping `I` into itself satisfies
`a ^ M! = 1`. -/
private theorem pow_factorial_eq_one [CharZero K] {I : Ideal 𝔸} {F : 𝔸} (hF : F ∈ I) {j₀ : ℕ}
    (hj₀ : torusComponent j₀ F ∉ I) {a : K} (ha : a ≠ 0)
    (hI : ∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I) :
    a ^ (optionEquivLeft K _ F).natDegree.factorial = 1 := by
  classical
  set M := (optionEquivLeft K _ F).natDegree
  by_contra hne
  -- the powers `aʲ`, `j ≤ M`, are distinct
  have hinj : Set.InjOn (a ^ ·) (range (M + 1) : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne'
    wlog hlt : i < j generalizing i j
    · exact this hj hi hij.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne'))
    have hM : j - i ∣ M.factorial :=
      Nat.dvd_factorial (by omega) (by simp at hj; omega)
    have h1 : a ^ (j - i) = 1 := by
      have hij' : a ^ i * a ^ (j - i) = a ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact hij.symm
      exact mul_left_cancel₀ (pow_ne_zero i ha) hij'
    obtain ⟨d, hd⟩ := hM
    exact hne (by rw [hd, pow_mul, h1, one_pow])
  have hmem := (addDeriv_mem_and_sum_torusComponent_mem ha hI hF).2 (a ^ j₀)
  by_cases hj : j₀ ∈ range (M + 1)
  · have hfilter : (range (M + 1)).filter (fun j ↦ a ^ j = a ^ j₀) = {j₀} := by
      ext j
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h ↦ hinj h.1 hj h.2, by rintro rfl; exact ⟨hj, rfl⟩⟩
    rw [hfilter, sum_singleton] at hmem
    exact hj₀ hmem
  · exact hj₀ (torusComponent_eq_zero hj ▸ I.zero_mem)

/-! ### The invariant derivation -/

/-- The invariant derivation acts on the component `Fⱼ Yʲ` as `∂/∂z₀ + j`. -/
private theorem waldschmidtDerivation_of_mem_torusPart {j : ℕ} {F : 𝔸} (hF : F ∈ torusPart j) :
    waldschmidtDerivation F = pderiv (some 0) F + (j : K) • F := by
  obtain ⟨g, rfl⟩ := hF
  have h0 : pderiv (some 0) (rename some g * X none ^ j : 𝔸) =
      rename some (pderiv 0 g) * X none ^ j := by
    rw [Derivation.leibniz, pderiv_rename (Option.some_injective _)]
    simp [Derivation.leibniz_pow, pderiv_X]
    ring
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply]
  rw [waldschmidtDerivation_rename_mul_pow, h0, map_add, map_smul, add_mul, smul_mul_assoc]

/-- The component `Fⱼ Yʲ` is a generalized eigenvector of the invariant derivation for the
eigenvalue `j`. -/
private theorem mem_maxGenEigenspace_waldschmidtDerivation {j : ℕ} {F : 𝔸}
    (hF : F ∈ torusPart j) :
    F ∈ Module.End.maxGenEigenspace (waldschmidtDerivation (n := n) (K := K)).toLinearMap
      (j : K) := by
  have hpart (G : 𝔸) (hG : G ∈ torusPart j) :
      ((waldschmidtDerivation (n := n) (K := K)).toLinearMap - (j : K) • 1) G =
        addDeriv (Pi.single 0 1) G := by
    simp [waldschmidtDerivation_of_mem_torusPart hG, addDeriv_single_zero]
  have hiter (k : ℕ) (G : 𝔸) (hG : G ∈ torusPart j) :
      (((waldschmidtDerivation (n := n) (K := K)).toLinearMap - (j : K) • 1) ^ k) G =
        (addDeriv (Pi.single 0 1))^[k] G := by
    induction k generalizing G with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, hpart G hG, ih _ (addDeriv_mem_torusPart _ hG),
        Function.iterate_succ_apply]
  obtain ⟨k, hk⟩ := exists_iterate_addDeriv_eq_zero (Pi.single 0 1) F
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, by rw [hiter k F hF, hk]⟩

/-- An ideal mapped into itself by the invariant derivation contains the homogeneous components
in `Y` of its elements. -/
private theorem torusComponent_mem_of_waldschmidtDerivation [CharZero K] {I : Ideal 𝔸}
    (hD : ∀ x ∈ I, waldschmidtDerivation x ∈ I) {F : 𝔸} (hF : F ∈ I) (j : ℕ) :
    torusComponent j F ∈ I := by
  classical
  set S := range ((optionEquivLeft K _ F).natDegree + 1)
  by_cases hj : j ∈ S
  · set x : K → 𝔸 := fun μ ↦ ∑ i ∈ S.filter (fun i : ℕ ↦ (i : K) = μ), torusComponent i F
    have hx (i : ℕ) (hi : i ∈ S) : x i = torusComponent i F := by
      have hfilter : S.filter (fun i' : ℕ ↦ (i' : K) = i) = {i} := by
        ext i'
        simp only [mem_filter, mem_singleton, Nat.cast_inj]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨hi, rfl⟩⟩
      change ∑ i' ∈ S.filter (fun i' : ℕ ↦ (i' : K) = i), torusComponent i' F = _
      rw [hfilter, sum_singleton]
    have hmem := Submodule.mem_of_sum_mem_maxGenEigenspace (p := I.restrictScalars K)
      (f := (waldschmidtDerivation (n := n) (K := K)).toLinearMap) hD
      (s := S.image (fun i : ℕ ↦ (i : K)))
      (x := x) (fun μ hμ ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hμ
        rw [hx i hi]
        exact mem_maxGenEigenspace_waldschmidtDerivation (torusComponent_mem_torusPart i F))
      (by
        rw [sum_fiberwise_of_maps_to fun i hi ↦ mem_image_of_mem (fun i : ℕ ↦ (i : K)) hi,
          sum_torusComponent]
        exact hF)
      (mem_image_of_mem _ hj)
    rwa [hx j hj] at hmem
  · exact torusComponent_eq_zero hj ▸ I.zero_mem

/-- The invariant derivation is `∂/∂z₀` plus the Euler operator `Y ∂/∂Y`, which multiplies the
component of degree `j` in `Y` by `j`. -/
private theorem waldschmidtDerivation_eq_add_sum (F : 𝔸) :
    waldschmidtDerivation F = pderiv (some 0) F +
      ∑ j ∈ range ((optionEquivLeft K _ F).natDegree + 1), (j : K) • torusComponent j F := by
  calc waldschmidtDerivation F
      = ∑ j ∈ range ((optionEquivLeft K _ F).natDegree + 1),
          waldschmidtDerivation (torusComponent j F) := by rw [← map_sum, sum_torusComponent]
    _ = ∑ j ∈ range ((optionEquivLeft K _ F).natDegree + 1),
          (pderiv (some 0) (torusComponent j F) + (j : K) • torusComponent j F) :=
        sum_congr rfl fun j _ ↦
          waldschmidtDerivation_of_mem_torusPart (torusComponent_mem_torusPart j F)
    _ = _ := by rw [sum_add_distrib, ← map_sum, sum_torusComponent]

/-! ### The stabilizer -/

/-- The directions `u` whose derivative `∂_u` maps `I` into itself. -/
private def stabDirections (I : Ideal 𝔸) : Submodule K (Fin (n + 1) → K) where
  carrier := {u | ∀ x ∈ I, addDeriv u x ∈ I}
  add_mem' := fun hu hv x hx ↦ by
    rw [addDeriv_add, add_apply]
    exact I.add_mem (hu x hx) (hv x hx)
  zero_mem' := fun x _ ↦ by simp [addDeriv]
  smul_mem' := fun c u hu x hx ↦ by
    rw [addDeriv_smul, smul_apply, smul_eq_C_mul]
    exact I.mul_mem_left _ (hu x hx)

private theorem mem_stabDirections {I : Ideal 𝔸} {u : Fin (n + 1) → K} :
    u ∈ stabDirections I ↔ ∀ x ∈ I, addDeriv u x ∈ I :=
  Iff.rfl

/-- A translation maps `I` into itself exactly when its additive part `(u, 1)` and its torus part
`(0, a)` do. -/
private theorem forall_waldschmidtGroupTranslate_mem_iff [CharZero K] {I : Ideal 𝔸}
    {u : Fin (n + 1) → K} {a : K} (ha : a ≠ 0) :
    (∀ x ∈ I, waldschmidtGroupTranslate u a x ∈ I) ↔
      u ∈ stabDirections I ∧ ∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I := by
  classical
  constructor
  · intro h
    have hu : u ∈ stabDirections I := fun x hx ↦ (addDeriv_mem_and_sum_torusComponent_mem ha h hx).1
    refine ⟨hu, fun x hx ↦ ?_⟩
    have := h _ (waldschmidtGroupTranslate_mem_of_addDeriv ((stabDirections I).neg_mem hu) hx)
    rwa [← AlgHom.comp_apply, waldschmidtGroupTranslate_comp, add_neg_cancel, mul_one] at this
  · rintro ⟨hu, ha'⟩ x hx
    have := ha' _ (waldschmidtGroupTranslate_mem_of_addDeriv hu hx)
    rwa [← AlgHom.comp_apply, waldschmidtGroupTranslate_comp, zero_add, mul_one] at this

private theorem waldschmidtGroupTranslate_zero_mul_mem {I : Ideal 𝔸} {a b : K}
    (ha : ∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I)
    (hb : ∀ x ∈ I, waldschmidtGroupTranslate 0 b x ∈ I) {x : 𝔸} (hx : x ∈ I) :
    waldschmidtGroupTranslate 0 (a * b) x ∈ I := by
  have := ha _ (hb x hx)
  rwa [← AlgHom.comp_apply, waldschmidtGroupTranslate_comp, add_zero] at this

private theorem waldschmidtGroupTranslate_zero_pow_mem {I : Ideal 𝔸} {a : K}
    (ha : ∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I) (k : ℕ) {x : 𝔸} (hx : x ∈ I) :
    waldschmidtGroupTranslate 0 (a ^ k) x ∈ I := by
  have := Set.MapsTo.iterate (s := (I : Set 𝔸)) ha k hx
  rwa [iterate_waldschmidtGroupTranslate, smul_zero] at this

/-- The units `a` such that translations by `(0, a)` and `(0, a⁻¹)` map `I` into itself. -/
private def torusStab (I : Ideal 𝔸) : Subgroup Kˣ where
  carrier := {a | (∀ x ∈ I, waldschmidtGroupTranslate 0 (a : K) x ∈ I) ∧
    ∀ x ∈ I, waldschmidtGroupTranslate 0 ((a⁻¹ : Kˣ) : K) x ∈ I}
  mul_mem' := fun ha hb ↦ by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simpa using waldschmidtGroupTranslate_zero_mul_mem ha.1 hb.1 hx
    · simpa [mul_comm] using waldschmidtGroupTranslate_zero_mul_mem ha.2 hb.2 hx
  one_mem' := ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
  inv_mem' := fun ha ↦ ⟨ha.2, by simpa using ha.1⟩

/-- If `I` does not contain the homogeneous components in `Y` of all its elements, the units `a`
with translation by `(0, a)` mapping `I` into itself are the roots of unity of some order `N ≠ 0`.
-/
private theorem exists_ne_zero_forall_waldschmidtGroupTranslate_zero_mem_iff [CharZero K]
    {I : Ideal 𝔸} {F : 𝔸} (hF : F ∈ I) {j₀ : ℕ} (hj₀ : torusComponent j₀ F ∉ I) :
    ∃ N ≠ 0, ∀ a : K, a ≠ 0 →
      ((∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I) ↔ a ^ N = 1) := by
  set M := (optionEquivLeft K _ F).natDegree
  -- every such `a` is an `M!`-th root of unity, so its inverse is a power of it
  have hmem (a : Kˣ) : a ∈ torusStab I ↔ ∀ x ∈ I, waldschmidtGroupTranslate 0 (a : K) x ∈ I := by
    refine ⟨And.left, fun h ↦ ⟨h, fun x hx ↦ ?_⟩⟩
    have hinv : ((a⁻¹ : Kˣ) : K) = (a : K) ^ (M.factorial - 1) := by
      rw [Units.val_inv_eq_inv_val, eq_comm, ← mul_eq_one_iff_eq_inv₀ a.ne_zero, ← pow_succ,
        Nat.sub_add_cancel M.factorial_pos, pow_factorial_eq_one hF hj₀ a.ne_zero h]
    rw [hinv]
    exact waldschmidtGroupTranslate_zero_pow_mem h _ hx
  have hfin : torusStab I ≤ rootsOfUnity M.factorial K := fun a ha ↦ by
    rw [mem_rootsOfUnity', pow_factorial_eq_one hF hj₀ a.ne_zero ha.1]
  have : NeZero M.factorial := ⟨M.factorial_ne_zero⟩
  have : Finite (torusStab I) := Finite.of_injective _ (Subgroup.inclusion_injective hfin)
  refine ⟨Nat.card (torusStab I), Nat.card_pos.ne', fun a ha ↦ ?_⟩
  rw [← Units.val_mk0 ha, ← hmem, ← mem_rootsOfUnity']
  exact SetLike.ext_iff.mp (torusStab I).eq_rootsOfUnity_natCard _

/-- The torus part of the stabilizer of `I` is `μ_N`, with `N = 0` exactly when `I` contains the
homogeneous components in `Y` of its elements. -/
private theorem exists_forall_waldschmidtGroupTranslate_zero_mem_iff [CharZero K] (I : Ideal 𝔸) :
    ∃ N : ℕ, (∀ a : K, a ≠ 0 → ((∀ x ∈ I, waldschmidtGroupTranslate 0 a x ∈ I) ↔ a ^ N = 1)) ∧
      (N = 0 ↔ ∀ F ∈ I, ∀ j, torusComponent j F ∈ I) := by
  by_cases hP : ∀ F ∈ I, ∀ j, torusComponent j F ∈ I
  · exact ⟨0, fun a _ ↦ by simpa using fun x hx ↦ waldschmidtGroupTranslate_zero_mem hP a hx,
      by simpa using hP⟩
  simp only [not_forall] at hP
  obtain ⟨F, hF, j₀, hj₀⟩ := hP
  obtain ⟨N, hN, hTN⟩ := exists_ne_zero_forall_waldschmidtGroupTranslate_zero_mem_iff hF hj₀
  exact ⟨N, hTN, iff_of_false hN fun h ↦ hj₀ (h F hF j₀)⟩

/-- The invariant derivation maps `I` into itself exactly when `∂/∂z₀` does and `I` contains the
homogeneous components in `Y` of its elements. -/
private theorem forall_waldschmidtDerivation_mem_iff [CharZero K] {I : Ideal 𝔸} :
    (∀ x ∈ I, waldschmidtDerivation x ∈ I) ↔
      (∀ x ∈ I, pderiv (some 0) x ∈ I) ∧ ∀ F ∈ I, ∀ j, torusComponent j F ∈ I := by
  constructor
  · intro hD
    have hP : ∀ F ∈ I, ∀ j, torusComponent j F ∈ I :=
      fun F hF j ↦ torusComponent_mem_of_waldschmidtDerivation hD hF j
    refine ⟨fun x hx ↦ ?_, hP⟩
    have h := I.sub_mem (hD x hx) (I.sum_mem fun j (_ : j ∈ range
      ((optionEquivLeft K _ x).natDegree + 1)) ↦ I.smul_of_tower_mem (j : K) (hP x hx j))
    rwa [waldschmidtDerivation_eq_add_sum, add_sub_cancel_right] at h
  · rintro ⟨h0, hP⟩ x hx
    rw [waldschmidtDerivation_eq_add_sum]
    exact I.add_mem (h0 x hx) (I.sum_mem fun j _ ↦ I.smul_of_tower_mem _ (hP x hx j))

/-- **The stabilizer of an ideal in the additive group times the torus.** Over a field `K` of
characteristic zero, let `I` be an ideal of `K[z₀, …, zₙ, Y]`. There are a subspace `U ⊆ Kⁿ⁺¹`
and `N : ℕ` such that, for every point `(u, a)` with `a ≠ 0`,

* translation by `(u, a)` maps `I` into itself exactly when `u ∈ U` and `a ^ N = 1`,
* and then it maps `I` onto itself: `I` is stabilized by `(u, a)` exactly when `u ∈ U` and
  `a ^ N = 1`.

So the stabilizer of `I` is the algebraic subgroup `U × μ_N`, with `μ₀ = 𝔾ₘ`. Moreover the
invariant derivation `D = ∂/∂z₀ + Y ∂/∂Y` maps `I` into itself exactly when `(e₀, 1)` is tangent
to `U × μ_N`, that is `e₀ ∈ U` and `N = 0`. -/
theorem exists_forall_comap_waldschmidtGroupTranslate_eq_iff [CharZero K] (I : Ideal 𝔸) :
    ∃ (U : Submodule K (Fin (n + 1) → K)) (N : ℕ),
      (∀ u a, a ≠ 0 → (I ≤ I.comap (waldschmidtGroupTranslate u a) ↔ u ∈ U ∧ a ^ N = 1)) ∧
      (∀ u a, a ≠ 0 → (I.comap (waldschmidtGroupTranslate u a) = I ↔ u ∈ U ∧ a ^ N = 1)) ∧
      ((∀ x ∈ I, waldschmidtDerivation x ∈ I) ↔ Pi.single 0 1 ∈ U ∧ N = 0) := by
  obtain ⟨N, hTN, hN0⟩ := exists_forall_waldschmidtGroupTranslate_zero_mem_iff I
  have hmaps (u : Fin (n + 1) → K) (a : K) (ha : a ≠ 0) :
      I ≤ I.comap (waldschmidtGroupTranslate u a) ↔ u ∈ stabDirections I ∧ a ^ N = 1 := by
    rw [← hTN a ha, ← forall_waldschmidtGroupTranslate_mem_iff ha]
    exact Iff.rfl
  refine ⟨stabDirections I, N, hmaps, fun u a ha ↦ ?_, ?_⟩
  · rw [← hmaps u a ha]
    refine ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (fun x hx ↦ ?_) h⟩
    -- the inverse translation `(-u, a⁻¹)` also maps `I` into itself
    obtain ⟨hu, haN⟩ := (hmaps u a ha).mp h
    have hinv := (hmaps (-u) a⁻¹ (inv_ne_zero ha)).mpr
      ⟨(stabDirections I).neg_mem hu, by rw [inv_pow, haN, inv_one]⟩
    have h1 : waldschmidtGroupTranslate (-u) a⁻¹ (waldschmidtGroupTranslate u a x) = x := by
      rw [← AlgHom.comp_apply, waldschmidtGroupTranslate_comp, neg_add_cancel,
        inv_mul_cancel₀ ha, waldschmidtGroupTranslate_zero_one, AlgHom.id_apply]
    rw [← h1]
    exact hinv (Ideal.mem_comap.mp hx)
  · rw [hN0, mem_stabDirections, addDeriv_single_zero]
    exact forall_waldschmidtDerivation_mem_iff

end Field

end TauCeti
