/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousLocalization
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Homogeneous coordinates and evaluation on standard projective charts

For a commutative semiring `K` and a finite type `ι`, the symmetric algebra `Sym_K (ι → K)` has
coordinates `X_i` given by the standard basis vectors. A vector `v : ι → K` gives the evaluation
`X_i ↦ v i`. Rescaling `v` by `c` multiplies the value of a degree-`n` form by `cⁿ`.

When the coordinates generate the unit ideal, evaluation sends the irrelevant ideal to the
unit ideal. For example, over `ℤ` the vector `(2, 3)` satisfies this condition even though
neither coordinate is a unit.

Over a commutative ring `K`, evaluation extends to the standard chart `D₊(X_k)` of
`Proj (Sym_K (ι → K))` when `v k` is a unit. It sends `X_i / X_k` to `v i / v k`. Every
`K`-valued point of this chart arises in this way from a vector with `v k = 1`.

## Main declarations

* `TauCeti.projCoord`: the homogeneous coordinate `X_i`.
* `TauCeti.projEval`: evaluation of homogeneous polynomials at a coordinate vector.
* `TauCeti.projChartEval`: evaluation of the standard chart `D₊(X_k)` at a coordinate vector
  `v` with `v k` a unit.
* `AlgHom.fun_apply_awayMk_projCoord_ne_zero`: the values of the coordinates `X_j / X_k` under an
  algebra homomorphism from the chart `D₊(X_k)` to a nontrivial algebra do not all vanish.
* `TauCeti.exists_eq_projChartEval`: every `K`-algebra homomorphism on the chart `D₊(X_k)` is a
  chart evaluation.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization TauCeti.SymmetricAlgebra

universe u v

namespace TauCeti

variable {ι : Type v}

section Coordinates

variable {K : Type u} [CommSemiring K] [DecidableEq ι]

variable (K) in
/-- The homogeneous coordinate `X_i` in `Sym_K (ι → K)`, the image of `Pi.single i 1`. -/
noncomputable def projCoord (i : ι) : _root_.SymmetricAlgebra K (ι → K) :=
  _root_.SymmetricAlgebra.ι K (ι → K) (Pi.single i 1)

/-- The homogeneous coordinate `X_i` is the image of the coordinate vector supported at `i`. -/
theorem projCoord_def (i : ι) :
    projCoord K i = _root_.SymmetricAlgebra.ι K (ι → K) (Pi.single i 1) :=
  (rfl)

/-- The homogeneous coordinate `X_i` has degree one. -/
theorem projCoord_mem (i : ι) : projCoord K i ∈ homogeneousSubmodule K (ι → K) 1 := by
  rw [projCoord_def]
  exact ι_mem_homogeneousSubmodule K (ι → K) _

end Coordinates

section Evaluation

variable {K : Type u} [CommSemiring K] [Fintype ι]

/-- Evaluation of homogeneous polynomials at the coordinate vector `v`: the `K`-algebra map
`Sym_K (ι → K) → K` sending `X_i` to `v i`. -/
noncomputable def projEval (v : ι → K) : _root_.SymmetricAlgebra K (ι → K) →ₐ[K] K :=
  _root_.SymmetricAlgebra.lift (Fintype.linearCombination K v)

/-- The evaluation at `v` is the symmetric algebra lift of the linear form `m ↦ ∑ i, m i * v i`.
-/
theorem projEval_eq_lift (v : ι → K) :
    projEval v = _root_.SymmetricAlgebra.lift (Fintype.linearCombination K v) :=
  (rfl)

/-- The evaluation at `v` sends the linear form `m` to `∑ i, m i * v i`. -/
@[simp]
theorem projEval_ι (v : ι → K) (m : ι → K) :
    projEval v (_root_.SymmetricAlgebra.ι K (ι → K) m) = ∑ i, m i * v i := by
  simp [projEval_eq_lift, Fintype.linearCombination_apply]

/-- The evaluation at `v` sends the homogeneous coordinate `X_i` to `v i`. -/
@[simp]
theorem projEval_projCoord [DecidableEq ι] (v : ι → K) (i : ι) :
    projEval v (projCoord K i) = v i := by
  simp [projCoord_def, projEval_eq_lift]

/-- Rescaling the coordinates by `c` multiplies the value of a homogeneous polynomial of degree
`n` by `cⁿ`. -/
theorem projEval_smul_of_mem (c : K) (v : ι → K) {n : ℕ} {s : _root_.SymmetricAlgebra K (ι → K)}
    (hs : s ∈ homogeneousSubmodule K (ι → K) n) :
    projEval (c • v) s = c ^ n * projEval v s := by
  have h : Fintype.linearCombination K (c • v) = c • Fintype.linearCombination K v := by
    simpa only [Fintype.bilinearCombination_apply] using
      map_smul (Fintype.bilinearCombination K K) c v
  rw [projEval_eq_lift, projEval_eq_lift, h,
    lift_smul_of_mem_homogeneousSubmodule K (ι → K) _ c hs, smul_eq_mul]

/-- Evaluation at a vector whose coordinates generate the unit ideal sends the irrelevant ideal
to the unit ideal. -/
theorem map_irrelevant_projEval_eq_top {v : ι → K} (hv : Ideal.span (Set.range v) = ⊤) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule K (ι → K))).toIdeal.map
      (projEval v : _root_.SymmetricAlgebra K (ι → K) →+* K) = ⊤ := by
  classical
  refine top_unique (hv.ge.trans (Ideal.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  rw [← projEval_projCoord v i]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (projCoord_mem i))

end Evaluation

/-- A nonzero coordinate vector over a semifield, followed by any semiring homomorphism,
sends the irrelevant ideal to the unit ideal. -/
theorem map_irrelevant_comp_projEval_eq_top {K : Type u} [Semifield K] [Fintype ι]
    {R : Type*} [Semiring R] (g : K →+* R) {v : ι → K} (hv : v ≠ 0) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule K (ι → K))).toIdeal.map
      (g.comp (projEval v : _root_.SymmetricAlgebra K (ι → K) →+* K)) = ⊤ := by
  rw [← Ideal.map_map, map_irrelevant_projEval_eq_top (span_range_eq_top_of_ne_zero hv),
    Ideal.map_top]

variable {K : Type (max u v)} [CommRing K] [DecidableEq ι] in
/-- The standard chart `D₊(X_k)` of `Proj (Sym_K (ι → K))` lies over `Spec K`. -/
theorem awayι_projCoord_projToSpec (k : ι) :
    Proj.awayι (homogeneousSubmodule K (ι → K)) (projCoord K k) (projCoord_mem k) one_pos ≫
        projToSpec K (ι → K) =
      Spec.algebraMap K (Away (homogeneousSubmodule K (ι → K)) (projCoord K k)) := by
  rw [awayι_projToSpec, ← algebraMap_eq_comp]

/-- The values of the coordinates `X_j / X_k` of the standard chart `D₊(X_k)` under an algebra
homomorphism to a nontrivial algebra do not all vanish: that of `X_k / X_k` is `1`. -/
theorem _root_.AlgHom.fun_apply_awayMk_projCoord_ne_zero {K : Type u} [CommRing K] [DecidableEq ι]
    {R : Type*} [Semiring R] [Algebra K R] [Nontrivial R] {k : ι}
    (α : Away (homogeneousSubmodule K (ι → K)) (projCoord K k) →ₐ[K] R) :
    (fun j ↦ α (Away.mk _ (projCoord_mem k) 1 (projCoord K j)
      (by simpa using projCoord_mem j))) ≠ 0 :=
  Function.ne_iff.2 ⟨k, by simp [Away.mk_self]⟩

section Charts

variable {K : Type u} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- The evaluation `X_i / X_k ↦ v i / v k` of the standard chart `D₊(X_k)` at a coordinate
vector `v` with `v k` a unit. -/
noncomputable def projChartEval (v : ι → K) {k : ι} (hk : IsUnit (v k)) :
    Away (homogeneousSubmodule K (ι → K)) (projCoord K k) →ₐ[K] K :=
  { Away.lift (homogeneousSubmodule K (ι → K)) (projEval v : _ →+* K)
      (f := projCoord K k) (by simpa using hk) with
    commutes' r := by
      -- The chart gets its scalars through the degree-zero part of the symmetric algebra.
      rw [algebraMap_eq_comp, RingHom.comp_apply, ← HomogeneousLocalization.algebraMap_eq]
      exact (Away.lift_algebraMap (𝒜 := homogeneousSubmodule K (ι → K)) _ _ _).trans
        ((projEval v).commutes r) }

/-- The chart evaluation is `Away.lift` of the evaluation at `v`. -/
theorem projChartEval_toRingHom (v : ι → K) {k : ι} (hk : IsUnit (v k)) :
    (projChartEval v hk).toRingHom = Away.lift (homogeneousSubmodule K (ι → K))
      (projEval v : _ →+* K) (f := projCoord K k) (by simpa using hk) :=
  (rfl)

/-- The chart evaluation sends the fraction `a / X_kⁿ` to `a(v) / (v k)ⁿ`. -/
@[simp]
theorem projChartEval_awayMk (v : ι → K) {k : ι} (hk : IsUnit (v k)) {n : ℕ}
    {a : _root_.SymmetricAlgebra K (ι → K)} (ha : a ∈ homogeneousSubmodule K (ι → K) (n • 1)) :
    projChartEval v hk (Away.mk _ (projCoord_mem k) n a ha) =
      projEval v a * Ring.inverse (v k ^ n) := by
  rw [← AlgHom.coe_toRingHom, ← AlgHom.toRingHom_eq_coe, projChartEval_toRingHom, Away.lift_mk]
  simp [← Ring.inverse_unit]

/-- Every `K`-algebra homomorphism `α` on the standard chart `D₊(X_k)` is the chart evaluation at
a coordinate vector whose `k`-th coordinate is `1`. -/
theorem exists_eq_projChartEval (k : ι)
    (α : Away (homogeneousSubmodule K (ι → K)) (projCoord K k) →ₐ[K] K) :
    ∃ (v : ι → K) (hk : v k = 1), α = projChartEval v (by simp [hk]) := by
  -- By `projCoord_def`, the chart is at a linear generator, as required by `chartFunctional`.
  let β : Away (homogeneousSubmodule K (ι → K))
      (_root_.SymmetricAlgebra.ι K (ι → K) (Pi.single k 1)) →ₐ[K] K := α
  let w := β.chartFunctional
  have hw : projEval (fun i ↦ w (Pi.single i 1)) = _root_.SymmetricAlgebra.lift w := by
    rw [projEval_eq_lift]
    exact congrArg _ ((Pi.basisFun K ι).ext fun i ↦ by simp)
  have hk1 : w (Pi.single k 1) = 1 := β.chartFunctional_self
  refine ⟨fun i ↦ w (Pi.single i 1), hk1, ?_⟩
  refine Away.algHom_ext (projCoord_mem k) fun n a ha ↦ ?_
  rw [projChartEval_awayMk, hk1, one_pow, Ring.inverse_one, mul_one, hw]
  exact β.apply_awayMk_eq_lift_chartFunctional (by simpa using ha)

end Charts

end TauCeti
