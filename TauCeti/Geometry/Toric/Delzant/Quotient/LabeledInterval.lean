/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import TauCeti.Geometry.Toric.Delzant.Quotient.Basic
public import TauCeti.Geometry.Toric.WeightedCircle.Basic

import TauCeti.Geometry.Toric.Delzant.Isotropy

/-!
# The Delzant quotient of a labeled interval is a weighted projective line

Let `a > 0` and let `m 0, m 1` be positive integer labels on the two endpoints of the interval
`[0, a]`, presented in the integral lattice `ℤ ⊂ ℝ` by the normals `1, -1` with support constants
`0, -a`. Lerman and Tolman realize a labeled polytope by Delzant's construction applied to the
*labeled* presentation, whose normals and support constants are multiplied by the labels:
here the normals `m 0, -m 1` and the support constants `0, -m 1 a`. This cuts out the same
interval (`TauCeti.Toric.facetPolyhedron_nsmul`), but the construction now takes place in `ℂ²`
with coordinates `z_j = q_j + i p_j`, under the torus `(ℝ / 2πℤ)²` acting by
`z_j ↦ exp(-i θ_j) z_j`. This file identifies the resulting quotient
(`TauCeti.Toric.DelzantQuotient`) with the weighted ellipsoid quotient of
`TauCeti.Geometry.Toric.WeightedCircle.Basic`, and through it with the complex projective line.

* **The kernel torus.** An angle `θ` lies in the kernel of
  `(ℝ / 2πℤ)² → ℝ / 2πℤ`, `θ ↦ m 0 θ₀ - m 1 θ₁`, exactly when `m 0 • θ₀ = m 1 • θ₁`
  (`TauCeti.Toric.mem_ker_facetTorusHom_labeledInterval_iff`). For coprime labels these are exactly
  the angles `(m 1 • v, m 0 • v)`
  (`TauCeti.Toric.mem_ker_facetTorusHom_labeledInterval_iff_exists`): the kernel torus is the
  circle acting on `ℂ²` with the weights `m 1` and `m 0`.
* **The level is a weighted ellipsoid.** The level of the moment map of the kernel torus is
  `m 1 |z₀|² + m 0 |z₁|² = 2 m 0 m 1 a` (`TauCeti.Toric.mem_delzantLevel_labeledInterval_iff`),
  and the complex coordinates identify it with the ellipsoid
  `TauCeti.Toric.weightedEllipsoid (m 1) (m 0) (m 0 * m 1 * a)`
  (`TauCeti.Toric.labeledIntervalLevelHomeomorph`). The kernel element `(m 1 • v, m 0 • v)` acts
  there as the weighted rotation by `exp(-i v)`
  (`TauCeti.Toric.labeledIntervalLevelHomeomorph_vadd`).
* **The quotient.** For coprime labels, two points of the level have the same class exactly when
  their complex coordinates lie in one orbit of the weighted circle
  (`TauCeti.Toric.DelzantQuotient.mk_eq_mk_iff_exists_smul_labeledIntervalLevelHomeomorph`).
  So the Delzant quotient of the labeled interval is homeomorphic to the weighted ellipsoid
  quotient (`TauCeti.Toric.DelzantQuotient.labeledIntervalOrbitHomeomorph`), and for positive
  labels and `a > 0` to the complex projective line, by `[z] ↦ [z₀ ^ m 0 : z₁ ^ m 1]`
  (`TauCeti.Toric.DelzantQuotient.labeledIntervalHomeomorph`).
* **The moment map.** The reduced moment map sends the class of `z` to the point
  `|z₀|² / (2 m 0)` of `[0, a]`
  (`TauCeti.Toric.DelzantQuotient.reducedMomentMap_labeledInterval_mk_apply_one`). Under the
  homeomorphism with the projective line, the endpoint `0` is the image of `[0 : 1]` and the
  endpoint `a` the image of `[1 : 0]`, and of no other point
  (`DelzantQuotient.reducedMomentMap_labeledIntervalHomeomorph_symm_apply_one_eq_zero_iff`,
  `DelzantQuotient.reducedMomentMap_labeledIntervalHomeomorph_symm_apply_one_eq_iff`, in the
  namespace `TauCeti.Toric`).
* **Isotropy.** The kernel torus does not act freely on the level. For positive labels, a nonzero
  point of the level whose coordinate `z_j` vanishes has a stabilizer of order `m j` in the kernel
  torus (`TauCeti.Toric.natCard_stabilizer_ker_facetTorusHom_labeledInterval`, the facet case of
  `TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton`); for
  `m j = 0` this stabilizer is infinite, and its `Nat.card` is `0`. For `a > 0` these are the
  points over the endpoints of the interval. This is the order `m j` of the structure
  group that Lerman–Tolman attach to the endpoint with label `m j`, computed combinatorially by
  `TauCeti.Toric.card_quotient_labeledActiveLattice_interval_of_eq_zero` and
  `TauCeti.Toric.card_quotient_labeledActiveLattice_interval_of_eq`. Over the interior of the
  interval both coordinates are nonzero, and there, for coprime labels, the weighted circle acts
  freely (`TauCeti.Toric.stabilizer_weightedEllipsoid_eq_bot`).

Thus, for coprime positive labels and `a > 0`, the topological space underlying the toric orbifold
of the labeled interval is a sphere, with two cone points whose isotropy has the orders of the
labels. The homeomorphism with `ℂP¹` is only topological: for labels other than `1` the quotient is
not the smooth manifold `ℂP¹`, and its orbifold structure is the one of the slice charts in
`TauCeti.Geometry.Toric.WeightedCircle.Slice`.

## Main results

* `TauCeti.Toric.mem_ker_facetTorusHom_labeledInterval_iff_exists`: for coprime labels the kernel
  torus is the weighted circle.
* `TauCeti.Toric.labeledIntervalLevelHomeomorph`: the level is the weighted ellipsoid.
* `TauCeti.Toric.DelzantQuotient.labeledIntervalOrbitHomeomorph`: the Delzant quotient of the
  labeled interval is the weighted ellipsoid quotient.
* `TauCeti.Toric.DelzantQuotient.labeledIntervalHomeomorph`: it is homeomorphic to `ℂP¹`.
* `TauCeti.Toric.natCard_stabilizer_ker_facetTorusHom_labeledInterval`: the isotropy over the
  endpoints has the orders of the labels.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008 (the
  construction of a toric orbifold from a labeled polytope, and weighted projective spaces).
-/

public section

noncomputable section

open Complex (I)
open Real
open scoped LinearAlgebra.Projectivization

namespace TauCeti.Toric

variable {a : ℝ} {m : Fin 2 → ℕ}

/-! ### The kernel torus and the level -/

/-- **The kernel torus of the labeled interval.** An angle `θ ∈ (ℝ / 2πℤ)²` lies in the kernel
torus of the interval `[0, a]` with labels `m 0, m 1` exactly when `m 0 • θ₀ = m 1 • θ₁`. -/
theorem mem_ker_facetTorusHom_labeledInterval_iff {θ : Fin 2 → AddCircle (2 * π)} :
    θ ∈ (facetTorusHom (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j) (2 * π)).ker ↔
      m 0 • θ 0 = m 1 • θ 1 := by
  choose t ht using fun j ↦ QuotientAddGroup.mk_surjective (θ j)
  obtain rfl : (fun j ↦ (t j : AddCircle (2 * π))) = θ := funext ht
  rw [← sub_eq_zero]
  simp only [AddMonoidHom.mem_ker, facetTorusHom_coe, QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.mem_range, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub]
  simp [AddSubgroup.mem_zmultiples_iff, Fintype.linearCombination_apply, Fin.sum_univ_two, mul_comm,
    sub_eq_add_neg]

/-- **The kernel torus of a labeled interval with coprime labels is the weighted circle**: the
angles `(m 1 • v, m 0 • v)` for `v ∈ ℝ / 2πℤ`. -/
theorem mem_ker_facetTorusHom_labeledInterval_iff_exists (hm : (m 0).Coprime (m 1))
    {θ : Fin 2 → AddCircle (2 * π)} :
    θ ∈ (facetTorusHom (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j) (2 * π)).ker ↔
      ∃ v, θ = ![m 1 • v, m 0 • v] := by
  rw [mem_ker_facetTorusHom_labeledInterval_iff, nsmul_eq_nsmul_iff_of_coprime' hm]
  refine exists_congr fun v ↦ ⟨fun ⟨h₀, h₁⟩ ↦ ?_, fun h ↦ ⟨by simp [h], by simp [h]⟩⟩
  ext j
  fin_cases j <;> simp [h₀, h₁]

/-- If the labels `m 0, m 1` are not both zero and `m 0` is zero, then `m 1` is not. -/
private theorem natCast_ne_zero_of_eq_zero (hm : m ≠ 0) (h₀ : m 0 = 0) : (m 1 : ℝ) ≠ 0 := by
  exact_mod_cast fun h₁ ↦ hm (funext fun j ↦ by fin_cases j <;> assumption)

/-- **The level of the labeled interval is a weighted ellipsoid.** For labels `m 0, m 1`, not both
zero, a point `z = q + i p` of `ℂ²` lies on the level of the moment map of the kernel torus of the
labeled interval `[0, a]` exactly when `m 1 |z₀|² + m 0 |z₁|² = 2 m 0 m 1 a`. -/
theorem mem_delzantLevel_labeledInterval_iff (hm : m ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    x ∈ delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
        (fun j ↦ m j * ![0, -a] j) ↔
      m 1 * (x.1 0 ^ 2 + x.2 0 ^ 2) + m 0 * (x.1 1 ^ 2 + x.2 1 ^ 2) = 2 * (m 0 * m 1 * a) := by
  constructor
  · -- The vector `(m 1, m 0)` spans the relation `m 1 • m 0 - m 0 • m 1 = 0` between the normals.
    intro h
    have hker : (![(m 1 : ℝ), m 0] : Fin 2 → ℝ) ∈ LinearMap.ker (Fintype.linearCombination ℝ
        fun j ↦ Int.castAddHom ℝ (m j • ![(1 : ℤ), -1] j)) := by
      simp [Fintype.linearCombination_apply, Fin.sum_univ_two, mul_comm]
    have := mem_delzantLevel.1 h _ hker
    simp only [delzantMomentMap_apply, Fin.sum_univ_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_neg] at this
    linear_combination 2 * this
  · -- The moment value is the point `|z₀|² / (2 m 0)` of the interval, or, if `m 0 = 0`, the
    -- point `a - |z₁|² / (2 m 1)`.
    intro h
    by_cases h₀ : m 0 = 0
    · have h₁ := natCast_ne_zero_of_eq_zero hm h₀
      rw [h₀, Nat.cast_zero, zero_mul, add_zero, zero_mul, zero_mul, mul_zero,
        mul_eq_zero, or_iff_right h₁] at h
      refine mem_delzantLevel_of_forall_eq
        (y := (a - (x.1 1 ^ 2 + x.2 1 ^ 2) / (2 * m 1)) • ContinuousLinearMap.id ℝ ℝ) fun j ↦ ?_
      fin_cases j
      · simp [h₀, h]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg,
          Int.nsmul_eq_mul, mul_one, Int.coe_castAddHom, Int.cast_neg, Int.cast_natCast,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        field_simp
        ring
    · have h₀' : (m 0 : ℝ) ≠ 0 := by exact_mod_cast h₀
      refine mem_delzantLevel_of_forall_eq
        (y := ((x.1 0 ^ 2 + x.2 0 ^ 2) / (2 * m 0)) • ContinuousLinearMap.id ℝ ℝ) fun j ↦ ?_
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, mul_zero, add_zero, Int.nsmul_eq_mul,
          mul_one, Int.coe_castAddHom, Int.cast_natCast, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg,
          Int.nsmul_eq_mul, mul_one, Int.coe_castAddHom, Int.cast_neg, Int.cast_natCast,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        field_simp
        linear_combination h

/-- **The level of the labeled interval in complex coordinates.** For labels `m 0, m 1`, not both
zero, the complex coordinates `(q₀ + i p₀, q₁ + i p₁)` identify the level of the labeled interval
`[0, a]` with the weighted ellipsoid `m 1 |z₀|² + m 0 |z₁|² = 2 m 0 m 1 a`. -/
def labeledIntervalLevelHomeomorph (hm : m ≠ 0) :
    delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
        (fun j ↦ m j * ![0, -a] j) ≃ₜ weightedEllipsoid (m 1) (m 0) (m 0 * m 1 * a) :=
  ((complexEuclideanEquivRealProd (Fin 2)).symm.trans
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℂ).trans
        (ContinuousLinearEquiv.finTwoArrow ℝ ℂ))).toHomeomorph.subtype fun x ↦ by
    rw [mem_delzantLevel_labeledInterval_iff hm, mem_weightedEllipsoid]
    simp [Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The homeomorphism `labeledIntervalLevelHomeomorph` sends `(q, p)` to the complex coordinates
`(q₀ + i p₀, q₁ + i p₁)`. -/
@[simp]
theorem coe_labeledIntervalLevelHomeomorph_apply (hm : m ≠ 0)
    (x : delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)) :
    (labeledIntervalLevelHomeomorph hm x : ℂ × ℂ) =
      ((x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).1 0 +
          (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).2 0 * I,
        (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).1 1 +
          (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).2 1 * I) := by
  simp [labeledIntervalLevelHomeomorph]

/-- The inverse of `labeledIntervalLevelHomeomorph` sends complex coordinates `(z₀, z₁)` to their
real parts `q` and imaginary parts `p`. -/
@[simp]
theorem coe_labeledIntervalLevelHomeomorph_symm_apply (hm : m ≠ 0)
    (z : weightedEllipsoid (m 1) (m 0) (m 0 * m 1 * a)) :
    ((labeledIntervalLevelHomeomorph hm).symm z :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      (!₂[(z : ℂ × ℂ).1.re, (z : ℂ × ℂ).2.re], !₂[(z : ℂ × ℂ).1.im, (z : ℂ × ℂ).2.im]) := by
  ext j <;> fin_cases j <;> simp [labeledIntervalLevelHomeomorph]

/-- **The kernel torus acts by weighted rotations.** In the complex coordinates of the level, the
element `(m 1 • v, m 0 • v)` of the kernel torus of the labeled interval acts as the rotation by
`exp(-i v)` with the weights `m 1, m 0`, `(z₀, z₁) ↦ (exp(-i v) ^ m 1 z₀, exp(-i v) ^ m 0 z₁)`. -/
theorem labeledIntervalLevelHomeomorph_vadd (hm : m ≠ 0) (v : AddCircle (2 * π))
    (x : delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)) :
    labeledIntervalLevelHomeomorph hm (![m 1 • v, m 0 • v] +ᵥ x) =
      AddCircle.toCircle (-v) • labeledIntervalLevelHomeomorph hm x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective v
  have hθ : (![m 1 • (s : AddCircle (2 * π)), m 0 • (s : AddCircle (2 * π))]) =
      fun j ↦ ((![(m 1 : ℝ) * s, m 0 * s] j : ℝ) : AddCircle (2 * π)) := by
    ext j
    fin_cases j <;> simp [← nsmul_eq_mul]
  have hu : (AddCircle.toCircle (-(s : AddCircle (2 * π))) : ℂ) = Complex.exp (-s * I) := by
    rw [← AddCircle.coe_neg, AddCircle.toCircle_apply_mk]
    simp [pi_ne_zero, Complex.exp_neg]
  -- The rotation by the angle `n s` is the `n`-th power of the rotation by `s`.
  have hpow (n : ℕ) :
      (Real.cos (-(n * s)) + Real.sin (-(n * s)) * I : ℂ) = Complex.exp (-s * I) ^ n := by
    rw [← Complex.exp_natCast_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    push_cast
    ring_nf
  apply Subtype.ext
  simp only [coe_smul_weightedEllipsoid, coe_labeledIntervalLevelHomeomorph_apply,
    coe_vadd_delzantLevel, hθ, torusRotation_coe]
  refine Prod.ext ?_ ?_
  · simp only [weightedRotation_fst, hu]
    rw [← complexEuclideanEquivRealProd_symm_apply,
      complexEuclideanEquivRealProd_symm_weightRotation_apply,
      complexEuclideanEquivRealProd_symm_apply]
    simp only [Pi.neg_apply, Matrix.cons_val_zero, hpow]
  · simp only [weightedRotation_snd, hu]
    rw [← complexEuclideanEquivRealProd_symm_apply,
      complexEuclideanEquivRealProd_symm_weightRotation_apply,
      complexEuclideanEquivRealProd_symm_apply]
    simp only [Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hpow]

/-! ### The quotient -/

/-- Coprime labels `m 0, m 1` are not both zero, as `TauCeti.Toric.labeledIntervalLevelHomeomorph`
requires. -/
theorem ne_zero_of_coprime (hm : (m 0).Coprime (m 1)) : m ≠ 0 := by
  rintro rfl
  simp at hm

namespace DelzantQuotient

/-- **Orbits of the kernel torus of the labeled interval.** For coprime labels, two points of the
level have the same class in the Delzant quotient exactly when their complex coordinates lie in
one orbit of the weighted circle. -/
theorem mk_eq_mk_iff_exists_smul_labeledIntervalLevelHomeomorph (hm : (m 0).Coprime (m 1))
    {x y : delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)} :
    mk x = mk y ↔ ∃ u : Circle, u • labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm) y =
      labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm) x := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨v, rfl⟩ := (mem_ker_facetTorusHom_labeledInterval_iff_exists hm).1 hθ
    exact ⟨_, (labeledIntervalLevelHomeomorph_vadd _ v y).symm⟩
  · -- The circle element `exp(i s)` is the action of the kernel element `(m 1 • (-s), m 0 • (-s))`.
    rintro ⟨u, hu⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    refine ⟨![m 1 • (-s : AddCircle (2 * π)), m 0 • (-s : AddCircle (2 * π))],
      (mem_ker_facetTorusHom_labeledInterval_iff_exists hm).2 ⟨_, rfl⟩,
      (labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm)).injective ?_⟩
    rw [labeledIntervalLevelHomeomorph_vadd, ← hu, neg_neg, AddCircle.toCircle_apply_mk,
      div_self (by positivity), one_mul]

/-- **The Delzant quotient of a labeled interval is a weighted ellipsoid quotient.** For coprime
labels `m 0, m 1`, the complex coordinates induce a homeomorphism from the Delzant quotient of the
labeled interval `[0, a]` onto the quotient of the ellipsoid `m 1 |z₀|² + m 0 |z₁|² = 2 m 0 m 1 a`
by the circle acting with the weights `m 1, m 0`. -/
def labeledIntervalOrbitHomeomorph (hm : (m 0).Coprime (m 1)) :
    DelzantQuotient (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
        (fun j ↦ m j * ![0, -a] j) ≃ₜ
      MulAction.orbitRel.Quotient Circle (weightedEllipsoid (m 1) (m 0) (m 0 * m 1 * a)) where
  toFun := lift
    (fun x ↦ Quotient.mk _ (labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm) x))
    fun θ hθ x ↦ Quotient.sound <| MulAction.orbitRel_apply.2 <| MulAction.mem_orbit_iff.2 <|
      (mk_eq_mk_iff_exists_smul_labeledIntervalLevelHomeomorph hm).1 (mk_vadd_of_mem_ker hθ x)
  invFun := Quotient.lift
    (fun z ↦ mk ((labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm)).symm z))
    fun z w h ↦ by
      obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      refine (mk_eq_mk_iff_exists_smul_labeledIntervalLevelHomeomorph hm).2 ⟨u, ?_⟩
      simpa using hu
  left_inv q := by
    induction q using DelzantQuotient.inductionOn with | h x =>
    simp [lift_mk]
  right_inv q := by
    induction q using Quotient.inductionOn with | h z =>
    simp [lift_mk]
  continuous_toFun := continuous_lift _ (continuous_quot_mk.comp
    (labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm)).continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_mk.comp
    (labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm)).symm.continuous)

/-- The homeomorphism `labeledIntervalOrbitHomeomorph` sends the class of a point of the level to
the orbit of its complex coordinates. -/
@[simp]
theorem labeledIntervalOrbitHomeomorph_mk (hm : (m 0).Coprime (m 1))
    (x : delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)) :
    labeledIntervalOrbitHomeomorph hm (mk x) =
      Quotient.mk _ (labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm) x) := by
  simp [labeledIntervalOrbitHomeomorph, lift_mk]

/-- The inverse of `labeledIntervalOrbitHomeomorph` sends the orbit of a point of the ellipsoid to
the class of the point of the level with these complex coordinates. -/
@[simp]
theorem labeledIntervalOrbitHomeomorph_symm_mk (hm : (m 0).Coprime (m 1))
    (z : weightedEllipsoid (m 1) (m 0) (m 0 * m 1 * a)) :
    (labeledIntervalOrbitHomeomorph hm).symm (Quotient.mk _ z) =
      mk ((labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm)).symm z) := by
  simp [labeledIntervalOrbitHomeomorph]

/-- **The Delzant quotient of a labeled interval is a topological sphere.** For `a > 0` and
coprime positive labels `m 0, m 1`, the map `[z] ↦ [z₀ ^ m 0 : z₁ ^ m 1]` is a homeomorphism from
the Delzant quotient of the labeled interval `[0, a]` onto the complex projective line. -/
def labeledIntervalHomeomorph (hm : (m 0).Coprime (m 1)) (h₀ : 0 < m 0) (h₁ : 0 < m 1)
    (ha : 0 < a) :
    DelzantQuotient (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
        (fun j ↦ m j * ![0, -a] j) ≃ₜ ℙ ℂ (Fin 2 → ℂ) :=
  (labeledIntervalOrbitHomeomorph hm).trans
    (weightedOrbitHomeomorph h₁ h₀ hm.symm (by positivity))

/-- The homeomorphism `labeledIntervalHomeomorph` sends the class of `z` to the line
`[z₀ ^ m 0 : z₁ ^ m 1]` (`TauCeti.Toric.weightedHopf_def`). -/
@[simp]
theorem labeledIntervalHomeomorph_mk (hm : (m 0).Coprime (m 1)) (h₀ : 0 < m 0) (h₁ : 0 < m 1)
    (ha : 0 < a) (x : delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)) :
    labeledIntervalHomeomorph hm h₀ h₁ ha (mk x) =
      weightedHopf (by positivity)
        (labeledIntervalLevelHomeomorph (ne_zero_of_coprime hm) x) := by
  simp [labeledIntervalHomeomorph]

end DelzantQuotient

/-! ### The reduced moment map -/

/-- For labels `m 0, m 1`, not both zero, the real normals `m 0, -m 1` of the labeled interval
span `ℝ`, so that its Delzant quotient carries the reduced moment map
`TauCeti.Toric.DelzantQuotient.reducedMomentMap`. -/
theorem surjective_linearCombination_labeledInterval (hm : m ≠ 0) :
    Function.Surjective (Fintype.linearCombination ℝ
      fun j ↦ Int.castAddHom ℝ (m j • ![(1 : ℤ), -1] j)) := by
  intro v
  by_cases h₀ : m 0 = 0
  · have h₁ := natCast_ne_zero_of_eq_zero hm h₀
    refine ⟨![0, -v / m 1], ?_⟩
    simp only [Int.nsmul_eq_mul, Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast,
      Fintype.linearCombination_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
      zero_mul, zero_add]
    field_simp
  · refine ⟨![v / m 0, 0], ?_⟩
    simp only [Int.nsmul_eq_mul, Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast,
      Fintype.linearCombination_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
      zero_mul, neg_zero, add_zero]
    field_simp

namespace DelzantQuotient

variable {hβ : Function.Surjective (Fintype.linearCombination ℝ
  fun j ↦ Int.castAddHom ℝ (m j • ![(1 : ℤ), -1] j))}

/-- **The moment map of the labeled interval.** For `m 0 ≠ 0`, the reduced moment map sends the
class of `z = q + i p` to the point `|z₀|² / (2 m 0)` of the interval `[0, a]`. -/
theorem reducedMomentMap_labeledInterval_mk_apply_one (h₀ : m 0 ≠ 0)
    (x : delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)) :
    reducedMomentMap hβ (mk x) 1 =
      ((x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).1 0 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).2 0 ^ 2) / (2 * m 0) := by
  have h := reducedMomentMap_mk_apply hβ x 0
  have hm₀ : reducedMomentMap hβ (mk x) (m 0 : ℝ) = m 0 * reducedMomentMap hβ (mk x) 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [Matrix.cons_val_zero, nsmul_eq_mul, mul_one, mul_zero, add_zero, Int.coe_castAddHom,
    Int.cast_natCast, hm₀] at h
  rw [eq_div_iff (by positivity)]
  linear_combination 2 * h

/-- **The endpoint `0` is the pole `[0 : 1]`.** For `a > 0` and coprime positive labels, the
reduced moment map of the labeled interval `[0, a]` takes the value `0` exactly at the point of
the Delzant quotient corresponding to `[0 : 1] ∈ ℂP¹`. -/
theorem reducedMomentMap_labeledIntervalHomeomorph_symm_apply_one_eq_zero_iff
    (hm : (m 0).Coprime (m 1)) (h₀ : 0 < m 0) (h₁ : 0 < m 1) (ha : 0 < a)
    (p : ℙ ℂ (Fin 2 → ℂ)) :
    reducedMomentMap hβ ((labeledIntervalHomeomorph hm h₀ h₁ ha).symm p) 1 = 0 ↔
      p = Projectivization.mk ℂ ![0, 1] (by simp) := by
  obtain ⟨q, rfl⟩ := (labeledIntervalHomeomorph hm h₀ h₁ ha).surjective p
  induction q using DelzantQuotient.inductionOn with | h x =>
  rw [Homeomorph.symm_apply_apply, labeledIntervalHomeomorph_mk,
    weightedHopf_eq_mk_iff_fst_eq_zero h₀, reducedMomentMap_labeledInterval_mk_apply_one h₀.ne']
  simp [← Complex.normSq_eq_zero, Complex.normSq_add_mul_I, h₀.ne']

/-- **The endpoint `a` is the pole `[1 : 0]`.** For `a > 0` and coprime positive labels, the
reduced moment map of the labeled interval `[0, a]` takes the value `a` exactly at the point of
the Delzant quotient corresponding to `[1 : 0] ∈ ℂP¹`. -/
theorem reducedMomentMap_labeledIntervalHomeomorph_symm_apply_one_eq_iff
    (hm : (m 0).Coprime (m 1)) (h₀ : 0 < m 0) (h₁ : 0 < m 1) (ha : 0 < a)
    (p : ℙ ℂ (Fin 2 → ℂ)) :
    reducedMomentMap hβ ((labeledIntervalHomeomorph hm h₀ h₁ ha).symm p) 1 = a ↔
      p = Projectivization.mk ℂ ![1, 0] (by simp) := by
  obtain ⟨q, rfl⟩ := (labeledIntervalHomeomorph hm h₀ h₁ ha).surjective p
  induction q using DelzantQuotient.inductionOn with | h x =>
  have hx := mem_weightedEllipsoid.1
    (labeledIntervalLevelHomeomorph (a := a) (ne_zero_of_coprime hm) x).property
  rw [Homeomorph.symm_apply_apply, labeledIntervalHomeomorph_mk,
    weightedHopf_eq_mk_iff_snd_eq_zero h₁, reducedMomentMap_labeledInterval_mk_apply_one h₀.ne',
    ← Complex.normSq_eq_zero]
  simp only [coe_labeledIntervalLevelHomeomorph_apply, Complex.normSq_add_mul_I, Complex.sq_norm]
    at hx ⊢
  have h₀' : (0 : ℝ) < m 0 := by exact_mod_cast h₀
  have h₁' : (0 : ℝ) < m 1 := by exact_mod_cast h₁
  -- On the ellipsoid `m 1 |z₀|² + m 0 |z₁|² = 2 m 0 m 1 a`, `|z₀|² = 2 m 0 a` exactly when
  -- `z₁ = 0`.
  rw [div_eq_iff (by positivity)]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h] at hx
    nlinarith

end DelzantQuotient

/-! ### Isotropy over the endpoints -/

/-- For a zero label `m j`, every angle supported on `j` lies in the kernel torus of the labeled
interval and fixes a point of the level whose coordinate `z_j` vanishes, so the stabilizer of this
point in the kernel torus is infinite. -/
private theorem infinite_stabilizer_ker_facetTorusHom_labeledInterval {j : Fin 2} (hmj : m j = 0)
    {x : delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)}
    (hj : (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).1 j = 0 ∧
      (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).2 j = 0) :
    Infinite (AddAction.stabilizer
      (facetTorusHom (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j) (2 * π)).ker x) :=
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  Infinite.of_injective
    (fun t ↦ ⟨⟨Pi.single j t, mem_ker_facetTorusHom_labeledInterval_iff.2 <| by
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        all_goals simp [hmj]⟩,
      Subtype.ext <| (torusRotation_apply_eq_self_iff _ _).2 fun l hl ↦ by
        obtain rfl | hlj := eq_or_ne l j
        · simp [hj.1, hj.2] at hl
        · exact Pi.single_eq_of_ne hlj _⟩)
    fun s t h ↦ by simpa using congrArg (fun θ ↦ θ.val.val j) h

/-- **The isotropy of the labeled interval over its endpoints.** For positive labels `m 0, m 1`,
a nonzero point of the level of the labeled interval whose coordinate `z_j` vanishes has a
stabilizer of order `m j` in the kernel torus: the point lies over the facet `j` alone, so this is
`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton`. For
`a > 0` the points with `z₀ = 0` lie over the endpoint `0` of the interval and those with `z₁ = 0`
over the endpoint `a`. The statement holds for any labels: if `m j = 0`, the stabilizer contains
every angle supported on `j`, so it is infinite and its `Nat.card` is `0`. -/
theorem natCard_stabilizer_ker_facetTorusHom_labeledInterval (j : Fin 2)
    {x : delzantLevel (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j)
      (fun j ↦ m j * ![0, -a] j)}
    (hx : (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hj : (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).1 j = 0 ∧
      (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).2 j = 0) :
    Nat.card (AddAction.stabilizer
        (facetTorusHom (Int.castAddHom ℝ) (fun j ↦ m j • ![(1 : ℤ), -1] j) (2 * π)).ker x) =
      m j := by
  -- The other coordinate `z_k` of `x` is nonzero.
  obtain ⟨k, hjk, hk⟩ : ∃ k, j ≠ k ∧
      ((x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).1 k ≠ 0 ∨
        (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)).2 k ≠ 0) := by
    by_contra! h
    refine hx (Prod.ext (PiLp.ext fun l ↦ ?_) (PiLp.ext fun l ↦ ?_)) <;>
      obtain rfl | hl := eq_or_ne j l
    exacts [hj.1, (h l hl).1, hj.2, (h l hl).2]
  have hl (l : Fin 2) : l = j ∨ l = k := by omega
  obtain ⟨y, hy⟩ := mem_delzantLevel_iff.1 x.property
  by_cases hmj : m j = 0
  · have := infinite_stabilizer_ker_facetTorusHom_labeledInterval hmj hj
    rw [hmj]
    exact Nat.card_eq_zero_of_infinite
  -- If `m k = 0`, the level forces `z_k = 0` as well.
  have hmk : m k ≠ 0 := by
    rintro hmk
    have := hy k
    simp only [hmk, zero_smul, map_zero, Nat.cast_zero, zero_mul, add_zero] at this
    rcases hk with hk | hk
    · nlinarith [sq_pos_of_ne_zero hk, sq_nonneg (x.val.2 k)]
    · nlinarith [sq_pos_of_ne_zero hk, sq_nonneg (x.val.1 k)]
  have hm (l : Fin 2) : m l ≠ 0 := by
    obtain rfl | rfl := hl l <;> assumption
  -- The point `x` lies over the facet `j` alone, whose normal `±1` is a basis of `ℤ`.
  have hA : activeSet (facetPairing (Int.castAddHom ℝ) ![1, -1]) ![0, -a] y = {j} := by
    rw [← activeSet_nsmul hm, activeSet_eq_of_forall_eq hy]
    ext l
    obtain rfl | rfl := hl l
    · simpa using hj
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hjk.symm, iff_false, not_and_or]
      exact hk
  have hu (l : Fin 2) : IsUnit (![(1 : ℤ), -1] l) := by
    fin_cases l <;> simp
  have hs : ∃ b : Module.Basis ({j} : Set (Fin 2)) ℤ ℤ, ∀ l, b l = ![(1 : ℤ), -1] l :=
    ⟨(Module.Basis.singleton _ ℤ).isUnitSMul (w := fun l ↦ ![(1 : ℤ), -1] l) fun l ↦ hu l,
      fun l ↦ by simp [Module.Basis.isUnitSMul_apply]⟩
  rw [← natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton
    isIntegralLattice_castAddHom hm hy hA.subset hs hA]
  -- The stabilizer of `x` in the kernel torus is its isotropy group, the intersection of the
  -- kernel torus with the stabilizer of `x` in the whole torus.
  exact Nat.card_congr
    { toFun θ := ⟨θ, θ.val.property, θ.property⟩
      invFun θ := ⟨⟨θ, θ.property.1⟩, θ.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end TauCeti.Toric
