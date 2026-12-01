/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Scalar
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The cross-ratio of four points of the projective line in column coordinates

Let `K` be a field. Write the points of the projective line `ℙ K (Fin 2 → K)` in column
coordinates: `x = [1 : x]` for `x : K`, `0 = [1 : 0]` and `∞ = [0 : 1]`, with `GL(2, K)` acting by
left multiplication on columns, so that the upper triangular matrices fix `0`. This file defines
the cross-ratio `Projectivization.crossRatio a b c d : K` of four points of the projective line,
normalized by `crossRatio 0 ∞ 1 x = x`, and proves that it classifies ordered quadruples of
pairwise distinct points up to `GL(2, K)`. These are the coordinates in which configurations of
points of the projective line are sent to symbols of the pre-Bloch group: the five points
`(0, ∞, 1, x, y)` have the cross-ratios `(1 - x) / (1 - y)`, `(1 - x⁻¹) / (1 - y⁻¹)`, `y / x`, `y`
and `x` on the faces obtained by deleting one point, which are the five arguments of the five-term
relation of the pre-Bloch group.

The cross-ratio is the reciprocal of the scalar cross-ratio `OnePoint.crossRatioSphere` of the
corresponding points of `OnePoint K` under Mathlib's identification
`OnePoint.equivProjectivization`, `t ↦ [t : 1]`, `∞ ↦ [1 : 0]`
(`Projectivization.crossRatio_equivProjectivization`). Writing `[u, v] = u₀ v₁ - u₁ v₀` for the
bracket of two columns, it is `crossRatio a b c d = [d, a] [c, b] / ([d, b] [c, a])` on
representatives (`Projectivization.crossRatio_mk`). On quadruples with repeated points its value
is a junk value.

## Main definitions

* `Projectivization.crossRatio a b c d`: the cross-ratio of four points of `ℙ K (Fin 2 → K)`.
* `Projectivization.crossRatioEquiv`: the orbits of `GL(2, K)` on ordered quadruples of pairwise
  distinct points are in bijection with `K ∖ {0, 1}` through the cross-ratio; the inverse sends
  `x` to the orbit of `(0, ∞, 1, x)`.

## Main results

* `Projectivization.crossRatio_mk`: the determinant formula.
* `Projectivization.crossRatio_smul`: invariance under `GL(2, K)`.
* `Projectivization.crossRatio_zero_infty_one`: the normalization `crossRatio 0 ∞ 1 x = x`.
* `Projectivization.crossRatio_swap_first_second`, `Projectivization.crossRatio_swap_third_fourth`:
  exchanging the first two or the last two points inverts the cross-ratio.
* `Projectivization.crossRatio_infty_one`, `Projectivization.crossRatio_zero_one` and
  `Projectivization.crossRatio_zero_infty`: the cross-ratios of the faces of `(0, ∞, 1, x, y)`.
* `Projectivization.smul_eq_mk_crossRatio`: if `g` carries `a`, `b`, `c` to `0`, `∞`, `1`, it
  carries `d` to the point with coordinate `crossRatio a b c d`.
* `Projectivization.crossRatio_eq_crossRatio_iff`: two ordered quadruples of pairwise distinct
  points have the same cross-ratio exactly when an element of `GL(2, K)` carries one to the other.
* `Projectivization.instIsMultiplyPretransitiveGLThree`: `GL(2, K)` acts `3`-transitively on the
  projective line, and `Projectivization.stabilizer_eq_center`: the stabilizer of an ordered
  triple of pairwise distinct points is the centre of `GL(2, K)`.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, proof of Lemma 5.6 (the cross-ratio of four points
  of the projective line and the faces of five points).
-/

public section

open Function Matrix
open scoped LinearAlgebra.Projectivization OnePoint

namespace Projectivization

variable {K : Type*} [Field K] [DecidableEq K]

/-- The cross-ratio of four points of the projective line `ℙ K (Fin 2 → K)`: the reciprocal of the
scalar cross-ratio `OnePoint.crossRatioSphere` of the corresponding points of `OnePoint K`. On
representatives it is `[d, a] [c, b] / ([d, b] [c, a])`, where `[u, v] = u₀ v₁ - u₁ v₀`
(`Projectivization.crossRatio_mk`), and in column coordinates `crossRatio 0 ∞ 1 x = x`
(`Projectivization.crossRatio_zero_infty_one`). On quadruples with repeated points its value is a
junk value. -/
noncomputable def crossRatio (a b c d : ℙ K (Fin 2 → K)) : K :=
  (OnePoint.crossRatioSphere ((OnePoint.equivProjectivization K).symm a)
    ((OnePoint.equivProjectivization K).symm b) ((OnePoint.equivProjectivization K).symm c)
    ((OnePoint.equivProjectivization K).symm d))⁻¹

/-- The cross-ratio of the points corresponding to `a`, `b`, `c`, `d : OnePoint K` is the
reciprocal of `OnePoint.crossRatioSphere a b c d`. -/
@[simp]
theorem crossRatio_equivProjectivization (a b c d : OnePoint K) :
    crossRatio (OnePoint.equivProjectivization K a) (OnePoint.equivProjectivization K b)
        (OnePoint.equivProjectivization K c) (OnePoint.equivProjectivization K d) =
      (OnePoint.crossRatioSphere a b c d)⁻¹ := by
  simp [crossRatio]

/-- Two distinct points of the projective line do not both correspond to `∞`. -/
private theorem not_symm_eq_infty_and {p q : ℙ K (Fin 2 → K)} (h : p ≠ q) :
    ¬((OnePoint.equivProjectivization K).symm p = ∞ ∧
      (OnePoint.equivProjectivization K).symm q = ∞) :=
  fun ⟨hp, hq⟩ ↦ h ((OnePoint.equivProjectivization K).symm.injective (hp.trans hq.symm))

/-- **Determinant formula for the cross-ratio.** For nonzero representatives `v₀`, `v₁`, `v₂`, `v₃`
with `[v₀] ≠ [v₁]` and `[v₂] ≠ [v₃]`, the cross-ratio is `[v₃, v₀] [v₂, v₁] / ([v₃, v₁] [v₂, v₀])`,
where `[u, v]` is the determinant of the matrix with rows `u` and `v`. -/
theorem crossRatio_mk {v₀ v₁ v₂ v₃ : Fin 2 → K} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hv₃ : v₃ ≠ 0) (h01 : mk K v₀ hv₀ ≠ mk K v₁ hv₁) (h23 : mk K v₂ hv₂ ≠ mk K v₃ hv₃) :
    crossRatio (mk K v₀ hv₀) (mk K v₁ hv₁) (mk K v₂ hv₂) (mk K v₃ hv₃) =
      (of ![v₃, v₀]).det * (of ![v₂, v₁]).det / ((of ![v₃, v₁]).det * (of ![v₂, v₀]).det) := by
  have he (p : ℙ K (Fin 2 → K)) :
      p = OnePoint.equivProjectivization K ((OnePoint.equivProjectivization K).symm p) :=
    ((OnePoint.equivProjectivization K).apply_symm_apply p).symm
  rw [crossRatio, OnePoint.crossRatioSphere_eq_det_div (not_symm_eq_infty_and h01)
    (not_symm_eq_infty_and h23) hv₀ hv₁ hv₂ hv₃ (he _) (he _) (he _) (he _), inv_div]
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- **Möbius invariance of the cross-ratio.** Every invertible `2 × 2` matrix preserves
`crossRatio a b c d` whenever `a ≠ b` and `c ≠ d`. -/
@[simp]
theorem crossRatio_smul (g : GL (Fin 2) K) {a b c d : ℙ K (Fin 2 → K)} (hab : a ≠ b)
    (hcd : c ≠ d) : crossRatio (g • a) (g • b) (g • c) (g • d) = crossRatio a b c d := by
  simp only [crossRatio, OnePoint.equivProjectivization_symm_smul]
  rw [OnePoint.crossRatioSphere_gl_smul g ((Equiv.injective _).ne hab)
    ((Equiv.injective _).ne hcd)]

/-- Exchanging the first two points inverts the cross-ratio. -/
theorem crossRatio_swap_first_second (a b c d : ℙ K (Fin 2 → K)) :
    crossRatio b a c d = (crossRatio a b c d)⁻¹ := by
  rw [crossRatio, crossRatio, OnePoint.crossRatioSphere_swap_first_second]

/-- Exchanging the last two points inverts the cross-ratio. -/
theorem crossRatio_swap_third_fourth (a b c d : ℙ K (Fin 2 → K)) :
    crossRatio a b d c = (crossRatio a b c d)⁻¹ := by
  rw [crossRatio, crossRatio, OnePoint.crossRatioSphere_swap_third_fourth]

/-- The cross-ratio is not `1` when `a ≠ b` and `c ≠ d`. -/
theorem crossRatio_ne_one {a b c d : ℙ K (Fin 2 → K)} (hab : a ≠ b) (hcd : c ≠ d) :
    crossRatio a b c d ≠ 1 := by
  rw [crossRatio, ne_eq, inv_eq_one]
  exact OnePoint.crossRatioSphere_ne_one ((Equiv.injective _).ne hab) ((Equiv.injective _).ne hcd)

/-- The cross-ratio of four pairwise distinct points is not `0`. -/
theorem crossRatio_ne_zero_of_injective {s : Fin 4 → ℙ K (Fin 2 → K)} (hs : Injective s) :
    crossRatio (s 0) (s 1) (s 2) (s 3) ≠ 0 :=
  inv_ne_zero (OnePoint.crossRatioSphere_ne_zero_of_injective
    (s := (OnePoint.equivProjectivization K).symm ∘ s) ((Equiv.injective _).comp hs))

/-- The cross-ratio of four pairwise distinct points is neither `0` nor `1`. -/
theorem crossRatio_mem_compl (s : Fin 4 ↪ ℙ K (Fin 2 → K)) :
    crossRatio (s 0) (s 1) (s 2) (s 3) ∈ ({0, 1}ᶜ : Set K) := by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨crossRatio_ne_zero_of_injective s.injective,
    crossRatio_ne_one (s.injective.ne (by decide)) (s.injective.ne (by decide))⟩

/-! ### Column coordinates -/

omit [DecidableEq K] in
/-- The point `[1 : x]` is the point `∞ = [0 : 1]` of the projective line for no `x`. -/
theorem mk_one_ne_mk_zero_one (x : K) :
    mk K ![1, x] (by simp) ≠ mk K ![0, 1] (by simp) := by
  simp [mk_eq_mk_iff_det_eq_zero, det_fin_two]

omit [DecidableEq K] in
/-- Two points `[1 : x]` and `[1 : y]` of the projective line coincide exactly when `x = y`. -/
theorem mk_one_eq_mk_one_iff {x y : K} :
    mk K ![1, x] (by simp) = mk K ![1, y] (by simp) ↔ x = y := by
  simp [mk_eq_mk_iff_det_eq_zero, det_fin_two, sub_eq_zero, eq_comm]

omit [DecidableEq K] in
/-- Every point of the projective line other than `∞ = [0 : 1]` is `[1 : y]` for some `y`. -/
theorem exists_eq_mk_one_of_ne {p : ℙ K (Fin 2 → K)} (hp : p ≠ mk K ![0, 1] (by simp)) :
    ∃ y : K, p = mk K ![1, y] (by simp) := by
  classical
  obtain ⟨z, rfl⟩ := (OnePoint.equivProjectivization K).surjective p
  induction z using OnePoint.rec with
  | infty => exact ⟨0, by simp⟩
  | coe t =>
    have ht : t ≠ 0 := by
      rintro rfl
      simp at hp
    refine ⟨t⁻¹, ?_⟩
    rw [OnePoint.equivProjectivization_apply_coe, mk_eq_mk_iff_det_eq_zero]
    simp [det_fin_two, ht]

/-- **Normalization of the cross-ratio**: in column coordinates `crossRatio 0 ∞ 1 x = x`, where
`0 = [1 : 0]`, `∞ = [0 : 1]`, `1 = [1 : 1]` and `x = [1 : x]`. -/
@[simp]
theorem crossRatio_zero_infty_one (x : K) :
    crossRatio (mk K ![1, 0] (by simp)) (mk K ![0, 1] (by simp)) (mk K ![1, 1] (by simp))
      (mk K ![1, x] (by simp)) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [crossRatio]
  · simp [crossRatio, hx]

/-- The face `(∞, 1, x, y)` of `(0, ∞, 1, x, y)` has cross-ratio `(1 - x) / (1 - y)`. -/
theorem crossRatio_infty_one {x y : K} (hxy : x ≠ y) :
    crossRatio (mk K ![0, 1] (by simp)) (mk K ![1, 1] (by simp)) (mk K ![1, x] (by simp))
      (mk K ![1, y] (by simp)) = (1 - x) / (1 - y) := by
  rw [crossRatio_mk _ _ _ _ (mk_one_ne_mk_zero_one 1).symm (mk_one_eq_mk_one_iff.not.mpr hxy)]
  simp [det_fin_two]

/-- The face `(0, 1, x, y)` of `(0, ∞, 1, x, y)` has cross-ratio `(1 - x⁻¹) / (1 - y⁻¹)`. -/
theorem crossRatio_zero_one {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    crossRatio (mk K ![1, 0] (by simp)) (mk K ![1, 1] (by simp)) (mk K ![1, x] (by simp))
      (mk K ![1, y] (by simp)) = (1 - x⁻¹) / (1 - y⁻¹) := by
  simp [crossRatio, hx, hy]

/-- The face `(0, ∞, x, y)` of `(0, ∞, 1, x, y)` has cross-ratio `y / x`. -/
theorem crossRatio_zero_infty (x y : K) :
    crossRatio (mk K ![1, 0] (by simp)) (mk K ![0, 1] (by simp)) (mk K ![1, x] (by simp))
      (mk K ![1, y] (by simp)) = y / x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [crossRatio]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [crossRatio]
  simp only [crossRatio, OnePoint.equivProjectivization_symm_apply_mk]
  simp [hx, hy, div_eq_mul_inv, mul_comm]

/-! ### Transitivity and the classification of quadruples -/

omit [DecidableEq K] in
/-- **`GL(2, K)` carries three pairwise distinct points to `0`, `∞`, `1`.** -/
theorem exists_smul_eq_zero_infty_one {a b c : ℙ K (Fin 2 → K)} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ g : GL (Fin 2) K, g • a = mk K ![1, 0] (by simp) ∧ g • b = mk K ![0, 1] (by simp) ∧
      g • c = mk K ![1, 1] (by simp) := by
  classical
  set e := OnePoint.equivProjectivization K
  -- Carry `0`, `1`, `∞` of `OnePoint K` to the points corresponding to `b`, `c`, `a`.
  obtain ⟨h, h0, h1, hinf⟩ := OnePoint.exists_smul_zero_one_infty_eq
    (e.symm.injective.ne hbc) (e.symm.injective.ne hab.symm) (e.symm.injective.ne hac.symm)
  have key (p : ℙ K (Fin 2 → K)) (z : OnePoint K) (hz : h • z = e.symm p) : h⁻¹ • p = e z := by
    rw [← e.apply_symm_apply (h⁻¹ • p), OnePoint.equivProjectivization_symm_smul, ← hz,
      inv_smul_smul]
  exact ⟨h⁻¹, by simpa [e] using key a ∞ hinf, by simpa [e] using key b _ h0,
    by simpa [e] using key c _ h1⟩

/-- **The cross-ratio is the coordinate of the fourth point** once the first three are moved to
`0`, `∞`, `1`: if `g • a = 0`, `g • b = ∞` and `g • c = 1` in column coordinates, then `g` carries
every `d` other than `b` and `c` to `[1 : crossRatio a b c d]`. -/
theorem smul_eq_mk_crossRatio {g : GL (Fin 2) K} {a b c d : ℙ K (Fin 2 → K)}
    (ha : g • a = mk K ![1, 0] (by simp)) (hb : g • b = mk K ![0, 1] (by simp))
    (hc : g • c = mk K ![1, 1] (by simp)) (hdb : d ≠ b) (hdc : d ≠ c) :
    g • d = mk K ![1, crossRatio a b c d] (by simp) := by
  have hab : a ≠ b := by
    rintro rfl
    exact mk_one_ne_mk_zero_one 0 (ha.symm.trans hb)
  obtain ⟨y, hy⟩ := exists_eq_mk_one_of_ne
    (p := g • d) (by rw [← hb]; exact (MulAction.injective g).ne hdb)
  have hcr : crossRatio a b c d = y := by
    rw [← crossRatio_smul g hab hdc.symm, ha, hb, hc, hy, crossRatio_zero_infty_one]
  simp [hy, hcr]

/-- **The cross-ratio classifies ordered quadruples of pairwise distinct points up to
`GL(2, K)`**: two quadruples have the same cross-ratio exactly when an invertible matrix carries one
to the other. -/
theorem crossRatio_eq_crossRatio_iff (s t : Fin 4 ↪ ℙ K (Fin 2 → K)) :
    crossRatio (s 0) (s 1) (s 2) (s 3) = crossRatio (t 0) (t 1) (t 2) (t 3) ↔
      ∃ g : GL (Fin 2) K, g • s = t := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨g, hg0, hg1, hg2⟩ := exists_smul_eq_zero_infty_one
      (s.injective.ne (by decide : (0 : Fin 4) ≠ 1))
      (s.injective.ne (by decide : (0 : Fin 4) ≠ 2)) (s.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    obtain ⟨k, hk0, hk1, hk2⟩ := exists_smul_eq_zero_infty_one
      (t.injective.ne (by decide : (0 : Fin 4) ≠ 1))
      (t.injective.ne (by decide : (0 : Fin 4) ≠ 2)) (t.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    have hg3 := smul_eq_mk_crossRatio hg0 hg1 hg2 (s.injective.ne (by decide : (3 : Fin 4) ≠ 1))
      (s.injective.ne (by decide : (3 : Fin 4) ≠ 2))
    have hk3 := smul_eq_mk_crossRatio hk0 hk1 hk2 (t.injective.ne (by decide : (3 : Fin 4) ≠ 1))
      (t.injective.ne (by decide : (3 : Fin 4) ≠ 2))
    -- Both quadruples are carried to `0`, `∞`, `1` and the point of their common cross-ratio.
    refine ⟨k⁻¹ * g, Embedding.ext fun i ↦ ?_⟩
    rw [smul_apply, mul_smul, inv_smul_eq_iff]
    fin_cases i
    · exact hg0.trans hk0.symm
    · exact hg1.trans hk1.symm
    · exact hg2.trans hk2.symm
    · simp [hg3, hk3, h]
  · rintro ⟨g, rfl⟩
    simp only [smul_apply]
    exact (crossRatio_smul g (s.injective.ne (by decide : (0 : Fin 4) ≠ 1))
      (s.injective.ne (by decide : (2 : Fin 4) ≠ 3))).symm

omit [DecidableEq K] in
/-- **`GL(2, K)` acts `3`-transitively on the projective line**: any ordered triple of pairwise
distinct points is carried to any other by an invertible matrix. -/
instance instIsMultiplyPretransitiveGLThree :
    MulAction.IsMultiplyPretransitive (GL (Fin 2) K) (ℙ K (Fin 2 → K)) 3 where
  exists_smul_eq a b := by
    -- Both triples are carried to `(0, ∞, 1)`.
    obtain ⟨g, ha⟩ := exists_smul_eq_zero_infty_one
      (a.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (a.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (a.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    obtain ⟨h, hb⟩ := exists_smul_eq_zero_infty_one
      (b.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (b.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (b.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    refine ⟨h⁻¹ * g, Embedding.ext fun i ↦ ?_⟩
    rw [smul_apply, mul_smul, inv_smul_eq_iff]
    fin_cases i
    · exact ha.1.trans hb.1.symm
    · exact ha.2.1.trans hb.2.1.symm
    · exact ha.2.2.trans hb.2.2.symm

omit [DecidableEq K] in
/-- **The stabilizer of three distinct points is the centre**: an invertible matrix fixes an
ordered triple of pairwise distinct points of the projective line exactly when it is scalar. -/
theorem stabilizer_eq_center (p : Fin 3 ↪ ℙ K (Fin 2 → K)) :
    MulAction.stabilizer (GL (Fin 2) K) p = Subgroup.center (GL (Fin 2) K) := by
  classical
  set e := OnePoint.equivProjectivization K
  ext g
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨h, h0, h1, h2⟩ := exists_smul_eq_zero_infty_one
      (p.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (p.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (p.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    -- The conjugate `h * g * h⁻¹` fixes `0`, `∞`, `1`, so it is central, and hence equal to `g`.
    have hfix (z : OnePoint K) (i : Fin 3) (hz : h • p i = e z) : (h * g * h⁻¹) • z = z := by
      apply e.injective
      rw [OnePoint.equivProjectivization_smul, ← hz, mul_smul, mul_smul, inv_smul_smul,
        ← smul_apply, hg]
    have hc := TauCeti.mem_center_of_smul_zero_one_infty_eq_self (hfix _ 1 (by simpa [e] using h1))
      (hfix _ 2 (by simpa [e] using h2)) (hfix _ 0 (by simpa [e] using h0))
    have hconj : h * g * h⁻¹ = g := by
      have := Subgroup.mem_center_iff.mp hc h⁻¹
      apply mul_right_cancel (b := h⁻¹)
      rw [← this]
      group
    rwa [hconj] at hc
  · rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hg
    obtain ⟨u, rfl⟩ := hg
    refine Embedding.ext fun i ↦ ?_
    rw [smul_apply, ← e.apply_symm_apply (p i), ← OnePoint.equivProjectivization_smul,
      TauCeti.scalar_smul_onePoint_eq_self]

omit [DecidableEq K] in
/-- The points `0`, `∞`, `1`, `x` of the projective line are pairwise distinct when `x` is neither
`0` nor `1`. -/
private theorem injective_zeroInftyOne {x : K} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    Injective ![mk K ![1, 0] (by simp), mk K ![0, 1] (by simp), mk K ![1, 1] (by simp),
      mk K ![1, x] (by simp)] := by
  have h (y : K) : mk K ![0, 1] (by simp) ≠ mk K ![1, y] (by simp) :=
    (mk_one_ne_mk_zero_one y).symm
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert hij; simp [mk_one_eq_mk_one_iff, mk_one_ne_mk_zero_one, h, hx₀, hx₁,
        hx₀.symm, hx₁.symm])

/-- The ordered quadruple `(0, ∞, 1, x)` of the projective line in column coordinates, for `x`
other than `0` and `1`. -/
def zeroInftyOneEmbedding (x : ({0, 1}ᶜ : Set K)) : Fin 4 ↪ ℙ K (Fin 2 → K) :=
  ⟨![mk K ![1, 0] (by simp), mk K ![0, 1] (by simp), mk K ![1, 1] (by simp),
    mk K ![1, (x : K)] (by simp)],
    injective_zeroInftyOne (fun h ↦ x.property (by simp [h]))
      (fun h ↦ x.property (by simp [h]))⟩

omit [DecidableEq K] in
/-- The entries of the quadruple `(0, ∞, 1, x)`. -/
@[simp]
theorem zeroInftyOneEmbedding_apply (x : ({0, 1}ᶜ : Set K)) (i : Fin 4) :
    zeroInftyOneEmbedding x i = ![mk K ![1, 0] (by simp), mk K ![0, 1] (by simp),
      mk K ![1, 1] (by simp), mk K ![1, (x : K)] (by simp)] i :=
  (rfl)

/-- **The orbits of ordered quadruples of distinct points.** The cross-ratio identifies the orbits
of `GL(2, K)` on ordered quadruples of pairwise distinct points of the projective line with the
elements of `K` other than `0` and `1`; the inverse sends `x` to the orbit of `(0, ∞, 1, x)`. -/
noncomputable def crossRatioEquiv :
    MulAction.orbitRel.Quotient (GL (Fin 2) K) (Fin 4 ↪ ℙ K (Fin 2 → K)) ≃ ({0, 1}ᶜ : Set K) where
  toFun := Quotient.lift (fun s ↦ ⟨crossRatio (s 0) (s 1) (s 2) (s 3), crossRatio_mem_compl s⟩)
    fun s t hst ↦ Subtype.ext ((crossRatio_eq_crossRatio_iff t s).mpr
      (MulAction.mem_orbit_iff.mp hst)).symm
  invFun x := Quotient.mk'' (zeroInftyOneEmbedding x)
  left_inv q := by
    induction q using Quotient.inductionOn' with | h s =>
    refine Quotient.sound' (MulAction.mem_orbit_iff.mpr ((crossRatio_eq_crossRatio_iff s _).mp ?_))
    simp
  right_inv x := Subtype.ext (by simp)

/-- The orbit of an ordered quadruple of distinct points corresponds to its cross-ratio. -/
@[simp]
theorem coe_crossRatioEquiv_mk (s : Fin 4 ↪ ℙ K (Fin 2 → K)) :
    (crossRatioEquiv (Quotient.mk'' s : MulAction.orbitRel.Quotient (GL (Fin 2) K) _) : K) =
      crossRatio (s 0) (s 1) (s 2) (s 3) :=
  (rfl)

/-- An element `x` other than `0` and `1` corresponds to the orbit of `(0, ∞, 1, x)`. -/
@[simp]
theorem crossRatioEquiv_symm_apply (x : ({0, 1}ᶜ : Set K)) :
    (crossRatioEquiv (K := K)).symm x = Quotient.mk'' (zeroInftyOneEmbedding x) :=
  (rfl)

end Projectivization
