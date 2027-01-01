/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Scalar
public import TauCeti.LinearAlgebra.Projectivization.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.MultipleTransitivity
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
* `Projectivization.crossRatio_mapProjective`: a field embedding applied to the homogeneous
  coordinates of the four points is applied to their cross-ratio.
* `Projectivization.crossRatio_mk_one`: the cross-ratio of four finite points in column
  coordinates.
* `Projectivization.crossRatio_zero_infty_one`: the normalization `crossRatio 0 ∞ 1 x = x`.
* `Projectivization.crossRatio_swap_first_second`, `Projectivization.crossRatio_swap_third_fourth`:
  exchanging the first two or the last two points inverts the cross-ratio.
* `Projectivization.crossRatio_infty_one`, `Projectivization.crossRatio_zero_one` and
  `Projectivization.crossRatio_zero_infty`: the cross-ratios of the faces of `(0, ∞, 1, x, y)`.
* `Projectivization.smul_eq_mk_crossRatio`: if `g` carries `a`, `b`, `c` to `0`, `∞`, `1`, it
  carries every `d` other than `b` and `c` to the point with coordinate `crossRatio a b c d`.
* `Projectivization.crossRatio_eq_crossRatio_iff`: two ordered quadruples of pairwise distinct
  points have the same cross-ratio exactly when an element of `GL(2, K)` carries one to the other.
* `Projectivization.crossRatio_eq_zero_or_eq_one`: when `a = b`, `a = c`, `b = c` or `c = d`, the
  cross-ratio is `0` or `1`.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, proof of Lemma 5.6 (the cross-ratio of four points
  of the projective line and the faces of five points).
-/

public section

open Function Matrix
open scoped LinearAlgebra.Projectivization OnePoint

namespace Projectivization

variable {K : Type*} [Field K]

/-- The cross-ratio of four points of the projective line `ℙ K (Fin 2 → K)`: the reciprocal of the
scalar cross-ratio `OnePoint.crossRatioSphere` of the corresponding points of `OnePoint K`. On
representatives it is `[d, a] [c, b] / ([d, b] [c, a])`, where `[u, v] = u₀ v₁ - u₁ v₀`
(`Projectivization.crossRatio_mk`), and in column coordinates `crossRatio 0 ∞ 1 x = x`
(`Projectivization.crossRatio_zero_infty_one`). On quadruples with repeated points its value is a
junk value. The decidable equality that `OnePoint.equivProjectivization` needs is supplied
classically, since the value does not depend on it (`Projectivization.crossRatio_def`). -/
noncomputable def crossRatio (a b c d : ℙ K (Fin 2 → K)) : K :=
  open scoped Classical in
  (OnePoint.crossRatioSphere ((OnePoint.equivProjectivization K).symm a)
    ((OnePoint.equivProjectivization K).symm b) ((OnePoint.equivProjectivization K).symm c)
    ((OnePoint.equivProjectivization K).symm d))⁻¹

/-- The cross-ratio is the reciprocal of `OnePoint.crossRatioSphere` of the corresponding points
of `OnePoint K`, for every decidable equality on `K`. -/
theorem crossRatio_def [DecidableEq K] (a b c d : ℙ K (Fin 2 → K)) :
    crossRatio a b c d =
      (OnePoint.crossRatioSphere ((OnePoint.equivProjectivization K).symm a)
        ((OnePoint.equivProjectivization K).symm b) ((OnePoint.equivProjectivization K).symm c)
        ((OnePoint.equivProjectivization K).symm d))⁻¹ := by
  rw [crossRatio]
  congr!

/-- The cross-ratio of the points corresponding to `a`, `b`, `c`, `d : OnePoint K` is the
reciprocal of `OnePoint.crossRatioSphere a b c d`. -/
@[simp]
theorem crossRatio_equivProjectivization [DecidableEq K] (a b c d : OnePoint K) :
    crossRatio (OnePoint.equivProjectivization K a) (OnePoint.equivProjectivization K b)
        (OnePoint.equivProjectivization K c) (OnePoint.equivProjectivization K d) =
      (OnePoint.crossRatioSphere a b c d)⁻¹ := by
  simp [crossRatio_def]

/-- Two distinct points of the projective line do not both correspond to `∞`. -/
private theorem not_symm_eq_infty_and [DecidableEq K] {p q : ℙ K (Fin 2 → K)} (h : p ≠ q) :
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
  classical
  have he (p : ℙ K (Fin 2 → K)) :
      p = OnePoint.equivProjectivization K ((OnePoint.equivProjectivization K).symm p) :=
    ((OnePoint.equivProjectivization K).apply_symm_apply p).symm
  rw [crossRatio_def, OnePoint.crossRatioSphere_eq_det_div (not_symm_eq_infty_and h01)
    (not_symm_eq_infty_and h23) hv₀ hv₁ hv₂ hv₃ (he _) (he _) (he _) (he _), inv_div]
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- **Möbius invariance of the cross-ratio.** Every invertible `2 × 2` matrix preserves
`crossRatio a b c d` whenever `a ≠ b` and `c ≠ d`. -/
@[simp]
theorem crossRatio_smul (g : GL (Fin 2) K) {a b c d : ℙ K (Fin 2 → K)} (hab : a ≠ b)
    (hcd : c ≠ d) : crossRatio (g • a) (g • b) (g • c) (g • d) = crossRatio a b c d := by
  classical
  simp only [crossRatio_def, OnePoint.equivProjectivization_symm_smul]
  rw [OnePoint.crossRatioSphere_gl_smul g ((Equiv.injective _).ne hab)
    ((Equiv.injective _).ne hcd)]

/-- Exchanging the first two points inverts the cross-ratio. -/
theorem crossRatio_swap_first_second (a b c d : ℙ K (Fin 2 → K)) :
    crossRatio b a c d = (crossRatio a b c d)⁻¹ := by
  classical
  rw [crossRatio_def, crossRatio_def, OnePoint.crossRatioSphere_swap_first_second]

/-- Exchanging the last two points inverts the cross-ratio. -/
theorem crossRatio_swap_third_fourth (a b c d : ℙ K (Fin 2 → K)) :
    crossRatio a b d c = (crossRatio a b c d)⁻¹ := by
  classical
  rw [crossRatio_def, crossRatio_def, OnePoint.crossRatioSphere_swap_third_fourth]

/-- Swapping the two points within each pair preserves the cross-ratio. -/
theorem crossRatio_swap_within_pairs (a b c d : ℙ K (Fin 2 → K)) :
    crossRatio b a d c = crossRatio a b c d := by
  classical
  rw [crossRatio_def, crossRatio_def, OnePoint.crossRatioSphere_swap_within_pairs]

/-- Exchanging the two pairs of points preserves the cross-ratio. -/
theorem crossRatio_swap_pairs (a b c d : ℙ K (Fin 2 → K)) :
    crossRatio c d a b = crossRatio a b c d := by
  classical
  rw [crossRatio_def, crossRatio_def, OnePoint.crossRatioSphere_swap_pairs]

/-- The cross-ratio is not `1` when `a ≠ b` and `c ≠ d`. -/
theorem crossRatio_ne_one {a b c d : ℙ K (Fin 2 → K)} (hab : a ≠ b) (hcd : c ≠ d) :
    crossRatio a b c d ≠ 1 := by
  classical
  rw [crossRatio_def, ne_eq, inv_eq_one]
  exact OnePoint.crossRatioSphere_ne_one ((Equiv.injective _).ne hab) ((Equiv.injective _).ne hcd)

/-- The cross-ratio of four pairwise distinct points is not `0`. -/
theorem crossRatio_ne_zero_of_injective {s : Fin 4 → ℙ K (Fin 2 → K)} (hs : Injective s) :
    crossRatio (s 0) (s 1) (s 2) (s 3) ≠ 0 := by
  classical
  rw [crossRatio_def]
  exact inv_ne_zero (OnePoint.crossRatioSphere_ne_zero_of_injective
    (s := (OnePoint.equivProjectivization K).symm ∘ s) ((Equiv.injective _).comp hs))

/-- When `a = b`, `a = c`, `b = c` or `c = d`, the cross-ratio is `0` or `1`. -/
theorem crossRatio_eq_zero_or_eq_one {a b c d : ℙ K (Fin 2 → K)}
    (h : a = b ∨ a = c ∨ b = c ∨ c = d) : crossRatio a b c d = 0 ∨ crossRatio a b c d = 1 := by
  classical
  rw [crossRatio_def, inv_eq_zero, inv_eq_one, OnePoint.crossRatioSphere_eq_zero_iff,
    OnePoint.crossRatioSphere_eq_one_iff]
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
  tauto

/-- The cross-ratio of four pairwise distinct points is neither `0` nor `1`. -/
theorem crossRatio_mem_compl (s : Fin 4 ↪ ℙ K (Fin 2 → K)) :
    crossRatio (s 0) (s 1) (s 2) (s 3) ∈ ({0, 1}ᶜ : Set K) := by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨crossRatio_ne_zero_of_injective s.injective,
    crossRatio_ne_one (s.injective.ne (by decide)) (s.injective.ne (by decide))⟩

/-- **Change of field for the cross-ratio.** Applying a field embedding `f` to the homogeneous
coordinates of four points applies `f` to their cross-ratio. -/
@[simp]
theorem crossRatio_mapProjective {L : Type*} [Field L] (f : K →+* L) (a b c d : ℙ K (Fin 2 → K)) :
    crossRatio (f.mapProjective a) (f.mapProjective b) (f.mapProjective c) (f.mapProjective d) =
      f (crossRatio a b c d) := by
  classical
  induction a using Projectivization.ind with | h v₀ hv₀ =>
  induction b using Projectivization.ind with | h v₁ hv₁ =>
  induction c using Projectivization.ind with | h v₂ hv₂ =>
  induction d using Projectivization.ind with | h v₃ hv₃ =>
  -- each point is `∞` or finite, the same for the point and its image, and `crossRatioSphere` is
  -- given in each of the sixteen cases by a rational formula or the junk value `0`
  simp only [RingHom.mapProjective_mk, crossRatio_def, OnePoint.equivProjectivization_symm_apply_mk,
    Function.comp_apply, map_eq_zero]
  split_ifs <;> simp [TauCeti.crossRatio_def]

/-! ### Column coordinates -/

/-- **Normalization of the cross-ratio**: in column coordinates `crossRatio 0 ∞ 1 x = x`, where
`0 = [1 : 0]`, `∞ = [0 : 1]`, `1 = [1 : 1]` and `x = [1 : x]`. -/
@[simp]
theorem crossRatio_zero_infty_one (x : K) :
    crossRatio (mk K ![1, 0] (by simp)) (mk K ![0, 1] (by simp)) (mk K ![1, 1] (by simp))
      (mk K ![1, x] (by simp)) = x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [crossRatio_def]
  · simp [crossRatio_def, hx]

/-- In column coordinates, the cross-ratio of four finite points `[1 : a]`, `[1 : b]`, `[1 : c]`,
`[1 : d]` with `a ≠ b` and `c ≠ d` is `(a - d) (b - c) / ((b - d) (a - c))`. -/
theorem crossRatio_mk_one {a b c d : K} (hab : a ≠ b) (hcd : c ≠ d) :
    crossRatio (mk K ![1, a] (by simp)) (mk K ![1, b] (by simp)) (mk K ![1, c] (by simp))
      (mk K ![1, d] (by simp)) = (a - d) * (b - c) / ((b - d) * (a - c)) := by
  rw [crossRatio_mk _ _ _ _ (mk_one_eq_mk_one_iff.not.mpr hab)
    (mk_one_eq_mk_one_iff.not.mpr hcd)]
  simp [det_fin_two]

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
  classical
  simp [crossRatio_def, hx, hy]

/-- The face `(0, ∞, x, y)` of `(0, ∞, 1, x, y)` has cross-ratio `y / x`. -/
theorem crossRatio_zero_infty (x y : K) :
    crossRatio (mk K ![1, 0] (by simp)) (mk K ![0, 1] (by simp)) (mk K ![1, x] (by simp))
      (mk K ![1, y] (by simp)) = y / x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [crossRatio_def]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [crossRatio_def]
  simp only [crossRatio_def, OnePoint.equivProjectivization_symm_apply_mk]
  simp [hx, hy, div_eq_mul_inv, mul_comm]

/-! ### The classification of quadruples -/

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
  · -- By `3`-transitivity some `g` carries the first three points of `s` to those of `t`.
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GL (Fin 2) K) (Fin.castSuccEmb.trans s)
      (Fin.castSuccEmb.trans t)
    have hg0 : g • s 0 = t 0 := by simpa using DFunLike.congr_fun hg 0
    have hg1 : g • s 1 = t 1 := by simpa using DFunLike.congr_fun hg 1
    have hg2 : g • s 2 = t 2 := by simpa using DFunLike.congr_fun hg 2
    -- If `k` carries `t 0`, `t 1`, `t 2` to `0`, `∞`, `1`, then `k` and `k * g` carry `t 3` and
    -- `s 3` to the points with the common cross-ratio as coordinate.
    obtain ⟨k, hk0, hk1, hk2⟩ := exists_smul_eq_zero_infty_one_of_injective t.injective 0 1 2
    have hg3 : g • s 3 = t 3 := by
      rw [← smul_left_cancel_iff k, ← mul_smul, smul_eq_mk_crossRatio (by rw [mul_smul, hg0, hk0])
        (by rw [mul_smul, hg1, hk1]) (by rw [mul_smul, hg2, hk2]) (s.injective.ne (by decide))
        (s.injective.ne (by decide)), smul_eq_mk_crossRatio hk0 hk1 hk2
        (t.injective.ne (by decide)) (t.injective.ne (by decide))]
      exact mk_one_eq_mk_one_iff.2 h
    refine ⟨g, Embedding.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [smul_apply, hg0, hg1, hg2, hg3]
  · rintro ⟨g, rfl⟩
    simp only [smul_apply]
    exact (crossRatio_smul g (s.injective.ne (by decide : (0 : Fin 4) ≠ 1))
      (s.injective.ne (by decide : (2 : Fin 4) ≠ 3))).symm

/-- The points `0`, `∞`, `1`, `x` of the projective line are pairwise distinct when `x` is neither
`0` nor `1`. -/
private theorem injective_zeroInftyOne {x : K} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    Injective ![mk K ![1, 0] (by simp), mk K ![0, 1] (by simp), mk K ![1, 1] (by simp),
      mk K ![1, x] (by simp)] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | simp [hx₀, hx₁, hx₀.symm, hx₁.symm] at hij

/-- The ordered quadruple `(0, ∞, 1, x)` of the projective line in column coordinates, for `x`
other than `0` and `1`. -/
def zeroInftyOneEmbedding (x : ({0, 1}ᶜ : Set K)) : Fin 4 ↪ ℙ K (Fin 2 → K) :=
  ⟨![mk K ![1, 0] (by simp), mk K ![0, 1] (by simp), mk K ![1, 1] (by simp),
    mk K ![1, (x : K)] (by simp)],
    injective_zeroInftyOne (fun h ↦ x.property (by simp [h]))
      (fun h ↦ x.property (by simp [h]))⟩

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
    induction q using Quotient.inductionOn with | h s =>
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
