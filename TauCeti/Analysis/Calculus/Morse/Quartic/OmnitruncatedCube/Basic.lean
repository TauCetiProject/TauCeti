/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.UnstableCell
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic.EReal
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The compactified unstable cell of the quartic is an omnitruncated cube

The origin is the critical point of maximal index of the Euclidean quartic
`∑ i, (yᵢ² - 1)² / 4` on `ι → ℝ`. Its compactified unstable cell
`TauCeti.quarticCompactifiedCell ι` consists of the pairs `(y, D)` of a point `y` of the closed cube
`[-1, 1]^ι` and a matrix `D` of extended real numbers, the separations of the times at which the
coordinates arrive at `±1`. This file shows that, for `n = #ι`, it is homeomorphic to the
**omnitruncated cube**

`TauCeti.omnitruncatedCube ι = {a | ∑ i ∈ S, |a i| ≤ #S (2 n - #S) for every S}`,

in every finite dimension (`TauCeti.quarticCompactifiedCellHomeomorphOmnitruncatedCube`). The
sets `S` with one element cut out a cube, those with `n` elements truncate its vertices, and the
others truncate its faces of intermediate dimension; this is the cube truncated at all its faces of
codimension at least two, also known as the permutohedron of type `B`. In the plane it is an octagon
(`TauCeti.mem_omnitruncatedCube_fin_two_iff`). In three dimensions it is the cube `|a i| ≤ 5`
truncated at its vertices by `|a 0| + |a 1| + |a 2| ≤ 9` and at its edges by `|a i| + |a j| ≤ 8`
(`TauCeti.mem_omnitruncatedCube_fin_three_iff`): the truncated cuboctahedron, with six octagons,
twelve quadrilaterals and eight hexagons as faces. It is not the Archimedean truncated cube, which
truncates only the vertices. The faces are described in
`TauCeti.Analysis.Calculus.Morse.Quartic.OmnitruncatedCube.Faces`.

**The map.** The truncation map (`TauCeti.quarticTruncationMap`) sends `(y, D)` to the point with
coordinates

`a i = y i * (n + ∑ j, tanh (D i j))`,

where `tanh (±∞) = ±1`. It is continuous on all pairs. If the coordinates in `S` have arrived
infinitely earlier than the others, then the terms `tanh (D i j)` with `i, j ∈ S` cancel in the sum
of the `|a i|` over `S`, and those with `j ∉ S` are equal to `1`, so the sum is
`#S n + #S (n - #S)`, the bound of `S`. In general the sum over `S` splits into terms of
the pairs with one element in `S` and *pair sums*
`|y i| (1 + tanh (D i j)) + |y j| (1 - tanh (D i j))` of the pairs in `S`, each at most `2`. This
gives the inequalities and the case of equality (`TauCeti.sum_abs_quarticTruncationMap_eq_iff`).

**Injectivity.** On the compactified cell the pair sums are increasing functions of the absolute
values of the two coordinates. Given two points with the same image such that `|y i|` grows from
the first to the second, let `S` consist of `i` and of the coordinates `j` whose separation
`D i j` decreases. The absolute values of the coordinates in `S` do not decrease, and neither do
their separations from the others, since separations add up. Hence the sum of `|a i|` over `S`
grows, a contradiction. If all `|y i|` agree, the same argument applies to the separations
(`TauCeti.injOn_quarticTruncationMap`).

**Surjectivity.** Let `b` have nonnegative coordinates and satisfy all inequalities strictly.
Among the points with nonnegative coordinates and image at most `b`, take one with the largest sum
of coordinates. It lies in the open cell because of the strict inequalities. Increasing one
coordinate `y i` does not increase the other coordinates of the image. So if `a i < b i`, then
`y i` could be increased further. Hence the image is `b`. The other points follow by symmetry and
compactness
(`TauCeti.image_quarticTruncationMap_quarticCompactifiedCell`).

For the plane, `TauCeti.quarticCompactifiedCellHomeomorphTruncatedSquare` is another homeomorphism
onto an octagon, which is the identity near the origin.

## Main definitions

* `TauCeti.omnitruncatedCube ι`: the cube truncated at all its faces of codimension at least two.
* `TauCeti.quarticTruncationMap`: the truncation map.
* `TauCeti.quarticCompactifiedCellHomeomorphOmnitruncatedCube`: the compactified unstable cell is
  homeomorphic to the omnitruncated cube.

## Main results

* `TauCeti.quarticTruncationMap_mem_omnitruncatedCube`,
  `TauCeti.sum_abs_quarticTruncationMap_eq_iff`: the inequalities, with the case of equality.
* `TauCeti.injOn_quarticTruncationMap`,
  `TauCeti.image_quarticTruncationMap_quarticCompactifiedCell`: the truncation map is a bijection
  from the compactified cell onto the omnitruncated cube.
* `TauCeti.forall_sum_abs_quarticTruncationMap_lt_iff`: the open cell corresponds to the points
  satisfying all inequalities strictly.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (compactified unstable manifolds, whose strata are products
  of trajectory spaces with an unstable manifold).
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713 (compactified half-trajectory
  spaces with their broken ends).
-/

public section

noncomputable section

open Filter Finset Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The omnitruncated cube -/

variable (ι) in
/-- The **omnitruncated cube** in `ι → ℝ`, for `n = #ι`: the points `a` with
`∑ i ∈ S, |a i| ≤ #S (2 n - #S)` for every set `S` of coordinates. The sets `S` with one element cut
out the cube `|a i| ≤ 2 n - 1`, and those with `k ≥ 2` elements truncate its faces of
codimension `k`. In three dimensions it is the truncated cuboctahedron. -/
def omnitruncatedCube : Set (ι → ℝ) :=
  {a | ∀ S : Finset ι, ∑ i ∈ S, |a i| ≤ #S * (2 * Fintype.card ι - #S)}

theorem mem_omnitruncatedCube_iff {a : ι → ℝ} :
    a ∈ omnitruncatedCube ι ↔ ∀ S : Finset ι, ∑ i ∈ S, |a i| ≤ #S * (2 * Fintype.card ι - #S) :=
  Iff.rfl

variable (ι) in
theorem isClosed_omnitruncatedCube : IsClosed (omnitruncatedCube ι) := by
  rw [omnitruncatedCube, Set.ofPred_forall]
  exact isClosed_iInter fun S ↦ isClosed_le (by fun_prop) continuous_const

/-- The bound of a nonempty set of coordinates in the omnitruncated cube is positive. -/
private theorem card_mul_two_mul_card_sub_card_pos {S : Finset ι} (hS : S.Nonempty) :
    (0 : ℝ) < #S * (2 * Fintype.card ι - #S) := by
  have h₁ : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have h₂ : (#S : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
  exact mul_pos h₁ (by linarith)

/-- In the plane, the omnitruncated cube is an octagon. -/
theorem mem_omnitruncatedCube_fin_two_iff {a : Fin 2 → ℝ} :
    a ∈ omnitruncatedCube (Fin 2) ↔ (∀ i, |a i| ≤ 3) ∧ |a 0| + |a 1| ≤ 4 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨h₁, h₂⟩ S ↦ ?_⟩
  · have := h {i}
    norm_num at this
    exact this
  · have := h {0, 1}
    norm_num at this
    exact this
  · fin_cases S <;> simp <;> linarith [h₁ 0, h₁ 1, h₂]

/-- In three dimensions, the omnitruncated cube is cut out by `|a i| ≤ 5`, by `|a i| + |a j| ≤ 8`
for `i ≠ j`, and by `|a 0| + |a 1| + |a 2| ≤ 9`. -/
theorem mem_omnitruncatedCube_fin_three_iff {a : Fin 3 → ℝ} :
    a ∈ omnitruncatedCube (Fin 3) ↔
      (∀ i, |a i| ≤ 5) ∧ (∀ i j, i ≠ j → |a i| + |a j| ≤ 8) ∧ |a 0| + |a 1| + |a 2| ≤ 9 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩, fun ⟨h₁, h₂, h₃⟩ S ↦ ?_⟩
  · have := h {i}
    norm_num at this
    exact this
  · have := h {i, j}
    rw [sum_pair hij, card_pair hij] at this
    norm_num at this
    exact this
  · have := h univ
    rw [Fin.sum_univ_three] at this
    norm_num at this
    exact this
  · fin_cases S <;> simp <;>
      linarith [h₁ 0, h₁ 1, h₁ 2, h₂ 0 1 (by decide), h₂ 0 2 (by decide), h₂ 1 2 (by decide), h₃]

/-! ### The truncation map -/

/-- The **truncation map** of the compactified unstable cell of the quartic: it multiplies the
coordinate `y i` of a point `(y, D)` by `n + ∑ j, tanh (D i j)`, where `n = #ι`. A coordinate which
arrives at `±1` infinitely earlier than another gains `1` from it, and the later one loses `1`. -/
def quarticTruncationMap (x : (ι → ℝ) × (ι → ι → EReal)) : ι → ℝ := fun i ↦
  x.1 i * (Fintype.card ι + ∑ j, (x.2 i j).tanh)

theorem quarticTruncationMap_apply (x : (ι → ℝ) × (ι → ι → EReal)) (i : ι) :
    quarticTruncationMap x i = x.1 i * (Fintype.card ι + ∑ j, (x.2 i j).tanh) :=
  (rfl)

theorem continuous_quarticTruncationMap :
    Continuous (quarticTruncationMap : (ι → ℝ) × (ι → ι → EReal) → ι → ℝ) := by
  unfold quarticTruncationMap
  fun_prop

/-- The factor of the truncation map as a sum of terms in `[0, 2]`. -/
private theorem card_add_sum_tanh (D : ι → ι → EReal) (i : ι) :
    Fintype.card ι + ∑ j, (D i j).tanh = ∑ j, (1 + (D i j).tanh) := by
  simp [sum_add_distrib]

private theorem one_add_tanh_nonneg (d : EReal) : 0 ≤ 1 + d.tanh := by
  linarith [d.neg_one_le_tanh]

section Cell

variable {x x' : (ι → ℝ) × (ι → ι → EReal)}

/-- On the compactified cell the factor of the truncation map is positive. -/
theorem card_add_sum_tanh_pos_of_mem_quarticCompactifiedCell (hx : x ∈ quarticCompactifiedCell ι)
    (i : ι) :
    0 < Fintype.card ι + ∑ j, (x.2 i j).tanh := by
  rw [card_add_sum_tanh]
  refine sum_pos' (fun j _ ↦ one_add_tanh_nonneg _) ⟨i, mem_univ i, ?_⟩
  simp [(isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hx).apply_self i]

/-- The truncation map preserves the signs of the coordinates. -/
@[simp]
theorem sign_quarticTruncationMap (hx : x ∈ quarticCompactifiedCell ι) (i : ι) :
    SignType.sign (quarticTruncationMap x i) = SignType.sign (x.1 i) := by
  rw [quarticTruncationMap_apply, sign_mul,
    sign_pos (card_add_sum_tanh_pos_of_mem_quarticCompactifiedCell hx i), mul_one]

private theorem abs_quarticTruncationMap (hx : x ∈ quarticCompactifiedCell ι) (i : ι) :
    |quarticTruncationMap x i| = ∑ j, |x.1 i| * (1 + (x.2 i j).tanh) := by
  rw [quarticTruncationMap_apply, abs_mul,
    abs_of_pos (card_add_sum_tanh_pos_of_mem_quarticCompactifiedCell hx i), card_add_sum_tanh,
    mul_sum]

/-! ### Sums over a set of coordinates -/

/-- The contribution of the pair `i`, `j` to twice the sum of the absolute values of the truncation
map over a set of coordinates containing both. -/
private def pairSum (x : (ι → ℝ) × (ι → ι → EReal)) (i j : ι) : ℝ :=
  |x.1 i| * (1 + (x.2 i j).tanh) + |x.1 j| * (1 - (x.2 i j).tanh)

/-- The absolute values of the truncation map over a set `S` of coordinates, in terms of the
pairs with one and with two elements in `S`. -/
private theorem two_mul_sum_abs_quarticTruncationMap [DecidableEq ι]
    (hx : x ∈ quarticCompactifiedCell ι) (S : Finset ι) :
    2 * ∑ i ∈ S, |quarticTruncationMap x i| =
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, |x.1 i| * (1 + (x.2 i j).tanh) +
        ∑ i ∈ S, ∑ j ∈ S, pairSum x i j := by
  have hD := isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hx
  have h₁ : ∑ i ∈ S, |quarticTruncationMap x i| =
      ∑ i ∈ S, ∑ j ∈ S, |x.1 i| * (1 + (x.2 i j).tanh) +
        ∑ i ∈ S, ∑ j ∈ Sᶜ, |x.1 i| * (1 + (x.2 i j).tanh) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [abs_quarticTruncationMap hx, sum_add_sum_compl]
  have h₂ : ∑ i ∈ S, ∑ j ∈ S, pairSum x i j =
      2 * ∑ i ∈ S, ∑ j ∈ S, |x.1 i| * (1 + (x.2 i j).tanh) := by
    have h : ∑ i ∈ S, ∑ j ∈ S, |x.1 j| * (1 - (x.2 i j).tanh) =
        ∑ i ∈ S, ∑ j ∈ S, |x.1 i| * (1 + (x.2 i j).tanh) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      rw [hD.apply_swap i j, EReal.tanh_neg, sub_neg_eq_add]
    simp only [pairSum, sum_add_distrib, h, two_mul]
  rw [h₁, h₂]
  ring

omit [Fintype ι] in
private theorem abs_mul_one_add_tanh_le (hx : x ∈ quarticCompactifiedCell ι) (i j : ι) :
    |x.1 i| * (1 + (x.2 i j).tanh) ≤ 2 := by
  nlinarith [abs_le_one_of_mem_quarticCompactifiedCell hx i, abs_nonneg (x.1 i),
    one_add_tanh_nonneg (x.2 i j), (x.2 i j).tanh_le_one]

omit [Fintype ι] in
private theorem pairSum_le_two (hx : x ∈ quarticCompactifiedCell ι) (i j : ι) :
    pairSum x i j ≤ 2 := by
  rw [pairSum]
  nlinarith [abs_le_one_of_mem_quarticCompactifiedCell hx i,
    abs_le_one_of_mem_quarticCompactifiedCell hx j, one_add_tanh_nonneg (x.2 i j),
    (x.2 i j).tanh_le_one]

omit [Fintype ι] in
private theorem pairSum_self (hx : x ∈ quarticCompactifiedCell ι) (i : ι) :
    pairSum x i i = 2 * |x.1 i| := by
  rw [pairSum, (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hx).apply_self]
  simp [two_mul]

/-- **Comparison of sums term by term.** If the terms of `2 * ∑ ∑ a + ∑ ∑ p` are at most those of
`2 * ∑ ∑ b + ∑ ∑ q`, where `a` and `b` run over the pairs with one element in `S` and `p` and `q`
over the pairs in `S`, and the totals compare the other way, then the terms of `a` and `b` agree,
and so do the diagonal terms of `p` and `q`. -/
private theorem eq_and_eq_of_two_mul_sum_add_sum_le [DecidableEq ι] {S : Finset ι}
    {a b p q : ι → ι → ℝ} (ha : ∀ i ∈ S, ∀ j ∈ Sᶜ, a i j ≤ b i j)
    (hp : ∀ i ∈ S, ∀ j ∈ S, p i j ≤ q i j)
    (h : 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, b i j + ∑ i ∈ S, ∑ j ∈ S, q i j ≤
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, a i j + ∑ i ∈ S, ∑ j ∈ S, p i j) {i : ι} (hi : i ∈ S) :
    (∀ j ∈ Sᶜ, a i j = b i j) ∧ p i i = q i i := by
  have h₂ := fun i hi ↦ sum_le_sum (ha i hi)
  have h₃ := fun i hi ↦ sum_le_sum (hp i hi)
  have e₂ := (sum_eq_sum_iff_of_le h₂).1 (by linarith [sum_le_sum h₂, sum_le_sum h₃]) i hi
  have e₃ := (sum_eq_sum_iff_of_le h₃).1 (by linarith [sum_le_sum h₂, sum_le_sum h₃]) i hi
  exact ⟨(sum_eq_sum_iff_of_le (ha i hi)).1 e₂, (sum_eq_sum_iff_of_le (hp i hi)).1 e₃ i hi⟩

/-- Twice the bound of the omnitruncated cube, as a sum over pairs. -/
private theorem two_mul_card_mul (S : Finset ι) [DecidableEq ι] :
    2 * (#S * (2 * Fintype.card ι - #S) : ℝ) =
      2 * ∑ _i ∈ S, ∑ _j ∈ Sᶜ, (2 : ℝ) + ∑ _i ∈ S, ∑ _j ∈ S, (2 : ℝ) := by
  simp only [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ S)]
  ring

/-- **The truncation map takes values in the omnitruncated cube.** -/
theorem quarticTruncationMap_mem_omnitruncatedCube (hx : x ∈ quarticCompactifiedCell ι) :
    quarticTruncationMap x ∈ omnitruncatedCube ι := by
  classical
  intro S
  have h := two_mul_sum_abs_quarticTruncationMap hx S
  have h₁ := two_mul_card_mul S
  have h₂ : ∑ i ∈ S, ∑ j ∈ Sᶜ, |x.1 i| * (1 + (x.2 i j).tanh) ≤ ∑ _i ∈ S, ∑ _j ∈ Sᶜ, (2 : ℝ) :=
    sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ abs_mul_one_add_tanh_le hx i j
  have h₃ : ∑ i ∈ S, ∑ j ∈ S, pairSum x i j ≤ ∑ _i ∈ S, ∑ _j ∈ S, (2 : ℝ) :=
    sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ pairSum_le_two hx i j
  linarith

/-- **The truncating hyperplanes.** The bound of a set `S` of coordinates is attained exactly at the
points of the compactified cell whose coordinates in `S` have arrived at `±1`, infinitely earlier
than all the others. -/
theorem sum_abs_quarticTruncationMap_eq_iff (hx : x ∈ quarticCompactifiedCell ι) {S : Finset ι} :
    ∑ i ∈ S, |quarticTruncationMap x i| = #S * (2 * Fintype.card ι - #S) ↔
      ∀ i ∈ S, |x.1 i| = 1 ∧ ∀ j ∉ S, x.2 i j = ⊤ := by
  classical
  have h := two_mul_sum_abs_quarticTruncationMap hx S
  have h₁ := two_mul_card_mul S
  refine ⟨fun heq i hi ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨e₂, e₃⟩ := eq_and_eq_of_two_mul_sum_add_sum_le (b := fun _ _ ↦ 2) (q := fun _ _ ↦ 2)
      (fun i _ j _ ↦ abs_mul_one_add_tanh_le hx i j) (fun i _ j _ ↦ pairSum_le_two hx i j)
      (by linarith) hi
    have hy : |x.1 i| = 1 := by
      rw [pairSum_self hx] at e₃
      linarith
    refine ⟨hy, fun j hj ↦ EReal.tanh_eq_one_iff.1 ?_⟩
    have := e₂ j (mem_compl.2 hj)
    rw [hy] at this
    linarith
  · have e₂ : ∑ i ∈ S, ∑ j ∈ Sᶜ, |x.1 i| * (1 + (x.2 i j).tanh) = ∑ _i ∈ S, ∑ _j ∈ Sᶜ, (2 : ℝ) :=
      sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ by
        rw [(hS i hi).1, (hS i hi).2 j (mem_compl.1 hj), EReal.tanh_top]
        norm_num
    have e₃ : ∑ i ∈ S, ∑ j ∈ S, pairSum x i j = ∑ _i ∈ S, ∑ _j ∈ S, (2 : ℝ) :=
      sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ by
        rw [pairSum, (hS i hi).1, (hS j hj).1]
        ring
    linarith

/-! ### Injectivity -/

/-- The difference of arrival times enters the truncation map through the squares of the
coordinates. -/
private theorem tanh_quarticCellTime_sub {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) :
    Real.tanh (quarticCellTime s - quarticCellTime t) =
      (|s| ^ 2 - |t| ^ 2) / (2 - |s| ^ 2 - |t| ^ 2) := by
  have hs' : 0 < 1 - s ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have ht' : 0 < 1 - t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  have h : Real.tanh (quarticCellTime s - quarticCellTime t) =
      (Real.exp (quarticCellTime s) ^ 2 - Real.exp (quarticCellTime t) ^ 2) /
        (Real.exp (quarticCellTime s) ^ 2 + Real.exp (quarticCellTime t) ^ 2) := by
    rw [Real.tanh_eq, neg_sub, Real.exp_sub, Real.exp_sub]
    have := Real.exp_pos (quarticCellTime s)
    have := Real.exp_pos (quarticCellTime t)
    field_simp
  rw [h, exp_quarticCellTime_sq hs, exp_quarticCellTime_sq ht, sq_abs, sq_abs]
  have : 0 < 2 - s ^ 2 - t ^ 2 := by linarith
  have : 0 < (1 - s ^ 2) + (1 - t ^ 2) := by linarith
  field_simp
  ring

omit [Fintype ι] in
/-- Where one of two coordinates is at `±1`, their pair sum has its maximal value. -/
private theorem pairSum_eq_two (hx : x ∈ quarticCompactifiedCell ι) {i j : ι}
    (h : |x.1 i| = 1 ∨ |x.1 j| = 1) : pairSum x i j = 2 := by
  rw [pairSum]
  by_cases hi : |x.1 i| = 1 <;> by_cases hj : |x.1 j| = 1
  · rw [hi, hj]
    ring
  · rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inr hj),
      quarticCellTimeEReal_of_abs_eq_one hi, quarticCellTimeEReal_of_abs_ne_one hj,
      EReal.top_sub_coe, EReal.tanh_top, hi]
    ring
  · rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inl hi),
      quarticCellTimeEReal_of_abs_eq_one hj, EReal.sub_top, EReal.tanh_bot, hj]
    ring
  · exact absurd h (by tauto)

omit [Fintype ι] in
private theorem pairSum_eq_of_abs_lt_one (hx : x ∈ quarticCompactifiedCell ι) {i j : ι}
    (hi : |x.1 i| < 1) (hj : |x.1 j| < 1) :
    pairSum x i j = 2 * ((|x.1 i| + |x.1 j|) * (1 - |x.1 i| * |x.1 j|) /
      (2 - |x.1 i| ^ 2 - |x.1 j| ^ 2)) := by
  rw [pairSum, apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inl hi.ne),
    quarticCellTimeEReal_of_abs_ne_one hi.ne, quarticCellTimeEReal_of_abs_ne_one hj.ne,
    ← EReal.coe_sub, EReal.tanh_coe, tanh_quarticCellTime_sub hi hj]
  have : 2 - |x.1 i| ^ 2 - |x.1 j| ^ 2 ≠ 0 := by
    nlinarith [abs_nonneg (x.1 i), abs_nonneg (x.1 j)]
  field_simp
  ring

/-- The pair sum of two coordinates in the open cube is increasing in the first absolute value. -/
private theorem add_mul_one_sub_mul_div_le {s s' t : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s') (hs' : s' < 1)
    (ht : 0 ≤ t) (ht₁ : t < 1) :
    (s + t) * (1 - s * t) / (2 - s ^ 2 - t ^ 2) ≤
      (s' + t) * (1 - s' * t) / (2 - s' ^ 2 - t ^ 2) := by
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith), ← sub_nonneg]
  have : (s' + t) * (1 - s' * t) * (2 - s ^ 2 - t ^ 2) -
      (s + t) * (1 - s * t) * (2 - s' ^ 2 - t ^ 2) =
      (s' - s) * (1 - t ^ 2) * ((s - t) * (s' - t) + 2 * (1 - t ^ 2)) := by ring
  rw [this]
  refine mul_nonneg (mul_nonneg (sub_nonneg.2 hss') (by nlinarith)) ?_
  nlinarith [mul_nonneg hs (hs.trans hss'), mul_nonneg ht (sub_nonneg.2 ht₁.le),
    mul_nonneg ht (sub_nonneg.2 (hss'.trans hs'.le)), mul_nonneg ht (sub_nonneg.2 hs'.le)]

omit [Fintype ι] in
/-- The pair sums are increasing in the absolute values of the two coordinates. -/
private theorem pairSum_mono (hx : x ∈ quarticCompactifiedCell ι)
    (hx' : x' ∈ quarticCompactifiedCell ι) {i j : ι} (hi : |x.1 i| ≤ |x'.1 i|)
    (hj : |x.1 j| ≤ |x'.1 j|) : pairSum x i j ≤ pairSum x' i j := by
  by_cases h : |x'.1 i| = 1 ∨ |x'.1 j| = 1
  · exact (pairSum_le_two hx i j).trans_eq (pairSum_eq_two hx' h).symm
  rw [not_or] at h
  have hi' := (abs_le_one_of_mem_quarticCompactifiedCell hx' i).lt_of_ne h.1
  have hj' := (abs_le_one_of_mem_quarticCompactifiedCell hx' j).lt_of_ne h.2
  rw [pairSum_eq_of_abs_lt_one hx (hi.trans_lt hi') (hj.trans_lt hj'),
    pairSum_eq_of_abs_lt_one hx' hi' hj']
  refine mul_le_mul_of_nonneg_left ((add_mul_one_sub_mul_div_le (abs_nonneg _) hi hi'
    (abs_nonneg _) (hj.trans_lt hj')).trans ?_) zero_le_two
  have := add_mul_one_sub_mul_div_le (abs_nonneg _) hj hj' (abs_nonneg _) hi'
  convert this using 2 <;> ring

/-- **Comparison of two points.** Let the coordinates in `S` be no larger in absolute value at `x`
than at `x'`, and their separations from the others no larger. If the truncation maps have the same
sum of absolute values over `S`, all these quantities agree. -/
private theorem eq_of_sum_abs_quarticTruncationMap_le (hx : x ∈ quarticCompactifiedCell ι)
    (hx' : x' ∈ quarticCompactifiedCell ι) {S : Finset ι} (hS : ∀ i ∈ S, |x.1 i| ≤ |x'.1 i|)
    (hSc : ∀ i ∈ S, ∀ j ∉ S, x.2 i j ≤ x'.2 i j)
    (h : ∑ i ∈ S, |quarticTruncationMap x' i| ≤ ∑ i ∈ S, |quarticTruncationMap x i|) {i : ι}
    (hi : i ∈ S) :
    |x.1 i| = |x'.1 i| ∧
      ∀ j ∉ S, |x.1 i| * (1 + (x.2 i j).tanh) = |x'.1 i| * (1 + (x'.2 i j).tanh) := by
  classical
  have e := two_mul_sum_abs_quarticTruncationMap hx S
  have e' := two_mul_sum_abs_quarticTruncationMap hx' S
  have t₂ : ∀ i ∈ S, ∀ j ∈ Sᶜ,
      |x.1 i| * (1 + (x.2 i j).tanh) ≤ |x'.1 i| * (1 + (x'.2 i j).tanh) := fun i hi j hj ↦
    mul_le_mul (hS i hi) (by
      gcongr
      exact EReal.tanh_strictMono.monotone (hSc i hi j (mem_compl.1 hj)))
      (one_add_tanh_nonneg _) (abs_nonneg _)
  obtain ⟨e₂, e₃⟩ := eq_and_eq_of_two_mul_sum_add_sum_le t₂
    (fun i hi j hj ↦ pairSum_mono hx hx' (hS i hi) (hS j hj)) (by linarith) hi
  refine ⟨?_, fun j hj ↦ e₂ j (mem_compl.2 hj)⟩
  rw [pairSum_self hx, pairSum_self hx'] at e₃
  linarith

omit [Fintype ι] in
/-- If the absolute value of the coordinate `i` grows from `x` to `x'` and the separation of `i`
from `j` decreases, then the absolute value of the coordinate `j` does not decrease. -/
private theorem abs_le_abs_of_apply_lt (hx : x ∈ quarticCompactifiedCell ι)
    (hx' : x' ∈ quarticCompactifiedCell ι) {i j : ι} (hi : |x.1 i| < |x'.1 i|)
    (hij : x'.2 i j < x.2 i j) : |x.1 j| ≤ |x'.1 j| := by
  have hle := abs_le_one_of_mem_quarticCompactifiedCell hx
  have hle' := abs_le_one_of_mem_quarticCompactifiedCell hx'
  have hi₁ : |x.1 i| < 1 := hi.trans_le (hle' i)
  rcases (hle' j).eq_or_lt with hj' | hj'
  · exact (hle j).trans_eq hj'.symm
  rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inl hi₁.ne),
    apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx' (.inr hj'.ne),
    quarticCellTimeEReal_of_abs_ne_one hi₁.ne, quarticCellTimeEReal_of_abs_ne_one hj'.ne] at hij
  rcases (hle j).eq_or_lt with hj | hj
  · simp [quarticCellTimeEReal_of_abs_eq_one hj] at hij
  rcases (hle' i).eq_or_lt with hi' | hi'
  · simp [quarticCellTimeEReal_of_abs_eq_one hi'] at hij
  rw [quarticCellTimeEReal_of_abs_ne_one hj.ne, quarticCellTimeEReal_of_abs_ne_one hi'.ne,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hij
  have := (quarticCellTime_lt_quarticCellTime_iff hi₁ hi').2 hi
  exact ((quarticCellTime_lt_quarticCellTime_iff hj hj').1 (by linarith)).le

omit [Fintype ι] in
/-- The coordinate `i` and the coordinates whose separation from `i` decreases from `x` to `x'` are
closed under decreasing separations: their separations from the other coordinates do not
decrease. -/
private theorem apply_le_apply_of_apply_lt (hx : x ∈ quarticCompactifiedCell ι)
    (hx' : x' ∈ quarticCompactifiedCell ι) {i k l : ι} (hk : k = i ∨ x'.2 i k < x.2 i k)
    (hl : ¬(l = i ∨ x'.2 i l < x.2 i l)) : x.2 k l ≤ x'.2 k l := by
  by_contra! hkl
  rcases hk with rfl | hk
  · exact hl (.inr hkl)
  · exact hl (.inr ((isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hx').apply_lt_apply_trans
      (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hx) hk hkl))

/-- The truncation map determines the absolute values of the coordinates. -/
private theorem abs_le_abs_of_quarticTruncationMap_eq (hx : x ∈ quarticCompactifiedCell ι)
    (hx' : x' ∈ quarticCompactifiedCell ι) (h : quarticTruncationMap x = quarticTruncationMap x')
    (i : ι) : |x'.1 i| ≤ |x.1 i| := by
  classical
  -- Otherwise compare the two points on the set of `i` and the coordinates `j` whose separation
  -- from `i` decreases from `x` to `x'`: they grow at least as much as `i`.
  by_contra! hi
  refine hi.ne (eq_of_sum_abs_quarticTruncationMap_le hx hx'
    (S := {j | j = i ∨ x'.2 i j < x.2 i j}) (fun j hj ↦ ?_)
    (fun j hj k hk ↦ apply_le_apply_of_apply_lt hx hx' ((mem_filter_univ j).1 hj)
      (by simpa using hk)) (by rw [h]) (by simp)).1
  rcases (mem_filter_univ j).1 hj with rfl | hj
  · exact hi.le
  · exact abs_le_abs_of_apply_lt hx hx' hi hj

/-- The truncation map determines the separations. -/
private theorem snd_le_snd_of_quarticTruncationMap_eq (hx : x ∈ quarticCompactifiedCell ι)
    (hx' : x' ∈ quarticCompactifiedCell ι) (h : quarticTruncationMap x = quarticTruncationMap x')
    (i j : ι) : x'.2 i j ≤ x.2 i j := by
  classical
  -- Otherwise compare the two points on the set of `i` and the coordinates whose separation
  -- from `i` decreases from `x` to `x'`, which does not contain `j`.
  by_contra! hij
  have hD := isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hx
  have hD' := isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hx'
  have habs (k : ι) : |x.1 k| = |x'.1 k| :=
    (abs_le_abs_of_quarticTruncationMap_eq hx' hx h.symm k).antisymm
      (abs_le_abs_of_quarticTruncationMap_eq hx hx' h k)
  have hi : |x.1 i| = 1 := by
    by_contra hi
    refine hij.ne ?_
    rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inl hi),
      apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx' (.inl (habs i ▸ hi)),
      ← quarticCellTimeEReal_abs (x.1 i), ← quarticCellTimeEReal_abs (x.1 j), habs i, habs j,
      quarticCellTimeEReal_abs, quarticCellTimeEReal_abs]
  have key := (eq_of_sum_abs_quarticTruncationMap_le hx hx'
    (S := {k | k = i ∨ x'.2 i k < x.2 i k}) (fun k _ ↦ (habs k).le)
    (fun k hk l hl ↦ apply_le_apply_of_apply_lt hx hx' ((mem_filter_univ k).1 hk)
      (by simpa using hl)) (by rw [h]) (i := i) (by simp)).2 j ?_
  · rw [← habs i, hi, one_mul, one_mul, add_right_inj] at key
    exact hij.ne (EReal.tanh_strictMono.injective key)
  · rw [mem_filter_univ]
    rintro (rfl | hj)
    · rw [hD.apply_self, hD'.apply_self] at hij
      exact hij.false
    · exact hij.not_gt hj

end Cell

/-- **The truncation map is injective on the compactified cell.** -/
theorem injOn_quarticTruncationMap :
    Set.InjOn (quarticTruncationMap : (ι → ℝ) × (ι → ι → EReal) → ι → ℝ)
      (quarticCompactifiedCell ι) := by
  intro x hx x' hx' h
  refine Prod.ext (funext fun i ↦ ?_) (funext₂ fun i j ↦
    (snd_le_snd_of_quarticTruncationMap_eq hx' hx h.symm i j).antisymm
      (snd_le_snd_of_quarticTruncationMap_eq hx hx' h i j))
  have habs := (abs_le_abs_of_quarticTruncationMap_eq hx' hx h.symm i).antisymm
    (abs_le_abs_of_quarticTruncationMap_eq hx hx' h i)
  rw [← sign_mul_abs (x.1 i), ← sign_mul_abs (x'.1 i), habs, ← sign_quarticTruncationMap hx,
    ← sign_quarticTruncationMap hx', h]

/-! ### Surjectivity -/

/-- **The open cell maps into the open omnitruncated cube.** The inequalities of the omnitruncated
cube for nonempty sets of coordinates are all strict exactly at the points of the open cell. -/
theorem forall_sum_abs_quarticTruncationMap_lt_iff {x : (ι → ℝ) × (ι → ι → EReal)}
    (hx : x ∈ quarticCompactifiedCell ι) :
    (∀ S : Finset ι, S.Nonempty →
      ∑ i ∈ S, |quarticTruncationMap x i| < #S * (2 * Fintype.card ι - #S)) ↔
      ∀ i, |x.1 i| < 1 := by
  refine ⟨fun h i ↦ (abs_le_one_of_mem_quarticCompactifiedCell hx i).lt_of_ne fun hi ↦ ?_,
    fun h S ⟨i, hi⟩ ↦ (quarticTruncationMap_mem_omnitruncatedCube hx S).lt_of_ne fun hS ↦ ?_⟩
  · obtain ⟨S, hS, hS'⟩ := exists_finset_nonempty_forall_eq_top_of_mem_quarticCompactifiedCell hx hi
    exact (h S hS).ne ((sum_abs_quarticTruncationMap_eq_iff hx).2 hS')
  · exact (h i).ne ((sum_abs_quarticTruncationMap_eq_iff hx).1 hS i hi).1

/-- Increasing the coordinate `i` of a point of the open cell with nonnegative coordinates does not
increase the other coordinates of its image. -/
private theorem quarticTruncationMap_update_le [DecidableEq ι] {y : ι → ℝ} (hy₀ : ∀ i, 0 ≤ y i)
    {i j : ι} (hij : j ≠ i) {s : ℝ} (hs : y i < s) (hs₁ : s < 1) :
    quarticTruncationMap (quarticCellPoint (Function.update y i s)) j ≤
      quarticTruncationMap (quarticCellPoint y) j := by
  simp only [quarticTruncationMap_apply, quarticCellPoint_fst, quarticCellPoint_snd,
    separationMatrix_apply, EReal.tanh_coe, Function.update_of_ne hij]
  gcongr with k
  · exact hy₀ j
  refine Real.tanh_strictMono.monotone (sub_le_sub_left ?_ _)
  rcases eq_or_ne k i with rfl | hk
  · have hs₀ := (hy₀ k).trans hs.le
    rw [Function.update_self]
    have hs' : |s| < 1 := by rwa [abs_of_nonneg hs₀]
    have hlt : |y k| < |s| := by rwa [abs_of_nonneg (hy₀ k), abs_of_nonneg hs₀]
    exact ((quarticCellTime_lt_quarticCellTime_iff (hlt.trans hs') hs').2 hlt).le
  · rw [Function.update_of_ne hk]

/-- The coordinate `i` of the image of a point of the open cell depends continuously on the
coordinate `i` of the point. -/
private theorem continuousAt_quarticTruncationMap_update [DecidableEq ι] {y : ι → ℝ} {i : ι}
    (hi : |y i| < 1) :
    ContinuousAt (fun s ↦ quarticTruncationMap (quarticCellPoint (Function.update y i s)) i)
      (y i) := by
  have hψ : ContinuousAt quarticCellTime (y i) :=
    continuousOn_quarticCellTime.continuousAt (Ioo_mem_nhds (abs_lt.1 hi).1 (abs_lt.1 hi).2)
  have hψ' (k : ι) : ContinuousAt (fun s ↦ quarticCellTime (Function.update y i s k)) (y i) := by
    rcases eq_or_ne k i with rfl | hk
    · simpa using hψ
    · simpa [Function.update_of_ne hk] using continuousAt_const
  simp only [quarticTruncationMap_apply, quarticCellPoint_fst, quarticCellPoint_snd,
    separationMatrix_apply, EReal.tanh_coe, Function.update_self]
  exact continuousAt_id.mul (continuousAt_const.add (tendsto_finsetSum _ fun k _ ↦
    (Real.continuous_tanh.continuousAt.comp (hψ.sub (hψ' k)))))

/-- Every point with nonnegative coordinates of the open omnitruncated cube is the image of a point
with nonnegative coordinates of the open cell. -/
private theorem exists_quarticTruncationMap_eq_of_nonneg {b : ι → ℝ} (hb₀ : ∀ i, 0 ≤ b i)
    (hb : ∀ S : Finset ι, S.Nonempty → ∑ i ∈ S, b i < #S * (2 * Fintype.card ι - #S)) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i ∧ y i < 1) ∧ quarticTruncationMap (quarticCellPoint y) = b := by
  classical
  -- Among the points with nonnegative coordinates whose images have coordinates at most `b i`, take
  -- one with the largest sum of coordinates.
  let C : Set ((ι → ℝ) × (ι → ι → EReal)) :=
    quarticCompactifiedCell ι ∩ {x | ∀ i, 0 ≤ x.1 i ∧ quarticTruncationMap x i ≤ b i}
  have hC : IsCompact C := isCompact_quarticCompactifiedCell.inter_right <| by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun i ↦ (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le ((continuous_apply i).comp continuous_quarticTruncationMap) continuous_const)
  have h0 : quarticCellPoint (0 : ι → ℝ) ∈ C :=
    ⟨quarticCellPoint_mem_quarticCompactifiedCell (by simp), fun i ↦
      ⟨by simp, by simpa [quarticTruncationMap_apply] using hb₀ i⟩⟩
  obtain ⟨x, ⟨hx, hxC⟩, hmax⟩ := hC.exists_isMaxOn ⟨_, h0⟩
    (f := fun x ↦ ∑ i, x.1 i) (by fun_prop)
  -- It lies in the open cell, since its image satisfies the strict inequalities.
  have hlt : ∀ i, |x.1 i| < 1 := (forall_sum_abs_quarticTruncationMap_lt_iff hx).1 fun S hS ↦ by
    refine (sum_le_sum fun i _ ↦ ?_).trans_lt (hb S hS)
    rw [quarticTruncationMap_apply, abs_of_nonneg (mul_nonneg (hxC i).1
      (card_add_sum_tanh_pos_of_mem_quarticCompactifiedCell hx i).le), ← quarticTruncationMap_apply]
    exact (hxC i).2
  obtain ⟨y, hy, rfl⟩ : x ∈ quarticCellPoint '' Set.univ.pi fun _ ↦ Set.Ioo (-1 : ℝ) 1 :=
    image_quarticCellPoint_eq_inter.symm ▸ ⟨hx, fun i _ ↦ abs_lt.1 (hlt i)⟩
  have hy₀ : ∀ i, 0 ≤ y i := fun i ↦ by simpa using (hxC i).1
  have hy₁ : ∀ i, y i < 1 := fun i ↦ (hy i trivial).2
  have hlt' : ∀ i, |y i| < 1 := fun i ↦ by simpa using hlt i
  refine ⟨y, fun i ↦ ⟨hy₀ i, hy₁ i⟩, funext fun i ↦ (hxC i).2.eq_of_not_lt fun hi ↦ ?_⟩
  -- Were the coordinate `i` of the image less than `b i`, one could increase `y i` a little.
  have hev : ∀ᶠ s in 𝓝[>] y i, s < 1 ∧
      quarticTruncationMap (quarticCellPoint (Function.update y i s)) i < b i :=
    nhdsWithin_le_nhds ((eventually_lt_nhds (hy₁ i)).and
      ((continuousAt_quarticTruncationMap_update (hlt' i)).eventually_lt_const (by simpa using hi)))
  obtain ⟨s, ⟨hs₁, hsb⟩, hs⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs : y i < s := Set.mem_Ioi.1 hs
  have hmem : quarticCellPoint (Function.update y i s) ∈ C := by
    refine ⟨quarticCellPoint_mem_quarticCompactifiedCell fun j _ ↦ ?_, fun j ↦ ?_⟩ <;>
      rcases eq_or_ne j i with rfl | hj
    · simpa using ⟨by linarith [hy₀ j], hs₁⟩
    · simpa [Function.update_of_ne hj] using hy j trivial
    · exact ⟨by simpa using (hy₀ j).trans hs.le, hsb.le⟩
    · exact ⟨by simpa [Function.update_of_ne hj] using hy₀ j,
        (quarticTruncationMap_update_le hy₀ hj hs hs₁).trans (hxC j).2⟩
  refine (hmax hmem).not_gt ?_
  simp only [quarticCellPoint_fst]
  exact sum_lt_sum (fun j _ ↦ (le_update_iff.2 ⟨hs.le, fun _ _ ↦ le_rfl⟩ :
    y ≤ Function.update y i s) j) ⟨i, mem_univ i, by simpa using hs⟩

/-- **The truncation map maps the open cell onto the open omnitruncated cube.** -/
theorem exists_quarticTruncationMap_quarticCellPoint_eq {a : ι → ℝ}
    (ha : ∀ S : Finset ι, S.Nonempty → ∑ i ∈ S, |a i| < #S * (2 * Fintype.card ι - #S)) :
    ∃ y : ι → ℝ, (∀ i, |y i| < 1) ∧ quarticTruncationMap (quarticCellPoint y) = a := by
  obtain ⟨y, hy, hya⟩ := exists_quarticTruncationMap_eq_of_nonneg (fun i ↦ abs_nonneg (a i)) ha
  -- Give the coordinates of `y` the signs of those of `a`.
  have hcell : quarticCellPoint y ∈ quarticCompactifiedCell ι :=
    quarticCellPoint_mem_quarticCompactifiedCell fun i _ ↦ ⟨by linarith [(hy i).1], (hy i).2⟩
  have hsign (i : ι) : (SignType.sign (a i) * y i : ℝ) ^ 2 = y i ^ 2 := by
    rcases eq_or_ne (a i) 0 with h | h
    · have h₁ := congrFun hya i
      rw [h, abs_zero, quarticTruncationMap_apply, mul_eq_zero,
        or_iff_left (card_add_sum_tanh_pos_of_mem_quarticCompactifiedCell hcell i).ne',
        quarticCellPoint_fst] at h₁
      simp [h₁]
    · rcases h.lt_or_gt with h | h <;> simp [h]
  refine ⟨fun i ↦ SignType.sign (a i) * y i, fun i ↦ ?_, funext fun i ↦ ?_⟩
  · rw [← sq_lt_one_iff_abs_lt_one, hsign, sq_lt_one_iff_abs_lt_one, abs_of_nonneg (hy i).1]
    exact (hy i).2
  · have hψ : (fun i ↦ quarticCellTime (SignType.sign (a i) * y i)) = fun i ↦
        quarticCellTime (y i) :=
      funext fun i ↦ by rw [quarticCellTime_apply, hsign, quarticCellTime_apply]
    have h₁ := congrFun hya i
    rw [quarticTruncationMap_apply, quarticCellPoint_fst, quarticCellPoint_snd] at h₁
    rw [quarticTruncationMap_apply, quarticCellPoint_fst, quarticCellPoint_snd, hψ, mul_assoc, h₁,
      sign_mul_abs]

/-- **The truncation map maps the compactified cell onto the omnitruncated cube.** -/
theorem image_quarticTruncationMap_quarticCompactifiedCell :
    quarticTruncationMap '' quarticCompactifiedCell ι = omnitruncatedCube ι := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx ↦
    quarticTruncationMap_mem_omnitruncatedCube hx) fun a ha ↦ ?_
  -- The multiples `c a` for `c < 1` lie in the image of the open cell, and the image is closed.
  have hclosed : IsClosed (quarticTruncationMap '' quarticCompactifiedCell ι) :=
    (isCompact_quarticCompactifiedCell.image continuous_quarticTruncationMap).isClosed
  have hlim : Tendsto (fun c : ℝ ↦ c • a) (𝓝[<] 1) (𝓝 a) := by
    have h : Tendsto (fun c : ℝ ↦ c • a) (𝓝 1) (𝓝 ((1 : ℝ) • a)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hclosed.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
  obtain ⟨y, hy, hya⟩ := exists_quarticTruncationMap_quarticCellPoint_eq (a := c • a) fun S hS ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc.1, ← mul_sum]
    nlinarith [ha S, card_mul_two_mul_card_sub_card_pos hS, hc.1, hc.2]
  exact ⟨_, quarticCellPoint_mem_quarticCompactifiedCell fun i _ ↦ abs_lt.1 (hy i), hya⟩

/-! ### The homeomorphism -/

variable (ι) in
/-- **The compactified unstable cell of the quartic is an omnitruncated cube**: the truncation map
is a homeomorphism from the compactified unstable cell of the origin onto the omnitruncated cube, in
every finite dimension. -/
def quarticCompactifiedCellHomeomorphOmnitruncatedCube :
    quarticCompactifiedCell ι ≃ₜ omnitruncatedCube ι :=
  haveI : CompactSpace (quarticCompactifiedCell ι) :=
    isCompact_iff_compactSpace.1 isCompact_quarticCompactifiedCell
  Continuous.homeoOfEquivCompactToT2
    (f := (Set.BijOn.mk (fun _ ↦ quarticTruncationMap_mem_omnitruncatedCube)
      injOn_quarticTruncationMap
      image_quarticTruncationMap_quarticCompactifiedCell.superset).equiv _)
    ((continuous_quarticTruncationMap.comp continuous_subtypeVal).subtype_mk _)

@[simp]
theorem coe_quarticCompactifiedCellHomeomorphOmnitruncatedCube_apply
    (x : quarticCompactifiedCell ι) :
    (quarticCompactifiedCellHomeomorphOmnitruncatedCube ι x : ι → ℝ) = quarticTruncationMap x :=
  (rfl)

end TauCeti
