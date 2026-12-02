/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.BottSamelson.FixedFlag

import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# The exceptional locus of the word `121` Bott–Samelson variety over the flag manifold

Let `X = {(L₁, P, L) | L₁ ⊆ P₀, L₁ ⊆ P, L ⊆ P}` be the Bott–Samelson variety of the word `121`,
with `L₁, L` lines and `P` a plane of `ℂ³` and `P₀ = span(e₀, e₁)`
(`TauCeti.BottSamelson.initialPlane`), and let `π(L₁, P, L) = (L, P)` be its projection to the
flag manifold of `ℂ³`. This file describes the fibres of `π` and how the moment map
`μ(L₁, P, L) = a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L)` of the diagonal torus
(`TauCeti.BottSamelson.moment`) behaves along them.

* **The fibres of `π`.** The fibre of `π` over a flag `(L, P)` consists of the lines `L₁` of
  `P ∩ P₀`. If `P ≠ P₀`, the planes `P` and `P₀` meet in a line
  (`TauCeti.BottSamelson.finrank_inf_initialPlane`), so the fibre is the single point
  `L₁ = P ∩ P₀` (`TauCeti.BottSamelson.existsUnique_finrank_eq_one_le_initialPlane_le`). If
  `P = P₀`, every line of `P₀` lies in the fibre, a projective line. So the **exceptional locus**
  of `π`, the set of points of `X` sharing their image with another point, is the surface
  `E = {(L₁, P₀, L) | L₁, L ⊆ P₀}`
  (`TauCeti.BottSamelson.exists_ne_finrank_eq_one_le_initialPlane_le_iff`), and `π` maps it onto
  the projective line of flags `(L, P₀)`, each fibre being the projective line of lines of `P₀`.
* **The moment map along the exceptional fibres.** The projector diagonals of the lines of `P₀`
  are the points `(s, 1 - s, 0)`, `s ∈ [0, 1]`, of the segment from `e₀` to `e₁`
  (`TauCeti.BottSamelson.setOf_projectorDiagonal_le_initialPlane_eq_segment`). Hence `μ` maps
  the fibre of `π` over `(L, P₀)` onto the segment of length `√2 |a|` with endpoints
  `μ(e₀, P₀, L)` and `μ(e₁, P₀, L)` (`TauCeti.BottSamelson.setOf_moment_initialPlane_eq_segment`),
  and `μ` is constant on this fibre exactly when `a = 0`
  (`TauCeti.BottSamelson.forall_moment_eq_moment_initialPlane_iff`). At `a = 0` the moment map
  forgets `L₁` everywhere (`TauCeti.BottSamelson.moment_zero_left`): it is the moment map of the
  flag manifold pulled back along `π`, and it collapses each exceptional fibre to a point.
* **The exceptional locus and the segment `z = 0`.** For `b > 0` and `c ≥ 0` a point of `X` lies
  in `E` exactly when its moment value lies in the coordinate plane `z = 0`
  (`TauCeti.BottSamelson.moment_apply_two_eq_zero_iff`): the third diagonal entry of `Π_P`
  vanishes only for `P = P₀`. For nonnegative `a` and `c` the moment image of `E` is the whole
  segment `z = 0` from row `6`, `(b, a + b + c, 0)`, to row `1`, `(a + b + c, b, 0)`, of
  `TauCeti.BottSamelson.fixedMoment`
  (`TauCeti.BottSamelson.setOf_moment_initialPlane_eq_segment_five_zero`); when `b ≥ 0` as well,
  this segment is an edge of the moment hexagon
  (`TauCeti.BottSamelson.momentPolygon_inter_eq_segment_five_zero`). The four fixed flags
  in `E` are rows `1`, `2`, `5` and `6`
  (`TauCeti.BottSamelson.fixedFlag_snd_fst_eq_initialPlane_iff`). Rows `1` and `6` are the
  endpoints of the segment, and for positive `a` and `c` rows `2` and `5` lie strictly inside it
  (`TauCeti.BottSamelson.fixedMoment_one_mem_openSegment`,
  `TauCeti.BottSamelson.fixedMoment_four_mem_openSegment`): the two fixed points whose moment
  values are not vertices of the hexagon both lie in the exceptional locus.

## Main results

* `TauCeti.BottSamelson.existsUnique_finrank_eq_one_le_initialPlane_le`: over a flag `(L, P)`
  with `P ≠ P₀` the fibre of `π` is one point.
* `TauCeti.BottSamelson.exists_ne_finrank_eq_one_le_initialPlane_le_iff`: a point of `X` shares
  its image under `π` with another point exactly when `P = P₀`.
* `TauCeti.BottSamelson.setOf_projectorDiagonal_le_initialPlane_eq_segment`: the projector
  diagonals of the lines of `P₀` form the segment from `e₀` to `e₁`.
* `TauCeti.BottSamelson.setOf_moment_initialPlane_eq_segment`,
  `TauCeti.BottSamelson.forall_moment_eq_moment_initialPlane_iff`: the moment image of an
  exceptional fibre is a segment, a single point exactly when `a = 0`.
* `TauCeti.BottSamelson.moment_apply_two_eq_zero_iff`,
  `TauCeti.BottSamelson.setOf_moment_initialPlane_eq_segment_five_zero`: for `b > 0` and
  `c ≥ 0` the exceptional locus is the preimage of the plane `z = 0`; for `a, c ≥ 0` it maps onto
  the segment from row `6` to row `1` of `fixedMoment` (an edge of the hexagon when `b ≥ 0`).

## References

* R. Bott and H. Samelson, *Applications of the theory of Morse to symmetric spaces*, Amer. J.
  Math. 80 (1958), 964–1029 (the manifolds of a word and their maps to the flag manifold).
* L. Escobar, *Brick manifolds and toric varieties of brick polytopes*, Electron. J. Combin. 23
  (2016), §3.2 (Bott–Samelson varieties inside products of Grassmannians).
-/

public section

noncomputable section

namespace TauCeti.BottSamelson

open Module Set Submodule

/-! ### The fibres of the projection to the flag manifold -/

/-- A plane of `ℂ³` other than `P₀` meets `P₀` in a line. -/
theorem finrank_inf_initialPlane {P : Submodule ℂ (EuclideanSpace ℂ (Fin 3))}
    (hP : finrank ℂ P = 2) (hP₀ : P ≠ initialPlane) : finrank ℂ ↥(P ⊓ initialPlane) = 1 := by
  have := finrank_inf_add_two_eq_of_ne (by simp [hP]) (by simp [finrank_initialPlane]) hP₀
  simp at this
  omega

/-- Over a flag `(L, P)` with `P ≠ P₀`, a line `L₁` lies in the fibre of the projection
`(L₁, P, L) ↦ (L, P)` exactly when it is the line `P ∩ P₀`. -/
theorem le_initialPlane_and_le_iff_eq_inf {L₁ P : Submodule ℂ (EuclideanSpace ℂ (Fin 3))}
    (hL₁ : finrank ℂ L₁ = 1) (hP : finrank ℂ P = 2) (hP₀ : P ≠ initialPlane) :
    L₁ ≤ initialPlane ∧ L₁ ≤ P ↔ L₁ = P ⊓ initialPlane := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ eq_of_le_of_finrank_eq (le_inf h₂ h₁) ?_, ?_⟩
  · rw [hL₁, finrank_inf_initialPlane hP hP₀]
  · rintro rfl
    exact ⟨inf_le_right, inf_le_left⟩

/-- **The fibres of the projection to the flag manifold off the exceptional locus.** For a plane
`P ≠ P₀` of `ℂ³` there is exactly one line `L₁ ⊆ P₀` with `L₁ ⊆ P`, so the projection
`(L₁, P, L) ↦ (L, P)` of the Bott–Samelson variety of the word `121` is injective over the flags
`(L, P)` with `P ≠ P₀`. -/
theorem existsUnique_finrank_eq_one_le_initialPlane_le
    {P : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (hP : finrank ℂ P = 2)
    (hP₀ : P ≠ initialPlane) :
    ∃! L₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)),
      finrank ℂ L₁ = 1 ∧ L₁ ≤ initialPlane ∧ L₁ ≤ P :=
  ⟨P ⊓ initialPlane, ⟨finrank_inf_initialPlane hP hP₀, inf_le_right, inf_le_left⟩,
    fun _ ⟨hL₁, h⟩ ↦ (le_initialPlane_and_le_iff_eq_inf hL₁ hP hP₀).1 h⟩

/-- **The exceptional locus of the projection to the flag manifold.** A point `(L₁, P, L)` of the
Bott–Samelson variety of the word `121` shares its image `(L, P)` under the projection to the
flag manifold with another point exactly when `P = P₀`; then the fibre consists of all the lines
of `P₀`. -/
theorem exists_ne_finrank_eq_one_le_initialPlane_le_iff
    {L₁ P : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (hL₁ : finrank ℂ L₁ = 1)
    (hP : finrank ℂ P = 2) (h₁ : L₁ ≤ initialPlane) (h₂ : L₁ ≤ P) :
    (∃ L₁', L₁' ≠ L₁ ∧ finrank ℂ L₁' = 1 ∧ L₁' ≤ initialPlane ∧ L₁' ≤ P) ↔
      P = initialPlane := by
  refine ⟨fun ⟨L₁', hne, hL₁', h₁', h₂'⟩ ↦ ?_, ?_⟩
  · by_contra hP₀
    exact hne (((le_initialPlane_and_le_iff_eq_inf hL₁' hP hP₀).1 ⟨h₁', h₂'⟩).trans
      ((le_initialPlane_and_le_iff_eq_inf hL₁ hP hP₀).1 ⟨h₁, h₂⟩).symm)
  · rintro rfl
    -- a line of `P₀` spanned by a vector of `P₀` outside `L₁`
    have hlt : L₁ < initialPlane := lt_of_le_of_ne h₁ fun h ↦ by
      rw [h, finrank_initialPlane] at hL₁
      exact absurd hL₁ (by norm_num)
    obtain ⟨v, hv, hvL₁⟩ := IsConcreteLE.exists_of_lt hlt
    have hv₀ : v ≠ 0 := by
      rintro rfl
      exact hvL₁ L₁.zero_mem
    exact ⟨ℂ ∙ v, fun h ↦ hvL₁ (h ▸ mem_span_singleton_self v), finrank_span_singleton hv₀,
      (span_singleton_le_iff_mem _ _).2 hv, (span_singleton_le_iff_mem _ _).2 hv⟩

/-! ### Projector diagonals of the lines of `P₀` -/

/-- The projector diagonal of a line of `P₀` is `(s, 1 - s, 0)` for its first entry `s`. -/
theorem projectorDiagonal_eq_of_le_initialPlane {L₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3))}
    (hL₁ : finrank ℂ L₁ = 1) (h : L₁ ≤ initialPlane) :
    L₁.projectorDiagonal = ![L₁.projectorDiagonal 0, 1 - L₁.projectorDiagonal 0, 0] := by
  have h₂ := projectorDiagonal_two_eq_zero_of_le_initialPlane h
  have hsum := L₁.sum_projectorDiagonal
  rw [Fin.sum_univ_three, hL₁, h₂] at hsum
  ext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast at hsum
    linarith
  · simpa using h₂

/-- **The projector diagonals of the lines of `P₀`** are the points `(s, 1 - s, 0)`,
`s ∈ [0, 1]`: they form the segment from `e₀` to `e₁`. -/
theorem setOf_projectorDiagonal_le_initialPlane_eq_segment :
    {d | ∃ L₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), finrank ℂ L₁ = 1 ∧ L₁ ≤ initialPlane ∧
      L₁.projectorDiagonal = d} = segment ℝ ![1, 0, 0] ![0, 1, 0] := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨L₁, hL₁, h, rfl⟩
    rw [projectorDiagonal_eq_of_le_initialPlane hL₁ h]
    refine ⟨L₁.projectorDiagonal 0, 1 - L₁.projectorDiagonal 0, L₁.projectorDiagonal_nonneg 0,
      sub_nonneg.2 (L₁.projectorDiagonal_le_one 0), add_sub_cancel _ _, ?_⟩
    ext i
    fin_cases i <;> simp
  · rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    -- the line spanned by `(√s, √t, 0)`
    set v : EuclideanSpace ℂ (Fin 3) := !₂[(√s : ℂ), (√t : ℂ), 0]
    have hv : ‖v‖ ^ 2 = 1 := by
      simp [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt hs, Real.sq_sqrt ht,
        hst]
    have hv₀ : v ≠ 0 := by
      rintro h
      simp [h] at hv
    refine ⟨ℂ ∙ v, finrank_span_singleton hv₀,
      (span_singleton_le_iff_mem _ _).2 (mem_initialPlane_iff.2 (by simp [v])), ?_⟩
    ext i
    rw [projectorDiagonal_span_singleton, hv, div_one]
    fin_cases i <;> simp [v, Real.sq_sqrt hs, Real.sq_sqrt ht]

/-! ### The moment map along the exceptional fibres -/

/-- **The moment image of an exceptional fibre.** Over a flag `(L, P₀)` the fibre of the
projection to the flag manifold consists of the triples `(L₁, P₀, L)` for all the lines `L₁` of
`P₀`, and the moment map sends it onto the segment from `a e₀ + w` to `a e₁ + w`, where
`w = b diag(Π_{P₀}) + c diag(Π_L)`. -/
theorem setOf_moment_initialPlane_eq_segment (a b c : ℝ)
    (L : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) :
    {x | ∃ L₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), finrank ℂ L₁ = 1 ∧ L₁ ≤ initialPlane ∧
      moment a b c L₁ initialPlane L = x} =
      segment ℝ (a • ![1, 0, 0] + (b • initialPlane.projectorDiagonal + c • L.projectorDiagonal))
        (a • ![0, 1, 0] + (b • initialPlane.projectorDiagonal + c • L.projectorDiagonal)) := by
  set w := b • initialPlane.projectorDiagonal + c • L.projectorDiagonal
  -- the moment map is the affine map `d ↦ a d + w` of the projector diagonal of `L₁`
  let f : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
    (AffineEquiv.constVAdd ℝ (Fin 3 → ℝ) w).toAffineMap.comp (a • LinearMap.id).toAffineMap
  have hf (d : Fin 3 → ℝ) : f d = a • d + w := by
    simp [f, add_comm]
  have himage : {x | ∃ L₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), finrank ℂ L₁ = 1 ∧
      L₁ ≤ initialPlane ∧ moment a b c L₁ initialPlane L = x} =
      f '' {d | ∃ L₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), finrank ℂ L₁ = 1 ∧
        L₁ ≤ initialPlane ∧ L₁.projectorDiagonal = d} := by
    ext x
    constructor
    · rintro ⟨L₁, hL₁, h, rfl⟩
      exact ⟨_, ⟨L₁, hL₁, h, rfl⟩, by rw [hf, moment_def, add_assoc]⟩
    · rintro ⟨_, ⟨L₁, hL₁, h, rfl⟩, rfl⟩
      exact ⟨L₁, hL₁, h, by rw [hf, moment_def, add_assoc]⟩
  rw [himage, setOf_projectorDiagonal_le_initialPlane_eq_segment, image_segment, hf, hf]

/-- **The moment map is constant along an exceptional fibre exactly when `a = 0`.** Over a flag
`(L, P₀)`, the moment values of all the triples `(L₁, P₀, L)` with `L₁` a line of `P₀` agree
exactly when the weight `a` of the first line vanishes. -/
theorem forall_moment_eq_moment_initialPlane_iff {a b c : ℝ}
    {L : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} :
    (∀ L₁ L₁' : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), finrank ℂ L₁ = 1 → finrank ℂ L₁' = 1 →
      L₁ ≤ initialPlane → L₁' ≤ initialPlane →
        moment a b c L₁ initialPlane L = moment a b c L₁' initialPlane L) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- compare the coordinate lines `ℂ e₀` and `ℂ e₁` of `P₀`
    have hline (i : Fin 3) (hi : i ≠ 2) :
        finrank ℂ (ℂ ∙ EuclideanSpace.single i (1 : ℂ)) = 1 ∧
          (ℂ ∙ EuclideanSpace.single i (1 : ℂ)) ≤ initialPlane :=
      ⟨finrank_span_singleton (by simp),
        (span_singleton_le_iff_mem _ _).2 (mem_initialPlane_iff.2 (by simp [hi.symm]))⟩
    have h₀ := congrFun (h _ _ (hline 0 (by decide)).1 (hline 1 (by decide)).1
      (hline 0 (by decide)).2 (hline 1 (by decide)).2) 0
    simpa [projectorDiagonal_span_singleton] using h₀
  · rintro rfl _ _ _ _ _ _
    simp

/-! ### The exceptional locus and the segment `z = 0` -/

/-- **The exceptional locus is the preimage of the coordinate plane `z = 0`.** For weights
`b > 0` and `c ≥ 0`, a point `(L₁, P, L)` of the Bott–Samelson variety of the word `121` has
moment value in the plane `z = 0` exactly when `P = P₀`, that is, when it lies in the exceptional
locus of the projection to the flag manifold. -/
theorem moment_apply_two_eq_zero_iff {a b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    {L₁ P L : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (hP : finrank ℂ P = 2)
    (h₁ : L₁ ≤ initialPlane) (hLP : L ≤ P) :
    moment a b c L₁ P L 2 = 0 ↔ P = initialPlane := by
  rw [moment_apply, projectorDiagonal_two_eq_zero_of_le_initialPlane h₁, mul_zero, zero_add]
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- the third diagonal entry of `Π_P` vanishes, so `e₀` and `e₁` lie in `P`
    have hP₂ : P.projectorDiagonal 2 = 0 := by
      refine le_antisymm ?_ (P.projectorDiagonal_nonneg 2)
      by_contra hpos
      nlinarith [mul_pos hb (not_le.1 hpos), mul_nonneg hc (L.projectorDiagonal_nonneg 2)]
    have hsum := P.sum_projectorDiagonal
    rw [Fin.sum_univ_three, hP, hP₂] at hsum
    push_cast at hsum
    have h₀ : P.projectorDiagonal 0 = 1 := by
      linarith [P.projectorDiagonal_le_one 0, P.projectorDiagonal_le_one 1]
    have h₁' : P.projectorDiagonal 1 = 1 := by
      linarith [P.projectorDiagonal_le_one 0, P.projectorDiagonal_le_one 1]
    refine (eq_of_le_of_finrank_eq ?_ (by rw [finrank_initialPlane, hP])).symm
    rw [initialPlane_eq_span_image, image_pair, span_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨(projectorDiagonal_eq_one_iff _).1 h₀, (projectorDiagonal_eq_one_iff _).1 h₁'⟩
  · rintro rfl
    rw [projectorDiagonal_two_eq_zero_of_le_initialPlane le_rfl,
      projectorDiagonal_two_eq_zero_of_le_initialPlane hLP]
    ring

/-- **The moment image of the exceptional locus.** For nonnegative `a` and `c`, the moment map
sends the exceptional locus `{(L₁, P₀, L) | L₁, L ⊆ P₀}` onto the segment `z = 0` from row `6`,
`(b, a + b + c, 0)`, to row `1`, `(a + b + c, b, 0)`, of `fixedMoment`. When `b` is also
nonnegative, this segment is an edge of the hexagon `momentPolygon a b c`. -/
theorem setOf_moment_initialPlane_eq_segment_five_zero {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    {x | ∃ L₁ L : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), finrank ℂ L₁ = 1 ∧ finrank ℂ L = 1 ∧
      L₁ ≤ initialPlane ∧ L ≤ initialPlane ∧ moment a b c L₁ initialPlane L = x} =
      segment ℝ (fixedMoment a b c 5) (fixedMoment a b c 0) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨L₁, L, hL₁, hL, h₁, h, rfl⟩
    -- the moment value is `(b + a s + c u, b + a (1 - s) + c (1 - u), 0)`, where `s, u ∈ [0, 1]`
    -- are the first entries of the projector diagonals of `L₁` and `L`
    have e₁ := congrFun (projectorDiagonal_eq_of_le_initialPlane hL₁ h₁)
    have e := congrFun (projectorDiagonal_eq_of_le_initialPlane hL h)
    have hs₀ := L₁.projectorDiagonal_nonneg 0
    have hs₁ := L₁.projectorDiagonal_le_one 0
    have hu₀ := L.projectorDiagonal_nonneg 0
    have hu₁ := L.projectorDiagonal_le_one 0
    rcases (add_nonneg ha hc).eq_or_lt with hac | hac
    · obtain rfl : a = 0 := by linarith
      obtain rfl : c = 0 := by linarith
      convert right_mem_segment ℝ (fixedMoment 0 b 0 5) (fixedMoment 0 b 0 0) using 1
      ext i
      fin_cases i <;> simp [projectorDiagonal_initialPlane, fixedMoment_def]
    · refine ⟨(a * (1 - L₁.projectorDiagonal 0) + c * (1 - L.projectorDiagonal 0)) / (a + c),
        (a * L₁.projectorDiagonal 0 + c * L.projectorDiagonal 0) / (a + c),
        div_nonneg (by nlinarith) hac.le, div_nonneg (by positivity) hac.le,
        by field_simp; ring, ?_⟩
      ext i
      fin_cases i <;> simp [projectorDiagonal_initialPlane, fixedMoment_def, e₁ 1, e₁ 2, e 1,
        e 2] <;> field_simp <;> ring
  · rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    -- take `L₁ = L` the line of `P₀` with projector diagonal `(t, s, 0)`
    have hmem : t • ![(1 : ℝ), 0, 0] + s • ![0, 1, 0] ∈ segment ℝ ![1, 0, 0] ![0, 1, 0] :=
      ⟨t, s, ht, hs, by linarith, rfl⟩
    rw [← setOf_projectorDiagonal_le_initialPlane_eq_segment] at hmem
    obtain ⟨L₀, hL₀, h₀, hd⟩ := hmem
    refine ⟨L₀, L₀, hL₀, hL₀, h₀, h₀, ?_⟩
    ext i
    fin_cases i <;> simp [moment_apply, hd, fixedMoment_def] <;> linear_combination (-b) * hst

/-- The torus-fixed flags in the exceptional locus are those with `P = P₀`: rows `1`, `2`, `5`
and `6` of `fixedMoment`, numbered from `1`. Their moment values lie on the segment `z = 0` from
row `6` to row `1` (an edge of the hexagon when `b ≥ 0`): rows `1` and `6` are its endpoints, and
for positive `a` and `c` rows `2` and `5` lie strictly inside it. -/
theorem fixedFlag_snd_fst_eq_initialPlane_iff (k : Fin 8) :
    (fixedFlag k).2.1 = initialPlane ↔ k ∈ ({0, 1, 4, 5} : Finset (Fin 8)) := by
  have hinj := (span_image_single_injective (𝕜 := ℂ) (ι := Fin 3)).comp Finset.coe_injective
  have hk : (fixedFlagCoords k).2.1 = {0, 1} ↔ k ∈ ({0, 1, 4, 5} : Finset (Fin 8)) := by
    rw [fixedFlagCoords_def]
    revert k
    decide
  rw [← hk, fixedFlag_def, initialPlane_eq_span_image, ← Finset.coe_pair]
  exact hinj.eq_iff

end TauCeti.BottSamelson
