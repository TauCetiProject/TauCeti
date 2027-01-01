/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Combinatorics.Incidence.Basic
public import TauCeti.Geometry.Euclidean.ElekesSharir.RichMotions
import TauCeti.LinearAlgebra.AffineSpace.Codimension

/-!
# The lines of Elekes and Sharir

A rotation of the plane `z ↦ u z + b`, `u ≠ 1`, has a fixed point `c = b / (1 - u)` and an angle,
which the real number `t = i (u + 1) / (u - 1)` records (`t = cot (θ / 2)` for `u = exp (i θ)`).
The coordinates `(Re c, Im c, t)` identify the rotations with `ℝ³`. In these coordinates the
rotations that carry a point `p` to a point `q` form a line, and distinct pairs `(p, q)` give
distinct lines. So a rotation that maps `k` points of a finite set `P` into `P` corresponds to a
point on `k` of the `#P ^ 2` lines of `P`.

The number of quadruples `(p, q, r, s)` of points of `P` with `p ≠ q` and `dist p q = dist r s` is
therefore at most `#P ^ 3`, for the translations, plus the sum over `2 ≤ k ≤ #P` of `2 k - 2` times
the number of points of `ℝ³` on at least `k` of these lines
(`Finset.card_distanceQuadruples_le`). This is the reduction of Elekes and Sharir of the distinct
distances problem to a problem on incidences of points and lines in space.

The incidence bounds for lines in `ℝ³` that this reduction feeds need few lines in any plane.
Through every point of `ℝ³` passes exactly one line `esLine p q` for each `p`, so the lines with
the same `p` are pairwise disjoint, and they are not parallel. As two disjoint lines of a plane are
parallel, a plane contains at most one line `esLine p q` for each `p`, and so at most `#P` of the
lines of `P` (`Finset.card_esLines_in_plane_le`).

## Main definitions

* `Circle.rotationCoord u b`: the coordinates in `ℝ³` of the rotation `z ↦ u z + b`.
* `Complex.esLine p q`: the line of `ℝ³` through `((p + q) / 2, 0)` with direction
  `(i (q - p) / 2, 1)`.
* `Finset.esLines P`: the lines `esLine p q` for `p, q ∈ P`.

## Main results

* `Circle.bijOn_rotationCoord`: the coordinates are a bijection from the rotations onto `ℝ³`.
* `Circle.rotationCoord_mem_esLine_iff`: the coordinates of a rotation lie on `esLine p q` if and
  only if the rotation carries `p` to `q`.
* `Finset.card_esLines`: there are `#P ^ 2` lines.
* `Finset.card_filter_rotationCoord_mem_eq`: the number of lines of `P` through the coordinates of
  a rotation is the number of points of `P` it maps into `P`.
* `Finset.card_distanceQuadruples_le`: the reduction of Elekes and Sharir.
* `Complex.existsUnique_mem_esLine`: through every point passes exactly one line `esLine p q` for
  a given `p`.
* `Complex.esLine_parallel_iff`: `esLine p q` and `esLine p' q'` are parallel exactly when
  `q - p = q' - p'`.
* `Finset.card_esLines_in_plane_le`: at most `#P` lines of `P` lie in a plane.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  arXiv:1011.4105, Section 2, in particular Lemma 2.6 and Propositions 2.7 and 2.8. The third
  coordinate used here has the opposite orientation of the angle.
* Larry Guth, *The polynomial method*, lecture notes for MIT 18.S997 (Fall 2012), lecture of
  5 October 2012, Propositions 1 and 2, for the parametrization used here, and Lemma 8.
* György Elekes and Micha Sharir, *Incidences in three dimensions and distinct distances in the
  plane*, Combin. Probab. Comput. 20 (2011), 571–608.
-/

public section

open Complex

namespace Complex

/-- The line of `ℝ³` attached to a pair of points of the plane: it passes through
`((p + q) / 2, 0)` and has direction `(i (q - p) / 2, 1)`. Its points are the coordinates of the
rotations that carry `p` to `q` (`Circle.rotationCoord_mem_esLine_iff`). -/
noncomputable def esLine (p q : ℂ) : AffineSubspace ℝ (Fin 3 → ℝ) :=
  AffineSubspace.mk' ![((p + q) / 2).re, ((p + q) / 2).im, 0]
    (Submodule.span ℝ {![(I * (q - p) / 2).re, (I * (q - p) / 2).im, 1]})

/-- The equation of `esLine p q`: at height `x 2` its point is `(p + q) / 2 + x 2 * i (q - p) / 2`,
in the complex coordinate `x 0 + x 1 * i`. -/
theorem mem_esLine_iff {p q : ℂ} {x : Fin 3 → ℝ} :
    x ∈ esLine p q ↔ (x 0 + x 1 * I : ℂ) = (p + q) / 2 + x 2 * (I * (q - p) / 2) := by
  rw [esLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    have h2 := congrFun ht 2
    simp only [Pi.smul_apply, Matrix.cons_val, vsub_eq_sub, Pi.sub_apply, smul_eq_mul] at h0 h1 h2
    obtain rfl : t = x 2 := by linarith
    apply Complex.ext
    · simp only [add_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero] at h0 ⊢
      linarith
    · simp only [add_im, im_ofReal_mul, ofReal_im, I_im, mul_one, zero_add] at h1 ⊢
      linarith
  · intro h
    refine ⟨x 2, funext fun i ↦ ?_⟩
    have h0 := congrArg re h
    have h1 := congrArg im h
    simp only [add_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero] at h0
    simp only [add_im, im_ofReal_mul, ofReal_im, I_im, mul_one, zero_add] at h1
    fin_cases i <;> simp only [Pi.smul_apply, vsub_eq_sub, Pi.sub_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> linarith

/-- The direction of `esLine p q` is spanned by `(i (q - p) / 2, 1)`. -/
theorem direction_esLine (p q : ℂ) : (esLine p q).direction =
    Submodule.span ℝ {![(I * (q - p) / 2).re, (I * (q - p) / 2).im, 1]} := by
  rw [esLine, AffineSubspace.direction_mk']

/-- `esLine p q` is a line: its direction has dimension one. -/
@[simp]
theorem finrank_direction_esLine (p q : ℂ) : Module.finrank ℝ (esLine p q).direction = 1 := by
  rw [direction_esLine]
  exact finrank_span_singleton fun h ↦ by simpa using congrFun h 2

/-- The line `esLine p q` determines `p` and `q`. -/
@[simp]
theorem esLine_inj {p q p' q' : ℂ} : esLine p q = esLine p' q' ↔ p = p' ∧ q = q' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  -- Compare the points of the two lines at the heights `0` and `1`.
  have key (t : ℝ) :
      (p + q) / 2 + t * (I * (q - p) / 2) = (p' + q') / 2 + t * (I * (q' - p') / 2) := by
    set z : ℂ := (p + q) / 2 + t * (I * (q - p) / 2)
    have hx : ![z.re, z.im, t] ∈ esLine p q := mem_esLine_iff.2 (re_add_im z)
    rw [h, mem_esLine_iff] at hx
    simpa [re_add_im] using hx
  have h0 : p + q = p' + q' := by simpa using key 0
  have h1 : q - p = q' - p' := by
    have := key 1
    refine mul_left_cancel₀ I_ne_zero ?_
    push_cast at this
    linear_combination 2 * this - h0
  exact ⟨by linear_combination (h0 - h1) / 2, by linear_combination (h0 + h1) / 2⟩

/-- The line `esLine p q` is nonempty: it contains `((p + q) / 2, 0)`. -/
theorem nonempty_esLine (p q : ℂ) : (esLine p q : Set (Fin 3 → ℝ)).Nonempty :=
  ⟨![((p + q) / 2).re, ((p + q) / 2).im, 0], mem_esLine_iff.2 (by simp only [Matrix.cons_val,
    re_add_im, ofReal_zero, zero_mul, add_zero])⟩

/-- Two lines `esLine p q` and `esLine p' q'` have the same direction exactly when `q - p` and
`q' - p'` agree. -/
@[simp]
theorem direction_esLine_eq_direction_esLine_iff {p q p' q' : ℂ} :
    (esLine p q).direction = (esLine p' q').direction ↔ q - p = q' - p' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [direction_esLine, direction_esLine, h]⟩
  -- The direction vectors have last coordinate `1`, so each is the only one in its span.
  have hmem : ![(I * (q' - p') / 2).re, (I * (q' - p') / 2).im, 1] ∈ (esLine p q).direction := by
    rw [h, direction_esLine]
    exact Submodule.mem_span_singleton_self _
  rw [direction_esLine, Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  simp only [Pi.smul_apply, Matrix.cons_val, smul_eq_mul, mul_one] at h0 h1 h2
  subst h2
  simp only [one_mul, div_ofNat_re, div_ofNat_im, mul_re, mul_im, I_re, I_im, zero_mul,
    zero_sub, zero_add, sub_re, sub_im] at h0 h1
  apply Complex.ext <;> simp only [sub_re, sub_im] <;> linarith

open scoped Affine in
/-- **Guth–Katz, proof of Proposition 2.8**. The lines `esLine p q` and `esLine p' q'` are parallel
exactly when `q - p` and `q' - p'` agree. In particular `esLine p q` and `esLine p q'` are not
parallel for `q ≠ q'`. -/
@[simp]
theorem esLine_parallel_iff {p q p' q' : ℂ} : esLine p q ∥ esLine p' q' ↔ q - p = q' - p' := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
    direction_esLine_eq_direction_esLine_iff, and_iff_left_iff_imp]
  exact fun _ ↦ iff_of_false ((AffineSubspace.nonempty_iff_ne_bot _).1 (nonempty_esLine p q))
    ((AffineSubspace.nonempty_iff_ne_bot _).1 (nonempty_esLine p' q'))

/-- Through every point `x` of `ℝ³` passes exactly one line `esLine p q` for a given `p`: the
rotations with coordinates `x` carry `p` to one point `q`. -/
theorem existsUnique_mem_esLine (p : ℂ) (x : Fin 3 → ℝ) : ∃! q, x ∈ esLine p q := by
  have hne : (1 + x 2 * I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg re h
  -- Solving the equation of `esLine p q` for `q` gives `q (1 + x₂ i) = 2 c - p (1 - x₂ i)`.
  refine ⟨(2 * (x 0 + x 1 * I) - p * (1 - x 2 * I)) / (1 + x 2 * I), ?_, fun q hq ↦ ?_⟩
  · have hq := div_mul_cancel₀ (2 * (x 0 + x 1 * I) - p * (1 - x 2 * I)) hne
    dsimp only
    rw [mem_esLine_iff]
    linear_combination (-1 / 2 : ℂ) * hq
  · dsimp only at hq
    rw [mem_esLine_iff] at hq
    rw [eq_div_iff hne]
    linear_combination (-2 : ℂ) * hq

/-- **Guth–Katz, proof of Proposition 2.8**. For `q ≠ q'` the lines `esLine p q` and `esLine p q'`
are disjoint. -/
theorem disjoint_esLine {p q q' : ℂ} (h : q ≠ q') :
    Disjoint (esLine p q : Set (Fin 3 → ℝ)) (esLine p q') :=
  Set.disjoint_left.2 fun x hx hx' ↦ h ((existsUnique_mem_esLine p x).unique hx hx')

end Complex

namespace Circle

/-- The coordinates `(Re c, Im c, t)` in `ℝ³` of the rotation `z ↦ u z + b` of the plane, `u ≠ 1`:
its fixed point `c = b / (1 - u)` and the real number `t = i (u + 1) / (u - 1)`, which is
`cot (θ / 2)` for `u = exp (i θ)`. The latter is the negative of the inverse Cayley coordinate
`Complex.inverseCayleyCoord u`. For `u = 1` the divisions by zero give the value `0`. -/
noncomputable def rotationCoord (u : Circle) (b : ℂ) : Fin 3 → ℝ :=
  ![(b / (1 - u)).re, (b / (1 - u)).im, -inverseCayleyCoord u]

/-- The first coordinate of a rotation is the real part of its fixed point. -/
@[simp]
theorem rotationCoord_apply_zero (u : Circle) (b : ℂ) : u.rotationCoord b 0 = (b / (1 - u)).re := by
  simp [rotationCoord]

/-- The second coordinate of a rotation is the imaginary part of its fixed point. -/
@[simp]
theorem rotationCoord_apply_one (u : Circle) (b : ℂ) : u.rotationCoord b 1 = (b / (1 - u)).im := by
  simp [rotationCoord]

/-- The last coordinate of a rotation is the negative of its inverse Cayley coordinate. -/
@[simp]
theorem rotationCoord_apply_two (u : Circle) (b : ℂ) :
    u.rotationCoord b 2 = -inverseCayleyCoord u := by
  simp [rotationCoord]

/-- The first two coordinates of a rotation are its fixed point. -/
theorem rotationCoord_apply_zero_add_apply_one_mul_I (u : Circle) (b : ℂ) :
    (u.rotationCoord b 0 + u.rotationCoord b 1 * I : ℂ) = b / (1 - u) := by
  rw [rotationCoord_apply_zero, rotationCoord_apply_one, re_add_im]

/-- The last coordinate of a rotation, as a complex number. -/
theorem ofReal_rotationCoord_apply_two (u : Circle) (b : ℂ) :
    (u.rotationCoord b 2 : ℂ) = I * (u + 1) / (u - 1) := by
  rw [rotationCoord_apply_two, ofReal_neg, ofReal_inverseCayleyCoord u.norm_coe, ← div_neg, neg_sub,
    add_comm]

/-- **Guth–Katz, Proposition 2.7**. The coordinates of a rotation lie on the line `esLine p q` if
and only if the rotation carries `p` to `q`. -/
theorem rotationCoord_mem_esLine_iff {u : Circle} (hu : u ≠ 1) (b p q : ℂ) :
    u.rotationCoord b ∈ esLine p q ↔ u.rigidMotion b p = q := by
  have hu' : (u : ℂ) ≠ 1 := fun h ↦ hu (Circle.ext h)
  have h1 : (u : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hu'
  have h2 : 1 - (u : ℂ) ≠ 0 := sub_ne_zero.2 hu'.symm
  rw [mem_esLine_iff, rotationCoord_apply_zero_add_apply_one_mul_I, ofReal_rotationCoord_apply_two,
    rigidMotion_apply]
  -- With `i² = -1` the point of the line at the height of `u` is `(q - u p) / (1 - u)`.
  have key : (p + q) / 2 + I * (u + 1) / (u - 1) * (I * (q - p) / 2) = (q - u * p) / (1 - u) := by
    field_simp
    rw [I_sq]
    ring
  rw [key, div_left_inj₀ h2, eq_sub_iff_add_eq, add_comm]

/-- The coordinates are a bijection from the rotations `z ↦ u z + b`, `u ≠ 1`, onto `ℝ³`. -/
theorem bijOn_rotationCoord :
    Set.BijOn (fun g : Circle × ℂ ↦ g.1.rotationCoord g.2) {g | g.1 ≠ 1} Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, fun x _ ↦ ?_⟩
  · -- A rotation is determined by where it carries `0` and `1`, hence by two lines.
    rintro ⟨u, b⟩ hu ⟨v, d⟩ hv h
    have key (p : ℂ) : u.rigidMotion b p = v.rigidMotion d p := by
      refine ((rotationCoord_mem_esLine_iff hv d p _).1 ?_).symm
      rw [← show u.rotationCoord b = v.rotationCoord d from h]
      exact (rotationCoord_mem_esLine_iff hu b p _).2 rfl
    exact Prod.ext_iff.2 (rigidMotion_inj.1 (AffineIsometryEquiv.ext key))
  · -- The rotation with coordinates `(c, t)` has `b = c (1 - u)`, where `u` is the Cayley image
    -- `(t + i) / (t - i)` of `-t`.
    set u : Circle := TauCeti.boundaryCayley (-x 2) with hu
    have hu1 : u ≠ 1 := TauCeti.boundaryCayley_ne_one _
    have hne : 1 - (u : ℂ) ≠ 0 := sub_ne_zero.2 fun h ↦ hu1 (Circle.ext h.symm)
    refine ⟨(u, (x 0 + x 1 * I) * (1 - u)), hu1, ?_⟩
    have h01 := u.rotationCoord_apply_zero_add_apply_one_mul_I ((x 0 + x 1 * I) * (1 - u))
    rw [mul_div_cancel_right₀ _ hne] at h01
    have h2 : u.rotationCoord ((x 0 + x 1 * I) * (1 - u)) 2 = x 2 := by
      rw [rotationCoord_apply_two, hu, TauCeti.coe_boundaryCayley, inverseCayleyCoord_cayley,
        ofReal_re, neg_neg]
    funext i
    fin_cases i
    · simpa using congrArg re h01
    · simpa using congrArg im h01
    · exact h2

end Circle

namespace Finset

open scoped Classical in
/-- The lines of `ℝ³` attached to the pairs of points of a finite set. -/
noncomputable def esLines (P : Finset ℂ) : Finset (AffineSubspace ℝ (Fin 3 → ℝ)) :=
  (P ×ˢ P).image fun x ↦ esLine x.1 x.2

variable {P : Finset ℂ}

/-- A line belongs to `P.esLines` exactly when it is attached to a pair of points of `P`. -/
@[simp]
theorem mem_esLines {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)} :
    ℓ ∈ P.esLines ↔ ∃ p ∈ P, ∃ q ∈ P, esLine p q = ℓ := by
  simp [esLines, and_assoc]

/-- The lines of `P` are lines: their directions have dimension one. -/
theorem finrank_direction_of_mem_esLines {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)} (hℓ : ℓ ∈ P.esLines) :
    Module.finrank ℝ ℓ.direction = 1 := by
  obtain ⟨p, -, q, -, rfl⟩ := mem_esLines.1 hℓ
  exact finrank_direction_esLine p q

variable (P)

/-- A set of `N` points has `N ^ 2` lines. -/
@[simp]
theorem card_esLines : #P.esLines = #P ^ 2 := by
  classical
  rw [esLines, card_image_of_injective _ fun x y h ↦ Prod.ext_iff.2 (esLine_inj.1 h),
    card_product, sq]

/-- **Guth–Katz, Lemma 2.6**. The number of lines of `P` through the coordinates of a rotation is
the number of points of `P` that the rotation maps into `P`. -/
theorem card_filter_rotationCoord_mem_eq {u : Circle} (hu : u ≠ 1) (b : ℂ)
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ u.rotationCoord b ∈ ℓ] :
    #{ℓ ∈ P.esLines | u.rotationCoord b ∈ ℓ} = P.motionCount (u.rigidMotion b) := by
  classical
  rw [motionCount_eq_card_filter]
  symm
  refine card_bij (fun p _ ↦ esLine p (u.rigidMotion b p)) ?_ ?_ ?_
  · intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨mem_esLines.2 ⟨p, hp.1, _, hp.2, rfl⟩,
      (Circle.rotationCoord_mem_esLine_iff hu b _ _).2 rfl⟩
  · exact fun p _ p' _ h ↦ (esLine_inj.1 h).1
  · intro ℓ hℓ
    obtain ⟨hℓ, hmem⟩ := mem_filter.1 hℓ
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_esLines.1 hℓ
    obtain rfl := (Circle.rotationCoord_mem_esLine_iff hu b p q).1 hmem
    exact ⟨p, mem_filter.2 ⟨hp, hq⟩, rfl⟩

/-- The coordinates map the rotations that carry at least `k` points of `P` into `P` bijectively
onto the points of `ℝ³` on at least `k` lines of `P`. -/
theorem bijOn_rotationCoord_richMotions (k : ℕ) :
    Set.BijOn (fun g : Circle × ℂ ↦ g.1.rotationCoord g.2) (P.richMotions k ∩ {g | g.1 ≠ 1})
      (P.esLines.richPoints k) := by
  classical
  have hiff (g : Circle × ℂ) (hg : g.1 ≠ 1) :
      g.1.rotationCoord g.2 ∈ P.esLines.richPoints k ↔ g ∈ P.richMotions k := by
    rw [mem_richPoints, P.card_filter_rotationCoord_mem_eq hg, mem_richMotions]
  refine ⟨fun g hg ↦ (hiff g hg.2).2 hg.1,
    Circle.bijOn_rotationCoord.injOn.mono Set.inter_subset_right, fun x hx ↦ ?_⟩
  obtain ⟨g, hg, rfl⟩ := Circle.bijOn_rotationCoord.surjOn (Set.mem_univ x)
  exact ⟨g, ⟨(hiff g hg).1 hx, hg⟩, rfl⟩

/-- **The reduction of Elekes and Sharir**. The number of quadruples `(p, q, r, s)` of points of
`P` with `p ≠ q` and `dist p q = dist r s` is at most `N ^ 3`, for the translations, plus the sum of
`2 k - 2` times the number of points of `ℝ³` on at least `k` of the `N ^ 2` lines of `P`, over
`2 ≤ k ≤ N`, where `N = #P`. -/
theorem card_distanceQuadruples_le :
    #P.distanceQuadruples ≤
      #P ^ 3 + ∑ k ∈ Icc 2 #P, (2 * k - 2) * (P.esLines.richPoints k).ncard := by
  classical
  have hrot : ∑ k ∈ Icc 2 #P, (2 * k - 2) * (P.esLines.richPoints k).ncard =
      ∑ k ∈ Icc 2 #P, (2 * k - 2) * (P.richMotions k ∩ {g | g.1 ≠ 1}).ncard := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(P.bijOn_rotationCoord_richMotions k).ncard_eq]
  rw [hrot, ← P.card_filter_exists_rigidMotion_eq_sum]
  refine le_trans ?_ (Nat.add_le_add_right P.card_filter_translation_le _)
  refine le_trans (card_le_card fun x hx ↦ ?_) (card_union_le _ _)
  -- The motion of a quadruple is a translation or a rotation.
  obtain ⟨-, -, -, -, hpq, hd⟩ := mem_distanceQuadruples.1 hx
  obtain ⟨g, hg, -⟩ := Circle.existsUnique_rigidMotion_apply_eq hpq hd
  rw [mem_union, mem_filter, mem_filter]
  by_cases h : g.1 = 1
  · exact .inl ⟨hx, g.2, by rwa [h] at hg⟩
  · exact .inr ⟨hx, g, h, hg⟩

/-- **Guth–Katz, Proposition 2.8**. At most `#P` lines of `P` lie in a plane of `ℝ³`, and more
generally in an affine subspace of dimension at most `2`. -/
theorem card_esLines_in_plane_le {S : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hS : Module.finrank ℝ S.direction ≤ 2) [DecidablePred fun ℓ ↦ ℓ ≤ S] :
    #{ℓ ∈ P.esLines | ℓ ≤ S} ≤ #P := by
  classical
  rw [esLines, filter_image]
  refine card_image_le.trans (card_le_card_of_injOn Prod.fst (fun x hx ↦ ?_) ?_)
  · exact (mem_product.1 (mem_filter.1 hx).1).1
  -- Two lines `esLine p q` and `esLine p q'` in `S` with `q ≠ q'` would be disjoint lines of a
  -- plane, hence parallel, which they are not.
  rintro ⟨p, q⟩ hx ⟨p', q'⟩ hx' (rfl : p = p')
  rw [mem_coe, mem_filter] at hx hx'
  by_contra hne
  have hq : q ≠ q' := fun h ↦ hne (by rw [h])
  have hpar := AffineSubspace.parallel_of_le_of_disjoint hx.2 hx'.2 (nonempty_esLine p q)
    (nonempty_esLine p q') (by rw [finrank_direction_esLine]; omega)
    (by rw [finrank_direction_esLine]; omega) (disjoint_esLine hq)
  exact hq (by simpa using esLine_parallel_iff.1 hpar)

end Finset
