/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The orthogonal complement of a pair of null vectors

Let `b` be a bilinear form and let `x`, `y` be vectors with `b x x = b y y = 0` and `b x y ≠ 0`.
They are linearly independent, for which `b x x = 0` suffices; if `b` is reflexive, it is
nondegenerate on the plane they span, and if `b` is symmetric this plane has inertia indices
`(1, 1)`. So, if a symmetric `b` has indices `(p, q)`, the orthogonal complement of the plane has
indices `(p - 1, q - 1)`, and a reflexive `b` is nondegenerate on it as soon as `b` is. For a
Lorentzian form the complement is positive definite; it is the tangent space of the spheres of a
double null foliation. The form `b` itself may be degenerate.

If the whole space is a plane, every vector `w` is a combination of `x` and `y` with coefficients
given by `b x w` and `b y w`, and `b w w` is a multiple of the product `b x w * b y w`. So the null
vectors are the multiples of `x` and of `y`, and those in a half-plane `b t w < 0` containing `x`
and `y` are their positive multiples.

## Main results

* `LinearMap.BilinForm.linearIndependent_pair_of_null` and
  `LinearMap.BilinForm.finrank_span_pair_eq_two_of_null`: `x` and `y` are linearly independent, so
  they span a plane.
* `LinearMap.BilinForm.restrict_span_pair_nondegenerate_of_null` and
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_span_pair_of_null`: the plane of `x` and `y`.
* `LinearMap.BilinForm.restrict_orthogonal_span_pair_nondegenerate_of_null` and
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_orthogonal_span_pair_of_null`: its orthogonal
  complement.
* `LinearMap.BilinForm.eq_smul_add_smul_of_null` and
  `LinearMap.BilinForm.apply_mul_apply_self_of_null`: vectors of the plane and their squares in
  terms of the pairings with `x` and `y`.
* `LinearMap.BilinForm.exists_pos_eq_smul_of_null`: the two null rays in a half-plane.
-/

public section

open Module QuadraticMap

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {b : LinearMap.BilinForm K V}
  {x y : V}

/-- A null vector `x` and a vector `y` with `b x y ≠ 0` are linearly independent. -/
theorem linearIndependent_pair_of_null (hx : b x x = 0) (hxy : b x y ≠ 0) :
    LinearIndependent K ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  -- Pair `s x + t y` with `x` on the left, and then with `y` on the right.
  have h1 := congrArg (b x) h
  have h2 := congrArg (fun v ↦ b v y) h
  simp only [map_add, map_smul, hx, smul_eq_mul, map_zero, mul_zero, zero_add, mul_eq_zero, hxy,
    or_false] at h1
  simp only [h1, zero_smul, add_zero, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero,
    LinearMap.zero_apply, mul_eq_zero, hxy, or_false] at h2
  exact ⟨h2, h1⟩

/-- A null vector `x` and a vector `y` with `b x y ≠ 0` span a two-dimensional subspace. -/
theorem finrank_span_pair_eq_two_of_null (hx : b x x = 0) (hxy : b x y ≠ 0) :
    finrank K (Submodule.span K {x, y}) = 2 := by
  rw [← Matrix.range_cons_cons_empty x y ![],
    finrank_span_eq_card (linearIndependent_pair_of_null hx hxy), Fintype.card_fin]

/-- A reflexive form is nondegenerate on the plane spanned by two null vectors that are not
orthogonal. -/
theorem restrict_span_pair_nondegenerate_of_null (hr : b.IsRefl) (hx : b x x = 0)
    (hy : b y y = 0) (hxy : b x y ≠ 0) : (b.restrict (Submodule.span K {x, y})).Nondegenerate := by
  have hyx : b y x ≠ 0 := fun h ↦ hxy (hr y x h)
  rw [restrict_nondegenerate_iff_disjoint_orthogonal hr, Submodule.disjoint_def]
  intro z hz hz'
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hz
  obtain ⟨h1, h2⟩ := mem_orthogonal_span_pair_iff.mp hz'
  simp only [map_add, map_smul, hx, hy, smul_eq_mul, mul_zero, zero_add, add_zero, mul_eq_zero,
    hxy, hyx, or_false] at h1 h2
  rw [h1, h2, zero_smul, zero_smul, add_zero]

/-- A reflexive form that is nondegenerate on the whole space is nondegenerate on the orthogonal
complement of two null vectors that are not orthogonal. -/
theorem restrict_orthogonal_span_pair_nondegenerate_of_null [FiniteDimensional K V]
    (hb : b.Nondegenerate) (hr : b.IsRefl) (hx : b x x = 0) (hy : b y y = 0) (hxy : b x y ≠ 0) :
    (b.restrict (b.orthogonal (Submodule.span K {x, y}))).Nondegenerate :=
  nondegenerate_restrict_orthogonal_of_sup_eq_top hr hb.2
    (b.isCompl_orthogonal_of_restrict_nondegenerate hr
      (restrict_span_pair_nondegenerate_of_null hr hx hy hxy)).sup_eq_top

/-- In a plane, a vector is the combination of two null vectors `x`, `y` that are not orthogonal
with coefficients given by its pairings with them. -/
theorem eq_smul_add_smul_of_null (hs : b.IsSymm) (hV : finrank K V = 2) (hx : b x x = 0)
    (hy : b y y = 0) (hxy : b x y ≠ 0) (w : V) :
    w = (b y w / b x y) • x + (b x w / b x y) • y := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have htop : Submodule.span K {x, y} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_pair_eq_two_of_null hx hxy).trans hV.symm)
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp (htop ▸ Submodule.mem_top : w ∈ _)
  simp [hx, hy, hs.eq y x, hxy]

/-- In a plane with two null vectors `x`, `y`, the square of a vector is determined by its pairings
with them: `b x y * b w w = 2 * (b x w * b y w)`. -/
theorem apply_mul_apply_self_of_null (hs : b.IsSymm) (hV : finrank K V = 2) (hx : b x x = 0)
    (hy : b y y = 0) (hxy : b x y ≠ 0) (w : V) :
    b x y * b w w = 2 * (b x w * b y w) := by
  have h := congrArg (fun v ↦ b v w) (eq_smul_add_smul_of_null hs hV hx hy hxy w)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The two null rays in a half-plane.** In a plane, let the null vectors `x`, `y` be not
orthogonal and let `b t x` and `b t y` be negative. Then every null vector `w` with `b t w < 0` is a
positive multiple of `x` or of `y`. -/
theorem exists_pos_eq_smul_of_null (hs : b.IsSymm) (hV : finrank K V = 2) (hx : b x x = 0)
    (hy : b y y = 0) (hxy : b x y ≠ 0) {t w : V} (htx : b t x < 0) (hty : b t y < 0)
    (hw : b w w = 0) (htw : b t w < 0) : ∃ c : K, 0 < c ∧ (w = c • x ∨ w = c • y) := by
  have hw' := eq_smul_add_smul_of_null hs hV hx hy hxy w
  have h := apply_mul_apply_self_of_null hs hV hx hy hxy w
  rw [hw, mul_zero, eq_comm, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero] at h
  rcases h with h | h
  · rw [h, zero_div, zero_smul, add_zero] at hw'
    refine ⟨_, ?_, .inl hw'⟩
    rw [hw', map_smul, smul_eq_mul] at htw
    exact pos_of_mul_neg_left htw htx.le
  · rw [h, zero_div, zero_smul, zero_add] at hw'
    refine ⟨_, ?_, .inr hw'⟩
    rw [hw', map_smul, smul_eq_mul] at htw
    exact pos_of_mul_neg_left htw hty.le

/-- The plane spanned by two null vectors that are not orthogonal has inertia indices `(1, 1)`. -/
theorem sigPos_sigNeg_restrict_span_pair_of_null (hs : b.IsSymm) (hx : b x x = 0)
    (hy : b y y = 0) (hxy : b x y ≠ 0) :
    sigPos (b.restrict (Submodule.span K {x, y})).toQuadraticMap = 1 ∧
      sigNeg (b.restrict (Submodule.span K {x, y})).toQuadraticMap = 1 := by
  set P := Submodule.span K {x, y}
  set Q := (b.restrict P).toQuadraticMap
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hsum : sigPos Q + sigNeg Q = finrank K P :=
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
      ((restrict_span_pair_nondegenerate_of_null hs.isRefl hx hy hxy).toQuadraticMap
        (isSymm_iff_flip.mp (hs.restrict P)))
  have hdim : finrank K P = 2 := finrank_span_pair_eq_two_of_null hx hxy
  have : FiniteDimensional K P := FiniteDimensional.of_finrank_pos (by omega)
  -- The vector `x + t y` has square `2 t b(x, y)`, of either sign.
  have hval (t : K) : ∃ v : P, Q v = t := by
    refine ⟨⟨x + (t / (2 * b x y)) • y, Submodule.mem_span_pair.mpr ⟨1, _, by rw [one_smul]⟩⟩, ?_⟩
    simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, restrict_apply,
      LinearMap.domRestrict_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hx, hy, hs.eq y x, smul_eq_mul]
    field_simp
    ring
  obtain ⟨v, hv⟩ := hval 1
  obtain ⟨w, hw⟩ := hval (-1)
  have hp := QuadraticForm.card_le_sigPos_of_isOrthoᵢ (Q := Q) (v := fun _ : Fin 1 ↦ v)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) fun _ ↦ hv ▸ zero_lt_one
  have hn := QuadraticForm.card_le_sigNeg_of_isOrthoᵢ (Q := Q) (v := fun _ : Fin 1 ↦ w)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) fun _ ↦ hw ▸ neg_one_lt_zero
  rw [Fintype.card_fin] at hp hn
  omega

/-- For a symmetric form of indices `(p, q)`, the orthogonal complement of two null vectors that
are not orthogonal has indices `(p - 1, q - 1)`. -/
theorem sigPos_sigNeg_restrict_orthogonal_span_pair_of_null [FiniteDimensional K V]
    (hs : b.IsSymm) (hx : b x x = 0) (hy : b y y = 0) (hxy : b x y ≠ 0) :
    sigPos (b.restrict (b.orthogonal (Submodule.span K {x, y}))).toQuadraticMap =
        sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (b.orthogonal (Submodule.span K {x, y}))).toQuadraticMap =
        sigNeg b.toQuadraticMap - 1 := by
  have hP := restrict_span_pair_nondegenerate_of_null hs.isRefl hx hy hxy
  obtain ⟨h1, h2⟩ := sigPos_sigNeg_restrict_span_pair_of_null hs hx hy hxy
  rw [sigPos_toQuadraticMap_eq_add_restrict_orthogonal hs.isRefl hP,
    sigNeg_toQuadraticMap_eq_add_restrict_orthogonal hs.isRefl hP, h1, h2]
  omega

end LinearMap.BilinForm
