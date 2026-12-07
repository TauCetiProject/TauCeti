/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Quotient.Basic
public import TauCeti.Topology.Algebra.WeightedProjectiveSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Topology.Algebra.WeightedProjectiveSpace.WeightedSphere

/-!
# Delzant quotients of simplices are weighted projective spaces

Let `(u, c)` be a facet presentation `{y ∈ V* | c j ≤ ⟨y, u j⟩ for every j}` with normals `u j` in
a lattice `N`, mapped to `V` by `i : N →+ V`. Delzant's construction, and Lerman–Tolman's for
labeled polytopes, which runs it on the labeled normals, takes place in `ℂ^ι` with real coordinates
`z_j = q_j + i p_j`: the Delzant quotient `TauCeti.Toric.DelzantQuotient i u c` is the quotient of
the zero level of the moment map of the kernel torus `ker (facetTorusHom i u (2π))` by that torus.

This file treats the presentations whose real normals satisfy exactly one linear relation, with
positive integer weights `W`:

`LinearMap.ker (Fintype.linearCombination ℝ (i ∘ u)) = ℝ ∙ W`.

Simplices are presented this way: if the real normals span `V`, there is one more facet than the
dimension of `V`, and `∑ j, W j • u j = 0` with `W ≠ 0`, then every relation is a multiple of this
one (`TauCeti.Toric.ker_linearCombination_eq_span_singleton`). Examples are the weighted simplices
of `TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic`, with `W = (1, w)`, the labeled
intervals of `TauCeti.Geometry.Toric.Delzant.Quotient.LabeledInterval`, and the labeled
presentation `m • u` of any of these, whose relation is again single, with other weights.

* **The level is a weighted sphere.** The zero level is `∑ j, W j |z_j|² = -2 ∑ j, W j c j`
  (`TauCeti.Toric.mem_delzantLevel_iff_of_ker_eq_span_singleton`,
  `TauCeti.Toric.mem_delzantLevel_iff_sum_norm_sq_of_ker_eq_span_singleton`): the moment map of
  the kernel torus is the component `⟨μ(z), W⟩` of the moment map of the torus `(ℝ / 2πℤ)^ι`.
* **The kernel torus is the weighted circle.** When the normals generate the lattice, the kernel
  torus consists of the angles `(W j • φ)_j` for `φ ∈ ℝ / 2πℤ`
  (`TauCeti.Toric.mem_ker_facetTorusHom_iff_of_ker_eq_span_singleton`). The element of angle `φ`
  acts on `ℂ^ι` by `z_j ↦ e^(-i W j φ) z_j`, the weighted scaling by `e^(-iφ)`.
* **The quotient is `ℙ(W)`.** When moreover the weights are positive and `∑ j, W j c j < 0`, so
  that the weighted sphere is nonempty, two points of the level have the same class exactly when
  they span the same weighted line
  (`TauCeti.Toric.DelzantQuotient.mk_eq_mk_iff_weightedProjectiveSpace_mk_eq`), and `[z] ↦ [z]`
  is a homeomorphism from the Delzant quotient onto the weighted projective space `ℙ(W)`, the
  quotient of `ℂ^ι ∖ 0` by the weighted scalings `c • z = (c ^ W j z_j)_j` of `ℂˣ`
  (`TauCeti.Toric.DelzantQuotient.weightedProjectiveSpaceHomeomorph`). Its inverse sends `[v]` to
  the class of the positive real scaling of `v` lying on the level.
* **The moment map.** Under this homeomorphism the reduced moment map sends `[v]` to the covector
  taking the value `(t ^ W j)² |v_j|² / 2 + c j` on `u j`, where `t > 0` is the scaling with
  `∑ j, W j (t ^ W j)² |v_j|² = -2 ∑ j, W j c j`
  (`DelzantQuotient.reducedMomentMap_weightedProjectiveSpaceHomeomorph_symm_mk_apply`).

No coprimality of the weights is needed, and none is implied: the homeomorphism records only the
topology of the quotient. The kernel torus does not act freely on the level, and its finite
stabilizers, which make the quotient an orbifold, are computed in
`TauCeti.Geometry.Toric.Delzant.Isotropy`.

The convention is the one of `TauCeti.Toric.DelzantQuotient`: the torus acts by
`z_j ↦ e^(-iθ_j) z_j` and the moment map is `⟨μ(z), t⟩ = ∑ j, t_j (|z_j|² / 2 + c_j)`.

## Main results

* `TauCeti.Toric.ker_linearCombination_eq_span_singleton`: the relations between the normals of a
  presentation with one more facet than the dimension are the multiples of one relation.
* `TauCeti.Toric.mem_delzantLevel_iff_of_ker_eq_span_singleton`: the level is a weighted sphere.
* `TauCeti.Toric.mem_ker_facetTorusHom_iff_of_ker_eq_span_singleton`: the kernel torus is the
  weighted circle.
* `TauCeti.Toric.DelzantQuotient.mk_eq_mk_iff_weightedProjectiveSpace_mk_eq`: two points of the
  level have the same class exactly when they span the same weighted line.
* `TauCeti.Toric.DelzantQuotient.weightedProjectiveSpaceHomeomorph`: the Delzant quotient is
  homeomorphic to `ℙ(W)`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 9
  (weighted projective spaces as toric orbifolds).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29 (Delzant's construction).
-/

public section

noncomputable section

open Real

namespace TauCeti.Toric

variable {ι N : Type*} [Fintype ι] [AddCommGroup N] {u : ι → N} {W : ι → ℕ}

/-! ### Presentations with a single relation -/

section Relation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **The relations between the normals of a simplex.** If the real normals `i (u j)` span `V`,
there is one more facet than the dimension of `V`, and the normals satisfy the relation
`∑ j, W j • i (u j) = 0` with nonzero weights `W`, then every relation between them is a multiple
of this one. -/
theorem ker_linearCombination_eq_span_singleton
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (hcard : Fintype.card ι = Module.finrank ℝ V + 1) (hrel : ∑ j, W j • i (u j) = 0)
    (hW : W ≠ 0) :
    LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j)) =
      ℝ ∙ fun j ↦ (W j : ℝ) := by
  have hWmem : (fun j ↦ (W j : ℝ)) ∈ LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j)) :=
    by simpa [Fintype.linearCombination_apply, Nat.cast_smul_eq_nsmul] using hrel
  have hWne : (fun j ↦ (W j : ℝ)) ≠ 0 := fun h ↦
    hW (funext fun j ↦ by simpa using congrFun h j)
  -- By rank–nullity the kernel is a line, and it contains the nonzero vector `W`.
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (Fintype.linearCombination ℝ fun j ↦ i (u j))
  rw [LinearMap.range_eq_top.2 hβ, finrank_top, Module.finrank_fintype_fun_eq_card, hcard]
    at hrank
  refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hWmem)
    ?_).symm
  rw [finrank_span_singleton hWne]
  omega

end Relation

/-! ### The level and the kernel torus -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

variable (hW : LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j)) =
  ℝ ∙ fun j ↦ (W j : ℝ))
include hW

/-- **The level of a simplex is a weighted sphere.** If the relations between the real normals are
the multiples of `W`, a point `z = q + i p` of `ℂ^ι` lies on the zero level of the moment map of the
kernel torus exactly when `∑ j, W j |z_j|² = -2 ∑ j, W j c j`. -/
theorem mem_delzantLevel_iff_of_ker_eq_span_singleton {c : ι → ℝ}
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ delzantLevel i u c ↔
      ∑ j, (W j : ℝ) * (x.1 j ^ 2 + x.2 j ^ 2) = -2 * ∑ j, (W j : ℝ) * c j := by
  have hμ : delzantMomentMap c x (fun j ↦ (W j : ℝ)) =
      (∑ j, (W j : ℝ) * (x.1 j ^ 2 + x.2 j ^ 2)) / 2 + ∑ j, (W j : ℝ) * c j := by
    rw [delzantMomentMap_apply, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [mem_delzantLevel, hW]
  constructor
  · intro h
    linarith [hμ.symm.trans (h _ (Submodule.mem_span_singleton_self _))]
  · intro h t ht
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ht
    rw [map_smul, hμ, smul_eq_mul, h]
    ring

/-- **The kernel torus of a simplex is the weighted circle.** If the normals generate the lattice
and the relations between the real normals are the multiples of `W`, an angle `θ ∈ (ℝ / pℤ)^ι`
lies in the kernel of `facetTorusHom` exactly when `θ = (W j • φ)_j` for some `φ ∈ ℝ / pℤ`. -/
theorem mem_ker_facetTorusHom_iff_of_ker_eq_span_singleton
    (hu : Function.Surjective (Fintype.linearCombination ℤ u)) {p : ℝ}
    {θ : ι → AddCircle p} :
    θ ∈ (facetTorusHom i u p).ker ↔ ∃ φ : AddCircle p, θ = fun j ↦ W j • φ := by
  have hcoe (s : ℝ) : (fun j ↦ ((s • fun j ↦ (W j : ℝ)) j : AddCircle p)) =
      fun j ↦ W j • (s : AddCircle p) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  rw [← SetLike.mem_coe, coe_ker_facetTorusHom hu, hW]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ht
    exact ⟨s, hcoe s⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective φ
    exact ⟨s • fun j ↦ (W j : ℝ), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      hcoe s⟩

/-- **The level of a simplex in complex coordinates.** If the relations between the real normals are
the multiples of `W`, a point `z = q + i p` of `ℂ^ι` lies on the level exactly when
`∑ j, W j |z_j|² = -2 ∑ j, W j c j`. -/
theorem mem_delzantLevel_iff_sum_norm_sq_of_ker_eq_span_singleton {c : ι → ℝ}
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ delzantLevel i u c ↔
      ∑ j, (W j : ℝ) * ‖(complexEuclideanEquivRealProd ι).symm x j‖ ^ 2 =
        -2 * ∑ j, (W j : ℝ) * c j := by
  rw [mem_delzantLevel_iff_of_ker_eq_span_singleton hW]
  simp [complexEuclideanEquivRealProd_symm_apply, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The complex coordinates of a point of the level of a simplex do not all vanish, when the
weighted sphere `∑ j, W j |z_j|² = -2 ∑ j, W j c j` has nonzero radius. -/
theorem complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel {c : ι → ℝ}
    (hc : ∑ j, (W j : ℝ) * c j ≠ 0) {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : x ∈ delzantLevel i u c) :
    ⇑((complexEuclideanEquivRealProd ι).symm x) ≠ 0 := by
  intro h
  rw [mem_delzantLevel_iff_sum_norm_sq_of_ker_eq_span_singleton hW, h] at hx
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero] at hx
  exact hc (by linarith)

/-! ### Weighted scalings of points of the level -/

omit hW in
/-- The element `(W j • φ)_j` of the torus multiplies the complex coordinates by the weighted
scaling by `e^(-iφ)`. -/
private theorem complexEuclideanEquivRealProd_symm_weightedAngle_vadd {c : ι → ℝ} (φ : ℝ)
    (x : delzantLevel i u c) :
    ⇑((complexEuclideanEquivRealProd ι).symm
        ↑((fun j ↦ W j • (φ : AddCircle (2 * π))) +ᵥ x)) =
      weightedScale W (Circle.toUnits (Circle.exp (-φ)))
        ⇑((complexEuclideanEquivRealProd ι).symm x) := by
  have hθ : (fun j ↦ W j • (φ : AddCircle (2 * π))) =
      fun j ↦ ((fun j ↦ (W j : ℝ) * φ) j : AddCircle (2 * π)) := by
    funext j
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  funext j
  rw [coe_vadd_delzantLevel, hθ, torusRotation_coe,
    complexEuclideanEquivRealProd_symm_weightRotation_apply]
  push_cast
  rw [← Complex.exp_mul_I]
  simp [Circle.coe_exp, ← Complex.exp_natCast_mul, Complex.exp_neg, mul_assoc]

/-- The weighted norm of a point of the level, read through its complex coordinates. -/
private theorem scaledWeightedNormSq_one_of_mem_delzantLevel {c : ι → ℝ}
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ delzantLevel i u c) :
    scaledWeightedNormSq W ⇑((complexEuclideanEquivRealProd ι).symm x) 1 =
      -2 * ∑ j, (W j : ℝ) * c j := by
  rw [mem_delzantLevel_iff_sum_norm_sq_of_ker_eq_span_singleton hW] at hx
  rw [scaledWeightedNormSq_def]
  simpa using hx

namespace DelzantQuotient

variable {c : ι → ℝ} (hu : Function.Surjective (Fintype.linearCombination ℤ u))

include hu in
/-- **The Delzant quotient of a simplex identifies weighted lines.** If the normals generate the
lattice, the relations between the real normals are the multiples of `W` and
`∑ j, W j c j ≠ 0`, two points `x` and `y` of the level have the same class in the Delzant
quotient exactly when their complex coordinates span the same line of the weighted projective
space `ℙ(W)`. -/
theorem mk_eq_mk_iff_weightedProjectiveSpace_mk_eq (hc : ∑ j, (W j : ℝ) * c j ≠ 0)
    {x y : delzantLevel i u c} :
    mk x = mk y ↔
      WeightedProjectiveSpace.mk W ⇑((complexEuclideanEquivRealProd ι).symm x)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel hW hc x.property) =
        WeightedProjectiveSpace.mk W ⇑((complexEuclideanEquivRealProd ι).symm y)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel hW hc y.property) := by
  rw [mk_eq_mk_iff, WeightedProjectiveSpace.mk_eq_mk_iff]
  constructor
  · -- The kernel torus is the weighted circle, which acts by weighted scalings.
    rintro ⟨θ, hθ, rfl⟩
    obtain ⟨φ, rfl⟩ := (mem_ker_facetTorusHom_iff_of_ker_eq_span_singleton hW hu).1 hθ
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective φ
    exact ⟨Circle.toUnits (Circle.exp (-s)),
      (complexEuclideanEquivRealProd_symm_weightedAngle_vadd s y).symm⟩
  · -- A weighted scaling between two points of the level has modulus one, so it is the action of
    -- an element of the weighted circle.
    rintro ⟨d, hd⟩
    -- Some coordinate of `y` of positive weight is nonzero, as the weighted norm of `y` is not `0`.
    have hy := scaledWeightedNormSq_one_of_mem_delzantLevel hW y.property
    rw [scaledWeightedNormSq_def] at hy
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hy.trans_ne (mul_ne_zero (by norm_num) hc))
    have hWj : W j ≠ 0 := fun h ↦ hj (by simp [h])
    have hyj : (complexEuclideanEquivRealProd ι).symm y j ≠ 0 := fun h ↦ hj (by simp [h])
    have hnorm : ‖(d : ℂ)‖ = 1 := by
      have h := scaledWeightedNormSq_weightedScale (W := W) d
        (⇑((complexEuclideanEquivRealProd ι).symm y)) 1
      rw [hd, scaledWeightedNormSq_one_of_mem_delzantLevel hW x.property, one_mul,
        ← scaledWeightedNormSq_one_of_mem_delzantLevel hW y.property] at h
      exact (strictMonoOn_scaledWeightedNormSq hWj hyj).injOn (norm_nonneg _) zero_le_one h.symm
    have hd' : d = Circle.toUnits (Circle.exp (-(-Complex.arg d))) := by
      ext
      rw [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, neg_neg]
      simpa [hnorm] using (Complex.norm_mul_exp_arg_mul_I (d : ℂ)).symm
    refine ⟨fun j ↦ W j • ((-Complex.arg d : ℝ) : AddCircle (2 * π)),
      (mem_ker_facetTorusHom_iff_of_ker_eq_span_singleton hW hu).2 ⟨_, rfl⟩,
      Subtype.ext ((complexEuclideanEquivRealProd _).symm.injective (PiLp.ext fun j ↦ ?_))⟩
    have h := congrFun
      (complexEuclideanEquivRealProd_symm_weightedAngle_vadd (W := W) (-Complex.arg d) y) j
    rw [← hd', hd] at h
    exact h

variable (hc : ∑ j, (W j : ℝ) * c j < 0)

omit hW in
include hc in
/-- The radius `-2 ∑ j, W j c j` of the weighted sphere is positive. -/
private theorem levelRadius_pos : 0 < -2 * ∑ j, (W j : ℝ) * c j := by
  linarith

omit hW in
/-- The positive real scaling of a nonzero vector onto the weighted sphere
`∑ j, W j |z_j|² = -2 ∑ j, W j c j`, as a unit of `ℂ`. -/
private def levelUnit (hWpos : ∀ j, W j ≠ 0) (v : {v : ι → ℂ // v ≠ 0}) : ℂˣ :=
  Units.mk0 ((weightedSphereScale hWpos (levelRadius_pos hc) v : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (weightedSphereScale_pos hWpos (levelRadius_pos hc) v).ne')

/-- The point of the level spanning the same weighted line as a nonzero vector `v`: the positive
real scaling of `v` lying on the level. -/
private def levelPoint (hWpos : ∀ j, W j ≠ 0) (v : {v : ι → ℂ // v ≠ 0}) :
    delzantLevel i u c :=
  ⟨complexEuclideanEquivRealProd ι (WithLp.toLp 2 fun j ↦
      (levelUnit hc hWpos v : ℂ) ^ W j * v.val j), by
    rw [mem_delzantLevel_iff_sum_norm_sq_of_ker_eq_span_singleton hW,
      ContinuousLinearEquiv.symm_apply_apply]
    refine .trans (Finset.sum_congr rfl fun j _ ↦ ?_) ((scaledWeightedNormSq_def _ _ _).symm.trans
      (scaledWeightedNormSq_weightedSphereScale hWpos (levelRadius_pos hc) v))
    simp only [levelUnit, Units.val_mk0, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (weightedSphereScale_pos hWpos (levelRadius_pos hc) v)]
    ring⟩

omit hu in
/-- The complex coordinates of `levelPoint v` are the weighted scaling of `v` by its positive
real scaling onto the level. -/
private theorem complexEuclideanEquivRealProd_symm_levelPoint (hWpos : ∀ j, W j ≠ 0)
    (v : {v : ι → ℂ // v ≠ 0}) :
    ⇑((complexEuclideanEquivRealProd ι).symm (levelPoint hW hc hWpos v)) =
      weightedScale W (levelUnit hc hWpos v) v.val := by
  funext j
  simp [levelPoint]

omit hu in
private theorem continuous_levelPoint (hWpos : ∀ j, W j ≠ 0) :
    Continuous (levelPoint hW hc hWpos) := by
  have hs := continuous_weightedSphereScale hWpos (levelRadius_pos hc)
  refine Continuous.subtype_mk ((complexEuclideanEquivRealProd ι).continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))) _
  exact ((Complex.continuous_ofReal.comp hs).pow _).mul
    ((continuous_apply j).comp continuous_subtypeVal)

include hu in
/-- The class of `levelPoint v` does not change under weighted scalings of `v`. -/
private theorem mk_levelPoint_weightedScale (hWpos : ∀ j, W j ≠ 0) (d : ℂˣ)
    (v : {v : ι → ℂ // v ≠ 0}) :
    mk (levelPoint hW hc hWpos ⟨weightedScale W d v, weightedScale_ne_zero _ v.property⟩) =
      mk (levelPoint hW hc hWpos v) := by
  rw [mk_eq_mk_iff_weightedProjectiveSpace_mk_eq hW hu hc.ne,
    WeightedProjectiveSpace.mk_eq_mk_iff]
  refine ⟨levelUnit hc hWpos ⟨weightedScale W d v, weightedScale_ne_zero _ v.property⟩ * d *
      (levelUnit hc hWpos v)⁻¹, ?_⟩
  rw [complexEuclideanEquivRealProd_symm_levelPoint, complexEuclideanEquivRealProd_symm_levelPoint,
    ← weightedScale_mul, ← weightedScale_mul, inv_mul_cancel_right]

/-- **The Delzant quotient of a simplex is a weighted projective space.** If the normals generate
the lattice, the relations between the real normals are the multiples of the positive weights `W`
and `∑ j, W j c j < 0`, then the map `[z] ↦ [z]` from the Delzant quotient, the quotient of the
weighted sphere `∑ j, W j |z_j|² = -2 ∑ j, W j c j` of `ℂ^ι` by the circle acting with the weights
`W`, to the weighted projective space `ℙ(W)` is a homeomorphism. Its inverse sends `[v]` to the
class of the positive real scaling of `v` lying on the weighted sphere. -/
def weightedProjectiveSpaceHomeomorph (hWpos : ∀ j, W j ≠ 0) :
    DelzantQuotient i u c ≃ₜ WeightedProjectiveSpace ℂ W where
  toFun := lift (fun x ↦ WeightedProjectiveSpace.mk W ⇑((complexEuclideanEquivRealProd ι).symm x)
      (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel hW hc.ne x.property))
    fun _ hθ x ↦
      (mk_eq_mk_iff_weightedProjectiveSpace_mk_eq hW hu hc.ne).1 (mk_vadd_of_mem_ker hθ x)
  invFun := WeightedProjectiveSpace.lift _ (fun v ↦ mk (levelPoint hW hc hWpos v))
    fun d v ↦ mk_levelPoint_weightedScale hW hu hc hWpos d v
  left_inv q := by
    induction q using DelzantQuotient.inductionOn with | h x =>
    rw [lift_mk, WeightedProjectiveSpace.lift_mk,
      mk_eq_mk_iff_weightedProjectiveSpace_mk_eq hW hu hc.ne, WeightedProjectiveSpace.mk_eq_mk_iff]
    exact ⟨_, (complexEuclideanEquivRealProd_symm_levelPoint hW hc hWpos
      ⟨_, complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel hW hc.ne x.property⟩).symm⟩
  right_inv p := by
    induction p using WeightedProjectiveSpace.inductionOn with | h v hv =>
    rw [WeightedProjectiveSpace.lift_mk, lift_mk, WeightedProjectiveSpace.mk_eq_mk_iff]
    exact ⟨_, (complexEuclideanEquivRealProd_symm_levelPoint hW hc hWpos ⟨v, hv⟩).symm⟩
  continuous_toFun := continuous_lift _ (WeightedProjectiveSpace.continuous_mk _ (by fun_prop) _)
  continuous_invFun :=
    WeightedProjectiveSpace.continuous_lift _ _
      (continuous_mk.comp (continuous_levelPoint hW hc hWpos))

/-- The homeomorphism `weightedProjectiveSpaceHomeomorph` sends the class of `z = q + i p` to the
weighted line `[z]`. -/
@[simp]
theorem weightedProjectiveSpaceHomeomorph_mk (hWpos : ∀ j, W j ≠ 0) (x : delzantLevel i u c) :
    weightedProjectiveSpaceHomeomorph hW hu hc hWpos (mk x) =
      WeightedProjectiveSpace.mk W ⇑((complexEuclideanEquivRealProd ι).symm x)
        (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel hW hc.ne x.property) :=
  lift_mk _ _ x

/-- The inverse of `weightedProjectiveSpaceHomeomorph` sends the weighted line `[z]` of
`z = q + i p` to the class of `(q, p)`. -/
@[simp]
theorem weightedProjectiveSpaceHomeomorph_symm_mk (hWpos : ∀ j, W j ≠ 0) (x : delzantLevel i u c) :
    (weightedProjectiveSpaceHomeomorph hW hu hc hWpos).symm
        (WeightedProjectiveSpace.mk W ⇑((complexEuclideanEquivRealProd ι).symm x)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel hW hc.ne x.property)) =
      mk x :=
  (weightedProjectiveSpaceHomeomorph hW hu hc hWpos).symm_apply_eq.2
    (weightedProjectiveSpaceHomeomorph_mk hW hu hc hWpos x).symm

/-- The inverse of `weightedProjectiveSpaceHomeomorph` sends the weighted line `[v]` to the class
of the positive real scaling of `v` lying on the level. -/
private theorem weightedProjectiveSpaceHomeomorph_symm_mk_eq_mk_levelPoint
    (hWpos : ∀ j, W j ≠ 0) {v : ι → ℂ} (hv : v ≠ 0) :
    (weightedProjectiveSpaceHomeomorph hW hu hc hWpos).symm (WeightedProjectiveSpace.mk _ v hv) =
      mk (levelPoint hW hc hWpos ⟨v, hv⟩) := by
  rw [Homeomorph.symm_apply_eq, weightedProjectiveSpaceHomeomorph_mk,
    WeightedProjectiveSpace.mk_eq_mk_iff]
  exact ⟨(levelUnit hc hWpos ⟨v, hv⟩)⁻¹, by
    rw [complexEuclideanEquivRealProd_symm_levelPoint, weightedScale_inv_weightedScale]⟩

/-- **The moment map of `ℙ(W)`.** Under `weightedProjectiveSpaceHomeomorph`, the reduced moment
map of the residual torus sends the weighted line `[v]` to the covector taking the value
`(t ^ W j)² |v_j|² / 2 + c j` on the normal `u j`, where `t > 0` is the real scaling of `v` onto
the weighted sphere: `∑ j, W j (t ^ W j)² |v_j|² = -2 ∑ j, W j c j`. Such a `t` exists and is
unique (`TauCeti.existsUnique_pos_scaledWeightedNormSq_eq`). -/
theorem reducedMomentMap_weightedProjectiveSpaceHomeomorph_symm_mk_apply [FiniteDimensional ℝ V]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (hWpos : ∀ j, W j ≠ 0) {v : ι → ℂ} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t)
    (hvt : ∑ j, (W j : ℝ) * (t ^ W j) ^ 2 * ‖v j‖ ^ 2 = -2 * ∑ j, (W j : ℝ) * c j) (j : ι) :
    reducedMomentMap hβ ((weightedProjectiveSpaceHomeomorph hW hu hc hWpos).symm
        (WeightedProjectiveSpace.mk _ v hv)) (i (u j)) =
      (t ^ W j) ^ 2 * ‖v j‖ ^ 2 / 2 + c j := by
  rw [weightedProjectiveSpaceHomeomorph_symm_mk_eq_mk_levelPoint, reducedMomentMap_mk_apply]
  -- The coordinates of `levelPoint v` are the weighted scaling of `v` by `t`.
  have hs : weightedSphereScale hWpos (levelRadius_pos hc) ⟨v, hv⟩ = t :=
    weightedSphereScale_eq hWpos _ _ ht ((scaledWeightedNormSq_def _ _ _).trans hvt)
  have h := congrArg (‖·‖ ^ 2)
    (congrFun (complexEuclideanEquivRealProd_symm_levelPoint hW hc hWpos ⟨v, hv⟩) j)
  simp only [complexEuclideanEquivRealProd_symm_apply, Complex.sq_norm, Complex.normSq_add_mul_I,
    weightedScale_apply, levelUnit, Units.val_mk0, hs] at h
  rw [h, ← Complex.sq_norm]
  simp [abs_of_pos ht, mul_pow]

end DelzantQuotient

end TauCeti.Toric
