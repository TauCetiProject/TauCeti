/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Quotient.Basic
public import TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic
public import TauCeti.Topology.Algebra.WeightedProjectiveSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Isotropy
import TauCeti.Topology.Algebra.WeightedProjectiveSpace.WeightedSphere

/-!
# The Delzant quotient of the weighted simplex is a weighted projective space

Let `Δ_(w, a)` be the weighted simplex `{y | 0 ≤ y (e k) for every k, ∑ k, w k y (e k) ≤ a}` of
size `a > 0` and positive integer weights `w k`, presented by the normals `e k` and `-w` of
`ℤ^κ` with support constants `0` and `-a` (`TauCeti.Toric.weightedSimplexNormal`,
`TauCeti.Toric.simplexSupport`). Its facets are indexed by `Option κ`, so Delzant's construction
(`TauCeti.Toric.DelzantQuotient`) takes place in `ℂ^(Option κ)`, with real coordinates
`z_o = q_o + i p_o`. The level is the weighted sphere `|z_none|² + ∑ k, w k |z_k|² = 2a` and the
kernel torus is the circle acting with the weights `(1, w)`
(`TauCeti.Toric.mem_delzantLevel_weightedSimplex_iff`,
`TauCeti.Toric.mem_ker_facetTorusHom_weightedSimplex_iff`). This file identifies the quotient with
the weighted projective space `ℙ(1, w₁, …, wₙ)`: the quotient of the nonzero vectors of
`ℂ^(Option κ)` by the weighted scaling `c • z = (c z_none, c ^ (w k) z_k)` of `ℂˣ`
(`TauCeti.WeightedProjectiveSpace ℂ (weightedSimplexWeight w)`).

* **One circle orbit on each weighted line.** Each nonzero vector `v` has exactly one positive
  real scaling on each weighted sphere, and it depends continuously on `v`
  (`TauCeti.existsUnique_pos_scaledWeightedNormSq_eq`, `TauCeti.continuous_weightedSphereScale`).
  For the weights `W = (1, w)` and the sphere `∑ o, W o |z_o|² = 2a` this is the level. Two
  points of the level related by a weighted scaling `c` therefore have `|c| = 1`, and the scaling
  by `c = e^(iφ)` is the action of the element of the kernel torus with angle `-φ`. Hence two
  points of the level have the same class in the Delzant quotient exactly when they span the same
  weighted line (`TauCeti.Toric.DelzantQuotient.mk_eq_mk_iff_weightedProjectiveSpace_mk_eq`).
* **The quotient is `ℙ(1, w)`.** So `z ↦ [z]` descends to a homeomorphism from the Delzant quotient
  onto the weighted projective space, whose inverse sends `[v]` to the class of the positive real
  scaling of `v` lying on the level
  (`TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph`). For unit weights, followed by
  `TauCeti.WeightedProjectiveSpace.homeomorphProjectivization`, it is again `[z] ↦ [z]`, the
  identification of the Delzant quotient of the standard simplex with `ℂPⁿ` of
  `TauCeti.Toric.DelzantQuotient.simplexHomeomorph`.
* **The moment map.** Under this homeomorphism the reduced moment map of the residual torus sends
  `[v]` to the covector with coordinates `(t ^ w k)² |v_(some k)|² / 2`, where `t > 0` is the
  scaling with `∑ o, W o (t ^ W o)² |v_o|² = 2a`
  (`TauCeti.Toric.DelzantQuotient.reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply`).

The homeomorphism records only the topology of the quotient. The points of `ℙ(1, w)` over the
vertex `(a / w p) e p*` of the weighted simplex have isotropy of order `w p` in the kernel torus
(`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj`), and
these finite stabilizers are not erased. No coprimality of the weights is needed: the kernel torus
is a circle for all weights, because the weight of `z_none` is `1`.

The convention is the one of `TauCeti.Toric.DelzantQuotient`: the torus acts by
`z_o ↦ e^(-iθ_o) z_o` and the moment map is `⟨μ(z), t⟩ = ∑ o, t_o (|z_o|² / 2 + c_o)`.

## Main definitions

* `TauCeti.Toric.weightedSimplexWeight w`: the weights `(1, w)` of `ℙ(1, w)`, indexed by
  `Option κ`.
* `TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph`: the homeomorphism from the Delzant
  quotient of the weighted simplex onto `ℙ(1, w)`, by `[z] ↦ [z]`.

## Main results

* `TauCeti.Toric.mem_delzantLevel_weightedSimplex_iff_sum_norm_sq`: the level in complex
  coordinates.
* `TauCeti.Toric.DelzantQuotient.mk_eq_mk_iff_weightedProjectiveSpace_mk_eq`: two points of the
  level have the same class exactly when they span the same weighted line.
* `TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph_mk`: the homeomorphism sends the class of
  `z = q + i p` to the weighted line `[z]`.
* `TauCeti.Toric.DelzantQuotient.reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply`: the
  reduced moment map of `ℙ(1, w)`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 9
  (weighted projective spaces as toric orbifolds).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29 (Delzant's construction).
-/

public section

noncomputable section

open Complex (I)
open Real Set Filter Topology

namespace TauCeti.Toric

variable {κ : Type*}

/-- The weights `(1, w)` of the weighted projective space `ℙ(1, w)`, indexed by `Option κ`: the
weight `1` of the homogeneous coordinate `none` and the weight `w k` of the coordinate `some k`.
-/
def weightedSimplexWeight (w : κ → ℕ) : Option κ → ℕ
  | none => 1
  | some k => w k

@[simp]
theorem weightedSimplexWeight_none (w : κ → ℕ) : weightedSimplexWeight w none = 1 :=
  (rfl)

@[simp]
theorem weightedSimplexWeight_some (w : κ → ℕ) (k : κ) : weightedSimplexWeight w (some k) = w k :=
  (rfl)

theorem weightedSimplexWeight_ne_zero {w : κ → ℕ} (hw : ∀ k, w k ≠ 0) (o : Option κ) :
    weightedSimplexWeight w o ≠ 0 := by
  cases o with
  | none => exact one_ne_zero
  | some k => exact hw k

variable [Fintype κ] {w : κ → ℕ} {a : ℝ}

variable [DecidableEq κ]

/-! ### The level in complex coordinates -/

/-- **The level of the weighted simplex in complex coordinates.** A point `z = q + i p` of
`ℂ^(Option κ)` lies on the level of the weighted simplex of size `a` exactly when
`∑ o, W o |z_o|² = 2a`, for the weights `W = (1, w)`. -/
theorem mem_delzantLevel_weightedSimplex_iff_sum_norm_sq
    {x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)} :
    x ∈ delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a) ↔
      ∑ o, (weightedSimplexWeight w o : ℝ) *
          ‖(complexEuclideanEquivRealProd (Option κ)).symm x o‖ ^ 2 = 2 * a := by
  rw [mem_delzantLevel_weightedSimplex_iff, Fintype.sum_option]
  simp [complexEuclideanEquivRealProd_symm_apply, Complex.sq_norm, Complex.normSq_add_mul_I]

/-! ### Weighted scalings of points of the level -/

/-- The angle `(W o φ)_o ∈ (ℝ / 2πℤ)^(Option κ)` of the weighted circle, for the weights
`W = (1, w)`; it lies in the kernel torus of the weighted simplex. -/
private def weightedAngle (w : κ → ℕ) (φ : ℝ) : Option κ → AddCircle (2 * π) :=
  fun o ↦ ((weightedSimplexWeight w o * φ : ℝ) : AddCircle (2 * π))

omit [Fintype κ] [DecidableEq κ] in
private theorem weightedAngle_none (φ : ℝ) : weightedAngle w φ none = φ := by
  simp only [weightedAngle, weightedSimplexWeight_none, Nat.cast_one, one_mul]

omit [Fintype κ] [DecidableEq κ] in
private theorem weightedAngle_some (φ : ℝ) (k : κ) :
    weightedAngle w φ (some k) = w k • (φ : AddCircle (2 * π)) := by
  simp only [weightedAngle, weightedSimplexWeight_some]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

omit [Fintype κ] [DecidableEq κ] in
private theorem weightedAngle_eq (φ : ℝ) :
    weightedAngle w φ = fun o ↦ ((fun o ↦ weightedSimplexWeight w o * φ) o : AddCircle (2 * π)) :=
  (rfl)

private theorem weightedAngle_mem_ker (φ : ℝ) :
    weightedAngle w φ ∈
      (facetTorusHom ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (2 * π)).ker :=
  mem_ker_facetTorusHom_weightedSimplex_iff.2 fun k ↦ by
    rw [weightedAngle_some, weightedAngle_none]

/-- The weighted circle element of angle `φ` multiplies the complex coordinates by the weighted
scaling by `e^(-iφ)`. -/
private theorem complexEuclideanEquivRealProd_symm_weightedAngle_vadd (φ : ℝ)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    ⇑((complexEuclideanEquivRealProd (Option κ)).symm ↑(weightedAngle w φ +ᵥ x)) =
      weightedScale (weightedSimplexWeight w) (Circle.toUnits (Circle.exp (-φ)))
        ⇑((complexEuclideanEquivRealProd (Option κ)).symm x) := by
  funext o
  rw [coe_vadd_delzantLevel, weightedAngle_eq, torusRotation_coe,
    complexEuclideanEquivRealProd_symm_weightRotation_apply]
  push_cast
  rw [← Complex.exp_mul_I]
  simp [Circle.coe_exp, ← Complex.exp_natCast_mul, Complex.exp_neg, mul_assoc]

/-- The complex coordinates of a point of the level of the weighted simplex of size `a > 0` do not
all vanish. -/
theorem complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex
    (ha : 0 < a) {x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)}
    (hx : x ∈ delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    ⇑((complexEuclideanEquivRealProd (Option κ)).symm x) ≠ 0 := by
  intro h
  rw [mem_delzantLevel_weightedSimplex_iff_sum_norm_sq, h] at hx
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero] at hx
  linarith

/-- The weighted norm of a point of the level, read through its complex coordinates. -/
private theorem scaledWeightedNormSq_one_of_mem_delzantLevel
    {x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)}
    (hx : x ∈ delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    scaledWeightedNormSq (weightedSimplexWeight w)
      ⇑((complexEuclideanEquivRealProd (Option κ)).symm x) 1 = 2 * a := by
  rw [mem_delzantLevel_weightedSimplex_iff_sum_norm_sq] at hx
  rw [scaledWeightedNormSq_def]
  simpa using hx

namespace DelzantQuotient

/-- **The Delzant quotient of the weighted simplex identifies weighted lines.** Two points `x`
and `y` of the level of the weighted simplex of size `a > 0` have the same
class in the Delzant quotient exactly when their complex coordinates span the same line of the
weighted projective space `ℙ(1, w)`. -/
theorem mk_eq_mk_iff_weightedProjectiveSpace_mk_eq (ha : 0 < a)
    {x y : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)} :
    mk x = mk y ↔
      WeightedProjectiveSpace.mk (weightedSimplexWeight w)
          ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
            x.property) =
        WeightedProjectiveSpace.mk (weightedSimplexWeight w)
          ⇑((complexEuclideanEquivRealProd (Option κ)).symm y)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
            y.property) := by
  rw [mk_eq_mk_iff, WeightedProjectiveSpace.mk_eq_mk_iff]
  constructor
  · -- The kernel torus is the weighted circle, which acts by weighted scalings.
    rintro ⟨θ, hθ, rfl⟩
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (θ none)
    obtain rfl : weightedAngle w φ = θ := by
      funext o
      cases o with
      | none => rw [weightedAngle_none, ← hφ]
      | some k =>
        rw [weightedAngle_some, (mem_ker_facetTorusHom_weightedSimplex_iff.1 hθ) k, ← hφ]
    exact ⟨Circle.toUnits (Circle.exp (-φ)),
      (complexEuclideanEquivRealProd_symm_weightedAngle_vadd φ y).symm⟩
  · -- A weighted scaling between two points of the level has modulus one, so it is the action of
    -- an element of the weighted circle.
    rintro ⟨c, hc⟩
    -- Some coordinate of `y` of positive weight is nonzero, as the weighted norm of `y` is `2a`.
    have hy := scaledWeightedNormSq_one_of_mem_delzantLevel y.property
    rw [scaledWeightedNormSq_def] at hy
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy.trans_ne (by positivity))
    have hW : weightedSimplexWeight w o ≠ 0 := fun h ↦ ho (by simp [h])
    have hyo : (complexEuclideanEquivRealProd (Option κ)).symm y o ≠ 0 := fun h ↦ ho (by simp [h])
    have hnorm : ‖(c : ℂ)‖ = 1 := by
      have h := scaledWeightedNormSq_weightedScale (W := weightedSimplexWeight w) c
        (⇑((complexEuclideanEquivRealProd (Option κ)).symm y)) 1
      rw [hc, scaledWeightedNormSq_one_of_mem_delzantLevel x.property, one_mul,
        ← scaledWeightedNormSq_one_of_mem_delzantLevel y.property] at h
      exact (strictMonoOn_scaledWeightedNormSq hW hyo).injOn (norm_nonneg _) zero_le_one h.symm
    have hc' : c = Circle.toUnits (Circle.exp (-(-Complex.arg c))) := by
      ext
      rw [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, neg_neg]
      simpa [hnorm] using (Complex.norm_mul_exp_arg_mul_I (c : ℂ)).symm
    refine ⟨weightedAngle w (-Complex.arg c), weightedAngle_mem_ker _,
      Subtype.ext ((complexEuclideanEquivRealProd _).symm.injective (PiLp.ext fun o ↦ ?_))⟩
    have h := congrFun (complexEuclideanEquivRealProd_symm_weightedAngle_vadd (-Complex.arg c) y) o
    rw [← hc', hc] at h
    exact h

/-- The positive real scaling of a nonzero vector onto the level, as a unit of `ℂ`. -/
private def levelUnit (hw : ∀ k, w k ≠ 0) (ha : 0 < a) (v : {v : Option κ → ℂ // v ≠ 0}) : ℂˣ :=
  Units.mk0
    ((weightedSphereScale (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2
      (weightedSphereScale_pos (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v).ne')

/-- The point of the level spanning the same weighted line as a nonzero vector `v`: the positive
real scaling of `v` lying on the level. -/
private def levelPoint (hw : ∀ k, w k ≠ 0) (ha : 0 < a) (v : {v : Option κ → ℂ // v ≠ 0}) :
    delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (simplexSupport a) :=
  ⟨complexEuclideanEquivRealProd (Option κ) (WithLp.toLp 2 fun o ↦
      ((weightedSphereScale (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v : ℝ) : ℂ) ^
        weightedSimplexWeight w o * v.val o), by
    rw [mem_delzantLevel_weightedSimplex_iff_sum_norm_sq, ContinuousLinearEquiv.symm_apply_apply]
    refine .trans (Finset.sum_congr rfl fun o _ ↦ ?_) ((scaledWeightedNormSq_def _ _ _).symm.trans
      (scaledWeightedNormSq_weightedSphereScale (weightedSimplexWeight_ne_zero hw)
        (mul_pos two_pos ha) v))
    simp [abs_of_pos
      (weightedSphereScale_pos (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v)]
    ring⟩

/-- The complex coordinates of `levelPoint v` are the weighted scaling of `v` by its positive
real scaling onto the level. -/
private theorem complexEuclideanEquivRealProd_symm_levelPoint (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (v : {v : Option κ → ℂ // v ≠ 0}) :
    ⇑((complexEuclideanEquivRealProd (Option κ)).symm (levelPoint hw ha v)) =
      weightedScale (weightedSimplexWeight w)
        (levelUnit hw ha v) v.val := by
  funext o
  simp [levelPoint, levelUnit]

private theorem continuous_levelPoint (hw : ∀ k, w k ≠ 0) (ha : 0 < a) :
    Continuous (levelPoint (κ := κ) (w := w) hw ha) := by
  have hs := continuous_weightedSphereScale (ι := Option κ) (weightedSimplexWeight_ne_zero hw)
    (mul_pos two_pos ha)
  refine Continuous.subtype_mk ((complexEuclideanEquivRealProd (Option κ)).continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun o ↦ ?_))) _
  exact ((Complex.continuous_ofReal.comp hs).pow _).mul
    ((continuous_apply o).comp continuous_subtypeVal)

/-- The class of `levelPoint v` does not change under weighted scalings of `v`. -/
private theorem mk_levelPoint_weightedScale (hw : ∀ k, w k ≠ 0) (ha : 0 < a) (c : ℂˣ)
    (v : {v : Option κ → ℂ // v ≠ 0}) :
    mk (levelPoint hw ha ⟨weightedScale (weightedSimplexWeight w) c v,
      weightedScale_ne_zero _ v.property⟩) = mk (levelPoint hw ha v) := by
  rw [mk_eq_mk_iff_weightedProjectiveSpace_mk_eq ha, WeightedProjectiveSpace.mk_eq_mk_iff]
  refine ⟨levelUnit hw ha
      ⟨weightedScale (weightedSimplexWeight w) c v, weightedScale_ne_zero _ v.property⟩ * c *
      (levelUnit hw ha v)⁻¹, ?_⟩
  rw [complexEuclideanEquivRealProd_symm_levelPoint, complexEuclideanEquivRealProd_symm_levelPoint,
    ← weightedScale_mul, ← weightedScale_mul, inv_mul_cancel_right]

/-- **The Delzant quotient of the weighted simplex is the weighted projective space `ℙ(1, w)`.**
For `a > 0` and positive weights, the map `[z] ↦ [z]` from the Delzant quotient of the weighted
simplex of size `a`, the quotient of the weighted sphere `|z_none|² + ∑ k, w k |z_k|² = 2a` of
`ℂ^(Option κ)` by the circle acting with the weights `(1, w)`, to the weighted projective space
`ℙ(1, w)` is a homeomorphism. Its inverse sends `[v]` to the class of the positive real scaling of
`v` lying on the weighted sphere. -/
def weightedSimplexHomeomorph (hw : ∀ k, w k ≠ 0) (ha : 0 < a) :
    DelzantQuotient ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (simplexSupport a) ≃ₜ
      WeightedProjectiveSpace ℂ (weightedSimplexWeight w) where
  toFun := lift (fun x ↦ WeightedProjectiveSpace.mk (weightedSimplexWeight w)
      ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
      (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
        x.property))
    fun θ hθ x ↦ (mk_eq_mk_iff_weightedProjectiveSpace_mk_eq ha).1 (mk_vadd_of_mem_ker hθ x)
  invFun := WeightedProjectiveSpace.lift _ (fun v ↦ mk (levelPoint hw ha v))
    fun c v ↦ mk_levelPoint_weightedScale hw ha c v
  left_inv q := by
    induction q using DelzantQuotient.inductionOn with | h x =>
    rw [lift_mk, WeightedProjectiveSpace.lift_mk, mk_eq_mk_iff_weightedProjectiveSpace_mk_eq ha,
      WeightedProjectiveSpace.mk_eq_mk_iff]
    exact ⟨_, (complexEuclideanEquivRealProd_symm_levelPoint hw ha
      ⟨_, complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
        x.property⟩).symm⟩
  right_inv p := by
    induction p using WeightedProjectiveSpace.inductionOn with | h v hv =>
    rw [WeightedProjectiveSpace.lift_mk, lift_mk, WeightedProjectiveSpace.mk_eq_mk_iff]
    exact ⟨_, (complexEuclideanEquivRealProd_symm_levelPoint hw ha ⟨v, hv⟩).symm⟩
  continuous_toFun := continuous_lift _ (WeightedProjectiveSpace.continuous_mk _ (by fun_prop) _)
  continuous_invFun :=
    WeightedProjectiveSpace.continuous_lift _ _ (continuous_mk.comp (continuous_levelPoint hw ha))

/-- The homeomorphism `weightedSimplexHomeomorph` sends the class of `z = q + i p` to the weighted
line `[z]`. -/
@[simp]
theorem weightedSimplexHomeomorph_mk (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    weightedSimplexHomeomorph hw ha (mk x) =
      WeightedProjectiveSpace.mk (weightedSimplexWeight w)
        ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
        (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
          x.property) :=
  lift_mk _ _ x

/-- The inverse of `weightedSimplexHomeomorph` sends the weighted line `[z]` of `z = q + i p` to
the class of `(q, p)`. -/
@[simp]
theorem weightedSimplexHomeomorph_symm_mk (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    (weightedSimplexHomeomorph hw ha).symm
        (WeightedProjectiveSpace.mk (weightedSimplexWeight w)
          ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
            x.property)) =
      mk x :=
  (weightedSimplexHomeomorph hw ha).symm_apply_eq.2 (weightedSimplexHomeomorph_mk hw ha x).symm

/-- The inverse of `weightedSimplexHomeomorph` sends the weighted line `[v]` to the class of the
positive real scaling of `v` lying on the level. -/
private theorem weightedSimplexHomeomorph_symm_mk_eq_mk_levelPoint (hw : ∀ k, w k ≠ 0)
    (ha : 0 < a) {v : Option κ → ℂ} (hv : v ≠ 0) :
    (weightedSimplexHomeomorph hw ha).symm (WeightedProjectiveSpace.mk _ v hv) =
      mk (levelPoint hw ha ⟨v, hv⟩) := by
  rw [Homeomorph.symm_apply_eq, weightedSimplexHomeomorph_mk, WeightedProjectiveSpace.mk_eq_mk_iff]
  exact ⟨(levelUnit hw ha ⟨v, hv⟩)⁻¹, by
    rw [complexEuclideanEquivRealProd_symm_levelPoint, weightedScale_inv_weightedScale]⟩

/-- **The moment map of `ℙ(1, w)`.** Under `weightedSimplexHomeomorph`, the reduced moment map of
the residual torus sends the weighted line `[v]` to the covector with coordinates
`(t ^ w k)² |v_(some k)|² / 2`, where `t > 0` is the real scaling of `v` onto the weighted sphere:
`∑ o, W o (t ^ W o)² |v_o|² = 2a` for the weights `W = (1, w)`. Such a `t` exists and is unique
(`TauCeti.existsUnique_pos_scaledWeightedNormSq_eq`). -/
theorem reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply (hw : ∀ k, w k ≠ 0)
    (ha : 0 < a) {v : Option κ → ℂ} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t)
    (hvt : ∑ o, (weightedSimplexWeight w o : ℝ) * (t ^ weightedSimplexWeight w o) ^ 2 *
      ‖v o‖ ^ 2 = 2 * a) (k : κ) :
    reducedMomentMap (i := (Int.castAddHom ℝ).compLeft κ) (u := weightedSimplexNormal w)
        (c := simplexSupport a) surjective_linearCombination_weightedSimplexNormal
        ((weightedSimplexHomeomorph hw ha).symm (WeightedProjectiveSpace.mk _ v hv))
        (Pi.single k 1 : κ → ℝ) =
      (t ^ w k) ^ 2 * ‖v (some k)‖ ^ 2 / 2 := by
  rw [weightedSimplexHomeomorph_symm_mk_eq_mk_levelPoint]
  have hk := reducedMomentMap_mk_apply (i := (Int.castAddHom ℝ).compLeft κ)
    (u := weightedSimplexNormal w) surjective_linearCombination_weightedSimplexNormal
    (levelPoint hw ha ⟨v, hv⟩) (some k)
  simp only [weightedSimplexNormal_some, AddMonoidHom.compLeft_single, Int.coe_castAddHom,
    Int.cast_one, simplexSupport_some, add_zero] at hk
  rw [hk]
  -- The coordinates of `levelPoint v` are the weighted scaling of `v` by `t`.
  have hs : weightedSphereScale (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) ⟨v, hv⟩ =
      t :=
    weightedSphereScale_eq (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) _ ht
      ((scaledWeightedNormSq_def _ _ _).trans hvt)
  have h := congrArg (‖·‖ ^ 2)
    (congrFun (complexEuclideanEquivRealProd_symm_levelPoint hw ha ⟨v, hv⟩) (some k))
  simp only [complexEuclideanEquivRealProd_symm_apply, Complex.sq_norm, Complex.normSq_add_mul_I,
    weightedScale_apply, levelUnit, Units.val_mk0, hs, weightedSimplexWeight_some] at h
  rw [h, ← Complex.sq_norm]
  simp [abs_of_pos ht, mul_pow]

end DelzantQuotient

end TauCeti.Toric
