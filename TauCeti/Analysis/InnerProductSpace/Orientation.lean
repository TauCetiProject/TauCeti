/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.LinearAlgebra.Alternating.Derivation
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Algebra.Lie.ExteriorPower
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Continuous oriented volume forms

This file packages Mathlib's oriented volume form as a continuous alternating map.  The
construction is shared by the manifold Riemannian volume form and the planar complex area form.
Contraction by a vector has comass equal to its norm (`Orientation.norm_volumeFormL_curryLeft`).

It also evaluates the volume form on an arbitrary, not necessarily orthonormal, family of vectors:
its absolute value is the square root of the Gram determinant, it vanishes exactly on linearly
dependent families, and on a basis its sign records whether the basis is positively oriented. In
a coordinate frame of a Riemannian manifold this is the familiar formula
`vol = ±√(det g) dx¹ ∧ ⋯ ∧ dxⁿ`. A linear endomorphism scales the volume form by its determinant
(`Orientation.volumeForm_comp_linearMap`). Infinitesimally, the derivation action of an
endomorphism `A`, applying `A` to one argument at a time and summing, multiplies the volume form
by its trace, `∑ᵢ vol(v₁, …, A vᵢ, …, vₙ) = tr A · vol(v₁, …, vₙ)`
(`Orientation.alternatingDerivation_volumeForm_eq_trace_smul`), so a skew-adjoint `A`, an
infinitesimal rotation, annihilates it (`Orientation.alternatingDerivation_volumeForm_eq_zero`).
A linear equivalence to another inner product space, oriented by transport, preserves positivity
of the volume form (`Orientation.volumeForm_map_comp_pos_iff`).

Two oriented inner product spaces of the same positive finite dimension are related by an
orientation-preserving linear isometric equivalence
(`Orientation.exists_linearIsometryEquiv_map_eq`). So every orientation of an inner product space
is transported from a given orientation of a model space by some orthonormal frame.

The orthogonal complement `(ℝ ∙ p)ᗮ` of a nonzero vector `p` is oriented with `p` as positive
normal: a basis of `(ℝ ∙ p)ᗮ` is positive exactly when `p` followed by it is a positive basis of
the whole space (`Orientation.orthogonalSpanSingleton`,
`Orientation.orientation_eq_orthogonalSpanSingleton_iff`). This orients the tangent hyperplanes of
spheres.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n)]

/-- Mathlib's oriented volume form, equipped with its norm bound as a continuous map. -/
def volumeFormL (o : Orientation ℝ E (Fin n)) : E [⋀^Fin n]→L[ℝ] ℝ :=
  o.volumeForm.mkContinuous 1 fun v ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using o.abs_volumeForm_apply_le v

/-- Evaluation of `volumeFormL` is the underlying oriented volume form. -/
@[simp]
theorem volumeFormL_apply (o : Orientation ℝ E (Fin n)) (v : Fin n → E) :
    o.volumeFormL v = o.volumeForm v := (rfl)

/-- Replacing the head of an orthonormal basis multiplies its oriented volume by the inner
product with that head. -/
theorem volumeForm_cons_succ_orthonormalBasis {k : ℕ}
    [Fact (Module.finrank ℝ E = k + 1)] (o : Orientation ℝ E (Fin (k + 1)))
    (b : OrthonormalBasis (Fin (k + 1)) ℝ E) (v : E) :
    o.volumeForm (Fin.cons v (fun i ↦ b i.succ)) = ⟪v, b 0⟫ * o.volumeForm b := by
  -- This calculation was extracted from the basis evaluation originally used in
  -- TauCeti.volumeForm_cons_mfderiv_subtypeVal_boundary.
  have hcons : Fin.cons v (fun i ↦ b i.succ) =
      Matrix.vecCons v ((0 : Fin (k + 1)).removeNth b.toBasis) := by
    rw [Fin.removeNth_zero]
    simp only [Matrix.vecCons, OrthonormalBasis.coe_toBasis, Fin.tail_def]
  rw [hcons, o.volumeForm.map_vecCons_removeNth_basis b.toBasis v 0,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    real_inner_comm v (b 0)]
  simp only [Fin.val_zero, pow_zero, one_mul, smul_eq_mul, OrthonormalBasis.coe_toBasis]

/-- `volumeFormL` evaluates to one on a positively oriented orthonormal basis. -/
theorem volumeFormL_apply_orthonormal (o : Orientation ℝ E (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ E) (hb : b.toBasis.orientation = o) :
    o.volumeFormL b = 1 := by
  rw [volumeFormL_apply, o.volumeForm_robust b hb]
  exact b.toBasis.det_self

open ContinuousAlternatingMap in
/-- Contraction of the oriented volume form by a vector has comass equal to its norm. -/
@[simp]
theorem norm_volumeFormL_curryLeft {k : ℕ} [Fact (Module.finrank ℝ E = k + 1)]
    (o : Orientation ℝ E (Fin (k + 1))) (v : E) : ‖o.volumeFormL.curryLeft v‖ = ‖v‖ := by
  have hupper : ‖o.volumeFormL.curryLeft v‖ ≤ ‖v‖ := by
    apply ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg v)
    intro w
    simpa only [curryLeft_apply_apply, volumeFormL_apply, Real.norm_eq_abs, Fin.prod_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ] using
      o.abs_volumeForm_apply_le (Matrix.vecCons v w)
  refine le_antisymm hupper ?_
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨b, hb⟩ := TauCeti.exists_orthonormalBasis_fin_apply_zero_eq
    (Fact.out : Module.finrank ℝ E = k + 1) hu
  let w : Fin k → E := Fin.tail b
  have hbw : Matrix.vecCons u w = (b : Fin (k + 1) → E) := by
    rw [← hb]
    simpa only [w, Matrix.vecCons] using Fin.cons_self_tail (b : Fin (k + 1) → E)
  have hprod : ∏ i, ‖w i‖ = 1 := by simp [w, Fin.tail, b.orthonormal.norm_eq_one]
  have hval : ‖o.volumeFormL.curryLeft u w‖ = 1 := by
    rw [curryLeft_apply_apply, hbw, volumeFormL_apply, Real.norm_eq_abs,
      o.abs_volumeForm_apply_of_orthonormal]
  have htest := (o.volumeFormL.curryLeft u).le_opNorm w
  rw [hval, hprod, mul_one] at htest
  have hscale : v = ‖v‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  calc
    ‖v‖ = ‖v‖ * 1 := by ring
    _ ≤ ‖v‖ * ‖o.volumeFormL.curryLeft u‖ := mul_le_mul_of_nonneg_left htest (norm_nonneg _)
    _ = ‖o.volumeFormL.curryLeft v‖ := by
      conv_rhs => rw [hscale]
      simp only [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg v)]

/-- A top form taking value one on an oriented orthonormal basis is the volume form. -/
theorem eq_volumeFormL_of_apply_orthonormal (o : Orientation ℝ E (Fin n))
    (ω : E [⋀^Fin n]→L[ℝ] ℝ) (b : OrthonormalBasis (Fin n) ℝ E)
    (hb : b.toBasis.orientation = o) (hω : ω b = 1) :
    ω = o.volumeFormL := by
  have hω' : ω b.toBasis = 1 := by
    simpa only [OrthonormalBasis.coe_toBasis] using hω
  ext v
  rw [ContinuousAlternatingMap.apply_eq_det_mul ω b.toBasis, hω', mul_one,
    volumeFormL_apply, o.volumeForm_robust b hb]

/-- **The volume of a family of vectors is the square root of its Gram determinant**, up to
sign: `|vol v| = √(det ⟪vᵢ, vⱼ⟫)`. -/
theorem abs_volumeForm_apply_eq_sqrt_det_gram (o : Orientation ℝ E (Fin n)) (v : Fin n → E) :
    |o.volumeForm v| = √(Matrix.gram ℝ v).det := by
  rcases n with - | n
  · refine o.eq_or_eq_neg_of_isEmpty.elim ?_ ?_ <;> rintro rfl <;> simp
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let b : OrthonormalBasis (Fin (n + 1)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr Fact.out)
  -- In the orthonormal basis `b`, the Gram matrix of `v` is `Aᵀ A` for the coordinate matrix `A`.
  have hA : b.toBasis.toMatrix v = Matrix.of fun i j ↦ b.repr (v j) i := by
    ext i j
    simp [Module.Basis.toMatrix_apply]
  rw [o.volumeForm_robust' b, Module.Basis.det_apply, Matrix.gram_eq_conjTranspose_mul b,
    Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Real.sqrt_mul_self_eq_abs, hA]

/-- The volume form is positive on a basis exactly when the basis is positively oriented. -/
theorem volumeForm_apply_pos_iff {o : Orientation ℝ E (Fin n)} {b : Module.Basis (Fin n) ℝ E} :
    0 < o.volumeForm b ↔ b.orientation = o := by
  rcases n with - | n
  · rw [b.orientation_isEmpty]
    refine o.eq_or_eq_neg_of_isEmpty.elim ?_ ?_ <;> rintro rfl
    · simp
    · simp only [volumeForm_zero_neg, neg_apply,
        AlternatingMap.constLinearEquivOfIsEmpty_apply, AlternatingMap.constOfIsEmpty_apply,
        Left.neg_pos_iff]
      exact iff_of_false (by norm_num) (Module.Ray.ne_neg_self _)
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let f := ((stdOrthonormalBasis ℝ E).reindex (finCongr Fact.out)).adjustToOrientation o
  rw [o.volumeForm_robust f (OrthonormalBasis.orientation_adjustToOrientation _ _),
    ← Module.Basis.orientation_eq_iff_det_pos, OrthonormalBasis.orientation_adjustToOrientation,
    eq_comm]

/-- The volume form is nonzero on a family of vectors exactly when the family is linearly
independent. -/
theorem volumeForm_apply_ne_zero_iff {o : Orientation ℝ E (Fin n)} {v : Fin n → E} :
    o.volumeForm v ≠ 0 ↔ LinearIndependent ℝ v := by
  rcases n with - | n
  · refine iff_of_true ?_ linearIndependent_empty_type
    refine o.eq_or_eq_neg_of_isEmpty.elim ?_ ?_ <;> rintro rfl <;> simp
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℝ E := by
    simp [Fact.out (p := Module.finrank ℝ E = n + 1)]
  let b : OrthonormalBasis (Fin (n + 1)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr Fact.out)
  rw [← abs_ne_zero, o.volumeForm_robust' b, abs_ne_zero, ← isUnit_iff_ne_zero,
    ← b.toBasis.is_basis_iff_det]
  exact ⟨And.left, fun h ↦ ⟨h, h.span_eq_top_of_card_eq_finrank hcard⟩⟩

/-- The volume of a positively oriented basis is the square root of its Gram determinant. -/
theorem volumeForm_apply_eq_sqrt_det_gram (o : Orientation ℝ E (Fin n))
    (b : Module.Basis (Fin n) ℝ E) (hb : b.orientation = o) :
    o.volumeForm b = √(Matrix.gram ℝ b).det := by
  rw [← abs_of_pos (volumeForm_apply_pos_iff.2 hb), abs_volumeForm_apply_eq_sqrt_det_gram]

/-- The volume of a negatively oriented basis is minus the square root of its Gram determinant. -/
theorem volumeForm_apply_eq_neg_sqrt_det_gram (o : Orientation ℝ E (Fin n))
    (b : Module.Basis (Fin n) ℝ E) (hb : b.orientation ≠ o) :
    o.volumeForm b = -√(Matrix.gram ℝ b).det := by
  have hb' : b.orientation = -o := by
    rw [(b.orientation_ne_iff_eq_neg o).1 (Ne.symm hb)]
    exact (neg_neg b.orientation).symm
  have h := (-o).volumeForm_apply_eq_sqrt_det_gram b hb'
  rwa [volumeForm_neg_orientation, neg_apply, neg_eq_iff_eq_neg] at h

/-- The volume form scales under a linear endomorphism `f` by its determinant:
`vol(f v₁, …, f vₙ) = det f · vol(v₁, …, vₙ)`. -/
theorem volumeForm_comp_linearMap (o : Orientation ℝ E (Fin n)) (f : E →ₗ[ℝ] E)
    (v : Fin n → E) :
    o.volumeForm (f ∘ v) = LinearMap.det f * o.volumeForm v := by
  rcases n with - | n
  · rw [LinearMap.det_eq_one_of_finrank_eq_zero Fact.out, one_mul]
    refine o.eq_or_eq_neg_of_isEmpty.elim ?_ ?_ <;> rintro rfl <;> simp
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let b := Module.finBasisOfFinrankEq ℝ E (Fact.out : Module.finrank ℝ E = n + 1)
  exact congr($(AlternatingMap.compLinearMap_eq_det_smul b o.volumeForm f) v)

/-- **An endomorphism acts on the volume form by its trace**: the derivation
`A.alternatingDerivation`, applying `A` to one argument at a time and summing, multiplies the
volume form by `tr A`, that is, `∑ᵢ vol(v₁, …, A vᵢ, …, vₙ) = tr A · vol(v₁, …, vₙ)`. This is the
infinitesimal form of `Orientation.volumeForm_comp_linearMap`. -/
theorem alternatingDerivation_volumeForm_eq_trace_smul (o : Orientation ℝ E (Fin n))
    (A : E →ₗ[ℝ] E) :
    A.alternatingDerivation o.volumeForm = LinearMap.trace ℝ E A • o.volumeForm := by
  obtain rfl : Module.finrank ℝ E = n := Fact.out
  exact A.alternatingDerivation_eq_trace_smul o.volumeForm

/-- **A skew-adjoint endomorphism annihilates the volume form**: the derivation
`A.alternatingDerivation`, applying `A` to one argument at a time and summing, sends the volume
form to zero, that is, `∑ᵢ vol(v₁, …, A vᵢ, …, vₙ) = 0`. This is the infinitesimal form of the
invariance of the volume form under rotations. -/
theorem alternatingDerivation_volumeForm_eq_zero (o : Orientation ℝ E (Fin n)) {A : E →ₗ[ℝ] E}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) :
    A.alternatingDerivation o.volumeForm = 0 := by
  rw [o.alternatingDerivation_volumeForm_eq_trace_smul,
    LinearMap.trace_eq_zero_of_inner_left_eq_neg hA, zero_smul]

/-- A linear equivalence `f` preserves positivity of the volume form when the target carries the
transported orientation: the volume form of `o.map f` is positive on the image of a family of
vectors exactly when the volume form of `o` is positive on the family. -/
theorem volumeForm_map_comp_pos_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fact (Module.finrank ℝ F = n)] (o : Orientation ℝ E (Fin n)) (f : E ≃ₗ[ℝ] F)
    (v : Fin n → E) :
    0 < (Orientation.map (Fin n) f o).volumeForm (f ∘ v) ↔ 0 < o.volumeForm v := by
  rcases n with - | n
  · refine o.eq_or_eq_neg_of_isEmpty.elim ?_ ?_ <;> rintro rfl <;>
      simp [Orientation.map_positiveOrientation_of_isEmpty]
  by_cases hv : LinearIndependent ℝ v
  · have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℝ E := by
      simp [Fact.out (p := Module.finrank ℝ E = n + 1)]
    let b := basisOfLinearIndependentOfCardEqFinrank hv hcard
    have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hv hcard
    have hbf : ⇑(b.map f) = f ∘ v := by
      ext i
      simp [hb]
    rw [← hbf, ← hb, volumeForm_apply_pos_iff, volumeForm_apply_pos_iff,
      Module.Basis.orientation_map]
    exact (Orientation.map (Fin (n + 1)) f).injective.eq_iff
  · have hfv : ¬LinearIndependent ℝ (f ∘ v) := fun h ↦ hv (h.of_comp f.toLinearMap)
    rw [not_ne_iff.mp (mt volumeForm_apply_ne_zero_iff.mp hv),
      not_ne_iff.mp (mt volumeForm_apply_ne_zero_iff.mp hfv)]

section LinearIsometryEquiv

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Two oriented real inner product spaces of the same positive finite dimension are related by an
orientation-preserving linear isometric equivalence: it carries a positively oriented orthonormal
basis of one to a positively oriented orthonormal basis of the other. -/
theorem exists_linearIsometryEquiv_map_eq (hV : Module.finrank ℝ V = Fintype.card ι)
    (hW : Module.finrank ℝ W = Fintype.card ι) (o : Orientation ℝ V ι) (o' : Orientation ℝ W ι) :
    ∃ φ : V ≃ₗᵢ[ℝ] W, Orientation.map ι φ.toLinearEquiv o = o' := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (hV ▸ Fintype.card_pos)
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (hW ▸ Fintype.card_pos)
  let bV₀ := (stdOrthonormalBasis ℝ V).reindex (Fintype.equivFinOfCardEq hV.symm).symm
  let bW₀ := (stdOrthonormalBasis ℝ W).reindex (Fintype.equivFinOfCardEq hW.symm).symm
  let φ := (bV₀.adjustToOrientation o).equiv (bW₀.adjustToOrientation o') (Equiv.refl ι)
  have hmap : (bV₀.adjustToOrientation o).toBasis.map φ.toLinearEquiv =
      (bW₀.adjustToOrientation o').toBasis :=
    Module.Basis.eq_of_apply_eq fun i ↦ by simp [φ]
  refine ⟨φ, ?_⟩
  rw [← bV₀.orientation_adjustToOrientation o, ← Module.Basis.orientation_map, hmap,
    bW₀.orientation_adjustToOrientation]

end LinearIsometryEquiv

section OrthogonalSpanSingleton

variable {m : ℕ}

variable [Fact (Module.finrank ℝ E = m + 1)]

/-- The top form `w ↦ vol(p, w₀, …, wₘ₋₁)` on the orthogonal complement of `p`. -/
private def orthogonalSpanSingletonForm (o : Orientation ℝ E (Fin (m + 1))) (p : E) :
    (ℝ ∙ p)ᗮ [⋀^Fin m]→ₗ[ℝ] ℝ :=
  (o.volumeForm.curryLeft p).compLinearMap (ℝ ∙ p)ᗮ.subtype

private theorem orthogonalSpanSingletonForm_apply (o : Orientation ℝ E (Fin (m + 1))) (p : E)
    (w : Fin m → (ℝ ∙ p)ᗮ) :
    orthogonalSpanSingletonForm o p w = o.volumeForm (Fin.cons p fun i ↦ (w i : E)) := by
  rw [orthogonalSpanSingletonForm, AlternatingMap.compLinearMap_apply,
    AlternatingMap.curryLeft_apply_apply]
  -- `Matrix.vecCons` is `Fin.cons`, and `Submodule.subtype` is the coercion.
  rfl

private theorem orthogonalSpanSingletonForm_apply_ne_zero (o : Orientation ℝ E (Fin (m + 1)))
    {p : E} (hp : p ≠ 0) (b : Module.Basis (Fin m) ℝ (ℝ ∙ p)ᗮ) :
    orthogonalSpanSingletonForm o p b ≠ 0 := by
  rw [orthogonalSpanSingletonForm_apply]
  exact volumeForm_apply_ne_zero_iff.2
    (LinearIndependent.finCons_orthogonal_span_singleton hp
      (b.linearIndependent.map' _ (Submodule.ker_subtype _)) fun i ↦ (b i).property)

/-- The orientation of the orthogonal complement `(ℝ ∙ p)ᗮ` of a nonzero vector `p` of an
oriented space for which `p` is a positive normal: a basis `b` of `(ℝ ∙ p)ᗮ` is positive exactly
when `p, b₀, …, bₘ₋₁` is a positive basis of the whole space
(`Orientation.orientation_eq_orthogonalSpanSingleton_iff`). For the unit sphere, this is the
orientation of the tangent hyperplane at `p` for which the outward normal comes first. -/
def orthogonalSpanSingleton (o : Orientation ℝ E (Fin (m + 1))) {p : E} (hp : p ≠ 0) :
    Orientation ℝ (ℝ ∙ p)ᗮ (Fin m) :=
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ m
  rayOfNeZero ℝ (orthogonalSpanSingletonForm o p) fun h ↦
    orthogonalSpanSingletonForm_apply_ne_zero o hp
      (Module.finBasisOfFinrankEq ℝ _ (Submodule.finrank_orthogonal_span_singleton hp))
      (by simp [h])

/-- A basis `b` of `(ℝ ∙ p)ᗮ` is positive for `o.orthogonalSpanSingleton hp` exactly when
`p, b₀, …, bₘ₋₁` has positive volume, that is, is a positive basis for `o`. -/
theorem orientation_eq_orthogonalSpanSingleton_iff (o : Orientation ℝ E (Fin (m + 1)))
    {p : E} (hp : p ≠ 0) (b : Module.Basis (Fin m) ℝ (ℝ ∙ p)ᗮ) :
    b.orientation = o.orthogonalSpanSingleton hp ↔
      0 < o.volumeForm (Fin.cons p fun i ↦ (b i : E)) := by
  have hc := orthogonalSpanSingletonForm_apply_ne_zero o hp b
  rw [orthogonalSpanSingleton, Module.Basis.orientation, ray_eq_iff,
    (orthogonalSpanSingletonForm o p).eq_smul_basis_det b,
    sameRay_smul_right_iff_of_ne b.det_ne_zero hc, orthogonalSpanSingletonForm_apply]

end OrthogonalSpanSingleton

end Orientation
