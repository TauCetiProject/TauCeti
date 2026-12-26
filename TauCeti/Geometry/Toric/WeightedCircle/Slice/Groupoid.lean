/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation
public import TauCeti.Geometry.Toric.WeightedCircle.Hamiltonian
public import TauCeti.Geometry.Toric.WeightedCircle.Slice.Basic
public import TauCeti.Geometry.Toric.WeightedCircle.Sphere

import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Symplectic.Manifold.SliceChart

/-!
# The two slice charts of the weighted projective line as an orbifold groupoid

Let `a` and `b` be positive integers and let the circle act on the ellipsoid
`E : a |z₁|² + b |z₂|² = 2 ε` by `u • (z₁, z₂) = (u ^ a z₁, u ^ b z₂)`. The reduced space `E / S¹`
is the weighted projective line. It is covered by the images of two slices, the discs

`w ↦ (√((2 ε - b |w|²) / a), w)` for `b |w|² < 2 ε`, and
`v ↦ (v, √((2 ε - a |v|²) / b))` for `a |v|² < 2 ε`,

on which the residual groups are `ℤ / a` and `ℤ / b`. This file assembles the two discs, with all
the circle elements carrying one slice point to another, into an orbifold groupoid.

* **The slices.** `TauCeti.Toric.weightedSlice a b ε` is the map from the disjoint union of the two
  discs to `E`. It meets every orbit, and its slice map `(u, x) ↦ u • s x` is a local diffeomorphism
  onto `E` (`TauCeti.Toric.isLocalDiffeomorph_smul_weightedSlice`).
* **The groupoid.** `TauCeti.Toric.WeightedSliceGroupoid a b ε` has the points of the two discs as
  objects, and as arrows from `x` to `y` the `u` in the circle with `u • s x = s y`. The arrows
  within the first disc are the `w ↦ u ^ b w` with `u ^ a = 1`, those within the second the
  `v ↦ u ^ a v` with `u ^ b = 1`, and those from the first to the second are the changes of charts.
  It is a proper étale Lie groupoid. The isotropy groups at the two centres have orders `a` and
  `b`, and all the others have order `gcd(a, b)`: for weights with a common factor the ineffective
  isotropy is retained.
* **The reduced form.** The standard symplectic form of `ℂ²`, restricted to `E` and pulled back to
  the two discs, is `TauCeti.Toric.weightedSliceForm a b ε`. It is the area form `dx ∧ dy` of each
  disc, and it is an invariant symplectic form of the groupoid.

The slice map is a local diffeomorphism because the restriction of the symplectic form to `E`
vanishes in the orbit directions and pulls back to a nondegenerate form on the discs
(`TauCeti.SmoothTwoForm.isLocalDiffeomorph_smul_of_isNondegenerate_mpullback`).

## Main definitions

* `TauCeti.Toric.weightedSlice a b ε`: the two slices, as a map from the disjoint union of discs.
* `TauCeti.Toric.weightedSliceForm a b ε`: the reduced form on the two discs.
* `TauCeti.Toric.WeightedSliceGroupoid a b ε`: the groupoid of the two slices.
* `TauCeti.Toric.weightedSliceGroupoidHomEquiv`: its arrows, as elements of the circle.

## Main results

* `TauCeti.Toric.isLocalDiffeomorph_smul_weightedSlice`: the slice map is a local diffeomorphism.
* `TauCeti.Toric.weightedSliceForm_eq_mpullback`: the reduced form is the area form of each disc.
* `TauCeti.Toric.mpullback_weightedSlice_eq_weightedSliceForm`: the reduced form is the pullback
  along the slices of the symplectic form restricted to `E`.
* The instance `IsProperEtaleGroupoid 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (WeightedSliceGroupoid a b ε)`.
* `TauCeti.Toric.isSymplectic_weightedSliceForm`,
  `TauCeti.Toric.weightedSliceForm_mem_invariantForms`: the reduced form is symplectic and
  invariant.
* `TauCeti.Toric.natCard_aut_weightedSliceGroupoid_inl`,
  `TauCeti.Toric.natCard_aut_weightedSliceGroupoid_inr`: the orders of the isotropy groups.
* `TauCeti.Toric.exists_homeomorph_isomorphismClasses_weightedSliceGroupoid`: the coarse space of
  the groupoid is `E / S¹`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (weighted projective spaces as
  symplectic quotients).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers).
-/

public section

noncomputable section

open CategoryTheory Module Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.Toric

attribute [local instance] finrank_real_complex_fact' LieGroup.minSmoothness_of_isRCLikeNormedField

variable {a b : ℕ} {ε : ℝ}

/-! ### The two slices -/

variable (a b ε) in
/-- The **two slices of the weighted ellipsoid** `a |z₁|² + b |z₂|² = 2 ε` as one map: a point `w`
of the disc `b |w|² < 2 ε` goes to `(√((2 ε - b |w|²) / a), w)`, and a point `v` of the disc
`a |v|² < 2 ε` goes to `(v, √((2 ε - a |v|²) / b))`. -/
def weightedSlice [NeZero a] [NeZero b] :
    weightedSliceDisc b ε ⊕ weightedSliceDisc a ε → weightedEllipsoid a b ε :=
  Sum.elim
    (fun w ↦ ⟨weightedSliceFst a b ε w, weightedSliceFst_mem_weightedEllipsoid (NeZero.pos a)
      (mem_weightedSliceDisc.1 w.property).le⟩)
    (fun u ↦ ⟨weightedSliceSnd a b ε u, weightedSliceSnd_mem_weightedEllipsoid (NeZero.pos b)
      (mem_weightedSliceDisc.1 u.property).le⟩)

section

variable [NeZero a] [NeZero b]

@[simp]
theorem coe_weightedSlice_inl (w : weightedSliceDisc b ε) :
    (weightedSlice a b ε (.inl w) : ℂ × ℂ) = weightedSliceFst a b ε w :=
  (rfl)

@[simp]
theorem coe_weightedSlice_inr (u : weightedSliceDisc a ε) :
    (weightedSlice a b ε (.inr u) : ℂ × ℂ) = weightedSliceSnd a b ε u :=
  (rfl)

/-- The orbit of a point of the first slice is its image under the slice chart over `z₁ ≠ 0`. -/
theorem mk_weightedSlice_inl (w : weightedSliceDisc b ε) :
    Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε))
      (weightedSlice a b ε (.inl w)) = weightedSliceChartFst a b ε w := by
  rw [weightedSliceChartFst_apply]
  exact congrArg _ (Subtype.ext (coe_weightedSlice_inl w))

/-- The orbit of a point of the second slice is its image under the slice chart over `z₂ ≠ 0`. -/
theorem mk_weightedSlice_inr (u : weightedSliceDisc a ε) :
    Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε))
      (weightedSlice a b ε (.inr u)) = weightedSliceChartSnd a b ε u := by
  rw [weightedSliceChartSnd_apply]
  exact congrArg _ (Subtype.ext (coe_weightedSlice_inr u))

/-- **The two slices meet every orbit** of the ellipsoid. -/
theorem exists_smul_weightedSlice_eq [NeZero ε] (z : weightedEllipsoid a b ε) :
    ∃ (u : Circle) (x : weightedSliceDisc b ε ⊕ weightedSliceDisc a ε),
      u • weightedSlice a b ε x = z := by
  have hε : 0 < ε := pos_of_mem_weightedEllipsoid z.property (NeZero.ne ε)
  suffices h : ∃ x, Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε)) z =
      Quotient.mk _ (weightedSlice a b ε x) by
    obtain ⟨x, hx⟩ := h
    obtain ⟨u, hu⟩ := Quotient.exact hx
    exact ⟨u, x, hu⟩
  by_cases h₁ : (z : ℂ × ℂ).1 = 0
  · have h₂ := snd_ne_zero_of_fst_eq_zero_of_mem_weightedEllipsoid hε z.property h₁
    obtain ⟨u, hu⟩ := range_weightedSliceChartSnd.ge (mem_image_of_mem _ h₂)
    exact ⟨.inr u, by rw [mk_weightedSlice_inr, hu]⟩
  · obtain ⟨w, hw⟩ := range_weightedSliceChartFst.ge (mem_image_of_mem _ h₁)
    exact ⟨.inl w, by rw [mk_weightedSlice_inl, hw]⟩

/-- **The residual group of the first slice.** The circle element `u` carries the point of the first
slice over `w` to the one over `w'` exactly when `u ^ a = 1` and `w' = u ^ b w`. -/
theorem smul_weightedSlice_inl_eq_inl_iff {u : Circle} {w w' : weightedSliceDisc b ε} :
    u • weightedSlice a b ε (.inl w) = weightedSlice a b ε (.inl w') ↔
      u ^ a = 1 ∧ (w' : ℂ) = (u : ℂ) ^ b * w := by
  rw [← Subtype.coe_inj, coe_smul_weightedEllipsoid, coe_weightedSlice_inl, coe_weightedSlice_inl,
    weightedRotation_weightedSliceFst_eq_iff (NeZero.pos a) (mem_weightedSliceDisc.1 w.property)]

/-- **The residual group of the second slice.** The circle element `u` carries the point of the
second slice over `v` to the one over `v'` exactly when `u ^ b = 1` and `v' = u ^ a v`. -/
theorem smul_weightedSlice_inr_eq_inr_iff {u : Circle} {v v' : weightedSliceDisc a ε} :
    u • weightedSlice a b ε (.inr v) = weightedSlice a b ε (.inr v') ↔
      u ^ b = 1 ∧ (v' : ℂ) = (u : ℂ) ^ a * v := by
  rw [← Subtype.coe_inj, coe_smul_weightedEllipsoid, coe_weightedSlice_inr, coe_weightedSlice_inr,
    weightedRotation_weightedSliceSnd_eq_iff (NeZero.pos b) (mem_weightedSliceDisc.1 v.property)]

/-- An `a`-th root of unity `u` acts on the first slice as the rotation of its disc by `u ^ b`. -/
theorem smul_weightedSlice_inl {u : Circle} (hu : u ^ a = 1) (w : weightedSliceDisc b ε) :
    u • weightedSlice a b ε (.inl w) = weightedSlice a b ε (.inl (discRotation b ε (u ^ b) w)) :=
  smul_weightedSlice_inl_eq_inl_iff.2 ⟨hu, by simp⟩

/-- A `b`-th root of unity `u` acts on the second slice as the rotation of its disc by `u ^ a`. -/
theorem smul_weightedSlice_inr {u : Circle} (hu : u ^ b = 1) (v : weightedSliceDisc a ε) :
    u • weightedSlice a b ε (.inr v) = weightedSlice a b ε (.inr (discRotation a ε (u ^ a) v)) :=
  smul_weightedSlice_inr_eq_inr_iff.2 ⟨hu, by simp⟩

/-- **The changes of charts.** The circle element `u` carries the point of the first slice over `w`
to the point of the second slice over `v` exactly when `u ^ b` rotates `w` onto the nonnegative
real axis and `v = u ^ a √((2 ε - b |w|²) / a)`. For `w ≠ 0` there are `b` elements `u` satisfying
the first condition, each determining its own `v`; between given `w` and `v` there are either no
such `u` or `gcd(a, b)` of them. -/
theorem smul_weightedSlice_inl_eq_inr_iff {u : Circle} {w : weightedSliceDisc b ε}
    {v : weightedSliceDisc a ε} :
    u • weightedSlice a b ε (.inl w) = weightedSlice a b ε (.inr v) ↔
      (u : ℂ) ^ b * w = (‖(w : ℂ)‖ : ℂ) ∧
        (v : ℂ) = (u : ℂ) ^ a * (√((2 * ε - b * ‖(w : ℂ)‖ ^ 2) / a) : ℝ) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast NeZero.pos a
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hw := mem_weightedSliceDisc.1 w.property
  simp only [← Subtype.coe_inj, coe_smul_weightedEllipsoid, coe_weightedSlice_inl,
    coe_weightedSlice_inr, Prod.ext_iff, weightedRotation_fst, weightedRotation_snd,
    weightedSliceFst_fst, weightedSliceFst_snd, weightedSliceSnd_fst, weightedSliceSnd_snd]
  rw [and_comm, eq_comm (b := (v : ℂ))]
  refine and_congr_left fun hv ↦ ?_
  -- The second coordinate of the slice point over `v` is `|w|`.
  have hvw : (2 * ε - a * ‖(v : ℂ)‖ ^ 2) / b = ‖(w : ℂ)‖ ^ 2 := by
    have hsq : 0 ≤ (2 * ε - b * ‖(w : ℂ)‖ ^ 2) / a := div_nonneg (by linarith) ha.le
    simp only [hv, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsq]
    field_simp
    ring
  rw [hvw, Real.sqrt_sq (norm_nonneg _)]

/-! ### Smoothness of the slices -/

variable [NeZero ε]

/-- The two slices are smooth maps into the ellipsoid. -/
theorem contMDiff_weightedSlice : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (weightedSlice a b ε) :=
  ContMDiff.sumElim
    (contMDiff_weightedEllipsoid_iff.2 ((contDiffOn_weightedSliceFst (NeZero.pos a)).contMDiffOn
      |>.comp_contMDiff contMDiff_subtypeVal fun w ↦ w.property))
    (contMDiff_weightedEllipsoid_iff.2 ((contDiffOn_weightedSliceSnd (NeZero.pos b)).contMDiffOn
      |>.comp_contMDiff contMDiff_subtypeVal fun w ↦ w.property))

/-! ### The reduced form in the slices -/

/-- The two slices are smooth as maps into the weighted plane. -/
theorem contMDiff_equivProd_symm_weightedSlice :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, WeightedPlane a b) ∞
      (fun x ↦ (WeightedPlane.equivProd a b).symm (weightedSlice a b ε x)) :=
  WeightedPlane.contMDiff_equivProd_symm_coe.comp contMDiff_weightedSlice

variable (a b ε) in
/-- The **reduced form in the two slices**: the pullback of the symplectic form
`dx₁ ∧ dy₁ + dx₂ ∧ dy₂` of the weighted plane to the two slice discs. It is the area form of each
disc (`TauCeti.Toric.weightedSliceForm_eq_mpullback`). -/
def weightedSliceForm : SmoothTwoForm 𝓘(ℝ, ℂ) (weightedSliceDisc b ε ⊕ weightedSliceDisc a ε) :=
  SmoothForm.mpullback _ contMDiff_equivProd_symm_weightedSlice
    (WeightedPlane.symplecticForm a b).constSmooth

/-- The defining formula of the reduced form in the two slices. -/
theorem weightedSliceForm_def :
    weightedSliceForm a b ε = SmoothForm.mpullback _ contMDiff_equivProd_symm_weightedSlice
      (WeightedPlane.symplecticForm a b).constSmooth :=
  (rfl)

omit [NeZero a] [NeZero b] [NeZero ε] in
variable (a b ε) in
/-- The inclusions of the two slice discs into `ℂ` together form a local diffeomorphism. -/
theorem isLocalDiffeomorph_sumElim_weightedSliceDisc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
    (Sum.elim (↑) (↑) : weightedSliceDisc b ε ⊕ weightedSliceDisc a ε → ℂ) :=
  isLocalDiffeomorph_subtype_val.sumElim isLocalDiffeomorph_subtype_val

/-- **The reduced form is the area form** `dx ∧ dy` of each of the two slice discs. -/
theorem weightedSliceForm_eq_mpullback :
    weightedSliceForm a b ε =
      SmoothForm.mpullback _ (isLocalDiffeomorph_sumElim_weightedSliceDisc a b ε).contMDiff
        stdComplexSymplecticForm.constSmooth := by
  have ha := NeZero.pos a
  have hb := NeZero.pos b
  set P : weightedSliceDisc b ε ⊕ weightedSliceDisc a ε → ℂ := Sum.elim (↑) (↑)
  -- Near each point the two slices are a map `s` of the coordinate `P`, with `s^* ω` the area form.
  have key (x) : ∃ s : ℂ → ℂ × ℂ, DifferentiableAt ℝ s (P x) ∧
      (fun y ↦ (WeightedPlane.equivProd a b).symm (weightedSlice a b ε y)) =ᶠ[𝓝 x]
        ((WeightedPlane.equivProd a b).symm ∘ s) ∘ P ∧
      ∀ v v', stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (fderiv ℝ s (P x) v) (fderiv ℝ s (P x) v') = stdComplexSymplecticForm v v' := by
    rcases x with w | u
    · refine ⟨weightedSliceFst a b ε, ((contDiffOn_weightedSliceFst ha).contDiffAt
        ((weightedSliceDisc b ε).isOpen.mem_nhds w.property)).differentiableAt (by simp), ?_,
        stdComplexSymplecticForm_prod_fderiv_weightedSliceFst ha
          (mem_weightedSliceDisc.1 w.property)⟩
      filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self w)]
      rintro _ ⟨y, rfl⟩
      exact congrArg (WeightedPlane.equivProd a b).symm (coe_weightedSlice_inl y)
    · refine ⟨weightedSliceSnd a b ε, ((contDiffOn_weightedSliceSnd hb).contDiffAt
        ((weightedSliceDisc a ε).isOpen.mem_nhds u.property)).differentiableAt (by simp), ?_,
        stdComplexSymplecticForm_prod_fderiv_weightedSliceSnd hb
          (mem_weightedSliceDisc.1 u.property)⟩
      filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self u)]
      rintro _ ⟨y, rfl⟩
      exact congrArg (WeightedPlane.equivProd a b).symm (coe_weightedSlice_inr y)
  refine SmoothBundleForm.ext_eval₂ fun x v v' ↦ ?_
  obtain ⟨s, hs, hev, hω⟩ := key x
  have hP : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x :=
    (isLocalDiffeomorph_sumElim_weightedSliceDisc a b ε).contMDiff.mdifferentiableAt (by simp)
  have hd (u : TangentSpace 𝓘(ℝ, ℂ) x) :
      mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ (WeightedPlane.equivProd a b).symm (weightedSlice a b ε y)) x u =
        (WeightedPlane.equivProd a b).symm (fderiv ℝ s (P x) (mvfderiv 𝓘(ℝ, ℂ) P x u)) := by
    rw [hev.mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt
      ((WeightedPlane.equivProd a b).symm.differentiableAt.comp _ hs) hP,
      (WeightedPlane.equivProd a b).symm.comp_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  rw [weightedSliceForm_def, SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback]
  refine (SymplecticForm.eval₂_constSmooth_mfderiv_eq (I := 𝓘(ℝ, ℂ))
    (WeightedPlane.symplecticForm a b)
    (fun y ↦ (WeightedPlane.equivProd a b).symm (weightedSlice a b ε y)) x v v').trans ?_
  rw [SymplecticForm.eval₂_constSmooth_mfderiv_eq, hd, hd, WeightedPlane.symplecticForm_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ← SymplecticForm.prod_apply]
  exact hω _ _

/-- **The reduced form is symplectic** on the two slice discs. -/
theorem isSymplectic_weightedSliceForm : (weightedSliceForm a b ε).IsSymplectic := by
  rw [weightedSliceForm_eq_mpullback]
  exact ⟨(SymplecticForm.isSymplectic_constSmooth _).isClosed.mpullback _ _,
    (SymplecticForm.isNondegenerate_constSmooth _).isNondegenerate_mpullback_of_isLocalDiffeomorph
      (isLocalDiffeomorph_sumElim_weightedSliceDisc a b ε)⟩

/-- **The reduced form is the pullback along the two slices** of the standard symplectic form of the
weighted plane restricted to the ellipsoid. -/
theorem mpullback_weightedSlice_eq_weightedSliceForm :
    SmoothForm.mpullback _ contMDiff_weightedSlice
        (SmoothForm.mpullback _ WeightedPlane.contMDiff_equivProd_symm_coe
          (WeightedPlane.symplecticForm a b).constSmooth) =
      weightedSliceForm a b ε := by
  rw [SmoothForm.mpullback_mpullback, weightedSliceForm_def]
  -- Both sides are pullbacks along the same map, written as a composite and as a single function.
  rfl

/-! ### The slice map is a local diffeomorphism -/

/-- **The two slices sweep out the ellipsoid.** The slice map `(u, x) ↦ u • s x` is a smooth local
diffeomorphism from the product of the circle with the two discs to the ellipsoid. -/
theorem isLocalDiffeomorph_smul_weightedSlice :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : Circle × (weightedSliceDisc b ε ⊕ weightedSliceDisc a ε) ↦
        p.1 • weightedSlice a b ε p.2) := by
  have hf := WeightedPlane.contMDiff_equivProd_symm_coe (a := a) (b := b) (ε := ε) (n := ∞)
  have hμ := (WeightedPlane.hamiltonianTorusData_momentMap (a := a) (b := b)).toIsMomentMap
  refine SmoothTwoForm.isLocalDiffeomorph_smul_of_isNondegenerate_mpullback
    (α := SmoothForm.mpullback _ hf (WeightedPlane.symplecticForm a b).constSmooth)
    contMDiff_weightedSlice (fun x u hu ↦ ?_) (fun x ↦ ?_) ?_
    (by simp [Complex.finrank_real_complex])
  · refine SmoothForm.mem_ker_bilinFormAt_iff.2 fun w ↦ ?_
    -- The ellipsoid is a level of the moment map, so the form vanishes in the orbit directions.
    exact hμ.mpullback_apply_eq_zero_of_mem_orbitTangent hf WeightedPlane.equivProd_symm_smul_coe
      WeightedPlane.momentMap_equivProd_symm_coe _ _ 0 hu
  · -- The stabilizers on the ellipsoid are finite, so the isotropy algebras vanish.
    have hε : 0 < ε := pos_of_mem_weightedEllipsoid (weightedSlice a b ε x).property (NeZero.ne ε)
    have := finite_stabilizer_weightedEllipsoid (NeZero.pos a) (NeZero.pos b) hε
      (weightedSlice a b ε x)
    exact (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := 𝓡 1)).1 inferInstance
  · rw [mpullback_weightedSlice_eq_weightedSliceForm]
    exact isSymplectic_weightedSliceForm.isNondegenerate

/-! ### The groupoid -/

variable (a b ε) in
omit [NeZero ε] in
/-- The **groupoid of the two slice charts** of the weighted projective line. Its objects are the
points of the two discs `b |w|² < 2 ε` and `a |v|² < 2 ε`, and its arrows from `x` to `y` are the
circle elements `u` with `u • s x = s y`, for the slices `s = weightedSlice a b ε`. It is the
pullback along `s` of the action groupoid of the circle on the ellipsoid
`a |z₁|² + b |z₂|² = 2 ε`. -/
abbrev WeightedSliceGroupoid : Type :=
  InducedCategory (ActionCategory Circle (weightedEllipsoid a b ε))
    fun x : weightedSliceDisc b ε ⊕ weightedSliceDisc a ε ↦
      ActionCategory.objEquiv Circle (weightedEllipsoid a b ε) (weightedSlice a b ε x)

variable (a b ε) in
/-- The source of the groupoid of the two slice charts is a local homeomorphism. -/
theorem isLocalHomeomorph_source_weightedSliceGroupoid :
    IsLocalHomeomorph (Quiver.Total.left :
      Quiver.Total (WeightedSliceGroupoid a b ε) → WeightedSliceGroupoid a b ε) :=
  InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    isLocalDiffeomorph_smul_weightedSlice.isLocalHomeomorph

/-- The arrows of the groupoid of the two slice charts carry the charts pulled back along the
source. -/
instance : ChartedSpace ℂ (Quiver.Total (WeightedSliceGroupoid a b ε)) :=
  (isLocalHomeomorph_source_weightedSliceGroupoid a b ε).chartedSpaceComap

/-- The arrows of the groupoid of the two slice charts form a smooth surface. -/
instance : IsManifold 𝓘(ℝ, ℂ) ∞ (Quiver.Total (WeightedSliceGroupoid a b ε)) :=
  (isLocalHomeomorph_source_weightedSliceGroupoid a b ε).isManifold_chartedSpaceComap

/-- **The weighted projective line is an orbifold**: the groupoid of its two slice charts is a
proper étale Lie groupoid. -/
instance : IsProperEtaleGroupoid 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (WeightedSliceGroupoid a b ε) :=
  have : ProperSMul Circle (weightedEllipsoid a b ε) := properSMul_of_compactSpace _ _
  InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul
    isLocalDiffeomorph_smul_weightedSlice

omit [NeZero ε] in
/-- **The arrows of the groupoid of the two slice charts** from `x` to `y` are the circle elements
`u` with `u • s x = s y`. -/
def weightedSliceGroupoidHomEquiv (x y : WeightedSliceGroupoid a b ε) :
    (x ⟶ y) ≃ {u : Circle // u • weightedSlice a b ε x = weightedSlice a b ε y} where
  toFun f := ⟨f.hom.hom, ActionCategory.hom_smul f.hom⟩
  invFun u := InducedCategory.homMk (Functor.Elements.homMk (u : Circle) u.property)

omit [NeZero ε] in
theorem coe_weightedSliceGroupoidHomEquiv_apply {x y : WeightedSliceGroupoid a b ε} (f : x ⟶ y) :
    (weightedSliceGroupoidHomEquiv x y f : Circle) = f.hom.hom :=
  (rfl)

omit [NeZero ε] in
@[simp]
theorem weightedSliceGroupoidHomEquiv_symm_apply_hom_hom {x y : WeightedSliceGroupoid a b ε}
    (u : {u : Circle // u • weightedSlice a b ε x = weightedSlice a b ε y}) :
    ((weightedSliceGroupoidHomEquiv x y).symm u).hom.hom = u :=
  (rfl)

omit [NeZero ε] in
/-- The identity arrow of the groupoid of the two slice charts is the identity of the circle. -/
@[simp]
theorem coe_weightedSliceGroupoidHomEquiv_id (x : WeightedSliceGroupoid a b ε) :
    (weightedSliceGroupoidHomEquiv x x (𝟙 x) : Circle) = 1 :=
  (rfl)

omit [NeZero ε] in
/-- Composing arrows of the groupoid of the two slice charts multiplies their circle elements. -/
@[simp]
theorem coe_weightedSliceGroupoidHomEquiv_comp {x y z : WeightedSliceGroupoid a b ε} (f : x ⟶ y)
    (g : y ⟶ z) :
    (weightedSliceGroupoidHomEquiv x z (f ≫ g) : Circle) =
      weightedSliceGroupoidHomEquiv y z g * weightedSliceGroupoidHomEquiv x y f :=
  (rfl)

omit [NeZero ε] in
/-- Reversing an arrow of the groupoid of the two slice charts inverts its circle element. -/
@[simp]
theorem coe_weightedSliceGroupoidHomEquiv_inv {x y : WeightedSliceGroupoid a b ε} (f : x ⟶ y) :
    (weightedSliceGroupoidHomEquiv y x (inv f) : Circle) =
      (weightedSliceGroupoidHomEquiv x y f : Circle)⁻¹ := by
  rw [coe_weightedSliceGroupoidHomEquiv_apply, coe_weightedSliceGroupoidHomEquiv_apply,
    ← inducedFunctor_map, Functor.map_inv]
  exact ActionCategory.inv_hom _

/-! ### Isotropy groups and coarse space -/

omit [NeZero ε] in
/-- **The isotropy groups of the first slice chart.** The isotropy group of a point `w` of the disc
`b |w|² < 2 ε` has order `a` at the centre and `gcd(a, b)` elsewhere. -/
theorem natCard_aut_weightedSliceGroupoid_inl (w : weightedSliceDisc b ε) :
    Nat.card (Aut (C := WeightedSliceGroupoid a b ε) (.inl w)) =
      if (w : ℂ) = 0 then a else a.gcd b := by
  have ha := NeZero.pos a
  have h₁ : (weightedSlice a b ε (.inl w) : ℂ × ℂ).1 ≠ 0 :=
    weightedSliceFst_fst_ne_zero ha (mem_weightedSliceDisc.1 w.property)
  rw [← Nat.card_congr
    (ActionCategory.stabilizerMulEquivAutInducedCategory Circle (weightedSlice a b ε) _).toEquiv]
  split_ifs with hw
  · exact natCard_stabilizer_weightedEllipsoid_of_snd_eq_zero ha h₁ (by simpa using hw)
  · exact natCard_stabilizer_weightedEllipsoid_of_ne_zero (Nat.gcd_pos_of_pos_left b ha).ne' h₁
      (by simpa using hw)

omit [NeZero ε] in
/-- **The isotropy groups of the second slice chart.** The isotropy group of a point `v` of the disc
`a |v|² < 2 ε` has order `b` at the centre and `gcd(a, b)` elsewhere. -/
theorem natCard_aut_weightedSliceGroupoid_inr (v : weightedSliceDisc a ε) :
    Nat.card (Aut (C := WeightedSliceGroupoid a b ε) (.inr v)) =
      if (v : ℂ) = 0 then b else a.gcd b := by
  have hb := NeZero.pos b
  have h₂ : (weightedSlice a b ε (.inr v) : ℂ × ℂ).2 ≠ 0 := by
    rw [coe_weightedSlice_inr, weightedSliceSnd_eq_swap, Prod.snd_swap]
    exact weightedSliceFst_fst_ne_zero hb (mem_weightedSliceDisc.1 v.property)
  rw [← Nat.card_congr
    (ActionCategory.stabilizerMulEquivAutInducedCategory Circle (weightedSlice a b ε) _).toEquiv]
  split_ifs with hv
  · exact natCard_stabilizer_weightedEllipsoid_of_fst_eq_zero hb (by simpa using hv) h₂
  · exact natCard_stabilizer_weightedEllipsoid_of_ne_zero (Nat.gcd_pos_of_pos_right a hb).ne'
      (by simpa using hv) h₂

variable (a b ε) in
/-- **The coarse space is the reduced space.** The space of isomorphism classes of the groupoid of
the two slice charts is homeomorphic to the orbit space `E / S¹` of the ellipsoid, by the slice
charts `TauCeti.Toric.weightedSliceChartFst` and `TauCeti.Toric.weightedSliceChartSnd`. -/
theorem exists_homeomorph_isomorphismClasses_weightedSliceGroupoid :
    ∃ e : Quotient (isIsomorphicSetoid (WeightedSliceGroupoid a b ε)) ≃ₜ
        MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε),
      (∀ w, e (Quotient.mk _ (.inl w)) = weightedSliceChartFst a b ε w) ∧
        ∀ v, e (Quotient.mk _ (.inr v)) = weightedSliceChartSnd a b ε v := by
  obtain ⟨e, he⟩ := InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel
    isLocalDiffeomorph_smul_weightedSlice.isLocalHomeomorph
    (exists_smul_weightedSlice_eq (a := a) (b := b) (ε := ε))
  exact ⟨e, fun w ↦ (he _).trans (mk_weightedSlice_inl w),
    fun v ↦ (he _).trans (mk_weightedSlice_inr v)⟩

/-! ### The reduced form on the groupoid -/

/-- **The reduced form is an invariant form of the groupoid**: its pullbacks along the source and
the target agree, so it is preserved by the residual groups and by the changes of charts. -/
theorem weightedSliceForm_mem_invariantForms :
    weightedSliceForm a b ε ∈ Quiver.invariantForms (C := WeightedSliceGroupoid a b ε)
      𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ))).contMDiff
      (IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ))).contMDiff
      ℝ 2 := by
  rw [weightedSliceForm_def]
  exact (WeightedPlane.hamiltonianTorusData_momentMap (a := a) (b := b)).toIsMomentMap
    |>.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul
      WeightedPlane.hamiltonianTorusData_momentMap.mpullback_smul
      WeightedPlane.contMDiff_equivProd_symm_coe WeightedPlane.equivProd_symm_smul_coe
      WeightedPlane.momentMap_equivProd_symm_coe
      isLocalDiffeomorph_smul_weightedSlice

end

end TauCeti.Toric
