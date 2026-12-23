/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
public import TauCeti.Geometry.Manifold.Instances.Icc.Product
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Examples.Sphere
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Instances.Cylinder

/-!
# The ball and the spherical shell as regular domains

The squared norm gives compatible smooth models for cutting a ball along a concentric
sphere. On the unit ball, `TauCeti.normSqSublevelDiffeomorphClosedBall` compares the
sublevel atlas with the inversion charts of `Metric.closedBall` by the identity on points.

On the closed shell `r ≤ ‖x‖ ≤ R` with `0 < r < R`, the regular band of the squared norm
admits polar coordinates up to both boundary spheres. `TauCeti.normSqBandDiffeomorph`
uses the half-space atlas `ModelWithCorners.prodIccBandChartedSpace` on `Sⁿ × [r, R]`.
Its interval coordinate is the radius itself, so the two faces are parametrized by
`u ↦ r • u` and `u ↦ R • u` in that order.
-/

public noncomputable section

open Metric Module Set
open scoped ContDiff Manifold Fact.Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [hd : Fact (finrank ℝ E = n + 1)]

section Ball

/-- The regular sublevel of the squared norm at one is diffeomorphic by the identity
to the closed unit ball with its inversion charts. -/
def normSqSublevelDiffeomorphClosedBall :
    letI := normSqSublevelChartedSpace one_pos hd.out
    {x : E | ‖x‖ ^ 2 ≤ 1} ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ closedBall (0 : E) 1 := by
  letI := normSqSublevelChartedSpace one_pos hd.out
  let e : {x : E | ‖x‖ ^ 2 ≤ 1} ≃ closedBall (0 : E) 1 :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [mem_ofPred_eq, mem_closedBall_zero_iff, sq_le_one_iff₀ (norm_nonneg _)]
  refine { e with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply contMDiff_iff_comp_subtypeVal_closedBall.mpr
    exact contMDiff_subtypeVal_scalarRegularSublevel (isRegularValue_norm_sq one_ne_zero)
      hd.out (by simp) (contDiff_norm_sq ℝ).contMDiff
  · apply contMDiffOn_univ.mp
    apply (contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
      (isRegularValue_norm_sq one_ne_zero) hd.out (by simp) (contDiff_norm_sq ℝ).contMDiff
      le_rfl).mp
    exact contMDiff_subtypeVal_closedBall.contMDiffOn

@[simp]
theorem coe_normSqSublevelDiffeomorphClosedBall_apply (x : {x : E | ‖x‖ ^ 2 ≤ 1}) :
    (normSqSublevelDiffeomorphClosedBall (n := n) x : E) = x := (rfl)

@[simp]
theorem coe_normSqSublevelDiffeomorphClosedBall_symm_apply (x : closedBall (0 : E) 1) :
    letI := normSqSublevelChartedSpace one_pos hd.out
    ((normSqSublevelDiffeomorphClosedBall (n := n)).symm x : E) = x := (rfl)

/-- The comparison of ball atlases intertwines their canonical boundary identifications
with the stereographic sphere. -/
theorem restrictBoundary_normSqSublevelDiffeomorphClosedBall :
    letI := normSqSublevelChartedSpace one_pos hd.out
    (normSqSublevelDiffeomorphClosedBall (E := E) (n := n)).restrictBoundary =
      normSqSublevelBoundaryDiffeomorphSphere.trans
        (sphereDiffeomorphBoundaryClosedBall.ofLE le_top) := by
  ext x
  simp

end Ball

section Band

/-- The regular band used for a shell has the same points as the closed interval
of radii. Squaring preserves the order on the nonnegative half-line. -/
theorem preimage_norm_sq_Icc {V : Type*} [SeminormedAddGroup V] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun x : V ↦ ‖x‖ ^ 2) ⁻¹' Icc (a ^ 2) (b ^ 2) = {x | ‖x‖ ∈ Icc a b} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, mem_Icc, sq_le_sq₀ ha (norm_nonneg x),
    sq_le_sq₀ (norm_nonneg x) hb]

variable {r R : ℝ} (hr : 0 < r) [hR : Fact (r < R)]

local notation "Shell" => ((fun x : E ↦ ‖x‖ ^ 2) ⁻¹' Icc (r ^ 2) (R ^ 2))
local notation "S" => sphere (0 : E) 1

/-- The half-space atlas of the spherical shell, as a regular band of `x ↦ ‖x‖²`. -/
abbrev normSqBandChartedSpace (hn : finrank ℝ E = n + 1) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) Shell :=
  scalarRegularBandChartedSpace (contDiff_norm_sq ℝ).contMDiff hn
    (isRegularValue_norm_sq (pow_ne_zero 2 hr.ne'))
    (isRegularValue_norm_sq (pow_ne_zero 2 (hr.trans hR.out).ne'))
    (pow_lt_pow_left₀ hR.out hr.le two_ne_zero)

omit hd in
/-- The regular-band atlas gives the shell a manifold structure with boundary. -/
theorem isManifold_normSqBand (hn : finrank ℝ E = n + 1) {k : ℕ∞ω} :
    letI := normSqBandChartedSpace (R := R) hr hn
    IsManifold (𝓡∂ (n + 1)) k Shell := by
  by_cases hk : k = 0
  · subst k; infer_instance
  exact isManifold_scalarRegularBand hn (isRegularValue_norm_sq (pow_ne_zero 2 hr.ne'))
    (isRegularValue_norm_sq (pow_ne_zero 2 (hr.trans hR.out).ne'))
    (ENat.one_le_iff_ne_zero_withTop.mpr hk)
    (contDiff_norm_sq ℝ).contMDiff (pow_lt_pow_left₀ hR.out hr.le two_ne_zero)

omit hd in
/-- A point is on the manifold boundary of the shell precisely at an endpoint radius. -/
@[simp]
theorem mem_boundary_normSqBand (hn : finrank ℝ E = n + 1) (x : Shell) :
    letI := normSqBandChartedSpace (R := R) hr hn
    x ∈ (𝓡∂ (n + 1)).boundary Shell ↔ ‖(x : E)‖ = r ∨ ‖(x : E)‖ = R := by
  have hpos := hr.trans hR.out
  rw [boundary_scalarRegularBand hn (isRegularValue_norm_sq (pow_ne_zero 2 hr.ne'))
    (isRegularValue_norm_sq (pow_ne_zero 2 hpos.ne')) le_rfl (contDiff_norm_sq ℝ).contMDiff
    (pow_lt_pow_left₀ hR.out hr.le two_ne_zero), mem_ofPred_eq]
  simp only [sq_eq_sq₀ (norm_nonneg _) hr.le, sq_eq_sq₀ (norm_nonneg _) hpos.le]

/-- Polar coordinates from the shell with its regular-band atlas to the cylinder
with its product atlas. The direction is the one from `TauCeti.radialPolarDiffeomorph`. -/
private def shellPolar :
    letI := normSqBandChartedSpace (R := R) hr hd.out
    Shell ≃ₘ⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ S × Icc r R := by
  letI := normSqBandChartedSpace (R := R) hr hd.out
  have hpos := hr.trans hR.out
  have hmem := Set.ext_iff.mp (preimage_norm_sq_Icc (V := E) hr.le hpos.le)
  have hx (x : Shell) : ‖(x : E)‖ ∈ Icc r R := (hmem x.val).mp x.property
  let j : Shell → puncturedSpace E := fun x ↦
    ⟨x.val, mem_puncturedSpace.mpr (norm_pos_iff.mp (hr.trans_le (hx x).1))⟩
  let P := radialPolarDiffeomorph (n := n) (V := E)
  have hnorm (p : S × Icc r R) := norm_smul_of_mem_sphere (hr.le.trans p.2.prop.1) p.1
  have ha := isRegularValue_norm_sq (E := E) (pow_ne_zero 2 hr.ne')
  have hb := isRegularValue_norm_sq (E := E) (pow_ne_zero 2 hpos.ne')
  have hab := pow_lt_pow_left₀ hR.out hr.le two_ne_zero
  refine
    { toFun := fun x ↦ ((P.symm (j x)).2, ⟨‖(x : E)‖, hx x⟩)
      invFun := fun p ↦ ⟨(p.2 : ℝ) • (p.1 : E),
        (hmem _).mpr (by rw [mem_ofPred_eq, hnorm]; exact p.2.prop)⟩
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro x
    refine Subtype.ext ?_
    simpa only [P, coe_radialPolarDiffeomorph_apply, coe_radialPolarDiffeomorph_symm_apply_fst,
      j] using congrArg Subtype.val (P.apply_symm_apply (j x))
  · intro p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hnorm p))
    simp only [P, j, coe_radialPolarDiffeomorph_symm_apply_snd, hnorm p,
      inv_smul_smul₀ (hr.trans_le p.2.prop.1).ne']
  · have hj : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ j :=
      (ContMDiff.subtypeVal_comp_iff (puncturedSpace E) j).mp
        (contMDiff_subtypeVal_scalarRegularBand hd.out ha hb (by simp)
          (contDiff_norm_sq ℝ).contMDiff hab)
    refine (P.symm.contMDiff.comp hj).snd.prodMk
      (contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_subtypeVal.norm.subtype_mk _, ?_⟩)
    simpa only [P, Function.comp_def, coe_radialPolarDiffeomorph_symm_apply_fst, j] using
      (contMDiff_subtypeVal.comp (P.symm.contMDiff.comp hj).fst)
  · apply contMDiffOn_univ.mp
    apply (contMDiffOn_subtypeVal_comp_scalarRegularBand_iff hd.out ha hb (by simp)
      (contDiff_norm_sq ℝ).contMDiff hab le_rfl).mp
    exact ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn

/-- **Polar coordinates on a closed shell.** The regular band of the squared norm between
`r²` and `R²` is diffeomorphic to the cylinder on the unit sphere, with the half-space
atlas on each side. The interval coordinate increases outwards. -/
def normSqBandDiffeomorph :
    letI := normSqBandChartedSpace (R := R) hr hd.out
    letI := (𝓡 n).prodIccBandChartedSpace S (finrank_euclideanSpace_fin ..) r R
    Shell ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ S × Icc r R :=
  letI := normSqBandChartedSpace (R := R) hr hd.out
  letI := (𝓡 n).prodIccBandChartedSpace S (finrank_euclideanSpace_fin ..) r R
  (shellPolar hr).trans
    ((𝓡 n).prodIccBandDiffeomorph S (finrank_euclideanSpace_fin ..) r R).symm

/-- The sphere coordinate is the unit direction. -/
@[simp]
theorem coe_normSqBandDiffeomorph_apply_fst (x : Shell) :
    ((normSqBandDiffeomorph (n := n) hr x).1 : E) = ‖(x : E)‖⁻¹ • (x : E) := by
  simp only [normSqBandDiffeomorph, Diffeomorph.coe_trans,
    ModelWithCorners.coe_prodIccBandDiffeomorph_symm, Function.comp_apply, id_eq]
  exact coe_radialPolarDiffeomorph_symm_apply_snd (n := n) (V := E) _

/-- The interval coordinate is the radius. -/
@[simp]
theorem coe_normSqBandDiffeomorph_apply_snd (x : Shell) :
    ((normSqBandDiffeomorph (n := n) hr x).2 : ℝ) = ‖(x : E)‖ := by
  simp only [normSqBandDiffeomorph, Diffeomorph.coe_trans,
    ModelWithCorners.coe_prodIccBandDiffeomorph_symm, Function.comp_apply, id_eq]
  rfl

/-- The polar parametrization multiplies the unit direction by the radius. -/
@[simp]
theorem coe_normSqBandDiffeomorph_symm_apply (p : S × Icc r R) :
    letI := normSqBandChartedSpace (R := R) hr hd.out
    letI := (𝓡 n).prodIccBandChartedSpace S (finrank_euclideanSpace_fin ..) r R
    ((normSqBandDiffeomorph (n := n) hr).symm p : E) = (p.2 : ℝ) • (p.1 : E) := by
  simp only [normSqBandDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.symm_symm,
    Diffeomorph.coe_trans, ModelWithCorners.coe_prodIccBandDiffeomorph, Function.comp_apply, id_eq]
  rfl

/-- Parametrize the boundary of the shell by two copies of the unit sphere, inner face
first. This uses the induced boundary manifold structure on the regular band. -/
def normSqBandBoundaryDiffeomorph :
    letI := normSqBandChartedSpace (R := R) hr hd.out
    (S ⊕ S) ≃ₘ⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary Shell) := by
  letI := normSqBandChartedSpace (R := R) hr hd.out
  letI := (𝓡 n).prodIccBandChartedSpace S (finrank_euclideanSpace_fin ..) r R
  exact ((𝓡 n).prodIccBandBoundaryDiffeomorph S (finrank_euclideanSpace_fin ..) r R).trans
    (normSqBandDiffeomorph hr).symm.restrictBoundary

@[simp]
theorem coe_normSqBandBoundaryDiffeomorph_inl (u : S) :
    ((normSqBandBoundaryDiffeomorph (n := n) (R := R) hr (.inl u)).val : E) = r • (u : E) := by
  let := normSqBandChartedSpace (R := R) hr hd.out
  let := (𝓡 n).prodIccBandChartedSpace S (finrank_euclideanSpace_fin ..) r R
  simp [normSqBandBoundaryDiffeomorph, -Diffeomorph.restrictBoundary_symm]

@[simp]
theorem coe_normSqBandBoundaryDiffeomorph_inr (u : S) :
    ((normSqBandBoundaryDiffeomorph (n := n) (R := R) hr (.inr u)).val : E) = R • (u : E) := by
  let := normSqBandChartedSpace (R := R) hr hd.out
  let := (𝓡 n).prodIccBandChartedSpace S (finrank_euclideanSpace_fin ..) r R
  simp [normSqBandBoundaryDiffeomorph, -Diffeomorph.restrictBoundary_symm]

/-- The inverse parametrization selects the inner or outer summand by radius and
returns the unit direction in that summand. -/
theorem normSqBandBoundaryDiffeomorph_symm_apply :
    letI := normSqBandChartedSpace (R := R) hr hd.out
    ∀ x : (𝓡∂ (n + 1)).boundary Shell,
      (normSqBandBoundaryDiffeomorph hr).symm x =
        if ‖x.val.val‖ = r then .inl (normSqBandDiffeomorph (n := n) hr x.val).1
        else .inr (normSqBandDiffeomorph (n := n) hr x.val).1 := by
  let := normSqBandChartedSpace (R := R) hr hd.out
  let := (𝓡 n).prodIccBandChartedSpace S (finrank_euclideanSpace_fin ..) r R
  intro x
  simp only [normSqBandBoundaryDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, Diffeomorph.restrictBoundary_symm, Diffeomorph.symm_symm,
    ModelWithCorners.prodIccBandBoundaryDiffeomorph_symm_apply,
    Diffeomorph.coe_restrictBoundary_apply, Subtype.ext_iff, coe_normSqBandDiffeomorph_apply_snd]
  simp

end Band

end TauCeti
