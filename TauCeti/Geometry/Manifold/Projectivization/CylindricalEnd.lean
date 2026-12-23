/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.Instances.Sphere.CylindricalEnd
public import TauCeti.Geometry.Manifold.Projectivization.SphereLineQuotient
public import TauCeti.Geometry.Manifold.Projectivization.StereographicBall
import TauCeti.Analysis.Real.Sqrt

/-!
# Cutting the cylindrical end of punctured real projective space

The identification `SphereLineQuotient.diffeomorphProjectivePuncture` uses stereographic
coordinates of radius `2 exp z`. Represent an orbit of height `a > 0` on the negative
half-cylinder. Its stereographic radius is then `2 exp (-a)`, strictly inside the
hemisphere of radius two. Using `unitBallDiffeomorph` to parametrize this hemisphere
gives a single open embedding of the entire model space, valid for every cut.

The image of the compact truncation is exactly the `ballExterior` for this embedding.
The identification on the cutting sphere retains the angular parameter, so it can
be used with the sphere bicollar of the deleted ball. In dimension three this gives
the projective cap of J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*,
Definitions 9.72–9.78, in the quotient model of Theorem 9.42.
-/

public section

open Function Manifold Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.SphereLineQuotient

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The radius deleted in full Euclidean coordinates by a cut at positive height `a`. -/
def cutRadius (a : ℝ) : ℝ :=
  Real.exp (-a) / Real.sqrt (1 - Real.exp (-a) ^ 2)

theorem cutRadius_def (a : ℝ) :
    cutRadius a = Real.exp (-a) / Real.sqrt (1 - Real.exp (-a) ^ 2) := (rfl)

private theorem cutRadius_denom_pos {a : ℝ} (ha : 0 < a) :
    0 < Real.sqrt (1 - Real.exp (-a) ^ 2) :=
  Real.sqrt_one_sub_sq_pos ⟨neg_one_lt_zero.trans (Real.exp_pos _),
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)⟩

theorem cutRadius_pos {a : ℝ} (ha : 0 < a) : 0 < cutRadius a :=
  div_pos (Real.exp_pos _) (cutRadius_denom_pos ha)

/-- Moving a cut towards the puncture strictly shrinks the deleted ball. -/
theorem strictAntiOn_cutRadius : StrictAntiOn cutRadius (Ioi 0) := by
  intro a ha b _ hab
  rw [cutRadius_def, cutRadius_def]
  gcongr
  exact cutRadius_denom_pos ha

variable (n : ℕ)

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "F" => EuclideanSpace ℝ (Fin (n + 1 + 1))
local notation "S" => sphere (0 : E) 1
local notation "S'" => sphere (0 : F) 1
local notation "RP" => RealProjectiveSpace (n + 1)
local notation "φ" => RealProjectiveSpace.stereographicBallMap (n + 1)

/-- The attaching map at positive height preserves the angular parameter of the
positive cylinder representative. -/
theorem coe_diffeomorphProjectivePuncture_mk_slice (v : S') {a : ℝ} (ha : 0 < a) (x : S) :
    (diffeomorphProjectivePuncture n v (mk n (x, a)) : RP) = φ v (cutRadius a • (x : E)) := by
  let u : unitBallOpens E := ⟨Real.exp (-a) • (x : E), mem_unitBallOpens.mpr (by
    rw [norm_smul_of_nonneg (Real.exp_pos _).le, norm_eq_of_mem_sphere x, mul_one]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))⟩
  have hu : unitBallDiffeomorph E u = cutRadius a • (x : E) := by
    rw [unitBallDiffeomorph_apply, OpenPartialHomeomorph.univUnitBall_symm_apply]
    dsimp only [u]
    rw [norm_smul_of_nonneg (Real.exp_pos _).le, norm_eq_of_mem_sphere x, mul_one,
      smul_smul, cutRadius_def, inv_mul_eq_div]
  have he : mk n (-x, -a) = mk n (x, a) := (mk_eq_mk_iff n _ _).mpr (.inr rfl)
  rw [← he, diffeomorphProjectivePuncture_mk, RealProjectiveSpace.stereographicBallMap_apply,
    ← hu, Diffeomorph.symm_apply_apply]
  simp only [u, coe_neg_sphere, smul_neg, smul_smul, neg_mul, neg_smul]

private theorem coe_diffeomorphProjectivePuncture_mk_zero_notMem_range (v : S') (x : S) :
    (diffeomorphProjectivePuncture n v (mk n (x, 0)) : RP) ∉ range (φ v) := by
  rintro ⟨y, hy⟩
  rw [RealProjectiveSpace.stereographicBallMap_apply, diffeomorphProjectivePuncture_mk,
    RealProjectiveSpace.mk_eq_mk_iff] at hy
  have he : ⟪((stereographic' (n + 1) v).symm ((2 * Real.exp 0) • (x : E)) : F),
      (v : F)⟫_ℝ = 0 := by
    rw [inner_coe_stereographic'_symm_apply, norm_smul, norm_eq_of_mem_sphere x]
    norm_num
  have h := RealProjectiveSpace.inner_stereographicBallMap_lift_neg (n + 1) v y
  rcases hy with hy | hy
  · rw [hy, he] at h
    exact lt_irrefl _ h
  · rw [hy, coe_neg_sphere, inner_neg_left, he, neg_zero] at h
    exact lt_irrefl _ h

/-- The exterior side of the cutting sphere corresponds to the bounded side in
absolute height, including the projective slice at height zero. -/
theorem coe_diffeomorphProjectivePuncture_mem_ballExterior_iff (v : S') {a : ℝ}
    (ha : 0 < a) (q : SphereLineQuotient n) :
    (diffeomorphProjectivePuncture n v q : RP) ∈ ballExterior (φ v) (cutRadius a) ↔
      height n q ≤ a := by
  obtain ⟨x, hx⟩ := exists_mk_height n q
  rw [mem_ballExterior]
  nth_rw 1 [← hx]
  rcases (height_nonneg n q).eq_or_lt with h | h
  · rw [← h]
    exact iff_of_true (fun hm ↦ coe_diffeomorphProjectivePuncture_mk_zero_notMem_range n v x
      (image_subset_range _ _ hm)) ha.le
  rw [coe_diffeomorphProjectivePuncture_mk_slice n v h,
    (RealProjectiveSpace.isOpenEmbedding_stereographicBallMap (n + 1) v).injective.mem_set_image,
    mem_ball_zero_iff, norm_smul_of_nonneg (cutRadius_pos h).le, norm_eq_of_mem_sphere x,
    mul_one, not_lt]
  exact strictAntiOn_cutRadius.le_iff_ge ha h

/-- The closed truncation of the cylinder quotient is precisely projective space
with the open coordinate ball removed. -/
theorem image_diffeomorphProjectivePuncture_height_le (v : S') {a : ℝ} (ha : 0 < a) :
    (Subtype.val ∘ diffeomorphProjectivePuncture n v) '' {q | height n q ≤ a} =
      ballExterior (φ v) (cutRadius a) := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (coe_diffeomorphProjectivePuncture_mem_ballExterior_iff n v ha q).mpr hq
  · intro hy
    have hmem : y ∈ RealProjectiveSpace.puncture (n + 1) v := by
      rw [RealProjectiveSpace.mem_puncture_iff]
      rintro rfl
      exact (mem_ballExterior.mp hy) ⟨0, mem_ball_self (cutRadius_pos ha),
        RealProjectiveSpace.stereographicBallMap_zero _ _⟩
    obtain ⟨q, hq⟩ := (diffeomorphProjectivePuncture n v).surjective ⟨y, hmem⟩
    rw [Diffeomorph.coe_toEquiv] at hq
    refine ⟨q, (coe_diffeomorphProjectivePuncture_mem_ballExterior_iff n v ha q).mp ?_,
      congrArg Subtype.val hq⟩
    rw [hq]
    exact hy

/-- The cutting level maps onto the frontier of the projective cap. -/
theorem image_diffeomorphProjectivePuncture_height_eq (v : S') {a : ℝ} (ha : 0 < a) :
    (Subtype.val ∘ diffeomorphProjectivePuncture n v) '' {q | height n q = a} =
      frontier (ballExterior (φ v) (cutRadius a)) := by
  rw [(RealProjectiveSpace.isOpenEmbedding_stereographicBallMap _ v).frontier_ballExterior
      (cutRadius_pos ha).ne', ← range_smul_coe_sphere (cutRadius_pos ha),
    ← range_mk_slice n ha.le, ← range_comp, ← range_comp]
  exact congrArg range (funext (coe_diffeomorphProjectivePuncture_mk_slice n v ha))

/-- Identify the compact projective cap with the ball exterior in the coordinates
used by the sphere bicollar. -/
def homeomorphBallExterior (v : S') {a : ℝ} (ha : 0 < a) :
    {q // height n q ≤ a} ≃ₜ ballExterior (φ v) (cutRadius a) :=
  (IsEmbedding.subtypeVal.comp
    (diffeomorphProjectivePuncture n v).toHomeomorph.isEmbedding).homeomorphImage
      {q | height n q ≤ a} |>.trans
    (Homeomorph.setCongr (image_diffeomorphProjectivePuncture_height_le n v ha))

@[simp]
theorem coe_homeomorphBallExterior_apply (v : S') {a : ℝ} (ha : 0 < a)
    (q : {q // height n q ≤ a}) :
    (homeomorphBallExterior n v ha q : RP) = diffeomorphProjectivePuncture n v q := (rfl)

@[simp]
theorem coe_diffeomorphProjectivePuncture_homeomorphBallExterior_symm (v : S') {a : ℝ}
    (ha : 0 < a) (y : ballExterior (φ v) (cutRadius a)) :
    (diffeomorphProjectivePuncture n v ((homeomorphBallExterior n v ha).symm y) : RP) = y := by
  rw [← coe_homeomorphBallExterior_apply n v ha, Homeomorph.apply_symm_apply]

end TauCeti.SphereLineQuotient
