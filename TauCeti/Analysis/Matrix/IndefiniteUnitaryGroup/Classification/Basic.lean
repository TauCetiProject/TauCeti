/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HomogeneousSpace
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.FixedPoints
import TauCeti.GroupTheory.GroupAction.Burnside

/-!
# Elliptic, parabolic and loxodromic elements of `PU(1, q)`

Let `𝕜` be `ℝ` or `ℂ`. The group `PU(1, q)` acts on the open unit ball of `EuclideanSpace 𝕜 q` and
on its boundary, the unit sphere. A nontrivial element is

* **elliptic** if it fixes a point of the ball;
* **parabolic** if it fixes no point of the ball and exactly one point of the sphere;
* **loxodromic** if it fixes no point of the ball and exactly two points of the sphere.

Every nontrivial element is of exactly one type. The type does not change under conjugation and
inversion. On a lift `g ∈ U(1, q)` the conditions are read from the fractional linear map
`ballMap g`, and they do not depend on the lift.

The type is also visible in the eigenvalue `ballMapDenom g b` of a lift at a fixed point `b` of the
sphere: the element is loxodromic exactly when some such eigenvalue has modulus different from `1`.

## Main definitions

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsElliptic`,
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsParabolic` and
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsLoxodromic`: the three types.

## Main results

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.isElliptic_or_isParabolic_or_isLoxodromic`:
  every nontrivial element has one of the three types. The types exclude each other
  (`IsElliptic.not_isParabolic`, `IsElliptic.not_isLoxodromic`, `IsParabolic.not_isLoxodromic`).
  An element without fixed points in the ball is parabolic or loxodromic
  (`isParabolic_or_isLoxodromic_of_fixedBy_ball_eq_empty`).
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.isElliptic_mk_iff`,
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.isParabolic_mk_iff` and
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.isLoxodromic_mk_iff`: the types on lifts.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.isLoxodromic_mk_iff_norm_ballMapDenom_ne_one`:
  the type of an element fixing a boundary point, from the eigenvalue of a lift there.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsElliptic.isOfFinOrder`: an elliptic element of
  a discrete subgroup has finite order.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999).
-/

public section

open Matrix Metric MulAction Matrix.GeneralLinearGroup

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open indefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {γ σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}

/-! ### The three types -/

/-- An element of `PU(1, q)` is **elliptic** if it is nontrivial and fixes a point of the open unit
ball. -/
def IsElliptic (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) : Prop :=
  γ ≠ 1 ∧ (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ).Nonempty

/-- An element of `PU(1, q)` is **parabolic** if it fixes no point of the open unit ball and exactly
one point of the unit sphere. -/
def IsParabolic (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) : Prop :=
  fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅ ∧
    (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).ncard = 1

/-- An element of `PU(1, q)` is **loxodromic** if it fixes no point of the open unit ball and
exactly two points of the unit sphere. -/
def IsLoxodromic (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) : Prop :=
  fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅ ∧
    (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).ncard = 2

theorem isElliptic_iff : IsElliptic γ ↔
    γ ≠ 1 ∧ (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ).Nonempty :=
  Iff.rfl

theorem isParabolic_iff : IsParabolic γ ↔
    fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅ ∧
      (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).ncard = 1 :=
  Iff.rfl

theorem isLoxodromic_iff : IsLoxodromic γ ↔
    fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅ ∧
      (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).ncard = 2 :=
  Iff.rfl

theorem IsElliptic.ne_one (h : IsElliptic γ) : γ ≠ 1 := h.1

/-- An elliptic element fixes a point of the open unit ball. -/
theorem IsElliptic.nonempty_fixedBy_ball (h : IsElliptic γ) :
    (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ).Nonempty := h.2

/-- A parabolic element fixes no point of the open unit ball. -/
theorem IsParabolic.fixedBy_ball_eq_empty (h : IsParabolic γ) :
    fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅ := h.1

/-- A parabolic element fixes exactly one point of the unit sphere. -/
theorem IsParabolic.ncard_fixedBy_sphere (h : IsParabolic γ) :
    (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).ncard = 1 := h.2

/-- Two fixed points of a parabolic element on the unit sphere are equal. -/
theorem IsParabolic.eq_of_mem_fixedBy_sphere (h : IsParabolic γ)
    {b b' : sphere (0 : EuclideanSpace 𝕜 q) 1}
    (hb : b ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ)
    (hb' : b' ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ) : b = b' := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h.ncard_fixedBy_sphere
  rw [ha, Set.mem_singleton_iff] at hb hb'
  rw [hb, hb']

/-- A loxodromic element fixes no point of the open unit ball. -/
theorem IsLoxodromic.fixedBy_ball_eq_empty (h : IsLoxodromic γ) :
    fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅ := h.1

/-- A loxodromic element fixes exactly two points of the unit sphere. -/
theorem IsLoxodromic.ncard_fixedBy_sphere (h : IsLoxodromic γ) :
    (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).ncard = 2 := h.2

/-! ### The types on lifts -/

/-- The class of `g` fixes a point of the open ball exactly when `ballMap g` does. -/
theorem mem_fixedBy_ball_mk {w : ball (0 : EuclideanSpace 𝕜 q) 1} :
    w ∈ fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ↔
      ballMap (g : GL (Fin 1 ⊕ q) 𝕜) w = w := by
  rw [mem_fixedBy, Subtype.ext_iff, coe_mk_smul_ball]

/-- The class of `g` fixes a point of the unit sphere exactly when `ballMap g` does. -/
theorem mem_fixedBy_sphere_mk {b : sphere (0 : EuclideanSpace 𝕜 q) 1} :
    b ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ↔
      ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b := by
  rw [mem_fixedBy, Subtype.ext_iff, coe_mk_smul_sphere]

/-- The class of `g` has no fixed point in the open ball exactly when `ballMap g` has none. -/
theorem fixedBy_ball_mk_eq_empty_iff :
    fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = ∅ ↔
      ∀ w ∈ ball (0 : EuclideanSpace 𝕜 q) 1, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) w ≠ w := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_fixedBy_ball_mk, Subtype.forall, ne_eq]

/-- The fixed points of the class of `g` on the unit sphere are those of `ballMap g`. -/
theorem coe_image_fixedBy_sphere_mk :
    (↑) '' fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
      {b ∈ sphere (0 : EuclideanSpace 𝕜 q) 1 | ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b} := by
  ext b
  simp only [Set.mem_image, mem_fixedBy_sphere_mk, Subtype.exists, exists_and_right,
    exists_eq_right, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, h⟩, fun ⟨hb, h⟩ ↦ ⟨hb, h⟩⟩

private theorem ncard_fixedBy_sphere_mk :
    (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)).ncard =
      {b ∈ sphere (0 : EuclideanSpace 𝕜 q) 1 | ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b}.ncard := by
  rw [← coe_image_fixedBy_sphere_mk, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- The class of `g ∈ U(1, q)` is elliptic exactly when `ballMap g` fixes a point of the open unit
ball but not every point of it. -/
theorem isElliptic_mk_iff :
    IsElliptic (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ↔
      (∃ w ∈ ball (0 : EuclideanSpace 𝕜 q) 1, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) w ≠ w) ∧
        ∃ w ∈ ball (0 : EuclideanSpace 𝕜 q) 1, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) w = w := by
  have h1 : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ≠ 1 ↔
      ∃ w ∈ ball (0 : EuclideanSpace 𝕜 q) 1, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) w ≠ w := by
    rw [← QuotientGroup.mk_one, ne_eq, ← eqOn_ballMap_ball_iff]
    simp [Set.EqOn]
  rw [isElliptic_iff, h1, Set.Nonempty]
  simp only [mem_fixedBy_ball_mk, Subtype.exists, exists_prop]

/-- The class of `g ∈ U(1, q)` is parabolic exactly when `ballMap g` has no fixed point in the open
unit ball and exactly one on the unit sphere. -/
theorem isParabolic_mk_iff :
    IsParabolic (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ↔
      (∀ w ∈ ball (0 : EuclideanSpace 𝕜 q) 1, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) w ≠ w) ∧
        ∃! b, b ∈ sphere (0 : EuclideanSpace 𝕜 q) 1 ∧ ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b := by
  rw [isParabolic_iff, fixedBy_ball_mk_eq_empty_iff, ncard_fixedBy_sphere_mk, Set.ncard_eq_one,
    Set.singleton_iff_unique_mem]
  simp only [Set.mem_ofPred_eq]

/-- The class of `g ∈ U(1, q)` is loxodromic exactly when `ballMap g` has no fixed point in the open
unit ball and exactly two on the unit sphere. -/
theorem isLoxodromic_mk_iff :
    IsLoxodromic (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ↔
      (∀ w ∈ ball (0 : EuclideanSpace 𝕜 q) 1, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) w ≠ w) ∧
        {b ∈ sphere (0 : EuclideanSpace 𝕜 q) 1 |
          ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b}.ncard = 2 := by
  rw [isLoxodromic_iff, fixedBy_ball_mk_eq_empty_iff, ncard_fixedBy_sphere_mk]

/-! ### The trichotomy -/

/-- An element without fixed points in the open unit ball is nontrivial. -/
theorem ne_one_of_fixedBy_ball_eq_empty
    (h : fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅) : γ ≠ 1 := by
  rintro rfl
  rw [fixedBy_one_eq_univ] at h
  exact Set.notMem_empty (origin : ball (0 : EuclideanSpace 𝕜 q) 1) (h ▸ Set.mem_univ _)

theorem IsParabolic.ne_one (h : IsParabolic γ) : γ ≠ 1 := ne_one_of_fixedBy_ball_eq_empty h.1

theorem IsLoxodromic.ne_one (h : IsLoxodromic γ) : γ ≠ 1 := ne_one_of_fixedBy_ball_eq_empty h.1

theorem IsElliptic.not_isParabolic (h : IsElliptic γ) : ¬IsParabolic γ :=
  fun h' ↦ h.2.ne_empty h'.1

theorem IsElliptic.not_isLoxodromic (h : IsElliptic γ) : ¬IsLoxodromic γ :=
  fun h' ↦ h.2.ne_empty h'.1

theorem IsParabolic.not_isLoxodromic (h : IsParabolic γ) : ¬IsLoxodromic γ :=
  fun h' ↦ absurd (h.2.symm.trans h'.2) (by decide)

/-- An element of `PU(1, q)` with no fixed point in the open ball fixes a point of the sphere. -/
theorem nonempty_fixedBy_sphere (h : fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅) :
    (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).Nonempty := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
  obtain ⟨x, hx, hgx⟩ := exists_ballMap_eq_self g.property
  rcases hx.lt_or_eq with hx | hx
  · exact absurd hgx (fixedBy_ball_mk_eq_empty_iff.1 h x (mem_ball_zero_iff.2 hx))
  · exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, mem_fixedBy_sphere_mk.2 hgx⟩

/-- An element of `PU(1, q)` with no fixed point in the open ball fixes at most two points of the
sphere. -/
theorem encard_fixedBy_sphere_le_two (h : fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅) :
    (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).encard ≤ 2 := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
  by_contra! hlt
  obtain ⟨t, ht, ht3⟩ := Set.exists_subset_encard_eq (show 3 ≤ _ from Order.add_one_le_of_lt hlt)
  obtain ⟨b₁, b₂, b₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Set.encard_eq_three.1 ht3
  obtain ⟨h₁, h₂, h₃⟩ : b₁ ∈ _ ∧ b₂ ∈ _ ∧ b₃ ∈ _ := ⟨ht (by simp), ht (by simp), ht (by simp)⟩
  rw [mem_fixedBy_sphere_mk] at h₁ h₂ h₃
  obtain ⟨x, hx, hgx⟩ := exists_norm_lt_one_ballMap_eq_self_of_three g.property (by simp) (by simp)
    (by simp) (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃) (Subtype.coe_ne_coe.2 h₂₃)
    h₁ h₂ h₃
  exact fixedBy_ball_mk_eq_empty_iff.1 h x (mem_ball_zero_iff.2 hx) hgx

/-- **An element of `PU(1, q)` with no fixed point in the open ball is parabolic or loxodromic.** -/
theorem isParabolic_or_isLoxodromic_of_fixedBy_ball_eq_empty
    (h : fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅) : IsParabolic γ ∨ IsLoxodromic γ := by
  have hle := encard_fixedBy_sphere_le_two h
  have hfin := Set.finite_of_encard_le_coe (k := 2) hle
  have h0 := (Set.ncard_pos hfin).2 (nonempty_fixedBy_sphere h)
  have h2 : (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ).ncard ≤ 2 := by
    rw [← hfin.cast_ncard_eq] at hle
    exact_mod_cast hle
  rw [isParabolic_iff, isLoxodromic_iff]
  simp only [h, true_and]
  lia

/-- **Every nontrivial element of `PU(1, q)` is elliptic, parabolic or loxodromic.** The three types
exclude each other: see `IsElliptic.not_isParabolic`, `IsElliptic.not_isLoxodromic` and
`IsParabolic.not_isLoxodromic`. -/
theorem isElliptic_or_isParabolic_or_isLoxodromic (hγ : γ ≠ 1) :
    IsElliptic γ ∨ IsParabolic γ ∨ IsLoxodromic γ :=
  (Set.eq_empty_or_nonempty (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ)).symm.imp
    (fun h ↦ ⟨hγ, h⟩) isParabolic_or_isLoxodromic_of_fixedBy_ball_eq_empty

/-! ### Conjugation and inversion -/

/-- **The type is invariant under conjugation**: elliptic elements. -/
@[simp]
theorem isElliptic_conj_iff : IsElliptic (σ * γ * σ⁻¹) ↔ IsElliptic γ := by
  rw [isElliptic_iff, isElliptic_iff, ← smul_fixedBy, Set.smul_set_nonempty, ne_eq,
    conj_eq_one_iff]

/-- **The type is invariant under conjugation**: parabolic elements. -/
@[simp]
theorem isParabolic_conj_iff : IsParabolic (σ * γ * σ⁻¹) ↔ IsParabolic γ := by
  rw [isParabolic_iff, isParabolic_iff, ncard_fixedBy_conj, ← smul_fixedBy, Set.smul_set_eq_empty]

/-- If a conjugate `σ γ σ⁻¹` of a parabolic element `γ` fixes the fixed point of `γ`, so does
`σ`. -/
theorem IsParabolic.smul_eq_of_conj_smul_eq {b : sphere (0 : EuclideanSpace 𝕜 q) 1}
    (hγ : IsParabolic γ) (hγb : γ • b = b) (h : (σ * γ * σ⁻¹) • b = b) : σ • b = b :=
  (isParabolic_conj_iff.2 hγ).eq_of_mem_fixedBy_sphere
    (mem_fixedBy.2 (by rw [mul_smul, mul_smul, inv_smul_smul, hγb])) (mem_fixedBy.2 h)

/-- **The type is invariant under conjugation**: loxodromic elements. -/
@[simp]
theorem isLoxodromic_conj_iff : IsLoxodromic (σ * γ * σ⁻¹) ↔ IsLoxodromic γ := by
  rw [isLoxodromic_iff, isLoxodromic_iff, ncard_fixedBy_conj, ← smul_fixedBy,
    Set.smul_set_eq_empty]

@[simp]
theorem isElliptic_inv_iff : IsElliptic γ⁻¹ ↔ IsElliptic γ := by
  rw [isElliptic_iff, isElliptic_iff, fixedBy_inv, ne_eq, inv_eq_one]

@[simp]
theorem isParabolic_inv_iff : IsParabolic γ⁻¹ ↔ IsParabolic γ := by
  rw [isParabolic_iff, isParabolic_iff, fixedBy_inv, fixedBy_inv]

@[simp]
theorem isLoxodromic_inv_iff : IsLoxodromic γ⁻¹ ↔ IsLoxodromic γ := by
  rw [isLoxodromic_iff, isLoxodromic_iff, fixedBy_inv, fixedBy_inv]

/-! ### The type and the eigenvalue at a fixed point -/

/-- If `ballMap g` fixes a point `b` of the unit sphere where the eigenvalue `ballMapDenom g b` has
modulus different from `1`, it has no fixed point in the open unit ball. -/
private theorem fixedBy_ball_mk_eq_empty_of_norm_ne_one {b : EuclideanSpace 𝕜 q} (hb : ‖b‖ = 1)
    (h : ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b)
    (hd : ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖ ≠ 1) :
    fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1)
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = ∅ := by
  refine fixedBy_ball_mk_eq_empty_iff.2 fun w hw hgw ↦ hd ?_
  have hw' := mem_ball_zero_iff.1 hw
  have hne : w ≠ b := fun hwb ↦ hw'.ne (hwb ▸ hb)
  simpa [norm_ballMapDenom_eq_one g.property hw' hgw] using
    norm_ballMapDenom_mul_norm_ballMapDenom_eq_one g.property hw'.le hb.le hne hgw h

/-- **The type from the eigenvalue at a fixed point**: if `ballMap g` fixes a point `b` of
the closed unit ball, the class of `g` is loxodromic exactly when the eigenvalue `ballMapDenom g b`
of `g` at `(1, b)` has modulus different from `1`. -/
theorem isLoxodromic_mk_iff_norm_ballMapDenom_ne_one {b : EuclideanSpace 𝕜 q} (hb : ‖b‖ ≤ 1)
    (h : ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b) :
    IsLoxodromic (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ↔
      ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖ ≠ 1 := by
  obtain hb1 | hb := hb.lt_or_eq
  · -- At an interior fixed point the eigenvalue has modulus `1`, and `g` is not loxodromic.
    exact iff_of_false (fun hlox ↦ fixedBy_ball_mk_eq_empty_iff.1 hlox.1 b
      (mem_ball_zero_iff.2 hb1) h) (not_not.2 (norm_ballMapDenom_eq_one g.property hb1 h))
  let b₀ : sphere (0 : EuclideanSpace 𝕜 q) 1 := ⟨b, mem_sphere_zero_iff_norm.2 hb⟩
  have hb₀ : b₀ ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1)
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) := mem_fixedBy_sphere_mk.2 h
  constructor
  · intro hlox hd
    obtain ⟨b', hb', hne⟩ := Set.exists_ne_of_one_lt_ncard
      (hlox.2 ▸ one_lt_two : 1 < (fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)).ncard) b₀
    obtain ⟨x, hx, hgx⟩ := exists_norm_lt_one_ballMap_eq_self g.property hb.le (by simp)
      (Subtype.coe_ne_coe.2 hne.symm : (b₀ : EuclideanSpace 𝕜 q) ≠ b') h
      (mem_fixedBy_sphere_mk.1 hb') hd
    exact fixedBy_ball_mk_eq_empty_iff.1 hlox.1 x (mem_ball_zero_iff.2 hx) hgx
  · intro hd
    have hempty := fixedBy_ball_mk_eq_empty_of_norm_ne_one hb h hd
    obtain ⟨b', hb', hne, hgb'⟩ :=
      exists_ne_ballMap_eq_self_of_norm_ballMapDenom_ne_one g.property hb.le h hd
    let b₁ : sphere (0 : EuclideanSpace 𝕜 q) 1 := ⟨b', mem_sphere_zero_iff_norm.2 hb'⟩
    have hb₁ : b₁ ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) := mem_fixedBy_sphere_mk.2 hgb'
    exact (isParabolic_or_isLoxodromic_of_fixedBy_ball_eq_empty hempty).resolve_left
      fun hpar ↦ hne (congrArg Subtype.val (hpar.eq_of_mem_fixedBy_sphere hb₁ hb₀))

/-! ### Elliptic elements of discrete subgroups -/

/-- **An elliptic element of a discrete subgroup of `PU(1, q)` has finite order.** -/
theorem IsElliptic.isOfFinOrder {Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)}
    [DiscreteTopology Δ] (h : IsElliptic γ) (hγ : γ ∈ Δ) : IsOfFinOrder γ := by
  obtain ⟨w, hw⟩ := h.2
  -- The powers of `γ` lie in the intersection of `Δ` with a compact stabilizer, which is finite.
  have hfin : ((Δ : Set (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)) ∩
      stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) w).Finite :=
    ((isCompact_stabilizer_ball w).inter_left (Subgroup.isClosed_of_discreteTopology)).finite
      ((SetLike.isDiscrete_iff_discreteTopology.2 ‹_›).mono Set.inter_subset_left)
  refine finite_zpowers.1 (hfin.subset ?_)
  exact Set.subset_inter (SetLike.coe_subset_coe.2 ((Subgroup.zpowers_le).2 hγ))
    (SetLike.coe_subset_coe.2 ((Subgroup.zpowers_le).2 hw))

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
