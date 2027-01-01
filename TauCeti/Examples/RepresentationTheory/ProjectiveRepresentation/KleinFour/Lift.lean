/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.ProjectiveRepresentation.KleinFour.Basic
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.Basic
-- Non-public: `Matrix.GeneralLinearGroup.coe_mul_scalar` is used only in proofs.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.KleinFour
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Algebra.Ring.Units

/-!
# The Klein-four subgroup of `PGL₂` has no linear lift, but its pullback to `Q₈` has one

Checks for lifting projective representations through the finite central isogenies
`G_D → PGL₂`, where `G_D = {g ∈ GL₂ | det g ∈ D}` for a finite subgroup `D` of `kˣ`. Every `G_D`
sits inside `GL₂`, so it suffices to work with the quotient map `GL₂ → PGL₂`, whose kernel (the
nonzero scalars) is not finite.
Let `Q = C₂ × C₂` and let `q : Q →* PGL₂(k)` send the generators to the images of
`A = diag(1, -1)` and of the coordinate swap `B` (`TauCeti.Examples.KleinFour.q`, the map to `PGL`
of the projective representation `TauCeti.Examples.KleinFour.ρ`); when `2 ≠ 0` in `k` its image is
a Klein-four subgroup. Any two lifts of the images of `a` and `b` to `GL₂(k)` are scalar
multiples `cA`, `dB`, and these anticommute. Since `Q` is abelian, a homomorphism
`σ : Q →* GL₂(k)` lifting `q` would make them commute, which is impossible when `2 ≠ 0` in
`k` (`TauCeti.Examples.KleinFour.not_exists_monoidHom_lift_q`). So `q` lifts through
no `G_D = {g ∈ GL₂ | det g ∈ D}`, whatever `D`.

Pulled back along the projection `π : Q₈ → C₂ × C₂` (`a ↦ a`, `x ↦ b`), the representation does
lift, even into `SL₂(k)`, as soon as `k` contains a square root `i` of `-1`: send `a` to
`I = iA = diag(i, -i)` and `x` to `J = iB`, so that `I⁴ = 1`, `J² = I² = -1` and `J⁻¹ I J = I⁻¹`
(`TauCeti.Examples.KleinFour.quaternionLift`, built with `TauCeti.quaternionHom` from `I` and `J`
in `SL₂(k)`; the homomorphism to `SL₂(k)` is `TauCeti.Examples.KleinFour.quaternionLiftSL`). Two
homomorphisms out of `Q₈` agree once they agree on `a` and `x`, so it suffices to compare `I` and
`J` with scalar multiples of `A` and `B`. When `2 ≠ 0` in `k`, the image of `Q₈` in `SL₂(k)` is the
preimage of the centralizer of the Klein-four subgroup.

## Main definitions

* `TauCeti.Examples.KleinFour.q`: the homomorphism `C₂ × C₂ →* PGL₂(k)` onto the images of `A`
  and `B`.
* `TauCeti.Examples.KleinFour.quaternionProj`: the projection `Q₈ →* C₂ × C₂`.
* `TauCeti.Examples.KleinFour.quaternionLiftSL i hi`: the homomorphism `Q₈ →* SL₂(k)`.
* `TauCeti.Examples.KleinFour.quaternionLift i hi`: the representation `Q₈ →* GL₂(k)`.

## Main results

* `TauCeti.Examples.KleinFour.not_exists_monoidHom_lift_q`: `q` has no lift to `GL₂(k)`.
* `TauCeti.Examples.KleinFour.mk_comp_quaternionLift`: `quaternionLift` lifts `q ∘ π`.
* `TauCeti.Examples.KleinFour.det_quaternionLift`: it takes values in `SL₂(k)`.
* `TauCeti.Examples.KleinFour.mem_range_quaternionLiftSL_iff`: an element of `SL₂(k)` lies in the
  image of `Q₈` exactly when its image in `PGL₂(k)` commutes with the values of `q`.
-/

public section

namespace TauCeti.Examples.KleinFour

open Matrix
open scoped MatrixGroups

variable {k : Type*} [Field k]

/-- **No lift of the Klein-four group.** If `2 ≠ 0` in `k`, no homomorphism `Q →* GL₂(k)` sends
each `g` to a scalar multiple of `M g`: the images of `a` and `b` would be multiples of `A` and
`B`, which anticommute, while `Q` is abelian. -/
theorem not_exists_monoidHom_smul_M [NeZero (2 : k)] :
    ¬ ∃ σ : Q →* GL (Fin 2) k,
      ∀ g, ∃ c : kˣ, (σ g : Matrix (Fin 2) (Fin 2) k) = (c : k) • M k g := by
  rintro ⟨σ, hσ⟩
  obtain ⟨c, hc⟩ := hσ a
  obtain ⟨d, hd⟩ := hσ b
  have hcomm : (σ a : Matrix (Fin 2) (Fin 2) k) * σ b = σ b * σ a := by
    rw [← Units.val_mul, ← map_mul, mul_comm a b, map_mul, Units.val_mul]
  rw [hc, hd, M_a, M_b] at hcomm
  have h01 : (c : k) * d = -((d : k) * c) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hcomm 0) 1
  have h2 : (2 : k) * ((c : k) * d) = 0 := by linear_combination h01
  simp [NeZero.ne] at h2

/-- The homomorphism `C₂ × C₂ →* PGL₂(k)` sending `a` and `b` to the images of `A = diag(1, -1)`
and of the coordinate swap `B`, as the map to `PGL` of the projective representation `ρ`. Its image
is a Klein-four subgroup when `2 ≠ 0` in `k`; in characteristic `2`, `A = 1`. -/
noncomputable def q : Q →* PGL(Fin 2, k) :=
  (isProjectiveRep_ρ k).toPGL (Pi.basisFun k (Fin 2))

/-- The matrix of `ρ g` in the standard basis is `M g`. -/
theorem coe_toGL_ρ (g : Q) :
    ((Pi.basisFun k (Fin 2)).toGL (ρ k g) : Matrix (Fin 2) (Fin 2) k) = M k g := by
  ext i j
  simp [ρ_apply]

/-- An element of `GL₂(k)` maps to `q g` in `PGL₂(k)` exactly when it is a scalar multiple of
`M g`. -/
theorem mk_eq_q_iff (x : GL (Fin 2) k) (g : Q) :
    Matrix.ProjGenLinGroup.mk x = q g ↔
      ∃ c : kˣ, (x : Matrix (Fin 2) (Fin 2) k) = (c : k) • M k g := by
  simp only [q, IsProjectiveRep.toPGL_apply]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 hx
    refine ⟨u⁻¹, ?_⟩
    have := congr_arg (fun g : GL (Fin 2) k ↦ (g : Matrix (Fin 2) (Fin 2) k)) hu
    rw [Matrix.GeneralLinearGroup.coe_mul_scalar, coe_toGL_ρ] at this
    rw [← this, smul_smul]
    simp
  · refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.2 ⟨c⁻¹, Units.ext ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_mul_scalar, hc, coe_toGL_ρ, smul_smul]
    simp

/-- A homomorphism `σ : G →* GL₂(k)` lifts `q ∘ π` exactly when every `σ x` is a scalar multiple of
`M (π x)`. -/
theorem mk_comp_eq_q_comp_iff {G : Type*} [Group G] (σ : G →* GL (Fin 2) k) (π : G →* Q) :
    Matrix.ProjGenLinGroup.mk.comp σ = q.comp π ↔
      ∀ x, ∃ c : kˣ, (σ x : Matrix (Fin 2) (Fin 2) k) = (c : k) • M k (π x) := by
  simp only [MonoidHom.ext_iff, MonoidHom.comp_apply, mk_eq_q_iff]

/-- **Check: the Klein-four subgroup of `PGL₂(k)` does not lift to `GL₂(k)`** when `2 ≠ 0`. -/
theorem not_exists_monoidHom_lift_q [NeZero (2 : k)] :
    ¬ ∃ σ : Q →* GL (Fin 2) k, Matrix.ProjGenLinGroup.mk.comp σ = q := by
  rintro ⟨σ, hσ⟩
  exact not_exists_monoidHom_smul_M ⟨σ, (mk_comp_eq_q_comp_iff σ (MonoidHom.id Q)).1 hσ⟩

/-! ### The pullback to `Q₈` -/

/-- The projection `π : Q₈ →* C₂ × C₂`, `aʲ ↦ aʲ` and `x aʲ ↦ aʲ b`. -/
def quaternionProj : QuaternionGroup 2 →* Q :=
  quaternionHom (r := a) (s := b) (by decide) (by decide)

/-- `π` sends `aʲ` to `aʲ`. -/
@[simp]
theorem quaternionProj_a (j : ZMod 4) :
    quaternionProj (.a j) = Multiplicative.ofAdd ((j.val : ZMod 2), 0) := by
  rw [quaternionProj, quaternionHom_a]
  revert j
  decide

/-- `π` sends `x aʲ` to `aʲ b`. -/
@[simp]
theorem quaternionProj_xa (j : ZMod 4) :
    quaternionProj (.xa j) = Multiplicative.ofAdd ((j.val : ZMod 2), 1) := by
  rw [quaternionProj, quaternionHom_xa]
  revert j
  decide

/-- `π` is surjective. -/
theorem quaternionProj_surjective : Function.Surjective quaternionProj := by
  have h : ∀ y : Q, ∃ j : ZMod 4,
      Multiplicative.ofAdd ((j.val : ZMod 2), 0) = y ∨
        Multiplicative.ofAdd ((j.val : ZMod 2), 1) = y := by
    decide
  intro y
  obtain ⟨j, hj | hj⟩ := h y
  exacts [⟨.a j, by rw [quaternionProj_a, hj]⟩, ⟨.xa j, by rw [quaternionProj_xa, hj]⟩]

/-- `I = diag(i, -i)` in `SL₂(k)`. -/
private def slI (i : k) (hi : i * i = -1) : SL(2, k) :=
  ⟨!![i, 0; 0, -i], by simp [det_fin_two_of, hi]⟩

/-- `J = iB` in `SL₂(k)`. -/
private def slJ (i : k) (hi : i * i = -1) : SL(2, k) :=
  ⟨!![0, i; i, 0], by simp [det_fin_two_of, hi]⟩

private theorem coe_slI (i : k) (hi : i * i = -1) :
    (slI i hi : Matrix (Fin 2) (Fin 2) k) = !![i, 0; 0, -i] := rfl

private theorem slI_sq (i : k) (hi : i * i = -1) : slI i hi ^ 2 = -1 := by
  ext r s
  rw [sq, SpecialLinearGroup.coe_mul, coe_slI]
  fin_cases r <;> fin_cases s <;> simp [hi]

private theorem slJ_sq (i : k) (hi : i * i = -1) : slJ i hi ^ 2 = slI i hi ^ 2 := by
  ext : 1
  simp only [sq, SpecialLinearGroup.coe_mul]
  simp [slI, slJ]

private theorem slJ_mul_slI_mul_inv (i : k) (hi : i * i = -1) :
    slJ i hi * slI i hi * (slJ i hi)⁻¹ = (slI i hi)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc]
  ext : 1
  simp only [SpecialLinearGroup.coe_mul]
  simp [slI, slJ, hi]

/-- **The homomorphism `Q₈ →* SL₂(k)`** for a square root `i` of `-1` in `k`: `aʲ ↦ Iʲ` and
`x aʲ ↦ J Iʲ`, with `I = diag(i, -i)` and `J = iB`. It is injective when `2 ≠ 0` in `k`
(`quaternionLiftSL_injective`). -/
def quaternionLiftSL (i : k) (hi : i * i = -1) : QuaternionGroup 2 →* SL(2, k) :=
  quaternionHom (slJ_sq i hi) (slJ_mul_slI_mul_inv i hi)

/-- **The standard representation of `Q₈`** in `GL₂(k)`, for a square root `i` of `-1` in `k`:
the composite of `quaternionLiftSL` with the inclusion of `SL₂(k)`. -/
noncomputable def quaternionLift (i : k) (hi : i * i = -1) : QuaternionGroup 2 →* GL (Fin 2) k :=
  Matrix.SpecialLinearGroup.toGL.comp (quaternionLiftSL i hi)

/-- `quaternionLift` and `quaternionLiftSL` have the same matrices as values. -/
theorem coe_quaternionLift (i : k) (hi : i * i = -1) (g : QuaternionGroup 2) :
    (quaternionLift i hi g : Matrix (Fin 2) (Fin 2) k) = quaternionLiftSL i hi g := by
  rw [quaternionLift, MonoidHom.comp_apply, SpecialLinearGroup.coe_GL_coe_matrix]

/-- `quaternionLiftSL` sends `a` to `I = diag(i, -i)`. -/
theorem coe_quaternionLiftSL_a_one (i : k) (hi : i * i = -1) :
    (quaternionLiftSL i hi (.a 1) : Matrix (Fin 2) (Fin 2) k) = !![i, 0; 0, -i] := by
  rw [quaternionLiftSL, quaternionHom_a, show ((1 : ZMod (2 * 2)).cast : ℤ) = 1 by decide,
    zpow_one]
  simp [slI]

/-- `quaternionLiftSL` sends `x` to `J = iB`. -/
theorem coe_quaternionLiftSL_xa_zero (i : k) (hi : i * i = -1) :
    (quaternionLiftSL i hi (.xa 0) : Matrix (Fin 2) (Fin 2) k) = !![0, i; i, 0] := by
  rw [quaternionLiftSL, quaternionHom_xa, ZMod.cast_zero, zpow_zero, mul_one]
  simp [slJ]

/-- `quaternionLift` sends `a` to `I = diag(i, -i)`. -/
theorem coe_quaternionLift_a_one (i : k) (hi : i * i = -1) :
    (quaternionLift i hi (.a 1) : Matrix (Fin 2) (Fin 2) k) = !![i, 0; 0, -i] := by
  rw [coe_quaternionLift, coe_quaternionLiftSL_a_one]

/-- `quaternionLift` sends `x` to `J = iB`. -/
theorem coe_quaternionLift_xa_zero (i : k) (hi : i * i = -1) :
    (quaternionLift i hi (.xa 0) : Matrix (Fin 2) (Fin 2) k) = !![0, i; i, 0] := by
  rw [coe_quaternionLift, coe_quaternionLiftSL_xa_zero]

/-- `quaternionLift` takes values in `SL₂(k)`. -/
@[simp]
theorem det_quaternionLift (i : k) (hi : i * i = -1) (g : QuaternionGroup 2) :
    (quaternionLift i hi g : Matrix (Fin 2) (Fin 2) k).det = 1 := by
  rw [coe_quaternionLift, SpecialLinearGroup.det_coe]

/-- **Check: the pullback of `q` to `Q₈` lifts to `GL₂(k)`.** For a square root `i` of `-1` in
`k`, `quaternionLift i hi` lifts `q ∘ π`; its values lie in `SL₂(k)` by `det_quaternionLift`. -/
theorem mk_comp_quaternionLift (i : k) (hi : i * i = -1) :
    Matrix.ProjGenLinGroup.mk.comp (quaternionLift i hi) = q.comp quaternionProj := by
  have hu : IsUnit i := TauCeti.isUnit_of_mul_self_eq_neg_one hi
  have h1 : ((1 : ZMod 4).val : ZMod 2) = 1 := by decide
  refine QuaternionGroup.monoidHom_ext ?_ ?_ <;> refine (mk_eq_q_iff _ _).2 ⟨hu.unit, ?_⟩
  · rw [coe_quaternionLift_a_one, quaternionProj_a, h1, M_a]
    ext x y
    fin_cases x <;> fin_cases y <;> simp
  · rw [coe_quaternionLift_xa_zero, quaternionProj_xa, ZMod.val_zero, Nat.cast_zero, M_b]
    ext x y
    fin_cases x <;> fin_cases y <;> simp

/-- The image of `quaternionLiftSL i hi x` in `PGL₂(k)` is `q (π x)`. -/
@[simp]
theorem toPGL_quaternionLiftSL (i : k) (hi : i * i = -1) (x : QuaternionGroup 2) :
    SpecialLinearGroup.toPGL (quaternionLiftSL i hi x) = q (quaternionProj x) := by
  rw [← MonoidHom.comp_apply q, ← mk_comp_quaternionLift i hi, quaternionLift,
    MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply]

/-- Every `quaternionLift i hi g` is a scalar multiple of `M (π g)`. -/
theorem exists_quaternionLift_eq_smul (i : k) (hi : i * i = -1) (g : QuaternionGroup 2) :
    ∃ c : kˣ, (quaternionLift i hi g : Matrix (Fin 2) (Fin 2) k) =
      (c : k) • M k (quaternionProj g) :=
  (mk_comp_eq_q_comp_iff _ _).1 (mk_comp_quaternionLift i hi) g

/-! ### The centralizer of the Klein-four subgroup -/

/-- The kernel of `π : Q₈ →* C₂ × C₂` is the centre of `Q₈`. -/
theorem ker_quaternionProj : quaternionProj.ker = Subgroup.center (QuaternionGroup 2) := by
  ext (j | j)
  · rw [MonoidHom.mem_ker, quaternionProj_a, Subgroup.mem_center_iff]
    revert j
    decide
  · rw [MonoidHom.mem_ker, quaternionProj_xa, Subgroup.mem_center_iff]
    revert j
    decide

/-- `quaternionLiftSL` is injective when `2 ≠ 0` in `k`. -/
theorem quaternionLiftSL_injective [NeZero (2 : k)] (i : k) (hi : i * i = -1) :
    Function.Injective (quaternionLiftSL i hi) := by
  refine quaternionHom_injective _ _ (orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_)
  · rw [pow_one, slI_sq]
    exact SpecialLinearGroup.neg_one_ne_one_of_neZero_two
  · rw [pow_succ 2 1, pow_one, pow_mul, slI_sq, neg_one_sq]

/-- **The preimage in `SL₂(k)` of the centralizer of the Klein-four subgroup of `PGL₂(k)`** is the
quaternion group of order eight, if `2 ≠ 0` and `i` is a square root of `-1` in `k`. -/
theorem mem_range_quaternionLiftSL_iff [NeZero (2 : k)] (i : k) (hi : i * i = -1) {h : SL(2, k)} :
    h ∈ (quaternionLiftSL i hi).range ↔ ∀ g, Commute (SpecialLinearGroup.toPGL h) (q g) := by
  constructor
  · rintro ⟨x, rfl⟩ g
    rw [toPGL_quaternionLiftSL]
    exact (Commute.all _ _).map q
  · intro hh
    -- The kernel `{±1}` of `SL₂(k) → PGL₂(k)` lies in the range, as `-1 = I²`.
    have hker : (SpecialLinearGroup.toPGL (n := Fin 2) (R := k)).ker ≤
        (quaternionLiftSL i hi).range := by
      rw [SpecialLinearGroup.toPGL_ker, SpecialLinearGroup.center_le_iff_neg_one_mem,
        ← slI_sq i hi]
      exact pow_mem (MonoidHom.mem_range.2 ⟨.a 1, by
        ext : 1
        rw [coe_quaternionLiftSL_a_one, coe_slI]⟩) 2
    -- The Klein-four subgroup contains its centralizer.
    have hq : SpecialLinearGroup.toPGL h ∈ (q (k := k)).range := by
      have ha : ProjGenLinGroup.mk (GeneralLinearGroup.diagonal ![1, -1]) = q (k := k) a :=
        (mk_eq_q_iff _ _).2 ⟨1, by
          rw [M_a, Units.val_one, one_smul]
          ext r s
          fin_cases r <;> fin_cases s <;> simp⟩
      have hb : ProjGenLinGroup.mk ((Pi.basisFun k (Fin 2)).toGL (ρ k b)) = q b := by
        rw [q, IsProjectiveRep.toPGL_apply]
      have h1 : ((1 : kˣ) : k) ≠ -(1 : kˣ) := fun h1 ↦
        two_ne_zero (α := k) (by linear_combination (by simpa using h1 : (1 : k) = -1))
      have := ProjGenLinGroup.mk_mem_of_commute_of_commute h1
        (S := (Pi.basisFun k (Fin 2)).toGL (ρ k b)) (by rw [coe_toGL_ρ, M_b]; simp)
        (by rw [coe_toGL_ρ, M_b]; simp) (ha ▸ hh a) (hb ▸ hh b)
      rw [map_mul, ha, hb, ← map_mul] at this
      rcases this with h | h | h | h
      exacts [⟨1, (map_one q).trans h.symm⟩, ⟨a, h.symm⟩, ⟨b, h.symm⟩, ⟨a * b, h.symm⟩]
    obtain ⟨g, hg⟩ := hq
    obtain ⟨x, rfl⟩ := quaternionProj_surjective g
    rw [← Subgroup.comap_map_eq_self hker, Subgroup.mem_comap, ← hg]
    exact ⟨_, ⟨x, rfl⟩, toPGL_quaternionLiftSL i hi x⟩

end TauCeti.Examples.KleinFour
