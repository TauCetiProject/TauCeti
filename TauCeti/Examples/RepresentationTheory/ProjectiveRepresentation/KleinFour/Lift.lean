/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.Examples.RepresentationTheory.ProjectiveRepresentation.KleinFour.Basic
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.Basic

/-!
# The Klein-four subgroup of `PGL₂` has no linear lift, but its pullback to `Q₈` has one

Checks for lifting projective representations through a finite central isogeny `GL₂ → PGL₂`.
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
(`TauCeti.Examples.KleinFour.quaternionLift`). The relations are checked over the Gaussian integers
and transported to `k` along `ℤ[i] → k`, `i ↦ i`.

## Main definitions

* `TauCeti.Examples.KleinFour.q`: the homomorphism `C₂ × C₂ →* PGL₂(k)` onto the images of `A`
  and `B`.
* `TauCeti.Examples.KleinFour.quaternionProj`: the projection `Q₈ →* C₂ × C₂`.
* `TauCeti.Examples.KleinFour.quaternionLift i hi`: the representation `Q₈ →* GL₂(k)`.

## Main results

* `TauCeti.Examples.KleinFour.not_exists_monoidHom_lift_q`: `q` has no lift to `GL₂(k)`.
* `TauCeti.Examples.KleinFour.mk_comp_quaternionLift`: `quaternionLift` lifts `q ∘ π`.
* `TauCeti.Examples.KleinFour.det_quaternionLift`: it takes values in `SL₂(k)`.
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

/-- Right multiplication by the scalar matrix of `u` is scalar multiplication by `u`. -/
private theorem coe_mul_scalar (g : GL (Fin 2) k) (u : kˣ) :
    ((g * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      (u : k) • (g : Matrix (Fin 2) (Fin 2) k) := by
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    smul_eq_mul_diagonal]

/-- A homomorphism `σ : G →* GL₂(k)` lifts `q ∘ π` exactly when every `σ x` is a scalar multiple of
`M (π x)`. -/
theorem mk_comp_eq_q_comp_iff {G : Type*} [Group G] (σ : G →* GL (Fin 2) k) (π : G →* Q) :
    Matrix.ProjGenLinGroup.mk.comp σ = q.comp π ↔
      ∀ x, ∃ c : kˣ, (σ x : Matrix (Fin 2) (Fin 2) k) = (c : k) • M k (π x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ MonoidHom.ext fun x ↦ ?_⟩
  · have hx := DFunLike.congr_fun h x
    simp only [MonoidHom.comp_apply, q, IsProjectiveRep.toPGL_apply] at hx
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 hx
    refine ⟨u⁻¹, ?_⟩
    have := congr_arg (fun g : GL (Fin 2) k ↦ (g : Matrix (Fin 2) (Fin 2) k)) hu
    rw [coe_mul_scalar, coe_toGL_ρ] at this
    rw [← this, smul_smul]
    simp
  · obtain ⟨c, hc⟩ := h x
    simp only [MonoidHom.comp_apply, q, IsProjectiveRep.toPGL_apply]
    refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.2 ⟨c⁻¹, Units.ext ?_⟩
    rw [coe_mul_scalar, hc, coe_toGL_ρ, smul_smul]
    simp

/-- **Check: the Klein-four subgroup of `PGL₂(k)` does not lift to `GL₂(k)`** when `2 ≠ 0`. -/
theorem not_exists_monoidHom_lift_q [NeZero (2 : k)] :
    ¬ ∃ σ : Q →* GL (Fin 2) k, Matrix.ProjGenLinGroup.mk.comp σ = q := by
  rintro ⟨σ, hσ⟩
  exact not_exists_monoidHom_smul_M ⟨σ, (mk_comp_eq_q_comp_iff σ (MonoidHom.id Q)).1 hσ⟩

/-! ### The pullback to `Q₈` -/

/-- The projection `π : Q₈ →* C₂ × C₂`, `aʲ ↦ aʲ` and `x aʲ ↦ aʲ b`. -/
def quaternionProj : QuaternionGroup 2 →* Q :=
  MonoidHom.mk' (fun
    | .a j => Multiplicative.ofAdd ((j.val : ZMod 2), 0)
    | .xa j => Multiplicative.ofAdd ((j.val : ZMod 2), 1)) (by decide +kernel)

/-- `π` sends `aʲ` to `aʲ`. -/
@[simp]
theorem quaternionProj_a (j : ZMod 4) :
    quaternionProj (.a j) = Multiplicative.ofAdd ((j.val : ZMod 2), 0) :=
  (rfl)

/-- `π` sends `x aʲ` to `aʲ b`. -/
@[simp]
theorem quaternionProj_xa (j : ZMod 4) :
    quaternionProj (.xa j) = Multiplicative.ofAdd ((j.val : ZMod 2), 1) :=
  (rfl)

/-- `π` is surjective. -/
theorem quaternionProj_surjective : Function.Surjective quaternionProj := by
  decide +kernel

/-- `I = diag(i, -i)` over the Gaussian integers. -/
private def gaussianI : Matrix (Fin 2) (Fin 2) GaussianInt := !![⟨0, 1⟩, 0; 0, ⟨0, -1⟩]

/-- `J = iB` over the Gaussian integers. -/
private def gaussianJ : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, ⟨0, 1⟩; ⟨0, 1⟩, 0]

/-- The matrices `aʲ ↦ Iʲ`, `x aʲ ↦ J Iʲ` of the standard representation of `Q₈` over the
Gaussian integers. -/
private def gaussianQuaternionMatrix : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) GaussianInt
  | .a j => gaussianI ^ j.val
  | .xa j => gaussianJ * gaussianI ^ j.val

private theorem gaussianQuaternionMatrix_one : gaussianQuaternionMatrix 1 = 1 := by
  decide +kernel

private theorem gaussianQuaternionMatrix_mul (g h : QuaternionGroup 2) :
    gaussianQuaternionMatrix (g * h) = gaussianQuaternionMatrix g * gaussianQuaternionMatrix h := by
  revert g h
  decide +kernel

private theorem det_gaussianQuaternionMatrix (g : QuaternionGroup 2) :
    (gaussianQuaternionMatrix g).det = 1 := by
  rw [det_fin_two]
  revert g
  decide +kernel

/-- The scalar relating `gaussianQuaternionMatrix g` to the integer matrix `Mz (π g)`. -/
private def cz : QuaternionGroup 2 → GaussianInt
  | .a j => ⟨0, 1⟩ ^ j.val
  | .xa j => ⟨0, 1⟩ ^ (j.val + 1) * (-1) ^ j.val

private theorem gaussianQuaternionMatrix_eq (g : QuaternionGroup 2) :
    gaussianQuaternionMatrix g =
      cz g • (Int.castRingHom GaussianInt).mapMatrix (Mz (quaternionProj g)) := by
  revert g
  decide +kernel

private theorem cz_pow_four (g : QuaternionGroup 2) : cz g ^ 4 = 1 := by
  revert g
  decide +kernel

/-- The ring homomorphism `ℤ[i] →+* k` sending `i` to a square root `i` of `-1` in `k`. -/
private def gaussianToField (i : k) (hi : i * i = -1) : GaussianInt →+* k :=
  Zsqrtd.lift ⟨i, by simpa using hi⟩

private theorem mapMatrix_mapMatrix_Mz (i : k) (hi : i * i = -1) (g : Q) :
    (gaussianToField i hi).mapMatrix ((Int.castRingHom GaussianInt).mapMatrix (Mz g)) = M k g := by
  rw [M_eq_mapMatrix, ← RingHom.comp_apply, RingHom.mapMatrix_comp,
    RingHom.ext_int ((gaussianToField i hi).comp (Int.castRingHom _)) (Int.castRingHom k)]

/-- **The standard representation of `Q₈`** in `GL₂(k)`, for a square root `i` of `-1` in `k`:
`aʲ ↦ Iʲ` and `x aʲ ↦ J Iʲ`, with `I = diag(i, -i)` and `J = iB`. -/
noncomputable def quaternionLift (i : k) (hi : i * i = -1) : QuaternionGroup 2 →* GL (Fin 2) k :=
  MonoidHom.toHomUnits
    { toFun g := (gaussianToField i hi).mapMatrix (gaussianQuaternionMatrix g)
      map_one' := by rw [gaussianQuaternionMatrix_one, map_one]
      map_mul' g h := by rw [gaussianQuaternionMatrix_mul, map_mul] }

private theorem coe_quaternionLift (i : k) (hi : i * i = -1) (g : QuaternionGroup 2) :
    (quaternionLift i hi g : Matrix (Fin 2) (Fin 2) k) =
      (gaussianToField i hi).mapMatrix (gaussianQuaternionMatrix g) :=
  rfl

/-- `quaternionLift` sends `a` to `I = diag(i, -i)`. -/
theorem coe_quaternionLift_a_one (i : k) (hi : i * i = -1) :
    (quaternionLift i hi (.a 1) : Matrix (Fin 2) (Fin 2) k) = !![i, 0; 0, -i] := by
  rw [coe_quaternionLift, show gaussianQuaternionMatrix (.a 1) = gaussianI by decide +kernel]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [gaussianI, gaussianToField]

/-- `quaternionLift` sends `x` to `J = iB`. -/
theorem coe_quaternionLift_xa_zero (i : k) (hi : i * i = -1) :
    (quaternionLift i hi (.xa 0) : Matrix (Fin 2) (Fin 2) k) = !![0, i; i, 0] := by
  rw [coe_quaternionLift, show gaussianQuaternionMatrix (.xa 0) = gaussianJ by decide +kernel]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [gaussianJ, gaussianToField]

/-- `quaternionLift` takes values in `SL₂(k)`. -/
@[simp]
theorem det_quaternionLift (i : k) (hi : i * i = -1) (g : QuaternionGroup 2) :
    (quaternionLift i hi g : Matrix (Fin 2) (Fin 2) k).det = 1 := by
  rw [coe_quaternionLift, ← RingHom.map_det, det_gaussianQuaternionMatrix, map_one]

/-- Every `quaternionLift i hi g` is a scalar multiple of `M (π g)`. -/
theorem exists_quaternionLift_eq_smul (i : k) (hi : i * i = -1) (g : QuaternionGroup 2) :
    ∃ c : kˣ, (quaternionLift i hi g : Matrix (Fin 2) (Fin 2) k) =
      (c : k) • M k (quaternionProj g) := by
  have hu : IsUnit (gaussianToField i hi (cz g)) :=
    IsUnit.of_pow_eq_one (by rw [← map_pow, cz_pow_four, map_one]) four_ne_zero
  refine ⟨hu.unit, ?_⟩
  rw [coe_quaternionLift, gaussianQuaternionMatrix_eq, ← mapMatrix_mapMatrix_Mz i hi]
  ext x y
  simp

/-- **Check: the pullback of `q` to `Q₈` lifts to `GL₂(k)`.** For a square root `i` of `-1` in
`k`, `quaternionLift i hi` lifts `q ∘ π`; its values lie in `SL₂(k)` by `det_quaternionLift`. -/
theorem mk_comp_quaternionLift (i : k) (hi : i * i = -1) :
    Matrix.ProjGenLinGroup.mk.comp (quaternionLift i hi) = q.comp quaternionProj :=
  (mk_comp_eq_q_comp_iff _ _).2 (exists_quaternionLift_eq_smul i hi)

end TauCeti.Examples.KleinFour
