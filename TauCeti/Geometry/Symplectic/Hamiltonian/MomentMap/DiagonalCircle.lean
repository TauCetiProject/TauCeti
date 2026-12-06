/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Morse.Projectivization
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ComplexProjectiveSpace

/-!
# Diagonal circle actions on complex projective space

For real weights `k₀, …, kₙ` the additive group `ℝ` acts on the projectivization
`ℙ ℂ (Fin (n + 1) → ℂ)` by the diagonal rotations

`t • [z₀ : ⋯ : zₙ] = [e^{i k₀ t} z₀ : ⋯ : e^{i kₙ t} zₙ]`

(`TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction`). For integer weights this action is
`2π`-periodic (`TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction_intCast_periodic`), so it
is an action of the circle `ℝ / 2πℤ`: these are the diagonal circle actions with weights. For
general real weights it need not factor through any circle. This file shows that these maps are
symplectomorphisms of the Fubini–Study form `ω_FS`
(`TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm`), and that, for the
symplectic form `2π ω_FS` and the convention `ι_{X_f} σ = df`, the velocity `X` of the action at
`t = 0` (`TauCeti.ComplexProjectiveSpace.projectiveDiagonalVectorField`) is the Hamiltonian vector
field of the moment function

`[z] ↦ -(∑ⱼ kⱼ |zⱼ|²) / ∑ⱼ |zⱼ|²`,

the function `TauCeti.projectiveMomentFunction ℂ (-k)`. For integer weights these are the moment
maps of the diagonal circle actions on projective spaces and on their products, and of their
restrictions to invariant complex submanifolds, such as the blown-up plane.

Both statements are read off the unitary action of `U(n + 1)` on the sphere-quotient model `CPⁿ`.
The action of `t` is conjugate, by the biholomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` between the two models, to the action
of the diagonal unitary matrix `diag(e^{i kⱼ t})`, which preserves `ω_FS`
(`TauCeti.ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm`). At the line spanned by a unit
vector `y`, the velocity of `t ↦ [diag(e^{i kⱼ t}) y]` is the image under the Hopf projection of
the velocity `X y` of `t ↦ diag(e^{i kⱼ t}) y` on the sphere, where `X = diag(i kⱼ)` is
skew-Hermitian; this is the generator of the infinitesimal unitary action, the Hamiltonian vector
field of `μ_X([y]) = Im ⟪y, X y⟫ = ∑ⱼ kⱼ |yⱼ|²` for `-2π ω_FS`
(`TauCeti.ComplexProjectiveSpace.isMomentMap_unitaryMomentMap`). Changing the sign of the form
changes the sign of the Hamiltonian.

## Main declarations

* `TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction`: the diagonal action of `ℝ` with
  weights `k`, with `TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction_mk` and the action laws
  `TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction_zero` and
  `TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction_add`; for integer weights it is
  `2π`-periodic (`TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction_intCast_periodic`), a
  circle action. Its rotations and its orbits are smooth
  (`TauCeti.ComplexProjectiveSpace.contMDiff_projectiveDiagonalAction`,
  `TauCeti.ComplexProjectiveSpace.contMDiff_projectiveDiagonalAction_apply`).
* The action preserves the Fubini–Study form:
`TauCeti.ComplexProjectiveSpace.mpullback_projectiveDiagonalAction_projectivizationFubiniStudyForm`
* `TauCeti.ComplexProjectiveSpace.projectiveDiagonalVectorField`: the velocity of the action at
  `t = 0`.
* `TauCeti.ComplexProjectiveSpace.isHamiltonianVectorField_projectiveDiagonalVectorField`: it is the
  Hamiltonian vector field of `TauCeti.projectiveMomentFunction ℂ (-k)` for `2π ω_FS`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 27.1 (the moment maps of torus actions on complex projective space).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Example 5.2.8 (the circle actions on `ℂPⁿ` with weights).
-/

public section

noncomputable section

open Complex Matrix Metric Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The action -/

/-- The **diagonal action** of the additive group `ℝ` with real weights `k` on
`ℙ ℂ (Fin (n + 1) → ℂ)`: the rotation by `t` sends `[z₀ : ⋯ : zₙ]` to
`[e^{i k₀ t} z₀ : ⋯ : e^{i kₙ t} zₙ]`
(`TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction_mk`). For integer weights it is
`2π`-periodic, a circle action
(`TauCeti.ComplexProjectiveSpace.projectiveDiagonalAction_intCast_periodic`). -/
def projectiveDiagonalAction (k : Fin (n + 1) → ℝ) (t : ℝ) :
    ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) :=
  map (LinearEquiv.piCongrRight fun j ↦
      LinearEquiv.smulOfNeZero ℂ ℂ (exp (k j * t * I)) (exp_ne_zero _)).toLinearMap
    (LinearEquiv.injective _)

/-- The diagonal action in homogeneous coordinates. -/
@[simp]
theorem projectiveDiagonalAction_mk (k : Fin (n + 1) → ℝ) (t : ℝ) {z : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) :
    projectiveDiagonalAction k t (Projectivization.mk ℂ z hz) =
      Projectivization.mk ℂ (fun j ↦ exp (k j * t * I) * z j)
        (fun h ↦ hz (funext fun j ↦ by
          simpa [exp_ne_zero] using congrFun h j)) := by
  rw [projectiveDiagonalAction, map_mk]
  -- The linear equivalence multiplies the coordinates of `z` by definition.
  rfl

@[simp]
theorem projectiveDiagonalAction_zero (k : Fin (n + 1) → ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projectiveDiagonalAction k 0 p = p := by
  induction p using Projectivization.ind with | h z hz =>
  simp

/-- The diagonal action is an action of the additive group `ℝ`. -/
theorem projectiveDiagonalAction_add (k : Fin (n + 1) → ℝ) (s t : ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projectiveDiagonalAction k (s + t) p =
      projectiveDiagonalAction k s (projectiveDiagonalAction k t p) := by
  induction p using Projectivization.ind with | h z hz =>
  rw [projectiveDiagonalAction_mk, projectiveDiagonalAction_mk, projectiveDiagonalAction_mk]
  congr 1
  funext j
  rw [← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- **For integer weights the diagonal action is a circle action**: it is `2π`-periodic, so it
factors through the circle `ℝ / 2πℤ`. -/
theorem projectiveDiagonalAction_intCast_periodic (k : Fin (n + 1) → ℤ) :
    Function.Periodic (projectiveDiagonalAction fun j ↦ (k j : ℝ)) (2 * Real.pi) := by
  intro t
  funext p
  induction p using Projectivization.ind with | h z hz =>
  rw [projectiveDiagonalAction_mk, projectiveDiagonalAction_mk]
  congr 1
  funext j
  rw [show ((k j : ℝ) : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * I =
      ((k j : ℝ) : ℂ) * (t : ℂ) * I + (k j : ℂ) * (2 * Real.pi * I) by push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Each rotation of the diagonal action is smooth for the underlying real manifold
structure. -/
theorem contMDiff_projectiveDiagonalAction (k : Fin (n + 1) → ℝ) (t : ℝ) {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) r (projectiveDiagonalAction k t) := by
  unfold projectiveDiagonalAction
  simpa only [modelWithCornersSelf_restrictScalars] using
    (Projectivization.contMDiff_map (LinearEquiv.piCongrRight fun j : Fin (n + 1) ↦
      LinearEquiv.smulOfNeZero ℂ ℂ (exp (k j * t * I)) (exp_ne_zero _)).toLinearMap
        (LinearEquiv.injective _) r).restrictScalars ℝ

/-- The diagonal unitary matrix `diag(e^{i kⱼ t})`. -/
private def diagonalUnitary (k : Fin (n + 1) → ℝ) (t : ℝ) : unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨diagonal fun j ↦ exp (k j * t * I), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext j
    rw [Pi.star_apply, RCLike.star_def, ← exp_conj, ← exp_add]
    simp [conj_ofReal]⟩

private theorem coe_diagonalUnitary (k : Fin (n + 1) → ℝ) (t : ℝ) :
    (diagonalUnitary k t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      diagonal fun j ↦ exp (k j * t * I) :=
  (rfl)

/-- The diagonal unitary matrix acts on a unit vector `y` by `y ↦ (e^{i kⱼ t} yⱼ)ⱼ`. -/
private theorem coe_toLinearIsometryEquiv_diagonalUnitary_smul (k : Fin (n + 1) → ℝ) (t : ℝ)
    (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ((UnitaryGroup.toLinearIsometryEquiv (diagonalUnitary k t) • y :
        sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : EuclideanSpace ℂ (Fin (n + 1))) =
      WithLp.toLp 2 fun j ↦ exp (k j * t * I) * (y : EuclideanSpace ℂ (Fin (n + 1))) j := by
  rw [LinearIsometryEquiv.coe_smul_unitSphere, UnitaryGroup.toLinearIsometryEquiv_apply,
    coe_diagonalUnitary]
  exact congrArg (WithLp.toLp 2) (funext fun j ↦ mulVec_diagonal _ _ j)

/-- The diagonal action is conjugate, by the biholomorphism between the two models of
complex projective space, to the action of the diagonal unitary matrix `diag(e^{i kⱼ t})`. -/
private theorem homeomorphProjectivization_symm_projectiveDiagonalAction (k : Fin (n + 1) → ℝ)
    (t : ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (homeomorphProjectivization n).symm (projectiveDiagonalAction k t p) =
      diagonalUnitary k t • (homeomorphProjectivization n).symm p := by
  obtain ⟨y, hy⟩ := mk_surjective n ((homeomorphProjectivization n).symm p)
  have hp : p = homeomorphProjectivization n (mk n y) := by rw [hy, Homeomorph.apply_symm_apply]
  rw [← hy, smul_mk, Homeomorph.symm_apply_eq, homeomorphProjectivization_mk]
  rw [homeomorphProjectivization_mk] at hp
  subst hp
  rw [projectiveDiagonalAction_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, ?_⟩
  rw [one_smul, coe_toLinearIsometryEquiv_diagonalUnitary_smul]

/-- **The diagonal action preserves the Fubini–Study form.** -/
@[simp]
theorem mpullback_projectiveDiagonalAction_projectivizationFubiniStudyForm (k : Fin (n + 1) → ℝ)
    (t : ℝ) :
    SmoothForm.mpullback (projectiveDiagonalAction k t) (contMDiff_projectiveDiagonalAction k t)
        (projectivizationFubiniStudyForm n) =
      projectivizationFubiniStudyForm n := by
  rw [projectivizationFubiniStudyForm_def, SmoothForm.mpullback_mpullback_of_comp_eq
    (contMDiff_projectiveDiagonalAction k t) (contMDiff_homeomorphProjectivization_symm_real n ∞)
    (contMDiff_homeomorphProjectivization_symm_real n ∞) (contMDiff_const_smul _)
    (funext (homeomorphProjectivization_symm_projectiveDiagonalAction k t)),
    mpullback_smul_fubiniStudyForm]

/-- Read in the sphere-quotient model `CPⁿ`, the orbit of `p` is the Hopf projection of the orbit of
a unit vector `y` representing `p` under the diagonal unitary matrices. -/
private theorem homeomorphProjectivization_symm_projectiveDiagonalAction_eq_mk (k : Fin (n + 1) → ℝ)
    {p : ℙ ℂ (Fin (n + 1) → ℂ)} {y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hy : mk n y = (homeomorphProjectivization n).symm p) (t : ℝ) :
    (homeomorphProjectivization n).symm (projectiveDiagonalAction k t p) =
      mk n (UnitaryGroup.toLinearIsometryEquiv (diagonalUnitary k t) • y) := by
  rw [homeomorphProjectivization_symm_projectiveDiagonalAction, ← hy, smul_mk]

/-! ### The velocity of the action and its Hamiltonian -/

/-- The **velocity of the diagonal action** with weights `k`: at `p`, the velocity at
`t = 0` of the orbit `t ↦ t • p`. -/
def projectiveDiagonalVectorField (k : Fin (n + 1) → ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    TangentSpace 𝓘(ℝ, Fin n → ℂ) p :=
  Manifold.curveVelocity 𝓘(ℝ, Fin n → ℂ) (fun t ↦ projectiveDiagonalAction k t p) 0

/-- The velocity of the diagonal action is the velocity of the orbit at `t = 0`. -/
theorem projectiveDiagonalVectorField_def (k : Fin (n + 1) → ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projectiveDiagonalVectorField k p =
      Manifold.curveVelocity 𝓘(ℝ, Fin n → ℂ) (fun t ↦ projectiveDiagonalAction k t p) 0 :=
  (rfl)

/-- The skew-Hermitian matrix `diag(i kⱼ)` acts on `y` by `y ↦ (i kⱼ yⱼ)ⱼ`. -/
private theorem toEuclideanCLM_unitaryTorusLieMap (k : Fin (n + 1) → ℝ)
    (y : EuclideanSpace ℂ (Fin (n + 1))) :
    toEuclideanCLM (𝕜 := ℂ)
        (unitaryTorusLieMap (Fin (n + 1)) k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) y =
      WithLp.toLp 2 fun j ↦ (k j : ℂ) * I * y j := by
  ext j
  rw [toEuclideanCLM_apply_apply, coe_unitaryTorusLieMap_apply,
    Finset.sum_eq_single j (fun l _ hl ↦ by simp [diagonal_apply_ne _ hl.symm]) (by simp)]
  simp [mul_comm I]

/-- The component of the unitary moment map along `diag(i kⱼ)` at the line spanned by a unit
vector `y` is `∑ⱼ kⱼ |yⱼ|²`. -/
private theorem unitaryMomentMap_mk_unitaryTorusLieMap (k : Fin (n + 1) → ℝ)
    (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    unitaryMomentMap n (mk n y) (unitaryTorusLieMap (Fin (n + 1)) k) =
      ∑ j, k j * ‖(y : EuclideanSpace ℂ (Fin (n + 1))) j‖ ^ 2 := by
  rw [apply_unitaryTorusLieMap, unitaryTorusRestriction_unitaryMomentMap_mk]

/-- The moment function `TauCeti.projectiveMomentFunction ℂ (-k)` is `-μ_X`, read on the
projectivization, for `X = diag(i kⱼ)`. -/
private theorem projectiveMomentFunction_neg_eq (k : Fin (n + 1) → ℝ) :
    projectiveMomentFunction ℂ (-k) =
      (fun q ↦ -unitaryMomentMap n q (unitaryTorusLieMap (Fin (n + 1)) k)) ∘
        (homeomorphProjectivization n).symm := by
  funext p
  induction p using Projectivization.ind with | h z hz =>
  rw [Function.comp_apply, homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul,
    unitaryMomentMap_mk_unitaryTorusLieMap, projectiveMomentFunction_mk]
  have hN : 0 < ‖WithLp.toLp 2 z‖ := norm_pos_iff.2 ((WithLp.toLp_eq_zero 2).not.2 hz)
  have hsq : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  simp only [PiLp.smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, Pi.neg_apply, mul_pow, inv_pow]
  rw [← hsq, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

/-- The orbit of a unit vector under the diagonal unitary matrices, a smooth curve in the sphere
with velocity `diag(i kⱼ) y` at `t = 0`. -/
private theorem exists_curve_sphere (k : Fin (n + 1) → ℝ)
    (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∃ s : ℝ → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      ContMDiff 𝓘(ℝ) (𝓡 (2 * n + 1)) ∞ s ∧ s 0 = y ∧
      (∀ t, s t = UnitaryGroup.toLinearIsometryEquiv (diagonalUnitary k t) • y) ∧
      mvfderiv (𝓡 (2 * n + 1))
          ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          (s 0) (Manifold.curveVelocity (𝓡 (2 * n + 1)) s 0) =
        toEuclideanCLM (𝕜 := ℂ)
          (unitaryTorusLieMap (Fin (n + 1)) k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) y := by
  set f : ℝ → EuclideanSpace ℂ (Fin (n + 1)) := fun t ↦
    WithLp.toLp 2 fun j ↦ exp (k j * t * I) * (y : EuclideanSpace ℂ (Fin (n + 1))) j with hf
  have hfs (t : ℝ) : f t ∈ sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
    have h := (UnitaryGroup.toLinearIsometryEquiv (diagonalUnitary k t) • y).property
    rwa [coe_toLinearIsometryEquiv_diagonalUnitary_smul] at h
  have hfc : ContDiff ℝ ∞ f := (contDiff_piLp 2).2 fun j ↦
    (((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp).mul contDiff_const
  have hs := hfc.contMDiff.codRestrict_sphere (n := 2 * n + 1) hfs
  refine ⟨Set.codRestrict f _ hfs, hs, Subtype.ext (by simp [hf]), fun t ↦
    Subtype.ext (coe_toLinearIsometryEquiv_diagonalUnitary_smul k t y).symm, ?_⟩
  have hcoe : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
      (Set.codRestrict f _ hfs 0) :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  have hd : HasDerivAt f (WithLp.toLp 2 fun j ↦ (k j : ℂ) * I *
      (y : EuclideanSpace ℂ (Fin (n + 1))) j) 0 := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) ↦ ℂ).symm.hasFDerivAt
      |>.comp_hasDerivAt 0 (hasDerivAt_pi.2 fun j ↦ ?_)
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (k j : ℂ)).mul_const I).cexp
      |>.mul_const ((y : EuclideanSpace ℂ (Fin (n + 1))) j)
    simpa using h
  rw [toEuclideanCLM_unitaryTorusLieMap]
  exact (Manifold.hasDerivAt_comp_curve hcoe
    (Manifold.hasMFDerivAt_curveVelocity ((hs 0).mdifferentiableAt (by simp)))).unique hd

/-- **The orbits of the diagonal action are smooth curves.** -/
theorem contMDiff_projectiveDiagonalAction_apply (k : Fin (n + 1) → ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, Fin n → ℂ) ∞ fun t ↦ projectiveDiagonalAction k t p := by
  obtain ⟨y, hy⟩ := mk_surjective n ((homeomorphProjectivization n).symm p)
  obtain ⟨s, hs, -, hst, -⟩ := exists_curve_sphere k y
  have horbit : (fun t ↦ projectiveDiagonalAction k t p) =
      homeomorphProjectivization n ∘ mk n ∘ s := funext fun t ↦ by
    rw [Function.comp_apply, Function.comp_apply, hst,
      ← homeomorphProjectivization_symm_projectiveDiagonalAction_eq_mk k hy t,
      Homeomorph.apply_symm_apply]
  rw [horbit]
  exact (contMDiff_homeomorphProjectivization_real n ∞).comp ((contMDiff_mk ∞).comp hs)

/-- **The velocity of the diagonal action**, read in the sphere-quotient model `CPⁿ`, is
the generator of the infinitesimal unitary action of `diag(i kⱼ)`. -/
private theorem mfderiv_symm_projectiveDiagonalVectorField (k : Fin (n + 1) → ℝ)
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (homeomorphProjectivization n).symm p
        (projectiveDiagonalVectorField k p) =
      unitaryAction n (unitaryTorusLieMap (Fin (n + 1)) k)
        ((homeomorphProjectivization n).symm p) := by
  obtain ⟨y, hy⟩ := mk_surjective n ((homeomorphProjectivization n).symm p)
  obtain ⟨s, hs, hs0, hst, hu⟩ := exists_curve_sphere k y
  -- Read in `CPⁿ`, the orbit of `p` is the Hopf projection of the orbit `s` of `y` in the sphere.
  have hcomp : (homeomorphProjectivization n).symm ∘ (fun t ↦ projectiveDiagonalAction k t p) =
      mk n ∘ s := funext fun t ↦ by
    rw [Function.comp_apply, Function.comp_apply, hst,
      homeomorphProjectivization_symm_projectiveDiagonalAction_eq_mk k hy]
  -- Differentiate both readings of the orbit at `t = 0`.
  have h₁ := Manifold.curveVelocity_map (f := (homeomorphProjectivization n).symm)
    (((contMDiff_homeomorphProjectivization_symm_real n ∞) _).mdifferentiableAt (by simp))
    ((contMDiff_projectiveDiagonalAction_apply k p 0).mdifferentiableAt (by simp))
  have h₂ := Manifold.curveVelocity_map (f := mk n) (((contMDiff_mk ∞) _).mdifferentiableAt
    (by simp)) ((hs 0).mdifferentiableAt (by simp))
  rw [projectiveDiagonalAction_zero] at h₁
  subst hs0
  rw [projectiveDiagonalVectorField_def, ← h₁, hcomp, h₂, ← hy]
  exact (unitaryAction_apply_mk (unitaryTorusLieMap (Fin (n + 1)) k) (s 0) hu).symm

/-- **The diagonal action is Hamiltonian.** For the symplectic form `2π ω_FS`, the velocity
of the diagonal action with weights `k` is the Hamiltonian vector field of the moment function
`[z] ↦ -(∑ⱼ kⱼ |zⱼ|²) / ∑ⱼ |zⱼ|²`: `ι_X (2π ω_FS) = d(-(∑ⱼ kⱼ |zⱼ|²) / ∑ⱼ |zⱼ|²)`. -/
theorem isHamiltonianVectorField_projectiveDiagonalVectorField (k : Fin (n + 1) → ℝ) :
    ((2 * Real.pi) • projectivizationFubiniStudyForm n).IsHamiltonianVectorField
      (projectiveMomentFunction ℂ (-k)) (projectiveDiagonalVectorField k) := by
  -- For `2π ω_FS` on `CPⁿ` the generator of `X = diag(i kⱼ)` is the Hamiltonian vector field
  -- of `-μ_X`, since it is that of `μ_X` for `-2π ω_FS`.
  have hY : ((2 * Real.pi) • fubiniStudyForm n).IsHamiltonianVectorField
      (fun q ↦ -unitaryMomentMap n q (unitaryTorusLieMap (Fin (n + 1)) k))
      (unitaryAction n (unitaryTorusLieMap (Fin (n + 1)) k)) :=
    SmoothTwoForm.isHamiltonianVectorField_iff.2 fun q v ↦ by
      have h := (isMomentMap_unitaryMomentMap (n := n)).eval₂_apply
        (unitaryTorusLieMap (Fin (n + 1)) k) q v
      rw [SmoothForm.eval₂_smul, smul_eq_mul] at h ⊢
      rw [show (fun q ↦ -unitaryMomentMap n q (unitaryTorusLieMap (Fin (n + 1)) k)) =
        -fun q ↦ unitaryMomentMap n q (unitaryTorusLieMap (Fin (n + 1)) k) from rfl, mvfderiv_neg,
        neg_apply, ← h]
      ring
  rw [projectivizationFubiniStudyForm_def, ← SmoothForm.mpullback_smul,
    projectiveMomentFunction_neg_eq]
  exact hY.mpullback _ (fun p ↦ ((contMDiff_unitaryMomentMap_apply _).neg _).mdifferentiableAt
    (by simp)) (mfderiv_symm_projectiveDiagonalVectorField k)

end TauCeti.ComplexProjectiveSpace
