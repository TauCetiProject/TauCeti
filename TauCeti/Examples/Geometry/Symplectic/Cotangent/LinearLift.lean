/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LinearLift
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
public import TauCeti.Geometry.Symplectic.Cotangent.Rotation.SpecialOrthogonal
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable.EnergyMomentumMap

/-!
# Examples: cotangent lifts of a dilation of the line and of a rotation of the plane

The cotangent lift of a diffeomorphism `f` sends a covector `p` at `x` to `p ∘ (df_x)⁻¹` at `f x`
(`Diffeomorph.cotangent`): covectors are transformed by the inverse transpose of the
differential. These examples test this convention on linear maps, where the lift is computed in
the global coordinates of the cotangent bundle of a normed space
(`TauCeti.Geometry.Symplectic.Cotangent.Bundle.LinearLift`).

* **The dilation `x ↦ 2x` of the line.** In the coordinates `T*ℝ ≃ ℝ × ℝ`, `(q, p) ↦ (q, p 1)`,
  its cotangent lift is `(q, p) ↦ (2q, p/2)` (`lineDiffeomorph_cotangent_two`), and it pulls the
  Liouville form `λ = p dq` back to itself (`mpullback_cotangent_two_liouvilleForm`): in
  coordinates `(p/2) d(2q) = p dq`. The plausible wrong lift `(q, p) ↦ (2q, 2p)`, which pushes
  covectors forward by the differential, multiplies the Liouville form `λ_(q,p)(δq, δp) = p(δq)`
  of the linear cotangent space by four (`cotangentLiouvilleForm_two_smul`), so it does not
  preserve it (`not_forall_cotangentLiouvilleForm_two_smul_eq`).
* **Rotations of the plane.** For an oriented two-dimensional real inner product space, such as
  `ℝ²`, read covectors `p = ⟪y, ·⟫` as vectors `y`. The cotangent lift of the rotation by an
  angle `θ` is then the rotation by `θ` of both the position and the momentum
  (`cotangentInnerEquiv_symm_modelSpaceDiffeomorph_cotangent_rotation`).
* **Rotations of space.** The group `SO(3)` is not commutative. For a rotation-invariant Hamiltonian
  `H` on `T*ℝ³` and the momentum map `μ` of the lifted rotations, every component `c H + μ_ξ` of the
  energy–momentum map `(H, μ)` (`TauCeti.energyMomentumMap`) is a first integral of `H`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.3.
-/

public section

noncomputable section

open TauCeti TauCeti.CotangentBundle
open scoped Manifold

namespace TauCeti.Examples.CotangentLinearLift

/-- The dilation `x ↦ 2x` of the line, as a continuous linear equivalence. -/
abbrev dilationTwo : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)

/-- **The cotangent lift of `x ↦ 2x` is `(q, p) ↦ (2q, p/2)`.** In the coordinates
`T*ℝ ≃ ℝ × ℝ`, `(q, p) ↦ (q, p 1)`, the covector is divided by the factor by which the base
point is multiplied. -/
theorem lineDiffeomorph_cotangent_two (z : CotangentBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ (dilationTwo.toDiffeomorph.cotangent z) =
      (2 * (lineDiffeomorph ℝ z).1, (lineDiffeomorph ℝ z).2 / 2) :=
  ContinuousLinearEquiv.lineDiffeomorph_cotangent_toDiffeomorph_smulLeft _ z

/-- **The cotangent lift of `x ↦ 2x` preserves the Liouville form**, as every cotangent lift
does: `(p/2) d(2q) = p dq`. -/
theorem mpullback_cotangent_two_liouvilleForm :
    SmoothForm.mpullback dilationTwo.toDiffeomorph.cotangent
        dilationTwo.toDiffeomorph.cotangent.contMDiff (liouvilleForm 𝓘(ℝ) ℝ) =
      liouvilleForm 𝓘(ℝ) ℝ :=
  dilationTwo.toDiffeomorph.mpullback_cotangent_liouvilleForm

/-- **The wrong lift `(q, p) ↦ (2q, 2p)` multiplies the Liouville form by four.** On the linear
cotangent space of the line, `λ_(2x)(2v) = 4 λ_x(v)`. -/
theorem cotangentLiouvilleForm_two_smul (x : ℝ × StrongDual ℝ ℝ)
    (v : Fin 1 → ℝ × StrongDual ℝ ℝ) :
    cotangentLiouvilleForm ((2 : ℝ) • x) (fun i ↦ (2 : ℝ) • v i) =
      4 * cotangentLiouvilleForm x v := by
  simp only [cotangentLiouvilleForm_apply, Prod.smul_fst, Prod.smul_snd, FunLike.coe_smul,
    Pi.smul_apply, map_smul]
  simp only [smul_eq_mul]
  ring

/-- **The wrong lift `(q, p) ↦ (2q, 2p)` does not preserve the Liouville form.** At the covector
`p = id` over `q = 0` and the tangent vector `∂_q`, it takes the value `4` instead of `1`. -/
theorem not_forall_cotangentLiouvilleForm_two_smul_eq :
    ¬ ∀ (x : ℝ × StrongDual ℝ ℝ) (v : Fin 1 → ℝ × StrongDual ℝ ℝ),
      cotangentLiouvilleForm ((2 : ℝ) • x) (fun i ↦ (2 : ℝ) • v i) =
        cotangentLiouvilleForm x v := by
  intro h
  have h₁ := h (0, ContinuousLinearMap.id ℝ ℝ) ![(1, 0)]
  rw [cotangentLiouvilleForm_two_smul] at h₁
  norm_num [cotangentLiouvilleForm_apply] at h₁

/-- **The cotangent lift of a rotation of the plane rotates position and momentum together.**
For an oriented two-dimensional real inner product space, read the covector `p = ⟪y, ·⟫` at `x`
as the pair `(x, y)`. The cotangent lift of the rotation by `θ` is `(x, y) ↦ (R_θ x, R_θ y)`. -/
theorem cotangentInnerEquiv_symm_modelSpaceDiffeomorph_cotangent_rotation {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (z : CotangentBundle 𝓘(ℝ, V) V) :
    haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
    cotangentInnerEquiv.symm (modelSpaceDiffeomorph V
        ((o.rotation θ).toContinuousLinearEquiv.toDiffeomorph.cotangent z)) =
      Prod.map (o.rotation θ) (o.rotation θ)
        (cotangentInnerEquiv.symm (modelSpaceDiffeomorph V z)) :=
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  (o.rotation θ).cotangentInnerEquiv_symm_modelSpaceDiffeomorph_cotangent z

/-! ### Rotations of space -/

section SpecialOrthogonal

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/- For the cotangent lift of the rotations of `ℝ³`, the components of the energy–momentum map of an
invariant Hamiltonian are first integrals, by Noether's theorem. -/
example {H : CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) → ℝ}
    (hH : ∀ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) z, H (g • z) = H z) (c : ℝ)
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    (symplecticForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).IsFirstIntegral H fun z ↦
      c * (energyMomentumMap H (momentMap (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) z).1 +
      (energyMomentumMap H (momentMap (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) z).2 ξ :=
  have h := isEquivariantMomentMap_momentMap (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := Fin 3 → ℝ)
    (IG := Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
    (G := Matrix.specialOrthogonalGroup (Fin 3) ℝ) |>.toIsMomentMap
  SmoothTwoForm.isFirstIntegral_energyMomentumMap
    (SmoothTwoForm.isFirstIntegral_iff.2 <| congrFun <|
      h.poissonBracket_eq_zero_of_smul_invariant isSymplectic_symplecticForm.isNondegenerate hH ξ) c

end SpecialOrthogonal

end TauCeti.Examples.CotangentLinearLift
