/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Expansion
public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric
public import TauCeti.Analysis.PDE.Vortex.Divisor.Velocity
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# The flat limiting equations along a moving family of plane vortices

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on `V = ℂ_base × ℂ_normal` by plane vortices in the normal factor whose zero divisors move
with the base point. A family `Φ : ℂ × ℂ → ℝ⁴` of plane fields over the base, `Φ (w, ·)` being the
plane field over the base point `w`, is pulled back to the pair on `V` with connection
`Φ₀ e² + Φ₁ e³` and spinor `α_Φ u₀`, evaluated at the base and normal coordinates
`(w(y), z(y))` (`familyNormalModelConnection e Φ 0`, `familyNormalModelSpinor e u₀ Φ 0`). This
file computes the flat limiting equations

`D_b ψ = 0`,  `F + ⋆F + q(ψ) / 2 = ω / 8`,  `F = -db`

(`TauCeti.SeibergWitten.flatDirac`, `TauCeti.SeibergWitten.flatCurvature`) on such a pair exactly.

**The defect of a moving family.** At a point `y` over the base point `w₀ = w(y)`, let
`x = Φ (w₀, ·)` be the slice of the family there. Then `Φ` is the base-independent family `x`
plus a family that vanishes over `w₀`. Since the flat equations are quadratic with no further terms
(`TauCeti.SeibergWitten.flatDirac_add_eq_add_flatDeformationDirac_add`,
`TauCeti.SeibergWitten.flatCurvature_add`) and the quadratic remainders vanish where the spinor
variation does, the equations at `y` are those of the base-independent pullback of `x`, plus the
normal model rows of the variation at `x`. Of these rows only the base coupling of the paired row
survives (`TauCeti.SeibergWitten.flatDeformationDirac_familyNormalModel`), so with

`P = pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ`  at `(w₀, z(y))`, `w = s + i t`,

where `J` is the complex structure of variations (`TauCeti.Vortex.variationComplexStructure`):

* the Dirac operator is that of the frozen slice plus `2 (P₂ + i P₃) c(e₀) u₀`
  (`flatDirac_familyNormalModel_eq_add`);
* the curvature side pairs with `e₀ ∧ e₁` as that of the frozen slice, and with `e₀ ∧ e₂` and
  `e₀ ∧ e₃` as that of the frozen slice minus `P₀` and `P₁`
  (`inner_flatCurvature_familyNormalModel_zero_one` and its companions).

The base-independent pullback of a plane field solves the flat equations at `y` exactly when the
field solves the normalized plane vortex equations at `z(y)`
(`flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero`, the case `r = 1 / 2` of
`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_and_add_hodgeStar_eq_iff`). More
precisely, with `E` the defects of the normalized plane vortex equations of the field at `z(y)`
(`TauCeti.Vortex.equation`), the flat Dirac operator of the pullback is `2 (E₁ + i E₂) c(e₂) u₀`
and its flat curvature side is `(1 / 8 + E₀) ω` (`flatDirac_normalModel_eq`,
`flatCurvature_normalModel_eq`). So if
the slice `x` is a vortex at `z(y)`, the moving family solves the flat equations at `y` exactly
when `P` vanishes
(`flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero`): the whole defect of a
moving family of plane vortices lies in the paired rows.

**The normalized vortex family.** Let `y_c` be the normalized plane vortex with divisor coordinates
`c ∈ ℂᵐ` (`TauCeti.Vortex.normalizedVortex`), and let `σ : ℂ → ℂᵐ` describe a moving divisor. For
the family `Φ (w, z) = y_{σ w} (z)` the velocity of the vortices
(`TauCeti.Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity`) is the kernel field
of its divisor coordinates `E⁻¹ v` (`TauCeti.Vortex.normalizedVortexKernelEquiv`) plus the
infinitesimal gauge transformation `d₀ u_c(v)` of its gauge velocity `u_c(v)`
(`TauCeti.Vortex.gaugeVelocity`), the smooth phase decaying at infinity in Coulomb gauge, which is
real-linear in `v`; and `J E⁻¹ v = E⁻¹ (i v)`. Hence, with `c = σ w`,

`P = E⁻¹ (∂_s σ + i ∂_t σ) + d₀ u_c(∂_s σ) + J d₀ u_c(∂_t σ)`

(`pairedBaseCoupling_fderiv_normalizedVortex_eq`). So, apart from an infinitesimal gauge
transformation and the rotation by `J` of another, both determined linearly by `∂_s σ` and
`∂_t σ`, the defect of the moving normalized vortices is
the kernel field with divisor coordinates `∂_s σ + i ∂_t σ = 2 ∂bar σ`, the term behind Taubes's
leading slow equation `∂bar σ = 0` for the divisor of a vortex along a curve. The frozen version,
for kernel-valued variations of one vortex, is
`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_gaugeFixedKernelEquivCoeff_symm`.

**The kernel component.** Infinitesimal gauge transformations and their rotations by `J` are
`L²`-orthogonal to the kernel of `L_{y_{σ w}}`
(`TauCeti.Vortex.integral_inner_eq_zero_of_mem_deformationCoboundaries`,
`TauCeti.Vortex.integral_inner_variationComplexStructure_eq_zero_of_mem_deformationCoboundaries`).
So `P` is square integrable (`memLp_pairedBaseCoupling_fderiv_normalizedVortex`), it pairs with
every element of that kernel as `E⁻¹ (2 ∂bar σ)` does
(`integral_inner_pairedBaseCoupling_fderiv_normalizedVortex`), and its `L²`-orthogonal projection
onto the kernel is exactly the kernel field `E⁻¹ (2 ∂bar σ)`
(`starProjection_pairedBaseCoupling_fderiv_normalizedVortex`). In particular `P` is orthogonal to
the kernel exactly when `σ` satisfies the Cauchy–Riemann equation `∂_s σ + i ∂_t σ = 0` at `w`
(`forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff`).
The projection onto the closed weak `L²` kernel `TauCeti.Vortex.weakGaugeFixedKernel` at
`y_{σ w}`, which needs no orthogonal-projection hypothesis, is the class of the same kernel field
(`starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex`), and it vanishes
exactly when `∂bar σ = 0` at `w`
(`starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff`).
In divisor coordinates, read by the orthogonal left inverse of the kernel frame
(`TauCeti.Vortex.normalizedVortexKernelFrame`), the defect is `∂_s σ + i ∂_t σ` itself
(`orthogonalLeftInverse_normalizedVortexKernelFrame_pairedBaseCoupling_fderiv_normalizedVortex`).

## Main results

* `TauCeti.SeibergWitten.flatDirac_familyNormalModel_eq_add`,
  `TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_zero_one`,
  `TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_zero_two`,
  `TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_zero_three`: the flat equations on a
  moving family are those of its frozen slice plus the base coupling of the paired row.
* `TauCeti.SeibergWitten.flatDirac_normalModel_eq`,
  `TauCeti.SeibergWitten.flatCurvature_normalModel_eq`: the flat Dirac operator and curvature side
  of the base-independent pullback of a plane field, in terms of its vortex defects.
* `TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero`: the
  base-independent pullback of a plane field solves the flat equations exactly where the field is
  a plane vortex.
* `TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero`:
  a moving family of plane vortices solves the flat equations at a point exactly when
  `∂_s Φ + J ∂_t Φ` vanishes there.
* `TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_normalizedVortex_eq`: for the moving
  normalized vortices, `∂_s Φ + J ∂_t Φ` is the kernel field with divisor coordinates `2 ∂bar σ`
  plus the infinitesimal gauge transformation of the gauge velocity of `∂_s σ` and the rotation by
  `J` of that of `∂_t σ`.
* `TauCeti.SeibergWitten.starProjection_pairedBaseCoupling_fderiv_normalizedVortex`: the
  `L²`-orthogonal projection of `∂_s Φ + J ∂_t Φ` onto the kernel of `L_{y_{σ w}}` is the kernel
  field with divisor coordinates `2 ∂bar σ`.
* `forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff`, in the
  namespace `TauCeti.SeibergWitten`: `∂_s Φ + J ∂_t Φ` is `L²`-orthogonal to that kernel exactly
  when `∂bar σ = 0` at `w`.
* `starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex` and
  `starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff`, in
  the namespace `TauCeti.SeibergWitten`: the projection onto the weak `L²` kernel is the same
  kernel field, and it vanishes exactly when `∂bar σ = 0` at `w`.
* `orthogonalLeftInverse_normalizedVortexKernelFrame_pairedBaseCoupling_fderiv_normalizedVortex`,
  in the namespace `TauCeti.SeibergWitten`: the divisor coordinates of `∂_s Φ + J ∂_t Φ`, read by
  the orthogonal left inverse of the kernel frame, are `∂_s σ + i ∂_t σ`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex TemperedDistribution
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The flat equations along a moving family -/

section MovingFamily

variable [Fact (finrank ℝ V = 4)] {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {y : V}

omit [Fact (finrank ℝ V = 4)] in
/-- The family minus its slice over a base point, made constant along the base, is differentiable
where the family is. -/
private theorem differentiableAt_sub_comp_snd
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    DifferentiableAt ℝ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd)
      (baseCoord e y, normalCoord e y) :=
  hΦ.sub (differentiableAt_comp_snd_iff.2 hΦ.hasFDerivAt_slice_snd.differentiableAt)

omit [Fact (finrank ℝ V = 4)] in
/-- The connection of a family is the base-independent connection of its slice over a base point
plus the connection of the family minus that slice. -/
private theorem familyNormalModelConnection_eq_add (w₀ : ℂ) :
    familyNormalModelConnection e Φ 0 =
      normalModelConnection e (fun z ↦ Φ (w₀, z)) 0 +
        familyNormalModelConnection e (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd) 0 := by
  rw [← familyNormalModelConnection_comp_snd, ← familyNormalModelConnection_add, Pi.zero_comp,
    add_zero, add_sub_cancel]

/-- The spinor of a family is the base-independent spinor of its slice over a base point plus the
spinor of the family minus that slice. -/
private theorem familyNormalModelSpinor_eq_add (u₀ : positiveHalfSpinors o ρ) (w₀ : ℂ) :
    familyNormalModelSpinor e u₀ Φ 0 =
      normalModelSpinor e u₀ (fun z ↦ Φ (w₀, z)) 0 +
        familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd) 0 := by
  rw [← familyNormalModelSpinor_comp_snd, ← familyNormalModelSpinor_add, Pi.zero_comp, add_zero,
    add_sub_cancel]

omit [Fact (finrank ℝ V = 4)] in
/-- The slice over a base point of the family minus that slice vanishes. -/
private theorem slice_sub_comp_snd_eq_zero (w₀ : ℂ) :
    (fun z ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w₀, z)) =
      0 := by
  funext z
  simp

/-- The spinor of the family minus its slice over the base point of `y` vanishes at `y`. -/
private theorem familyNormalModelSpinor_sub_comp_snd_apply (u₀ : positiveHalfSpinors o ρ) :
    familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) 0 y = 0 := by
  rw [familyNormalModelSpinor_apply, slice_sub_comp_snd_eq_zero]
  simp [Vortex.sectionValue_apply]

omit [Fact (finrank ℝ V = 4)] in
/-- The base derivative of the family minus its slice over a base point is that of the family. -/
private theorem fderiv_sub_comp_snd (w₀ z₀ : ℂ) :
    fderiv ℝ (fun w ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd :
      ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w, z₀)) w₀ =
      fderiv ℝ (fun w ↦ Φ (w, z₀)) w₀ := by
  simp only [Pi.sub_apply, Function.comp_apply]
  exact fderiv_sub_const _

omit [Fact (finrank ℝ V = 4)] in
/-- Over the base point `w₀`, the normal row of the normal model at the slice `Φ (w₀, ·)` vanishes
on the family minus that slice, with paired family zero. -/
private theorem normalRow_sub_comp_snd (w₀ z₀ : ℂ) :
    Vortex.gaugeFixedOperator (fun z ↦ Φ (w₀, z))
        (fun z ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w₀, z))
        z₀ +
      normalBaseCoupling (fderiv ℝ (fun w ↦ (0 : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w, z₀)) w₀) =
      0 := by
  rw [slice_sub_comp_snd_eq_zero, Vortex.gaugeFixedOperator_zero]
  simp

omit [Fact (finrank ℝ V = 4)] in
/-- Over the base point `w₀`, the paired row of the normal model at the slice `Φ (w₀, ·)`, on the
family minus that slice with paired family zero, is the base coupling of the family. -/
private theorem pairedRow_sub_comp_snd (w₀ z₀ : ℂ) :
    Vortex.gaugeFixedAdjoint (fun z ↦ Φ (w₀, z))
        (fun z ↦ (0 : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w₀, z)) z₀ +
      pairedBaseCoupling (fderiv ℝ (fun w ↦
        (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w, z₀)) w₀) =
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, z₀)) w₀) := by
  have h : (fun z ↦ (0 : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w₀, z)) = 0 := rfl
  rw [h, Vortex.gaugeFixedAdjoint_zero, Pi.zero_apply, zero_add, fderiv_sub_comp_snd]

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)

include hQ h₀ h₂ hu₀ in
/-- **The Dirac operator along a moving family.** Let `Φ` be a family of plane fields over the
base, differentiable at the coordinates `(w(y), z(y))` of `y`, and `x = Φ (w(y), ·)` its slice over
the base point of `y`. The flat Dirac operator of the pullback of `Φ` at `y` is that of the
base-independent pullback of `x`, plus `2 (P₂ + i P₃) c(e₀) u₀`, where
`P = pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ` is the base coupling of the paired row at
`(w(y), z(y))`. -/
theorem flatDirac_familyNormalModel_eq_add
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    flatDirac ρ (familyNormalModelConnection e Φ 0)
        (fun y' ↦ (familyNormalModelSpinor e u₀ Φ 0 y' : W)) y =
      flatDirac ρ (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (fun y' ↦ (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0 y' : W)) y +
        (2 * ((pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) 2 :
            ℂ) + pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y))
              (baseCoord e y)) 3 * I)) • ρ (ι Q (e 0)) u₀ := by
  have hΞ := differentiableAt_sub_comp_snd hΦ
  have h0 := differentiableAt_zero (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin 4))
    (baseCoord e y, normalCoord e y)
  rw [familyNormalModelConnection_eq_add (baseCoord e y),
    familyNormalModelSpinor_eq_add u₀ (baseCoord e y),
    flatDirac_add_eq_add_flatDeformationDirac_add e
      (differentiableAt_normalModelSpinor hΦ.hasFDerivAt_slice_snd.differentiableAt
        (differentiableAt_zero _))
      (differentiableAt_familyNormalModelSpinor u₀ hΞ h0),
    familyNormalModelSpinor_sub_comp_snd_apply,
    flatDeformationDirac_familyNormalModel hQ h₀ h₂ hu₀ _ hΞ h0, normalRow_sub_comp_snd,
    pairedRow_sub_comp_snd]
  simp [flatDirac_eq_sum ρ e, covariantDeriv_apply]

/-- The flat curvature side on a family is that of the base-independent pullback of its slice
over the base point of `y`, plus the curvature row of the family minus that slice. -/
private theorem flatCurvature_familyNormalModel_eq_add
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0) (familyNormalModelSpinor e u₀ Φ 0)
        y =
      flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y +
        flatDeformationCurvature o ρ hkl
          (familyNormalModelConnection e (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0)
          (familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) 0) y := by
  rw [familyNormalModelConnection_eq_add (baseCoord e y),
    familyNormalModelSpinor_eq_add u₀ (baseCoord e y),
    flatCurvature_add hkl
      (differentiableAt_normalModelConnection hΦ.hasFDerivAt_slice_snd.differentiableAt
        (differentiableAt_zero _))
      (differentiableAt_familyNormalModelConnection (differentiableAt_sub_comp_snd hΦ)
        (differentiableAt_zero _)),
    familyNormalModelSpinor_sub_comp_snd_apply, quadraticTwoForm_zero]
  simp

include hQ hkl he h₀ h₂ hρ hu₀

/-- **The flat curvature along a moving family, along `e₀ ∧ e₁`.** For a family `Φ` of plane fields
differentiable at the coordinates of `y`, the curvature side of the flat limiting equations on
its pullback pairs with `e₀ ∧ e₁` at `y` as that on the base-independent pullback of its slice
`Φ (w(y), ·)`. -/
theorem inner_flatCurvature_familyNormalModel_zero_one (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) y, ιMulti ℝ 2 ![e 0, e 1]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
        (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 1]⟫ := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_one hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) (differentiableAt_zero _),
    normalRow_sub_comp_snd]
  simp

/-- **The flat curvature along a moving family, along `e₀ ∧ e₂`.** For a family `Φ` of plane fields
differentiable at the coordinates of `y`, the curvature side of the flat limiting equations on
its pullback pairs with `e₀ ∧ e₂` at `y` as that on the base-independent pullback of its slice
`Φ (w(y), ·)`, minus the component `P₀ = ∂_s Φ₀ - ∂_t Φ₁` of the base coupling
`P = pairedBaseCoupling (D_w Φ)`. -/
theorem inner_flatCurvature_familyNormalModel_zero_two (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) y, ιMulti ℝ 2 ![e 0, e 2]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 2]⟫ -
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) 0 := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_two hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) (differentiableAt_zero _),
    pairedRow_sub_comp_snd, sub_eq_add_neg]

/-- **The flat curvature along a moving family, along `e₀ ∧ e₃`.** For a family `Φ` of plane fields
differentiable at the coordinates of `y`, the curvature side of the flat limiting equations on
its pullback pairs with `e₀ ∧ e₃` at `y` as that on the base-independent pullback of its slice
`Φ (w(y), ·)`, minus the component `P₁ = ∂_s Φ₁ + ∂_t Φ₀` of the base coupling
`P = pairedBaseCoupling (D_w Φ)`. -/
theorem inner_flatCurvature_familyNormalModel_zero_three (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) y, ιMulti ℝ 2 ![e 0, e 3]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 3]⟫ -
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) 1 := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_three hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) (differentiableAt_zero _),
    pairedRow_sub_comp_snd, sub_eq_add_neg]

omit hQ hkl he h₀ h₂ hρ hu₀

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **The base-independent pullback of a plane field solves the flat equations exactly where it is
a vortex.** Let `x` be a plane field, differentiable at the normal coordinate `z(y)` of `y`. Its
base-independent pullback, with connection `x₀ e² + x₁ e³` and spinor `α_x u₀`, solves the flat
limiting equations `D_b ψ = 0`, `F + ⋆F + q(ψ) / 2 = ω / 8` at `y` exactly when `x` solves the
normalized plane vortex equations `∂bar_a α = 0`, `*iF_a = (1 - |α|²) / 8` at `z(y)`. This is
`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_and_add_hodgeStar_eq_iff` at
`r = 1 / 2`, in terms of `flatDirac` and `flatCurvature`. -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : DifferentiableAt ℝ x (normalCoord e y)) :
    (flatDirac ρ (normalModelConnection e x 0) (fun y' ↦ (normalModelSpinor e u₀ x 0 y' : W)) y =
          0 ∧
        flatCurvature o ρ hkl (normalModelConnection e x 0) (normalModelSpinor e u₀ x 0) y =
          (8⁻¹ : ℝ) • J.kahlerForm) ↔
      Vortex.equation x (normalCoord e y) = 0 := by
  -- The flat equations at `r = 1 / 2` are the normalized plane vortex equations.
  have h := sum_covariantDeriv_smul_ι_apply_eq_zero_and_add_hodgeStar_eq_iff (hQ := hQ)
    (hkl := hkl) (he := he) (h₀ := h₀) (h₂₃ := h₂) (r := 1 / 2) (by norm_num) hW hρ hu₀ hu₀₁ hx
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Vortex.coupledEquation_one] at h
  rw [← h]
  refine and_congr ?_ ?_
  · have hα : DifferentiableAt ℝ (Vortex.sectionValue x ∘ normalCoord e) y :=
      (Vortex.differentiableAt_sectionValue_of_differentiableAt hx).comp y
        (normalCoord e).differentiableAt
    have hD := flatDirac_smul_const (ρ := ρ) (b := normalConnection e x) hα (u₀ : W) e
    simp only [Function.comp_apply] at hD
    simp [hD]
  · have hq : (quadraticTwoForm o ρ hkl (((√(1 / 2) : ℝ) : ℂ) •
        (Vortex.sectionValue x (normalCoord e y) • u₀)) : ⋀[ℝ]^2 V) =
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (Vortex.sectionValue x (normalCoord e y) • u₀) :
          ⋀[ℝ]^2 V) := by
      rw [quadraticTwoForm_smul, Submodule.coe_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      norm_num
    rw [flatCurvature_eq_iff, normalModelConnection_zero_right, normalModelSpinor_zero_right, hq]
    norm_num

include hQ h₀ h₂ hu₀ in
/-- **The Dirac operator of a pulled-back plane field.** Let `x` be a plane field, differentiable
at the normal coordinate `z(y)` of `y`. The flat Dirac operator of its base-independent pullback,
with connection `x₀ e² + x₁ e³` and spinor `α_x u₀`, is `2 (E₁ + i E₂) c(e₂) u₀` at `y`, where
`E₁`, `E₂` are the complex-equation defects of `x` at `z(y)`: twice `∂bar_a α` on `e₂`. -/
theorem flatDirac_normalModel_eq {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : DifferentiableAt ℝ x (normalCoord e y)) :
    flatDirac ρ (normalModelConnection e x 0) (fun y' ↦ (normalModelSpinor e u₀ x 0 y' : W)) y =
      (2 * ((Vortex.equation x (normalCoord e y) 1 : ℂ) +
        Vortex.equation x (normalCoord e y) 2 * I)) • ρ (ι Q (e 2)) u₀ := by
  have hα : DifferentiableAt ℝ (Vortex.sectionValue x ∘ normalCoord e) y :=
    (Vortex.differentiableAt_sectionValue_of_differentiableAt hx).comp y
      (normalCoord e).differentiableAt
  have hD := flatDirac_smul_const (ρ := ρ) (b := normalConnection e x) hα (u₀ : W) e
  -- `∂bar_a α` on `e₀` vanishes and on `e₂` is `E₁ + i E₂`, since `z(e₀) = 0` and `z(e₂) = 1`.
  have hd₀ := covariantDBar_normalConnection_apply h₀ h₂ hx (e 0)
  have hd₂ := covariantDBar_normalConnection_apply h₀ h₂ hx (e 2)
  rw [covariantDBar_apply, h₀, normalCoord_apply_zero, (starRingEnd ℂ).map_zero, zero_mul] at hd₀
  rw [covariantDBar_apply, h₂, normalCoord_apply_two, (starRingEnd ℂ).map_one, one_mul] at hd₂
  simp only [Function.comp_apply] at hD
  simp only [normalModelConnection_zero_right, normalModelSpinor_zero_right, Submodule.coe_smul,
    hD, AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply hQ h₀ h₂
      (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)]
  rw [show covariantDeriv (normalConnection e x) (Vortex.sectionValue x ∘ normalCoord e) y (e 0) +
      I * covariantDeriv (normalConnection e x) (Vortex.sectionValue x ∘ normalCoord e) y (e 1) =
        0 by linear_combination 2 * hd₀,
    show covariantDeriv (normalConnection e x) (Vortex.sectionValue x ∘ normalCoord e) y (e 2) +
      I * covariantDeriv (normalConnection e x) (Vortex.sectionValue x ∘ normalCoord e) y (e 3) =
        2 * ((Vortex.equation x (normalCoord e y) 1 : ℂ) +
          Vortex.equation x (normalCoord e y) 2 * I) by linear_combination 2 * hd₂,
    zero_smul, zero_add]

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **The flat curvature side of a pulled-back plane field.** Let `x` be a plane field,
differentiable at the normal coordinate `z(y)` of `y`. The curvature side `F + ⋆F + q(ψ) / 2` of
the flat limiting equations on its base-independent pullback is `(1 / 8 + E₀) ω` at `y`, where `E₀`
is the curvature defect of `x` at `z(y)`: the curvature `F = -(*iF_a) e₂ ∧ e₃` satisfies
`F + ⋆F = -(*iF_a) ω`, and `q(α u₀) = (|α|² / 4) ω`. -/
theorem flatCurvature_normalModel_eq (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : DifferentiableAt ℝ x (normalCoord e y)) :
    flatCurvature o ρ hkl (normalModelConnection e x 0) (normalModelSpinor e u₀ x 0) y =
      ((8⁻¹ : ℝ) + Vortex.equation x (normalCoord e y) 0) • J.kahlerForm := by
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ hkl he
  have hαu₀ : cliffordProjection o ρ J.kahlerForm
      (Vortex.sectionValue x (normalCoord e y) • u₀) =
        Vortex.sectionValue x (normalCoord e y) • u₀ := by
    rw [map_smul, hu₀]
  rw [flatCurvature_def, normalModelConnection_zero_right, normalModelSpinor_zero_right,
    alternatingFormEquiv_symm_neg_extDeriv_normalConnection hx,
    coe_quadraticTwoForm_of_cliffordProjection_apply_eq_self o hQ hkl hω hW hρ hαu₀, map_smul,
    o.hodgeStar_ιMulti_two_three hkl he,
    AlmostComplexStructure.kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂, norm_smul, hu₀₁, mul_one,
    Vortex.sq_norm_sectionValue, Vortex.equation_apply_zero, Vortex.curvature_apply]
  module

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **A moving family of plane vortices solves the flat equations exactly where its base
coupling vanishes.** Let `Φ` be a family of plane fields over the base, differentiable at the
coordinates `(w(y), z(y))` of `y`, whose slice `Φ (w(y), ·)` solves the plane vortex equations
`∂bar_a α = 0`, `*iF_a = (1 - |α|²) / 8` at `z(y)`. Then the pullback of `Φ` solves the flat
limiting equations `D_b ψ = 0`, `F + ⋆F + q(ψ) / 2 = ω / 8` at `y` exactly when the base coupling
`pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ` vanishes at `(w(y), z(y))`. -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hx : Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y) = 0) :
    (flatDirac ρ (familyNormalModelConnection e Φ 0)
          (fun y' ↦ (familyNormalModelSpinor e u₀ Φ 0 y' : W)) y = 0 ∧
        flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
          (familyNormalModelSpinor e u₀ Φ 0) y = (8⁻¹ : ℝ) • J.kahlerForm) ↔
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) = 0 := by
  set P := pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))
  obtain ⟨hfD, hfC⟩ := (flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero hQ hkl he h₀
    h₂ hρ hu₀ hW hu₀₁ hΦ.hasFDerivAt_slice_snd.differentiableAt).2 hx
  have hu₀' : (u₀ : W) ≠ 0 := by
    rw [Ne, ZeroMemClass.coe_eq_zero, ← norm_eq_zero, hu₀₁]
    exact one_ne_zero
  -- The Dirac defect `2 (P₂ + i P₃) c(e₀) u₀` vanishes exactly when `P₂` and `P₃` do.
  have hD : (2 * ((P 2 : ℂ) + P 3 * I)) • ρ (ι Q (e 0)) u₀ = 0 ↔ P 2 = 0 ∧ P 3 = 0 := by
    have h := sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀
      ![2 * ((P 2 : ℂ) + P 3 * I), 0, 0, 0]
    simp only [Fin.sum_univ_four, Matrix.cons_val, zero_smul, add_zero, mul_zero, hu₀',
      false_or, and_true] at h
    rw [h]
    simp [Complex.ext_iff]
  -- The curvature defect is self-dual, with pairings `0`, `-P₀` and `-P₁`.
  have hC : flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
      (familyNormalModelSpinor e u₀ Φ 0) y = (8⁻¹ : ℝ) • J.kahlerForm ↔ P 0 = 0 ∧ P 1 = 0 := by
    rw [← hfC, ← sub_eq_zero, o.eq_zero_iff_of_hodgeStar_eq_self hkl he
        (by rw [map_sub, hodgeStar_flatCurvature, hodgeStar_flatCurvature]),
      inner_sub_left, inner_sub_left, inner_sub_left,
      inner_flatCurvature_familyNormalModel_zero_one hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ,
      inner_flatCurvature_familyNormalModel_zero_two hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ,
      inner_flatCurvature_familyNormalModel_zero_three hQ hkl he h₀ h₂ hρ hu₀ hu₀₁ hΦ,
      sub_self, sub_sub_cancel_left, sub_sub_cancel_left, neg_eq_zero, neg_eq_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
  have hvec : P = 0 ↔ P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 ∧ P 3 = 0 := by
    simp [PiLp.ext_iff, Fin.forall_fin_succ]
  rw [flatDirac_familyNormalModel_eq_add hQ h₀ h₂ hu₀ hΦ, hfD, zero_add, hD, hC, hvec]
  tauto

end MovingFamily

/-! ### The moving normalized vortices -/

section NormalizedVortex

variable {m : ℕ}

/-- **The base coupling of the moving normalized vortices.** For `m ≥ 1` let `σ : ℂ → ℂᵐ` be real
differentiable at `w`, and consider the family `Φ (w', z) = y_{σ w'} (z)` of normalized plane
vortices with divisor coordinates `σ w'` (`TauCeti.Vortex.normalizedVortex`). Let
`E : ker L_{y_{σ w}} ≃ ℂᵐ` be the divisor coordinates of the kernel of the gauge-fixed operator at
`y_{σ w}` (`TauCeti.Vortex.normalizedVortexKernelEquiv`), and `u_{σ w}` the gauge velocity at
`y_{σ w}` (`TauCeti.Vortex.gaugeVelocity`). At every point `z` of the normal plane, the base
coupling `pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ` is

`E⁻¹ (∂_s σ + i ∂_t σ) (z) + d₀ u_{σ w}(∂_s σ) (z) + J (d₀ u_{σ w}(∂_t σ) (z))`,

the kernel field with divisor coordinates `2 ∂bar σ` plus an infinitesimal gauge transformation
and the rotation by `J` of another, with phases real-linear in the derivative of `σ`. -/
theorem pairedBaseCoupling_fderiv_normalizedVortex_eq (hm : 0 < m) {σ : ℂ → Fin m → ℂ} {w : ℂ}
    (hσ : DifferentiableAt ℝ σ w) (z : ℂ) :
    pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) =
      ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
          (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z +
        Vortex.gaugeDirection (Vortex.normalizedVortex (σ w))
          (Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w 1)) z +
        Vortex.variationComplexStructure (Vortex.gaugeDirection (Vortex.normalizedVortex (σ w))
          (Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w I)) z) := by
  have hchain : fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w =
      (fderiv ℝ (fun c ↦ Vortex.normalizedVortex c z) (σ w)).comp (fderiv ℝ σ w) :=
    ((Vortex.differentiableAt_normalizedVortex_apply (σ w) z).hasFDerivAt.comp w
      hσ.hasFDerivAt).fderiv
  rw [pairedBaseCoupling_apply, hchain, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    congrFun (Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm (σ w)
      (fderiv ℝ σ w 1)) z,
    congrFun (Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm (σ w)
      (fderiv ℝ σ w I)) z,
    map_add, Submodule.coe_add, Vortex.normalizedVortexKernelEquiv_symm_I_smul]
  simp only [Pi.add_apply, Vortex.coe_gaugeFixedKernelAlmostComplexStructure_apply, map_add]
  abel

end NormalizedVortex

/-! ### The kernel component of the defect -/

section KernelComponent

open _root_.MeasureTheory
open scoped ContDiff

variable {m : ℕ} {σ : ℂ → Fin m → ℂ} {w : ℂ}

/-- The defect of the moving normalized vortices is the kernel field `E⁻¹ (2 ∂bar σ)` plus a
square-integrable field `L²`-orthogonal to the kernel of `L_{y_{σ w}}`. -/
private theorem exists_pairedBaseCoupling_fderiv_normalizedVortex_eq_add (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) :
    ∃ g : ℂ → EuclideanSpace ℝ (Fin 4), MemLp g 2 ∧
      (∀ κ ∈ Vortex.gaugeFixedKernel (Vortex.normalizedVortex (σ w)), ∫ z, ⟪g z, κ z⟫ = 0) ∧
      ∀ z, pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) =
        ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
          (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z + g z := by
  set u₁ := Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w 1)
  set u₂ := Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w I)
  have hu₁ : u₁ ∈ realSobolevFunctions ℂ ((3 : ℕ) + 2) 2 :=
    Vortex.gaugeVelocity_mem_realSobolevFunctions hm _ _ _
  have hu₂ : u₂ ∈ realSobolevFunctions ℂ ((3 : ℕ) + 2) 2 :=
    Vortex.gaugeVelocity_mem_realSobolevFunctions hm _ _ _
  have hu₁3 : ContDiff ℝ 3 u₁ := (Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp)
  have hu₂3 : ContDiff ℝ 3 u₂ := (Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp)
  have hP := pairedBaseCoupling_fderiv_normalizedVortex_eq hm hσ
  set x := Vortex.normalizedVortex (σ w)
  have hx : x ∈ Vortex.framedFieldSpace default m ((3 : ℕ) + 1) :=
    Vortex.normalizedVortex_mem_framedFieldSpace hm default (σ w) _
  have hd₁ : Vortex.gaugeDirection x u₁ ∈ Vortex.deformationCoboundaries x 3 :=
    Vortex.mem_deformationCoboundaries.2 ⟨u₁, hu₁, hu₁3, rfl⟩
  have hd₂ : Vortex.gaugeDirection x u₂ ∈ Vortex.deformationCoboundaries x 3 :=
    Vortex.mem_deformationCoboundaries.2 ⟨u₂, hu₂, hu₂3, rfl⟩
  have hL (u : ℂ → ℝ) (hu : u ∈ realSobolevFunctions ℂ ((3 : ℕ) + 2) 2) (hu3 : ContDiff ℝ 3 u) :
      MemLp (Vortex.gaugeDirection x u) 2 :=
    Vortex.memLp_of_mem_sobolevFields
      (Vortex.gaugeDirection_mem_sobolevFields (by norm_num) hx hu (hu3.of_le (by norm_num)))
  have hJ := Vortex.variationComplexStructure.toContinuousLinearEquiv.toContinuousLinearMap
    |>.comp_memLp' (hL u₂ hu₂ hu₂3)
  refine ⟨fun z ↦ Vortex.gaugeDirection x u₁ z +
      Vortex.variationComplexStructure (Vortex.gaugeDirection x u₂ z), (hL u₁ hu₁ hu₁3).add hJ,
    fun κ hκ ↦ ?_, fun z ↦ by rw [hP z, add_assoc]⟩
  have hκ₂ := Vortex.memLp_of_mem_gaugeFixedKernel hκ
  simp_rw [inner_add_left]
  rw [integral_add ((hL u₁ hu₁ hu₁3).integrable_inner hκ₂) (hJ.integrable_inner hκ₂),
    Vortex.integral_inner_eq_zero_of_mem_deformationCoboundaries (by norm_num) hx hd₁ hκ,
    Vortex.integral_inner_variationComplexStructure_eq_zero_of_mem_deformationCoboundaries
      (by norm_num) hx hd₂ hκ, add_zero]

/-- **The kernel component of the defect of the moving normalized vortices is `2 ∂bar σ`.** For
`m ≥ 1` let `σ : ℂ → ℂᵐ` be real differentiable at `w`, and let `P = ∂_s Φ + J ∂_t Φ` be the base
coupling of the family `Φ (w', z) = y_{σ w'} (z)` of normalized plane vortices at `w`. Pairing `P`
with any element `κ` of the kernel of `L_{y_{σ w}}` gives the same as pairing the kernel field
`E⁻¹ (∂_s σ + i ∂_t σ)` with `κ`: the infinitesimal gauge transformations in
`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_normalizedVortex_eq`, and their rotations by
`J`, are `L²`-orthogonal to the kernel. -/
theorem integral_inner_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) {κ : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hκ : κ ∈ Vortex.gaugeFixedKernel (Vortex.normalizedVortex (σ w))) :
    ∫ z, ⟪pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w), κ z⟫ =
      ∫ z, ⟪((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z, κ z⟫ := by
  obtain ⟨g, hg, hgκ, hP⟩ := exists_pairedBaseCoupling_fderiv_normalizedVortex_eq_add hm hσ
  have hκ₂ := Vortex.memLp_of_mem_gaugeFixedKernel hκ
  simp_rw [hP, inner_add_left]
  rw [integral_add ((Vortex.memLp_of_mem_gaugeFixedKernel (Subtype.prop _)).integrable_inner hκ₂)
    (hg.integrable_inner hκ₂), hgκ κ hκ, add_zero]

/-- The defect `∂_s Φ + J ∂_t Φ` of the moving normalized vortices `Φ (w', z) = y_{σ w'} (z)` at
`w` is square integrable over the normal plane. -/
theorem memLp_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) :
    MemLp (fun z ↦ pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w))
      2 := by
  obtain ⟨g, hg, -, hP⟩ := exists_pairedBaseCoupling_fderiv_normalizedVortex_eq_add hm hσ
  simp_rw [hP]
  exact (Vortex.memLp_of_mem_gaugeFixedKernel (Subtype.prop _)).add hg

/-- **The `L²` projection of the defect of the moving normalized vortices onto the kernel.** For
`m ≥ 1` let `σ : ℂ → ℂᵐ` be real differentiable at `w`, and let `P = ∂_s Φ + J ∂_t Φ` be the base
coupling of the family `Φ (w', z) = y_{σ w'} (z)` of normalized plane vortices at `w`. The
`L²`-orthogonal projection of `P` onto the kernel of `L_{y_{σ w}}` is the kernel field with divisor
coordinates `∂_s σ + i ∂_t σ = 2 ∂bar σ`, the leading term of Taubes's slow equation for the
divisor of a vortex along a curve. -/
theorem starProjection_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w)
    [(LinearMap.range (Vortex.gaugeFixedKernelToLp
      (Vortex.normalizedVortex (σ w)))).HasOrthogonalProjection] :
    (LinearMap.range (Vortex.gaugeFixedKernelToLp (Vortex.normalizedVortex (σ w)))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) =
      Vortex.gaugeFixedKernelToLp _ ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)) := by
  set K := (Vortex.normalizedVortexKernelEquiv hm (σ w)).symm (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ K) ?_
  rintro _ ⟨κ, rfl⟩
  have hK := Vortex.memLp_of_mem_gaugeFixedKernel K.property
  have hκ := Vortex.memLp_of_mem_gaugeFixedKernel κ.property
  have hP := memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ
  rw [Vortex.gaugeFixedKernelToLp_apply K, ← MemLp.toLp_sub hP hK,
    L2.toLp_inner_of_ae_eq (hP.sub hK) (Vortex.coeFn_gaugeFixedKernelToLp κ)]
  simp_rw [Pi.sub_apply, inner_sub_left]
  rw [integral_sub (hP.integrable_inner hκ) (hK.integrable_inner hκ),
    integral_inner_pairedBaseCoupling_fderiv_normalizedVortex hm hσ κ.property, sub_self]

/-- **The defect of the moving normalized vortices is orthogonal to the kernel exactly where
`∂bar σ = 0`.** For
`m ≥ 1` let `σ : ℂ → ℂᵐ` be real differentiable at `w`. The defect `∂_s Φ + J ∂_t Φ` of the
family `Φ (w', z) = y_{σ w'} (z)` of normalized plane vortices at `w` is `L²`-orthogonal to the
kernel of `L_{y_{σ w}}` exactly when `σ` satisfies the Cauchy–Riemann equation
`∂_s σ + i ∂_t σ = 0` at `w`. -/
theorem forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (∀ κ ∈ Vortex.gaugeFixedKernel (Vortex.normalizedVortex (σ w)),
      ∫ z, ⟪pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w), κ z⟫ =
        0) ↔
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0 := by
  set E := Vortex.normalizedVortexKernelEquiv hm (σ w)
  refine ⟨fun h ↦ ?_, fun h κ hκ ↦ ?_⟩
  · -- Pairing with the kernel field `E⁻¹ (2 ∂bar σ)` itself gives its squared `L²` norm.
    set K := E.symm (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)
    have h0 : ∫ z, ‖(K : ℂ → EuclideanSpace ℝ (Fin 4)) z‖ ^ 2 = 0 := by
      simp_rw [← real_inner_self_eq_norm_sq]
      rw [← integral_inner_pairedBaseCoupling_fderiv_normalizedVortex hm hσ K.property]
      exact h K K.property
    have hK : K = 0 := Vortex.gaugeFixedKernelToLp_injective _ (by
      rw [map_zero, ← norm_eq_zero, Vortex.norm_gaugeFixedKernelToLp, h0, Real.sqrt_zero])
    rwa [LinearEquiv.symm_apply_eq, map_zero] at hK
  · rw [integral_inner_pairedBaseCoupling_fderiv_normalizedVortex hm hσ hκ, h, map_zero]
    simp

/-- **The projection of the defect of the moving normalized vortices onto the weak kernel.** For
`m ≥ 1` and `σ : ℂ → ℂᵐ` real differentiable at `w`, the `L²`-orthogonal projection onto the weak
`L²` kernel of the gauge-fixed operator at `y_{σ w}` sends the base coupling
`P = ∂_s Φ + J ∂_t Φ` of the family `Φ (w', z) = y_{σ w'} (z)` to the class of the kernel field
`E⁻¹ (∂_s σ + i ∂_t σ)`, where `E` is the divisor coordinates of the kernel
(`TauCeti.Vortex.normalizedVortexKernelEquiv`). Unlike
`starProjection_pairedBaseCoupling_fderiv_normalizedVortex`, no orthogonal-projection hypothesis is
needed, since the weak kernel is closed. -/
theorem starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) =
      Vortex.gaugeFixedKernelToLp _ ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)) := by
  set x := Vortex.normalizedVortex (σ w)
  have hxc : ContDiff ℝ ∞ x := Vortex.contDiff_normalizedVortex (σ w)
  set K := (Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
    (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Vortex.gaugeFixedKernelToLp_mem_weakGaugeFixedKernel hxc.continuous K) fun v hv ↦ ?_
  -- The weak kernel consists of the classes of the classical kernel elements.
  rw [← Vortex.range_gaugeFixedKernelToLp hxc fun i n _ ↦
    Vortex.exists_bound_iteratedFDeriv_normalizedVortex hm (σ w) i n] at hv
  obtain ⟨y, rfl⟩ := hv
  rw [inner_sub_left, Vortex.gaugeFixedKernelToLp_apply K,
    L2.toLp_inner_of_ae_eq _ (Vortex.coeFn_gaugeFixedKernelToLp y),
    L2.toLp_inner_of_ae_eq _ (Vortex.coeFn_gaugeFixedKernelToLp y),
    integral_inner_pairedBaseCoupling_fderiv_normalizedVortex hm hσ y.property, sub_self]

/-- **The kernel component of the defect of the moving normalized vortices vanishes exactly when
`∂bar σ = 0`.** For `m ≥ 1` and `σ : ℂ → ℂᵐ` real differentiable at `w`, the `L²`-orthogonal
projection of the base coupling `∂_s Φ + J ∂_t Φ` of `Φ (w', z) = y_{σ w'} (z)` onto the weak `L²`
kernel of the gauge-fixed operator at `y_{σ w}` vanishes if and only if `∂_s σ + i ∂_t σ = 0` at
`w`. -/
theorem starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) = 0 ↔
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0 := by
  rw [starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    map_eq_zero_iff _ (Vortex.gaugeFixedKernelToLp_injective _), LinearEquiv.map_eq_zero_iff]

/-- **The divisor coordinates of the defect of the moving normalized vortices are
`∂_s σ + i ∂_t σ`.** For `m ≥ 1` and `σ : ℂ → ℂᵐ` real differentiable at `w`, the orthogonal left
inverse of the kernel frame at `y_{σ w}` (`TauCeti.Vortex.normalizedVortexKernelFrame`) sends the
base coupling `P = ∂_s Φ + J ∂_t Φ` of the family `Φ (w', z) = y_{σ w'} (z)` to
`∂_s σ + i ∂_t σ` at `w`: the slow component of the defect, read in divisor coordinates, is twice
`∂bar σ`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_pairedBaseCoupling_fderiv_normalizedVortex
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) =
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I := by
  rw [← Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_starProjection,
    starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    ← Vortex.normalizedVortexKernelFrame_apply,
    Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_apply]

end KernelComponent

end TauCeti.SeibergWitten
