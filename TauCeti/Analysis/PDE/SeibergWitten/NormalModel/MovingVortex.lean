/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Expansion
public import TauCeti.Analysis.PDE.Vortex.Divisor.Velocity
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
import TauCeti.Analysis.Calculus.FDeriv.Prod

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
`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_and_add_hodgeStar_eq_iff`). So if
the slice `x` is a vortex at `z(y)`, the moving family solves the flat equations at `y` exactly
when `P` vanishes
(`flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero`): the whole defect of a
moving family of plane vortices lies in the paired rows.

**The normalized vortex family.** Let `y_c` be the normalized plane vortex with divisor coordinates
`c ∈ ℂᵐ` (`TauCeti.Vortex.normalizedVortex`), and let `σ : ℂ → ℂᵐ` describe a moving divisor. For
the family `Φ (w, z) = y_{σ w} (z)` the velocity of the vortices
(`TauCeti.Vortex.exists_fderiv_normalizedVortex_eq_add_gaugeDirection`) is the kernel field of its
divisor coordinates `E⁻¹ v` (`TauCeti.Vortex.normalizedVortexKernelEquiv`) plus an infinitesimal
gauge transformation `d₀ u`, and `J E⁻¹ v = E⁻¹ (i v)`. Hence

`P = E⁻¹ (∂_s σ + i ∂_t σ) + d₀ u₁ + J d₀ u₂`

for two phases `u₁, u₂ ∈ H^(k+2)` of class `C³`, for any given `k ≥ 3`
(`exists_pairedBaseCoupling_fderiv_normalizedVortex_eq`). So, apart from an infinitesimal gauge
transformation and the rotation by `J` of another, the defect of the moving normalized vortices is
the kernel field with divisor coordinates `∂_s σ + i ∂_t σ = 2 ∂bar σ`, the term behind Taubes's
leading slow equation `∂bar σ = 0` for the divisor of a vortex along a curve. The frozen version,
for kernel-valued variations of one vortex, is
`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_gaugeFixedKernelEquivCoeff_symm`.

**The kernel projection.** The gauge terms are `L²`-orthogonal to the kernel of the gauge-fixed
operator at `y_{σ w}`: `∫ ⟪d₀ u, y⟫ = ∫ u d₀* y = 0` for a kernel element `y`, and the kernel is
preserved by `J`, so `∫ ⟪J d₀ u, y⟫ = -∫ ⟪d₀ u, J y⟫ = 0`
(`TauCeti.Vortex.integral_inner_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel` and its companion
`integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel`).
Hence `P` is square integrable (`memLp_pairedBaseCoupling_fderiv_normalizedVortex`), it pairs with
every kernel element as `E⁻¹ (∂_s σ + i ∂_t σ)` does
(`integral_inner_pairedBaseCoupling_fderiv_normalizedVortex`), and its `L²`-orthogonal projection
onto the weak `L²` kernel at `y_{σ w}` is the class of that kernel field
(`starProjection_pairedBaseCoupling_fderiv_normalizedVortex`). This kernel
component vanishes exactly when `∂bar σ = 0` at the base point
(`starProjection_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff`).

## Main results

* `TauCeti.SeibergWitten.flatDirac_familyNormalModel_eq_add`,
  `TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_zero_one`,
  `TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_zero_two`,
  `TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_zero_three`: the flat equations on a
  moving family are those of its frozen slice plus the base coupling of the paired row.
* `TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero`: the
  base-independent pullback of a plane field solves the flat equations exactly where the field is
  a plane vortex.
* `TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero`:
  a moving family of plane vortices solves the flat equations at a point exactly when
  `∂_s Φ + J ∂_t Φ` vanishes there.
* `TauCeti.SeibergWitten.exists_pairedBaseCoupling_fderiv_normalizedVortex_eq`: for the moving
  normalized vortices, `∂_s Φ + J ∂_t Φ` is the kernel field with divisor coordinates `2 ∂bar σ` up
  to the infinitesimal gauge transformations and their rotations by `J`.
* `TauCeti.SeibergWitten.integral_inner_pairedBaseCoupling_fderiv_normalizedVortex`,
  `TauCeti.SeibergWitten.starProjection_pairedBaseCoupling_fderiv_normalizedVortex`:
  the `L²` projection of `∂_s Φ + J ∂_t Φ` onto the kernel at `y_{σ w}` is the kernel field with
  divisor coordinates `2 ∂bar σ`.
* `starProjection_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff`,
  in the namespace `TauCeti.SeibergWitten`: this projection vanishes exactly when `∂bar σ = 0`.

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
`y_{σ w}` (`TauCeti.Vortex.normalizedVortexKernelEquiv`). For every `k ≥ 3` there are phases
`u₁, u₂ ∈ H^(k+2)` of class `C³` such that, at every point `z` of the normal plane, the base
coupling `pairedBaseCoupling (D_w Φ) = ∂_s Φ + J ∂_t Φ` is

`E⁻¹ (∂_s σ + i ∂_t σ) (z) + d₀ u₁ (z) + J (d₀ u₂ (z))`,

the kernel field with divisor coordinates `2 ∂bar σ` plus an infinitesimal gauge transformation
and the rotation by `J` of another. -/
theorem exists_pairedBaseCoupling_fderiv_normalizedVortex_eq (hm : 0 < m) {k : ℕ} (hk : 3 ≤ k)
    {σ : ℂ → Fin m → ℂ} {w : ℂ} (hσ : DifferentiableAt ℝ σ w) :
    ∃ u₁ ∈ realSobolevFunctions ℂ (k + 2) 2, ∃ u₂ ∈ realSobolevFunctions ℂ (k + 2) 2,
      ContDiff ℝ 3 u₁ ∧ ContDiff ℝ 3 u₂ ∧ ∀ z,
        pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) =
          ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
              (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z +
            Vortex.gaugeDirection (Vortex.normalizedVortex (σ w)) u₁ z +
            Vortex.variationComplexStructure
              (Vortex.gaugeDirection (Vortex.normalizedVortex (σ w)) u₂ z) := by
  -- The velocities of the vortices in the directions `∂_s σ` and `∂_t σ`.
  obtain ⟨u₁, hu₁, hu₁3, h₁⟩ := Vortex.exists_fderiv_normalizedVortex_eq_add_gaugeDirection hm hk
    (σ w) (fderiv ℝ σ w 1)
  obtain ⟨u₂, hu₂, hu₂3, h₂⟩ := Vortex.exists_fderiv_normalizedVortex_eq_add_gaugeDirection hm hk
    (σ w) (fderiv ℝ σ w I)
  refine ⟨u₁, hu₁, u₂, hu₂, hu₁3, hu₂3, fun z ↦ ?_⟩
  have hchain : fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w =
      (fderiv ℝ (fun c ↦ Vortex.normalizedVortex c z) (σ w)).comp (fderiv ℝ σ w) :=
    ((Vortex.differentiableAt_normalizedVortex_apply (σ w) z).hasFDerivAt.comp w
      hσ.hasFDerivAt).fderiv
  rw [pairedBaseCoupling_apply, hchain,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, congrFun h₁ z,
    congrFun h₂ z, map_add, Submodule.coe_add, Vortex.normalizedVortexKernelEquiv_symm_I_smul]
  simp only [Pi.add_apply, Vortex.coe_gaugeFixedKernelAlmostComplexStructure_apply, map_add]
  abel

end NormalizedVortex

/-! ### The kernel projection of the moving normalized vortices -/

section KernelProjection

open _root_.MeasureTheory
open scoped ContDiff

variable {m : ℕ} {σ : ℂ → Fin m → ℂ} {w : ℂ}

/-- The kernel of the gauge-fixed operator at a normalized vortex lies in `H¹`. -/
private theorem mem_sobolevFields_one_of_mem_gaugeFixedKernel_normalizedVortex (hm : 0 < m)
    (c : Fin m → ℂ) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ Vortex.gaugeFixedKernel (Vortex.normalizedVortex c)) :
    y ∈ Vortex.sobolevFields 1 :=
  (Vortex.contDiff_and_mem_sobolevFields_of_mem_gaugeFixedKernel
    (Vortex.contDiff_normalizedVortex c)
    (fun i n ↦ Vortex.exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace
      (Vortex.contDiff_normalizedVortex c).continuous
      (fun k ↦ Vortex.normalizedVortex_mem_framedFieldSpace hm default c k) i n) hy).2 1

/-- An infinitesimal gauge transformation at a normalized vortex, of a phase in `H⁵` of class
`C³`, and its rotation by `J` are square integrable. -/
private theorem memLp_gaugeDirection_normalizedVortex (hm : 0 < m) (c : Fin m → ℂ) {u : ℂ → ℝ}
    (hu : u ∈ realSobolevFunctions ℂ ((3 : ℕ) + 2) 2) (huc : ContDiff ℝ 3 u) :
    MemLp (Vortex.gaugeDirection (Vortex.normalizedVortex c) u) 2 volume ∧
      MemLp (fun z ↦ Vortex.variationComplexStructure
        (Vortex.gaugeDirection (Vortex.normalizedVortex c) u z)) 2 volume := by
  have h := Vortex.gaugeDirection_mem_sobolevFields (by norm_num)
    (Vortex.normalizedVortex_mem_framedFieldSpace hm default c ((3 : ℕ) + 1)) hu
    (huc.of_le (by norm_num))
  exact ⟨Vortex.memLp_of_mem_sobolevFields h,
    Vortex.memLp_of_mem_sobolevFields (Vortex.variationComplexStructure_comp_mem_sobolevFields h)⟩

/-- **The base coupling of the moving normalized vortices is square integrable.** For `m ≥ 1` and
`σ : ℂ → ℂᵐ` real differentiable at `w`, the base coupling `∂_s Φ + J ∂_t Φ` of the family
`Φ (w', z) = y_{σ w'} (z)` over `w` is a square-integrable field on the normal plane. -/
theorem memLp_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) :
    MemLp (fun z ↦ pairedBaseCoupling
      (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w)) 2 volume := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁c, hu₂c, hP⟩ :=
    exists_pairedBaseCoupling_fderiv_normalizedVortex_eq hm (k := 3) le_rfl hσ
  simp_rw [hP]
  exact ((Vortex.memLp_of_mem_gaugeFixedKernel (Subtype.property _)).add
    (memLp_gaugeDirection_normalizedVortex hm (σ w) hu₁ hu₁c).1).add
      (memLp_gaugeDirection_normalizedVortex hm (σ w) hu₂ hu₂c).2

/-- **The base coupling of the moving normalized vortices pairs with the kernel as the kernel field
of `2 ∂bar σ`.** For `m ≥ 1` and `σ : ℂ → ℂᵐ` real differentiable at `w`, let `E` be the divisor
coordinates of the kernel of the gauge-fixed operator at `y_{σ w}`
(`TauCeti.Vortex.normalizedVortexKernelEquiv`). Against every element `y` of that kernel, the base
coupling `P = ∂_s Φ + J ∂_t Φ` of the family `Φ (w', z) = y_{σ w'} (z)` has the same `L²` pairing
as the kernel field `E⁻¹ (∂_s σ + i ∂_t σ)`: the infinitesimal gauge transformation and the
rotation by `J` of another, by which they differ, are `L²`-orthogonal to the kernel. -/
theorem integral_inner_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ Vortex.gaugeFixedKernel (Vortex.normalizedVortex (σ w))) :
    ∫ z, ⟪pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w), y z⟫ =
      ∫ z, ⟪((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z, y z⟫ := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁c, hu₂c, hP⟩ :=
    exists_pairedBaseCoupling_fderiv_normalizedVortex_eq hm (k := 3) le_rfl hσ
  set K : ℂ → EuclideanSpace ℝ (Fin 4) := ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
    (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4))
  have hy₁ := mem_sobolevFields_one_of_mem_gaugeFixedKernel_normalizedVortex hm (σ w) hy
  have hy₂ := Vortex.memLp_of_mem_gaugeFixedKernel hy
  -- The phases lie in `H¹`, and the three summands of the base coupling are square integrable.
  have hu₁' : u₁ ∈ realSobolevFunctions ℂ 1 2 :=
    realSobolevFunctions_mono (by norm_num) (by norm_num) (by norm_num) hu₁
  have hu₂' : u₂ ∈ realSobolevFunctions ℂ 1 2 :=
    realSobolevFunctions_mono (by norm_num) (by norm_num) (by norm_num) hu₂
  have i₁ := (Vortex.memLp_of_mem_gaugeFixedKernel (Subtype.property _) : MemLp K 2 volume)
    |>.integrable_inner (𝕜 := ℝ) hy₂
  have i₂ := (memLp_gaugeDirection_normalizedVortex hm (σ w) hu₁ hu₁c).1.integrable_inner
    (𝕜 := ℝ) hy₂
  have i₃ := (memLp_gaugeDirection_normalizedVortex hm (σ w) hu₂ hu₂c).2.integrable_inner
    (𝕜 := ℝ) hy₂
  simp_rw [hP, inner_add_left]
  rw [integral_add _ i₃, integral_add i₁ i₂,
    Vortex.integral_inner_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel hu₁'
      (hu₁c.of_le (by norm_num)) hy hy₁,
    Vortex.integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel
      hu₂' (hu₂c.of_le (by norm_num)) hy hy₁, add_zero, add_zero]
  exact i₁.add i₂

/-- **The kernel projection of the base coupling of the moving normalized vortices is the kernel
field of `2 ∂bar σ`.** For `m ≥ 1` and `σ : ℂ → ℂᵐ` real differentiable at `w`, the `L²`-orthogonal
projection onto the weak `L²` kernel of the gauge-fixed operator at `y_{σ w}` sends the base
coupling `P = ∂_s Φ + J ∂_t Φ` of the family `Φ (w', z) = y_{σ w'} (z)` to the class of the kernel
field `E⁻¹ (∂_s σ + i ∂_t σ)`, where `E` is the divisor coordinates of the kernel
(`TauCeti.Vortex.normalizedVortexKernelEquiv`). The projection removes the gauge terms of
`exists_pairedBaseCoupling_fderiv_normalizedVortex_eq`; the kernel component of the defect of the
moving vortices is `2 ∂bar σ` in divisor coordinates. -/
theorem starProjection_pairedBaseCoupling_fderiv_normalizedVortex
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) =
      Vortex.gaugeFixedKernelToLp _ ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)) := by
  set x := Vortex.normalizedVortex (σ w)
  have hxc : ContDiff ℝ ∞ x := Vortex.contDiff_normalizedVortex (σ w)
  have hP := memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ
  set K := (Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
    (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Vortex.gaugeFixedKernelToLp_mem_weakGaugeFixedKernel hxc.continuous K) fun v hv ↦ ?_
  -- The weak kernel consists of the classes of the classical kernel elements.
  rw [← Vortex.range_gaugeFixedKernelToLp hxc fun i n _ ↦
    Vortex.exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace hxc.continuous
      (fun k ↦ Vortex.normalizedVortex_mem_framedFieldSpace hm default (σ w) k) i n] at hv
  obtain ⟨y, rfl⟩ := hv
  -- Pairing an `L²` class with the class of `y` integrates its representative against `y`.
  have hpair (F : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ))
      {f : ℂ → EuclideanSpace ℝ (Fin 4)} (hF : F =ᵐ[volume] f) :
      ⟪F, Vortex.gaugeFixedKernelToLp x y⟫ =
        ∫ z, ⟪f z, (y : ℂ → EuclideanSpace ℝ (Fin 4)) z⟫ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hF.mp ((Vortex.coeFn_gaugeFixedKernelToLp y).mono
      fun z h₁ h₂ ↦ by simp only [h₁, h₂]))
  rw [inner_sub_left, hpair _ hP.coeFn_toLp, hpair _ (Vortex.coeFn_gaugeFixedKernelToLp K),
    integral_inner_pairedBaseCoupling_fderiv_normalizedVortex hm hσ y.property, sub_self]

/-- **The kernel component of the defect of the moving normalized vortices vanishes exactly when
`∂bar σ = 0`.** For `m ≥ 1` and `σ : ℂ → ℂᵐ` real differentiable at `w`, the `L²`-orthogonal
projection of the base coupling `∂_s Φ + J ∂_t Φ` of `Φ (w', z) = y_{σ w'} (z)` onto the weak `L²`
kernel of the gauge-fixed operator at `y_{σ w}` vanishes if and only if `∂_s σ + i ∂_t σ = 0` at
`w`. -/
theorem starProjection_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) = 0 ↔
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0 := by
  rw [starProjection_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    map_eq_zero_iff _ (Vortex.gaugeFixedKernelToLp_injective _), LinearEquiv.map_eq_zero_iff]

end KernelProjection

end TauCeti.SeibergWitten
