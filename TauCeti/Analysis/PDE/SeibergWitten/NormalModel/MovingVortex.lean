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
import TauCeti.Analysis.PDE.Vortex.FramedGauge.GaugeLaplacian
import TauCeti.Analysis.PDE.Vortex.Kernel.Coboundary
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

**A paired connection.** The same holds with a paired family `Η` added to the variation, as long as
the section `α_Η` of `Η` vanishes at `(w₀, z(y))`: then the spinor of the variation still vanishes
at `y`, so the flat equations still have no quadratic remainder there, and the rows of the variation
are `P = L_x* Η (w₀, ·) + pairedBaseCoupling (D_w Φ)` and `N = normalBaseCoupling (D_w Η)`. The
Dirac operator gains `2 (N₂ + i N₃) c(e₂) u₀`
(`flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero`), and the curvature side pairs with
`e₀ ∧ e₁` as that of the frozen slice plus `N₁`
(`inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero` and its companions). So
if the slice `x` is a vortex at `z(y)`, the pullback solves the flat equations at `y` exactly when
`P` and `N₁, N₂, N₃` vanish
(`flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero`).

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
`L²`-orthogonal to the kernel of `L_{y_{σ w}}`. The projection theorem
`TauCeti.Vortex.starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add`
therefore gives the weak kernel projection of `P` as `E⁻¹ (2 ∂bar σ)`
(`starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex`).
This is also the projection onto the image of the classical kernel
(`starProjection_pairedBaseCoupling_fderiv_normalizedVortex`), since the two subspaces coincide.
Pairing `P` with any kernel field gives the same integral as pairing `E⁻¹ (2 ∂bar σ)`
with that field (`integral_inner_pairedBaseCoupling_fderiv_normalizedVortex`). Thus `P`
is orthogonal to the kernel exactly when `∂bar σ = 0`
(`forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff`).
In divisor coordinates, read by the orthogonal left inverse of the kernel frame
(`TauCeti.Vortex.normalizedVortexKernelFrame`), the defect is `∂_s σ + i ∂_t σ` itself
(`orthogonalLeftInverse_normalizedVortexKernelFrame_pairedBaseCoupling_fderiv_normalizedVortex`).

**The gauge-velocity correction.** The gauge part of the defect is removed by a paired connection
along the base. On the connection components, `L_x*` acts as the formal adjoint `d₀` of the
gauge-fixing row `d₀*`, so for the paired family

`Η (w, z) = (-u_{σ w}(∂_s σ)(z), u_{σ w}(∂_t σ)(z), 0, 0)`,

the connection `-(u(∂_s σ) e⁰ + u(∂_t σ) e¹)` along the base with no section
(`gaugeVelocityCorrection`), `L_x* Η (w, ·) = -(d₀ u(∂_s σ) + J d₀ u(∂_t σ))`
(`gaugeFixedAdjoint_gaugeVelocityCorrection`). Since the gauge velocity is jointly smooth in the
divisor, the direction and the point, the correction of a `C^(n+1)` divisor is `Cⁿ` in `(w, z)`
(`contDiff_gaugeVelocityCorrection`). Hence the paired row of the variation with this
paired family is exactly the kernel field `E⁻¹ (2 ∂bar σ)`
(`gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling`): `Η` solves the leading fast
equation `L_x* Η = -(1 - Π) P`, `Π` the `L²` projection onto the kernel of `L_x`. The same holds
at `z` for a paired family agreeing with the correction near `z`
(`gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection`). Along the
moving normalized vortices with a paired family `Η` whose slice over `w(y)` agrees with the
correction near `z(y)`, the flat
Dirac operator at `y` is `2 (K₂ + i K₃) c(e₀) u₀ + 2 (N₂ + i N₃) c(e₂) u₀` and the curvature side
minus `ω / 8` pairs with `e₀ ∧ e₁`, `e₀ ∧ e₂`, `e₀ ∧ e₃` to `N₁`, `-K₀`, `-K₁`, where
`K = E⁻¹ (2 ∂bar σ)` at `z(y)` and `N = normalBaseCoupling (D_w Η)`
(`flatDirac_familyNormalModel_normalizedVortex_eq`,
`inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_one` and its
companions). So the corrected family solves the flat equations at `y` exactly when `K` and
`N₁, N₂, N₃` vanish there
(`flatDirac_eq_zero_and_flatCurvature_eq_iff_of_eventuallyEq_gaugeVelocityCorrection`). When
`∂bar σ = 0` at `w(y)` only `N` remains
(`flatDirac_eq_zero_and_flatCurvature_eq_iff_of_dbar_eq_zero`): it involves the base derivative of
the correction, which is of second order in the derivatives of `σ`, while the gauge part of the
uncorrected defect is of first order. The statements only ask that `Η` be differentiable at the
point and agree with the correction over `w(y)` near `z(y)`, so they apply to versions of the
correction cut off in the normal direction as well.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace Topology

section FlatEquations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### Subtracting the frozen slice -/

section Slice

variable {Φ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {y : V}

/-- The family minus its slice over a base point, made constant along the base, is differentiable
where the family is. -/
private theorem differentiableAt_sub_comp_snd
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    DifferentiableAt ℝ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd)
      (baseCoord e y, normalCoord e y) :=
  hΦ.sub (differentiableAt_comp_snd_iff.2 hΦ.hasFDerivAt_slice_snd.differentiableAt)

/-- The connection of a family is the base-independent connection of its slice over a base point
plus the connection of the family minus that slice, with the same paired family. -/
private theorem familyNormalModelConnection_eq_add (w₀ : ℂ) :
    familyNormalModelConnection e Φ Η =
      normalModelConnection e (fun z ↦ Φ (w₀, z)) 0 +
        familyNormalModelConnection e (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd) Η := by
  rw [← familyNormalModelConnection_comp_snd, ← familyNormalModelConnection_add, Pi.zero_comp,
    zero_add, add_sub_cancel]

/-- The slice over a base point of the family minus that slice vanishes. -/
private theorem slice_sub_comp_snd_eq_zero (w₀ : ℂ) :
    (fun z ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w₀, z)) =
      0 := by
  funext z
  simp

/-- The base derivative of the family minus its slice over a base point is that of the family. -/
private theorem fderiv_sub_comp_snd (w₀ z₀ : ℂ) :
    fderiv ℝ (fun w ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd :
      ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w, z₀)) w₀ =
      fderiv ℝ (fun w ↦ Φ (w, z₀)) w₀ := by
  simp only [Pi.sub_apply, Function.comp_apply]
  exact fderiv_sub_const _

/-- Over the base point `w₀`, the normal row of the normal model at the slice `Φ (w₀, ·)`, on the
family minus that slice, is the base coupling of the paired family. -/
private theorem normalRow_sub_comp_snd (w₀ z₀ : ℂ) :
    Vortex.gaugeFixedOperator (fun z ↦ Φ (w₀, z))
        (fun z ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w₀, z))
        z₀ +
      normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, z₀)) w₀) =
      normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, z₀)) w₀) := by
  rw [slice_sub_comp_snd_eq_zero, Vortex.gaugeFixedOperator_zero, Pi.zero_apply, zero_add]

variable [Fact (finrank ℝ V = 4)]

/-- The spinor of a family is the base-independent spinor of its slice over a base point plus the
spinor of the family minus that slice, with the same paired family. -/
private theorem familyNormalModelSpinor_eq_add (u₀ : positiveHalfSpinors o ρ) (w₀ : ℂ) :
    familyNormalModelSpinor e u₀ Φ Η =
      normalModelSpinor e u₀ (fun z ↦ Φ (w₀, z)) 0 +
        familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd) Η := by
  rw [← familyNormalModelSpinor_comp_snd, ← familyNormalModelSpinor_add, Pi.zero_comp, zero_add,
    add_sub_cancel]

/-- The spinor of the family minus its slice over the base point of `y`, with a paired family
whose section vanishes at the coordinates of `y`, vanishes at `y`. -/
private theorem familyNormalModelSpinor_sub_comp_snd_apply (u₀ : positiveHalfSpinors o ρ)
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) Η y = 0 := by
  rw [familyNormalModelSpinor_apply, slice_sub_comp_snd_eq_zero, hα]
  simp [Vortex.sectionValue_apply]

end Slice

section MovingFamily

variable [Fact (finrank ℝ V = 4)] {Φ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {y : V}

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)

/-! ### The frozen slice -/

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

/-! ### The Dirac defect -/

include hQ h₀ h₂ hu₀ in
/-- **The Dirac operator along a moving family with a paired connection.** Let `Φ` be a family of
plane fields over the base and `Η` a paired family, both differentiable at the coordinates
`(w(y), z(y))` of `y`, the section `α_Η` of `Η` vanishing there, and let `x = Φ (w(y), ·)` be the
slice of `Φ` over the base point of `y`. The flat Dirac operator of the pullback of `(Φ, Η)` at `y`
is that of the base-independent pullback of `x`, plus
`2 (P₂ + i P₃) c(e₀) u₀ + 2 (N₂ + i N₃) c(e₂) u₀`,
where, at `(w(y), z(y))`, `P = L_x* Η (w(y), ·) + pairedBaseCoupling (D_w Φ)` is the paired row and
`N = normalBaseCoupling (D_w Η)` the normal row of the variation. Since the spinor of the variation
vanishes at `y`, the flat equations have no quadratic remainder there. -/
theorem flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    flatDirac ρ (familyNormalModelConnection e Φ Η)
        (fun y' ↦ (familyNormalModelSpinor e u₀ Φ Η y' : W)) y =
      flatDirac ρ (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (fun y' ↦ (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0 y' : W)) y +
        (2 * (((Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z))
              (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) +
            pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2 :
              ℂ) +
          (Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z))
              (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) +
            pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 3 *
              I)) • ρ (ι Q (e 0)) u₀ +
        (2 * ((normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 :
              ℂ) +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 *
            I)) • ρ (ι Q (e 2)) u₀ := by
  have hΞ := differentiableAt_sub_comp_snd hΦ
  rw [familyNormalModelConnection_eq_add (baseCoord e y),
    familyNormalModelSpinor_eq_add u₀ (baseCoord e y),
    flatDirac_add_eq_add_flatDeformationDirac_add e
      (differentiableAt_normalModelSpinor hΦ.hasFDerivAt_slice_snd.differentiableAt
        (differentiableAt_zero _))
      (differentiableAt_familyNormalModelSpinor u₀ hΞ hΗ),
    familyNormalModelSpinor_sub_comp_snd_apply u₀ hα,
    flatDeformationDirac_familyNormalModel hQ h₀ h₂ hu₀ _ hΞ hΗ, normalRow_sub_comp_snd,
    fderiv_sub_comp_snd]
  simp [flatDirac_eq_sum ρ e, covariantDeriv_apply, add_assoc]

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
  rw [flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero hQ h₀ h₂ hu₀ hΦ
    (differentiableAt_zero _) (Vortex.sectionValue_zero _)]
  simp

/-! ### The curvature defect -/

/-- The flat curvature side on a family is that of the base-independent pullback of its slice
over the base point of `y`, plus the curvature row of the family minus that slice, when the section
of the paired family vanishes at the coordinates of `y`. -/
private theorem flatCurvature_familyNormalModel_eq_add
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η) (familyNormalModelSpinor e u₀ Φ Η)
        y =
      flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y +
        flatDeformationCurvature o ρ hkl
          (familyNormalModelConnection e (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) Η)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0)
          (familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) Η) y := by
  rw [familyNormalModelConnection_eq_add (baseCoord e y),
    familyNormalModelSpinor_eq_add u₀ (baseCoord e y),
    flatCurvature_add hkl
      (differentiableAt_normalModelConnection hΦ.hasFDerivAt_slice_snd.differentiableAt
        (differentiableAt_zero _))
      (differentiableAt_familyNormalModelConnection (differentiableAt_sub_comp_snd hΦ) hΗ),
    familyNormalModelSpinor_sub_comp_snd_apply u₀ hα, quadraticTwoForm_zero]
  simp

include hQ hkl he h₀ h₂ hρ hu₀

/-- **The flat curvature along a moving family with a paired connection, along `e₀ ∧ e₁`.** For a
family `Φ` of plane fields and a paired family `Η`, both differentiable at the coordinates of `y`,
the section `α_Η` of `Η` vanishing there, the curvature side of the flat limiting equations on the
pullback of `(Φ, Η)` pairs with `e₀ ∧ e₁` at `y` as that on the base-independent pullback of the
slice `Φ (w(y), ·)`, plus the component `N₁ = ∂_s Η₁ + ∂_t Η₀` of the base coupling
`N = normalBaseCoupling (D_w Η)`. -/
theorem inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
        (familyNormalModelSpinor e u₀ Φ Η) y, ιMulti ℝ 2 ![e 0, e 1]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 1]⟫ +
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ hΗ hα, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_one hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) hΗ,
    normalRow_sub_comp_snd]

/-- **The flat curvature along a moving family with a paired connection, along `e₀ ∧ e₂`.** For a
family `Φ` of plane fields and a paired family `Η`, both differentiable at the coordinates of `y`,
the section `α_Η` of `Η` vanishing there, the curvature side of the flat limiting equations on the
pullback of `(Φ, Η)` pairs with `e₀ ∧ e₂` at `y` as that on the base-independent pullback of the
slice `x = Φ (w(y), ·)`, minus the component `P₀` of the paired row
`P = L_x* Η (w(y), ·) + pairedBaseCoupling (D_w Φ)`. -/
theorem inner_flatCurvature_familyNormalModel_zero_two_of_sectionValue_eq_zero (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
        (familyNormalModelSpinor e u₀ Φ Η) y, ιMulti ℝ 2 ![e 0, e 2]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 2]⟫ -
        (Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z)) (fun z ↦ Η (baseCoord e y, z))
            (normalCoord e y) +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 0 := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ hΗ hα, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_two hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) hΗ,
    fderiv_sub_comp_snd, sub_eq_add_neg]

/-- **The flat curvature along a moving family with a paired connection, along `e₀ ∧ e₃`.** For a
family `Φ` of plane fields and a paired family `Η`, both differentiable at the coordinates of `y`,
the section `α_Η` of `Η` vanishing there, the curvature side of the flat limiting equations on the
pullback of `(Φ, Η)` pairs with `e₀ ∧ e₃` at `y` as that on the base-independent pullback of the
slice `x = Φ (w(y), ·)`, minus the component `P₁` of the paired row
`P = L_x* Η (w(y), ·) + pairedBaseCoupling (D_w Φ)`. -/
theorem inner_flatCurvature_familyNormalModel_zero_three_of_sectionValue_eq_zero (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
        (familyNormalModelSpinor e u₀ Φ Η) y, ιMulti ℝ 2 ![e 0, e 3]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 3]⟫ -
        (Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z)) (fun z ↦ Η (baseCoord e y, z))
            (normalCoord e y) +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 1 := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ hΗ hα, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_three hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) hΗ,
    fderiv_sub_comp_snd, sub_eq_add_neg]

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
  rw [inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
    hu₀ hu₀₁ hΦ (differentiableAt_zero _) (Vortex.sectionValue_zero _)]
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
  rw [inner_flatCurvature_familyNormalModel_zero_two_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
    hu₀ hu₀₁ hΦ (differentiableAt_zero _) (Vortex.sectionValue_zero _)]
  simp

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
  rw [inner_flatCurvature_familyNormalModel_zero_three_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
    hu₀ hu₀₁ hΦ (differentiableAt_zero _) (Vortex.sectionValue_zero _)]
  simp

/-! ### Vanishing of the moving defect -/

/-- **A moving family of plane vortices with a paired connection solves the flat equations exactly
where its rows vanish.** Let `Φ` be a family of plane fields over the base and `Η` a paired family,
both differentiable at the coordinates `(w(y), z(y))` of `y`, the section `α_Η` of `Η` vanishing
there, and let the slice `x = Φ (w(y), ·)` solve the plane vortex equations
`∂bar_a α = 0`, `*iF_a = (1 - |α|²) / 8` at `z(y)`. Then the pullback of `(Φ, Η)` solves the flat
limiting equations `D_b ψ = 0`, `F + ⋆F + q(ψ) / 2 = ω / 8` at `y` exactly when, at
`(w(y), z(y))`, the paired row `P = L_x* Η (w(y), ·) + pairedBaseCoupling (D_w Φ)` vanishes and so
do the last three components of the normal row `N = normalBaseCoupling (D_w Η)`. -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0)
    (hx : Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y) = 0) :
    (flatDirac ρ (familyNormalModelConnection e Φ Η)
          (fun y' ↦ (familyNormalModelSpinor e u₀ Φ Η y' : W)) y = 0 ∧
        flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
          (familyNormalModelSpinor e u₀ Φ Η) y = (8⁻¹ : ℝ) • J.kahlerForm) ↔
      Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z)) (fun z ↦ Η (baseCoord e y, z))
          (normalCoord e y) +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 = 0 := by
  set P := Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z)) (fun z ↦ Η (baseCoord e y, z))
      (normalCoord e y) +
    pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))
  set N := normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y))
  obtain ⟨hfD, hfC⟩ := (flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero hQ hkl he h₀
    h₂ hρ hu₀ hW hu₀₁ hΦ.hasFDerivAt_slice_snd.differentiableAt).2 hx
  have hu₀' : (u₀ : W) ≠ 0 := by
    rw [Ne, ZeroMemClass.coe_eq_zero, ← norm_eq_zero, hu₀₁]
    exact one_ne_zero
  -- The Dirac defect `A c(e₀) u₀ + B c(e₂) u₀` vanishes exactly when `A` and `B` do.
  have hD (A B : ℂ) : A • ρ (ι Q (e 0)) u₀ + B • ρ (ι Q (e 2)) u₀ = 0 ↔ A = 0 ∧ B = 0 := by
    have h := sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self hQ h₀ h₂
      hu₀ ![A, 0, B, 0]
    simpa [Fin.sum_univ_four, hu₀'] using h
  have hC (a b : ℝ) : (2 * ((a : ℂ) + b * I) = 0) ↔ a = 0 ∧ b = 0 := by
    simp [Complex.ext_iff]
  -- The curvature defect is self-dual, with pairings `N₁`, `-P₀` and `-P₁`.
  have hF : flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
      (familyNormalModelSpinor e u₀ Φ Η) y = (8⁻¹ : ℝ) • J.kahlerForm ↔
        N 1 = 0 ∧ P 0 = 0 ∧ P 1 = 0 := by
    rw [← hfC, ← sub_eq_zero, o.eq_zero_iff_of_hodgeStar_eq_self hkl he
        (by rw [map_sub, hodgeStar_flatCurvature, hodgeStar_flatCurvature]),
      inner_sub_left, inner_sub_left, inner_sub_left,
      inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
        hu₀ hu₀₁ hΦ hΗ hα,
      inner_flatCurvature_familyNormalModel_zero_two_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
        hu₀ hu₀₁ hΦ hΗ hα,
      inner_flatCurvature_familyNormalModel_zero_three_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
        hu₀ hu₀₁ hΦ hΗ hα,
      add_sub_cancel_left, sub_sub_cancel_left, sub_sub_cancel_left, neg_eq_zero, neg_eq_zero]
  have hvec : P = 0 ↔ P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 ∧ P 3 = 0 := by
    simp [PiLp.ext_iff, Fin.forall_fin_succ]
  rw [flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero hQ h₀ h₂ hu₀ hΦ hΗ hα, hfD,
    zero_add, hD, hC, hC, hF, hvec]
  tauto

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
  rw [flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀ hW
    hu₀₁ hΦ (differentiableAt_zero _) (Vortex.sectionValue_zero _) hx]
  simp [← Pi.zero_def, Vortex.gaugeFixedAdjoint_zero]

end MovingFamily

end FlatEquations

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

/-! ### The kernel component of the defect -/

section KernelComponent

open _root_.MeasureTheory

variable {σ : ℂ → Fin m → ℂ} {w : ℂ}

/-- The defect `∂_s Φ + J ∂_t Φ` of the moving normalized vortices `Φ (w', z) = y_{σ w'} (z)` at
`w` is square integrable over the normal plane. -/
theorem memLp_pairedBaseCoupling_fderiv_normalizedVortex
    (hσ : DifferentiableAt ℝ σ w) :
    MemLp (fun z ↦ pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w))
      2 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [show σ = fun _ ↦ 0 from Subsingleton.elim _ _]
    simp
  simp_rw [pairedBaseCoupling_fderiv_normalizedVortex_eq hm hσ]
  refine Vortex.memLp_add_gaugeDirection_add ?_
    (Vortex.memLp_of_mem_gaugeFixedKernel (Subtype.prop _))
    (Vortex.gaugeVelocity_mem_realSobolevFunctions hm _ _ _)
    ((Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp))
    (Vortex.gaugeVelocity_mem_realSobolevFunctions hm _ _ _)
    ((Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp))
  simpa [Measure.restrict_coe_opens_top] using Vortex.memLp_normalizedVortex hm (σ w)

/-- **The projection of the defect of the moving normalized vortices onto the weak kernel.** For
`m ≥ 1` and `σ : ℂ → ℂᵐ` real differentiable at `w`, the `L²`-orthogonal projection onto the weak
`L²` kernel of the gauge-fixed operator at `y_{σ w}` sends the base coupling
`P = ∂_s Φ + J ∂_t Φ` of the family `Φ (w', z) = y_{σ w'} (z)` to the class of the kernel field
`E⁻¹ (∂_s σ + i ∂_t σ)`, where `E` is the divisor coordinates of the kernel
(`TauCeti.Vortex.normalizedVortexKernelEquiv`). -/
theorem starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hσ).toLp _) =
      Vortex.gaugeFixedKernelToLp _ ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)) := by
  have h := Vortex.starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add
    (Vortex.contDiff_normalizedVortex (σ w))
    (Vortex.exists_bound_iteratedFDeriv_normalizedVortex hm (σ w))
    ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
      (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)).property
    (Vortex.gaugeVelocity_mem_realSobolevFunctions hm (σ w) (fderiv ℝ σ w 1) _)
    ((Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp))
    (Vortex.gaugeVelocity_mem_realSobolevFunctions hm (σ w) (fderiv ℝ σ w I) _)
    ((Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp))
  refine Eq.trans ?_ h
  apply congrArg
  exact MemLp.toLp_congr _ _ (.of_forall (pairedBaseCoupling_fderiv_normalizedVortex_eq hm hσ))

/-- **The kernel component of the defect of the moving normalized vortices vanishes exactly when
`∂bar σ = 0`.** For `σ : ℂ → ℂᵐ` real differentiable at `w`, the `L²`-orthogonal
projection of the base coupling `∂_s Φ + J ∂_t Φ` of `Φ (w', z) = y_{σ w'} (z)` onto the weak `L²`
kernel of the gauge-fixed operator at `y_{σ w}` vanishes if and only if `∂_s σ + i ∂_t σ = 0` at
`w`. -/
theorem starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff
    (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hσ).toLp _) = 0 ↔
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have hσ₀ : σ = fun _ ↦ 0 := Subsingleton.elim _ _
    subst σ
    simp [← Pi.zero_def, MemLp.toLp_zero]
  rw [starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    map_eq_zero_iff _ (Vortex.gaugeFixedKernelToLp_injective _), LinearEquiv.map_eq_zero_iff]

/-- **The `L²` projection of the defect of the moving normalized vortices onto the kernel.** For
`m ≥ 1` let `σ : ℂ → ℂᵐ` be real differentiable at `w`, and let `P = ∂_s Φ + J ∂_t Φ` be the base
coupling of the family `Φ (w', z) = y_{σ w'} (z)` of normalized plane vortices at `w`. The
`L²`-orthogonal projection of `P` onto the kernel of `L_{y_{σ w}}` is the kernel field with divisor
coordinates `∂_s σ + i ∂_t σ = 2 ∂bar σ`, the leading term of Taubes's slow equation for the
divisor of a vortex along a curve. -/
theorem starProjection_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) :
    letI := (Vortex.normalizedVortexKernelEquiv hm (σ w)).symm.finiteDimensional
    (LinearMap.range (Vortex.gaugeFixedKernelToLp (Vortex.normalizedVortex (σ w)))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hσ).toLp _) =
      Vortex.gaugeFixedKernelToLp _ ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)) := by
  simp only [Vortex.range_gaugeFixedKernelToLp (Vortex.contDiff_normalizedVortex (σ w))
    fun i n _ ↦ Vortex.exists_bound_iteratedFDeriv_normalizedVortex hm (σ w) i n]
  exact starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ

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
  have h := Submodule.starProjection_inner_eq_zero
    ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hσ).toLp _)
    (Vortex.gaugeFixedKernelToLp _ ⟨κ, hκ⟩)
    (Vortex.gaugeFixedKernelToLp_mem_weakGaugeFixedKernel
      (Vortex.contDiff_normalizedVortex (σ w)).continuous _)
  rw [starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    inner_sub_left, sub_eq_zero, Vortex.gaugeFixedKernelToLp_apply
      ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm _),
    L2.toLp_inner_of_ae_eq _ (Vortex.coeFn_gaugeFixedKernelToLp ⟨κ, hκ⟩),
    L2.toLp_inner_of_ae_eq _ (Vortex.coeFn_gaugeFixedKernelToLp ⟨κ, hκ⟩)] at h
  exact h

/-- **The defect of the moving normalized vortices is orthogonal to the kernel exactly where
`∂bar σ = 0`.** Let `σ : ℂ → ℂᵐ` be real differentiable at `w`. The defect `∂_s Φ + J ∂_t Φ` of the
family `Φ (w', z) = y_{σ w'} (z)` of normalized plane vortices at `w` is `L²`-orthogonal to the
kernel of `L_{y_{σ w}}` exactly when `σ` satisfies the Cauchy–Riemann equation
`∂_s σ + i ∂_t σ = 0` at `w`. -/
theorem forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff
    (hσ : DifferentiableAt ℝ σ w) :
    (∀ κ ∈ Vortex.gaugeFixedKernel (Vortex.normalizedVortex (σ w)),
      ∫ z, ⟪pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w), κ z⟫ =
        0) ↔
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [show σ = fun _ ↦ 0 from Subsingleton.elim _ _]
    simp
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

/-- **The divisor coordinates of the defect of the moving normalized vortices are
`∂_s σ + i ∂_t σ`.** For `m ≥ 1` and `σ : ℂ → ℂᵐ` real differentiable at `w`, the orthogonal left
inverse of the kernel frame at `y_{σ w}` (`TauCeti.Vortex.normalizedVortexKernelFrame`) sends the
base coupling `P = ∂_s Φ + J ∂_t Φ` of the family `Φ (w', z) = y_{σ w'} (z)` to
`∂_s σ + i ∂_t σ` at `w`: the slow component of the defect, read in divisor coordinates, is twice
`∂bar σ`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_pairedBaseCoupling_fderiv_normalizedVortex
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hσ).toLp _) =
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I := by
  rw [← Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_starProjection,
    starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    ← Vortex.normalizedVortexKernelFrame_apply,
    Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_apply]

end KernelComponent

end NormalizedVortex

/-! ### The gauge-velocity correction -/

section GaugeVelocityCorrection

variable {m : ℕ}

/-- **The gauge-velocity correction of the moving normalized vortices.** For `m ≥ 1` and a moving
divisor `σ : ℂ → ℂᵐ`, the paired family `(w, z) ↦ (-u(∂_s σ)(z), u(∂_t σ)(z), 0, 0)`, where
`u = u_{σ w}` is the gauge velocity at the normalized vortex `y_{σ w}`
(`TauCeti.Vortex.gaugeVelocity`) and `w = s + i t`. In the normal model it is the connection
`-(u(∂_s σ) e⁰ + u(∂_t σ) e¹)` along the base, with no section. Added to the paired family of the
moving normalized vortices `Φ (w, z) = y_{σ w} (z)`, it cancels the gauge part of their defect,
leaving the kernel field with divisor coordinates `2 ∂bar σ`
(`gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling`). -/
def gaugeVelocityCorrection (hm : 0 < m) (σ : ℂ → Fin m → ℂ) (p : ℂ × ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-Vortex.gaugeVelocity hm (σ p.1) (fderiv ℝ σ p.1 1) p.2,
    Vortex.gaugeVelocity hm (σ p.1) (fderiv ℝ σ p.1 I) p.2, 0, 0]

variable (hm : 0 < m) (σ : ℂ → Fin m → ℂ)

@[simp]
theorem gaugeVelocityCorrection_apply_zero (p : ℂ × ℂ) :
    gaugeVelocityCorrection hm σ p 0 = -Vortex.gaugeVelocity hm (σ p.1) (fderiv ℝ σ p.1 1) p.2 :=
  (rfl)

@[simp]
theorem gaugeVelocityCorrection_apply_one (p : ℂ × ℂ) :
    gaugeVelocityCorrection hm σ p 1 = Vortex.gaugeVelocity hm (σ p.1) (fderiv ℝ σ p.1 I) p.2 :=
  (rfl)

@[simp]
theorem gaugeVelocityCorrection_apply_two (p : ℂ × ℂ) : gaugeVelocityCorrection hm σ p 2 = 0 :=
  (rfl)

@[simp]
theorem gaugeVelocityCorrection_apply_three (p : ℂ × ℂ) : gaugeVelocityCorrection hm σ p 3 = 0 :=
  (rfl)

/-- The gauge-velocity correction carries no section: `α = 2 (Η₂ + i Η₃) = 0`. -/
@[simp]
theorem sectionValue_gaugeVelocityCorrection (w z : ℂ) :
    Vortex.sectionValue (fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) z = 0 := by
  simp [Vortex.sectionValue_apply]

/-- **The gauge-velocity correction of a dilated divisor.** The correction of the divisor
`w ↦ σ (h w)` over `w` is `h` times that of `σ` over `h w`, since the gauge velocity is linear in
the velocity of the divisor. -/
theorem gaugeVelocityCorrection_comp_smul (h : ℝ) (w z : ℂ) :
    gaugeVelocityCorrection hm (fun w' ↦ σ (h • w')) (w, z) =
      h • gaugeVelocityCorrection hm σ (h • w, z) := by
  have hd (v : ℂ) : fderiv ℝ (fun w' ↦ σ (h • w')) w v = h • fderiv ℝ σ (h • w) v := by
    rw [fderiv_comp_smul, smul_apply]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gaugeVelocityCorrection_apply_zero,
      gaugeVelocityCorrection_apply_one, gaugeVelocityCorrection_apply_two,
      gaugeVelocityCorrection_apply_three, PiLp.smul_apply, hd, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_neg, mul_zero]

/-- **`L_x*` of the gauge-velocity correction.** For every plane field `x`, `L_x*` applied to the
slice over `w` of the gauge-velocity correction is minus `d₀ u(∂_s σ) + J d₀ u(∂_t σ)`, the
infinitesimal gauge transformations at `x` of the gauge velocities `u = u_{σ w}` of `∂_s σ` and
`∂_t σ`, the second rotated by the complex structure `J` of variations: on the connection slot
adjoint to the gauge-fixing row `d₀*`, `L_x*` acts as `d₀`. -/
theorem gaugeFixedAdjoint_gaugeVelocityCorrection (x : ℂ → EuclideanSpace ℝ (Fin 4)) (w z : ℂ) :
    Vortex.gaugeFixedAdjoint x (fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) z =
      -(Vortex.gaugeDirection x (Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w 1)) z +
        Vortex.variationComplexStructure
          (Vortex.gaugeDirection x (Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w I)) z)) := by
  ext i
  fin_cases i <;> simp <;> ring

variable {σ}

/-- **The gauge-velocity correction is one order less regular than the divisor.** For `m ≥ 1`
and a `C^(n+1)` moving divisor `σ`, the gauge-velocity correction
`(w, z) ↦ (-u_{σ w}(∂_s σ)(z), u_{σ w}(∂_t σ)(z), 0, 0)` is `Cⁿ` jointly in the base and normal
coordinates `(w, z)`. -/
theorem contDiff_gaugeVelocityCorrection {n : ℕ∞} (hσ : ContDiff ℝ (n + 1) σ) :
    ContDiff ℝ n (gaugeVelocityCorrection hm σ) := by
  have hu := (Vortex.contDiff_gaugeVelocity_uncurry hm).of_le (m := n)
    (by exact_mod_cast le_top)
  have hdσ (v : ℂ) : ContDiff ℝ n fun p : ℂ × ℂ ↦ Vortex.gaugeVelocity hm (σ p.1)
      (fderiv ℝ σ p.1 v) p.2 :=
    hu.comp (((hσ.of_le le_self_add).comp contDiff_fst).prodMk
      ((((hσ.fderiv_right le_rfl).clm_apply contDiff_const).comp contDiff_fst).prodMk
        contDiff_snd))
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · simpa using (hdσ 1).neg
  · simpa using hdσ I
  · simpa using contDiff_const
  · simpa using contDiff_const

/-- **The gauge-velocity correction cancels the gauge part of the defect of the moving
vortices.** For `m ≥ 1` let `σ : ℂ → ℂᵐ` be real differentiable at `w`, and let
`Φ (w', z) = y_{σ w'} (z)` be the moving normalized vortices. Over `w`, the paired row
`L_x* Η (w, ·) + pairedBaseCoupling (D_w Φ)` of the normal model at `x = y_{σ w}`, on the variation
with paired family the gauge-velocity correction `Η`, is the kernel field
`E⁻¹ (∂_s σ + i ∂_t σ)` with divisor coordinates `2 ∂bar σ`
(`TauCeti.Vortex.normalizedVortexKernelEquiv`): the correction solves the leading fast equation
`L_x* Η (w, ·) = -(1 - Π) (∂_s Φ + J ∂_t Φ)`, `Π` the `L²` projection onto the kernel of `L_x`
(`starProjection_pairedBaseCoupling_fderiv_normalizedVortex`). -/
theorem gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling {w : ℂ}
    (hσ : DifferentiableAt ℝ σ w) (z : ℂ) :
    Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ w))
        (fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) z +
      pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) =
      ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z := by
  rw [gaugeFixedAdjoint_gaugeVelocityCorrection,
    pairedBaseCoupling_fderiv_normalizedVortex_eq hm hσ]
  abel

/-- **A paired family agreeing with the gauge-velocity correction near a point has paired row the
kernel field there.** For `m ≥ 1` let `σ : ℂ → ℂᵐ` be real differentiable at `w`, let
`Φ (w', z) = y_{σ w'} (z)` be the moving normalized vortices, and let `Η` be a paired family whose
slice over `w` agrees near `z` with that of the gauge-velocity correction (for example a cut-off
of the correction). Then at `z` the paired row `L_x* Η (w, ·) + pairedBaseCoupling (D_w Φ)` of the
normal model at `x = y_{σ w}` is the kernel field `E⁻¹ (∂_s σ + i ∂_t σ)`, as for the correction
itself (`gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling`). -/
theorem gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection
    {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {w z : ℂ} (hσ : DifferentiableAt ℝ σ w)
    (hΗσ : (fun z' ↦ Η (w, z')) =ᶠ[𝓝 z] fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) :
    Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ w)) (fun z' ↦ Η (w, z')) z +
      pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) =
      ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z := by
  rw [Vortex.gaugeFixedAdjoint_congr_nhds _ hΗσ]
  exact gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling hm hσ z

/-- A paired family agreeing with the correction on a slice near `z` has zero section there. -/
private theorem sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection
    {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {w z : ℂ}
    (hΗσ : (fun z' ↦ Η (w, z')) =ᶠ[𝓝 z] fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) :
    Vortex.sectionValue (fun z' ↦ Η (w, z')) z = 0 := by
  rw [Vortex.sectionValue_apply, hΗσ.eq_of_nhds]
  simp

end GaugeVelocityCorrection

/-! ### The flat equations along the corrected moving vortices -/

section CorrectedFamily

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {m : ℕ} [Fact (finrank ℝ V = 4)] {σ : ℂ → Fin m → ℂ}
  {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {y : V}

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
  (hm : 0 < m)

include hQ h₀ h₂ hu₀ in
/-- **The Dirac operator along the corrected moving vortices.** For `m ≥ 1` let `σ : ℂ → ℂᵐ` be
real differentiable at the base point `w = w(y)` of `y`, let `Φ (w', z) = y_{σ w'} (z)` be the
moving normalized vortices, and let `Η` be a paired family differentiable at `(w(y), z(y))` whose
slice over `w` agrees near `z(y)` with that of the gauge-velocity correction
(`gaugeVelocityCorrection`). The flat
Dirac operator of the pullback of `(Φ, Η)` at `y` is
`2 (K₂ + i K₃) c(e₀) u₀ + 2 (N₂ + i N₃) c(e₂) u₀`, where `K` is the kernel field
`E⁻¹ (∂_s σ + i ∂_t σ)` at `z(y)` and `N = normalBaseCoupling (D_w Η)` at `(w(y), z(y))`. -/
theorem flatDirac_familyNormalModel_normalizedVortex_eq
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    flatDirac ρ (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
        (fun y' ↦ (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η y' :
          W)) y =
      (2 * ((((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
              (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
                ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) 2 : ℂ) +
          ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
              (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
                ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) 3 * I)) • ρ (ι Q (e 0)) u₀ +
        (2 * ((normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 :
              ℂ) +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 *
            I)) • ρ (ι Q (e 2)) u₀ := by
  rw [flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero hQ h₀ h₂ hu₀
    (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
    (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)]
  dsimp only
  rw [gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection hm hσ hΗσ,
    flatDirac_normalModel_eq hQ h₀ h₂ hu₀
      ((Vortex.contDiff_normalizedVortex _).differentiable (by simp) _),
    Vortex.equation_normalizedVortex hm]
  simp

include hQ hkl he h₀ h₂ hρ hu₀

include hm in
/-- The curvature side of the flat limiting equations on the base-independent pullback of a
normalized vortex is `ω / 8`: the curvature half of
`flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero`, since normalized vortices solve the
vortex equations (`TauCeti.Vortex.equation_normalizedVortex`). -/
private theorem flatCurvature_normalModel_normalizedVortex
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (c : Fin m → ℂ) :
    flatCurvature o ρ hkl (normalModelConnection e (Vortex.normalizedVortex c) 0)
      (normalModelSpinor e u₀ (Vortex.normalizedVortex c) 0) y = (8⁻¹ : ℝ) • J.kahlerForm :=
  ((flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero hQ hkl he h₀ h₂ hρ hu₀ hW hu₀₁
    ((Vortex.contDiff_normalizedVortex _).differentiable (by simp) _)).2
      (Vortex.equation_normalizedVortex hm _ _)).2

/-- **The flat curvature along the corrected moving vortices, along `e₀ ∧ e₁`.** For the moving
normalized vortices `Φ (w', z) = y_{σ w'} (z)` with a paired family `Η`, differentiable at
`(w(y), z(y))`, whose slice over `w = w(y)` agrees near `z(y)` with that of the gauge-velocity
correction, the curvature side of the flat limiting equations on the pullback of `(Φ, Η)` minus
`ω / 8` pairs with `e₀ ∧ e₁` at `y` to the component `N₁` of `N = normalBaseCoupling (D_w Η)`. -/
theorem inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_one
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    ⟪flatCurvature o ρ hkl
        (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
        (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y -
          (8⁻¹ : ℝ) • J.kahlerForm, ιMulti ℝ 2 ![e 0, e 1]⟫ =
      normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 := by
  rw [inner_sub_left,
    inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀
      hu₀₁ (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
      (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)]
  dsimp only
  rw [flatCurvature_normalModel_normalizedVortex hQ hkl he h₀ h₂ hρ hu₀ hm hW hu₀₁]
  abel

/-- **The flat curvature along the corrected moving vortices, along `e₀ ∧ e₂`.** For the moving
normalized vortices `Φ (w', z) = y_{σ w'} (z)` with a paired family `Η`, differentiable at
`(w(y), z(y))`, whose slice over `w = w(y)` agrees near `z(y)` with that of the gauge-velocity
correction, the curvature side of the flat limiting equations on the pullback of `(Φ, Η)` minus
`ω / 8` pairs with `e₀ ∧ e₂` at `y` to minus the component `K₀` of the kernel field
`K = E⁻¹ (∂_s σ + i ∂_t σ)` at `z(y)`. -/
theorem inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_two
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    ⟪flatCurvature o ρ hkl
        (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
        (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y -
          (8⁻¹ : ℝ) • J.kahlerForm, ιMulti ℝ 2 ![e 0, e 2]⟫ =
      -((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
          (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
            ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) 0 := by
  rw [inner_sub_left,
    inner_flatCurvature_familyNormalModel_zero_two_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀
      hu₀₁ (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
      (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)]
  dsimp only
  rw [flatCurvature_normalModel_normalizedVortex hQ hkl he h₀ h₂ hρ hu₀ hm hW hu₀₁,
    gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection hm hσ hΗσ]
  abel

/-- **The flat curvature along the corrected moving vortices, along `e₀ ∧ e₃`.** For the moving
normalized vortices `Φ (w', z) = y_{σ w'} (z)` with a paired family `Η`, differentiable at
`(w(y), z(y))`, whose slice over `w = w(y)` agrees near `z(y)` with that of the gauge-velocity
correction, the curvature side of the flat limiting equations on the pullback of `(Φ, Η)` minus
`ω / 8` pairs with `e₀ ∧ e₃` at `y` to minus the component `K₁` of the kernel field
`K = E⁻¹ (∂_s σ + i ∂_t σ)` at `z(y)`. -/
theorem inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_three
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    ⟪flatCurvature o ρ hkl
        (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
        (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y -
          (8⁻¹ : ℝ) • J.kahlerForm, ιMulti ℝ 2 ![e 0, e 3]⟫ =
      -((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
          (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
            ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) 1 := by
  rw [inner_sub_left,
    inner_flatCurvature_familyNormalModel_zero_three_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀
      hu₀₁ (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
      (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)]
  dsimp only
  rw [flatCurvature_normalModel_normalizedVortex hQ hkl he h₀ h₂ hρ hu₀ hm hW hu₀₁,
    gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection hm hσ hΗσ]
  abel

/-- **The corrected moving vortices solve the flat equations exactly where the slow defect and the
normal base coupling vanish.** For `m ≥ 1` let `σ : ℂ → ℂᵐ` be real differentiable at the base
point `w = w(y)` of `y`, let `Φ (w', z) = y_{σ w'} (z)` be the moving normalized vortices, and let
`Η` be a paired family differentiable at `(w(y), z(y))` whose slice over `w` agrees near `z(y)`
with that of the gauge-velocity correction. The pullback of `(Φ, Η)` solves the flat limiting
equations `D_b ψ = 0`, `F + ⋆F + q(ψ) / 2 = ω / 8` at `y` exactly when the kernel field
`K = E⁻¹ (∂_s σ + i ∂_t σ)` vanishes at `z(y)` and the last three components of
`N = normalBaseCoupling (D_w Η)` vanish at `(w(y), z(y))`. This is
`flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero`, with the paired row
`K` (`gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection`). -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_of_eventuallyEq_gaugeVelocityCorrection
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    (flatDirac ρ (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
          (fun y' ↦ (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η
            y' : W)) y = 0 ∧
        flatCurvature o ρ hkl
          (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
          (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y =
            (8⁻¹ : ℝ) • J.kahlerForm) ↔
      ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
          (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
            ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 = 0 := by
  rw [flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀ hW
    hu₀₁ (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
      (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)
    (Vortex.equation_normalizedVortex hm (σ (baseCoord e y)) _)]
  dsimp only
  rw [gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection hm hσ hΗσ]

/-- **Along a holomorphic divisor, the corrected moving vortices fail the flat equations only
through the base derivative of the correction.** For `m ≥ 1` let `σ : ℂ → ℂᵐ` be real
differentiable at the base point `w = w(y)` of `y` with `∂_s σ + i ∂_t σ = 0` there, let
`Φ (w', z) = y_{σ w'} (z)` be the moving normalized vortices, and let `Η` be a paired family
differentiable at `(w(y), z(y))` whose slice over `w` agrees near `z(y)` with that of the
gauge-velocity correction. The pullback of `(Φ, Η)` solves the flat limiting equations at `y`
exactly when the last three components of `N = normalBaseCoupling (D_w Η)` vanish at
`(w(y), z(y))`. Without the correction,
the defect of the moving vortices also contains the gauge part
`d₀ u(∂_s σ) + J d₀ u(∂_t σ)`, which is first order in the derivative of `σ`
(`pairedBaseCoupling_fderiv_normalizedVortex_eq`). -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_of_dbar_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hσ' : fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I = 0)
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    (flatDirac ρ (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
          (fun y' ↦ (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η
            y' : W)) y = 0 ∧
        flatCurvature o ρ hkl
          (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
          (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y =
            (8⁻¹ : ℝ) • J.kahlerForm) ↔
      normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 = 0 := by
  rw [flatDirac_eq_zero_and_flatCurvature_eq_iff_of_eventuallyEq_gaugeVelocityCorrection hQ hkl he
    h₀ h₂ hρ hu₀ hm hW hu₀₁ hσ hΗ hΗσ, hσ', map_zero]
  simp

end CorrectedFamily

end TauCeti.SeibergWitten
