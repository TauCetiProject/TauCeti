/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingVortex
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Residual
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.CoordinateDecay
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.VolumeFactor
import TauCeti.Analysis.PDE.Vortex.Divisor.Velocity.Decay
import TauCeti.Analysis.PDE.Vortex.FramedGauge.GaugeLaplacian

/-!
# The residual of the corrected moving vortices

Near a pseudoholomorphic curve, Taubes's approximate Seiberg–Witten solutions in a flat chart
`V = ℂ_base × ℂ_normal` start from moving normalized plane vortices: for a family `σ : ℂ → ℂᵐ` of
divisor coordinates over the base, the family `Φ (w, z) = y_{σ w}(z)`
(`TauCeti.Vortex.normalizedVortex`), taken at scale `h = (2r)^(-1/2)`
(`TauCeti.SeibergWitten.scaledFamilyConnection`, `TauCeti.SeibergWitten.scaledFamilySpinor`). The
residual of this pair, the value `S_h(0, 0)` of Taubes's physical section
(`TauCeti.SeibergWitten.flatPhysicalSection`), is `h` times the defect of the base coupling
`P = pairedBaseCoupling (D_w Φ)` in the dilated normal coordinate
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_smul_comp`), and `P` is the
kernel field `K = E⁻¹ (∂_s σ + i ∂_t σ)` plus the gauge part `d₀ u(∂_s σ) + J d₀ u(∂_t σ)`
(`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_normalizedVortex_eq`), with `u` the gauge
velocity. At leading order Taubes cancels the gauge part by the fast correction `f₁`, the paired
family `Η = (-u(∂_s σ), u(∂_t σ), 0, 0)` (`TauCeti.SeibergWitten.gaugeVelocityCorrection`), a
connection along the base. This file computes the residual of the corrected pair exactly and
measures it.

**The defect of a normal base coupling.** The base derivative of a paired family enters the rows
of the flat equations through its normal base coupling `N = normalBaseCoupling (D_w Η)`. The
continuous linear map `TauCeti.SeibergWitten.normalBaseCouplingDefect` sends it to

`(N₀, N₁ (e₀ ∧ e₁ + e₂ ∧ e₃), 2 (N₂ + i N₃) c(e₂) u₀)`

in the gauge, curvature and Dirac target of the section; its last two components are the defect of
a slice with defects `(N₁, N₂, N₃)` (`TauCeti.SeibergWitten.sliceEquationDefect`), and for a unit
spinor it has norm at most `2 ‖N‖` (`TauCeti.SeibergWitten.norm_normalBaseCouplingDefect_le`).

**The residual at the unit scale.** Let `Η` be a paired family with vanishing section whose slice
over `w(y)` agrees near `z(y)` with the gauge-velocity correction, for example the correction
itself or a cut-off of it. The physical section at the unit scale, at the pullback of `Φ` and the
increments `(b_Η, 0)`, `b_Η` the connection of `Η` along the base, is at `y`

`D_base K + D_normal N + (0, η, 0)`

(`TauCeti.SeibergWitten.flatPhysicalSection_one_normalizedVortex_correction`), where `D_base` is
the defect of a base coupling (`TauCeti.SeibergWitten.baseCouplingDefect`) and `K`, `N` are read
at `(w(y), z(y))`. The rows of the flat equations at the corrected pair are those of
`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingVortex`; the gauge row of the increment is
the divergence `N₀` of `b_Η`.

**The residual at scale `h`.** The correction enters the pair at scale `h` as the increment
`TauCeti.SeibergWitten.scaledPairedConnection e h Η`, the connection `Η₀ e⁰ - Η₁ e¹` read at
`(w(y), z(y) / h)`: blown up by `h` it is the paired family `(w, z) ↦ h Η (h w, z)` at the unit
scale (`TauCeti.SeibergWitten.scaledPairedConnection_blowUp`), which is the gauge-velocity
correction of the dilated divisor `w ↦ σ (h w)`
(`TauCeti.SeibergWitten.gaugeVelocityCorrection_comp_smul`). So the residual at scale `h` is

`S_h(b_Η, 0)(y) = h D_base K + h² (D_normal N + (0, η, 0))`,

with `K` and `N` read at `(w(y), z(y) / h)`
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_normalizedVortex_scaledPairedConnection`):
the slow defect `K` enters at order `h` and the base derivative of the correction at order `h²`,
while without the correction the whole base coupling `P` enters at order `h`. With no forcing this
is the profile `h (D_base ∘ K + h D_normal ∘ N)` in the dilated normal coordinate
(`TauCeti.SeibergWitten.`
`flatPhysicalSection_scaledFamily_normalizedVortex_gaugeVelocityCorrection_eq_smul_comp`).

**Norms.** The normal dilation contributes the area factor `h²`, so for `0 < h ≤ 1` the rescaled
target norms satisfy

`‖S_h(b_Η, 0)‖_(F_(r,s-1)) ≤ 2 h² (‖K‖_(F_(1,s-1)) + h ‖N‖_(F_(1,s-1)))`

(`TauCeti.SeibergWitten.`
`sqrt_rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le`):
only the slow defect `K`, which vanishes wherever `∂_s σ + i ∂_t σ = 0`, enters at order `h²`,
while in the bound `2 h² ‖P‖` of the uncorrected pair
(`TauCeti.SeibergWitten.sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`)
the base coupling `P` still contains the gauge part where the divisor is holomorphic. The regularity
of `Η`, `K` and `N` that the bound uses holds for every `C^(s+1)` divisor, `s ≥ 1`: the gauge
velocity and the kernel fields are jointly smooth in the divisor, the direction and the point
(`TauCeti.Vortex.contDiff_gaugeVelocity_uncurry`,
`TauCeti.Vortex.contDiff_normalizedVortexKernelEquiv_symm_uncurry`), so `Η` is `C^s` and `K`, `N`
are `C^(s-1)`, and only the square-integrability of their derivatives remains to be supplied
(`TauCeti.SeibergWitten.`
`sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_contDiff`).

**Square-integrability.** The slow defect `K` is linear in `∂_s σ + i ∂_t σ` and the correction `Η`
is linear in `Dσ`, so both vanish where these do. Over a compact part of the base the divisor
coordinates and directions stay in a bounded window, where the kernel fields and the gauge velocity
decay like `exp (-|z| / 4)` with all their joint derivatives
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortexKernelEquiv_symm_le_mul_exp`,
`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_gaugeVelocity_le_mul_exp`). By the Faà di Bruno
bound the same holds for `K` and `N` over that part of the base, and such fields are in `L²`
(`TauCeti.SeibergWitten.memLp_two_of_norm_le_mul_exp_normalCoord`). So the derivatives of `K`
through order `s` are square-integrable when `σ` is holomorphic outside a compact set
(`TauCeti.SeibergWitten.`
`memLp_iteratedFDeriv_normalizedVortexKernelEquiv_symm_of_hasCompactSupport`),
those of `N` through order `s - 1` when `σ` is constant outside a compact set
(`TauCeti.SeibergWitten.`
`memLp_iteratedFDeriv_normalBaseCoupling_gaugeVelocityCorrection_of_hasCompactSupport`), and in the
latter case the bound on the residual holds with no further hypothesis
(`TauCeti.SeibergWitten.`
`sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_hasCompactSupport`).

The statements are in a flat chart; the curvature of the normal tube, the background connection
and the cutoffs are not treated here. In particular a global `O(h³)` bound is not stated: over the
whole flat base, holomorphy of `σ` everywhere and square-integrability of `N` together force `σ` to
be constant, so the order `h³` along a holomorphic divisor is a statement for the cut-off tube.

## Main definitions

* `TauCeti.SeibergWitten.normalBaseCouplingDefect`: the defect in the target of the physical section
  carried by a normal base coupling.

## Main results

* `TauCeti.SeibergWitten.flatPhysicalSection_one_normalizedVortex_correction`: the residual of the
  corrected moving vortices at the unit scale.
* `TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_normalizedVortex_scaledPairedConnection`:
  the residual of the corrected moving vortices at scale `h`.
* `TauCeti.SeibergWitten.`
  `sqrt_rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le`: its
  rescaled target norms.
* `TauCeti.SeibergWitten.`
  `sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_contDiff`: the same
  bound for a `C^(s+1)` divisor, with the regularity of `Η`, `K` and `N` derived.
* `TauCeti.SeibergWitten.`
  `memLp_iteratedFDeriv_normalizedVortexKernelEquiv_symm_of_hasCompactSupport` and
  `TauCeti.SeibergWitten.`
  `memLp_iteratedFDeriv_normalBaseCoupling_gaugeVelocityCorrection_of_hasCompactSupport`: the
  square-integrability of `K` and `N` for a divisor holomorphic, respectively constant, outside a
  compact set.
* `TauCeti.SeibergWitten.`
  `sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_hasCompactSupport`:
  the bound for a `C^(s+1)` divisor constant outside a compact set, with no further hypothesis.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The defect of a normal base coupling -/

section Defect

variable [Fact (finrank ℝ V = 4)]

variable (ρ e) in
/-- The **defect of a normal base coupling** in the gauge, curvature and Dirac target of the
physical section: the continuous linear map sending `N ∈ ℝ⁴` to
`(N₀, N₁ (e₀ ∧ e₁ + e₂ ∧ e₃), 2 (N₂ + i N₃) c(e₂) u₀)` (`normalBaseCouplingDefect_apply`). Its
last two components are the defect of a slice with defects `(N₁, N₂, N₃)`
(`normalBaseCouplingDefect_eq_sliceEquationDefect`). For the normal base coupling
`N = normalBaseCoupling (D_w Η)` of a paired family `Η` correcting a moving family of plane
vortices, it is the part of the residual of the physical section that comes from the base
derivative of the correction (`flatPhysicalSection_one_normalizedVortex_correction`). -/
def normalBaseCouplingDefect (u₀ : W) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ⋀[ℝ]^2 V × W :=
  (EuclideanSpace.proj (0 : Fin 4)).prod
    (((EuclideanSpace.proj (1 : Fin 4)).smulRight
        (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).prod
      ((2 : ℝ) • ((EuclideanSpace.proj (2 : Fin 4)).smulRight (ρ (ι Q (e 2)) u₀) +
        (EuclideanSpace.proj (3 : Fin 4)).smulRight (I • ρ (ι Q (e 2)) u₀))))

/-- The defect of a normal base coupling `N`:
`(N₀, N₁ (e₀ ∧ e₁ + e₂ ∧ e₃), 2 (N₂ + i N₃) c(e₂) u₀)`. -/
@[simp]
theorem normalBaseCouplingDefect_apply (u₀ : W) (N : EuclideanSpace ℝ (Fin 4)) :
    normalBaseCouplingDefect ρ e u₀ N =
      (N 0, N 1 • (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]),
        (2 * ((N 2 : ℂ) + N 3 * I)) • ρ (ι Q (e 2)) u₀) := by
  simp only [normalBaseCouplingDefect, ContinuousLinearMap.prod_apply, smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Prod.mk.injEq, true_and]
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
  module

/-- The curvature and Dirac components of the defect of a normal base coupling `N` are those of
the defect of a slice with defects `(N₁, N₂, N₃)`. -/
theorem normalBaseCouplingDefect_eq_sliceEquationDefect (u₀ : W) (N : EuclideanSpace ℝ (Fin 4)) :
    normalBaseCouplingDefect ρ e u₀ N =
      (N 0, (sliceEquationDefect ρ e u₀ !₂[N 1, N 2, N 3]).2) := by
  simp

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

include hQ hρ in
/-- For a unit spinor `u₀`, the defect of a normal base coupling `N` has norm at most `2 ‖N‖`. -/
theorem norm_normalBaseCouplingDefect_le {u₀ : W} (hu₀ : ‖u₀‖ = 1) (N : EuclideanSpace ℝ (Fin 4)) :
    ‖normalBaseCouplingDefect ρ e u₀ N‖ ≤ 2 * ‖N‖ := by
  have htail : ‖(!₂[N 1, N 2, N 3] : EuclideanSpace ℝ (Fin 3))‖ ≤ ‖N‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linarith [sq_nonneg (N 0)]
  rw [normalBaseCouplingDefect_eq_sliceEquationDefect, Prod.norm_def]
  refine max_le ?_ ?_
  · exact (PiLp.norm_apply_le N 0).trans (by linarith [norm_nonneg N])
  · calc ‖(sliceEquationDefect ρ e u₀ !₂[N 1, N 2, N 3]).2‖
        ≤ ‖sliceEquationDefect ρ e u₀ !₂[N 1, N 2, N 3]‖ := norm_snd_le _
      _ ≤ 2 * ‖(!₂[N 1, N 2, N 3] : EuclideanSpace ℝ (Fin 3))‖ :=
        norm_sliceEquationDefect_le hQ hρ hu₀ _
      _ ≤ 2 * ‖N‖ := by gcongr

include hQ hρ in
/-- For a unit spinor `u₀`, the defect of a normal base coupling has operator norm at most `2`. -/
theorem opNorm_normalBaseCouplingDefect_le {u₀ : W} (hu₀ : ‖u₀‖ = 1) :
    ‖normalBaseCouplingDefect ρ e u₀‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two (norm_normalBaseCouplingDefect_le hQ hρ hu₀)

end Defect

/-! ### The residual of the corrected moving vortices at the unit scale -/

section UnitScale

variable {m : ℕ} [Fact (finrank ℝ V = 4)] {σ : ℂ → Fin m → ℂ}
  {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {y : V}

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
  (hm : 0 < m)

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **The residual of the corrected moving vortices at the unit scale.** For `m ≥ 1` let
`σ : ℂ → ℂᵐ` be real differentiable at the base point `w = w(y)` of `y`, let
`Φ (w', z) = y_{σ w'} (z)` be the moving normalized vortices, and let `Η` be a paired family with
vanishing section, differentiable at `(w(y), z(y))`, whose slice over `w` agrees near `z(y)` with
that of the gauge-velocity correction (`gaugeVelocityCorrection`). Then Taubes's physical section at
the unit scale with forcing `η`, at the pullback of `Φ` and the increments `(b_Η, 0)`, `b_Η` the
connection of `Η` along the base, is at `y`

`D_base K + D_normal N + (0, η, 0)`,

with `K = E⁻¹ (∂_s σ + i ∂_t σ)` the kernel field of the slow defect at `z(y)`,
`N = normalBaseCoupling (D_w Η)` at `(w(y), z(y))`, and `D_base`, `D_normal` the defects of a
base coupling (`baseCouplingDefect`) and of a normal base coupling (`normalBaseCouplingDefect`). The
gauge part of the uncorrected residual `D_base (pairedBaseCoupling (D_w Φ))`
(`flatPhysicalSection_one_familyNormalModel_zero_zero`) is replaced by the base derivative of the
correction. -/
theorem flatPhysicalSection_one_normalizedVortex_correction
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (η : ⋀[ℝ]^2 V)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z))
    (hΗα : ∀ p : ℂ × ℂ, Vortex.sectionValue (fun z ↦ Η (p.1, z)) p.2 = 0) :
    flatPhysicalSection o ρ e hkl 1 J.kahlerForm η
        (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) 0)
        (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) 0)
        (familyNormalModelConnection e 0 Η) 0 y =
      baseCouplingDefect ρ e (u₀ : W)
          (((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
            (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
              ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) +
        normalBaseCouplingDefect ρ e (u₀ : W)
          (normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y))) +
        (0, η, 0) := by
  set Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p ↦ Vortex.normalizedVortex (σ p.1) p.2
  have hb : familyNormalModelConnection e Φ 0 + familyNormalModelConnection e 0 Η =
      familyNormalModelConnection e Φ Η := by
    simpa using (familyNormalModelConnection_add (e := e) Φ 0 0 Η).symm
  have hχ : familyNormalModelSpinor e u₀ Φ 0 + 0 = familyNormalModelSpinor e u₀ Φ Η := by
    rw [add_zero, familyNormalModelSpinor_eq_of_sectionValue_eq_zero u₀ Φ hΗα]
  rw [flatPhysicalSection_one, hb, hχ, normalBaseCouplingDefect_apply, baseCouplingDefect_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- The gauge row of the increment `(b_Η, 0)` is the divergence of `b_Η`, the first component
    -- of the normal base coupling of `Η`.
    have hg := flatDeformationGauge_familyNormalModel hQ h₀ h₂ hρ hu₀ 0 hu₀₁
      (Ξ := 0) (differentiableAt_const 0) hΗ
    have hζ : familyNormalModelSpinor e u₀ (0 : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) Η = 0 := by
      rw [familyNormalModelSpinor_eq_of_sectionValue_eq_zero u₀ 0 hΗα]
      funext y'
      simp [familyNormalModelSpinor_apply, ← Pi.zero_def, Vortex.sectionValue_zero]
    have h0 : (fun z ↦ (0 : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (baseCoord e y, z)) = 0 := rfl
    rw [hζ, h0, Vortex.gaugeFixedOperator_zero, Pi.zero_apply, zero_add] at hg
    simp only [Prod.fst_add, add_zero, ← hg, flatDeformationGauge_def, Pi.zero_apply,
      ZeroMemClass.coe_zero, inner_zero_right, Complex.zero_re, zero_div, zero_add]
  · -- The curvature row is self-dual, with coordinates `N₁`, `-K₀` and `-K₁` along `e₀ ∧ e₁`,
    -- `e₀ ∧ e₂` and `e₀ ∧ e₃`.
    have hsd : o.hodgeStar hkl (flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
        (familyNormalModelSpinor e u₀ Φ Η) y - (8⁻¹ : ℝ) • J.kahlerForm) =
        flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
          (familyNormalModelSpinor e u₀ Φ Η) y - (8⁻¹ : ℝ) • J.kahlerForm := by
      rw [map_sub, map_smul, hodgeStar_flatCurvature,
        AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ hkl he]
    have hF := o.eq_inner_smul_add_of_hodgeStar_eq_self hkl he hsd
    rw [inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_one hQ hkl he h₀
        h₂ hρ hu₀ hm hW hu₀₁ hσ hΗ hΗσ,
      inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_two hQ hkl he h₀
        h₂ hρ hu₀ hm hW hu₀₁ hσ hΗ hΗσ,
      inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_three hQ hkl he h₀
        h₂ hρ hu₀ hm hW hu₀₁ hσ hΗ hΗσ] at hF
    simp only [Prod.snd_add, Prod.fst_add]
    rw [← sub_add_cancel (flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
      (familyNormalModelSpinor e u₀ Φ Η) y) ((8⁻¹ : ℝ) • J.kahlerForm), hF]
    module
  · simp only [Prod.snd_add, add_zero]
    rw [flatDirac_familyNormalModel_normalizedVortex_eq hQ h₀ h₂ hu₀ hm hσ hΗ hΗσ]

end UnitScale

/-! ### Square-integrability for a divisor holomorphic outside a compact set -/

section CompactSupport

open scoped ContDiff

/-- The coupling `D ↦ normalBaseCoupling (D ∘ inl)` of a derivative on `ℂ × ℂ` through its base
directions. -/
private def baseSliceCoupling :
    (ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (LinearMap.toContinuousLinearMap normalBaseCoupling).comp
    ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) (EuclideanSpace ℝ (Fin 4))).flip
      (ContinuousLinearMap.inl ℝ ℂ ℂ))

private theorem baseSliceCoupling_apply (D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    baseSliceCoupling D = normalBaseCoupling (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) :=
  rfl

/-- The normal base coupling of the base derivative of a differentiable paired family `Η`, read at
the coordinates of `y`, is the base-slice coupling of the joint derivative of `Η` there. -/
private theorem normalBaseCoupling_fderiv_slice_eq {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hΗ : Differentiable ℝ Η) :
    (fun y ↦ normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y))) =
      fun y ↦ baseSliceCoupling (fderiv ℝ Η ((baseCoord e).prod (normalCoord e) y)) := by
  funext y
  rw [(hΗ (baseCoord e y, normalCoord e y)).hasFDerivAt_slice_fst.fderiv, baseSliceCoupling_apply,
    ContinuousLinearMap.prod_apply]

variable {m : ℕ} {σ : ℂ → Fin m → ℂ} [Fact (finrank ℝ V = 4)] [MeasurableSpace V] [BorelSpace V]

/-- **The slow defect is square-integrable when the divisor is holomorphic outside a compact
set.** Let `m ≥ 1` and let `σ : ℂ → ℂᵐ` be `C^(s+1)` with `∂_s σ + i ∂_t σ` compactly supported.
Then every derivative of order `j ≤ s` of the slow defect `K = E⁻¹ (∂_s σ + i ∂_t σ)`, read at the
coordinates `(w, z)`, is square-integrable on `V`. Indeed `K` vanishes wherever
`∂_s σ + i ∂_t σ = 0`, and over the compact support of `∂_s σ + i ∂_t σ` the divisor coordinates and
directions stay in a bounded window, where the kernel fields decay like `exp (-|z| / 4)` with all
their joint derivatives
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortexKernelEquiv_symm_le_mul_exp`).
This is the hypothesis on `K` of
`sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_contDiff`. -/
theorem memLp_iteratedFDeriv_normalizedVortexKernelEquiv_symm_of_hasCompactSupport (hm : 0 < m)
    {s : ℕ} (hσ : ContDiff ℝ (s + 1) σ)
    (hσc : HasCompactSupport fun w ↦ fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) {j : ℕ} (hj : j ≤ s) :
    MeasureTheory.MemLp (iteratedFDeriv ℝ j fun y ↦
      ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
        (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
          ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) 2 := by
  set δ : ℂ → Fin m → ℂ := fun w ↦ fderiv ℝ σ w 1 + I • fderiv ℝ σ w I
  have hdσ : ContDiff ℝ s (fderiv ℝ σ) := hσ.fderiv_right le_rfl
  -- The divisor coordinates and the slow defect, `P w = (σ w, ∂_s σ w + i ∂_t σ w)`.
  set P : ℂ → (Fin m → ℂ) × (Fin m → ℂ) := fun w ↦ (σ w, δ w)
  have hP : ContDiff ℝ s P := (hσ.of_le (by exact_mod_cast le_self_add)).prodMk
    ((hdσ.clm_apply contDiff_const).add ((hdσ.clm_apply contDiff_const).const_smul I))
  -- The kernel fields as a function of `((c, v), z)`.
  set g : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ → EuclideanSpace ℝ (Fin 4) := fun w ↦
    ((Vortex.normalizedVortexKernelEquiv hm w.1.1).symm w.1.2 : ℂ → EuclideanSpace ℝ (Fin 4)) w.2
  have hg : ContDiff ℝ ∞ g := (Vortex.contDiff_normalizedVortexKernelEquiv_symm_uncurry hm).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  have hgc : ContDiff ℝ s fun y ↦ g (P (baseCoord e y), normalCoord e y) :=
    (hg.of_le (by exact_mod_cast le_top)).comp
      ((hP.comp (baseCoord e).contDiff).prodMk (normalCoord e).contDiff)
  obtain ⟨K, hK⟩ := hg.exists_forall_norm_iteratedFDeriv_comp_le_mul_exp (fun r i ↦
      Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortexKernelEquiv_symm_le_mul_exp hm r i
        (κ := 1 / 4) (by norm_num)) hP (baseCoord e) (normalCoord e) hσc
  -- `K` vanishes wherever the slow defect does.
  have hzero (y : V) (hy : baseCoord e y ∉ tsupport δ) :
      g (P (baseCoord e y), normalCoord e y) = 0 := by
    simp [g, P, image_eq_zero_of_notMem_tsupport hy]
  exact memLp_two_of_norm_le_mul_exp_normalCoord
    (hgc.continuous_iteratedFDeriv (by exact_mod_cast hj)).aestronglyMeasurable hσc
    (by norm_num) (fun y ↦ (baseCoord e).continuous.iteratedFDeriv_eq_zero_of_forall_notMem
      (isClosed_tsupport δ) hzero j) (hK j hj)

/-- The gauge velocity `((c, v), z) ↦ u_c(v)(z)` is smooth
(`TauCeti.Vortex.contDiff_gaugeVelocity_uncurry`, regrouped). -/
private theorem contDiff_gaugeVelocity_prod (hm : 0 < m) :
    ContDiff ℝ ∞ fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
      Vortex.gaugeVelocity hm w.1.1 w.1.2 w.2 :=
  (Vortex.contDiff_gaugeVelocity_uncurry (hm := hm)).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))

/-- Precomposing the gauge velocity `((c, v), z) ↦ u_c(v)(z)` with a continuous linear map `π`
that does not increase the norm of the parameters and keeps the point keeps its decay: over
`‖x.1‖ ≤ r`, the derivatives of order `i` of `x ↦ u (π x)` are `O(exp (-|x.2| / 4))`. -/
private theorem isBigO_iteratedFDeriv_gaugeVelocity_comp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hm : 0 < m) (π : X × ℂ →L[ℝ] ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ)
    (h₁ : ∀ x, ‖(π x).1‖ ≤ ‖x.1‖) (h₂ : ∀ x, (π x).2 = x.2) (r : ℝ) (i : ℕ) :
    iteratedFDeriv ℝ i (fun x ↦ Vortex.gaugeVelocity hm (π x).1.1 (π x).1.2 (π x).2)
      =O[Filter.principal {x | ‖x.1‖ ≤ r}] fun x ↦ Real.exp (-(1 / 4 * ‖x.2‖)) := by
  have hU := contDiff_gaugeVelocity_prod hm
  obtain ⟨K, hK⟩ := Vortex.exists_norm_iteratedFDeriv_uncurry_gaugeVelocity_le_mul_exp hm r i
    (κ := 1 / 4) (by norm_num)
  refine Asymptotics.IsBigO.of_bound (K * ‖π‖ ^ i) (Filter.eventually_principal.2
    fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ ‖iteratedFDeriv ℝ i (fun w : ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
          Vortex.gaugeVelocity hm w.1.1 w.1.2 w.2) (π x)‖ * ‖π‖ ^ i :=
        π.norm_iteratedFDeriv_comp_right_le hU x (by exact_mod_cast le_top)
    _ ≤ K * Real.exp (-(1 / 4 * ‖(π x).2‖)) * ‖π‖ ^ i := by
        gcongr
        exact hK (π x).1 ((h₁ x).trans hx) (π x).2
    _ = K * ‖π‖ ^ i * Real.exp (-(1 / 4 * ‖x.2‖)) := by rw [h₂]; ring

/-- The gauge-velocity correction as a function of `((c, v₁, v₂), z)`: the field
`(-u_c(v₁)(z), u_c(v₂)(z), 0, 0)`, so that `Η (w, z)` is its value at
`((σ w, ∂_s σ w, ∂_t σ w), z)` (`gaugeVelocityCorrection_eq_correctionProfile`). -/
private def correctionProfile (hm : 0 < m)
    (x : ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (-Vortex.gaugeVelocity hm x.1.1 x.1.2.1 x.2) • EuclideanSpace.single 0 1 +
    Vortex.gaugeVelocity hm x.1.1 x.1.2.2 x.2 • EuclideanSpace.single 1 1

/-- The projection `((c, v₁, v₂), z) ↦ ((c, v₁), z)`. -/
private def correctionProj₁ (m : ℕ) :
    ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ →L[ℝ] ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ :=
  (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.fst ℝ _ _))).prod (ContinuousLinearMap.snd ℝ _ _)

/-- The projection `((c, v₁, v₂), z) ↦ ((c, v₂), z)`. -/
private def correctionProj₂ (m : ℕ) :
    ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ →L[ℝ] ((Fin m → ℂ) × (Fin m → ℂ)) × ℂ :=
  (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.fst ℝ _ _))).prod (ContinuousLinearMap.snd ℝ _ _)

private theorem correctionProj₁_apply (x : ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    correctionProj₁ m x = ((x.1.1, x.1.2.1), x.2) :=
  rfl

private theorem correctionProj₂_apply (x : ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :
    correctionProj₂ m x = ((x.1.1, x.1.2.2), x.2) :=
  rfl

private theorem contDiff_correctionProfile (hm : 0 < m) : ContDiff ℝ ∞ (correctionProfile hm) := by
  have hU := contDiff_gaugeVelocity_prod hm
  exact ((hU.comp (correctionProj₁ m).contDiff).neg.smul contDiff_const).add
    ((hU.comp (correctionProj₂ m).contDiff).smul contDiff_const)

private theorem gaugeVelocityCorrection_eq_correctionProfile (hm : 0 < m) (σ : ℂ → Fin m → ℂ) :
    gaugeVelocityCorrection hm σ = fun p ↦ correctionProfile hm
      ((σ (ContinuousLinearMap.fst ℝ ℂ ℂ p), fderiv ℝ σ (ContinuousLinearMap.fst ℝ ℂ ℂ p) 1,
        fderiv ℝ σ (ContinuousLinearMap.fst ℝ ℂ ℂ p) I), ContinuousLinearMap.snd ℝ ℂ ℂ p) := by
  funext p
  ext i
  fin_cases i <;> simp [correctionProfile]

/-- **The correction profile decays.** Over every bounded window of `(c, v₁, v₂)`, every
derivative of the correction profile is at most a constant times `exp (-|z| / 4)`, by the decay of
the gauge velocity
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_gaugeVelocity_le_mul_exp`). -/
private theorem exists_norm_iteratedFDeriv_correctionProfile_le_mul_exp (hm : 0 < m) (r : ℝ)
    (i : ℕ) : ∃ K, ∀ p : (Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ), ‖p‖ ≤ r → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ i (correctionProfile hm) (p, z)‖ ≤ K * Real.exp (-(1 / 4 * ‖z‖)) := by
  set l : Filter (((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ) :=
    Filter.principal {x | ‖x.1‖ ≤ r}
  set ρ : ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ := fun x ↦
    Real.exp (-(1 / 4 * ‖x.2‖))
  have hU := contDiff_gaugeVelocity_prod hm
  have hU₁ := hU.comp (correctionProj₁ m).contDiff
  have hU₂ := hU.comp (correctionProj₂ m).contDiff
  -- A decaying scalar times a fixed basis vector decays.
  have hsmul {c : ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ → ℝ} (hc : ContDiff ℝ ∞ c)
      (h : iteratedFDeriv ℝ i c =O[l] ρ) (k : Fin 4) :
      iteratedFDeriv ℝ i (fun x ↦ c x • EuclideanSpace.single k (1 : ℝ)) =O[l] ρ := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single k (1 : ℝ))).isBigO_iteratedFDeriv_comp_left hc (mod_cast le_top) h
  have h₁ : iteratedFDeriv ℝ i (fun x ↦ -Vortex.gaugeVelocity hm x.1.1 x.1.2.1 x.2) =O[l] ρ := by
    have hneg : (fun x : ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) × ℂ ↦
        -Vortex.gaugeVelocity hm x.1.1 x.1.2.1 x.2) =
        -fun x ↦ Vortex.gaugeVelocity hm (correctionProj₁ m x).1.1 (correctionProj₁ m x).1.2
          (correctionProj₁ m x).2 := by
      funext x
      simp [correctionProj₁_apply]
    refine (Asymptotics.isBigO_of_le _ fun x ↦ le_of_eq ?_).trans
      (isBigO_iteratedFDeriv_gaugeVelocity_comp hm (correctionProj₁ m)
        (fun x ↦ max_le (norm_fst_le x.1) ((norm_fst_le x.1.2).trans (norm_snd_le x.1)))
        (fun x ↦ by rw [correctionProj₁_apply]) r i)
    rw [hneg, iteratedFDeriv_neg_apply, norm_neg]
  have h₂ := isBigO_iteratedFDeriv_gaugeVelocity_comp hm (correctionProj₂ m)
    (fun x ↦ max_le (norm_fst_le x.1) ((norm_snd_le x.1.2).trans (norm_snd_le x.1)))
    (fun x ↦ by rw [correctionProj₂_apply]) r i
  obtain ⟨K, hK⟩ := ((hU₁.neg.smul contDiff_const).isBigO_iteratedFDeriv_add
    (hU₂.smul contDiff_const) (mod_cast le_top) (hsmul hU₁.neg h₁ 0) (hsmul hU₂ h₂ 1)).bound
  refine ⟨K, fun p hp z ↦ ?_⟩
  have hb := Filter.eventually_principal.1 hK (p, z) hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  exact hb

/-- **The base derivative of the gauge-velocity correction is square-integrable when the divisor
is constant outside a compact set.** Let `m ≥ 1` and let `σ : ℂ → ℂᵐ` be `C^(s+1)` with compactly
supported derivative. Then every derivative of order `j < s` of
`N = normalBaseCoupling (D_w Η)`, `Η` the gauge-velocity correction (`gaugeVelocityCorrection`),
read at the coordinates `(w, z)`, is square-integrable on `V`. Indeed `Η` vanishes where `Dσ` does,
and over the compact support of `Dσ` its derivatives of order at most `s` decay like
`exp (-|z| / 4)`, because the gauge velocity decays with all its joint derivatives
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_gaugeVelocity_le_mul_exp`). This is the
hypothesis on `N` of
`sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_contDiff`. -/
theorem memLp_iteratedFDeriv_normalBaseCoupling_gaugeVelocityCorrection_of_hasCompactSupport
    (hm : 0 < m) {s : ℕ} (hσ : ContDiff ℝ (s + 1) σ) (hσc : HasCompactSupport (fderiv ℝ σ))
    {j : ℕ} (hj : j < s) :
    MeasureTheory.MemLp (iteratedFDeriv ℝ j fun y ↦ normalBaseCoupling
      (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y)))
        2 := by
  set Η := gaugeVelocityCorrection hm σ
  have hdσ : ContDiff ℝ s (fderiv ℝ σ) := hσ.fderiv_right le_rfl
  have hjs : ((j : ℕ) : WithTop ℕ∞) ≤ (s - 1 : ℕ) := by exact_mod_cast (by omega : j ≤ s - 1)
  have hΗc : ContDiff ℝ s Η := contDiff_gaugeVelocityCorrection hm (n := s) (by exact_mod_cast hσ)
  have hDΗ : ContDiff ℝ (s - 1 : ℕ) (fderiv ℝ Η) :=
    hΗc.fderiv_right (by exact_mod_cast (Nat.sub_add_cancel (by omega)).le)
  -- Over the support of `Dσ`, the derivatives of `Η` of order at most `s` decay.
  obtain ⟨K, hK⟩ :=
    (contDiff_correctionProfile hm).exists_forall_norm_iteratedFDeriv_comp_le_mul_exp
    (exists_norm_iteratedFDeriv_correctionProfile_le_mul_exp hm)
    ((hσ.of_le (by exact_mod_cast le_self_add)).prodMk
      ((hdσ.clm_apply contDiff_const).prodMk (hdσ.clm_apply contDiff_const)))
    (ContinuousLinearMap.fst ℝ ℂ ℂ) (ContinuousLinearMap.snd ℝ ℂ ℂ) hσc
  rw [← gaugeVelocityCorrection_eq_correctionProfile] at hK
  -- `N = Lin (DΗ (w, z))` with `Lin D = normalBaseCoupling (D ∘ inl)`.
  set Lin := baseSliceCoupling
  set Lc : V →L[ℝ] ℂ × ℂ := (baseCoord e).prod (normalCoord e)
  rw [normalBaseCoupling_fderiv_slice_eq (hΗc.differentiable
    (by exact_mod_cast (show s ≠ 0 by omega)))]
  -- `Η`, hence `DΗ` and `N`, vanish where `Dσ` does.
  have hΗ0 (p : ℂ × ℂ) (hp : p.1 ∉ tsupport (fderiv ℝ σ)) : Η p = 0 := by
    ext i
    fin_cases i <;> simp [Η, image_eq_zero_of_notMem_tsupport hp]
  have hN0 (y : V) (hy : baseCoord e y ∉ tsupport (fderiv ℝ σ)) : Lin (fderiv ℝ Η (Lc y)) = 0 := by
    have h := continuous_fst.iteratedFDeriv_eq_zero_of_forall_notMem (isClosed_tsupport _) hΗ0 1
      (𝕜 := ℝ) (y := Lc y) hy
    rw [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero] at h
    rw [h, map_zero]
  refine memLp_two_of_norm_le_mul_exp_normalCoord (K := ‖Lin‖ * (K * max 1 ‖Lc‖ ^ s))
    ((Lin.contDiff.comp (hDΗ.comp Lc.contDiff)).continuous_iteratedFDeriv hjs).aestronglyMeasurable
    hσc (κ := 1 / 4) (by norm_num) (fun y ↦
      (baseCoord e).continuous.iteratedFDeriv_eq_zero_of_forall_notMem (isClosed_tsupport _) hN0 j)
    fun y hy ↦ ?_
  have hΗK : ‖iteratedFDeriv ℝ (j + 1) Η (Lc y)‖ ≤
      K * Real.exp (-(1 / 4 * ‖normalCoord e y‖)) := by
    simpa [Lc] using hK (j + 1) (by omega) (Lc y) hy
  calc ‖iteratedFDeriv ℝ j (fun y ↦ Lin (fderiv ℝ Η (Lc y))) y‖
      ≤ ‖Lin‖ * ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ Η (Lc y)) y‖ :=
        Lin.norm_iteratedFDeriv_comp_left (hDΗ.comp Lc.contDiff).contDiffAt hjs
    _ ≤ ‖Lin‖ * (‖iteratedFDeriv ℝ (j + 1) Η (Lc y)‖ * ‖Lc‖ ^ j) := by
        gcongr
        rw [← norm_iteratedFDeriv_fderiv]
        exact Lc.norm_iteratedFDeriv_comp_right_le hDΗ y hjs
    _ ≤ ‖Lin‖ * (K * Real.exp (-(1 / 4 * ‖normalCoord e y‖)) * max 1 ‖Lc‖ ^ s) := by
        gcongr
        · exact (norm_nonneg _).trans hΗK
        exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
          (pow_le_pow_right₀ (le_max_left 1 _) (by omega))
    _ = ‖Lin‖ * (K * max 1 ‖Lc‖ ^ s) * Real.exp (-(1 / 4 * ‖normalCoord e y‖)) := by ring

end CompactSupport

/-! ### The residual of the corrected moving vortices at scale `h` -/

section Scaled

variable {m : ℕ} {σ : ℂ → Fin m → ℂ} {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℝ} {y : V}

variable [Fact (finrank ℝ V = 4)] [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂ : J (e 2) = e 3) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
  (hm : 0 < m)

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **The residual of the corrected moving vortices at scale `h`.** Let `h ≠ 0` and `m ≥ 1`, let
`σ : ℂ → ℂᵐ` be real differentiable at the base point `w = w(y)` of `y`, let
`Φ (w', z) = y_{σ w'} (z)` be the moving normalized vortices, and let `Η` be a paired family with
vanishing section, differentiable at `(w(y), z(y) / h)`, whose slice over `w` agrees near
`z(y) / h` with that of the gauge-velocity correction (`gaugeVelocityCorrection`). Then Taubes's
physical section at scale `h` with forcing `η`, at the pair of `Φ` at scale `h` and the increments
`(b_Η, 0)`, `b_Η` the connection of `Η` at scale `h` (`scaledPairedConnection`), is at `y`

`h D_base K + h² (D_normal N + (0, η, 0))`,

with `K = E⁻¹ (∂_s σ + i ∂_t σ)` the kernel field of the slow defect at `z(y) / h` and
`N = normalBaseCoupling (D_w Η)` at `(w(y), z(y) / h)`. Without the correction, the term of order
`h` is the defect of the whole base coupling `pairedBaseCoupling (D_w Φ)`
(`flatPhysicalSection_scaledFamily_zero_zero_eq_add`), gauge part included; with it, only its
kernel part `K` remains at order `h`. -/
theorem flatPhysicalSection_scaledFamily_normalizedVortex_scaledPairedConnection (hh : h ≠ 0)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (η : ⋀[ℝ]^2 V)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, h⁻¹ • normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (h⁻¹ • normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z))
    (hΗα : ∀ p : ℂ × ℂ, Vortex.sectionValue (fun z ↦ Η (p.1, z)) p.2 = 0) :
    flatPhysicalSection o ρ e hkl h J.kahlerForm η
        (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledPairedConnection e h Η) 0 y =
      h • baseCouplingDefect ρ e (u₀ : W)
          (((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
            (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
              ℂ → EuclideanSpace ℝ (Fin 4)) (h⁻¹ • normalCoord e y)) +
        h ^ 2 • (normalBaseCouplingDefect ρ e (u₀ : W) (normalBaseCoupling
            (fderiv ℝ (fun w ↦ Η (w, h⁻¹ • normalCoord e y)) (baseCoord e y))) +
          (0, η, 0)) := by
  set w := baseCoord e y
  set z := h⁻¹ • normalCoord e y
  have hw : baseCoord e (h⁻¹ • y) = h⁻¹ • w := map_smul _ _ _
  have hz : normalCoord e (h⁻¹ • y) = z := map_smul _ _ _
  have hhw : h • h⁻¹ • w = w := smul_inv_smul₀ hh w
  -- Blow the section up to the unit scale about `0`.
  have hblow := flatPhysicalSection_comp_add_smul (o := o) (ρ := ρ) (e := e) (hkl := hkl)
    (ω := J.kahlerForm) (η := η) (b := scaledFamilyConnection e h
      fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
    (χ := scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
    (b' := scaledPairedConnection e h Η) (ζ := 0) (y := h⁻¹ • y) hh 0
  simp only [zero_add, smul_inv_smul₀ hh, Pi.zero_apply] at hblow
  rw [← hblow, scaledFamilyConnection_blowUp hh, scaledFamilySpinor_blowUp hh,
    scaledPairedConnection_blowUp hh, ← Pi.zero_def]
  -- At the unit scale the dilated family is the corrected family of the divisor `σ (h ·)`.
  have hσ' : DifferentiableAt ℝ (fun w' ↦ σ (h • w')) (baseCoord e (h⁻¹ • y)) := by
    rw [hw]
    exact DifferentiableAt.comp (g := σ) _ (by rwa [hhw]) (differentiableAt_id.const_smul h)
  have hΗ' : DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ h • Η (h • p.1, p.2))
      (baseCoord e (h⁻¹ • y), normalCoord e (h⁻¹ • y)) := by
    rw [hw, hz]
    refine (DifferentiableAt.comp (g := Η) _ ?_
      ((differentiableAt_fst.const_smul h).prodMk differentiableAt_snd)).const_smul h
    rwa [hhw]
  have hΗσ' : (fun z' ↦ h • Η (h • baseCoord e (h⁻¹ • y), z')) =ᶠ[𝓝 (normalCoord e (h⁻¹ • y))]
      fun z' ↦ gaugeVelocityCorrection hm (fun w' ↦ σ (h • w')) (baseCoord e (h⁻¹ • y), z') := by
    simp only [gaugeVelocityCorrection_comp_smul, hw, hz, hhw]
    exact hΗσ.fun_comp (h • ·)
  have hΗα' (p : ℂ × ℂ) : Vortex.sectionValue (fun z' ↦ h • Η (h • p.1, z')) p.2 = 0 := by
    rw [← Pi.smul_def, Vortex.sectionValue_smul, hΗα (h • p.1, p.2), mul_zero]
  rw [flatPhysicalSection_one_normalizedVortex_correction hQ hkl he h₀ h₂ hρ hu₀ hm hW hu₀₁ _ hσ'
    hΗ' hΗσ' hΗα']
  -- Read the kernel field and the normal base coupling of the dilated family over `y`.
  have hdσ : fderiv ℝ (fun w' ↦ σ (h • w')) (baseCoord e (h⁻¹ • y)) = h • fderiv ℝ σ w := by
    rw [fderiv_comp_smul, hw, hhw]
  have hdΗ : fderiv ℝ (fun w' ↦ h • Η (h • w', normalCoord e (h⁻¹ • y))) (baseCoord e (h⁻¹ • y)) =
      h ^ 2 • fderiv ℝ (fun w' ↦ Η (w', z)) w := by
    rw [← Pi.smul_def, fderiv_const_smul_field,
      Pi.smul_apply, fderiv_comp_smul (f := fun w' ↦ Η (w', normalCoord e (h⁻¹ • y))), hw, hhw,
      hz, smul_smul, sq]
  rw [hdσ, hdΗ, hw, hhw, hz]
  simp only [smul_apply, smul_comm I h, ← smul_add, map_smul, Submodule.coe_smul, Pi.smul_apply]
  simp only [smul_add, Prod.smul_mk, smul_zero, add_assoc]

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **The residual of the corrected moving vortices at scale `h` is a dilated profile.** Let
`h ≠ 0`, `m ≥ 1`, let `σ : ℂ → ℂᵐ` be differentiable, and let its gauge-velocity correction `Η`
(`gaugeVelocityCorrection`) be differentiable. With no forcing, the physical section at scale `h`
at the pair of the moving normalized vortices `(w, z) ↦ y_{σ w}(z)` and the increments `(b_Η, 0)` is
`h • (D_base ∘ K + h • D_normal ∘ N)` composed with the normal dilation by `h⁻¹` along the normal
plane `span {e₂, e₃}`, where `K = E⁻¹ (∂_s σ + i ∂_t σ)` and `N = normalBaseCoupling (D_w Η)` are
read at the coordinates `(w, z)`. -/
theorem flatPhysicalSection_scaledFamily_normalizedVortex_gaugeVelocityCorrection_eq_smul_comp
    (hh : h ≠ 0) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : Differentiable ℝ σ) (hΗ : Differentiable ℝ (gaugeVelocityCorrection hm σ)) :
    (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledPairedConnection e h (gaugeVelocityCorrection hm σ)) 0 y) =
      h • (baseCouplingDefect ρ e (u₀ : W) ∘ (fun y ↦
          ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
            (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
              ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) +
        h • (normalBaseCouplingDefect ρ e (u₀ : W) ∘ fun y ↦ normalBaseCoupling
          (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y)))) ∘
        (Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹ := by
  funext y
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply]
  rw [baseCoord_normalDilation, normalCoord_normalDilation,
    flatPhysicalSection_scaledFamily_normalizedVortex_scaledPairedConnection hQ hkl he h₀ h₂ hρ
      hu₀ hm hh hW hu₀₁ 0 (hσ _) (hΗ _) (Filter.EventuallyEq.refl _ _)
      fun p ↦ sectionValue_gaugeVelocityCorrection hm σ p.1 p.2]
  simp only [Prod.mk_zero_zero, add_zero, smul_add, smul_smul, sq]

variable [MeasurableSpace V] [BorelSpace V]

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **The rescaled target norms of the residual of the corrected moving vortices.** Let
`0 < h ≤ 1`, `m ≥ 1`, let `σ : ℂ → ℂᵐ` be differentiable with differentiable gauge-velocity
correction `Η`, and suppose that `K = E⁻¹ (∂_s σ + i ∂_t σ)` and `N = normalBaseCoupling (D_w Η)`,
read at the coordinates `(w, z)`, are of class `C^(s-1)` with square-integrable derivatives through
order `s - 1`. With no forcing, the physical section at scale `h` at the pair of the moving
normalized vortices and the increments `(b_Η, 0)` satisfies
`‖S_h(b_Η, 0)‖_(F_(r,s-1)) ≤ 2 h² (‖K‖_(F_(1,s-1)) + h ‖N‖_(F_(1,s-1)))`. Without the
correction the bound is `2 h² ‖pairedBaseCoupling (D_w Φ)‖_(F_(1,s-1))`
(`sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`), and the base
coupling also contains the gauge part of the defect, which `∂bar σ` does not control. -/
theorem sqrt_rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le
    (s : ℕ) (hh : 0 < h) (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) (hσ : Differentiable ℝ σ)
    (hΗ : Differentiable ℝ (gaugeVelocityCorrection hm σ))
    (hK : ContDiff ℝ (s - 1 : ℕ) fun y ↦
      ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
        (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
          ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y))
    (hKm : ∀ j < s, MeasureTheory.MemLp (iteratedFDeriv ℝ j fun y ↦
      ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
        (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
          ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) 2)
    (hN : ContDiff ℝ (s - 1 : ℕ) fun y ↦ normalBaseCoupling
      (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y)))
    (hNm : ∀ j < s, MeasureTheory.MemLp (iteratedFDeriv ℝ j fun y ↦ normalBaseCoupling
      (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y))) 2) :
    √(rescaledTargetNormSq s h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledPairedConnection e h (gaugeVelocityCorrection hm σ)) 0 y)) ≤
      2 * h ^ 2 * (√(rescaledTargetNormSq s 1 fun y ↦
          ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
            (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
              ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) +
        h * √(rescaledTargetNormSq s 1 fun y ↦ normalBaseCoupling
          (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y))
            (baseCoord e y)))) := by
  set K := fun y ↦ ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
    (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
      ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)
  set N := fun y ↦ normalBaseCoupling
    (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y))
  set DK := baseCouplingDefect ρ e (u₀ : W)
  set DN := normalBaseCouplingDefect ρ e (u₀ : W)
  have hu : ‖(u₀ : W)‖ = 1 := by simpa using hu₀₁
  -- The normal dilation contributes the area factor `h²`.
  have hD := rescaledTargetNormSq_comp_normalDilation_inv_le (Submodule.span ℝ {e 2, e 3}) s hh
    hh₁ (h • (DK ∘ K + h • (DN ∘ N)))
  rw [finrank_span_normal, rescaledTargetNormSq_smul] at hD
  -- Minkowski's inequality splits the profile into its slow and normal parts.
  have hDKm : ∀ j < s, MeasureTheory.MemLp (iteratedFDeriv ℝ j (DK ∘ K)) 2 := fun j hj ↦
    DK.memLp_iteratedFDeriv_comp_left hK (by exact_mod_cast Nat.le_sub_one_of_lt hj) (hKm j hj)
  have hadd := sqrt_rescaledTargetNormSq_add_le (y' := h • (DN ∘ N)) (DK.contDiff.comp hK)
    ((DN.contDiff.comp hN).const_smul h) hDKm zero_le_one
  rw [rescaledTargetNormSq_smul, Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le] at hadd
  -- Each defect map costs at most a factor `2`.
  have hDK := sqrt_rescaledTargetNormSq_clm_comp_le DK hK hKm 1
    (opNorm_baseCouplingDefect_le hQ hρ hu)
  have hDN := sqrt_rescaledTargetNormSq_clm_comp_le DN hN hNm 1
    (opNorm_normalBaseCouplingDefect_le hQ hρ hu)
  rw [flatPhysicalSection_scaledFamily_normalizedVortex_gaugeVelocityCorrection_eq_smul_comp hQ hkl
    he h₀ h₂ hρ hu₀ hm hh.ne' hW hu₀₁ hσ hΗ]
  calc √(rescaledTargetNormSq s h ((h • (DK ∘ K + h • (DN ∘ N))) ∘
        (Submodule.span ℝ {e 2, e 3}).normalDilation h⁻¹))
      ≤ √(h ^ 2 * (h ^ 2 * rescaledTargetNormSq s 1 (DK ∘ K + h • (DN ∘ N)))) :=
        Real.sqrt_le_sqrt hD
    _ = h ^ 2 * √(rescaledTargetNormSq s 1 (DK ∘ K + h • (DN ∘ N))) := by
        rw [show h ^ 2 * (h ^ 2 * rescaledTargetNormSq s 1 (DK ∘ K + h • (DN ∘ N))) =
            (h ^ 2) ^ 2 * rescaledTargetNormSq s 1 (DK ∘ K + h • (DN ∘ N)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ h ^ 2 * (√(rescaledTargetNormSq s 1 (DK ∘ K)) +
        h * √(rescaledTargetNormSq s 1 (DN ∘ N))) := by gcongr
    _ ≤ h ^ 2 * (2 * √(rescaledTargetNormSq s 1 K) + h * (2 * √(rescaledTargetNormSq s 1 N))) := by
        gcongr
    _ = _ := by ring

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **The rescaled target norms of the residual of the corrected moving vortices, for a `C^(s+1)`
moving divisor.** Let `s ≥ 1`, `0 < h ≤ 1` and `m ≥ 1`, and let `σ : ℂ → ℂᵐ` be `C^(s+1)`. Then
the gauge-velocity correction `Η` is differentiable, and `K = E⁻¹ (∂_s σ + i ∂_t σ)` and
`N = normalBaseCoupling (D_w Η)`, read at the coordinates `(w, z)`, are `C^(s-1)`
(`contDiff_gaugeVelocityCorrection`,
`TauCeti.Vortex.contDiff_normalizedVortexKernelEquiv_symm_uncurry`).
So if the derivatives of `K` and `N` through order `s - 1` are square-integrable, the physical
section at scale `h` at the pair of the moving normalized vortices and the increments `(b_Η, 0)`
satisfies `‖S_h(b_Η, 0)‖_(F_(r,s-1)) ≤ 2 h² (‖K‖_(F_(1,s-1)) + h ‖N‖_(F_(1,s-1)))`. -/
theorem sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_contDiff
    (s : ℕ) (hs : 1 ≤ s) (hh : 0 < h) (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) (hσ : ContDiff ℝ (s + 1) σ)
    (hKm : ∀ j < s, MeasureTheory.MemLp (iteratedFDeriv ℝ j fun y ↦
      ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
        (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
          ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) 2)
    (hNm : ∀ j < s, MeasureTheory.MemLp (iteratedFDeriv ℝ j fun y ↦ normalBaseCoupling
      (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y))) 2) :
    √(rescaledTargetNormSq s h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledPairedConnection e h (gaugeVelocityCorrection hm σ)) 0 y)) ≤
      2 * h ^ 2 * (√(rescaledTargetNormSq s 1 fun y ↦
          ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
            (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
              ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) +
        h * √(rescaledTargetNormSq s 1 fun y ↦ normalBaseCoupling
          (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y))
            (baseCoord e y)))) := by
  have hΗ : ContDiff ℝ s (gaugeVelocityCorrection hm σ) :=
    contDiff_gaugeVelocityCorrection hm (n := s) (by exact_mod_cast hσ)
  have hdσ : ContDiff ℝ s (fderiv ℝ σ) := hσ.fderiv_right le_rfl
  have hs₁ : ((s - 1 : ℕ) : WithTop ℕ∞) + 1 ≤ s := by exact_mod_cast (Nat.sub_add_cancel hs).le
  -- `K` reads the jointly smooth kernel fields at `(σ w, ∂_s σ + i ∂_t σ, z)`.
  have hK : ContDiff ℝ (s - 1 : ℕ) fun y ↦
      ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
        (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
          ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) := by
    have hq : ContDiff ℝ s fun y : V ↦ (σ (baseCoord e y),
        fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I, normalCoord e y) :=
      ((hσ.of_le le_self_add).comp (baseCoord e).contDiff).prodMk
        ((((hdσ.clm_apply contDiff_const).add ((hdσ.clm_apply contDiff_const).const_smul I)).comp
          (baseCoord e).contDiff).prodMk (normalCoord e).contDiff)
    exact (contDiff_infty.1 (Vortex.contDiff_normalizedVortexKernelEquiv_symm_uncurry hm)
      (s - 1)).comp (hq.of_le (le_self_add.trans hs₁))
  -- `N` is a linear image of the base derivative of the `C^s` correction.
  have hN : ContDiff ℝ (s - 1 : ℕ) fun y ↦ normalBaseCoupling
      (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y)) := by
    have hD := ContDiff.fderiv (f := fun (y : V) (w : ℂ) ↦
        gaugeVelocityCorrection hm σ (w, normalCoord e y))
      (hΗ.comp (contDiff_snd.prodMk ((normalCoord e).contDiff.comp contDiff_fst)))
      (baseCoord e).contDiff hs₁
    simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap'] using
      (LinearMap.toContinuousLinearMap normalBaseCoupling).contDiff.comp hD
  exact sqrt_rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le hQ
    hkl he h₀ h₂ hρ hu₀ hm s hh hh₁ hW hu₀₁ (hσ.differentiable (by simp))
    (hΗ.differentiable (by exact_mod_cast (by omega : s ≠ 0))) hK hKm hN hNm

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- **The rescaled target norms of the residual of the corrected moving vortices, for a divisor
constant outside a compact set.** Let `s ≥ 1`, `0 < h ≤ 1` and `m ≥ 1`, and let `σ : ℂ → ℂᵐ` be
`C^(s+1)` with compactly supported derivative. Then the slow defect `K = E⁻¹ (∂_s σ + i ∂_t σ)`
and the base derivative `N = normalBaseCoupling (D_w Η)` of the gauge-velocity correction are
square-integrable with their derivatives through order `s - 1`
(`memLp_iteratedFDeriv_normalizedVortexKernelEquiv_symm_of_hasCompactSupport`,
`memLp_iteratedFDeriv_normalBaseCoupling_gaugeVelocityCorrection_of_hasCompactSupport`), and the
physical section at scale `h` at the pair of the moving normalized vortices and the increments
`(b_Η, 0)` satisfies `‖S_h(b_Η, 0)‖_(F_(r,s-1)) ≤ 2 h² (‖K‖_(F_(1,s-1)) + h ‖N‖_(F_(1,s-1)))`. -/
theorem
    sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_hasCompactSupport
    (s : ℕ) (hs : 1 ≤ s) (hh : 0 < h) (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) (hσ : ContDiff ℝ (s + 1) σ) (hσc : HasCompactSupport (fderiv ℝ σ)) :
    √(rescaledTargetNormSq s h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledPairedConnection e h (gaugeVelocityCorrection hm σ)) 0 y)) ≤
      2 * h ^ 2 * (√(rescaledTargetNormSq s 1 fun y ↦
          ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
            (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
              ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) +
        h * √(rescaledTargetNormSq s 1 fun y ↦ normalBaseCoupling
          (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y))
            (baseCoord e y)))) := by
  -- The slow defect vanishes wherever `Dσ` does.
  have hδc : HasCompactSupport fun w ↦ fderiv ℝ σ w 1 + I • fderiv ℝ σ w I :=
    hσc.mono fun w hw h0 ↦ hw (by simp [h0])
  exact sqrt_rescaledTargetNormSq_flatPhysicalSection_gaugeVelocityCorrection_le_of_contDiff hQ hkl
    he h₀ h₂ hρ hu₀ hm s hs hh hh₁ hW hu₀₁ hσ
    (fun j hj ↦ memLp_iteratedFDeriv_normalizedVortexKernelEquiv_symm_of_hasCompactSupport hm hσ
      hδc hj.le)
    (fun j hj ↦
      memLp_iteratedFDeriv_normalBaseCoupling_gaugeVelocityCorrection_of_hasCompactSupport hm hσ
        hσc hj)

end Scaled


end TauCeti.SeibergWitten
