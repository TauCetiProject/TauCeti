/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.MovingVortex
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Residual
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.Analysis.Sobolev.Semiclassical.Mixed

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
`sqrt_rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le`). Along
a holomorphic divisor, `∂_s σ + i ∂_t σ = 0`, the slow defect vanishes and the residual is of order
`h³`: `‖S_h(b_Η, 0)‖_(F_(r,s-1))² ≤ 4 h⁶ ‖N‖_(F_(1,s-1))²`
(`TauCeti.SeibergWitten.`
`rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le`), one order
better than the bound `4 h⁴ ‖P‖²` of the uncorrected pair
(`TauCeti.SeibergWitten.rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`),
whose base coupling `P` still contains the gauge part along a holomorphic divisor. The regularity
of `Η`, `K` and `N` is assumed in these bounds, as that of `P` is in the uncorrected ones.

The statements are in a flat chart; the curvature of the normal tube, the background connection
and the cutoffs are not treated here.

## Main definitions

* `TauCeti.SeibergWitten.normalBaseCouplingDefect`: the defect in the target of the physical section
  carried by a normal base coupling.
* `TauCeti.SeibergWitten.scaledPairedConnection`: the connection at scale `h` of a paired family,
  the increment carrying a fast correction.

## Main results

* `TauCeti.SeibergWitten.flatPhysicalSection_one_normalizedVortex_correction`: the residual of the
  corrected moving vortices at the unit scale.
* `TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_normalizedVortex_scaledPairedConnection`:
  the residual of the corrected moving vortices at scale `h`.
* `TauCeti.SeibergWitten.`
  `sqrt_rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le`: its
  rescaled target norms.
* `TauCeti.SeibergWitten.`
  `rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le`: along a
  holomorphic divisor they are `O(h³)`.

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

/-! ### The residual of the corrected moving vortices at scale `h` -/

section Scaled

variable {m : ℕ} {σ : ℂ → Fin m → ℂ} {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℝ} {y : V}

variable (e) in
/-- The **connection at scale `h` of a paired family**: for a family `Η` of paired fields over the
base, the connection at `y` of the paired family `(w, z) ↦ Η (h w, z)` at `y / h`. On a vector `v`
it is `Η₀ ⟪e₀, v⟫ - Η₁ ⟪e₁, v⟫` evaluated at `(w(y), z(y) / h)`
(`scaledPairedConnection_apply`): a connection along the base whose normal profile is dilated to
size `h`. Added as an increment to the pair of a moving family at scale `h`
(`scaledFamilyConnection`), it is the correction `h f₁` of the rescaled fields by the paired family
`f₁ = Η`, written in the physical coordinates. -/
def scaledPairedConnection (h : ℝ) (Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    V [⋀^Fin 1]→L[ℝ] ℝ :=
  familyNormalModelConnection e 0 (fun p ↦ Η (h • p.1, p.2)) (h⁻¹ • y)

theorem scaledPairedConnection_def (h : ℝ) (Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    scaledPairedConnection e h Η y =
      familyNormalModelConnection e 0 (fun p ↦ Η (h • p.1, p.2)) (h⁻¹ • y) :=
  (rfl)

/-- The connection at scale `h ≠ 0` of a paired family on a vector `v`:
`Η₀ ⟪e₀, v⟫ - Η₁ ⟪e₁, v⟫` at `(w(y), z(y) / h)`. -/
@[simp]
theorem scaledPairedConnection_apply (hh : h ≠ 0) (Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4))
    (y v : V) :
    scaledPairedConnection e h Η y (fun _ ↦ v) =
      Η (baseCoord e y, h⁻¹ • normalCoord e y) 0 * ⟪e 0, v⟫ -
        Η (baseCoord e y, h⁻¹ • normalCoord e y) 1 * ⟪e 1, v⟫ := by
  rw [scaledPairedConnection_def, familyNormalModelConnection_apply, map_smul, map_smul,
    smul_inv_smul₀ hh]
  simp

/-- **Blowing up the connection at scale `h` of a paired family.** Pulling it back along
`z ↦ h • z`, as a connection, gives the connection of the paired family `(w, z) ↦ h Η (h w, z)` at
the unit scale. -/
theorem scaledPairedConnection_blowUp (hh : h ≠ 0) :
    (fun z ↦ h • scaledPairedConnection e h Η (h • z)) =
      familyNormalModelConnection e 0 (fun p ↦ h • Η (h • p.1, p.2)) := by
  have hc := familyNormalModelConnection_smul (e := e) h 0 fun p ↦ Η (h • p.1, p.2)
  rw [smul_zero] at hc
  funext z
  rw [scaledPairedConnection_def, inv_smul_smul₀ hh, ← Pi.smul_def, hc, Pi.smul_apply]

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
/-- **Along a holomorphic divisor the corrected moving vortices have residual `O(h³)`.** Let
`0 < h ≤ 1`, `m ≥ 1`, and let `σ : ℂ → ℂᵐ` be differentiable with `∂_s σ + i ∂_t σ = 0`
everywhere and with differentiable gauge-velocity correction `Η`, whose normal base coupling
`N = normalBaseCoupling (D_w Η)`, read at the coordinates `(w, z)`, is of class `C^(s-1)` with
square-integrable derivatives through order `s - 1`. With no forcing, the physical section at scale
`h` at the pair of the moving normalized vortices and the increments `(b_Η, 0)` satisfies
`‖S_h(b_Η, 0)‖_(F_(r,s-1))² ≤ 4 h⁶ ‖N‖_(F_(1,s-1))²`: the correction removes the term of order `h²`
of the uncorrected residual (`rescaledTargetNormSq_flatPhysicalSection_scaledFamily_zero_zero_le`),
which along a holomorphic divisor is the gauge part `d₀ u(∂_s σ) + J d₀ u(∂_t σ)` of the base
coupling. -/
theorem rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le
    (s : ℕ) (hh : 0 < h) (hh₁ : h ≤ 1) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) (hσ : Differentiable ℝ σ)
    (hσ' : ∀ w, fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0)
    (hΗ : Differentiable ℝ (gaugeVelocityCorrection hm σ))
    (hN : ContDiff ℝ (s - 1 : ℕ) fun y ↦ normalBaseCoupling
      (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y)))
    (hNm : ∀ j < s, MeasureTheory.MemLp (iteratedFDeriv ℝ j fun y ↦ normalBaseCoupling
      (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y))) 2) :
    rescaledTargetNormSq s h (fun y ↦ flatPhysicalSection o ρ e hkl h J.kahlerForm 0
        (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
        (scaledPairedConnection e h (gaugeVelocityCorrection hm σ)) 0 y) ≤
      4 * h ^ 6 * rescaledTargetNormSq s 1 fun y ↦ normalBaseCoupling
        (fderiv ℝ (fun w ↦ gaugeVelocityCorrection hm σ (w, normalCoord e y)) (baseCoord e y)) := by
  -- The divisor is holomorphic, so the kernel field of the slow defect vanishes.
  have hK : (fun y ↦ ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
      (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
        ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) = 0 := by
    funext y
    simp [hσ' (baseCoord e y)]
  have hKm (j : ℕ) : MeasureTheory.MemLp (iteratedFDeriv ℝ j
      fun y ↦ ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
        (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
          ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y)) 2 := by
    rw [hK, iteratedFDeriv_zero]
    exact MeasureTheory.MemLp.zero
      (ε := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ V) (EuclideanSpace ℝ (Fin 4)))
  have hle :=
    sqrt_rescaledTargetNormSq_flatPhysicalSection_normalizedVortex_gaugeVelocityCorrection_le
      hQ hkl he h₀ h₂ hρ hu₀ hm s hh hh₁ hW hu₀₁ hσ hΗ (by rw [hK]; exact contDiff_const)
      (fun j _ ↦ hKm j) hN hNm
  rw [hK, rescaledTargetNormSq_zero, Real.sqrt_zero, zero_add,
    Real.sqrt_le_left (by positivity)] at hle
  refine hle.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (rescaledTargetNormSq_nonneg s 1 _)]
  ring

end Scaled

end TauCeti.SeibergWitten
