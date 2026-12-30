/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Projection
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.WallCoordinate
import TauCeti.Analysis.PDE.SeibergWitten.WallCoordinate
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

/-!
# Large-parameter solutions on a symplectic four-manifold are irreducible

Let `(X, g, j)` be a closed connected Riemannian four-manifold with an orthogonal almost complex
structure whose Kähler form `ω` is closed, with its canonical `Spinᶜ` structure `s_ω`. Let `E` be a
Hermitian line over `X`. Taubes's perturbation `η_r = F_{A₀}⁺ - (r / 4) ω`
(`TauCeti.OrthonormalFrameBundle.canonicalPerturbation`) is used for the Seiberg–Witten equations of
every twist `s_ω ⊗ E`, not only for `s_ω` itself. The wall coordinate of `η_r + ρ` for `s_ω ⊗ E` is
`(r / 4) ‖ω‖₂² - 4π ∫_{PD(c₁(E))} ω - ∫_X ⟨ρ, ω⟩ vol`
(`TauCeti.SpinCStructure.integralTopForm_inner_circleCurvature_twist_sub_eq`), so it is positive at
large `r`, uniformly in forcings `ρ` with bounded `L²` norm.

This file draws the consequence for the equations themselves: for `r ≥ r₀`, a solution `(A, ψ)` of
the curvature equation `F_A⁺ = q(ψ) + η_r + ρ` on `s_ω ⊗ E` is irreducible, that is, `ψ` is not
identically zero
(`exists_forall_ge_exists_halfSpinor_ne_zero_of_selfDualPart_circleCurvature_twist_eq`). The Dirac
equation is not needed. The threshold `r₀` is chosen after the geometry, `E`, the reference
connection `A₀` and the bound for `ρ`, and is uniform in `ρ`, the solution connection `A` and the
spinor `ψ`. The orientation of `X` is the one induced by `s_ω` when the model frame `e` is positive
for the model orientation `o`.

## Main results

* `TauCeti.OrthonormalFrameBundle.alternatingFormEquiv_canonicalPerturbation`: Taubes's
  perturbation is the two-form `F_A⁺ - (r / 4) ω`.
* `TauCeti.OrthonormalFrameBundle.kahlerTwoForm_mem_selfDualForms`: the Kähler form is self-dual for
  the orientation induced by `s_ω`, when the model frame `e` is positive for `o`.
* `TauCeti.OrthonormalFrameBundle.`
  `exists_forall_ge_exists_halfSpinor_ne_zero_of_selfDualPart_circleCurvature_twist_eq`: solutions
  at large `r` are irreducible.

## Smoothness assumptions

Every result of this file except the self-duality of the Kähler form assumes that the principal
bundle of `s_ω` is smooth. Taubes's 1994 paper does not make this assumption, and the library does
not yet prove it, although `j` is smooth here. The module docstring of
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Dirac` explains why. The irreducibility
theorem also assumes that the principal bundle of `s_ω ⊗ E` is smooth, which follows from the first
assumption when the circle bundle of `E` is smooth
(`TauCeti.SpinCStructure.instContMDiffFiberBundleTwist`).

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {j : SmoothAlmostComplexStructure IB B}
  (hj : ∀ x (v w : TangentSpace IB x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ EB = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalChamberModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance factFinrankTangentSpaceCanonicalChamber (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The canonical `Spinᶜ` structure of `(B, j)`, abbreviated in this file. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : B ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- The orientation of `T_x B` induced by the canonical `Spinᶜ` structure. -/
local notation "o[" x "]" => OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
  (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

variable {oX : Manifold.Orientation IB B (Fin (2 + 2))}
  [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC]
  {A₀ : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}

omit [Fact (finrank ℝ V = 4)] in
/-- **Taubes's perturbation as a two-form**: when the canonical `Spinᶜ` structure induces the
orientation of `X`, the two-form of the two-vector `η_r` is `F_A⁺ - (r / 4) ω`, for the curvature
form `F` of the connection, `F_A = i F`, and the Kähler form `ω` of `j`.

The principal bundle of the canonical `Spinᶜ` structure is assumed smooth, which the library does
not yet prove; see the module docstring. -/
theorem alternatingFormEquiv_canonicalPerturbation [IB.Boundaryless]
    (hoX : ∀ x, o[x] = oX.orientationAt x)
    (hA₀ : IsConnectionForm A₀) (r : ℝ) (x : B) :
    alternatingFormEquiv (TangentSpace IB x) 2
        (canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ r x) =
      (SmoothForm.selfDualPart oX hA₀.circleCurvature - (r / 4) • j.kahlerTwoForm hj).val x := by
  let := oX.fact_finrank_tangentSpace x
  refine (LinearEquiv.eq_symm_apply _).1 ?_
  rw [canonicalPerturbation_def, hoX x, Submodule.coe_sub, Pi.sub_apply, map_sub,
    SmoothForm.alternatingFormEquiv_symm_selfDualPart, Submodule.coe_smul, Pi.smul_apply,
    LinearEquiv.map_smul, j.alternatingFormEquiv_symm_kahlerTwoForm hj]

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))

omit [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC] in
include hJV in
/-- **The Kähler form is self-dual** for the orientation induced by the canonical `Spinᶜ` structure,
when the frame `e` of the model is positive for `o`. -/
theorem kahlerTwoForm_mem_selfDualForms (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, o[x] = oX.orientationAt x) :
    j.kahlerTwoForm hj ∈ SmoothForm.selfDualForms oX := by
  refine SmoothForm.mem_selfDualForms.2 (Subtype.ext (funext fun x ↦ ?_))
  let := oX.fact_finrank_tangentSpace x
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, j.kahlerTwoForm_apply hj,
    Orientation.formHodgeStar_alternatingFormEquiv, ← hoX x]
  exact congrArg _ (hodgeStar_kahlerForm _ _ hJ₀ hF e h₀ h₂ o b hJV
    (hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he) fun v ↦ by simp)

variable [IB.Boundaryless] [T2Space B] [CompactSpace B] [ConnectedSpace B] [ChartedSpace EB B]
  (L : B → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ SpinC (SpinCStructure.twist L
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂)).P IB IC]

include hJV in
/-- **Solutions at large parameter are irreducible.** Let `(X, g, j)` be a closed connected
Riemannian four-manifold with an orthogonal almost complex structure and closed Kähler form `ω`,
oriented by its canonical `Spinᶜ` structure `s_ω` when the model frame `e` is positive for `o` (so
that this is the orientation defined by `j`), let `E` be the Hermitian line of a circle bundle
`L`, let `A₀` be a connection on the determinant circle bundle of `s_ω`, and `c` a real number.
There is `r₀ > 0` such that for all `r ≥ r₀` and all two-forms `ζ` with `∫_X |ζ|² vol ≤ c`, every
connection `A` on the determinant circle bundle of `s_ω ⊗ E` and positive half-spinor `ψ` with

`F_A⁺ = q(ψ) + η_r + ζ`, `η_r = F_{A₀}⁺ - (r / 4) ω`,

have `ψ x ≠ 0` for some `x`. The Dirac equation is not assumed.

The principal bundles of `s_ω` and of `s_ω ⊗ E` are assumed smooth, which the library does not yet
prove for `s_ω`; see the module docstring. -/
theorem exists_forall_ge_exists_halfSpinor_ne_zero_of_selfDualPart_circleCurvature_twist_eq
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, o[x] = oX.orientationAt x) (hω : (j.kahlerTwoForm hj).IsClosed)
    (hA₀ : IsConnectionForm A₀) (c : ℝ) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ∀ ζ : SmoothForm IB B ℝ 2,
      integralTopForm oX (fun x ↦ alternatingFormInner (TangentSpace IB x) 2 (ζ.val x) (ζ.val x) •
        riemannianVolumeForm oX x) ≤ c →
      ∀ (A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
          (spinCDetCircleBundle 4 hpos (SpinCStructure.twist L 𝔰).P)) (EuclideanSpace ℝ (Fin 1)) 1)
        (hA : IsConnectionForm A)
        (ψ : ∀ x, (SpinCStructure.twist L 𝔰).halfSpinorBundle o hQ b ρ hρ 1 x),
        (∀ x, (SmoothForm.selfDualPart oX hA.circleCurvature).val x =
          alternatingFormEquiv (TangentSpace IB x) 2
            ((SpinCStructure.twist L 𝔰).quadraticTwoForm o hQ b ρ hρ x (ψ x) +
              canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ r x) + ζ.val x) →
        ∃ x, ψ x ≠ 0 := by
  have hsd := kahlerTwoForm_mem_selfDualForms hj hJ₀ hF e h₀ h₂ o b hJV he hoX
  have : Nontrivial EB := Module.nontrivial_of_finrank_pos (R := ℝ) (hF ▸ four_pos)
  have hne := j.kahlerTwoForm_ne_zero hj
  obtain ⟨r₀, hr₀, h⟩ :=
    SpinCStructure.exists_forall_ge_mul_div_le_integralTopForm_inner_circleCurvature_twist_sub
      𝔰 L hF oX (γ := ⟨_, hω.mem_closedForms⟩) hsd (fun h ↦ hne (congrArg Subtype.val h)) c
  refine ⟨r₀, hr₀, fun r hr ζ hζ A hA ψ hcurv ↦ ?_⟩
  by_contra! hψ
  have hzero := integralTopForm_inner_sub_eq_zero_of_selfDualPart_eq oX (F := hA.circleCurvature)
    (η := SmoothForm.selfDualPart oX hA₀.circleCurvature - (r / 4) • j.kahlerTwoForm hj + ζ) hsd
    (Subtype.ext (funext fun x ↦ by
      rw [hcurv x, hψ x, SpinCStructure.quadraticTwoForm_zero, zero_add,
        alternatingFormEquiv_canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hoX hA₀ r x,
        Submodule.coe_add, Pi.add_apply]))
  have hle := h r hr ζ hζ A₀ hA₀ A hA
  rw [hzero] at hle
  have hγ := SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_pos oX rfl
    (α := j.kahlerTwoForm hj) (by simp [compactlySupportedForms_eq_top]) hne
  nlinarith [mul_pos (hr₀.trans_le hr) hγ]

end TauCeti.OrthonormalFrameBundle
