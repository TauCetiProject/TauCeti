/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SpinCConnection
import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Manifold
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Complexification

/-!
# Taubes's identity `D_{A₀} u₀ = 0` on the canonical `Spinᶜ` structure

Let `B` be a Riemannian four-manifold with an orthogonal almost complex structure `J`, Kähler form
`ω(a, b) = ⟪J a, b⟫`, and canonical `Spinᶜ` structure `s_ω`
(`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`), with half-spinor bundles `W⁺` and `W⁻`
and canonical spinor `u₀` (`TauCeti.OrthonormalFrameBundle.canonicalSpinor`), the unit section of
the trivial summand of `W⁺ = 1 ⊕ K⁻¹`. A metric connection `∇` on `TB` and a connection `A'` on the
determinant circle bundle give the `Spinᶜ` connection on `W^±` and the chiral Dirac operator
`D⁺ : Γ(W⁺) → Γ(W⁻)` (`TauCeti.SpinCStructure.halfSpinorDiracOperator`). Taubes's canonical
connection `A₀` is the circle connection for which `∇_{A₀} u₀` has no component along the complex
line `ℂ u₀`, that is for which the phase form `⟪i u₀, ∇ u₀⟫` of `u₀` vanishes. This file proves
Taubes's identity on these bundles: where `∇` is torsion free and `dω = 0`,

`D⁺_{A₀} u₀ = 0`.

## Main results

* `TauCeti.OrthonormalFrameBundle.diracOperator_unitSectionConnection_canonicalSpinor_eq_zero`:
  the Dirac operator `W⁺ → W⁻` of the `Spinᶜ` connection twisted to be adapted to `u₀`
  (`CovariantDerivative.unitSectionConnection`), which is the connection of `A₀`, vanishes on `u₀`
  at a point `x` where `∇` is torsion free and the Kähler form is closed.
* `TauCeti.OrthonormalFrameBundle.`
  `halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero`: if the phase form of
  `u₀` for `A'` vanishes at such a point `x`, then `D⁺_{A'} u₀ = 0` at `x`.
* `TauCeti.OrthonormalFrameBundle.`
  `halfSpinorDiracOperator_add_mpullback_proj_mapCoeff_canonicalSpinor_eq_zero`: for any circle
  connection `A'` with phase form `θ` of `u₀` at such a point `x`, the translate
  `A₀ = A' - 2 i θ` has `D⁺_{A₀} u₀ = 0` at `x`. When `θ` is the phase form everywhere, `A₀` is
  Taubes's canonical connection.

The proof reads the bundle data at `x` in a unitary frame `p`, through the frame `[p, 1]` of
`s_ω`, and applies the identity for an abstract Clifford multiplication
`TX → Hom(V, V')` (`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`) with
`V = W⁺` and `V' = W⁻`. Its inputs on the spinor bundles are: the Leibniz rule of Clifford
multiplication for the `Spinᶜ` connections
(`TauCeti.SpinCStructure.covariantDerivative_cliffordMul_connectionForm`); the complex linearity of
the `Spinᶜ` connections, which makes multiplication by `i` parallel
(`TauCeti.AssociatedBundle.hom_smulIEquiv_eq_zero`); the canonical line written with
vectors, `c(J v) u₀ = i c(v) u₀`
(`TauCeti.OrthonormalFrameBundle.cliffordMul_apply_apply_canonicalSpinor`); and, in the frame
`[p, 1]`, Clifford multiplication by the vector frame (`TauCeti.SpinCStructure.cliffordMul_mk`),
which carries `J` to the model complex structure
(`TauCeti.OrthonormalFrameBundle.vectorFrame_canonicalSpinCStructureInl_apply_apply`), and the
model spinor `u` of `u₀` (`TauCeti.OrthonormalFrameBundle.canonicalSpinor_eq_mk`).

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace Topology

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCanonicalDirac {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

/-! ### Half-spinors read in a frame -/

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}
  (s : SpinCStructure F E 4) {x : X}

variable (o hQ b ρ hρ ε) in
/-- A half-spinor at `x` read in the frame `p` of the principal bundle, as a vector of the model
Clifford module `W`: the real isometry `[p, ψ] ↦ ψ` into the `ε`-eigenspace of the chirality. -/
private def frameSpinor (p : s.P x) : s.halfSpinorBundle o hQ b ρ hρ ε x →ₗᵢ[ℝ] W where
  toLinearMap := ((Module.End.eigenspace (ρ (chirality Q o)) ε).subtype ∘ₗ
    (toEigenspace (o := o) (hQ := hQ) (b := b) (hρ := hρ) (ε := ε)).toLinearEquiv.toLinearMap ∘ₗ
      (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p).symm.toLinearEquiv.toLinearMap)
    |>.restrictScalars ℝ
  norm_map' ψ := by
    simp only [LinearMap.coe_restrictScalars, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      Submodule.norm_coe, LinearIsometryEquiv.norm_map]

/-- In its own frame, `[p, ψ]` is read as the model half-spinor `ψ`. -/
private theorem frameSpinor_mk (p : s.P x) (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    frameSpinor o hQ b ρ hρ ε s p (AssociatedBundle.mk SpinC p ψ) = (toEigenspace ψ : W) := by
  rw [← AssociatedBundle.mkLinearIsometryEquiv_apply (𝕜 := ℂ)]
  simp [frameSpinor]

/-- Reading a half-spinor in a frame is complex linear. -/
private theorem frameSpinor_smul (p : s.P x) (z : ℂ) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    frameSpinor o hQ b ρ hρ ε s p (z • ψ) = z • frameSpinor o hQ b ρ hρ ε s p ψ := by
  simp [frameSpinor]

/-- In the frame `p`, Clifford multiplication by `v` is model Clifford multiplication by the vector
frame `κ_p v`. -/
private theorem frameSpinor_cliffordMul {ε' : ℂ} (hε : ε' = -ε) (p : s.P x) (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    frameSpinor o hQ b ρ hρ ε' s p (s.cliffordMul o hQ b ρ hρ hε x v ψ) =
      ρ (ι Q (s.vectorFrame b p v)) (frameSpinor o hQ b ρ hρ ε s p ψ) := by
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p).surjective ψ
  rw [AssociatedBundle.mkLinearIsometryEquiv_apply, cliffordMul_mk, frameSpinor_mk, frameSpinor_mk,
    coe_toEigenspace_cliffordMul]

end TauCeti.SpinCStructure

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {J : ∀ x : B, TangentSpace IB x ≃ₗᵢ[ℝ] TangentSpace IB x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TangentBundle IB B ↦ (⟨v.proj, J v.proj v.snd⟩ : TangentBundle IB B))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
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
local instance finiteDimensionalCanonicalDiracModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  [ContMDiffFiberBundle ∞ SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle
      (spinCDetCircleBundle 4 hpos (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

include hJV hu in
/-- **Taubes's identity `D⁺_{A₀} u₀ = 0` for the adapted connection.** Let `∇` be a metric
connection on the tangent bundle of an almost Hermitian four-manifold, torsion free at `x`, with
Kähler form `φ(a, b) = ⟪J a, b⟫` near `x` closed at `x`, and let `A'` be a connection on the
determinant circle bundle of the canonical `Spinᶜ` structure. Twist the `Spinᶜ` connection of `∇`
and `A'` on `W⁺` so that it is adapted to the canonical spinor `u₀`
(`CovariantDerivative.unitSectionConnection`, with multiplication by `i` as complex structure):
this is the connection of Taubes's canonical connection `A₀`
(`TauCeti.OrthonormalFrameBundle.`
`exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor`). Then its
Dirac operator `∑ₖ c(eₖ) ∇_{eₖ}` into `W⁻` vanishes on `u₀` at `x`.

The model data are those of the canonical spinor: a unit model spinor `u` on the canonical line of
the model complex structure `JV`, whose positive half-spinors have complex dimension two, and a
unitary model frame `e` positively oriented for `o` when read in `V` through `b`. -/
theorem diracOperator_unitSectionConnection_canonicalSpinor_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o) (hu₁ : ‖u‖ = 1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') {x : B} (htor : cov.torsion x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (EB →L[ℝ] EB)
      (E := fun z : B ↦ TangentSpace IB z →L[ℝ] TangentSpace IB z) y
        (J y : TangentSpace IB y →L[ℝ] TangentSpace IB y)) x)
    {φ : RoughForm IB B ℝ 2}
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪J y a, b⟫) (hdφ : mextDeriv φ x = 0) :
    (CovariantDerivative.unitSectionConnection
        (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
          ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
            (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A'))
        (fun y ↦ (Complex.smulIEquiv ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
          ).halfSpinorBundle o hQ b ρ hρ 1 y)).toContinuousLinearMap)
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u)).diracOperator
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMulL o hQ b ρ hρ rfl)
      (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x = 0 := by
  have hA := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).isConnectionForm_connectionForm hs _ A'
    (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA'
  have := AssociatedBundle.contMDiffVectorBundle (n := 1) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P) (F := o.HalfSpinModel hQ b ρ hρ 1)
  have := AssociatedBundle.contMDiffVectorBundle (n := 1) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P) (F := o.HalfSpinModel hQ b ρ hρ (-1))
  -- Read the data at `x` in the frame `[p, 1]` of a unitary frame `p`, with the model frame `e`
  -- carried to `V`, and apply the identity for the Clifford multiplication `W⁺ → W⁻`.
  obtain ⟨p⟩ : Nonempty ((unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) := ⟨Classical.arbitrary _⟩
  set p' := canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p
  refine diracOperator_unitSectionConnection_self_eq_zero (U := V) (e := e.map b.repr.symm)
    (J₀ := JV) (F' := o.HalfSpinModel hQ b ρ hρ (-1))
    (cov' := AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ (-1))
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
        (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A'))
    (J' := fun y ↦ (Complex.smulIEquiv _).toContinuousLinearMap) hQ ?_ ?_ ?_ he hρ hW ?_ hcov htor
    ?_ ?_ ?_ ?_ hJT ?_ hφ hφJ hdφ ?_ ?_ ?_
    ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).vectorFrame b p')
    (SpinCStructure.frameSpinor o hQ b ρ hρ 1 _ p')
    (SpinCStructure.frameSpinor o hQ b ρ hρ (-1) _ p') ?_ ?_ ?_ ?_ ?_
  · rw [Fact.out (p := finrank ℝ V = 4)]
  · rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₀]
  · rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₂]
  · exact AssociatedBundle.isMetricCompatible_covariantDerivative hA
  · intro Y ψ hY hψ w
    simpa only [SpinCStructure.cliffordMulL_apply_apply] using
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).covariantDerivative_cliffordMul_connectionForm
        hs A' cov hcov hA' rfl hY hψ w
  · exact fun hY hψ ↦ (((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).contMDiff_cliffordMulL
      (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (ε := 1) hs rfl x).mdifferentiableAt
        (by simp)).clm_bundle_apply₂ hY hψ
  · exact (contMDiff_smulIEquiv_bundle (n := 1) x).mdifferentiableAt one_ne_zero
  · exact AssociatedBundle.hom_smulIEquiv_eq_zero _ x
  · exact fun y ↦ by ext v; simp [hJ₂]
  · exact (contMDiff_canonicalSpinor (n := 1) hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
      x).mdifferentiableAt one_ne_zero
  · exact .of_forall fun y ↦ (norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ y).trans hu₁
  · refine .of_forall fun y v ↦ ?_
    simpa [SpinCStructure.cliffordMulL_apply_apply] using
      cliffordMul_apply_apply_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu v
  · intro v ψ
    rw [SpinCStructure.cliffordMulL_apply_apply]
    exact SpinCStructure.frameSpinor_cliffordMul _ rfl p' v ψ
  · exact fun ψ ↦ by simp [SpinCStructure.frameSpinor_smul]
  · exact fun ψ ↦ by simp [SpinCStructure.frameSpinor_smul]
  · exact vectorFrame_canonicalSpinCStructureInl_apply_apply hJ hJ₂ hJ₀ hF e h₀ h₂ b hJV p
  · rw [canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu p,
      SpinCStructure.frameSpinor_mk, positiveHalfSpinors_eq_eigenspace]
    exact (toEigenspace u).property

include hJV hu in
/-- **Taubes's identity `D⁺_{A₀} u₀ = 0`.** Under the hypotheses of
`TauCeti.OrthonormalFrameBundle.diracOperator_unitSectionConnection_canonicalSpinor_eq_zero`, if
the phase form `⟪i u₀, ∇ u₀⟫` of the canonical spinor for the `Spinᶜ` connection of `∇` and of the
circle connection `A'` vanishes at `x`, that is if `A'` is adapted to `u₀` at `x`, then the chiral
Dirac operator `D⁺_{A'}` (`TauCeti.SpinCStructure.halfSpinorDiracOperator`) vanishes on `u₀` at
`x`. -/
theorem halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o) (hu₁ : ‖u‖ = 1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') {x : B} (htor : cov.torsion x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (EB →L[ℝ] EB)
      (E := fun z : B ↦ TangentSpace IB z →L[ℝ] TangentSpace IB z) y
        (J y : TangentSpace IB y →L[ℝ] TangentSpace IB y)) x)
    {φ : RoughForm IB B ℝ 2}
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪J y a, b⟫) (hdφ : mextDeriv φ x = 0)
    (hθ : (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
        (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A')).phaseForm
          (fun y ↦ (Complex.smulIEquiv ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
            ).halfSpinorBundle o hQ b ρ hρ 1 y)).toContinuousLinearMap)
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x = 0) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorDiracOperator o hQ b ρ hρ hs A' cov
      rfl hcov (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x = 0 := by
  rw [SpinCStructure.halfSpinorDiracOperator_def, CovariantDerivative.diracOperator_def,
    ← CovariantDerivative.unitSectionConnection_apply_of_phaseForm_eq_zero _ _ _ hθ,
    ← CovariantDerivative.diracOperator_def]
  exact diracOperator_unitSectionConnection_canonicalSpinor_eq_zero hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ
    hρ hJV hu hs A' cov hW he hu₁ hcov hA' htor hJT hφ hφJ hdφ

open SpinCStructure in
include hJV hu in
/-- **Taubes's identity `D⁺_{A₀} u₀ = 0` for the canonical connection.** Under the hypotheses of
`TauCeti.OrthonormalFrameBundle.diracOperator_unitSectionConnection_canonicalSpinor_eq_zero`, let
`θ` be a one-form whose value at `x` is the phase form `⟪i u₀, ∇ u₀⟫` of the canonical spinor for
the `Spinᶜ` connection of `∇` and of a circle connection `A'`. Translating `A'` by `i (-2 θ)`
(`realToCircleLieAlgebra`), which changes the connection on the determinant line by `-2 i θ` and
the `Spinᶜ` connection on spinors by `-i θ`, makes the chiral Dirac operator vanish on `u₀` at
`x`. When `θ` is the phase form at every point, as for the smooth one-form of
`TauCeti.OrthonormalFrameBundle.`
`exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor`, the
translate is Taubes's canonical connection `A₀`, and `D⁺_{A₀} u₀ = 0` wherever `∇` is torsion free
and `dω = 0`. -/
theorem halfSpinorDiracOperator_add_mpullback_proj_mapCoeff_canonicalSpinor_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hu₁ : ‖u‖ = 1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (θ : SmoothForm IB B ℝ 1) {x : B}
    (hθ : ∀ v : TangentSpace IB x, θ.val x ![v] =
      (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
        ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A')).phaseForm
            (fun y ↦ (Complex.smulIEquiv ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
              ).halfSpinorBundle o hQ b ρ hρ 1 y)).toContinuousLinearMap)
            (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x v)
    (htor : cov.torsion x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (EB →L[ℝ] EB)
      (E := fun z : B ↦ TangentSpace IB z →L[ℝ] TangentSpace IB z) y
        (J y : TangentSpace IB y →L[ℝ] TangentSpace IB y)) x)
    {φ : RoughForm IB B ℝ 2}
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪J y a, b⟫) (hdφ : mextDeriv φ x = 0) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorDiracOperator o hQ b ρ hρ hs
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • θ))) cov
      rfl hcov (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x = 0 := by
  refine halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero hJ hJ₂ hJ₀ hF e h₀ h₂
    o hQ b ρ hρ hJV hu hs _ cov hW he hu₁ hcov (hA'.add_mpullback_proj _) htor hJT hφ hφJ hdφ ?_
  -- The translate changes the phase form of the unit spinor `u₀` by `-θ`.
  ext v
  have hθv := hθ v
  rw [CovariantDerivative.phaseForm_apply_eq_im_inner _ _ _ (fun y ψ ↦ by simp) x v] at hθv
  rw [CovariantDerivative.phaseForm_apply_eq_im_inner _ _ _ (fun y ψ ↦ by simp) x v,
    covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂) hs
      (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A' ((-2 : ℝ) • θ)
      (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) v,
    inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_canonicalSpinor, hu₁,
    Complex.add_im, ← hθv]
  simp
  ring

end TauCeti.OrthonormalFrameBundle
