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
# Taubes's identity and the projected Dirac equation on the canonical `Spinᶜ` structure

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

**The projected Dirac equation.** Taubes writes a positive spinor as `α u₀ + β`, with `α` a
complex function, and the circle connection as `A = A₀ + 2 i a` for a real one-form `a`, which
changes the `Spinᶜ` connection on `W⁺` by `i a`. Since `D⁺_{A₀} u₀ = 0`, the Dirac equation
`D⁺_A (α u₀ + β) = 0` sees `α` only through the complex-antilinear part `∂bar_a α` of its
covariant derivative `dα + i a α`, and gives `2 ‖∂bar_a α‖ = ‖D⁺_A β‖` at every point where `∇` is
torsion free and `dω = 0`. Hence `‖∂bar_a α‖ ≤ |∇_A β|`, the pointwise Dirac bound
`|∂bar_a α| ≤ c (|∇_A β| + |β|)` of Taubes's large-parameter analysis, with `c = 1`. This is the
abstract projected Dirac equation
`TauCeti.SeibergWitten.two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero` with
`V = W⁺` and `V' = W⁻`, read in the same frame `[p, 1]` as Taubes's identity.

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
* `TauCeti.OrthonormalFrameBundle.`
  `phaseForm_covariantDerivative_add_mpullback_proj_mapCoeff_canonicalSpinor_eq_zero`: the
  translate `A' - 2 i θ` is adapted to `u₀` at `x`.
* `TauCeti.OrthonormalFrameBundle.`
  `covariantDerivative_add_mpullback_proj_mapCoeff_two_smul_apply_eq_unitSectionConnection_add`:
  for `A'` adapted to `u₀` at `x`, the `Spinᶜ` connection of `A' + 2 i a` on `W⁺` is at `x` the
  connection adapted to `u₀` twisted by `i a`.
* `TauCeti.OrthonormalFrameBundle.`
  `two_mul_norm_eq_norm_halfSpinorDiracOperator_of_halfSpinorDiracOperator_add_eq_zero`: for a
  circle connection `A'` adapted to `u₀` at `x` and `A = A' + 2 i a`, a solution of
  `D⁺_A (α u₀ + β) = 0` at `x` has `2 ‖∂bar_a α‖ = ‖D⁺_A β‖` there.
* `TauCeti.OrthonormalFrameBundle.norm_le_sqrt_sum_norm_sq_of_halfSpinorDiracOperator_add_eq_zero`:
  the resulting bound `‖∂bar_a α‖ ≤ (∑ₖ ‖∇_(A, eₖ) β‖²)^(1/2)` in every orthonormal frame `e`.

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
`[p, 1]`, with half-spinors read as model vectors (`TauCeti.SpinCStructure.halfSpinorFrame`),
Clifford multiplication by the vector frame
(`TauCeti.SpinCStructure.halfSpinorFrame_cliffordMulL`), which carries `J` to the model complex
structure
(`TauCeti.OrthonormalFrameBundle.vectorFrame_canonicalSpinCStructureInl_apply_apply`), and the
positive model half-spinor of `u₀`
(`TauCeti.OrthonormalFrameBundle.halfSpinorFrame_canonicalSpinor_mem_positiveHalfSpinors`).

## Smoothness assumptions

Every theorem of this file has two hypotheses on the canonical `Spinᶜ` structure itself: its
principal `Spinᶜ(4)`-bundle is smooth (`TauCeti.ContMDiffFiberBundle`, an instance argument), and so
is the map from this bundle to the orthonormal frame bundle (`hs`). They are not hypotheses in
Taubes's 1994 paper, where the metric and the symplectic form determine the `Spinᶜ` structure and
nothing further is assumed of it. They are assumed here because the library does not yet prove them
for `TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`, even for a smooth `J`. The atlas of
its principal bundle comes from the atlas of the unitary frame bundle
(`TauCeti.OrthonormalFrameBundle.unitaryFrameLift`), whose trivializations are picked by
`Exists.choose` among the continuous equivariant ones (`TauCeti.IsLocallyTrivialReduction.atlas`),
so its coordinate changes are only known to be continuous. In this file `J` is only assumed
continuous too, and a proof of the two hypotheses would also need `J` to be smooth.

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
unitary model frame `e` positively oriented for `o` when read in `V` through `b`.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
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
  -- Read the data at `x` in the frame `[p, 1]` of a unitary frame `p`; apply the `W⁺ → W⁻` case.
  obtain ⟨p⟩ : Nonempty ((unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) := ⟨Classical.arbitrary _⟩
  set p' := canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p
  exact diracOperator_unitSectionConnection_self_eq_zero (U := V) (e := e.map b.repr.symm)
    (J₀ := JV) (F' := o.HalfSpinModel hQ b ρ hρ (-1))
    (cov' := AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ (-1))
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
        (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A'))
    (J' := fun y ↦ (Complex.smulIEquiv _).toContinuousLinearMap) (hQ := hQ)
    (hkl := by rw [Fact.out (p := finrank ℝ V = 4)])
    (h₀ := by rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₀])
    (h₂ := by rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₂])
    (he := he) (hρ := hρ) (hW := hW) (htor := htor)
    (hcov := AssociatedBundle.isMetricCompatible_covariantDerivative hA) (hcovT := hcov)
    (hcomp := fun Y ψ hY hψ w ↦ by
      simpa only [SpinCStructure.cliffordMulL_apply_apply] using
        (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
          ).covariantDerivative_cliffordMul_connectionForm hs A' cov hcov rfl hY hψ w)
    (hcd := fun hY hψ ↦ (((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).contMDiff_cliffordMulL
      (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (ε := 1) hs rfl x).mdifferentiableAt
        (by simp)).clm_bundle_apply₂ hY hψ)
    (hJs := (contMDiff_smulIEquiv_bundle (n := 1) x).mdifferentiableAt one_ne_zero)
    (hJpar := AssociatedBundle.hom_smulIEquiv_eq_zero _ x) (hJT := hJT)
    (hJT₂ := fun y ↦ by ext v; simp [hJ₂]) (hφ := hφ) (hφJ := hφJ) (hdφ := hdφ)
    (hu := (contMDiff_canonicalSpinor (n := 1) hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
      x).mdifferentiableAt one_ne_zero)
    (hu₁ := .of_forall fun y ↦ (norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ y).trans hu₁)
    (hcan := .of_forall fun y v ↦ by
      simpa [SpinCStructure.cliffordMulL_apply_apply] using
        cliffordMul_apply_apply_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu v)
    (τ := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).vectorFrame b p')
    (κ := SpinCStructure.halfSpinorFrame o hQ b ρ hρ 1 _ p')
    (κ' := SpinCStructure.halfSpinorFrame o hQ b ρ hρ (-1) _ p')
    (hκc := SpinCStructure.halfSpinorFrame_cliffordMulL _ rfl p')
    (hκJ := fun ψ ↦ by simp) (hκJ' := fun ψ ↦ by simp)
    (hτJ := vectorFrame_canonicalSpinCStructureInl_apply_apply hJ hJ₂ hJ₀ hF e h₀ h₂ b hJV p)
    (hu₀ := halfSpinorFrame_canonicalSpinor_mem_positiveHalfSpinors hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ
      hρ hJV hu p)

include hJV hu in
/-- **Taubes's identity `D⁺_{A₀} u₀ = 0`.** Under the hypotheses of
`TauCeti.OrthonormalFrameBundle.diracOperator_unitSectionConnection_canonicalSpinor_eq_zero`, if
the phase form `⟪i u₀, ∇ u₀⟫` of the canonical spinor for the `Spinᶜ` connection of `∇` and of the
circle connection `A'` vanishes at `x`, that is if `A'` is adapted to `u₀` at `x`, then the chiral
Dirac operator `D⁺_{A'}` (`TauCeti.SpinCStructure.halfSpinorDiracOperator`) vanishes on `u₀` at
`x`.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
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
/-- **The canonical connection is adapted to the canonical spinor.** Let `θ` be a one-form whose
value at `x` is the phase form `⟪i u₀, ∇ u₀⟫` of the canonical spinor `u₀` for the `Spinᶜ`
connection of `∇` and of a circle connection `A'`. Translating `A'` by `i (-2 θ)`
(`realToCircleLieAlgebra`), which changes the `Spinᶜ` connection on spinors by `-i θ`, makes the
phase form of `u₀` vanish at `x`. When `θ` is the phase form at every point, the translate is
Taubes's canonical connection `A₀`.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
theorem phaseForm_covariantDerivative_add_mpullback_proj_mapCoeff_canonicalSpinor_eq_zero
    (hu₁ : ‖u‖ = 1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (θ : SmoothForm IB B ℝ 1) {x : B}
    (hθ : ∀ v : TangentSpace IB x, θ.val x ![v] =
      (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
        ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A')).phaseForm
            (fun y ↦ (Complex.smulIEquiv ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
              ).halfSpinorBundle o hQ b ρ hρ 1 y)).toContinuousLinearMap)
            (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x v) :
    (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
        (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • θ))))).phaseForm
        (fun y ↦ (Complex.smulIEquiv ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
          ).halfSpinorBundle o hQ b ρ hρ 1 y)).toContinuousLinearMap)
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x = 0 := by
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
  -- What is left is `θ v + Im((-2 θ v) / 2 · i · 1²) = 0`.
  rw [RCLike.ofReal_one, one_pow, mul_one, Complex.mul_I_im, Complex.div_ofNat_re,
    Complex.ofReal_re, zero_apply]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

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
and `dω = 0`.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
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
  exact halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero hJ hJ₂ hJ₀ hF e h₀ h₂
    o hQ b ρ hρ hJV hu hs _ cov hW he hu₁ hcov (hA'.add_mpullback_proj _) htor hJT hφ hφJ hdφ
    (phaseForm_covariantDerivative_add_mpullback_proj_mapCoeff_canonicalSpinor_eq_zero hJ hJ₂ hJ₀
      hF e h₀ h₂ o hQ b ρ hρ hs A' cov hu₁ hcov θ hθ)

open SpinCStructure in
/-- **The twisted canonical connection on `W⁺`.** If the circle connection `A'` is adapted to the
canonical spinor `u₀` at `x`, that is if the phase form `⟪i u₀, ∇ u₀⟫` of `u₀` vanishes at `x`,
then at `x` the `Spinᶜ` connection on `W⁺` of `A' + 2 i a`, for a real one-form `a`, is the
connection `∇'` adapted to `u₀` twisted by `i a`: `∇^{A' + 2 i a}_w σ = ∇'_w σ + a(w) i σ`.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
theorem covariantDerivative_add_mpullback_proj_mapCoeff_two_smul_apply_eq_unitSectionConnection_add
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    {x : B}
    (hθ : (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
        (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A')).phaseForm
          (fun y ↦ (Complex.smulIEquiv ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
            ).halfSpinorBundle o hQ b ρ hρ 1 y)).toContinuousLinearMap)
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x = 0)
    (a : SmoothForm IB B ℝ 1)
    (σ : ∀ y, (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 y)
    (w : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
        ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
          (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
            (SmoothForm.mapCoeff realToCircleLieAlgebra ((2 : ℝ) • a)))) σ x w =
      (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
        ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
            A')).unitSectionConnection
          (fun y ↦ (Complex.smulIEquiv ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
            ).halfSpinorBundle o hQ b ρ hρ 1 y)).toContinuousLinearMap)
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) σ x w +
        a.val x ![w] • Complex.I • σ x := by
  rw [covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂) hs
      (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A' ((2 : ℝ) • a) σ w,
    CovariantDerivative.unitSectionConnection_apply_of_phaseForm_eq_zero _ _ _ hθ]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
  -- The translate by `i (2 a)` acts on spinors by `(2 a(w) / 2) i = a(w) i`.
  rw [← smul_assoc, Complex.real_smul]
  congr 2
  push_cast
  ring

open SpinCStructure in
include hJV hu in
/-- **The projected Dirac equation on the canonical `Spinᶜ` structure.** Under the hypotheses of
`TauCeti.OrthonormalFrameBundle.diracOperator_unitSectionConnection_canonicalSpinor_eq_zero`, let
the circle connection `A'` be adapted to the canonical spinor `u₀` at `x`, that is let the phase
form `⟪i u₀, ∇ u₀⟫` of `u₀` vanish at `x`, as for Taubes's canonical connection `A₀`. Twist it by
a real one-form `a` to `A = A' + 2 i a`, which changes the `Spinᶜ` connection on `W⁺` by `i a`.
Write a positive spinor as `α u₀ + β`, with `α = f + i g`. If it solves the Dirac equation
`D⁺_A (α u₀ + β) = 0` at `x`, then the complex-antilinear part `D` of the covariant derivative
`L = dα + i a α` of `α`, `D w = (L w + i L (J w)) / 2`, satisfies `2 ‖D‖ = ‖D⁺_A β‖` at `x`: this
is the norm form of Taubes's identity `√2 ∂bar_a α = -D⁺_A β`.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
theorem two_mul_norm_eq_norm_halfSpinorDiracOperator_of_halfSpinorDiracOperator_add_eq_zero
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
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x = 0)
    (a : SmoothForm IB B ℝ 1) {f g : B → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x)
    {β : ∀ y, (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 y}
    (hβ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (β y)) x)
    (hdirac : (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorDiracOperator o hQ b ρ hρ
      hs (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra ((2 : ℝ) • a))) cov rfl hcov
      (f • canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u +
        g • (fun y ↦ Complex.I • canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u y) + β)
      x = 0)
    {L D : TangentSpace IB x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv IB f x w - a.val x ![w] * g x,
      mvfderiv IB g x w + a.val x ![w] * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (J x w)) / 2) :
    2 * ‖D‖ = ‖(canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorDiracOperator o hQ b ρ hρ
      hs (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra ((2 : ℝ) • a))) cov rfl hcov β x‖ := by
  -- Read the data at `x` in the frame `[p, 1]` of a unitary frame `p`; apply the `W⁺ → W⁻` case.
  obtain ⟨p⟩ : Nonempty ((unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) := ⟨Classical.arbitrary _⟩
  set p' := canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p
  rw [halfSpinorDiracOperator_def] at hdirac ⊢
  -- Multiplication by `i` on `W⁺`, as the complex structure of the abstract statement.
  have hIu : (fun y ↦ Complex.I • canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u y) =
      fun y ↦ (Complex.smulIEquiv ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂
        ).halfSpinorBundle o hQ b ρ hρ 1 y)).toContinuousLinearMap
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u y) :=
    funext fun y ↦ by simp
  rw [hIu] at hdirac
  exact two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero (U := V)
    (e := e.map b.repr.symm) (J₀ := JV) (hQ := hQ)
    (h₀ := by rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₀])
    (h₂ := by rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₂])
    (hρ := hρ) (JT := fun y ↦ (J y : TangentSpace IB y →L[ℝ] TangentSpace IB y))
    (J' := fun y ↦ (Complex.smulIEquiv _).toContinuousLinearMap)
    (hJs := (contMDiff_smulIEquiv_bundle (n := 1) x).mdifferentiableAt one_ne_zero)
    (hJpar := AssociatedBundle.hom_smulIEquiv_eq_zero _ x)
    (hu := (contMDiff_canonicalSpinor (n := 1) hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
      x).mdifferentiableAt one_ne_zero)
    (hu₁ := (norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ x).trans hu₁)
    (hcan := fun v ↦ by
      simpa [SpinCStructure.cliffordMulL_apply_apply] using
        cliffordMul_apply_apply_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu v)
    (τ := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).vectorFrame b p')
    (κ := SpinCStructure.halfSpinorFrame o hQ b ρ hρ 1 _ p')
    (κ' := SpinCStructure.halfSpinorFrame o hQ b ρ hρ (-1) _ p')
    (hκc := SpinCStructure.halfSpinorFrame_cliffordMulL _ rfl p')
    (hκJ := fun ψ ↦ by simp) (hκJ' := fun ψ ↦ by simp)
    (hτJ := vectorFrame_canonicalSpinCStructureInl_apply_apply hJ hJ₂ hJ₀ hF e h₀ h₂ b hJV p)
    (hu₀ := halfSpinorFrame_canonicalSpinor_mem_positiveHalfSpinors hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ
      hρ hJV hu p)
    (hD₀ := diracOperator_unitSectionConnection_canonicalSpinor_eq_zero hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ
      b ρ hρ hJV hu hs A' cov hW he hu₁ hcov hA' htor hJT hφ hφJ hdφ)
    (b := RoughForm.evalL a.val x)
    (hcov' := fun σ w ↦ by
      rw [RoughForm.evalL_apply,
        covariantDerivative_add_mpullback_proj_mapCoeff_two_smul_apply_eq_unitSectionConnection_add
          hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hs A' cov hcov hθ a σ w]
      simp only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply])
    hf hg hβ hdirac (L := L) (D := D) (fun w ↦ by rw [hL, RoughForm.evalL_apply])
    (fun w ↦ by rw [hD, LinearIsometryEquiv.coe_coe''])

open SpinCStructure in
include hJV hu in
/-- **`|∂bar_a α| ≤ |∇_A β|` on the canonical `Spinᶜ` structure.** Under the hypotheses of
`TauCeti.OrthonormalFrameBundle.`
`two_mul_norm_eq_norm_halfSpinorDiracOperator_of_halfSpinorDiracOperator_add_eq_zero`, among them
the Dirac equation `D⁺_A (α u₀ + β) = 0` at `x` for `A = A' + 2 i a` with `A'` adapted to `u₀` at
`x`, the complex-antilinear part `D` of the covariant derivative `dα + i a α` of `α` is bounded by
the covariant derivative of `β` for the `Spinᶜ` connection of `A`:
`‖D‖ ≤ (∑ₖ ‖∇_(A, e'ₖ) β‖²)^(1/2)` for every orthonormal frame `e'` of the tangent space at `x`.
This is the pointwise Dirac bound `|∂bar_a α| ≤ c (|∇_A β| + |β|)`, with `c = 1`, of Taubes's
large-parameter analysis.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
theorem norm_le_sqrt_sum_norm_sq_of_halfSpinorDiracOperator_add_eq_zero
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
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x = 0)
    (a : SmoothForm IB B ℝ 1) {f g : B → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x)
    {β : ∀ y, (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 y}
    (hβ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (β y)) x)
    (hdirac : (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorDiracOperator o hQ b ρ hρ
      hs (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra ((2 : ℝ) • a))) cov rfl hcov
      (f • canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u +
        g • (fun y ↦ Complex.I • canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u y) + β)
      x = 0)
    {L D : TangentSpace IB x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv IB f x w - a.val x ![w] * g x,
      mvfderiv IB g x w + a.val x ![w] * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (J x w)) / 2)
    (e' : OrthonormalBasis (Fin 4) ℝ (TangentSpace IB x)) :
    ‖D‖ ≤ √(∑ k, ‖AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).connectionForm hs
        (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra ((2 : ℝ) • a)))) β x (e' k)‖ ^ 2) := by
  have heq := two_mul_norm_eq_norm_halfSpinorDiracOperator_of_halfSpinorDiracOperator_add_eq_zero
    hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hs A' cov hW he hu₁ hcov hA' htor hJT hφ hφJ hdφ hθ a
    hf hg hβ hdirac hL hD
  have hle := norm_halfSpinorDiracOperator_le _ hs
    (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
      (SmoothForm.mapCoeff realToCircleLieAlgebra ((2 : ℝ) • a))) cov rfl hcov β x e'
  rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq two_pos.le] at hle
  linarith

end TauCeti.OrthonormalFrameBundle
