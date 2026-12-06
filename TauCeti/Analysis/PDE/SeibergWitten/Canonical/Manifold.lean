/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Dirac
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ExteriorDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm

/-!
# Taubes's identity `D_{A₀} u₀ = 0` on a manifold

Let `X` be a Riemannian four-manifold with an almost complex structure `J` and Kähler form
`ω(a, b) = ⟪J a, b⟫`, and let `V` be a bundle of Clifford modules with Clifford multiplication `c`,
multiplication by `i` given by a parallel field `J_V`, and a metric connection `∇` compatible with
`c` and with a metric connection `∇ᵀ` on `TX`, torsion free at the point considered, such as the
Levi-Civita connection. Taubes's canonical spinor is a unit section `u₀` of the canonical line of
`W⁺`, the `-2i`-eigenline of `c₂(ω)`, and the canonical connection `A₀` is the one for which
`∇_{A₀} u₀` has no component along the complex line `ℂ u₀`, the connection
`∇' = ∇ - ⟪J_V u₀, ∇ u₀⟫ ⊗ J_V` adapted to `u₀`
(`CovariantDerivative.unitSectionConnection`). This file proves Taubes's identity

`D_{A₀} u₀ = 0`  where `dω = 0`

for the Dirac operator `D_{A₀} = ∑ₖ c(eₖ) ∇'_{eₖ}` (`CovariantDerivative.diracOperator`), as a
statement about actual covariant derivatives of sections of `V` and of `TX`
(`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`). The pointwise algebra
is `TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero`, which takes the
derivatives of `u₀` and of `ω` as data; here they are produced from the bundle data.

**The canonical line in vector form.** On a positive half-spinor `u`, the eigenvalue equation
`c₂(ω) u = -2i u` is equivalent to the identity `c(J v) u = i c(v) u` for every tangent vector
`v` (`TauCeti.AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply` and its converse
`TauCeti.AlmostComplexStructure.bivectorExterior_apply_eq_smul_of_ι_one_apply_of_ι_three_apply`).
The vector form involves Clifford multiplication by vectors only, so it is differentiated by the
Leibniz rule of a Clifford-compatible connection alone: along `w`, with `θ = ∇ᵀ_w J`,

`c(θ a) u + c(J a) ∇_w u = J_V c(a) ∇_w u`.

* **Back to two-forms.** Expanding `c₂` in an orthonormal frame,
  `2 c₂(x) z = ∑ⱼ c(eⱼ) c(A eⱼ) z` when `x` represents `⟪A ·, ·⟫`
  (`CliffordAlgebra.two_smul_bivectorExterior_apply_eq_sum`), the differentiated vector
  identity gives the differentiated eigenvalue equation `c₂(Θ) u + c₂(ω) ψ = -2i ψ`, where `Θ`
  represents `⟪θ ·, ·⟫` and `ψ = ∇_w u`
  (`bivectorExterior_apply_add_bivectorExterior_kahlerForm_apply_eq` in
  `TauCeti.AlmostComplexStructure`).
* **Chirality.** Since `ω` is self-dual, `c₂(ω)` kills `W⁻`, so a solution `ψ` of that equation
  is a positive half-spinor
  (`CliffordAlgebra.mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq`): no parallel
  chirality element is assumed.
* **The derivatives of `J` and `ω`.** Since `J² = -1`, `∇ᵀ_w J` anticommutes with `J`
  (`CovariantDerivative.hom_apply_apply_anticomm`), and for a metric `∇ᵀ` the covariant
  derivative of `ω` is `(∇ᵀ_w ω)(a, b) = ⟪(∇ᵀ_w J) a, b⟫`
  (`CovariantDerivative.IsMetricCompatible.continuousAlternatingMap_apply_eq_inner_hom_apply`). At
  a torsion-free point the alternating sum of `∇ᵀω` is `dω`
  (`CovariantDerivative.twoVectorAlternatingSum_eq_mextDeriv`).
* **The adapted connection.** `∇'_w u₀` is orthogonal to `u₀` and to `J_V u₀`
  (`CovariantDerivative.inner_unitSectionConnection_apply_self_eq_zero`,
  `CovariantDerivative.inner_unitSectionConnection_apply_self_apply_eq_zero`), and it still
  satisfies the differentiated vector identity.

Read at the point in a Clifford frame `(τ, κ)` of a model Clifford module, carrying `c` to the
model Clifford multiplication, `J_V` to `i` and `J` to a model complex structure with a positively
oriented unitary frame, these are the hypotheses of the pointwise algebra
(`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq`). No integrability of `J` is
used: only the alternation `dω` of the intrinsic torsion `∇ᵀω` enters.

The construction of the spinor bundle, of `u₀` and of the spin connection of `A₀` of an actual
`Spinᶜ` structure is not done here: the statement is for an abstract Clifford module bundle with a
unit section on its canonical line, as in
`TauCeti.SeibergWitten.roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero`.

## Main results

* `TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`: `D_{A₀} u₀ = 0` at a
  point where `dω = 0`, for the connection adapted to a unit section `u₀` of the canonical line.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open Bundle CliffordAlgebra FiberBundle Filter Module _root_.exteriorPower
open scoped RealInnerProductSpace InnerProductSpace Topology

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} {o : Orientation ℝ U (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) [FiniteDimensional ℂ W] {e : OrthonormalBasis (Fin 4) ℝ U}
  {J₀ : AlmostComplexStructure U}
  (hkl : 2 + 2 = finrank ℝ U) (h₀ : J₀ (e 0) = e 1) (h₂ : J₀ (e 2) = e 3)
  (he : e.toBasis.orientation = o)

/-! ### The identity on a manifold -/

section Manifold

open scoped ContDiff _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
  {JT : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {x : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {cov : _root_.CovariantDerivative I F V}
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}

/-- **The derivative of the canonical-line identity.** If `c(J v) u = J c(v) u` near `x`, for a
connection compatible with `c` and the connection on `TM`, with `J` parallel at `x`, then at `x`
`c((∇_w J) a) u + c(J a) ∇_w u = J c(a) ∇_w u`. -/
private theorem apply_hom_apply_add_apply_eq
    (hcomp : cov.IsCliffordCompatibleAt covT c x)
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x)
    (hcan : ∀ᶠ y in 𝓝 x, ∀ v, c y (JT y v) (u y) = J y (c y v (u y))) (w a : TangentSpace I x) :
    c x (covT.hom covT JT x w a) (u x) + c x (JT x a) (cov u x w) = J x (c x a (cov u x w)) := by
  set Y := extend E a
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E a
  have hJY : MDiffAt (T% fun y ↦ JT y (Y y)) x := hJT.clm_bundle_apply hY
  have h0 : cov (fun y ↦ c y (JT y (Y y)) (u y)) x = cov (fun y ↦ J y (c y (Y y) (u y))) x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem (hcd hJY hu)
      (hcan.mono fun y hy ↦ hy (Y y))
  have h := congrArg (fun L ↦ L w) h0
  beta_reduce at h
  rw [hcomp.leibniz hJY hu w,
    CovariantDerivative.covariantDerivative_clm_apply_of_hom_eq_zero cov cov hJs (hcd hY hu)
      hJpar w, hcomp.leibniz hY hu w,
    CovariantDerivative.covariantDerivative_clm_apply covT covT hJT hY w] at h
  simp only [Y, extend_apply_self, map_add, add_apply] at h
  rw [hcan.self_of_nhds] at h
  linear_combination (norm := module) h

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V]

/-- **The covariant derivative of a closed Kähler form, read through an isometry.** For a metric
connection `∇ᵀ` torsion free at `x` and a two-form `φ(a, b) = ⟪J a, b⟫` near `x` closed at `x`,
the two-vectors `Θ v` reading `∇ᵀ_v φ` through `τ` represent `⟪(∇ᵀ_v J) ·, ·⟫` and have vanishing
alternating sums. -/
private theorem exists_inner_ιMulti_eq_and_twoVectorAlternatingSum_eq_zero
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    {φ : TauCeti.RoughForm I M ℝ 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪JT y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) :
    ∃ Θ : U → ⋀[ℝ]^2 U,
      (∀ v a b, ⟪Θ v, ιMulti ℝ 2 ![a, b]⟫ = ⟪τ (covT.hom covT JT x (τ.symm v) (τ.symm a)), b⟫) ∧
        ∀ a b c, twoVectorAlternatingSum Θ a b c = 0 := by
  set Θ : U → ⋀[ℝ]^2 U := fun v ↦ (TauCeti.alternatingFormEquiv U 2).symm
    ((covT.continuousAlternatingMap (Fin 2) (CovariantDerivative.trivial ℝ) φ x
      (τ.symm v)).compContinuousLinearMap
        (τ.symm.toContinuousLinearEquiv : U →L[ℝ] TangentSpace I x)) with hΘ_def
  have hΘ' (v a b : U) : ⟪Θ v, ιMulti ℝ 2 ![a, b]⟫ =
      covT.continuousAlternatingMap (Fin 2) (CovariantDerivative.trivial ℝ) φ x (τ.symm v)
        ![τ.symm a, τ.symm b] := by
    rw [hΘ_def, TauCeti.inner_alternatingFormEquiv_symm_ιMulti,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> simp
  refine ⟨Θ, fun v a b ↦ ?_, fun a b c ↦ ?_⟩
  · rw [hΘ', hcovT.continuousAlternatingMap_apply_eq_inner_hom_apply hJT hφ hφJ,
      ← τ.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  · rw [covT.twoVectorAlternatingSum_eq_mextDeriv htor hφ (fun a ↦ τ.symm a)
      (fun a b c ↦ hΘ' a b c), hdφ]
    simp

include hQ hkl h₀ h₂ he in
/-- **Taubes's identity `D_{A₀} u₀ = 0` on a manifold.** Let `∇` be a metric connection on a
bundle `V` with Clifford multiplication `c`, compatible at `x` with `c` and a metric connection
`∇ᵀ` on `TX` torsion free at `x`, and let `J_V` be multiplication by `i`, parallel at `x`. Let `J`
be an almost complex structure, with Kähler form `φ(a, b) = ⟪J a, b⟫` near `x` closed at `x`, and
let `u` be a section of unit length near `x` with `c(J v) u = J_V c(v) u`, the canonical line
written with vectors. Read `x` in a Clifford frame `(τ, κ)` of a model Clifford module, in which
`c` is the model Clifford multiplication, `J_V` is `i`, `J` is a model complex structure `J₀` with a
positively oriented unitary frame `e`, and `u x` is a positive half-spinor. Then the Dirac
operator of the connection adapted to `u` (`CovariantDerivative.unitSectionConnection`) vanishes
on `u` at `x`: this is `D_{A₀} u₀ = 0` for Taubes's canonical spinor `u₀` and canonical
connection `A₀`. -/
theorem diracOperator_unitSectionConnection_self_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hcov : cov.IsMetricCompatible)
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0) (hcomp : cov.IsCliffordCompatibleAt covT c x)
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    (hJT₂ : ∀ y, (JT y).comp (JT y) = -ContinuousLinearMap.id ℝ (TangentSpace I y))
    {φ : TauCeti.RoughForm I M ℝ 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪JT y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    (hcan : ∀ᶠ y in 𝓝 x, ∀ v, c y (JT y v) (u y) = J y (c y v (u y)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ) :
    (cov.unitSectionConnection J u).diracOperator c u x = 0 := by
  have hux : ‖u x‖ = 1 := hu₁.self_of_nhds
  have hJux : ‖J x (u x)‖ = 1 := by
    rw [← κ.norm_map, hκJ, norm_smul, κ.norm_map, hux]
    simp
  set u₀ := κ (u x)
  -- The model data at `x`.
  set ψ : U → W := fun v ↦ κ (cov.unitSectionConnection J u u x (τ.symm v)) with hψ_def
  set θ : U → U →ₗ[ℝ] U := fun v ↦
    (τ.toLinearEquiv.toLinearMap.comp
      ((covT.hom covT JT x (τ.symm v) : TangentSpace I x →L[ℝ] TangentSpace I x) :
        TangentSpace I x →ₗ[ℝ] TangentSpace I x)).comp τ.symm.toLinearEquiv.toLinearMap
  have hθ (v a : U) : θ v a = τ (covT.hom covT JT x (τ.symm v) (τ.symm a)) := by
    simp [θ]
  -- The derivatives of the almost complex structure and of the Kähler form, read in the model.
  have hτsJ (a : U) : τ.symm (J₀ a) = JT x (τ.symm a) := by
    rw [LinearIsometryEquiv.symm_apply_eq, hτJ, LinearIsometryEquiv.apply_symm_apply]
  have hθJ (v a : U) : θ v (J₀ a) = -J₀ (θ v a) := by
    rw [hθ, hθ, hτsJ, CovariantDerivative.hom_apply_apply_anticomm hJT hJT₂, map_neg, hτJ]
  obtain ⟨Θ, hΘ, hdΘ⟩ := exists_inner_ιMulti_eq_and_twoVectorAlternatingSum_eq_zero hcovT htor hJT
    hφ hφJ hdφ τ
  simp only [← hθ] at hΘ
  -- The canonical line and the derivative of its defining identity, read in the model.
  have hJu₀ (a : U) : ρ (ι Q (J₀ a)) u₀ = Complex.I • ρ (ι Q a) u₀ := by
    have h := congrArg κ (hcan.self_of_nhds (τ.symm a))
    rwa [hκc, hκJ, hκc, hτJ, LinearIsometryEquiv.apply_symm_apply] at h
  have hψ (v a : U) :
      ρ (ι Q (θ v a)) u₀ + ρ (ι Q (J₀ a)) (ψ v) = Complex.I • ρ (ι Q a) (ψ v) := by
    have h := congrArg κ
      (apply_hom_apply_add_apply_eq hcomp hcd hJs hJpar hJT hu hcan (τ.symm v) (τ.symm a))
    rw [map_add, hκc, hκc, hκJ, hκc, hτJ, LinearIsometryEquiv.apply_symm_apply, ← hθ] at h
    simp only [hψ_def, CovariantDerivative.unitSectionConnection_apply, map_sub,
      LinearMap.map_smul_of_tower, hκJ, map_smul]
    linear_combination (norm := module)
      h - ((⟪J x (u x), cov u x (τ.symm v)⟫ : ℝ) * Complex.I) • hJu₀ a
  -- `∇'_w u` is orthogonal to `u` and to `J_V u`, so `ψ w` is Hermitian orthogonal to `u₀`.
  have hψu₀ (v : U) : ⟪u₀, ψ v⟫_ℂ = 0 := inner_map_map_eq_zero_of_isometry κ hκJ
    (CovariantDerivative.inner_unitSectionConnection_apply_self_eq_zero J u hcov
      (inner_apply_eq_neg_inner_apply_of_isometry κ hκJ) hu hu₁ _)
    (cov.inner_unitSectionConnection_apply_self_apply_eq_zero J u hJux _)
  have hmodel := sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq hQ hkl h₀ h₂ he hρ hW hu₀
    (by rw [κ.norm_map, hux]) hJu₀ hθJ hΘ hdΘ hψ hψu₀
  rw [CovariantDerivative.diracOperator_eq_sum _ c u x (e.map τ.symm)]
  apply κ.injective
  rw [map_sum, map_zero, ← hmodel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hκc, OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply]

end Manifold

end TauCeti.SeibergWitten
