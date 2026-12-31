/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Dirac
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ExteriorDerivative
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Summand
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Line
import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis

/-!
# Taubes's identity `D_{A₀} u₀ = 0` and the projected Dirac equation on a manifold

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
(`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`). The identity is
stated for a Clifford multiplication `c : TX → Hom(V, V')` into a second bundle `V'`, so that it
covers both a single Clifford module bundle (`V' = V`) and the chiral Dirac operator
`D⁺ : Γ(W⁺) → Γ(W⁻)`; only the Leibniz rule of `c` for connections on `V` and `V'` is used. The
pointwise algebra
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

Read at the point in a Clifford frame `(τ, κ, κ')` of a model Clifford module, with isometries
`κ` of `V x` and `κ'` of `V' x` into the model, carrying `c` to the model Clifford multiplication,
the multiplications `J_V` and `J_V'` by `i` on `V` and `V'` to `i`, and `J` to a model complex
structure with a positively oriented unitary frame, these are the hypotheses of the pointwise
algebra (`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq`). No integrability
of `J` is used: only the alternation `dω` of the intrinsic torsion `∇ᵀω` enters.

**The projected Dirac equation.** Taubes writes a positive spinor as `α u₀ + β`, with `α` a
complex function and `β` a section, and the connection on `V` as `∇'' = ∇' + b ⊗ J_V` for a real
one-form `b`, so that `∇'' (α u₀) = (dα + i b α) u₀ + α ∇' u₀`. With `D_{A₀} u₀ = 0`, the Dirac
equation `D_{∇''} (α u₀ + β) = 0` reads `∑ₖ c(eₖ) (dα + i b α)(eₖ) u₀ = -D_{∇''} β`, and Clifford
multiplication on the canonical line sees only the complex-antilinear part `∂bar_b α` of
`dα + i b α`
(`TauCeti.SeibergWitten.two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero`).
Hence `2 ‖∂bar_b α‖ = ‖D_{∇''} β‖` at every point where `D_{A₀} u₀ = 0`
(`TauCeti.SeibergWitten.two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero`), and
`‖∂bar_b α‖ ≤ |∇'' β|`, with `|∇'' β|² = ∑ₖ ‖∇''_{eₖ} β‖²` in any orthonormal frame
(`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`). These use
Taubes's identity only through its conclusion, which it supplies at a point where `dω = 0`:
`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero_of_mextDeriv_eq_zero`.
This is the pointwise input `|∂bar_a α| ≤ c (|∇β| + |β|)` of Taubes's `L²` bound on `∂bar_a α`
(`TauCeti.SeibergWitten.integral_norm_sq_le_of_norm_le_mul_add_norm`), with `c = 1`. For fields on a
flat chart with the connection `d + i b` the same bound is
`TauCeti.SeibergWitten.norm_covariantDBar_le_of_flatDirac_eq_zero`; here the covariant derivatives
are those of an arbitrary metric Clifford connection on a bundle over a manifold.

**The canonical component.** When the reference connection `∇` is itself adapted to `u` at `x`
and `D_∇ u = 0` there, the canonical component of a spinor `χ` is `P χ = α u` for the projection
`P s = ⟪u, s⟫ u + ⟪J_V u, s⟫ J_V u` onto `ℂ u`. For `∇' = ∇ + θ ⊗ J_V` its derivative is
`∇'(P χ) = (dα + i θ α) u + α ∇u`
(`TauCeti.SeibergWitten.covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero`), whose squared
Hilbert–Schmidt norm is at most `8 n |dα + i θ α|² + 8 n |∇P|² |χ|²` in dimension `n`
(`TauCeti.SeibergWitten.innerCovariantDerivative_le_of_phaseForm_eq_zero`), and a solution of
`D_{∇'} χ = 0` has `|∂bar_θ α|² ≤ ⟪∇'β, ∇'β⟫` for `β = χ - P χ`
(`TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero`). For an
arbitrary reference connection `∇`, with adapted connection `∇'` and `∇'' = ∇' + b ⊗ J_V`, the
derivative `∇''(α u) = (dα + i b α) u + α ∇'u` has squared Hilbert–Schmidt norm at most
`2 n |dα + i b α|² + 2 n |∇'u|² |α|²`
(`TauCeti.SeibergWitten.innerCovariantDerivative_smul_add_smul_le`).

**The canonical line as a bundle.** The canonical line need not have a global unit section, so the
last section takes it as a bundle `L` of real rank two, a direct summand of `V` with isometric
inclusion `i`, adjoint projection `q` and `P = i q`. With every metric connection it is a Hermitian
line (`TauCeti.SeibergWitten.isHermitianLine_canonicalLine`). For a solution of `D_∇ χ = 0` the
section `α = q χ` satisfies `|∂bar α| ≤ 2 (|∇ᴾ(χ - P χ)| + 4 |∇P| |χ|)` for the induced connection
`q ∇ i` (`TauCeti.SeibergWitten.norm_covariantDBar_le_of_diracOperator_eq_zero`).

The other statements are for an abstract Clifford module bundle with a unit section on its canonical
line, as in
`TauCeti.SeibergWitten.roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero`.
For the canonical `Spinᶜ` structure of an almost Hermitian four-manifold, with its spinor bundles,
canonical spinor and `Spinᶜ` connections, Taubes's identity is
`TauCeti.OrthonormalFrameBundle.`
`halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero`, and the projected Dirac
equation is `TauCeti.OrthonormalFrameBundle.`
`two_mul_norm_eq_norm_halfSpinorDiracOperator_of_halfSpinorDiracOperator_add_eq_zero` (both in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Dirac`). For this reason the projected Dirac
equation, like Taubes's identity, is stated for a Clifford multiplication `c : TX → Hom(V, V')`.

## Main results

* `TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`: `D_{A₀} u₀ = 0` at a
  point where `dω = 0`, for the connection adapted to a unit section `u₀` of the canonical line
  and a Clifford multiplication `c : TX → Hom(V, V')`.
* `TauCeti.SeibergWitten.two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero`: the
  projected Dirac equation `2 ‖∂bar_b α‖ = ‖D β‖` for a solution `α u₀ + β` of the Dirac equation,
  where `D_{A₀} u₀ = 0`, for a Clifford multiplication `c : TX → Hom(V, V')`.
* `TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`: the resulting
  bound `‖∂bar_b α‖ ≤ |∇β|`, and its Hilbert–Schmidt form `‖∂bar_b α‖² ≤ ⟪∇''β, ∇''β⟫`
  (`TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero`).
* The same bound at a point where `dω = 0`, from Taubes's identity, is
  `TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero_of_mextDeriv_eq_zero`
* `TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero`: the
  same bound `|∂bar_θ α|² ≤ ⟪∇'β, ∇'β⟫` for the canonical decomposition `χ = P χ + β`.
* `TauCeti.SeibergWitten.innerCovariantDerivative_le_of_phaseForm_eq_zero`: the bound on the
  derivative of the canonical component `P χ`.
* `TauCeti.SeibergWitten.innerCovariantDerivative_smul_add_smul_le`: the bound on the derivative
  of `α u` for the twisted adapted connection `∇''`.
* `TauCeti.SeibergWitten.norm_covariantDBar_le_of_diracOperator_eq_zero`: the bound on `∂bar α` for
  the component `α` of a solution on the canonical line, as a section of that line.
* `TauCeti.SeibergWitten.isHermitianLine_canonicalLine`: the canonical line, with every metric
  connection, is a Hermitian line.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and Section 2.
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
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, NormedAddCommGroup (V' x)] [∀ x, NormedSpace ℝ (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle 1 F' V' I]
  {cov' : _root_.CovariantDerivative I F' V'}
  {c' : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V' x} {J' : Π x : M, V' x →L[ℝ] V' x}

omit [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I] in
/-- **The derivative of the canonical-line identity.** Let `c' : TM → Hom(V, V')` be a Clifford
multiplication satisfying the Leibniz rule `∇'_w (c'(Y) s) = c'(∇ᵀ_w Y) s + c'(Y) ∇_w s` for
connections `∇` on `V`, `∇'` on `V'` and `∇ᵀ` on `TM`, and let `J'` be parallel for `∇'` at `x`.
If `c'(J v) u = J' c'(v) u` near `x`, then at `x`
`c'((∇ᵀ_w J) a) u + c'(J a) ∇_w u = J' c'(a) ∇_w u`. -/
private theorem apply_hom_apply_add_apply_eq
    (hcomp : ∀ ⦃Y : Π y : M, TangentSpace I y⦄ ⦃s : Π y : M, V y⦄, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → ∀ w : TangentSpace I x,
        cov' (fun y ↦ c' y (Y y) (s y)) x w = c' x (covT Y x w) (s x) + c' x (Y x) (cov s x w))
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c' y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F') (E := fun z ↦ V' z →L[ℝ] V' z) y
      (J' y)) x)
    (hJpar : cov'.hom cov' J' x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x)
    (hcan : ∀ᶠ y in 𝓝 x, ∀ v, c' y (JT y v) (u y) = J' y (c' y v (u y)))
    (w a : TangentSpace I x) :
    c' x (covT.hom covT JT x w a) (u x) + c' x (JT x a) (cov u x w) =
      J' x (c' x a (cov u x w)) := by
  set Y := extend E a
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E a
  have hJY : MDiffAt (T% fun y ↦ JT y (Y y)) x := hJT.clm_bundle_apply hY
  have h0 : cov' (fun y ↦ c' y (JT y (Y y)) (u y)) x = cov' (fun y ↦ J' y (c' y (Y y) (u y))) x :=
    cov'.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem (hcd hJY hu)
      (hcan.mono fun y hy ↦ hy (Y y))
  have h := congrArg (fun L ↦ L w) h0
  beta_reduce at h
  rw [hcomp hJY hu w,
    CovariantDerivative.covariantDerivative_clm_apply_of_hom_eq_zero cov' cov' hJs (hcd hY hu)
      hJpar w, hcomp hY hu w,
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
bundle `V`, `∇'` a connection on a bundle `V'`, and `c' : TX → Hom(V, V')` a Clifford
multiplication satisfying at `x` the Leibniz rule `∇'_w (c'(Y) s) = c'(∇ᵀ_w Y) s + c'(Y) ∇_w s`
for a metric connection `∇ᵀ` on `TX` torsion free at `x`. Let `J_V` and `J_V'` be multiplication
by `i` on `V` and `V'`, with `J_V'` parallel for `∇'` at `x`. Let `J` be an almost complex
structure, with Kähler form `φ(a, b) = ⟪J a, b⟫` near `x` closed at `x`, and let `u` be a section
of `V` of unit length near `x` with `c'(J v) u = J_V' c'(v) u`, the canonical line written with
vectors. Read `x` in a Clifford frame `(τ, κ, κ')` of a model Clifford module: real isometries `κ`
of `V x` and `κ'` of `V' x` into the model, in which `c'` is the model Clifford multiplication,
`J_V` and `J_V'` are `i`, `J` is a model complex structure `J₀` with a positively oriented unitary
frame `e`, and `u x` is a positive half-spinor. Then the Dirac operator of the connection adapted
to `u` (`CovariantDerivative.unitSectionConnection`) vanishes on `u` at `x`: this is
`D_{A₀} u₀ = 0` for Taubes's canonical spinor `u₀` and canonical connection `A₀`.

With `V' = V` this is the statement for a single Clifford module bundle; with `V = W⁺` and
`V' = W⁻` it is the statement for the chiral Dirac operator `D⁺ : Γ(W⁺) → Γ(W⁻)`. -/
theorem diracOperator_unitSectionConnection_self_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hcov : cov.IsMetricCompatible)
    (hcovT : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hcomp : ∀ ⦃Y : Π y : M, TangentSpace I y⦄ ⦃s : Π y : M, V y⦄, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → ∀ w : TangentSpace I x,
        cov' (fun y ↦ c' y (Y y) (s y)) x w = c' x (covT Y x w) (s x) + c' x (Y x) (cov s x w))
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c' y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F') (E := fun z ↦ V' z →L[ℝ] V' z) y
      (J' y)) x)
    (hJpar : cov'.hom cov' J' x = 0)
    (hJT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (JT y)) x)
    (hJT₂ : ∀ y, (JT y).comp (JT y) = -ContinuousLinearMap.id ℝ (TangentSpace I y))
    {φ : TauCeti.RoughForm I M ℝ 2}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪JT y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    (hcan : ∀ᶠ y in 𝓝 x, ∀ v, c' y (JT y v) (u y) = J' y (c' y v (u y)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x →ₗᵢ[ℝ] W) (κ' : V' x →ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ' (c' x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hκJ' : ∀ s, κ' (J' x s) = Complex.I • κ' s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ) :
    (cov.unitSectionConnection J u).diracOperator c' u x = 0 := by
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
    have h := congrArg κ' (hcan.self_of_nhds (τ.symm a))
    rwa [hκc, hκJ', hκc, hτJ, LinearIsometryEquiv.apply_symm_apply] at h
  have hψ (v a : U) :
      ρ (ι Q (θ v a)) u₀ + ρ (ι Q (J₀ a)) (ψ v) = Complex.I • ρ (ι Q a) (ψ v) := by
    have h := congrArg κ'
      (apply_hom_apply_add_apply_eq hcomp hcd hJs hJpar hJT hu hcan (τ.symm v) (τ.symm a))
    rw [map_add, hκc, hκc, hκJ', hκc, hτJ, LinearIsometryEquiv.apply_symm_apply, ← hθ] at h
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
  apply κ'.injective
  rw [CovariantDerivative.map_diracOperator_eq_sum _ c' τ κ κ' (fun v s ↦ ρ (ι Q v) s) hκc u e,
    map_zero, ← hmodel]

/-! ### The projected Dirac equation on a manifold -/

section ProjectedDirac

/-! The projected Dirac equation uses only first derivatives, so it holds on a `C¹` manifold. -/

omit [IsManifold I 2 M]
variable [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
/-- **The covariant derivative of `α u₀ + β`.** For the connection `∇'' = ∇' + b ⊗ J_V`, with `∇'`
adapted to `u` and `J_V` parallel for `∇` at `x` and squaring to `-1` there, the covariant
derivative of `α u + β`, `α = f + i g`, is `(dα + i b α) u + α ∇' u + ∇'' β` at `x`, where a
complex number `z` acts by `z s = Re z • s + Im z • J_V s`. -/
theorem covariantDerivative_smul_add_smul_add_apply_eq
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0) (hJJ : ∀ s, J x (J x s) = -s) {u : Π y : M, V y}
    (hu : MDiffAt (T% u) x) {cov' : _root_.CovariantDerivative I F V}
    {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (w : TangentSpace I x) :
    cov' (f • u + g • (fun y ↦ J y (u y)) + β) x w =
      ((L w).re • u x + (L w).im • J x (u x)) +
        (f x • cov.unitSectionConnection J u u x w +
          g x • J x (cov.unitSectionConnection J u u x w)) + cov' β x w := by
  set cov₁ := cov.unitSectionConnection J u
  -- `J_V` is parallel for the adapted connection at `x`.
  have hJu : MDiffAt (T% (fun y ↦ J y (u y))) x := hJs.clm_bundle_apply hu
  have hcov₁J : cov₁ (fun y ↦ J y (u y)) x w = J x (cov₁ u x w) := by
    simp only [cov₁, CovariantDerivative.unitSectionConnection_apply,
      CovariantDerivative.covariantDerivative_clm_apply_of_hom_eq_zero cov cov hJs hu hJpar w,
      map_sub, map_smul]
  have hfu : MDiffAt (T% (f • u)) x := hf.smul_section hu
  have hgJu : MDiffAt (T% (g • fun y ↦ J y (u y))) x := hg.smul_section hJu
  rw [hcov', hcov' β, cov₁.isCovariantDerivativeOnUniv.add (mdifferentiableAt_add_section hfu
    hgJu) hβ, cov₁.isCovariantDerivativeOnUniv.add hfu hgJu]
  simp only [add_apply, Pi.add_apply, Pi.smul_apply', map_add, map_smul,
    cov₁.isCovariantDerivativeOnUniv.leibniz_apply hu hf,
    cov₁.isCovariantDerivativeOnUniv.leibniz_apply hJu hg, hcov₁J, hJJ, hL]
  module

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
include hQ h₀ h₂ in
/-- **The projected Dirac equation on a manifold.** Let `c' : TX → Hom(V, V')` be a Clifford
multiplication, `u` a unit vector of the canonical line at `x`, `c'(J v) u = J_V' c'(v) u`, read
in a Clifford frame `(τ, κ, κ')` as in
`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`, and assume
`D_{∇'} u = 0` at `x` for the connection `∇'` adapted to `u`, as Taubes's identity
`D_{A₀} u₀ = 0` gives where `dω = 0`. Let `∇''` be `∇'` twisted at `x` by a real covector `b`,
`∇''_w σ = ∇'_w σ + b(w) J_V σ`, as for the spin connection of `A₀ + 2 i b`. Write a spinor as
`α u₀ + β`, with `α = f + i g` and `α u₀ = f u₀ + g J_V u₀`. If it solves the Dirac equation
`D_{∇''} (α u₀ + β) = 0` at `x`, then the complex-antilinear part `D` of the covariant derivative
`L = dα + i b α` of `α`, `D w = (L w + i L (J w)) / 2`, satisfies `2 ‖D‖ = ‖D_{∇''} β‖` at `x`:
this is the norm form of Taubes's identity `√2 ∂bar_b α = -D_{∇''} β`.

With `V' = V` this is the statement for a single Clifford module bundle; with `V = W⁺` and
`V' = W⁻` it is the statement for the chiral Dirac operator `D⁺ : Γ(W⁺) → Γ(W⁻)`. -/
theorem two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    (hcan : ∀ v, c' x (JT x v) (u x) = J' x (c' x v (u x)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x →ₗᵢ[ℝ] W) (κ' : V' x →ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ' (c' x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hκJ' : ∀ s, κ' (J' x s) = Complex.I • κ' s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    (hD₀ : (cov.unitSectionConnection J u).diracOperator c' u x = 0)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x)
    (hdirac : cov'.diracOperator c' (f • u + g • (fun y ↦ J y (u y)) + β) x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2) :
    2 * ‖D‖ = ‖cov'.diracOperator c' β x‖ := by
  set u₀ := κ (u x)
  have hJJ : ∀ s, J x (J x s) = -s := apply_apply_eq_neg_of_isometry κ hκJ
  -- A complex multiple `z • s = Re z • s + Im z • J_V s`, read through `κ`.
  have hκz (z : ℂ) (s : V x) : κ (z.re • s + z.im • J x s) = z • κ s := by
    rw [map_add, map_smul, map_smul, hκJ]
    conv_rhs => rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul,
      Complex.coe_smul]
  -- The Dirac operator of any connection, read in the model frame `e`.
  have hDe (cov'' : _root_.CovariantDerivative I F V) (σ : Π y : M, V y) :
      κ' (cov''.diracOperator c' σ x) = ∑ k, ρ (ι Q (e k)) (κ (cov'' σ x (τ.symm (e k)))) :=
    CovariantDerivative.map_diracOperator_eq_sum _ c' τ κ κ' (fun v s ↦ ρ (ι Q v) s) hκc σ e
  -- The Dirac equation, read in the model frame `e`.
  set α : ℂ := ⟨f x, g x⟩
  have hκα (s : V x) : κ (f x • s + g x • J x s) = α • κ s := hκz α s
  set w : Fin 4 → W := fun k ↦ α • κ (cov.unitSectionConnection J u u x (τ.symm (e k))) +
    κ (cov' β x (τ.symm (e k)))
  have hdirac' : ∑ k, ρ (ι Q (e k)) (L (τ.symm (e k)) • u₀ + w k) = 0 := by
    rw [← map_zero κ', ← hdirac, hDe]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariantDerivative_smul_add_smul_add_apply_eq hJs hJpar hJJ hu hcov' hf hg hβ hL,
      map_add κ, map_add κ, hκz, hκα, add_assoc]
  -- The model identity, with the canonical line cut out by `J₀`.
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hJu₀ (a : U) : ρ (ι Q (J₀ a)) u₀ = Complex.I • ρ (ι Q a) u₀ := by
    have h := congrArg κ' (hcan (τ.symm a))
    rwa [hκc, hκJ', hκc, hτJ, LinearIsometryEquiv.apply_symm_apply] at h
  have hτsJ (a : U) : τ.symm (J₀ a) = JT x (τ.symm a) := by
    rw [LinearIsometryEquiv.symm_apply_eq, hτJ, LinearIsometryEquiv.apply_symm_apply]
  have hP : cliffordProjection o ρ J₀.kahlerForm ⟨u₀, hu₀⟩ = ⟨u₀, hu₀⟩ :=
    (cliffordProjection_kahlerForm_apply_eq_self_iff hQ hJ).2 hJu₀
  set Lτ : U →L[ℝ] ℂ := L.comp τ.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq := two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero hQ hJ e
    (L := fun v ↦ L (τ.symm v)) (D := D.comp τ.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (g₁ := (InnerProductSpace.toDual ℝ U).symm (Complex.reCLM.comp Lτ))
    (p := (InnerProductSpace.toDual ℝ U).symm (Complex.imCLM.comp Lτ))
    (fun v ↦ by simp [Lτ]) (fun v ↦ by simp [Lτ]) hρ hP (fun v ↦ by simp [hD, hτsJ]) hdirac'
  -- The `u₀`-part of the remainder is `α D_{A₀} u₀`, which vanishes by hypothesis.
  have hD₁ := congrArg κ' hD₀
  rw [hDe, map_zero] at hD₁
  have hsum : ∑ k, ρ (ι Q (e k)) (w k) = κ' (cov'.diracOperator c' β x) := by
    simp only [w, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hDe, hD₁,
      smul_zero, zero_add]
  rw [hsum, κ'.norm_map, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv] at heq
  simpa [u₀, hu₁] using heq

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
include hQ h₀ h₂ in
/-- **`|∂bar_b α| ≤ |∇β|` on a manifold.** Under the hypotheses of
`TauCeti.SeibergWitten.two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero`, among
them `D_{A₀} u₀ = 0` at `x`, the complex-antilinear part `D` of the covariant derivative
`dα + i b α` of `α` is bounded by the covariant derivative of `β`:
`‖D‖ ≤ (∑ₖ ‖∇''_{e'ₖ} β‖²)^(1/2)` for every orthonormal frame `e'` of the tangent space at `x`. -/
theorem norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    (hcan : ∀ v, c' x (JT x v) (u x) = J' x (c' x v (u x)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x →ₗᵢ[ℝ] W) (κ' : V' x →ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ' (c' x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hκJ' : ∀ s, κ' (J' x s) = Complex.I • κ' s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    (hD₀ : (cov.unitSectionConnection J u).diracOperator c' u x = 0)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x)
    (hdirac : cov'.diracOperator c' (f • u + g • (fun y ↦ J y (u y)) + β) x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2)
    (e' : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x)) :
    ‖D‖ ≤ √(∑ k, ‖cov' β x (e' k)‖ ^ 2) := by
  have heq := two_mul_norm_eq_norm_diracOperator_of_diracOperator_add_eq_zero hQ h₀ h₂ hρ hJs
    hJpar hu hu₁ hcan τ κ κ' hκc hκJ hκJ' hτJ hu₀ hD₀ hcov' hf hg hβ hdirac hL hD
  -- Each `c(e'ₖ)` is an isometry, and Cauchy–Schwarz bounds `∑ₖ ‖∇''_{e'ₖ} β‖` by `2 |∇''β|`.
  have hy := norm_sum_ι_apply_le_sqrt_card_mul_sqrt hQ hρ (e'.map τ)
    (fun k ↦ κ (cov' β x (e' k)))
  rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq two_pos.le] at hy
  simp only [OrthonormalBasis.map_apply, κ.norm_map, ← hκc, ← map_sum, κ'.norm_map,
    ← CovariantDerivative.diracOperator_eq_sum] at hy
  linarith

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
include hQ h₀ h₂ in
/-- **`|∂bar_b α|² ≤ |∇β|²` on a manifold, with the Hilbert–Schmidt norm.** Under the hypotheses
of `TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`, the
complex-antilinear part `D` of the covariant derivative `dα + i b α` of `α` satisfies
`‖D‖² ≤ ⟪∇''β, ∇''β⟫` at `x`, the squared Hilbert–Schmidt norm of `∇''β`
(`CovariantDerivative.innerCovariantDerivative`). -/
theorem norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    (hcan : ∀ v, c' x (JT x v) (u x) = J' x (c' x v (u x)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x →ₗᵢ[ℝ] W) (κ' : V' x →ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ' (c' x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hκJ' : ∀ s, κ' (J' x s) = Complex.I • κ' s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    (hD₀ : (cov.unitSectionConnection J u).diracOperator c' u x = 0)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x)
    (hdirac : cov'.diracOperator c' (f • u + g • (fun y ↦ J y (u y)) + β) x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2) :
    ‖D‖ ^ 2 ≤ cov'.innerCovariantDerivative β β x := by
  have h := norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero hQ h₀ h₂ hρ hJs hJpar hu hu₁
    hcan τ κ κ' hκc hκJ hκJ' hτJ hu₀ hD₀ hcov' hf hg hβ hdirac hL hD (e.map τ.symm)
  have hsum : cov'.innerCovariantDerivative β β x = ∑ k, ‖cov' β x (e.map τ.symm k)‖ ^ 2 := by
    simp only [cov'.innerCovariantDerivative_eq_sum β β x (e.map τ.symm),
      real_inner_self_eq_norm_sq]
  rw [hsum, ← Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖cov' β x (e.map τ.symm k)‖)]
  exact pow_le_pow_left₀ (norm_nonneg D) h 2

/-! ### The canonical component of a spinor -/

section CanonicalComponent

open CovariantDerivative

omit [FiniteDimensional ℂ W] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- **The covariant derivative of the canonical component.** Let `∇` be a connection with `J`
parallel at `x` and squaring to `-1` there, adapted at `x` to a section `u` (`∇u ⟂ J u`), let `P`
be the projection
onto `ℂ u`, and let `∇' = ∇ + θ ⊗ J`. For a section `χ` differentiable at `x`, write
`P χ = f u + g J u` with `α = f + i g`, `f = ⟪u, χ⟫`, `g = ⟪J u, χ⟫`, and let `L = dα + i θ α`.
Then `∇'_w (P χ) = L(w) u + α ∇_w u` at `x`, where a complex number `z` acts by
`z s = Re z • s + Im z • J s`. -/
theorem covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (J y)) x)
    (hJpar : cov.hom cov J x = 0) (hJJ : ∀ s, J x (J x s) = -s) {u : Π x : M, V x}
    (hu : MDiffAt (T% u) x) {P : Π x : M, V x →L[ℝ] V x}
    (hPu : ∀ x s, P x s = ⟪u x, s⟫ • u x + ⟪J x (u x), s⟫ • J x (u x))
    (hphase : cov.phaseForm J u x = 0) (θ : SmoothForm I M ℝ 1) {σ : Π x : M, V x}
    (hσ : MDiffAt (T% σ) x) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩)
    (w : TangentSpace I x) :
    cov.addOneForm (smulRightOneForm θ J) (fun y ↦ P y (σ y)) x w =
      ((L w).re • u x + (L w).im • J x (u x)) +
        (⟪u x, σ x⟫ • cov u x w + ⟪J x (u x), σ x⟫ • J x (cov u x w)) := by
  set f : M → ℝ := fun y ↦ ⟪u y, σ y⟫
  set g : M → ℝ := fun y ↦ ⟪J y (u y), σ y⟫
  have hφ : (fun y ↦ P y (σ y)) = f • u + g • (fun y ↦ J y (u y)) + fun _ ↦ 0 := by
    funext y
    simp [hPu, f, g]
  have hL' (w : TangentSpace I x) : L w =
      ⟨mvfderiv I f x w - SmoothForm.degreeOneEquiv θ x w * g x,
        mvfderiv I g x w + SmoothForm.degreeOneEquiv θ x w * f x⟩ := by
    rw [hL, SmoothForm.degreeOneEquiv_apply_apply_vec]
  -- `∇'` is `∇ + θ ⊗ J`, with `∇` its own adapted connection at `x`.
  rw [hφ, covariantDerivative_smul_add_smul_add_apply_eq hJs hJpar hJJ hu
    (addOneForm_smulRightOneForm_apply_eq_unitSectionConnection_add_of_phaseForm_eq_zero cov J u θ
      hphase) (MDifferentiableAt.inner_bundle hu hσ)
    (MDifferentiableAt.inner_bundle (hJs.clm_bundle_apply hu) hσ)
    (mdifferentiableAt_zeroSection ..) hL' w,
    unitSectionConnection_apply_of_phaseForm_eq_zero _ J u hphase, ← Pi.zero_def,
    (cov.addOneForm (smulRightOneForm θ J)).zero]
  simp

omit [FiniteDimensional ℂ W]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- **The covariant derivative of the canonical component, in norm.** Under the hypotheses of
`TauCeti.SeibergWitten.covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero`, for a metric
connection `∇`, a unit section `u` and a field `J` of skew-adjoint endomorphisms, in squared
Hilbert–Schmidt norm,

`|∇'(P χ)|² ≤ 8 n |L|² + 8 n |∇P|² |χ|²`

at `x`, for `n` the dimension of `M`, with `|L|` and `|∇P|` operator norms, since `∇u = (∇P) u`
(`CovariantDerivative.IsMetricCompatible.norm_le_norm_hom_of_phaseForm_eq_zero`). -/
theorem innerCovariantDerivative_le_of_phaseForm_eq_zero
    (hcov : cov.IsMetricCompatible)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (J y)) x)
    (hJpar : cov.hom cov J x = 0) (hJ : ∀ y (a b : V y), ⟪J y a, b⟫ = -⟪a, J y b⟫)
    (hJJ : ∀ s, J x (J x s) = -s) {u : Π x : M, V x} (hu : MDiffAt (T% u) x)
    (hu₁ : ∀ x, ‖u x‖ = 1) {P : Π x : M, V x →L[ℝ] V x}
    (hPu : ∀ x s, P x s = ⟪u x, s⟫ • u x + ⟪J x (u x), s⟫ • J x (u x))
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (P y)) x)
    (hphase : cov.phaseForm J u x = 0) (θ : SmoothForm I M ℝ 1) {σ : Π x : M, V x}
    (hσ : MDiffAt (T% σ) x) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩) :
    (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative (fun y ↦ P y (σ y))
        (fun y ↦ P y (σ y)) x ≤
      8 * finrank ℝ E * ‖L‖ ^ 2 + 8 * finrank ℝ E * ‖cov.hom cov P x‖ ^ 2 * ‖σ x‖ ^ 2 := by
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have hJn := norm_apply_of_skew_of_sq_neg_id (hJ x) hJJ
  have hdu := hcov.norm_le_norm_hom_of_phaseForm_eq_zero J u hJ hu hu₁ hPu hP hphase
  have hf : |⟪u x, σ x⟫| ≤ ‖σ x‖ := by simpa [hu₁ x] using abs_real_inner_le_norm (u x) (σ x)
  have hg : |⟪J x (u x), σ x⟫| ≤ ‖σ x‖ := by
    simpa [hJn, hu₁ x] using abs_real_inner_le_norm (J x (u x)) (σ x)
  -- `|∇'_w (P χ)| ≤ 2 |L| |w| + 2 |∇P| |χ| |w|`.
  have hop : ‖cov' (fun y ↦ P y (σ y)) x‖ ≤ 2 * ‖L‖ + 2 * (‖cov.hom cov P x‖ * ‖σ x‖) := by
    refine (cov' _ x).opNorm_le_bound (by positivity) fun w ↦ ?_
    have huw : ‖cov u x w‖ ≤ ‖cov.hom cov P x‖ * ‖w‖ :=
      ((cov u x).le_opNorm w).trans (by gcongr)
    rw [covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero hJs hJpar hJJ hu hPu hphase θ hσ hL]
    calc _ ≤ ‖(L w).re • u x + (L w).im • J x (u x)‖ +
          ‖⟪u x, σ x⟫ • cov u x w + ⟪J x (u x), σ x⟫ • J x (cov u x w)‖ :=
          norm_add_le _ _
      _ ≤ (|(L w).re| + |(L w).im|) +
          (|⟪u x, σ x⟫| * ‖cov u x w‖ + |⟪J x (u x), σ x⟫| * ‖cov u x w‖) := by
        gcongr
        · refine (norm_add_le _ _).trans ?_
          simp [norm_smul, hu₁ x, hJn]
        · refine (norm_add_le _ _).trans ?_
          simp [norm_smul, hJn]
      _ ≤ (‖L w‖ + ‖L w‖) + (‖σ x‖ * ‖cov u x w‖ + ‖σ x‖ * ‖cov u x w‖) := by
        gcongr
        exacts [Complex.abs_re_le_norm _, Complex.abs_im_le_norm _]
      _ ≤ (‖L‖ * ‖w‖ + ‖L‖ * ‖w‖) +
          (‖σ x‖ * (‖cov.hom cov P x‖ * ‖w‖) + ‖σ x‖ * (‖cov.hom cov P x‖ * ‖w‖)) := by
        gcongr <;> exact L.le_opNorm w
      _ = _ := by ring
  exact (cov'.innerCovariantDerivative_self_le_of_norm_le_add _ x hop).trans_eq (by ring)

omit [FiniteDimensional ℂ W]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 F V] in
/-- **The covariant derivative of `α u`, in norm.** Under the hypotheses of
`TauCeti.SeibergWitten.covariantDerivative_smul_add_smul_add_apply_eq`, let `u x` be a unit vector
and `J` skew-adjoint at `x`. For the connection `∇''` equal at `x` to `∇' + b ⊗ J`, with `∇'` the
connection adapted to `u`, the derivative of `α u = f u + g J u` satisfies, in squared
Hilbert–Schmidt norm,

`|∇''(α u)|² ≤ 2 n |L|² + 2 n |∇'u|² |α u|²`

at `x`, for `n` the dimension of `M` and the operator norms `|L|` and `|∇'u|`: the two summands of
`∇''_w (α u) = L(w) u + α ∇'_w u` have norms `|L(w)|` and `|α| |∇'_w u|`. -/
theorem innerCovariantDerivative_smul_add_smul_le
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (J y)) x)
    (hJpar : cov.hom cov J x = 0) (hJ : ∀ a b : V x, ⟪J x a, b⟫ = -⟪a, J x b⟫)
    (hJJ : ∀ s, J x (J x s) = -s) {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩) :
    cov'.innerCovariantDerivative (f • u + g • fun y ↦ J y (u y))
        (f • u + g • fun y ↦ J y (u y)) x ≤
      2 * finrank ℝ E * ‖L‖ ^ 2 + 2 * finrank ℝ E * ‖cov.unitSectionConnection J u u x‖ ^ 2 *
        ‖(f • u + g • fun y ↦ J y (u y)) x‖ ^ 2 := by
  set du := cov.unitSectionConnection J u u x
  set φ : Π y : M, V y := f • u + g • fun y ↦ J y (u y)
  -- `s` and `J s` are orthogonal of the same norm.
  have hnorm := norm_smul_add_smul_apply_sq_of_skew_of_sq_neg_id hJ hJJ
  have hφx : ‖φ x‖ ^ 2 = f x ^ 2 + g x ^ 2 := by
    simp only [φ, Pi.add_apply, Pi.smul_apply']
    rw [hnorm, hu₁, one_pow, mul_one]
  -- `∇''_w (α u) = L(w) u + α ∇'_w u`: the formula for `α u + β` at `β = 0`.
  have hφ (w : TangentSpace I x) : cov' φ x w =
      ((L w).re • u x + (L w).im • J x (u x)) + (f x • du w + g x • J x (du w)) := by
    have h := covariantDerivative_smul_add_smul_add_apply_eq hJs hJpar hJJ hu hcov' hf hg
      (mdifferentiableAt_zeroSection ..) hL w
    rw [← Pi.zero_def, add_zero, cov'.zero] at h
    simp only [Pi.zero_apply, zero_apply, add_zero] at h
    exact h
  -- The two summands of `∇''_w (α u)` have norms `|L(w)|` and `|α| |∇'_w u|`.
  have hop : ‖cov' φ x‖ ≤ ‖L‖ + ‖du‖ * ‖φ x‖ := by
    refine (cov' φ x).opNorm_le_bound (by positivity) fun w ↦ ?_
    have h₁ : ‖(L w).re • u x + (L w).im • J x (u x)‖ = ‖L w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm, hu₁, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    have h₂ : ‖f x • du w + g x • J x (du w)‖ = ‖φ x‖ * ‖du w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hnorm, mul_pow, hφx]
    rw [hφ]
    calc _ ≤ ‖L w‖ + ‖φ x‖ * ‖du w‖ := (norm_add_le _ _).trans_eq (by rw [h₁, h₂])
      _ ≤ ‖L‖ * ‖w‖ + ‖φ x‖ * (‖du‖ * ‖w‖) := by gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring
  exact (cov'.innerCovariantDerivative_self_le_of_norm_le_add φ x hop).trans_eq (by ring)

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
include hQ h₀ h₂ in
/-- **The projected Dirac equation for the canonical decomposition**: `|∂bar_a α| ≤ |∇'β|` at
`x`. Under the hypotheses of
`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`, let the reference
connection `∇` be adapted to `u` at `x` with `D_∇ u = 0` there, let `P` be the projection onto
`ℂ u`, and let `χ` solve the Dirac equation of `∇' = ∇ + θ ⊗ J` at `x`. Write
`α = ⟪u, χ⟫ + i ⟪J u, χ⟫`, let `L = dα + i θ α` be its covariant derivative and `D` the
complex-antilinear part of `L`. Then `|D|² ≤ ⟪∇'β, ∇'β⟫` at `x`, for the Hilbert–Schmidt norm of
the derivative of `β = χ - P χ`. -/
theorem norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJpar : cov.hom cov J x = 0)
    {u : Π y : M, V y} (hu : MDiffAt (T% u) x) (hu₁ : ‖u x‖ = 1)
    (hcan : ∀ v, c x (JT x v) (u x) = J x (c x v (u x)))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    (hphase : cov.phaseForm J u x = 0) (hD₀ : cov.diracOperator c u x = 0)
    {P : Π y : M, V y →L[ℝ] V y}
    (hPu : ∀ y s, P y s = ⟪u y, s⟫ • u y + ⟪J y (u y), s⟫ • J y (u y))
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (θ : SmoothForm I M ℝ 1) {σ : Π y : M, V y} (hσ : MDiffAt (T% σ) x)
    (hD : (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩)
    (hDL : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2) :
    ‖D‖ ^ 2 ≤ (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
      (fun y ↦ σ y - P y (σ y)) (fun y ↦ σ y - P y (σ y)) x := by
  have hβ : MDiffAt (T% (fun y ↦ σ y - P y (σ y))) x :=
    mdifferentiableAt_sub_section hσ (hP.clm_bundle_apply hσ)
  -- `∇` agrees with its adapted connection at `x`, so `D_∇ u = 0` is `D_{A₀} u₀ = 0` there.
  have hD₀' : (cov.unitSectionConnection J u).diracOperator c u x = 0 := by
    simp [diracOperator_unitSectionConnection, hphase, hD₀, LinearIsometryEquiv.map_zero]
  have hsplit : (fun y ↦ ⟪u y, σ y⟫) • u + (fun y ↦ ⟪J y (u y), σ y⟫) • (fun y ↦ J y (u y)) +
      (fun y ↦ σ y - P y (σ y)) = σ := by
    funext y
    simp [hPu]
  exact norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero hQ h₀ h₂ hρ hJs hJpar hu
    hu₁ hcan τ κ.toLinearIsometry κ.toLinearIsometry hκc hκJ hκJ hτJ hu₀ hD₀'
    (addOneForm_smulRightOneForm_apply_eq_unitSectionConnection_add_of_phaseForm_eq_zero cov J u θ
      hphase) (MDifferentiableAt.inner_bundle hu hσ)
    (MDifferentiableAt.inner_bundle (hJs.clm_bundle_apply hu) hσ) hβ
    (by rw [hsplit]; exact hD) (L := L)
    (fun w ↦ by rw [hL, SmoothForm.degreeOneEquiv_apply_apply_vec]) hDL

end CanonicalComponent

end ProjectedDirac

include hQ hkl h₀ h₂ he in
/-- **On an almost Kähler manifold `|∂bar_b α| ≤ |∇β|`.** Under the hypotheses of
`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`, at a point where
`dω = 0`, Taubes's identity `D_{A₀} u₀ = 0` supplies the hypothesis of
`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero`: for a solution
`α u₀ + β` of `D_{∇''} (α u₀ + β) = 0`, the complex-antilinear part `D` of `dα + i b α` satisfies
`‖D‖ ≤ (∑ₖ ‖∇''_{e'ₖ} β‖²)^(1/2)` for every orthonormal frame `e'` of the tangent space at `x`. -/
theorem norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero_of_mextDeriv_eq_zero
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
    (hτJ : ∀ a, τ (JT x a) = J₀ (τ a)) (hu₀ : κ (u x) ∈ positiveHalfSpinors o ρ)
    {cov' : _root_.CovariantDerivative I F V} {b : TangentSpace I x →L[ℝ] ℝ}
    (hcov' : ∀ (σ : Π y : M, V y) w,
      cov' σ x w = cov.unitSectionConnection J u σ x w + b w • J x (σ x))
    {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) {β : Π y : M, V y}
    (hβ : MDiffAt (T% β) x)
    (hdirac : cov'.diracOperator c (f • u + g • (fun y ↦ J y (u y)) + β) x = 0)
    {L D : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - b w * g x, mvfderiv I g x w + b w * f x⟩)
    (hD : ∀ w, D w = (L w + Complex.I * L (JT x w)) / 2)
    (e' : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x)) :
    ‖D‖ ≤ √(∑ k, ‖cov' β x (e' k)‖ ^ 2) :=
  norm_le_sqrt_sum_norm_sq_of_diracOperator_add_eq_zero hQ h₀ h₂ hρ hJs hJpar hu
    hu₁.self_of_nhds hcan.self_of_nhds τ κ.toLinearIsometry κ.toLinearIsometry hκc hκJ hκJ hτJ hu₀
    (diracOperator_unitSectionConnection_self_eq_zero hQ hkl h₀ h₂ he hρ hW hcov hcovT htor
      ((cov.isCliffordCompatibleAt_iff covT c).1 hcomp) hcd hJs hJpar hJT hJT₂ hφ hφJ hdφ hu hu₁
      hcan τ κ.toLinearIsometry κ.toLinearIsometry hκc hκJ hκJ hτJ hu₀)
    hcov' hf hg hβ hdirac hL hD e'

end Manifold

/-! ### The canonical line as a direct summand of the Clifford module bundle -/

section CanonicalLine

open TauCeti.Manifold
open scoped ContDiff _root_.Manifold

variable (o)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {FL : Type*} [NormedAddCommGroup FL] [NormedSpace ℝ FL]
  {L : M → Type*} [TopologicalSpace (TotalSpace FL L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle FL L] [VectorBundle ℝ FL L]
  {J : Π x : M, V x →L[ℝ] V x} {j : SmoothAlmostComplexStructure I M}
  {i : Π x : M, L x →L[ℝ] V x} {q : Π x : M, V x →L[ℝ] L x}

section DBar

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {cov : _root_.CovariantDerivative I F V}
  (hi : MDifferentiable I (I.prod 𝓘(ℝ, FL →L[ℝ] F))
    (fun x ↦ TotalSpace.mk' (FL →L[ℝ] F) (E := fun y ↦ L y →L[ℝ] V y) x (i x)))
  (hq : MDifferentiable I (I.prod 𝓘(ℝ, F →L[ℝ] FL))
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] FL) (E := fun y ↦ V y →L[ℝ] L y) x (q x)))
  (hqi : ∀ x a, q x (i x a) = a) (hadj : ∀ x a b, ⟪i x a, b⟫_ℝ = ⟪a, q x b⟫_ℝ)

/-- The part of `∇χ` other than `∇ᴾ(P χ)` is bounded by `|∇ᴾ(χ - P χ)| + 4 p |χ|`, if
`|∇P| ≤ p`. -/
private theorem norm_hom_apply_add_apply_le {P : Π x : M, V x →L[ℝ] V x} {x : M}
    (hPP : ∀ s, P x (P x s) = P x s) (hPadj : ∀ u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) {p : ℝ}
    (hp : ‖cov.hom cov P x‖ ≤ p) (χ : Π y : M, V y) {k : Type*} [Fintype k]
    (b : OrthonormalBasis k ℝ (TangentSpace I x)) (l : k) :
    ‖cov.hom cov P x (b l) (P x (χ x)) + cov (fun y ↦ χ y - P y (χ y)) x (b l)‖ ≤
      √((cov.projected P).innerCovariantDerivative (fun y ↦ χ y - P y (χ y))
        (fun y ↦ χ y - P y (χ y)) x) + 4 * p * ‖χ x‖ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hp₀ : 0 ≤ p := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  have hproj := ContinuousLinearMap.isSymmetricProjection_of_apply hPP hPadj
  have h₁ : ‖cov.hom cov P x (b l) (P x (χ x))‖ ≤ p * ‖χ x‖ :=
    ((cov.hom cov P x).norm_apply_orthonormalBasis_apply_le b l _).trans
      (mul_le_mul hp (hproj.norm_apply_le _) (norm_nonneg _) hp₀)
  have h₂ := cov.norm_apply_le_sqrt_innerCovariantDerivative_projected_add hPP hPadj
    (fun y ↦ χ y - P y (χ y)) (b l)
  rw [b.norm_eq_one, mul_one] at h₂
  have h₃ : 3 * ‖cov.hom cov P x‖ * ‖χ x - P x (χ x)‖ ≤ 3 * p * ‖χ x‖ := by
    gcongr
    exact hproj.norm_sub_apply_le _
  refine (norm_add_le _ _).trans ((add_le_add h₁ (h₂.trans (add_le_add le_rfl h₃))).trans ?_)
  exact le_of_eq (by ring)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

include hQ hq hadj in
/-- **The Dirac equation bounds `∂bar α`.** Let `L` be the canonical line, with isometric inclusion
`i` into the Clifford module bundle and adjoint projection `q`, and let `P = i q`. If the spinor
`χ`, with canonical component `α = q χ`, satisfies the Dirac equation `D χ = 0` at `x` and
`|∇P| ≤ p` there, then `|∂bar α| ≤ 2 (|∇ᴾ(χ - P χ)| + 4 p |χ|)` at `x`, where `∂bar` is that of
the connection induced on `L` and `∇ᴾ` is the projected connection. -/
theorem norm_covariantDBar_le_of_diracOperator_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {x : M}
    {τ : TangentSpace I x ≃ₗᵢ[ℝ] U} {κ : V x ≃ₗᵢ[ℝ] W}
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hj : ∀ x (v w : TangentSpace I x), ⟪j x v, j x w⟫_ℝ = ⟪v, w⟫_ℝ) {Ω : ⋀[ℝ]^2 U}
    (hΩω : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫_ℝ = (j.kahlerTwoForm hj).val x ![u, w])
    (hiκ : ∀ a, κ (i x a) ∈ positiveHalfSpinors o ρ)
    (hPκ : ∀ (s : V x) (ψ : positiveHalfSpinors o ρ), κ s = ψ →
      κ (i x (q x s)) = cliffordProjection o ρ Ω ψ) (hL : finrank ℝ (L x) = 2)
    {χ : Π y : M, V y} (hχ : MDiffAt (T% χ) x) (hD : cov.diracOperator c χ x = 0) {p : ℝ}
    (hp : ‖cov.hom cov (fun y ↦ (i y).comp (q y)) x‖ ≤ p) :
    ‖(cov.summand i q hi hqi).covariantDBar
        (fun y ↦ (q y).comp ((J y).comp (i y))) j (fun y ↦ q y (χ y)) x‖ ≤
      2 * (√((cov.projected fun y ↦ (i y).comp (q y)).innerCovariantDerivative
        (fun y ↦ χ y - i y (q y (χ y))) (fun y ↦ χ y - i y (q y (χ y))) x) + 4 * p * ‖χ x‖) := by
  set P : Π y : M, V y →L[ℝ] V y := fun y ↦ (i y).comp (q y)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hp₀ : 0 ≤ p := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  set φ : Π y : M, V y := fun y ↦ i y (q y (χ y))
  set β : Π y : M, V y := fun y ↦ χ y - i y (q y (χ y))
  have hα : MDiffAt (T% fun y ↦ q y (χ y)) x := (hq x).clm_bundle_apply hχ
  have hφ : MDiffAt (T% φ) x := (hi x).clm_bundle_apply hα
  have hβ : MDiffAt (T% β) x := mdifferentiableAt_sub_section hχ hφ
  have hPP (y : M) (s : V y) : P y (P y s) = P y s := congrArg (i y) (hqi y _)
  have hPadj (u w : V x) : ⟪P x u, w⟫_ℝ = ⟪u, P x w⟫_ℝ :=
    ContinuousLinearMap.inner_apply_apply_eq_of_adjoint (hadj x) u w
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set G := √((cov.projected P).innerCovariantDerivative β β x)
  -- `∇χ = i ∇α + ((∇P) φ + ∇β)`.
  set w : Fin (finrank ℝ (TangentSpace I x)) → V x := fun l ↦
    cov.hom cov P x (b l) (φ x) + cov β x (b l)
  have hw (l) : ‖w l‖ ≤ G + 4 * p * ‖χ x‖ := norm_hom_apply_add_apply_le (hPP x) hPadj hp χ b l
  have hdirac : ∑ l, c x (b l) (i x (cov.summand i q hi hqi
      (fun y ↦ q y (χ y)) x (b l)) + w l) = 0 := by
    rw [cov.diracOperator_eq_sum c χ x b] at hD
    rw [← hD]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
    have hadd : cov χ x (b l) = cov φ x (b l) + cov β x (b l) := by
      have hsum : χ = φ + β := funext fun y ↦ (add_sub_cancel _ _).symm
      conv_lhs => rw [hsum, cov.isCovariantDerivativeOnUniv.add hφ hβ,
        _root_.add_apply]
    rw [hadd, ← cov.projected_apply_add_hom_apply_of_apply_eq_self (P := P) (σ := φ) (hPP x _),
      cov.projected_apply_eq_apply_summand hi hqi ((hi x).clm_bundle_comp (hq x)) hα, add_assoc]
  refine (norm_canonicalLine_le_sqrt_sum_norm_sq_of_sum_apply_eq_zero hκJ (hqi x) (hadj x) hiκ hPκ
    hQ hρ hL τ hκc (j.almostComplexStructureAt x)
    (SmoothAlmostComplexStructure.inner_almostComplexStructureAt_almostComplexStructureAt hj x)
    (fun u w ↦ by rw [hΩω, j.kahlerTwoForm_apply_two, j.almostComplexStructureAt_apply]) b
    (fun v ↦ by simp) hdirac).trans ?_
  have hdim : finrank ℝ (TangentSpace I x) = 4 := τ.toLinearEquiv.finrank_eq.trans Fact.out
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ l, ‖w l‖ ^ 2 ≤ ∑ _l : Fin (finrank ℝ (TangentSpace I x)), (G + 4 * p * ‖χ x‖) ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw l) 2
    _ = (2 * (G + 4 * p * ‖χ x‖)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
        push_cast
        ring

end DBar

variable [T2Space M] [FiniteDimensional ℝ FL] [ContMDiffVectorBundle ∞ FL L I]
  [IsContMDiffRiemannianBundle I ∞ FL L]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {oM : Manifold.Orientation I M (Fin (2 + 2))}

include hQ in
/-- **The canonical line is a Hermitian line** for every metric connection. Here the canonical line
`L` is given by its isometric inclusion `i` into the Clifford module bundle and the adjoint
projection `q`, on an almost Hermitian four-manifold, and multiplication by `i` on it is `q J i`. -/
theorem isHermitianLine_canonicalLine [Nonempty M] {cov₁ : _root_.CovariantDerivative I FL L}
    (h : cov₁.IsMetricCompatible)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
    (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
    {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
    (hjo : j.IsCompatibleOrientation oM) {Ω : M → ⋀[ℝ]^2 U}
    (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
      (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
    (hi : ContMDiff I (I.prod 𝓘(ℝ, FL →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (FL →L[ℝ] F) (E := fun y ↦ L y →L[ℝ] V y) x (i x)))
    (hq : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] FL)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] FL) (E := fun y ↦ V y →L[ℝ] L y) x (q x)))
    (hqi : ∀ x a, q x (i x a) = a) (hadj : ∀ x a b, ⟪i x a, b⟫_ℝ = ⟪a, q x b⟫_ℝ)
    (hiκ : ∀ x a, κ x (i x a) ∈ positiveHalfSpinors o ρ)
    (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
      κ x (i x (q x s)) = cliffordProjection o ρ (Ω x) ψ) :
    cov₁.IsHermitianLine fun x ↦ (q x).comp ((J x).comp (i x)) := by
  have x₀ : M := Classical.arbitrary M
  have hFL : finrank ℝ FL = 2 := (VectorBundle.finrank_eq ℝ FL L x₀).symm.trans <|
    finrank_canonicalLine_eq_two (hqi x₀) (hiκ x₀) (hPκ x₀) hQ h₂
      (hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o (hτo x₀) (hΩω x₀))
      (SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
        (hΩω x₀))
  exact h.isHermitianLine hFL (hq.clm_bundle_comp (hJs.clm_bundle_comp hi))
    (fun x ↦ ContinuousLinearMap.inner_apply_apply_apply_eq_neg_of_adjoint
      (inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x)) (hadj x))
    (fun x ↦ canonicalLine_apply_apply_eq_neg (hκJ x) (hqi x) (hiκ x) (hPκ x))

end CanonicalLine

end TauCeti.SeibergWitten
