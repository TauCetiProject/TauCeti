/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The Chern connection of a Hermitian holomorphic vector bundle

Let `V` be a holomorphic vector bundle over a complex manifold `M` with a Hermitian metric, that is
a fibre metric preserved by multiplication by `i`. Its *Chern connection*
(`TauCeti.chernConnection`) is the unique complex linear connection which preserves the metric and
whose `(0,1)`-part is the Dolbeault operator `∂bar` of `V` (`TauCeti.dbarSection`). It is the Chern
connection `TauCeti.IsRealCauchyRiemannOperator.chernConnection` of the operator `∂bar`.

In a holomorphic frame `e` with matrix `h = (⟪e_i, e_k⟫)` its connection matrix is `h⁻¹ ∂h`
(`TauCeti.chernConnection_apply_eq_sum_inv_gram_mul`), and on a line bundle
`∇ e = ∂ log ‖e‖² ⊗ e` for a nonvanishing holomorphic section `e`
(`TauCeti.chernConnection_apply_eq_div_smul`). For a `C^(n + 1)` metric the connection is `C^n`
(`TauCeti.contMDiffCovariantDerivative_chernConnection`), and for a smooth metric its curvature has
type `(1,1)` (`TauCeti.curvatureTensor_chernConnection_almostComplex_almostComplex`). On a trivial
bundle with a constant metric it is the flat connection `d`
(`TauCeti.chernConnection_trivial_apply`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle FiberBundle Filter Module Set
open scoped ContDiff Manifold Topology InnerProductSpace TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure (ofComplexManifold nijenhuis_ofComplexManifold)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]

section Hermitian

variable [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℂ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)]

variable (E F V) in
/-- **The Chern connection of a Hermitian holomorphic vector bundle**: the unique complex linear
connection which preserves the metric and has the Dolbeault operator `∂bar` as its `(0,1)`-part
(`TauCeti.isChernConnection_chernConnection`, `TauCeti.IsChernConnection.uniqueness`). The metric is
Hermitian by the hypothesis that multiplication by `i` preserves it. -/
def chernConnection
    (hI : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w) :
    CovariantDerivative 𝓘(ℝ, E) F V :=
  (isRealCauchyRiemannOperator_dbarSection (E := E) (F := F) (V := V)).chernConnection hI

variable (hI : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)

/-- The Chern connection of a holomorphic bundle is that of its Dolbeault operator. -/
theorem chernConnection_def : chernConnection E F V hI =
    (isRealCauchyRiemannOperator_dbarSection (E := E) (F := F) (V := V)).chernConnection hI :=
  (rfl)

/-- **Existence of the Chern connection**: `TauCeti.chernConnection` is complex linear, preserves
the metric and has `(0,1)`-part `∂bar`. -/
theorem isChernConnection_chernConnection :
    IsChernConnection (ofComplexManifold E M) (dbarSection E F) (chernConnection E F V hI) :=
  isRealCauchyRiemannOperator_dbarSection.isChernConnection_chernConnection hI
    isComplexLinearOperator_dbarSection

/-- **Uniqueness of the Chern connection**: a complex linear connection which preserves the metric
and has `(0,1)`-part `∂bar` agrees with `TauCeti.chernConnection` on every section at the points
where it is differentiable. -/
theorem IsChernConnection.apply_eq_chernConnection {cov : CovariantDerivative 𝓘(ℝ, E) F V}
    (h : IsChernConnection (ofComplexManifold E M) (dbarSection E F) cov) {σ : Π x : M, V x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    cov σ x = chernConnection E F V hI σ x :=
  h.uniqueness (isChernConnection_chernConnection hI) hσ

/-- At a point where a section is complex differentiable, its covariant derivative for the Chern
connection is complex linear in the direction: it is a `(1,0)`-form. -/
theorem chernConnection_apply_almostComplex_of_mdifferentiableAt {σ : Π x : M, V x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    chernConnection E F V hI σ x (ofComplexManifold E M x v) =
      Complex.I • chernConnection E F V hI σ x v :=
  (isChernConnection_chernConnection hI).apply_almostComplex_of_eq_zero
    (hσ.restrictScalars_section_modelWithCornersSelf ℝ) hσ.dbarSection_eq_zero v

section Smooth

variable [FiniteDimensional ℂ E] [T2Space M]

/-- **Regularity of the Chern connection.** On a holomorphic vector bundle the Chern connection of a
`C^k` metric is `C^n` for `n + 1 ≤ k`. Of the bundle it is only used that it is `C^k` over `ℂ`. -/
theorem contMDiffCovariantDerivative_chernConnection {n k : ℕ∞ω}
    [ContMDiffVectorBundle k F V 𝓘(ℂ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) k F V]
    (hn : n + 1 ≤ ∞) (hk : n + 1 ≤ k) :
    (chernConnection E F V hI).ContMDiffCovariantDerivative n := by
  have : ContMDiffVectorBundle k F V 𝓘(ℝ, E) :=
    ‹ContMDiffVectorBundle k F V 𝓘(ℂ, E)›.restrictScalars_modelWithCornersSelf ℝ
  have : ContMDiffVectorBundle (n + 1) F V 𝓘(ℝ, E) := .of_le hk
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) (n + 1) F V := .of_le hk
  exact isRealCauchyRiemannOperator_dbarSection.contMDiffCovariantDerivative_chernConnection hI
    hn (contMDiffCovariantDerivativeOn_dbarSection hn hk)

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- The Chern connection of a smooth Hermitian metric on a holomorphic vector bundle is smooth. -/
instance instContMDiffCovariantDerivativeChernConnection
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V] :
    (chernConnection E F V hI).ContMDiffCovariantDerivative ∞ :=
  contMDiffCovariantDerivative_chernConnection hI (k := ∞) le_rfl le_rfl

/-- **The curvature of the Chern connection has type `(1,1)`**: `R(j u, j v) = R(u, v)`, for `j`
the almost complex structure of the complex manifold `M`. -/
theorem curvatureTensor_chernConnection_almostComplex_almostComplex
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V] (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (chernConnection E F V hI).curvatureTensor x (ofComplexManifold E M x u)
      (ofComplexManifold E M x v) = (chernConnection E F V hI).curvatureTensor x u v := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 2 F V := .of_le (n := ∞) (by simp)
  exact (isChernConnection_chernConnection hI).curvatureTensor_almostComplex_almostComplex
    nijenhuis_ofComplexManifold exists_contMDiff_dbarSection_eq_zero u v

end Smooth

end Hermitian

/-! ### Holomorphic frames -/

section Frame

variable [∀ x, InnerProductSpace ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)] {x : M}

/-- **The Chern connection in a holomorphic frame is `h⁻¹ ∂h`.** Let `e_i` be sections which are
complex differentiable at `x` and whose values form a basis of the fibre at `x`, such as a
holomorphic frame, and let `h = (⟪e_i, e_k⟫)` be the matrix of the metric. Then
`∇ e_l = ∑ₖ (h⁻¹ ∂h)_{k l} e_k` at `x`. -/
theorem chernConnection_apply_eq_sum_inv_gram_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → Π x : M, V x}
    (he : ∀ i, MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% (e i)) x)
    (hli : LinearIndependent ℂ fun i ↦ e i x)
    (hsp : ⊤ ≤ Submodule.span ℂ (range fun i ↦ e i x)) (l : ι) (v : TangentSpace 𝓘(ℝ, E) x) :
    chernConnection E F V
      (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I) (e l) x v =
      ∑ k, ((Matrix.gram ℂ fun i ↦ e i x)⁻¹ * Matrix.of fun i k ↦
        (ofComplexManifold E M).delFunction (fun y ↦ ⟪e i y, e k y⟫_ℂ) x v) k l • e k x :=
  (isChernConnection_chernConnection _).apply_eq_sum_inv_gram_mul
    (fun i ↦ (he i).restrictScalars_section_modelWithCornersSelf ℝ)
    (fun i ↦ (he i).dbarSection_eq_zero) hli hsp l v

/-- **The Chern connection of a Hermitian holomorphic line bundle is `∂ log ‖σ‖²`**: if `σ` is
complex differentiable at `x` with `σ x ≠ 0`, then `∇σ = (∂‖σ‖² / ‖σ‖²) ⊗ σ` at `x`. -/
theorem chernConnection_apply_eq_div_smul (hF : finrank ℂ F = 1) {σ : Π x : M, V x}
    (hσ : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) x) (hσx : σ x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    chernConnection E F V
      (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I) σ x v =
      ((ofComplexManifold E M).delFunction (fun y ↦ ((‖σ y‖ ^ 2 : ℝ) : ℂ)) x v /
        (‖σ x‖ ^ 2 : ℝ)) • σ x := by
  have hV : finrank ℂ (V x) = 1 :=
    (VectorBundle.continuousLinearEquivAt ℂ F V x).toLinearEquiv.finrank_eq.trans hF
  refine (isChernConnection_chernConnection _).apply_eq_div_smul_of_mem_span
    (hσ.restrictScalars_section_modelWithCornersSelf ℝ) hσ.dbarSection_eq_zero (fun w ↦ ?_) v
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (σ x) hσx).1 hV w
  exact Submodule.mem_span_singleton.2 ⟨c, hc⟩

end Frame

/-! ### The trivial bundle -/

section Trivial

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

-- The real inner product `Re ⟪·, ·⟫` of a Hermitian vector space.
attribute [local instance] InnerProductSpace.complexToReal

/-- **The trivial bundle.** For the constant metric of a Hermitian vector space `F`, the Chern
connection of the trivial holomorphic bundle `M × F` is the flat connection `d`. -/
theorem chernConnection_trivial_apply {σ : M → F} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) σ x) :
    chernConnection E F (Bundle.Trivial M F)
      (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I) σ x =
      mvfderiv 𝓘(ℝ, E) σ x := by
  have h : IsChernConnection (ofComplexManifold E M) (dbarSection E F)
      (CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) F) := by
    refine ⟨fun τ y _ ↦ ?_, CovariantDerivative.isMetricCompatible_trivial, fun τ y hτ ↦ ?_⟩
    · rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply]
      exact mvfderiv_const_smul_field τ y Complex.I
    · rw [dbarSection_trivial (Trivial.mdifferentiableAt_section_iff.1 hτ),
        CovariantDerivative.trivial_apply]
      ext v
      rw [SmoothAlmostComplexStructure.zeroOnePart_apply,
        SmoothAlmostComplexStructure.dbarFunction_apply]
  rw [← h.apply_eq_chernConnection _ (Trivial.mdifferentiableAt_section_iff.2 hσ),
    CovariantDerivative.trivial_apply]

end Trivial

end TauCeti
