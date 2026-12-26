/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Lichnerowicz.Prod
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis

/-!
# Harmonic sections of a graded Clifford module along a parallel field

Let `V = V₁ ⊕ V₂` be a bundle of Clifford modules over a Riemannian manifold `M` whose Clifford
multiplication exchanges the summands, `c(v) (s₁, s₂) = (c₁(v) s₂, c₂(v) s₁)`, with a direct-sum
connection `∇¹ ⊕ ∇²` compatible with `c` and the Levi-Civita connection. For the spinor bundle
`W = W⁺ ⊕ W⁻` of a four-manifold these are the Clifford multiplications `W⁻ → W⁺` and `W⁺ → W⁻`.
The chiral Dirac operators are `D⁺ = ∑ᵢ c₂(eᵢ) ∇¹_{eᵢ}` and `D⁻ = ∑ᵢ c₁(eᵢ) ∇²_{eᵢ}`.

Let `T` be a parallel vector field. For a section `σ` of `V₁`, the operator `D⁺` commutes with the
derivative along `T` up to curvature,

`∇²_T (D⁺ σ) - D⁺ (∇¹_T σ) = ∑ᵢ c₂(eᵢ) R¹(T, eᵢ) σ`,

and Clifford multiplication by `T` anticommutes with the Dirac operators up to `∇_T`,

`D⁻ (c₂(T) σ) = -c₁(T) D⁺ σ - 2 ∇¹_T σ`.

If `D⁺ σ = 0`, pairing the first identity with `c₂(T) σ` and integrating by parts once gives

`2 ∫ ‖∇¹_T σ‖² dV = -∫ ⟪σ, c₁(T) ∑ᵢ c₂(eᵢ) R¹(T, eᵢ) σ⟫ dV`

for `σ` of compact support. For `V₁ = V₂` this is the case `D σ = 0` of
`CovariantDerivative.IsMetricCompatible.integral_norm_diracOperator_sq_eq_sum_curvatureTensor`,
where `‖∇_T σ‖ = ‖B_T σ‖` for the transverse Dirac operator `B_T`. The graded form only uses
metrics on the two summands, and not one on `V₁ ⊕ V₂`.

## Main results

* `CovariantDerivative.IsCliffordCompatible.covariantDerivative_diracOperator_sub_eq_sum_of_prod`:
  the commutator of `D⁺` with the derivative along a parallel field.
* `CovariantDerivative.IsCliffordCompatible.diracOperator_clifford_eq_of_prod`: the
  anticommutation of Clifford multiplication by a parallel field with the chiral Dirac operators.
* `CovariantDerivative.IsCliffordCompatible.`
  `two_mul_integral_norm_sq_eq_neg_integral_curvatureTensor_of_prod`: the energy identity of a
  section with `D⁺ σ = 0`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 and §8.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

open Bundle FiberBundle MeasureTheory TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative.IsCliffordCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {T : Π x : M, TangentSpace I x}

section Local

variable {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  {cov₁ : _root_.CovariantDerivative I F₁ V₁} {cov₂ : _root_.CovariantDerivative I F₂ V₂}
  {c : Π x : M, TangentSpace I x →L[ℝ] V₁ x × V₂ x →L[ℝ] V₁ x × V₂ x}
  {c₁ : Π x : M, TangentSpace I x →L[ℝ] V₂ x →L[ℝ] V₁ x}
  {c₂ : Π x : M, TangentSpace I x →L[ℝ] V₁ x →L[ℝ] V₂ x}

/-- **The commutator of a chiral Dirac operator with the derivative along a parallel field.** Let
`c(v) (s₁, s₂) = (c₁(v) s₂, c₂(v) s₁)` with `c₁` and `c₂` smooth be a Clifford multiplication of
`T M` on `V₁ ⊕ V₂`, and let `∇¹ ⊕ ∇²` be Clifford compatible with `c` and the Levi-Civita
connection. Let `T` be a smooth vector field with `∇T = 0` at `x`. Then for a smooth section `σ` of
`V₁` and every orthonormal basis `eᵢ` of `T_x M`, at `x`,

`∇²_T (D⁺ σ) - D⁺ (∇¹_T σ) = ∑ᵢ c₂(eᵢ) R¹(T, eᵢ) σ`. -/
theorem covariantDerivative_diracOperator_sub_eq_sum_of_prod
    [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (h : (cov₁.prod cov₂).IsCliffordCompatible (leviCivitaConnection I M) c)
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1))
    (hc₁ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₂ →L[ℝ] F₁)) ∞ (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] F₂ →L[ℝ] F₁) (E := fun z ↦ TangentSpace I z →L[ℝ] V₂ z →L[ℝ] V₁ z) y (c₁ y)))
    (hc₂ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₁ →L[ℝ] F₂)) ∞ (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] F₁ →L[ℝ] F₂) (E := fun z ↦ TangentSpace I z →L[ℝ] V₁ z →L[ℝ] V₂ z) y (c₂ y)))
    (hT : CMDiff ∞ (T% T)) {x : M} (hTx : leviCivitaConnection I M T x = 0)
    {σ : Π y : M, V₁ y} (hσ : CMDiff ∞ (T% σ))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov₂ (cov₁.diracOperator c₂ σ) x (T x) -
        cov₁.diracOperator c₂ (fun y ↦ cov₁ σ y (T y)) x =
      ∑ i, c₂ x (b i) (cov₁.curvatureTensor x (T x) (b i) (σ x)) := by
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, F₁ × F₂)) ∞
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (σ y, 0)) := fun y ↦
    Bundle.contMDiffAt_section_prod_iff.2 ⟨hσ y, Bundle.contMDiff_zeroSection ℝ V₂ y⟩
  have hL := covariantDerivative_diracOperator_sub_diracOperator_covariantDerivative
    (V := V₁ ×ᵇ V₂) (cov₁.prod cov₂) c (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) hσ'
    (fun hv hτ ↦ (contMDiff_apply_apply_of_eq_prod hc hc₁ hc₂ hv hτ).mdifferentiableAt
      (by simp))
    (fun hv hτ w ↦ (isCliffordCompatibleAt_iff _ _ _).1 ((isCliffordCompatible_iff _ _ _).1 h x)
      (hv.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)) w)
    (by rw [torsion_leviCivitaConnection_eq_zero I]; rfl) hT hTx b
  -- Read the identity for `(σ, 0)` on the second summand.
  have hL₂ := congrArg Prod.snd hL
  simp only [prod_apply, diracOperator_prod_apply hc, curvatureTensor_prod_apply, hc,
    Prod.snd_sub, Prod.snd_sum] at hL₂
  exact hL₂

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [VectorBundle ℝ F₁ V₁] in
/-- **Clifford multiplication by a parallel field anticommutes with the chiral Dirac operators up to
`∇_T`.** Let `c(v) (s₁, s₂) = (c₁(v) s₂, c₂(v) s₁)` be a Clifford multiplication of `T M` on
`V₁ ⊕ V₂` with `c(v)² = -⟪v, v⟫` at `x`, let `∇¹ ⊕ ∇²` be Clifford compatible with `c` and a
connection on `T M`, and let `T` be a vector field, differentiable and with `∇T = 0` at `x`. Then
for a section `σ` of `V₁` differentiable at `x`, at `x`,

`D⁻ (c₂(T) σ) = -c₁(T) D⁺ σ - 2 ∇¹_T σ`. -/
theorem diracOperator_clifford_eq_of_prod
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : (cov₁.prod cov₂).IsCliffordCompatible covT c)
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1)) {x : M}
    (hcl : ∀ v s, c x v (c x v s) = -⟪v, v⟫ • s) (hT : MDiffAt (T% T) x) (hTx : covT T x = 0)
    {σ : Π y : M, V₁ y} (hσ : MDiffAt (T% σ) x) :
    cov₂.diracOperator c₁ (fun y ↦ c₂ y (T y) (σ y)) x =
      -c₁ x (T x) (cov₁.diracOperator c₂ σ x) - (2 : ℝ) • cov₁ σ x (T x) := by
  have hσ' : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁ × F₂))
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (σ y, 0)) x :=
    Bundle.mdifferentiableAt_section_prod_iff.2
      ⟨hσ, (Bundle.contMDiff_zeroSection ℝ V₂ x).mdifferentiableAt (n := 1) (by simp)⟩
  have hL := (cov₁.prod cov₂).diracOperator_clifford_eq (V := V₁ ×ᵇ V₂) c T
    (τ := fun y ↦ (σ y, 0))
    (fun u w ↦ (c x).apply_apply_add_swap_eq_neg_two_inner hcl u (T x) w)
    (ContinuousLinearMap.ext fun w ↦ by
      rw [(isCliffordCompatibleAt_iff _ _ _).1 ((isCliffordCompatible_iff _ _ _).1 h x) hT hσ' w,
        hTx]
      simp)
  -- Read the identity for `(σ, 0)` on the first summand.
  have hL₁ := congrArg Prod.fst hL
  simp only [prod_apply, diracOperator_prod_apply hc, hc, Prod.fst_sub, Prod.fst_neg,
    Prod.smul_fst] at hL₁
  exact hL₁

end Local

section Integral

variable {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  [IsContMDiffRiemannianBundle I ∞ F₁ V₁]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, InnerProductSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {cov₁ : _root_.CovariantDerivative I F₁ V₁} {cov₂ : _root_.CovariantDerivative I F₂ V₂}
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
  {c : Π x : M, TangentSpace I x →L[ℝ] V₁ x × V₂ x →L[ℝ] V₁ x × V₂ x}
  {c₁ : Π x : M, TangentSpace I x →L[ℝ] V₂ x →L[ℝ] V₁ x}
  {c₂ : Π x : M, TangentSpace I x →L[ℝ] V₁ x →L[ℝ] V₂ x}
  [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **The energy identity of a chiral harmonic section along a parallel field.** Let
`c(v) (s₁, s₂) = (c₁(v) s₂, c₂(v) s₁)` with `c₁` and `c₂` smooth be a Clifford multiplication of
`T M` on `V₁ ⊕ V₂` with `c(v)² = -⟪v, v⟫`, such that `c₁(v)` is minus the adjoint of `c₂(v)`, and
let `∇¹ ⊕ ∇²` be Clifford compatible with `c` and the Levi-Civita connection, with `∇¹` metric. Let
`T` be a parallel vector field and `(eᵢ)` an orthonormal basis of each tangent space; the bases
need not vary continuously. Then for a compactly supported smooth section `σ` of `V₁` with
`D⁺ σ = 0`,

`2 ∫ ‖∇¹_T σ‖² dV = -∫ ⟪σ, c₁(T) ∑ᵢ c₂(eᵢ) R¹(T, eᵢ) σ⟫ dV`

for the Riemannian volume, where `R¹` is the curvature of `∇¹`. -/
theorem two_mul_integral_norm_sq_eq_neg_integral_curvatureTensor_of_prod
    (h : (cov₁.prod cov₂).IsCliffordCompatible (leviCivitaConnection I M) c)
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1))
    (hc₁ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₂ →L[ℝ] F₁)) ∞ (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] F₂ →L[ℝ] F₁) (E := fun z ↦ TangentSpace I z →L[ℝ] V₂ z →L[ℝ] V₁ z) y (c₁ y)))
    (hc₂ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₁ →L[ℝ] F₂)) ∞ (fun y ↦ TotalSpace.mk'
      (E →L[ℝ] F₁ →L[ℝ] F₂) (E := fun z ↦ TangentSpace I z →L[ℝ] V₁ z →L[ℝ] V₂ z) y (c₂ y)))
    (hcl : ∀ x v s, c x v (c x v s) = -⟪v, v⟫ • s)
    (hskew : ∀ x (v : TangentSpace I x) (s : V₁ x) (t : V₂ x), ⟪c₂ x v s, t⟫ = -⟪s, c₁ x v t⟫)
    (hcov₁ : cov₁.IsMetricCompatible)
    (hT : CMDiff ∞ (T% T)) (hTpar : ∀ x, leviCivitaConnection I M T x = 0)
    {σ : Π y : M, V₁ y} (hσ : CMDiff ∞ (T% σ)) (hσc : IsCompact (closure {x | σ x ≠ 0}))
    (hD : ∀ x, cov₁.diracOperator c₂ σ x = 0)
    {ι : Type*} [Fintype ι] (b : ∀ x, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    2 * ∫ x, ‖cov₁ σ x (T x)‖ ^ 2 ∂riemannianVolume I M =
      -∫ x, ⟪σ x, c₁ x (T x) (∑ i, c₂ x (b x i)
        (cov₁.curvatureTensor x (T x) (b x i) (σ x)))⟫ ∂riemannianVolume I M := by
  have hTσ : CMDiff ∞ (T% (fun y ↦ cov₁ σ y (T y))) := cov₁.contMDiff_apply hT (by simpa using hσ)
  have hcT : CMDiff ∞ (T% (fun y ↦ c₂ y (T y) (σ y))) :=
    (hc₂.clm_bundle_apply hT).clm_bundle_apply hσ
  have hTσc : IsCompact (closure {x | cov₁ σ x (T x) ≠ 0}) :=
    hσc.of_isClosed_subset isClosed_closure <| closure_minimal (fun x hx ↦ by
      by_contra hx'
      exact hx (by rw [cov₁.apply_eq_zero_of_notMem_closure hx', zero_apply])) isClosed_closure
  -- Integrate `⟪D⁺ (∇_T σ), c₂(T) σ⟫` by parts.
  have hibp := hcov₁.integral_inner_diracOperator_left_eq_right_of_isCompact_left (cov' := cov₂)
    (c := c₂) (c' := c₁) hc₁ hskew (fun Y τ hY hτ x u ↦ by
      have hτ' : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁ × F₂))
          (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (0, τ y)) x :=
        Bundle.mdifferentiableAt_section_prod_iff.2
          ⟨(Bundle.contMDiff_zeroSection ℝ V₁ x).mdifferentiableAt (n := 1) (by simp),
            hτ.mdifferentiableAt (by simp)⟩
      have h' := congrArg Prod.fst ((isCliffordCompatibleAt_iff _ _ _).1
        ((isCliffordCompatible_iff _ _ _).1 h x) (hY.mdifferentiableAt (by simp)) hτ' u)
      simpa only [prod_apply, hc, Prod.fst_add] using h') hTσ hcT hTσc
  have hzero (x : M) : cov₂ (cov₁.diracOperator c₂ σ) x = 0 := by
    rw [show cov₁.diracOperator c₂ σ = 0 from funext hD]
    exact cov₂.isCovariantDerivativeOnUniv.zero
  have hleft (x : M) : ⟪cov₁.diracOperator c₂ (fun y ↦ cov₁ σ y (T y)) x, c₂ x (T x) (σ x)⟫ =
      ⟪σ x, c₁ x (T x) (∑ i, c₂ x (b x i) (cov₁.curvatureTensor x (T x) (b x i) (σ x)))⟫ := by
    have hcomm := h.covariantDerivative_diracOperator_sub_eq_sum_of_prod hc hc₁ hc₂ hT (hTpar x) hσ
      (b x)
    rw [hzero, zero_apply, zero_sub] at hcomm
    rw [← neg_neg (cov₁.diracOperator c₂ _ x), hcomm, inner_neg_left, real_inner_comm, hskew,
      neg_neg]
  have hright (x : M) : ⟪cov₁ σ x (T x), cov₂.diracOperator c₁ (fun y ↦ c₂ y (T y) (σ y)) x⟫ =
      -2 * ‖cov₁ σ x (T x)‖ ^ 2 := by
    rw [h.diracOperator_clifford_eq_of_prod hc (hcl x) (hT.mdifferentiableAt (by simp)) (hTpar x)
      (hσ.mdifferentiableAt (by simp)), hD, map_zero, neg_zero, zero_sub, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul]
  simp only [hleft, hright, integral_const_mul] at hibp
  linarith

end Integral

end CovariantDerivative.IsCliffordCompatible
