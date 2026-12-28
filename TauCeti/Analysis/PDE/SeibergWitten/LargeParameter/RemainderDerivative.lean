/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.TwoFormEquations
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.BilinearField
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic

/-!
# The remainder of the vector equation and its first derivative

Let `V` be a bundle of Clifford modules over an oriented Riemannian four-manifold, with a
connection `∇` compatible with the Clifford multiplication `c` and a parallel complex structure `J`.
Let `χ` be a positive spinor and `θ` a one-form which solve

`D' χ = 0`,   `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η`,

where `D'` is the Dirac operator of `∇' = ∇ + θ ⊗ J`. By the Weitzenböck formula `χ` solves

`∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) (χ - P χ) + 𝔯 = 0`,

where `P` is the projection to the canonical line. In an orthonormal frame `e` the remainder is

`𝔯 = (1 / 2) ∑ᵢⱼ c(eᵢ) c(eⱼ) (R(eᵢ, eⱼ) χ + (1 / 2) η(eᵢ, eⱼ) J χ)`,

with `R` the curvature of `∇`. All terms of size `r` cancel: `𝔯` involves neither `r` nor `θ`. So
`|𝔯|` is bounded by a multiple of `|χ|`, and `|∇'𝔯|` by a multiple of `|χ| + |∇'χ|`, with constants
that only depend on `R`, `∇R`, `η` and `∇η`.

The formula for `𝔯` holds at a single point, in any orthonormal basis of the tangent space. To
differentiate it at a point `x`, take for `e` an orthonormal frame near `x` which is parallel at
`x`. There the derivatives of `e` and of `c` vanish, and since `R(eᵢ, eⱼ)` and `J` commute with `J`,
the endomorphisms applied to `χ` have the same derivative for `∇'` as for `∇`.

## Main results

* `TauCeti.SeibergWitten.`
  `roughLaplacian_add_smul_add_smul_add_sum_sum_eq_zero_of_diracOperator_eq_zero`: the vector
  equation with its remainder.
* `TauCeti.SeibergWitten.norm_covariantDerivative_le_of_eq_sum_sum`: the bound on the first
  derivative of the remainder.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}

/-! ### The remainder of a solution -/

section Equation

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- **The vector equation with its remainder.** Let `χ` solve the Dirac equation of
`∇' = ∇ + θ ⊗ J` near `x`, with `χ x` positive, and let
`dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η` at `x`. If `P` is the Clifford projection of `ω₀` at `x`, then
for every orthonormal basis `b` of the tangent space at `x`

`∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) (χ - P χ) + (1 / 2) ∑ᵢⱼ c(bᵢ) c(bⱼ) (R(bᵢ, bⱼ) χ +
(1 / 2) η(bᵢ, bⱼ) J χ) = 0`

at `x`, where `R` is the curvature of `∇`. -/
theorem roughLaplacian_add_smul_add_smul_add_sum_sum_eq_zero_of_diracOperator_eq_zero
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (oM : Manifold.Orientation I M (Fin (2 + 2)))
    (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
    (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0) {x : M} {τ : TangentSpace I x ≃ₗᵢ[ℝ] U}
    (hτo : Orientation.map (Fin (2 + 2)) τ.toLinearEquiv (oM.orientationAt x) = o)
    {κ : V x ≃ₗᵢ[ℝ] W} (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
    (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    {P : V x →L[ℝ] V x} {ω₀ : SmoothForm I M ℝ 2} {Ω : ⋀[ℝ]^2 U}
    (hΩω : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫_ℝ = ω₀.val x ![u, w])
    (hkl : 2 + 2 = finrank ℝ U)
    (hPκ : ∀ (s : V x) (ψ : positiveHalfSpinors o ρ), κ s = ψ →
      κ (P s) = cliffordProjection o ρ Ω ψ)
    {r : ℝ} {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}
    (hχ : CMDiff ∞ (T% χ)) (hχ₀ : κ (χ x) ∈ positiveHalfSpinors o ρ)
    (hD : ∀ᶠ y in 𝓝 x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ y = 0)
    (hF : ∀ u w : TangentSpace I x,
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w])
    {ι' : Type*} [Fintype ι'] (b : OrthonormalBasis ι' ℝ (TangentSpace I x)) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
        (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P (χ x)) +
      (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (χ x) +
        ((2 : ℝ)⁻¹ * η.val x ![b i, b j]) • J x (χ x))) = 0 := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  obtain ⟨G, η', hG, hη, -, hF'⟩ := exists_add_hodgeStar_eq (η := η.val)
    (α := (mextDerivₗ I 1 θ).val) (κ := κ.toLinearIsometry) (χ₀ := ⟨κ (χ x), hχ₀⟩)
    o hQ hkl oM hτo hκc hκJ rfl hΩω fun u w ↦ by
      rw [← hF u w, Submodule.coe_add, SmoothForm.coe_hodgeStar, Pi.add_apply, _root_.add_apply]
  simp only [mextDerivₗ_apply] at hG
  have h := roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero o hQ hkl hρ h₂
    cov θ hJs hχ
    (apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := τ.toLinearIsometry)
      (κ := κ.toLinearIsometry) hκc)
    (fun hv hs ↦ hcd ((hv x).mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp)))
    (apply_apply_comm_of_isometry (κ := κ.toLinearIsometry) hκc hκJ)
    (covariantDerivative_clm_apply_of_hom_eq_zero cov cov ((hJs x).mdifferentiableAt (by simp))
      ((hχ x).mdifferentiableAt (by simp)) (hJp x)) (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I)
    (by rw [torsion_leviCivitaConnection_eq_zero]; rfl)
    (fun hv hs w ↦ (isCliffordCompatibleAt_iff _ _ _).1 (hcomp x)
      ((hv x).mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp)) w)
    τ κ hκc hκJ hG (χ₀ := ⟨κ (χ x), hχ₀⟩) rfl hF' b hD
  -- The component of `χ` off the canonical line, read in the frame, is `P(-Ω) χ₀`.
  have hβ : κ.symm (cliffordProjection o ρ (-Ω) ⟨κ (χ x), hχ₀⟩ : W) = χ x - P (χ x) := by
    rw [cliffordProjection_neg_apply, Submodule.coe_sub, ← hPκ (χ x) ⟨κ (χ x), hχ₀⟩ rfl,
      ← map_sub, LinearIsometryEquiv.symm_apply_apply]
  -- The forcing term is the Clifford contraction of `η`.
  have hC := map_inv_two_smul_sum_sum_eq_cliffordRestriction_apply o hQ τ κ hκc hκJ (η.val x) hη
    (s := χ x) (χ₀ := ⟨κ (χ x), hχ₀⟩) rfl b
  rw [hβ, ← hC, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.symm_apply_apply] at h
  rw [← h]
  simp only [map_add, map_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]

end Equation

/-! ### The derivative of the remainder -/

section Derivative

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The derivative of a Clifford contraction in a frame parallel at a point.** Let `∇` be
Clifford compatible at `x` with a connection `∇ᵀ` on the tangent bundle, let the vector fields `eᵢ`
satisfy `∇ᵀeᵢ = 0` and `|eᵢ| ≤ 1` at `x`, and let `sᵢⱼ` be sections with `|∇_v sᵢⱼ| ≤ a` at `x`. If
`|c(u) s| ≤ |u| |s|`, then `|∇_v (½ ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) sᵢⱼ)| ≤ (N² / 2) a`, with `N` the number of
vector fields. -/
private theorem norm_covariantDerivative_sum_sum_clifford_le
    {cov : _root_.CovariantDerivative I F V}
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)} {x : M}
    (hcomp : cov.IsCliffordCompatibleAt covT c x)
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hcn : ∀ (v : TangentSpace I x) (s : V x), ‖c x v s‖ ≤ ‖v‖ * ‖s‖)
    {κ : Type*} [Fintype κ] {e : κ → Π y : M, TangentSpace I y}
    (he : ∀ i, MDiffAt (T% (e i)) x) (hep : ∀ i, covT (e i) x = 0) (hen : ∀ i, ‖e i x‖ ≤ 1)
    {s : κ → κ → Π y : M, V y} (hs : ∀ i j, MDiffAt (T% (s i j)) x) (v : TangentSpace I x)
    {a : ℝ} (ha : ∀ i j, ‖cov (s i j) x v‖ ≤ a) :
    ‖cov (fun y ↦ (2 : ℝ)⁻¹ • ∑ i, ∑ j, c y (e i y) (c y (e j y) (s i j y))) x v‖ ≤
      Fintype.card κ ^ 2 / 2 * a := by
  let t : κ × κ → Π y : M, V y := fun p y ↦ c y (e p.1 y) (c y (e p.2 y) (s p.1 p.2 y))
  have ht (p : κ × κ) : MDiffAt (T% (t p)) x := hcd (he p.1) (hcd (he p.2) (hs p.1 p.2))
  have hfun : (fun y ↦ (2 : ℝ)⁻¹ • ∑ i, ∑ j, c y (e i y) (c y (e j y) (s i j y))) =
      ∑ p, (2 : ℝ)⁻¹ • t p := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, t, Finset.smul_sum, Fintype.sum_prod_type]
  rw [hfun, cov.isCovariantDerivativeOnUniv.sum_smul_const _ fun p _ ↦ ht p, FunLike.coe_sum,
    Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2⁻¹ * a) fun p _ ↦ ?_).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast; ring))
  -- `e` is parallel at `x`, so only the sections `s` are differentiated.
  have hp := (isCliffordCompatibleAt_iff _ _ _).1 hcomp
  have h : cov (t p) x v = c x (e p.1 x) (c x (e p.2 x) (cov (s p.1 p.2) x v)) := by
    rw [hp (he p.1) (hcd (he p.2) (hs p.1 p.2)) v, hp (he p.2) (hs p.1 p.2) v, hep, hep]
    simp
  have hle (i : κ) (u : V x) : ‖c x (e i x) u‖ ≤ ‖u‖ :=
    (hcn _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hen i))
  rw [FunLike.coe_smul, Pi.smul_apply, h, norm_smul, Real.norm_of_nonneg (by norm_num)]
  gcongr
  exact ((hle _ _).trans (hle _ _)).trans (ha p.1 p.2)

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffCovariantDerivative cov ∞] in
/-- The endomorphism field `½ B(Y, Z) J` for a field `B` of bilinear forms and a parallel `J` has
the derivative `½ (∇ᵀ_v B)(Y, Z) J` at a point where `Y` and `Z` are parallel. -/
private theorem hom_smul_apply_of_parallel (hJp : ∀ x, cov.hom cov J x = 0) {x : M}
    (hJ : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)) x)
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hYp : covT Y x = 0) (hZp : covT Z x = 0) (v : TangentSpace I x) :
    cov.hom cov (fun y ↦ ((2 : ℝ)⁻¹ * B y (Y y) (Z y)) • J y) x v =
      ((2 : ℝ)⁻¹ * covT.derivBilinearTensor B x (Y x) (Z x) v) • J x := by
  have hpair ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x)
      (hτ : MDiffAt (T% τ) x) : MDiffAt (fun y ↦ B y (σ y) (τ y)) x :=
    hB.clm_bundle_apply₂_trivial hσ hτ
  have hf := hpair hY hZ
  have h := (cov.hom cov).isCovariantDerivativeOnUniv.smul_const (2 : ℝ)⁻¹ (hf.smul_section hJ)
  have h' := (cov.hom cov).isCovariantDerivativeOnUniv.leibniz hJ hf
  have hfun : (fun y ↦ ((2 : ℝ)⁻¹ * B y (Y y) (Z y)) • J y) =
      (2 : ℝ)⁻¹ • ((fun y ↦ B y (Y y) (Z y)) • J) := by
    funext y
    simp [mul_smul]
  rw [covT.derivBilinearTensor_apply hpair hY hZ v, hYp, hZp, hfun, h, h', hJp x]
  ext u
  simp [mul_smul]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The curvature `R(Y, Z)`, as a field of endomorphisms, has the derivative `(∇_v R)(Y, Z)` at a
point where `Y` and `Z` are parallel. -/
private theorem hom_curvatureTensorCLM_apply_of_parallel {x : M}
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hYp : covT Y x = 0) (hZp : covT Z x = 0) (v : TangentSpace I x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
        (cov.curvatureTensorCLM y (Y y) (Z y))) x ∧
      ∀ s, cov.hom cov (fun y ↦ cov.curvatureTensorCLM y (Y y) (Z y)) x v s =
        cov.derivCurvatureTensor covT x v (Y x) (Z x) s := by
  -- Cache the nested operator norms to bound instance search for the Hom-bundle evaluations.
  let _ : NormedAddCommGroup (F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) := inferInstance
  have hR := (cov.contMDiff_curvatureTensorCLM x).mdifferentiableAt (by simp)
  have hRY := hR.clm_bundle_apply hY
  refine ⟨hRY.clm_bundle_apply hZ, fun s ↦ ?_⟩
  have h := hom_hom_apply covT covT (cov.hom cov) hR hY hZ v
  rw [← derivCurvatureTensorCLM_eq_hom, hYp, hZp] at h
  simpa using (DFunLike.congr_fun h s).symm

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The derivative of the coefficient `(R(Y, Z) + ½ η(Y, Z) J) χ` of the remainder, for the twisted
connection `∇' = ∇ + θ ⊗ J`, at a point where the unit vector fields `Y` and `Z` are parallel. The
endomorphisms `R(Y, Z) + ½ η(Y, Z) J` commute with `J`, so their derivatives do not see the
twist. -/
private theorem norm_covariantDerivative_coefficient_le
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0) {x : M} (hJn : ‖J x‖ ≤ 1)
    (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) {χ : Π y : M, V y}
    (hχ : MDiffAt (T% χ) x) {C₀ C₁ Λ₀ Λ₁ : ℝ}
    (hR : ∀ (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ C₀ * ‖u‖ * ‖w‖ * ‖s‖)
    (hdR : ∀ (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor covT x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    (hη : ∀ u w : TangentSpace I x, |η.val x ![u, w]| ≤ Λ₀ * ‖u‖ * ‖w‖)
    (hdη : ∀ u w v : TangentSpace I x, |covT.derivBilinearTensor
      (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ₁ * ‖u‖ * ‖w‖ * ‖v‖)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hYp : covT Y x = 0) (hZp : covT Z x = 0) (hYn : ‖Y x‖ = 1) (hZn : ‖Z x‖ = 1)
    (v : TangentSpace I x) :
    MDiffAt (T% fun y ↦ cov.curvatureTensor y (Y y) (Z y) (χ y) +
        ((2 : ℝ)⁻¹ * η.val y ![Y y, Z y]) • J y (χ y)) x ∧
      ‖cov.addOneForm (smulRightOneForm θ J) (fun y ↦ cov.curvatureTensor y (Y y) (Z y) (χ y) +
          ((2 : ℝ)⁻¹ * η.val y ![Y y, Z y]) • J y (χ y)) x v‖ ≤
        (C₁ + Λ₁ / 2) * ‖v‖ * ‖χ x‖ +
          (C₀ + Λ₀ / 2) * ‖cov.addOneForm (smulRightOneForm θ J) χ x v‖ := by
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  let B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ SmoothBundleForm.toBilinearSection η y
  have hBη (y : M) (u w : TangentSpace I y) : B y u w = η.val y ![u, w] :=
    SmoothBundleForm.toBilinearSection_apply_apply η y u w
  have hBd := η.mdifferentiableAt_bilinearField_of_eq hBη x
  have hJd := (hJs x).mdifferentiableAt (by simp)
  let A₁ (y : M) : V y →L[ℝ] V y := cov.curvatureTensorCLM y (Y y) (Z y)
  let A₂ (y : M) : V y →L[ℝ] V y := ((2 : ℝ)⁻¹ * B y (Y y) (Z y)) • J y
  obtain ⟨h₁, h₁'⟩ := hom_curvatureTensorCLM_apply_of_parallel (cov := cov) hY hZ hYp hZp v
  have h₂ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A₂ y)) x :=
    MDifferentiableAt.smul_section
      (mdifferentiableAt_const.mul (hBd.clm_bundle_apply₂_trivial hY hZ)) hJd
  have hA := mdifferentiableAt_add_section h₁ h₂
  have hfun : (fun y ↦ cov.curvatureTensor y (Y y) (Z y) (χ y) +
      ((2 : ℝ)⁻¹ * η.val y ![Y y, Z y]) • J y (χ y)) = fun y ↦ (A₁ + A₂) y (χ y) := by
    funext y
    simp [A₁, A₂, hBη]
  have hAJ : ((A₁ + A₂) x).comp (J x) = (J x).comp ((A₁ + A₂) x) := by
    ext s
    simp [A₁, A₂, curvatureTensor_clm_apply_of_hom_eq_zero cov cov isOpen_univ (Set.mem_univ x)
      hJs.contMDiffOn (fun y _ ↦ hJp y) (Y x) (Z x) s]
  have hJle (s : V x) : ‖J x s‖ ≤ ‖s‖ := by simpa using (J x).le_of_opNorm_le hJn s
  refine ⟨by simpa [A₁, A₂, hBη] using hA.clm_bundle_apply hχ, ?_⟩
  rw [hfun, covariantDerivative_clm_apply cov' cov' hA hχ v,
    hom_addOneForm_smulRightOneForm cov θ J hA hAJ,
    (cov.hom cov).isCovariantDerivativeOnUniv.add h₁ h₂, add_apply, add_apply, h₁',
    hom_smul_apply_of_parallel hJp hJd hBd hY hZ hYp hZp]
  have hdR' := hdR v (Y x) (Z x) (χ x)
  have hdη' := hdη (Y x) (Z x) v
  have hR' := hR (Y x) (Z x) (cov' χ x v)
  have hη' := hη (Y x) (Z x)
  rw [hYn, hZn, mul_one, mul_one] at hdR' hdη' hR' hη'
  have h2 : |(2 : ℝ)⁻¹| = 2⁻¹ := abs_of_pos (by norm_num)
  have hS (t : ℝ) {a : ℝ} (ht : |t| ≤ a) (s : V x) :
      ‖((2 : ℝ)⁻¹ * t) • J x s‖ ≤ 2⁻¹ * a * ‖s‖ := by
    have ha := (abs_nonneg t).trans ht
    rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, h2]
    gcongr
    exact hJle s
  have hE : (A₁ + A₂) x (cov' χ x v) = cov.curvatureTensor x (Y x) (Z x) (cov' χ x v) +
      ((2 : ℝ)⁻¹ * η.val x ![Y x, Z x]) • J x (cov' χ x v) := by simp [A₁, A₂, hBη]
  rw [hE, smul_apply]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hdR'
    (hS _ hdη' _))) ((norm_add_le _ _).trans (add_le_add hR' (hS _ hη' _)))).trans_eq ?_)
  ring

/-- **The first derivative of the remainder of the vector equation.** Suppose that near `x`, in
every orthonormal basis `b` of the tangent space,

`ϱ = (1 / 2) ∑ᵢⱼ c(bᵢ) c(bⱼ) (R(bᵢ, bⱼ) χ + (1 / 2) η(bᵢ, bⱼ) J χ)`,

where `R` is the curvature of `∇`. If `|R| ≤ C₀`, `|∇R| ≤ C₁`, `|η| ≤ Λ₀` and `|∇η| ≤ Λ₁` at `x`,
then for `∇' = ∇ + θ ⊗ J` and `n` the dimension

`|∇'_v ϱ| ≤ (n² / 2) ((C₁ + Λ₁ / 2) |v| |χ| + (C₀ + Λ₀ / 2) |∇'_v χ|)`

at `x`. The constants do not depend on `θ`. -/
theorem norm_covariantDerivative_le_of_eq_sum_sum [I.Boundaryless]
    (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
    (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0) {x : M}
    (hcn : ∀ (v : TangentSpace I x) (s : V x), ‖c x v s‖ ≤ ‖v‖ * ‖s‖)
    (hJn : ‖J x‖ ≤ 1) (hJc : ∀ (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) {χ ϱ : Π y : M, V y}
    (hχ : MDiffAt (T% χ) x) (hϱ : MDiffAt (T% ϱ) x)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (TangentSpace I x))
    (heq : ∀ᶠ y in 𝓝 x, ∀ b' : OrthonormalBasis κ ℝ (TangentSpace I y),
      ϱ y = (2 : ℝ)⁻¹ • ∑ i, ∑ j, c y (b' i) (c y (b' j)
        (cov.curvatureTensor y (b' i) (b' j) (χ y) +
          ((2 : ℝ)⁻¹ * η.val y ![b' i, b' j]) • J y (χ y))))
    {C₀ C₁ Λ₀ Λ₁ : ℝ}
    (hR : ∀ (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ C₀ * ‖u‖ * ‖w‖ * ‖s‖)
    (hdR : ∀ (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor (leviCivitaConnection I M) x v u w s‖ ≤
        C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    (hη : ∀ u w : TangentSpace I x, |η.val x ![u, w]| ≤ Λ₀ * ‖u‖ * ‖w‖)
    (hdη : ∀ u w v : TangentSpace I x, |(leviCivitaConnection I M).derivBilinearTensor
      (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ₁ * ‖u‖ * ‖w‖ * ‖v‖)
    (v : TangentSpace I x) :
    ‖cov.addOneForm (smulRightOneForm θ J) ϱ x v‖ ≤ Fintype.card κ ^ 2 / 2 *
      ((C₁ + Λ₁ / 2) * ‖v‖ * ‖χ x‖ +
        (C₀ + Λ₀ / 2) * ‖cov.addOneForm (smulRightOneForm θ J) χ x v‖) := by
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  obtain ⟨e, he, heb, hep, hex⟩ := exists_contMDiff_geodesicFrame b
  have hed (i : κ) : MDiffAt (T% (e i)) x := (he i).mdifferentiableAt (by simp)
  have hen (i : κ) : ‖e i x‖ = 1 := by rw [hex]; exact b.orthonormal.1 i
  have hA (i j : κ) := norm_covariantDerivative_coefficient_le hJs hJp hJn θ η hχ hR hdR hη hdη
    (hed i) (hed j) (hep i) (hep j) (hen i) (hen j) v
  -- Near `x` the remainder is the contraction in the frame `e`.
  have hloc : ∀ᶠ y in 𝓝 x, ϱ y = (2 : ℝ)⁻¹ • ∑ i, ∑ j, c y (e i y) (c y (e j y)
      (cov.curvatureTensor y (e i y) (e j y) (χ y) +
        ((2 : ℝ)⁻¹ * η.val y ![e i y, e j y]) • J y (χ y))) := by
    filter_upwards [heq, heb] with y hy ⟨b', hb'⟩
    simpa only [hb'] using hy b'
  rw [cov'.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hϱ
    (hϱ.congr_of_eventuallyEq (hloc.mono fun y hy ↦ by simp only [hy])) Filter.univ_mem hloc]
  exact norm_covariantDerivative_sum_sum_clifford_le (covT := leviCivitaConnection I M)
    ((isCliffordCompatibleAt_iff _ _ _).2 fun Y t hY ht w ↦
      addOneForm_smulRightOneForm_clifford_apply θ hJc
        ((isCliffordCompatibleAt_iff _ _ _).1 (hcomp x) hY ht w)) hcd hcn hed hep
    (fun i ↦ (hen i).le) (fun i j ↦ (hA i j).1) v fun i j ↦ (hA i j).2

end Derivative

end TauCeti.SeibergWitten
