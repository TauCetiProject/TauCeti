/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.ProjectedCurvature
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Twist
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Twist

/-!
# Taubes's projected Seiberg–Witten equations on `s_ω ⊗ E`

Let `B` be a Riemannian four-manifold with an orthogonal almost complex structure `j` whose Kähler
form `ω` is closed, `s_ω` its canonical `Spinᶜ` structure, `u₀` the canonical spinor and `A₀` the
canonical connection (`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection`), for which
`D⁺_{A₀} u₀ = 0`. Let `L` be a smooth principal `U(1)`-bundle and `E = L ×_{U(1)} ℂ` its Hermitian
line. The positive half-spinors of the twist `s_ω ⊗ E = s_ω.twist L` are `W⁺ = E ⊕ K⁻¹E`, and this
file writes the Seiberg–Witten equations on them in Taubes's form. All connections are over the
Levi-Civita connection, and a circle connection has curvature `F_A = i F` for a real two-form `F`.

**The unknowns.** Every connection on the determinant circle bundle of the twist is `A = A₀ + 2 a`
for a unique connection `a` on `L`
(`TauCeti.SpinCStructure.existsUnique_detConnectionForm_twistConnectionForm_eq`), and every smooth
positive spinor field is `ψ = u₀ ⊗ α + β` for smooth sections `α` of `E` and `β` of `K⁻¹E`, the
kernel of the projection `P_α` onto `u₀ ⊗ E`
(`TauCeti.OrthonormalFrameBundle.exists_contMDiff_eq_canonicalSpinor_tmul_add`).

**The Dirac equation.** By the Leibniz rule and `D⁺_{A₀} u₀ = 0`,
`D⁺_A (u₀ ⊗ α) = ∑ᵢ c(eᵢ) u₀ ⊗ ∇^a_{eᵢ} α`. This is the Dirac symbol on the canonical spinor, which
sees only the antiholomorphic part of `∇^a α`, so `|D⁺_A (u₀ ⊗ α)| = 2 |∂bar_a α|`. If `D⁺_A ψ = 0`,
then `2 |∂bar_a α| = |D⁺_A β|`, and so `|∂bar_a α| ≤ |∇_A β|`.

**The curvature equation.** The perturbation is `η_r = F_{A₀}⁺ - (r / 4) ω`
(`TauCeti.OrthonormalFrameBundle.canonicalPerturbation`), with a further forcing `ζ` that vanishes
for Taubes's own equations. As `F_A = F_{A₀} + 2 F_a`, the equation `F_A⁺ = q(√r ψ) + η_r + ζ` says
`G + ⋆G = (r / 4) ω - q(√r ψ) - ζ` for `G = -F_a`, and its component along `ω` is

`⟪ω, -F_a⟫ / 2 = (r / 8) (1 - |α|² + |β|²) - ⟪ω, ζ⟫ / 4`.

For the trivial line these are the equations used in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Uniqueness`, where `α` is a function.

## Main results

* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `norm_halfSpinorDiracOperator_twist_canonicalSpinor_tmul`: `|D⁺_A (u₀ ⊗ α)| = 2 |∂bar_a α|`.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.two_mul_norm_covariantDBar_eq`,
  `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.norm_covariantDBar_le_twist`: the projected
  Dirac equation.
* `TauCeti.OrthonormalFrameBundle.inner_kahlerForm_neg_circleCurvature_div_two_eq`: the projected
  curvature equation.
* `TauCeti.OrthonormalFrameBundle.exists_contMDiff_eq_canonicalSpinor_tmul_add`: the splitting
  `ψ = u₀ ⊗ α + β` of smooth spinor fields.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.exists_projected_equations_twist`: every
  smooth solution of the perturbed equations on `s_ω ⊗ E` has this form and satisfies both projected
  equations.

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
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace TensorProduct
  TauCeti.ModuleTopology

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCanonicalTwist {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalTwistModel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)] : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

/-! ### Algebra on a fibre -/

/-- The curvature equation for `F_A = F_{A₀} + 2 F_a`, solved for the self-dual part of `F_a`. -/
private theorem neg_add_neg_eq_sub_of_inv_two_smul_eq {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {f₀ f₀' f f' q w z : Y}
    (h : (2 : ℝ)⁻¹ • (f₀ + (2 : ℝ) • f + (f₀' + (2 : ℝ) • f')) =
      q + ((2 : ℝ)⁻¹ • (f₀ + f₀') - w) + z) : -f + -f' = w - q - z := by
  linear_combination (norm := module) (-1 : ℝ) • h

section Fiber

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {J : ∀ x, E x ≃ₗᵢ[ℝ] E x} [ContinuousFiberNorm F E]
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- A fibre of the Hermitian line `L ×_{U(1)} ℂ` has a unit vector `z`, and the coordinate `Φ` with
`w = Φ(w) z` is a complex-linear isometry. -/
private theorem exists_norm_eq_one_and_eq_smul (x : X) :
    ∃ (z : AssociatedBundle Circle L ℂ x) (Φ : AssociatedBundle Circle L ℂ x →L[ℝ] ℂ),
      ‖z‖ = 1 ∧ (∀ w, w = Φ w • z) ∧ (∀ (c : ℂ) w, Φ (c • w) = c * Φ w) ∧ ∀ w, ‖Φ w‖ = ‖w‖ := by
  obtain ⟨q⟩ : Nonempty (L x) := nonempty_fiber_of_nonempty Circle L x
  let Φ := (AssociatedBundle.mkLinearIsometryEquiv (F := ℂ) ℂ Circle q).symm
  refine ⟨AssociatedBundle.mk Circle q (1 : ℂ),
    (Φ.toContinuousLinearEquiv : AssociatedBundle Circle L ℂ x →L[ℂ] ℂ).restrictScalars ℝ,
    by rw [AssociatedBundle.norm_mk, norm_one], fun w ↦ ?_, fun c w ↦ Φ.map_smul c w, Φ.norm_map⟩
  rw [← AssociatedBundle.mk_eq_smul_mk_one,
    ← AssociatedBundle.mkLinearIsometryEquiv_apply (𝕜 := ℂ)]
  exact (Φ.symm_apply_apply w).symm

/-- The canonical `Spinᶜ` structure, abbreviated in this section. -/
local notation "𝔠" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The canonical spinor, abbreviated in this section. -/
local notation "𝔲₀" => canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

include hJV hu in
/-- **The norm of the Dirac symbol on `u₀ ⊗ E`.** Let `l : E x → ℂ` be real linear with
complex-antilinear part `D v = (l v + i l (J v)) / 2`, and let `z` be a vector of the fibre at `x`
of the Hermitian line `L ×_{U(1)} ℂ`. In every orthonormal basis `f` of `E x`,
`‖∑ᵢ c(fᵢ) u₀ ⊗ l(fᵢ) z‖ = 2 ‖D‖ ‖u‖ ‖z‖`. -/
theorem norm_halfSpinorBundleTwistEquiv_symm_sum_cliffordMul_canonicalSpinor_tmul_smul {x : X}
    {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℝ (E x)) (l : E x →L[ℝ] ℂ) {D : E x →L[ℝ] ℂ}
    (hD : ∀ v, D v = (l v + Complex.I * l (J x v)) / 2) (z : AssociatedBundle Circle L ℂ x) :
    ‖((𝔠).halfSpinorBundleTwistEquiv L o hQ b ρ hρ (-1) x).symm
      (∑ i, (𝔠).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x (f i) (𝔲₀ u x) ⊗ₜ[ℂ] (l (f i) • z))‖ =
      2 * ‖D‖ * ‖u‖ * ‖z‖ := by
  rw [Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul (l (f i)) _ z).symm,
    ← TensorProduct.sum_tmul, SpinCStructure.norm_halfSpinorBundleTwistEquiv_symm_tmul,
    norm_sum_smul_cliffordMul_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu f l hD]

variable (hu₁ : ‖u‖ = 1) {x : X} [FiniteDimensional ℝ (E x)] {Jx : AlmostComplexStructure (E x)}
  (hJx : ∀ v, Jx v = J x v)
  (hωV : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V) JV.kahlerForm =
    JV.kahlerForm)
  (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2)

include hJV hu hu₁ hJx hωV hrank in
/-- **The component of a positive spinor of `s_ω ⊗ L_ℂ` along the canonical spinor.** For
`ψ ∈ W⁺(s_ω ⊗ L_ℂ)_x` there is `α ∈ (L_ℂ)_x` with `P_α ψ = u₀ ⊗ α`, and it is the contraction of `ψ`
with `u₀`: `⟪z, α⟫ = ⟪u₀ ⊗ z, ψ⟫` for all `z ∈ (L_ℂ)_x`. -/
theorem exists_cliffordProjection_twist_kahlerForm_apply_eq
    (ψ : ((𝔠).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ∃ α : AssociatedBundle Circle L ℂ x,
      ((𝔠).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ =
        ((𝔠).halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm (𝔲₀ u x ⊗ₜ[ℂ] α) ∧
      ∀ z, ⟪z, α⟫_ℂ =
        ⟪((𝔠).halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm (𝔲₀ u x ⊗ₜ[ℂ] z), ψ⟫_ℂ := by
  obtain ⟨t, rfl⟩ := ((𝔠).halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm.surjective ψ
  induction t using TensorProduct.inductionOn with
  | tmul φ ζ =>
    refine ⟨⟪𝔲₀ u x, φ⟫_ℂ • ζ, ?_, fun z ↦ ?_⟩
    · rw [SpinCStructure.cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul,
        cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hωV hrank
          hJx, TensorProduct.smul_tmul]
    · rw [SpinCStructure.inner_halfSpinorBundleTwistEquiv_symm_tmul]
      exact inner_smul_right (𝕜 := ℂ) z ζ _
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨α₁, hα₁, h₁⟩ := h₁
    obtain ⟨α₂, hα₂, h₂⟩ := h₂
    exact ⟨α₁ + α₂, by rw [map_add, map_add, hα₁, hα₂, TensorProduct.tmul_add, map_add],
      fun z ↦ ((inner_add_right z α₁ α₂).trans (congrArg₂ (· + ·) (h₁ z) (h₂ z))).trans
        (by rw [map_add]; exact (inner_add_right _ _ _).symm)⟩

include hJV hu hu₁ hJx hωV hrank in
/-- `P_α` of the twist fixes the summand `u₀ ⊗ L_ℂ`. -/
private theorem cliffordProjection_twist_kahlerForm_canonicalSpinor_tmul
    (z : AssociatedBundle Circle L ℂ x) :
    ((𝔠).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm
      (((𝔠).halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm (𝔲₀ u x ⊗ₜ[ℂ] z)) =
        ((𝔠).halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm (𝔲₀ u x ⊗ₜ[ℂ] z) := by
  rw [SpinCStructure.cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul,
    cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hωV hrank hJx,
    inner_self_eq_one_of_norm_eq_one
      ((norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ x).trans hu₁), one_smul]

end Fiber

/-! ### The projected equations on a symplectic four-manifold -/

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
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

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalTwist :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- The tangent spaces have the dimension of the model space.
local instance factFinrankTangentSpaceCanonicalTwist (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The canonical `Spinᶜ` structure of `(B, j)`, abbreviated in this file. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : B ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- The canonical spinor field `u₀`, abbreviated in this file. -/
local notation "𝔲[" u "]" => canonicalSpinor
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂
  o hQ b ρ hρ u

variable {u : o.HalfSpinModel hQ b ρ hρ 1}
  [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC]
  {hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).frameFiber)}
  {A₀ : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]
  {a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}

/-- The Levi-Civita connection form on the orthonormal frames, abbreviated in this file. -/
local notation "fr" => CovariantDerivative.orthonormalFrameConnectionForm
  (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
    (isMetricCompatible_leviCivitaConnection IB)

/-- The determinant connection `A + 2 a` of the twist, abbreviated in this file. -/
local notation "tw(" A ", " a ")" => SpinCStructure.detConnectionForm
  (SpinCStructure.twist _ _)
  (SpinCStructure.twistConnectionForm _ (SpinCStructure.connectionForm _ hs fr A) a)

/-- The chiral Dirac operator `D_A⁺` of the twist, over the Levi-Civita connection. -/
local notation "Dᴸ[" A "]" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ
  (SpinCStructure.twist L 𝔰) (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) A
  (leviCivitaConnection IB B) rfl (isMetricCompatible_leviCivitaConnection IB)

/-- The `Spinᶜ` connection `∇_A` on the positive half-spinors of the twist, over the Levi-Civita
connection. -/
local notation "∇ᴸ[" A "]" => AssociatedBundle.covariantDerivative
  (F := Orientation.HalfSpinModel o hQ b ρ hρ 1)
  (SpinCStructure.connectionForm (SpinCStructure.twist L 𝔰)
    (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) fr A)

/-- The tensor product `φ ⊗ z`, as a positive half-spinor of the twist. -/
local notation "𝔱[" x "]" => ContinuousLinearEquiv.symm
  (SpinCStructure.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 𝔰 x)

/-- The antiholomorphic derivative `∂bar_a` on the line `E = L ×_{U(1)} ℂ`. -/
local notation "∂bar[" a "]" => CovariantDerivative.covariantDBar
  (AssociatedBundle.covariantDerivative (F := ℂ) a)
  (fun y ↦ ContinuousLinearEquiv.toContinuousLinearMap
    (Complex.smulIEquiv (AssociatedBundle Circle L ℂ y))) j

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by the
canonical `Spinᶜ` structure. -/
local notation "⋆[" x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The curvature two-form `F` of a circle connection at `x`, `F_A = i F`, as a two-vector. -/
local notation "F♯[" hA ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA) x)

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)

include hJV hu hu₁ in
/-- **The Dirac operator on `u₀ ⊗ E` is `2 ∂bar_a`, in norm.** Let the Kähler form of `(B, j)` be
closed, `A₀` the canonical connection and `a` a connection on the line `E = L ×_{U(1)} ℂ`. For a
section `α` of `E` differentiable at `x`, `‖D⁺_{A₀ + 2 a} (u₀ ⊗ α)‖ = 2 ‖∂bar_a α‖` at `x`. -/
theorem IsCanonicalConnection.norm_halfSpinorDiracOperator_twist_canonicalSpinor_tmul
    (hA₀ : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A₀)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hω : (j.kahlerTwoForm hj).IsClosed) (ha : IsConnectionForm a)
    {α : ∀ y, AssociatedBundle Circle L ℂ y} {x : B}
    (hα : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (α y)) x) :
    ‖Dᴸ[tw(A₀, a)] (fun y ↦ 𝔱[y] (𝔲[u] y ⊗ₜ[ℂ] α y)) x‖ = 2 * ‖∂bar[a] α x‖ := by
  let f : OrthonormalBasis (Fin 4) ℝ (TangentSpace IB x) :=
    (stdOrthonormalBasis ℝ (TangentSpace IB x)).reindex (finCongr Fact.out)
  have hu₀ := (contMDiff_canonicalSpinor (IB := IB) (n := ∞)
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
    x).mdifferentiableAt (by simp)
  -- In a unit vector `z` of the line, `∇_v α = l(v) z` for a real-linear `l`.
  obtain ⟨z, Φ, hz, hΦz, hΦ, hΦn⟩ := exists_norm_eq_one_and_eq_smul L x
  have hsum := norm_halfSpinorBundleTwistEquiv_symm_sum_cliffordMul_canonicalSpinor_tmul_smul
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ L hJV hu f
    (Φ.comp (AssociatedBundle.covariantDerivative (F := ℂ) a α x))
    (D := Φ.comp (∂bar[a] α x)) (fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, CovariantDerivative.covariantDBar_apply]
      rw [_root_.map_smul, map_add, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply, hΦ,
        Complex.real_smul, j.tangentLinearIsometryEquiv_apply hj]
      push_cast
      rw [inv_mul_eq_div]) z
  rw [hu₁, hz, mul_one, mul_one,
    ContinuousLinearMap.opNorm_ext (Φ.comp (∂bar[a] α x)) (∂bar[a] α x) fun v ↦ hΦn _] at hsum
  rw [SpinCStructure.halfSpinorDiracOperator_twist_halfSpinorBundleTwistEquiv_symm_tmul hs
    (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB) rfl
    hA₀.isConnectionForm ha hu₀ hα f,
    hA₀.halfSpinorDiracOperator_canonicalSpinor_eq_zero hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁
      hW he hω x, TensorProduct.zero_tmul, zero_add, ← hsum]
  congr 3
  funext i
  rw [ContinuousLinearMap.comp_apply, ← hΦz]

include hJV hu hu₁ in
/-- **The projected Dirac equation for the label `E`**, with `2 ‖∂bar_a α‖` computed by `β`. Let the
Kähler form of `(B, j)` be closed, `A₀` the canonical connection and `a` a connection on the line
`E = L ×_{U(1)} ℂ`. If `ψ = u₀ ⊗ α + β` solves `D⁺_{A₀ + 2 a} ψ = 0` at `x`, for a section `α`
of `E` and a positive half-spinor `β` of the twist that are differentiable at `x`, then
`2 ‖∂bar_a α‖ = ‖D⁺_{A₀ + 2 a} β‖` at `x`. -/
theorem IsCanonicalConnection.two_mul_norm_covariantDBar_eq
    (hA₀ : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A₀)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hω : (j.kahlerTwoForm hj).IsClosed) (ha : IsConnectionForm a)
    {α : ∀ y, AssociatedBundle Circle L ℂ y} {x : B}
    (hα : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (α y)) x)
    {β ψ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hβ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (β y)) x)
    (hψ : ∀ y, ψ y = 𝔱[y] (𝔲[u] y ⊗ₜ[ℂ] α y) + β y) (hD : Dᴸ[tw(A₀, a)] ψ x = 0) :
    2 * ‖∂bar[a] α x‖ = ‖Dᴸ[tw(A₀, a)] β x‖ := by
  have hu₀ := (contMDiff_canonicalSpinor (IB := IB) (n := ∞)
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
    x).mdifferentiableAt (by simp)
  obtain rfl : (fun y ↦ 𝔱[y] (𝔲[u] y ⊗ₜ[ℂ] α y)) + β = ψ := (funext hψ).symm
  rw [SpinCStructure.halfSpinorDiracOperator_def, CovariantDerivative.diracOperator_add _ _
    (SpinCStructure.mdifferentiableAt_halfSpinorBundleTwistEquiv_symm_tmul o hQ b ρ hρ 1 hu₀ hα)
    hβ, ← SpinCStructure.halfSpinorDiracOperator_def,
    ← SpinCStructure.halfSpinorDiracOperator_def] at hD
  rw [← hA₀.norm_halfSpinorDiracOperator_twist_canonicalSpinor_tmul hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ
    hJV hu hu₁ hW he hω ha hα, eq_neg_of_add_eq_zero_left hD, norm_neg]

include hJV hu hu₁ in
/-- **The projected Dirac equation for the label `E`**: `|∂bar_a α| ≤ |∇_A β|`. Let the Kähler form
of `(B, j)` be closed, `A₀` the canonical connection, `a` a connection on the line
`E = L ×_{U(1)} ℂ` and `A = A₀ + 2 a`. If `ψ = u₀ ⊗ α + β` solves `D⁺_A ψ = 0` at `x`, for a section
`α` of `E` and a positive half-spinor `β` of the twist that are differentiable at `x`, then the
antiholomorphic derivative of `α` is bounded at `x` by the covariant derivative of `β` for the
`Spinᶜ` connection of `A`. -/
theorem IsCanonicalConnection.norm_covariantDBar_le_twist
    (hA₀ : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A₀)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hω : (j.kahlerTwoForm hj).IsClosed) (ha : IsConnectionForm a)
    {α : ∀ y, AssociatedBundle Circle L ℂ y} {x : B}
    (hα : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (α y)) x)
    {β ψ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hβ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (β y)) x)
    (hψ : ∀ y, ψ y = 𝔱[y] (𝔲[u] y ⊗ₜ[ℂ] α y) + β y) (hD : Dᴸ[tw(A₀, a)] ψ x = 0) :
    ‖∂bar[a] α x‖ ≤ √((∇ᴸ[tw(A₀, a)]).innerCovariantDerivative β β x) := by
  let f : OrthonormalBasis (Fin 4) ℝ (TangentSpace IB x) :=
    (stdOrthonormalBasis ℝ (TangentSpace IB x)).reindex (finCongr Fact.out)
  have h := SpinCStructure.norm_halfSpinorDiracOperator_le (SpinCStructure.twist L 𝔰)
    (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) tw(A₀, a)
    (leviCivitaConnection IB B) (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (ε' := -1) rfl
    (isMetricCompatible_leviCivitaConnection IB) β x f
  rw [← hA₀.two_mul_norm_covariantDBar_eq hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hω ha hα
    hβ hψ hD, Fintype.card_fin, show √((4 : ℕ) : ℝ) = 2 by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h
  rw [CovariantDerivative.innerCovariantDerivative_eq_sum _ _ _ _ f]
  simp only [real_inner_self_eq_norm_sq]
  exact le_of_mul_le_mul_left h two_pos

omit [T2Space B] [SigmaCompactSpace B] [IsContMDiffRiemannianBundle IB ∞ EB
  (fun x : B ↦ TangentSpace IB x)] [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)] in
include hJV hu hu₁ in
/-- **Taubes's splitting of smooth spinor fields for the label `E`**: every smooth section `ψ` of
`W⁺(s_ω ⊗ E)` is `u₀ ⊗ α + β` for smooth sections `α` of `E = L ×_{U(1)} ℂ` and `β` of
`W⁺(s_ω ⊗ E)` with `P_α β = 0`, that is, `β` in the summand `K⁻¹ E`. -/
theorem exists_contMDiff_eq_canonicalSpinor_tmul_add
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    {ψ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))) :
    ∃ (α : ∀ y, AssociatedBundle Circle L ℂ y)
      (β : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y),
      ContMDiff IB (IB.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (α y)) ∧
      ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (β y)) ∧
      ∀ y, ψ y = 𝔱[y] (𝔲[u] y ⊗ₜ[ℂ] α y) + β y ∧
        SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) y
          (j.almostComplexStructureAt y).kahlerForm (β y) = 0 := by
  have hωV := hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he
  have hJx (y : B) (v : TangentSpace IB y) :
      j.almostComplexStructureAt y v = j.tangentLinearIsometryEquiv hj y v := by simp
  have hu₀ := contMDiff_canonicalSpinor (IB := IB) (n := ∞)
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
  choose α hα hinner using fun y ↦ exists_cliffordProjection_twist_kahlerForm_apply_eq
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ L hJV hu hu₁ (hJx y)
    hωV hW (ψ y)
  have hαs : ContMDiff IB (IB.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (α y)) := fun x ↦
    SpinCStructure.contMDiffAt_of_inner_eq_inner_halfSpinorBundleTwistEquiv_symm_tmul o hQ b ρ hρ 1
      (hu₀ x) (hψ x) hinner
  refine ⟨α, fun y ↦ ψ y - 𝔱[y] (𝔲[u] y ⊗ₜ[ℂ] α y), hαs, hψ.sub_section fun x ↦
    SpinCStructure.contMDiffAt_halfSpinorBundleTwistEquiv_symm_tmul o hQ b ρ hρ 1 (hu₀ x) (hαs x),
    fun y ↦ ⟨(add_sub_cancel _ _).symm, ?_⟩⟩
  rw [map_sub, hα, cliffordProjection_twist_kahlerForm_canonicalSpinor_tmul
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ L hJV hu hu₁ (hJx y)
    hωV hW, sub_self]

variable [IB.Boundaryless]

/-- **The curvature equation in terms of the connection on the label.** Let `A₀` be a connection on
the determinant circle bundle of `s_ω`, `a` a connection on `L` and `A = A₀ + 2 a`. If
`F_A⁺ = q(√r ψ) + η_r + ζ` at `x`, for Taubes's perturbation `η_r = F_{A₀}⁺ - (r / 4) ω` and a
two-vector `ζ`, then `G + ⋆G = (r / 4) ω - q(√r ψ) - ζ` for `G = -F_a`. -/
theorem neg_circleCurvature_add_hodgeStar_eq (hA₀ : IsConnectionForm A₀) (ha : IsConnectionForm a)
    (hD : IsConnectionForm tw(A₀, a)) {r : ℝ} {x : B} {ζ : ⋀[ℝ]^2 (TangentSpace IB x)}
    {ψ : SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) x}
    (hcurv : (2 : ℝ)⁻¹ • (F♯[hD, x] + ⋆[x] F♯[hD, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
        (((√r : ℝ) : ℂ) • ψ) + canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ r x + ζ) :
    -F♯[ha, x] + ⋆[x] (-F♯[ha, x]) = (r / 4) • (j.almostComplexStructureAt x).kahlerForm -
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
        (((√r : ℝ) : ℂ) • ψ) - ζ := by
  have hF' : F♯[hD, x] = F♯[hA₀, x] + (2 : ℝ) • F♯[ha, x] := by
    rw [SpinCStructure.circleCurvature_detConnectionForm_twistConnectionForm hs
      (CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
        (V := EuclideanSpace ℝ (Fin 4)) (E := fun x : B ↦ TangentSpace IB x)
        (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB)) hA₀ ha hD]
    exact ((alternatingFormEquiv (TangentSpace IB x) 2).symm.map_add _ _).trans
      (congrArg _ ((alternatingFormEquiv (TangentSpace IB x) 2).symm.map_smul _ _))
  rw [canonicalPerturbation_def, hF', map_add, _root_.map_smul] at hcurv
  rw [map_neg]
  exact neg_add_neg_eq_sub_of_inv_two_smul_eq hcurv

include hJV hu hu₁ in
/-- **Taubes's projected curvature equation for the label `E`.** Let `A₀` be a connection on the
determinant circle bundle of `s_ω`, `a` a connection on `L` and `A = A₀ + 2 a`, and let
`ψ = u₀ ⊗ α + β` at `x`, with `α` in the line `E = L ×_{U(1)} ℂ` and `P_α β = 0`. If
`F_A⁺ = q(√r ψ) + η_r + ζ` at `x`, for Taubes's perturbation `η_r = F_{A₀}⁺ - (r / 4) ω` and a
forcing `ζ`, then `⟪ω, -F_a⟫ / 2 = (r / 8) (1 - |α|² + |β|²) - ⟪ω, ζ⟫ / 4`. -/
theorem inner_kahlerForm_neg_circleCurvature_div_two_eq (hA₀ : IsConnectionForm A₀)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o) (ha : IsConnectionForm a)
    (hD : IsConnectionForm tw(A₀, a)) {r : ℝ} (hr : 0 ≤ r) {x : B}
    {ζ : ⋀[ℝ]^2 (TangentSpace IB x)} {α : AssociatedBundle Circle L ℂ x}
    {β ψ : SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) x}
    (hψ : ψ = 𝔱[x] (𝔲[u] x ⊗ₜ[ℂ] α) + β)
    (hβ : SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      (j.almostComplexStructureAt x).kahlerForm β = 0)
    (hcurv : (2 : ℝ)⁻¹ • (F♯[hD, x] + ⋆[x] F♯[hD, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
        (((√r : ℝ) : ℂ) • ψ) + canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ r x + ζ) :
    ⟪(j.almostComplexStructureAt x).kahlerForm, -F♯[ha, x]⟫_ℝ / 2 =
      r / 8 * (1 - ‖α‖ ^ 2 + ‖β‖ ^ 2) -
        ⟪(j.almostComplexStructureAt x).kahlerForm, ζ⟫_ℝ / 4 := by
  have hωV := hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he
  have hJx (v : TangentSpace IB x) :
      j.almostComplexStructureAt x v = j.tangentLinearIsometryEquiv hj x v := by simp
  have hP := cliffordProjection_twist_kahlerForm_canonicalSpinor_tmul
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ L hJV hu hu₁ hJx hωV
    hW α
  have hPψ : SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      (j.almostComplexStructureAt x).kahlerForm ψ = 𝔱[x] (𝔲[u] x ⊗ₜ[ℂ] α) := by
    rw [hψ, map_add, hP, hβ, add_zero]
  have h := SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq (SpinCStructure.twist L 𝔰)
    (hodgeStar_kahlerForm (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o b hJV hωV hJx)
    (norm_kahlerForm_sq_eq_two hF hJx) hr
    (neg_circleCurvature_add_hodgeStar_eq hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA₀ ha hD hcurv)
  rw [h, SpinCStructure.cliffordProjection_neg_apply, hPψ, hψ, add_sub_cancel_left,
    SpinCStructure.norm_halfSpinorBundleTwistEquiv_symm_tmul, norm_canonicalSpinor, hu₁, one_mul]

include hJV hu hu₁ in
/-- **Taubes's form of the Seiberg–Witten equations for the label `E`.** Let the Kähler form `ω` of
`(B, j)` be closed, `A₀` the canonical connection and `r ≥ 0`. Let `(A, √r ψ)` be a smooth solution
of the equations on the twist `s_ω ⊗ E` of the canonical `Spinᶜ` structure by the line
`E = L ×_{U(1)} ℂ`, perturbed by `η_r = F_{A₀}⁺ - (r / 4) ω` and a further forcing `ζ`:

`D⁺_A ψ = 0`, `F_A⁺ = q(√r ψ) + η_r + ζ`.

Then `A = A₀ + 2 a` for a connection `a` on `L`, and `ψ = u₀ ⊗ α + β` for smooth sections `α` of `E`
and `β` of `W⁺(s_ω ⊗ E)` with `P_α β = 0`, such that

`|∂bar_a α| ≤ |∇_A β|`, `⟪ω, -F_a⟫ / 2 = (r / 8) (1 - |α|² + |β|²) - ⟪ω, ζ⟫ / 4`.

The connection `a` is unique by
`TauCeti.SpinCStructure.existsUnique_detConnectionForm_twistConnectionForm_eq`. -/
theorem IsCanonicalConnection.exists_projected_equations_twist
    (hA₀ : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A₀)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hω : (j.kahlerTwoForm hj).IsClosed)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (SpinCStructure.twist L 𝔰).P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) {r : ℝ} (hr : 0 ≤ r)
    {ψ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    {ζ : ∀ x, ⋀[ℝ]^2 (TangentSpace IB x)} (hdirac : ∀ x, Dᴸ[A] ψ x = 0)
    (hcurv : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
        (((√r : ℝ) : ℂ) • ψ x) +
          canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀.isConnectionForm r x + ζ x) :
    ∃ (a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1)
      (ha : IsConnectionForm a) (α : ∀ y, AssociatedBundle Circle L ℂ y)
      (β : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y),
      tw(A₀, a) = A ∧
      ContMDiff IB (IB.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (α y)) ∧
      ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (β y)) ∧
      ∀ x, ψ x = 𝔱[x] (𝔲[u] x ⊗ₜ[ℂ] α x) + β x ∧
        SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
          (j.almostComplexStructureAt x).kahlerForm (β x) = 0 ∧
        ‖∂bar[a] α x‖ ≤ √((∇ᴸ[A]).innerCovariantDerivative β β x) ∧
        ⟪(j.almostComplexStructureAt x).kahlerForm, -F♯[ha, x]⟫_ℝ / 2 =
          r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) -
            ⟪(j.almostComplexStructureAt x).kahlerForm, ζ x⟫_ℝ / 4 := by
  obtain ⟨a, ⟨ha, rfl⟩, -⟩ :=
    SpinCStructure.existsUnique_detConnectionForm_twistConnectionForm_eq hs
      (CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
        (V := EuclideanSpace ℝ (Fin 4)) (E := fun x : B ↦ TangentSpace IB x)
        (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB))
      hA₀.isConnectionForm hA
  obtain ⟨α, β, hα, hβ, h⟩ := exists_contMDiff_eq_canonicalSpinor_tmul_add hj hJ₀ hF e h₀ h₂ o hQ b
    ρ hρ hJV hu hu₁ hW he hψ
  exact ⟨a, ha, α, β, rfl, hα, hβ, fun x ↦ ⟨(h x).1, (h x).2,
    hA₀.norm_covariantDBar_le_twist hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hω ha
      ((hα x).mdifferentiableAt (by simp)) ((hβ x).mdifferentiableAt (by simp))
      (fun y ↦ (h y).1) (hdirac x),
    inner_kahlerForm_neg_circleCurvature_div_two_eq hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁
      hA₀.isConnectionForm hW he ha hA hr (h x).1 (h x).2 (hcurv x)⟩⟩

end TauCeti.OrthonormalFrameBundle
