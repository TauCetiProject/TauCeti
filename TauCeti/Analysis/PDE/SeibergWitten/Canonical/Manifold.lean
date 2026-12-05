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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.OrthonormalBasis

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
  (`TauCeti.SeibergWitten.bivectorExterior_apply_add_bivectorExterior_kahlerForm_apply_eq`).
* **Chirality.** Since `ω` is self-dual, `c₂(ω)` kills `W⁻`, so a solution `ψ` of that equation
  is a positive half-spinor
  (`TauCeti.SeibergWitten.mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq`): no parallel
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
* `TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq`: the pointwise algebra in
  terms of the differentiated vector form of the canonical line.
* `TauCeti.SeibergWitten.bivectorExterior_apply_add_bivectorExterior_kahlerForm_apply_eq`: the
  differentiated vector identity gives the differentiated eigenvalue equation.
* `TauCeti.SeibergWitten.mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq`: its solutions
  are positive half-spinors.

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
  (hQ : ∀ v, Q v = -‖v‖ ^ 2)

/-! ### The canonical line in vector form -/

include hQ in
/-- **The differentiated eigenvalue equation from the vector form of the canonical line.** Let `J`
be an orthogonal complex structure, `θ` an endomorphism represented by the two-vector `x`, and
suppose that `c(θ v) u₀ + c(J v) ψ = i c(v) ψ` for every vector `v`, as is the derivative of the
identity `c(J v) u₀ = i c(v) u₀` along a direction in which `J` has derivative `θ` and `u₀` has
derivative `ψ`. Then `c₂(x) u₀ + c₂(ω) ψ = -2i ψ`, for the Kähler two-vector `ω` of `J`. -/
theorem bivectorExterior_apply_add_bivectorExterior_kahlerForm_apply_eq
    {J : AlmostComplexStructure U} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {θ : U →ₗ[ℝ] U}
    {x : ⋀[ℝ]^2 U} (hx : ∀ a b, ⟪x, ιMulti ℝ 2 ![a, b]⟫ = ⟪θ a, b⟫) {u₀ ψ : W}
    (hψ : ∀ v, ρ (ι Q (θ v)) u₀ + ρ (ι Q (J v)) ψ = Complex.I • ρ (ι Q v) ψ) :
    ρ (bivectorExterior Q x) u₀ + ρ (bivectorExterior Q J.kahlerForm) ψ =
      (-2 * Complex.I) • ψ := by
  set e := stdOrthonormalBasis ℝ U
  have hx' := CliffordAlgebra.two_smul_bivectorExterior_apply_eq_sum ρ hQ e hx u₀
  have hω := CliffordAlgebra.two_smul_bivectorExterior_apply_eq_sum ρ hQ e (A := J.toLinearMap)
    (fun a b ↦ AlmostComplexStructure.inner_kahlerForm_ιMulti hJ a b) ψ
  have hc (j) : ρ (ι Q (J.toLinearMap (e j))) ψ =
      Complex.I • ρ (ι Q (e j)) ψ - ρ (ι Q (θ (e j))) u₀ := by
    rw [← hψ (e j)]
    simp
  have hsq (j) : ρ (ι Q (e j)) (ρ (ι Q (e j)) ψ) = -ψ := by
    rw [← mul_apply_eq_comp, ← map_mul, CliffordAlgebra.ι_sq_scalar, hQ, e.orthonormal.1 j]
    simp
  simp only [hc, map_sub, map_smul, hsq, Finset.sum_sub_distrib, ← hx', smul_neg,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hω
  rw [(Fact.out : finrank ℝ U = 4)] at hω
  refine smul_right_injective W (two_ne_zero (α := ℝ)) ?_
  simp only [smul_add]
  rw [hω]
  module

include hQ in
/-- **Solutions of the differentiated eigenvalue equation are positive.** If `ω` is self-dual,
`u₀` is a positive half-spinor and `c₂(x) u₀ + c₂(ω) ψ = -2i ψ`, then `ψ` is a positive
half-spinor. So the derivatives of a section of the canonical line stay positive, with no parallel
chirality element assumed. -/
theorem mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq (hkl : 2 + 2 = finrank ℝ U)
    {ω x : ⋀[ℝ]^2 U} (hω : o.hodgeStar hkl ω = ω) {u₀ ψ : W}
    (hu₀ : u₀ ∈ positiveHalfSpinors o ρ)
    (h : ρ (bivectorExterior Q x) u₀ + ρ (bivectorExterior Q ω) ψ = (-2 * Complex.I) • ψ) :
    ψ ∈ positiveHalfSpinors o ρ := by
  rw [mem_positiveHalfSpinors] at hu₀ ⊢
  have hΓ := congrArg (ρ (chirality Q o)) h
  rw [map_add, map_smul, ← mul_apply_eq_comp, ← map_mul,
    (commute_chirality_bivectorExterior o x).eq, map_mul, mul_apply_eq_comp, hu₀,
    ← mul_apply_eq_comp, ← map_mul, (commute_chirality_bivectorExterior o ω).eq,
    bivectorExterior_mul_chirality_of_hodgeStar_eq_self o hQ hkl hω, h] at hΓ
  exact (smul_right_injective W (by simp : (-2 * Complex.I) ≠ 0) hΓ).symm

/-! ### Hermitian inner products in a frame -/

section Frame

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {JS : S →L[ℝ] S}
  (κ : S ≃ₗᵢ[ℝ] W) (hκJ : ∀ s, κ (JS s) = Complex.I • κ s)

/-- A real linear isometry into a complex inner product space carries real inner products to the
real parts of the Hermitian ones. -/
private theorem re_inner_map_map (p q : S) : RCLike.re ⟪κ p, κ q⟫_ℂ = ⟪p, q⟫ := by
  rw [re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    κ.norm_map, κ.norm_map, κ.norm_map]

include hκJ in
/-- An endomorphism read as multiplication by `i` through an isometry is skew-adjoint. -/
private theorem inner_apply_eq_neg_inner_apply (p q : S) : ⟪JS p, q⟫ = -⟪p, JS q⟫ := by
  rw [← re_inner_map_map κ, ← re_inner_map_map κ, hκJ, hκJ, inner_smul_left, inner_smul_right]
  simp

include hκJ in
/-- A vector orthogonal to `p` and to `JS p` is Hermitian orthogonal to `p` in the model. -/
private theorem inner_map_map_eq_zero {p q : S} (h₁ : ⟪q, p⟫ = 0) (h₂ : ⟪q, JS p⟫ = 0) :
    ⟪κ p, κ q⟫_ℂ = 0 := by
  have hr := re_inner_map_map κ p q
  have hi := re_inner_map_map κ (JS p) q
  rw [real_inner_comm, h₁] at hr
  rw [real_inner_comm, h₂, hκJ, inner_smul_left] at hi
  apply Complex.ext
  · simpa using hr
  · simpa using hi

end Frame

/-! ### The Dirac operator of the canonical spinor from the vector form of the canonical line -/

variable [FiniteDimensional ℂ W] {e : OrthonormalBasis (Fin 4) ℝ U} {J₀ : AlmostComplexStructure U}
  (hkl : 2 + 2 = finrank ℝ U) (h₀ : J₀ (e 0) = e 1) (h₂ : J₀ (e 2) = e 3)
  (he : e.toBasis.orientation = o)

include hQ hkl h₀ h₂ he in
/-- **`D_{A₀} u₀ = 0` from the vector form of the canonical line, at a point.** In a positively
oriented unitary frame `e` of an oriented Euclidean four-space with complex structure `J₀`, let `u₀`
be a unit positive half-spinor with `c(J₀ v) u₀ = i c(v) u₀` for every `v`, which places it on the
canonical line. For each direction `v` let `θ v` be an endomorphism anticommuting with `J₀`, the
derivative of `J₀`, whose bilinear form `⟪θ v ·, ·⟫` is represented by the two-vector `Θ v`, the
derivative of the Kähler form, and let `ψ v` be orthogonal to the complex line `ℂ u₀` and satisfy
the derivative `c(θ v a) u₀ + c(J₀ a) (ψ v) = i c(a) (ψ v)` of the canonical-line identity, as do
the derivatives of `u₀` for the connection adapted to it. If every alternating sum of `Θ`
vanishes, as it does when the Kähler form is closed, then `∑ₖ c(eₖ) (ψ eₖ) = 0`. -/
theorem sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) {u₀ : W}
    (hu₀ : u₀ ∈ positiveHalfSpinors o ρ) (hu₀₁ : ‖u₀‖ = 1)
    (hJu₀ : ∀ v, ρ (ι Q (J₀ v)) u₀ = Complex.I • ρ (ι Q v) u₀) {θ : U → U →ₗ[ℝ] U}
    (hθJ : ∀ v a, θ v (J₀ a) = -J₀ (θ v a)) {Θ : U → ⋀[ℝ]^2 U}
    (hΘ : ∀ v a b, ⟪Θ v, ιMulti ℝ 2 ![a, b]⟫ = ⟪θ v a, b⟫)
    (hdΘ : ∀ a b c, twoVectorAlternatingSum Θ a b c = 0) {ψ : U → W}
    (hψ : ∀ v a, ρ (ι Q (θ v a)) u₀ + ρ (ι Q (J₀ a)) (ψ v) = Complex.I • ρ (ι Q a) (ψ v))
    (hψu₀ : ∀ v, ⟪u₀, ψ v⟫_ℂ = 0) :
    ∑ k, ρ (ι Q (e k)) (ψ (e k)) = 0 := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ hkl he
  let u₀' : positiveHalfSpinors o ρ := ⟨u₀, hu₀⟩
  -- `u₀` lies on the canonical line: `c₂(ω) u₀ = -2i u₀`.
  have hP : cliffordProjection o ρ J₀.kahlerForm u₀' = u₀' := by
    have h := AlmostComplexStructure.bivectorExterior_apply_eq_smul_of_ι_one_apply_of_ι_three_apply
      hQ h₀ h₂ (by rw [← h₀]; exact hJu₀ _) (by rw [← h₂]; exact hJu₀ _)
    rw [cliffordProjection_apply_eq_self_iff]
    ext
    rw [coe_cliffordRestriction_apply, Submodule.coe_smul, Submodule.coe_mk, h, smul_smul]
    congr 1
    linear_combination (-2 : ℂ) * Complex.I_sq
  -- Each `ψ v` satisfies the differentiated eigenvalue equation, so it is a positive spinor.
  have hL (v : U) := bivectorExterior_apply_add_bivectorExterior_kahlerForm_apply_eq hQ hJ
    (hΘ v) (hψ v)
  have hpos (v : U) : ψ v ∈ positiveHalfSpinors o ρ :=
    mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq hQ hkl hω hu₀ (hL v)
  refine sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero hQ h₀ h₂ hP (θ := Θ)
    (fun v a b ↦ ?_) hdΘ (u := fun v ↦ ⟨ψ v, hpos v⟩) (fun v ↦ ?_) hL
  · rw [hΘ, hΘ, hθJ, inner_neg_left, hJ]
  · rw [cliffordProjection_apply_eq_inner_smul o hQ hkl hω hρ hW hP hu₀₁]
    ext
    simp [u₀', hψu₀]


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
    funext i; fin_cases i <;> rfl
  refine ⟨Θ, fun v a b ↦ ?_, fun a b c ↦ ?_⟩
  · rw [hΘ', hcovT.continuousAlternatingMap_apply_eq_inner_hom_apply hJT hφ hφJ,
      ← τ.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  · rw [covT.twoVectorAlternatingSum_eq_mextDeriv htor hφ (fun a ↦ τ.symm a)
      (fun a b c ↦ hΘ' a b c), hdφ]
    rfl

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
  have hθ (v a : U) : θ v a = τ (covT.hom covT JT x (τ.symm v) (τ.symm a)) := rfl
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
  have hψu₀ (v : U) : ⟪u₀, ψ v⟫_ℂ = 0 := inner_map_map_eq_zero κ hκJ
    (CovariantDerivative.inner_unitSectionConnection_apply_self_eq_zero J u hcov
      (inner_apply_eq_neg_inner_apply κ hκJ) hu hu₁ _)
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
