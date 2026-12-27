/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse.FunctionSpaces
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Group
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Existence
import TauCeti.Geometry.Manifold.VectorBundle.ModelFiber
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Order-reducing operators on vector bundles

Let `E` be a smooth complex vector bundle of finite rank over a compact manifold `M` of positive
dimension modelled on `ℝⁿ`. This file constructs invertible elliptic operators on `Γ(E)` of every
real order. They form a one-parameter group `z ↦ Λ^z`: `Λ^z` is an elliptic classical
pseudodifferential operator of order `z`, `Λ^z Λ^w = Λ^{z + w}` and `(Λ^z)⁻¹ = Λ^{-z}`. For a given
Riemannian metric on `M` the principal symbol of `Λ^z` can be taken to be `‖ξ‖ ^ z` times the
identity.

Such a group shifts orders. Every classical operator `P : Γ(E) → Γ(F)` of order `m` is `P₀ ∘ Λ^m`
with `P₀ = P ∘ Λ^{-m}` of order `0`, and `P₀` has the principal symbol of `P` on unit covectors.
For all real `s` and `t` there is also an elliptic operator of order `s - t`, constructed as a
member of such a group, whose action on distributional sections identifies the spaces of regularity
`s` with those of regularity `t`: the Bessel-potential spaces `H^{s,p}`, `1 < p < ∞`, the Besov
spaces `B^s_{p,q}`, `1 ≤ p, q ≤ ∞`, and the little Besov spaces `b^s_{p,∞}`.

No metric or connection on `E` appears in the statements, and the norm of the model fibre `V` is
arbitrary. For the construction, read `E` as a bundle with a Euclidean model fibre, as the
construction of the powers requires; the identification of the smooth sections is an invertible
operator of order `0`. Then choose a smooth Hermitian metric on `E`, a complex-linear metric
connection `∇` and a Riemannian metric on `M`. The positive connection Laplacian `L = 1 + ∇*∇` is
elliptic of order `2` with principal symbol `‖ξ‖²`, and its realization in `L²(E, dV)` is
self-adjoint, bounded below by `1` and has compact resolvent. Its real powers form a group on smooth
sections (`TauCeti.IsSectionClassicalElliptic.exists_monoidHom_rpow`), and `Λ^z = L^{z/2}`.

## Main results

* `TauCeti.exists_monoidHom_sectionClassicalPrincipalSymbol_eq_norm_rpow_smul`: the group `Λ^z`
  over a compact Riemannian manifold, with principal symbols `‖ξ‖ ^ z`.
* `TauCeti.exists_monoidHom_isSectionClassicalElliptic`: the group `Λ^z` over a compact manifold.
* `TauCeti.exists_comp_eq_of_mem_sectionClassicalPseudodifferentialOperators`: the factorization
  `P = P₀ ∘ Λ` with `P₀` of order `0`.
* `TauCeti.SquareChartPartition.exists_besselPotentialSpace_equiv`,
  `TauCeti.SquareChartPartition.exists_besovSpace_equiv` and
  `TauCeti.SquareChartPartition.exists_littleBesovSpace_equiv`: the isomorphisms
  `H^{s,p}(E) ≃ H^{t,p}(E)`, `B^s_{p,q}(E) ≃ B^t_{p,q}(E)` and `b^s_{p,∞}(E) ≃ b^t_{p,∞}(E)`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307 (the powers of an elliptic operator on a bundle).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (changing the order of an operator by powers of `1 + ∇*∇`).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` scale).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal InnerProductSpace CompactConvergenceCLM

namespace TauCeti

section Riemannian

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

/-- The order-reducing group on a bundle with a given smooth Hermitian metric: the powers of
`(1 + ∇*∇)^{1/2}` for a complex-linear metric connection `∇`. -/
private theorem exists_monoidHom_of_hermitian
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) :
    ∃ Λ : Multiplicative ℝ →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ, ∀ z : ℝ,
      (Λ (.ofAdd z)).val ∈ sectionClassicalPseudodifferentialOperators z ∧
        IsSectionClassicalElliptic z (Λ (.ofAdd z)).val ∧
        ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
          sectionClassicalPrincipalSymbol z (Λ (.ofAdd z)).val x ξ =
            ((‖ξ‖ ^ z : ℝ) : ℂ) • LinearMap.id := by
  borelize M
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have : ContinuousFiberNorm V E := by
    let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    have : IsContinuousRiemannianBundle V E :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
        (n := ∞)
    infer_instance
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨cov, hcov, hmet, hI⟩ :=
    CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible_and_I_smul hE
  have hJ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :
      cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v :=
    hI (σ.contMDiff.mdifferentiable (by simp) x) v
  obtain ⟨_, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  let b := Module.finBasis ℂ V
  obtain ⟨Λ, -, hΛ, -⟩ := IsSectionClassicalElliptic.exists_monoidHom_rpow hE
    (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian _ hJ) two_pos
    (cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE hmet
      (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ _ ρ hρ b hψ hρψ)
    (cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
      hmet _ ψ _ ρ hρ b hψ hρψ)
    (fun f ↦ (sq_nonneg _).trans
      (cov.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ
        hE hmet _ ψ _ ρ hρ b hψ hρψ f))
    (cov.ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot hJ hE hmet _
      ψ _ ρ hρ b hψ hρψ)
  refine ⟨Λ.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (2⁻¹ : ℝ))), fun z ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hΛ (2⁻¹ * z)
  rw [mul_inv_cancel_left₀ two_ne_zero] at h₁ h₂ h₃
  refine ⟨h₁, h₂, fun x ξ hξ ↦ (h₃ x ξ).trans ?_⟩
  rw [sectionSymbolRpow_eq_smul_of_eq_smul _ hξ (sq_nonneg ‖ξ‖)
      (cov.sectionClassicalPrincipalSymbol_id_add_complexSmoothRoughLaplacian _ hJ x ξ),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat,
    mul_inv_cancel_left₀ two_ne_zero]

/-- The order-reducing group on a bundle whose model fibre is a complex inner product space: choose
a smooth Hermitian metric. -/
private theorem exists_monoidHom_of_innerProductSpace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
    [mR : ∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] :
    ∃ Λ : Multiplicative ℝ →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ, ∀ z : ℝ,
      (Λ (.ofAdd z)).val ∈ sectionClassicalPseudodifferentialOperators z ∧
        IsSectionClassicalElliptic z (Λ (.ofAdd z)).val ∧
        ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
          sectionClassicalPrincipalSymbol z (Λ (.ofAdd z)).val x ξ =
            ((‖ξ‖ ^ z : ℝ) : ℂ) • LinearMap.id := by
  have := VectorBundle.isTopologicalAddGroup ℝ V E
  have := VectorBundle.continuousSMul ℝ V E
  have := VectorBundle.continuousSMul ℂ V E
  -- The real scalar multiplication of the fibres is the restriction of the complex one, since both
  -- are continuous.
  have (x : M) := FiberBundle.t2Space V E x
  have (x : M) : IsScalarTower ℝ ℂ (E x) := ContinuousSMul.isScalarTower_real ℂ (E x)
  obtain rfl : mR = fun x ↦ Module.complexToReal (E x) :=
    funext fun x ↦ Module.ext_of_isScalarTower (S := ℂ) _ _ inferInstance inferInstance
  -- Choose a smooth fibre metric invariant under `i`.
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let := g.complexInnerProductSpace hg
  have := Bundle.instIsContMDiffRiemannianBundle g
  exact exists_monoidHom_of_hermitian (g.isContMDiffRiemannianBundle_rclikeToReal hg)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

variable (n V E) in
/-- **Order-reducing operators with symbol `‖ξ‖ ^ z`.** Let `E` be a smooth complex vector bundle of
finite rank over a compact Riemannian manifold `M` of positive dimension. There is a homomorphism
`z ↦ Λ^z` from the additive group of real numbers to the invertible operators on `Γ(E)` such that,
for every real `z`, `Λ^z` is an elliptic classical pseudodifferential operator of order `z` whose
principal symbol at a nonzero covector `ξ` is `‖ξ‖ ^ z` times the identity. The norm is the one the
metric of `M` induces on the cotangent spaces. No metric or connection on `E` is needed. -/
theorem exists_monoidHom_sectionClassicalPrincipalSymbol_eq_norm_rpow_smul :
    ∃ Λ : Multiplicative ℝ →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ, ∀ z : ℝ,
      (Λ (.ofAdd z)).val ∈ sectionClassicalPseudodifferentialOperators z ∧
        IsSectionClassicalElliptic z (Λ (.ofAdd z)).val ∧
        ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
          sectionClassicalPrincipalSymbol z (Λ (.ofAdd z)).val x ξ =
            ((‖ξ‖ ^ z : ℝ) : ℂ) • LinearMap.id := by
  -- Read `E` as a bundle with a Euclidean model fibre `G`.
  obtain ⟨G, _, _, _, ⟨L⟩⟩ : ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G),
      FiniteDimensional ℂ G ∧ Nonempty (V ≃L[ℂ] G) :=
    ⟨EuclideanSpace ℂ (Fin (Module.finrank ℂ V)), inferInstance, inferInstance, inferInstance,
      ⟨.ofFinrankEq (by simp)⟩⟩
  have : FiniteDimensional ℝ V := .complexToReal V
  -- `L` as a real equivalence. Unlike `ContinuousLinearEquiv.restrictScalars'`, this has the
  -- underlying map of `L` by definition, so both give the same fibre bundle structure.
  let L' : V ≃L[ℝ] G := (L.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  let : TopologicalSpace (TotalSpace G E) := totalSpaceModelFiberInduced V G E
  have hi := isInducing_totalSpaceModelFiberInduced V G E
  let : FiberBundle G E := .ofModelFiberHomeomorph V L.toHomeomorph hi
  have : VectorBundle ℝ G E := VectorBundle.ofModelFiberContinuousLinearEquiv V L' hi
  have : VectorBundle ℂ G E := VectorBundle.ofModelFiberContinuousLinearEquiv V L hi
  have : ContMDiffVectorBundle ∞ G E 𝓘(ℝ, CoordinateSpace n) :=
    ContMDiffVectorBundle.ofModelFiberContinuousLinearEquiv L' hi
  obtain ⟨Λ, hΛ⟩ := exists_monoidHom_of_innerProductSpace (n := n) (V := G) (E := E)
  -- The smooth sections are the same for both model fibres. Their identification `S` and its
  -- inverse have order `0`, and symbol the identity.
  have hsmooth (u : ∀ x, E x) := contMDiff_modelFiber_section_iff (J := 𝓘(ℝ, CoordinateSpace n))
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) L' hi (f := id) (s := u)
  let S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    { toFun u := ⟨u, (hsmooth u).1 u.contMDiff⟩
      invFun u := ⟨u, (hsmooth u).2 u.contMDiff⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  have hS := mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (P := S.toLinearMap) fun _ _ ↦ rfl
  have hS' := mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (P := S.symm.toLinearMap) fun _ _ ↦ rfl
  refine ⟨(LinearMap.GeneralLinearGroup.congrLinearEquiv S).toMonoidHom.comp Λ, fun z ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hΛ z
  refine ⟨conj_mem_sectionClassicalPseudodifferentialOperators h₁ S hS hS', h₂.conj h₁ S hS hS',
    fun x ξ hξ ↦ (sectionClassicalPrincipalSymbol_comp_comp hS h₁ hS' x ξ).trans ?_⟩
  rw [sectionClassicalPrincipalSymbol_eq_of_map_smul (P := S.toLinearMap) (L := .id)
      (fun _ _ ↦ rfl) hξ fun _ ↦ rfl,
    sectionClassicalPrincipalSymbol_eq_of_map_smul (P := S.symm.toLinearMap) (L := .id)
      (fun _ _ ↦ rfl) hξ fun _ ↦ rfl, h₃ x ξ hξ, LinearMap.id_comp, LinearMap.comp_id]

/-- **Reduction to order zero.** On a compact Riemannian manifold of positive dimension, every
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of real order `m` factors as `P = P₀ ∘ Λ`,
with `P₀ : Γ(E) → Γ(F)` classical of order `0` and `Λ` an invertible elliptic classical operator of
order `m` on `Γ(E)`. The principal symbol of `P₀` at a nonzero covector `ξ` is `‖ξ‖ ^ (-m)` times
that of `P`, so the two agree on the unit cosphere bundle. -/
theorem exists_comp_eq_of_mem_sectionClassicalPseudodifferentialOperators
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
    [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
    [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ P₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ∃ Λ : (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ,
        P₀ ∈ sectionClassicalPseudodifferentialOperators 0 ∧
        Λ.val ∈ sectionClassicalPseudodifferentialOperators m ∧
        IsSectionClassicalElliptic m Λ.val ∧ P₀ ∘ₗ Λ.val = P ∧
        ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
          sectionClassicalPrincipalSymbol 0 P₀ x ξ =
            ((‖ξ‖ ^ (-m) : ℝ) : ℂ) • sectionClassicalPrincipalSymbol m P x ξ := by
  obtain ⟨Λ, hΛ⟩ := exists_monoidHom_sectionClassicalPrincipalSymbol_eq_norm_rpow_smul n V E
  obtain ⟨hΛm, -, hσ⟩ := hΛ (-m)
  have hP₀ := comp_mem_sectionClassicalPseudodifferentialOperators hP hΛm
  have hσ₀ := sectionClassicalPrincipalSymbol_comp hP hΛm
  rw [add_neg_cancel] at hP₀ hσ₀
  refine ⟨P ∘ₗ (Λ (.ofAdd (-m))).val, Λ (.ofAdd m), hP₀, (hΛ m).1, (hΛ m).2.1, ?_,
    fun x ξ hξ ↦ ?_⟩
  · rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ofAdd_neg, map_inv, Units.inv_mul,
      Module.End.one_eq_id, LinearMap.comp_id]
  · rw [hσ₀, hσ x ξ hξ, LinearMap.comp_smul, LinearMap.comp_id]

end Riemannian

/-! ### Order reduction without a metric, and the function spaces -/

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

variable (n V E) in
/-- **Order-reducing operators exist.** Let `E` be a smooth complex vector bundle of finite rank
over a compact manifold `M` of positive dimension. There is a homomorphism `z ↦ Λ^z` from the
additive group of real numbers to the invertible operators on `Γ(E)` such that `Λ^z` is an elliptic
classical pseudodifferential operator of order `z` for every real `z`. For a given Riemannian metric
on `M`, the principal symbols can be prescribed to be `‖ξ‖ ^ z`
(`TauCeti.exists_monoidHom_sectionClassicalPrincipalSymbol_eq_norm_rpow_smul`). -/
theorem exists_monoidHom_isSectionClassicalElliptic :
    ∃ Λ : Multiplicative ℝ →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ, ∀ z : ℝ,
      (Λ (.ofAdd z)).val ∈ sectionClassicalPseudodifferentialOperators z ∧
        IsSectionClassicalElliptic z (Λ (.ofAdd z)).val := by
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) fun {_ _} ↦ ?_
  obtain ⟨Λ, hΛ⟩ := exists_monoidHom_sectionClassicalPrincipalSymbol_eq_norm_rpow_smul n V E
  exact ⟨Λ, fun z ↦ ⟨(hΛ z).1, (hΛ z).2.1⟩⟩

variable (n V E) in
/-- Two operators of the order-reducing group which are inverse to each other. -/
private theorem exists_comp_eq_id (r : ℝ) :
    ∃ P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      P ∈ sectionClassicalPseudodifferentialOperators r ∧
        Q ∈ sectionClassicalPseudodifferentialOperators (-r) ∧ IsSectionClassicalElliptic r P ∧
        Q ∘ₗ P = LinearMap.id ∧ P ∘ₗ Q = LinearMap.id := by
  obtain ⟨Λ, hΛ⟩ := exists_monoidHom_isSectionClassicalElliptic n V E
  refine ⟨(Λ (.ofAdd r)).val, (Λ (.ofAdd (-r))).val, (hΛ r).1, (hΛ (-r)).1, (hΛ r).2, ?_, ?_⟩ <;>
    rw [← Module.End.mul_eq_comp, ofAdd_neg, map_inv, ← Module.End.one_eq_id]
  exacts [Units.inv_mul _, Units.mul_inv _]

namespace SquareChartPartition

variable [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (s t : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **All the spaces `H^{s,p}(E)`, `s` real, are isomorphic.** Let `E` be a smooth complex vector
bundle of finite rank over a compact manifold of positive dimension, let `A` and `B` be square chart
partitions of its dual-density bundle, and let `1 < p < ∞`. For all real `s` and `t`, there is an
elliptic classical pseudodifferential operator `P` of order `s - t` on `Γ(E)` whose action on
distributional sections is an isomorphism from the Bessel-potential space `H^{s,p}` of `A` to the
Bessel-potential space `H^{t,p}` of `B`. -/
theorem exists_besselPotentialSpace_equiv (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hP : P ∈ sectionClassicalPseudodifferentialOperators (s - t))
      (e : A.besselPotentialSpace s p ≃L[ℝ] B.besselPotentialSpace t p),
      IsSectionClassicalElliptic (s - t) P ∧ ∀ u, B.besselPotentialToDistribution t p (e u) =
        (BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
          (A.besselPotentialToDistribution s p u) := by
  obtain ⟨P, Q, hP, hQ, hPe, hQP, hPQ⟩ := exists_comp_eq_id n V E (s - t)
  rw [neg_sub] at hQ
  exact ⟨P, hP, A.besselPotentialSectionPseudodifferentialEquiv B hP hQ hQP hPQ hp hp_top, hPe,
    fun u ↦ by simp⟩

variable (φ : ContDiffBump (0 : CoordinateSpace n))

/-- **All the Besov spaces `B^s_{p,q}(E)`, `s` real, are isomorphic.** Let `E` be a smooth complex
vector bundle of finite rank over a compact manifold of positive dimension, let `A` and `B` be
square chart partitions of its dual-density bundle, and let `1 ≤ p, q ≤ ∞`. For all real `s` and
`t`, there is an elliptic classical pseudodifferential operator `P` of order `s - t` on `Γ(E)` whose
action on distributional sections is an isomorphism from the Besov space `B^s_{p,q}` of `A` to the
Besov space `B^t_{p,q}` of `B`. For `p = q = ∞` these are the Hölder–Zygmund
spaces `𝒞^s` and `𝒞^t`. -/
theorem exists_besovSpace_equiv {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hP : P ∈ sectionClassicalPseudodifferentialOperators (s - t))
      (e : A.besovSpace φ s p q ≃L[ℝ] B.besovSpace φ t p q),
      IsSectionClassicalElliptic (s - t) P ∧ ∀ u, B.besovToDistribution φ t p q (e u) =
        (BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
          (A.besovToDistribution φ s p q u) := by
  obtain ⟨P, Q, hP, hQ, hPe, hQP, hPQ⟩ := exists_comp_eq_id n V E (s - t)
  rw [neg_sub] at hQ
  exact ⟨P, hP, A.besovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ, hPe, fun u ↦ by simp⟩

/-- **All the little Besov spaces `b^s_{p,∞}(E)`, `s` real, are isomorphic.** In the setting of
`TauCeti.SquareChartPartition.exists_besovSpace_equiv`, for all real `s` and `t` there is an
elliptic classical pseudodifferential operator `P` of order `s - t` on `Γ(E)` whose action on
distributional sections is an isomorphism from the little Besov space `b^s_{p,∞}` of `A` to the
little Besov space `b^t_{p,∞}` of `B`. For `p = ∞` these are the little Hölder–Zygmund spaces `c^s`
and `c^t`. -/
theorem exists_littleBesovSpace_equiv :
    ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hP : P ∈ sectionClassicalPseudodifferentialOperators (s - t))
      (e : A.littleBesovSpace φ s p ≃L[ℝ] B.littleBesovSpace φ t p),
      IsSectionClassicalElliptic (s - t) P ∧ ∀ u, B.besovToDistribution φ t p ∞ (e u) =
        (BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
          (A.besovToDistribution φ s p ∞ u) := by
  obtain ⟨P, Q, hP, hQ, hPe, hQP, hPQ⟩ := exists_comp_eq_id n V E (s - t)
  rw [neg_sub] at hQ
  exact ⟨P, hP, A.littleBesovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ, hPe,
    fun u ↦ by simp⟩

end SquareChartPartition

end TauCeti
