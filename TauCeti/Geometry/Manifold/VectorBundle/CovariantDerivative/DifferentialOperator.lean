/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.DiracType
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# The covariant derivative is a first-order differential operator

Let `∇` be a smooth connection on a vector bundle `V` over a smooth manifold `M`, and let `X` be a
smooth vector field. The covariant derivative along `X`, `∇_X σ = ∇σ(X)`
(`CovariantDerivative.alongVectorField`), is a first-order differential operator on the smooth
sections of `V` in Grothendieck's sense: by the Leibniz rule `∇_X (a σ) = a ∇_X σ + X(a) σ`
(`CovariantDerivative.alongVectorField_smul`), its commutator with multiplication by a smooth
function `a` is multiplication by `X(a)`. In particular `∇_X` does not enlarge supports, and its
geometric principal symbol is `σ_geom(∇_X)(ξ) = ξ(X) Id`.

The same holds for the covariant derivative `∇ : Γ(V) → Γ(Hom(TM, V))` itself
(`CovariantDerivative.smoothCovariantDerivative`): by the Leibniz rule `∇(a σ) = a ∇σ + da ⊗ σ`
it is a first-order differential operator, it does not enlarge supports, and its geometric
principal symbol is `σ_geom(∇)(ξ) v = ξ ⊗ v`, the one-form `u ↦ ξ(u) v`.

If every tangent vector is `v = ⟪X, v⟫ X`, as for a unit vector field on a one-dimensional
Riemannian manifold such as the rotation field of the circle, then `ξ(X)² = ‖ξ‖²` for every
covector `ξ`, so `∇_X` is of Dirac type for every fibre metric on `V`.

## Main results

* `CovariantDerivative.alongVectorField_mem_differentialOperators_one`: `∇_X` is a differential
  operator of order at most one.
* `CovariantDerivative.alongVectorField_smulCommutator_pow_succ`: differentiating a commutator
  of an operator with parallel values removes one factor.
* `CovariantDerivative.smoothCovariantDerivative_comp_eq_zero_iff_of_exists_mvfderiv_ne_zero`:
  an order-`k` operator with parallel values is zero if `(k + 1)!` is nonzero and smooth
  functions and vector fields detect a direction at every point.
* `CovariantDerivative.tsupport_alongVectorField_apply_subset`: `∇_X` does not enlarge supports.
* `CovariantDerivative.sectionPrincipalSymbol_alongVectorField`: the principal symbol of `∇_X` is
  `ξ ↦ ξ(X) Id`.
* `CovariantDerivative.smoothCovariantDerivative_mem_differentialOperators_one`,
  `CovariantDerivative.tsupport_smoothCovariantDerivative_apply_subset`,
  `CovariantDerivative.sectionPrincipalSymbol_smoothCovariantDerivative_apply`: the same for the
  covariant derivative `∇ : Γ(V) → Γ(Hom(TM, V))` itself, whose principal symbol is
  `σ_geom(∇)(ξ) v = ξ ⊗ v`.
* `CovariantDerivative.isDiracType_alongVectorField`: if `X` spans every tangent line with unit
  length, then `∇_X` is of Dirac type.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
-/

public section

noncomputable section

open Bundle TauCeti Riemannian.Tensor
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable {S : Type*} [AddCommMonoid S] [Module 𝕜 S] [Module C^∞⟮I, M; 𝕜⟯ S]
  [IsScalarTower 𝕜 C^∞⟮I, M; 𝕜⟯ S]
  {Z : S →ₗ[𝕜] Cₛ^∞⟮I; F, V⟯}

section

variable [IsManifold I 1 M]
  (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (f : C^∞⟮I, M; 𝕜⟯)

/-- The identity is a nonzero strict relation of order zero in dimension zero, provided
the base is nonempty and the bundle has positive rank. -/
theorem exists_ne_zero_smoothCovariantDerivative_comp_eq_zero_of_subsingleton
    [Subsingleton E] [Nonempty M] [Nontrivial F] :
    ∃ Z : Cₛ^∞⟮I; F, V⟯ →ₗ[𝕜] Cₛ^∞⟮I; F, V⟯,
      Z ∈ differentialOperators 𝕜 C^∞⟮I, M; 𝕜⟯ _ _ 0 ∧ Z ≠ 0 ∧
        cov.smoothCovariantDerivative ∘ₗ Z = 0 := by
  refine ⟨LinearMap.id, mem_differentialOperators_zero_iff.mpr fun _ _ ↦ rfl, ?_,
    by rw [LinearMap.comp_id, smoothCovariantDerivative_eq_zero_of_subsingleton]⟩
  have : Subsingleton H := I.injective.subsingleton
  have : DiscreteTopology M := ChartedSpace.discreteTopology H M
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let s : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y ↦ (VectorBundle.continuousLinearEquivAt 𝕜 F V y).symm v,
      contMDiff_of_discreteTopology⟩
  intro h
  let x := Classical.arbitrary M
  apply hv
  apply (VectorBundle.continuousLinearEquivAt 𝕜 F V x).symm.injective
  rw [map_zero]
  have he := congrArg (fun t : Cₛ^∞⟮I; F, V⟯ ↦ t x) (DFunLike.congr_fun h s)
  simpa only [LinearMap.id_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero,
    Pi.zero_apply, s, ContMDiffSection.coeFn_mk] using he

/-- For an operator with parallel values along `X`, differentiating the `(n + 1)`-fold
commutator with `f` gives `-(n + 1) X(f)` times the `n`-fold commutator. -/
theorem alongVectorField_smulCommutator_pow_succ
    (h : ∀ s, cov.alongVectorField X (Z s) = 0) (n : ℕ) (s : S) (x : M) :
    cov.alongVectorField X (((smulCommutator 𝕜 f) ^ (n + 1)) Z s) x =
      (-((n : 𝕜) + 1) * mvfderiv I f x (X x)) •
        (((smulCommutator 𝕜 f) ^ n) Z s x) := by
  induction n generalizing s with
  | zero =>
    rw [pow_succ', pow_zero, mul_one]
    simp only [Nat.cast_zero, smulCommutator_apply_apply, map_sub, alongVectorField_smul,
      h, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
      one_apply_eq_self]
    module
  | succ n ih =>
    rw [pow_succ' _ (n + 1), mul_apply_eq_comp]
    simp only [smulCommutator_apply_apply, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      alongVectorField_smul, ih]
    rw [pow_succ' _ n, mul_apply_eq_comp]
    simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.smul_apply, Nat.cast_succ]
    module

end

variable [IsManifold I ∞ M]
  (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (f : C^∞⟮I, M; 𝕜⟯)

/-- A finite-order operator with parallel values along `X` vanishes wherever
`X` differentiates a smooth function nontrivially. -/
theorem apply_eq_zero_of_alongVectorField_eq_zero
    {k : ℕ} [NeZero ((k + 1).factorial : 𝕜)]
    (hZ : Z ∈ differentialOperators 𝕜 C^∞⟮I, M; 𝕜⟯ _ _ k)
    (h : ∀ s, cov.alongVectorField X (Z s) = 0)
    (s : S) (x : M) (hx : mvfderiv I f x (X x) ≠ 0) :
    Z s x = 0 := by
  have aux (n : ℕ) (hf : (n.factorial : 𝕜) ≠ 0)
      (hn : ∀ t y, mvfderiv I f y (X y) ≠ 0 →
      ((smulCommutator 𝕜 f ^ n) Z t) y = 0) : Z s x = 0 := by
    induction n with
    | zero => simpa using hn s x hx
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hf
      obtain ⟨hn', hfac⟩ := mul_ne_zero_iff.mp hf
      apply ih hfac
      intro t y hy
      let σ := ((smulCommutator 𝕜 f ^ (n + 1)) Z t)
      have hz : vectorFieldDerivation X f • σ = 0 := by
        refine ContMDiffSection.ext fun z ↦ ?_
        rw [ContMDiffSection.smul_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
          ContMDiffSection.coe_zero, Pi.zero_apply]
        by_cases he : mvfderiv I f z (X z) = 0
        · rw [he, zero_smul]
        · rw [show σ z = 0 from hn t z he, smul_zero]
      have hσ : σ y = 0 := hn t y hy
      have h0 := congrArg (fun τ ↦ cov.alongVectorField X τ y) hz
      simp only [alongVectorField_smul, hσ, smul_zero, add_zero, map_zero,
        ContMDiffSection.coe_zero, Pi.zero_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply] at h0
      dsimp only [σ] at h0
      rw [cov.alongVectorField_smulCommutator_pow_succ X f h] at h0
      have ha : -((n : 𝕜) + 1) * mvfderiv I f y (X y) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hn') hy
      exact (smul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hy)).resolve_left ha
  apply aux (k + 1) (NeZero.ne _)
  intro t y _
  rw [smulCommutator_pow_eq_zero hZ (Nat.lt_succ_self k), LinearMap.zero_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply]

/-- Strict irreducibility for the covariant derivative. An arbitrary module of
parameters may be used, and neither the rank of the bundle nor the presence of a
boundary is restricted. -/
theorem smoothCovariantDerivative_comp_eq_zero_iff_of_exists_mvfderiv_ne_zero
    (hsep : ∀ x : M, ∃ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (f : C^∞⟮I, M; 𝕜⟯), mvfderiv I f x (X x) ≠ 0)
    {k : ℕ} [NeZero ((k + 1).factorial : 𝕜)]
    (hZ : Z ∈ differentialOperators 𝕜 C^∞⟮I, M; 𝕜⟯ _ _ k) :
    cov.smoothCovariantDerivative ∘ₗ Z = 0 ↔ Z = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_, ?_⟩
  · obtain ⟨X, f, hx⟩ := hsep x
    refine cov.apply_eq_zero_of_alongVectorField_eq_zero X f hZ (fun t ↦ ?_) s x hx
    apply ContMDiffSection.ext
    intro y
    have he := DFunLike.congr_fun h t
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at he
    rw [alongVectorField_apply, ← smoothCovariantDerivative_apply, he]
    simp
  · rintro rfl
    simp

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

/-- The covariant derivative along a smooth vector field is a differential operator of order at
most one: its commutator with multiplication by `a` is multiplication by `X(a)`. -/
theorem alongVectorField_mem_differentialOperators_one :
    cov.alongVectorField X ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦
    mem_differentialOperators_zero_iff.2 fun b σ ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, alongVectorField_smul]
  module

/-- The covariant derivative `∇ : Γ(V) → Γ(Hom(TM, V))` is a differential operator of order at most
one: by the Leibniz rule its commutator with multiplication by `a` is `σ ↦ da ⊗ σ`. -/
theorem smoothCovariantDerivative_mem_differentialOperators_one :
    cov.smoothCovariantDerivative ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
        Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦
    mem_differentialOperators_zero_iff.2 fun b σ ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, smoothCovariantDerivative_apply, apply_smul]
  ext u
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  module

variable [FiniteDimensional ℝ E] [T2Space M]

/-- On a positive-dimensional Hausdorff manifold with finite-dimensional model space,
a differential operator with parallel values is zero. This includes manifolds with
boundary and bundles of infinite rank. -/
theorem smoothCovariantDerivative_comp_eq_zero_iff
    [Nontrivial E] {S : Type*} [AddCommMonoid S] [Module ℝ S] [Module C^∞⟮I, M; ℝ⟯ S]
    [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ S] {Z : S →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    {k : ℕ} (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) :
    cov.smoothCovariantDerivative ∘ₗ Z = 0 ↔ Z = 0 := by
  have : NeZero ((k + 1).factorial : ℝ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)⟩
  refine cov.smoothCovariantDerivative_comp_eq_zero_iff_of_exists_mvfderiv_ne_zero (fun x ↦ ?_) hZ
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  obtain ⟨X, hX, hx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨f, hf, hfx⟩ := exists_contMDiff_mvfderiv_apply_ne_zero (I := I) x (w := v) hv
  refine ⟨⟨X, hX⟩, ⟨f, hf⟩, ?_⟩
  simpa only [ContMDiffMap.coeFn_mk, ContMDiffSection.coeFn_mk, hx] using hfx

/-- The covariant derivative along a smooth vector field does not enlarge supports. -/
theorem tsupport_alongVectorField_apply_subset (σ : Cₛ^∞⟮I; F, V⟯) :
    (cov.alongVectorField X σ).tsupport ⊆ σ.tsupport :=
  tsupport_differentialOperators_section_apply_subset
    (cov.alongVectorField_mem_differentialOperators_one X) σ

/-- The covariant derivative does not enlarge supports. -/
theorem tsupport_smoothCovariantDerivative_apply_subset (σ : Cₛ^∞⟮I; F, V⟯) :
    (cov.smoothCovariantDerivative σ).tsupport ⊆ σ.tsupport :=
  tsupport_differentialOperators_section_apply_subset
    cov.smoothCovariantDerivative_mem_differentialOperators_one σ

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- **The principal symbol of `∇_X`.** The geometric principal symbol of the covariant derivative
along a smooth vector field `X` is `σ_geom(∇_X)(ξ) = ξ(X) Id`. -/
@[simp]
theorem sectionPrincipalSymbol_alongVectorField {x : M} (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx
        ⟨cov.alongVectorField X, cov.alongVectorField_mem_differentialOperators_one X⟩ ξ =
      ξ (X x) • LinearMap.id := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨σ, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) (V := V) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    alongVectorField_smul, add_sub_cancel_left, LinearMap.smul_apply, LinearMap.id_apply]

/-- **The principal symbol of `∇`.** The geometric principal symbol of the covariant derivative
`∇ : Γ(V) → Γ(Hom(TM, V))` is `σ_geom(∇)(ξ) v = ξ ⊗ v`, the one-form `u ↦ ξ(u) v`. It does not
depend on the connection. -/
@[simp]
theorem sectionPrincipalSymbol_smoothCovariantDerivative_apply {x : M} (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx
        ⟨cov.smoothCovariantDerivative, cov.smoothCovariantDerivative_mem_differentialOperators_one⟩
        ξ v = ξ.smulRight v := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨σ, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) (V := V) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    smoothCovariantDerivative_apply, smoothCovariantDerivative_apply, apply_smul,
    add_sub_cancel_left]

/-- At an interior point the principal symbol of a connection is injective at every
nonzero covector. -/
theorem injective_sectionPrincipalSymbol_smoothCovariantDerivative {x : M}
    (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (sectionPrincipalSymbol I hx
      ⟨cov.smoothCovariantDerivative, cov.smoothCovariantDerivative_mem_differentialOperators_one⟩
      ξ) := by
  obtain ⟨v, hv⟩ : ∃ v, ξ v ≠ 0 := not_forall.mp fun h ↦ hξ (ContinuousLinearMap.ext h)
  intro s t h
  rw [sectionPrincipalSymbol_smoothCovariantDerivative_apply,
    sectionPrincipalSymbol_smoothCovariantDerivative_apply] at h
  apply smul_right_injective (V x) hv
  simpa only [ContinuousLinearMap.smulRight_apply] using DFunLike.congr_fun h v

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

/-- **`∇_X` is of Dirac type along a field spanning every tangent line with unit length.** If at
every interior point each tangent vector is `v = ⟪X, v⟫ X`, then `ξ(X)² = ‖ξ‖²` for every covector
`ξ`, and the principal symbol `ξ(X) Id` of `∇_X` satisfies the Clifford relation
`σ(ξ)* σ(ξ) = ‖ξ‖² Id` for every fibre metric on `V`. -/
theorem isDiracType_alongVectorField
    (hX : ∀ x, I.IsInteriorPoint x → ∀ v : TangentSpace I x, v = ⟪X x, v⟫ • X x) :
    IsDiracType ⟨cov.alongVectorField X, cov.alongVectorField_mem_differentialOperators_one X⟩ := by
  refine isDiracType_iff.2 fun x hx ξ v w ↦ ?_
  -- With `u = ξ♯`, the hypothesis `u = ⟪X, u⟫ X` gives `‖ξ‖² = ⟪u, u⟫ = ⟪u, X⟫² = ξ(X)²`.
  have hξ : ‖ξ‖ ^ 2 = ξ (X x) ^ 2 := by
    rw [norm_sq_eq_apply_rieszDual, hX x hx (rieszDual (I := I) x ξ), map_smul, smul_eq_mul,
      real_inner_comm, inner_rieszDual, sq]
  simp only [sectionPrincipalSymbol_alongVectorField, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_left, real_inner_smul_right, hξ]
  ring

end CovariantDerivative
