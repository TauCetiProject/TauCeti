/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Characteristic
public import TauCeti.Geometry.Manifold.Lorentzian.Null.OpticalFunction
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal
import TauCeti.Geometry.Manifold.RegularValue.Rank
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Null.Hyperplane
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Normally hyperbolic operators and their characteristic hypersurfaces

Let `V` be a smooth real vector bundle of finite rank over a finite-dimensional Hausdorff manifold
`M`. For a Lorentzian metric `g` on `M`, a differential operator `P : Γ(V) → Γ(V)` of order at most
two is *normally hyperbolic* if its geometric principal symbol (`TauCeti.sectionPrincipalSymbol`)
is minus the inverse metric,

`σ(P)(ξ) = -g⁻¹(ξ, ξ) Id`

for every covector `ξ`, where `g⁻¹` is the dual form `LinearMap.BilinForm.dualForm` of `g`. The
definition and all results are stated for a nondegenerate metric of any signature and any class, as
for null hypersurfaces
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullHypersurface`); the name refers to the
Lorentzian case, `g.val.IsNormallyHyperbolic P` for `g : LorentzianMetric I M k`. For a positive
definite metric the condition is that of a Laplace-type operator. A complex bundle is covered as
the underlying real bundle: the symbol is a real multiple of the identity.

On sections, the condition is `[[P, f], f] = -2 g⁻¹(df, df)` for every smooth function `f`. It
is unchanged by terms of order at most one, and if `P` is normally hyperbolic for `g`, then `f P`
is so for `f⁻¹ g`, for `f` nowhere zero.

**Characteristic covectors.** Over a nonzero fibre `σ(P)(ξ)` is invertible exactly when
`g⁻¹(ξ, ξ) ≠ 0`, and for `ξ ≠ 0` exactly when `g` is nondegenerate on the hyperplane `ker ξ`.

**Characteristic hypersurfaces.** So, for a bundle of nonzero rank, a hypersurface in the interior
of `M` is characteristic for `P` (`TauCeti.IsCharacteristicHypersurface`) exactly when it is a null
hypersurface of `g`, and, where it lies in a level of `u` with `du ≠ 0`, exactly when
`g⁻¹(du, du) = 0` along it. If moreover `M` has no boundary, the levels of optical functions are
characteristic. Spacelike hypersurfaces are nowhere characteristic, for a bundle of any rank.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormallyHyperbolic`: normally hyperbolic
  operators.

## Main results

All in the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`.

* `isNormallyHyperbolic_iff_smulCommutator_sq`: the condition on double commutators with functions.
* `isNormallyHyperbolic_add_iff` and `IsNormallyHyperbolic.smul_rescale`: lower order terms, and
  multiplication by functions.
* `IsNormallyHyperbolic.sectionPrincipalSymbol_bijective_iff_dualForm_ne_zero` and
  `IsNormallyHyperbolic.sectionPrincipalSymbol_bijective_iff_restrict_ker_nondegenerate`: the
  characteristic covectors.
* `IsNormallyHyperbolic.isCharacteristicHypersurface_of_isNullHypersurface` and
  `IsNormallyHyperbolic.isCharacteristicHypersurface_iff_isNullHypersurface`: over a bundle of
  nonzero rank, null hypersurfaces are characteristic, and they are the only characteristic
  hypersurfaces in the interior.
* `IsNormallyHyperbolic.isCharacteristicHypersurface_iff_gradient` and
  `IsNormallyHyperbolic.isCharacteristicHypersurface_level_iff`: a hypersurface in a level of `u`,
  and the regular level set `{x ∈ U | u x = c}` itself, are characteristic exactly when
  `g⁻¹(du, du) = 0` on them.
* `IsNormallyHyperbolic.sectionPrincipalSymbol_bijective_of_forall_isSpacelike`: spacelike
  hypersurfaces are nowhere characteristic.
* `IsOpticalFunctionOn.isCharacteristicHypersurface_level`: the levels of an optical function are
  characteristic.

## References

* C. Bär, N. Ginoux, F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*, 2007,
  Chapter 1.
-/

public section

open Bundle Function Module Set TauCeti.CotangentBundle TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {V : M → Type*} [TopologicalSpace (TotalSpace F₀ V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F₀ V] [VectorBundle ℝ F₀ V] [ContMDiffVectorBundle ∞ F₀ V I] {k : ℕ∞ω}

/-- A differential operator `P : Γ(V) → Γ(V)` of order at most two is **normally hyperbolic** for a
metric `g` if at every interior point its principal symbol is `σ(P)(ξ) = -g⁻¹(ξ, ξ) Id`, where
`g⁻¹` is the inverse metric on covectors. The name refers to Lorentzian metrics of signature
`(n, 1)`; the condition makes sense for every signature. -/
def IsNormallyHyperbolic (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₀, V⟯ Cₛ^∞⟮I; F₀, V⟯ 2) : Prop :=
  ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
    sectionPrincipalSymbol I hx P ξ =
      -((g x).toBilinForm.dualForm (g.nondegenerate x) ξ ξ) • LinearMap.id

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {P Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₀, V⟯ Cₛ^∞⟮I; F₀, V⟯ 2}

theorem isNormallyHyperbolic_iff : g.IsNormallyHyperbolic P ↔
    ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
      sectionPrincipalSymbol I hx P ξ =
        -((g x).toBilinForm.dualForm (g.nondegenerate x) ξ ξ) • LinearMap.id :=
  Iff.rfl

/-- **Normal hyperbolicity on sections.** `P` is normally hyperbolic exactly when, at interior
points, its double commutator with multiplication by each smooth function `f` is multiplication by
`-2 g⁻¹(df, df) = -2 g(grad f, grad f)`. -/
theorem isNormallyHyperbolic_iff_smulCommutator_sq :
    g.IsNormallyHyperbolic P ↔ ∀ (f : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F₀, V⟯) (x : M),
      I.IsInteriorPoint x → (smulCommutator ℝ f ^ 2) (P : Cₛ^∞⟮I; F₀, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F₀, V⟯) s x =
        -(2 * g x (g.gradient f x) (g.gradient f x)) • s x := by
  have key (f : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F₀, V⟯) (x : M) (hx : I.IsInteriorPoint x) :
      (smulCommutator ℝ f ^ 2) (P : Cₛ^∞⟮I; F₀, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F₀, V⟯) s x =
        (2 : ℝ) • sectionPrincipalSymbol I hx P (mvfderiv I f x) (s x) := by
    rw [sectionPrincipalSymbol_mvfderiv, Nat.factorial_two, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero]
  refine ⟨fun hP f s x hx ↦ ?_, fun h x hx ξ ↦ LinearMap.ext fun v ↦ ?_⟩
  · rw [key f s x hx, hP, dualForm_mvfderiv,
      LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_neg]
  · obtain ⟨f, s, -, hf, rfl⟩ :=
      exists_mvfderiv_eq_and_apply_eq (I := I) (F := F₀) x (fun _ : Fin 1 ↦ ξ) v
    obtain rfl : mvfderiv I (f 0) x = ξ := congrFun hf 0
    have h2 := (key (f 0) s x hx).symm.trans (h (f 0) s x hx)
    rw [← mul_neg, mul_smul] at h2
    rw [dualForm_mvfderiv, LinearMap.smul_apply, LinearMap.id_apply]
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) h2

/-- **Lower order terms** do not affect normal hyperbolicity. -/
theorem isNormallyHyperbolic_add_iff
    (hQ : (Q : Cₛ^∞⟮I; F₀, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F₀, V⟯) ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₀, V⟯ Cₛ^∞⟮I; F₀, V⟯ 1) :
    g.IsNormallyHyperbolic (P + Q) ↔ g.IsNormallyHyperbolic P := by
  have h (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
      sectionPrincipalSymbol I hx (P + Q) ξ = sectionPrincipalSymbol I hx P ξ := by
    rw [sectionPrincipalSymbol_add,
      sectionPrincipalSymbol_eq_zero_of_mem_differentialOperators hx Q hQ, add_zero]
  simp only [isNormallyHyperbolic_iff, h]

namespace IsNormallyHyperbolic

variable (hP : g.IsNormallyHyperbolic P) {x : M} (hx : I.IsInteriorPoint x)
include hP

/-- The principal symbol of a normally hyperbolic operator is `σ(P)(ξ) = -g⁻¹(ξ, ξ) Id`. -/
theorem sectionPrincipalSymbol_eq (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx P ξ =
      -((g x).toBilinForm.dualForm (g.nondegenerate x) ξ ξ) • LinearMap.id :=
  hP x hx ξ

/-- The principal symbol of a normally hyperbolic operator multiplies every vector by
`-g⁻¹(ξ, ξ)`. -/
theorem sectionPrincipalSymbol_apply (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx P ξ v =
      -((g x).toBilinForm.dualForm (g.nondegenerate x) ξ ξ) • v := by
  rw [hP.sectionPrincipalSymbol_eq, LinearMap.smul_apply, LinearMap.id_apply]

/-- The principal symbol of a normally hyperbolic operator at a differential is
`σ(P)(du) = -g(grad u, grad u) Id`. -/
theorem sectionPrincipalSymbol_mvfderiv_eq (u : M → ℝ) :
    sectionPrincipalSymbol I hx P (mvfderiv I u x) =
      -(g x (g.gradient u x) (g.gradient u x)) • LinearMap.id := by
  rw [hP.sectionPrincipalSymbol_eq, dualForm_mvfderiv]

omit hx in
/-- **Multiplication by a function.** If `P` is normally hyperbolic for `g`, then `f P` is normally
hyperbolic for `f⁻¹ g`, for a smooth function `f` without zeros. For `f > 0` the metric `f⁻¹ g` is
Lorentzian when `g` is. -/
theorem smul_rescale (f : C^∞⟮I, M; ℝ⟯) (hf : ContMDiff I 𝓘(ℝ) k fun x ↦ (f x)⁻¹)
    (hf0 : ∀ x, f x ≠ 0) :
    (g.rescale (fun x ↦ (f x)⁻¹) hf fun x ↦ inv_ne_zero (hf0 x)).IsNormallyHyperbolic
      ⟨f • (P : Cₛ^∞⟮I; F₀, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F₀, V⟯),
        smul_mem_differentialOperators f P.property⟩ := fun x hx ξ ↦ by
  rw [sectionPrincipalSymbol_mk_smul, hP.sectionPrincipalSymbol_eq, dualForm_rescale, inv_inv,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_neg]

/-! ### Characteristic covectors -/

/-- **Characteristic covectors.** Over a nonzero fibre, the principal symbol of a normally
hyperbolic operator at `ξ` is invertible exactly when `g⁻¹(ξ, ξ) ≠ 0`. -/
theorem sectionPrincipalSymbol_bijective_iff_dualForm_ne_zero [Nontrivial (V x)]
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    Bijective (sectionPrincipalSymbol I hx P ξ) ↔
      (g x).toBilinForm.dualForm (g.nondegenerate x) ξ ξ ≠ 0 := by
  rw [hP.sectionPrincipalSymbol_eq]
  refine ⟨fun h h0 ↦ ?_, fun h ↦ (LinearEquiv.smulOfNeZero ℝ (V x) _ (neg_ne_zero.2 h)).bijective⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V x)
  exact hv (h.injective (by simp [h0]))

/-- Over a nonzero fibre, for a nonzero covector `ξ`, the principal symbol of a normally hyperbolic
operator at `ξ` is invertible exactly when the metric is nondegenerate on the hyperplane `ker ξ`. -/
theorem sectionPrincipalSymbol_bijective_iff_restrict_ker_nondegenerate [Nontrivial (V x)]
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Bijective (sectionPrincipalSymbol I hx P ξ) ↔
      ((g x).toBilinForm.restrict ξ.ker).Nondegenerate := by
  have hξ' : (ξ : TangentSpace I x →ₗ[ℝ] ℝ) ≠ 0 := by
    rwa [ne_eq, ← ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.coe_inj]
  rw [hP.sectionPrincipalSymbol_bijective_iff_dualForm_ne_zero, LinearMap.BilinForm.dualForm_apply,
    LinearMap.BilinForm.restrict_ker_nondegenerate_iff (g.nondegenerate x) (g.symm x).isRefl hξ']

/-! ### Characteristic hypersurfaces -/

section Hypersurface

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₁ S] {F : S → M}

omit hx in
/-- Over a nonzero fibre, the principal symbol of a normally hyperbolic operator at a nonzero
conormal `ξ` of a hypersurface is invertible exactly when the hypersurface is nondegenerate at the
point, that is, when the restriction of `g` to the tangent image `dF_y(T_y S)` is
nondegenerate. -/
theorem sectionPrincipalSymbol_bijective_iff_restrict_range_mfderiv_nondegenerate {y : S}
    [Nontrivial (V (F y))] (hy : I.IsInteriorPoint (F y)) (hinj : Injective (mfderiv J I F y))
    (hdim : finrank ℝ E₁ + 1 = finrank ℝ E) {ξ : TangentSpace I (F y) →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hmem : ξ ∈ conormalSpace J I F y) :
    Bijective (sectionPrincipalSymbol I hy P ξ) ↔
      ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).Nondegenerate := by
  rw [← Module.Dual.ker_eq_of_le_of_finrank_add_one _ (ContinuousLinearMap.coe_injective.ne hξ)
    (mem_conormalSpace_iff_range_le_ker.1 hmem) (finrank_range_mfderiv_add_one hinj hdim),
    hP.sectionPrincipalSymbol_bijective_iff_restrict_ker_nondegenerate hy hξ]

omit hx in
/-- **Spacelike hypersurfaces are nowhere characteristic.** Where all tangent vectors of a
hypersurface are spacelike, the principal symbol of a normally hyperbolic operator is invertible at
the conormals. -/
theorem sectionPrincipalSymbol_bijective_of_forall_isSpacelike {y : S}
    (hy : I.IsInteriorPoint (F y)) (hinj : Injective (mfderiv J I F y))
    (hdim : finrank ℝ E₁ + 1 = finrank ℝ E)
    (hsp : ∀ v ∈ (mfderiv J I F y).range, (g (F y)).toBilinForm.IsSpacelike v)
    {ξ : TangentSpace I (F y) →L[ℝ] ℝ} (hξ : ξ ≠ 0) (hmem : ξ ∈ conormalSpace J I F y) :
    Bijective (sectionPrincipalSymbol I hy P ξ) := by
  rcases subsingleton_or_nontrivial (V (F y)) with h | h
  · exact ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩
  have hself (v : (mfderiv J I F y).range) (hv : (g (F y)).toBilinForm v v = 0) : v = 0 :=
    Subtype.ext <| (LinearMap.BilinForm.isSpacelike_iff.1 (hsp v v.property)).resolve_left hv.not_gt
  exact (hP.sectionPrincipalSymbol_bijective_iff_restrict_range_mfderiv_nondegenerate
    hy hinj hdim hξ hmem).2 (LinearMap.BilinForm.nondegenerate_of_anisotropic _
      ((LinearMap.BilinForm.anisotropic_toQuadraticMap_iff _).2 hself))

variable [Nontrivial F₀]

omit hx in
/-- **Null hypersurfaces are characteristic** for a normally hyperbolic operator on a bundle of
nonzero rank. The hypersurface may meet the boundary of `M`, where nothing is asked. -/
theorem isCharacteristicHypersurface_of_isNullHypersurface (h : g.IsNullHypersurface J F) :
    IsCharacteristicHypersurface J P F := by
  refine ⟨h.isImmersion, h.finrank_add_one, fun y hy ξ hξ hmem ↦ ?_⟩
  have : Nontrivial (V (F y)) :=
    (VectorBundle.continuousLinearEquivAt ℝ F₀ V (F y)).symm.injective.nontrivial
  rw [hP.sectionPrincipalSymbol_bijective_iff_restrict_range_mfderiv_nondegenerate hy
    (h.isImmersion.mfderiv_injective one_ne_zero y) h.finrank_add_one hξ hmem]
  exact h.not_nondegenerate y

omit hx in
/-- **The characteristic hypersurfaces of a normally hyperbolic operator are the null
hypersurfaces**, for an operator on a bundle of nonzero rank and a hypersurface through interior
points only. -/
theorem isCharacteristicHypersurface_iff_isNullHypersurface
    (hint : ∀ y, I.IsInteriorPoint (F y)) :
    IsCharacteristicHypersurface J P F ↔ g.IsNullHypersurface J F := by
  refine ⟨fun h ↦ ⟨h.isImmersion, h.finrank_add_one, fun y ↦ ?_⟩,
    hP.isCharacteristicHypersurface_of_isNullHypersurface⟩
  have : Nontrivial (V (F y)) :=
    (VectorBundle.continuousLinearEquivAt ℝ F₀ V (F y)).symm.injective.nontrivial
  have hinj := h.isImmersion.mfderiv_injective one_ne_zero y
  obtain ⟨ξ, hmem, hξ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    Submodule.one_le_finrank_iff.1 (finrank_conormalSpace_eq_one hinj h.finrank_add_one).ge
  rw [← hP.sectionPrincipalSymbol_bijective_iff_restrict_range_mfderiv_nondegenerate (hint y) hinj
    h.finrank_add_one hξ hmem]
  exact h.not_sectionPrincipalSymbol_bijective y (hint y) ξ hξ hmem

omit hx in
/-- **Characteristic levels.** Let `u` be locally constant along a codimension-one immersion `F`,
with `du ≠ 0` at the points of `F`. Then `F` is characteristic for a normally hyperbolic operator on
a bundle of nonzero rank exactly when `g⁻¹(du, du) = g(grad u, grad u)` vanishes at the points of
`F` in the interior of `M`. -/
theorem isCharacteristicHypersurface_iff_gradient (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E₁ + 1 = finrank ℝ E) {u : M → ℝ}
    (hu : ∀ y, ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) (hdu : ∀ y, mvfderiv I u (F y) ≠ 0) :
    IsCharacteristicHypersurface J P F ↔
      ∀ y, I.IsInteriorPoint (F y) → g (F y) (g.gradient u (F y)) (g.gradient u (F y)) = 0 := by
  rw [isCharacteristicHypersurface_iff_of_level hF hdim hu hdu]
  refine forall₂_congr fun y hy ↦ ?_
  have : Nontrivial (V (F y)) :=
    (VectorBundle.continuousLinearEquivAt ℝ F₀ V (F y)).symm.injective.nontrivial
  rw [hP.sectionPrincipalSymbol_bijective_iff_dualForm_ne_zero, not_not, dualForm_mvfderiv]

end Hypersurface

section Level

variable [Nontrivial F₀] [I.Boundaryless]

omit hx in
/-- **Characteristic level sets.** Let `M` have no boundary, let `u` be `C¹` with `du ≠ 0` at the
points of the level set `{x ∈ U | u x = c}` of an open set `U`, and give the level set its
regular-level atlas. Then it is characteristic for a normally hyperbolic operator on a bundle of
nonzero rank exactly when `g⁻¹(du, du) = g(grad u, grad u)` vanishes on it. -/
theorem isCharacteristicHypersurface_level_iff {n : ℕ} (hn : n + 1 = finrank ℝ E) (U : Opens M)
    {u : M → ℝ} {c : ℝ} (hu : ∀ x, x ∈ U ∧ u x = c → ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hdu : ∀ x, x ∈ U ∧ u x = c → mvfderiv I u x ≠ 0) :
    letI := regularLevelOnChartedSpace (n := n) (U := U) hu (fun _ ↦ Iff.rfl)
      (fun x hx ↦ isRegularPoint_iff_mvfderiv_ne_zero.mpr (hdu x hx))
      (by rw [finrank_self, ← hn, Nat.add_sub_cancel])
    IsCharacteristicHypersurface 𝓘(ℝ, Fin n → ℝ) P (Subtype.val : {x : M // x ∈ U ∧ u x = c} → M) ↔
      ∀ x, x ∈ U ∧ u x = c → g x (g.gradient u x) (g.gradient u x) = 0 := by
  let := regularLevelOnChartedSpace (n := n) (U := U) hu (fun _ ↦ Iff.rfl)
    (fun x hx ↦ isRegularPoint_iff_mvfderiv_ne_zero.mpr (hdu x hx))
    (by rw [finrank_self, ← hn, Nat.add_sub_cancel])
  have hF : Manifold.IsImmersion 𝓘(ℝ, Fin n → ℝ) I 1
      (Subtype.val : {x : M // x ∈ U ∧ u x = c} → M) :=
    (isSmoothEmbedding_coe_regularLevelOn (U := U) le_rfl hu (fun _ ↦ Iff.rfl)
      (fun x hx ↦ isRegularPoint_iff_mvfderiv_ne_zero.mpr (hdu x hx))
      (by rw [finrank_self, ← hn, Nat.add_sub_cancel])).isImmersion
  rw [hP.isCharacteristicHypersurface_iff_gradient (u := u) hF (by rw [finrank_fin_fun, hn])
    (fun y ↦ .of_forall fun z ↦ z.property.2.trans y.property.2.symm) fun y ↦ hdu y y.property]
  simp only [BoundarylessManifold.isInteriorPoint, true_imp_iff]
  exact Subtype.forall

end Level

end IsNormallyHyperbolic

/-! ### Optical functions -/

/-- **The levels of an optical function are characteristic**, with their regular-level atlas, for
every normally hyperbolic operator on a bundle of nonzero rank over a manifold without
boundary. -/
theorem IsOpticalFunctionOn.isCharacteristicHypersurface_level [Nontrivial F₀] [I.Boundaryless]
    {u : M → ℝ} {U : Set M} (hu : g.IsOpticalFunctionOn u U) (hP : g.IsNormallyHyperbolic P)
    {n : ℕ} (hn : n + 1 = finrank ℝ E) (c : ℝ) :
    letI := hu.levelChartedSpace hn c
    IsCharacteristicHypersurface 𝓘(ℝ, Fin n → ℝ) P
      (Subtype.val : {x : M // x ∈ U ∧ u x = c} → M) :=
  letI := hu.levelChartedSpace hn c
  hP.isCharacteristicHypersurface_of_isNullHypersurface
    (hu.isNullHypersurface_level hn c).1

end TauCeti.Manifold.ContMDiffNondegenerateMetric
