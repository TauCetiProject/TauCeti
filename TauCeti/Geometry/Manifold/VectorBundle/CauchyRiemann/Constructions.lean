/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import Mathlib.Geometry.Manifold.Notation
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# Constructions of real Cauchy–Riemann operators

Four constructions of real Cauchy–Riemann operators. McDuff–Salamon (proof of Theorem C.1.10,
step 1) use the direct sum, the transport along an isomorphism and the straight-line path, for
operators which are Fredholm between suitable Sobolev completions, to show that the Fredholm index
is invariant and additive. The compression `σ ↦ r ∘ D (i σ)`, for a left inverse `r` of `i`, is not
part of that proof, and contains the transport as a special case; `D` need not preserve the image of
`i`, but where `D (i σ)` takes values in it, the compression is the restriction of `D`. This file
only constructs the operators and proves that they are again real Cauchy–Riemann operators; it
contains no Fredholm or index statements.

* The direct sum `D₁ ⊕ D₂ : σ ↦ (D₁ σ.1, D₂ σ.2)` of operators on `V` and `W` is an operator on
  `V ×ᵇ W`.
* An operator `D` on `W` is compressed along fibrewise complex linear maps `i x : V x →L[ℂ] W x`
  and `r x : W x →L[ℂ] V x` to the operator `σ ↦ r ∘ D (i σ)` on `V`.
* An operator `D` on `V` is transported along a fibrewise complex linear isomorphism
  `Φ x : V x ≃L[ℂ] W x` to the operator `σ ↦ Φ ∘ D (Φ⁻¹ σ)` on `W`; this is its compression
  along `Φ⁻¹` and `Φ`.
* Two operators `D₀`, `D₁` on `V` are joined by the straight-line path
  `t ↦ (1 - t) • D₀ + t • D₁`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.prod`: the direct sum of real Cauchy–Riemann operators is a
  real Cauchy–Riemann operator, complex linear when both summands are
  (`TauCeti.IsComplexLinearOperator.prod`). Its complex linear part, difference and antilinear
  part are the direct sums of those of the summands
  (`TauCeti.sectionComplexLinearPart_sectionProdMap`,
  `TauCeti.IsRealCauchyRiemannOperator.difference_prod`,
  `TauCeti.IsRealCauchyRiemannOperator.antilinearPart_prod`), and it is `Cⁿ` when both summands
  are (`ContMDiffCovariantDerivativeOn.sectionProdMap`).
* `TauCeti.IsRealCauchyRiemannOperator.compression`: the compression `σ ↦ r ∘ D (i σ)`
  (`TauCeti.operatorCompression`) of a real Cauchy–Riemann operator along a left inverse `r` of a
  map `i` preserving differentiability of sections is a real Cauchy–Riemann operator, complex linear
  when `D` is (`TauCeti.IsComplexLinearOperator.compression`). Its complex linear part, difference
  and antilinear part are the compressions of those of `D`
  (`TauCeti.sectionComplexLinearPart_operatorCompression`,
  `TauCeti.IsRealCauchyRiemannOperator.difference_compression`,
  `TauCeti.IsRealCauchyRiemannOperator.antilinearPart_compression`). Where
  `D (i σ)` takes values in the image of `i`, the compression is the restriction of `D`
  (`TauCeti.comp_operatorCompression`).
* `TauCeti.IsRealCauchyRiemannOperator.transport`: the transport of a real Cauchy–Riemann operator
  along a fibrewise complex linear isomorphism `Φ` whose inverse preserves differentiability of
  sections is a real Cauchy–Riemann operator. When both `Φ` and `Φ⁻¹` preserve differentiability
  of sections, the transport is a real Cauchy–Riemann operator, respectively complex linear,
  exactly when the operator is (`TauCeti.isRealCauchyRiemannOperator_sectionTransport_iff`,
  `TauCeti.isComplexLinearOperator_sectionTransport_iff`). Transport commutes with taking the
  complex linear part, the difference and the antilinear part
  (`TauCeti.sectionComplexLinearPart_sectionTransport`,
  `TauCeti.IsRealCauchyRiemannOperator.difference_transport`,
  `TauCeti.IsRealCauchyRiemannOperator.antilinearPart_transport`), is the identity along the
  identity (`TauCeti.sectionTransport_refl`) and composes
  (`TauCeti.sectionTransport_sectionTransport`).
* `TauCeti.IsRealCauchyRiemannOperator.smul_add_smul`: for weight functions `a b : M → ℝ` with
  `a + b = 1`, the pointwise combination `a • D₀ + b • D₁` of two real Cauchy–Riemann operators is
  a real Cauchy–Riemann operator, differing from `D₀` by `b` times the difference of `D₁` and `D₀`
  (`TauCeti.IsRealCauchyRiemannOperator.difference_smul_add_smul`). Special cases are the affine
  combination `t • D₀ + (1 - t) • D₁`, in the convention of
  `IsCovariantDerivativeOn.affine_combination`
  (`TauCeti.IsRealCauchyRiemannOperator.affineCombination`), and the straight line
  `(1 - t) • D₀ + t • D₁` between them (`TauCeti.IsRealCauchyRiemannOperator.lineMap`).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, proof of Theorem C.1.10.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Pointwise lemmas -/

namespace SmoothAlmostComplexStructure

section IsZeroOneForm

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}

/-- A pair of one-forms is a `(0,1)`-form exactly when both components are. -/
@[simp]
theorem isZeroOneForm_prod_iff {x : M} {η : TangentSpace I x →L[ℝ] V x}
    {η' : TangentSpace I x →L[ℝ] W x} :
    j.IsZeroOneForm (V := V ×ᵇ W) (η.prod η') ↔ j.IsZeroOneForm η ∧ j.IsZeroOneForm η' := by
  simp only [isZeroOneForm_iff, ContinuousLinearMap.prod_apply, Prod.smul_mk, Prod.neg_mk,
    Prod.mk.injEq, forall_and]

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
/-- Composing a `(0,1)`-form with a complex linear map gives a `(0,1)`-form. -/
theorem IsZeroOneForm.restrictScalars_comp {x : M} {η : TangentSpace I x →L[ℝ] V x}
    (h : j.IsZeroOneForm η) (L : V x →L[ℂ] W x) :
    j.IsZeroOneForm ((L.restrictScalars ℝ).comp η) :=
  isZeroOneForm_iff.2 fun v ↦ by simp [isZeroOneForm_iff.1 h v]

end IsZeroOneForm

section DbarSMulRight

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}

/-- The term `(∂bar g) ⊗ ξ` of a section of a direct-sum bundle is the pair of the terms of its
components. -/
theorem dbarSMulRight_prod (g : M → ℝ) (σ : Π x : M, V x × W x) (x : M) :
    j.dbarSMulRight (V := V ×ᵇ W) g σ x =
      (j.dbarSMulRight g (fun y ↦ (σ y).1) x).prod (j.dbarSMulRight g (fun y ↦ (σ y).2) x) := by
  ext v <;> simp [dbarSMulRight_apply]

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)] in
/-- A fibrewise complex linear map commutes with the term `(∂bar g) ⊗ ξ`. -/
theorem restrictScalars_comp_dbarSMulRight (L : Π x : M, V x →L[ℂ] W x) (g : M → ℝ)
    (σ : Π x : M, V x) (x : M) :
    ((L x).restrictScalars ℝ).comp (j.dbarSMulRight g σ x) =
      j.dbarSMulRight g (fun y ↦ L y (σ y)) x := by
  ext v
  simp [dbarSMulRight_apply]

end DbarSMulRight

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

/-! ### Direct sums -/

section Prod

section Pointwise

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)]

/-- The direct sum `D₁ ⊕ D₂` of operators on sections of `V` and of `W`, an operator on sections
of `V ×ᵇ W`: `(D₁ ⊕ D₂) σ = (D₁ σ.1, D₂ σ.2)`. -/
def sectionProdMap (D₁ : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    (D₂ : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x) (σ : Π x : M, V x × W x)
    (x : M) : TangentSpace I x →L[ℝ] V x × W x :=
  (D₁ (fun y ↦ (σ y).1) x).prod (D₂ (fun y ↦ (σ y).2) x)

variable {D₁ : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {D₂ : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}

theorem sectionProdMap_apply (σ : Π x : M, V x × W x) (x : M) :
    sectionProdMap D₁ D₂ σ x = (D₁ (fun y ↦ (σ y).1) x).prod (D₂ (fun y ↦ (σ y).2) x) :=
  (rfl)

/-- The direct sum `D₁ ⊕ D₂` applied to a constant multiple `c • σ` applies `D₁` and `D₂` to the
constant multiples of the components of `σ`. -/
theorem sectionProdMap_smul {S : Type*} [∀ x, SMul S (V x)] [∀ x, SMul S (W x)] (c : S)
    (σ : Π x : M, V x × W x) (x : M) :
    sectionProdMap D₁ D₂ (c • σ) x =
      (D₁ (c • fun y ↦ (σ y).1) x).prod (D₂ (c • fun y ↦ (σ y).2) x) :=
  (rfl)

/-- The direct sum `D₁ ⊕ D₂` applied to a function multiple `g • σ` applies `D₁` and `D₂` to the
function multiples of the components of `σ`. -/
theorem sectionProdMap_smul' {S : M → Type*} [∀ x, SMul (S x) (V x)] [∀ x, SMul (S x) (W x)]
    (g : Π x : M, S x) (σ : Π x : M, V x × W x) (x : M) :
    sectionProdMap D₁ D₂ (g • σ) x =
      (D₁ (g • fun y ↦ (σ y).1) x).prod (D₂ (g • fun y ↦ (σ y).2) x) :=
  (rfl)

end Pointwise

section Add

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)]
  {D₁ : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {D₂ : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}

/-- A direct sum is additive on two sections differentiable at `x` when both summands are
additive on sections differentiable at `x`. -/
theorem sectionProdMap_add {x : M}
    (h₁ : ∀ {τ τ' : Π x : M, V x}, MDiffAt (T% τ) x → MDiffAt (T% τ') x →
      D₁ (τ + τ') x = D₁ τ x + D₁ τ' x)
    (h₂ : ∀ {τ τ' : Π x : M, W x}, MDiffAt (T% τ) x → MDiffAt (T% τ') x →
      D₂ (τ + τ') x = D₂ τ x + D₂ τ' x)
    {σ σ' : Π x : M, V x × W x}
    (hσ : MDiffAt (fun y ↦ TotalSpace.mk' (F × G) (E := V ×ᵇ W) y (σ y)) x)
    (hσ' : MDiffAt (fun y ↦ TotalSpace.mk' (F × G) (E := V ×ᵇ W) y (σ' y)) x) :
    sectionProdMap D₁ D₂ (σ + σ') x = sectionProdMap D₁ D₂ σ x + sectionProdMap D₁ D₂ σ' x := by
  obtain ⟨hσ₁, hσ₂⟩ := mdifferentiableAt_section_prod_iff.1 hσ
  obtain ⟨hσ₁', hσ₂'⟩ := mdifferentiableAt_section_prod_iff.1 hσ'
  have k₁ := h₁ hσ₁ hσ₁'
  have k₂ := h₂ hσ₂ hσ₂'
  rw [Pi.add_def] at k₁ k₂
  simp only [sectionProdMap_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, k₁, k₂]
  ext v <;> simp

end Add

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ G W]
  [IsManifold I 1 M] {D₁ : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {D₂ : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x} {n : ℕ∞ω} {u : Set M}

/-- A direct sum of `Cⁿ` operators is a `Cⁿ` operator: it sends `C^(n+1)` sections of `V ×ᵇ W`
to `Cⁿ` one-forms. -/
theorem _root_.ContMDiffCovariantDerivativeOn.sectionProdMap
    (h₁ : ContMDiffCovariantDerivativeOn F n D₁ u) (h₂ : ContMDiffCovariantDerivativeOn G n D₂ u) :
    ContMDiffCovariantDerivativeOn (F × G) (V := V ×ᵇ W) n (sectionProdMap D₁ D₂) u where
  contMDiff hσ :=
    (h₁.contMDiff fun x hx ↦ (contMDiffWithinAt_section_prod_iff.1 (hσ x hx)).1).clm_bundle_prod
      (h₂.contMDiff fun x hx ↦ (contMDiffWithinAt_section_prod_iff.1 (hσ x hx)).2)

end Smooth

section ComplexLinearPart

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {D₁ : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {D₂ : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousSMul ℂ (W x)]

omit [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- The complex linear part of a direct sum is the direct sum of the complex linear parts. -/
theorem sectionComplexLinearPart_sectionProdMap :
    sectionComplexLinearPart (V := V ×ᵇ W) (sectionProdMap D₁ D₂) =
      sectionProdMap (sectionComplexLinearPart D₁) (sectionComplexLinearPart D₂) := by
  funext σ x
  simp only [sectionComplexLinearPart_apply, sectionProdMap_smul]
  ext v <;> simp [sectionComplexLinearPart_apply, sectionProdMap_apply]

end ComplexLinearPart

section Bundles

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {D₁ D₁' : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {D₂ D₂' : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}

omit [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℝ (W x)] in
variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousSMul ℂ (W x)] in
/-- The direct sum of two complex linear operators is complex linear. -/
theorem IsComplexLinearOperator.prod (hD₁ : IsComplexLinearOperator F D₁)
    (hD₂ : IsComplexLinearOperator G D₂) :
    IsComplexLinearOperator (F × G) (V := V ×ᵇ W) (sectionProdMap D₁ D₂) where
  add hσ hσ' := sectionProdMap_add hD₁.add hD₂.add hσ hσ'
  smul_const a {σ x} hσ := by
    obtain ⟨h₁, h₂⟩ := mdifferentiableAt_section_prod_iff.1 hσ
    rw [sectionProdMap_smul, hD₁.smul_const a h₁, hD₂.smul_const a h₂]
    ext v <;> simp [sectionProdMap_apply]
  complex_I_smul {σ x} hσ := by
    obtain ⟨h₁, h₂⟩ := mdifferentiableAt_section_prod_iff.1 hσ
    rw [sectionProdMap_smul, hD₁.complex_I_smul h₁, hD₂.complex_I_smul h₂]
    ext v <;> simp [sectionProdMap_apply]

variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}

namespace IsRealCauchyRiemannOperator

/-- The direct sum of two real Cauchy–Riemann operators is a real Cauchy–Riemann operator. -/
theorem prod (hD₁ : IsRealCauchyRiemannOperator F j D₁)
    (hD₂ : IsRealCauchyRiemannOperator G j D₂) :
    IsRealCauchyRiemannOperator (F × G) j (V := V ×ᵇ W) (sectionProdMap D₁ D₂) where
  isZeroOneForm σ x :=
    isZeroOneForm_prod_iff.2 ⟨hD₁.isZeroOneForm _ x, hD₂.isZeroOneForm _ x⟩
  add hσ hσ' := sectionProdMap_add hD₁.add hD₂.add hσ hσ'
  leibniz {σ g x} hσ hg := by
    obtain ⟨h₁, h₂⟩ := mdifferentiableAt_section_prod_iff.1 hσ
    rw [sectionProdMap_smul', hD₁.leibniz h₁ hg, hD₂.leibniz h₂ hg, dbarSMulRight_prod]
    ext v <;> simp [sectionProdMap_apply]

section Difference

variable [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [VectorBundle ℝ G W] [FiniteDimensional ℝ G] [ContMDiffVectorBundle 1 G W I]

/-- The difference of two direct sums is the direct sum of the differences. -/
theorem difference_prod (hD₁ : IsRealCauchyRiemannOperator F j D₁)
    (hD₁' : IsRealCauchyRiemannOperator F j D₁') (hD₂ : IsRealCauchyRiemannOperator G j D₂)
    (hD₂' : IsRealCauchyRiemannOperator G j D₂') (x : M) (e : V x × W x) :
    (hD₁.prod hD₂).difference (hD₁'.prod hD₂') x e =
      (hD₁.difference hD₁' x e.1).prod (hD₂.difference hD₂' x e.2) := by
  have hσ := mdifferentiableAt_extend I (F × G) (V := V ×ᵇ W) e
  obtain ⟨h₁, h₂⟩ := mdifferentiableAt_section_prod_iff.1 hσ
  have k := (hD₁.prod hD₂).difference_apply (hD₁'.prod hD₂') hσ
  have k₁ := hD₁.difference_apply hD₁' h₁
  have k₂ := hD₂.difference_apply hD₂' h₂
  simp only [extend_apply_self] at k k₁ k₂
  rw [k, k₁, k₂]
  ext v <;> simp [sectionProdMap_apply]

end Difference

section ComplexPart

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [NormedSpace ℂ F] [VectorBundle ℂ F V] [NormedSpace ℂ G] [VectorBundle ℂ G W]
  [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [VectorBundle ℝ G W] [FiniteDimensional ℝ G] [ContMDiffVectorBundle 1 G W I]

/-- The antilinear part of a direct sum is the direct sum of the antilinear parts. -/
theorem antilinearPart_prod (hD₁ : IsRealCauchyRiemannOperator F j D₁)
    (hD₂ : IsRealCauchyRiemannOperator G j D₂) (x : M) (e : V x × W x) :
    (hD₁.prod hD₂).antilinearPart x e =
      (hD₁.antilinearPart x e.1).prod (hD₂.antilinearPart x e.2) := by
  have hσ := mdifferentiableAt_extend I (F × G) (V := V ×ᵇ W) e
  obtain ⟨h₁, h₂⟩ := mdifferentiableAt_section_prod_iff.1 hσ
  have k := (hD₁.prod hD₂).antilinearPart_apply hσ
  have k₁ := hD₁.antilinearPart_apply h₁
  have k₂ := hD₂.antilinearPart_apply h₂
  simp only [extend_apply_self] at k k₁ k₂
  rw [k, k₁, k₂, sectionProdMap_smul]
  ext v <;> simp [sectionProdMap_apply]

end ComplexPart

end IsRealCauchyRiemannOperator

end Bundles

end Prod

/-! ### Compression along fibrewise complex linear maps -/

section Compression

section Pointwise

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  (i : Π x : M, V x →L[ℂ] W x) (r : Π x : M, W x →L[ℂ] V x)
  (D : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x)

/-- The **compression** `σ ↦ r ∘ D (i σ)` of an operator `D` on the sections of `W` to the sections
of `V`, for fibrewise complex linear maps `i : V → W` and `r : W → V`. -/
def operatorCompression (σ : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  ((r x).restrictScalars ℝ).comp (D (fun y ↦ i y (σ y)) x)

/-- The compression `operatorCompression i r D σ` at `x` is the one-form `r ∘ D (i σ)` at `x`. -/
theorem operatorCompression_def (σ : Π x : M, V x) (x : M) :
    operatorCompression i r D σ x = ((r x).restrictScalars ℝ).comp (D (fun y ↦ i y (σ y)) x) :=
  (rfl)

@[simp]
theorem operatorCompression_apply (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    operatorCompression i r D σ x v = r x (D (fun y ↦ i y (σ y)) x v) :=
  (rfl)

variable {i r D} in
/-- Where `D (i σ)` takes values in the image of `i` and `r` is a left inverse of `i`, the
compression of `D` is the restriction of `D`: it is the one-form whose image under `i` is
`D (i σ)`. -/
theorem comp_operatorCompression {σ : Π x : M, V x} {x : M} (hr : ∀ v, r x (i x v) = v)
    (h : ∀ v, D (fun y ↦ i y (σ y)) x v ∈ Set.range (i x)) :
    ((i x).restrictScalars ℝ).comp (operatorCompression i r D σ x) =
      D (fun y ↦ i y (σ y)) x := by
  ext v
  obtain ⟨w, hw⟩ := h v
  simp [← hw, hr]

/-- The compression `operatorCompression i r D` applied to a function multiple `g • σ` is `r`
composed with `D` applied to the function multiple `g • i σ`. -/
theorem operatorCompression_smul' {S : M → Type*} [∀ x, SMul (S x) (V x)]
    [∀ x, SMul (S x) (W x)] [∀ x, LinearMap.CompatibleSMul (V x) (W x) (S x) ℂ]
    (g : Π x : M, S x) (σ : Π x : M, V x) (x : M) :
    operatorCompression i r D (g • σ) x =
      ((r x).restrictScalars ℝ).comp (D (g • fun y ↦ i y (σ y)) x) := by
  rw [operatorCompression_def, Pi.smul_def', Pi.smul_def']
  congr 2 with y
  exact LinearMapClass.map_smul_of_tower _ _ _

/-- The compression `operatorCompression i r D` applied to a constant multiple `c • σ` is `r`
composed with `D` applied to the constant multiple `c • i σ`. -/
theorem operatorCompression_smul {S : Type*} [∀ x, SMul S (V x)] [∀ x, SMul S (W x)]
    [∀ x, LinearMap.CompatibleSMul (V x) (W x) S ℂ] (c : S) (σ : Π x : M, V x) (x : M) :
    operatorCompression i r D (c • σ) x =
      ((r x).restrictScalars ℝ).comp (D (c • fun y ↦ i y (σ y)) x) :=
  operatorCompression_smul' i r D (fun _ ↦ c) σ x

variable {i r D} in
/-- Compression commutes with taking the complex linear part. -/
theorem sectionComplexLinearPart_operatorCompression [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℂ (V x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℂ (W x)] :
    sectionComplexLinearPart (operatorCompression i r D) =
      operatorCompression i r (sectionComplexLinearPart D) := by
  funext σ x
  simp only [sectionComplexLinearPart_apply, operatorCompression_smul]
  ext v
  simp [sectionComplexLinearPart_apply]

end Pointwise

section Add

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {i : Π x : M, V x →L[ℂ] W x} {r : Π x : M, W x →L[ℂ] V x}
  {D : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}

/-- The compression of an operator additive on sections differentiable at `x`, along a fibrewise
complex linear map `i` preserving differentiability of sections at `x`, is additive on sections
differentiable at `x`. -/
theorem operatorCompression_add {x : M}
    (hi : ∀ ⦃σ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% fun y ↦ i y (σ y)) x)
    (hD : ∀ {τ τ' : Π x : M, W x}, MDiffAt (T% τ) x → MDiffAt (T% τ') x →
      D (τ + τ') x = D τ x + D τ' x)
    {σ σ' : Π x : M, V x} (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) :
    operatorCompression i r D (σ + σ') x =
      operatorCompression i r D σ x + operatorCompression i r D σ' x := by
  have k := hD (hi hσ) (hi hσ')
  rw [Pi.add_def] at k
  simp only [operatorCompression_def, Pi.add_apply, map_add, k, ContinuousLinearMap.comp_add]

/-- The compression of a complex linear operator along a fibrewise complex linear map `i` preserving
differentiability of sections is complex linear. Here `r` need not be a left inverse of `i`. -/
theorem IsComplexLinearOperator.compression [∀ x, ContinuousSMul ℂ (V x)]
    [∀ x, ContinuousSMul ℂ (W x)] (hD : IsComplexLinearOperator G D)
    (hi : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → MDiffAt (T% fun y ↦ i y (σ y)) x) :
    IsComplexLinearOperator F (operatorCompression i r D) where
  add hσ hσ' := operatorCompression_add (fun _ h ↦ hi h) hD.add hσ hσ'
  smul_const a {σ x} hσ := by
    rw [operatorCompression_smul, hD.smul_const a (hi hσ), ContinuousLinearMap.comp_smul,
      operatorCompression_def]
  complex_I_smul {σ x} hσ := by
    rw [operatorCompression_smul, hD.complex_I_smul (hi hσ), operatorCompression_def]
    ext v
    simp

end Add

variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {i : Π x : M, V x →L[ℂ] W x} {r : Π x : M, W x →L[ℂ] V x}
  {D : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}

/-- **Compressions of real Cauchy–Riemann operators.** Let `D` be a real Cauchy–Riemann operator on
`W`, let `i : V → W` be fibrewise complex linear and preserve differentiability of sections at
points, and let `r x` be a complex linear left inverse of `i x` at every `x`. Then `σ ↦ r ∘ D (i σ)`
is a real Cauchy–Riemann operator on `V`. -/
theorem IsRealCauchyRiemannOperator.compression (hD : IsRealCauchyRiemannOperator G j D)
    (hi : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → MDiffAt (T% fun y ↦ i y (σ y)) x)
    (hr : ∀ x v, r x (i x v) = v) :
    IsRealCauchyRiemannOperator F j (operatorCompression i r D) where
  isZeroOneForm σ x := (hD.isZeroOneForm _ x).restrictScalars_comp (r x)
  add hσ hσ' := operatorCompression_add (fun _ h ↦ hi h) hD.add hσ hσ'
  leibniz {σ g x} hσ hg := by
    have hL := restrictScalars_comp_dbarSMulRight (j := j) r g (fun y ↦ i y (σ y)) x
    simp only [hr] at hL
    rw [operatorCompression_smul', hD.leibniz (hi hσ) hg, ← hL]
    ext v
    simp

section Difference

variable [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [VectorBundle ℝ G W] [FiniteDimensional ℝ G] [ContMDiffVectorBundle 1 G W I]

/-- The difference of the compressions of two real Cauchy–Riemann operators is the compression
`r ∘ A ∘ i` of their difference `A`. -/
theorem IsRealCauchyRiemannOperator.difference_compression
    {D' : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}
    (hD : IsRealCauchyRiemannOperator G j D) (hD' : IsRealCauchyRiemannOperator G j D')
    (hi : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → MDiffAt (T% fun y ↦ i y (σ y)) x)
    (hr : ∀ x v, r x (i x v) = v) (x : M) (e : V x) :
    (hD.compression hi hr).difference (hD'.compression hi hr) x e =
      ((r x).restrictScalars ℝ).comp (hD.difference hD' x (i x e)) := by
  have hσ := mdifferentiableAt_extend I F e
  have k := (hD.compression hi hr).difference_apply (hD'.compression hi hr) hσ
  have k' := hD.difference_apply hD' (hi hσ)
  simp only [extend_apply_self] at k k'
  rw [k, k', operatorCompression_def, operatorCompression_def, ContinuousLinearMap.comp_sub]

end Difference

section ComplexPart

variable [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousSMul ℂ (W x)]
  [NormedSpace ℂ F] [VectorBundle ℂ F V] [NormedSpace ℂ G] [VectorBundle ℂ G W]
  [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [VectorBundle ℝ G W] [FiniteDimensional ℝ G] [ContMDiffVectorBundle 1 G W I]

/-- The antilinear part of the compression of a real Cauchy–Riemann operator is the compression
`r ∘ A ∘ i` of its antilinear part `A`. -/
theorem IsRealCauchyRiemannOperator.antilinearPart_compression
    (hD : IsRealCauchyRiemannOperator G j D)
    (hi : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → MDiffAt (T% fun y ↦ i y (σ y)) x)
    (hr : ∀ x v, r x (i x v) = v) (x : M) (e : V x) :
    (hD.compression hi hr).antilinearPart x e =
      ((r x).restrictScalars ℝ).comp (hD.antilinearPart x (i x e)) := by
  have hσ := mdifferentiableAt_extend I F e
  have k := (hD.compression hi hr).antilinearPart_apply hσ
  have k' := hD.antilinearPart_apply (hi hσ)
  simp only [extend_apply_self] at k k'
  rw [k, k', operatorCompression_smul, operatorCompression_def]
  ext v
  simp

end ComplexPart

end Compression

/-! ### Transport along fibrewise complex linear isomorphisms -/

section Transport

section Pointwise

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {Φ : Π x : M, V x ≃L[ℂ] W x} {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

variable (Φ) in
/-- The transport `σ ↦ Φ ∘ D (Φ⁻¹ σ)` of an operator `D` on sections of `V` to sections of `W`,
along a fibrewise complex linear isomorphism `Φ x : V x ≃L[ℂ] W x`: the compression of `D` along
`Φ⁻¹` and `Φ`. -/
def sectionTransport (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x) :
    (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x :=
  operatorCompression (fun x ↦ ((Φ x).symm : W x →L[ℂ] V x)) (fun x ↦ (Φ x : V x →L[ℂ] W x)) D

variable (Φ) in
theorem sectionTransport_apply (σ : Π x : M, W x) (x : M) :
    sectionTransport Φ D σ x =
      ((Φ x : V x →L[ℂ] W x).restrictScalars ℝ).comp (D (fun y ↦ (Φ y).symm (σ y)) x) :=
  (rfl)

/-- Transport along the identity is the identity. -/
@[simp]
theorem sectionTransport_refl :
    sectionTransport (fun x ↦ ContinuousLinearEquiv.refl ℂ (V x)) D = D := by
  funext σ x
  ext v
  simp [sectionTransport_apply]

/-- Transport along `Φ` and then along `Ψ` is transport along the composite. -/
theorem sectionTransport_sectionTransport {X : M → Type*} [∀ x, TopologicalSpace (X x)]
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] [∀ x, Module ℝ (X x)]
    [∀ x, IsScalarTower ℝ ℂ (X x)] (Ψ : Π x : M, W x ≃L[ℂ] X x) :
    sectionTransport Ψ (sectionTransport Φ D) =
      sectionTransport (fun x ↦ (Φ x).trans (Ψ x)) D := by
  funext σ x
  ext v
  simp [sectionTransport_apply]

/-- Transporting back along `Φ⁻¹` recovers the operator. -/
@[simp]
theorem sectionTransport_symm_sectionTransport :
    sectionTransport (fun x ↦ (Φ x).symm) (sectionTransport Φ D) = D := by
  funext σ x
  ext v
  simp [sectionTransport_apply]

/-- Transporting along `Φ⁻¹` and then back along `Φ` recovers the operator. -/
@[simp]
theorem sectionTransport_sectionTransport_symm
    {D' : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x} :
    sectionTransport Φ (sectionTransport (fun x ↦ (Φ x).symm) D') = D' :=
  sectionTransport_symm_sectionTransport (Φ := fun x ↦ (Φ x).symm)

/-- The transport `sectionTransport Φ D` applied to a function multiple `g • σ` is `Φ` composed
with `D` applied to the function multiple `g • Φ⁻¹ σ`. -/
theorem sectionTransport_smul' {S : M → Type*} [∀ x, SMul (S x) (V x)] [∀ x, SMul (S x) (W x)]
    [∀ x, LinearMap.CompatibleSMul (W x) (V x) (S x) ℂ] (g : Π x : M, S x) (σ : Π x : M, W x)
    (x : M) :
    sectionTransport Φ D (g • σ) x =
      ((Φ x : V x →L[ℂ] W x).restrictScalars ℝ).comp (D (g • fun y ↦ (Φ y).symm (σ y)) x) :=
  operatorCompression_smul' _ _ _ g σ x

/-- The transport `sectionTransport Φ D` applied to a constant multiple `c • σ` is `Φ` composed
with `D` applied to the constant multiple `c • Φ⁻¹ σ`. -/
theorem sectionTransport_smul {S : Type*} [∀ x, SMul S (V x)] [∀ x, SMul S (W x)]
    [∀ x, LinearMap.CompatibleSMul (W x) (V x) S ℂ] (c : S) (σ : Π x : M, W x) (x : M) :
    sectionTransport Φ D (c • σ) x =
      ((Φ x : V x →L[ℂ] W x).restrictScalars ℝ).comp (D (c • fun y ↦ (Φ y).symm (σ y)) x) :=
  operatorCompression_smul _ _ _ c σ x

end Pointwise

section Add

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {Φ : Π x : M, V x ≃L[ℂ] W x} {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

/-- The transport of an operator additive on sections differentiable at `x` along a fibrewise
complex linear isomorphism whose inverse preserves differentiability of sections at `x` is
additive on sections differentiable at `x`. -/
theorem sectionTransport_add {x : M}
    (hΦ : ∀ ⦃σ : Π x : M, W x⦄, MDiffAt (T% σ) x → MDiffAt (T% fun y ↦ (Φ y).symm (σ y)) x)
    (hD : ∀ {τ τ' : Π x : M, V x}, MDiffAt (T% τ) x → MDiffAt (T% τ') x →
      D (τ + τ') x = D τ x + D τ' x)
    {σ σ' : Π x : M, W x} (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) :
    sectionTransport Φ D (σ + σ') x = sectionTransport Φ D σ x + sectionTransport Φ D σ' x :=
  operatorCompression_add hΦ hD hσ hσ'

end Add

section ComplexLinearPart

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {Φ : Π x : M, V x ≃L[ℂ] W x} {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousSMul ℂ (W x)]

omit [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- Transport commutes with taking the complex linear part. -/
theorem sectionComplexLinearPart_sectionTransport :
    sectionComplexLinearPart (sectionTransport Φ D) =
      sectionTransport Φ (sectionComplexLinearPart D) :=
  sectionComplexLinearPart_operatorCompression

end ComplexLinearPart

section Bundles

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {Φ : Π x : M, V x ≃L[ℂ] W x} {D D' : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

section ComplexPart

variable [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousSMul ℂ (W x)]

omit [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- The transport of a complex linear operator along a fibrewise complex linear isomorphism whose
inverse preserves differentiability of sections is complex linear. -/
theorem IsComplexLinearOperator.transport (hD : IsComplexLinearOperator F D)
    (hΦ : ∀ ⦃σ : Π x : M, W x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      MDiffAt (T% fun y ↦ (Φ y).symm (σ y)) x) :
    IsComplexLinearOperator G (sectionTransport Φ D) :=
  hD.compression (i := fun x ↦ ((Φ x).symm : W x →L[ℂ] V x)) (r := fun x ↦ (Φ x : V x →L[ℂ] W x)) hΦ

omit [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- An operator is complex linear exactly when its transport along a fibrewise complex linear
isomorphism preserving differentiability of sections in both directions is. -/
theorem isComplexLinearOperator_sectionTransport_iff
    (hΦ : ∀ ⦃σ : Π x : M, W x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      MDiffAt (T% fun y ↦ (Φ y).symm (σ y)) x)
    (hΦ' : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      MDiffAt (T% fun y ↦ Φ y (σ y)) x) :
    IsComplexLinearOperator G (sectionTransport Φ D) ↔ IsComplexLinearOperator F D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transport hΦ⟩
  have := h.transport (Φ := fun x ↦ (Φ x).symm) (by simpa using hΦ')
  rwa [sectionTransport_symm_sectionTransport] at this

end ComplexPart

variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}

namespace IsRealCauchyRiemannOperator

/-- The transport of a real Cauchy–Riemann operator along a fibrewise complex linear isomorphism
whose inverse preserves differentiability of sections is a real Cauchy–Riemann operator. -/
theorem transport (hD : IsRealCauchyRiemannOperator F j D)
    (hΦ : ∀ ⦃σ : Π x : M, W x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      MDiffAt (T% fun y ↦ (Φ y).symm (σ y)) x) :
    IsRealCauchyRiemannOperator G j (sectionTransport Φ D) :=
  hD.compression (i := fun x ↦ ((Φ x).symm : W x →L[ℂ] V x)) (r := fun x ↦ (Φ x : V x →L[ℂ] W x))
    hΦ fun x v ↦ (Φ x).apply_symm_apply v

section Difference

variable [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [VectorBundle ℝ G W] [FiniteDimensional ℝ G] [ContMDiffVectorBundle 1 G W I]

/-- Transport commutes with the difference of two real Cauchy–Riemann operators. -/
theorem difference_transport (hD : IsRealCauchyRiemannOperator F j D)
    (hD' : IsRealCauchyRiemannOperator F j D')
    (hΦ : ∀ ⦃σ : Π x : M, W x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      MDiffAt (T% fun y ↦ (Φ y).symm (σ y)) x) (x : M) (e : W x) :
    (hD.transport hΦ).difference (hD'.transport hΦ) x e =
      ((Φ x : V x →L[ℂ] W x).restrictScalars ℝ).comp (hD.difference hD' x ((Φ x).symm e)) :=
  hD.difference_compression hD' (i := fun x ↦ ((Φ x).symm : W x →L[ℂ] V x))
    (r := fun x ↦ (Φ x : V x →L[ℂ] W x)) hΦ (fun x v ↦ (Φ x).apply_symm_apply v) x e

end Difference

section ComplexPart

variable [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousSMul ℂ (W x)]
  [NormedSpace ℂ F] [VectorBundle ℂ F V] [NormedSpace ℂ G] [VectorBundle ℂ G W]
  [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [VectorBundle ℝ G W] [FiniteDimensional ℝ G] [ContMDiffVectorBundle 1 G W I]

/-- Transport commutes with the antilinear part of a real Cauchy–Riemann operator. -/
theorem antilinearPart_transport (hD : IsRealCauchyRiemannOperator F j D)
    (hΦ : ∀ ⦃σ : Π x : M, W x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      MDiffAt (T% fun y ↦ (Φ y).symm (σ y)) x) (x : M) (e : W x) :
    (hD.transport hΦ).antilinearPart x e =
      ((Φ x : V x →L[ℂ] W x).restrictScalars ℝ).comp (hD.antilinearPart x ((Φ x).symm e)) :=
  hD.antilinearPart_compression (i := fun x ↦ ((Φ x).symm : W x →L[ℂ] V x))
    (r := fun x ↦ (Φ x : V x →L[ℂ] W x)) hΦ (fun x v ↦ (Φ x).apply_symm_apply v) x e

end ComplexPart

end IsRealCauchyRiemannOperator

/-- An operator is a real Cauchy–Riemann operator exactly when its transport along a fibrewise
complex linear isomorphism preserving differentiability of sections in both directions is. -/
theorem isRealCauchyRiemannOperator_sectionTransport_iff
    (hΦ : ∀ ⦃σ : Π x : M, W x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      MDiffAt (T% fun y ↦ (Φ y).symm (σ y)) x)
    (hΦ' : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      MDiffAt (T% fun y ↦ Φ y (σ y)) x) :
    IsRealCauchyRiemannOperator G j (sectionTransport Φ D) ↔ IsRealCauchyRiemannOperator F j D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transport hΦ⟩
  have := h.transport (Φ := fun x ↦ (Φ x).symm) (by simpa using hΦ')
  rwa [sectionTransport_symm_sectionTransport] at this

end Bundles

end Transport

/-! ### Affine combinations and the straight line between two operators -/

section LineMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {D₀ D₁ : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

omit [∀ x, ContinuousSMul ℝ (V x)] in
/-- A pointwise linear combination `a • D₀ + b • D₁` of two complex linear operators, with weights
`a b : Π x, S x` acting on the fibres, is complex linear; in particular so is every point
`(1 - t) • D₀ + t • D₁` of the straight line between them. -/
theorem IsComplexLinearOperator.smul_add_smul [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, ContinuousSMul ℂ (V x)] {S : M → Type*} [∀ x, DistribSMul (S x) (V x)]
    [∀ x, SMulCommClass ℝ (S x) (V x)] [∀ x, SMulCommClass ℂ (S x) (V x)]
    [∀ x, ContinuousConstSMul (S x) (V x)] (hD₀ : IsComplexLinearOperator F D₀)
    (hD₁ : IsComplexLinearOperator F D₁) (a b : Π x, S x) :
    IsComplexLinearOperator F fun σ x ↦ a x • D₀ σ x + b x • D₁ σ x where
  add hσ hσ' := by
    simp only [hD₀.add hσ hσ', hD₁.add hσ hσ', smul_add]
    abel
  smul_const c _ _ hσ := by
    simp only [hD₀.smul_const c hσ, hD₁.smul_const c hσ, smul_add, smul_comm c]
  complex_I_smul hσ := by
    simp only [hD₀.complex_I_smul hσ, hD₁.complex_I_smul hσ, smul_add, smul_comm Complex.I]

variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}

namespace IsRealCauchyRiemannOperator

/-- For weight functions `a b : M → ℝ` with `a + b = 1`, the pointwise combination
`a • D₀ + b • D₁` of two real Cauchy–Riemann operators is a real Cauchy–Riemann operator. -/
theorem smul_add_smul [∀ x, IsScalarTower ℝ ℂ (V x)]
    (hD₀ : IsRealCauchyRiemannOperator F j D₀) (hD₁ : IsRealCauchyRiemannOperator F j D₁)
    (a b : M → ℝ) (hab : ∀ x, a x + b x = 1) :
    IsRealCauchyRiemannOperator F j fun σ x ↦ a x • D₀ σ x + b x • D₁ σ x where
  isZeroOneForm σ x := isZeroOneForm_iff.2 fun v ↦ by
    simp only [add_apply, smul_apply,
      isZeroOneForm_iff.1 (hD₀.isZeroOneForm σ x) v, isZeroOneForm_iff.1 (hD₁.isZeroOneForm σ x) v,
      smul_neg, smul_add, neg_add]
    rw [smul_comm Complex.I (a x), smul_comm Complex.I (b x)]
  add hσ hσ' := by
    simp only [hD₀.add hσ hσ', hD₁.add hσ hσ', smul_add]
    abel
  leibniz {σ g x} hσ hg := by
    simp only [hD₀.leibniz hσ hg, hD₁.leibniz hσ hg, smul_add, smul_comm (g x)]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]

/-- For every function `t : M → ℝ`, the affine combination `t • D₀ + (1 - t) • D₁` of two real
Cauchy–Riemann operators is a real Cauchy–Riemann operator. This is the convention of
`IsCovariantDerivativeOn.affine_combination`. -/
theorem affineCombination [∀ x, IsScalarTower ℝ ℂ (V x)]
    (hD₀ : IsRealCauchyRiemannOperator F j D₀) (hD₁ : IsRealCauchyRiemannOperator F j D₁)
    (t : M → ℝ) :
    IsRealCauchyRiemannOperator F j fun σ ↦ t • D₀ σ + (1 - t) • D₁ σ :=
  hD₀.smul_add_smul hD₁ t (1 - t) fun x ↦ add_sub_cancel (t x) 1

/-- Every point `(1 - t) • D₀ + t • D₁` of the straight line between two real Cauchy–Riemann
operators is a real Cauchy–Riemann operator. -/
theorem lineMap [∀ x, IsScalarTower ℝ ℂ (V x)] (hD₀ : IsRealCauchyRiemannOperator F j D₀)
    (hD₁ : IsRealCauchyRiemannOperator F j D₁) (t : ℝ) :
    IsRealCauchyRiemannOperator F j fun σ x ↦ (1 - t) • D₀ σ x + t • D₁ σ x :=
  hD₀.smul_add_smul hD₁ (fun _ ↦ 1 - t) (fun _ ↦ t) fun _ ↦ sub_add_cancel 1 t

section Difference

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle 1 F V I]

/-- The combination `a • D₀ + b • D₁` with `a + b = 1` differs from `D₀` by `b` times the
difference of `D₁` and `D₀`. -/
theorem difference_smul_add_smul (hD₀ : IsRealCauchyRiemannOperator F j D₀)
    (hD₁ : IsRealCauchyRiemannOperator F j D₁) (a b : M → ℝ) (hab : ∀ x, a x + b x = 1) (x : M) :
    (hD₀.smul_add_smul hD₁ a b hab).difference hD₀ x = b x • hD₁.difference hD₀ x := by
  ext e : 1
  have hσ := mdifferentiableAt_extend I F e
  have k := (hD₀.smul_add_smul hD₁ a b hab).difference_apply hD₀ hσ
  have k' := hD₁.difference_apply hD₀ hσ
  simp only [extend_apply_self] at k k'
  rw [smul_apply, k, k', eq_sub_of_add_eq (hab x)]
  module

/-- The affine combination `t • D₀ + (1 - t) • D₁` differs from `D₀` by `1 - t` times the
difference of `D₁` and `D₀`. -/
theorem difference_affineCombination (hD₀ : IsRealCauchyRiemannOperator F j D₀)
    (hD₁ : IsRealCauchyRiemannOperator F j D₁) (t : M → ℝ) (x : M) :
    (hD₀.affineCombination hD₁ t).difference hD₀ x = (1 - t x) • hD₁.difference hD₀ x :=
  hD₀.difference_smul_add_smul hD₁ t (1 - t) (fun y ↦ add_sub_cancel (t y) 1) x

/-- The point `(1 - t) • D₀ + t • D₁` of the straight line differs from `D₀` by `t` times the
difference of `D₁` and `D₀`. -/
theorem difference_lineMap (hD₀ : IsRealCauchyRiemannOperator F j D₀)
    (hD₁ : IsRealCauchyRiemannOperator F j D₁) (t : ℝ) (x : M) :
    (hD₀.lineMap hD₁ t).difference hD₀ x = t • hD₁.difference hD₀ x :=
  hD₀.difference_smul_add_smul hD₁ (fun _ ↦ 1 - t) (fun _ ↦ t) (fun _ ↦ sub_add_cancel 1 t) x

end Difference

end IsRealCauchyRiemannOperator

end LineMap

end TauCeti
