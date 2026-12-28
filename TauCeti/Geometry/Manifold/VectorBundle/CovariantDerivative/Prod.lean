/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The direct sum of two connections

Let `V₁` and `V₂` be vector bundles over `M` with connections `∇¹` and `∇²`. Their direct sum
`V₁ ⊕ V₂ = V₁ ×ᵇ V₂` carries the **direct-sum connection** `∇¹ ⊕ ∇²`
(`CovariantDerivative.prod`), which differentiates the two components of a section separately:

`(∇¹ ⊕ ∇²)_v (σ₁, σ₂) = (∇¹_v σ₁, ∇²_v σ₂)`.

It is a connection because a section of the direct sum is differentiable exactly when both of its
components are (`Bundle.mdifferentiableAt_section_prod_iff`). The connection axioms are proved
first for covariant derivatives on a set `s` (`IsCovariantDerivativeOn.prod`), as Mathlib does for
its constructions of connections.

* **Curvature.** The curvature of the direct sum is the direct sum of the curvatures,
  `R^{∇¹ ⊕ ∇²}(X, Y) (σ₁, σ₂) = (R^{∇¹}(X, Y) σ₁, R^{∇²}(X, Y) σ₂)`
  (`CovariantDerivative.curvatureOperator_prod_apply`), and pointwise for the curvature tensor
  (`CovariantDerivative.curvatureTensor_prod_apply`).
* **Smoothness.** The direct sum of smooth connections is smooth
  (`CovariantDerivative.contMDiffCovariantDerivative_prod`).
* **Gradings.** The direct-sum connection commutes with the grading `(σ₁, σ₂) ↦ (σ₁, -σ₂)` of
  `V₁ ⊕ V₂` (`CovariantDerivative.prod_apply_neg_snd`): it preserves the summands.
* **Odd Clifford multiplications.** Let `c` be a multiplication of `V₁ ⊕ V₂` by the vectors of a
  bundle `W` that exchanges the summands, `c(w) (s₁, s₂) = (c₁(w) s₂, c₂(w) s₁)` with
  `c₁(w) : V₂ → V₁` and `c₂(w) : V₁ → V₂`. If both pieces satisfy the Leibniz rule for a connection
  `∇ᵂ` on `W`, `∇¹_v (c₁(Y) s) = c₁(∇ᵂ_v Y) s + c₁(Y) ∇²_v s` and symmetrically, then `∇¹ ⊕ ∇²` is
  Clifford compatible with `c` (`CovariantDerivative.isCliffordCompatibleAt_prod`, with the global
  form `CovariantDerivative.isCliffordCompatible_prod`). This is the situation of the spinor bundle
  `W = W⁺ ⊕ W⁻` of an even-dimensional manifold, on which Clifford multiplication by a vector
  exchanges the half-spinor bundles. When `c₁` and `c₂` are smooth, the curvature of such a
  compatible `∇¹ ⊕ ∇²` is a derivation of `c`,
  `R(u, v) (c(w) e) = c(Rᵂ(u, v) w) e + c(w) R(u, v) e`
  (`CovariantDerivative.IsCliffordCompatible.curvatureTensor_prod_leibniz`).

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles and their gradings).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul 𝕜 (V₁ x)] [FiberBundle F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul 𝕜 (V₂ x)] [FiberBundle F₂ V₂]

/-- **The direct sum of covariant derivatives on a set** `s` is a covariant derivative on `s`: the
operator `σ ↦ (∇¹ σ₁, ∇² σ₂)` on sections of `V₁ ×ᵇ V₂` is additive and satisfies the Leibniz rule
at the points of `s`, because a section of the direct sum is differentiable exactly when both of
its components are. -/
theorem IsCovariantDerivativeOn.prod
    {cov₁ : (Π x : M, V₁ x) → Π x : M, TangentSpace I x →L[𝕜] V₁ x}
    {cov₂ : (Π x : M, V₂ x) → Π x : M, TangentSpace I x →L[𝕜] V₂ x} {s : Set M}
    (h₁ : IsCovariantDerivativeOn F₁ cov₁ s) (h₂ : IsCovariantDerivativeOn F₂ cov₂ s) :
    IsCovariantDerivativeOn (F₁ × F₂)
      (fun σ x ↦ (cov₁ (fun y ↦ (σ y).1) x).prod (cov₂ (fun y ↦ (σ y).2) x)) s where
  add {σ σ' _} hσ hσ' hx := by
    rw [Bundle.mdifferentiableAt_section_prod_iff] at hσ hσ'
    have e₁ := h₁.add hσ.1 hσ'.1 hx
    have e₂ := h₂.add hσ.2 hσ'.2 hx
    rw [Pi.add_def] at e₁ e₂
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, e₁, e₂]
    ext v <;> simp
  leibniz {σ g x} hσ hg hx := by
    rw [Bundle.mdifferentiableAt_section_prod_iff] at hσ
    have e₁ := h₁.leibniz hσ.1 hg hx
    have e₂ := h₂.leibniz hσ.2 hg hx
    rw [Pi.smul_def'] at e₁ e₂
    simp only [Pi.smul_apply', Prod.smul_fst, Prod.smul_snd, e₁, e₂]
    ext v <;> simp

namespace CovariantDerivative

variable (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)

/-- The **direct-sum connection** `∇¹ ⊕ ∇²` on `V₁ ×ᵇ V₂`, which differentiates the two
components of a section separately: `(∇¹ ⊕ ∇²)_v σ = (∇¹_v σ₁, ∇²_v σ₂)`
(`CovariantDerivative.prod_apply`). -/
def prod : CovariantDerivative I (F₁ × F₂) (V₁ ×ᵇ V₂) where
  toFun σ x := (cov₁ (fun y ↦ (σ y).1) x).prod (cov₂ (fun y ↦ (σ y).2) x)
  isCovariantDerivativeOnUniv :=
    cov₁.isCovariantDerivativeOnUniv.prod cov₂.isCovariantDerivativeOnUniv

/-- **The direct-sum connection in components**: `(∇¹ ⊕ ∇²)_v σ = (∇¹_v σ₁, ∇²_v σ₂)`. -/
@[simp]
theorem prod_apply (σ : Π x, V₁ x × V₂ x) (x : M) (v : TangentSpace I x) :
    cov₁.prod cov₂ σ x v = (cov₁ (fun y ↦ (σ y).1) x v, cov₂ (fun y ↦ (σ y).2) x v) :=
  (rfl)

/-- **The direct-sum connection preserves the summands.** It commutes with the grading
`(σ₁, σ₂) ↦ (σ₁, -σ₂)` of `V₁ ⊕ V₂` on sections whose second component is differentiable at the
base point. -/
theorem prod_apply_neg_snd {σ : Π x, V₁ x × V₂ x} {x : M}
    (hσ : MDiffAt (T% (fun y ↦ (σ y).2)) x) (v : TangentSpace I x) :
    cov₁.prod cov₂ (fun y ↦ ((σ y).1, -(σ y).2)) x v =
      ((cov₁.prod cov₂ σ x v).1, -(cov₁.prod cov₂ σ x v).2) := by
  have h := DFunLike.congr_fun (cov₂.isCovariantDerivativeOnUniv.neg hσ) v
  simp only [prod_apply]
  exact Prod.ext rfl h

/-- **The curvature of a direct sum** is the direct sum of the curvatures:
`R^{∇¹ ⊕ ∇²}(X, Y) σ = (R^{∇¹}(X, Y) σ₁, R^{∇²}(X, Y) σ₂)`. -/
theorem curvatureOperator_prod_apply (X Y : Π x : M, TangentSpace I x) (σ : Π x, V₁ x × V₂ x)
    (x : M) :
    (cov₁.prod cov₂).curvatureOperator X Y σ x =
      (cov₁.curvatureOperator X Y (fun y ↦ (σ y).1) x,
        cov₂.curvatureOperator X Y (fun y ↦ (σ y).2) x) := by
  simp only [curvatureOperator_apply, prod_apply, Prod.mk_sub_mk]

section Clifford

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W]
  {cov₁ cov₂} {covW : CovariantDerivative I G W}

/-- **The direct sum of connections is compatible with an odd Clifford multiplication.** Let
`c(w) (s₁, s₂) = (c₁(w) s₂, c₂(w) s₁)` be a multiplication of `V₁ ⊕ V₂` by the vectors of `W` that
exchanges the summands. If `c₁` and `c₂` satisfy the Leibniz rules
`∇¹_v (c₁(Y) s) = c₁(∇ᵂ_v Y) s + c₁(Y) ∇²_v s` and `∇²_v (c₂(Y) s) = c₂(∇ᵂ_v Y) s + c₂(Y) ∇¹_v s`
at `x`, then `∇¹ ⊕ ∇²` is Clifford compatible with `c` and `∇ᵂ` at `x`. -/
theorem isCliffordCompatibleAt_prod {c : Π x, W x →L[𝕜] V₁ x × V₂ x →L[𝕜] V₁ x × V₂ x}
    {c₁ : Π x, W x →L[𝕜] V₂ x →L[𝕜] V₁ x} {c₂ : Π x, W x →L[𝕜] V₁ x →L[𝕜] V₂ x}
    (hc : ∀ x w s, c x w s = (c₁ x w s.2, c₂ x w s.1)) {x : M}
    (h₁ : ∀ ⦃Y : Π y, W y⦄ ⦃s : Π y, V₂ y⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x,
        cov₁ (fun y ↦ c₁ y (Y y) (s y)) x v = c₁ x (covW Y x v) (s x) + c₁ x (Y x) (cov₂ s x v))
    (h₂ : ∀ ⦃Y : Π y, W y⦄ ⦃s : Π y, V₁ y⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x,
        cov₂ (fun y ↦ c₂ y (Y y) (s y)) x v = c₂ x (covW Y x v) (s x) + c₂ x (Y x) (cov₁ s x v)) :
    (cov₁.prod cov₂).IsCliffordCompatibleAt covW c x := by
  refine (isCliffordCompatibleAt_iff _ _ _).2 fun Y s hY hs v ↦ ?_
  rw [Bundle.mdifferentiableAt_section_prod_iff] at hs
  have hcs : (fun y ↦ c y (Y y) (s y)) = fun y ↦ (c₁ y (Y y) (s y).2, c₂ y (Y y) (s y).1) :=
    funext fun y ↦ hc y (Y y) (s y)
  rw [hcs, prod_apply, hc, hc, prod_apply, h₁ hY hs.2 v, h₂ hY hs.1 v, Prod.mk_add_mk]

/-- **The direct sum of connections is compatible with an odd Clifford multiplication**, at every
point: if `c(w) (s₁, s₂) = (c₁(w) s₂, c₂(w) s₁)` and the two pieces `c₁ : W → Hom (V₂, V₁)` and
`c₂ : W → Hom (V₁, V₂)` satisfy the Leibniz rules for `∇ᵂ`, `∇¹` and `∇²` everywhere, then
`∇¹ ⊕ ∇²` is Clifford compatible with `c` and `∇ᵂ`. -/
theorem isCliffordCompatible_prod {c : Π x, W x →L[𝕜] V₁ x × V₂ x →L[𝕜] V₁ x × V₂ x}
    {c₁ : Π x, W x →L[𝕜] V₂ x →L[𝕜] V₁ x} {c₂ : Π x, W x →L[𝕜] V₁ x →L[𝕜] V₂ x}
    (hc : ∀ x w s, c x w s = (c₁ x w s.2, c₂ x w s.1))
    (h₁ : ∀ ⦃Y : Π y, W y⦄ ⦃s : Π y, V₂ y⦄ ⦃x : M⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x,
        cov₁ (fun y ↦ c₁ y (Y y) (s y)) x v = c₁ x (covW Y x v) (s x) + c₁ x (Y x) (cov₂ s x v))
    (h₂ : ∀ ⦃Y : Π y, W y⦄ ⦃s : Π y, V₁ y⦄ ⦃x : M⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x,
        cov₂ (fun y ↦ c₂ y (Y y) (s y)) x v = c₂ x (covW Y x v) (s x) + c₂ x (Y x) (cov₁ s x v)) :
    (cov₁.prod cov₂).IsCliffordCompatible covW c :=
  (isCliffordCompatible_iff _ _ _).2 fun _ ↦
    isCliffordCompatibleAt_prod hc (fun _ _ hY hs ↦ h₁ hY hs) fun _ _ hY hs ↦ h₂ hY hs

end Clifford

end CovariantDerivative

end

/-! ### Smoothness and the curvature tensor -/

noncomputable section

open FiberBundle

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [IsManifold I ∞ M]
  (cov₁ : _root_.CovariantDerivative I F₁ V₁) (cov₂ : _root_.CovariantDerivative I F₂ V₂)
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- **The direct sum of smooth connections is smooth.** -/
instance contMDiffCovariantDerivative_prod [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I] :
    ContMDiffCovariantDerivative (cov₁.prod cov₂) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have hσ' := fun y ↦ Bundle.contMDiffAt_section_prod_iff.1 (hσ y)
    refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX x ↦
      Bundle.contMDiffAt_section_prod_iff.2 ⟨?_, ?_⟩
    · simpa only [prod_apply] using cov₁.contMDiff_apply hX (fun y ↦ (hσ' y).1) x
    · simpa only [prod_apply] using cov₂.contMDiff_apply hX (fun y ↦ (hσ' y).2) x

section Curvature

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]

/-- **The curvature tensor of a direct sum** is the direct sum of the curvature tensors:
`R(u, v) (w₁, w₂) = (R¹(u, v) w₁, R²(u, v) w₂)`. -/
@[simp]
theorem curvatureTensor_prod_apply (x : M) (u v : TangentSpace I x) (w : V₁ x × V₂ x) :
    (cov₁.prod cov₂).curvatureTensor x u v w =
      (cov₁.curvatureTensor x u v w.1, cov₂.curvatureTensor x u v w.2) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq (V := V₁ ×ᵇ V₂) I (F₁ × F₂) ∞ w
  have hσ' := fun y ↦ Bundle.contMDiffAt_section_prod_iff.1 (hσ y)
  rw [curvatureTensor_apply _ x hX hY hσ, curvatureOperator_prod_apply,
    curvatureTensor_apply cov₁ x hX hY fun y ↦ (hσ' y).1,
    curvatureTensor_apply cov₂ x hX hY fun y ↦ (hσ' y).2]

section Clifford

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  {covW : _root_.CovariantDerivative I G W} [ContMDiffCovariantDerivative covW ∞]
  {c : Π x, W x →L[ℝ] V₁ x × V₂ x →L[ℝ] V₁ x × V₂ x}
  {c₁ : Π x, W x →L[ℝ] V₂ x →L[ℝ] V₁ x} {c₂ : Π x, W x →L[ℝ] V₁ x →L[ℝ] V₂ x}
  {cov₁ cov₂}

/-- **Curvature compatibility of a direct sum with an odd Clifford multiplication.** Let
`c(w) (s₁, s₂) = (c₁(w) s₂, c₂(w) s₁)` with `c₁` and `c₂` smooth. If `∇¹ ⊕ ∇²` is Clifford
compatible with `c` and `∇ᵂ`, then its curvature acts on `c` as a derivation:
`R(u, v) (c(w) e) = c(Rᵂ(u, v) w) e + c(w) R(u, v) e`. This is
`CovariantDerivative.IsCliffordCompatible.curvatureTensor_leibniz`, with the smoothness of `c` read
on its two pieces. -/
theorem IsCliffordCompatible.curvatureTensor_prod_leibniz
    (h : (cov₁.prod cov₂).IsCliffordCompatible covW c)
    (hc : ∀ x w s, c x w s = (c₁ x w s.2, c₂ x w s.1))
    (hc₁ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F₂ →L[ℝ] F₁)) ∞ (fun y ↦ TotalSpace.mk'
      (G →L[ℝ] F₂ →L[ℝ] F₁) (E := fun z ↦ W z →L[ℝ] V₂ z →L[ℝ] V₁ z) y (c₁ y)))
    (hc₂ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F₁ →L[ℝ] F₂)) ∞ (fun y ↦ TotalSpace.mk'
      (G →L[ℝ] F₁ →L[ℝ] F₂) (E := fun z ↦ W z →L[ℝ] V₁ z →L[ℝ] V₂ z) y (c₂ y)))
    (x : M) (u v : TangentSpace I x) (w : W x) (e : V₁ x × V₂ x) :
    (cov₁.prod cov₂).curvatureTensor x u v (c x w e) =
      c x (covW.curvatureTensor x u v w) e +
        c x w ((cov₁.prod cov₂).curvatureTensor x u v e) := by
  refine h.curvatureTensor_leibniz (V := V₁ ×ᵇ V₂) ?_ x u v w e
  -- Smoothness is tested on smooth sections.
  exact (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Y hY ↦
    (TauCeti.Manifold.contMDiff_hom_iff (V := V₁ ×ᵇ V₂) (W := V₁ ×ᵇ V₂) _).2 fun s hs ↦
      contMDiff_apply_apply_of_eq_prod hc hc₁ hc₂ hY hs

end Clifford

end Curvature

end CovariantDerivative
