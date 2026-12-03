/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.LinearAlgebra.Eigenspace.Trace

/-!
# The graded index of the graded tensor sum

Let `S = b.diagonalPMap λ` and `T = c.diagonalPMap μ` be self-adjoint operators on Hilbert spaces
`E` and `F`, diagonal in Hilbert bases `b` and `c` with real eigenvalues, and let `Γ` and `Γ'` be
gradings of `E` and `F` (self-adjoint involutions) anticommuting with `S` and `T`, in the sense
that `Γ` only connects `b i` to basis vectors `b k` with `λ k = -λ i`, and similarly for `Γ'`.
The graded tensor sum `D = S ⊗ 1 + Γ ⊗ T` (`HilbertBasis.gradedTensorSum`) is then odd for the
total grading `Γ ⊗ Γ'` of `E ⊗̂ F`: if `D u = w` then `D ((Γ ⊗ Γ') u) = -(Γ ⊗ Γ') w`
(`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`). So `D` exchanges the even and odd
parts of `E ⊗̂ F`, and the even and odd parts of `ker D` are the kernels of its even-to-odd block
`D⁺` and of its odd-to-even block, the adjoint of `D⁺`; this file does not construct `D⁺` as an
operator, and counts these parts directly.

This file proves that the *graded dimension* `dim (ker D)₊ - dim (ker D)₋` of the kernel is
multiplicative:

`dim (ker D)₊ - dim (ker D)₋ = (dim (ker S)₊ - dim (ker S)₋) * (dim (ker T)₊ - dim (ker T)₋)`

when `ker S` and `ker T` are finite-dimensional
(`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`). The graded dimension of a
finite-dimensional space invariant under an involution is the trace of the involution on it
(`Module.End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one`),
the supertrace of the identity. The kernel of `D` is the span of the `b i ⊗ c j` with `λ i = 0`
and `μ j = 0` (`HilbertBasis.ker_gradedTensorSum_eq_ker_diagonalPMap`), so the trace of
`Γ ⊗ Γ'` on it is `∑ ⟪b i, Γ (b i)⟫ ⟪c j, Γ' (c j)⟫`, the product of the traces of `Γ` on `ker S`
and of `Γ'` on `ker T` (`HilbertBasis.trace_restrict_ker_diagonalPMap`).

For the Hermitian dilations `S = [[0, A†], [A, 0]]` and `T = [[0, B†], [B, 0]]` of closed densely
defined operators `A : V₀ → V₁` and `B : W₀ → W₁`, graded by `Γ = 1 ⊕ -1`, the even and odd parts
of `ker S = ker A × ker A†` are `ker A` and `ker A†`
(`LinearPMap.finrank_ker_hermitianDilation_inf_eigenspace_one`). Every Hilbert basis of
eigenvectors of `S` satisfies the hypothesis on `Γ`, since `S` is odd for `Γ`
(`LinearPMap.withLpProdMap_id_neg_mem_graph_hermitianDilation`). This gives the product formula of
Atiyah and Singer at the level of kernels
(`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation`):

`dim (ker D)₊ - dim (ker D)₋ = (dim ker A - dim ker A†) * (dim ker B - dim ker B†)`,

where the right-hand side is `index A * index B` when `A` and `B` have closed range, since then
`ker A† = (range A)ᗮ` is the cokernel of `A` (`LinearPMap.orthogonal_range_eq_ker_adjoint`).

## Main results

* `HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`: `D` anticommutes with `Γ ⊗ Γ'`;
  `HilbertBasis.mapLCompletion_mem_ker_gradedTensorSum`: so `Γ ⊗ Γ'` preserves `ker D`.
* `HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`: the graded dimension of `ker D`
  is the product of those of `ker S` and `ker T`.
* `HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation`: for Hermitian
  dilations it is `(dim ker A - dim ker A†) * (dim ker B - dim ker B†)`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530, for the graded product `D_P ⊗ 1 + Γ ⊗ D_Q` and the kernel and cokernel of its
  even-to-odd block.
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap Module
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[𝕜] E} {Γ' : F →L[𝕜] F}

/-! ### The total grading -/

/-- If `Γ` and `Γ'` only connect basis vectors with opposite eigenvalues, then so does `Γ ⊗ Γ'` in
the product basis, in each factor. -/
private theorem eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {p q : ι × κ}
    (h : ⟪b.tensorProduct c p, mapLCompletion Γ Γ' (b.tensorProduct c q)⟫_𝕜 ≠ 0) :
    lam p.1 = -lam q.1 ∧ mu p.2 = -mu q.2 := by
  rw [inner_tensorProduct_mapLCompletion_tensorProduct] at h
  exact ⟨hΓb _ _ (left_ne_zero_of_mul h), hΓ'c _ _ (right_ne_zero_of_mul h)⟩

/-- **The graded tensor sum is odd.** If `Γ` and `Γ'` only connect basis vectors with opposite
eigenvalues, as gradings anticommuting with `S` and `T` do, then `D = S ⊗ 1 + Γ ⊗ T` anticommutes
with the total grading `Γ ⊗ Γ'`: if `D u = w` then `D ((Γ ⊗ Γ') u) = -(Γ ⊗ Γ') w`. -/
theorem mapLCompletion_mem_graph_gradedTensorSum
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {u w : Completion (E ⊗[𝕜] F)}
    (h : (u, w) ∈ (b.gradedTensorSum c lam mu Γ).graph) :
    (mapLCompletion Γ Γ' u, -mapLCompletion Γ Γ' w) ∈ (b.gradedTensorSum c lam mu Γ).graph := by
  have hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain := mem_domain_of_mem_graph h
  -- `w = a + (Γ ⊗ 1) β` with `a = (S ⊗ 1) u` and `β = (1 ⊗ T) u`.
  have ha := LinearPMap.mem_graph _
    (⟨u, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain hu⟩ :
      ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).domain)
  have hβ := LinearPMap.mem_graph _
    (⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain hu⟩ :
      ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).domain)
  have hw : w = _ :=
    ((LinearPMap.image_iff hu).2 h).trans (b.gradedTensorSum_apply c lam mu Γ ⟨u, hu⟩)
  -- `Γ ⊗ Γ'` anticommutes with `S ⊗ 1` and with `1 ⊗ T`, and commutes with `Γ ⊗ 1`.
  have hGa := (b.tensorProduct c).map_neg_mem_graph_diagonalPMap (mapLCompletion Γ Γ')
    (e := fun p ↦ lam p.1)
    (fun _ _ hpq ↦ (eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero hΓb hΓ'c hpq).1) ha
  have hGβ := (b.tensorProduct c).map_neg_mem_graph_diagonalPMap (mapLCompletion Γ Γ')
    (e := fun p ↦ mu p.2)
    (fun _ _ hpq ↦ (eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero hΓb hΓ'c hpq).2) hβ
  -- `Γ ⊗ Γ'` commutes with `Γ ⊗ 1`: both products are `Γ² ⊗ Γ'`.
  have hcomm : mapLCompletion Γ Γ' ∘L Γ.rTensorCompletion F =
      Γ.rTensorCompletion F ∘L mapLCompletion Γ Γ' := by
    rw [ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion, ← mapLCompletion_comp,
      ← mapLCompletion_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  convert b.mem_graph_gradedTensorSum c lam mu Γ hGa hGβ using 2
  rw [hw, _root_.map_add, ← ContinuousLinearMap.comp_apply, hcomm,
    ContinuousLinearMap.comp_apply, _root_.map_neg, neg_add]

/-- **The total grading preserves the kernel** of the graded tensor sum `D = S ⊗ 1 + Γ ⊗ T`, which
splits into its even and odd parts. -/
theorem mapLCompletion_mem_ker_gradedTensorSum
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {u : Completion (E ⊗[𝕜] F)}
    (hu : u ∈ (b.gradedTensorSum c lam mu Γ).ker) :
    mapLCompletion Γ Γ' u ∈ (b.gradedTensorSum c lam mu Γ).ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph] at hu ⊢
  simpa using mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c hu

/-- A grading `Γ` that only connects basis vectors with opposite eigenvalues preserves the kernel
of `S = b.diagonalPMap λ`. -/
private theorem apply_mem_ker_diagonalPMap_of_eq_neg
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) {x : E}
    (hx : x ∈ (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker) :
    Γ x ∈ (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker :=
  apply_mem_ker_diagonalPMap Γ (fun i j h hj ↦ by
    rw [RCLike.ofReal_eq_zero] at hj ⊢
    rw [hΓb j i h, hj, neg_zero]) hx

/-! ### The graded dimension of the kernel -/

variable [CompleteSpace E]

/-- **The graded dimension of the kernel of the graded tensor sum is multiplicative.** Let
`Γ` and `Γ'` be involutions of `E` and `F`, `Γ` self-adjoint, each only connecting basis vectors
with opposite eigenvalues, and let `ker S` and `ker T` be finite-dimensional. Then the kernel of
`D = S ⊗ 1 + Γ ⊗ T` splits into the `±1`-eigenspaces of `Γ ⊗ Γ'`, and

`dim (ker D)₊ - dim (ker D)₋ = (dim (ker S)₊ - dim (ker S)₋) * (dim (ker T)₊ - dim (ker T)₋)`,

where `(·)₊` and `(·)₋` are the `±1`-eigenspaces of the respective gradings. -/
theorem finrank_ker_gradedTensorSum_inf_eigenspace_sub (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) (hΓ'2 : Γ' * Γ' = 1)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
    [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
    [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker] :
    (finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
        End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) 1) : ℤ) -
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (-1)) =
      ((finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
          End.eigenspace (Γ : End 𝕜 E) 1) : ℤ) -
          finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
            End.eigenspace (Γ : End 𝕜 E) (-1))) *
        ((finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
          End.eigenspace (Γ' : End 𝕜 F) 1) : ℤ) -
          finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
            End.eigenspace (Γ' : End 𝕜 F) (-1))) := by
  set d := b.tensorProduct c
  set G := mapLCompletion Γ Γ'
  -- The finite sets of indices of the zero eigenvalues of `S`, `T` and `D² = S² ⊗ 1 + 1 ⊗ T²`.
  set s := (b.finite_setOf_eq_zero_of_finiteDimensional_ker fun i ↦ (lam i : 𝕜)).toFinset
  set t := (c.finite_setOf_eq_zero_of_finiteDimensional_ker fun j ↦ (mu j : 𝕜)).toFinset
  have hs (i : ι) : i ∈ s ↔ (lam i : 𝕜) = 0 := by simp [s]
  have ht (j : κ) : j ∈ t ↔ (mu j : 𝕜) = 0 := by simp [t]
  have hst (p : ι × κ) :
      p ∈ s ×ˢ t ↔ ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜) = 0 := by
    rw [Finset.mem_product, hs, ht, ← RCLike.ofReal_add, RCLike.ofReal_eq_zero,
      RCLike.ofReal_eq_zero, RCLike.ofReal_eq_zero,
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff]
  have hker := ker_gradedTensorSum_eq_ker_diagonalPMap hΓ hΓ2 hΓb (c := c) (mu := mu)
  have hD (u) (hu : u ∈ (d.diagonalPMap fun p ↦
      ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).ker) :
      G u ∈ (d.diagonalPMap fun p ↦ ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).ker := by
    rw [← hker] at hu ⊢
    exact mapLCompletion_mem_ker_gradedTensorSum hΓb hΓ'c hu
  have hset : {p : ι × κ | ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜) = 0} =
      ↑(s ×ˢ t) := Set.ext fun p ↦ by simp only [Set.mem_ofPred_eq, Finset.mem_coe, hst]
  have : FiniteDimensional 𝕜 (d.diagonalPMap fun p ↦
      ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).ker := by
    rw [ker_diagonalPMap_eq_span _ _ (hset ▸ (s ×ˢ t).finite_toSet), hset]
    exact FiniteDimensional.span_of_finite 𝕜 ((s ×ˢ t).finite_toSet.image _)
  have hGG : G * G = 1 := by
    rw [← mapLCompletion_mul, hΓ2, hΓ'2]
    exact mapLCompletion_id
  -- Both sides are traces of the gradings on the kernels.
  apply Int.cast_injective (α := 𝕜)
  push_cast
  rw [hker,
    ← End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one
      two_ne_zero (fun u ↦ by simpa using ContinuousLinearMap.ext_iff.1 hGG u) hD,
    ← End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one
      two_ne_zero (fun x ↦ by simpa using ContinuousLinearMap.ext_iff.1 hΓ2 x)
      fun _ ↦ apply_mem_ker_diagonalPMap_of_eq_neg hΓb,
    ← End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one
      two_ne_zero (fun y ↦ by simpa using ContinuousLinearMap.ext_iff.1 hΓ'2 y)
      fun _ ↦ apply_mem_ker_diagonalPMap_of_eq_neg hΓ'c,
    trace_restrict_ker_diagonalPMap hst, trace_restrict_ker_diagonalPMap hs,
    trace_restrict_ker_diagonalPMap ht, Finset.sum_mul_sum, Finset.sum_product]
  -- The diagonal coefficients of `Γ ⊗ Γ'` are the products of those of `Γ` and `Γ'`.
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    inner_tensorProduct_mapLCompletion_tensorProduct b c b c Γ Γ' (i, j) (i, j)

/-! ### Hermitian dilations -/

section HermitianDilation

variable {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {A : V₀ →ₗ.[𝕜] V₁} {B : W₀ →ₗ.[𝕜] W₁}

omit [CompleteSpace V₁] in
/-- In a Hilbert basis of eigenvectors of the Hermitian dilation `D_A` of a densely defined
operator, the grading `Γ = 1 ⊕ -1` only connects basis vectors with opposite eigenvalues: `Γ`
maps eigenvectors for `λ` to eigenvectors for `-λ`, since `D_A` anticommutes with it, and
eigenvectors of the symmetric operator `D_A` for different eigenvalues are orthogonal. -/
private theorem eq_neg_of_inner_withLpProdMap_id_neg_ne_zero (hA : Dense (A.domain : Set V₀))
    {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))}
    (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
      A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i) (i k : ι)
    (h : ⟪b k, (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁)
      (b i)⟫_𝕜 ≠ 0) :
    lam k = -lam i := by
  set Γ := (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁)
  obtain ⟨hi, hbi⟩ := hb i
  obtain ⟨hk, hbk⟩ := hb k
  have hΓ := withLpProdMap_id_neg_mem_graph_hermitianDilation
    ((image_iff hi).1 hbi.symm)
  have hΓi : Γ (b i) ∈ A.hermitianDilation.domain := mem_domain_of_mem_graph hΓ
  have hΓbi : A.hermitianDilation ⟨Γ (b i), hΓi⟩ = ((-lam i : ℝ) : 𝕜) • Γ (b i) := by
    rw [← (image_iff hΓi).2 hΓ, _root_.map_smul, RCLike.ofReal_neg, _root_.neg_smul]
  by_contra hne
  exact h ((isFormalAdjoint_hermitianDilation hA).inner_eq_zero_of_apply_eq_smul
    (x := ⟨b k, hk⟩) (y := ⟨Γ (b i), hΓi⟩) hbk hΓbi
    (fun heq ↦ hne (RCLike.ofReal_injective heq)))

/-- **The product formula for the graded tensor sum of two Hermitian dilations.** Let `A` and `B`
be closed densely defined operators whose Hermitian dilations `D_A = [[0, A†], [A, 0]]` and
`D_B` have finite-dimensional kernels and Hilbert bases `b` and `c` of eigenvectors with real
eigenvalues `λ` and `μ`. Grade `V₀ ⊕ V₁` and `W₀ ⊕ W₁` by `Γ = 1 ⊕ -1`. Then the kernel of the
graded tensor sum `D = D_A ⊗ 1 + Γ ⊗ D_B` satisfies

`dim (ker D)₊ - dim (ker D)₋ = (dim ker A - dim ker A†) * (dim ker B - dim ker B†)`,

for the `±1`-eigenspaces of the total grading `Γ ⊗ Γ`. When `A` and `B` have closed range the
right-hand side is the product of their indices. -/
theorem finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation
    (hA : A.IsClosed) (hAd : Dense (A.domain : Set V₀)) (hB : B.IsClosed)
    (hBd : Dense (B.domain : Set W₀)) {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))}
    {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
    (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
      A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
      B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker] :
    (finrank 𝕜 ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) 1) : ℤ) -
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) (-1)) =
      ((finrank 𝕜 A.ker : ℤ) - finrank 𝕜 A†.ker) * ((finrank 𝕜 B.ker : ℤ) - finrank 𝕜 B†.ker) := by
  -- The dilations are the diagonal operators of their eigenvalues.
  have hSA := (isSelfAdjoint_hermitianDilation hA hAd).eq_diagonalPMap hb
  have hSB := (isSelfAdjoint_hermitianDilation hB hBd).eq_diagonalPMap hc
  have : FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker := hSA ▸ inferInstance
  have : FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker := hSB ▸ inferInstance
  -- The grading `1 ⊕ -1` is a self-adjoint involution.
  have hΓ : IsSelfAdjoint
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁)) :=
    (ContinuousLinearMap.isSelfAdjoint_withLpProdMap_iff _ _).2
      ⟨IsSelfAdjoint.one _, (IsSelfAdjoint.one _).neg⟩
  have hΓ2 : (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁) *
      (ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁) = 1 :=
    ContinuousLinearMap.ext fun u ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  have hΓ'2 : (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁) *
      (ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁) = 1 :=
    ContinuousLinearMap.ext fun u ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  rw [finrank_ker_gradedTensorSum_inf_eigenspace_sub hΓ hΓ2
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb) hΓ'2
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc), ← hSA,
    ← hSB, finrank_ker_hermitianDilation_inf_eigenspace_one,
    finrank_ker_hermitianDilation_inf_eigenspace_neg_one,
    finrank_ker_hermitianDilation_inf_eigenspace_one,
    finrank_ker_hermitianDilation_inf_eigenspace_neg_one]

end HermitianDilation

end HilbertBasis
