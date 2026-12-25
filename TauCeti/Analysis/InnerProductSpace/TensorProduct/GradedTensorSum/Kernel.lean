/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Index
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.LinearAlgebra.Eigenspace.Trace
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The even and odd parts of the kernel of the graded tensor sum

Let `S = b.diagonalPMap λ` and `T = c.diagonalPMap μ` be self-adjoint operators on Hilbert spaces
`E` and `F`, diagonal in Hilbert bases `b` and `c` with real eigenvalues and finite-dimensional
kernels, and let `Γ` and `Γ'` be gradings of `E` and `F` anticommuting with `S` and `T`. The
kernel of the graded tensor sum `D = S ⊗ 1 + Γ ⊗ T` (`HilbertBasis.gradedTensorSum`) is
`ker S ⊗ ker T`, and its parts that are even and odd for the total grading `Γ ⊗ Γ'` are

`(ker D)₊ ≅ ((ker S)₊ ⊗ (ker T)₊) × ((ker S)₋ ⊗ (ker T)₋)`,
`(ker D)₋ ≅ ((ker S)₋ ⊗ (ker T)₊) × ((ker S)₊ ⊗ (ker T)₋)`

(`HilbertBasis.gradedTensorSumKerEvenEquiv`, `HilbertBasis.gradedTensorSumKerOddEquiv`), through
the inclusions `x ⊗ y ↦ x ⊗ₜ y` of pure tensors of kernel vectors. Here `(·)₊` and `(·)₋` are the
`±1`-eigenspaces of the respective gradings.

For the Hermitian dilations `S = D_A = [[0, A†], [A, 0]]` and `T = D_B` of closed densely defined
operators `A : V₀ → V₁` and `B : W₀ → W₁`, graded by `Γ = 1 ⊕ -1`, the even and odd parts of
`ker D_A` are `ker A` and `ker A†` (`LinearPMap.kerHermitianDilationEvenEquiv`). So

`(ker D)₊ ≅ (ker A ⊗ ker B) × (ker A† ⊗ ker B†)`,
`(ker D)₋ ≅ (ker A† ⊗ ker B) × (ker A ⊗ ker B†)`

(`HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation`,
`HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation`). The graded tensor sum `D` is odd for
`Γ ⊗ Γ` (`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`) and self-adjoint, so `(ker D)₊` is
the kernel of its even-to-odd block `D⁺` and `(ker D)₋` that of the adjoint of `D⁺`, the cokernel
of `D⁺` when its range is closed. With `coker A ≅ ker A†` these are the identifications of Atiyah
and Singer

`ker D⁺ ≅ (ker A ⊗ ker B) ⊕ (coker A ⊗ coker B)`,
`coker D⁺ ≅ (coker A ⊗ ker B) ⊕ (ker A ⊗ coker B)`,

whose difference of dimensions is `index A · index B`
(`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation`). The maps are
built from inclusions of kernels only, so any operators commuting with `A`, `A†`, `B` and `B†`,
such as group actions, act compatibly on both sides.

The proof compares dimensions. The four inclusions land in `ker D` (`ker D` is `ker S ⊗ ker T`),
the even pair in `(ker D)₊` and the odd pair in `(ker D)₋`. Each pair is injective, since `Γ ⊗ 1`
acts by `1` on the first summand and by `-1` on the second. Since `ker S`, `ker T` and `ker D` split
into their even and odd parts, the dimensions of the four sources add up to
`dim ker S · dim ker T = dim ker D = dim (ker D)₊ + dim (ker D)₋`, so both injections are onto.

## Main results

* `HilbertBasis.coe_tmul_mem_ker_gradedTensorSum`: `x ⊗ₜ y ∈ ker D` for `x ∈ ker S`, `y ∈ ker T`.
* `HilbertBasis.finiteDimensional_ker_gradedTensorSum`: `ker D` is finite-dimensional when `ker S`
  and `ker T` are.
* `HilbertBasis.gradedTensorSumKerEvenEquiv`, `HilbertBasis.gradedTensorSumKerOddEquiv`: the even
  and odd parts of `ker D` in terms of those of `ker S` and `ker T`.
* `HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation`,
  `HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation`: for Hermitian dilations,
  `(ker D)₊ ≅ (ker A ⊗ ker B) × (ker A† ⊗ ker B†)` and
  `(ker D)₋ ≅ (ker A† ⊗ ker B) × (ker A ⊗ ker B†)`,
  with the dimension formulas
  `HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_one_of_hermitianDilation` and
  `HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_neg_one_of_hermitianDilation`.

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

section Grading

variable [CompleteSpace E] {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ}
  {mu : κ → ℝ} {Γ : E →L[𝕜] E} {Γ' : F →L[𝕜] F}

/-! ### The kernel of the graded tensor sum -/

omit [CompleteSpace E] in
/-- **Pure tensors of kernel vectors lie in the kernel** of the graded tensor sum
`D = S ⊗ 1 + Γ ⊗ T`: if `S x = 0` and `T y = 0` then `D (x ⊗ y) = 0`. -/
theorem coe_tmul_mem_ker_gradedTensorSum {x : E} {y : F}
    (hx : x ∈ (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker)
    (hy : y ∈ (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker) :
    ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) ∈ (b.gradedTensorSum c lam mu Γ).ker := by
  obtain ⟨x, rfl, hx0⟩ := mem_ker_iff.1 hx
  obtain ⟨y, rfl, hy0⟩ := mem_ker_iff.1 hy
  have h := b.coe_tmul_mem_graph_gradedTensorSum c lam mu Γ x y
  rw [hx0, hy0, zero_tmul, tmul_zero, add_zero, Completion.coe_zero] at h
  exact (LinearPMap.mem_ker_iff_mem_graph _).2 h

omit [CompleteSpace E] in
/-- The tensors of two subspaces of the kernels of `S` and `T` lie in the kernel of the graded
tensor sum. -/
private theorem coe_mapIncl_mem_ker_gradedTensorSum {p : Submodule 𝕜 E} {q : Submodule 𝕜 F}
    (hp : p ≤ (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker)
    (hq : q ≤ (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker) (s : p ⊗[𝕜] q) :
    (mapIncl p q s : Completion (E ⊗[𝕜] F)) ∈ (b.gradedTensorSum c lam mu Γ).ker := by
  induction s using TensorProduct.inductionOn with
  | tmul x y =>
    simpa using coe_tmul_mem_ker_gradedTensorSum (hp x.property) (hq y.property)
  | add s t hs ht =>
    rw [_root_.map_add, Completion.coe_add]
    exact add_mem hs ht

/-! ### The even and odd parts of the kernel -/

omit [CompleteSpace E] in
/-- The inclusion of `(p₁ ⊗ q₁) × (p₂ ⊗ q₂)` lands in the part of `ker D` of parity `ε` when `p₁`,
`q₁`, `p₂` and `q₂` consist of kernel vectors of `S` and `T` whose parities multiply to `ε`. -/
private theorem coprodMapIncl_mem {p₁ p₂ : Submodule 𝕜 E} {q₁ q₂ : Submodule 𝕜 F}
    {α₁ β₁ α₂ β₂ ε : 𝕜}
    (hp₁ : p₁ ≤ (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) α₁)
    (hq₁ : q₁ ≤ (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) β₁)
    (hp₂ : p₂ ≤ (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) α₂)
    (hq₂ : q₂ ≤ (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) β₂)
    (h₁ : α₁ * β₁ = ε) (h₂ : α₂ * β₂ = ε) (st : (p₁ ⊗[𝕜] q₁) × (p₂ ⊗[𝕜] q₂)) :
    coprodMapIncl p₁ p₂ q₁ q₂ st ∈ (b.gradedTensorSum c lam mu Γ).ker ⊓
      End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) ε := by
  have hmem {p : Submodule 𝕜 E} {q : Submodule 𝕜 F} {α β : 𝕜}
      (hp : p ≤ (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) α)
      (hq : q ≤ (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) β)
      (s : p ⊗[𝕜] q) :
      (mapIncl p q s : Completion (E ⊗[𝕜] F)) ∈ (b.gradedTensorSum c lam mu Γ).ker ⊓
        End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (α * β) :=
    ⟨coe_mapIncl_mem_ker_gradedTensorSum (hp.trans inf_le_left) (hq.trans inf_le_left) s,
      End.mem_eigenspace_iff.2 (mapLCompletion_coe_mapIncl
        (fun x hx ↦ End.mem_eigenspace_iff.1 (hp hx).2)
        (fun y hy ↦ End.mem_eigenspace_iff.1 (hq hy).2) s)⟩
  rw [coprodMapIncl_apply]
  exact add_mem (h₁ ▸ hmem hp₁ hq₁ st.1) (h₂ ▸ hmem hp₂ hq₂ st.2)

/-- The inclusion of `((ker S)₊ ⊗ (ker T)₊) × ((ker S)₋ ⊗ (ker T)₋)` into the even part of
`ker D`. -/
private def kerEvenIncl :=
  LinearMap.codRestrict ((b.gradedTensorSum c lam mu Γ).ker ⊓
      End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) 1) _
    (coprodMapIncl_mem le_rfl le_rfl le_rfl le_rfl (α₂ := -1) (β₂ := -1) (one_mul 1)
      (by norm_num))

omit [CompleteSpace E] in
private theorem kerEvenIncl_injective :
    Function.Injective (kerEvenIncl (b := b) (c := c) (lam := lam) (mu := mu) (Γ := Γ)
      (Γ' := Γ')) := by
  rw [← LinearMap.ker_eq_bot, kerEvenIncl, LinearMap.ker_codRestrict, LinearMap.ker_eq_bot]
  exact coprodMapIncl_injective Γ (by norm_num : (1 : 𝕜) ≠ -1) inf_le_right inf_le_right

/-- The inclusion of `((ker S)₋ ⊗ (ker T)₊) × ((ker S)₊ ⊗ (ker T)₋)` into the odd part of
`ker D`. -/
private def kerOddIncl :=
  LinearMap.codRestrict ((b.gradedTensorSum c lam mu Γ).ker ⊓
      End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (-1)) _
    (coprodMapIncl_mem le_rfl le_rfl le_rfl le_rfl (α₁ := -1) (β₁ := 1) (α₂ := 1)
      (β₂ := -1) (by norm_num) (by norm_num))

omit [CompleteSpace E] in
private theorem kerOddIncl_injective :
    Function.Injective (kerOddIncl (b := b) (c := c) (lam := lam) (mu := mu) (Γ := Γ)
      (Γ' := Γ')) := by
  rw [← LinearMap.ker_eq_bot, kerOddIncl, LinearMap.ker_codRestrict, LinearMap.ker_eq_bot]
  exact coprodMapIncl_injective Γ (by norm_num : (-1 : 𝕜) ≠ 1) inf_le_right inf_le_right

variable (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
  (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)

include hΓ hΓ2 hΓb

/-- The kernel of the graded tensor sum `D = S ⊗ 1 + Γ ⊗ T` is finite-dimensional when the kernels
of `S` and `T` are: it is spanned by the `b i ⊗ c j` with `λ i = 0` and `μ j = 0`. -/
theorem finiteDimensional_ker_gradedTensorSum
    [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
    [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker] :
    FiniteDimensional 𝕜 (b.gradedTensorSum c lam mu Γ).ker := by
  rw [ker_gradedTensorSum_eq_ker_diagonalPMap hΓ hΓ2 hΓb]
  refine (b.tensorProduct c).finiteDimensional_ker_diagonalPMap_of_finite _
    (((b.finite_setOf_eq_zero_of_finiteDimensional_ker fun i ↦ (lam i : 𝕜)).prod
      (c.finite_setOf_eq_zero_of_finiteDimensional_ker fun j ↦ (mu j : 𝕜))).subset fun p hp ↦ ?_)
  have h := sq_add_sq_eq_zero.1 (by exact_mod_cast hp : lam p.1 ^ 2 + mu p.2 ^ 2 = 0)
  simp [h.1, h.2]

variable (hΓ'2 : Γ' * Γ' = 1) (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
  [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
  [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker]

include hΓ'2 hΓ'c

/-- The inclusions of `((ker S)₊ ⊗ (ker T)₊) × ((ker S)₋ ⊗ (ker T)₋)` and of
`((ker S)₋ ⊗ (ker T)₊) × ((ker S)₊ ⊗ (ker T)₋)` into the even and odd parts of `ker D` have sources
of the same dimensions as their targets. -/
private theorem finrank_prod_tensorProduct_eq_finrank_ker_gradedTensorSum_inf_eigenspace :
    finrank 𝕜 ((↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) 1) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) 1)) ×
      (↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) (-1)) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) (-1)))) =
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) 1) ∧
      finrank 𝕜 ((↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
          End.eigenspace (Γ : End 𝕜 E) (-1)) ⊗[𝕜]
          ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) 1)) ×
        (↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) 1) ⊗[𝕜]
          ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) (-1)))) =
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (-1)) := by
  have := finiteDimensional_ker_gradedTensorSum hΓ hΓ2 hΓb (c := c) (mu := mu)
  -- The even pair and the odd pair inject into the even and odd parts of `ker D`.
  have hle₁ := LinearMap.finrank_le_finrank_of_injective
    (kerEvenIncl_injective (b := b) (c := c) (lam := lam) (mu := mu) (Γ := Γ) (Γ' := Γ'))
  have hle₂ := LinearMap.finrank_le_finrank_of_injective
    (kerOddIncl_injective (b := b) (c := c) (lam := lam) (mu := mu) (Γ := Γ) (Γ' := Γ'))
  -- The dimensions of the four sources add up to that of `ker D`, which splits into its parts.
  have hK := End.finrank_inf_eigenspace_one_add_finrank_inf_eigenspace_neg_one two_ne_zero
    (ContinuousLinearMap.involutive_of_mul_self_eq_one hΓ2) fun _ ↦
      apply_mem_ker_diagonalPMap_of_eq_neg (c := fun i ↦ (lam i : 𝕜)) Γ fun i k h ↦ by
        rw [hΓb k i h, RCLike.ofReal_neg]
  have hL := End.finrank_inf_eigenspace_one_add_finrank_inf_eigenspace_neg_one two_ne_zero
    (ContinuousLinearMap.involutive_of_mul_self_eq_one hΓ'2) fun _ ↦
      apply_mem_ker_diagonalPMap_of_eq_neg (c := fun j ↦ (mu j : 𝕜)) Γ' fun j l h ↦ by
        rw [hΓ'c l j h, RCLike.ofReal_neg]
  have hG : mapLCompletion Γ Γ' * mapLCompletion Γ Γ' = 1 := by
    rw [← mapLCompletion_mul, hΓ2, hΓ'2]
    exact mapLCompletion_id
  have hN := End.finrank_inf_eigenspace_one_add_finrank_inf_eigenspace_neg_one two_ne_zero
    (ContinuousLinearMap.involutive_of_mul_self_eq_one hG)
    fun _ ↦ mapLCompletion_mem_ker_gradedTensorSum hΓb hΓ'c
  have hND := finrank_ker_gradedTensorSum hΓ hΓ2 hΓb (c := c) (mu := mu)
  simp only [finrank_prod, finrank_tensorProduct] at hle₁ hle₂ ⊢
  rw [← hK, ← hL, add_mul, mul_add, mul_add] at hND
  rw [hND] at hN
  omega

/-- **The even part of the kernel of the graded tensor sum.** For gradings `Γ` and `Γ'`
anticommuting with `S` and `T`, whose kernels are finite-dimensional, the vectors of
`ker (S ⊗ 1 + Γ ⊗ T)` fixed by the total grading `Γ ⊗ Γ'` are
`((ker S)₊ ⊗ (ker T)₊) × ((ker S)₋ ⊗ (ker T)₋)`, the sums of tensors of kernel vectors of equal
parity (`HilbertBasis.coe_gradedTensorSumKerEvenEquiv_apply`). -/
def gradedTensorSumKerEvenEquiv :
    ((↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) 1) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) 1)) ×
      (↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) (-1)) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) (-1)))) ≃ₗ[𝕜]
      ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
        End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) 1) :=
  have := finiteDimensional_ker_gradedTensorSum hΓ hΓ2 hΓb (c := c) (mu := mu)
  LinearEquiv.ofBijective kerEvenIncl ⟨kerEvenIncl_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_prod_tensorProduct_eq_finrank_ker_gradedTensorSum_inf_eigenspace hΓ hΓ2 hΓb hΓ'2
        hΓ'c).1).1 kerEvenIncl_injective⟩

/-- `HilbertBasis.gradedTensorSumKerEvenEquiv` sends a pair of tensors of kernel vectors to the sum
of their inclusions. -/
@[simp]
theorem coe_gradedTensorSumKerEvenEquiv_apply
    (st : (↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) 1) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) 1)) ×
      (↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) (-1)) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) (-1)))) :
    (gradedTensorSumKerEvenEquiv hΓ hΓ2 hΓb hΓ'2 hΓ'c st : Completion (E ⊗[𝕜] F)) =
      (mapIncl _ _ st.1 : Completion (E ⊗[𝕜] F)) + (mapIncl _ _ st.2 : Completion (E ⊗[𝕜] F)) :=
  coprodMapIncl_apply st

/-- **The odd part of the kernel of the graded tensor sum.** For gradings `Γ` and `Γ'`
anticommuting with `S` and `T`, whose kernels are finite-dimensional, the vectors of
`ker (S ⊗ 1 + Γ ⊗ T)` negated by the total grading `Γ ⊗ Γ'` are
`((ker S)₋ ⊗ (ker T)₊) × ((ker S)₊ ⊗ (ker T)₋)`, the sums of tensors of kernel vectors of
opposite parity (`HilbertBasis.coe_gradedTensorSumKerOddEquiv_apply`). -/
def gradedTensorSumKerOddEquiv :
    ((↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) (-1)) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) 1)) ×
      (↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) 1) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) (-1)))) ≃ₗ[𝕜]
      ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
        End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (-1)) :=
  have := finiteDimensional_ker_gradedTensorSum hΓ hΓ2 hΓb (c := c) (mu := mu)
  LinearEquiv.ofBijective kerOddIncl ⟨kerOddIncl_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_prod_tensorProduct_eq_finrank_ker_gradedTensorSum_inf_eigenspace hΓ hΓ2 hΓb hΓ'2
        hΓ'c).2).1 kerOddIncl_injective⟩

/-- `HilbertBasis.gradedTensorSumKerOddEquiv` sends a pair of tensors of kernel vectors to the sum
of their inclusions. -/
@[simp]
theorem coe_gradedTensorSumKerOddEquiv_apply
    (st : (↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) (-1)) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) 1)) ×
      (↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace (Γ : End 𝕜 E) 1) ⊗[𝕜]
        ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓ End.eigenspace (Γ' : End 𝕜 F) (-1)))) :
    (gradedTensorSumKerOddEquiv hΓ hΓ2 hΓb hΓ'2 hΓ'c st : Completion (E ⊗[𝕜] F)) =
      (mapIncl _ _ st.1 : Completion (E ⊗[𝕜] F)) + (mapIncl _ _ st.2 : Completion (E ⊗[𝕜] F)) :=
  coprodMapIncl_apply st

end Grading

/-! ### Hermitian dilations -/

section HermitianDilation

variable {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]

section Diagonal

variable {A : V₀ →ₗ.[𝕜] V₁} {lam : ι → ℝ} {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))}
  (hA : A.IsClosed) (hAd : Dense (A.domain : Set V₀))
  (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
    A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)

include hA hAd hb

/-- The Hermitian dilation `D_A` is the diagonal operator of its eigenvalues, so its kernel is
finite-dimensional when that of `D_A` is. -/
private theorem finiteDimensional_ker_diagonalPMap_of_hermitianDilation
    [FiniteDimensional 𝕜 A.hermitianDilation.ker] :
    FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker :=
  (isSelfAdjoint_hermitianDilation hA hAd).eq_diagonalPMap hb ▸ inferInstance

/-- `LinearPMap.kerHermitianDilationEvenEquiv` with `D_A` written as the diagonal operator of its
eigenvalues. -/
private def kerEquivDiagonalPMapEven :
    A.ker ≃ₗ[𝕜] ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁) :
        End 𝕜 (WithLp 2 (V₀ × V₁))) 1) :=
  A.kerHermitianDilationEvenEquiv.trans (LinearEquiv.ofEq _ _ (by
    rw [(isSelfAdjoint_hermitianDilation hA hAd).eq_diagonalPMap hb]))

/-- `LinearPMap.kerHermitianDilationOddEquiv` with `D_A` written as the diagonal operator of its
eigenvalues. -/
private def kerAdjointEquivDiagonalPMapOdd :
    A†.ker ≃ₗ[𝕜] ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓ End.eigenspace
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁) :
        End 𝕜 (WithLp 2 (V₀ × V₁))) (-1)) :=
  A.kerHermitianDilationOddEquiv.trans (LinearEquiv.ofEq _ _ (by
    rw [(isSelfAdjoint_hermitianDilation hA hAd).eq_diagonalPMap hb]))

end Diagonal

variable
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {A : V₀ →ₗ.[𝕜] V₁} {B : W₀ →ₗ.[𝕜] W₁} {lam : ι → ℝ} {mu : κ → ℝ}
  {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
  (hA : A.IsClosed) (hAd : Dense (A.domain : Set V₀)) (hB : B.IsClosed)
  (hBd : Dense (B.domain : Set W₀))
  (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
    A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
  (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
    B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
  [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker]

include hA hAd hB hBd hb hc

/-- **The even part of the kernel of the graded tensor sum of two Hermitian dilations.** Let `A`
and `B` be closed densely defined operators whose Hermitian dilations `D_A = [[0, A†], [A, 0]]`
and `D_B` have finite-dimensional kernels and Hilbert bases `b` and `c` of eigenvectors with real
eigenvalues `λ` and `μ`, graded by `Γ = 1 ⊕ -1`. The vectors of `ker (D_A ⊗ 1 + Γ ⊗ D_B)` fixed
by the total grading `Γ ⊗ Γ` are `(ker A ⊗ ker B) × (ker A† ⊗ ker B†)`, through
`x ⊗ y ↦ (x, 0) ⊗ (y, 0)` and `x' ⊗ y' ↦ (0, x') ⊗ (0, y')`
(`HilbertBasis.coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_tmul`). This is the
kernel of the even-to-odd block `D⁺` of `D`. -/
def gradedTensorSumKerEvenEquivOfHermitianDilation :
    ((A.ker ⊗[𝕜] B.ker) × (A†.ker ⊗[𝕜] B†.ker)) ≃ₗ[𝕜]
      ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) 1) :=
  have := finiteDimensional_ker_diagonalPMap_of_hermitianDilation hA hAd hb
  have := finiteDimensional_ker_diagonalPMap_of_hermitianDilation hB hBd hc
  ((TensorProduct.congr (kerEquivDiagonalPMapEven hA hAd hb)
      (kerEquivDiagonalPMapEven hB hBd hc)).prodCongr
    (TensorProduct.congr (kerAdjointEquivDiagonalPMapOdd hA hAd hb)
      (kerAdjointEquivDiagonalPMapOdd hB hBd hc))).trans
  (gradedTensorSumKerEvenEquiv ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc))

/-- `HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation` sends `(x ⊗ y, x' ⊗ y')` to
`(x, 0) ⊗ (y, 0) + (0, x') ⊗ (0, y')`. -/
@[simp]
theorem coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_tmul (x : A.ker) (y : B.ker)
    (x' : A†.ker) (y' : B†.ker) :
    (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc (x ⊗ₜ y, x' ⊗ₜ y') :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) =
      ((WithLp.toLp 2 ((x : V₀), 0) ⊗ₜ[𝕜] WithLp.toLp 2 ((y : W₀), 0) :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) +
      ((WithLp.toLp 2 (0, (x' : V₁)) ⊗ₜ[𝕜] WithLp.toLp 2 (0, (y' : W₁)) :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  simp [gradedTensorSumKerEvenEquivOfHermitianDilation, kerEquivDiagonalPMapEven,
    kerAdjointEquivDiagonalPMapOdd]

/-- `HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation` sends `(x ⊗ y, 0)` to
`(x, 0) ⊗ (y, 0)`. -/
@[simp]
theorem coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_tmul_zero
    (x : A.ker) (y : B.ker) :
    (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc (x ⊗ₜ y, 0) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) =
      ((WithLp.toLp 2 ((x : V₀), 0) ⊗ₜ[𝕜] WithLp.toLp 2 ((y : W₀), 0) :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  simpa [Prod.mk_zero_zero] using
    coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_tmul hA hAd hB hBd hb hc x y 0 0

/-- `HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation` sends `(0, x' ⊗ y')` to
`(0, x') ⊗ (0, y')`. -/
@[simp]
theorem coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_zero_tmul
    (x' : A†.ker) (y' : B†.ker) :
    (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc (0, x' ⊗ₜ y') :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) =
      ((WithLp.toLp 2 (0, (x' : V₁)) ⊗ₜ[𝕜] WithLp.toLp 2 (0, (y' : W₁)) :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  simpa [Prod.mk_zero_zero] using
    coe_gradedTensorSumKerEvenEquivOfHermitianDilation_apply_tmul hA hAd hB hBd hb hc 0 0 x' y'

/-- **The odd part of the kernel of the graded tensor sum of two Hermitian dilations.** Under the
hypotheses of `HilbertBasis.gradedTensorSumKerEvenEquivOfHermitianDilation`, the vectors of
`ker (D_A ⊗ 1 + Γ ⊗ D_B)` negated by the total grading `Γ ⊗ Γ` are
`(ker A† ⊗ ker B) × (ker A ⊗ ker B†)`, through `x' ⊗ y ↦ (0, x') ⊗ (y, 0)` and
`x ⊗ y' ↦ (x, 0) ⊗ (0, y')`
(`HilbertBasis.coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_tmul`). This is the
kernel of the adjoint of the even-to-odd block `D⁺` of the self-adjoint operator `D`, the
cokernel of `D⁺` when its range is closed. -/
def gradedTensorSumKerOddEquivOfHermitianDilation :
    ((A†.ker ⊗[𝕜] B.ker) × (A.ker ⊗[𝕜] B†.ker)) ≃ₗ[𝕜]
      ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) (-1)) :=
  have := finiteDimensional_ker_diagonalPMap_of_hermitianDilation hA hAd hb
  have := finiteDimensional_ker_diagonalPMap_of_hermitianDilation hB hBd hc
  ((TensorProduct.congr (kerAdjointEquivDiagonalPMapOdd hA hAd hb)
      (kerEquivDiagonalPMapEven hB hBd hc)).prodCongr
    (TensorProduct.congr (kerEquivDiagonalPMapEven hA hAd hb)
      (kerAdjointEquivDiagonalPMapOdd hB hBd hc))).trans
  (gradedTensorSumKerOddEquiv ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc))

/-- `HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation` sends `(x' ⊗ y, x ⊗ y')` to
`(0, x') ⊗ (y, 0) + (x, 0) ⊗ (0, y')`. -/
@[simp]
theorem coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_tmul (x' : A†.ker) (y : B.ker)
    (x : A.ker) (y' : B†.ker) :
    (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc (x' ⊗ₜ y, x ⊗ₜ y') :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) =
      ((WithLp.toLp 2 (0, (x' : V₁)) ⊗ₜ[𝕜] WithLp.toLp 2 ((y : W₀), 0) :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) +
      ((WithLp.toLp 2 ((x : V₀), 0) ⊗ₜ[𝕜] WithLp.toLp 2 (0, (y' : W₁)) :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  simp [gradedTensorSumKerOddEquivOfHermitianDilation, kerEquivDiagonalPMapEven,
    kerAdjointEquivDiagonalPMapOdd]

/-- `HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation` sends `(x' ⊗ y, 0)` to
`(0, x') ⊗ (y, 0)`. -/
@[simp]
theorem coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_tmul_zero
    (x' : A†.ker) (y : B.ker) :
    (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc (x' ⊗ₜ y, 0) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) =
      ((WithLp.toLp 2 (0, (x' : V₁)) ⊗ₜ[𝕜] WithLp.toLp 2 ((y : W₀), 0) :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  simpa [Prod.mk_zero_zero] using
    coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_tmul hA hAd hB hBd hb hc x' y 0 0

/-- `HilbertBasis.gradedTensorSumKerOddEquivOfHermitianDilation` sends `(0, x ⊗ y')` to
`(x, 0) ⊗ (0, y')`. -/
@[simp]
theorem coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_zero_tmul
    (x : A.ker) (y' : B†.ker) :
    (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc (0, x ⊗ₜ y') :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) =
      ((WithLp.toLp 2 ((x : V₀), 0) ⊗ₜ[𝕜] WithLp.toLp 2 (0, (y' : W₁)) :
          WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
        Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  simpa [Prod.mk_zero_zero] using
    coe_gradedTensorSumKerOddEquivOfHermitianDilation_apply_tmul hA hAd hB hBd hb hc 0 0 x y'

/-- The even part of the kernel of the graded tensor sum of two Hermitian dilations has dimension
`dim ker A · dim ker B + dim ker A† · dim ker B†`. -/
theorem finrank_ker_gradedTensorSum_inf_eigenspace_one_of_hermitianDilation :
    finrank 𝕜 ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) 1) =
      finrank 𝕜 A.ker * finrank 𝕜 B.ker + finrank 𝕜 A†.ker * finrank 𝕜 B†.ker := by
  have := A.finiteDimensional_ker_of_hermitianDilation
  have := A.finiteDimensional_ker_adjoint_of_hermitianDilation
  have := B.finiteDimensional_ker_of_hermitianDilation
  have := B.finiteDimensional_ker_adjoint_of_hermitianDilation
  rw [← (gradedTensorSumKerEvenEquivOfHermitianDilation hA hAd hB hBd hb hc).finrank_eq,
    finrank_prod, finrank_tensorProduct, finrank_tensorProduct]

/-- The odd part of the kernel of the graded tensor sum of two Hermitian dilations has dimension
`dim ker A† · dim ker B + dim ker A · dim ker B†`. -/
theorem finrank_ker_gradedTensorSum_inf_eigenspace_neg_one_of_hermitianDilation :
    finrank 𝕜 ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) (-1)) =
      finrank 𝕜 A†.ker * finrank 𝕜 B.ker + finrank 𝕜 A.ker * finrank 𝕜 B†.ker := by
  have := A.finiteDimensional_ker_of_hermitianDilation
  have := A.finiteDimensional_ker_adjoint_of_hermitianDilation
  have := B.finiteDimensional_ker_of_hermitianDilation
  have := B.finiteDimensional_ker_adjoint_of_hermitianDilation
  rw [← (gradedTensorSumKerOddEquivOfHermitianDilation hA hAd hB hBd hb hc).finrank_eq,
    finrank_prod, finrank_tensorProduct, finrank_tensorProduct]

end HermitianDilation

end HilbertBasis
