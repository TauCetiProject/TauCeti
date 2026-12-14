/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Uniqueness and cores of the graded tensor sum

Let `A` and `B` be symmetric operators on Hilbert spaces `E` and `F` with Hilbert bases `b` and `c`
of eigenvectors and real eigenvalues `λ i` and `μ j`, and let `Γ` be a grading of `E` which only
connects `b i` to basis vectors `b k` with `λ k = -λ i`. The graded tensor sum
`D = A ⊗ 1 + Γ ⊗ B` (`HilbertBasis.gradedTensorSum`) is built from the eigenbases, as
`b.diagonalPMap λ ⊗ 1 + Γ ⊗ c.diagonalPMap μ`. This file shows that it is determined by `A`, `B`
and `Γ` alone, through its action

`D (x ⊗ y) = A x ⊗ y + Γ x ⊗ B y`

on pure tensors of vectors `x` and `y` of the domains of `A` and `B`.

* **Closed extensions.** A closed operator `T` with this action on pure tensors contains `D`
  (`LinearPMap.IsClosed.gradedTensorSum_le`): every vector `u` of the domain of `D` is the sum of
  its expansion `∑ ⟪b i ⊗ c j, u⟫ b i ⊗ c j` in the product basis, and `D u` is the sum of the
  images `∑ ⟪b i ⊗ c j, u⟫ D (b i ⊗ c j)` (`HilbertBasis.hasSum_gradedTensorSum_apply`).
* **Uniqueness.** Since `D` is self-adjoint, a closed symmetric operator with this action on pure
  tensors is `D` (`LinearPMap.IsFormalAdjoint.eq_gradedTensorSum`). In particular, `D` does not
  depend on the eigenbases: two Hilbert bases of eigenvectors of `A`, and two of `B`, give the same
  graded tensor sum (`HilbertBasis.gradedTensorSum_eq_gradedTensorSum`).
* **Cores.** If `C₁` and `C₂` are cores of `A` and `B`, the span of the pure tensors `x ⊗ y` with
  `x ∈ C₁` and `y ∈ C₂` is a core of `D` (`HilbertBasis.hasCore_gradedTensorSum`): `D` is the
  closure of its restriction to these finite sums of pure tensors. For the Hermitian dilations
  `D_P = [[0, P†], [P, 0]]` of elliptic operators, whose smooth sections form cores, this makes the
  pure tensors of smooth sections a core of `D_P ⊗ 1 + Γ ⊗ D_Q`.

## Main results

* `HilbertBasis.hasSum_gradedTensorSum_apply`: the expansion of `D u` in the product basis.
* `LinearPMap.IsClosed.gradedTensorSum_le`: a closed operator acting on pure tensors as `D` does
  contains `D`.
* `LinearPMap.IsFormalAdjoint.eq_gradedTensorSum`: a closed symmetric such operator is `D`.
* `HilbertBasis.gradedTensorSum_eq_gradedTensorSum`: `D` does not depend on the eigenbases.
* `HilbertBasis.hasCore_gradedTensorSum`: pure tensors of vectors of cores of `A` and `B` span a
  core of `D`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators and their cores).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530, for the graded product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators.
-/

public section

open Filter LinearPMap Topology UniformSpace
open scoped InnerProductSpace TensorProduct

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (lam : ι → ℝ) (mu : κ → ℝ) (Γ : E →L[𝕜] E)

/-- **The expansion of the graded tensor sum in the product basis.** For `u` in the domain of
`D = b.diagonalPMap λ ⊗ 1 + Γ ⊗ c.diagonalPMap μ`, `D u = ∑ ⟪b i ⊗ c j, u⟫ D (b i ⊗ c j)`, with
`D (b i ⊗ c j) = λ i (b i ⊗ c j) + μ j (Γ ⊗ 1) (b i ⊗ c j)`. -/
theorem hasSum_gradedTensorSum_apply (u : (b.gradedTensorSum c lam mu Γ).domain) :
    HasSum (fun p : ι × κ ↦ ⟪b.tensorProduct c p, (u : Completion (E ⊗[𝕜] F))⟫_𝕜 •
        ((lam p.1 : 𝕜) • b.tensorProduct c p +
          Γ.rTensorCompletion F ((mu p.2 : 𝕜) • b.tensorProduct c p)))
      (b.gradedTensorSum c lam mu Γ u) := by
  rw [gradedTensorSum_apply]
  refine ((b.tensorProduct c).hasSum_diagonalPMap_apply _ _).add
    (((b.tensorProduct c).hasSum_diagonalPMap_apply _ _).mapL (Γ.rTensorCompletion F))
    |>.congr_fun fun p ↦ ?_
  simp only [_root_.map_smul, smul_add, smul_smul, mul_comm]

/-- A closed operator `T` containing the vectors `b i ⊗ c j` of the product basis with their images
under `D = b.diagonalPMap λ ⊗ 1 + Γ ⊗ c.diagonalPMap μ` contains `D`. -/
theorem gradedTensorSum_le_of_isClosed
    {T : Completion (E ⊗[𝕜] F) →ₗ.[𝕜] Completion (E ⊗[𝕜] F)} (hT : T.IsClosed)
    (h : ∀ p : ι × κ, (b.tensorProduct c p, (lam p.1 : 𝕜) • b.tensorProduct c p +
      Γ.rTensorCompletion F ((mu p.2 : 𝕜) • b.tensorProduct c p)) ∈ T.graph) :
    b.gradedTensorSum c lam mu Γ ≤ T := by
  refine le_of_le_graph fun q hq ↦ ?_
  obtain ⟨u, rfl⟩ := (mem_graph_iff' _).1 hq
  have hsum : HasSum (fun p : ι × κ ↦ ⟪b.tensorProduct c p, (u : Completion (E ⊗[𝕜] F))⟫_𝕜 •
      ((b.tensorProduct c p, (lam p.1 : 𝕜) • b.tensorProduct c p +
        Γ.rTensorCompletion F ((mu p.2 : 𝕜) • b.tensorProduct c p)) :
          Completion (E ⊗[𝕜] F) × Completion (E ⊗[𝕜] F)))
      ((u : Completion (E ⊗[𝕜] F)), b.gradedTensorSum c lam mu Γ u) := by
    refine (((b.tensorProduct c).hasSum_repr (u : Completion (E ⊗[𝕜] F))).prodMk
      (b.hasSum_gradedTensorSum_apply c lam mu Γ u)).congr_fun fun p ↦ ?_
    rw [(b.tensorProduct c).repr_apply_apply, Prod.smul_mk]
  exact IsClosed.mem_of_tendsto hT hsum (Eventually.of_forall fun s ↦
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (h p))

end HilbertBasis

namespace LinearPMap

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ} {Γ : E →L[𝕜] E}
  {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
  {T : Completion (E ⊗[𝕜] F) →ₗ.[𝕜] Completion (E ⊗[𝕜] F)}

/-- **Every closed operator acting on pure tensors as the graded tensor sum contains it.** Let `A`
and `B` have Hilbert bases `b` and `c` of eigenvectors, with real eigenvalues `λ i` and `μ j`. A
closed operator `T` on the completed tensor product that sends `x ⊗ y` to `A x ⊗ y + Γ x ⊗ B y`
for `x` in the domain of `A` and `y` in the domain of `B` contains the graded tensor sum
`D = A ⊗ 1 + Γ ⊗ B`. -/
theorem IsClosed.gradedTensorSum_le (hT : T.IsClosed)
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hTAB : ∀ (x : A.domain) (y : B.domain),
      ((((x : E) ⊗ₜ[𝕜] (y : F) : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)),
        ((A x ⊗ₜ[𝕜] (y : F) + Γ x ⊗ₜ[𝕜] B y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) ∈ T.graph) :
    b.gradedTensorSum c lam mu Γ ≤ T := by
  refine b.gradedTensorSum_le_of_isClosed c lam mu Γ hT fun p ↦ ?_
  obtain ⟨hi, hAi⟩ := hb p.1
  obtain ⟨hj, hBj⟩ := hc p.2
  have h := hTAB ⟨b p.1, hi⟩ ⟨c p.2, hj⟩
  rw [hAi, hBj] at h
  convert h using 2 <;>
    simp only [HilbertBasis.tensorProduct_apply', _root_.map_smul,
      ContinuousLinearMap.rTensorCompletion_tmul, ← Completion.coe_smul, ← Completion.coe_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]

variable [CompleteSpace E]

/-- **Uniqueness of the graded tensor sum.** Let `A` and `B` have Hilbert bases `b` and `c` of
eigenvectors, with real eigenvalues `λ i` and `μ j`, and let `Γ` be a grading which only connects
`b i` to basis vectors `b k` with `λ k = -λ i`. A closed symmetric operator `T` on the completed
tensor product that sends `x ⊗ y` to `A x ⊗ y + Γ x ⊗ B y` for `x` in the domain of `A` and `y` in
the domain of `B` is the graded tensor sum `D = A ⊗ 1 + Γ ⊗ B`. -/
theorem IsFormalAdjoint.eq_gradedTensorSum (hT : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1) (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hTAB : ∀ (x : A.domain) (y : B.domain),
      ((((x : E) ⊗ₜ[𝕜] (y : F) : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)),
        ((A x ⊗ₜ[𝕜] (y : F) + Γ x ⊗ₜ[𝕜] B y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) ∈ T.graph) :
    T = b.gradedTensorSum c lam mu Γ :=
  (eq_of_le_of_isFormalAdjoint (HilbertBasis.isSelfAdjoint_gradedTensorSum hΓ hΓ2 hΓb) hT
    (hcl.gradedTensorSum_le hb hc hTAB)).symm

end LinearPMap

namespace HilbertBasis

variable {ι κ ι' κ' 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ} {Γ : E →L[𝕜] E}
  {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}

omit [CompleteSpace E] in
/-- The graded tensor sum `D = A ⊗ 1 + Γ ⊗ B` acts on pure tensors of vectors of the domains of the
symmetric operators `A` and `B` with eigenbases `b` and `c`: `D (x ⊗ y) = A x ⊗ y + Γ x ⊗ B y`. -/
theorem coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint (hA : A.IsFormalAdjoint A)
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : B.IsFormalAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (x : A.domain) (y : B.domain) :
    ((((x : E) ⊗ₜ[𝕜] (y : F) : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)),
      ((A x ⊗ₜ[𝕜] (y : F) + Γ x ⊗ₜ[𝕜] B y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) ∈
        (b.gradedTensorSum c lam mu Γ).graph := by
  have hAb := hA.le_diagonalPMap hb
  have hBc := hB.le_diagonalPMap hc
  have h := b.coe_tmul_mem_graph_gradedTensorSum c lam mu Γ ⟨x, hAb.1 x.property⟩
    ⟨y, hBc.1 y.property⟩
  rwa [← hAb.2 rfl, ← hBc.2 rfl] at h

/-- **Independence of the eigenbases.** Let `A` and `B` be symmetric operators, with Hilbert bases
`b` and `b'` of eigenvectors of `A` and `c` and `c'` of eigenvectors of `B`, all with real
eigenvalues, and let `Γ` be a grading which only connects eigenvectors of `A` in `b`, and in `b'`,
with opposite eigenvalues. Then the graded tensor sums `A ⊗ 1 + Γ ⊗ B` built from the bases `b` and
`c` and from the bases `b'` and `c'` coincide. -/
theorem gradedTensorSum_eq_gradedTensorSum (hA : A.IsFormalAdjoint A)
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    {b' : HilbertBasis ι' 𝕜 E} {lam' : ι' → ℝ}
    (hb' : ∀ i, ∃ hi : b' i ∈ A.domain, A ⟨b' i, hi⟩ = (lam' i : 𝕜) • b' i)
    (hB : B.IsFormalAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    {c' : HilbertBasis κ' 𝕜 F} {mu' : κ' → ℝ}
    (hc' : ∀ j, ∃ hj : c' j ∈ B.domain, B ⟨c' j, hj⟩ = (mu' j : 𝕜) • c' j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1) (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓb' : ∀ i k, ⟪b' k, Γ (b' i)⟫_𝕜 ≠ 0 → lam' k = -lam' i) :
    b.gradedTensorSum c lam mu Γ = b'.gradedTensorSum c' lam' mu' Γ := by
  have hD' := isSelfAdjoint_gradedTensorSum (c := c') (mu := mu') hΓ hΓ2 hΓb'
  exact (hD'.isFormalAdjoint.eq_gradedTensorSum hD'.isClosed hb hc hΓ hΓ2 hΓb
    (coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint hA hb' hB hc')).symm

/-- **Cores of the graded tensor sum.** Let `A` and `B` be symmetric operators with Hilbert bases
`b` and `c` of eigenvectors, with real eigenvalues, and let `Γ` be a grading which only connects
`b i` to basis vectors `b k` with `λ k = -λ i`. If `C₁` and `C₂` are cores of `A` and `B`, then the
span of the pure tensors `x ⊗ y` with `x ∈ C₁` and `y ∈ C₂` is a core of the graded tensor sum
`D = A ⊗ 1 + Γ ⊗ B`. -/
theorem hasCore_gradedTensorSum (hA : A.IsFormalAdjoint A)
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hB : B.IsFormalAdjoint B) (hc : ∀ j, ∃ hj : c j ∈ B.domain, B ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1) (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    {C₁ : Submodule 𝕜 E} {C₂ : Submodule 𝕜 F} (h₁ : A.HasCore C₁) (h₂ : B.HasCore C₂) :
    (b.gradedTensorSum c lam mu Γ).HasCore (Submodule.span 𝕜
      (Set.image2 (fun x y ↦ ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) C₁ C₂)) := by
  set D := b.gradedTensorSum c lam mu Γ
  set S := Submodule.span 𝕜
    (Set.image2 (fun x y ↦ ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) C₁ C₂)
  have hD := isSelfAdjoint_gradedTensorSum (c := c) (mu := mu) hΓ hΓ2 hΓb
  have hgraph (x : A.domain) (y : B.domain) := coe_tmul_mem_graph_gradedTensorSum_of_isFormalAdjoint
    (Γ := Γ) hA hb hB hc x y
  have hS : S ≤ D.domain := Submodule.span_le.2 <| by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mem_domain_of_mem_graph (hgraph ⟨x, h₁.le_domain hx⟩ ⟨y, h₂.le_domain hy⟩)
  have hcl : (D.domRestrict S).IsClosable := hD.isClosed.isClosable.leIsClosable domRestrict_le
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · -- The closure of the restriction is contained in the closed operator `D`.
    exact (hD.isClosed.isClosable.closure_mono domRestrict_le).trans_eq hD.isClosed.closure_eq
  · -- The closure acts on all pure tensors of vectors of the domains as `D` does, so it contains
    -- `D`: approximate `x` and `y` from the cores together with their images.
    refine hcl.closure_isClosed.gradedTensorSum_le hb hc fun x y ↦ ?_
    obtain ⟨xn, hxnC, hxn, hAxn⟩ := h₁.exists_seq_tendsto x
    obtain ⟨yn, hynC, hyn, hByn⟩ := h₂.exists_seq_tendsto y
    have htmul := (TensorProduct.tmulCLM 𝕜 E F).continuous₂.tendsto
    have h₁ := (htmul _).comp (hxn.prodMk_nhds hyn)
    have h₂ := (htmul _).comp (hAxn.prodMk_nhds hyn)
    have h₃ := (htmul _).comp (((Γ.continuous.tendsto _).comp hxn).prodMk_nhds hByn)
    simp only [Function.comp_def, Function.uncurry_apply_pair, TensorProduct.tmulCLM_apply]
      at h₁ h₂ h₃
    refine IsClosed.mem_of_tendsto hcl.closure_isClosed
      (by simpa only [Completion.coe_add] using h₁.prodMk_nhds (h₂.add h₃))
      (Eventually.of_forall fun k ↦ le_graph_of_le (D.domRestrict S).le_closure ?_)
    have hk := hgraph (xn k) (yn k)
    refine (mem_graph_iff _).2 ⟨⟨_, Submodule.mem_inf.2
      ⟨Submodule.mem_span_of_mem ⟨xn k, hxnC k, yn k, hynC k, rfl⟩, mem_domain_of_mem_graph hk⟩⟩,
      rfl, ?_⟩
    have hdom := mem_domain_of_mem_graph hk
    calc _ = D ⟨_, hdom⟩ := domRestrict_apply rfl
      _ = _ := ((image_iff hdom).2 hk).symm.trans (Completion.coe_add _ _)

end HilbertBasis
