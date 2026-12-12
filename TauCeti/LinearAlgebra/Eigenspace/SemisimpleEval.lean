/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Spectral evaluation for diagonalizable endomorphisms

Given a scalar function `f : K → M` into a commutative `K`-algebra `M` and an endomorphism
`S : Module.End K (ι → K)`, `TauCeti.semisimpleEval f S` is the matrix acting by `f α` on each
generalized `α`-eigenspace of `S`. Whenever the eigenspaces of `S` span `ι → K` — for instance
when `S` is semisimple and its minimal polynomial splits over `K`
(`Module.End.IsSemisimple.iSup_eigenspace_eq_top_of_splits`) — `semisimpleEval f S` is
characterized by scaling every `α`-eigenvector by `f α`, respects multiplication, intertwiners,
scalar extension, and block-diagonal direct sums.
-/

public section

namespace TauCeti

open Matrix

section SpectralEval

variable {K M : Type*} [Field K] [CommRing M] [Algebra K M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The matrix acting by `f α` on each generalized `α`-eigenspace of `S : Module.End K (ι → K)`
(and hence by `f α` on each `α`-eigenspace when the eigenspaces of `S` span). -/
noncomputable def semisimpleEval (f : K → M) (S : Module.End K (ι → K)) : Matrix ι ι M :=
  ∑ α ∈ (minpoly K S).roots.toFinset,
    f α • (LinearMap.toMatrix' (Module.End.scalarOn S (Pi.single α 1))).map (algebraMap K M)

/-- When the eigenspaces of `S` span, `semisimpleEval f S` scales every `α`-eigenvector by
`f α`. -/
theorem semisimpleEval_mulVec_of_mem_eigenspace {S : Module.End K (ι → K)}
    (hS : ⨆ α : K, S.eigenspace α = ⊤) (f : K → M) {α : K} {v : ι → K}
    (hv : v ∈ S.eigenspace α) :
    semisimpleEval f S *ᵥ (algebraMap K M ∘ v) = f α • (algebraMap K M ∘ v) := by
  classical
  rcases eq_or_ne v 0 with rfl | hv₀
  · ext i; simp
  have hα : α ∈ (minpoly K S).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (.of_finite K S))]
    exact Module.End.hasEigenvalue_iff_isRoot.mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv₀⟩)
  have hspan : ⨆ μ, S.maxGenEigenspace μ = ⊤ := top_le_iff.mp <|
    hS.symm.le.trans <| iSup_mono fun _ ↦ Module.End.eigenspace_le_maxGenEigenspace
  have hmap (A : Matrix ι ι K) (w : ι → K) :
      A.map (algebraMap K M) *ᵥ (algebraMap K M ∘ w) = algebraMap K M ∘ (A *ᵥ w) :=
    funext fun i ↦ (RingHom.map_mulVec (algebraMap K M) A w i).symm
  rw [semisimpleEval, Matrix.sum_mulVec]
  refine (Finset.sum_eq_single α (fun β _ hβα ↦ ?_) (fun h ↦ absurd hα h)).trans ?_
  · rw [Matrix.smul_mulVec, hmap, LinearMap.toMatrix'_mulVec, Module.End.scalarOn_apply
      hspan _ (Module.End.eigenspace_le_maxGenEigenspace hv), Pi.single_apply]; simp [hβα.symm]
  · rw [Matrix.smul_mulVec, hmap, LinearMap.toMatrix'_mulVec, Module.End.scalarOn_apply
      hspan _ (Module.End.eigenspace_le_maxGenEigenspace hv), Pi.single_eq_same, one_smul]

omit [DecidableEq ι] in
/-- Two matrices over `M` that agree on the base-changed eigenvectors of an endomorphism `S` with
spanning eigenspaces are equal. -/
theorem eq_of_mulVec_eigenspace {κ' : Type*} {S : Module.End K (ι → K)}
    (hS : ⨆ α : K, S.eigenspace α = ⊤) {A B : Matrix κ' ι M}
    (h : ∀ α (v : ι → K), v ∈ S.eigenspace α →
      A *ᵥ (algebraMap K M ∘ v) = B *ᵥ (algebraMap K M ∘ v)) :
    A = B := by
  classical
  ext i j
  have key : A *ᵥ (algebraMap K M ∘ Pi.single j (1 : K)) =
      B *ᵥ (algebraMap K M ∘ Pi.single j (1 : K)) :=
    Submodule.iSup_induction (fun α ↦ S.eigenspace α)
      (motive := fun x ↦ A *ᵥ (algebraMap K M ∘ x) = B *ᵥ (algebraMap K M ∘ x))
      (by rw [hS]; trivial) h (by ext k; simp) fun u v hu hv ↦ by
      rw [show algebraMap K M ∘ (u + v) = algebraMap K M ∘ u + algebraMap K M ∘ v from
        funext fun _ ↦ map_add _ _ _, Matrix.mulVec_add, Matrix.mulVec_add, hu, hv]
  simpa only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.single_apply,
    apply_ite (algebraMap K M), map_one, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using congrFun key i

/-- Characterization of `semisimpleEval f S` by its action on eigenvectors of `S`. -/
theorem eq_semisimpleEval_iff {S : Module.End K (ι → K)}
    (hS : ⨆ α : K, S.eigenspace α = ⊤) (f : K → M) {A : Matrix ι ι M} :
    A = semisimpleEval f S ↔ ∀ α (v : ι → K), v ∈ S.eigenspace α →
      A *ᵥ (algebraMap K M ∘ v) = f α • (algebraMap K M ∘ v) :=
  ⟨fun h _ _ hv ↦ h ▸ semisimpleEval_mulVec_of_mem_eigenspace hS f hv, fun h ↦
    eq_of_mulVec_eigenspace hS fun α v hv ↦
      (h α v hv).trans (semisimpleEval_mulVec_of_mem_eigenspace hS f hv).symm⟩

/-- Evaluating the constant function `1` gives the identity matrix when the eigenspaces span. -/
theorem semisimpleEval_one {S : Module.End K (ι → K)} (hS : ⨆ α : K, S.eigenspace α = ⊤) :
    semisimpleEval (fun _ ↦ (1 : M)) S = 1 :=
  ((eq_semisimpleEval_iff hS _).mpr fun _ _ _ ↦ by simp).symm

/-- Spectral evaluation is multiplicative in the scalar function when the eigenspaces span. -/
theorem semisimpleEval_mul {S : Module.End K (ι → K)} (hS : ⨆ α : K, S.eigenspace α = ⊤)
    (f g : K → M) :
    semisimpleEval f S * semisimpleEval g S = semisimpleEval (fun α ↦ f α * g α) S :=
  (eq_semisimpleEval_iff hS _).mpr fun _ _ hv ↦ by
    rw [← Matrix.mulVec_mulVec, semisimpleEval_mulVec_of_mem_eigenspace hS g hv,
      Matrix.mulVec_smul, semisimpleEval_mulVec_of_mem_eigenspace hS f hv, smul_smul, mul_comm]

/-- Spectral evaluation commutes with `K`-algebra homomorphisms. -/
theorem map_semisimpleEval {M' : Type*} [CommRing M'] [Algebra K M'] (σ : M →ₐ[K] M')
    (f : K → M) (S : Module.End K (ι → K)) :
    (semisimpleEval f S).map σ = semisimpleEval (σ ∘ f) S := by
  ext i j; classical
  simp only [Matrix.map_apply, semisimpleEval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul, AlgHom.commutes, Function.comp_apply]

/-- A matrix intertwining two endomorphisms with spanning eigenspaces intertwines their spectral
evaluations. -/
theorem map_mul_semisimpleEval_eq_of_mul_eq [Fintype κ] [DecidableEq κ]
    {S₁ : Module.End K (ι → K)} {S₂ : Module.End K (κ → K)}
    (hS₁ : ⨆ α : K, S₁.eigenspace α = ⊤) (hS₂ : ⨆ α : K, S₂.eigenspace α = ⊤) (f : K → M)
    {H : Matrix κ ι K} (hH : H * LinearMap.toMatrix' S₁ = LinearMap.toMatrix' S₂ * H) :
    H.map (algebraMap K M) * semisimpleEval f S₁ =
      semisimpleEval f S₂ * H.map (algebraMap K M) :=
  eq_of_mulVec_eigenspace hS₁ fun α v hv ↦ by
    have hv₂ : H *ᵥ v ∈ S₂.eigenspace α := by
      rw [Module.End.mem_eigenspace_iff, ← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec, ← hH,
        ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Module.End.mem_eigenspace_iff.mp hv,
        Matrix.mulVec_smul]
    have hmap (w : ι → K) :
        H.map (algebraMap K M) *ᵥ (algebraMap K M ∘ w) = algebraMap K M ∘ (H *ᵥ w) :=
      funext fun i ↦ (RingHom.map_mulVec (algebraMap K M) H w i).symm
    rw [← Matrix.mulVec_mulVec, semisimpleEval_mulVec_of_mem_eigenspace hS₁ f hv,
      Matrix.mulVec_smul, hmap, ← Matrix.mulVec_mulVec, hmap,
      semisimpleEval_mulVec_of_mem_eigenspace hS₂ f hv₂]

/-- Spectral evaluation of a block-diagonal endomorphism is block diagonal. -/
theorem semisimpleEval_fromBlocks [Fintype κ] [DecidableEq κ] (f : K → M)
    {S₁ : Module.End K (ι → K)} {S₂ : Module.End K (κ → K)} {S : Module.End K (ι ⊕ κ → K)}
    (hS₁ : ⨆ α : K, S₁.eigenspace α = ⊤) (hS₂ : ⨆ α : K, S₂.eigenspace α = ⊤)
    (hmat : LinearMap.toMatrix' S =
      fromBlocks (LinearMap.toMatrix' S₁) 0 0 (LinearMap.toMatrix' S₂)) :
    fromBlocks (semisimpleEval f S₁) 0 0 (semisimpleEval f S₂) = semisimpleEval f S := by
  have hS : ⨆ α : K, S.eigenspace α = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu : u = Sum.elim (u ∘ Sum.inl) (0 : κ → K) + Sum.elim (0 : ι → K) (u ∘ Sum.inr) := by
      ext (i | k) <;> simp
    rw [hu]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.iSup_induction (fun α ↦ S₁.eigenspace α)
        (motive := fun v ↦ Sum.elim v (0 : κ → K) ∈ ⨆ α : K, S.eigenspace α)
        (by rw [hS₁]; trivial) (fun α v hv ↦ Submodule.mem_iSup_of_mem α ?_)
        (by convert Submodule.zero_mem _; ext (i | k) <;> rfl) (fun v w hv hw ↦ ?_)
      · rw [Module.End.mem_eigenspace_iff, ← LinearMap.toMatrix'_mulVec, hmat, fromBlocks_mulVec]
        ext (i | k)
        · simp [LinearMap.toMatrix'_mulVec, Module.End.mem_eigenspace_iff.mp hv]
        · simp
      · convert Submodule.add_mem _ hv hw using 1
        ext (i | k) <;> simp
    · refine Submodule.iSup_induction (fun α ↦ S₂.eigenspace α)
        (motive := fun v ↦ Sum.elim (0 : ι → K) v ∈ ⨆ α : K, S.eigenspace α)
        (by rw [hS₂]; trivial) (fun α v hv ↦ Submodule.mem_iSup_of_mem α ?_)
        (by convert Submodule.zero_mem _; ext (i | k) <;> rfl) (fun v w hv hw ↦ ?_)
      · rw [Module.End.mem_eigenspace_iff, ← LinearMap.toMatrix'_mulVec, hmat, fromBlocks_mulVec]
        ext (i | k)
        · simp
        · simp [LinearMap.toMatrix'_mulVec, Module.End.mem_eigenspace_iff.mp hv]
      · convert Submodule.add_mem _ hv hw using 1
        ext (i | k) <;> simp
  refine (eq_semisimpleEval_iff hS f).mpr fun α u hu ↦ ?_
  have hSu : fromBlocks (LinearMap.toMatrix' S₁) 0 0 (LinearMap.toMatrix' S₂) *ᵥ u = α • u := by
    rw [← hmat, LinearMap.toMatrix'_mulVec, Module.End.mem_eigenspace_iff.mp hu]
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add] at hSu
  have hu₁ : u ∘ Sum.inl ∈ S₁.eigenspace α := by
    rw [Module.End.mem_eigenspace_iff, ← LinearMap.toMatrix'_mulVec]
    ext i; simpa using congrFun hSu (Sum.inl i)
  have hu₂ : u ∘ Sum.inr ∈ S₂.eigenspace α := by
    rw [Module.End.mem_eigenspace_iff, ← LinearMap.toMatrix'_mulVec]
    ext k; simpa using congrFun hSu (Sum.inr k)
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  ext (i | k) <;> simpa [Function.comp_def] using
    congrFun (semisimpleEval_mulVec_of_mem_eigenspace (by assumption) f (by assumption)) _

end SpectralEval

end TauCeti
