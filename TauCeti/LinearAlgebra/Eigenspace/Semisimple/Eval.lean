/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.LinearMap.EqOn
import TauCeti.LinearAlgebra.Submodule.Prod.Basic

/-!
# Spectral evaluation for diagonalizable endomorphisms

Given a scalar function `f : K → M` into a commutative `K`-algebra `M` and an endomorphism
`S : Module.End K (ι → K)`, when the generalized eigenspaces of `S` span `ι → K`,
`TauCeti.semisimpleEval f S` is the matrix acting by `f α` on each generalized `α`-eigenspace
of `S` (and `0` otherwise). When the ordinary eigenspaces span, this matrix is uniquely
characterized by its action on eigenvectors and respects multiplication, intertwiners, and
block-diagonal direct sums. This applies when `S` is semisimple and its minimal polynomial splits
over `K` (`Module.End.IsSemisimple.iSup_eigenspace_eq_top_of_splits`).
`AlgHom.map_semisimpleEval` gives scalar extension for arbitrary endomorphisms.
-/

public section

namespace TauCeti

open Matrix

section SpectralEval

variable {K M : Type*} [Field K] [CommRing M] [Algebra K M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- When the generalized eigenspaces of `S : Module.End K (ι → K)` span `ι → K`, the matrix
acting by `f α` on each generalized `α`-eigenspace of `S` (and `0` otherwise).
When the ordinary eigenspaces span, their eigenvectors determine this matrix uniquely.
Spectral evaluation commutes with algebra homomorphisms for every `S`. -/
noncomputable def semisimpleEval (f : K → M) (S : Module.End K (ι → K)) : Matrix ι ι M :=
  ∑ α ∈ (minpoly K S).roots.toFinset,
    f α • (LinearMap.toMatrix' (Module.End.scalarOn S (Pi.single α 1))).map (algebraMap K M)

/-- Explicit spectral-projection formula for `semisimpleEval`. -/
theorem semisimpleEval_def [DecidableEq K] (f : K → M) (S : Module.End K (ι → K)) :
    semisimpleEval f S =
      ∑ α ∈ (minpoly K S).roots.toFinset,
        f α • (LinearMap.toMatrix' (Module.End.scalarOn S (Pi.single α 1))).map
          (algebraMap K M) := by
  unfold semisimpleEval
  convert rfl

/-- If the generalized eigenspaces of `S` do not span, then `semisimpleEval f S` is `0`. -/
theorem semisimpleEval_eq_zero {S : Module.End K (ι → K)}
    (hS : ⨆ α : K, S.maxGenEigenspace α ≠ ⊤) (f : K → M) :
    semisimpleEval f S = 0 := by
  classical
  rw [semisimpleEval_def]
  simp [Module.End.scalarOn_eq_zero hS]

/-- When the generalized eigenspaces of `S` span, `semisimpleEval f S` scales every generalized
`α`-eigenvector by `f α`. -/
theorem semisimpleEval_mulVec_of_mem_maxGenEigenspace {S : Module.End K (ι → K)}
    (hS : ⨆ α : K, S.maxGenEigenspace α = ⊤) (f : K → M) {α : K} {v : ι → K}
    (hv : v ∈ S.maxGenEigenspace α) :
    semisimpleEval f S *ᵥ (algebraMap K M ∘ v) = f α • (algebraMap K M ∘ v) := by
  classical
  rcases eq_or_ne v 0 with rfl | hv₀
  · ext i; simp
  have hα : α ∈ (minpoly K S).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (.of_finite K S))]
    have hgen : S.HasGenEigenvalue α (S.maxGenEigenspaceIndex α) := by
      rw [Module.End.hasGenEigenvalue_iff, ← Module.End.maxGenEigenspace_eq]
      exact (S.maxGenEigenspace α).ne_bot_iff.mpr ⟨v, hv, hv₀⟩
    exact Module.End.hasEigenvalue_iff_isRoot.mp
      (Module.End.hasEigenvalue_of_hasGenEigenvalue hgen)
  rw [semisimpleEval_def, Matrix.sum_mulVec]
  refine (Finset.sum_eq_single α (fun β _ hβα ↦ ?_) (fun h ↦ absurd hα h)).trans ?_
  · rw [Matrix.smul_mulVec, ← funext ((algebraMap K M).map_mulVec _ v),
      LinearMap.toMatrix'_mulVec, Module.End.scalarOn_apply hS _ hv, Pi.single_apply]
    ext i; simp [hβα.symm]
  · rw [Matrix.smul_mulVec, ← funext ((algebraMap K M).map_mulVec _ v),
      LinearMap.toMatrix'_mulVec, Module.End.scalarOn_apply hS _ hv,
      Pi.single_eq_same, one_smul]
    ext i; simp

/-- When the eigenspaces of `S` span, `semisimpleEval f S` scales every `α`-eigenvector by
`f α`. -/
theorem semisimpleEval_mulVec_of_mem_eigenspace {S : Module.End K (ι → K)}
    (hS : ⨆ α : K, S.eigenspace α = ⊤) (f : K → M) {α : K} {v : ι → K}
    (hv : v ∈ S.eigenspace α) :
    semisimpleEval f S *ᵥ (algebraMap K M ∘ v) = f α • (algebraMap K M ∘ v) :=
  semisimpleEval_mulVec_of_mem_maxGenEigenspace
    (top_le_iff.mp <| hS.symm.le.trans <|
      iSup_mono fun _ ↦ Module.End.eigenspace_le_maxGenEigenspace)
    f (Module.End.eigenspace_le_maxGenEigenspace hv)

omit [DecidableEq ι] in
/-- Two matrices over `M` that agree on the base-changed eigenvectors of an endomorphism `S` with
spanning eigenspaces are equal. -/
theorem eq_of_mulVec_eigenspace {κ' : Type*} {S : Module.End K (ι → K)}
    (hS : ⨆ α : K, S.eigenspace α = ⊤) {A B : Matrix κ' ι M}
    (h : ∀ α (v : ι → K), v ∈ S.eigenspace α →
      A *ᵥ (algebraMap K M ∘ v) = B *ᵥ (algebraMap K M ∘ v)) :
    A = B := by
  classical
  have hlin : (A.mulVecLin.restrictScalars K).comp (Pi.algebraMap ι K M) =
      (B.mulVecLin.restrictScalars K).comp (Pi.algebraMap ι K M) :=
    LinearMap.ext_of_iSup_eq_top hS h
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  have hsingle : Pi.algebraMap ι K M (Pi.single j (1 : K)) = Pi.single j (1 : M) := by
    simpa only [Pi.algebraMap, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def, map_one] using
      (Pi.single_op (fun _ ↦ algebraMap K M) (fun _ ↦ map_zero (algebraMap K M)) j (1 : K)).symm
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
    hsingle] using LinearMap.congr_fun hlin (Pi.single j 1)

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
theorem _root_.AlgHom.map_semisimpleEval {M' : Type*} [CommRing M'] [Algebra K M'] (σ : M →ₐ[K] M')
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
    rw [← Matrix.mulVec_mulVec, semisimpleEval_mulVec_of_mem_eigenspace hS₁ f hv,
      Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← funext ((algebraMap K M).map_mulVec H v),
      ← Function.comp_def, semisimpleEval_mulVec_of_mem_eigenspace hS₂ f hv₂]

/-- Spectral evaluation of a block-diagonal endomorphism is block diagonal. -/
theorem semisimpleEval_fromBlocks [Fintype κ] [DecidableEq κ] (f : K → M)
    {S₁ : Module.End K (ι → K)} {S₂ : Module.End K (κ → K)} {S : Module.End K (ι ⊕ κ → K)}
    (hS₁ : ⨆ α : K, S₁.eigenspace α = ⊤) (hS₂ : ⨆ α : K, S₂.eigenspace α = ⊤)
    (hmat : LinearMap.toMatrix' S =
      fromBlocks (LinearMap.toMatrix' S₁) 0 0 (LinearMap.toMatrix' S₂)) :
    semisimpleEval f S = fromBlocks (semisimpleEval f S₁) 0 0 (semisimpleEval f S₂) := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ K K
  have he₁ (w : ι ⊕ κ → K) : (e w).1 = w ∘ Sum.inl :=
    funext (LinearEquiv.sumArrowLequivProdArrow_apply_fst w)
  have he₂ (w : ι ⊕ κ → K) : (e w).2 = w ∘ Sum.inr :=
    funext (LinearEquiv.sumArrowLequivProdArrow_apply_snd w)
  have hinter (u : ι ⊕ κ → K) : e (S u) = S₁.prodMap S₂ (e u) := by
    have hSu : S u = fromBlocks (LinearMap.toMatrix' S₁) 0 0 (LinearMap.toMatrix' S₂) *ᵥ u := by
      rw [← hmat, LinearMap.toMatrix'_mulVec]
    ext i <;> simp [e, hSu, fromBlocks_mulVec, LinearMap.toMatrix'_mulVec, he₁, he₂]
  have heig (α : K) :
      S.eigenspace α = ((S₁.eigenspace α).prod (S₂.eigenspace α)).comap e.toLinearMap := by
    rw [eigenspace_eq_comap_of_intertwine hinter α, Module.End.eigenspace_prodMap]
  have hS : ⨆ α : K, S.eigenspace α = ⊤ := by
    simp_rw [heig, Submodule.comap_equiv_eq_map_symm]
    rw [← Submodule.map_iSup, TauCeti.iSup_prod_submodule, hS₁, hS₂, Submodule.prod_top,
      Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]
  refine ((eq_semisimpleEval_iff hS f).mpr fun α u hu ↦ ?_).symm
  have hu' : e u ∈ (S₁.eigenspace α).prod (S₂.eigenspace α) := by simpa [heig] using hu
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  ext (i | k)
  · simpa [Function.comp_def, he₁] using
      congrFun (semisimpleEval_mulVec_of_mem_eigenspace hS₁ f hu'.1) i
  · simpa [Function.comp_def, he₂] using
      congrFun (semisimpleEval_mulVec_of_mem_eigenspace hS₂ f hu'.2) k

end SpectralEval

end TauCeti
