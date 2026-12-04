/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity

/-!
# Density of tensor products of Schwartz functions

Let `D` and `E` be finite-dimensional real normed spaces. The tensor products
`(t, x) ↦ ψ t * u x` of complex Schwartz functions `ψ` on `D` and `u` on `E`
(`SchwartzMap.prodSMul`) span a dense subspace of `𝓢(D × E, ℂ)`. It is enough to let `ψ` and
`u` run through sets whose spans are dense. Iterating, for a finite type `ι` the products
`v ↦ ∏ᵢ φ i (v i)` (`SchwartzMap.piProd`) span a dense subspace of `𝓢(ι → E, ℂ)`.

Consequently a continuous linear map on `𝓢(D × E, ℂ)`, for instance a tempered distribution, is
determined by its values on the tensor products.

## Main declarations

* `SchwartzMap.dense_span_prodSMul`: the tensor products `ψ ⊗ u` span a dense subspace of
  `𝓢(D × E, ℂ)`.
* `SchwartzMap.dense_span_image2_prodSMul`: the same with `ψ` and `u` restricted to sets with
  dense spans.
* `SchwartzMap.dense_span_range_piProd`: the products `∏ᵢ φ i (v i)` span a dense subspace of
  `𝓢(ι → E, ℂ)`.
* `SchwartzMap.dense_span_image_compCLMOfContinuousLinearEquiv`: linear changes of variables
  preserve the density of a span.
* `SchwartzMap.ext_prodSMul`: a continuous linear map on `𝓢(D × E, ℂ)` is determined by its
  values on tensor products.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §5.1 and §7.1.
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapter 51
  (`𝓢(ℝᵐ) ⊗̂ 𝓢(ℝⁿ) = 𝓢(ℝᵐ⁺ⁿ)`).
-/

public section

noncomputable section

open Set Function TopologicalSpace
open scoped SchwartzMap Distributions

namespace SchwartzMap

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A complex Schwartz function lies in a closed complex subspace as soon as every real
compactly supported Schwartz function, read as a complex one, does. -/
private theorem mem_of_forall_hasCompactSupport {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {W : Submodule ℂ 𝓢(X, ℂ)}
    (hW : IsClosed (W : Set 𝓢(X, ℂ)))
    (h : ∀ g : 𝓢(X, ℝ), HasCompactSupport g → g.postcompCLM Complex.ofRealCLM ∈ W)
    (f : 𝓢(X, ℂ)) : f ∈ W := by
  have hreal (g : 𝓢(X, ℝ)) : g.postcompCLM Complex.ofRealCLM ∈ W :=
    (dense_hasCompactSupport (E := X) (F := ℝ)).induction h
      (hW.preimage (postcompCLM Complex.ofRealCLM).continuous) g
  rw [← postcompCLM_re_add_I_smul_im f]
  exact W.add_mem (hreal _) (W.smul_mem _ (hreal _))

/-- A real test function on an open subset of `X`, read as a complex Schwartz function on `X`. -/
private def realTestFunction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ω : Opens X) :
    𝓓(Ω, ℝ) →L[ℝ] 𝓢(X, ℂ) :=
  (postcompCLM Complex.ofRealCLM).comp (TestFunction.toSchwartzMapCLM ℝ)

@[simp]
private theorem realTestFunction_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Opens X) (φ : 𝓓(Ω, ℝ)) (x : X) : realTestFunction Ω φ x = φ x := by
  simp [realTestFunction]

/-- **Density of tensor products of Schwartz functions.** For finite-dimensional real normed
spaces `D` and `E`, the tensor products `(t, x) ↦ ψ t * u x` of complex Schwartz functions span a
dense subspace of `𝓢(D × E, ℂ)`. -/
theorem dense_span_prodSMul :
    Dense (Submodule.span ℂ (range fun p : 𝓢(D, ℂ) × 𝓢(E, ℂ) ↦ prodSMul p.1 p.2) :
      Set 𝓢(D × E, ℂ)) := by
  -- Real compactly supported Schwartz functions are real test functions on `D × E`, which are
  -- limits of sums of tensor products of real test functions (`dense_span_prodSMulCLM`).
  set S := Submodule.span ℂ (range fun p : 𝓢(D, ℂ) × 𝓢(E, ℂ) ↦ prodSMul p.1 p.2)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  refine mem_of_forall_hasCompactSupport S.isClosed_topologicalClosure fun g hg ↦ ?_
  have hV : ((⊤ : Opens (D × E)) : Set (D × E)) =
      ((⊤ : Opens D) : Set D) ×ˢ ((⊤ : Opens E) : Set E) := by
    simp
  set R := realTestFunction (⊤ : Opens (D × E))
  have key (φ : 𝓓((⊤ : Opens (D × E)), ℝ)) : R φ ∈ S.topologicalClosure := by
    refine (TestFunction.dense_span_prodSMulCLM hV).induction (P := fun φ ↦ R φ ∈ _)
      (fun φ hφ ↦ ?_) (S.isClosed_topologicalClosure.preimage R.continuous) φ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨ψ, χ⟩, rfl⟩ := hx
      refine S.le_topologicalClosure (Submodule.subset_span
        ⟨(realTestFunction ⊤ χ, realTestFunction ⊤ ψ), ?_⟩)
      ext z
      simp [R, mul_comm]
    | zero => exact (map_zero R).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact (map_add R x y).symm ▸ add_mem hx hy
    | smul a x _ hx => exact (map_smul R a x).symm ▸ Submodule.smul_of_tower_mem _ a hx
  convert key (g.toTestFunction hg (by simp)) using 1
  ext x
  simp [R]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- The tensor product `ψ ⊗ u` of complex Schwartz functions is `u ⊗ ψ` read through the swap
`D × E ≃ E × D`. -/
private theorem prodSMul_eq_compCLM_prodComm (ψ : 𝓢(D, ℂ)) (u : 𝓢(E, ℂ)) :
    prodSMul ψ u = compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ D E)
      (prodSMul u ψ) := by
  ext z
  simp [mul_comm]

/-- **Density of tensor products, with restricted factors.** If the spans of `A ⊆ 𝓢(D, ℂ)` and of
`B ⊆ 𝓢(E, ℂ)` are dense, then the tensor products `ψ ⊗ u` with `ψ ∈ A` and `u ∈ B` span a dense
subspace of `𝓢(D × E, ℂ)`. -/
theorem dense_span_image2_prodSMul {A : Set 𝓢(D, ℂ)} {B : Set 𝓢(E, ℂ)}
    (hA : Dense (Submodule.span ℂ A : Set 𝓢(D, ℂ)))
    (hB : Dense (Submodule.span ℂ B : Set 𝓢(E, ℂ))) :
    Dense (Submodule.span ℂ (image2 prodSMul A B) : Set 𝓢(D × E, ℂ)) := by
  set S := Submodule.span ℂ (image2 prodSMul A B)
  have hS : IsClosed (S.topologicalClosure : Set 𝓢(D × E, ℂ)) := S.isClosed_topologicalClosure
  -- First vary `u` with `ψ ∈ A` fixed, then vary `ψ`.
  have h₁ {ψ : 𝓢(D, ℂ)} (hψ : ψ ∈ A) (u : 𝓢(E, ℂ)) : prodSMul ψ u ∈ S.topologicalClosure := by
    have hc := hS.preimage (prodSMulCLM ψ).continuous
    simp only [Set.preimage, prodSMulCLM_apply] at hc
    refine hB.induction (P := fun u ↦ prodSMul ψ u ∈ S.topologicalClosure) (fun u hu ↦ ?_) hc u
    induction hu using Submodule.span_induction with
    | mem u hu => exact S.le_topologicalClosure (Submodule.subset_span (mem_image2_of_mem hψ hu))
    | zero => exact (prodSMul_zero (E := E) (F := ℂ) ψ).symm ▸ zero_mem _
    | add u v _ _ hu hv => exact (prodSMul_add ψ u v).symm ▸ add_mem hu hv
    | smul c u _ hu => exact (prodSMul_smul ψ c u).symm ▸ Submodule.smul_mem _ c hu
  have h₂ (ψ : 𝓢(D, ℂ)) (u : 𝓢(E, ℂ)) : prodSMul ψ u ∈ S.topologicalClosure := by
    have hc : Continuous fun ψ : 𝓢(D, ℂ) ↦ prodSMul ψ u := by
      simp_rw [prodSMul_eq_compCLM_prodComm _ u, ← prodSMulCLM_apply]
      fun_prop
    refine hA.induction (P := fun ψ ↦ prodSMul ψ u ∈ S.topologicalClosure) (fun ψ hψ ↦ ?_)
      (hS.preimage hc) ψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ => exact h₁ hψ u
    | zero => exact (zero_prodSMul (D := D) (𝕜 := ℂ) u).symm ▸ zero_mem _
    | add ψ φ _ _ hψ hφ => exact (add_prodSMul ψ φ u).symm ▸ add_mem hψ hφ
    | smul c ψ _ hψ => exact (smul_prodSMul c ψ u).symm ▸ Submodule.smul_mem _ c hψ
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← Submodule.dense_iff_topologicalClosure_eq_top.1 (dense_span_prodSMul (D := D) (E := E))]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hS
  rintro _ ⟨p, rfl⟩
  exact h₂ p.1 p.2

/-- **Uniqueness on tensor products.** A continuous linear map on `𝓢(D × E, ℂ)`, with values in a
Hausdorff space, is determined by its values on the tensor products `ψ ⊗ u`. -/
theorem ext_prodSMul {G : Type*} [AddCommMonoid G] [Module ℂ G] [TopologicalSpace G] [T2Space G]
    {T₁ T₂ : 𝓢(D × E, ℂ) →L[ℂ] G}
    (h : ∀ (ψ : 𝓢(D, ℂ)) (u : 𝓢(E, ℂ)), T₁ (prodSMul ψ u) = T₂ (prodSMul ψ u)) : T₁ = T₂ :=
  ContinuousLinearMap.ext_on dense_span_prodSMul <| by rintro _ ⟨p, rfl⟩; exact h p.1 p.2

/-- **Linear changes of variables preserve dense spans.** If `A ⊆ 𝓢(Y, ℂ)` has a dense span, so
does its image under `f ↦ f ∘ e` for a continuous linear equivalence `e : X ≃L[ℝ] Y`. -/
theorem dense_span_image_compCLMOfContinuousLinearEquiv {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    {A : Set 𝓢(Y, ℂ)} (hA : Dense (Submodule.span ℂ A : Set 𝓢(Y, ℂ))) :
    Dense (Submodule.span ℂ (compCLMOfContinuousLinearEquiv ℂ e '' A) : Set 𝓢(X, ℂ)) := by
  set T := compCLMOfContinuousLinearEquiv (F := ℂ) ℂ e
  have hT : Surjective T := fun f ↦ ⟨compCLMOfContinuousLinearEquiv ℂ e.symm f, by ext; simp [T]⟩
  have hTA : (Submodule.span ℂ (T '' A) : Set 𝓢(X, ℂ)) = T '' Submodule.span ℂ A :=
    congrArg SetLike.coe (Submodule.span_image (T : 𝓢(Y, ℂ) →ₗ[ℂ] 𝓢(X, ℂ)))
  rw [hTA]
  exact hT.denseRange.dense_image T.continuous hA

variable (E) in
/-- **Density of products over a finite type.** For a finite type `ι`, the products
`v ↦ ∏ᵢ φ i (v i)` of complex Schwartz functions on `E` span a dense subspace of
`𝓢(ι → E, ℂ)`. -/
theorem dense_span_range_piProd (ι : Type*) [Fintype ι] :
    Dense (Submodule.span ℂ (range (piProd : (ι → 𝓢(E, ℂ)) → 𝓢(ι → E, ℂ))) :
      Set 𝓢(ι → E, ℂ)) := by
  refine Finite.induction_empty_option (P := fun ι ↦ ∀ [Fintype ι],
    Dense (Submodule.span ℂ (range (piProd : (ι → 𝓢(E, ℂ)) → 𝓢(ι → E, ℂ))) :
      Set 𝓢(ι → E, ℂ))) ?_ ?_ ?_ ι
  · intro α β e h _
    have : Fintype α := Fintype.ofEquiv β e.symm
    refine (dense_span_image_compCLMOfContinuousLinearEquiv
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ E) e).symm h).mono
      (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    refine ⟨φ ∘ e.symm, ?_⟩
    ext u
    simp only [piProd_apply, compCLMOfContinuousLinearEquiv_apply, comp_apply,
      ContinuousLinearEquiv.piCongrLeft_symm_apply]
    rw [← e.prod_comp]
    simp
  · intro _
    refine dense_univ.mono fun f _ ↦ ?_
    have hf : f = f default • piProd (fun i : PEmpty ↦ i.elim) := by
      ext u
      simp [Subsingleton.elim u default]
    rw [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro α _ h inst
    obtain rfl := Subsingleton.elim inst instFintypeOption
    have hU : Dense (Submodule.span ℂ (univ : Set 𝓢(E, ℂ)) : Set 𝓢(E, ℂ)) := by
      simp [dense_univ]
    refine (dense_span_image_compCLMOfContinuousLinearEquiv
      (ContinuousLinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option α ↦ E))
      (dense_span_image2_prodSMul hU h)).mono (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨a, -, _, ⟨ψ, rfl⟩, rfl⟩, rfl⟩
    refine ⟨fun o ↦ o.elim a ψ, ?_⟩
    ext u
    simp [Fintype.prod_option]

end SchwartzMap
