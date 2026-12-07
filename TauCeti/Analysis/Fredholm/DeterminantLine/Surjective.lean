/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Gluing

/-!
# Stabilization and gluing of surjective operators, read on their kernels

The determinant line `det (ker D) ⊗ (det (F ⧸ range D))^*` of a surjective operator `D` is the
determinant line of its kernel (`LinearMap.detLineEquivOfSurjective`), so an orientation of it is
an orientation of `ker D`, given by an ordered basis. The determinant-line isomorphisms of
transport, stabilization and gluing (`LinearMap.detLineCongr`,
`ContinuousLinearMap.detLineStabilizationEquiv`, `ContinuousLinearMap.detLineGluingEquiv`) are
built from cokernels and stabilized operators. This file computes them on kernels when the
operators are onto and the stabilizing spaces are zero-dimensional, as for regular pieces
stabilized by the zero maps on `Unit`.

* **Transport.** Along a commuting square of isomorphisms between surjective maps, transport of
  determinant lines is transport of the kernel lines along the restricted isomorphism
  (`LinearMap.detLineEquivOfSurjective_detLineCongr`,
  `LinearMap.detLineCongr_detLineEquivOfSurjective_symm`).
* **Stabilization by no directions.** If `Λ` is zero-dimensional and `D₁.coprod D₂` is onto, then
  `D₁` is onto (`ContinuousLinearMap.surjective_of_surjective_coprod_of_finrank_eq_zero`), the
  embedding `x ↦ (x, 0)` identifies the kernels
  (`ContinuousLinearMap.finrank_ker_coprod_of_finrank_eq_zero`), and the normalized
  stabilization isomorphism sends `(u₁, 0) ∧ ⋯ ∧ (uₙ, 0)` to `u₁ ∧ ⋯ ∧ uₙ`
  (`ContinuousLinearMap.detLineStabilizationEquiv_tmul_of_finrank_eq_zero`, and in the form used
  for gluing `detLineEquivOfSurjective_symm_eq_detLineStabilizationEquiv_of_finrank_eq_zero`, in
  the namespace `ContinuousLinearMap`).
  The trivializations of the determinant lines of zero-dimensional spaces multiply to that of
  their product (`TauCeti.detLineDualProdEquiv_detLineEquivOfFinrankEqZero`).
* **Gluing surjective operators.** If moreover the glued operator `D` is onto, then gluing along
  an isomorphism `g : K₁ × K₂ ≃ K` of stabilized kernels sends the orientation `a₁ ∧ ⋯ ∧ aₙ` of
  `ker D₁` and `b₁ ∧ ⋯ ∧ bₘ` of `ker D₂` to the orientation of `ker D` given by the glued basis
  `g (a₁, 0), …, g (aₙ, 0), g (0, b₁), …, g (0, bₘ)`, in this order and with no sign
  (`ContinuousLinearMap.coe_detLineEquivOfSurjective_detLineGluingEquiv_symm_tmul_symm`).

So for regular pieces the glued orientation is the one of the glued kernel basis. This is how
orientations of zero- and one-dimensional moduli spaces, which are kernels of surjective linearized
operators, are compared at their broken ends.

## Main results

* `ContinuousLinearMap.detLineStabilizationEquiv_tmul_of_finrank_eq_zero`: the normalized
  stabilization isomorphism of a surjective operator by a zero-dimensional space, on kernels.
* `ContinuousLinearMap.coe_detLineEquivOfSurjective_detLineGluingEquiv_symm_tmul_symm`: the gluing
  isomorphism of surjective operators with zero-dimensional stabilizers, on kernel bases.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles and stabilization).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines of surjective operators).
-/

public section

open Module TensorProduct

namespace TauCeti

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [FiniteDimensional K V₁] [FiniteDimensional K V₂]

/-- **Trivializations of determinant lines of zero-dimensional spaces multiply.** For
zero-dimensional `V₁` and `V₂`, the product (`TauCeti.detLineDualProdEquiv`) of the trivializations
of `det V₁` and `det V₂` (`TauCeti.detLineEquivOfFinrankEqZero`), each the functional taking the
value `1` at the empty exterior product, is the trivialization of `det (V₁ × V₂)`. -/
theorem detLineDualProdEquiv_detLineEquivOfFinrankEqZero (h₁ : finrank K V₁ = 0)
    (h₂ : finrank K V₂ = 0) (h : finrank K (V₁ × V₂) = 0) :
    detLineDualProdEquiv K V₁ V₂ ((detLineEquivOfFinrankEqZero h₁).toLinearMap ⊗ₜ
      (detLineEquivOfFinrankEqZero h₂).toLinearMap) =
      (detLineEquivOfFinrankEqZero h).toLinearMap := by
  refine LinearMap.ext fun t ↦ ?_
  obtain ⟨t, rfl⟩ := (detLineProdEquiv K V₁ V₂).surjective t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c₁ c₂ =>
    obtain ⟨r₁, rfl⟩ : ∃ r : K, c₁ = r • exteriorPower.ιMulti K _ 0 :=
      ⟨_, (detLineEquivOfFinrankEqZero_smul_ιMulti h₁ c₁ 0).symm⟩
    obtain ⟨r₂, rfl⟩ : ∃ r : K, c₂ = r • exteriorPower.ιMulti K _ 0 :=
      ⟨_, (detLineEquivOfFinrankEqZero_smul_ιMulti h₂ c₂ 0).symm⟩
    -- The product of the empty exterior products is the empty exterior product.
    have h0 : detLineProdEquiv K V₁ V₂
        (exteriorPower.ιMulti K _ 0 ⊗ₜ exteriorPower.ιMulti K _ 0) =
          exteriorPower.ιMulti K _ 0 := by
      refine Subtype.ext ?_
      rw [coe_detLineProdEquiv_tmul_eq_mul, exteriorPower.ιMulti_apply_coe,
        exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
        ExteriorAlgebra.ιMulti_of_eq_zero h, ExteriorAlgebra.ιMulti_of_eq_zero h₁,
        ExteriorAlgebra.ιMulti_of_eq_zero h₂, map_one, map_one, one_mul]
    rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, map_smul, detLineDualProdEquiv_tmul_apply,
      h0]
    simp [detLineEquivOfFinrankEqZero_ιMulti]

end TauCeti

namespace LinearMap

variable {R M N M' N' : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}

/-- **Transport between surjective maps, on kernels.** For surjective `f` and `g` and a commuting
square `g ∘ e₁ = e₂ ∘ f` of linear isomorphisms, the transport of determinant lines along the
square (`LinearMap.detLineCongr`), read on kernels through `LinearMap.detLineEquivOfSurjective`, is
the transport of the kernel line along the restriction of `e₁` to kernels: the cokernels are zero
and contribute nothing. -/
theorem detLineEquivOfSurjective_detLineCongr (hf : Function.Surjective f)
    (hg : Function.Surjective g) (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (y : f.detLine) :
    detLineEquivOfSurjective hg (f.detLineCongr e₁ e₂ h y) =
      LinearEquiv.detLineCongr
        (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h))
        (detLineEquivOfSurjective hf y) := by
  obtain ⟨x, rfl⟩ := (detLineEquivOfSurjective hf).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, detLineEquivOfSurjective_symm_apply hf x _ 0
      (TauCeti.detLineEquivOfFinrankEqZero_ιMulti
        (finrank_quotient_range_eq_zero_of_surjective hf) 0), detLineCongr_tmul,
    detLineEquivOfSurjective_tmul_ιMulti hg _ _ 0]
  simp [LinearEquiv.detLineCongr_symm, TauCeti.detLineEquivOfFinrankEqZero_ιMulti]

/-- `LinearMap.detLineEquivOfSurjective_detLineCongr` for the inverse of the identification of
`det f` with the determinant line of `ker f`. -/
theorem detLineCongr_detLineEquivOfSurjective_symm (hf : Function.Surjective f)
    (hg : Function.Surjective g) (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (x : TauCeti.detLine R (ker f)) :
    f.detLineCongr e₁ e₂ h ((detLineEquivOfSurjective hf).symm x) =
      (detLineEquivOfSurjective hg).symm (LinearEquiv.detLineCongr
        (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)) x) := by
  rw [LinearEquiv.eq_symm_apply, detLineEquivOfSurjective_detLineCongr hf hg,
    LinearEquiv.apply_symm_apply]

end LinearMap

namespace ContinuousLinearMap

section Stabilization

variable {𝕜 E Λ F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F] {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F}
  [FiniteDimensional 𝕜 Λ]

/-- **A stabilization by no directions.** If `Λ` is zero-dimensional and `D₁.coprod D₂` is onto,
then so is `D₁`, since `D₂` is zero. -/
theorem surjective_of_surjective_coprod_of_finrank_eq_zero
    (h : Function.Surjective (D₁.coprod D₂)) (hΛ : finrank 𝕜 Λ = 0) : Function.Surjective D₁ := by
  have : Subsingleton Λ := Module.finrank_zero_iff.mp hΛ
  intro y
  obtain ⟨⟨x, l⟩, rfl⟩ := h y
  exact ⟨x, by simp [Subsingleton.elim l 0]⟩

variable (D₁ D₂) in
/-- **The kernel of a stabilization by no directions.** If `Λ` is zero-dimensional, the embedding
`x ↦ (x, 0)` (`ContinuousLinearMap.kerCoprodHom`) of the kernel of `D₁` into that of
`D₁.coprod D₂` is onto, so the two kernels have the same dimension. -/
theorem finrank_ker_coprod_of_finrank_eq_zero (hΛ : finrank 𝕜 Λ = 0) :
    finrank 𝕜 (D₁.coprod D₂).ker = finrank 𝕜 D₁.ker := by
  have : Subsingleton Λ := Module.finrank_zero_iff.mp hΛ
  refine (LinearEquiv.ofBijective (kerCoprodHom D₁ D₂ : D₁.ker →ₗ[𝕜] (D₁.coprod D₂).ker)
    ⟨kerCoprodHom_injective D₁ D₂, fun v ↦ ?_⟩).finrank_eq.symm
  have hv : v ∈ LinearMap.range (kerCoprodHom D₁ D₂ : D₁.ker →ₗ[𝕜] (D₁.coprod D₂).ker) := by
    rw [range_kerCoprodHom]
    exact Subsingleton.elim _ _
  exact hv

variable [FiniteDimensional 𝕜 D₁.ker]

/-- **Stabilizing a surjective operator by no directions.** If `Λ` is zero-dimensional and
`D₁.coprod D₂` is onto, then `D₁` is onto and its determinant line is the determinant line of its
kernel (`LinearMap.detLineEquivOfSurjective`). The normalized stabilization isomorphism sends
`(u₁, 0) ∧ ⋯ ∧ (uₙ, 0)` tensored with `φ` to `u₁ ∧ ⋯ ∧ uₙ`, multiplied by the value of `φ` at the
empty exterior product of `Λ`. -/
theorem detLineStabilizationEquiv_tmul_of_finrank_eq_zero
    (h : Function.Surjective (D₁.coprod D₂)) (hΛ : finrank 𝕜 Λ = 0)
    (u : Fin (finrank 𝕜 D₁.ker) → D₁.ker) {β : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker}
    (hβ : (β : ExteriorAlgebra 𝕜 (D₁.coprod D₂).ker) =
      ExteriorAlgebra.ιMulti 𝕜 _ (kerCoprodHom D₁ D₂ ∘ u))
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) (w : Fin (finrank 𝕜 Λ) → Λ) :
    detLineStabilizationEquiv D₁ D₂ h (β ⊗ₜ φ) =
      φ (exteriorPower.ιMulti 𝕜 _ w) •
        (LinearMap.detLineEquivOfSurjective
          (surjective_of_surjective_coprod_of_finrank_eq_zero h hΛ)).symm
          (exteriorPower.ιMulti 𝕜 _ u) := by
  have hD₁ := surjective_of_surjective_coprod_of_finrank_eq_zero h hΛ
  have hcoker : finrank 𝕜 (F ⧸ D₁.range) = 0 :=
    LinearMap.finrank_quotient_range_eq_zero_of_surjective (f := (D₁ : E →ₗ[𝕜] F)) hD₁
  have hrange : finrank 𝕜 (parameterProj D₁ D₂).range = 0 :=
    Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans hΛ.le)
  simp only [detLineStabilizationEquiv_apply, hΛ, mul_zero, pow_zero, one_smul]
  apply (LinearMap.detLineEquivOfSurjective hD₁).injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  -- The cokernel of `D₁` is zero, so reading `det D₁` as `det (ker D₁)` evaluates the dual factor
  -- at the empty exterior product, whatever empty family of parameters gives it.
  set z : Fin (finrank 𝕜 (F ⧸ D₁.range)) → Λ := fun _ ↦ 0
  have hread : ∀ t : (D₁ : E →ₗ[𝕜] F).detLine, LinearMap.detLineEquivOfSurjective hD₁ t =
      TensorProduct.rid 𝕜 _ ((Dual.eval 𝕜 _
        (exteriorPower.ιMulti 𝕜 _ (parameterToCoker D₁ D₂ ∘ z))).lTensor _ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x ψ =>
      rw [LinearMap.detLineEquivOfSurjective_tmul_ιMulti hD₁ x ψ (parameterToCoker D₁ D₂ ∘ z)]
      simp
  rw [hread, detLineCoprodEquiv_tmul h u (fun _ ↦ 0) z (γ := exteriorPower.ιMulti 𝕜 _ w)]
  · rw [hβ, TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right hrange]
  · rw [exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero hΛ,
      TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero (by rw [hrange, hcoker])]

/-- **The determinant line of a surjective operator through a stabilization by no directions.**
Under the hypotheses of `ContinuousLinearMap.detLineStabilizationEquiv_tmul_of_finrank_eq_zero`,
an orientation `x = u₁ ∧ ⋯ ∧ uₙ` of `ker D₁`, read in `det D₁`, is the image under the normalized
stabilization isomorphism of `(u₁, 0) ∧ ⋯ ∧ (uₙ, 0)` tensored with the trivialization of the
determinant line of the zero-dimensional `Λ` (`TauCeti.detLineEquivOfFinrankEqZero`). The family
`u` may have any length `n` equal to `dim ker D₁`, and the elements are given in the exterior
algebra. -/
theorem detLineEquivOfSurjective_symm_eq_detLineStabilizationEquiv_of_finrank_eq_zero
    (h : Function.Surjective (D₁.coprod D₂)) (hΛ : finrank 𝕜 Λ = 0) {n : ℕ}
    (hn : finrank 𝕜 D₁.ker = n) (u : Fin n → D₁.ker) {x : TauCeti.detLine 𝕜 D₁.ker}
    (hx : (x : ExteriorAlgebra 𝕜 D₁.ker) = ExteriorAlgebra.ιMulti 𝕜 n u)
    {β : TauCeti.detLine 𝕜 (D₁.coprod D₂).ker}
    (hβ : (β : ExteriorAlgebra 𝕜 (D₁.coprod D₂).ker) =
      ExteriorAlgebra.ιMulti 𝕜 n (kerCoprodHom D₁ D₂ ∘ u)) :
    (LinearMap.detLineEquivOfSurjective
        (surjective_of_surjective_coprod_of_finrank_eq_zero h hΛ)).symm x =
      detLineStabilizationEquiv D₁ D₂ h
        (β ⊗ₜ (TauCeti.detLineEquivOfFinrankEqZero hΛ).toLinearMap) := by
  have ex : x = exteriorPower.ιMulti 𝕜 _ (u ∘ Fin.cast hn) :=
    Subtype.ext (by rw [hx, exteriorPower.ιMulti_apply_coe,
      TauCeti.ExteriorAlgebra.ιMulti_comp_cast])
  rw [ex, detLineStabilizationEquiv_tmul_of_finrank_eq_zero h hΛ _ (by
      rw [hβ, ← Function.comp_assoc, TauCeti.ExteriorAlgebra.ιMulti_comp_cast hn]) _ 0,
    LinearEquiv.coe_toLinearMap, TauCeti.detLineEquivOfFinrankEqZero_ιMulti, one_smul]

end Stabilization

section Gluing

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {𝕜 E₁ S₁ F₁ E₂ S₂ F₂ E F : Type*} [Field 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup S₁] [Module 𝕜 S₁] [TopologicalSpace S₁]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [ContinuousAdd F₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup S₂] [Module 𝕜 S₂] [TopologicalSpace S₂]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [ContinuousAdd F₂]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E₁ →L[𝕜] F₁} {ι₁ : S₁ →L[𝕜] F₁} {D₂ : E₂ →L[𝕜] F₂} {ι₂ : S₂ →L[𝕜] F₂}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 S₁]
  [FiniteDimensional 𝕜 D₂.ker] [FiniteDimensional 𝕜 S₂]
  {D : E →L[𝕜] F} {j : S₁ × S₂ →L[𝕜] F}

/-- **Gluing surjective operators, on kernel bases.** Let the stabilizing spaces `S₁` and `S₂` be
zero-dimensional and the stabilized operators `D₁.coprod ι₁`, `D₂.coprod ι₂` and `D.coprod j` be
onto, so that `D₁`, `D₂` and `D` are onto and their determinant lines are those of their kernels.
Let `x₁ = a₁ ∧ ⋯ ∧ aₙ` and `x₂ = b₁ ∧ ⋯ ∧ bₘ` be elements of the determinant lines of `ker D₁` and
`ker D₂`, with `n = dim ker D₁` and `m = dim ker D₂`, and let `u` be the glued family:
`(u i, 0) = g (aᵢ, 0)` for the first `n` indices and `(u i, 0) = g (0, bᵢ)` for the last `m`, where
`(a, 0)` and `(b, 0)` are the images of `a ∈ ker D₁` and `b ∈ ker D₂` in the stabilized kernels.
Then the gluing isomorphism along `g` sends `x₁ ⊗ x₂` to `u₁ ∧ ⋯ ∧ uₙ₊ₘ`, with no sign. -/
theorem coe_detLineEquivOfSurjective_detLineGluingEquiv_symm_tmul_symm
    (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂)) (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (hS₁ : finrank 𝕜 S₁ = 0) (hS₂ : finrank 𝕜 S₂ = 0) {n m : ℕ} (hn : finrank 𝕜 D₁.ker = n)
    (hm : finrank 𝕜 D₂.ker = m) {x₁ : TauCeti.detLine 𝕜 D₁.ker} {x₂ : TauCeti.detLine 𝕜 D₂.ker}
    (a : Fin n → D₁.ker) (b : Fin m → D₂.ker)
    (hx₁ : (x₁ : ExteriorAlgebra 𝕜 D₁.ker) = ExteriorAlgebra.ιMulti 𝕜 n a)
    (hx₂ : (x₂ : ExteriorAlgebra 𝕜 D₂.ker) = ExteriorAlgebra.ιMulti 𝕜 m b)
    (u : Fin (n + m) → D.ker)
    (hu : ∀ i, kerCoprodHom D j (u i) =
      g (Fin.append (LinearMap.inl 𝕜 _ _ ∘ kerCoprodHom D₁ ι₁ ∘ a)
        (LinearMap.inr 𝕜 _ _ ∘ kerCoprodHom D₂ ι₂ ∘ b) i)) :
    (LinearMap.detLineEquivOfSurjective (surjective_of_surjective_coprod_of_finrank_eq_zero h
        (by rw [Module.finrank_prod, hS₁, hS₂]))
      (detLineGluingEquiv h₁ h₂ h g
        ((LinearMap.detLineEquivOfSurjective
          (surjective_of_surjective_coprod_of_finrank_eq_zero h₁ hS₁)).symm x₁ ⊗ₜ
          (LinearMap.detLineEquivOfSurjective
            (surjective_of_surjective_coprod_of_finrank_eq_zero h₂ hS₂)).symm x₂)) :
        ExteriorAlgebra 𝕜 D.ker) =
      ExteriorAlgebra.ιMulti 𝕜 (n + m) u := by
  have : FiniteDimensional 𝕜 (D.coprod j).ker := g.finiteDimensional
  have := finiteDimensional_ker_of_finiteDimensional_ker_coprod D j
  have hS : finrank 𝕜 (S₁ × S₂) = 0 := by rw [Module.finrank_prod, hS₁, hS₂]
  -- The kernels of the pieces, and of `D`, are their stabilized kernels.
  have hnm : finrank 𝕜 D.ker = n + m := by
    rw [← finrank_ker_coprod_of_finrank_eq_zero D j hS, ← g.finrank_eq, Module.finrank_prod,
      finrank_ker_coprod_of_finrank_eq_zero D₁ ι₁ hS₁,
      finrank_ker_coprod_of_finrank_eq_zero D₂ ι₂ hS₂, hn, hm]
  obtain ⟨β₁, hβ₁⟩ := TauCeti.exists_detLine_coe_eq_ιMulti
    ((finrank_ker_coprod_of_finrank_eq_zero D₁ ι₁ hS₁).trans hn) (kerCoprodHom D₁ ι₁ ∘ a)
  obtain ⟨β₂, hβ₂⟩ := TauCeti.exists_detLine_coe_eq_ιMulti
    ((finrank_ker_coprod_of_finrank_eq_zero D₂ ι₂ hS₂).trans hm) (kerCoprodHom D₂ ι₂ ∘ b)
  obtain ⟨x, hx⟩ := TauCeti.exists_detLine_coe_eq_ιMulti hnm u
  -- The transported product is the exterior product of the glued family, read in the stabilized
  -- kernel of `D`.
  have hβ : ((g.detLineCongr (TauCeti.detLineProdEquiv 𝕜 _ _ (β₁ ⊗ₜ β₂)) :
      TauCeti.detLine 𝕜 (D.coprod j).ker) : ExteriorAlgebra 𝕜 (D.coprod j).ker) =
      ExteriorAlgebra.ιMulti 𝕜 _ (kerCoprodHom D j ∘ u) := by
    rw [LinearEquiv.coe_detLineCongr, TauCeti.coe_detLineProdEquiv_tmul_eq_mul, hβ₁, hβ₂,
      ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.ιMulti_mul_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
    exact congrArg _ (funext fun i ↦ (hu i).symm)
  rw [detLineEquivOfSurjective_symm_eq_detLineStabilizationEquiv_of_finrank_eq_zero h₁ hS₁ hn a
      hx₁ hβ₁,
    detLineEquivOfSurjective_symm_eq_detLineStabilizationEquiv_of_finrank_eq_zero h₂ hS₂ hm b
      hx₂ hβ₂, detLineGluingEquiv_detLineStabilizationEquiv_tmul]
  simp only [hS₁, zero_mul, pow_zero, one_smul]
  rw [TauCeti.detLineTensorDualProdEquiv_tmul, LinearEquiv.rTensor_tmul,
    TauCeti.detLineDualProdEquiv_detLineEquivOfFinrankEqZero hS₁ hS₂ hS,
    ← detLineEquivOfSurjective_symm_eq_detLineStabilizationEquiv_of_finrank_eq_zero h hS hnm u hx
      hβ, LinearEquiv.apply_symm_apply, hx]

end Gluing

end ContinuousLinearMap
