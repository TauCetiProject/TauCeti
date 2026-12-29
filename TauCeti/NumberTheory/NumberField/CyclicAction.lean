/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.EmbeddingSplitting
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Eigenspaces of cyclic actions of a ring of integers

Let `L` be a number field and let `K` be a field of characteristic zero that receives all `[L : ℚ]`
embeddings of `L`. Let `ρ : 𝓞 L →+* End_K V` be an action on a vector space `V` over `K`. Suppose
that the orbit of some vector `v₀` spans `V` over `K`, that is, `V` is a cyclic module over
`K ⊗ 𝓞 L`. Let `V(σ) = RingHom.actionEigenspace ρ (σ.comp (algebraMap (𝓞 L) L))` be the eigenspace
at `σ`, and decompose `v₀` as the sum of its components `v_σ` in the eigenspaces. Then
`V(σ) = K v_σ`, so every embedding occurs in `V` at most once, and the nonzero components are a
basis of `V`.

## Main results

* `RingHom.finrank_actionEigenspace_eq_one`: a nonzero eigenspace is a line.
* `TauCeti.NumberField.exists_linearEquiv_actionEigenspace_of_span_eq_top`: the coordinates of `V`
  in the eigenspaces, in which `ρ a` is multiplication by `(σ a)_σ`.
* `RingHom.finrank_eq_natCard_actionEigenspace_ne_bot`: the dimension of `V` is the number of
  embeddings that occur in it.
-/

public section

open Module NumberField
open scoped TensorProduct

namespace TauCeti.NumberField

variable {L K V : Type*} [Field L] [Field K] [AddCommGroup V] [Module K V]

/-- The action of `K ⊗ 𝓞 L` on `V` that extends an action `ρ` of `𝓞 L`: this is
`TauCeti.tensorToModuleEnd` for the `𝓞 L`-module structure on `V` given by `ρ`. -/
private noncomputable def tensorEnd (ρ : 𝓞 L →+* Module.End K V) :
    K ⊗[ℤ] 𝓞 L →ₐ[K] Module.End K V :=
  letI := Module.compHom V ρ
  haveI : SMulCommClass (𝓞 L) K V := SMul.comp.smulCommClass ρ
  tensorToModuleEnd K (𝓞 L) V

private theorem tensorEnd_tmul (ρ : 𝓞 L →+* Module.End K V) (z : K) (a : 𝓞 L) (v : V) :
    tensorEnd ρ (z ⊗ₜ a) v = z • ρ a v :=
  letI := Module.compHom V ρ
  haveI : SMulCommClass (𝓞 L) K V := SMul.comp.smulCommClass ρ
  tensorToModuleEnd_tmul z a v

private theorem tensorEnd_one_tmul (ρ : 𝓞 L →+* Module.End K V) (a : 𝓞 L) (v : V) :
    tensorEnd ρ (1 ⊗ₜ a) v = ρ a v := by
  rw [tensorEnd_tmul, one_smul]

private theorem embeddingEval_one_tmul (σ : L →+* K) (a : 𝓞 L) :
    embeddingEval L K K σ (1 ⊗ₜ a) = σ (a : L) := by
  rw [embeddingEval_tmul, one_mul, embeddingRingHom_self_apply]

/-- On the eigenspace at `σ`, the algebra `K ⊗ 𝓞 L` acts through evaluation at `σ`. -/
private theorem tensorEnd_apply_of_mem {ρ : 𝓞 L →+* Module.End K V} {σ : L →+* K} {v : V}
    (hv : v ∈ ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L))) (t : K ⊗[ℤ] 𝓞 L) :
    tensorEnd ρ t v = embeddingEval L K K σ t • v := by
  let _ := Module.compHom V ρ
  have : SMulCommClass (𝓞 L) K V := SMul.comp.smulCommClass ρ
  -- `ρ` is the ring homomorphism of the module structure that it defines.
  have hρ : Module.toModuleEnd K (S := 𝓞 L) V = ρ := RingHom.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  rw [← hρ, RingHom.actionEigenspace_toModuleEnd] at hv
  exact tensorToModuleEnd_apply_of_mem_embeddingEigenspace hv t

variable [NumberField L] [CharZero K]

variable (hK : Fintype.card (L →+* K) = finrank ℚ L)

/-- The idempotent of `K ⊗ 𝓞 L` at an embedding. -/
private noncomputable abbrev idem (σ : L →+* K) : K ⊗[ℤ] 𝓞 L :=
  embeddingIdempotent hK (isUnit_cast_discr L K) σ

/-- The component of a vector in the eigenspace at an embedding. -/
private noncomputable def component (ρ : 𝓞 L →+* Module.End K V) (v₀ : V) (σ : L →+* K) : V :=
  tensorEnd ρ (idem hK σ) v₀

variable {ρ : 𝓞 L →+* Module.End K V} {v₀ : V} {σ : L →+* K}

private theorem tensorEnd_component (ρ : 𝓞 L →+* Module.End K V) (v₀ : V) (σ : L →+* K)
    (t : K ⊗[ℤ] 𝓞 L) :
    tensorEnd ρ t (component hK ρ v₀ σ) = embeddingEval L K K σ t • component hK ρ v₀ σ := by
  rw [component, ← mul_apply_eq_comp, ← map_mul, mul_embeddingIdempotent, map_smul,
    LinearMap.smul_apply]

private theorem tensorEnd_idem_apply (ρ : 𝓞 L →+* Module.End K V) (v₀ : V) (σ : L →+* K)
    (t : K ⊗[ℤ] 𝓞 L) :
    tensorEnd ρ (idem hK σ) (tensorEnd ρ t v₀) = embeddingEval L K K σ t • component hK ρ v₀ σ := by
  rw [← tensorEnd_component, component, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
    ← map_mul, mul_comm]

private theorem action_component (ρ : 𝓞 L →+* Module.End K V) (v₀ : V) (σ : L →+* K) (a : 𝓞 L) :
    ρ a (component hK ρ v₀ σ) = σ (a : L) • component hK ρ v₀ σ := by
  rw [← tensorEnd_one_tmul, tensorEnd_component, embeddingEval_one_tmul]

private theorem sum_component (ρ : 𝓞 L →+* Module.End K V) (v₀ : V) :
    ∑ σ, component hK ρ v₀ σ = v₀ := by
  have h := congrArg (fun t ↦ tensorEnd ρ t v₀) (completeOrthogonalIdempotents_embeddingIdempotent
    (R := K) hK (isUnit_cast_discr L K)).complete
  simpa only [map_sum, LinearMap.sum_apply, map_one, one_apply_eq_self, component] using h

private theorem action_eq_sum (ρ : 𝓞 L →+* Module.End K V) (v₀ : V) (a : 𝓞 L) :
    ρ a v₀ = ∑ σ : L →+* K, σ (a : L) • component hK ρ v₀ σ := by
  conv_lhs => rw [← sum_component hK ρ v₀, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ action_component hK ρ v₀ σ a

omit [NumberField L] [CharZero K] in
/-- If the orbit of `v₀` spans `V` over `K`, then `V` is a cyclic module over `K ⊗ 𝓞 L`. -/
private theorem exists_tensorEnd_eq
    (hv₀ : Submodule.span K (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) (v : V) :
    ∃ t, tensorEnd ρ t v₀ = v := by
  have h : Submodule.span K (Set.range fun a : 𝓞 L ↦ ρ a v₀) ≤
      LinearMap.range ((LinearMap.applyₗ v₀).comp (tensorEnd ρ).toLinearMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine LinearMap.mem_range.2 ⟨1 ⊗ₜ a, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
      tensorEnd_one_tmul]
  simpa only [LinearMap.mem_range, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    AlgHom.toLinearMap_apply] using h (hv₀ ▸ Submodule.mem_top (x := v))

/-- The eigenspace at `σ` is the line spanned by the component of `v₀`, or zero. -/
private theorem actionEigenspace_eq_span
    (hv₀ : Submodule.span K (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) (σ : L →+* K) :
    ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) = Submodule.span K {component hK ρ v₀ σ} := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · -- `K ⊗ 𝓞 L` acts on `v` through evaluation at `σ`, so the idempotent at `σ` fixes `v`.
    obtain ⟨t, ht⟩ := exists_tensorEnd_eq hv₀ v
    refine Submodule.mem_span_singleton.2 ⟨embeddingEval L K K σ t, ?_⟩
    rw [← tensorEnd_idem_apply, ht, tensorEnd_apply_of_mem hv,
      embeddingEval_embeddingIdempotent_self, one_smul]
  · rw [Submodule.span_singleton_le_iff_mem, RingHom.mem_actionEigenspace]
    exact action_component hK ρ v₀ σ

private theorem actionEigenspace_ne_bot_iff
    (hv₀ : Submodule.span K (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) :
    ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥ ↔ component hK ρ v₀ σ ≠ 0 := by
  rw [actionEigenspace_eq_span hK hv₀, Ne, Submodule.span_singleton_eq_bot]

/-- **Every embedding occurs at most once**: if the orbit of some vector spans `V` over `K`, a
nonzero eigenspace is a line. -/
theorem _root_.RingHom.finrank_actionEigenspace_eq_one (ρ : 𝓞 L →+* Module.End K V)
    (hK : Fintype.card (L →+* K) = finrank ℚ L) {σ : L →+* K}
    (h : ∃ v : V, Submodule.span K (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hσ : ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥) :
    finrank K (ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L))) = 1 := by
  obtain ⟨v₀, hv₀⟩ := h
  rw [actionEigenspace_eq_span hK hv₀,
    finrank_span_singleton ((actionEigenspace_ne_bot_iff hK hv₀).1 hσ)]

include hK in
/-- **Coordinates in the eigenspaces.** Let the orbit of `v₀` span `V` over `K`, and let `P` be the
predicate that an embedding occurs in `V`. There is an isomorphism of the functions on the
embeddings that occur with `V` that takes `(σ a)_σ` to `ρ a v₀`, for `a : 𝓞 L`, and multiplication
by `(σ a)_σ` to `ρ a`. -/
theorem exists_linearEquiv_actionEigenspace_of_span_eq_top
    (hv₀ : Submodule.span K (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) {P : (L →+* K) → Prop}
    (hP : ∀ σ, P σ ↔ ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥) :
    ∃ F : ({σ // P σ} → K) ≃ₗ[K] V, (∀ a : 𝓞 L, F (fun σ ↦ σ.val (a : L)) = ρ a v₀) ∧
      ∀ (a : 𝓞 L) (c : {σ // P σ} → K), F (fun σ ↦ σ.val (a : L) * c σ) = ρ a (F c) := by
  classical
  let _ := Fintype.ofFinite {σ // P σ}
  have hw (σ : L →+* K) : P σ ↔ component hK ρ v₀ σ ≠ 0 :=
    (hP σ).trans (actionEigenspace_ne_bot_iff hK hv₀)
  -- The components outside `P` vanish, so sums over all embeddings are sums over `P`.
  have hsum (c : (L →+* K) → K) :
      ∑ σ : {σ // P σ}, c σ • component hK ρ v₀ σ = ∑ σ, c σ • component hK ρ v₀ σ := by
    rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) fun σ ↦ c σ • component hK ρ v₀ σ]
    exact Finset.sum_filter_of_ne fun σ _ h ↦ (hw σ).2 (right_ne_zero_of_smul h)
  let f := Fintype.linearCombination K fun σ : {σ // P σ} ↦ component hK ρ v₀ σ
  have hf (c : {σ // P σ} → K) : f c = ∑ σ, c σ • component hK ρ v₀ σ :=
    Fintype.linearCombination_apply ..
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun c hc ↦ funext fun τ ↦ ?_
    -- The idempotent at `τ` isolates the coordinate at `τ`.
    have h : tensorEnd ρ (idem hK τ.val) (f c) = c τ • component hK ρ v₀ τ := by
      rw [hf, map_sum]
      refine (Finset.sum_eq_single τ (fun σ _ hσ ↦ ?_) (by simp)).trans ?_
      · rw [map_smul, tensorEnd_component, embeddingEval_embeddingIdempotent_of_ne _ _
          fun h ↦ hσ (Subtype.ext h), zero_smul, smul_zero]
      · rw [map_smul, tensorEnd_component, embeddingEval_embeddingIdempotent_self, one_smul]
    rw [hc, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_right ((hw τ).1 τ.property)
  have hsurj : Function.Surjective f := fun v ↦ by
    obtain ⟨t, rfl⟩ := exists_tensorEnd_eq hv₀ v
    refine ⟨fun σ ↦ embeddingEval L K K σ.val t, ?_⟩
    rw [hf, hsum fun σ ↦ embeddingEval L K K σ t]
    conv_rhs => rw [← sum_component hK ρ v₀, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ (tensorEnd_component hK ρ v₀ σ t).symm
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨.ofBijective f hbij, fun a ↦ ?_, fun a c ↦ ?_⟩
  · rw [LinearEquiv.ofBijective_apply, hf, hsum fun σ ↦ σ (a : L), action_eq_sum]
  · rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply, hf, hf, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, action_component, smul_smul, mul_comm]

/-- The dimension of `V` is the number of embeddings that occur in it, if the orbit of some vector
spans `V` over `K`. -/
theorem _root_.RingHom.finrank_eq_natCard_actionEigenspace_ne_bot (ρ : 𝓞 L →+* Module.End K V)
    (hK : Fintype.card (L →+* K) = finrank ℚ L)
    (h : ∃ v : V, Submodule.span K (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤) :
    finrank K V =
      Nat.card {σ : L →+* K // ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥} := by
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨F, -, -⟩ := exists_linearEquiv_actionEigenspace_of_span_eq_top hK hv₀
    (P := fun σ : L →+* K ↦ ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥) fun _ ↦ Iff.rfl
  let _ := Fintype.ofFinite {σ : L →+* K // ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥}
  rw [← F.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end TauCeti.NumberField
