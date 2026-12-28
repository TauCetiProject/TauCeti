/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.NumberTheory.NumberField.EmbeddingSplitting
import TauCeti.NumberTheory.NumberField.CMType.RealTensor
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# The CM type of a lattice with an action of a ring of integers

Let `L` be a number field and let `ρ : 𝓞 L →+* End_ℂ V` be an action of its ring of integers on a
complex vector space `V` with `[L : ℚ] = 2 dim V`, for instance on the tangent space at zero of a
complex abelian variety. Suppose that `ρ` preserves a subgroup `Λ` of rank `2 dim V` that spans `V`
over `ℝ`. Then the embeddings `σ : L →+* ℂ` through which `𝓞 L` acts on a line of `V` form a CM type
`Φ` of `L`. Each of them has a one-dimensional eigenspace, and there is an isomorphism
`V ≃ ℂ^Φ` that carries `ρ a` to multiplication by `(φ a)_φ` and `Λ` to the image
`{(φ b)_φ | b ∈ 𝔟}` of a nonzero fractional ideal `𝔟` of `L`. No assumption on `L` is needed: it
follows that `L` is totally complex.

The proof uses a vector `v ≠ 0` of `Λ`. The vectors `ρ a v` span `V` over `ℝ`. Decompose `v` as the
sum of its components `v_σ` in the eigenspaces; then `V(σ) = ℂ v_σ`. If `v_σ` and `v_(conj σ)` were
both nonzero, the coordinate at `conj σ` would be the complex conjugate of the coordinate at `σ` on
the vectors `ρ a v`, hence on their real span `V`, which is impossible for `ℂ`-linear coordinates.
So at most one embedding of each conjugate pair occurs, and counting dimensions shows that exactly
one does.

## Main definitions

* `TauCeti.CMType.actionEigenspace ρ σ`: the subspace of `V` on which `𝓞 L` acts through `σ`.
* `TauCeti.CMType.ofAction`: the CM type of an action with a vector whose orbit spans `V` over `ℝ`.
* `TauCeti.CMType.standardAction Φ`: the action of `𝓞 L` on `ℂ^Φ` by multiplication by `(φ a)_φ`.

## Main results

* `TauCeti.CMType.span_range_action_eq_top`: for a lattice `Λ` as above and `v ≠ 0` in `Λ`, the
  orbit of `v` spans `V` over `ℝ`.
* `TauCeti.CMType.finrank_actionEigenspace`: the eigenspaces have dimension at most one.
* `TauCeti.CMType.exists_linearEquiv_mem_iff`: the isomorphism `V ≃ ℂ^Φ` and the fractional ideal
  of `Λ`.
* `TauCeti.CMType.exists_rational_linearEquiv`: `ℚ ⊗ Λ` is one-dimensional over `L`.
* `TauCeti.CMType.ofAction_standardAction`: the CM type of the standard action on `ℂ^Φ` is `Φ`.

## References

* G. Kings and J. Sprang, *Eisenstein-Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, Ann. of Math. 202 (2025); arXiv:1912.03657v4,
  Proposition 1.11, pp. 10–11, and Remark 4.4, p. 48.
-/

public section

open Module NumberField TauCeti.NumberField
open scoped ComplexConjugate TensorProduct nonZeroDivisors

namespace TauCeti.CMType

variable {L : Type*} [Field L] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ### Eigenspaces -/

/-- The **eigenspace** `V(σ)` of an action `ρ` of `𝓞 L` on a complex vector space `V` at an
embedding `σ`: the largest subspace on which every `a : 𝓞 L` acts as the scalar `σ a`. -/
def actionEigenspace (ρ : 𝓞 L →+* Module.End ℂ V) (σ : L →+* ℂ) : Submodule ℂ V :=
  ⨅ a : 𝓞 L, Module.End.eigenspace (ρ a) (σ (a : L))

@[simp]
theorem mem_actionEigenspace {ρ : 𝓞 L →+* Module.End ℂ V} {σ : L →+* ℂ} {v : V} :
    v ∈ actionEigenspace ρ σ ↔ ∀ a : 𝓞 L, ρ a v = σ (a : L) • v := by
  simp only [actionEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- The complex number by which `a : 𝓞 L` acts on the eigenspace at `σ` is `σ a`. -/
private theorem embeddingRingHom_complex_apply (σ : L →+* ℂ) (a : 𝓞 L) :
    embeddingRingHom L ℂ ℂ σ a = σ (a : L) :=
  (embeddingRingHom_apply L ℂ ℂ σ a).trans (RingOfIntegers.mapRingHom_apply σ a)

/-- For an `𝓞 L`-module structure on `V` that commutes with the complex scalars, the eigenspace is
`TauCeti.NumberField.embeddingEigenspace`. -/
theorem actionEigenspace_toModuleEnd [Module (𝓞 L) V] [SMulCommClass (𝓞 L) ℂ V] (σ : L →+* ℂ) :
    actionEigenspace (Module.toModuleEnd ℂ (S := 𝓞 L) V) σ = embeddingEigenspace L ℂ ℂ V σ := by
  ext v
  rw [mem_actionEigenspace, mem_embeddingEigenspace]
  exact forall_congr' fun a ↦ by rw [embeddingRingHom_complex_apply]; exact Iff.rfl

/-! ### Actions with a vector whose orbit spans over the real numbers -/

section Cyclic

/-- The action of `ℂ ⊗ 𝓞 L` on `V` that extends an action of `𝓞 L`. -/
private noncomputable def tensorEnd (ρ : 𝓞 L →+* Module.End ℂ V) :
    ℂ ⊗[ℤ] 𝓞 L →ₐ[ℂ] Module.End ℂ V :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) ρ.toIntAlgHom fun z a ↦ by
    rw [Algebra.ofId_apply]
    exact Algebra.commute_algebraMap_left z _

private theorem tensorEnd_tmul (ρ : 𝓞 L →+* Module.End ℂ V) (z : ℂ) (a : 𝓞 L) (v : V) :
    tensorEnd ρ (z ⊗ₜ a) v = z • ρ a v := by
  rw [tensorEnd, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, RingHom.toIntAlgHom_apply,
    mul_apply_eq_comp, Module.algebraMap_end_apply]

variable [NumberField L]

variable (L) in
private theorem isUnit_discr_complex : IsUnit ((discr L : ℤ) : ℂ) :=
  .mk0 _ (Int.cast_ne_zero.2 (discr_ne_zero L))

/-- The idempotent of `ℂ ⊗ 𝓞 L` at an embedding. -/
private noncomputable abbrev idem (σ : L →+* ℂ) : ℂ ⊗[ℤ] 𝓞 L :=
  embeddingIdempotent (Embeddings.card L ℂ) (isUnit_discr_complex L) σ

/-- The component of a vector in the eigenspace at an embedding. -/
private noncomputable def component (ρ : 𝓞 L →+* Module.End ℂ V) (v₀ : V) (σ : L →+* ℂ) : V :=
  tensorEnd ρ (idem σ) v₀

variable {ρ : 𝓞 L →+* Module.End ℂ V} {v₀ : V} {σ : L →+* ℂ}

private theorem tensorEnd_component (ρ : 𝓞 L →+* Module.End ℂ V) (v₀ : V) (σ : L →+* ℂ)
    (t : ℂ ⊗[ℤ] 𝓞 L) :
    tensorEnd ρ t (component ρ v₀ σ) = embeddingEval L ℂ ℂ σ t • component ρ v₀ σ := by
  rw [component, ← mul_apply_eq_comp, ← map_mul, mul_embeddingIdempotent, map_smul,
    LinearMap.smul_apply]

private theorem tensorEnd_idem_apply (ρ : 𝓞 L →+* Module.End ℂ V) (v₀ : V) (σ : L →+* ℂ)
    (t : ℂ ⊗[ℤ] 𝓞 L) :
    tensorEnd ρ (idem σ) (tensorEnd ρ t v₀) = embeddingEval L ℂ ℂ σ t • component ρ v₀ σ := by
  rw [← tensorEnd_component, component, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
    ← map_mul, mul_comm]

private theorem action_component (ρ : 𝓞 L →+* Module.End ℂ V) (v₀ : V) (σ : L →+* ℂ) (a : 𝓞 L) :
    ρ a (component ρ v₀ σ) = σ (a : L) • component ρ v₀ σ := by
  have h := tensorEnd_component ρ v₀ σ (1 ⊗ₜ a)
  rwa [tensorEnd_tmul, one_smul, embeddingEval_tmul, one_mul, embeddingRingHom_complex_apply] at h

private theorem sum_component (ρ : 𝓞 L →+* Module.End ℂ V) (v₀ : V) :
    ∑ σ, component ρ v₀ σ = v₀ := by
  have h := congrArg (fun t ↦ tensorEnd ρ t v₀) (completeOrthogonalIdempotents_embeddingIdempotent
    (R := ℂ) (Embeddings.card L ℂ) (isUnit_discr_complex L)).complete
  simpa only [map_sum, LinearMap.sum_apply, map_one, one_apply_eq_self, component] using h

private theorem action_eq_sum (ρ : 𝓞 L →+* Module.End ℂ V) (v₀ : V) (a : 𝓞 L) :
    ρ a v₀ = ∑ σ : L →+* ℂ, σ (a : L) • component ρ v₀ σ := by
  conv_lhs => rw [← sum_component ρ v₀, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ action_component ρ v₀ σ a

omit [NumberField L] in
/-- If the orbit of `v₀` spans `V` over `ℝ`, then `V` is a cyclic module over `ℂ ⊗ 𝓞 L`. -/
private theorem exists_tensorEnd_eq
    (hv₀ : Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) (v : V) :
    ∃ t, tensorEnd ρ t v₀ = v := by
  let W : Submodule ℂ V := LinearMap.range (LinearMap.applyₗ v₀ ∘ₗ (tensorEnd ρ).toLinearMap)
  have hW : (⊤ : Submodule ℝ V) ≤ W.restrictScalars ℝ := by
    rw [← hv₀, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨1 ⊗ₜ a, (tensorEnd_tmul ρ 1 a v₀).trans (one_smul ℂ _)⟩
  exact hW (Submodule.mem_top (x := v))

/-- The eigenspace at `σ` is the line spanned by the component of `v₀`, or zero. -/
private theorem actionEigenspace_eq_span
    (hv₀ : Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) (σ : L →+* ℂ) :
    actionEigenspace ρ σ = Submodule.span ℂ {component ρ v₀ σ} := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · -- `ℂ ⊗ 𝓞 L` acts on `v` through evaluation at `σ`, so the idempotent at `σ` fixes `v`.
    have h (t : ℂ ⊗[ℤ] 𝓞 L) : tensorEnd ρ t v = embeddingEval L ℂ ℂ σ t • v := by
      induction t using TensorProduct.inductionOn with
      | tmul z a =>
        rw [tensorEnd_tmul, mem_actionEigenspace.1 hv a, embeddingEval_tmul,
          embeddingRingHom_complex_apply, smul_smul]
      | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, map_add, add_smul]
    obtain ⟨t, ht⟩ := exists_tensorEnd_eq hv₀ v
    refine Submodule.mem_span_singleton.2 ⟨embeddingEval L ℂ ℂ σ t, ?_⟩
    rw [← tensorEnd_idem_apply, ht, h, embeddingEval_embeddingIdempotent_self, one_smul]
  · rw [Submodule.span_singleton_le_iff_mem, mem_actionEigenspace]
    exact action_component ρ v₀ σ

private theorem actionEigenspace_ne_bot_iff
    (hv₀ : Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) :
    actionEigenspace ρ σ ≠ ⊥ ↔ component ρ v₀ σ ≠ 0 := by
  rw [actionEigenspace_eq_span hv₀, Ne, Submodule.span_singleton_eq_bot]

/-- **Every embedding occurs at most once**: if the orbit of some vector spans `V` over `ℝ`, a
nonzero eigenspace is a line. -/
theorem finrank_actionEigenspace
    (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hσ : actionEigenspace ρ σ ≠ ⊥) : finrank ℂ (actionEigenspace ρ σ) = 1 := by
  obtain ⟨v₀, hv₀⟩ := h
  rw [actionEigenspace_eq_span hv₀, finrank_span_singleton ((actionEigenspace_ne_bot_iff hv₀).1 hσ)]

/-- **Coordinates in the eigenspaces.** Let the orbit of `v₀` span `V` over `ℝ`, and let `P` be the
predicate that an embedding occurs in `V`. There is an isomorphism of the functions on the
embeddings that occur with `V` that takes `(σ a)_σ` to `ρ a v₀`, for `a : 𝓞 L`, and multiplication
by `(σ a)_σ` to `ρ a`. -/
theorem exists_linearEquiv_of_span_eq_top
    (hv₀ : Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) {P : (L →+* ℂ) → Prop}
    (hP : ∀ σ, P σ ↔ actionEigenspace ρ σ ≠ ⊥) :
    ∃ F : ({σ // P σ} → ℂ) ≃ₗ[ℂ] V, (∀ a : 𝓞 L, F (fun σ ↦ σ.val (a : L)) = ρ a v₀) ∧
      ∀ (a : 𝓞 L) (c : {σ // P σ} → ℂ), F (fun σ ↦ σ.val (a : L) * c σ) = ρ a (F c) := by
  classical
  let _ := Fintype.ofFinite {σ // P σ}
  have hw (σ : L →+* ℂ) : P σ ↔ component ρ v₀ σ ≠ 0 :=
    (hP σ).trans (actionEigenspace_ne_bot_iff hv₀)
  -- The components outside `P` vanish, so sums over all embeddings are sums over `P`.
  have hsum (c : (L →+* ℂ) → ℂ) :
      ∑ σ : {σ // P σ}, c σ • component ρ v₀ σ = ∑ σ, c σ • component ρ v₀ σ := by
    rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) fun σ ↦ c σ • component ρ v₀ σ]
    exact Finset.sum_filter_of_ne fun σ _ h ↦ (hw σ).2 (right_ne_zero_of_smul h)
  let f := Fintype.linearCombination ℂ fun σ : {σ // P σ} ↦ component ρ v₀ σ
  have hf (c : {σ // P σ} → ℂ) : f c = ∑ σ, c σ • component ρ v₀ σ :=
    Fintype.linearCombination_apply ..
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun c hc ↦ funext fun τ ↦ ?_
    -- The idempotent at `τ` isolates the coordinate at `τ`.
    have h : tensorEnd ρ (idem τ.val) (f c) = c τ • component ρ v₀ τ := by
      rw [hf, map_sum]
      refine (Finset.sum_eq_single τ (fun σ _ hσ ↦ ?_) (by simp)).trans ?_
      · rw [map_smul, tensorEnd_component, embeddingEval_embeddingIdempotent_of_ne _ _
          fun h ↦ hσ (Subtype.ext h), zero_smul, smul_zero]
      · rw [map_smul, tensorEnd_component, embeddingEval_embeddingIdempotent_self, one_smul]
    rw [hc, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_right ((hw τ).1 τ.property)
  have hsurj : Function.Surjective f := fun v ↦ by
    obtain ⟨t, rfl⟩ := exists_tensorEnd_eq hv₀ v
    refine ⟨fun σ ↦ embeddingEval L ℂ ℂ σ.val t, ?_⟩
    rw [hf, hsum fun σ ↦ embeddingEval L ℂ ℂ σ t]
    conv_rhs => rw [← sum_component ρ v₀, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ (tensorEnd_component ρ v₀ σ t).symm
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨.ofBijective f hbij, fun a ↦ ?_, fun a c ↦ ?_⟩
  · rw [LinearEquiv.ofBijective_apply, hf, hsum fun σ ↦ σ (a : L), action_eq_sum]
  · rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply, hf, hf, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, action_component, smul_smul, mul_comm]

/-- The dimension of `V` is the number of embeddings that occur in it. -/
theorem finrank_eq_natCard_of_span_eq_top
    (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤) :
    finrank ℂ V = Nat.card {σ // actionEigenspace ρ σ ≠ ⊥} := by
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨F, -, -⟩ := exists_linearEquiv_of_span_eq_top hv₀ (P := (actionEigenspace ρ · ≠ ⊥))
    fun _ ↦ Iff.rfl
  let _ := Fintype.ofFinite {σ // actionEigenspace ρ σ ≠ ⊥}
  rw [← F.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- A coordinate at an embedding that occurs: a linear form taking the value `σ a` at `ρ a v₀`. -/
private theorem exists_linearMap_action_eq (hσ : component ρ v₀ σ ≠ 0) :
    ∃ p : V →ₗ[ℂ] ℂ, ∀ a : 𝓞 L, p (ρ a v₀) = σ (a : L) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hσ
  refine ⟨(f (component ρ v₀ σ))⁻¹ • f ∘ₗ tensorEnd ρ (idem σ), fun a ↦ ?_⟩
  have h : tensorEnd ρ (idem σ) (ρ a v₀) = σ (a : L) • component ρ v₀ σ := by
    have h := tensorEnd_idem_apply ρ v₀ σ (1 ⊗ₜ a)
    rwa [tensorEnd_tmul, one_smul, embeddingEval_tmul, one_mul,
      embeddingRingHom_complex_apply] at h
  rw [LinearMap.smul_apply, LinearMap.comp_apply, h, map_smul, smul_eq_mul, smul_eq_mul,
    mul_left_comm, inv_mul_cancel₀ hf, mul_one]

/-- An embedding and its conjugate do not both occur. -/
private theorem component_star_eq_zero
    (hv₀ : Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤)
    (hσ : component ρ v₀ σ ≠ 0) : component ρ v₀ (star σ) = 0 := by
  by_contra hσ'
  obtain ⟨p, hp⟩ := exists_linearMap_action_eq hσ
  obtain ⟨q, hq⟩ := exists_linearMap_action_eq hσ'
  -- `q` is the complex conjugate of `p` on the orbit of `v₀`, hence on its real span `V`.
  have hpq : q.restrictScalars ℝ =
      Complex.conjAe.toLinearMap ∘ₗ p.restrictScalars ℝ := by
    refine LinearMap.ext_on hv₀ ?_
    rintro _ ⟨a, rfl⟩
    exact ((hq a).trans (RingHom.star_apply σ _)).trans (congrArg conj (hp a)).symm
  have hp1 : p v₀ = 1 := by simpa using hp 1
  have hq1 : q v₀ = 1 := by simpa using hq 1
  -- At `i v₀` the two `ℂ`-linear forms take the value `i`, which is not its own conjugate.
  have h : q (Complex.I • v₀) = conj (p (Complex.I • v₀)) :=
    LinearMap.congr_fun hpq (Complex.I • v₀)
  rw [map_smul, map_smul, hp1, hq1, smul_eq_mul, mul_one, Complex.conj_I] at h
  exact Complex.I_ne_zero (CharZero.eq_neg_self_iff.1 h)

/-- **Exactly one embedding of each conjugate pair occurs** in `V`, if the orbit of some vector
spans `V` over `ℝ` and `[L : ℚ] = 2 dim V`. -/
theorem actionEigenspace_star_ne_bot_iff
    (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hdim : finrank ℚ L = 2 * finrank ℂ V) :
    actionEigenspace ρ (star σ) ≠ ⊥ ↔ ¬actionEigenspace ρ σ ≠ ⊥ := by
  classical
  have hcard := finrank_eq_natCard_of_span_eq_top h
  obtain ⟨v₀, hv₀⟩ := h
  have hdisj (τ : L →+* ℂ) (hτ : actionEigenspace ρ τ ≠ ⊥) : ¬actionEigenspace ρ (star τ) ≠ ⊥ := by
    rw [actionEigenspace_ne_bot_iff hv₀] at hτ ⊢
    exact not_not.2 (component_star_eq_zero hv₀ hτ)
  refine ⟨fun h h' ↦ hdisj σ h' h, fun hσ ↦ ?_⟩
  -- The embeddings that occur and their conjugates are disjoint and make up half of all each.
  let S : Finset (L →+* ℂ) := {τ | actionEigenspace ρ τ ≠ ⊥}
  have hS (τ : L →+* ℂ) : τ ∈ S ↔ actionEigenspace ρ τ ≠ ⊥ := by simp [S]
  have hScard : S.card = finrank ℂ V := by
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hST : Disjoint S (S.image star) := by
    refine Finset.disjoint_left.2 fun τ hτ hτ' ↦ ?_
    obtain ⟨τ', hs, rfl⟩ := Finset.mem_image.1 hτ'
    exact hdisj τ' ((hS τ').1 hs) ((hS _).1 hτ)
  have huniv : S ∪ S.image star = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hST, Finset.card_image_of_injective _ star_injective, hScard,
      Embeddings.card, hdim, two_mul]
  have hmem : σ ∈ S ∪ S.image star := huniv ▸ Finset.mem_univ σ
  obtain hσ' | hσ' := Finset.mem_union.1 hmem
  · exact absurd ((hS σ).1 hσ') hσ
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ'
    rw [star_star]
    exact (hS τ).1 hτ

variable (ρ) in
/-- **The CM type of an action** `ρ` of `𝓞 L` on a complex vector space `V` with
`[L : ℚ] = 2 dim V` in which the orbit of some vector spans `V` over `ℝ`: the set of embeddings
`σ` with a nonzero eigenspace `V(σ)`. For a lattice in `V` that is stable under `ρ`, the hypothesis
is provided by `exists_span_range_action_eq_top`. -/
def ofAction (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hdim : finrank ℚ L = 2 * finrank ℂ V) : CMType L where
  carrier := {σ | actionEigenspace ρ σ ≠ ⊥}
  star_mem_iff' _ := actionEigenspace_star_ne_bot_iff h hdim

/-- The embeddings in the CM type of an action are those with a nonzero eigenspace. -/
theorem mem_ofAction {h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤}
    {hdim : finrank ℚ L = 2 * finrank ℂ V} :
    σ ∈ ofAction ρ h hdim ↔ actionEigenspace ρ σ ≠ ⊥ :=
  Iff.rfl

end Cyclic

/-! ### Lattices -/

section Lattice

variable [NumberField L] {ρ : 𝓞 L →+* Module.End ℂ V} {Λ : Submodule ℤ V}

/-- An algebraic integer `a ≠ 0` acts without kernel, as it divides its norm. -/
private theorem eq_zero_of_action_eq_zero {a : 𝓞 L} {v : V} (hv : v ≠ 0) (ha : ρ a v = 0) :
    a = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
  have hN : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  have h := congrArg (fun x ↦ ρ x v) hb
  simp only [map_mul, mul_apply_eq_comp, ha, map_zero, map_natCast,
    natCast_apply_eq_smul] at h
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h
  exact (smul_eq_zero.1 h.symm).elim (Nat.cast_ne_zero.2 hN) hv

/-- An action of `𝓞 L` on a nonzero complex vector space is faithful. -/
theorem action_injective [Nontrivial V] (ρ : 𝓞 L →+* Module.End ℂ V) : Function.Injective ρ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact (injective_iff_map_eq_zero ρ).2 fun a ha ↦
    eq_zero_of_action_eq_zero hv (by rw [ha, LinearMap.zero_apply])

variable [Module.Finite ℤ Λ]

/-- The orbit of a nonzero vector of `Λ` has finite index in `Λ`. -/
private theorem exists_nsmul_eq (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hrank : finrank ℤ Λ = finrank ℚ L) {v₀ : V} (hv₀ : v₀ ∈ Λ) (h0 : v₀ ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ v ∈ Λ, ∃ a : 𝓞 L, n • v = ρ a v₀ := by
  let f : 𝓞 L →ₗ[ℤ] Λ := AddMonoidHom.toIntLinearMap
    { toFun a := ⟨ρ a v₀, hΛ a v₀ hv₀⟩
      map_zero' := Subtype.ext (by simp)
      map_add' a b := Subtype.ext (by simp) }
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha ↦
    eq_zero_of_action_eq_zero h0 (congrArg Subtype.val ha)
  have hr : finrank ℤ (LinearMap.range f) = finrank ℤ Λ := by
    rw [LinearMap.finrank_range_of_inj hf, RingOfIntegers.rank, hrank]
  have : IsTorsionFree ℤ V := .trans_faithfulSMul ℤ ℂ V
  have := Submodule.finiteQuotientOfFreeOfRankEq _ hr
  refine ⟨Nat.card (Λ ⧸ LinearMap.range f), Nat.card_pos.ne', fun v hv ↦ ?_⟩
  have h : Nat.card (Λ ⧸ LinearMap.range f) • (⟨v, hv⟩ : Λ) ∈ LinearMap.range f := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, card_nsmul_eq_zero']
  obtain ⟨a, ha⟩ := h
  have h := congrArg Λ.subtype ha
  rw [map_nsmul] at h
  exact ⟨a, h.symm⟩

/-- **The orbit of a nonzero lattice vector spans over the real numbers.** Let `Λ` be a subgroup of
`V` of rank `[L : ℚ]` that spans `V` over `ℝ` and is stable under an action of `𝓞 L`. For `v ≠ 0`
in `Λ`, the vectors `ρ a v` span `V` over `ℝ`. -/
theorem span_range_action_eq_top (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hspan : Submodule.span ℝ (Λ : Set V) = ⊤) (hrank : finrank ℤ Λ = finrank ℚ L) {v₀ : V}
    (hv₀ : v₀ ∈ Λ) (h0 : v₀ ≠ 0) :
    Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤ := by
  obtain ⟨n, hn, h⟩ := exists_nsmul_eq hΛ hrank hv₀ h0
  refine eq_top_iff.2 (hspan.ge.trans (Submodule.span_le.2 fun v hv ↦ ?_))
  obtain ⟨a, ha⟩ := h v hv
  have hva : v = (n : ℝ)⁻¹ • ρ a v₀ := by
    rw [← ha, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hn)]
  rw [hva]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

omit [Module ℂ V] [Module.Finite ℤ Λ] in
private theorem exists_mem_ne_zero (hrank : finrank ℤ Λ = finrank ℚ L) : ∃ v ∈ Λ, v ≠ 0 := by
  have : Nontrivial Λ :=
    Module.nontrivial_of_finrank_pos (R := ℤ) (by rw [hrank]; exact finrank_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : Λ)
  exact ⟨v, v.property, fun h ↦ hv (Subtype.ext h)⟩

/-- For a lattice stable under an action of `𝓞 L`, of rank `[L : ℚ]`, some orbit spans `V` over
`ℝ`. This is the hypothesis of `TauCeti.CMType.ofAction`. -/
theorem exists_span_range_action_eq_top (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hspan : Submodule.span ℝ (Λ : Set V) = ⊤) (hrank : finrank ℤ Λ = finrank ℚ L) :
    ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤ :=
  let ⟨v, hv, h0⟩ := exists_mem_ne_zero hrank
  ⟨v, span_range_action_eq_top hΛ hspan hrank hv h0⟩

/-- **A lattice with an action of `𝓞 L` is a fractional ideal in `ℂ^Φ`.** Let `Λ` be a subgroup of
`V` of rank `[L : ℚ]` that spans `V` over `ℝ` and is stable under an action `ρ` of `𝓞 L`, and let
the CM type `Φ` consist of the embeddings that occur in `V`. There are an isomorphism `ℂ^Φ ≃ V`
that takes multiplication by `(φ a)_φ` to `ρ a`, for `a : 𝓞 L`, and a nonzero fractional ideal `𝔟`
of `L` such that `Λ` corresponds to `{(φ b)_φ | b ∈ 𝔟}`. -/
theorem exists_linearEquiv_mem_iff (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hspan : Submodule.span ℝ (Λ : Set V) = ⊤) (hrank : finrank ℤ Λ = finrank ℚ L) (Φ : CMType L)
    (hΦ : ∀ σ, σ ∈ Φ ↔ actionEigenspace ρ σ ≠ ⊥) :
    ∃ (F : (Φ → ℂ) ≃ₗ[ℂ] V) (𝔟 : FractionalIdeal (𝓞 L)⁰ L), 𝔟 ≠ 0 ∧
      (∀ (a : 𝓞 L) (c : Φ → ℂ), F (Φ.evaluation (a : L) * c) = ρ a (F c)) ∧
      ∀ c : Φ → ℂ, F c ∈ Λ ↔ ∃ b ∈ 𝔟, Φ.evaluation b = c := by
  obtain ⟨v₀, hv₀, h0⟩ := exists_mem_ne_zero hrank
  obtain ⟨n, hn, hint⟩ := exists_nsmul_eq hΛ hrank hv₀ h0
  obtain ⟨F, hF, hFmul⟩ := exists_linearEquiv_of_span_eq_top
    (span_range_action_eq_top hΛ hspan hrank hv₀ h0) (P := (· ∈ Φ)) hΦ
  have heval (x : L) : Φ.evaluation x = fun σ : Φ ↦ (σ : L →+* ℂ) x :=
    funext (Φ.evaluation_apply x)
  have hF' (a : 𝓞 L) : F (Φ.evaluation (a : L)) = ρ a v₀ := by rw [heval]; exact hF a
  have hFmul' (a : 𝓞 L) (c : Φ → ℂ) : F (Φ.evaluation (a : L) * c) = ρ a (F c) := by
    rw [heval]; exact hFmul a c
  -- Every vector of `Λ` is an integer divided by `n`, in the coordinates of `F`.
  have hdiv (c : Φ → ℂ) (hc : F c ∈ Λ) : ∃ a : 𝓞 L, (n : ℂ) • c = Φ.evaluation (a : L) := by
    obtain ⟨a, ha⟩ := hint _ hc
    refine ⟨a, F.injective ?_⟩
    rw [map_smul, Nat.cast_smul_eq_nsmul, ha, hF']
  let M : Submodule (𝓞 L) L :=
    { carrier := {x | F (Φ.evaluation x) ∈ Λ}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact add_mem hx hy
      smul_mem' := fun a x hx ↦ by
        rw [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, hFmul']
        exact hΛ a _ hx }
  have hM (x : L) : x ∈ M ↔ F (Φ.evaluation x) ∈ Λ := Iff.rfl
  have hfrac : IsFractional (𝓞 L)⁰ M := by
    refine ⟨n, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hn), fun b hb ↦ ?_⟩
    obtain ⟨a, ha⟩ := hdiv _ ((hM b).1 hb)
    refine ⟨a, Φ.evaluation_injective ?_⟩
    rw [Algebra.smul_def, map_natCast, map_mul, map_natCast, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℂ, ha]
  let 𝔟 : FractionalIdeal (𝓞 L)⁰ L := ⟨M, hfrac⟩
  have h𝔟 (x : L) : x ∈ 𝔟 ↔ F (Φ.evaluation x) ∈ Λ := Iff.rfl
  refine ⟨F, 𝔟, fun h ↦ ?_, hFmul', fun c ↦ ⟨fun hc ↦ ?_, ?_⟩⟩
  · -- The vector `v₀` corresponds to `1`.
    have h1 : (1 : L) ∈ 𝔟 := by
      have h : F (Φ.evaluation 1) = v₀ := by simpa using hF' 1
      rw [h𝔟, h]
      exact hv₀
    rw [h, FractionalIdeal.mem_zero_iff] at h1
    exact one_ne_zero h1
  · obtain ⟨a, ha⟩ := hdiv c hc
    have hb : Φ.evaluation ((n : L)⁻¹ * (a : L)) = c := by
      funext φ
      have h := congrFun ha φ
      rw [Pi.smul_apply, smul_eq_mul, evaluation_apply] at h
      rw [evaluation_apply, map_mul, map_inv₀, map_natCast, ← h,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
    exact ⟨(n : L)⁻¹ * (a : L), (h𝔟 _).2 (by rwa [hb]), hb⟩
  · rintro ⟨b, hb, rfl⟩
    exact (h𝔟 b).1 hb

/-- **A lattice with an action of `𝓞 L` is isomorphic to a fractional ideal**, as a module over
`𝓞 L`, if its rank is `[L : ℚ]`. -/
theorem exists_fractionalIdeal_linearEquiv (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hrank : finrank ℤ Λ = finrank ℚ L) :
    ∃ 𝔟 : FractionalIdeal (𝓞 L)⁰ L, 𝔟 ≠ 0 ∧ ∃ j : Λ ≃ₗ[ℤ] (𝔟 : Submodule (𝓞 L) L),
      ∀ (a : 𝓞 L) (x : Λ), (j ⟨ρ a x, hΛ a x x.property⟩ : L) = a * j x := by
  obtain ⟨v₀, hv₀, h0⟩ := exists_mem_ne_zero hrank
  obtain ⟨n, hn, h⟩ := exists_nsmul_eq hΛ hrank hv₀ h0
  have hn' : (n : L) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hinj {a b : 𝓞 L} (h : ρ a v₀ = ρ b v₀) : a = b := sub_eq_zero.1 <|
    eq_zero_of_action_eq_zero (ρ := ρ) h0 (by rw [map_sub, LinearMap.sub_apply, h, sub_self])
  -- A vector `x` of `Λ` with `n • x = ρ (c x) v₀` goes to `c x / n`.
  choose c hc using fun x : Λ ↦ h x x.property
  have hadd (x y : Λ) : c (x + y) = c x + c y := hinj <| by
    rw [← hc, map_add, LinearMap.add_apply, ← hc, ← hc, Submodule.coe_add, smul_add]
  have hsmul (a : 𝓞 L) (x : Λ) : c ⟨ρ a x, hΛ a x x.property⟩ = a * c x := hinj <| by
    rw [← hc, map_mul, mul_apply_eq_comp, ← hc, map_nsmul]
  let g : Λ →+ L := AddMonoidHom.mk' (fun x ↦ (n : L)⁻¹ * c x) fun x y ↦ by
    simp only [hadd, RingOfIntegers.coe_eq_algebraMap, map_add, mul_add]
  have hg (x : Λ) : g x = (n : L)⁻¹ * c x := rfl
  have hgsmul (a : 𝓞 L) (x : Λ) : g ⟨ρ a x, hΛ a x x.property⟩ = a * g x := by
    simp only [hg, hsmul, RingOfIntegers.coe_eq_algebraMap, map_mul, mul_left_comm]
  have hginj : Function.Injective g := fun x y hxy ↦ by
    have hcxy : c x = c y := RingOfIntegers.coe_injective (mul_left_cancel₀ (inv_ne_zero hn') hxy)
    have h : (n : ℂ) • (x : V) = (n : ℂ) • (y : V) := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hc, hc, hcxy]
    exact Subtype.ext (smul_right_injective V (Nat.cast_ne_zero.2 hn) h)
  let M : Submodule (𝓞 L) L :=
    { g.range with
      smul_mem' := by
        rintro a _ ⟨x, rfl⟩
        exact ⟨_, (hgsmul a x).trans (Algebra.smul_def a (g x)).symm⟩ }
  have hM : IsFractional (𝓞 L)⁰ M := by
    refine ⟨n, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hn), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨c x, by rw [hg, Algebra.smul_def, map_natCast, mul_inv_cancel_left₀ hn']⟩
  let 𝔟 : FractionalIdeal (𝓞 L)⁰ L := ⟨M, hM⟩
  let j : Λ ≃+ (𝔟 : Submodule (𝓞 L) L) := AddMonoidHom.ofInjective hginj
  refine ⟨𝔟, fun h𝔟 ↦ ?_, j.toIntLinearEquiv, hgsmul⟩
  -- The nonzero vector `v₀` gives a nonzero element of `𝔟`.
  have h : g ⟨v₀, hv₀⟩ ∈ 𝔟 := ⟨_, rfl⟩
  rw [h𝔟, FractionalIdeal.mem_zero_iff, map_eq_zero_iff g hginj] at h
  exact h0 (congrArg Subtype.val h)

/-- **`ℚ ⊗ Λ` is one-dimensional over `L`.** For a lattice `Λ` of rank `[L : ℚ]` stable under an
action of `𝓞 L`, there is an isomorphism `ℚ ⊗ Λ ≃ L` that takes the action of `a : 𝓞 L` to
multiplication by `a`. -/
theorem exists_rational_linearEquiv (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hrank : finrank ℤ Λ = finrank ℚ L) :
    ∃ J : ℚ ⊗[ℤ] Λ ≃ₗ[ℚ] L, ∀ (a : 𝓞 L) (x : Λ),
      J (1 ⊗ₜ ⟨ρ a x, hΛ a x x.property⟩) = a * J (1 ⊗ₜ x) := by
  obtain ⟨𝔟, h𝔟, j, hj⟩ := exists_fractionalIdeal_linearEquiv hΛ hrank
  -- A nonzero fractional ideal generates `L` over `ℚ`.
  let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ := Units.mk0 𝔟 h𝔟
  have hI : IsBaseChange ℚ
      ((Submodule.subtype (I : Submodule (𝓞 L) L)).restrictScalars ℤ) :=
    (isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ _).1 inferInstance
  let J : ℚ ⊗[ℤ] Λ ≃ₗ[ℚ] L :=
    (TensorProduct.AlgebraTensorModule.congr (.refl ℚ ℚ) j).trans hI.equiv
  have hJ (x : Λ) : J (1 ⊗ₜ x) = (j x : L) := (hI.equiv_tmul 1 (j x)).trans (one_smul ℚ _)
  exact ⟨J, fun a x ↦ by rw [hJ, hJ, hj]⟩

end Lattice

/-! ### The standard action -/

section Standard

variable (Φ : CMType L)

/-- The **standard action** of `𝓞 L` on `ℂ^Φ`: `a` acts as multiplication by `(φ a)_φ`. -/
noncomputable def standardAction : 𝓞 L →+* Module.End ℂ (Φ → ℂ) :=
  (Algebra.lmul ℂ (Φ → ℂ)).toRingHom.comp (Φ.evaluation.comp (algebraMap (𝓞 L) L))

@[simp]
theorem standardAction_apply (a : 𝓞 L) (c : Φ → ℂ) :
    Φ.standardAction a c = Φ.evaluation (a : L) * c :=
  (rfl)

variable [NumberField L]

/-- The embeddings that occur in the standard action on `ℂ^Φ` are those of `Φ`. -/
theorem actionEigenspace_standardAction_ne_bot_iff {σ : L →+* ℂ} :
    actionEigenspace Φ.standardAction σ ≠ ⊥ ↔ σ ∈ Φ := by
  classical
  refine ⟨fun h ↦ ?_, fun hσ ↦ ?_⟩
  · obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 h
    obtain ⟨φ, hφ⟩ := Function.ne_iff.1 hc0
    -- In the coordinate at `φ`, the action is both through `φ` and through `σ`.
    have h : φ.val = σ := IsLocalization.ringHom_ext (𝓞 L)⁰ <| RingHom.ext fun a ↦ by
      have ha := congrFun (mem_actionEigenspace.1 hc a) φ
      rw [standardAction_apply, Pi.mul_apply, evaluation_apply, Pi.smul_apply, smul_eq_mul] at ha
      exact mul_right_cancel₀ hφ ha
    exact h ▸ φ.property
  · refine (Submodule.ne_bot_iff _).2 ⟨Pi.single ⟨σ, hσ⟩ 1, mem_actionEigenspace.2 fun a ↦ ?_,
      by simp⟩
    ext φ
    obtain rfl | hφ := eq_or_ne φ ⟨σ, hσ⟩ <;> simp [*]

/-- The orbit of `1` under the standard action spans `ℂ^Φ` over `ℝ`. -/
theorem span_range_standardAction_one :
    Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ Φ.standardAction a 1) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun c ↦ ?_
  obtain ⟨t, rfl⟩ := Φ.realTensorEquiv.surjective c
  induction t using TensorProduct.inductionOn with
  | tmul r x =>
    -- An integer multiple of `x` is an algebraic integer.
    obtain ⟨n, hn, hx⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2
      (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
    obtain ⟨a, ha⟩ : ∃ a : 𝓞 L, (a : L) = n • x := ⟨⟨_, hx⟩, rfl⟩
    have h : Φ.realTensorEquiv (r ⊗ₜ x) = (r * (n : ℝ)⁻¹) • Φ.standardAction a 1 := by
      ext φ
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      simp [realTensorEquiv_tmul, ha, field]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- **Every CM type is the CM type of its standard action.** -/
theorem ofAction_standardAction :
    ofAction Φ.standardAction ⟨1, Φ.span_range_standardAction_one⟩ (by
      have := Fintype.ofFinite Φ
      rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, two_mul_card_eq_finrank]) =
      Φ :=
  CMType.ext fun _ ↦ mem_ofAction.trans Φ.actionEigenspace_standardAction_ne_bot_iff

end Standard

end TauCeti.CMType
