/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Representation
public import TauCeti.NumberTheory.NumberField.EmbeddingSplitting
public import TauCeti.NumberTheory.NumberField.LatticeAction
import TauCeti.NumberTheory.NumberField.CMType.RealTensor

/-!
# The CM type of a lattice with an action of a ring of integers

Let `L` be a number field and let `ρ : 𝓞 L →+* End_ℂ V` be an action of its ring of integers on a
complex vector space `V` with `[L : ℚ] = 2 dim V`, for instance on the tangent space at zero of a
complex abelian variety. In this file a *lattice* in `V` is a finitely generated subgroup. Suppose
that `ρ` preserves a lattice `Λ` of rank `2 dim V` that spans `V` over `ℝ`. Then the embeddings
`σ : L →+* ℂ` through which `𝓞 L` acts on a line of `V` form a CM type `Φ` of `L`. Each of them has
a one-dimensional eigenspace, and there is an isomorphism `V ≃ ℂ^Φ` that carries `ρ a` to
multiplication by `(φ a)_φ` and `Λ` to the image `{(φ b)_φ | b ∈ 𝔟}` of a nonzero fractional ideal
`𝔟` of `L`. No assumption on `L` is needed: it follows that `L` is totally complex.

The proof uses a vector `v ≠ 0` of `Λ`. The vectors `ρ a v` span `V` over `ℝ`. Decompose `v` as the
sum of its components `v_σ` in the eigenspaces; then `V(σ) = ℂ v_σ`. If `v_σ` and `v_(conj σ)` were
both nonzero, the coordinate at `conj σ` would be the complex conjugate of the coordinate at `σ` on
the vectors `ρ a v`, hence on their real span `V`, which is impossible for `ℂ`-linear coordinates.
So at most one embedding of each conjugate pair occurs, and counting dimensions shows that exactly
one does.

## Main definitions

* `TauCeti.CMType.ofAction`: the CM type of an action with a vector whose orbit spans `V` over `ℝ`.

The eigenspaces are `RingHom.actionEigenspace ρ σ`, the subspace of `V` on which `𝓞 L` acts through
`σ`.

## Main results

* `RingHom.finrank_actionEigenspace_eq_one`: a nonzero eigenspace is a line, if the orbit of some
  vector spans `V` over `ℂ`.
* `RingHom.finrank_eq_natCard_actionEigenspace_ne_bot`: the dimension of `V` is then the number of
  embeddings that occur in it.
* `TauCeti.CMType.ofAction_eq_of_linearEquiv`, `TauCeti.CMType.ofAction_eq`: isomorphic actions have
  the same CM type, and the CM type of an action isomorphic to that on `ℂ^Φ` is `Φ`.
* `TauCeti.CMType.exists_linearEquiv_mem_iff`: the isomorphism `V ≃ ℂ^Φ` and the fractional ideal
  of `Λ`.
* `TauCeti.CMType.ofAction_typeRepresentation`: the CM type of the action of `𝓞 L` on `ℂ^Φ` by
  multiplication by `(φ a)_φ` is `Φ`.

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

/-! ### Actions with a vector whose orbit spans -/

section Cyclic

/-- The action of `ℂ ⊗ 𝓞 L` on `V` that extends an action `ρ` of `𝓞 L`: this is
`TauCeti.tensorToModuleEnd` for the `𝓞 L`-module structure on `V` given by `ρ`. -/
private noncomputable def tensorEnd (ρ : 𝓞 L →+* Module.End ℂ V) :
    ℂ ⊗[ℤ] 𝓞 L →ₐ[ℂ] Module.End ℂ V :=
  letI := Module.compHom V ρ
  haveI : SMulCommClass (𝓞 L) ℂ V := SMul.comp.smulCommClass ρ
  tensorToModuleEnd ℂ (𝓞 L) V

private theorem tensorEnd_tmul (ρ : 𝓞 L →+* Module.End ℂ V) (z : ℂ) (a : 𝓞 L) (v : V) :
    tensorEnd ρ (z ⊗ₜ a) v = z • ρ a v :=
  letI := Module.compHom V ρ
  haveI : SMulCommClass (𝓞 L) ℂ V := SMul.comp.smulCommClass ρ
  tensorToModuleEnd_tmul z a v

private theorem tensorEnd_one_tmul (ρ : 𝓞 L →+* Module.End ℂ V) (a : 𝓞 L) (v : V) :
    tensorEnd ρ (1 ⊗ₜ a) v = ρ a v := by
  rw [tensorEnd_tmul, one_smul]

private theorem embeddingEval_one_tmul (σ : L →+* ℂ) (a : 𝓞 L) :
    embeddingEval L ℂ ℂ σ (1 ⊗ₜ a) = σ (a : L) := by
  rw [embeddingEval_tmul, one_mul, embeddingRingHom_self_apply]

/-- On the eigenspace at `σ`, the algebra `ℂ ⊗ 𝓞 L` acts through evaluation at `σ`. -/
private theorem tensorEnd_apply_of_mem {ρ : 𝓞 L →+* Module.End ℂ V} {σ : L →+* ℂ} {v : V}
    (hv : v ∈ ρ.actionEigenspace σ) (t : ℂ ⊗[ℤ] 𝓞 L) :
    tensorEnd ρ t v = embeddingEval L ℂ ℂ σ t • v := by
  let _ := Module.compHom V ρ
  have : SMulCommClass (𝓞 L) ℂ V := SMul.comp.smulCommClass ρ
  -- `ρ` is the ring homomorphism of the module structure that it defines.
  have hρ : Module.toModuleEnd ℂ (S := 𝓞 L) V = ρ := RingHom.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  rw [← hρ, RingHom.actionEigenspace_toModuleEnd] at hv
  exact tensorToModuleEnd_apply_of_mem_embeddingEigenspace hv t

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
  rw [← tensorEnd_one_tmul, tensorEnd_component, embeddingEval_one_tmul]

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
/-- If the orbit of `v₀` spans `V` over `ℂ`, then `V` is a cyclic module over `ℂ ⊗ 𝓞 L`. -/
private theorem exists_tensorEnd_eq
    (hv₀ : Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) (v : V) :
    ∃ t, tensorEnd ρ t v₀ = v := by
  have h : Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v₀) ≤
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
    (hv₀ : Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) (σ : L →+* ℂ) :
    ρ.actionEigenspace σ = Submodule.span ℂ {component ρ v₀ σ} := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · -- `ℂ ⊗ 𝓞 L` acts on `v` through evaluation at `σ`, so the idempotent at `σ` fixes `v`.
    obtain ⟨t, ht⟩ := exists_tensorEnd_eq hv₀ v
    refine Submodule.mem_span_singleton.2 ⟨embeddingEval L ℂ ℂ σ t, ?_⟩
    rw [← tensorEnd_idem_apply, ht, tensorEnd_apply_of_mem hv,
      embeddingEval_embeddingIdempotent_self, one_smul]
  · rw [Submodule.span_singleton_le_iff_mem, RingHom.mem_actionEigenspace]
    exact action_component ρ v₀ σ

private theorem actionEigenspace_ne_bot_iff
    (hv₀ : Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) :
    ρ.actionEigenspace σ ≠ ⊥ ↔ component ρ v₀ σ ≠ 0 := by
  rw [actionEigenspace_eq_span hv₀, Ne, Submodule.span_singleton_eq_bot]

/-- **Every embedding occurs at most once**: if the orbit of some vector spans `V` over `ℂ`, a
nonzero eigenspace is a line. -/
theorem _root_.RingHom.finrank_actionEigenspace_eq_one
    (h : ∃ v : V, Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hσ : ρ.actionEigenspace σ ≠ ⊥) : finrank ℂ (ρ.actionEigenspace σ) = 1 := by
  obtain ⟨v₀, hv₀⟩ := h
  rw [actionEigenspace_eq_span hv₀, finrank_span_singleton ((actionEigenspace_ne_bot_iff hv₀).1 hσ)]

/-- **Coordinates in the eigenspaces.** Let the orbit of `v₀` span `V` over `ℂ`, and let `P` be the
predicate that an embedding occurs in `V`. There is an isomorphism of the functions on the
embeddings that occur with `V` that takes `(σ a)_σ` to `ρ a v₀`, for `a : 𝓞 L`, and multiplication
by `(σ a)_σ` to `ρ a`. -/
theorem _root_.RingHom.exists_linearEquiv_of_span_eq_top
    (hv₀ : Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤) {P : (L →+* ℂ) → Prop}
    (hP : ∀ σ, P σ ↔ ρ.actionEigenspace σ ≠ ⊥) :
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

/-- The dimension of `V` is the number of embeddings that occur in it, if the orbit of some vector
spans `V` over `ℂ`. -/
theorem _root_.RingHom.finrank_eq_natCard_actionEigenspace_ne_bot
    (h : ∃ v : V, Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤) :
    finrank ℂ V = Nat.card {σ // ρ.actionEigenspace σ ≠ ⊥} := by
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨F, -, -⟩ := RingHom.exists_linearEquiv_of_span_eq_top hv₀
    (P := (ρ.actionEigenspace · ≠ ⊥)) fun _ ↦ Iff.rfl
  let _ := Fintype.ofFinite {σ // ρ.actionEigenspace σ ≠ ⊥}
  rw [← F.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- A coordinate at an embedding that occurs: a linear form taking the value `σ a` at `ρ a v₀`. -/
private theorem exists_linearMap_action_eq (hσ : component ρ v₀ σ ≠ 0) :
    ∃ p : V →ₗ[ℂ] ℂ, ∀ a : 𝓞 L, p (ρ a v₀) = σ (a : L) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hσ
  refine ⟨(f (component ρ v₀ σ))⁻¹ • f ∘ₗ tensorEnd ρ (idem σ), fun a ↦ ?_⟩
  have h : tensorEnd ρ (idem σ) (ρ a v₀) = σ (a : L) • component ρ v₀ σ := by
    rw [← tensorEnd_one_tmul ρ a v₀, tensorEnd_idem_apply, embeddingEval_one_tmul]
  rw [LinearMap.smul_apply, LinearMap.comp_apply, h, map_smul, smul_eq_mul, smul_eq_mul,
    mul_left_comm, inv_mul_cancel₀ hf, mul_one]

omit [NumberField L] in
/-- A vector whose orbit spans `V` over `ℝ` is one whose orbit spans `V` over `ℂ`. -/
private theorem span_complex_eq_top
    (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤) :
    ∃ v : V, Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤ :=
  h.imp fun _ ↦ Submodule.span_eq_top_of_span_eq_top ℝ ℂ _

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
theorem _root_.RingHom.actionEigenspace_star_ne_bot_iff
    (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hdim : finrank ℚ L = 2 * finrank ℂ V) :
    ρ.actionEigenspace (star σ) ≠ ⊥ ↔ ¬ρ.actionEigenspace σ ≠ ⊥ := by
  classical
  have hcard := RingHom.finrank_eq_natCard_actionEigenspace_ne_bot (span_complex_eq_top h)
  obtain ⟨v₀, hv₀⟩ := h
  have hdisj (τ : L →+* ℂ) (hτ : ρ.actionEigenspace τ ≠ ⊥) : ¬ρ.actionEigenspace (star τ) ≠ ⊥ := by
    rw [actionEigenspace_ne_bot_iff (Submodule.span_eq_top_of_span_eq_top ℝ ℂ _ hv₀)] at hτ ⊢
    exact not_not.2 (component_star_eq_zero hv₀ hτ)
  refine ⟨fun h h' ↦ hdisj σ h' h, fun hσ ↦ ?_⟩
  -- The embeddings that occur and their conjugates are disjoint and make up half of all each.
  let S : Finset (L →+* ℂ) := {τ | ρ.actionEigenspace τ ≠ ⊥}
  have hS (τ : L →+* ℂ) : τ ∈ S ↔ ρ.actionEigenspace τ ≠ ⊥ := by simp [S]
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
`σ` with a nonzero eigenspace `V(σ)`. For a subgroup of `V` of rank `[L : ℚ]` that spans `V` over
`ℝ` and is stable under `ρ`, the hypothesis `h` is provided by
`TauCeti.NumberField.exists_span_range_action_eq_top`. -/
def ofAction (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hdim : finrank ℚ L = 2 * finrank ℂ V) : CMType L where
  carrier := {σ | ρ.actionEigenspace σ ≠ ⊥}
  star_mem_iff' _ := RingHom.actionEigenspace_star_ne_bot_iff h hdim

/-- The embeddings in the CM type of an action are those with a nonzero eigenspace. -/
@[simp]
theorem mem_ofAction {h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤}
    {hdim : finrank ℚ L = 2 * finrank ℂ V} :
    σ ∈ ofAction ρ h hdim ↔ ρ.actionEigenspace σ ≠ ⊥ :=
  Iff.rfl

/-- **Isomorphic actions have the same CM type.** -/
theorem ofAction_eq_of_linearEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ' : 𝓞 L →+* Module.End ℂ W} (e : V ≃ₗ[ℂ] W) (he : ∀ a v, e (ρ a v) = ρ' a (e v))
    (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hdim : finrank ℚ L = 2 * finrank ℂ V)
    (h' : ∃ w : W, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ' a w) = ⊤)
    (hdim' : finrank ℚ L = 2 * finrank ℂ W) : ofAction ρ h hdim = ofAction ρ' h' hdim' :=
  CMType.ext fun σ ↦ by
    rw [mem_ofAction, mem_ofAction, RingHom.actionEigenspace_ne_bot_iff_of_linearEquiv e he]

end Cyclic

/-! ### Lattices -/

section Lattice

variable [NumberField L] {ρ : 𝓞 L →+* Module.End ℂ V} {Λ : Submodule ℤ V}

/-- In coordinates `F : ℂ^Φ ≃ V` for which `ρ a` is multiplication by `(φ a)_φ`, the elements of `L`
that a stable lattice `Λ` contains form a fractional ideal. -/
private theorem exists_fractionalIdeal_mem_iff [Module.Finite ℤ Λ] (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    {Φ : CMType L} (F : (Φ → ℂ) ≃ₗ[ℂ] V)
    (hF : ∀ (a : 𝓞 L) (c : Φ → ℂ), F (Φ.evaluation (a : L) * c) = ρ a (F c)) :
    ∃ 𝔟 : FractionalIdeal (𝓞 L)⁰ L, ∀ x : L, x ∈ 𝔟 ↔ F (Φ.evaluation x) ∈ Λ := by
  let M : Submodule (𝓞 L) L :=
    { carrier := {x | F (Φ.evaluation x) ∈ Λ}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact add_mem hx hy
      smul_mem' := fun a x hx ↦ by
        rw [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, hF]
        exact hΛ a _ hx }
  -- `M` embeds in `Λ`, so it is finitely generated.
  let f : M →ₗ[ℤ] Λ := AddMonoidHom.toIntLinearMap
    { toFun x := ⟨F (Φ.evaluation x), x.property⟩
      map_zero' := Subtype.ext (by simp)
      map_add' x y := Subtype.ext (by simp) }
  have hf : Function.Injective f := fun x y h ↦
    Subtype.ext (Φ.evaluation_injective (F.injective (congrArg Subtype.val h)))
  have : Module.Finite ℤ M := .of_injective f hf
  have : Module.Finite (𝓞 L) M := .of_restrictScalars_finite ℤ (𝓞 L) M
  -- Membership in the fractional ideal is membership in the carrier of `M`.
  exact ⟨⟨M, FractionalIdeal.isFractional_of_fg (Module.Finite.iff_fg.1 this)⟩, fun _ ↦ Iff.rfl⟩

/-- **A lattice with an action of `𝓞 L` is a fractional ideal in `ℂ^Φ`.** Let `Λ` be a
finitely generated subgroup of `V` of rank `[L : ℚ]` that spans `V` over `ℝ` and is stable under an
action `ρ` of `𝓞 L`, and let the CM type `Φ` consist of the embeddings that occur in `V`. There are
an isomorphism `ℂ^Φ ≃ V` that takes multiplication by `(φ a)_φ` to `ρ a`, for `a : 𝓞 L`, and a
nonzero fractional ideal `𝔟` of `L` such that `Λ` corresponds to `{(φ b)_φ | b ∈ 𝔟}`. -/
theorem exists_linearEquiv_mem_iff [Module.Finite ℤ Λ] (hΛ : ∀ a, ∀ v ∈ Λ, ρ a v ∈ Λ)
    (hspan : Submodule.span ℝ (Λ : Set V) = ⊤) (hrank : finrank ℤ Λ = finrank ℚ L) (Φ : CMType L)
    (hΦ : ∀ σ, σ ∈ Φ ↔ ρ.actionEigenspace σ ≠ ⊥) :
    ∃ (F : (Φ → ℂ) ≃ₗ[ℂ] V) (𝔟 : FractionalIdeal (𝓞 L)⁰ L), 𝔟 ≠ 0 ∧
      (∀ (a : 𝓞 L) (c : Φ → ℂ), F (Φ.evaluation (a : L) * c) = ρ a (F c)) ∧
      ∀ c : Φ → ℂ, F c ∈ Λ ↔ ∃ b ∈ 𝔟, Φ.evaluation b = c := by
  obtain ⟨v₀, hv₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    fun h : Λ = ⊥ ↦ (finrank_pos (R := ℚ) (M := L)).ne' (by rw [← hrank, h, finrank_bot])
  obtain ⟨F, hF, hFmul⟩ := RingHom.exists_linearEquiv_of_span_eq_top
    (Submodule.span_eq_top_of_span_eq_top ℝ ℂ _
      (span_range_action_eq_top hΛ hspan hrank hv₀ h0)) (P := (· ∈ Φ)) hΦ
  have heval (x : L) : Φ.evaluation x = fun σ : Φ ↦ (σ : L →+* ℂ) x :=
    funext (Φ.evaluation_apply x)
  have hF' (a : 𝓞 L) : F (Φ.evaluation (a : L)) = ρ a v₀ := by rw [heval]; exact hF a
  have hFmul' (a : 𝓞 L) (c : Φ → ℂ) : F (Φ.evaluation (a : L) * c) = ρ a (F c) := by
    rw [heval]; exact hFmul a c
  -- Every vector of `Λ` is the quotient of an algebraic integer by an integer, in the coordinates
  -- of `F`.
  have hdiv (c : Φ → ℂ) (hc : F c ∈ Λ) : ∃ x : L, Φ.evaluation x = c := by
    obtain ⟨n, hn, a, ha⟩ := exists_zsmul_eq_action hΛ hrank hv₀ h0 hc
    refine ⟨(n : L)⁻¹ * a, ?_⟩
    have h : (n : ℂ) • c = Φ.evaluation (a : L) := F.injective <| by
      rw [map_smul, Int.cast_smul_eq_zsmul, ha, hF']
    funext φ
    have h := congrFun h φ
    rw [Pi.smul_apply, smul_eq_mul, evaluation_apply] at h
    rw [evaluation_apply, map_mul, map_inv₀, map_intCast, ← h,
      inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hn)]
  obtain ⟨𝔟, h𝔟⟩ := exists_fractionalIdeal_mem_iff hΛ F hFmul'
  refine ⟨F, 𝔟, fun h ↦ ?_, hFmul', fun c ↦ ⟨fun hc ↦ ?_, ?_⟩⟩
  · -- The vector `v₀` corresponds to `1`.
    have h1 : (1 : L) ∈ 𝔟 := by
      have h : F (Φ.evaluation 1) = v₀ := by simpa using hF' 1
      rw [h𝔟, h]
      exact hv₀
    rw [h, FractionalIdeal.mem_zero_iff] at h1
    exact one_ne_zero h1
  · obtain ⟨b, rfl⟩ := hdiv c hc
    exact ⟨b, (h𝔟 b).2 hc, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact (h𝔟 b).1 hb

end Lattice

/-! ### The action on `ℂ^Φ` -/

section Standard

variable [NumberField L] (Φ : CMType L)

/-- The embeddings that occur in the action of `𝓞 L` on `ℂ^Φ` by `(φ a)_φ` are those of `Φ`. -/
theorem actionEigenspace_typeRepresentation_ne_bot_iff {σ : L →+* ℂ} :
    (Φ.typeRepresentation.comp (algebraMap (𝓞 L) L)).actionEigenspace σ ≠ ⊥ ↔ σ ∈ Φ := by
  classical
  refine ⟨fun h ↦ ?_, fun hσ ↦ ?_⟩
  · obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 h
    obtain ⟨φ, hφ⟩ := Function.ne_iff.1 hc0
    -- In the coordinate at `φ`, the action is both through `φ` and through `σ`.
    have h : φ.val = σ := IsLocalization.ringHom_ext (𝓞 L)⁰ <| RingHom.ext fun a ↦ by
      have ha := congrFun (RingHom.mem_actionEigenspace.1 hc a) φ
      rw [RingHom.comp_apply, typeRepresentation_apply, Pi.smul_apply, smul_eq_mul] at ha
      exact mul_right_cancel₀ hφ ha
    exact h ▸ φ.property
  · refine (Submodule.ne_bot_iff _).2 ⟨Pi.single ⟨σ, hσ⟩ 1,
      RingHom.mem_actionEigenspace.2 fun a ↦ ?_, by simp⟩
    ext φ
    obtain rfl | hφ := eq_or_ne φ ⟨σ, hσ⟩ <;> simp [*]

/-- The orbit of `1` under the action of `𝓞 L` on `ℂ^Φ` by `(φ a)_φ` spans `ℂ^Φ` over `ℝ`. -/
theorem span_range_typeRepresentation_one_eq_top :
    Submodule.span ℝ (Set.range fun a : 𝓞 L ↦
      Φ.typeRepresentation.comp (algebraMap (𝓞 L) L) a 1) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun c ↦ ?_
  obtain ⟨t, rfl⟩ := Φ.realTensorEquiv.surjective c
  induction t using TensorProduct.inductionOn with
  | tmul r x =>
    -- An integer multiple of `x` is an algebraic integer.
    obtain ⟨n, hn, hx⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2
      (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
    obtain ⟨a, ha⟩ : ∃ a : 𝓞 L, (a : L) = n • x := ⟨⟨_, hx⟩, rfl⟩
    have h : Φ.realTensorEquiv (r ⊗ₜ x) =
        (r * (n : ℝ)⁻¹) • Φ.typeRepresentation.comp (algebraMap (𝓞 L) L) a 1 := by
      ext φ
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      simp [realTensorEquiv_tmul, ha, field]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- **Every CM type `Φ` is the CM type of the action of `𝓞 L` on `ℂ^Φ`** by `(φ a)_φ`. -/
@[simp]
theorem ofAction_typeRepresentation :
    ofAction (Φ.typeRepresentation.comp (algebraMap (𝓞 L) L))
      ⟨1, Φ.span_range_typeRepresentation_one_eq_top⟩ (by
      have := Fintype.ofFinite Φ
      rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, two_mul_card_eq_finrank]) =
      Φ :=
  CMType.ext fun _ ↦ mem_ofAction.trans Φ.actionEigenspace_typeRepresentation_ne_bot_iff

variable {Φ} in
/-- **Uniqueness of the CM type**: if `V` is isomorphic to `ℂ^Φ`, with `ρ a` corresponding to
multiplication by `(φ a)_φ`, then the CM type of `ρ` is `Φ`. -/
theorem ofAction_eq {ρ : 𝓞 L →+* Module.End ℂ V} (F : (Φ → ℂ) ≃ₗ[ℂ] V)
    (hF : ∀ (a : 𝓞 L) (c : Φ → ℂ), F (Φ.evaluation (a : L) * c) = ρ a (F c))
    (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hdim : finrank ℚ L = 2 * finrank ℂ V) : ofAction ρ h hdim = Φ := by
  refine (ofAction_eq_of_linearEquiv F (fun a c ↦ ?_) _ _ h hdim).symm.trans
    Φ.ofAction_typeRepresentation
  rw [← hF]
  congr 1
  ext φ
  simp

end Standard

end TauCeti.CMType
