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
import TauCeti.NumberTheory.NumberField.CyclicAction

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

The eigenspace `V(σ)`, the subspace of `V` on which `𝓞 L` acts through `σ`, is
`RingHom.actionEigenspace ρ (σ.comp (algebraMap (𝓞 L) L))`. That each embedding occurs at most once
is `RingHom.finrank_actionEigenspace_eq_one`.

## Main results

* `RingHom.actionEigenspace_star_ne_bot_iff`: exactly one embedding of each conjugate pair occurs.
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

variable [NumberField L] {ρ : 𝓞 L →+* Module.End ℂ V} {σ : L →+* ℂ}

/-- A coordinate at an embedding that occurs: a linear form taking the value `σ a` at `ρ a v₀`. -/
private theorem exists_linearMap_action_eq {v₀ : V}
    (hv₀ : Submodule.span ℂ (Set.range fun a : 𝓞 L ↦ ρ a v₀) = ⊤)
    (hσ : ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥) :
    ∃ p : V →ₗ[ℂ] ℂ, ∀ a : 𝓞 L, p (ρ a v₀) = σ (a : L) := by
  obtain ⟨F, hF, -⟩ := exists_linearEquiv_actionEigenspace_of_span_eq_top (Embeddings.card L ℂ) hv₀
    (P := fun σ : L →+* ℂ ↦ ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥) fun _ ↦ Iff.rfl
  refine ⟨LinearMap.proj ⟨σ, hσ⟩ ∘ₗ F.symm.toLinearMap, fun a ↦ ?_⟩
  rw [← hF, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, F.symm_apply_apply,
    LinearMap.proj_apply]

/-- An embedding and its conjugate do not both occur. -/
private theorem actionEigenspace_star_eq_bot
    (h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤)
    (hσ : ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥) :
    ρ.actionEigenspace ((star σ).comp (algebraMap (𝓞 L) L)) = ⊥ := by
  by_contra hσ'
  obtain ⟨v₀, hv₀⟩ := h
  have hv₀' := Submodule.span_eq_top_of_span_eq_top ℝ ℂ _ hv₀
  obtain ⟨p, hp⟩ := exists_linearMap_action_eq hv₀' hσ
  obtain ⟨q, hq⟩ := exists_linearMap_action_eq hv₀' hσ'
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
    ρ.actionEigenspace ((star σ).comp (algebraMap (𝓞 L) L)) ≠ ⊥ ↔
      ¬ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥ := by
  classical
  have hcard := ρ.finrank_eq_natCard_actionEigenspace_ne_bot (Embeddings.card L ℂ)
    (h.imp fun _ ↦ Submodule.span_eq_top_of_span_eq_top ℝ ℂ _)
  have hdisj (τ : L →+* ℂ) (hτ : ρ.actionEigenspace (τ.comp (algebraMap (𝓞 L) L)) ≠ ⊥) :
      ¬ρ.actionEigenspace ((star τ).comp (algebraMap (𝓞 L) L)) ≠ ⊥ :=
    not_not.2 (actionEigenspace_star_eq_bot h hτ)
  refine ⟨fun h h' ↦ hdisj σ h' h, fun hσ ↦ ?_⟩
  -- The embeddings that occur and their conjugates are disjoint and make up half of all each.
  let S : Finset (L →+* ℂ) := {τ | ρ.actionEigenspace (τ.comp (algebraMap (𝓞 L) L)) ≠ ⊥}
  have hS (τ : L →+* ℂ) : τ ∈ S ↔ ρ.actionEigenspace (τ.comp (algebraMap (𝓞 L) L)) ≠ ⊥ := by
    simp [S]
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
  carrier := {σ | ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥}
  star_mem_iff' _ := RingHom.actionEigenspace_star_ne_bot_iff h hdim

/-- The embeddings in the CM type of an action are those with a nonzero eigenspace. -/
@[simp]
theorem mem_ofAction {h : ∃ v : V, Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ ρ a v) = ⊤}
    {hdim : finrank ℚ L = 2 * finrank ℂ V} :
    σ ∈ ofAction ρ h hdim ↔ ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥ :=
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
    (hΦ : ∀ σ, σ ∈ Φ ↔ ρ.actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥) :
    ∃ (F : (Φ → ℂ) ≃ₗ[ℂ] V) (𝔟 : FractionalIdeal (𝓞 L)⁰ L), 𝔟 ≠ 0 ∧
      (∀ (a : 𝓞 L) (c : Φ → ℂ), F (Φ.evaluation (a : L) * c) = ρ a (F c)) ∧
      ∀ c : Φ → ℂ, F c ∈ Λ ↔ ∃ b ∈ 𝔟, Φ.evaluation b = c := by
  obtain ⟨v₀, hv₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    fun h : Λ = ⊥ ↦ (finrank_pos (R := ℚ) (M := L)).ne' (by rw [← hrank, h, finrank_bot])
  obtain ⟨F, hF, hFmul⟩ := exists_linearEquiv_actionEigenspace_of_span_eq_top
    (Embeddings.card L ℂ) (Submodule.span_eq_top_of_span_eq_top ℝ ℂ _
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
    (Φ.typeRepresentation.comp (algebraMap (𝓞 L) L)).actionEigenspace
      (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥ ↔ σ ∈ Φ := by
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
