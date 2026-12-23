/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.RingTheory.MvPolynomial.Ideal.FieldOfDefinition

/-!
# Subspaces of a scalar extension that descend to an intermediate field

Let `K/k` be a field extension and `V` a `k`-vector space. For an intermediate field `F` of `K/k`,
a `K`-subspace `W` of `K ⊗[k] V` *descends to* `F` (`Submodule.DescendsTo`) if it is spanned by
tensors lying in the image of `F ⊗[k] V`; equivalently, `W` is the `K`-span of an `F`-subspace of
`F ⊗[k] V`. Choosing a `k`-basis `b` of `V`, a tensor lies in the image of `F ⊗[k] V` exactly when
all of its coordinates in the base-changed basis `b.baseChange K` lie in `F`
(`Module.Basis.mem_range_rTensor_val_iff`).

The main result is that a subspace which descends to each of a family of intermediate fields
descends to their intersection (`Submodule.descendsTo_iInf_iff`); in particular a subspace
descending to `k₁` and to `k₂` descends to `k₁ ⊓ k₂` (`Submodule.DescendsTo.inf`). Neither `V` nor
`W` needs to be finite-dimensional. This is the linear-algebra core of descent of closed
subvarieties through intersecting fields of definition: the ideal of a closed subvariety of an
affine variety `Spec R` over `k`, after base change to `K`, is a `K`-subspace of `K ⊗[k] R`.

The proof identifies `K ⊗[k] V` with the space of linear forms `∑ cᵢ Xᵢ` in the polynomial ring
`K[X_i : i ∈ ι]`, through the coordinates in `b.baseChange K`. This identification preserves and
reflects having coefficients in `F`, so the statement follows from the corresponding descent for
spaces of polynomials, `Submodule.span_inter_coeffsIn_iInf_eq`.

## Main definitions

* `Submodule.DescendsTo W F`: the `K`-subspace `W` of `K ⊗[k] V` is spanned by tensors in the
  image of `F ⊗[k] V`.

## Main results

* `Module.Basis.mem_range_rTensor_val_iff`: a tensor lies in the image of `F ⊗[k] V` exactly when
  its coordinates in a base-changed basis lie in `F`.
* `Submodule.descendsTo_iff_span_inter_eq`: `W` descends to `F` exactly when it is spanned by its
  tensors in the image of `F ⊗[k] V`.
* `Submodule.descendsTo_iInf_iff`, `Submodule.descendsTo_inf_iff`: a subspace descends to an
  intersection of intermediate fields exactly when it descends to each of them.

## References

* J. Xie and X. Yuan, *Geometric Bogomolov conjecture in arbitrary characteristics*, Lemma 3.4
  and its proof.
-/

public section

open TensorProduct Set MvPolynomial

namespace Module.Basis

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]

/-- **Rational tensors in coordinates.** For a `k`-basis `b` of `V`, a tensor of `K ⊗[k] V` lies
in the image of `F ⊗[k] V` exactly when all of its coordinates in the base-changed basis
`b.baseChange K` lie in `F`. -/
theorem mem_range_rTensor_val_iff {ι : Type*} (b : Basis ι k V) {F : IntermediateField k K}
    {x : K ⊗[k] V} :
    x ∈ LinearMap.range (F.val.toLinearMap.rTensor V) ↔ ∀ i, (b.baseChange K).repr x i ∈ F := by
  constructor
  · rintro ⟨y, rfl⟩ i
    induction y using TensorProduct.inductionOn with
    | tmul a v => simpa using F.smul_mem (x := b.repr v i) a.property
    | add y z hy hz => simpa using F.add_mem hy hz
  · intro h
    rw [← (b.baseChange K).linearCombination_repr x, Finsupp.linearCombination_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦
      ⟨⟨_, h i⟩ ⊗ₜ b i, by simp [smul_tmul']⟩

end Module.Basis

namespace Submodule

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]

/-- A `K`-subspace `W` of `K ⊗[k] V` *descends to* an intermediate field `F` of `K/k` if it is
spanned by tensors in the image of `F ⊗[k] V`. -/
def DescendsTo (W : Submodule K (K ⊗[k] V)) (F : IntermediateField k K) : Prop :=
  ∃ t ⊆ (LinearMap.range (F.val.toLinearMap.rTensor V) : Set (K ⊗[k] V)), span K t = W

variable {W : Submodule K (K ⊗[k] V)} {F G : IntermediateField k K}

/-- The defining property of a subspace descending to `F`: it is the span of a set of tensors in
the image of `F ⊗[k] V`. -/
theorem descendsTo_iff :
    W.DescendsTo F ↔
      ∃ t ⊆ (LinearMap.range (F.val.toLinearMap.rTensor V) : Set (K ⊗[k] V)), span K t = W :=
  Iff.rfl

/-- The span of tensors in the image of `F ⊗[k] V` descends to `F`. -/
theorem descendsTo_span {t : Set (K ⊗[k] V)}
    (ht : t ⊆ LinearMap.range (F.val.toLinearMap.rTensor V)) : (span K t).DescendsTo F :=
  ⟨t, ht, rfl⟩

/-- A subspace descends to `F` exactly when it is spanned by its tensors in the image of
`F ⊗[k] V`. -/
theorem descendsTo_iff_span_inter_eq :
    W.DescendsTo F ↔
      span K ((W : Set (K ⊗[k] V)) ∩ LinearMap.range (F.val.toLinearMap.rTensor V)) = W := by
  refine ⟨?_, fun h ↦ ⟨_, inter_subset_right, h⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact le_antisymm (span_le.2 fun x hx ↦ hx.1) (span_mono fun x hx ↦ ⟨subset_span hx, ht hx⟩)

/-- A subspace descending to `F` descends to every larger intermediate field. -/
theorem DescendsTo.mono (h : W.DescendsTo F) (hFG : F ≤ G) : W.DescendsTo G := by
  obtain ⟨t, ht, rfl⟩ := h
  let b := Module.Basis.ofVectorSpace k V
  exact ⟨t, fun x hx ↦ b.mem_range_rTensor_val_iff.2 fun i ↦
    hFG (b.mem_range_rTensor_val_iff.1 (ht hx) i), rfl⟩

/-- Every subspace descends to `K` itself. -/
@[simp]
theorem descendsTo_top (W : Submodule K (K ⊗[k] V)) : W.DescendsTo ⊤ :=
  ⟨W, fun _ _ ↦ (Module.Basis.ofVectorSpace k V).mem_range_rTensor_val_iff.2 fun _ ↦
    IntermediateField.mem_top, span_eq W⟩

/-- The zero subspace descends to every intermediate field. -/
@[simp]
theorem bot_descendsTo (F : IntermediateField k K) :
    (⊥ : Submodule K (K ⊗[k] V)).DescendsTo F :=
  ⟨∅, empty_subset _, span_empty⟩

/-- The whole space `K ⊗[k] V` descends to every intermediate field, being spanned by the tensors
`1 ⊗ bᵢ` for a basis `b` of `V`. -/
@[simp]
theorem top_descendsTo (F : IntermediateField k K) :
    (⊤ : Submodule K (K ⊗[k] V)).DescendsTo F := by
  let b := Module.Basis.ofVectorSpace k V
  refine ⟨range (b.baseChange K), ?_, (b.baseChange K).span_eq⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨1 ⊗ₜ b i, by simp⟩

/-- The sum of two subspaces descending to `F` descends to `F`. -/
theorem DescendsTo.sup {W₁ W₂ : Submodule K (K ⊗[k] V)} (h₁ : W₁.DescendsTo F)
    (h₂ : W₂.DescendsTo F) : (W₁ ⊔ W₂).DescendsTo F := by
  obtain ⟨t₁, ht₁, rfl⟩ := h₁
  obtain ⟨t₂, ht₂, rfl⟩ := h₂
  exact ⟨t₁ ∪ t₂, union_subset ht₁ ht₂, span_union t₁ t₂⟩

/-- The coordinate of index `single i 1` of the linear form `∑ cⱼ Xⱼ` is `cᵢ`. -/
private theorem coeff_single_linearCombination_X {ι : Type*} (c : ι →₀ K) (i : ι) :
    (Finsupp.linearCombination K (X : ι → MvPolynomial ι K) c).coeff (Finsupp.single i 1) =
      c i := by
  classical
  simp [Finsupp.linearCombination_apply, Finsupp.sum, coeff_X, Finsupp.single_left_inj one_ne_zero,
    eq_comm]

/-- **Descent through an intersection of intermediate fields.** A `K`-subspace of `K ⊗[k] V`
descends to the intersection of a family of intermediate fields of `K/k` exactly when it descends
to each of them. -/
@[simp]
theorem descendsTo_iInf_iff {κ : Sort*} {F : κ → IntermediateField k K} :
    W.DescendsTo (⨅ i, F i) ↔ ∀ i, W.DescendsTo (F i) := by
  refine ⟨fun h i ↦ h.mono (iInf_le F i), fun h ↦ ?_⟩
  -- Send a tensor to the linear form `∑ cᵢ Xᵢ` whose coefficients are its coordinates `cᵢ` in a
  -- base-changed basis; this is injective and detects rationality of the tensor.
  let ι := Module.Basis.ofVectorSpaceIndex k V
  let b : Module.Basis ι k V := Module.Basis.ofVectorSpace k V
  let Φ : K ⊗[k] V →ₗ[K] MvPolynomial ι K :=
    Finsupp.linearCombination K X ∘ₗ (b.baseChange K).repr.toLinearMap
  have hΦ (x : K ⊗[k] V) (i) : (Φ x).coeff (Finsupp.single i 1) = (b.baseChange K).repr x i :=
    coeff_single_linearCombination_X _ i
  have hinj : Function.Injective Φ := fun x y hxy ↦ (b.baseChange K).repr.injective <|
    Finsupp.ext fun i ↦ by rw [← hΦ, ← hΦ, hxy]
  have hmem (E : IntermediateField k K) (x : K ⊗[k] V) :
      Φ x ∈ coeffsIn ι E.toSubfield.toSubring.toAddSubgroup.toIntSubmodule ↔
        x ∈ LinearMap.range (E.val.toLinearMap.rTensor V) := by
    rw [b.mem_range_rTensor_val_iff]
    refine ⟨fun hx i ↦ hΦ x i ▸ mem_coeffsIn_subfield_iff.1 hx _, fun hx ↦ ?_⟩
    simp only [Φ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦ ?_
    rw [smul_eq_C_mul, C_mul_X_eq_monomial]
    exact monomial_mem_coeffsIn.2 ((AddSubgroup.mem_toIntSubmodule _ _).2 (hx i))
  have key (E : IntermediateField k K) : W.DescendsTo E ↔
      span K ((W.map Φ : Set (MvPolynomial ι K)) ∩
        coeffsIn ι E.toSubfield.toSubring.toAddSubgroup.toIntSubmodule) = W.map Φ := by
    have hset : ((W.map Φ : Set (MvPolynomial ι K)) ∩
        coeffsIn ι E.toSubfield.toSubring.toAddSubgroup.toIntSubmodule) =
          Φ '' ((W : Set (K ⊗[k] V)) ∩ LinearMap.range (E.val.toLinearMap.rTensor V)) := by
      ext p
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hp⟩
        exact ⟨x, ⟨hx, (hmem E x).1 hp⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxE⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hmem E x).2 hxE⟩
    rw [descendsTo_iff_span_inter_eq, hset, ← map_span, (map_injective_of_injective hinj).eq_iff]
  rw [key, IntermediateField.iInf_toSubfield]
  exact span_inter_coeffsIn_iInf_eq fun i ↦ (key _).1 (h i)

/-- A `K`-subspace of `K ⊗[k] V` descends to `F ⊓ G` exactly when it descends to `F` and to
`G`. -/
@[simp]
theorem descendsTo_inf_iff : W.DescendsTo (F ⊓ G) ↔ W.DescendsTo F ∧ W.DescendsTo G := by
  rw [inf_eq_iInf, descendsTo_iInf_iff]
  simp [and_comm]

/-- **Descent through intersecting fields.** A `K`-subspace of `K ⊗[k] V` descending to `F` and
to `G` descends to `F ⊓ G`. -/
theorem DescendsTo.inf (hF : W.DescendsTo F) (hG : W.DescendsTo G) : W.DescendsTo (F ⊓ G) :=
  descendsTo_inf_iff.2 ⟨hF, hG⟩

end Submodule
