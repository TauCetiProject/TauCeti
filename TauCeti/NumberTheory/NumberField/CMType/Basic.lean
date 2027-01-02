/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.Algebra.Star.Basic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
import Mathlib.Data.Sym.Sym2
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.Algebra.Prod
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# CM types

A **CM type** on a commutative ring `E` is a set `Φ` of ring homomorphisms `E → ℂ` containing
exactly one embedding from each conjugate pair `{φ, conj ∘ φ}`: the conjugate `star φ` of an
embedding lies in `Φ` exactly when `φ` does not. On a CM field, or a finite product of CM fields,
a CM type is the choice of one complex extension of each real embedding of the maximal totally
real subalgebra; for an abelian variety with complex multiplication by `E` it records the
characters through which `E` acts on the tangent space.

Imposing the partition condition on an arbitrary commutative ring keeps the definition free of
the structure of `E`. It already forces every embedding to differ from its conjugate
(`TauCeti.CMType.ringHom_star_ne_self`), and CM types exist exactly when no embedding is real
(`TauCeti.CMType.nonempty_iff`), so a number field carries a CM type exactly when it is totally
complex. In particular `ℚ` has no CM type.

## Main definitions

* `TauCeti.CMType E`: the CM types on `E`, a `SetLike` family of sets of embeddings `E →+* ℂ`.
* `star Φ`: the complementary CM type `ιΦ = {conj ∘ φ : φ ∈ Φ}`, whose embeddings are those not in
  `Φ`; this makes `CMType E` an `InvolutiveStar`.
* `TauCeti.CMType.evaluation Φ`: simultaneous evaluation `E →+* (Φ → ℂ)`,
  `a ↦ (φ(a))_{φ ∈ Φ}`, at the embeddings of `Φ`.
* `TauCeti.CMType.evaluationLattice Φ Λ`: the image in `Φ → ℂ` of a submodule `Λ` of `E` under
  this evaluation, as a `ℤ`-submodule.
* `TauCeti.CMType.evaluationLatticeEquiv Φ Λ h`: the `ℤ`-linear equivalence of `Λ` with this image,
  when the evaluation is injective.
* `TauCeti.CMType.ofPair φ`: the CM type `{φ}` when the embeddings are exactly `φ` and its
  distinct conjugate, as for an imaginary quadratic field.
* `TauCeti.CMType.induced Φ₀ f`: the CM type induced along `f : E₀ →+* E` by a CM type `Φ₀` on
  `E₀`, consisting of the embeddings `φ` with `φ ∘ f ∈ Φ₀`.
* `TauCeti.CMType.StarCompCommute E`: every ring endomorphism of `ℂ` commutes with complex
  conjugation on the embeddings of `E`, as on a CM field.
* The action `σΦ = {σ ∘ φ : φ ∈ Φ}` of `Aut(ℂ)` on the CM types of such an `E`.
* `TauCeti.CMType.embedding Φ w`: for a field `E`, the embedding `Φ_w` of `Φ` inducing the
  infinite place `w`, so that `Φ` amounts to a choice of complex embedding above each place.
* `TauCeti.CMType.equivInfinitePlace Φ`: the equivalence between the embeddings of `Φ` and all
  infinite places, with inverse given by `Φ.embedding`.

## Main results

* `TauCeti.CMType.star_mem_iff`: `star φ ∈ Φ ↔ φ ∉ Φ`.
* `TauCeti.CMType.coe_ne_univ`, `TauCeti.CMType.coe_ne_empty`: when `E` has an embedding, a CM
  type is neither the full set of embeddings nor empty.
* `TauCeti.CMType.coe_star_eq_image`: `ιΦ` is the image of `Φ` under conjugation.
* `TauCeti.CMType.card_ringHom_eq_two_mul`: `#Hom(E, ℂ) = 2 * #Φ`, so all CM types on `E` have
  the same size (`TauCeti.CMType.card_eq_card`), and
  `TauCeti.CMType.two_mul_card_eq_finrank`: `2 * #Φ = [E : ℚ]` for a number field `E`.
* `TauCeti.CMType.equivSet`, `TauCeti.CMType.card_eq_two_pow`: relative to a reference type
  `Φ₀`, CM types correspond to subsets of `Φ₀`, so there are `2 ^ #Φ₀` of them.
* `TauCeti.CMType.two_mul_ncard_mem`, `TauCeti.CMType.four_mul_ncard_mem_and_mem`: half of the CM
  types contain a given embedding, and a quarter contain two embeddings from different conjugate
  pairs (when there are infinitely many CM types, both counts are `0`).
* `TauCeti.CMType.nonempty_iff`: `E` has a CM type iff no embedding `E →+* ℂ` is real, and
  `TauCeti.CMType.nonempty_iff_isTotallyComplex`: a field has a CM type iff it is totally
  complex. In particular every CM field has a CM type.
* `TauCeti.CMType.evaluation_injective`: for a field with a complex embedding, `a ↦ (φ a)_φ` is
  injective.
* `TauCeti.CMType.induced_induced`, `TauCeti.CMType.star_induced`: inducing is transitive and
  commutes with conjugation.
* `TauCeti.CMType.induced_algebraMap_injective`: inducing along an algebraic extension of fields
  is injective, since every complex embedding extends (`NumberField.ComplexEmbedding.lift`).
* `TauCeti.CMType.exists_induced_algebraMap_eq_iff`: the fibre criterion, a CM type on `E` is
  induced from the subextension `F` exactly when membership depends only on the restriction
  to `F`.
* `TauCeti.CMType.exists_induced_top_eq`: every CM type is induced from itself, through the top
  subfield.
* `TauCeti.CMType.instStarCompCommutePi`: a finite product of rings with `StarCompCommute`, such
  as a finite product of CM fields, has it.
* `TauCeti.CMType.instStarCompCommuteProd`: a binary product of rings with `StarCompCommute` has
  it, by `RingHom.exists_eq_comp_fst_or_snd`.
* `TauCeti.CMType.StarCompCommute.of_surjective`: a quotient of a ring with `StarCompCommute`
  has it.
* `TauCeti.CMType.StarCompCommute.of_coe_eq_singleton`: a ring with a one-element CM type has
  `TauCeti.CMType.StarCompCommute`.
* `TauCeti.CMType.coe_smul`: `σΦ` is the image of `Φ` under `φ ↦ σ ∘ φ`, so an automorphism
  fixing every embedding acts trivially (`TauCeti.CMType.smul_eq_self_of_forall_comp_eq`), and
  `TauCeti.CMType.star_smul`: `ι(σΦ) = σ(ιΦ)`; complex conjugation acts as `Φ ↦ ιΦ`
  (`TauCeti.CMType.starRingAut_smul`).
* `TauCeti.CMType.embedding_eq_iff`: `Φ_w` is the unique embedding of `Φ` inducing `w`.
* `TauCeti.CMType.finprod_mem_eq_prod_embedding`, `TauCeti.CMType.finsum_mem_eq_sum_embedding`: a
  finite product or sum over the embeddings of `Φ` is the product or sum over the infinite places
  `w` of the terms at `Φ_w`. `TauCeti.CMType.prod_embedding_smul` computes the product over `σΦ`;
  for a function invariant under conjugation the product does not depend on the type
  (`TauCeti.CMType.prod_embedding_eq_of_forall_star`).
* `TauCeti.CMType.flipPair`: the CM type obtained from `Φ` by exchanging the choice in one conjugate
  pair; `TauCeti.CMType.prod_embedding_mul_apply_star` is its effect on a product.
* `TauCeti.CMType.card_infinitePlace`: there are as many infinite places as embeddings in `Φ`.
* `TauCeti.CMType.prod_ringHom_eq_prod_infinitePlace`: a product over the complex embeddings is a
  product over the infinite places `w` of the factors at `Φ_w` and `conj Φ_w`. Hence
  (`NumberField.IsCMField.prod_ringHom_eq_one_of_mul_star_eq_one`) the product of the `σ d` over
  the complex embeddings `σ` of a CM field is `1` if `d * star d = 1`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Definition 1.8 and the paragraph after it, p.11, and
  p.13, footnote 3.

## Provenance

`TauCeti.CMType.prod_ringHom_eq_prod_infinitePlace` is adapted from
`New.prod_embeddings_eq_prod_pairs` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from `https://github.com/lsernau/grh-lean`.
-/

public section

open NumberField

namespace TauCeti

/-- A **CM type** on a commutative ring `E`: a set of ring homomorphisms `E →+* ℂ` containing
exactly one embedding from each conjugate pair `{φ, star φ}`, where `star φ = conj ∘ φ`. On a CM
algebra this is the choice of one complex extension of each real embedding of its maximal totally
real subalgebra. -/
structure CMType (E : Type*) [CommRing E] where
  /-- The complex embeddings selected by the type. -/
  carrier : Set (E →+* ℂ)
  /-- The conjugate of an embedding lies in the type exactly when the embedding does not. -/
  star_mem_iff' : ∀ φ : E →+* ℂ, star φ ∈ carrier ↔ φ ∉ carrier

namespace CMType

variable {E : Type*} [CommRing E]

instance : SetLike (CMType E) (E →+* ℂ) where
  coe := carrier
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; congr

@[simp]
theorem mem_carrier {Φ : CMType E} {φ : E →+* ℂ} : φ ∈ Φ.carrier ↔ φ ∈ Φ :=
  Iff.rfl

@[simp]
theorem coe_mk (s : Set (E →+* ℂ)) (h : ∀ φ : E →+* ℂ, star φ ∈ s ↔ φ ∉ s) :
    ((⟨s, h⟩ : CMType E) : Set (E →+* ℂ)) = s :=
  rfl

/-- Two CM types with the same embeddings are equal. -/
@[ext]
theorem ext {Φ Ψ : CMType E} (h : ∀ φ, φ ∈ Φ ↔ φ ∈ Ψ) : Φ = Ψ :=
  SetLike.ext h

/-- The conjugate of an embedding lies in a CM type exactly when the embedding does not. -/
@[simp]
theorem star_mem_iff (Φ : CMType E) (φ : E →+* ℂ) : star φ ∈ Φ ↔ φ ∉ Φ :=
  Φ.star_mem_iff' φ

/-- No embedding is its own conjugate when `E` carries a CM type. -/
theorem ringHom_star_ne_self (Φ : CMType E) (φ : E →+* ℂ) : star φ ≠ φ := fun h ↦
  iff_not_self (h ▸ Φ.star_mem_iff φ)

/-- A CM type is not the full set of embeddings when `E` has an embedding: it would contain a
whole conjugate pair. -/
theorem coe_ne_univ [Nonempty (E →+* ℂ)] (Φ : CMType E) : (Φ : Set (E →+* ℂ)) ≠ Set.univ :=
  fun hΦ ↦ by
    obtain ⟨φ⟩ := ‹Nonempty (E →+* ℂ)›
    have h := Φ.star_mem_iff φ
    simp [← SetLike.mem_coe, hΦ] at h

/-- A CM type is not empty when `E` has an embedding: it would miss a whole conjugate pair. -/
theorem coe_ne_empty [Nonempty (E →+* ℂ)] (Φ : CMType E) : (Φ : Set (E →+* ℂ)) ≠ ∅ :=
  fun hΦ ↦ by
    obtain ⟨φ⟩ := ‹Nonempty (E →+* ℂ)›
    have h := Φ.star_mem_iff φ
    simp [← SetLike.mem_coe, hΦ] at h

/-- If the embeddings of `E` are exactly an embedding `φ` and its distinct conjugate, then the
singleton `{φ}` is a CM type. -/
def ofPair (φ : E →+* ℂ) (hφ : star φ ≠ φ) (h : ∀ ψ : E →+* ℂ, ψ = φ ∨ ψ = star φ) :
    CMType E where
  carrier := {φ}
  star_mem_iff' ψ := by
    rcases h ψ with rfl | rfl
    · simpa using hφ
    · simpa [eq_comm] using hφ

@[simp]
theorem coe_ofPair (φ : E →+* ℂ) (hφ : star φ ≠ φ) (h : ∀ ψ : E →+* ℂ, ψ = φ ∨ ψ = star φ) :
    (ofPair φ hφ h : Set (E →+* ℂ)) = {φ} :=
  (rfl)

@[simp]
theorem mem_ofPair {φ : E →+* ℂ} {hφ : star φ ≠ φ} {h : ∀ ψ : E →+* ℂ, ψ = φ ∨ ψ = star φ}
    {ψ : E →+* ℂ} : ψ ∈ ofPair φ hφ h ↔ ψ = φ :=
  Iff.rfl

/-- **Existence of CM types.** A commutative ring carries a CM type exactly when no complex
embedding is its own conjugate: choose one embedding from each conjugate pair. -/
theorem nonempty_iff : Nonempty (CMType E) ↔ ∀ φ : E →+* ℂ, star φ ≠ φ := by
  refine ⟨fun ⟨Φ⟩ ↦ Φ.ringHom_star_ne_self, fun h ↦ ?_⟩
  -- Identify each embedding with its conjugate and keep the chosen representative of each pair.
  let s : Setoid (E →+* ℂ) := Setoid.ker fun φ ↦ s(φ, star φ)
  let r : (E →+* ℂ) → (E →+* ℂ) := fun φ ↦ (Quotient.mk s φ).out
  have hr (φ : E →+* ℂ) : r φ = φ ∨ r φ = star φ := by
    have : s(r φ, star (r φ)) = s(φ, star φ) := Setoid.ker_def.mp (Quotient.mk_out (s := s) φ)
    rcases Sym2.eq_iff.mp this with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> simp [h₁]
  have hr_star (φ : E →+* ℂ) : r (star φ) = r φ :=
    congrArg Quotient.out (Quotient.sound (s := s) (by simp [s, Sym2.eq_swap]))
  refine ⟨⟨{φ | r φ = φ}, fun φ ↦ ?_⟩⟩
  simp only [Set.mem_ofPred_eq]
  rw [hr_star]
  rcases hr φ with h₁ | h₁ <;> rw [h₁]
  · simpa using (h φ).symm
  · simpa using h φ

/-- A field carries a CM type exactly when it is totally complex. -/
theorem nonempty_iff_isTotallyComplex {K : Type*} [Field K] :
    Nonempty (CMType K) ↔ IsTotallyComplex K := by
  rw [nonempty_iff, isTotallyComplex_iff]
  refine ⟨fun h w ↦ ?_, fun h φ ↦ ?_⟩
  · rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
    exact h w.embedding
  · exact fun hφ ↦ @IsTotallyComplex.complexEmbedding_not_isReal K _ ⟨h⟩ φ
      (ComplexEmbedding.isReal_iff.mpr hφ)

instance {K : Type*} [Field K] [IsTotallyComplex K] : Nonempty (CMType K) :=
  nonempty_iff_isTotallyComplex.mpr inferInstance

/-- `ℚ` has no CM type: its only complex embedding is real. -/
instance : IsEmpty (CMType ℚ) :=
  ⟨fun Φ ↦ Φ.ringHom_star_ne_self (Rat.castHom ℂ) (Subsingleton.elim _ _)⟩

/-! ### Simultaneous evaluation -/

/-- Simultaneous evaluation `a ↦ (φ(a))_{φ ∈ Φ}` of `E` at the embeddings of the CM type `Φ`. -/
noncomputable def evaluation (Φ : CMType E) : E →+* Φ → ℂ :=
  RingHom.pi fun φ : Φ ↦ (φ : E →+* ℂ)

/-- The coordinates of the evaluation of `a` are the values `φ(a)`. -/
@[simp]
theorem evaluation_apply (Φ : CMType E) (a : E) (φ : Φ) : Φ.evaluation a φ = (φ : E →+* ℂ) a :=
  (rfl)

/-- The image `{(φ(a))_{φ ∈ Φ} : a ∈ Λ}` in `Φ → ℂ` of a submodule `Λ` of `E`, such as a fractional
ideal of a number field, as a `ℤ`-submodule. -/
noncomputable def evaluationLattice {R : Type*} [Ring R] [Module R E] (Φ : CMType E)
    (Λ : Submodule R E) : Submodule ℤ (Φ → ℂ) :=
  (Λ.restrictScalars ℤ).map (Φ.evaluation : E →+ (Φ → ℂ)).toIntLinearMap

theorem evaluationLattice_def {R : Type*} [Ring R] [Module R E] (Φ : CMType E)
    (Λ : Submodule R E) : Φ.evaluationLattice Λ =
      (Λ.restrictScalars ℤ).map (Φ.evaluation : E →+ (Φ → ℂ)).toIntLinearMap :=
  (rfl)

@[simp]
theorem mem_evaluationLattice {R : Type*} [Ring R] [Module R E] {Φ : CMType E}
    {Λ : Submodule R E} {v : Φ → ℂ} :
    v ∈ Φ.evaluationLattice Λ ↔ ∃ a ∈ Λ, Φ.evaluation a = v := by
  simp only [evaluationLattice_def, Submodule.mem_map, Submodule.restrictScalars_mem,
    AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_ofClass]

/-- The evaluation at the embeddings of `Φ`, as a `ℤ`-linear equivalence of `Λ` with its image
`Φ.evaluationLattice Λ`. It needs the evaluation to be injective, which holds for every field `E`
with a complex embedding. -/
noncomputable def evaluationLatticeEquiv {R : Type*} [Ring R] [Module R E] (Φ : CMType E)
    (Λ : Submodule R E) (h : Function.Injective Φ.evaluation) : Λ ≃ₗ[ℤ] Φ.evaluationLattice Λ :=
  ((Λ.restrictScalarsEquiv ℤ R E).symm.toAddEquiv.trans
    (Submodule.equivMapOfInjective (Φ.evaluation : E →+ (Φ → ℂ)).toIntLinearMap h
      (Λ.restrictScalars ℤ)).toAddEquiv).toIntLinearEquiv

@[simp]
theorem coe_evaluationLatticeEquiv_apply {R : Type*} [Ring R] [Module R E] (Φ : CMType E)
    (Λ : Submodule R E) (h : Function.Injective Φ.evaluation) (a : Λ) :
    (Φ.evaluationLatticeEquiv Λ h a : Φ → ℂ) = Φ.evaluation (a : E) :=
  Submodule.coe_equivMapOfInjective_apply (Φ.evaluation : E →+ (Φ → ℂ)).toIntLinearMap h _ _

/-- For a field with a complex embedding, the simultaneous evaluation at a CM type is injective. -/
theorem evaluation_injective {K : Type*} [Field K] [Nonempty (K →+* ℂ)] (Φ : CMType K) :
    Function.Injective Φ.evaluation := by
  obtain ⟨φ, hφ⟩ := Set.ne_empty_iff_nonempty.1 Φ.coe_ne_empty
  have : Nonempty Φ := ⟨⟨φ, hφ⟩⟩
  exact Φ.evaluation.injective

/-! ### The complementary type -/

/-- The **complementary CM type** `ιΦ = {conj ∘ φ : φ ∈ Φ}`: its embeddings are exactly those not
in `Φ` (`TauCeti.CMType.mem_star`, `TauCeti.CMType.coe_star_eq_image`). -/
instance : InvolutiveStar (CMType E) where
  star Φ := ⟨(Φ : Set (E →+* ℂ))ᶜ, fun φ ↦ by simp⟩
  star_involutive Φ := SetLike.coe_injective (compl_compl _)

@[simp]
theorem coe_star (Φ : CMType E) : ((star Φ : CMType E) : Set (E →+* ℂ)) = (Φ : Set _)ᶜ :=
  rfl

@[simp]
theorem mem_star {Φ : CMType E} {φ : E →+* ℂ} : φ ∈ star Φ ↔ φ ∉ Φ :=
  Iff.rfl

/-- The complementary type is the image of `Φ` under conjugation, `ιΦ = {conj ∘ φ : φ ∈ Φ}`. -/
theorem coe_star_eq_image (Φ : CMType E) :
    ((star Φ : CMType E) : Set (E →+* ℂ)) = star '' (Φ : Set (E →+* ℂ)) := by
  ext φ
  refine ⟨fun h ↦ ⟨star φ, by simpa using h, star_star φ⟩, ?_⟩
  rintro ⟨ψ, hψ, rfl⟩
  simpa using hψ

/-- The complement of the CM type `{φ}` is the CM type `{star φ}`. -/
@[simp]
theorem star_ofPair (φ : E →+* ℂ) (hφ : star φ ≠ φ) (h : ∀ ψ : E →+* ℂ, ψ = φ ∨ ψ = star φ) :
    star (ofPair φ hφ h) =
      ofPair (star φ) (by simpa using hφ.symm) (fun ψ ↦ by simpa [or_comm] using h ψ) := by
  ext ψ
  rcases h ψ with rfl | rfl <;> simp [hφ.symm]

/-- A CM type and its complement are different whenever `E` has a complex embedding. -/
theorem star_ne_self [Nonempty (E →+* ℂ)] (Φ : CMType E) : star Φ ≠ Φ := fun h ↦ by
  obtain ⟨φ⟩ := ‹Nonempty (E →+* ℂ)›
  have := SetLike.ext_iff.mp h φ
  simp at this

/-! ### Counting -/

/-- A CM type contains half of the complex embeddings: `#Hom(E, ℂ) = 2 * #Φ`. Both sides vanish
when there are infinitely many embeddings. -/
theorem card_ringHom_eq_two_mul (Φ : CMType E) : Nat.card (E →+* ℂ) = 2 * Nat.card Φ := by
  classical
  -- The complement of `Φ` is in bijection with `Φ` through conjugation.
  let e : ((Φ : Set (E →+* ℂ))ᶜ : Set (E →+* ℂ)) ≃ Φ :=
    { toFun φ := ⟨star φ.val, (Φ.star_mem_iff _).mpr φ.property⟩
      invFun φ := ⟨star φ.val, by simp⟩
      left_inv φ := by simp
      right_inv φ := by simp }
  rw [Nat.card_congr ((Equiv.sumCompl (· ∈ Φ)).symm.trans (Equiv.sumCongr (.refl _) e)),
    ← Nat.card_congr (Equiv.boolProdEquivSum Φ), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- All CM types on `E` have the same number `#Hom(E, ℂ) / 2` of embeddings. -/
theorem card_eq_card (Φ Ψ : CMType E) : Nat.card Φ = Nat.card Ψ := by
  have := Φ.card_ringHom_eq_two_mul.symm.trans Ψ.card_ringHom_eq_two_mul
  omega

/-- A CM type on a number field `K` has `[K : ℚ] / 2` embeddings. -/
theorem two_mul_card_eq_finrank {K : Type*} [Field K] [NumberField K] (Φ : CMType K) :
    2 * Nat.card Φ = Module.finrank ℚ K := by
  rw [← Φ.card_ringHom_eq_two_mul, Nat.card_eq_fintype_card, Embeddings.card]

/-- Relative to a reference CM type `Φ₀`, a CM type `Φ` is determined by the embeddings of `Φ₀`
it contains: an embedding `ψ ∉ Φ₀` lies in `Φ` exactly when `star ψ ∈ Φ₀` does not. -/
def equivSet (Φ₀ : CMType E) : CMType E ≃ Set Φ₀ where
  toFun Φ := {x | x.val ∈ Φ}
  invFun s :=
    { carrier := {ψ | (ψ ∈ Φ₀ → ψ ∈ Subtype.val '' s) ∧ (ψ ∉ Φ₀ → star ψ ∉ Subtype.val '' s)}
      star_mem_iff' ψ := by by_cases hψ : ψ ∈ Φ₀ <;> simp [hψ] }
  left_inv Φ := by
    ext ψ
    rw [← mem_carrier]
    by_cases hψ : ψ ∈ Φ₀ <;> simp [hψ]
  right_inv s := by
    ext x
    rw [Set.mem_ofPred_eq, ← mem_carrier]
    simp [x.property]

@[simp]
theorem mem_equivSet {Φ₀ Φ : CMType E} {x : Φ₀} : x ∈ Φ₀.equivSet Φ ↔ x.val ∈ Φ :=
  Iff.rfl

@[simp]
theorem mem_equivSet_symm {Φ₀ : CMType E} {s : Set Φ₀} {x : Φ₀} :
    x.val ∈ Φ₀.equivSet.symm s ↔ x ∈ s :=
  Set.ext_iff.mp (Φ₀.equivSet.apply_symm_apply s) x

/-- **There are `2 ^ d` CM types** on a ring with `2 * d` complex embeddings, one for each choice
of an embedding in every conjugate pair. -/
theorem card_eq_two_pow [Finite (E →+* ℂ)] (Φ : CMType E) :
    Nat.card (CMType E) = 2 ^ Nat.card Φ := by
  classical
  have := Fintype.ofFinite Φ
  rw [Nat.card_congr Φ.equivSet, Nat.card_eq_fintype_card, Fintype.card_set,
    Nat.card_eq_fintype_card]

/-- If there are infinitely many CM types, then infinitely many of them contain a given
embedding: taking the complementary type exchanges those containing it with those omitting it. -/
private theorem infinite_setOf_mem [Infinite (CMType E)] (φ : E →+* ℂ) :
    {Ψ : CMType E | φ ∈ Ψ}.Infinite := fun hS ↦
  Set.infinite_univ (α := CMType E) <| by
    rw [← Set.union_compl_self {Ψ : CMType E | φ ∈ Ψ}]
    exact hS.union ((hS.image star).subset fun Ψ hΨ ↦ ⟨star Ψ, by simpa using hΨ, star_star Ψ⟩)

/-- Exactly half of the CM types contain a given embedding: taking the complementary type
exchanges those containing `φ` with those omitting it. If there are infinitely many CM types, both
sides are `0`. -/
theorem two_mul_ncard_mem (φ : E →+* ℂ) :
    2 * {Ψ : CMType E | φ ∈ Ψ}.ncard = Nat.card (CMType E) := by
  by_cases hfin : Finite (CMType E)
  · rw [← Set.ncard_add_ncard_compl {Ψ : CMType E | φ ∈ Ψ}, two_mul]
    congr 1
    exact Set.ncard_congr (fun Ψ _ ↦ star Ψ) (fun Ψ hΨ ↦ by simpa using hΨ)
      (fun _ _ _ _ h ↦ star_injective h) fun Ψ hΨ ↦ ⟨star Ψ, by simpa using hΨ, star_star Ψ⟩
  · have := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite, (infinite_setOf_mem φ).ncard, mul_zero]

/-- The CM type obtained from `Φ` by exchanging its choice in the conjugate pair `{φ, star φ}`. -/
def flipPair (Φ : CMType E) (φ : E →+* ℂ) : CMType E where
  carrier := {ψ | ψ ∈ Φ ↔ ¬(ψ = φ ∨ ψ = star φ)}
  star_mem_iff' ψ := by
    have h : star ψ = φ ↔ ψ = star φ := by rw [star_eq_iff_star_eq, eq_comm]
    simp only [Set.mem_ofPred_eq, star_mem_iff, h, star_inj]
    tauto

theorem mem_flipPair {Φ : CMType E} {φ ψ : E →+* ℂ} :
    ψ ∈ Φ.flipPair φ ↔ (ψ ∈ Φ ↔ ¬(ψ = φ ∨ ψ = star φ)) :=
  Iff.rfl

/-- Exchanging the choice in the pair of `φ` replaces `φ` by its conjugate or conversely. -/
@[simp]
theorem mem_flipPair_self {Φ : CMType E} {φ : E →+* ℂ} : φ ∈ Φ.flipPair φ ↔ φ ∉ Φ := by
  simp [mem_flipPair]

/-- Exchanging the choice in the pair of `φ` does not affect the other embeddings. -/
theorem mem_flipPair_of_ne {Φ : CMType E} {φ ψ : E →+* ℂ} (h₁ : ψ ≠ φ) (h₂ : ψ ≠ star φ) :
    ψ ∈ Φ.flipPair φ ↔ ψ ∈ Φ := by
  simp [mem_flipPair, h₁, h₂]

@[simp]
theorem flipPair_flipPair (Φ : CMType E) (φ : E →+* ℂ) : (Φ.flipPair φ).flipPair φ = Φ := by
  ext ψ
  simp only [mem_flipPair]
  tauto

/-- The exchange depends only on the conjugate pair of `φ`. -/
@[simp]
theorem flipPair_star (Φ : CMType E) (φ : E →+* ℂ) : Φ.flipPair (star φ) = Φ.flipPair φ := by
  ext ψ
  rw [mem_flipPair, mem_flipPair, star_star, or_comm]

/-- A quarter of the CM types contain two given embeddings from different conjugate pairs:
exchanging the choice in the pair of `ψ` matches the types containing `φ` and `ψ` with those
containing `φ` but not `ψ`. If there are infinitely many CM types, both sides are `0`. -/
theorem four_mul_ncard_mem_and_mem {φ ψ : E →+* ℂ} (h₁ : ψ ≠ φ) (h₂ : ψ ≠ star φ) :
    4 * {Ψ : CMType E | φ ∈ Ψ ∧ ψ ∈ Ψ}.ncard = Nat.card (CMType E) := by
  have h₃ : φ ≠ star ψ := fun h ↦ h₂ (by rw [h, star_star])
  have hφ (Ψ : CMType E) : φ ∈ flipPair Ψ ψ ↔ φ ∈ Ψ := mem_flipPair_of_ne h₁.symm h₃
  have hmem : ∀ Ψ ∈ {Ψ : CMType E | φ ∈ Ψ} \ {Ψ | ψ ∈ Ψ},
      flipPair Ψ ψ ∈ {Ψ : CMType E | φ ∈ Ψ ∧ ψ ∈ Ψ} := fun Ψ hΨ ↦ by simpa [hφ] using hΨ
  have h : ({Ψ : CMType E | φ ∈ Ψ} \ {Ψ | ψ ∈ Ψ}).ncard =
      {Ψ : CMType E | φ ∈ Ψ ∧ ψ ∈ Ψ}.ncard :=
    Set.ncard_congr (fun Ψ _ ↦ flipPair Ψ ψ) hmem
      (fun Ψ Ψ' _ _ h ↦ by rw [← flipPair_flipPair Ψ ψ, h, flipPair_flipPair])
      fun Ψ hΨ ↦ ⟨flipPair Ψ ψ, by simpa [hφ] using hΨ, flipPair_flipPair Ψ ψ⟩
  by_cases hfin : Finite (CMType E)
  · rw [← two_mul_ncard_mem φ,
      ← Set.ncard_inter_add_ncard_sdiff_eq_ncard {Ψ : CMType E | φ ∈ Ψ} {Ψ | ψ ∈ Ψ}, h]
    simp only [Set.inter_ofPred_eq_sep, Set.sep_ofPred]
    ring
  · have := not_finite_iff_infinite.1 hfin
    have hA : {Ψ : CMType E | φ ∈ Ψ ∧ ψ ∈ Ψ}.Infinite := fun hA ↦ infinite_setOf_mem φ <|
      (hA.union ((hA.image fun Ψ ↦ flipPair Ψ ψ).subset fun Ψ hΨ ↦
        ⟨flipPair Ψ ψ, hmem Ψ hΨ, flipPair_flipPair Ψ ψ⟩)).subset fun Ψ hΨ ↦ by
          by_cases hψΨ : ψ ∈ Ψ
          · exact Or.inl ⟨hΨ, hψΨ⟩
          · exact Or.inr ⟨hΨ, hψΨ⟩
    rw [Nat.card_eq_zero_of_infinite, hA.ncard, mul_zero]

/-! ### Induced types -/

variable {E₀ E₁ : Type*} [CommRing E₀] [CommRing E₁]

/-- The CM type **induced** along `f : E₀ →+* E` by a CM type `Φ₀` on `E₀`: the embeddings of `E`
whose composite with `f` lies in `Φ₀`. For a subalgebra `E₀ ⊆ E` these are the embeddings
restricting into `Φ₀`. -/
def induced (Φ₀ : CMType E₀) (f : E₀ →+* E) : CMType E where
  carrier := {φ | φ.comp f ∈ Φ₀}
  star_mem_iff' φ := by
    simp [← RingHom.star_comp_right]

@[simp]
theorem mem_induced {Φ₀ : CMType E₀} {f : E₀ →+* E} {φ : E →+* ℂ} :
    φ ∈ Φ₀.induced f ↔ φ.comp f ∈ Φ₀ :=
  Iff.rfl

@[simp]
theorem induced_id (Φ : CMType E) : Φ.induced (RingHom.id E) = Φ := by
  ext; simp

/-- Inducing along `E₀ → E₁ → E` in two steps is inducing along the composite. -/
@[simp]
theorem induced_induced (Φ₀ : CMType E₀) (f : E₀ →+* E₁) (g : E₁ →+* E) :
    (Φ₀.induced f).induced g = Φ₀.induced (g.comp f) := by
  ext; simp [RingHom.comp_assoc]

/-- The type induced by the complementary type is the complement of the induced type. -/
@[simp]
theorem star_induced (Φ₀ : CMType E₀) (f : E₀ →+* E) :
    star (Φ₀.induced f) = (star Φ₀).induced f := by
  ext; simp

/-! ### The action of `Aut(ℂ)` -/

/-- Every ring endomorphism `σ` of `ℂ` commutes with complex conjugation on the complex embeddings
of `E`: `conj ∘ σ ∘ φ = σ ∘ conj ∘ φ`. This holds on a CM field
(`TauCeti.CMType.instStarCompCommuteOfIsCMField`) and makes `Aut(ℂ)` act on CM types. -/
class StarCompCommute (E : Type*) [CommRing E] : Prop where
  /-- Complex conjugation commutes with `σ` on embeddings. -/
  star_comp (σ : ℂ →+* ℂ) (φ : E →+* ℂ) : star (σ.comp φ) = σ.comp (star φ)

/-- The commutation of complex conjugation with endomorphisms on embeddings passes to quotients of
the ring, since an embedding of a quotient is determined by its composite with the quotient map. -/
theorem StarCompCommute.of_surjective [StarCompCommute E₀] (f : E₀ →+* E)
    (hf : Function.Surjective f) : StarCompCommute E where
  star_comp σ φ := (RingHom.cancel_right hf).mp <| by
    simpa only [RingHom.comp_assoc, ← RingHom.star_comp_right] using
      StarCompCommute.star_comp σ (φ.comp f)

/-- The commutation of complex conjugation with endomorphisms on embeddings is preserved
by a ring equivalence. -/
theorem StarCompCommute.of_ringEquiv [StarCompCommute E] (e : E ≃+* E₀) : StarCompCommute E₀ :=
  .of_surjective e.toRingHom e.surjective

/-- **A one-element CM type forces `StarCompCommute`.** If `Φ = {φ}`, then `φ` and its conjugate are
the only embeddings, so composition with an endomorphism of `ℂ` fixes both or exchanges them. -/
theorem StarCompCommute.of_coe_eq_singleton {F : Type*} [CommRing F] {Φ : CMType F} {φ : F →+* ℂ}
    (hΦ : (Φ : Set (F →+* ℂ)) = {φ}) : StarCompCommute F where
  star_comp σ ψ := by
    have hmem (χ : F →+* ℂ) : χ ∈ Φ ↔ χ = φ := by rw [← SetLike.mem_coe, hΦ, Set.mem_singleton_iff]
    have hne : σ.comp (star ψ) ≠ σ.comp ψ := fun h ↦ Φ.ringHom_star_ne_self ψ <|
      RingHom.ext fun x ↦ σ.injective (RingHom.congr_fun h x)
    have heq {χ χ' : F →+* ℂ} (h : χ ∈ Φ ↔ χ' ∈ Φ) : χ = χ' := by
      by_cases hχ : χ ∈ Φ
      · rw [(hmem χ).mp hχ, (hmem χ').mp (h.mp hχ)]
      · have h₁ := (hmem _).mp ((Φ.star_mem_iff χ).mpr hχ)
        have h₂ := (hmem _).mp ((Φ.star_mem_iff χ').mpr (mt h.mpr hχ))
        exact star_injective (h₁.trans h₂.symm)
    refine heq ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra h'
      exact hne (heq (iff_of_false h' ((Φ.star_mem_iff _).mp h)))
    · exact (Φ.star_mem_iff _).mpr fun h' ↦ hne (heq (iff_of_true h h'))

/-- Postcomposing with an endomorphism of `ℂ` keeps an embedding non-real. -/
theorem StarCompCommute.star_comp_ne [StarCompCommute E] (σ : ℂ →+* ℂ) {φ : E →+* ℂ}
    (hφ : star φ ≠ φ) : star (σ.comp φ) ≠ σ.comp φ := by
  rw [star_comp]
  exact fun h ↦ hφ (RingHom.ext fun x ↦ σ.injective (RingHom.congr_fun h x))

/-- On a CM field, complex conjugation commutes with every ring endomorphism of `ℂ` on
embeddings (`RingHom.star_comp`). -/
instance instStarCompCommuteOfIsCMField {K : Type*} [Field K] [CharZero K]
    [Algebra.IsIntegral ℚ K] [IsCMField K] : StarCompCommute K :=
  ⟨RingHom.star_comp⟩

/-- A finite product of rings on whose complex embeddings every endomorphism of `ℂ` commutes with
complex conjugation has the same property, since every complex embedding of the product factors
through a projection (`RingHom.exists_comp_evalRingHom_eq`). In particular this holds for a
finite product of CM fields. -/
instance instStarCompCommutePi {ι : Type*} [Finite ι] (F : ι → Type*) [∀ i, CommRing (F i)]
    [∀ i, StarCompCommute (F i)] : StarCompCommute (∀ i, F i) where
  star_comp σ φ := by
    obtain ⟨i, ψ, rfl⟩ := φ.exists_comp_evalRingHom_eq
    ext x
    simpa [RingHom.star_apply, RingHom.comp_apply] using
      RingHom.congr_fun (StarCompCommute.star_comp σ ψ) (x i)

/-- If conjugation commutes with the action on the complex embeddings of both factors, it also
commutes with the action on the embeddings of their product. -/
instance instStarCompCommuteProd {E₁ E₂ : Type*} [CommRing E₁] [CommRing E₂]
    [StarCompCommute E₁] [StarCompCommute E₂] : StarCompCommute (E₁ × E₂) where
  star_comp σ φ := by
    rcases φ.exists_eq_comp_fst_or_snd with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;>
      rw [← RingHom.comp_assoc, RingHom.star_comp_right (σ.comp ψ),
        StarCompCommute.star_comp, RingHom.star_comp_right, RingHom.comp_assoc]

section StarCompCommute

variable [StarCompCommute E]

/-- `σ ∈ Aut(ℂ)` sends a CM type `Φ` to `σΦ = {σ ∘ φ : φ ∈ Φ}`, written as
`{ψ | σ⁻¹ ∘ ψ ∈ Φ}`. -/
instance : SMul (RingAut ℂ) (CMType E) where
  smul σ Φ :=
    { carrier := {ψ | (σ.symm : ℂ →+* ℂ).comp ψ ∈ Φ}
      star_mem_iff' ψ := by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← StarCompCommute.star_comp, star_mem_iff] }

/-- `ψ ∈ σΦ` exactly when `σ⁻¹ ∘ ψ ∈ Φ`. -/
theorem mem_smul {σ : RingAut ℂ} {Φ : CMType E} {ψ : E →+* ℂ} :
    ψ ∈ σ • Φ ↔ (σ.symm : ℂ →+* ℂ).comp ψ ∈ Φ :=
  Iff.rfl

/-- The action `σΦ = {σ ∘ φ : φ ∈ Φ}` of `Aut(ℂ)` on CM types. -/
instance : MulAction (RingAut ℂ) (CMType E) where
  one_smul Φ := ext fun ψ ↦ by simp [mem_smul, RingAut.one_eq_refl]
  mul_smul σ τ Φ := ext fun ψ ↦ by
    have h : ((σ * τ).symm : ℂ →+* ℂ).comp ψ =
        (τ.symm : ℂ →+* ℂ).comp ((σ.symm : ℂ →+* ℂ).comp ψ) := by
      ext; simp [← RingAut.inv_apply]
    rw [mem_smul, mem_smul, mem_smul, h]

/-- `σ ∘ φ ∈ σΦ` exactly when `φ ∈ Φ`. -/
@[simp]
theorem comp_mem_smul_iff {σ : RingAut ℂ} {Φ : CMType E} {φ : E →+* ℂ} :
    (σ : ℂ →+* ℂ).comp φ ∈ σ • Φ ↔ φ ∈ Φ := by
  rw [mem_smul, ← RingHom.comp_assoc]
  simp

/-- As a set, `σΦ` is the image of `Φ` under `φ ↦ σ ∘ φ`. -/
theorem coe_smul (σ : RingAut ℂ) (Φ : CMType E) :
    ((σ • Φ : CMType E) : Set (E →+* ℂ)) = RingHom.comp (σ : ℂ →+* ℂ) '' (Φ : Set (E →+* ℂ)) := by
  ext ψ
  refine ⟨fun h ↦ ⟨(σ.symm : ℂ →+* ℂ).comp ψ, mem_smul.mp h, RingHom.ext fun x ↦ by simp⟩, ?_⟩
  rintro ⟨φ, hφ, rfl⟩
  exact comp_mem_smul_iff.mpr hφ

/-- An automorphism of `ℂ` fixing every complex embedding of `E` acts trivially on CM types. -/
theorem smul_eq_self_of_forall_comp_eq {σ : RingAut ℂ}
    (h : ∀ φ : E →+* ℂ, (σ : ℂ →+* ℂ).comp φ = φ) (Φ : CMType E) : σ • Φ = Φ :=
  SetLike.coe_injective <| by
    rw [coe_smul, show RingHom.comp (σ : ℂ →+* ℂ) = id from funext h, Set.image_id]

/-- Taking the complementary type commutes with the action of `Aut(ℂ)`: `ι(σΦ) = σ(ιΦ)`. -/
theorem star_smul (σ : RingAut ℂ) (Φ : CMType E) : star (σ • Φ) = σ • star Φ := by
  ext ψ
  simp only [mem_star, mem_smul]

/-- Complex conjugation sends a CM type to its complementary type. -/
@[simp]
theorem starRingAut_smul (Φ : CMType E) : (starRingAut : RingAut ℂ) • Φ = star Φ := by
  ext ψ
  have h : ((starRingAut : RingAut ℂ).symm : ℂ →+* ℂ).comp ψ = star ψ :=
    RingHom.ext fun _ ↦ by simp [RingEquiv.symm_apply_eq, RingHom.star_apply]
  rw [mem_smul, h, mem_star, ← star_mem_iff]

end StarCompCommute

end CMType

/-! ### Inducing along algebraic extensions -/

namespace CMType

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]

/-- Inducing along an algebraic extension of fields is injective: a CM type on `F` is recovered
from the type it induces on `E`, since every embedding of `F` extends to `E`. -/
theorem induced_algebraMap_injective :
    Function.Injective fun Φ₀ : CMType F ↦ Φ₀.induced (algebraMap F E) := by
  intro Φ₀ Φ₁ h
  ext φ₀
  simpa using SetLike.ext_iff.1 h (ComplexEmbedding.lift E φ₀)

/-- Two CM types on `F` inducing the same type along an algebraic extension `E / F` are equal. -/
@[simp]
theorem induced_algebraMap_inj {Φ₀ Φ₁ : CMType F} :
    Φ₀.induced (algebraMap F E) = Φ₁.induced (algebraMap F E) ↔ Φ₀ = Φ₁ :=
  induced_algebraMap_injective.eq_iff

/-- **The fibre criterion.** A CM type `Φ` on `E` is induced from a CM type on the subextension
`F` exactly when membership in `Φ` depends only on the restriction to `F`: two embeddings of `E`
agreeing on `F` are both in `Φ` or both outside it. -/
theorem exists_induced_algebraMap_eq_iff (Φ : CMType E) :
    (∃ Φ₀ : CMType F, Φ₀.induced (algebraMap F E) = Φ) ↔
      ∀ φ ψ : E →+* ℂ, (∀ x : F, φ (algebraMap F E x) = ψ (algebraMap F E x)) →
        (φ ∈ Φ ↔ ψ ∈ Φ) := by
  constructor
  · rintro ⟨Φ₀, rfl⟩ φ ψ h
    simp [show φ.comp (algebraMap F E) = ψ.comp (algebraMap F E) from RingHom.ext h]
  · intro h
    have key {φ ψ : E →+* ℂ} (hφψ : φ.comp (algebraMap F E) = ψ.comp (algebraMap F E)) :
        φ ∈ Φ ↔ ψ ∈ Φ :=
      h φ ψ (RingHom.congr_fun hφψ)
    -- The type on `F` consists of the embeddings whose chosen lift to `E` lies in `Φ`.
    refine ⟨⟨{φ₀ | ComplexEmbedding.lift E φ₀ ∈ Φ}, fun φ₀ ↦ ?_⟩, ?_⟩
    · -- `lift (star φ₀)` and `star (lift φ₀)` both restrict to `star φ₀`.
      have : (ComplexEmbedding.lift E (star φ₀)).comp (algebraMap F E) =
          (star (ComplexEmbedding.lift E φ₀)).comp (algebraMap F E) := by
        rw [← ComplexEmbedding.conjugate, ComplexEmbedding.conjugate_comp]
        simp
      simp only [Set.mem_ofPred_eq, key this, Φ.star_mem_iff]
    · ext φ
      exact key (ComplexEmbedding.lift_comp_algebraMap E _)

/-- Every CM type is induced from itself, through the top subfield. -/
theorem exists_induced_top_eq [Algebra ℚ E] (Φ : CMType E) :
    ∃ Φ₀ : CMType (⊤ : IntermediateField ℚ E), Φ₀.induced (algebraMap _ E) = Φ := by
  refine (exists_induced_algebraMap_eq_iff Φ).2 fun φ ψ h ↦ ?_
  have : φ = ψ := RingHom.ext fun y ↦ h ⟨y, IntermediateField.mem_top⟩
  rw [this]

end CMType

/-! ### The embedding of a CM type above an infinite place -/

namespace CMType

variable {E : Type*} [Field E] (Φ : CMType E)

open scoped Classical in
/-- The **embedding of a CM type `Φ` above an infinite place `w`**: of the two complex embeddings
inducing `w`, `w.embedding` and its conjugate, the one that lies in `Φ`. -/
noncomputable def embedding (w : InfinitePlace E) : E →+* ℂ :=
  if w.embedding ∈ Φ then w.embedding else star w.embedding

/-- The embedding of `Φ` above `w` is `w.embedding` when that lies in `Φ`. -/
theorem embedding_of_mem {w : InfinitePlace E} (h : w.embedding ∈ Φ) :
    Φ.embedding w = w.embedding :=
  ite_eq_left h

/-- The embedding of `Φ` above `w` is the conjugate of `w.embedding` when that is not in `Φ`. -/
theorem embedding_of_notMem {w : InfinitePlace E} (h : w.embedding ∉ Φ) :
    Φ.embedding w = star w.embedding :=
  ite_eq_right h

/-- The embedding of `Φ` above `w` lies in `Φ`. -/
theorem embedding_mem (w : InfinitePlace E) : Φ.embedding w ∈ Φ := by
  by_cases h : w.embedding ∈ Φ
  · rwa [Φ.embedding_of_mem h]
  · rwa [Φ.embedding_of_notMem h, star_mem_iff]

/-- The embedding of `Φ` above `w` induces `w`. -/
@[simp]
theorem mk_embedding (w : InfinitePlace E) : InfinitePlace.mk (Φ.embedding w) = w := by
  by_cases h : w.embedding ∈ Φ
  · rw [Φ.embedding_of_mem h, InfinitePlace.mk_embedding]
  · rw [Φ.embedding_of_notMem h, ← ComplexEmbedding.conjugate, InfinitePlace.mk_conjugate_eq,
      InfinitePlace.mk_embedding]

/-- **The embedding of `Φ` above `w` is unique**: it is the only embedding of `Φ` inducing `w`,
since the other embedding inducing `w` is its conjugate. -/
theorem embedding_eq_iff {w : InfinitePlace E} {φ : E →+* ℂ} :
    Φ.embedding w = φ ↔ φ ∈ Φ ∧ InfinitePlace.mk φ = w := by
  refine ⟨fun h ↦ h ▸ ⟨Φ.embedding_mem w, Φ.mk_embedding w⟩, fun ⟨hφ, hw⟩ ↦ ?_⟩
  rcases InfinitePlace.mk_eq_iff.mp ((Φ.mk_embedding w).trans hw.symm) with h | h
  · exact h
  · -- the conjugate of an embedding of `Φ` is not in `Φ`
    rw [ComplexEmbedding.conjugate] at h
    have := (Φ.star_mem_iff (Φ.embedding w)).1 (h ▸ hφ)
    exact absurd (Φ.embedding_mem w) this

/-- Restricting the representative of an induced CM type gives the representative at the
underlying place in the base CM type. -/
@[simp] theorem embedding_induced_comp {K L : Type*} [Field K] [Field L]
    (Φ : CMType K) (f : K →+* L) (w : InfinitePlace L) :
    ((Φ.induced f).embedding w).comp f = Φ.embedding (w.comap f) := by
  symm
  exact Φ.embedding_eq_iff.mpr ⟨mem_induced.mp ((Φ.induced f).embedding_mem w), by
    rw [← InfinitePlace.comap_mk, mk_embedding]⟩

/-- An embedding of `Φ` is the embedding of `Φ` above the place it induces. -/
@[simp]
theorem embedding_mk {φ : E →+* ℂ} (hφ : φ ∈ Φ) : Φ.embedding (InfinitePlace.mk φ) = φ :=
  Φ.embedding_eq_iff.2 ⟨hφ, rfl⟩

/-- Passing to the associated infinite place identifies the embeddings of `Φ` with all
infinite places. The inverse chooses the representative in `Φ`. -/
noncomputable def equivInfinitePlace : Φ ≃ InfinitePlace E where
  toFun φ := InfinitePlace.mk φ.val
  invFun w := ⟨Φ.embedding w, Φ.embedding_mem w⟩
  left_inv φ := Subtype.ext (Φ.embedding_mk φ.property)
  right_inv := Φ.mk_embedding

/-- The forward map forgets the choice of representative. -/
@[simp]
theorem equivInfinitePlace_apply (φ : Φ) :
    Φ.equivInfinitePlace φ = InfinitePlace.mk φ.val := (rfl)

/-- The inverse recovers the member of `Φ` that gives the place. -/
@[simp]
theorem equivInfinitePlace_symm_mk (φ : Φ) :
    Φ.equivInfinitePlace.symm (InfinitePlace.mk φ.val) = φ :=
  Φ.equivInfinitePlace.symm_apply_apply φ

/-- The inverse is the chosen embedding above the place, viewed as a member of `Φ`. -/
@[simp]
theorem coe_equivInfinitePlace_symm_apply (w : InfinitePlace E) :
    (Φ.equivInfinitePlace.symm w).val = Φ.embedding w := (rfl)

/-- The embedding of the complementary type above `w` is the conjugate of that of `Φ`. -/
@[simp]
theorem embedding_star (w : InfinitePlace E) : (star Φ).embedding w = star (Φ.embedding w) :=
  (star Φ).embedding_eq_iff.2 ⟨by simpa using Φ.embedding_mem w, by
    rw [← ComplexEmbedding.conjugate, InfinitePlace.mk_conjugate_eq, mk_embedding]⟩

/-- Exchanging the choice of `Φ` in the pair of `φ` replaces the embedding above the place of `φ` by
its conjugate. -/
@[simp]
theorem embedding_flipPair_mk (φ : E →+* ℂ) :
    (Φ.flipPair φ).embedding (.mk φ) = star (Φ.embedding (.mk φ)) := by
  have h : Φ.flipPair φ = Φ.flipPair (Φ.embedding (.mk φ)) := by
    rcases InfinitePlace.mk_eq_iff.1 (Φ.mk_embedding (.mk φ)) with h | h
    · rw [h]
    · exact (congrArg Φ.flipPair h).symm.trans (Φ.flipPair_star _)
  refine (Φ.flipPair φ).embedding_eq_iff.2 ⟨?_, ?_⟩
  · rw [star_mem_iff, h, mem_flipPair_self, not_not]
    exact Φ.embedding_mem _
  · rw [← ComplexEmbedding.conjugate, InfinitePlace.mk_conjugate_eq, mk_embedding]

/-- Exchanging the choice of `Φ` in the pair of `φ` does not change the embeddings above the other
places. -/
theorem embedding_flipPair_of_ne {φ : E →+* ℂ} {w : InfinitePlace E} (h : w ≠ .mk φ) :
    (Φ.flipPair φ).embedding w = Φ.embedding w := by
  refine (Φ.flipPair φ).embedding_eq_iff.2 ⟨(mem_flipPair_of_ne ?_ ?_).2 (Φ.embedding_mem w),
    Φ.mk_embedding w⟩
  · exact fun hφ ↦ h (by rw [← hφ, mk_embedding])
  · refine fun hφ ↦ h ?_
    rw [← Φ.mk_embedding w, hφ, ← ComplexEmbedding.conjugate, InfinitePlace.mk_conjugate_eq]

/-- A finite product over the embeddings of `Φ` is the product, over the infinite places `w`, of
the factors at the embeddings `Φ_w`. -/
@[to_additive
/-- A finite sum over the embeddings of `Φ` is the sum, over the infinite places `w`, of the
terms at the embeddings `Φ_w`. -/]
theorem finprod_mem_eq_prod_embedding [Fintype (InfinitePlace E)] {M : Type*} [CommMonoid M]
    (F : (E →+* ℂ) → M) :
    ∏ᶠ φ ∈ (Φ : Set (E →+* ℂ)), F φ = ∏ w, F (Φ.embedding w) := by
  have h : (Φ : Set (E →+* ℂ)) = Set.range Φ.embedding :=
    Set.ext fun φ ↦ ⟨fun hφ ↦ ⟨.mk φ, Φ.embedding_mk hφ⟩, by
      rintro ⟨w, rfl⟩
      exact Φ.embedding_mem w⟩
  rw [h, finprod_mem_range (Function.LeftInverse.injective Φ.mk_embedding),
    finprod_eq_prod_of_fintype]

/-- If the CM type `Ψ` is the image of `Φ` under a map `f` of embeddings, then the product over `Ψ`
is the product over `Φ` of the factors at the embeddings `f φ`, both products being indexed by the
infinite places. The map `f` is injective on `Φ`, because `Φ` and `Ψ` have equally many elements. -/
@[to_additive
/-- If the CM type `Ψ` is the image of `Φ` under a map `f` of embeddings, then the sum over `Ψ` is
the sum over `Φ` of the terms at the embeddings `f φ`, both sums being indexed by the infinite
places. The map `f` is injective on `Φ`, because `Φ` and `Ψ` have equally many elements. -/]
theorem prod_embedding_eq_of_coe_eq_image [Fintype (InfinitePlace E)] {M : Type*} [CommMonoid M]
    {Ψ : CMType E} {f : (E →+* ℂ) → (E →+* ℂ)} (hΨ : (Ψ : Set (E →+* ℂ)) = f '' Φ)
    (F : (E →+* ℂ) → M) :
    ∏ w, F (Ψ.embedding w) = ∏ w, F (f (Φ.embedding w)) := by
  have hfin : (Φ : Set (E →+* ℂ)).Finite :=
    (Set.finite_range Φ.embedding).subset fun φ hφ ↦ ⟨.mk φ, Φ.embedding_mk hφ⟩
  have hcard : (Ψ : Set (E →+* ℂ)).ncard = (Φ : Set (E →+* ℂ)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, SetLike.coe_sort_coe,
      Ψ.card_eq_card Φ]
  rw [hΨ] at hcard
  have hf : Set.InjOn f Φ := (Set.ncard_image_iff hfin).1 hcard
  rw [← finprod_mem_eq_prod_embedding, hΨ, finprod_mem_image hf,
    Φ.finprod_mem_eq_prod_embedding fun φ ↦ F (f φ)]

/-- The product over `σΦ` is the product over `Φ` of the factors at the embeddings `σ ∘ φ`, both
products being indexed by the infinite places. -/
@[to_additive sum_embedding_smul
/-- The sum over `σΦ` is the sum over `Φ` of the terms at the embeddings `σ ∘ φ`, both sums being
indexed by the infinite places. -/]
theorem prod_embedding_smul [StarCompCommute E] [Fintype (InfinitePlace E)] {M : Type*}
    [CommMonoid M] (σ : RingAut ℂ) (F : (E →+* ℂ) → M) :
    ∏ w, F ((σ • Φ).embedding w) = ∏ w, F ((σ : ℂ →+* ℂ).comp (Φ.embedding w)) :=
  Φ.prod_embedding_eq_of_coe_eq_image (coe_smul σ Φ) F

/-- The product over a CM type of a function invariant under complex conjugation does not depend on
the CM type, because every CM type contains one embedding from each conjugate pair. -/
@[to_additive
/-- The sum over a CM type of a function invariant under complex conjugation does not depend on
the CM type, because every CM type contains one embedding from each conjugate pair. -/]
theorem prod_embedding_eq_of_forall_star [Fintype (InfinitePlace E)] {M : Type*} [CommMonoid M]
    (Ψ : CMType E) {F : (E →+* ℂ) → M} (hF : ∀ φ, F (star φ) = F φ) :
    ∏ w, F (Φ.embedding w) = ∏ w, F (Ψ.embedding w) := by
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rcases InfinitePlace.mk_eq_iff.mp ((Φ.mk_embedding w).trans (Ψ.mk_embedding w).symm) with h | h
  · rw [h]
  · rw [← h, ComplexEmbedding.conjugate, hF]

/-- The product over `Φ` of a function invariant under complex conjugation does not change if every
embedding `φ` of `Φ` is replaced by `σ ∘ φ`, because `σΦ` is again a CM type. -/
@[to_additive
/-- The sum over `Φ` of a function invariant under complex conjugation does not change if every
embedding `φ` of `Φ` is replaced by `σ ∘ φ`, because `σΦ` is again a CM type. -/]
theorem prod_embedding_comp_eq_of_forall_star [StarCompCommute E] [Fintype (InfinitePlace E)]
    {M : Type*} [CommMonoid M] (σ : RingAut ℂ) {F : (E →+* ℂ) → M} (hF : ∀ φ, F (star φ) = F φ) :
    ∏ w, F ((σ : ℂ →+* ℂ).comp (Φ.embedding w)) = ∏ w, F (Φ.embedding w) := by
  rw [← Φ.prod_embedding_smul σ F, prod_embedding_eq_of_forall_star _ Φ hF]

/-- Replacing the embedding `φ` of `Φ` by its conjugate replaces the factor at `φ` by the factor at
the conjugate of `φ`, in a product indexed by the infinite places. -/
@[to_additive
/-- Replacing the embedding `φ` of `Φ` by its conjugate replaces the term at `φ` by the term at
the conjugate of `φ`, in a sum indexed by the infinite places. -/]
theorem prod_embedding_mul_apply_star [Fintype (InfinitePlace E)] {M : Type*} [CommMonoid M]
    {φ : E →+* ℂ} (hφ : φ ∈ Φ) (F : (E →+* ℂ) → M) :
    (∏ w, F (Φ.embedding w)) * F (star φ) =
      (∏ w, F ((Φ.flipPair φ).embedding w)) * F φ := by
  classical
  have h : ∏ w ∈ Finset.univ.erase (.mk φ), F ((Φ.flipPair φ).embedding w) =
      ∏ w ∈ Finset.univ.erase (.mk φ), F (Φ.embedding w) :=
    Finset.prod_congr rfl fun w hw ↦ by rw [Φ.embedding_flipPair_of_ne (Finset.ne_of_mem_erase hw)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (.mk φ)),
    ← Finset.mul_prod_erase _ (fun w ↦ F ((Φ.flipPair φ).embedding w)) (Finset.mem_univ (.mk φ)),
    h, embedding_flipPair_mk, Φ.embedding_mk hφ]
  ac_rfl

/-- The absolute value of `Φ_w x` is `|x|_w`. -/
@[simp]
theorem norm_embedding_apply (w : InfinitePlace E) (x : E) : ‖Φ.embedding w x‖ = w x := by
  rw [← InfinitePlace.apply, mk_embedding]

/-- The number of infinite places is the size of the CM type. -/
theorem card_infinitePlace : Nat.card (InfinitePlace E) = Nat.card Φ :=
  (Nat.card_congr Φ.equivInfinitePlace).symm

/-- A product over the complex embeddings of `E` is the product over the infinite places `v` of the
factors at `Φ_v` and at its conjugate. -/
theorem prod_ringHom_eq_prod_infinitePlace [Fintype (E →+* ℂ)] [Fintype (InfinitePlace E)]
    {M : Type*} [CommMonoid M] (f : (E →+* ℂ) → M) :
    ∏ σ, f σ = ∏ v : InfinitePlace E, f (Φ.embedding v) * f (star (Φ.embedding v)) := by
  classical
  have hstar (φ : E →+* ℂ) (hφ : φ ∉ Φ) : Φ.embedding (InfinitePlace.mk φ) = star φ :=
    Φ.embedding_eq_iff.2 ⟨(Φ.star_mem_iff φ).2 hφ, InfinitePlace.mk_conjugate_eq φ⟩
  rw [Finset.prod_mul_distrib, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ Φ) f]
  congr 1
  · exact Fintype.prod_equiv Φ.equivInfinitePlace (fun φ ↦ f φ) (fun v ↦ f (Φ.embedding v))
      fun φ ↦ by rw [equivInfinitePlace_apply, Φ.embedding_mk φ.property]
  · exact Fintype.prod_equiv
      ((Equiv.subtypeEquivRight fun _ ↦ mem_star.symm).trans (star Φ).equivInfinitePlace)
      (fun φ ↦ f φ) (fun v ↦ f (star (Φ.embedding v))) fun φ ↦ by
        rw [Equiv.trans_apply, equivInfinitePlace_apply, Equiv.subtypeEquivRight_apply_coe,
          hstar φ φ.property, star_star]

end CMType

end TauCeti

/-- For `d` in a CM field with `d * star d = 1`, the product of the `σ d` over all complex
embeddings `σ` is `1`. -/
theorem NumberField.IsCMField.prod_ringHom_eq_one_of_mul_star_eq_one {E : Type*} [Field E]
    [NumberField E] [IsCMField E] {d : E} (hd : d * star d = 1) : ∏ σ : E →+* ℂ, σ d = 1 := by
  obtain ⟨Φ⟩ : Nonempty (TauCeti.CMType E) := inferInstance
  rw [Φ.prod_ringHom_eq_prod_infinitePlace]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  rw [RingHom.star_apply, ← IsCMField.complexEmbedding_star, ← map_mul, hd, map_one]
