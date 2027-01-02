/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ComplexEmbedding.StarLift

/-!
# Tate's half transfer

Let `E` be a number field with a CM type `Φ`, on which complex conjugation commutes with `Aut(ℂ)`
(`TauCeti.CMType.StarCompCommute`), for instance a CM field, and let `H / E` be a normal extension.
Extend every complex embedding `φ` of `E` to an embedding `w φ` of `H`, in such a way that
`w (conj ∘ φ) = conj ∘ w φ` (`TauCeti.StarLift`). For `σ ∈ Aut(ℂ)` the embeddings `σ ∘ w φ` and
`w (σ ∘ φ)` both extend `σ ∘ φ`, so they differ by an element `w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ` of `Gal(H/E)`
(`TauCeti.StarLift.diff`). The product

`∏_{φ ∈ Φ} w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ`

is well defined in every abelian quotient of `Gal(H/E)`, and does not depend on the extensions `w`,
as long as these are compatible with conjugation: if `w φ` is replaced by `w φ ∘ n φ`, the product
is multiplied by the values of `n` at `Φ` and divided by those at `σΦ`, and these agree since `n` is
invariant under conjugation and both `Φ` and `σΦ` contain one embedding from each conjugate pair.
This is **Tate's half transfer**. If `E` is a CM field, `H` its Hilbert class field and `Gal(H/E)`
is identified with the class group of `E`, it describes the action of `σ` on abelian varieties with
complex multiplication of type `Φ`. If the product ran over all embeddings instead of half of them,
it would be a transfer homomorphism.

As for Mathlib's `MonoidHom.transfer`, the abelian quotient is replaced by a homomorphism
`ϕ : Gal(H/E) →* A` to an abelian group.

## Main definitions

* `TauCeti.CMType.halfTransfer Φ ϕ σ`: the half transfer, with values in `A`.

## Main results

* `TauCeti.CMType.halfTransfer_eq_finprod`, `TauCeti.CMType.halfTransfer_eq_prod`: the half
  transfer is computed by every choice of extensions compatible with conjugation.
* `TauCeti.CMType.halfTransfer_mul`: the cocycle relation `F_Φ(σ σ') = F_{σ'Φ}(σ) F_Φ(σ')`.
* `TauCeti.CMType.halfTransfer_starRingAut`, `TauCeti.CMType.halfTransfer_mul_starRingAut`: complex
  conjugation has trivial half transfer, and `F_Φ(σ ∘ conj) = F_{conj Φ}(σ)`.
* `TauCeti.CMType.halfTransfer_congr`: the half transfer of `σ` depends only on the action of `σ`
  on the complex embeddings of `H`. If `H / ℚ` is normal, one embedding is enough
  (`TauCeti.CMType.halfTransfer_congr_of_normal`).
* `TauCeti.CMType.halfTransfer_comp_restrictNormalHom`: compatibility with normal subextensions of
  `H / E`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §6.3, Theorem 6.6 and equation (6.3).
* J. S. Milne, K.-y. Shih, *Langlands's construction of the Taniyama group*, in: Hodge Cycles,
  Motives, and Shimura Varieties, Lecture Notes in Math. 900 (1982), 229–260. The construction is
  due to J. Tate, *On conjugation of abelian varieties of CM type* (1981).
-/

public noncomputable section

open NumberField NumberField.ComplexEmbedding

namespace TauCeti.CMType

variable {E H : Type*} [Field E] [Field H] [Algebra E H] [Normal E H] [Finite (InfinitePlace E)]
  [StarCompCommute E] {A B : Type*} [CommGroup A] [CommGroup B]

/-- The product defining the half transfer has the same value for all choices of extensions. -/
private theorem exists_forall_finprod_diff_eq (Φ : CMType E) (ϕ : Gal(H/E) →* A) (σ : RingAut ℂ) :
    ∃ a, ∀ w : StarLift E H, ∏ᶠ φ ∈ (Φ : Set (E →+* ℂ)), ϕ (w.diff σ φ) = a := by
  have := Fintype.ofFinite (InfinitePlace E)
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  refine ⟨∏ᶠ φ ∈ (Φ : Set (E →+* ℂ)), ϕ (w.diff σ φ), fun w' ↦ ?_⟩
  obtain ⟨n, -, hn, h⟩ := w.exists_forall_diff_eq w'
  have key := Φ.prod_embedding_comp_eq_of_forall_star σ (F := fun φ ↦ ϕ (n φ)) fun φ ↦ by rw [hn]
  rw [Φ.finprod_mem_eq_prod_embedding fun φ ↦ ϕ (w'.diff σ φ),
    Φ.finprod_mem_eq_prod_embedding fun φ ↦ ϕ (w.diff σ φ)]
  simp only [h, map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, key]
  rw [inv_mul_cancel_comm]

/-- **Tate's half transfer** `∏_{φ ∈ Φ} ϕ (w (σ ∘ φ)⁻¹ ∘ σ ∘ w φ)` of `σ ∈ Aut(ℂ)` with respect to
a CM type `Φ` of `E` and a homomorphism `ϕ` from `Gal(H/E)` to an abelian group. Here `w` is a
choice of extensions of the complex embeddings of `E` to `H` which commutes with complex
conjugation. Since conjugation commutes with `Aut(ℂ)` on the embeddings of `E`, all these choices
give the same value (`TauCeti.CMType.halfTransfer_eq_finprod`), which is the one meant here. -/
def halfTransfer (Φ : CMType E) (ϕ : Gal(H/E) →* A) (σ : RingAut ℂ) : A :=
  (exists_forall_finprod_diff_eq Φ ϕ σ).choose

variable (Φ : CMType E) (ϕ : Gal(H/E) →* A) (σ σ' : RingAut ℂ)

/-- **The half transfer does not depend on the choice of extensions**, among those compatible with
complex conjugation: every such choice `w` computes it. -/
theorem halfTransfer_eq_finprod (w : StarLift E H) :
    Φ.halfTransfer ϕ σ = ∏ᶠ φ ∈ (Φ : Set (E →+* ℂ)), ϕ (w.diff σ φ) :=
  ((exists_forall_finprod_diff_eq Φ ϕ σ).choose_spec w).symm

/-- The half transfer as a product over the infinite places of `E`, each of which is induced by
exactly one embedding in `Φ`. -/
theorem halfTransfer_eq_prod [Fintype (InfinitePlace E)] (w : StarLift E H) :
    Φ.halfTransfer ϕ σ = ∏ v, ϕ (w.diff σ (Φ.embedding v)) := by
  rw [Φ.halfTransfer_eq_finprod ϕ σ w, Φ.finprod_mem_eq_prod_embedding fun φ ↦ ϕ (w.diff σ φ)]

@[simp]
theorem halfTransfer_one : Φ.halfTransfer ϕ 1 = 1 := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  simp [Φ.halfTransfer_eq_finprod ϕ 1 w]

/-- **The half transfer is a cocycle** for the action of `Aut(ℂ)` on CM types:
`F_Φ(σ σ') = F_{σ'Φ}(σ) F_Φ(σ')`. -/
theorem halfTransfer_mul :
    Φ.halfTransfer ϕ (σ * σ') = (σ' • Φ).halfTransfer ϕ σ * Φ.halfTransfer ϕ σ' := by
  have := Fintype.ofFinite (InfinitePlace E)
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  simp only [halfTransfer_eq_prod _ _ _ w, StarLift.diff_mul, map_mul, Finset.prod_mul_distrib]
  rw [Φ.prod_embedding_smul σ' fun φ ↦ ϕ (w.diff σ φ)]

/-- The half transfer of complex conjugation is trivial, because the chosen extensions commute with
it. -/
@[simp]
theorem halfTransfer_starRingAut : Φ.halfTransfer ϕ starRingAut = 1 := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  simp [Φ.halfTransfer_eq_finprod ϕ _ w]

/-- Composing with complex conjugation on the left does not change the half transfer. -/
@[simp]
theorem halfTransfer_starRingAut_mul :
    Φ.halfTransfer ϕ (starRingAut * σ) = Φ.halfTransfer ϕ σ := by
  simp [halfTransfer_mul]

/-- Composing with complex conjugation on the right replaces the type by its complement. -/
@[simp]
theorem halfTransfer_mul_starRingAut :
    Φ.halfTransfer ϕ (σ * starRingAut) = (star Φ).halfTransfer ϕ σ := by
  simp [halfTransfer_mul]

variable {σ σ'}

/-- The half transfer of `σ` depends only on the action of `σ` on the complex embeddings of `H`. -/
theorem halfTransfer_congr
    (h : ∀ ψ : H →+* ℂ, (σ : ℂ →+* ℂ).comp ψ = (σ' : ℂ →+* ℂ).comp ψ) :
    Φ.halfTransfer ϕ σ = Φ.halfTransfer ϕ σ' := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  simp only [Φ.halfTransfer_eq_finprod ϕ _ w, w.diff_congr (h _)]

/-- If `H / ℚ` is normal, the half transfer of `σ` depends only on the composite of `σ` with one
complex embedding of `H`, that is, on the automorphism of `H` which `σ` induces through it. -/
theorem halfTransfer_congr_of_normal [Algebra ℚ H] [Normal ℚ H] {ι : H →+* ℂ}
    (h : (σ : ℂ →+* ℂ).comp ι = (σ' : ℂ →+* ℂ).comp ι) :
    Φ.halfTransfer ϕ σ = Φ.halfTransfer ϕ σ' := by
  have : IsGalois ℚ H := ⟨⟩
  refine Φ.halfTransfer_congr ϕ fun ψ ↦ ?_
  obtain ⟨g, rfl⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) ι ψ (Subsingleton.elim _ _)
  rw [← RingHom.comp_assoc, h, RingHom.comp_assoc]

variable (σ)

/-- The half transfer is natural in the abelian group of values. -/
@[simp]
theorem map_halfTransfer (f : A →* B) :
    f (Φ.halfTransfer ϕ σ) = Φ.halfTransfer (f.comp ϕ) σ := by
  have := Fintype.ofFinite (InfinitePlace E)
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  simp [halfTransfer_eq_prod _ _ _ w]

/-- For a normal subextension `H' / E` of `H / E`, the half transfer for `H'` is that for `H`
followed by restriction to `H'`. -/
theorem halfTransfer_comp_restrictNormalHom (H' : Type*) [Field H']
    [Algebra E H'] [Algebra H' H] [IsScalarTower E H' H] [Normal E H'] (ϕ' : Gal(H'/E) →* A) :
    Φ.halfTransfer (ϕ'.comp (AlgEquiv.restrictNormalHom (K₁ := H) H')) σ = Φ.halfTransfer ϕ' σ := by
  obtain ⟨w⟩ := StarLift.nonempty (H := H) Φ
  simp [Φ.halfTransfer_eq_finprod _ σ w, Φ.halfTransfer_eq_finprod ϕ' σ (w.restrict H')]

end TauCeti.CMType
