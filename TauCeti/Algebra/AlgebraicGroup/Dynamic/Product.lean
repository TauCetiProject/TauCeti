/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic

/-!
# Dynamic subgroups of a product of cocharacters

Let `D(X) → G` be a homomorphism from a diagonalizable group to an affine group over a commutative
ring, and let `ψ i`, for `i` in a finite set, be cocharacters of `D(X)` with product `μ`. This file
proves that the dynamic subgroups of `μ` contain the intersections of those of the `ψ i`:

* `⋂ P(ψ i) ⊆ P(μ)`, and
* `⋂ U(ψ i) ⊆ U(μ)` if the set is not empty.

In terms of Hopf ideals, which reverse inclusions, a Hopf ideal containing those of all the
subgroups `P(ψ i)` contains that of `P(μ)`.

The functions on `G` are sums of weight vectors for the action of `D(X)` by conjugation. If `f` has
weight `χ`, then `t ↦ f (ψ(t) g ψ(t)⁻¹)` is the multiple `t ^ ⟨χ, ψ⟩ f(g)` of `f(g)`, and
`⟨χ, μ⟩` is the sum of the integers `⟨χ, ψ i⟩`. So if `⟨χ, μ⟩` is negative, then some `⟨χ, ψ i⟩` is
negative, and `f` vanishes on `P(ψ i)`. If `⟨χ, μ⟩ = 0`, then some `⟨χ, ψ i⟩` is negative or all of
them vanish. The argument needs neither smoothness nor a base field.

The reverse inclusions fail in general: for a noncentral cocharacter and its inverse, `P(μ) = G` is
not the intersection. For a smooth connected group over a field, `P(μ)` is bounded from above by
`BialgHom.le_parabolicDefiningHopfIdeal_cocharacter_prod`.

## Main results

* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_prod_le`: the subgroup `P(μ)` contains every
  closed subgroup contained in all `P(ψ i)`.
* `BialgHom.unipotentDefiningHopfIdeal_cocharacter_prod_le`: the same for `U(μ)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv
open scoped TensorProduct

namespace BialgHom

universe u v w

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X}

/-- If the function `h` on `G` has weight `χ` for the action of `D(X)` by conjugation, then it has
weight `⟨χ, ψ⟩` for the action of `𝔾ₘ` through the cocharacter of `ψ`. -/
private theorem conjugationAlgHom_cocharacter_of_conjugationCoactAlgHom_eq {h : H} {χ : X}
    (hh : conjugationCoactAlgHom π h = h ⊗ₜ MonoidAlgebra.single χ 1) (ψ : X →* Multiplicative ℤ) :
    conjugationAlgHom (π.cocharacter ψ) h =
      AddMonoidAlgebra.single (DiagonalizableGroup.pairing χ ψ) h := by
  -- Evaluate the coaction at the universal point of `G` and the generic point of `ψ`.
  let c : H →ₐ[R] LaurentPolynomial H := (constPoint H (toConv (AlgHom.id R H))).ofConv
  let t : MonoidAlgebra R X →ₐ[R] LaurentPolynomial H :=
    (genericPoint H ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ)).ofConv
  have key := congr($(comp_conjugationCoactAlgHom π (Algebra.TensorProduct.lift c t
    fun _ _ ↦ .all _ _)) h)
  have hr : (Algebra.TensorProduct.lift c t fun _ _ ↦ .all _ _).comp
      Algebra.TensorProduct.includeRight = t := by ext; simp
  rw [Algebra.TensorProduct.lift_comp_includeLeft, hr, toConv_ofConv, toConv_ofConv,
    genericPoint_eq_pointsHom, ← pointsHom_comp, cocharacter_id_comp, ← genericPoint_eq_pointsHom,
    ← conjugate_apply, AlgHom.comp_apply, hh, Algebra.TensorProduct.lift_tmul] at key
  have hl : conjugationAlgHom (π.cocharacter ψ) h =
      (conjugate H (π.cocharacter ψ) (toConv (AlgHom.id R H))).ofConv h :=
    LaurentPolynomial.ext fun n ↦ by rw [coeff_conjugate, ofConv_toConv, AlgHom.id_apply]
  rw [hl, ← key]
  simp [c, t, genericPoint_ofConv, constPoint_ofConv_apply, DiagonalizableGroup.pairing_def,
    cocharacter_id_single]

/-- The functions on `G` are sums of weight vectors for the action of `D(X)` by conjugation. -/
private theorem induction_conjugation_weight {p : H → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (weight : ∀ h χ, (∀ ψ : X →* Multiplicative ℤ, conjugationAlgHom (π.cocharacter ψ) h =
      AddMonoidAlgebra.single (DiagonalizableGroup.pairing χ ψ) h) → p h) (h : H) : p h := by
  let := conjugationComoduleAlgebra π
  have hh : h ∈ ⨆ χ : X, Comodule.weightSpace R X H χ := by
    rw [Comodule.iSup_weightSpace_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := p) hh (fun χ h hh ↦ weight h χ fun ψ ↦ ?_) zero add
  rw [Comodule.mem_weightSpace, conjugationComoduleAlgebra_coact_apply] at hh
  exact conjugationAlgHom_cocharacter_of_conjugationCoactAlgHom_eq hh ψ

variable {ι : Type*} {s : Finset ι} {ψ : ι → X →* Multiplicative ℤ} {I : HopfIdeal R H}

/-- **The dynamic parabolic subgroup of a product of cocharacters contains the intersection of the
dynamic parabolic subgroups of the factors.** A closed subgroup, with Hopf ideal `I`, that is
contained in `P(ψ i)` for every `i` is contained in `P(∏ i, ψ i)`. -/
theorem parabolicDefiningHopfIdeal_cocharacter_prod_le
    (h : ∀ i ∈ s, parabolicDefiningHopfIdeal (π.cocharacter (ψ i)) ≤ I) :
    parabolicDefiningHopfIdeal (π.cocharacter (∏ i ∈ s, ψ i)) ≤ I := by
  rw [parabolicDefiningHopfIdeal_le_iff]
  intro x n hn
  induction x using induction_conjugation_weight (π := π) with
  | zero => simp
  | add x y hx hy => simpa using add_mem hx hy
  | weight x χ hx =>
    rw [hx, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hχ
    · -- One of the summands of `⟨χ, μ⟩ < 0` is negative.
      rw [DiagonalizableGroup.pairing_prod_right] at hχ
      obtain ⟨i, hi, hneg⟩ := Finset.exists_lt_of_sum_lt (s := s)
        (f := fun i ↦ DiagonalizableGroup.pairing χ (ψ i)) (g := 0) (by simpa [← hχ])
      simpa [hx] using h i hi (coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal _ x hneg)
    · exact zero_mem _

/-- **The dynamic unipotent subgroup of a product of cocharacters contains the intersection of the
dynamic unipotent subgroups of the factors.** A closed subgroup, with Hopf ideal `I`, that is
contained in `U(ψ i)` for every `i` in a nonempty finite set is contained in `U(∏ i, ψ i)`. The
empty product is the trivial cocharacter, whose dynamic unipotent subgroup is trivial. -/
theorem unipotentDefiningHopfIdeal_cocharacter_prod_le (hs : s.Nonempty)
    (h : ∀ i ∈ s, (π.cocharacter (ψ i)).unipotentDefiningHopfIdeal ≤ I) :
    (π.cocharacter (∏ i ∈ s, ψ i)).unipotentDefiningHopfIdeal ≤ I := by
  have hP (i) (hi : i ∈ s) :=
    (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal _).trans (h i hi)
  rw [unipotentDefiningHopfIdeal_le_iff]
  refine ⟨parabolicDefiningHopfIdeal_cocharacter_prod_le hP, fun x ↦ ?_⟩
  induction x using induction_conjugation_weight (π := π) with
  | zero => simp
  | add x y hx hy => simpa [add_sub_add_comm] using add_mem hx hy
  | weight x χ hx =>
    rw [hx, DiagonalizableGroup.pairing_prod_right, AddMonoidAlgebra.coeff_single]
    by_cases h0 : ∀ i ∈ s, DiagonalizableGroup.pairing χ (ψ i) = 0
    · obtain ⟨i, hi⟩ := hs
      have := h i hi (coeff_conjugationAlgHom_sub_counit_mem_unipotentDefiningHopfIdeal _ x)
      rw [hx, h0 i hi, AddMonoidAlgebra.coeff_single] at this
      rwa [Finset.sum_eq_zero h0]
    · -- A function of nontrivial weight vanishes at the identity of `G`.
      push Not at h0
      obtain ⟨j, hj, hj0⟩ := h0
      have hε : Coalgebra.counit (R := R) x = 0 := by
        simpa [hx, hj0.symm] using
          ((π.cocharacter (ψ j)).counit_coeff_conjugationAlgHom x 0).symm
      rw [hε, map_zero (algebraMap R H), sub_zero, Finsupp.single_apply]
      split_ifs with hsum
      · -- The summands of `⟨χ, μ⟩ = 0` do not all vanish, so one of them is negative.
        obtain ⟨i, hi, hneg⟩ := Finset.exists_neg_of_sum_zero_of_exists_nonzero
          (fun i ↦ DiagonalizableGroup.pairing χ (ψ i)) hsum.symm ⟨j, hj, hj0⟩
        simpa [hx] using hP i hi (coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal _ x hneg)
      · exact zero_mem _

end BialgHom
