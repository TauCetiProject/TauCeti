/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Character
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.HighestWeight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Reflection

/-!
# Weyl group invariance of the characters of type-1 modules

Let `M` be a type-1 module over the specialized integral form `U_k`, over a field `k` and at an
arbitrary `q ∈ kˣ`, so that roots of unity are included. If for every `i` the divided powers
`Eᵢ^(r)` and `Fᵢ^(r)` act locally nilpotently, then `SatisfiesWeightLaws.reflectionEquiv` identifies
`M_μ` with `M_(sᵢμ)`, and hence `M_μ` is isomorphic to `M_(uμ)` for every element `u` of the Weyl
group `W` of the Cartan datum.

If `M` has only finitely many weights, then the divided powers act locally nilpotently, since they
shift the weights by multiples of `αᵢ` (`SatisfiesWeightLaws.exists_forall_dividedE_smul_eq_zero`).
So the dimensions of the weight spaces are constant on the orbits of `W`. For a finite-dimensional
`M` this says that the character `ch M ∈ ℤ[X]` is `W`-invariant. The Cartan datum need not be of
finite type, and `W` may be infinite.

The isomorphisms `M_μ ≃ M_(uμ)` are obtained from a word for `u` in the simple reflections, and only
their existence is stated: that they do not depend on the word is not proved here.

## Main results

* `SatisfiesWeightLaws.nonempty_linearEquiv_weightAction`: `M_(uμ) ≃ M_μ` for `u ∈ W`, if the
  divided powers act locally nilpotently.
* `SatisfiesWeightLaws.exists_forall_divided_smul_eq_zero_of_finite`: the divided powers act
  locally nilpotently if `M` has only finitely many weights.
* `SatisfiesWeightLaws.nonempty_linearEquiv_weightAction_of_finite`: `M_(uμ) ≃ M_μ` for
  `u ∈ W` if `M` has only finitely many weights.
* `SatisfiesWeightLaws.finrank_piece_weightAction`: with finitely many weights,
  `dim M_(uμ) = dim M_μ` for `u ∈ W`.
* `SatisfiesWeightLaws.mapDomain_weightAction_formalCharacter`: `u (ch M) = ch M` for `u ∈ W` and
  finite-dimensional `M`.
* `IsHighestWeightVector.sub_weightAction_mem_closure`: if a highest-weight vector of weight `λ`
  generates `M` and the divided powers act locally nilpotently, then `λ - uμ` is a sum of simple
  roots for every weight `μ` of `M` and every `u ∈ W`. By
  `IsHighestWeightVector.sub_weightAction_mem_closure_of_finite` this applies if `M` has only
  finitely many weights.

All are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 5 and 31.
-/

public section

open LaurentPolynomial _root_.Module

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]

/-- **The weight spaces of weights in one orbit of the Weyl group are isomorphic**, over every field
and at every `q ∈ kˣ`, if the divided powers of all `Eᵢ` and `Fᵢ` act locally nilpotently. -/
theorem SatisfiesWeightLaws.nonempty_linearEquiv_weightAction {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w)
    (hE : ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF : ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0)
    (u : D.weylGroup) (μ : X) : Nonempty (w (D.weightAction u μ) ≃ₗ[k] w μ) := by
  induction u using D.weylCoxeterSystem.simple_induction_left with
  | one => exact ⟨.ofEq _ _ (by simp)⟩
  | mul_simple_left u i ih =>
    obtain ⟨e⟩ := ih
    rw [map_mul, mul_apply_eq_comp, D.weightAction_weylCoxeterSystem_simple]
    exact ⟨(h.reflectionEquiv i (hE i) (hF i) _).symm.trans e⟩

variable [DecidableEq X] {G : InternalGrading k M X}

/-- On a type-1 module with only finitely many weights, the divided powers of all `Eᵢ` and `Fᵢ` act
locally nilpotently. -/
theorem SatisfiesWeightLaws.exists_forall_divided_smul_eq_zero_of_finite
    (h : SatisfiesWeightLaws D M G.piece) (hfin : {μ | G.piece μ ≠ ⊥}.Finite) :
    (∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0) ∧
      ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0 := by
  have hx (x : M) : x ∈ ⨆ μ, G.piece μ := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  exact ⟨fun i x => h.exists_forall_dividedE_smul_eq_zero hfin i (hx x),
    fun i x => h.exists_forall_dividedF_smul_eq_zero hfin i (hx x)⟩

/-- If a type-1 module has only finitely many weights, then the weight spaces of weights in one
orbit of the Weyl group are isomorphic, over every field and at every `q ∈ kˣ`. The weight spaces
may be infinite-dimensional. -/
theorem SatisfiesWeightLaws.nonempty_linearEquiv_weightAction_of_finite
    (h : SatisfiesWeightLaws D M G.piece) (hfin : {μ | G.piece μ ≠ ⊥}.Finite) (u : D.weylGroup)
    (μ : X) : Nonempty (G.piece (D.weightAction u μ) ≃ₗ[k] G.piece μ) :=
  have ⟨hE, hF⟩ := h.exists_forall_divided_smul_eq_zero_of_finite hfin
  h.nonempty_linearEquiv_weightAction hE hF u μ

/-- **The dimensions of the weight spaces of a type-1 module with finitely many weights are
invariant under the Weyl group**, over every field and at every `q ∈ kˣ`. The weight spaces may be
infinite-dimensional; their `Module.finrank` is then `0`. -/
theorem SatisfiesWeightLaws.finrank_piece_weightAction (h : SatisfiesWeightLaws D M G.piece)
    (hfin : {μ | G.piece μ ≠ ⊥}.Finite) (u : D.weylGroup) (μ : X) :
    finrank k (G.piece (D.weightAction u μ)) = finrank k (G.piece μ) :=
  (h.nonempty_linearEquiv_weightAction_of_finite hfin u μ).elim LinearEquiv.finrank_eq

/-- **The character of a finite-dimensional type-1 module is invariant under the Weyl group**, over
every field and at every `q ∈ kˣ`. -/
theorem SatisfiesWeightLaws.mapDomain_weightAction_formalCharacter [FiniteDimensional k M]
    (h : SatisfiesWeightLaws D M G.piece) (u : D.weylGroup) :
    G.formalCharacter.mapDomain (D.weightAction u) = G.formalCharacter := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun μ => ?_)
  obtain ⟨ν, rfl⟩ := (D.weightAction u).surjective μ
  rw [AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_apply_of_injective (D.weightAction u).injective,
    InternalGrading.formalCharacter_coeff, InternalGrading.formalCharacter_coeff,
    h.finrank_piece_weightAction G.finite_piece_ne_bot]

/-- If a highest-weight vector of weight `λ` generates a type-1 module on which the divided powers
of all `Eᵢ` and `Fᵢ` act locally nilpotently, then `λ - uμ` is a sum of simple roots for every
weight `μ` of the module and every `u` in the Weyl group. -/
theorem IsHighestWeightVector.sub_weightAction_mem_closure {lam : X} {m : M}
    (hm : IsHighestWeightVector D G.piece lam m) (h : SatisfiesWeightLaws D M G.piece)
    (hgen : Submodule.span (IntegralFormBaseChange D k) {m} = ⊤)
    (hE : ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF : ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0)
    {μ : X} (hμ : G.piece μ ≠ ⊥) (u : D.weylGroup) :
    lam - D.weightAction u μ ∈ AddSubmonoid.closure (Set.range D.root) := by
  obtain ⟨e⟩ := h.nonempty_linearEquiv_weightAction hE hF u μ
  refine hm.sub_mem_closure h hgen ?_
  rw [← Submodule.nontrivial_iff_ne_bot] at hμ ⊢
  exact e.toEquiv.nontrivial

/-- If a highest-weight vector of weight `λ` generates a type-1 module with only finitely many
weights, then `λ - uμ` is a sum of simple roots for every weight `μ` of the module and every `u` in
the Weyl group. -/
theorem IsHighestWeightVector.sub_weightAction_mem_closure_of_finite {lam : X} {m : M}
    (hm : IsHighestWeightVector D G.piece lam m) (h : SatisfiesWeightLaws D M G.piece)
    (hgen : Submodule.span (IntegralFormBaseChange D k) {m} = ⊤)
    (hfin : {μ | G.piece μ ≠ ⊥}.Finite) {μ : X} (hμ : G.piece μ ≠ ⊥) (u : D.weylGroup) :
    lam - D.weightAction u μ ∈ AddSubmonoid.closure (Set.range D.root) :=
  have ⟨hE, hF⟩ := h.exists_forall_divided_smul_eq_zero_of_finite hfin
  hm.sub_weightAction_mem_closure h hgen hE hF hμ u

end QuantizedEnvelopingAlgebra

end TauCeti
