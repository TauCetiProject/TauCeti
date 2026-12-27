/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Character
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Reflection

/-!
# Weyl group invariance of the characters of type-1 modules

Let `M` be a type-1 module over the specialized integral form `U_k`, over a field `k` and at an
arbitrary `q ∈ kˣ`, so that roots of unity are included. If for every `i` the divided powers
`Eᵢ^(r)` and `Fᵢ^(r)` act locally nilpotently, then `SatisfiesWeightLaws.reflectionEquiv` identifies
`M_μ` with `M_(sᵢμ)`, and hence `M_μ` is isomorphic to `M_(uμ)` for every element `u` of the Weyl
group `W` of the Cartan datum.

If `M` has only finitely many weights, then the divided powers act locally nilpotently, since they
shift the weights by multiples of `αᵢ`. So the dimensions of the weight spaces are constant on the
orbits of `W`. For a finite-dimensional `M` this says that the character `ch M ∈ ℤ[X]` is
`W`-invariant. The Cartan datum need not be of finite type, and `W` may be infinite.

The isomorphisms `M_μ ≃ M_(uμ)` are obtained from a word for `u` in the simple reflections, and only
their existence is stated: that they do not depend on the word is not proved here.

## Main results

* `SatisfiesWeightLaws.nonempty_linearEquiv_weightAction`: `M_(uμ) ≃ M_μ` for `u ∈ W`, if the
  divided powers act locally nilpotently.
* `SatisfiesWeightLaws.exists_forall_dividedE_smul_eq_zero`,
  `SatisfiesWeightLaws.exists_forall_dividedF_smul_eq_zero`: with finitely many weights, the
  divided powers act locally nilpotently on the sum of the weight spaces.
* `SatisfiesWeightLaws.finrank_piece_weightAction`: with finitely many weights,
  `dim M_(uμ) = dim M_μ` for `u ∈ W`.
* `SatisfiesWeightLaws.mapDomain_weightAction_formalCharacter`: `u (ch M) = ch M` for `u ∈ W` and
  finite-dimensional `M`.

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

section Family

variable {w : X → Submodule k M}

/-- **The weight spaces of weights in one orbit of the Weyl group are isomorphic**, over every field
and at every `q ∈ kˣ`, if the divided powers of all `Eᵢ` and `Fᵢ` act locally nilpotently. -/
theorem SatisfiesWeightLaws.nonempty_linearEquiv_weightAction (h : SatisfiesWeightLaws D M w)
    (hE : ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF : ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0)
    (u : D.weylGroup) (μ : X) : Nonempty (w (D.weightAction u μ) ≃ₗ[k] w μ) := by
  induction u using D.weylCoxeterSystem.simple_induction_left with
  | one => exact ⟨.ofEq _ _ (by simp)⟩
  | mul_simple_left u i ih =>
    obtain ⟨e⟩ := ih
    rw [map_mul, mul_apply_eq_comp, D.weightAction_weylCoxeterSystem_simple]
    exact ⟨(h.reflectionEquiv i (hE i) (hF i) _).symm.trans e⟩

omit [IsScalarTower k (IntegralFormBaseChange D k) M] in
/-- If there are only finitely many weights, then operators `e r` that shift them along strings
`r ↦ f μ r` of distinct weights are eventually zero on every sum of weight vectors. -/
private theorem exists_forall_smul_eq_zero (hfin : {μ | w μ ≠ ⊥}.Finite)
    {e : ℕ → IntegralFormBaseChange D k} {f : X → ℕ → X} (hf : ∀ μ, Function.Injective (f μ))
    (he : ∀ μ, ∀ x ∈ w μ, ∀ r, e r • x ∈ w (f μ r)) {x : M} (hx : x ∈ ⨆ μ, w μ) :
    ∃ B, ∀ r, B ≤ r → e r • x = 0 := by
  induction hx using Submodule.iSup_induction' with
  | mem μ x hx =>
    obtain ⟨B, hB⟩ := (hfin.preimage (hf μ).injOn).bddAbove
    refine ⟨B + 1, fun r hr => by_contra fun hne => ?_⟩
    have : r ≤ B := hB ((Submodule.ne_bot_iff _).mpr ⟨_, he μ x hx r, hne⟩)
    omega
  | zero => exact ⟨0, fun r _ => smul_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B, hB⟩ := hx
    obtain ⟨C, hC⟩ := hy
    exact ⟨max B C, fun r hr => by
      rw [smul_add, hB r (le_of_max_le_left hr), hC r (le_of_max_le_right hr), add_zero]⟩

/-- If a family of weight spaces has only finitely many weights, then the divided powers of `Eᵢ`
act locally nilpotently on the sum of the weight spaces. -/
theorem SatisfiesWeightLaws.exists_forall_dividedE_smul_eq_zero (h : SatisfiesWeightLaws D M w)
    (hfin : {μ | w μ ≠ ⊥}.Finite) (i : ι) {x : M} (hx : x ∈ ⨆ μ, w μ) :
    ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0 := by
  refine exists_forall_smul_eq_zero hfin (f := fun μ r => μ + r • D.root i) (fun μ r s hrs => ?_)
    (fun μ x hx r => h.dividedE_smul_mem hx i r) hx
  have := congrArg (fun ν => D.pairing ν (D.coroot i)) hrs
  simp only [D.pairing_add_nsmul_root_coroot_self] at this
  omega

/-- If a family of weight spaces has only finitely many weights, then the divided powers of `Fᵢ`
act locally nilpotently on the sum of the weight spaces. -/
theorem SatisfiesWeightLaws.exists_forall_dividedF_smul_eq_zero (h : SatisfiesWeightLaws D M w)
    (hfin : {μ | w μ ≠ ⊥}.Finite) (i : ι) {x : M} (hx : x ∈ ⨆ μ, w μ) :
    ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0 := by
  refine exists_forall_smul_eq_zero hfin (f := fun μ r => μ - r • D.root i) (fun μ r s hrs => ?_)
    (fun μ x hx r => h.dividedF_smul_mem hx i r) hx
  have := congrArg (fun ν => D.pairing ν (D.coroot i)) hrs
  simp only [D.pairing_sub_nsmul_root_coroot_self] at this
  omega

end Family

variable [DecidableEq X] {G : InternalGrading k M X}

/-- **The dimensions of the weight spaces of a type-1 module with finitely many weights are
invariant under the Weyl group**, over every field and at every `q ∈ kˣ`. The weight spaces may be
infinite-dimensional; their `Module.finrank` is then `0`. -/
theorem SatisfiesWeightLaws.finrank_piece_weightAction (h : SatisfiesWeightLaws D M G.piece)
    (hfin : {μ | G.piece μ ≠ ⊥}.Finite) (u : D.weylGroup) (μ : X) :
    finrank k (G.piece (D.weightAction u μ)) = finrank k (G.piece μ) := by
  have hx (x : M) : x ∈ ⨆ μ, G.piece μ := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  exact (h.nonempty_linearEquiv_weightAction
    (fun i x => h.exists_forall_dividedE_smul_eq_zero hfin i (hx x))
    (fun i x => h.exists_forall_dividedF_smul_eq_zero hfin i (hx x)) u μ).elim
      LinearEquiv.finrank_eq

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

end QuantizedEnvelopingAlgebra

end TauCeti
