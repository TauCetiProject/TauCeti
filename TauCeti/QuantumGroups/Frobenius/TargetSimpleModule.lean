/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.SimpleModule
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
public import TauCeti.RepresentationTheory.HighestWeightSystem.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.OperatorStable

/-!
# Simple modules of the modified datum at a root of unity

Let `k` be a field over `ℤ[v, v⁻¹]` in which the image `ζ` of `v` has `ζ²` of order `L ≥ 1`, and let
`ℓᵢ` be the order of `ζ^(2 dᵢ)`. Let `D*` be the modified datum of a Cartan datum `D`, on the
lattice `X*` of the weights `λ` with `ℓᵢ ∣ ⟨λ, hᵢ⟩` for all `i`. For `λ ∈ X*`, let `M` be a simple
type-1 module over `U_k(D)` and `M'` one over `U_k(D*)`, both with highest-weight vectors of weight
`λ`. This file constructs a `k`-linear isomorphism `M ≃ M'` that carries `Eᵢ^(ℓᵢ n)` to `Eᵢ^(n)` and
`Fᵢ^(ℓᵢ n)` to `Fᵢ^(n)` and preserves weights. The other divided powers act by `0` on `M`. In
particular this compares the simple modules `L(λ)` of `U_k(D)` and of `U_k(D*)`.

This is a step towards the statement that the pullback of a simple module along the quantum
Frobenius map is simple. The map itself is not constructed here, and the isomorphism is one of
vector spaces with operators and weights. Both algebras are specialized at the same `ζ`. The
comparison of `U_k(D*)` with a classical enveloping algebra is not made here.

Both `M`, with the operators `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)`, and `M'` are graded-simple highest-weight
modules with the same commutation relations: `M` is its own Frobenius contraction, on which these
operators satisfy the relations of `D*`. The isomorphism comes from the uniqueness of such modules,
`TauCeti.IsHighestWeightSystem.existsUnique_linearEquiv_of_linearIndependent`. It does not use the
Serre relations.

The case `L = 0` is excluded: then `ℓᵢ = 0`, so the roots `ℓᵢ αᵢ` of `D*` would be zero, and the
operators `Eᵢ^(ℓᵢ n)` are the identity and do not kill the highest-weight vector.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.isHighestWeightSystem_contraction`: the
  Frobenius contraction of `M` is a highest-weight system with the commutation relations of `D*`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.existsUnique_linearEquiv_modifiedDatum`:
  the isomorphism `M ≃ M'`.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_linearEquiv_simpleModule_modifiedDatum`: the
  isomorphism between the modules `L(λ)` of `U_k(D)` and of `U_k(D*)`, for `λ ∈ X*`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §35.2--35.3, for the statement under conditions on the orders `ℓᵢ`.
-/

public section

open DirectSum LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] [IsSimpleModule (IntegralFormBaseChange D k) M]
  {G : InternalGrading k M X} {lam : D.modifiedWeightLattice L} {m : M}

/-- The contraction of a simple type-1 module of highest weight `λ ∈ X*` is graded-simple for the
operators `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)`. -/
private theorem IsHighestWeightVector.contraction_eq_bot_or_eq_top
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (hm : IsHighestWeightVector D G.piece (lam : X) m) {N : Submodule k (contraction D L G)}
    (hE : ∀ i n, ∀ x ∈ N, contractionE L h i n x ∈ N)
    (hF : ∀ i n, ∀ x ∈ N, contractionF L h i n x ∈ N)
    (hN : SetLike.IsHomogeneous (contractionGrading D L G).piece N) : N = ⊥ ∨ N = ⊤ := by
  have hinj := (contraction D L G).injective_subtype
  have key : N.map (contraction D L G).subtype = ⊥ ∨ N.map (contraction D L G).subtype = ⊤ := by
    refine h.eq_bot_or_eq_top ?_ ?_ ?_
    · rintro i n _ ⟨x, hx, rfl⟩
      by_cases hn : D.frobeniusOrder L i ∣ n + 1
      · obtain ⟨n, hn⟩ := hn
        exact hn ▸ ⟨_, hE i n x hx, coe_contractionE_apply h i n x⟩
      · rw [hm.dividedE_smul_eq_zero_of_not_dvd hζ h lam.property hn]
        exact zero_mem _
    · rintro i n _ ⟨x, hx, rfl⟩
      by_cases hn : D.frobeniusOrder L i ∣ n + 1
      · obtain ⟨n, hn⟩ := hn
        exact hn ▸ ⟨_, hF i n x hx, coe_contractionF_apply h i n x⟩
      · rw [hm.dividedF_smul_eq_zero_of_not_dvd hζ h lam.property hn]
        exact zero_mem _
    · rintro μ _ ⟨x, hx, rfl⟩
      by_cases hμ : μ ∈ D.modifiedWeightLattice L
      · exact ⟨_, hN ⟨μ, hμ⟩ hx, G.coe_decompose_contract Subtype.val_injective x ⟨μ, hμ⟩⟩
      · rw [Submodule.subtype_apply,
          (G.mem_contractSubmodule_iff _).1 x.property μ (by simpa using hμ)]
        exact zero_mem _
  refine key.imp (fun h0 => Submodule.map_injective_of_injective hinj
    (h0.trans (Submodule.map_bot _).symm)) fun h1 => Submodule.map_injective_of_injective hinj ?_
  rw [h1, Submodule.map_subtype_top, hm.contraction_eq_top hζ h lam.property]

/-- **The Frobenius contraction of a simple type-1 module** of highest weight `λ ∈ X*`, for `ζ²` of
order `L ≥ 1`, is a highest-weight system for the operators `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)`. Its degrees
and coefficients are those of simple type-1 modules for the modified datum. -/
theorem IsHighestWeightVector.isHighestWeightSystem_contraction (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (hm : IsHighestWeightVector D G.piece (lam : X) m) :
    IsHighestWeightSystem (D.modifiedDatum L hL).root (fun i ν a b t =>
        laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
          (signedLaurentQuantumBinomial ((D.modifiedDatum L hL).pairing ν
            ((D.modifiedDatum L hL).coroot i) + a - b) t))
      (contractionGrading D L G) (contractionE L h) (contractionF L h) lam
      ⟨m, G.piece_le_contractSubmodule _ lam hm.mem⟩ where
  f_zero i x := by simp
  e_zero i x := by simp
  isHomogeneous_f i n := LinearMap.isHomogeneous_def.2 fun ν x hx => by
    rw [D.modifiedDatum_root, ← sub_eq_add_neg]
    exact contractionF_mem_piece h i n hx
  e_f_of_ne _ i j hij a b := LinearMap.congr_fun (commute_contractionE_contractionF h hij a b).eq _
  e_f_self hx i a b := contractionE_contractionF_apply h hL hζ hx i a b
  mem := (G.mem_contract_piece Subtype.val_injective).2 hm.mem
  ne_zero h0 := hm.ne_zero (congrArg Subtype.val h0)
  e_add_one_apply_eq_zero i n := Subtype.ext (by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.mul_pos (D.frobeniusOrder_pos hL i) n.succ_pos).ne'
    rw [coe_contractionE_apply, hr, hm.dividedE_succ_smul, ZeroMemClass.coe_zero])
  eq_bot_or_eq_top _ hE hF hN := hm.contraction_eq_bot_or_eq_top hζ h hE hF hN

variable {M' : Type*} [AddCommGroup M'] [Module k M']

/-- **Simple modules of the modified datum.** Let `ζ²` have order `L ≥ 1`, let `λ ∈ X*`, and let `M`
and `M'` be simple type-1 modules over `U_k(D)` and `U_k(D*)` with highest-weight vectors `m` and
`m'` of weight `λ`. There is exactly one `k`-linear isomorphism `M ≃ M'` that sends `m` to `m'`,
preserves weights and carries `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)` to `Eᵢ^(n)` and `Fᵢ^(n)`. The remaining
divided powers act by `0` on `M`, by `IsHighestWeightVector.dividedE_smul_eq_zero_of_not_dvd` and
`IsHighestWeightVector.dividedF_smul_eq_zero_of_not_dvd`. -/
theorem IsHighestWeightVector.existsUnique_linearEquiv_modifiedDatum (hL : 0 < L)
    [Module (IntegralFormBaseChange (D.modifiedDatum L hL) k) M']
    [IsScalarTower k (IntegralFormBaseChange (D.modifiedDatum L hL) k) M']
    [IsSimpleModule (IntegralFormBaseChange (D.modifiedDatum L hL) k) M']
    {G' : InternalGrading k M' (D.modifiedWeightLattice L)} {m' : M'}
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (h' : SatisfiesWeightLaws (D.modifiedDatum L hL) M' G'.piece)
    (hm : IsHighestWeightVector D G.piece (lam : X) m)
    (hm' : IsHighestWeightVector (D.modifiedDatum L hL) G'.piece lam m') :
    ∃! e : M ≃ₗ[k] M', e m = m' ∧
      (∀ i n x, e (specializedDividedE D k i (D.frobeniusOrder L i * n) • x) =
        specializedDividedE (D.modifiedDatum L hL) k i n • e x) ∧
      (∀ i n x, e (specializedDividedF D k i (D.frobeniusOrder L i * n) • x) =
        specializedDividedF (D.modifiedDatum L hL) k i n • e x) ∧
      ∀ (ν : D.modifiedWeightLattice L) (x : M), x ∈ G.piece ν ↔ e x ∈ G'.piece ν := by
  -- the contraction of `M` is `M`
  let t : contraction D L G ≃ₗ[k] M := LinearEquiv.ofTop _ (hm.contraction_eq_top hζ h lam.property)
  have ht (x : contraction D L G) : t x = x := rfl
  obtain ⟨e, ⟨he, heE, heF, heG⟩, huniq⟩ := (hm.isHighestWeightSystem_contraction hL hζ h
    ).existsUnique_linearEquiv_of_linearIndependent (hm'.isHighestWeightSystem h')
      (D.modifiedDatum L hL).linearIndependent_root
  refine ⟨t.symm.trans e, ⟨?_, fun i n => t.surjective.forall.2 fun x => ?_,
    fun i n => t.surjective.forall.2 fun x => ?_, fun ν => t.surjective.forall.2 fun x => ?_⟩,
    fun e' ⟨h1, h2, h3, h4⟩ => ?_⟩
  · rw [← he]
    exact congrArg e (t.symm_apply_eq.2 rfl)
  · rw [ht, ← coe_contractionE_apply h, ← ht, ← ht, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, t.symm_apply_apply, t.symm_apply_apply]
    exact heE i n x
  · rw [ht, ← coe_contractionF_apply h, ← ht, ← ht, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, t.symm_apply_apply, t.symm_apply_apply]
    exact heF i n x
  · rw [LinearEquiv.trans_apply, t.symm_apply_apply, ← heG]
    exact (G.mem_contract_piece Subtype.val_injective).symm
  · have := huniq (t.trans e') ⟨h1, fun i n x => ?_, fun i n x => ?_, fun ν x => ?_⟩
    · rw [← this]
      exact LinearEquiv.ext fun x => congrArg e' (t.apply_symm_apply x).symm
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ht, ht, coe_contractionE_apply]
      exact h2 i n x
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ht, ht, coe_contractionF_apply]
      exact h3 i n x
    · rw [G.mem_contract_piece Subtype.val_injective]
      exact h4 ν x

variable (k lam) in
/-- **The simple modules `L(λ)` of a Cartan datum and of its modified datum.** Let `ζ²` have order
`L ≥ 1` and let `λ ∈ X*`. There is exactly one `k`-linear isomorphism from the module `L(λ)` of
`U_k(D)` to that of `U_k(D*)` that matches the highest-weight vectors, preserves weights and carries
`Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)` to `Eᵢ^(n)` and `Fᵢ^(n)`. If `λ` is not dominant, both modules are zero.
For `λ` dominant they are simple, by `isSimpleModule_simpleModule`. -/
theorem existsUnique_linearEquiv_simpleModule_modifiedDatum (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) :
    ∃! e : simpleModule D k (lam : X) ≃ₗ[k] simpleModule (D.modifiedDatum L hL) k lam,
      e (simpleModuleHighestVector D k lam) =
        simpleModuleHighestVector (D.modifiedDatum L hL) k lam ∧
      (∀ i n x, e (specializedDividedE D k i (D.frobeniusOrder L i * n) • x) =
        specializedDividedE (D.modifiedDatum L hL) k i n • e x) ∧
      (∀ i n x, e (specializedDividedF D k i (D.frobeniusOrder L i * n) • x) =
        specializedDividedF (D.modifiedDatum L hL) k i n • e x) ∧
      ∀ (ν : D.modifiedWeightLattice L) (x : simpleModule D k (lam : X)),
        x ∈ (simpleModuleGrading D k (lam : X)).piece ν ↔
          e x ∈ (simpleModuleGrading (D.modifiedDatum L hL) k lam).piece ν := by
  by_cases hlam : D.IsDominant (lam : X)
  · have hlam' := (D.isDominant_modifiedDatum_iff L hL).2 hlam
    have := isSimpleModule_simpleModule k hlam
    have := isSimpleModule_simpleModule k hlam'
    exact (isHighestWeightVector_simpleModuleHighestVector k hlam
      ).existsUnique_linearEquiv_modifiedDatum hL hζ satisfiesWeightLaws_simpleModule
        satisfiesWeightLaws_simpleModule (isHighestWeightVector_simpleModuleHighestVector k hlam')
  · have := subsingleton_simpleModule_of_not_isDominant (k := k) hlam
    have := subsingleton_simpleModule_of_not_isDominant (k := k)
      (mt (D.isDominant_modifiedDatum_iff L hL).1 hlam)
    refine ⟨0, ⟨Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _, fun ν x => ?_⟩, fun e _ => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)

end TauCeti.QuantizedEnvelopingAlgebra
