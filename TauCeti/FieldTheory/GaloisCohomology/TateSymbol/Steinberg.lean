/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TateModuleTransfer

/-!
# Dividing the pairs `(a, 1 - a)` by transfer

Let `Ω` be a separably closed field with an action of a group `G`, and `n` an integer invertible in
`Ω`. The polynomial `Xⁿ - a` splits over `Ω` into distinct linear factors, so evaluating it at `1`
gives

`1 - a = ∏ (1 - x)`, the product over the `n`-th roots `x` of `a`.

If `a` is fixed by `G`, then `G` permutes these roots, and grouping the product by orbits writes `1
- a` as the product of the norms of the `1 - x` from the stabilizers of representatives `x` of the
orbits. In the language of `TauCeti.ContCohomology.HasTransferDivision`: the set of pairs of units
with `a + b = 1` has transfer division by `n`. With `n` a prime `ℓ` this is the arithmetic input of
Tate's transfer argument for the Steinberg relation between adic Kummer classes,
`TauCeti.adicKummerCup_eq_zero_of_add_eq_one`.

The statement is about any group acting on `Ω`, so that it applies to an absolute Galois group and
to all of its open subgroups.

## Main results

* `TauCeti.hasTransferDivision_add_eq_one`: the pairs `(a, 1 - a)` have transfer division by `n`.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274,
  proof of Theorem 3.1, pp. 262–263.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology MulAction Polynomial

universe u v

section Roots

variable {Ω : Type v} [Field Ω] [IsSepClosed Ω] {n : ℕ}

/-- For `n` invertible in a separably closed field, `1 - a = ∏ (1 - x)` over the `n`-th roots `x`
of a unit `a`. -/
private theorem prod_one_sub_eq (hn : (n : Ω) ≠ 0) (a : Additive Ωˣ)
    [Fintype {x : Additive Ωˣ // n • x = a}] :
    ∏ x : {x : Additive Ωˣ // n • x = a}, (1 - ((x : Additive Ωˣ).toMul : Ω)) =
      1 - (a.toMul : Ω) := by
  have hsep := separable_X_pow_sub_C (a.toMul : Ω) hn a.toMul.ne_zero
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hroots : (X ^ n - C (a.toMul : Ω)).roots = Finset.univ.val.map
      (fun x : {x : Additive Ωˣ // n • x = a} ↦ ((x : Additive Ωˣ).toMul : Ω)) := by
    refine (Multiset.Nodup.ext (nodup_roots hsep) ((Finset.nodup _).map
      (Units.val_injective.comp (Additive.toMul.injective.comp Subtype.val_injective)))).2
        fun r ↦ ?_
    simp only [mem_roots (monic_X_pow_sub_C _ hn0).ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X,
      eval_C, sub_eq_zero, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨⟨.ofMul (Units.mk0 r fun h0 ↦ a.toMul.ne_zero (by rw [← h, h0, zero_pow hn0])),
        Additive.toMul.injective (Units.ext (by simpa using h))⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      simpa using congrArg (fun y ↦ ((Additive.toMul y : Ωˣ) : Ω)) hx
  have heval := congrArg (eval 1) ((IsSepClosed.splits_of_separable _ hsep).eq_prod_roots_of_monic
    (monic_X_pow_sub_C _ hn0))
  rw [eval_multiset_prod, Multiset.map_map, hroots, Multiset.map_map] at heval
  simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, Function.comp_def] at heval
  rw [Finset.prod_eq_multiset_prod, heval]

end Roots

/-- **The pairs of units with `a + b = 1` have transfer division by `n`**, for `n` invertible in a
separably closed field with an action of `G`: if `a` is fixed by `G`, then `1 - a` is the product of
the norms of the elements `1 - x`, for `x` in a system of representatives of the `G`-orbits of
`n`-th roots of `a`, each taken from the stabilizer of `x`. -/
theorem hasTransferDivision_add_eq_one {Ω : Type v} [Field Ω] [IsSepClosed Ω] {n : ℕ}
    (hn : (n : Ω) ≠ 0) {G : Type u} [Group G] [TopologicalSpace G]
    [MulSemiringAction G Ω] [DistribMulAction G (Additive Ωˣ)] [TopologicalSpace (Additive Ωˣ)]
    [DiscreteTopology (Additive Ωˣ)] [ContinuousSMul G (Additive Ωˣ)]
    (hsmul : ∀ (g : G) (x : Additive Ωˣ), (((g • x).toMul : Ωˣ) : Ω) = g • ((x.toMul : Ωˣ) : Ω)) :
    HasTransferDivision n G
      {q : Additive Ωˣ × Additive Ωˣ | ((q.1.toMul : Ωˣ) : Ω) + ((q.2.toMul : Ωˣ) : Ω) = 1} := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine hasTransferDivision_iff.2 fun a b hab ↦ ?_
  -- `G` acts on the set `X` of `n`-th roots of `a`.
  let X : SubMulAction G (Additive Ωˣ) :=
    { carrier := {x | n • x = a}
      smul_mem' := fun g x hx ↦ by
        rw [Set.mem_ofPred_eq, smul_comm, hx, (FixedPoints.mem_addSubgroup G _ _).1 a.property g] }
  have : Finite X := .of_injective
    (β := (nthRoots n ((a : Additive Ωˣ).toMul : Ω)).toFinset)
    (fun x ↦ ⟨((x : Additive Ωˣ).toMul : Ω), by
      rw [Multiset.mem_toFinset, mem_nthRoots (Nat.pos_of_ne_zero hn0), ← Units.val_pow_eq_pow_val,
        ← toMul_nsmul, x.property]⟩)
    fun x y h ↦ Subtype.ext (Additive.toMul.injective (Units.ext (congrArg Subtype.val h)))
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  -- `1 - x` is a unit for `x ∈ X`: otherwise `a = 1` and `b = 0`.
  have hne (x : X) : 1 - ((x : Additive Ωˣ).toMul : Ω) ≠ 0 := fun h ↦ by
    have hx : (x : Additive Ωˣ) = 0 := Additive.toMul.injective (Units.ext (sub_eq_zero.1 h).symm)
    have ha : (a : Additive Ωˣ) = 0 := by rw [← x.property, hx, smul_zero]
    simp [ha] at hab
  let f (x : X) : Additive Ωˣ := .ofMul (Units.mk0 _ (hne x))
  have hf (g : G) (x : X) : f (g • x) = g • f x :=
    Additive.toMul.injective (Units.ext (by simp [f, smul_sub, hsmul]))
  refine ⟨orbitRel.Quotient G X, inferInstance, fun ω ↦ stabilizer G ω.out, fun _ ↦ inferInstance,
    fun ω ↦ ⟨ω.out, (FixedPoints.mem_addSubgroup _ _ _).2 fun g ↦ congrArg Subtype.val g.property⟩,
    fun ω ↦ ⟨f ω.out, (FixedPoints.mem_addSubgroup _ _ _).2 fun g ↦
      (hf _ _).symm.trans (congrArg f g.property)⟩,
    fun ω ↦ ⟨?_, ω.out.property, by simp [f]⟩, Subtype.ext ?_⟩
  · beta_reduce
    rw [SubMulAction.stabilizer_of_subMul]
    exact (isOpen_discrete {(ω.out : Additive Ωˣ)}).preimage
      (continuous_id.smul continuous_const : Continuous fun g : G ↦ g • (ω.out : Additive Ωˣ))
  · rw [AddSubgroup.val_finsetSum, ← sum_eq_sum_explicitCor0_stabilizer f hf]
    refine Additive.toMul.injective (Units.ext ?_)
    rw [toMul_sum, Units.coe_prod]
    exact (eq_sub_of_add_eq' hab).trans (prod_one_sub_eq hn (a : Additive Ωˣ)).symm

end TauCeti

end
