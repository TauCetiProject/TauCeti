/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.TateTwist.Basic
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RingTheory.RootsOfUnity.Torsion
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The invariants of the finite Tate twists

Let `K` be a field, `n` a natural number invertible in `K` and `j` an integer. This file computes
the Galois invariants of the finite Tate twist `ℤ/n(j) = μₙ^{⊗j}`
(`TauCeti.FiniteTateTwist K n j`): they are the `n`-torsion of the group
`W_j(K) = H⁰(K, ℚ/ℤ(j))` (`TauCeti.WInvariant`),

```text
H⁰(K, ℤ/n(j)) ≃ W_j(K)[n].
```

So `H⁰(K, ℤ/n(j))` is cyclic, and it has order `gcd(n, w_j(K))` when `W_j(K)` is finite.

The module `ℤ/n(j)` is a tensor power of `μₙ`, while `ℚ/ℤ(j)` is the group of all roots of unity of
the separable closure with the action of `g` replaced by that of `g ^ j`. To compare them one needs
a generator of `μₙ`, that is, a trivialization `e : ℤ/n ≃ μₙ`: the element `r • (e 1)^{⊗j}` of
`ℤ/n(j)` corresponds to the root of unity `e r`. The isomorphism depends on `e`: replacing `e` by
`u • e` multiplies it by `u ^ (1 - j)` (`TauCeti.tensorZPow.units_smul_apply_val`).

## Main definitions

* `TauCeti.FiniteTateTwist.equivTorsionBy`: the isomorphism of `ℤ/n(j)` with the `n`-torsion of the
  group of all roots of unity of the separable closure, attached to a trivialization of `μₙ`.
* `TauCeti.FiniteTateTwist.invariantsEquivTorsionBy`: the isomorphism `H⁰(K, ℤ/n(j)) ≃ W_j(K)[n]`
  attached to a trivialization of `μₙ`.

## Main results

* `TauCeti.FiniteTateTwist.apply_val_smul`: in a trivialization of `μₙ`, an automorphism `g` acts on
  `ℤ/n(j)` as `g ^ j` acts on `μₙ`.
* `TauCeti.FiniteTateTwist.mem_H0_iff`: an element of `ℤ/n(j)` is invariant exactly when the
  corresponding root of unity is fixed by `g ^ j` for all `g`.
* `TauCeti.FiniteTateTwist.natCard_H0_eq_gcd`: `#H⁰(K, ℤ/n(j)) = gcd(n, w_j(K))` when `W_j(K)` is
  finite.
* `TauCeti.FiniteTateTwist.natCard_H0_weight_zero`: `#H⁰(K, ℤ/n(0)) = n`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Definition 2.1.
-/

public section

noncomputable section

namespace TauCeti.FiniteTateTwist

open ContCohomology tensorZPow

variable {K : Type*} [Field K] {n : ℕ} {j : ℤ}

/-- **In a trivialization `e` of `μₙ`, an automorphism `g` acts on `ℤ/n(j)` as `g ^ j` acts on
`μₙ`**: if `x` has coordinate `r`, the coordinate `r'` of `g • x` satisfies `e r' = g ^ j • e r`. -/
theorem apply_val_smul (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) (g : AbsoluteGaloisGroup K)
    (x : FiniteTateTwist K n j) : e ((g • x).val e) = g ^ j • e (x.val e) := by
  have hg : DistribMulAction.toLinearEquiv (ZMod n) (KummerCoeff K n) g ^ j =
      DistribMulAction.toLinearEquiv (ZMod n) (KummerCoeff K n) (g ^ j) :=
    (map_zpow (DistribMulAction.toModuleAut (ZMod n) (KummerCoeff K n)) g j).symm
  rw [smul_def, apply_val_congr_apply, hg, DistribMulAction.toLinearEquiv_apply]

/-- **`ℤ/n(j)` is the `n`-torsion of `ℚ/ℤ(j)`**: a trivialization `e` of `μₙ` identifies `ℤ/n(j)`
with the group of roots of unity killed by `n`. The element with coordinate `r` with respect to `e`
goes to the root of unity `e r`. -/
def equivTorsionBy (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) (j : ℤ) :
    FiniteTateTwist K n j ≃+
      Submodule.torsionBy ℤ (Additive (CommGroup.torsion (SeparableClosure K)ˣ)) n :=
  have : NeZero (n : K) := ⟨nonempty_zmodLinearEquiv_kummerCoeff_iff.1 ⟨e⟩⟩
  have : NeZero n := .of_neZero_natCast K
  ((trivialization e j).symm ≪≫ₗ e).toAddEquiv.trans (rootsOfUnityEquivTorsionBy _ n)

/-- The root of unity attached to `x ∈ ℤ/n(j)` is `e r`, where `r` is the coordinate of `x` with
respect to `e`. -/
@[simp]
theorem coe_toMul_equivTorsionBy (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n)
    (x : FiniteTateTwist K n j) :
    (((equivTorsionBy e j x : Additive (CommGroup.torsion (SeparableClosure K)ˣ)).toMul :
      CommGroup.torsion (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) = (e (x.val e)).toMul := by
  simp [equivTorsionBy]

/-- The element of `ℤ/n(j)` attached to a root of unity `ξ` killed by `n` has as coordinate `r` with
respect to `e` the one with `e r = ξ`. -/
@[simp]
theorem coe_toMul_apply_val_equivTorsionBy_symm (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n)
    (y : Submodule.torsionBy ℤ (Additive (CommGroup.torsion (SeparableClosure K)ˣ)) n) :
    ((e (((equivTorsionBy e j).symm y).val e)).toMul : (SeparableClosure K)ˣ) =
      (y : Additive (CommGroup.torsion (SeparableClosure K)ˣ)).toMul := by
  rw [← coe_toMul_equivTorsionBy, AddEquiv.apply_symm_apply]

/-- An element of `ℤ/n(j)` is Galois invariant exactly when the root of unity corresponding to it
in a trivialization of `μₙ` lies in `W_j(K)`. -/
theorem mem_H0_iff (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) {x : FiniteTateTwist K n j} :
    x ∈ H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) ↔
      (equivTorsionBy e j x : Additive (CommGroup.torsion (SeparableClosure K)ˣ)) ∈
        WInvariant K (SeparableClosure K) j := by
  rw [FixedPoints.mem_addSubgroup, WInvariant.mem_iff]
  refine forall_congr' fun g ↦ ?_
  rw [← (trivialization e j).symm.injective.eq_iff, trivialization_symm_apply,
    trivialization_symm_apply, ← e.injective.eq_iff, apply_val_smul, KummerCoeff.ext_iff]
  simp

/-- **`H⁰(K, ℤ/n(j)) ≃ W_j(K)[n]`**: the invariants of the finite Tate twist `ℤ/n(j)` are the
`n`-torsion of `W_j(K) = H⁰(K, ℚ/ℤ(j))`. The isomorphism is the restriction of
`TauCeti.FiniteTateTwist.equivTorsionBy`, and depends on a trivialization `e` of `μₙ`. -/
def invariantsEquivTorsionBy (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) (j : ℤ) :
    H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) ≃+
      Submodule.torsionBy ℤ (WInvariant K (SeparableClosure K) j) n :=
  have hmem (y : WInvariant K (SeparableClosure K) j) :
      y ∈ Submodule.torsionBy ℤ (WInvariant K (SeparableClosure K) j) n ↔
        (y : Additive (CommGroup.torsion (SeparableClosure K)ˣ)) ∈ Submodule.torsionBy ℤ _ n := by
    rw [← LinearMap.comap_torsionBy_of_injective (Submodule.subtype_injective _),
      Submodule.mem_comap, Submodule.subtype_apply]
  { toFun x := ⟨⟨equivTorsionBy e j x, (mem_H0_iff e).1 x.property⟩,
      (hmem _).2 (equivTorsionBy e j x).property⟩
    invFun y := ⟨(equivTorsionBy e j).symm ⟨y, (hmem _).1 y.property⟩,
      (mem_H0_iff e).2 (by rw [AddEquiv.apply_symm_apply]; exact y.val.property)⟩
    left_inv x := Subtype.ext ((equivTorsionBy e j).symm_apply_apply x)
    right_inv y := by ext; simp
    map_add' x y := by ext; simp }

/-- The isomorphism `H⁰(K, ℤ/n(j)) ≃ W_j(K)[n]` is the restriction of `ℤ/n(j) ≃ ℚ/ℤ(j)[n]`. -/
@[simp]
theorem coe_invariantsEquivTorsionBy (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n)
    (x : H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j)) :
    ((invariantsEquivTorsionBy e j x : WInvariant K (SeparableClosure K) j) :
      Additive (CommGroup.torsion (SeparableClosure K)ˣ)) = equivTorsionBy e j x :=
  (rfl)

/-- The inverse of `H⁰(K, ℤ/n(j)) ≃ W_j(K)[n]` is the restriction of the inverse of
`ℤ/n(j) ≃ ℚ/ℤ(j)[n]`. -/
@[simp]
theorem equivTorsionBy_coe_invariantsEquivTorsionBy_symm
    (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n)
    (y : Submodule.torsionBy ℤ (WInvariant K (SeparableClosure K) j) n) :
    (equivTorsionBy e j ((invariantsEquivTorsionBy e j).symm y : FiniteTateTwist K n j) :
      Additive (CommGroup.torsion (SeparableClosure K)ˣ)) =
        (y : WInvariant K (SeparableClosure K) j) := by
  rw [← coe_invariantsEquivTorsionBy, AddEquiv.apply_symm_apply]

/-- **`#H⁰(K, ℤ/n(j)) = gcd(n, w_j(K))`**, for `n` invertible in `K` and `W_j(K)` finite. -/
theorem natCard_H0_eq_gcd [NeZero (n : K)] (j : ℤ) [Finite (WInvariant K (SeparableClosure K) j)] :
    Nat.card (H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j)) =
      n.gcd (wInvariant K (SeparableClosure K) j) := by
  obtain ⟨e⟩ := nonempty_zmodLinearEquiv_kummerCoeff (K := K) (n := n)
  rw [Nat.card_congr (invariantsEquivTorsionBy e j).toEquiv, WInvariant.natCard_torsionBy]

variable (K n) in
/-- **`#H⁰(K, ℤ/n(0)) = n`**, for `n` invertible in `K`: the Galois action is trivial. -/
theorem natCard_H0_weight_zero [NeZero (n : K)] :
    Nat.card (H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n 0)) = n := by
  rw [H0_eq_top_of_smul_eq_self smul_eq_self_of_weight_zero, AddSubgroup.card_top, natCard_eq]

end TauCeti.FiniteTateTwist
