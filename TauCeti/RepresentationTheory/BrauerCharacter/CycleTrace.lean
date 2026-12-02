/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

import TauCeti.Algebra.Polynomial.Roots
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.Cycle.RootsOfUnity
import TauCeti.LinearAlgebra.Pi.CycleCoordinates

/-!
# Lifted characteristic roots of a weighted coordinate permutation

For a finite-order operator on a space of functions over a splitting field, its permutation of
the coordinates gives a product decomposition by cycles. On a nontrivial cycle, a diagonal
linear equivalence conjugates the operator to a nontrivial root of unity times itself. The lifted
characteristic-root sum for that cycle consequently vanishes.

This is the eigenvalue calculation in the Brauer character induction formula of
ModularCharactersAndBlocks §2.1: in the right-coset coordinates of an induced module, an element
`g` permutes the cosets and acts on each coordinate by an element of the subgroup, and only the
cosets fixed by `g` contribute to its Brauer character.

## Main results

* `TauCeti.liftedRootsSum_eq_sum_fixed_of_weightedPerm`: for `f v x = A x (v (p x))` with
  `f ^ m = 1`, the sum of the lifted characteristic roots of `f` is the sum, over the fixed points
  `x` of `p`, of the lifted characteristic-root sums of `A x`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, 2016, §10.1, p. 170, and
  Proposition 10.1.3, pp. 170–171.
-/

public section

namespace TauCeti

private theorem brauerLiftedRootSum_eq_zero_of_conj_smul
    {k L V : Type*} [Field k] [Field L] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (f : Module.End k V) (hpow : f ^ m = 1)
    (ζ : rootsOfUnity m k) (hζ : ζ ≠ 1) (e : V ≃ₗ[k] V)
    (he : e.conj f = (((ζ : kˣ) : k) • f)) :
    (f.charpoly.roots.map (rootsOfUnityLift τ)).sum = 0 := by
  classical
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  obtain ⟨b, d, hb, hd⟩ := Module.End.exists_basis_apply_eq_smul_of_pow_eq_one hz hpow
  let c : k := ((ζ : kˣ) : k)
  have hc : c ^ m = 1 := by
    dsimp only [c]
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity m _).mp ζ.property, Units.val_one]
  have hchar : (c • f).charpoly = f.charpoly := by
    rw [← he, LinearEquiv.charpoly_conj]
  have hbd (i : Fin (Module.finrank k V)) : (c • f) (b i) = (c * d i) • b i := by
    rw [LinearMap.smul_apply, hb, smul_smul]
  have hsum :
      (f.charpoly.roots.map (rootsOfUnityLift τ)).sum =
      ∑ i, rootsOfUnityLift τ (d i) := by
    rw [LinearMap.roots_charpoly_of_apply_eq_smul b hb,
      Multiset.map_map, Function.comp_def, Finset.sum_map_val]
  have hsum' :
      ((c • f).charpoly.roots.map (rootsOfUnityLift τ)).sum =
      ∑ i, rootsOfUnityLift τ (c * d i) := by
    rw [LinearMap.roots_charpoly_of_apply_eq_smul b hbd,
      Multiset.map_map, Function.comp_def, Finset.sum_map_val]
  simp only [hchar, hsum, rootsOfUnityLift_mul τ hc (hd _), ← Finset.mul_sum] at hsum'
  have hlift : rootsOfUnityLift τ c ≠ 1 := by
    dsimp only [c]
    rw [rootsOfUnityLift_coe]
    exact fun h ↦ hζ (τ.injective (Subtype.ext (Units.ext (by simpa using h))))
  -- By `hsum'`, scaling by the lift of `c` fixes the root sum, so `1 - lift c` annihilates it;
  -- since `hlift` makes that factor nonzero, the root sum vanishes.
  have hprod : (1 - rootsOfUnityLift τ c) * ∑ i, rootsOfUnityLift τ (d i) = 0 := by
    rw [sub_mul, one_mul, ← hsum', sub_self]
  rw [hsum]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hlift.symm)

private theorem brauerLiftedRootSum_cycle_eq_zero
    {k L V α : Type*} [Field k] [Field L] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Finite α] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (p : Equiv.Perm α) (hp : p ^ m = 1)
    (a : α) (ha : p a ≠ a) (A : α → Module.End k V)
    (f : Module.End k ({x : α // p.SameCycle a x} → V))
    (hf : ∀ (v) (x : {x : α // p.SameCycle a x}),
      f v x = A x.val (v ⟨p x.val, x.property.apply_right⟩))
    (hpow : f ^ m = 1) :
    (f.charpoly.roots.map (rootsOfUnityLift τ)).sum = 0 := by
  classical
  let := Fintype.ofFinite {x : α // p.SameCycle a x}
  have hper : Function.IsPeriodicPt p m a := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using
      Equiv.congr_fun hp a
  obtain ⟨u, w, hu, hw⟩ := p.exists_cycleWeight_rootsOfUnity (k := k) hper ha
  let e := LinearEquiv.piCongrRight (fun x => LinearEquiv.smulOfUnit (M := V) (w x))
  apply brauerLiftedRootSum_eq_zero_of_conj_smul τ f hpow u hu e.symm
  apply LinearMap.ext
  intro v
  funext x
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    LinearMap.smul_apply, Pi.smul_apply]
  have he (v) (x) : e v x = w x • v x := by
    simp [e, LinearEquiv.smulOfUnit]
  have he' (v) (x) : e.symm v x = (w x)⁻¹ • v x := by
    simp [e, LinearEquiv.smulOfUnit]
  rw [he', hf, hf, he, hw x.val x.property]
  simp [Units.smul_def, smul_smul, mul_left_comm]

open Equiv.Perm (CycleIndex CycleCarrier cycleCoordinates cycleCoordinates_apply
  cycleCoordinates_symm_apply cycleSigmaEquiv)

section
variable {α k L V : Type*} [Field k] [Field L] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype α]

private def cycleBlock (p : Equiv.Perm α) (A : α → Module.End k V)
    (q : CycleIndex p) : Module.End k (CycleCarrier p q → V) where
  toFun v x := A x.val (v ⟨p x.val, x.property.apply_right⟩)
  map_add' _ _ := funext fun x => map_add (A x.val) _ _
  map_smul' _ _ := funext fun x => map_smul (A x.val) _ _

omit [FiniteDimensional k V] [Fintype α] in
private theorem cycleBlock_apply (p : Equiv.Perm α) (A : α → Module.End k V)
    (q : CycleIndex p) (v : CycleCarrier p q → V) (x : CycleCarrier p q) :
    cycleBlock p A q v x = A x.val (v ⟨p x.val, x.property.apply_right⟩) := rfl

omit [FiniteDimensional k V] [Fintype α] in
private theorem cycleBlock_pow (p : Equiv.Perm α) (A : α → Module.End k V)
    (f : Module.End k (α → V)) (hf : ∀ v x, f v x = A x (v (p x)))
    {m : ℕ} (hpow : f ^ m = 1) (q : CycleIndex p) :
    cycleBlock p A q ^ m = 1 := by
  classical
  let e := cycleCoordinates (k := k) (V := V) p
  have hs : Function.Semiconj (fun v => e v q) f (cycleBlock p A q) := by
    intro v
    funext x
    simpa only [e, cycleCoordinates_apply, cycleBlock_apply] using hf v x.val
  apply LinearMap.ext
  intro w
  let v := e.symm (Pi.single q w)
  have hv : e v q = w := by
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  have heq := (hs.iterate_right m) v
  simpa only [← FunLike.coe_pow_eq_iterate, hpow, one_apply_eq_self, hv] using heq.symm

private theorem rootSum_cycleBlock [DecidableEq α] (p : Equiv.Perm α) (A : α → Module.End k V)
    {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (hp : p ^ m = 1)
    (q : CycleIndex p) (hpow : cycleBlock p A q ^ m = 1) :
    ((cycleBlock p A q).charpoly.roots.map (rootsOfUnityLift τ)).sum =
      ∑ x : CycleCarrier p q,
        if p x.val = x.val then ((A x.val).charpoly.roots.map (rootsOfUnityLift τ)).sum else 0 := by
  classical
  by_cases hq : p q.out = q.out
  · let x₀ : CycleCarrier p q := ⟨q.out, Equiv.Perm.SameCycle.refl _ _⟩
    have he (x : CycleCarrier p q) : x = x₀ :=
      Subtype.ext (x.property.eq_of_left hq).symm
    let : Unique (CycleCarrier p q) := ⟨⟨x₀⟩, he⟩
    let e := LinearEquiv.funUnique (CycleCarrier p q) k V
    have hx₀ : (default : CycleCarrier p q) = x₀ := rfl
    have hab : e.conj (cycleBlock p A q) = A q.out := by
      apply LinearMap.ext
      intro v
      simp only [e, LinearEquiv.conj_apply_apply, LinearEquiv.funUnique_apply,
        LinearEquiv.funUnique_symm_apply, AddEquiv.funUnique_symm_apply, cycleBlock_apply, hx₀, x₀]
    rw [← LinearEquiv.charpoly_conj e, hab]
    rw [Fintype.sum_unique]
    simp only [hx₀, x₀, hq, ite_true]
  · have hnone (x : CycleCarrier p q) : p x.val ≠ x.val :=
      fun h => hq (x.property.apply_eq_self_iff.mpr h)
    rw [brauerLiftedRootSum_cycle_eq_zero τ p hp q.out hq A _ (cycleBlock_apply p A q) hpow]
    simp [hnone]

/-- If a finite-order endomorphism of a space of functions acts by a coordinate permutation
with a linear map on each coordinate, the sum of its lifted characteristic roots is the
sum of the lifted characteristic-root sums at fixed coordinates. Each nontrivial cycle
contributes zero by conjugating with scalars that advance by a primitive root of unity. -/
theorem liftedRootsSum_eq_sum_fixed_of_weightedPerm [DecidableEq α]
    {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (p : Equiv.Perm α) (hp : p ^ m = 1)
    (A : α → Module.End k V)
    (f : Module.End k (α → V)) (hf : ∀ v x, f v x = A x (v (p x))) (hpow : f ^ m = 1) :
    (f.charpoly.roots.map (rootsOfUnityLift τ)).sum =
      ∑ x : α, if p x = x then ((A x).charpoly.roots.map (rootsOfUnityLift τ)).sum else 0 := by
  classical
  let := Fintype.ofFinite (CycleIndex p)
  let e := cycleCoordinates (k := k) (V := V) p
  have hconj : e.conj f = LinearMap.piMap (cycleBlock p A) := by
    apply LinearMap.ext
    intro v
    funext q x
    rw [LinearEquiv.conj_apply_apply, cycleCoordinates_apply, hf,
      cycleCoordinates_symm_apply p v (p x.val) q x.property.apply_right,
      LinearMap.coe_piMap, Pi.map_apply, cycleBlock_apply]
  rw [← LinearEquiv.charpoly_conj e, hconj, LinearMap.charpoly_piMap,
    Polynomial.sum_map_roots_prod _ _ (fun i _ => (LinearMap.charpoly_monic _).ne_zero)]
  simp_rw [rootSum_cycleBlock p A τ hp _ (cycleBlock_pow p A f hf hpow _)]
  let term (x : α) := if p x = x then ((A x).charpoly.roots.map (rootsOfUnityLift τ)).sum else 0
  rw [← Fintype.sum_sigma (fun z : Sigma (CycleCarrier p) => term z.snd.val)]
  exact Fintype.sum_equiv (cycleSigmaEquiv p).symm _ _ fun _ ↦ by
    simp only [Equiv.Perm.cycleSigmaEquiv_symm_apply, term]

end

end TauCeti
