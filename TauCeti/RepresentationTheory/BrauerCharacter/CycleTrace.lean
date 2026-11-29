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

/-!
# Lifted characteristic roots of a weighted coordinate permutation

For a finite-order operator on a space of functions over a splitting field, its permutation of
the coordinates gives a product decomposition by cycles. On a nontrivial cycle, a diagonal
linear equivalence conjugates the operator to a nontrivial root of unity times itself. The lifted
characteristic-root sum for that cycle consequently vanishes.

This is the eigenvalue calculation in the Brauer character induction formula. See P. Webb,
*A Course in Finite Group Representation Theory*, 2016, §10.1 for the Brauer character.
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
  rw [hsum]
  apply (mul_eq_zero.mp (show (1 - rootsOfUnityLift τ c) *
    (∑ i, rootsOfUnityLift τ (d i)) = 0 by rw [sub_mul, one_mul, ← hsum', sub_self])).resolve_left
  exact sub_ne_zero.mpr hlift.symm

open Function in
private theorem exists_cycle_weight
    {k α : Type*} [Field k] [Finite α] (p : Equiv.Perm α) {m : ℕ}
    (hm : 0 < m) (hp : p ^ m = 1) {ζ : k} (hζ : IsPrimitiveRoot ζ m)
    (a : α) (ha : p a ≠ a) :
    ∃ (u : rootsOfUnity m k) (w : {x : α // p.SameCycle a x} → kˣ),
      u ≠ 1 ∧ ∀ (x : α) (hx : p.SameCycle a x),
        w ⟨p x, hx.apply_right⟩ = (u : kˣ) * w ⟨x, hx⟩ := by
  classical
  let d := minimalPeriod p a
  have hper : IsPeriodicPt p m a := by
    simpa [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow] using Equiv.congr_fun hp a
  have hd : 0 < d := hper.minimalPeriod_pos hm
  have hdiv : d ∣ m := hper.minimalPeriod_dvd
  have hone : 1 < d := by
    apply lt_of_le_of_ne hd
    exact fun h ↦ ha ((minimalPeriod_eq_one_iff_isFixedPt.mp h.symm).eq)
  have hroot : IsPrimitiveRoot (ζ ^ (m / d)) d := by
    have he : m / (m / d) = d := Nat.div_div_self hdiv hm.ne'
    simpa only [he] using
      hζ.pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hm hdiv) hd).ne' (Nat.div_dvd_of_dvd hdiv)
  obtain ⟨u, hu⟩ := hroot.isUnit hd.ne'
  have hprim : IsPrimitiveRoot (u : k) d := hu ▸ hroot
  have hup : u ^ d = 1 := Units.ext (by simpa using hprim.pow_eq_one)
  have hum : u ^ m = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hup).trans hdiv)
  let U : rootsOfUnity m k := ⟨u, (mem_rootsOfUnity m u).mpr hum⟩
  have hUne : U ≠ 1 := by
    intro h
    have he : (u : k) ^ 1 = 1 := by
      simpa [U] using congrArg (fun x : rootsOfUnity m k => ((x : kˣ) : k)) h
    exact (Nat.not_dvd_of_pos_of_lt Nat.one_pos hone) ((hprim.pow_eq_one_iff_dvd 1).mp he)
  have hidx (x : {x : α // p.SameCycle a x}) :
      ∃ i : ℕ, i < d ∧ p^[i] a = x.val := by
    obtain ⟨i, hi⟩ := x.property.exists_nat_pow_eq
    exact ⟨i % d, Nat.mod_lt _ hd,
      (iterate_mod_minimalPeriod_eq (f := p) (x := a) (n := i)).trans (by
        simpa only [Equiv.Perm.coe_pow] using hi)⟩
  let j (x : {x : α // p.SameCycle a x}) := (hidx x).choose
  let w (x : {x : α // p.SameCycle a x}) := u ^ j x
  refine ⟨U, w, hUne, ?_⟩
  intro x hx
  have hlt (y) : j y < d := (hidx y).choose_spec.left
  have heq (y : {x : α // p.SameCycle a x}) : p^[j y] a = y.val :=
    (hidx y).choose_spec.right
  have hj : j ⟨p x, hx.apply_right⟩ = (j ⟨x, hx⟩ + 1) % d := by
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod (hlt _) (Nat.mod_lt _ hd)).mp
    rw [heq, iterate_mod_minimalPeriod_eq, iterate_succ_apply', heq]
  dsimp only [U, w]
  rw [hj]
  have hpow := congrArg (fun n : ℕ => u ^ n) (Nat.mod_add_div (j ⟨x, hx⟩ + 1) d)
  rw [pow_add, pow_mul, hup, one_pow, mul_one, pow_succ'] at hpow
  exact hpow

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
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  obtain ⟨u, w, hu, hw⟩ := exists_cycle_weight p (NeZero.pos m) hp hζ a ha
  let e := LinearEquiv.piCongrRight (fun x => LinearEquiv.smulOfUnit (M := V) (w x))
  apply brauerLiftedRootSum_eq_zero_of_conj_smul τ f hpow u hu e.symm
  apply LinearMap.ext
  intro v
  funext x
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    LinearMap.smul_apply, Pi.smul_apply]
  -- Both the coordinate equivalence and its inverse act by pointwise scalar multiplication.
  change (w x)⁻¹ • f (e v) x = _
  rw [hf, hf]
  change (w x)⁻¹ • A x.val (w ⟨p x.val, x.property.apply_right⟩ •
    v ⟨p x.val, x.property.apply_right⟩) = ((u : kˣ) : k) •
      A x.val (v ⟨p x.val, x.property.apply_right⟩)
  rw [hw x.val x.property]
  simp only [Units.smul_def, Units.val_mul, map_smul, smul_smul]
  rw [mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

open scoped BigOperators Polynomial in
private theorem sum_map_roots_prod
    {k L α : Type*} [Field k] [AddCommMonoid L]
    (s : Finset α) (f : α → k[X]) (hf : ∀ i ∈ s, f i ≠ 0) (lift : k → L) :
    (((∏ i ∈ s, f i).roots).map lift).sum = ∑ i ∈ s, ((f i).roots.map lift).sum := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hf),
    Multiset.map_bind, Multiset.sum_bind]
  rfl


section
variable {α k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private abbrev CycleIndex (p : Equiv.Perm α) := Quotient (Equiv.Perm.SameCycle.setoid p)

private abbrev CycleCarrier (p : Equiv.Perm α) (q : CycleIndex p) :=
  {x : α // p.SameCycle q.out x}

private noncomputable def cycleSigmaEquiv (p : Equiv.Perm α) :
    α ≃ (q : CycleIndex p) × CycleCarrier p q :=
  let mk : α → CycleIndex p := Quotient.mk _
  let e (q : CycleIndex p) : {x : α // mk x = q} ≃ CycleCarrier p q :=
    Equiv.subtypeEquivRight (fun x => by
      have he : mk q.out = q := Quotient.out_eq q
      constructor
      · intro hx
        exact (Quotient.exact (hx.trans he.symm)).symm
      · intro hx
        exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid p) hx.symm).trans he)
  ((Equiv.sigmaFiberEquiv mk).symm).trans (Equiv.sigmaCongrRight e)

private noncomputable def cycleCoordinates (p : Equiv.Perm α) : (α → V) ≃ₗ[k]
    ((q : CycleIndex p) → CycleCarrier p q → V) :=
  (LinearEquiv.piCongrLeft' k (fun _ : α => V) (cycleSigmaEquiv p)).trans
      (LinearEquiv.piCurry k (fun (q : CycleIndex p) (_ : CycleCarrier p q) => V))

@[simp] private theorem cycleCoordinates_apply (p : Equiv.Perm α) (v : α → V)
    (q : CycleIndex p) (x : CycleCarrier p q) :
    cycleCoordinates (k := k) p v q x = v x.val := rfl

private theorem cycleCoordinates_symm_apply (p : Equiv.Perm α)
    (w : (q : CycleIndex p) → CycleCarrier p q → V)
    (x : α) (q : CycleIndex p) (hq : p.SameCycle q.out x) :
    (cycleCoordinates (k := k) p).symm w x = w q ⟨x,hq⟩ := by
  have heq := congrArg (fun r : (q : CycleIndex p) → CycleCarrier p q → V => r q ⟨x, hq⟩)
    ((cycleCoordinates (k := k) (V := V) p).apply_symm_apply w)
  exact heq

end

section
variable {α k L V : Type*} [Field k] [Field L] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype α]

private def cycleBlock (p : Equiv.Perm α) (A : α → Module.End k V)
    (q : CycleIndex p) : Module.End k (CycleCarrier p q → V) where
  toFun v x := A x.val (v ⟨p x.val, x.property.apply_right⟩)
  map_add' _ _ := funext fun x => map_add (A x.val) _ _
  map_smul' _ _ := funext fun x => map_smul (A x.val) _ _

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
    simpa only [e, cycleCoordinates_apply, cycleBlock, LinearMap.coe_mk, AddHom.coe_mk]
      using hf v x.val
  apply LinearMap.ext
  intro w
  let v := e.symm (fun r => if h : r = q then h ▸ w else 0)
  have hv : e v q = w := by
    simp [v]
  have heq := (hs.iterate_right m) v
  simpa only [← FunLike.coe_pow_eq_iterate, hpow, one_apply_eq_self, hv] using heq.symm

private theorem rootSum_cycleBlock [DecidableEq α] (p : Equiv.Perm α)
    [DecidableRel p.SameCycle] (A : α → Module.End k V)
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
    have hab : e.conj (cycleBlock p A q) = A q.out := by
      apply LinearMap.ext
      intro v
      simp only [LinearEquiv.conj_apply_apply]
      rfl
    rw [← LinearEquiv.charpoly_conj e, hab]
    rw [Fintype.sum_unique]
    have hx₀ : (default : CycleCarrier p q) = x₀ := rfl
    simp only [hx₀, x₀, hq, ite_true]
  · have hnone (x : CycleCarrier p q) : p x.val ≠ x.val :=
      fun h => hq (x.property.apply_eq_self_iff.mpr h)
    rw [brauerLiftedRootSum_cycle_eq_zero τ p hp q.out hq A _ (fun _ _ => rfl) hpow]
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
      cycleCoordinates_symm_apply p v (p x.val) q x.property.apply_right]
    rfl
  rw [← LinearEquiv.charpoly_conj e, hconj, LinearMap.charpoly_piMap,
    sum_map_roots_prod _ _ (fun i _ => (LinearMap.charpoly_monic _).ne_zero)]
  simp_rw [rootSum_cycleBlock p A τ hp _ (cycleBlock_pow p A f hf hpow _)]
  let term (x : α) := if p x = x then ((A x).charpoly.roots.map (rootsOfUnityLift τ)).sum else 0
  rw [← Fintype.sum_sigma (fun z : Sigma (CycleCarrier p) => term z.snd.val)]
  exact Fintype.sum_equiv (cycleSigmaEquiv p).symm _ _ (fun _ => rfl)

end

end TauCeti
