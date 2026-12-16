/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Staircase
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Presentation
public import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.GroupTheory.Perm.Sign

/-!
# The Weyl group of `GL_(n+1)` on rational weights

The diagonal root datum of `GL_(n+1)` (`TauCeti.GeneralLinear.diagonalRootDatum`) lives on the
character lattice `X = ℤ^(n+1)`, and its Weyl vector `ρ = (n/2, n/2 - 1, …, -n/2)` is not a
character when `n` is odd. Extending the scalars to `ℚ` (`RootPairing.baseChange`) keeps the whole
lattice, central direction included, and gives the root pairing
`TauCeti.GeneralLinear.rationalRootPairing n` on `ℚ ⊗ X`, with the base
`TauCeti.GeneralLinear.rationalRootBase n` of the simple roots `e_k - e_(k+1)`, in which `ρ` is
`½ (n, n - 2, …, -n)`. This file identifies its Weyl group with the symmetric group on the
coordinates, acting by `(w x)_a = x_(w⁻¹ a)`.

## Main definitions

* `TauCeti.GeneralLinear.rationalRootPairing`, `TauCeti.GeneralLinear.rationalRootBase`: the
  diagonal root datum of `GL_(n+1)` and its diagonal base, with scalars extended to `ℚ`.
* `TauCeti.GeneralLinear.rationalSupportEquiv`: the labelling of the simple roots `e_k - e_(k+1)`
  by the nodes `k` of the Dynkin diagram `A_n`.
* `TauCeti.GeneralLinear.integralWeight`: an integral weight `x ∈ ℤ^(n+1)`, as the rational weight
  `1 ⊗ x`.
* `TauCeti.GeneralLinear.rationalWeylGroupEquiv`: the isomorphism of the Weyl group with
  `Equiv.Perm (Fin (n + 1))` sending the reflection in `e_k - e_(k+1)` to the transposition of `k`
  and `k + 1`.

## Main results

* `TauCeti.GeneralLinear.smul_integralWeight`: a Weyl group element `w` permutes the coordinates,
  `(w x)_a = x_(w⁻¹ a)`.
* `TauCeti.GeneralLinear.integralWeight_mem_dominantChamber_iff`: the dominant integral weights are
  the decreasing ones.
* `TauCeti.GeneralLinear.weylVector_rationalRootBase`: `ρ = ½ (n, n - 2, …, -n)`.
* `TauCeti.GeneralLinear.smul_weylVector_add_weylVector`: `w ρ + ρ` is integral, with
  coordinates `n - w⁻¹ a - a`.
* `TauCeti.GeneralLinear.length_rationalWeylGroup`: the length of `w` is the number of inversions
  of its permutation.
* `TauCeti.GeneralLinear.rationalWeylGroupEquiv_longestElement`,
  `TauCeti.GeneralLinear.longestElement_smul_integralWeight`: the longest element reverses the
  coordinates.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plate I.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Section 1.7 and Section 2.10.
-/

public section

open RootPairing TensorProduct Finset

namespace TauCeti.GeneralLinear

universe u

variable (n : ℕ)

/-! ### The labelling of the simple roots -/

/-- The simple root `e_k - e_(k+1)` as an element of the support of the diagonal base. -/
private def diagonalSupportOf (k : Fin n) : (diagonalRootBase.{u} n).support :=
  ⟨diagonalSimpleRootIndex n k, (mem_diagonalRootBase_support n _).2 ⟨k, rfl⟩⟩

private theorem bijective_diagonalSupportOf : Function.Bijective (diagonalSupportOf.{u} n) :=
  ⟨fun _ _ h ↦ diagonalSimpleRootIndex_injective n (congrArg Subtype.val h), fun p ↦
    let ⟨k, hk⟩ := (mem_diagonalRootBase_support n p).1 p.property
    ⟨k, Subtype.ext hk⟩⟩

/-- The labelling of the simple roots `e_k - e_(k+1)` of the diagonal base of `GL_(n+1)` by the
nodes `k : Fin n` of the Dynkin diagram `A_n`. -/
noncomputable def diagonalSupportEquiv : (diagonalRootBase.{u} n).support ≃ Fin n :=
  (Equiv.ofBijective _ (bijective_diagonalSupportOf n)).symm

/-- The simple root labelled `k` is `e_k - e_(k+1)`. -/
@[simp]
theorem coe_diagonalSupportEquiv_symm (k : Fin n) :
    ((diagonalSupportEquiv.{u} n).symm k : DiagonalRootIndex.{u} (n + 1)) =
      diagonalSimpleRootIndex n k := by
  rw [diagonalSupportEquiv, Equiv.symm_symm, Equiv.ofBijective_apply, diagonalSupportOf]

/-- **The Cartan matrix of the diagonal base of `GL_(n+1)` is that of `A_n`** in the labelling
`diagonalSupportEquiv`. -/
theorem cartanMatrix_diagonalRootBase (i j : (diagonalRootBase.{u} n).support) :
    (diagonalRootBase.{u} n).cartanMatrix i j =
      CartanMatrix.A n (diagonalSupportEquiv n i) (diagonalSupportEquiv n j) := by
  obtain ⟨k, rfl⟩ := (diagonalSupportEquiv.{u} n).symm.surjective i
  obtain ⟨l, rfl⟩ := (diagonalSupportEquiv.{u} n).symm.surjective j
  have h := (diagonalRootBase.{u} n).algebraMap_cartanMatrixIn_apply ℤ
    ((diagonalSupportEquiv n).symm k) ((diagonalSupportEquiv n).symm l)
  rw [Algebra.algebraMap_self_apply, coe_diagonalSupportEquiv_symm, coe_diagonalSupportEquiv_symm,
    diagonalRootDatum_pairing_diagonalSimpleRootIndex] at h
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

/-! ### The rational root pairing -/

/-- The root pairing of `GL_(n+1)` on rational weights: the diagonal root datum, with its scalars
extended from `ℤ` to `ℚ`. -/
noncomputable abbrev rationalRootPairing : RootPairing (DiagonalRootIndex.{u} (n + 1)) ℚ
    (ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)) (ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) → ℤ)) :=
  (diagonalRootDatum.{u} (n + 1)).baseChange ℚ

/-- The diagonal base of the simple roots `e_k - e_(k+1)` of `GL_(n+1)`, as a base of the rational
root pairing. -/
noncomputable abbrev rationalRootBase : (rationalRootPairing.{u} n).Base :=
  (diagonalRootBase.{u} n).baseChange ℚ

/-- The labelling of the simple roots `e_k - e_(k+1)` of the rational base by the nodes `k` of the
Dynkin diagram `A_n`. -/
noncomputable def rationalSupportEquiv : (rationalRootBase.{u} n).support ≃ Fin n :=
  ((diagonalRootBase.{u} n).supportBaseChangeEquiv ℚ).trans (diagonalSupportEquiv n)

/-- The simple root of the rational base labelled `k` is `e_k - e_(k+1)`. -/
@[simp]
theorem coe_rationalSupportEquiv_symm (k : Fin n) :
    ((rationalSupportEquiv.{u} n).symm k : DiagonalRootIndex.{u} (n + 1)) =
      diagonalSimpleRootIndex n k := by
  rw [rationalSupportEquiv, Equiv.symm_trans_apply, Base.coe_supportBaseChangeEquiv_symm,
    coe_diagonalSupportEquiv_symm]

/-- The Cartan matrix of the rational base is that of `A_n`. -/
theorem cartanMatrix_rationalRootBase (i j : (rationalRootBase.{u} n).support) :
    (rationalRootBase.{u} n).cartanMatrix i j =
      CartanMatrix.A n (rationalSupportEquiv n i) (rationalSupportEquiv n j) :=
  ((diagonalRootBase.{u} n).cartanMatrixIn_baseChange ℚ ℤ i j).trans
    (cartanMatrix_diagonalRootBase n _ _)

variable {n}

/-- The integral weight `x ∈ ℤ^(n+1)` of the diagonal torus of `GL_(n+1)`, as the rational weight
`1 ⊗ x`. -/
noncomputable def integralWeight : (Fin (n + 1) → ℤ) →+ ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ) :=
  AddMonoidHom.mk' (fun x ↦ 1 ⊗ₜ Finsupp.equivFunOnFinite.symm fun a ↦ x a.down) fun x y ↦ by
    rw [← tmul_add]
    congr 1
    ext a
    simp

/-- The integral weight `x` is `1 ⊗ x`. -/
theorem integralWeight_apply (x : Fin (n + 1) → ℤ) :
    integralWeight.{u} x = 1 ⊗ₜ Finsupp.equivFunOnFinite.symm fun a ↦ x a.down := by
  rw [integralWeight, AddMonoidHom.mk'_apply]

/-- Distinct integral weights are distinct rational weights. -/
theorem integralWeight_injective : Function.Injective (integralWeight.{u} (n := n)) := by
  intro x y h
  rw [integralWeight_apply, integralWeight_apply] at h
  have h' := tensorProduct_mk_injective (diagonalRootDatum.{u} (n + 1)) ℚ
    (by simpa only [TensorProduct.mk_apply] using h)
  funext a
  simpa using DFunLike.congr_fun h' ⟨a⟩

/-- The coroot of `e_a - e_b` takes the integral weight `x` to `x_a - x_b`. -/
theorem coroot'_integralWeight (p : DiagonalRootIndex.{u} (n + 1)) (x : Fin (n + 1) → ℤ) :
    (rationalRootPairing.{u} n).coroot' p (integralWeight x) =
      (x p.val.1.down : ℚ) - x p.val.2.down := by
  rw [integralWeight_apply, baseChange_coroot'_tmul, diagonalRootDatum_coroot'_apply]
  simp

/-- The coroot of the simple root `e_k - e_(k+1)` takes the integral weight `x` to
`x_k - x_(k+1)`. -/
theorem coroot'_rationalSupportEquiv_symm_integralWeight (k : Fin n) (x : Fin (n + 1) → ℤ) :
    (rationalRootPairing.{u} n).coroot' ((rationalSupportEquiv.{u} n).symm k : _)
      (integralWeight x) = (x k.castSucc : ℚ) - x k.succ := by
  rw [coe_rationalSupportEquiv_symm, coroot'_integralWeight, diagonalSimpleRootIndex_fst,
    diagonalSimpleRootIndex_snd]

/-- **The dominant integral weights of `GL_(n+1)` are the decreasing ones.** -/
theorem integralWeight_mem_dominantChamber_iff (x : Fin (n + 1) → ℤ) :
    integralWeight.{u} x ∈ dominantChamber (rationalRootPairing.{u} n) (rationalRootBase n) ↔
      Antitone x := by
  rw [mem_dominantChamber_iff_forall_equiv _ _ (rationalSupportEquiv.{u} n).symm,
    Fin.antitone_iff_succ_le]
  refine forall_congr' fun k ↦ ?_
  rw [coroot'_rationalSupportEquiv_symm_integralWeight, sub_nonneg, Int.cast_le]

variable (n) in
/-- The sum `2ρ` of the positive roots of `GL_(n+1)` is `(n, n - 2, …, -n)`. -/
theorem twoWeylVector_rationalRootBase :
    twoWeylVector (rationalRootPairing.{u} n) (rationalRootBase n) =
      integralWeight fun a ↦ (n : ℤ) - 2 * (a : ℕ) := by
  rw [twoWeylVector_baseChange, integralWeight_apply]
  congr 1
  ext a
  rw [twoWeylVector_diagonalRootBase_apply, Finsupp.coe_equivFunOnFinite_symm]

variable (n) in
/-- **The Weyl vector of `GL_(n+1)`** is `ρ = ½ (n, n - 2, …, -n)`. -/
theorem weylVector_rationalRootBase :
    weylVector (rationalRootPairing.{u} n) (rationalRootBase n) =
      (2⁻¹ : ℚ) • integralWeight fun a ↦ (n : ℤ) - 2 * (a : ℕ) := by
  rw [weylVector_def, twoWeylVector_rationalRootBase, invOf_eq_inv]

/-! ### The Weyl group as the symmetric group -/

variable (n) in
/-- **The Weyl group of `GL_(n+1)`, acting on rational weights, is the symmetric group**: the
marked isomorphism `RootPairing.typeAWeylGroupEquiv` for the labelling `rationalSupportEquiv`. It
sends the reflection in `e_k - e_(k+1)` to the transposition of `k` and `k + 1`
(`TauCeti.GeneralLinear.rationalWeylGroupEquiv_symm_swap`), and an element `w` acts on coordinates
by `(w x)_a = x_(w⁻¹ a)` (`TauCeti.GeneralLinear.smul_integralWeight`). -/
noncomputable def rationalWeylGroupEquiv :
    (rationalRootPairing.{u} n).weylGroup ≃* Equiv.Perm (Fin (n + 1)) :=
  (rationalRootPairing.{u} n).typeAWeylGroupEquiv (rationalRootBase n) (rationalSupportEquiv n)
    (cartanMatrix_rationalRootBase n)

/-- The reflection in the simple root `e_k - e_(k+1)` is the transposition of `k` and `k + 1`. -/
@[simp]
theorem rationalWeylGroupEquiv_symm_swap (k : Fin n) :
    (rationalWeylGroupEquiv.{u} n).symm (Equiv.swap k.castSucc k.succ) =
      weylGroup.ofIdx (rationalRootPairing.{u} n) (diagonalSimpleRootIndex n k) := by
  rw [rationalWeylGroupEquiv, typeAWeylGroupEquiv_symm_swap, coe_rationalSupportEquiv_symm]

/-- **The Weyl group of `GL_(n+1)` permutes the coordinates**: the element of a permutation `σ`
sends `q ⊗ x` to `q ⊗ y` with `y_a = x_(σ⁻¹ a)`. -/
theorem rationalWeylGroupEquiv_symm_smul_tmul (σ : Equiv.Perm (Fin (n + 1))) (q : ℚ)
    (x : ULift.{u} (Fin (n + 1)) →₀ ℤ) :
    (rationalWeylGroupEquiv n).symm σ • (q ⊗ₜ[ℤ] x) =
      q ⊗ₜ Finsupp.equivFunOnFinite.symm fun a ↦ x ⟨σ.symm a.down⟩ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun k : Fin n ↦ Equiv.swap k.castSucc k.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction generalizing x with
  | mem τ hτ =>
    obtain ⟨k, rfl⟩ := hτ
    rw [rationalWeylGroupEquiv_symm_swap, weylGroup.ofIdx_smul, Equiv.reflection_smul,
      baseChange_reflection_tmul]
    congr 1
    ext ⟨a⟩
    simp only [diagonalRootDatum_reflection_apply, diagonalSimpleRootIndex_fst,
      diagonalSimpleRootIndex_snd, Finsupp.coe_equivFunOnFinite_symm, Equiv.symm_swap,
      Equiv.swap_apply_def]
    split_ifs <;> simp_all
  | one =>
    rw [map_one, one_smul]
    congr 1
    ext ⟨a⟩
    simp [← Equiv.Perm.inv_def]
  | mul τ ρ _ _ hτ hρ =>
    rw [map_mul, mul_smul, hρ, hτ]
    rfl

/-- **A Weyl group element of `GL_(n+1)` permutes the coordinates**: `w` sends `q ⊗ x` to `q ⊗ y`
with `y_a = x_(σ⁻¹ a)`, for `σ` the permutation of `w`. -/
theorem rationalWeylGroup_smul_tmul (w : (rationalRootPairing.{u} n).weylGroup) (q : ℚ)
    (x : ULift.{u} (Fin (n + 1)) →₀ ℤ) :
    w • (q ⊗ₜ[ℤ] x) = q ⊗ₜ Finsupp.equivFunOnFinite.symm fun a ↦
      x ⟨(rationalWeylGroupEquiv n w).symm a.down⟩ := by
  rw [← rationalWeylGroupEquiv_symm_smul_tmul, MulEquiv.symm_apply_apply]

/-- **A Weyl group element of `GL_(n+1)` permutes the coordinates of an integral weight**:
`(w x)_a = x_(σ⁻¹ a)`, for `σ` the permutation of `w`. -/
theorem smul_integralWeight (w : (rationalRootPairing.{u} n).weylGroup) (x : Fin (n + 1) → ℤ) :
    w • integralWeight x = integralWeight fun a ↦ x ((rationalWeylGroupEquiv n w).symm a) := by
  rw [integralWeight_apply, integralWeight_apply, rationalWeylGroup_smul_tmul]
  simp only [Finsupp.coe_equivFunOnFinite_symm]

/-- A Weyl group element keeps the simple root `e_k - e_(k+1)` positive exactly when its
permutation keeps `k` and `k + 1` in order. -/
theorem isPos_weylGroupToPerm_diagonalSimpleRootIndex_iff
    (w : (rationalRootPairing.{u} n).weylGroup) (k : Fin n) :
    (rationalRootBase.{u} n).IsPos
        ((rationalRootPairing.{u} n).weylGroupToPerm w (diagonalSimpleRootIndex n k)) ↔
      rationalWeylGroupEquiv n w k.castSucc < rationalWeylGroupEquiv n w k.succ := by
  have h := isPos_weylGroupToPerm_iff_typeAWeylGroupEquiv _ _ (rationalSupportEquiv n)
    (cartanMatrix_rationalRootBase n) w ((rationalSupportEquiv n).symm k)
  rwa [Equiv.apply_symm_apply, coe_rationalSupportEquiv_symm] at h

/-- **The length of a Weyl group element of `GL_(n+1)`** is the number of inversions of its
permutation. -/
theorem length_rationalWeylGroup (w : (rationalRootPairing.{u} n).weylGroup) :
    (weylCoxeterSystem _ (rationalRootBase.{u} n)).length w =
      #{p : Fin (n + 1) × Fin (n + 1) |
        p.1 < p.2 ∧ rationalWeylGroupEquiv n w p.2 < rationalWeylGroupEquiv n w p.1} := by
  rw [length_weylCoxeterSystem_eq]
  exact ncard_inversions_eq_card_typeAWeylGroupEquiv _ _ _ (cartanMatrix_rationalRootBase n) w

/-- **The longest element of the Weyl group of `GL_(n+1)` reverses the coordinates.** -/
theorem rationalWeylGroupEquiv_longestElement :
    rationalWeylGroupEquiv n
      (longestElement (rationalRootPairing.{u} n) (rationalRootBase n)) = Fin.revPerm := by
  rw [← MulEquiv.eq_symm_apply]
  refine (eq_longestElement_of_inversions_eq_posRoots
    (inversions_eq_posRoots_of_support_subset fun i hi ↦ ?_)).symm
  rw [Finset.mem_coe, Base.support_baseChange, mem_diagonalRootBase_support] at hi
  obtain ⟨k, rfl⟩ := hi
  rw [mem_inversions, isPos_weylGroupToPerm_diagonalSimpleRootIndex_iff,
    MulEquiv.apply_symm_apply, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_castSucc,
    Fin.rev_succ]
  refine ⟨Base.isPos_of_mem_support ?_, not_lt.mpr Fin.castSucc_lt_succ.le⟩
  rw [Base.support_baseChange, mem_diagonalRootBase_support]
  exact ⟨k, rfl⟩

/-- **The longest element reverses the coordinates of an integral weight**: `(w₀ x)_a = x_(n-a)`.
-/
theorem longestElement_smul_integralWeight (x : Fin (n + 1) → ℤ) :
    longestElement (rationalRootPairing.{u} n) (rationalRootBase n) • integralWeight x =
      integralWeight fun a ↦ x a.rev := by
  rw [smul_integralWeight, rationalWeylGroupEquiv_longestElement, Fin.revPerm_symm]
  simp only [Fin.revPerm_apply]

/-- **`w ρ + ρ` is integral** for a Weyl group element `w` of `GL_(n+1)`, although `ρ` need not
be: its coordinate at `a` is `n - σ⁻¹ a - a`, for `σ` the permutation of `w`. -/
theorem smul_weylVector_add_weylVector (w : (rationalRootPairing.{u} n).weylGroup) :
    w • weylVector (rationalRootPairing.{u} n) (rationalRootBase n) +
        weylVector (rationalRootPairing.{u} n) (rationalRootBase n) =
      integralWeight fun a ↦
        (n : ℤ) - ((rationalWeylGroupEquiv n w).symm a : ℕ) - (a : ℕ) := by
  rw [weylVector_rationalRootBase, smul_comm, smul_integralWeight, ← smul_add, ← map_add]
  have h : ((fun a ↦ (n : ℤ) - 2 * ((rationalWeylGroupEquiv n w).symm a : ℕ)) +
      fun a : Fin (n + 1) ↦ (n : ℤ) - 2 * (a : ℕ)) =
      (2 : ℕ) • fun a ↦ (n : ℤ) - ((rationalWeylGroupEquiv n w).symm a : ℕ) - (a : ℕ) := by
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [h, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end TauCeti.GeneralLinear
