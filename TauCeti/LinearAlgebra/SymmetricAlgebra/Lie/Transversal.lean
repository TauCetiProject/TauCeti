/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.AffineRestriction
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Dual.Transpose
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# Restricting invariant polynomial functions to a transversal affine subspace

Let a Lie algebra `L` act on a vector space `M` over a field `K` of characteristic zero. An
affine subspace `e + V` of `M` is transversal to the infinitesimal orbits of `L` when
`⁅L, x⁆ + V = M` at every point `x` of `e + V`. This file shows that an invariant polynomial
function `p ∈ S(M*)^L` is then determined by its restriction to `e + V`
(`TauCeti.SymmetricAlgebra.restrictAffine_injOn_lieInvariants`).

The proof is the algebraic form of the remark that the orbits of the points of `e + V` sweep out a
neighbourhood of `e + V`. Consider the polynomial functions vanishing on `e + V` together with all
their derivatives under the action of `L`. In a direction of `V` the derivative of such a function
vanishes on `e + V`; in the direction `⁅y, x⁆`, at the point `x`, the derivative is computed by the
action of `y`. By transversality all partial derivatives again vanish on `e + V`, and so do their
images under `L`. Hence every iterated partial derivative vanishes at `e`, and by Taylor's formula
the function is zero.

No reductivity is needed, and `e + V` need not meet every orbit.

## Main results

* `TauCeti.SymmetricAlgebra.lieModuleDerivation_pderiv`: the commutator of the action of `x` with
  the derivative along a linear form `φ` is the derivative along `⁅x, φ⁆`.
* `TauCeti.SymmetricAlgebra.lift_lieModuleDerivation`: the derivative of a function along the
  action of `x`, evaluated at a linear form.
* `TauCeti.SymmetricAlgebra.restrictAffine_injOn_lieInvariants`: invariant polynomial functions are
  determined by their restriction to a transversal affine subspace.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. **85** (1963),
  327–404, where the slice `f + ker (ad e)` of a principal `sl₂` triple is treated.
* P. Slodowy, *Simple Singularities and Simple Algebraic Groups*, Lecture Notes in Mathematics
  815, Springer, 1980, §5.1, for transversal slices.
-/

public section

namespace TauCeti.SymmetricAlgebra

open Module _root_.SymmetricAlgebra

section CommRing

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The commutator of the action of `x : L` on `S(M)` with the derivative along a linear form `φ`
on `M` is the derivative along `⁅x, φ⁆`. -/
theorem lieModuleDerivation_pderiv (x : L) (φ : Dual R M) (p : _root_.SymmetricAlgebra R M) :
    lieModuleDerivation R L M x (pderiv φ p) =
      pderiv φ (lieModuleDerivation R L M x p) + pderiv ⁅x, φ⁆ p := by
  have h : ⁅lieModuleDerivation R L M x, pderiv φ⁆ = pderiv ⁅x, φ⁆ :=
    derivation_ext fun m ↦ by simp [Derivation.commutator_apply]
  rw [← h, Derivation.commutator_apply, add_sub_cancel]

/-- The action of `x : L` on a polynomial function, evaluated at a linear form `φ`, is minus the
derivative along the infinitesimal motion `⁅x, φ⁆` of `φ`. -/
theorem lift_lieModuleDerivation (x : L) (φ : Dual R M) (p : _root_.SymmetricAlgebra R M) :
    lift φ (lieModuleDerivation R L M x p) = -lift φ (pderiv ⁅x, φ⁆ p) := by
  induction p using _root_.SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul p q hp hq => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hq]; ring
  | add p q hp hq => simp only [map_add, hp, hq, neg_add]

end CommRing

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- If a subspace of polynomial functions is stable under `L` and vanishes on an affine subspace
`e + V` transversal to the infinitesimal orbits, then so do all partial derivatives of its
elements. -/
private theorem restrictAffine_pderiv_eq_zero {e : M} {V : Submodule K M}
    (hV : ∀ v ∈ V, ∀ u : M, ∃ y : L, u - ⁅y, e + v⁆ ∈ V)
    {W : Submodule K (_root_.SymmetricAlgebra K (Dual K M))}
    (hWL : ∀ y : L, ∀ p ∈ W, lieModuleDerivation K L (Dual K M) y p ∈ W)
    (hWV : ∀ p ∈ W, restrictAffine e V p = 0) (u : M)
    {p : _root_.SymmetricAlgebra K (Dual K M)} (hp : p ∈ W) :
    restrictAffine e V (pderiv (Dual.eval K M u) p) = 0 := by
  refine eq_of_forall_lift_eval_eq fun v ↦ ?_
  obtain ⟨y, hy'⟩ := hV v v.property u
  obtain ⟨w, hw⟩ : ∃ w : V, w = u - ⁅y, e + v⁆ := ⟨⟨_, hy'⟩, rfl⟩
  obtain rfl : u = ⁅y, (e + v : M)⁆ + w := by rw [hw, add_sub_cancel]
  have hy := lift_lieModuleDerivation y (Dual.eval K M (e + v)) p
  rw [← lift_eval_restrictAffine, hWV _ (hWL y p hp), TauCeti.LieModule.lie_eval, map_zero,
    zero_eq_neg] at hy
  have hw : lift (Dual.eval K M (e + v)) (pderiv (Dual.eval K M w) p) = 0 := by
    rw [← lift_eval_restrictAffine, ← pderiv_restrictAffine, hWV p hp, map_zero, map_zero]
  rw [lift_eval_restrictAffine, map_add (Dual.eval K M) ⁅y, _⁆, map_add pderiv,
    add_apply, map_add, hy, hw, add_zero, map_zero]

/-- **Iterated derivatives.** If a subspace of polynomial functions is stable under `L` and
vanishes on an affine subspace `e + V` transversal to the infinitesimal orbits, then so do all
iterated derivatives of its elements. -/
private theorem restrictAffine_iterate_pderiv_eq_zero {e : M} {V : Submodule K M}
    (hV : ∀ v ∈ V, ∀ u : M, ∃ y : L, u - ⁅y, e + v⁆ ∈ V) (u : M) (n : ℕ)
    {W : Submodule K (_root_.SymmetricAlgebra K (Dual K M))}
    (hWL : ∀ y : L, ∀ p ∈ W, lieModuleDerivation K L (Dual K M) y p ∈ W)
    (hWV : ∀ p ∈ W, restrictAffine e V p = 0)
    {p : _root_.SymmetricAlgebra K (Dual K M)} (hp : p ∈ W) :
    restrictAffine e V ((pderiv (Dual.eval K M u))^[n] p) = 0 := by
  induction n generalizing W p with
  | zero => exact hWV p hp
  | succ n ih =>
    -- The derivatives of the elements of `W` again span a subspace stable under `L` which vanishes
    -- on `e + V`.
    let D (m : M) := (pderiv (Dual.eval K M m)).toLinearMap
    have hD (m : M) {q : _root_.SymmetricAlgebra K (Dual K M)} (hq : q ∈ W) :
        pderiv (Dual.eval K M m) q ∈ ⨆ m, W.map (D m) :=
      Submodule.mem_iSup_of_mem m ⟨q, hq, rfl⟩
    rw [Function.iterate_succ_apply]
    refine ih (W := ⨆ m, W.map (D m)) (fun y q hq ↦ ?_) (fun q hq ↦ ?_) (hD u hp)
    · induction hq using Submodule.iSup_induction' with
      | mem m q hq =>
        obtain ⟨q, hq, rfl⟩ := hq
        rw [Derivation.coeFn_coe, lieModuleDerivation_pderiv,
          TauCeti.LieModule.lie_eval]
        exact add_mem (hD m (hWL y q hq)) (hD _ hq)
      | zero => simp
      | add q r _ _ hq hr => rw [map_add]; exact add_mem hq hr
    · induction hq using Submodule.iSup_induction' with
      | mem m q hq =>
        obtain ⟨q, hq, rfl⟩ := hq
        exact restrictAffine_pderiv_eq_zero hV hWL hWV m hq
      | zero => simp
      | add q r _ _ hq hr => rw [map_add, hq, hr, add_zero]

/-- **Invariant polynomial functions are determined on a transversal affine subspace.** Let `L` act
on a vector space `M`, possibly infinite-dimensional, over a field of characteristic zero, and let
`e + V` be an affine subspace of `M` with `⁅L, e + v⁆ + V = M` for every `v ∈ V`. Then an
invariant polynomial function on `M` is determined by its restriction to `e + V`. -/
theorem restrictAffine_injOn_lieInvariants {e : M} {V : Submodule K M}
    (hV : ∀ v ∈ V, ∀ u : M, ∃ y : L, u - ⁅y, e + v⁆ ∈ V) :
    Set.InjOn (restrictAffine e V) (lieInvariants K L (Dual K M)) := by
  intro p hp q hq hpq
  rw [← sub_eq_zero]
  have hr := mem_lieInvariants.1 (sub_mem hp hq)
  have hr0 : restrictAffine e V (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  generalize p - q = r at hr hr0
  -- All iterated derivatives of `r` vanish on `e + V`, in particular at `e`.
  have hiter (u : M) (n : ℕ) :
      lift (Dual.eval K M e) ((pderiv (Dual.eval K M u))^[n] r) = 0 := by
    rw [← algebraMapInv_restrictAffine e V, restrictAffine_iterate_pderiv_eq_zero hV u n
      (W := K ∙ r) (fun y s hs ↦ ?_) (fun s hs ↦ ?_) (Submodule.mem_span_singleton_self r),
      map_zero]
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      simp [hr y]
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      simp [hr0]
  -- Taylor's formula at `e`.
  refine eq_of_forall_lift_eval_eq fun u ↦ ?_
  obtain ⟨n, hn⟩ := exists_iterate_pderiv_eq_zero (Dual.eval K M (u - e)) r
  let : Algebra ℚ K := DivisionRing.toRatAlgebra
  have h := lift_translation (Dual.eval K M e) (Dual.eval K M (u - e)) r
  have hT := translation_apply_eq_sum (Dual.eval K M (u - e)) 1 hn
  rw [one_smul] at hT
  rw [hT, map_sum, Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hiter, smul_zero]] at h
  rw [map_zero]
  convert h.symm using 2
  ext φ
  simp

end TauCeti.SymmetricAlgebra
