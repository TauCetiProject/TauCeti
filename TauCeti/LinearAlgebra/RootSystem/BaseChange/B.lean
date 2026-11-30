/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Datum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import TauCeti.LinearAlgebra.RootSystem.BaseChange.CartanType
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NonSimplyLaced

/-!
# Entrywise base change of the simply connected root datum of type `Bₙ`

This file extends `typeBSimplyConnectedRootDatum n` and `typeBSimplyConnectedBase n` entrywise to
an arbitrary characteristic-zero field `K` via `TauCeti.rootPairingBaseChange`, producing the
reduced crystallographic root system `typeBBaseChangeRootSystem K n` on `Fin n → K`, its Bourbaki
base `typeBBaseChangeBase K n` of Cartan type `B n`, simple-coroot evaluation rules, and the
change of coordinates `typeBFundamentalCoordEquiv` between orthogonal-basis and fundamental-weight
coordinates.

## References
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate II.
-/

public section

namespace TauCeti.DynkinType

variable (K : Type*) [Field K] [CharZero K]

/-- Entrywise base-changed root system of type `Bₙ` on `Fin n → K`. -/
def typeBBaseChangeRootSystem (n : ℕ) :
    RootPairing (Fin (2 * n ^ 2)) K (Fin n → K) (Fin n → K) :=
  rootPairingBaseChange K (typeBSimplyConnectedRootDatum n)
    (fun x y ↦ toLinearMap_typeBSimplyConnectedRootDatum x y)

/-- The Bourbaki-numbered base of `typeBBaseChangeRootSystem K n`. -/
def typeBBaseChangeBase (n : ℕ) : (typeBBaseChangeRootSystem K n).Base :=
  rootPairingBaseChangeBase K (typeBSimplyConnectedRootDatum n)
    (fun x y ↦ toLinearMap_typeBSimplyConnectedRootDatum x y) (typeBSimplyConnectedBase n)

/-- `typeBBaseChangeRootSystem K n` is crystallographic. -/
instance instIsCrystallographicTypeBBaseChangeRootSystem (n : ℕ) :
    (typeBBaseChangeRootSystem K n).IsCrystallographic :=
  isCrystallographic_rootPairingBaseChange ..

/-- `typeBBaseChangeRootSystem K n` is reduced. -/
instance instIsReducedTypeBBaseChangeRootSystem (n : ℕ) :
    (typeBBaseChangeRootSystem K n).IsReduced := isReduced_rootPairingBaseChange K _ _

/-- Over a characteristic-zero field, the roots and coroots of `typeBBaseChangeRootSystem K n`
span `Fin n → K`. -/
instance instIsRootSystemTypeBBaseChangeRootSystem (n : ℕ) :
    (typeBBaseChangeRootSystem K n).IsRootSystem :=
  have hcor : (typeBBaseChangeRootSystem K n).corootSpan K = ⊤ :=
    span_range_coroot_rootPairingBaseChange_eq_top K _ _
      (corootSpan_typeBSimplyConnectedRootDatum_eq_top n)
  { span_root_eq_top := (RootPairing.rootSpan_eq_top_iff _).mpr hcor
    span_coroot_eq_top := hcor }

/-- `typeBBaseChangeBase K n` has Cartan type `B n`. -/
theorem hasCartanType_typeBBaseChangeBase (n : ℕ) :
    HasCartanType (typeBBaseChangeRootSystem K n) (typeBBaseChangeBase K n) (.B n) :=
  (hasCartanType_typeBSimplyConnectedRootDatum n).rootPairingBaseChange K _

/-- The bilinear pairing of `typeBBaseChangeRootSystem K n` is `dotProduct`. -/
@[simp] theorem toLinearMap_typeBBaseChangeRootSystem (n : ℕ) (x y : Fin n → K) :
    (typeBBaseChangeRootSystem K n).toLinearMap x y = x ⬝ᵥ y :=
  toLinearMap_rootPairingBaseChange K (typeBSimplyConnectedRootDatum n) _ x y

/-- Each root of `typeBBaseChangeRootSystem K n` is the entrywise cast of the integral root. -/
@[simp] theorem root_typeBBaseChangeRootSystem (n : ℕ) (i : Fin (2 * n ^ 2)) :
    (typeBBaseChangeRootSystem K n).root i =
      Pi.algebraMap (Fin n) ℤ K ((typeBSimplyConnectedRootDatum n).root i) :=
  root_rootPairingBaseChange K (typeBSimplyConnectedRootDatum n) _ i

/-- Each coroot of `typeBBaseChangeRootSystem K n` is the entrywise cast of the integral coroot. -/
@[simp] theorem coroot_typeBBaseChangeRootSystem (n : ℕ) (i : Fin (2 * n ^ 2)) :
    (typeBBaseChangeRootSystem K n).coroot i =
      Pi.algebraMap (Fin n) ℤ K ((typeBSimplyConnectedRootDatum n).coroot i) :=
  coroot_rootPairingBaseChange K (typeBSimplyConnectedRootDatum n) _ i

/-- An entrywise cast vector is a root of `typeBBaseChangeRootSystem K n` iff the integral vector
is a root of `typeBSimplyConnectedRootDatum n`. -/
theorem piAlgebraMap_mem_range_root_typeBBaseChangeRootSystem_iff (n : ℕ) (x : Fin n → ℤ) :
    Pi.algebraMap (Fin n) ℤ K x ∈ Set.range (typeBBaseChangeRootSystem K n).root ↔
      x ∈ Set.range (typeBSimplyConnectedRootDatum n).root :=
  piAlgebraMap_mem_range_root_rootPairingBaseChange_iff K (typeBSimplyConnectedRootDatum n) _ x

/-- `m ∈ (typeBBaseChangeBase K n).support` iff `(m : ℕ) < n`. -/
@[simp] theorem mem_support_typeBBaseChangeBase_iff (n : ℕ) (m : Fin (2 * n ^ 2)) :
    m ∈ (typeBBaseChangeBase K n).support ↔ (m : ℕ) < n := by
  rw [typeBBaseChangeBase, support_rootPairingBaseChangeBase, mem_typeBSimplyConnectedBase_support]

-- Not `@[simp]`: `RootPairing.coroot'` is an `abbrev`, so `simp` unfolds the LHS via
-- `LinearMap.flip_apply`, `coroot_typeBBaseChangeRootSystem`, and
-- `coroot_typeBSimpleIndex` (`simpNF`).
/-- Evaluating the `k`-th simple coroot of `typeBBaseChangeRootSystem K n` on `y` gives `y k`. -/
theorem coroot'_typeBBaseChangeRootSystem_simpleIndex (n : ℕ) (k : Fin n) (y : Fin n → K) :
    (typeBBaseChangeRootSystem K n).coroot' (typeBSimpleIndex n k) y = y k := by
  simp [RootPairing.coroot']

private def typeBFundamentalCoordMap (n : ℕ) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun y k := if h : (k : ℕ) + 1 < n then y k - y ⟨(k : ℕ) + 1, h⟩ else 2 * y k
  map_add' _ _ := funext fun _ ↦ by simp; split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by simp; split_ifs <;> ring

private lemma typeBFundamentalCoordMap_injective :
    ∀ n, Function.Injective (typeBFundamentalCoordMap K n)
  | 0 => fun _ _ _ ↦ Subsingleton.elim _ _
  | m + 1 => (injective_iff_map_eq_zero _).mpr fun y hy ↦ funext <| Fin.reverseInduction
      (by have h := congrFun hy (Fin.last m)
          dsimp [typeBFundamentalCoordMap] at h
          rw [dite_eq_right (by simp)] at h
          exact (mul_eq_zero.mp h).resolve_left two_ne_zero)
      fun k ih ↦ by
        have h := congrFun hy k.castSucc
        dsimp [typeBFundamentalCoordMap] at h
        rw [dite_eq_left (by simp)] at h
        exact (sub_eq_zero.mp h).trans ih

/-- Linear equivalence on `Fin n → K` converting orthogonal-basis coordinates `y` to
fundamental-weight coordinates `(y k - y (k + 1))` for `k + 1 < n` and `2 * y (n - 1)` at
the short simple root. -/
noncomputable def typeBFundamentalCoordEquiv (n : ℕ) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofBijective (typeBFundamentalCoordMap K n)
    ⟨typeBFundamentalCoordMap_injective K n,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
        (typeBFundamentalCoordMap_injective K n)⟩

/-- Coordinate formula for `typeBFundamentalCoordEquiv K n`. -/
@[simp] theorem typeBFundamentalCoordEquiv_apply (n : ℕ) (y : Fin n → K) (k : Fin n) :
    typeBFundamentalCoordEquiv K n y k =
      if h : (k : ℕ) + 1 < n then y k - y ⟨(k : ℕ) + 1, h⟩ else 2 * y k := (rfl)

end TauCeti.DynkinType
