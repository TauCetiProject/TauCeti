/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.FrobeniusSemisimplification.Operations

/-!
# Checks for the Frobenius semisimplification

* The unramified parameter of a unipotent automorphism, such as `r(Φ) = [[1, 1], [0, 1]]`, `N = 0`,
  has the trivial parameter `r = 1`, `N = 0` as its Frobenius semisimplification.
* `Sp(n)` is fixed, and keeps its nonzero monodromy for `n ≥ 2`.
* The direct sum of `Sp(2)` and the unramified parameter of a unipotent `A ≠ 1` is not isomorphic to
  its Frobenius semisimplification `Sp(2) ⊕ 1`. The latter has nonzero monodromy, so it is not
  isomorphic to a parameter with `N = 0`, such as the ordinary semisimplification. The full
  parameter, its Frobenius semisimplification and its ordinary semisimplification are distinct.
-/

public section

namespace TauCeti.WeilDeligneParameter.FrobeniusSemisimplificationChecks

open LinearMap.GeneralLinearGroup

variable {E W V : Type*} [Field E] [CharZero E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {deg : W →* Multiplicative ℤ} {q : ℕ} (hdeg : Continuous deg)

/-- The Frobenius semisimplification of the unramified parameter of a unipotent automorphism is
trivial. -/
example {A : LinearMap.GeneralLinearGroup E V} (hA : IsUnipotent A)
    (h : ((unramified q hdeg A).r '' (deg.ker : Set W)).Finite) (w : W) :
    ((unramified q hdeg A).frobeniusSemisimplification h).r w = 1 ∧
      ((unramified q hdeg A).frobeniusSemisimplification h).N = 0 := by
  rw [frobeniusSemisimplification_unramified, semisimplePart_eq_one_of_isUnipotent hA]
  simp

/-- `Sp(n)` keeps its nonzero monodromy. -/
example {n : ℕ} (hn : 2 ≤ n) (hq : (q : E) ≠ 0)
    (h : ((special (W := W) q n hdeg hq).r '' (deg.ker : Set W)).Finite) :
    ((special q n hdeg hq).frobeniusSemisimplification h).N ≠ 0 := by
  rw [frobeniusSemisimplification_special]
  exact special_N_ne_zero hdeg hq hn

variable {A : LinearMap.GeneralLinearGroup E V} (hq : (q : E) ≠ 0)
  (h : (((special (W := W) q 2 hdeg hq).prod (unramified q hdeg A)).r ''
    (deg.ker : Set W)).Finite)

/-- The Frobenius semisimplification of `Sp(2)` plus an unramified unipotent block is not isomorphic
to the parameter itself. -/
example (hA : IsUnipotent A) (hA₁ : A ≠ 1) {w : W} (hw : (deg w).toAdd ≠ 0) :
    IsEmpty (Iso ((special q 2 hdeg hq).prod (unramified q hdeg A))
      (((special q 2 hdeg hq).prod (unramified q hdeg A)).frobeniusSemisimplification h)) := by
  refine ⟨fun f ↦ ?_⟩
  have hss := f.isFrobeniusSemisimple_iff.2
    (isFrobeniusSemisimple_frobeniusSemisimplification _ h)
  exact not_isFrobeniusSemisimple_unramified_of_isUnipotent_of_ne_one hdeg hA hA₁
    (Int.cast_ne_zero.2 hw)
    ((Hom.inr _ _).isFrobeniusSemisimple_of_injective (fun x y hxy ↦ by simpa using hxy) hss)

/-- The Frobenius semisimplification of `Sp(2)` plus an unramified block is not isomorphic to a
parameter with zero monodromy, such as the ordinary semisimplification. -/
example {V' : Type*} [AddCommGroup V'] [Module E V'] (D : WeilDeligneParameter E W V' deg q)
    (hD : D.N = 0) :
    IsEmpty (Iso (((special q 2 hdeg hq).prod
      (unramified q hdeg A)).frobeniusSemisimplification h) D) := by
  refine ⟨fun f ↦ special_N_ne_zero (W := W) hdeg hq le_rfl (LinearMap.ext fun v ↦ ?_)⟩
  have hf := f.map_N_apply (v, 0)
  rw [hD, LinearMap.zero_apply, EmbeddingLike.map_eq_zero_iff] at hf
  simpa using congrArg Prod.fst hf

end TauCeti.WeilDeligneParameter.FrobeniusSemisimplificationChecks
