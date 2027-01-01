/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- For users of this file: `Module.free_of_finite_type_torsion_free'`, which makes `T_ℓ E` free.
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# The Tate module of an elliptic curve

The torsion levels of an elliptic curve are finite.  Consequently the inverse-limit topology on
its Tate module is compact, Hausdorff, and totally disconnected.  Hausdorffness and total
disconnectedness hold for every `TauCeti.TateModule`; this file supplies the elliptic-curve input
needed for compactness.

For every prime `ℓ`, the Tate module `T_ℓ E` is a finitely generated free `ℤ_ℓ`-module, over any
field. Over a separably closed field in which `ℓ` is invertible, the level `E[ℓ ^ n]` has
`(ℓ ^ n) ^ 2` elements, so `T_ℓ E` has rank `2`
(Silverman III.7.1).  This is the module on which the `ℓ`-adic Galois representation and the
`ℓ`-adic Weil pairing of an elliptic curve live.

## Main results

* `WeierstrassCurve.finite_tateModule`: over any field, `T_ℓ E` is a finitely generated
  `ℤ_ℓ`-module, and hence free.

Over a separably closed field in which `ℓ` is invertible:

* `WeierstrassCurve.natCard_tateModuleLevel`: `E[ℓ ^ n]` has `(ℓ ^ n) ^ 2` elements.
* `WeierstrassCurve.tateModule_proj_surjective`: every point of `E[ℓ ^ n]` is a component of a
  point of `T_ℓ E`.
* `WeierstrassCurve.nonempty_linearEquiv_tateModule`: `T_ℓ E ≃ ℤ_ℓ²`.
* `WeierstrassCurve.finrank_tateModule`: `T_ℓ E` has rank `2`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.7.
-/

public section

noncomputable section

open TauCeti

namespace WeierstrassCurve

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

open scoped Classical in
/-- The Tate module of an elliptic curve at a nonzero natural number is compact.  It is a closed
subgroup of the product of the finite torsion groups `E[p^n]`. -/
noncomputable instance instCompactSpaceTateModule (p : ℕ) [NeZero p] :
    CompactSpace (TateModule p W.toAffine.Point) := by
  let _ (n : ℕ) : Finite (TateModuleLevel p W.toAffine.Point n) :=
    W.finite_torsionBy (by exact_mod_cast pow_ne_zero n (NeZero.ne p))
  infer_instance

/-- The Tate module `T_ℓ E` of an elliptic curve over any field is a finitely generated
`ℤ_ℓ`-module, for every prime `ℓ`, including the characteristic of the field. As it is torsion-free,
it is then a free module, by the instance `Module.free_of_finite_type_torsion_free'`. -/
instance finite_tateModule [DecidableEq K] (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.Finite ℤ_[ℓ] (TateModule ℓ W.toAffine.Point) := by
  let 𝔪 := IsLocalRing.maximalIdeal ℤ_[ℓ]
  let P : Submodule ℤ_[ℓ] (TateModule ℓ W.toAffine.Point) := 𝔪 • ⊤
  -- The reduction of `T_ℓ E` modulo `ℓ` embeds into the finite group `E[ℓ]`.
  have hker : P.toAddSubgroup = (TateModule.proj 1).ker := by
    ext x
    rw [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_ker,
      ← TateModule.mem_maximalIdeal_pow_smul_top_iff, pow_one]
  have : Finite (TateModuleLevel ℓ W.toAffine.Point 1) :=
    W.finite_torsionBy (by exact_mod_cast pow_ne_zero 1 (Fact.out : ℓ.Prime).ne_zero)
  have : Finite (TateModule ℓ W.toAffine.Point ⧸ P) := .of_injective _
    (P.quotientAddSubgroupEquiv.symm.trans (QuotientAddGroup.quotientAddEquivOfEq hker)).injective
  have : IsHausdorff 𝔪 (TateModule ℓ W.toAffine.Point) := ⟨fun x hx ↦ TateModule.ext fun n ↦ by
    rw [map_zero, ← TateModule.mem_maximalIdeal_pow_smul_top_iff, ← SModEq.zero]
    exact hx n⟩
  exact .of_finite_quotient_smul_top 𝔪 _

section IsSepClosed

variable [IsSepClosed K] {ℓ : ℕ}

/-- Over a separably closed field in which `ℓ` is invertible, the `ℓ ^ n`-torsion of an elliptic
curve has `(ℓ ^ n) ^ 2` elements. -/
theorem natCard_tateModuleLevel [DecidableEq K] (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Nat.card (TateModuleLevel ℓ W.toAffine.Point n) = (ℓ ^ n) ^ 2 := by
  have h := W.natCard_torsionBy (n := ((ℓ ^ n : ℕ) : ℤ)) (by simpa using pow_ne_zero n hℓ)
  rwa [Int.natAbs_natCast] at h

/-- Over a separably closed field in which `ℓ` is invertible, every point of `E[ℓ ^ n]` is the
`n`-th component of a point of the Tate module `T_ℓ E`. -/
theorem tateModule_proj_surjective [DecidableEq K] (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Function.Surjective (TateModule.proj (p := ℓ) (A := W.toAffine.Point) n) :=
  TateModule.proj_surjective (TateModule.tateModuleTransition_surjective_of_natCard
    (by rintro rfl; exact hℓ Nat.cast_zero) (W.natCard_tateModuleLevel hℓ)) n

variable [Fact ℓ.Prime]

/-- **The Tate module `T_ℓ E` is free of rank `2` over `ℤ_ℓ`**, over a separably closed field in
which the prime `ℓ` is invertible. The isomorphism is noncanonical, so the result asserts its
existence. -/
theorem nonempty_linearEquiv_tateModule [DecidableEq K] (hℓ : (ℓ : K) ≠ 0) :
    Nonempty (TateModule ℓ W.toAffine.Point ≃ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ])) :=
  TateModule.nonempty_linearEquiv_of_natCard (W.natCard_tateModuleLevel hℓ)

/-- The Tate module `T_ℓ E` has rank `2` over `ℤ_ℓ`, over a separably closed field in which the
prime `ℓ` is invertible. -/
theorem finrank_tateModule [DecidableEq K] (hℓ : (ℓ : K) ≠ 0) :
    Module.finrank ℤ_[ℓ] (TateModule ℓ W.toAffine.Point) = 2 :=
  TateModule.finrank_eq_of_natCard (W.natCard_tateModuleLevel hℓ)

end IsSepClosed

end WeierstrassCurve

end
