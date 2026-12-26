/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Basic
public import TauCeti.LinearAlgebra.RootSystem.Component.Base
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Positive

/-!
# The simple factors of a root pairing over a field

Let `P` be a finite root pairing over a field `K` of characteristic zero, with weights `M`. It need
not be crystallographic, and its roots need not span `M`. The **simple factors** of `P`
(`RootPairing.simpleFactorPairing`) are the root systems of the irreducible components of `P`, on
the spans of their roots and coroots. A base of `P` cuts out a base of each simple factor
(`RootPairing.Base.simpleFactorBase`).

A weight `x` has a projection to the root span of each simple factor `C`, along the other simple
factors and the weights on which every coroot vanishes (`RootPairing.simpleFactorProj`); it is the
only element of that span on which the coroots of `C` take the same values as on `x`
(`RootPairing.simpleFactorProj_eq_iff`).

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2.
-/

public section

open Function Set

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N)

/-! ### The simple factors -/

/-- The irreducible components of a root pairing over a field, as those of the root system on the
spans of the roots and coroots. -/
abbrev SimpleFactor : Type _ := (P.restrictScalars' K).Component

/-- The **root system of a simple factor** `C` of a root pairing over a field: the roots and coroots
of `C`, on their spans. -/
noncomputable def simpleFactorPairing (C : P.SimpleFactor) :
    RootPairing C.supp K ((P.restrictScalars' K).componentSpace C)
      ((P.restrictScalars' K).corootComponentSpace C) :=
  (P.restrictScalars' K).componentPairing C

variable (C : P.SimpleFactor)

theorem simpleFactorPairing_def :
    P.simpleFactorPairing C = (P.restrictScalars' K).componentPairing C := (rfl)

@[simp]
theorem simpleFactorPairing_toLinearMap_apply (x : (P.restrictScalars' K).componentSpace C)
    (y : (P.restrictScalars' K).corootComponentSpace C) :
    (P.simpleFactorPairing C).toLinearMap x y =
      P.toLinearMap (x : P.rootSpan K) (y : P.corootSpan K) :=
  ((P.restrictScalars' K).componentPairing_toLinearMap_apply C x y).trans
    (P.restrictScalars_toLinearMap_apply_apply K x y)

@[simp]
theorem coe_simpleFactorPairing_root (i : C.supp) :
    (((P.simpleFactorPairing C).root i : P.rootSpan K) : M) = P.root i :=
  (congrArg Subtype.val ((P.restrictScalars' K).coe_componentPairing_root C i)).trans
    (P.restrictScalars_coe_root K i)

@[simp]
theorem coe_simpleFactorPairing_coroot (i : C.supp) :
    (((P.simpleFactorPairing C).coroot i : P.corootSpan K) : N) = P.coroot i :=
  (congrArg Subtype.val ((P.restrictScalars' K).coe_componentPairing_coroot C i)).trans
    (P.restrictScalars_coe_coroot K i)

@[simp]
theorem simpleFactorPairing_pairing (i j : C.supp) :
    (P.simpleFactorPairing C).pairing i j = P.pairing i j :=
  ((P.restrictScalars' K).componentPairing_pairing C i j).trans (P.restrictScalars_pairing K i j)

instance isRootSystem_simpleFactorPairing : (P.simpleFactorPairing C).IsRootSystem :=
  inferInstanceAs ((P.restrictScalars' K).componentPairing C).IsRootSystem

instance isIrreducible_simpleFactorPairing : (P.simpleFactorPairing C).IsIrreducible :=
  inferInstanceAs ((P.restrictScalars' K).componentPairing C).IsIrreducible

instance isCrystallographic_simpleFactorPairing [P.IsCrystallographic] :
    (P.simpleFactorPairing C).IsCrystallographic :=
  inferInstanceAs ((P.restrictScalars' K).componentPairing C).IsCrystallographic

instance isReduced_simpleFactorPairing [P.IsReduced] : (P.simpleFactorPairing C).IsReduced :=
  inferInstanceAs ((P.restrictScalars' K).componentPairing C).IsReduced

@[simp]
theorem simpleFactorPairing_pairingIn [P.IsCrystallographic] (i j : C.supp) :
    (P.simpleFactorPairing C).pairingIn ℤ i j = P.pairingIn ℤ i j :=
  ((P.restrictScalars' K).componentPairing_pairingIn C ℤ i j).trans
    (restrictScalars'_pairingIn P K ℤ i j)

/-- A symmetrizer of a root pairing restricts to a symmetrizer of each simple factor. -/
theorem IsSymmetrizer.simpleFactorPairing {P : RootPairing ι K M N} [P.IsCrystallographic]
    {d : ι → ℕ} (hd : P.IsSymmetrizer d) (C : P.SimpleFactor) :
    (P.simpleFactorPairing C).IsSymmetrizer fun i ↦ d i where
  pos i := hd.pos i
  mul_pairingIn i j := by simpa using hd.mul_pairingIn i j

/-- The **base of a simple factor** `C` cut out by a base `b`: its simple roots are the simple roots
of `b` lying in `C`. -/
noncomputable def Base.simpleFactorBase {P : RootPairing ι K M N} [P.IsCrystallographic]
    (b : P.Base) (C : P.SimpleFactor) : (P.simpleFactorPairing C).Base :=
  have := IsValuedIn.trans P K ℤ
  (b.restrictScalars' K).componentBase C

@[simp]
theorem Base.mem_support_simpleFactorBase {P : RootPairing ι K M N} [P.IsCrystallographic]
    (b : P.Base) (C : P.SimpleFactor) {i : C.supp} :
    i ∈ (b.simpleFactorBase C).support ↔ (i : ι) ∈ b.support := by
  have := IsValuedIn.trans P K ℤ
  exact ((b.restrictScalars' K).mem_support_componentBase C).trans
    (by rw [Base.support_restrictScalars'])

/-- A root of `C` is positive for the base of the simple factor exactly when it is positive for
`b`. -/
@[simp]
theorem Base.isPos_simpleFactorBase_iff {P : RootPairing ι K M N} [P.IsCrystallographic]
    (b : P.Base) (C : P.SimpleFactor) (i : C.supp) :
    (b.simpleFactorBase C).IsPos i ↔ b.IsPos i :=
  have := IsValuedIn.trans P K ℤ
  ((b.restrictScalars' K).isPos_componentBase_iff C i).trans (b.isPos_restrictScalars'_iff K i)

/-! ### The projection to a simple factor -/

/-- The **projection of a weight to a simple factor** `C`, along the other simple factors and the
weights on which every coroot vanishes. -/
noncomputable def simpleFactorProj : M →ₗ[K] (P.restrictScalars' K).componentSpace C :=
  (P.restrictScalars' K).componentProj C ∘ₗ P.rootSpanProj

theorem simpleFactorProj_def :
    P.simpleFactorProj C = (P.restrictScalars' K).componentProj C ∘ₗ P.rootSpanProj := (rfl)

/-- The projection fixes the vectors in the span of the roots of `C`. -/
@[simp]
theorem simpleFactorProj_coe (x : (P.restrictScalars' K).componentSpace C) :
    P.simpleFactorProj C ((x : P.rootSpan K) : M) = x := by
  rw [simpleFactorProj, LinearMap.comp_apply, rootSpanProj_coe]
  exact componentProj_apply_of_mem x.property

/-- The projection of a root of `C`. -/
@[simp]
theorem simpleFactorProj_root (i : C.supp) :
    P.simpleFactorProj C (P.root i) = (P.simpleFactorPairing C).root i := by
  rw [simpleFactorProj, LinearMap.comp_apply, rootSpanProj_root]
  exact (componentProj_apply_of_mem (root_mem_componentSpace_of_mem_supp i.property)).trans
    (Subtype.ext ((P.restrictScalars' K).coe_componentPairing_root C i).symm)

/-- The projection of a root of another simple factor vanishes. -/
theorem simpleFactorProj_root_of_notMem {i : ι} (hi : i ∉ C.supp) :
    P.simpleFactorProj C (P.root i) = 0 := by
  rw [simpleFactorProj, LinearMap.comp_apply, rootSpanProj_root]
  exact componentProj_root_of_ne hi

/-- The projection vanishes on the weights on which every coroot vanishes. -/
theorem simpleFactorProj_of_mem_corootKer {x : M} (hx : x ∈ P.corootKer) :
    P.simpleFactorProj C x = 0 := by
  rw [simpleFactorProj, LinearMap.comp_apply, P.rootSpanProj_eq_zero_iff.mpr hx, map_zero]

/-- **The coroots of `C` take the same values on a weight and on its projection.** -/
theorem coroot'_simpleFactorProj (i : C.supp) (x : M) :
    (P.simpleFactorPairing C).coroot' i (P.simpleFactorProj C x) = P.coroot' i x := by
  have := Fintype.ofFinite P.SimpleFactor
  have hC (z : (P.restrictScalars' K).componentSpace C) :
      (P.simpleFactorPairing C).coroot' i z = (P.restrictScalars' K).coroot' i z := by
    simp only [coroot', LinearMap.flip_apply, simpleFactorPairing_def,
      componentPairing_toLinearMap_apply, coe_componentPairing_coroot]
  calc
    _ = (P.restrictScalars' K).coroot' i
          ((P.restrictScalars' K).componentProj C (P.rootSpanProj x)) := hC _
    -- `αᵢ^∨` vanishes on the components of `x` in the other simple factors
    _ = (P.restrictScalars' K).coroot' i (P.rootSpanProj x) := by
      conv_rhs => rw [← (P.restrictScalars' K).sum_componentProj (P.rootSpanProj x), map_sum]
      symm
      refine Finset.sum_eq_single C (fun D _ hD ↦ ?_) fun h ↦ (h (Finset.mem_univ C)).elim
      exact coroot'_eq_zero_of_mem_componentSpace (fun h ↦ hD (h.symm.trans i.property))
        (Subtype.property _)
    _ = P.coroot' i (P.rootSpanProj x : M) := algebraMap_coroot'_restrictScalars' P K i _
    _ = P.coroot' i x := P.toLinearMap_coe_rootSpanProj_coroot i x

/-- **The projection of a weight to a simple factor is determined by its coroot values**: it is the
only vector in the span of the roots of `C` on which the coroots of `C` take the same values as on
the weight. -/
theorem simpleFactorProj_eq_iff {x : M} {y : (P.restrictScalars' K).componentSpace C} :
    P.simpleFactorProj C x = y ↔
      ∀ i : C.supp, (P.simpleFactorPairing C).coroot' i y = P.coroot' i x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl i
    exact P.coroot'_simpleFactorProj C i x
  · refine sub_eq_zero.mp
      ((P.simpleFactorPairing C).eq_zero_iff_forall_coroot'_eq_zero.mpr fun i ↦ ?_)
    rw [map_sub, coroot'_simpleFactorProj, h, sub_self]

theorem simpleFactorProj_surjective : Surjective (P.simpleFactorProj C) :=
  fun x ↦ ⟨x, P.simpleFactorProj_coe C x⟩

end RootPairing
