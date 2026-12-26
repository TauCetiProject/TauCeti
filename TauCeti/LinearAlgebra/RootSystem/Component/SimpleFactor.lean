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
import TauCeti.LinearAlgebra.RootSystem.RootSpan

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
(`RootPairing.simpleFactorProj_eq_iff`). A coweight has a projection to the coroot span of `C`
(`RootPairing.simpleFactorCorootProj`), which is determined in the same way by the values of the
roots of `C` (`RootPairing.simpleFactorCorootProj_eq_iff`). The root span of a simple factor is
orthogonal to the coroot spans of the others (`RootPairing.toLinearMap_eq_zero_of_simpleFactor_ne`).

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

variable {C} in
/-- The projection to `C` vanishes on the root spans of the other simple factors. -/
theorem simpleFactorProj_coe_of_ne {D : P.SimpleFactor} (h : D ≠ C)
    (x : (P.restrictScalars' K).componentSpace D) :
    P.simpleFactorProj C ((x : P.rootSpan K) : M) = 0 := by
  rw [simpleFactorProj, LinearMap.comp_apply, rootSpanProj_coe]
  exact componentProj_apply_of_ne h x.property

/-- **The projections of a weight to the simple factors add up to its projection to the root
span.** -/
theorem sum_coe_simpleFactorProj [Fintype P.SimpleFactor] (x : M) :
    ∑ C, ((P.simpleFactorProj C x : P.rootSpan K) : M) = P.rootSpanProj x := by
  rw [← (P.restrictScalars' K).sum_componentProj (P.rootSpanProj x), Submodule.coe_sum]
  simp only [simpleFactorProj, LinearMap.comp_apply]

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

/-- The pairing of a weight with a coweight in the coroot span of a simple factor depends only on
the projection of the weight to that factor. -/
@[simp]
theorem toLinearMap_simpleFactorProj (x : M)
    (y : (P.restrictScalars' K).corootComponentSpace C) :
    P.toLinearMap (P.simpleFactorProj C x : P.rootSpan K) (y : P.corootSpan K) =
      P.toLinearMap x (y : P.corootSpan K) := by
  rw [← simpleFactorPairing_toLinearMap_apply]
  suffices h : (P.simpleFactorPairing C).toLinearMap (P.simpleFactorProj C x) =
      P.toLinearMap x ∘ₗ (P.corootSpan K).subtype ∘ₗ
        ((P.restrictScalars' K).corootComponentSpace C).subtype from LinearMap.congr_fun h y
  refine LinearMap.ext_on_range (v := (P.simpleFactorPairing C).coroot)
    IsRootSystem.span_coroot_eq_top fun i ↦ ?_
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, coe_simpleFactorPairing_coroot,
    coroot', LinearMap.flip_apply] using P.coroot'_simpleFactorProj C i x

/-- The value of a coroot of `C` on the projection of a weight to `C`, in simp normal form. -/
@[simp]
theorem toLinearMap_simpleFactorProj_coroot (x : M) (i : C.supp) :
    P.toLinearMap (P.simpleFactorProj C x : P.rootSpan K) (P.coroot i) =
      P.toLinearMap x (P.coroot i) := by
  rw [← coe_simpleFactorPairing_coroot, toLinearMap_simpleFactorProj]

variable {C} in
/-- The root span of a simple factor is orthogonal to the coroot spans of the others. -/
theorem toLinearMap_eq_zero_of_simpleFactor_ne {D : P.SimpleFactor} (h : C ≠ D)
    (x : (P.restrictScalars' K).componentSpace C)
    (y : (P.restrictScalars' K).corootComponentSpace D) :
    P.toLinearMap (x : P.rootSpan K) (y : P.corootSpan K) = 0 := by
  rw [← toLinearMap_simpleFactorProj, P.simpleFactorProj_coe_of_ne h, Submodule.coe_zero,
    Submodule.coe_zero, map_zero, LinearMap.zero_apply]

/-! ### The projection of coweights to a simple factor -/

/-- The **projection of a coweight to a simple factor** `C`, along the coroot spans of the other
simple factors and the coweights on which every root vanishes. -/
noncomputable def simpleFactorCorootProj :
    N →ₗ[K] (P.restrictScalars' K).corootComponentSpace C :=
  (P.restrictScalars' K).corootComponentProj C ∘ₗ
    (LinearEquiv.ofEq _ _ (P.rootSpan_flip K)).toLinearMap ∘ₗ P.flip.rootSpanProj

/-- The projection of `y` to `C` is the projection to the component `C` of any `z` in the coroot
span that is equal to the projection of `y` to the coroot span. -/
theorem simpleFactorCorootProj_eq_corootComponentProj {y : N} {z : P.corootSpan K}
    (h : (P.flip.rootSpanProj y : N) = z) :
    P.simpleFactorCorootProj C y = (P.restrictScalars' K).corootComponentProj C z := by
  rw [simpleFactorCorootProj, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  exact congrArg _ (Subtype.ext ((LinearEquiv.coe_ofEq_apply _ _).trans h))

/-- The projection to the coroot span has values in the coroot span. -/
private theorem exists_coe_flip_rootSpanProj_eq (y : N) :
    ∃ z : P.corootSpan K, (P.flip.rootSpanProj y : N) = z :=
  ⟨LinearEquiv.ofEq _ _ (P.rootSpan_flip K) (P.flip.rootSpanProj y), by simp⟩

/-- The projection to the coroot span fixes the coroot span. -/
private theorem coe_flip_rootSpanProj_coe (y : P.corootSpan K) :
    (P.flip.rootSpanProj (y : N) : N) = y :=
  P.flip.coe_rootSpanProj_of_mem ((P.rootSpan_flip K).symm ▸ y.property)

/-- The projection fixes the vectors in the span of the coroots of `C`. -/
@[simp]
theorem simpleFactorCorootProj_coe (y : (P.restrictScalars' K).corootComponentSpace C) :
    P.simpleFactorCorootProj C ((y : P.corootSpan K) : N) = y := by
  rw [P.simpleFactorCorootProj_eq_corootComponentProj C (P.coe_flip_rootSpanProj_coe y)]
  exact corootComponentProj_apply_of_mem _ C y.property

variable {C} in
/-- The projection to `C` vanishes on the coroot spans of the other simple factors. -/
theorem simpleFactorCorootProj_coe_of_ne {D : P.SimpleFactor} (h : D ≠ C)
    (y : (P.restrictScalars' K).corootComponentSpace D) :
    P.simpleFactorCorootProj C ((y : P.corootSpan K) : N) = 0 := by
  rw [P.simpleFactorCorootProj_eq_corootComponentProj C (P.coe_flip_rootSpanProj_coe y)]
  exact corootComponentProj_apply_of_ne _ h y.property

theorem simpleFactorCorootProj_surjective : Surjective (P.simpleFactorCorootProj C) :=
  fun y ↦ ⟨y, P.simpleFactorCorootProj_coe C y⟩

/-- **The projections of a coweight to the simple factors add up to its projection to the coroot
span.** -/
theorem sum_coe_simpleFactorCorootProj [Fintype P.SimpleFactor] (y : N) :
    ∑ C, ((P.simpleFactorCorootProj C y : P.corootSpan K) : N) = P.flip.rootSpanProj y := by
  obtain ⟨z, hz⟩ := P.exists_coe_flip_rootSpanProj_eq y
  simp only [P.simpleFactorCorootProj_eq_corootComponentProj _ hz]
  rw [hz, ← Submodule.coe_sum, sum_corootComponentProj]

/-- The projection of a coroot of `C`. -/
@[simp]
theorem simpleFactorCorootProj_coroot (i : C.supp) :
    P.simpleFactorCorootProj C (P.coroot i) = (P.simpleFactorPairing C).coroot i := by
  rw [← coe_simpleFactorPairing_coroot, simpleFactorCorootProj_coe]

/-- The projection of a coroot of another simple factor vanishes. -/
theorem simpleFactorCorootProj_coroot_of_notMem {i : ι} (hi : i ∉ C.supp) :
    P.simpleFactorCorootProj C (P.coroot i) = 0 := by
  rw [← P.coe_simpleFactorPairing_coroot ((P.restrictScalars' K).componentOf i) ⟨i, rfl⟩]
  exact P.simpleFactorCorootProj_coe_of_ne hi _

/-- The projection vanishes on the coweights on which every root vanishes. -/
theorem simpleFactorCorootProj_of_mem_corootKer {y : N} (hy : y ∈ P.flip.corootKer) :
    P.simpleFactorCorootProj C y = 0 := by
  rw [P.simpleFactorCorootProj_eq_corootComponentProj C (z := 0)
    (by rw [P.flip.rootSpanProj_eq_zero_iff.mpr hy, Submodule.coe_zero, Submodule.coe_zero]),
    map_zero]

/-- The pairing of a coweight with a weight in the root span of a simple factor depends only on
the projection of the coweight to that factor. -/
@[simp]
theorem toLinearMap_simpleFactorCorootProj
    (x : (P.restrictScalars' K).componentSpace C) (y : N) :
    P.toLinearMap (x : P.rootSpan K) (P.simpleFactorCorootProj C y : P.corootSpan K) =
      P.toLinearMap (x : P.rootSpan K) y := by
  obtain ⟨z, hz⟩ := P.exists_coe_flip_rootSpanProj_eq y
  have h : P.toLinearMap (x : P.rootSpan K) (y - P.flip.rootSpanProj y) = 0 :=
    toLinearMap_apply_eq_zero_of_mem_rootSpan (P.flip.sub_coe_rootSpanProj_mem_corootKer y)
      (x : P.rootSpan K).property
  rw [map_sub, sub_eq_zero, hz] at h
  rw [h, ← simpleFactorPairing_toLinearMap_apply,
    P.simpleFactorCorootProj_eq_corootComponentProj C hz, simpleFactorPairing_def,
    componentPairing_toLinearMap_apply, toLinearMap_corootComponentProj]
  exact P.restrictScalars_toLinearMap_apply_apply K _ _

/-- **The roots of `C` take the same values on a coweight and on its projection.** -/
theorem root'_simpleFactorCorootProj (i : C.supp) (y : N) :
    (P.simpleFactorPairing C).root' i (P.simpleFactorCorootProj C y) = P.root' i y := by
  rw [root', simpleFactorPairing_toLinearMap_apply, toLinearMap_simpleFactorCorootProj,
    coe_simpleFactorPairing_root]

/-- The value of a root of `C` on the projection of a coweight to `C`, in simp normal form. -/
@[simp]
theorem toLinearMap_root_simpleFactorCorootProj (i : C.supp) (y : N) :
    P.toLinearMap (P.root i) (P.simpleFactorCorootProj C y : P.corootSpan K) =
      P.root' i y := by
  rw [root', ← coe_simpleFactorPairing_root, toLinearMap_simpleFactorCorootProj]

/-- **The projection of a coweight to a simple factor is determined by its root values**: it is the
only vector in the span of the coroots of `C` on which the roots of `C` take the same values as on
the coweight. -/
theorem simpleFactorCorootProj_eq_iff {y : N}
    {z : (P.restrictScalars' K).corootComponentSpace C} :
    P.simpleFactorCorootProj C y = z ↔
      ∀ i : C.supp, (P.simpleFactorPairing C).root' i z = P.root' i y := by
  refine ⟨fun h i ↦ by rw [← h, root'_simpleFactorCorootProj], fun h ↦ ?_⟩
  obtain ⟨w, hw⟩ := P.exists_coe_flip_rootSpanProj_eq y
  rw [P.simpleFactorCorootProj_eq_corootComponentProj C hw]
  refine corootComponentProj_eq_iff.mpr fun i ↦ ?_
  rw [← root'_corootComponentProj, ← P.simpleFactorCorootProj_eq_corootComponentProj C hw,
    ← simpleFactorPairing_def, root'_simpleFactorCorootProj]
  exact h i

end RootPairing
