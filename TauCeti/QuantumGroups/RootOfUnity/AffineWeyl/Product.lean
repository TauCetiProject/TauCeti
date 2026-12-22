/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Pairing
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Product
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing

/-!
# The level-`ℓ` affine Weyl group as a product over the simple factors

Let `P` be a finite reduced crystallographic root pairing over a field `K` of characteristic zero,
with weights `M`, a symmetrizer `d` and a level `ℓ > 0`. Its roots need not span `M`. The **simple
factors** of `P` (`RootPairing.simpleFactor`) are the root systems of the irreducible components of
`P`, on the spans of their roots and coroots. This file proves that the level-`ℓ` affine Weyl group
`W_ℓ` of `P`, the affine Weyl group of `RootPairing.levelPairing`, is the product of the level-`ℓ`
affine Weyl groups of the simple factors, for the restrictions of `d`
(`RootPairing.levelAffineWeylGroupEquiv`).

A weight `x` has a projection to the root span of each simple factor `C`, along the other simple
factors and the weights `X^W` on which every coroot vanishes (`RootPairing.simpleFactorProj`); it is
the element on which the coroots of `C` take the same values. An element `w` of `W_ℓ` acts on the
projections through its components, both for the affine action and for the dot action
(`RootPairing.levelAffineWeylGroupEquiv_apply_simpleFactorProj`,
`RootPairing.dotAction_levelAffineWeylGroupEquiv_apply_simpleFactorProj`).

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 and §2.
-/

public section

open Function Set TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) [P.IsCrystallographic]

/-! ### The simple factors -/

/-- The irreducible components of a root pairing over a field, as those of the root system on the
spans of the roots and coroots. -/
abbrev SimpleFactor : Type _ := (P.restrictScalars K).Component

/-- The **root system of a simple factor** `C` of a root pairing over a field: the roots and coroots
of `C`, on their spans. -/
noncomputable def simpleFactor (C : P.SimpleFactor) :
    RootPairing C.supp K ((P.restrictScalars K).componentSpace C)
      ((P.restrictScalars K).corootComponentSpace C) :=
  (P.restrictScalars K).componentPairing C

variable (C : P.SimpleFactor)

@[simp]
theorem coe_simpleFactor_root (i : C.supp) :
    (((P.simpleFactor C).root i : P.rootSpan K) : M) = P.root i :=
  have := IsValuedIn.trans P K ℤ
  (congrArg Subtype.val ((P.restrictScalars K).coe_componentPairing_root C i)).trans
    (P.restrictScalars_coe_root K i)

@[simp]
theorem coe_simpleFactor_coroot (i : C.supp) :
    (((P.simpleFactor C).coroot i : P.corootSpan K) : N) = P.coroot i :=
  have := IsValuedIn.trans P K ℤ
  (congrArg Subtype.val ((P.restrictScalars K).coe_componentPairing_coroot C i)).trans
    (P.restrictScalars_coe_coroot K i)

@[simp]
theorem simpleFactor_pairing (i j : C.supp) :
    (P.simpleFactor C).pairing i j = P.pairing i j :=
  have := IsValuedIn.trans P K ℤ
  ((P.restrictScalars K).componentPairing_pairing C i j).trans (P.restrictScalars_pairing K i j)

instance isRootSystem_simpleFactor : (P.simpleFactor C).IsRootSystem :=
  inferInstanceAs ((P.restrictScalars K).componentPairing C).IsRootSystem

instance isIrreducible_simpleFactor : (P.simpleFactor C).IsIrreducible :=
  inferInstanceAs ((P.restrictScalars K).componentPairing C).IsIrreducible

instance isCrystallographic_simpleFactor : (P.simpleFactor C).IsCrystallographic where
  exists_value i j := by
    rw [simpleFactor_pairing]
    exact IsValuedIn.exists_value (P := P) (S := ℤ) (i : ι) j

instance isReduced_simpleFactor [P.IsReduced] : (P.simpleFactor C).IsReduced where
  eq_or_eq_neg i j hij := by
    have h : ¬ LinearIndependent K ![P.root i, P.root j] := fun h ↦ hij <| by
      refine LinearIndependent.of_comp
        ((P.rootSpan K).subtype ∘ₗ ((P.restrictScalars K).componentSpace C).subtype) ?_
      convert h using 1
      ext k
      fin_cases k
      · exact P.coe_simpleFactor_root C i
      · exact P.coe_simpleFactor_root C j
    refine (IsReduced.eq_or_eq_neg (P := P) i j h).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact Subtype.ext (Subtype.ext (by simpa using h))
    · exact Subtype.ext (Subtype.ext (by simpa using h))

@[simp]
theorem simpleFactor_pairingIn (i j : C.supp) :
    (P.simpleFactor C).pairingIn ℤ i j = P.pairingIn ℤ i j := by
  have h : ((P.simpleFactor C).pairingIn ℤ i j : K) = P.pairingIn ℤ i j := by
    rw [← eq_intCast (algebraMap ℤ K), ← eq_intCast (algebraMap ℤ K), algebraMap_pairingIn,
      algebraMap_pairingIn, simpleFactor_pairing]
  exact_mod_cast h

/-- A symmetrizer of a root pairing restricts to a symmetrizer of each simple factor. -/
theorem IsSymmetrizer.simpleFactor {P : RootPairing ι K M N} [P.IsCrystallographic] {d : ι → ℕ}
    (hd : P.IsSymmetrizer d) (C : P.SimpleFactor) :
    (P.simpleFactor C).IsSymmetrizer fun i ↦ d i where
  pos i := hd.pos i
  mul_pairingIn i j := by simpa using hd.mul_pairingIn i j

/-! ### The projection to a simple factor -/

/-- The **projection of a weight to a simple factor** `C`, along the other simple factors and the
weights on which every coroot vanishes. -/
noncomputable def simpleFactorProj : M →ₗ[K] (P.restrictScalars K).componentSpace C :=
  (P.restrictScalars K).componentProj C ∘ₗ P.rootSpanProj

/-- The projection of a root of `C`. -/
theorem simpleFactorProj_root (i : C.supp) :
    P.simpleFactorProj C (P.root i) = (P.simpleFactor C).root i := by
  rw [simpleFactorProj, LinearMap.comp_apply, rootSpanProj_root]
  exact (componentProj_apply_of_mem (root_mem_componentSpace_of_mem_supp i.property)).trans
    (Subtype.ext ((P.restrictScalars K).coe_componentPairing_root C i).symm)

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
    (P.simpleFactor C).coroot' i (P.simpleFactorProj C x) = P.coroot' i x := by
  have h : ((P.simpleFactor C).coroot' i ∘ₗ P.simpleFactorProj C) = P.coroot' i := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp
      (P.isCompl_rootSpan_corootKer.sup_eq_top.symm ▸ Submodule.mem_top (x := x))
    rw [map_add, map_add, LinearMap.comp_apply, LinearMap.comp_apply,
      P.simpleFactorProj_of_mem_corootKer C hz, map_zero, mem_corootKer.mp hz i]
    congr 1
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [root_coroot'_eq_pairing]
      by_cases hj : j ∈ C.supp
      · rw [P.simpleFactorProj_root C ⟨j, hj⟩, root_coroot'_eq_pairing, simpleFactor_pairing]
      · have ho := isOrthogonal_of_componentOf_ne (P := P.restrictScalars K) (i := j) (j := i)
          fun h ↦ hj (h.trans i.property)
        have := IsValuedIn.trans P K ℤ
        rw [P.simpleFactorProj_root_of_notMem C hj, map_zero, ← P.restrictScalars_pairing K, ho.1,
          map_zero]
    | zero => simp
    | add y y' _ _ hy hy' => rw [map_add, map_add, map_add, hy, hy']
    | smul c y _ hy => rw [map_smul, map_smul, map_smul, hy]
  exact LinearMap.congr_fun h x

theorem simpleFactorProj_surjective : Surjective (P.simpleFactorProj C) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← IsRootSystem.span_root_eq_top (P := P.simpleFactor C), Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨P.root i, P.simpleFactorProj_root C i⟩

/-! ### The affine Weyl group -/

variable [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) [NeZero ℓ]

/-- The level-`ℓ` pairing splits into the level-`ℓ` pairings of the simple factors. -/
noncomputable def levelCorootSplitting :
    (P.levelPairing hd ℓ).CorootSplitting (fun C : P.SimpleFactor ↦ C.supp)
      fun C ↦ (P.simpleFactor C).levelPairing (hd.simpleFactor C) ℓ where
  proj := P.simpleFactorProj
  proj_surjective := P.simpleFactorProj_surjective
  existsUnique_mem i := ⟨(P.restrictScalars K).componentOf i, rfl, fun _ h ↦ h.symm⟩
  root'_proj C i x := by
    rw [root'_levelPairing, root'_levelPairing, coroot'_simpleFactorProj,
      rootLevel_def, rootLevel_def]
  proj_coroot C i := by
    rw [levelPairing_coroot, levelPairing_coroot, map_smul, simpleFactorProj_root,
      rootLevel_def, rootLevel_def]
  proj_coroot_of_notMem C i hi := by
    rw [levelPairing_coroot, map_smul, P.simpleFactorProj_root_of_notMem C hi, smul_zero]

@[simp]
theorem levelCorootSplitting_proj :
    (P.levelCorootSplitting hd ℓ).proj C = P.simpleFactorProj C := (rfl)

/-- **The level-`ℓ` affine Weyl group is the product of the level-`ℓ` affine Weyl groups of the
simple factors.** -/
noncomputable def levelAffineWeylGroupEquiv : (P.levelPairing hd ℓ).affineWeylGroup ≃*
    ∀ C, ((P.simpleFactor C).levelPairing (hd.simpleFactor C) ℓ).affineWeylGroup :=
  have := HasUniqueDiv.of_isTorsionFree K M
  (P.levelCorootSplitting hd ℓ).affineWeylGroupEquiv

/-- **The projection to a simple factor intertwines an element of `W_ℓ` with its component.** -/
theorem levelAffineWeylGroupEquiv_apply_simpleFactorProj
    (w : (P.levelPairing hd ℓ).affineWeylGroup) (x : M) :
    (P.levelAffineWeylGroupEquiv hd ℓ w C).val (P.simpleFactorProj C x) =
      P.simpleFactorProj C (w.val x) :=
  have := HasUniqueDiv.of_isTorsionFree K M
  (P.levelCorootSplitting hd ℓ).affineWeylGroupEquiv_apply_proj w C x

/-- **The projection to a simple factor intertwines the dot actions**: `(w ⬝ x)_C = w_C ⬝ x_C`,
for the dot actions with respect to `ρ` and to its projection. -/
theorem dotAction_levelAffineWeylGroupEquiv_apply_simpleFactorProj (ρ : M)
    (w : (P.levelPairing hd ℓ).affineWeylGroup) (x : M) :
    AffineEquiv.dotAction (P.simpleFactorProj C ρ) (P.levelAffineWeylGroupEquiv hd ℓ w C).val
        (P.simpleFactorProj C x) =
      P.simpleFactorProj C (AffineEquiv.dotAction ρ w.val x) :=
  have := HasUniqueDiv.of_isTorsionFree K M
  (P.levelCorootSplitting hd ℓ).dotAction_affineWeylGroupEquiv_apply_proj ρ w C x

end RootPairing
