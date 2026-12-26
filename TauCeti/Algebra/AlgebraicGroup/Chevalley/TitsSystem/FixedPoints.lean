/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.TitsSystem.Split
public import TauCeti.GroupTheory.TitsSystem.FixedPoints.Split
import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# The split Tits system on the fixed points of a field endomorphism on a Chevalley datum

Let `D` be a Chevalley datum, `K` a field and `σ` a ring endomorphism of `K`. The induced
endomorphism `F = D.extendedElementaryMap σ` of the extended elementary subgroup
`E = D.extendedElementarySubgroup K` preserves the subgroups `B = D.borelSubgroup K`,
`N = D.weylSubgroup K` and `U = D.positivePoints K` of the split Tits system
`D.splitTitsSystem K`, fixes the pinned representatives `w_α(1)` of the simple reflections, and
fixes the root elements `x_α(1)`. Since `w_α(1)` conjugates `x_α(1)` out of `B`, no simple
reflection normalizes the fixed points `B^F`. With the Bruhat decomposition of the fixed points
(`TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.FixedPoints`), this gives the split Tits system

```text
(B^F, N^F, U^F)
```

on the fixed points `E^F`, by `TauCeti.SplitTitsSystem.fixedPoints`. Its Weyl group and its simple
reflections are those of `D.titsSystem K`, under the identification of Weyl groups induced by the
inclusion of `E^F` in `E`, so it is irreducible. A fixed representative `n₀` of the longest
Weyl element satisfies `U ∩ n₀ B n₀⁻¹ = 1`, so `U^F` meets the intersection of the conjugates of
`B^F` in `E^F` trivially, and `U^F` contains `x_α(1) ≠ 1`. These are three of the hypotheses of
the simplicity criterion `TauCeti.SplitTitsSystem.isSimpleGroup_derivedCentralQuotient`. The
criterion has two more, which this file does not prove: that the normal closure of `U^F` in `E^F`
is the derived subgroup `[E^F, E^F]`, and that this derived subgroup is perfect.

The Tits system lives on the fixed points `E^F` of the extended elementary subgroup, for an
arbitrary endomorphism `σ` of an arbitrary field: no perfectness, finiteness or surjectivity
hypothesis is used. When `σ` is a power of the Frobenius endomorphism of a field of positive
characteristic, `F` is the restriction to `E` of the Frobenius endomorphism
`TauCeti.DynkinType.ChevalleyDatum.frobenius` of `D.points K`, the untwisted case of a Steinberg
endomorphism. This file does not identify `E^F` with the group of fixed points of the Steinberg
endomorphism, so it does not give a Tits system on that group.

## Main declarations

The declarations are in the namespace `TauCeti.DynkinType.ChevalleyDatum`.

* `exists_mk_eq_and_extendedElementaryMap_eq_and_conj_notMem_subgroupB`: no simple reflection
  normalizes the fixed points of the Borel subgroup.
* `fixedPointsSplitTitsSystem`: the split Tits system on the fixed points.
* `fixedPointsSplitTitsSystemWeylGroupMulEquiv`, `fixedPointsSplitTitsSystem_simple` and
  `fixedPointsSplitTitsSystem_bruhatCell`: its Weyl group and its simple reflections are those of
  `D.titsSystem K`, and its Bruhat cells are the fixed points of the Bruhat cells of
  `D.titsSystem K`.
* `isIrreducible_fixedPointsSplitTitsSystem`,
  `normalCore_fixedPointsSplitTitsSystem_subgroupB_inf_subgroupU_eq_bot` and
  `fixedPointsSplitTitsSystem_subgroupU_ne_bot`: its Weyl group is irreducible, `U^F` meets the
  intersection of the conjugates of `B^F` trivially, and `U^F` is nontrivial.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11, Theorem 33.
* R. W. Carter, *Simple Groups of Lie Type*, §§8.4 and 13.5.
-/

public section

open DoubleCoset RootPairing

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable {K : Type v} [Field K] (σ : K →+* K)

/-! ### The fixed root elements -/

/-- The root element `x_α(1)` of a simple root, as a point of the extended elementary subgroup
fixed by every endomorphism induced by an endomorphism of the field. -/
private noncomputable def simpleRootElement (i : Fin t.rank) : D.extendedElementarySubgroup K :=
  ⟨D.rootSubgroupPoints (t.simpleIndex ht i) K (Multiplicative.ofAdd 1),
    D.positivePoints_le_extendedElementarySubgroup K
      (D.rootSubgroupPoints_mem_positivePoints K (simpleIndex_mem_posRoots i) _)⟩

private theorem simpleRootElement_mem_subgroupOf (i : Fin t.rank) :
    D.simpleRootElement i ∈
      (D.positivePoints K).subgroupOf (D.extendedElementarySubgroup K) :=
  Subgroup.mem_subgroupOf.mpr
    (D.rootSubgroupPoints_mem_positivePoints K (simpleIndex_mem_posRoots i) _)

private theorem extendedElementaryMap_simpleRootElement (i : Fin t.rank) :
    D.extendedElementaryMap σ (D.simpleRootElement i) = D.simpleRootElement i := by
  apply Subtype.ext
  rw [coe_extendedElementaryMap, simpleRootElement, D.map_rootSubgroupPoints, toAdd_ofAdd,
    map_one]

/-- **No simple reflection normalizes the fixed points of the Borel subgroup.** Every simple
reflection of the Tits system of a Chevalley datum has a representative fixed by the endomorphism
induced by an endomorphism of the field that conjugates a fixed point of the Borel subgroup,
the root element `x_α(1)`, out of the Borel subgroup. -/
theorem exists_mk_eq_and_extendedElementaryMap_eq_and_conj_notMem_subgroupB
    {s : (D.titsSystem K).WeylGroup} (hs : s ∈ (D.titsSystem K).simple) :
    ∃ n : (D.titsSystem K).subgroupN, QuotientGroup.mk n = s ∧
      D.extendedElementaryMap σ n = n ∧
      ∃ b ∈ (D.titsSystem K).subgroupB ⊓ fixedSubgroup (D.extendedElementaryMap σ),
        (n : D.extendedElementarySubgroup K) * b * (n : D.extendedElementarySubgroup K)⁻¹ ∉
          (D.titsSystem K).subgroupB := by
  rw [titsSystem_simple] at hs
  obtain ⟨i, rfl⟩ := hs
  refine ⟨D.titsSimpleRep K i, (D.titsSimpleReflection_def K i).symm,
    D.extendedElementaryMap_titsSimpleRep σ i, D.simpleRootElement i, ⟨?_, ?_⟩, ?_⟩
  · rw [titsSystem_subgroupB]
    exact Subgroup.subgroupOf_mono _ (D.positivePoints_le_borelSubgroup K)
      (D.simpleRootElement_mem_subgroupOf i)
  · exact mem_fixedSubgroup.mpr (D.extendedElementaryMap_simpleRootElement σ i)
  · rw [titsSystem_subgroupB, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, coe_titsSimpleRep, simpleRootElement,
      D.weylElement_conj_rootSubgroupPoints_simpleIndex_mem_borelSubgroup_iff]
    exact D.rootSubgroupPoints_ofAdd_one_ne_one K (t.simpleIndex ht i)

/-! ### The hypotheses on the split Tits system

`TauCeti.SplitTitsSystem.fixedPoints` takes its hypotheses on the underlying Tits system of
`D.splitTitsSystem K`, which is `D.titsSystem K`. Three of them mention the endomorphism of the
Weyl group induced by `D.extendedElementaryMap σ`, which depends on proofs that `B` and `N` are
preserved. These are therefore stated for all such proofs, so that the underlying Tits system can
be rewritten to `D.titsSystem K`, where each hypothesis is a public fact. -/

/-- The endomorphism induced by an endomorphism of the field maps the subgroup `B` of the split
Tits system into itself. -/
private theorem extendedElementaryMap_mem_splitTitsSystem_subgroupB :
    ∀ b ∈ (D.splitTitsSystem K).subgroupB,
      D.extendedElementaryMap σ b ∈ (D.splitTitsSystem K).subgroupB := by
  rw [splitTitsSystem_toTitsSystem]
  exact fun _ ↦ D.extendedElementaryMap_mem_subgroupB σ

/-- The endomorphism induced by an endomorphism of the field maps the subgroup `N` of the split
Tits system into itself. -/
private theorem extendedElementaryMap_mem_splitTitsSystem_subgroupN :
    ∀ n ∈ (D.splitTitsSystem K).subgroupN,
      D.extendedElementaryMap σ n ∈ (D.splitTitsSystem K).subgroupN := by
  rw [splitTitsSystem_toTitsSystem]
  exact fun _ ↦ D.extendedElementaryMap_mem_subgroupN σ

/-- The endomorphism induced by an endomorphism of the field maps the subgroup `U` of the split
Tits system into itself. -/
private theorem extendedElementaryMap_mem_splitTitsSystem_subgroupU :
    ∀ u ∈ (D.splitTitsSystem K).subgroupU,
      D.extendedElementaryMap σ u ∈ (D.splitTitsSystem K).subgroupU := by
  rw [splitTitsSystem_subgroupU]
  intro u hu
  rw [Subgroup.mem_subgroupOf, coe_extendedElementaryMap]
  exact D.map_positivePoints_le σ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mp hu))

section Hypotheses

variable
  (hB : ∀ b ∈ (D.splitTitsSystem K).subgroupB,
    D.extendedElementaryMap σ b ∈ (D.splitTitsSystem K).subgroupB)
  (hN : ∀ n ∈ (D.splitTitsSystem K).subgroupN,
    D.extendedElementaryMap σ n ∈ (D.splitTitsSystem K).subgroupN)

/-- Every Weyl element of the split Tits system has a fixed representative whose double coset for
the fixed points of `B` contains the fixed points of its cell. -/
private theorem splitTitsSystem_exists_mk_eq_and_bruhatCell_inter_fixedSubgroup_subset :
    ∀ w ∈ fixedSubgroup ((D.splitTitsSystem K).weylMap (D.splitTitsSystem K).toTitsSystem
        (D.extendedElementaryMap σ) hB hN),
      ∃ n : (D.splitTitsSystem K).subgroupN, QuotientGroup.mk n = w ∧
        D.extendedElementaryMap σ n = n ∧
        (D.splitTitsSystem K).bruhatCell w ∩
            (fixedSubgroup (D.extendedElementaryMap σ) : Set (D.extendedElementarySubgroup K)) ⊆
          doubleCoset (n : D.extendedElementarySubgroup K)
            ((D.splitTitsSystem K).subgroupB ⊓ fixedSubgroup (D.extendedElementaryMap σ) :
              Subgroup (D.extendedElementarySubgroup K))
            ((D.splitTitsSystem K).subgroupB ⊓ fixedSubgroup (D.extendedElementaryMap σ) :
              Subgroup (D.extendedElementarySubgroup K)) := by
  revert hB hN
  rw [splitTitsSystem_toTitsSystem]
  exact fun _ _ w _ ↦
    D.exists_mk_eq_and_extendedElementaryMap_eq_and_bruhatCell_inter_fixedSubgroup_subset σ w

/-- The simple reflections of the split Tits system generate the group of fixed Weyl elements. -/
private theorem closure_splitTitsSystem_simple_eq_fixedSubgroup_weylMap :
    Subgroup.closure (D.splitTitsSystem K).simple =
      fixedSubgroup ((D.splitTitsSystem K).weylMap (D.splitTitsSystem K).toTitsSystem
        (D.extendedElementaryMap σ) hB hN) := by
  revert hB hN
  rw [splitTitsSystem_toTitsSystem]
  exact fun _ _ ↦ D.closure_titsSystem_simple_eq_fixedSubgroup_weylMap σ

/-- Every simple reflection of the split Tits system is the only nontrivial element of a parabolic
subgroup of the Weyl group. -/
private theorem splitTitsSystem_exists_mem_closure_and_forall_eq_one_or_eq :
    ∀ r ∈ (D.splitTitsSystem K).simple, ∃ J : Set (D.splitTitsSystem K).simple,
      r ∈ Subgroup.closure (Subtype.val '' J) ∧
        ∀ v ∈ Subgroup.closure (Subtype.val '' J),
          (D.splitTitsSystem K).weylMap (D.splitTitsSystem K).toTitsSystem
            (D.extendedElementaryMap σ) hB hN v = v → v = 1 ∨ v = r :=
  fun _ hr ↦ ((D.splitTitsSystem K).exists_mem_closure_and_forall_eq_one_or_eq hr).imp
    fun _ h ↦ ⟨h.1, fun v hv _ ↦ h.2 v hv⟩

/-- No simple reflection of the split Tits system normalizes the fixed points of `B`. -/
private theorem splitTitsSystem_exists_mk_eq_and_conj_notMem_subgroupB :
    ∀ r ∈ (D.splitTitsSystem K).simple, ∃ n : (D.splitTitsSystem K).subgroupN,
      QuotientGroup.mk n = r ∧ D.extendedElementaryMap σ n = n ∧
        ∃ b ∈ (D.splitTitsSystem K).subgroupB ⊓ fixedSubgroup (D.extendedElementaryMap σ),
          (n : D.extendedElementarySubgroup K) * b * (n : D.extendedElementarySubgroup K)⁻¹ ∉
            (D.splitTitsSystem K).subgroupB := by
  rw [splitTitsSystem_toTitsSystem]
  exact fun _ hr ↦ D.exists_mk_eq_and_extendedElementaryMap_eq_and_conj_notMem_subgroupB σ hr

end Hypotheses

/-! ### The split Tits system on the fixed points -/

/-- **The split Tits system on the fixed points of a field endomorphism.** For an endomorphism
`σ` of a field `K`, the fixed points of `B(K)`, `N(K)` and `U(K)` under the endomorphism of
`D.extendedElementarySubgroup K` induced by `σ` form a split Tits system on its group of fixed
points, with the simple reflections of `D.titsSystem K`. -/
noncomputable def fixedPointsSplitTitsSystem :
    SplitTitsSystem (fixedSubgroup (D.extendedElementaryMap σ)) :=
  (D.splitTitsSystem K).fixedPoints (D.extendedElementaryMap σ)
    (D.extendedElementaryMap_mem_splitTitsSystem_subgroupB σ)
    (D.extendedElementaryMap_mem_splitTitsSystem_subgroupN σ)
    (D.extendedElementaryMap_mem_splitTitsSystem_subgroupU σ)
    (D.splitTitsSystem K).simple
    (D.splitTitsSystem_exists_mk_eq_and_bruhatCell_inter_fixedSubgroup_subset σ _ _)
    (D.closure_splitTitsSystem_simple_eq_fixedSubgroup_weylMap σ _ _)
    (D.splitTitsSystem_exists_mem_closure_and_forall_eq_one_or_eq σ _ _)
    (D.splitTitsSystem_exists_mk_eq_and_conj_notMem_subgroupB σ)

/-- The subgroup `B` of the split Tits system on the fixed points consists of the fixed points of
the Borel subgroup. -/
@[simp]
theorem fixedPointsSplitTitsSystem_subgroupB :
    (D.fixedPointsSplitTitsSystem σ).subgroupB =
      (D.titsSystem K).subgroupB.subgroupOf (fixedSubgroup (D.extendedElementaryMap σ)) := by
  rw [fixedPointsSplitTitsSystem, SplitTitsSystem.fixedPoints_toTitsSystem,
    TitsSystem.fixedPoints_subgroupB, splitTitsSystem_toTitsSystem]

/-- The subgroup `N` of the split Tits system on the fixed points consists of the fixed points of
the subgroup `N` of the Tits system. -/
@[simp]
theorem fixedPointsSplitTitsSystem_subgroupN :
    (D.fixedPointsSplitTitsSystem σ).subgroupN =
      (D.titsSystem K).subgroupN.subgroupOf (fixedSubgroup (D.extendedElementaryMap σ)) := by
  rw [fixedPointsSplitTitsSystem, SplitTitsSystem.fixedPoints_toTitsSystem,
    TitsSystem.fixedPoints_subgroupN, splitTitsSystem_toTitsSystem]

/-- The subgroup `U` of the split Tits system on the fixed points consists of the fixed points of
the positive subgroup `U(K)`. -/
@[simp]
theorem fixedPointsSplitTitsSystem_subgroupU :
    (D.fixedPointsSplitTitsSystem σ).subgroupU =
      (D.splitTitsSystem K).subgroupU.subgroupOf (fixedSubgroup (D.extendedElementaryMap σ)) := by
  rw [fixedPointsSplitTitsSystem, SplitTitsSystem.fixedPoints_subgroupU]

/-! ### The Weyl group, the simple reflections and the Bruhat cells -/

/-- The inclusion of the fixed points maps the subgroup `B` of the split Tits system on the fixed
points into the Borel subgroup. -/
private theorem subtype_mem_titsSystem_subgroupB
    {b : fixedSubgroup (D.extendedElementaryMap σ)}
    (hb : b ∈ (D.fixedPointsSplitTitsSystem σ).subgroupB) :
    (fixedSubgroup (D.extendedElementaryMap σ)).subtype b ∈ (D.titsSystem K).subgroupB := by
  rwa [fixedPointsSplitTitsSystem_subgroupB, Subgroup.mem_subgroupOf,
    ← Subgroup.subtype_apply] at hb

/-- The inclusion of the fixed points maps the subgroup `N` of the split Tits system on the fixed
points into the subgroup `N` of the Tits system. -/
private theorem subtype_mem_titsSystem_subgroupN
    {n : fixedSubgroup (D.extendedElementaryMap σ)}
    (hn : n ∈ (D.fixedPointsSplitTitsSystem σ).subgroupN) :
    (fixedSubgroup (D.extendedElementaryMap σ)).subtype n ∈ (D.titsSystem K).subgroupN := by
  rwa [fixedPointsSplitTitsSystem_subgroupN, Subgroup.mem_subgroupOf,
    ← Subgroup.subtype_apply] at hn

/-- The homomorphism of Weyl groups induced by the inclusion of the fixed points is bijective:
an element of `N^F` whose image lies in `B` lies in `B^F`, and every Weyl element has a fixed
representative. -/
private theorem bijective_weylMap_subtype :
    Function.Bijective ((D.fixedPointsSplitTitsSystem σ).weylMap (D.titsSystem K)
      (fixedSubgroup (D.extendedElementaryMap σ)).subtype
      (fun _ ↦ D.subtype_mem_titsSystem_subgroupB σ)
      (fun _ ↦ D.subtype_mem_titsSystem_subgroupN σ)) := by
  refine ⟨TitsSystem.weylMap_injective _ _ _ _ _ fun n _ hn ↦ ?_, fun w ↦ ?_⟩
  · rwa [fixedPointsSplitTitsSystem_subgroupB, Subgroup.mem_subgroupOf,
      ← Subgroup.subtype_apply]
  · obtain ⟨n, rfl, hn⟩ := D.exists_mk_eq_and_extendedElementaryMap_eq σ w
    have hmem : (⟨n, hn⟩ : fixedSubgroup (D.extendedElementaryMap σ)) ∈
        (D.fixedPointsSplitTitsSystem σ).subgroupN := by
      rw [fixedPointsSplitTitsSystem_subgroupN, Subgroup.mem_subgroupOf]
      exact n.property
    exact ⟨QuotientGroup.mk ⟨⟨n, hn⟩, hmem⟩, (TitsSystem.weylMap_mk ..).trans
      (congrArg QuotientGroup.mk (Subtype.ext (Subgroup.subtype_apply _)))⟩

/-- **The Weyl group of the split Tits system on the fixed points of a field endomorphism** is the
Weyl group of `D.titsSystem K`: the class of a fixed element of `N(K)` in `N^F / (B^F ∩ N^F)`
corresponds to its class in `N(K) / (B(K) ∩ N(K))`. -/
noncomputable def fixedPointsSplitTitsSystemWeylGroupMulEquiv :
    (D.fixedPointsSplitTitsSystem σ).WeylGroup ≃* (D.titsSystem K).WeylGroup :=
  MulEquiv.ofBijective _ (D.bijective_weylMap_subtype σ)

/-- The identification of the Weyl group of the fixed points with the Weyl group of
`D.titsSystem K` is the homomorphism of Weyl groups induced by the inclusion of the fixed
points. -/
private theorem fixedPointsSplitTitsSystemWeylGroupMulEquiv_apply
    (w : (D.fixedPointsSplitTitsSystem σ).WeylGroup) :
    D.fixedPointsSplitTitsSystemWeylGroupMulEquiv σ w =
      (D.fixedPointsSplitTitsSystem σ).weylMap (D.titsSystem K)
        (fixedSubgroup (D.extendedElementaryMap σ)).subtype
        (fun _ ↦ D.subtype_mem_titsSystem_subgroupB σ)
        (fun _ ↦ D.subtype_mem_titsSystem_subgroupN σ) w :=
  MulEquiv.ofBijective_apply ..

/-- The identification of the Weyl group of the fixed points with the Weyl group of
`D.titsSystem K` sends the class of a fixed element of `N(K)` to its class in the Weyl group. -/
@[simp]
theorem fixedPointsSplitTitsSystemWeylGroupMulEquiv_mk
    (n : (D.fixedPointsSplitTitsSystem σ).subgroupN) :
    D.fixedPointsSplitTitsSystemWeylGroupMulEquiv σ (QuotientGroup.mk n) =
      QuotientGroup.mk (⟨((n : fixedSubgroup (D.extendedElementaryMap σ)) :
          D.extendedElementarySubgroup K), by
        simpa only [fixedPointsSplitTitsSystem_subgroupN, Subgroup.mem_subgroupOf] using
          n.property⟩ : (D.titsSystem K).subgroupN) := by
  rw [fixedPointsSplitTitsSystemWeylGroupMulEquiv_apply, TitsSystem.weylMap_mk]
  simp only [Subgroup.subtype_apply]

/-- The underlying Tits system of the split Tits system on the fixed points is the Tits system on
the fixed points of `D.titsSystem K` whose simple reflections are those of `D.titsSystem K`. -/
private theorem fixedPointsSplitTitsSystem_toTitsSystem :
    (D.fixedPointsSplitTitsSystem σ).toTitsSystem =
      (D.titsSystem K).fixedPoints (D.extendedElementaryMap σ)
        (fun _ ↦ D.extendedElementaryMap_mem_subgroupB σ)
        (fun _ ↦ D.extendedElementaryMap_mem_subgroupN σ) (D.titsSystem K).simple
        (fun w _ ↦
          D.exists_mk_eq_and_extendedElementaryMap_eq_and_bruhatCell_inter_fixedSubgroup_subset σ w)
        (D.closure_titsSystem_simple_eq_fixedSubgroup_weylMap σ)
        (fun _ hr ↦ ((D.titsSystem K).exists_mem_closure_and_forall_eq_one_or_eq hr).imp
          fun _ h ↦ ⟨h.1, fun v hv _ ↦ h.2 v hv⟩)
        (fun _ hr ↦
          D.exists_mk_eq_and_extendedElementaryMap_eq_and_conj_notMem_subgroupB σ hr) := by
  -- The Tits system is a variable, so that `(D.splitTitsSystem K).toTitsSystem` can be replaced
  -- by `D.titsSystem K` together with the hypotheses about it.
  have key : ∀ (T : TitsSystem (D.extendedElementarySubgroup K)) (_ : T = D.titsSystem K)
      hB hN hcell hR hpar hconj hB' hN' hcell' hR' hpar' hconj',
      T.fixedPoints (D.extendedElementaryMap σ) hB hN T.simple hcell hR hpar hconj =
        (D.titsSystem K).fixedPoints (D.extendedElementaryMap σ) hB' hN' (D.titsSystem K).simple
          hcell' hR' hpar' hconj' := by
    rintro _ rfl
    intros
    rfl
  rw [fixedPointsSplitTitsSystem, SplitTitsSystem.fixedPoints_toTitsSystem]
  exact key _ (D.splitTitsSystem_toTitsSystem K) ..

/-- The simple reflections of the split Tits system on the fixed points of a field endomorphism
are those of `D.titsSystem K`, under the identification of the Weyl groups. -/
@[simp]
theorem fixedPointsSplitTitsSystem_simple :
    (D.fixedPointsSplitTitsSystem σ).simple =
      D.fixedPointsSplitTitsSystemWeylGroupMulEquiv σ ⁻¹' (D.titsSystem K).simple := by
  -- Stated for all proofs that the inclusion preserves `B` and `N`, the claim can be rewritten
  -- along `fixedPointsSplitTitsSystem_toTitsSystem`.
  suffices h : ∀ hB hN, (D.fixedPointsSplitTitsSystem σ).simple =
      (D.fixedPointsSplitTitsSystem σ).weylMap (D.titsSystem K)
        (fixedSubgroup (D.extendedElementaryMap σ)).subtype hB hN ⁻¹' (D.titsSystem K).simple by
    ext w
    rw [Set.mem_preimage, fixedPointsSplitTitsSystemWeylGroupMulEquiv_apply]
    exact Set.ext_iff.mp (h _ _) w
  rw [D.fixedPointsSplitTitsSystem_toTitsSystem σ]
  intro hB hN
  ext w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  simp only [TitsSystem.fixedPoints_simple, Set.mem_preimage,
    TitsSystem.coe_fixedPointsWeylGroupMulEquiv_mk, TitsSystem.weylMap_mk, Subgroup.subtype_apply]

/-- The Bruhat cells of the split Tits system on the fixed points of a field endomorphism are the
fixed points of the Bruhat cells of `D.titsSystem K`. -/
@[simp]
theorem fixedPointsSplitTitsSystem_bruhatCell (w : (D.fixedPointsSplitTitsSystem σ).WeylGroup) :
    (D.fixedPointsSplitTitsSystem σ).bruhatCell w =
      (fixedSubgroup (D.extendedElementaryMap σ)).subtype ⁻¹'
        (D.titsSystem K).bruhatCell (D.fixedPointsSplitTitsSystemWeylGroupMulEquiv σ w) := by
  -- As for the simple reflections, the claim is stated for all proofs that the inclusion
  -- preserves `B` and `N`.
  suffices h : ∀ hB hN (w : (D.fixedPointsSplitTitsSystem σ).WeylGroup),
      (D.fixedPointsSplitTitsSystem σ).bruhatCell w =
        (fixedSubgroup (D.extendedElementaryMap σ)).subtype ⁻¹' (D.titsSystem K).bruhatCell
          ((D.fixedPointsSplitTitsSystem σ).weylMap (D.titsSystem K)
            (fixedSubgroup (D.extendedElementaryMap σ)).subtype hB hN w) by
    rw [fixedPointsSplitTitsSystemWeylGroupMulEquiv_apply]
    exact h _ _ w
  rw [D.fixedPointsSplitTitsSystem_toTitsSystem σ]
  intro hB hN w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  simp only [TitsSystem.fixedPoints_bruhatCell, TitsSystem.coe_fixedPointsWeylGroupMulEquiv_mk,
    TitsSystem.weylMap_mk, Subgroup.subtype_apply]

/-- **The Weyl group of the split Tits system on the fixed points of a field endomorphism is
irreducible**: it is the Weyl group of the Chevalley datum, with the same simple reflections. -/
theorem isIrreducible_fixedPointsSplitTitsSystem :
    (D.fixedPointsSplitTitsSystem σ).IsIrreducible := by
  rw [fixedPointsSplitTitsSystem, SplitTitsSystem.fixedPoints_toTitsSystem,
    TitsSystem.isIrreducible_fixedPoints_simple_iff, splitTitsSystem_toTitsSystem]
  exact D.isIrreducible_titsSystem K

/-- **The fixed points of `U(K)` meet the intersection of the conjugates of the fixed points of
`B(K)` in `E^F` trivially.** -/
theorem normalCore_fixedPointsSplitTitsSystem_subgroupB_inf_subgroupU_eq_bot :
    (D.fixedPointsSplitTitsSystem σ).subgroupB.normalCore ⊓
      (D.fixedPointsSplitTitsSystem σ).subgroupU = ⊥ := by
  have := isReduced_simplyConnectedRootDatum t ht
  -- A fixed representative `n₀` of the longest Weyl element satisfies
  -- `B(K) ∩ n₀ B(K) n₀⁻¹ = T(K)`, and the torus meets `U(K)` trivially.
  obtain ⟨n, hn, hFn⟩ := D.exists_mk_eq_and_extendedElementaryMap_eq σ
    ((D.titsWeylGroupMulEquiv K).symm
      (longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)))
  have hw : D.weylProjection K (D.titsSubgroupNMulEquiv K n) =
      longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) := by
    rw [← titsWeylGroupMulEquiv_mk, hn, MulEquiv.apply_symm_apply]
  rw [fixedPointsSplitTitsSystem]
  refine SplitTitsSystem.normalCore_fixedPoints_subgroupB_inf_subgroupU_eq_bot (hn := hFn)
    (hdisj := Subgroup.disjoint_def.mpr fun {x} hxU hx ↦ ?_) ..
  rw [splitTitsSystem_subgroupU, Subgroup.mem_subgroupOf] at hxU
  rw [splitTitsSystem_toTitsSystem, titsSystem_subgroupB] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  -- The point lies in `B ∩ n₀ B n₀⁻¹`, which is the torus, and in `U`.
  have hmem : ((MulAut.conj (n : D.extendedElementarySubgroup K)).toMonoidHom b : D.points K) ∈
      D.positivePoints K ⊓ (D.torusPoints K).range := by
    refine ⟨hxU, (D.borelSubgroup_inf_map_borelSubgroup_conj_eq_range_torusPoints K
      (D.titsSubgroupNMulEquiv K n) (hw ▸ inversions_longestElement _ _)).le
        ⟨D.positivePoints_le_borelSubgroup K hxU, b, Subgroup.mem_subgroupOf.mp hb, ?_⟩⟩
    simp [MulAut.conj_apply]
  rw [D.positivePoints_inf_range_torusPoints_eq_bot K, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

/-- The subgroup `U` of the split Tits system on the fixed points of a field endomorphism is
nontrivial: it contains the root elements `x_α(1)`. -/
theorem fixedPointsSplitTitsSystem_subgroupU_ne_bot :
    (D.fixedPointsSplitTitsSystem σ).subgroupU ≠ ⊥ := by
  rw [fixedPointsSplitTitsSystem_subgroupU, splitTitsSystem_subgroupU]
  intro h
  have hmem : (⟨D.simpleRootElement ⟨0, rank_pos ht⟩,
      D.extendedElementaryMap_simpleRootElement σ _⟩ :
      fixedSubgroup (D.extendedElementaryMap σ)) ∈
        ((D.positivePoints K).subgroupOf (D.extendedElementarySubgroup K)).subgroupOf
          (fixedSubgroup (D.extendedElementaryMap σ)) :=
    Subgroup.mem_subgroupOf.mpr (D.simpleRootElement_mem_subgroupOf _)
  rw [h, Subgroup.mem_bot] at hmem
  exact D.rootSubgroupPoints_ofAdd_one_ne_one K (t.simpleIndex ht ⟨0, rank_pos ht⟩)
    (congrArg (fun x : fixedSubgroup (D.extendedElementaryMap σ) ↦
      ((x : D.extendedElementarySubgroup K) : D.points K)) hmem)

end TauCeti.DynkinType.ChevalleyDatum
