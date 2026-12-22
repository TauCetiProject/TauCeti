/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Cycle
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Realization

/-!
# The summand of an orbit-sum fold belonging to a component cycle

Let `C` be an irreducible component of a root system and `σ` an automorphism. Folding `C` by
its return map gives a summand of the fold by `σ`. The inclusion on weights is the cycle sum
`RootPairing.Equiv.componentCycleMap`, and the inclusion on root indices is
`RootPairing.Equiv.componentCycleIndex`. In characteristic different from two its image consists
of the folded roots with nonzero projection to `C`. This description does not require distinct
orbits to have distinct sums.

Over a field of characteristic zero the corresponding coroots act by first projecting to `C`,
so the Cartan entries are unchanged even though the cycle sum scales the root form. Given both
based realizations, the inclusion identifies the simple roots in the summand and preserves and
reflects membership in the positive integral cone.

We use the distinct sums of J. R. Stembridge, *Folding by automorphisms* (2008), p. 1.
The coroot comparison uses `Module.Dual.eq_of_preReflection_mapsTo` on the full folded root set.
-/

public section

namespace RootPairing

open TauCeti

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem]

namespace Equiv

variable (σ : P.Aut) (C : P.Component)

/-- The embedding of folded root indices from a component's return map into the ambient fold.
It sends the distinct sum in the component to the distinct sum around the whole cycle. -/
noncomputable def componentCycleIndex :
    (P.componentPairing C).foldedIndices (σ.componentReturn C) ↪ P.foldedIndices σ where
  toFun u := ⟨σ.componentCycleSum C (u : P.componentSpace C), by
    obtain ⟨i, hi⟩ := mem_foldedIndices.mp u.prop
    rw [← hi, componentCycleSum_orbitSum]
    exact P.orbitSum_mem_foldedIndices σ i⟩
  inj' u v h := by
    have he := congrArg (fun w : P.foldedIndices σ ↦ P.componentProj C w) h
    exact Subtype.ext <| (componentProj_componentCycleSum (σ := σ) u.val.prop).symm.trans
      (he.trans (componentProj_componentCycleSum (σ := σ) v.val.prop))

@[simp]
theorem coe_componentCycleIndex_apply
    (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    (σ.componentCycleIndex C u : M) = σ.componentCycleSum C (u : P.componentSpace C) :=
  (rfl)

@[simp]
theorem componentCycleIndex_orbitSum (i : C.supp) :
    σ.componentCycleIndex C ⟨_, (P.componentPairing C).orbitSum_mem_foldedIndices _ i⟩ =
      ⟨_, P.orbitSum_mem_foldedIndices σ i⟩ :=
  Subtype.ext (σ.componentCycleSum_orbitSum C i)

end Equiv

namespace OrbitSumRealization

variable {b : P.Base} {σ : P.Aut} {C : P.Component} (F : P.OrbitSumRealization b σ)
  (G : (P.componentPairing C).OrbitSumRealization (b.componentBase C) (σ.componentReturn C))

/-- The cycle sum on the fixed spaces sends each root to the root indexed by its cycle sum. -/
theorem componentCycleMap_root (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    σ.componentCycleMap C (G.pairing.root u) = F.pairing.root (σ.componentCycleIndex C u) :=
  Subtype.ext (by simp)

/-- Projecting a root of the cycle summand recovers the root of the return-map fold. -/
theorem componentCycleProj_root (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    σ.componentCycleProj C (F.pairing.root (σ.componentCycleIndex C u)) = G.pairing.root u := by
  rw [← F.componentCycleMap_root G, Equiv.componentCycleProj_componentCycleMap]

/-- A folded root with nonzero projection to `C` comes from the return-map fold. -/
theorem mem_range_componentCycleIndex_of_ne_zero {v : P.foldedIndices σ}
    (h : σ.componentCycleProj C (F.pairing.root v) ≠ 0) :
    v ∈ Set.range (σ.componentCycleIndex C) := by
  obtain ⟨i, hi⟩ := mem_foldedIndices.mp v.prop
  have hp : P.componentProj C (P.orbitSum σ i) ≠ 0 := by
    rw [hi, ← F.coe_root, ← Equiv.coe_componentCycleProj_apply]
    exact fun he ↦ h (Subtype.ext he)
  obtain ⟨j, hj⟩ := σ.exists_mem_orbitIndices_of_componentProj_ne_zero C hp
  refine ⟨⟨_, (P.componentPairing C).orbitSum_mem_foldedIndices _ j⟩, ?_⟩
  rw [Equiv.componentCycleIndex_orbitSum]
  exact Subtype.ext ((orbitSum_eq_of_mem hj).trans hi)

/-- A folded root belongs to the cycle of `C` precisely when its projection to `C` is nonzero. -/
theorem mem_range_componentCycleIndex_iff [NeZero (2 : K)] (C : P.Component)
    {v : P.foldedIndices σ} :
    v ∈ Set.range (σ.componentCycleIndex C) ↔ σ.componentCycleProj C (F.pairing.root v) ≠ 0 := by
  refine ⟨?_, F.mem_range_componentCycleIndex_of_ne_zero⟩
  rintro ⟨u, rfl⟩ h
  apply F.pairing.ne_zero (σ.componentCycleIndex C u)
  have he := congrArg Subtype.val h
  rw [Equiv.coe_componentCycleProj_apply, coe_root, Equiv.coe_componentCycleIndex_apply,
    Equiv.componentProj_componentCycleSum u.val.prop] at he
  have hu : u.val = 0 := he
  exact Subtype.ext (by simp [hu])

/-- The coroot of a root transported around the cycle acts on the whole fixed space by
projection followed by the corresponding coroot in the return-map fold. -/
theorem coroot'_componentCycleIndex [CharZero K]
    (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    F.pairing.coroot' (σ.componentCycleIndex C u) =
      (G.pairing.coroot' u).comp (σ.componentCycleProj C) := by
  refine Module.Dual.eq_of_preReflection_mapsTo (Set.finite_range F.pairing.root)
    IsRootSystem.span_root_eq_top (F.pairing.coroot_root_two _) (F.pairing.mapsTo_reflection_root _)
    ?_ ?_
  · rw [LinearMap.comp_apply, F.componentCycleProj_root G, root_coroot'_eq_pairing, pairing_same]
  rintro _ ⟨v, rfl⟩
  rw [Module.preReflection_apply, LinearMap.comp_apply]
  by_cases hv : v ∈ Set.range (σ.componentCycleIndex C)
  · obtain ⟨w, rfl⟩ := hv
    refine ⟨σ.componentCycleIndex C (G.pairing.reflectionPerm u w), ?_⟩
    rw [F.componentCycleProj_root G, ← F.componentCycleMap_root G, root_reflectionPerm]
    simp only [reflection_apply, map_sub, map_smul, F.componentCycleMap_root G]
  · have hz := not_ne_iff.mp (mt (F.mem_range_componentCycleIndex_iff C).mpr hv)
    simp [hz]

/-- The root-row, coroot-column integral pairing is preserved on the cycle summand. -/
theorem pairingIn_componentCycleIndex [CharZero K]
    (u v : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    F.pairing.pairingIn ℤ (σ.componentCycleIndex C u) (σ.componentCycleIndex C v) =
      G.pairing.pairingIn ℤ u v := by
  apply (FaithfulSMul.algebraMap_injective ℤ K)
  simp only [algebraMap_pairingIn, ← root_coroot'_eq_pairing, F.coroot'_componentCycleIndex G,
    LinearMap.comp_apply, F.componentCycleProj_root G]

/-! ### Simple roots and their integral cone -/

/-- Simplicity is preserved and reflected on each cycle summand. -/
theorem componentCycleIndex_mem_support_iff
    {u : (P.componentPairing C).foldedIndices (σ.componentReturn C)} :
    σ.componentCycleIndex C u ∈ F.base.support ↔ u ∈ G.base.support := by
  have hsimple : ∀ v ∈ G.base.support, σ.componentCycleIndex C v ∈ F.base.support := by
    intro v hv
    obtain ⟨i, hi, hiv⟩ := G.mem_support_base_iff.mp hv
    refine F.mem_support_base_iff.mpr ⟨i, (b.mem_support_componentBase C).mp hi, ?_⟩
    rw [Equiv.coe_componentCycleIndex_apply, ← hiv, Equiv.componentCycleSum_orbitSum]
  refine ⟨fun h ↦ ?_, hsimple u⟩
  by_contra hu
  -- Otherwise this simple root is spanned by the images of the other simple roots.
  apply F.base.linearIndepOn_root.notMem_span h
  rw [← F.componentCycleMap_root G]
  have hs : G.pairing.root u ∈ Submodule.span K (G.pairing.root '' G.base.support) := by
    rw [Base.span_root_support]
    exact (G.pairing.rootSpanMem K u).prop
  refine Submodule.mapsTo_span (f := σ.componentCycleMap C) ?_ hs
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨_, ⟨hsimple v hv, ?_⟩, (F.componentCycleMap_root G v).symm⟩
  exact fun he ↦ hu ((σ.componentCycleIndex C).injective he ▸ hv)

/-- The simple-root coefficient at an embedded index is unchanged by the cycle sum. -/
theorem toWeightBasis_repr_componentCycleMap
    (x : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap) (i : G.base.support) :
    F.base.toWeightBasis.repr (σ.componentCycleMap C x)
      ⟨_, (F.componentCycleIndex_mem_support_iff G).mpr i.prop⟩ =
        G.base.toWeightBasis.repr x i := by
  classical
  let k : F.base.support := ⟨_, (F.componentCycleIndex_mem_support_iff G).mpr i.prop⟩
  suffices (F.base.toWeightBasis.coord k).comp (σ.componentCycleMap C) =
      G.base.toWeightBasis.coord i from DFunLike.congr_fun this x
  refine G.base.toWeightBasis.ext fun j ↦ ?_
  rw [LinearMap.comp_apply, Base.toWeightBasis_apply, F.componentCycleMap_root G,
    ← F.base.toWeightBasis_apply ⟨_, (F.componentCycleIndex_mem_support_iff G).mpr j.prop⟩,
    ← G.base.toWeightBasis_apply j]
  simp only [k, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Subtype.mk.injEq, (σ.componentCycleIndex C).injective.eq_iff, Subtype.val_inj]

/-- The cycle sum preserves and reflects membership in the natural simple-root monoid.
In particular one need not saturate the monoid or divide coefficients by the cycle length. -/
theorem componentCycleMap_mem_posRootCone_iff
    {x : LinearMap.fixedSubmodule (σ.componentReturn C).weightMap} :
    σ.componentCycleMap C x ∈ posRootCone F.pairing F.base ↔ x ∈ posRootCone G.pairing G.base := by
  rw [posRootCone_def, posRootCone_def]
  constructor
  · intro hx
    rw [← σ.componentCycleProj_componentCycleMap C x]
    refine AddSubmonoid.mem_closure.mp hx
      ((AddSubmonoid.closure _).comap (σ.componentCycleProj C)) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, AddSubmonoid.mem_comap]
    by_cases h : σ.componentCycleProj C (F.pairing.root v) = 0
    · rw [h]; exact zero_mem _
    obtain ⟨u, rfl⟩ := F.mem_range_componentCycleIndex_of_ne_zero h
    rw [F.componentCycleProj_root G]
    exact AddSubmonoid.subset_closure ⟨u, (F.componentCycleIndex_mem_support_iff G).mp hv, rfl⟩
  · intro hx
    refine AddSubmonoid.mem_closure.mp hx
      ((AddSubmonoid.closure _).comap (σ.componentCycleMap C)) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, AddSubmonoid.mem_comap, F.componentCycleMap_root G]
    exact AddSubmonoid.subset_closure ⟨_, (F.componentCycleIndex_mem_support_iff G).mpr hu, rfl⟩

end OrbitSumRealization

end RootPairing
