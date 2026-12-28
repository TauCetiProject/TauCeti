/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Cycle

import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal

/-!
# The summand of an orbit-sum fold belonging to a component cycle

Let `C` be an irreducible component of a root system and `σ` an automorphism. Folding `C` by
its return map gives a summand of the fold by `σ`. The inclusion on weights is the cycle sum
`RootPairing.Equiv.componentCycleMap`, and the inclusion on root indices is
`RootPairing.Equiv.componentCycleIndex`. A nonzero orbit sum lies in its image exactly when
its projection to `C` is nonzero. In characteristic different from two every root of a realization
is nonzero, so this test applies to all folded roots. Distinct orbits may have the same sum.

Over a field of characteristic zero the corresponding coroots act by first projecting to `C`,
so the Cartan entries are unchanged even though the cycle sum scales the root form. Given both
based realizations, the inclusion identifies the simple roots in the summand and preserves and
reflects membership in the positive integral cone. If the return map of `C` is the identity, the
Cartan entries between the orbit sums of roots of `C` are the original Cartan entries.

We use the distinct sums of J. R. Stembridge, *Folding by automorphisms* (2008), p. 1.
The coroot comparison uses `Module.Dual.eq_of_preReflection_mapsTo` on the full folded root set.
-/

public section

namespace RootPairing

open TauCeti

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem]

namespace OrbitSumRealization

variable {b : P.Base} {σ : P.Aut} {C : P.Component} (F : P.OrbitSumRealization b σ)
  (G : (P.componentPairing C).OrbitSumRealization (b.componentBase C) (σ.componentReturn C))

/-- The cycle sum on the fixed spaces sends each root to the root indexed by its cycle sum. -/
theorem componentCycleMap_root (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    σ.componentCycleMap C (G.pairing.root u) = F.pairing.root (σ.componentCycleIndex C u) := by
  convert σ.componentCycleMap_foldedRootEmb C u using 1
  · exact congrArg (σ.componentCycleMap C) (Subtype.ext (by simp))
  · exact Subtype.ext (by simp)

/-- Projecting a root of the cycle summand recovers the root of the return-map fold. -/
theorem componentCycleProj_root (u : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    σ.componentCycleProj C (F.pairing.root (σ.componentCycleIndex C u)) = G.pairing.root u := by
  convert σ.componentCycleProj_foldedRootEmb C u using 1
  · exact congrArg (σ.componentCycleProj C) (Subtype.ext (by simp))
  · exact Subtype.ext (by simp)

/-- If no orbit sum is zero, a folded root belongs to the cycle of `C` precisely when its projection
to `C` is nonzero. -/
theorem mem_range_componentCycleIndex_iff (h0 : 0 ∉ P.foldedIndices σ) {v : P.foldedIndices σ} :
    v ∈ Set.range (σ.componentCycleIndex C) ↔ σ.componentCycleProj C (F.pairing.root v) ≠ 0 := by
  rw [Ne, ← Submodule.coe_eq_zero, Equiv.coe_componentCycleProj_apply, coe_root]
  exact σ.mem_range_componentCycleIndex_iff fun hv ↦ h0 (hv ▸ v.prop)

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
  · have hz := not_ne_iff.mp
      (mt (F.mem_range_componentCycleIndex_iff F.zero_notMem_foldedIndices).mpr hv)
    simp [hz]

/-- The root-row, coroot-column integral pairing is preserved on the cycle summand. -/
theorem pairingIn_componentCycleIndex [CharZero K]
    (u v : (P.componentPairing C).foldedIndices (σ.componentReturn C)) :
    F.pairing.pairingIn ℤ (σ.componentCycleIndex C u) (σ.componentCycleIndex C v) =
      G.pairing.pairingIn ℤ u v := by
  apply (FaithfulSMul.algebraMap_injective ℤ K)
  simp only [algebraMap_pairingIn, ← root_coroot'_eq_pairing, F.coroot'_componentCycleIndex G,
    LinearMap.comp_apply, F.componentCycleProj_root G]

/-- **Cartan entries in a cycle with trivial return map.** If the return map of `C` is the identity,
the Cartan entry in any realization of the fold between the orbit sums of two roots of `C` is their
Cartan entry in `P`. -/
theorem pairingIn_orbitSum_of_componentReturn_eq_one [CharZero K] [P.IsCrystallographic]
    (h1 : σ.componentReturn C = 1) (i j : C.supp) :
    F.pairing.pairingIn ℤ ⟨_, P.orbitSum_mem_foldedIndices σ i⟩
        ⟨_, P.orbitSum_mem_foldedIndices σ j⟩ = P.pairingIn ℤ i j := by
  -- A member of the orbit of a root of `C` lying in `C` is that root, and the other members lie
  -- in other components, so they are orthogonal to every root of `C`.
  have key {i : C.supp} {k : ι} (hk : k ∈ P.orbitIndices σ i) {l : C.supp}
      (hkl : P.componentOf k = P.componentOf l) : k = i :=
    Equiv.orbitSum_injOn_of_componentReturn_eq_one h1
      ((C.mem_supp_iff k).mpr (hkl.trans ((C.mem_supp_iff l).mp l.prop))) i.prop
      (orbitSum_eq_of_mem hk)
  have hj : (P.orbitIndices σ j : Set ι).Pairwise P.IsOrthogonal :=
    P.pairwise_isOrthogonal_orbitIndices_of_pairing_eq_zero σ fun k hk hjk ↦
      by_contra fun h ↦ hjk (key hk (componentOf_eq_of_pairing_ne_zero h).symm).symm
  rw [F.pairingIn_orbitSum_of_pairwise i hj,
    Finset.sum_eq_single_of_mem _ (P.self_mem_orbitIndices σ i) fun k hk hki ↦ ?_]
  apply FaithfulSMul.algebraMap_injective ℤ K
  rw [algebraMap_pairingIn, map_zero]
  by_contra h
  exact hki (key hk (componentOf_eq_of_pairing_ne_zero h))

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
      G.base.toWeightBasis.coord i by
    simpa only [LinearMap.comp_apply, Module.Basis.coord_apply] using DFunLike.congr_fun this x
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
    rw [← Submodule.coe_eq_zero, Equiv.coe_componentCycleProj_apply, coe_root] at h
    obtain ⟨u, rfl⟩ := σ.mem_range_componentCycleIndex_of_componentProj_ne_zero (v := v) h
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
