/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
import TauCeti.Topology.Algebra.Group.DirectedIntersection

/-!
# Subgroups specified at finite Galois levels

Let `L / K` be a normal extension, and choose a subgroup `H M` of `Gal(M/K)` for each finite
Galois intermediate field `M`. If restriction carries `H N` onto `H M` whenever `M ≤ N`, then
the subgroup of `Gal(L/K)` cut out by all these conditions maps onto every `H M`.
Dually, the Krull closure of any subgroup is detected at the finite Galois levels; in particular
an automorphism that is trivial at every finite Galois level is trivial, and a subgroup cut out by
conditions in `p`-groups is pro-`p`.

This is the inverse-limit surjectivity argument for upper ramification groups: finite-level
quotient compatibility supplies the hypothesis, and compactness supplies simultaneous lifts.
The argument concerns the Krull topology alone and needs no valuation. Normal extensions may
have inseparable elements, so compactness is taken from restriction to the separable closure.

## Main results

* `TauCeti.map_restrictNormalHom_iInf_comap`: compatible finite-level subgroups are exactly the
  finite images of the subgroup they cut out.
* `TauCeti.isClosed_iInf_comap_restrictNormalHom`: the subgroup cut out by any finite-level
  conditions is closed.
* `TauCeti.mem_topologicalClosure_iff_forall_restrictNormalHom`: the closure of a subgroup consists
  of the automorphisms whose restriction to every finite Galois level is that of a member.
* `TauCeti.eq_one_of_forall_restrictNormalHom_eq_one`: an automorphism of a normal extension that
  is trivial at every finite Galois level is trivial.
* `TauCeti.isProP_iInf_comap_restrictNormalHom`: conditions in `p`-groups at the finite Galois
  levels cut out a pro-`p` subgroup.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §3, Proposition 14, for the passage from finite
  quotient compatibility to the upper filtration of an infinite Galois group.
* The finite-level lifting argument generalizes
  `TauCeti.map_restrictNormalHom_localAbsoluteUpperRamificationGroup_finiteGalois`.
-/

public section

open IntermediateField

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (H : ∀ M : FiniteGaloisIntermediateField K L, Subgroup (M ≃ₐ[K] M))

/-- A subgroup condition at a finite Galois level has closed pullback in the Krull topology. -/
theorem _root_.FiniteGaloisIntermediateField.isClosed_comap_restrictNormalHom
    (M : FiniteGaloisIntermediateField K L) (S : Subgroup Gal(M/K)) :
    IsClosed (S.comap (AlgEquiv.restrictNormalHom M : Gal(L/K) →* Gal(M/K)) :
      Set Gal(L/K)) :=
  (isClosed_discrete _).preimage
    (InfiniteGalois.restrictNormalHom_continuous M.toIntermediateField)

/-- Conditions on restrictions to finite Galois subextensions cut out a closed subgroup in the
Krull topology. No compatibility between the conditions is needed for closedness. -/
theorem isClosed_iInf_comap_restrictNormalHom :
    IsClosed (((⨅ M, (H M).comap
      (AlgEquiv.restrictNormalHom M : Gal(L/K) →* Gal(M/K))) : Subgroup Gal(L/K)) :
      Set Gal(L/K)) := by
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun M ↦ M.isClosed_comap_restrictNormalHom (H M)

/-- If restriction carries each finite-level subgroup into the subgroup below it, their
pullbacks to `Gal(L/K)` form an antitone family. No surjectivity between subgroups is needed. -/
theorem antitone_comap_restrictNormalHom
    (hH : ∀ ⦃M N : FiniteGaloisIntermediateField K L⦄ (hMN : M ≤ N),
      (H N).map (inclusion ((FiniteGaloisIntermediateField.le_iff M N).mp hMN)).restrictNormalHom ≤
        H M) :
    Antitone (fun M ↦ (H M).comap (AlgEquiv.restrictNormalHom M : Gal(L/K) →* Gal(M/K))) :=
  antitone_comap_of_map_le (ι := FiniteGaloisIntermediateField K L)
    (fun M ↦ AlgEquiv.restrictNormalHom M)
    (fun {_ _} h ↦ (inclusion ((FiniteGaloisIntermediateField.le_iff _ _).mp h)).restrictNormalHom)
    H (fun _ _ h ↦ MonoidHom.ext (IntermediateField.restrictNormalHom_inclusion
      ((FiniteGaloisIntermediateField.le_iff _ _).mp h))) hH

/-- In a normal extension, every compatible family of subgroups of the finite Galois groups
is realized by its intersection of pullbacks: restriction from that intersection surjects onto
each prescribed finite-level subgroup. This applies in particular to an algebraic closure over
an imperfect field. -/
theorem map_restrictNormalHom_iInf_comap [Normal K L]
    (hH : ∀ ⦃M N : FiniteGaloisIntermediateField K L⦄ (hMN : M ≤ N),
      (H N).map (inclusion ((FiniteGaloisIntermediateField.le_iff M N).mp hMN)).restrictNormalHom =
        H M)
    (M : FiniteGaloisIntermediateField K L) :
    (⨅ N, (H N).comap (AlgEquiv.restrictNormalHom N : Gal(L/K) →* Gal(N/K))).map
        (AlgEquiv.restrictNormalHom M) = H M := by
  refine map_iInf_comap_of_compatible (ι := FiniteGaloisIntermediateField K L)
    (fun N ↦ AlgEquiv.restrictNormalHom N)
    (fun {_ _} h ↦ (inclusion ((FiniteGaloisIntermediateField.le_iff _ _).mp h)).restrictNormalHom)
    H (fun N ↦ InfiniteGalois.restrictNormalHom_continuous N.toIntermediateField)
    (fun _ ↦ AlgEquiv.restrictNormalHom_surjective L)
    (fun N ↦ N.isClosed_comap_restrictNormalHom (H N)) ?_ hH M
  intro N P h
  exact MonoidHom.ext fun σ ↦ IntermediateField.restrictNormalHom_inclusion _ σ

omit H in
/-- **The closure of a subgroup is detected at the finite Galois levels.** In a normal extension
`L / K`, an automorphism lies in the Krull closure of a subgroup `S` exactly when its restriction
to every finite Galois intermediate field `M` is the restriction of an element of `S`. This applies
in particular to an algebraic closure over an imperfect field. -/
theorem mem_topologicalClosure_iff_forall_restrictNormalHom [Normal K L] {S : Subgroup Gal(L/K)}
    {σ : Gal(L/K)} :
    σ ∈ S.topologicalClosure ↔ ∀ M : FiniteGaloisIntermediateField K L,
      AlgEquiv.restrictNormalHom M σ ∈ S.map (AlgEquiv.restrictNormalHom M) := by
  refine ⟨fun hσ M ↦ S.topologicalClosure_minimal (S.le_comap_map _)
    (M.isClosed_comap_restrictNormalHom _) hσ, fun h ↦ ?_⟩
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff_nhds]
  intro t ht
  rw [← map_mul_left_nhds_one σ] at ht
  -- a finite normal `E` whose fixing subgroup, translated by `σ`, lies in `t`; its separable part
  -- `M` is finite Galois with the same fixing subgroup
  obtain ⟨E, _, _, hEt⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).1 ht
  let M : IntermediateField K L := E ⊓ separableClosure K L
  have : FiniteDimensional K M :=
    Module.Finite.of_injective (inclusion (inf_le_left : M ≤ E)).toLinearMap
      (inclusion (inf_le_left : M ≤ E)).injective
  have : Algebra.IsSeparable K M := (le_separableClosure_iff K L M).1 inf_le_right
  have : IsGalois K M := ⟨⟩
  obtain ⟨τ, hτ, hτσ⟩ := h ⟨M⟩
  have hfix : σ⁻¹ * τ ∈ E.fixingSubgroup := by
    rw [← fixingSubgroup_inf_separableClosure, ← M.restrictNormalHom_ker, MonoidHom.mem_ker,
      map_mul, map_inv]
    exact inv_mul_eq_one.mpr hτσ.symm
  exact ⟨τ, by simpa using hEt hfix, hτ⟩

omit H in
/-- **An automorphism is detected at the finite Galois levels.** In a normal extension `L / K`, an
automorphism whose restriction to every finite Galois intermediate field is trivial is trivial,
even when `L / K` has inseparable elements: the Krull topology is Hausdorff, so the trivial subgroup
is closed. -/
theorem eq_one_of_forall_restrictNormalHom_eq_one [Normal K L] {σ : Gal(L/K)}
    (h : ∀ M : FiniteGaloisIntermediateField K L, AlgEquiv.restrictNormalHom M σ = 1) : σ = 1 := by
  have : T2Space Gal(L/K) := krullTopology_t2
  have hσ : σ ∈ (⊥ : Subgroup Gal(L/K)).topologicalClosure :=
    mem_topologicalClosure_iff_forall_restrictNormalHom.mpr fun M ↦ by
      rw [Subgroup.map_bot, Subgroup.mem_bot]
      exact h M
  rwa [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, Subgroup.coe_bot, closure_singleton,
    Set.mem_singleton_iff] at hσ

/-- **Finite-level conditions in `p`-groups cut out a pro-`p` subgroup.** In a normal extension
`L / K`, if the prescribed subgroup of `Gal(M/K)` is a `p`-group for every finite Galois
intermediate field `M`, then the subgroup of `Gal(L/K)` of automorphisms restricting into them
at every level is pro-`p` in the Krull topology. No compatibility between the levels is needed. -/
theorem isProP_iInf_comap_restrictNormalHom [Normal K L] {p : ℕ} (hH : ∀ M, IsPGroup p (H M)) :
    IsProP p (⨅ M, (H M).comap (AlgEquiv.restrictNormalHom M : Gal(L/K) →* Gal(M/K)) :
      Subgroup Gal(L/K)) := by
  rw [Subgroup.isProP_iff_isPGroup_map_mk']
  intro U
  -- `U` contains the fixing subgroup of a finite normal `E`, which is that of its separable part
  -- `M`, a finite Galois intermediate field
  obtain ⟨E, _, _, hEU⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L
    (U : Set Gal(L/K))).1 (U.isOpen.mem_nhds U.one_mem)
  let M : IntermediateField K L := E ⊓ separableClosure K L
  have : FiniteDimensional K M :=
    Module.Finite.of_injective (inclusion (inf_le_left : M ≤ E)).toLinearMap
      (inclusion (inf_le_left : M ≤ E)).injective
  have : Algebra.IsSeparable K M := (le_separableClosure_iff K L M).1 inf_le_right
  have : IsGalois K M := ⟨⟩
  rintro ⟨_, σ, hσ, rfl⟩
  obtain ⟨n, hn⟩ := hH ⟨M⟩ ⟨_, Subgroup.mem_iInf.mp hσ ⟨M⟩⟩
  refine ⟨n, Subtype.ext ?_⟩
  have hfix : σ ^ p ^ n ∈ E.fixingSubgroup := by
    rw [← fixingSubgroup_inf_separableClosure, ← M.restrictNormalHom_ker, MonoidHom.mem_ker,
      map_pow]
    exact congrArg Subtype.val hn
  rw [SubgroupClass.coe_pow, ← map_pow, QuotientGroup.mk'_apply, OneMemClass.coe_one,
    QuotientGroup.eq_one_iff]
  exact hEU hfix

end TauCeti
