/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.TitsSystem.Basic
public import TauCeti.GroupTheory.TitsSystem.Split
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.Decomposition
import TauCeti.GroupTheory.Coxeter.Geometric.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coxeter
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# The split Tits system of a Chevalley datum

Over a field `K`, the Tits system `D.titsSystem K` of a Chevalley datum `D` on its extended
elementary subgroup `G = D.extendedElementarySubgroup K` is split: the subgroup `U(K)` generated
by the positive root subgroups is a nilpotent normal subgroup of `B(K)`, and the torus
`T_D(K) = B(K) ∩ N(K)` is a complement to it in `B(K)`.

Besides the split structure, this file proves the two properties of the Tits system that Tits's
simplicity criterion `TauCeti.SplitTitsSystem.isSimpleGroup_derivedCentralQuotient` asks for and
that hold over every field. The Weyl group is irreducible, because the Dynkin diagram of a valid
Dynkin type is connected and the simple reflections at two joined nodes do not commute, their
product having order `3`, `4` or `6`. The normal core `Z = ⋂_{g ∈ G} g B(K) g⁻¹` lies in the
torus, because a lift `n₀` of the longest Weyl element satisfies
`B(K) ∩ n₀ B(K) n₀⁻¹ = T_D(K)`; hence `Z ∩ U(K) = 1`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.splitTitsSystem`: the split Tits system on
  `D.extendedElementarySubgroup K`, with `U = U(K)`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.titsSystem_subgroupB_inf_subgroupN`: the torus `B ∩ N` of the
  Tits system is `T_D(K)`.
* `TauCeti.DynkinType.ChevalleyDatum.isIrreducible_titsSystem`: the Weyl group of the Tits system
  is irreducible.
* `TauCeti.DynkinType.ChevalleyDatum.normalCore_titsSystem_subgroupB_le`: the normal core of
  `B(K)` lies in the torus.
* `TauCeti.DynkinType.ChevalleyDatum.normalCore_splitTitsSystem_subgroupB_inf_subgroupU_eq_bot`:
  `Z ∩ U(K) = 1`.
* `TauCeti.DynkinType.ChevalleyDatum.splitTitsSystem_subgroupU_ne_bot`: `U(K) ≠ 1`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Theorem 4 and Chapter 4.
* R. W. Carter, *Simple Groups of Lie Type*, Chapter 8 and §11.1.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter IV, §2, no. 7.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type v) [Field K]

/-! ### The split structure -/

/-- **The torus of the Tits system**: the intersection `B ∩ N` of `D.titsSystem K` is the actual
torus `T_D(K)`, restricted to `D.extendedElementarySubgroup K`. -/
theorem titsSystem_subgroupB_inf_subgroupN :
    (D.titsSystem K).subgroupB ⊓ (D.titsSystem K).subgroupN =
      (D.torusPoints K).range.subgroupOf (D.extendedElementarySubgroup K) := by
  rw [titsSystem_subgroupB, titsSystem_subgroupN,
    ← D.borelSubgroup_inf_weylSubgroup_eq_range_torusPoints K]
  exact (Subgroup.comap_inf _ _ _).symm

/-- **The split Tits system of a Chevalley datum** over a field `K`: the Tits system
`D.titsSystem K` on `D.extendedElementarySubgroup K`, together with the subgroup `U(K)` generated
by the positive root subgroups. It is nilpotent, normal in `B(K)`, and complemented there by the
torus `T_D(K) = B(K) ∩ N(K)`. -/
noncomputable def splitTitsSystem : SplitTitsSystem (D.extendedElementarySubgroup K) where
  toTitsSystem := D.titsSystem K
  subgroupU := (D.positivePoints K).subgroupOf (D.extendedElementarySubgroup K)
  subgroupU_le_subgroupB := by
    rw [titsSystem_subgroupB]
    exact Subgroup.comap_mono (D.positivePoints_le_borelSubgroup K)
  normal_subgroupU_subgroupOf := by
    rw [titsSystem_subgroupB, Subgroup.normal_subgroupOf_iff_le_normalizer
      (Subgroup.subgroupOf_mono _ (D.positivePoints_le_borelSubgroup K))]
    exact (Subgroup.comap_mono (D.borelSubgroup_le_normalizer_positivePoints K)).trans
      (Subgroup.le_normalizer_comap _)
  isSolvable_subgroupU := by
    have := D.isNilpotent_positivePoints K
    exact Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe
      (D.positivePoints_le_extendedElementarySubgroup K)).toMonoidHom) (MulEquiv.injective _)
  subgroupU_sup_eq := by
    rw [D.titsSystem_subgroupB_inf_subgroupN K, titsSystem_subgroupB,
      ← Subgroup.subgroupOf_sup (D.positivePoints_le_extendedElementarySubgroup K)
        (D.range_torusPoints_le_extendedElementarySubgroup K), ← D.borelSubgroup_def K]
  subgroupU_inf_eq_bot := by
    rw [D.titsSystem_subgroupB_inf_subgroupN K, ← Subgroup.bot_subgroupOf,
      ← D.positivePoints_inf_range_torusPoints_eq_bot K]
    exact (Subgroup.comap_inf _ _ _).symm

/-- The underlying Tits system of `D.splitTitsSystem K` is `D.titsSystem K`. -/
@[simp]
theorem splitTitsSystem_toTitsSystem : (D.splitTitsSystem K).toTitsSystem = D.titsSystem K :=
  (rfl)

/-- The subgroup `U` of `D.splitTitsSystem K` is the positive subgroup `U(K)`, restricted to
`D.extendedElementarySubgroup K`. -/
@[simp]
theorem splitTitsSystem_subgroupU :
    (D.splitTitsSystem K).subgroupU =
      (D.positivePoints K).subgroupOf (D.extendedElementarySubgroup K) :=
  (rfl)

/-- The subgroup `U` of `D.splitTitsSystem K` is nontrivial. -/
theorem splitTitsSystem_subgroupU_ne_bot : (D.splitTitsSystem K).subgroupU ≠ ⊥ := by
  rw [splitTitsSystem_subgroupU]
  exact fun h ↦ D.positivePoints_ne_bot K ((Subgroup.subgroupOf_eq_bot.mp h).eq_bot_of_le
    (D.positivePoints_le_extendedElementarySubgroup K))

/-! ### Irreducibility of the Weyl group -/

/-- Two commuting simple reflections of `D.titsSystem K` at distinct nodes have vanishing Cartan
integer: their product then has order `2`, the entry of the Coxeter matrix of the type. -/
private theorem cartanMatrix_eq_zero_of_titsSimpleReflection_mul_comm {i j : Fin t.rank}
    (hij : i ≠ j)
    (h : D.titsSimpleReflection K i * D.titsSimpleReflection K j =
      D.titsSimpleReflection K j * D.titsSimpleReflection K i) :
    t.cartanMatrix i j = 0 := by
  let cs := t.simplyConnectedWeylCoxeterSystem ht
  have hcomm : Commute (cs.simple i) (cs.simple j) := by
    have := congrArg (D.titsWeylGroupMulEquiv K) h
    simp only [map_mul, titsWeylGroupMulEquiv_titsSimpleReflection] at this
    simpa only [cs, simplyConnectedWeylCoxeterSystem_simple, commute_iff_eq] using this
  have hpow : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [hcomm.mul_pow, sq, sq, cs.simple_mul_simple_self, cs.simple_mul_simple_self, mul_one]
  have hdvd : t.coxeterMatrix i j ∣ 2 :=
    cs.orderOf_simple_mul_simple i j ▸ orderOf_dvd_of_pow_eq_one hpow
  exact t.coxeterMatrix_apply_eq_two_iff.mp
    (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (t.coxeterMatrix.off_diagonal i j hij))

/-- **The Weyl group of the Tits system of a Chevalley datum is irreducible**: the Dynkin diagram
of a valid Dynkin type is connected, and simple reflections at adjacent nodes do not commute. -/
theorem isIrreducible_titsSystem : (D.titsSystem K).IsIrreducible := by
  refine (TitsSystem.isIrreducible_iff _).mpr fun J hJ ↦ ?_
  by_contra hne
  rw [not_or] at hne
  obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ :=
    And.intro (Set.ne_empty_iff_nonempty.mp hne.1) ((Set.ne_univ_iff_exists_notMem J).mp hne.2)
  obtain ⟨i, hi⟩ := (D.titsSystem_simple K).subset s.property
  obtain ⟨j, hj⟩ := (D.titsSystem_simple K).subset s'.property
  -- The nodes whose simple reflection lies in `J` contain `i` and not `j`; a walk from `i` to
  -- `j` in the Dynkin diagram leaves this set along an edge.
  let S : Set (Fin t.rank) :=
    {k | (⟨D.titsSimpleReflection K k, D.titsSimpleReflection_mem_simple K k⟩ :
      (D.titsSystem K).simple) ∈ J}
  have hiS : i ∈ S := by
    have : (⟨D.titsSimpleReflection K i, D.titsSimpleReflection_mem_simple K i⟩ :
        (D.titsSystem K).simple) = s := Subtype.ext hi
    exact Set.mem_ofPred.mpr (this ▸ hs)
  have hjS : j ∉ S := by
    have : (⟨D.titsSimpleReflection K j, D.titsSimpleReflection_mem_simple K j⟩ :
        (D.titsSystem K).simple) = s' := Subtype.ext hj
    exact fun h ↦ hs' (this ▸ Set.mem_ofPred.mp h)
  obtain ⟨p⟩ := (connected_diagramGraph_cartanMatrix ht).preconnected i j
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart S hiS hjS
  have hadj := diagramGraph_adj.mp d.adj
  exact hadj.2.1 (D.cartanMatrix_eq_zero_of_titsSimpleReflection_mul_comm K hadj.1
    (hJ _ hd₁ _ hd₂))

/-- The Weyl group of the split Tits system of a Chevalley datum is irreducible. -/
theorem isIrreducible_splitTitsSystem : (D.splitTitsSystem K).IsIrreducible := by
  rw [splitTitsSystem_toTitsSystem]
  exact D.isIrreducible_titsSystem K

/-! ### The normal core of the Borel subgroup -/

/-- **The normal core of `B(K)` lies in the torus.** The intersection
`Z = ⋂_{g ∈ G} g B(K) g⁻¹` over `G = D.extendedElementarySubgroup K` is contained in
`B(K) ∩ n₀ B(K) n₀⁻¹ = T_D(K)`, for `n₀` a lift of the longest Weyl element. -/
theorem normalCore_titsSystem_subgroupB_le :
    (D.titsSystem K).subgroupB.normalCore ≤
      (D.torusPoints K).range.subgroupOf (D.extendedElementarySubgroup K) := by
  have := isReduced_simplyConnectedRootDatum t ht
  intro z hz
  rw [titsSystem_subgroupB] at hz
  obtain ⟨n₀, hn₀E, hn₀w⟩ := D.exists_mem_elementarySubgroup_weylProjection_eq K
    (longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht))
  let g₀ : D.extendedElementarySubgroup K :=
    ⟨n₀, D.elementarySubgroup_le_extendedElementarySubgroup K hn₀E⟩
  have hzB : (z : D.points K) ∈ D.borelSubgroup K :=
    Subgroup.mem_subgroupOf.mp (Subgroup.normalCore_le _ hz)
  have hconj : ((g₀⁻¹ * z * g₀⁻¹⁻¹ : D.extendedElementarySubgroup K) : D.points K) ∈
      D.borelSubgroup K :=
    Subgroup.mem_subgroupOf.mp (Subgroup.normalCore_le _
      ((Subgroup.normalCore_normal _).conj_mem z hz g₀⁻¹))
  refine Subgroup.mem_subgroupOf.mpr
    ((D.borelSubgroup_inf_map_borelSubgroup_conj_eq_range_torusPoints K n₀
      (hn₀w ▸ inversions_longestElement _ _)).le ⟨hzB, _, hconj, ?_⟩)
  simp [g₀, MulAut.conj_apply, mul_assoc]

/-- **The normal core of `B(K)` meets `U(K)` trivially**: it lies in the torus, which meets
`U(K)` trivially. -/
theorem normalCore_splitTitsSystem_subgroupB_inf_subgroupU_eq_bot :
    (D.splitTitsSystem K).subgroupB.normalCore ⊓ (D.splitTitsSystem K).subgroupU = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hzZ, hzU⟩
  rw [splitTitsSystem_toTitsSystem] at hzZ
  rw [splitTitsSystem_subgroupU] at hzU
  have hmem : (z : D.points K) ∈ D.positivePoints K ⊓ (D.torusPoints K).range :=
    ⟨Subgroup.mem_subgroupOf.mp hzU,
      Subgroup.mem_subgroupOf.mp (D.normalCore_titsSystem_subgroupB_le K hzZ)⟩
  rw [D.positivePoints_inf_range_torusPoints_eq_bot K, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (Subtype.ext hmem)

end TauCeti.DynkinType.ChevalleyDatum
