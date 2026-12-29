/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid.Exponent
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.GLn.PositiveParahoric
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.HeckeRing.LinearExtension
import TauCeti.NumberTheory.HeckeRing.Normalizer

/-!
# The Hecke ring of the Levi part of the positive parahoric monoid

Let `O` be a commutative ring, `L` a commutative `O`-algebra, `ϖ` the image of an element `π`
of `O`, `b : I → β` a ranking of the indices into blocks and `K` an ideal of `O` in its Jacobson
radical. Write `𝒬 ⊆ GL_I(L)` for the image of the parahoric `TauCeti.blockCongruenceSubgroup b ⊤ K`
and `Δ = TauCeti.positiveParahoricMonoid b K ϖ` for the monoid of the double cosets `𝒬 ν_a(ϖ) 𝒬` of
the antitone block-central cocharacters `a`. Let `M = TauCeti.leviSubgroup b L` be the block
diagonal Levi subgroup. Inside the group `M`, this file studies the Hecke pair formed by

* the monoid `M ∩ Δ`, written `(positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype`;
* the group `M ∩ 𝒬`, written `𝒬.subgroupOf (leviSubgroup b L)`.

By `TauCeti.mem_positiveParahoricMonoid_and_mem_leviSubgroup_iff`, every element of `M ∩ Δ` is
`ν_a(ϖ) d` with `a` antitone and `d` an integral block diagonal matrix, an element of `M ∩ 𝒬`. As
`ν_a(ϖ)` is central in `M`, every element of `M ∩ Δ` normalizes `M ∩ 𝒬`
(`TauCeti.mem_normalizer_of_mem_comap_positiveParahoricMonoid`). So `(M ∩ Δ, M ∩ 𝒬)` is a Hecke
pair (`TauCeti.isHeckeTriple_comap_leviSubgroup_positiveParahoricMonoid`), each double coset
`(M ∩ 𝒬) ν_a(ϖ) (M ∩ 𝒬)` is the single coset `ν_a(ϖ) (M ∩ 𝒬)`, and the basis elements
`T^M_a = [(M ∩ 𝒬) ν_a(ϖ) (M ∩ 𝒬)]` (`TauCeti.positiveParahoricLeviHeckeElem`) multiply by adding the
cocharacters, with nothing to count (`TauCeti.positiveParahoricLeviHeckeElem_mul`).

When `O` is a discrete valuation ring with fraction field `L` and `π` a uniformizer, sending
`(M ∩ 𝒬) g (M ∩ 𝒬)` to `𝒬 g 𝒬` is a bijection between the double cosets: every double coset of `Δ`
contains some `ν_a(ϖ)`, and `ν_a(ϖ) ∈ 𝒬 ν_{a'}(ϖ) 𝒬` forces `a ∘ b = a' ∘ b` by the exponent map
`TauCeti.positiveParahoricExponent`. Suppose moreover that `(Δ, 𝒬)` is a Hecke pair, as
`TauCeti.isHeckeTriple_positiveParahoricMonoid` shows when `K ≠ ⊥` and the quotients of `O` by
nonzero ideals are finite; the Hecke pair `(M ∩ Δ, M ∩ 𝒬)` is supplied by
`TauCeti.isHeckeTriple_comap_leviSubgroup_positiveParahoricMonoid`. Extending the bijection linearly
gives the **Levi Hecke isomorphism**

`𝕋(M ∩ Δ, M ∩ 𝒬) ≃ₐ[R] 𝕋(Δ, 𝒬)`, `T^M_a ↦ T_a`
(`TauCeti.positiveParahoricLeviHeckeAlgEquiv`),

which is multiplicative because on both sides the basis elements multiply by adding the
cocharacters, `T_a * T_{a'} = T_{a + a'}` (`TauCeti.positiveParahoricHeckeElem_mul`). The map is
not compatible with the degrees: `T^M_a` is a single coset, while `𝒬 ν_a(ϖ) 𝒬` is in general a
union of many left cosets of `𝒬`.

In the setting of Caraiani–Newton, `O` is the valuation ring of the completion of the totally real
field at a place above `p` that splits in the CM field, `K = (ϖ)`, the ranking `b` describes the
blocks of a standard parabolic `Q` of `GL_{2n}` contained in the Siegel parabolic, `M` is the Levi
factor `M_Q` of `Q`, `𝒬` is their parahoric of type `Q` and `Δ` their monoid written `Δ^Q` with a
tilde. The Levi Hecke isomorphism is then the isomorphism
`H(M_Q ∩ Δ^Q, M_Q ∩ 𝒬) ≅ H(Δ^Q, 𝒬)` of their Lemma 2.1.15(3). Its factorization through the Hecke
ring of the Siegel Levi `GL_n × GL_n` is not formalized here.

## Main definitions

* `TauCeti.positiveParahoricLeviHeckeElem R ϖ ha`: the basis element
  `T^M_a = [(M ∩ 𝒬) ν_a(ϖ) (M ∩ 𝒬)]` of the Hecke ring of `(M ∩ Δ, M ∩ 𝒬)`.
* `TauCeti.positiveParahoricLeviHeckeAlgEquiv`: the `R`-algebra isomorphism
  `𝕋(M ∩ Δ, M ∩ 𝒬) ≃ₐ[R] 𝕋(Δ, 𝒬)` sending `[(M ∩ 𝒬) g (M ∩ 𝒬)]` to `[𝒬 g 𝒬]`.

## Main results

* `TauCeti.mem_normalizer_of_mem_comap_positiveParahoricMonoid`: the elements of `M ∩ Δ` normalize
  `M ∩ 𝒬`.
* `TauCeti.isHeckeTriple_comap_leviSubgroup_positiveParahoricMonoid`: `(M ∩ Δ, M ∩ 𝒬)` is a Hecke
  pair.
* `TauCeti.exists_antitone_eq_mk_leviBlockCocharacter`: every double coset of `M ∩ Δ` is that of
  some `ν_a(ϖ)` with `a` antitone.
* `TauCeti.positiveParahoricLeviHeckeElem_mul`: `T^M_a * T^M_{a'} = T^M_{a + a'}`.
* `TauCeti.positiveParahoricLeviHeckeElem_zero`: `T^M_0 = 1`.
* `TauCeti.positiveParahoricLeviHeckeAlgEquiv_single_mk`,
  `TauCeti.positiveParahoricLeviHeckeAlgEquiv_positiveParahoricLeviHeckeElem`: the isomorphism
  sends `[(M ∩ 𝒬) g (M ∩ 𝒬)]` to `[𝒬 g 𝒬]` and `T^M_a` to `T_a`; its inverse sends `T_a` to `T^M_a`
  (`TauCeti.positiveParahoricLeviHeckeAlgEquiv_symm_positiveParahoricHeckeElem`).

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13 and Lemma 2.1.15(3) (the Hecke algebras of `Δ^Q`, with a tilde, and of its
  intersection with the Levi factor `M_Q`).
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1, for the Hecke ring of a Hecke pair.
-/

public section

open Matrix DoubleCoset HeckeCosetModule
open scoped Pointwise

namespace TauCeti

variable {O L I β : Type*} [CommRing O] [Fintype I] [DecidableEq I] [LinearOrder β] {b : I → β}
  {K : Ideal O}

/-! ### The Levi Hecke pair -/

section LeviPair

variable [CommRing L] [Algebra O L] (R : Type*) [Semiring R] {π : O} {ϖ : Lˣ} {a a' : β → ℤ}

variable (b ϖ) in
/-- The value `ν_a(ϖ)` of a positive cocharacter, as an element of the Levi part
`M ∩ Δ` of the positive parahoric monoid. -/
abbrev leviBlockCocharacter (ha : Antitone a) :
    (positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype :=
  ⟨⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩,
    blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩

/-- An element of the Levi part `M ∩ Δ` of the positive parahoric monoid is `ν_a(ϖ) q` in `M`,
for an antitone `a` and `q ∈ M ∩ 𝒬`. -/
private theorem exists_eq_leviBlockCocharacter_mul (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) {g : leviSubgroup b L}
    (hg : g ∈ (positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype) :
    ∃ a : β → ℤ, ∃ ha : Antitone a, ∃ q ∈
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L), g = (leviBlockCocharacter (K := K) b ϖ ha : leviSubgroup b L) * q := by
  obtain ⟨a, ha, d, hd, hgd⟩ :=
    (mem_positiveParahoricMonoid_and_mem_leviSubgroup_iff hK hπ).mp ⟨hg, g.property⟩
  exact ⟨a, ha, ⟨_, map_mem_leviSubgroup _ hd⟩, Subgroup.mem_subgroupOf.mpr
    (Subgroup.mem_map_of_mem _ (blockTriangularGroup_le_blockCongruenceSubgroup
      (leviSubgroup_le_blockTriangularGroup hd))), Subtype.ext hgd.symm⟩

/-- **The elements of `M ∩ Δ` normalize `M ∩ 𝒬`.** If `K` lies in the Jacobson radical and `ϖ` is
the image of `π ∈ O`, an element of the Levi part `M ∩ Δ` of the positive parahoric monoid is
`ν_a(ϖ) q` with `ν_a(ϖ)` central in `M` and `q ∈ M ∩ 𝒬`, so it normalizes `M ∩ 𝒬`. -/
theorem mem_normalizer_of_mem_comap_positiveParahoricMonoid (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) {g : leviSubgroup b L}
    (hg : g ∈ (positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype) :
    g ∈ Subgroup.normalizer
      ((((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L) : Subgroup (leviSubgroup b L)) : Set (leviSubgroup b L)) := by
  obtain ⟨a, ha, q, hq, rfl⟩ := exists_eq_leviBlockCocharacter_mul hK hπ hg
  have hν : (leviBlockCocharacter (K := K) b ϖ ha : leviSubgroup b L) ∈
      Subgroup.center (leviSubgroup b L) :=
    Subgroup.mem_center_iff.mpr fun h ↦
      Subtype.ext (commute_blockCocharacter h.property ϖ a).eq.symm
  exact mul_mem (Subgroup.center_le_normalizer _ hν) (Subgroup.le_normalizer hq)

/-- **`(M ∩ Δ, M ∩ 𝒬)` is a Hecke pair** in the Levi subgroup `M`, if `K` lies in the Jacobson
radical and `ϖ` is the image of `π ∈ O`: every element of `M ∩ Δ` normalizes `M ∩ 𝒬`
(`IsHeckeTriple.of_le_normalizer`). -/
theorem isHeckeTriple_comap_leviSubgroup_positiveParahoricMonoid (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) :
    IsHeckeTriple ((positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype)
      (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L))
      (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L)) :=
  .of_le_normalizer (fun _ hg ↦ by
      obtain ⟨_, hq, hqg⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hg)
      rw [Submonoid.mem_comap, Subgroup.coe_subtype, ← hqg]
      exact map_mem_positiveParahoricMonoid hq ϖ) fun _ hg ↦
    mem_normalizer_of_mem_comap_positiveParahoricMonoid hK hπ hg

/-- **Representatives of the double cosets of `M ∩ Δ`.** If `K` lies in the Jacobson radical and
`ϖ` is the image of `π ∈ O`, every double coset of `M ∩ Δ` under `M ∩ 𝒬` is that of `ν_a(ϖ)` for
some antitone `a`. -/
theorem exists_antitone_eq_mk_leviBlockCocharacter (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ)
    (D : HeckeCoset ((positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype)
      (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L))
      (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L))) :
    ∃ a : β → ℤ, ∃ ha : Antitone a, D = HeckeCoset.mk _ _ (leviBlockCocharacter b ϖ ha) := by
  obtain ⟨a, ha, q, hq, hgq⟩ := exists_eq_leviBlockCocharacter_mul hK hπ D.rep.property
  refine ⟨a, ha, (HeckeCoset.mk_rep D).symm.trans (HeckeCoset.mk_eq_mk_of_mem ?_)⟩
  refine mem_doubleCoset.mpr ⟨1, one_mem _, q, hq, ?_⟩
  rw [_root_.one_mul]
  exact hgq

variable (b K ϖ) in
/-- The basis element `T^M_a = [(M ∩ 𝒬) ν_a(ϖ) (M ∩ 𝒬)]` of the Hecke ring of the Levi part
`M ∩ Δ` of the positive parahoric monoid and the Levi part `M ∩ 𝒬` of the parahoric, with
coefficients in `R`, for an antitone cocharacter `a`. -/
noncomputable def positiveParahoricLeviHeckeElem (ha : Antitone a) :
    HeckeRing ((positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype)
      (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L)) R :=
  HeckeCosetModule.single R (HeckeCoset.mk _ _ (leviBlockCocharacter b ϖ ha)) 1

/-- Unfolds `TauCeti.positiveParahoricLeviHeckeElem` to the basis element of the double coset of
`ν_a(ϖ)`. -/
theorem positiveParahoricLeviHeckeElem_def (ha : Antitone a) :
    positiveParahoricLeviHeckeElem b K R ϖ ha =
      HeckeCosetModule.single R (HeckeCoset.mk _ _ (leviBlockCocharacter b ϖ ha)) 1 :=
  (rfl)

/-- `T^M_a` depends only on the exponents `a ∘ b` of the rows. -/
theorem positiveParahoricLeviHeckeElem_congr (ha : Antitone a) (ha' : Antitone a')
    (h : a ∘ b = a' ∘ b) :
    positiveParahoricLeviHeckeElem b K R ϖ ha = positiveParahoricLeviHeckeElem b K R ϖ ha' := by
  rw [positiveParahoricLeviHeckeElem_def, positiveParahoricLeviHeckeElem_def]
  exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (Subtype.ext (blockCocharacter_congr ϖ h)))

/-- `T^M_0` is the identity of the Levi Hecke ring. -/
@[simp]
theorem positiveParahoricLeviHeckeElem_zero :
    positiveParahoricLeviHeckeElem b K R ϖ (antitone_const : Antitone fun _ : β ↦ (0 : ℤ)) = 1 := by
  rw [positiveParahoricLeviHeckeElem_def, HeckeCosetModule.one_def, HeckeCoset.one_def]
  exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (Subtype.ext (by simp)))

/-- **The Levi Hecke ring is multiplicative in the cocharacter.** If `K` lies in the Jacobson
radical and `ϖ` is the image of `π ∈ O`, then `T^M_a * T^M_{a'} = T^M_{a + a'}` for antitone `a`
and `a'`: the double coset of `ν_a(ϖ)` is the single coset `ν_a(ϖ) (M ∩ 𝒬)`. -/
theorem positiveParahoricLeviHeckeElem_mul
    [IsHeckeTriple ((positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype)
      (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L))
      (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
        (leviSubgroup b L))]
    (hK : K ≤ Ring.jacobson O) (hπ : algebraMap O L π = ϖ) (ha : Antitone a) (ha' : Antitone a') :
    positiveParahoricLeviHeckeElem b K R ϖ ha * positiveParahoricLeviHeckeElem b K R ϖ ha' =
      positiveParahoricLeviHeckeElem b K R ϖ (a := a + a') (ha.add ha') := by
  rw [positiveParahoricLeviHeckeElem_def, positiveParahoricLeviHeckeElem_def,
    positiveParahoricLeviHeckeElem_def, single_mul_single_of_mem_normalizer R
      (mem_normalizer_of_mem_comap_positiveParahoricMonoid hK hπ
        (leviBlockCocharacter b ϖ ha).property)]
  refine congrArg (single R · 1) (HeckeCoset.mk_congr_val ?_)
  exact Subtype.ext (blockCocharacter_add ϖ a a').symm

variable (b K ϖ) in
/-- The map from the double cosets of `M ∩ Δ` under `M ∩ 𝒬` to those of `Δ` under `𝒬`,
`(M ∩ 𝒬) g (M ∩ 𝒬) ↦ 𝒬 g 𝒬`: the double coset of the image in `GL_I(L)`, widened. -/
private noncomputable def leviHeckeCosetMap :
    HeckeCoset ((positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype)
        (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
          (leviSubgroup b L))
        (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
          (leviSubgroup b L)) →
      HeckeCoset (positiveParahoricMonoid b K ϖ)
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) :=
  HeckeCoset.map Submonoid.map_comap_le
      ((Subgroup.subgroupOf_map_subtype _ _).trans_le inf_le_left)
      ((Subgroup.subgroupOf_map_subtype _ _).trans_le inf_le_left) ∘
    HeckeCoset.mapHom (leviSubgroup b L).subtype

private theorem leviHeckeCosetMap_mk
    (g : (positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype) :
    leviHeckeCosetMap b K ϖ (HeckeCoset.mk _ _ g) =
      HeckeCoset.mk _ _ ⟨((g : leviSubgroup b L) : GL I L), g.property⟩ := by
  rw [leviHeckeCosetMap, Function.comp_apply, HeckeCoset.mapHom_mk, HeckeCoset.map_mk]
  -- `Submonoid.inclusion` keeps the underlying element `((g : M) : GL I L)`.
  exact HeckeCoset.mk_congr_val rfl

end LeviPair

/-! ### The Levi Hecke isomorphism -/

section Isomorphism

variable [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
  {π : O} {ϖ : Lˣ}

variable (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π) (hϖ : algebraMap O L π = ϖ)

include hK hπ hϖ in
/-- The map `(M ∩ 𝒬) g (M ∩ 𝒬) ↦ 𝒬 g 𝒬` is a bijection: it is injective because the exponent map
separates the double cosets of the `ν_a(ϖ)` in `Δ`, and surjective because every double coset of
`Δ` contains some `ν_a(ϖ)`. -/
private theorem leviHeckeCosetMap_bijective : Function.Bijective (leviHeckeCosetMap b K ϖ) := by
  refine ⟨fun D D' h ↦ ?_, fun D ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := exists_antitone_eq_mk_leviBlockCocharacter hK hϖ D
    obtain ⟨a', ha', rfl⟩ := exists_antitone_eq_mk_leviBlockCocharacter hK hϖ D'
    rw [leviHeckeCosetMap_mk, leviHeckeCosetMap_mk, HeckeCoset.eq_iff] at h
    have hmem := h ▸ mem_doubleCoset_self (H := ((blockCongruenceSubgroup b ⊤ K).map
      (GeneralLinearGroup.map (algebraMap O L)))) (K := ((blockCongruenceSubgroup b ⊤ K).map
      (GeneralLinearGroup.map (algebraMap O L)))) (blockCocharacter b ϖ a)
    have he := positiveParahoricExponent_eq_of_mem_doubleCoset hK hπ hϖ
      (g := ⟨_, blockCocharacter_mem_positiveParahoricMonoid ϖ ha'⟩)
      (g' := ⟨_, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩) hmem
    rw [positiveParahoricExponent_blockCocharacter hK hπ hϖ ha,
      positiveParahoricExponent_blockCocharacter hK hπ hϖ ha',
      Multiplicative.ofAdd.injective.eq_iff] at he
    exact HeckeCoset.mk_congr_val (Subtype.ext (blockCocharacter_congr ϖ he))
  · obtain ⟨a, ha, rfl⟩ := exists_antitone_eq_mk_blockCocharacter hK hϖ D
    exact ⟨_, leviHeckeCosetMap_mk (leviBlockCocharacter b ϖ ha)⟩

variable (R : Type*) [CommSemiring R]

variable (b K) in
/-- The `R`-linear equivalence sending `[(M ∩ 𝒬) g (M ∩ 𝒬)]` to `[𝒬 g 𝒬]`. -/
private noncomputable def leviHeckeLinearEquiv :
    HeckeRing ((positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype)
        (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
          (leviSubgroup b L)) R ≃ₗ[R]
      HeckeRing (positiveParahoricMonoid b K ϖ)
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) R :=
  Finsupp.mapDomain.linearEquiv R R
    (Equiv.ofBijective _ (leviHeckeCosetMap_bijective hK hπ hϖ))

private theorem leviHeckeLinearEquiv_single_mk
    (g : (positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype) (c : R) :
    leviHeckeLinearEquiv b K hK hπ hϖ R (single R (HeckeCoset.mk _ _ g) c) =
      single R (HeckeCoset.mk _ _ ⟨((g : leviSubgroup b L) : GL I L), g.property⟩) c := by
  rw [← leviHeckeCosetMap_mk, ← mapDomain_single, leviHeckeLinearEquiv]
  -- `HeckeCosetModule` is a type synonym of `Finsupp`, so `Finsupp.mapDomain.coe_linearEquiv` does
  -- not rewrite here. By definition, the equivalence acts as `Finsupp.mapDomain` along the
  -- underlying function `leviHeckeCosetMap b K ϖ` of `Equiv.ofBijective`.
  exact congrFun (Finsupp.mapDomain.coe_linearEquiv R R (Equiv.ofBijective _
    (leviHeckeCosetMap_bijective hK hπ hϖ))) _

private theorem leviHeckeLinearEquiv_positiveParahoricLeviHeckeElem {a : β → ℤ}
    (ha : Antitone a) :
    leviHeckeLinearEquiv b K hK hπ hϖ R (positiveParahoricLeviHeckeElem b K R ϖ ha) =
      positiveParahoricHeckeElem b K R ϖ ha := by
  rw [positiveParahoricLeviHeckeElem_def, positiveParahoricHeckeElem_def]
  exact leviHeckeLinearEquiv_single_mk hK hπ hϖ R _ 1

variable [IsHeckeTriple (positiveParahoricMonoid b K ϖ)
    ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
    ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))]
  [IsHeckeTriple ((positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype)
    (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
      (leviSubgroup b L))
    (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
      (leviSubgroup b L))]

variable (b K) in
/-- The **Levi Hecke isomorphism**: when `O` is a discrete valuation ring with fraction field `L`,
`ϖ` the image of a uniformizer, `K` an ideal in the maximal ideal and `(Δ, 𝒬)` a Hecke pair (as
`TauCeti.isHeckeTriple_positiveParahoricMonoid` shows when `K ≠ ⊥` and the quotients of `O` by
nonzero ideals are finite), sending the double coset `(M ∩ 𝒬) g (M ∩ 𝒬)` of the Levi part `M ∩ Δ`
of the positive parahoric monoid to the double coset `𝒬 g 𝒬` of `Δ` extends to an isomorphism of
`R`-algebras `𝕋(M ∩ Δ, M ∩ 𝒬) ≃ₐ[R] 𝕋(Δ, 𝒬)`, sending `T^M_a` to `T_a`
(`TauCeti.positiveParahoricLeviHeckeAlgEquiv_single_mk`,
`TauCeti.positiveParahoricLeviHeckeAlgEquiv_positiveParahoricLeviHeckeElem`). The Hecke pair
instance for `(M ∩ Δ, M ∩ 𝒬)` is always available from
`TauCeti.isHeckeTriple_comap_leviSubgroup_positiveParahoricMonoid`. -/
noncomputable def positiveParahoricLeviHeckeAlgEquiv :
    HeckeRing ((positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype)
        (((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))).subgroupOf
          (leviSubgroup b L)) R ≃ₐ[R]
      HeckeRing (positiveParahoricMonoid b K ϖ)
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) R :=
  AlgEquiv.ofLinearEquiv (leviHeckeLinearEquiv b K hK hπ hϖ R)
    (LinearMap.map_mul_of_basis (leviHeckeLinearEquiv b K hK hπ hϖ R).toLinearMap
      fun D₁ D₂ ↦ by
        obtain ⟨a₁, ha₁, rfl⟩ := exists_antitone_eq_mk_leviBlockCocharacter hK hϖ D₁
        obtain ⟨a₂, ha₂, rfl⟩ := exists_antitone_eq_mk_leviBlockCocharacter hK hϖ D₂
        simp only [LinearEquiv.coe_toLinearMap]
        rw [← positiveParahoricLeviHeckeElem_def R ha₁, ← positiveParahoricLeviHeckeElem_def R ha₂,
          positiveParahoricLeviHeckeElem_mul R hK hϖ ha₁ ha₂,
          leviHeckeLinearEquiv_positiveParahoricLeviHeckeElem,
          leviHeckeLinearEquiv_positiveParahoricLeviHeckeElem,
          leviHeckeLinearEquiv_positiveParahoricLeviHeckeElem,
          positiveParahoricHeckeElem_mul R ϖ hK (IsFractionRing.injective O L) hϖ ha₁ ha₂])

/-- The Levi Hecke isomorphism sends `c [(M ∩ 𝒬) g (M ∩ 𝒬)]` to `c [𝒬 g 𝒬]`. -/
@[simp]
theorem positiveParahoricLeviHeckeAlgEquiv_single_mk
    (g : (positiveParahoricMonoid b K ϖ).comap (leviSubgroup b L).subtype) (c : R) :
    positiveParahoricLeviHeckeAlgEquiv b K hK hπ hϖ R (single R (HeckeCoset.mk _ _ g) c) =
      single R (HeckeCoset.mk _ _ ⟨((g : leviSubgroup b L) : GL I L), g.property⟩) c :=
  leviHeckeLinearEquiv_single_mk hK hπ hϖ R g c

/-- The Levi Hecke isomorphism sends `T^M_a = [(M ∩ 𝒬) ν_a(ϖ) (M ∩ 𝒬)]` to
`T_a = [𝒬 ν_a(ϖ) 𝒬]`. -/
@[simp]
theorem positiveParahoricLeviHeckeAlgEquiv_positiveParahoricLeviHeckeElem {a : β → ℤ}
    (ha : Antitone a) :
    positiveParahoricLeviHeckeAlgEquiv b K hK hπ hϖ R (positiveParahoricLeviHeckeElem b K R ϖ ha) =
      positiveParahoricHeckeElem b K R ϖ ha :=
  leviHeckeLinearEquiv_positiveParahoricLeviHeckeElem hK hπ hϖ R ha

/-- The inverse of the Levi Hecke isomorphism sends `T_a = [𝒬 ν_a(ϖ) 𝒬]` to
`T^M_a = [(M ∩ 𝒬) ν_a(ϖ) (M ∩ 𝒬)]`. -/
@[simp]
theorem positiveParahoricLeviHeckeAlgEquiv_symm_positiveParahoricHeckeElem {a : β → ℤ}
    (ha : Antitone a) :
    (positiveParahoricLeviHeckeAlgEquiv b K hK hπ hϖ R).symm
        (positiveParahoricHeckeElem b K R ϖ ha) =
      positiveParahoricLeviHeckeElem b K R ϖ ha :=
  (AlgEquiv.symm_apply_eq _).mpr
    (positiveParahoricLeviHeckeAlgEquiv_positiveParahoricLeviHeckeElem hK hπ hϖ R ha).symm

end Isomorphism

end TauCeti
