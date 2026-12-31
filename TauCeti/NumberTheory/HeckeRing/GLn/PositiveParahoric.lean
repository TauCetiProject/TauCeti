/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.NumberTheory.HeckeRing.ContractingSubmonoid

import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.NumberTheory.HeckeRing.Algebra
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

/-!
# The Hecke ring of the positive parahoric monoid

Let `O` be a commutative ring, `L` a commutative `O`-algebra, `b : I → β` a ranking of the indices
into blocks, `K` an ideal of `O` in its Jacobson radical and `ϖ` the image in `L` of an element `π`
of `O`. Write `𝒬 ⊆ GL_I(L)` for the image of the parahoric
`TauCeti.blockCongruenceSubgroup b ⊤ K` of integral matrices that are block upper triangular
modulo `K`, and `Δ = TauCeti.positiveParahoricMonoid b K ϖ` for the monoid of the double cosets
`𝒬 ν_a(ϖ) 𝒬` of the antitone block-central cocharacters `a`. When `(Δ, 𝒬)` is a Hecke pair, its
Hecke ring `HeckeRing Δ 𝒬 R` has the basis elements `T_a = [𝒬 ν_a(ϖ) 𝒬]`
(`TauCeti.positiveParahoricHeckeElem`), and this file proves

`T_a * T_{a'} = T_{a + a'}` (`TauCeti.positiveParahoricHeckeElem_mul`).

As the `T_a` span the Hecke ring (`TauCeti.span_range_positiveParahoricHeckeElem`), the Hecke ring
is commutative (`TauCeti.mul_comm_heckeRing_positiveParahoricMonoid`). The pair `(Δ, 𝒬)` is a
Hecke pair when every quotient of `O` by a nonzero ideal is finite, `L` is the fraction field of
`O` and `K ≠ ⊥` (`TauCeti.isHeckeTriple_positiveParahoricMonoid`), as for the valuation ring of a
nonarchimedean local field with `K` its maximal ideal.

The identity `T_a * T_{a'} = T_{a + a'}` holds because the elements `ν_a(ϖ)`, for antitone `a`, are
contracting for `𝒬` and the block upper unitriangular subgroup `N` of `GL_I(L)`
(`TauCeti.positiveCocharacterSubmonoid_le_contractingSubmonoid`): `ν_a(ϖ)` normalizes `N`,
conjugation by it maps `N ∩ 𝒬` into itself, and `𝒬 ν_a(ϖ) 𝒬 = (N ∩ 𝒬) ν_a(ϖ) 𝒬`. The double cosets
of contracting elements multiply like the elements, with multiplicity one
(`HeckeCosetModule.single_mul_single_of_mem_contractingSubmonoid`).

In the setting of Caraiani–Newton, `O` is the valuation ring of the completion of the totally real
field at a place above `p` that splits in the CM field, `K = (ϖ)`, and the ranking `b` describes the
blocks of a standard parabolic `Q` of `GL_{2n}` contained in the Siegel parabolic. Then `𝒬` is
their parahoric of type `Q` and `Δ` their monoid written `Δ^Q` with a tilde. The identity
`T_a * T_{a'} = T_{a + a'}` and the commutativity of the Hecke ring are the content of part (3) of
their Lemma 2.1.15 on the side of `(Δ, 𝒬)`; its comparison with the Hecke ring of the Levi factor
of `Q` is `TauCeti.positiveParahoricLeviHeckeAlgEquiv`.

## Main definitions

* `TauCeti.positiveParahoricHeckeElem R ϖ ha`: the basis element `T_a = [𝒬 ν_a(ϖ) 𝒬]` of the
  Hecke ring of `(Δ, 𝒬)` with coefficients in `R`.

## Main results

* `TauCeti.isHeckeTriple_positiveParahoricMonoid`: `(Δ, 𝒬)` is a Hecke pair when `O` has finite
  quotients, `L` is its fraction field and `K ≠ ⊥`.
* `TauCeti.positiveCocharacterSubmonoid_le_contractingSubmonoid`: for antitone `a`, `ν_a(ϖ)` is
  contracting for `𝒬` and the block upper unitriangular subgroup.
* `TauCeti.exists_antitone_eq_mk_blockCocharacter`: every double coset of `Δ` is `𝒬 ν_a(ϖ) 𝒬`
  for some antitone `a`.
* `TauCeti.positiveParahoricHeckeElem_mul`: `T_a * T_{a'} = T_{a + a'}`.
* `TauCeti.positiveParahoricHeckeElem_zero`: `T_0 = 1`.
* `TauCeti.span_range_positiveParahoricHeckeElem`: the `T_a` span the Hecke ring.
* `TauCeti.mul_comm_heckeRing_positiveParahoricMonoid`: the Hecke ring is commutative.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13 and Lemma 2.1.15 (the monoid `Δ^Q` and its Hecke algebra).
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4, for the decomposition of the double cosets of positive
  elements into left cosets.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1, for the Hecke ring of a Hecke pair.
-/

public section

open Matrix DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {O I β : Type*} [CommRing O] [Fintype I] [DecidableEq I] [LinearOrder β] {b : I → β}
  {K : Ideal O}

/-! ### The Hecke pair -/

section HeckePair

/-- **The positive parahoric monoid and the parahoric form a Hecke pair** when every quotient of
`O` by a nonzero ideal is finite, `L` is the fraction field of `O` and `K ≠ ⊥`: the parahoric `𝒬`
is commensurable with `GL_I(O)`, which every element of `GL_I(L)` commensurates. -/
theorem isHeckeTriple_positiveParahoricMonoid {L : Type*} [Field L] [Algebra O L]
    [IsFractionRing O L] [Ring.HasFiniteQuotients O]
    (hK : K ≠ ⊥) (ϖ : Lˣ) :
    IsHeckeTriple (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) := by
  have : Finite (O ⧸ K ⊓ ⊤) := by
    rw [inf_top_eq]
    exact Ring.HasFiniteQuotients.finiteQuotient hK
  refine .of_diagonal (fun _ ⟨q, hq, hqg⟩ ↦ hqg ▸ map_mem_positiveParahoricMonoid hq ϖ) ?_
  -- `𝒬` is commensurable with `GL_I(O) = ⊤.map f`, whose commensurator is everything.
  have hc : Subgroup.Commensurable
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      (HeckeRing.GLn.integralGL O L I) := by
    rw [HeckeRing.GLn.integralGL, MonoidHom.range_eq_map,
      Subgroup.Commensurable.map_injective_iff
        (GeneralLinearGroup.map_injective (IsFractionRing.injective O L)),
      Subgroup.Commensurable.top_right_iff]
    infer_instance
  rw [Subgroup.Commensurable.eq hc, HeckeRing.GLn.commensurator_integralGL_eq_top]
  exact fun _ _ ↦ Subgroup.mem_top _

end HeckePair

/-! ### Double cosets of positive cocharacters -/

section Cosets

variable {L : Type*} [CommRing L] [Algebra O L] {π : O} {ϖ : Lˣ} {a a' : β → ℤ}

/-- **Positive cocharacters are contracting for the parahoric.** If `K` lies in the Jacobson radical
and `ϖ` is the image of `π ∈ O`, then for antitone `a` the element `ν_a(ϖ)` is contracting for the
parahoric `𝒬` and the block upper unitriangular subgroup of `GL_I(L)`. -/
theorem positiveCocharacterSubmonoid_le_contractingSubmonoid (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) :
    positiveCocharacterSubmonoid b ϖ ≤ Subgroup.contractingSubmonoid
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      (unitriangularSubgroup b L) := by
  intro t ht
  obtain ⟨a, ha, rfl⟩ := mem_positiveCocharacterSubmonoid_iff.mp ht
  have hN : unitriangularSubgroup b O ≤ blockCongruenceSubgroup b ⊤ K :=
    (unitriangularSubgroup_le_blockTriangularGroup b).trans
      blockTriangularGroup_le_blockCongruenceSubgroup
  have hmap := map_generalLinearGroupMap_unitriangularSubgroup b (algebraMap O L)
  refine Subgroup.mem_contractingSubmonoid_iff.mpr
    ⟨blockTriangularGroup_le_normalizer_unitriangularSubgroup L b
      (leviSubgroup_le_blockTriangularGroup (blockCocharacter_mem_leviSubgroup ϖ a)), ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := hmap.ge ⟨Subgroup.map_le_range _ _ hx.1, hx.2⟩
    exact Subgroup.map_mono hN (blockCocharacter_mul_map_mul_inv_mem hπ ha hu)
  · rintro _ ⟨q, hq, rfl⟩
    -- `q ν_a(ϖ) = u ν_a(ϖ) q'` with `u` integral block upper unitriangular and `q' ∈ 𝒬`.
    obtain ⟨u, hu, q', hq', h⟩ :=
      exists_map_mul_blockCocharacter_mul_map_eq (L := L) hK hπ hq (one_mem _) ha
    have hu' := Subgroup.mem_map_of_mem (GeneralLinearGroup.map (algebraMap O L)) hu
    refine ⟨_, ⟨Subgroup.map_mono hN hu', (hmap.le hu').2⟩, q', hq', ?_⟩
    rw [map_one, mul_one] at h
    rw [mul_assoc, mul_assoc, h]
    group

/-- If `g = q₁ ν_a(ϖ) q₂` with `q₁, q₂ ∈ 𝒬`, the double coset `𝒬 g 𝒬` of `Δ` is that of
`ν_a(ϖ)`. -/
theorem mk_blockCocharacter_eq_mk_of_map_mul_mul_map_eq (ha : Antitone a)
    {g : positiveParahoricMonoid b K ϖ} {q₁ q₂ : GL I O}
    (hq₁ : q₁ ∈ blockCongruenceSubgroup b ⊤ K) (hq₂ : q₂ ∈ blockCongruenceSubgroup b ⊤ K)
    (hg : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
      GeneralLinearGroup.map (algebraMap O L) q₂ = g) :
    HeckeCoset.mk ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
        ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      HeckeCoset.mk _ _ g := by
  refine (HeckeCoset.mk_eq_mk_of_mem ?_).symm
  exact mem_doubleCoset.mpr
    ⟨_, Subgroup.mem_map_of_mem _ hq₁, _, Subgroup.mem_map_of_mem _ hq₂, hg.symm⟩

/-- **Representatives of the double cosets of `Δ`.** If `K` lies in the Jacobson radical and `ϖ`
is the image of `π ∈ O`, every double coset of `Δ` is `𝒬 ν_a(ϖ) 𝒬` for some antitone `a`. -/
theorem exists_antitone_eq_mk_blockCocharacter (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ)
    (D : HeckeCoset (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))) :
    ∃ a : β → ℤ, ∃ ha : Antitone a,
      D = HeckeCoset.mk _ _
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ := by
  obtain ⟨q₁, hq₁, q₂, hq₂, a, ha, hg⟩ :=
    (mem_positiveParahoricMonoid_iff hK hπ).mp D.rep.property
  exact ⟨a, ha, (HeckeCoset.mk_rep D).symm.trans
    (mk_blockCocharacter_eq_mk_of_map_mul_mul_map_eq ha hq₁ hq₂ hg).symm⟩

end Cosets

/-! ### The Hecke ring -/

section HeckeRing

variable {L : Type*} [CommRing L] [Algebra O L] (R : Type*) [Semiring R] {π : O} (ϖ : Lˣ)
  {a a' : β → ℤ}

variable (b K) in
/-- The basis element `T_a = [𝒬 ν_a(ϖ) 𝒬]` of the Hecke ring of the positive parahoric monoid `Δ`
and the parahoric `𝒬`, with coefficients in `R`, for an antitone cocharacter `a`. -/
noncomputable def positiveParahoricHeckeElem (ha : Antitone a) :
    HeckeRing (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) R :=
  HeckeCosetModule.single R
    (HeckeCoset.mk _ _ ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩)
    1

/-- Unfolds `TauCeti.positiveParahoricHeckeElem` to the basis element of the double coset of
`ν_a(ϖ)`. -/
theorem positiveParahoricHeckeElem_def (ha : Antitone a) :
    positiveParahoricHeckeElem b K R ϖ ha = HeckeCosetModule.single R
      (HeckeCoset.mk _ _
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩) 1 :=
  (rfl)

/-- `T_a` depends only on the exponents `a ∘ b` of the rows. -/
theorem positiveParahoricHeckeElem_congr (ha : Antitone a) (ha' : Antitone a')
    (h : a ∘ b = a' ∘ b) :
    positiveParahoricHeckeElem b K R ϖ ha = positiveParahoricHeckeElem b K R ϖ ha' := by
  rw [positiveParahoricHeckeElem_def, positiveParahoricHeckeElem_def]
  congr 1
  exact HeckeCoset.mk_congr_val (blockCocharacter_congr ϖ h)

/-- `T_0` is the identity of the Hecke ring. -/
@[simp]
theorem positiveParahoricHeckeElem_zero :
    positiveParahoricHeckeElem b K R ϖ (antitone_const : Antitone fun _ : β ↦ (0 : ℤ)) = 1 := by
  rw [positiveParahoricHeckeElem_def, HeckeCosetModule.one_def, HeckeCoset.one_def]
  congr 1
  exact HeckeCoset.mk_congr_val (by simp)

/-- **The Hecke ring is multiplicative in the cocharacter.** If `K` lies in the Jacobson radical
and `ϖ` is the image of `π ∈ O`, then `T_a * T_{a'} = T_{a + a'}` for antitone `a` and `a'`, in the
Hecke ring of the Hecke pair `(Δ, 𝒬)`. -/
theorem positiveParahoricHeckeElem_mul
    [IsHeckeTriple (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))]
    (hK : K ≤ Ring.jacobson O) (hπ : algebraMap O L π = ϖ) (ha : Antitone a) (ha' : Antitone a') :
    positiveParahoricHeckeElem b K R ϖ ha * positiveParahoricHeckeElem b K R ϖ ha' =
      positiveParahoricHeckeElem b K R ϖ (a := a + a') (ha.add ha') := by
  rw [positiveParahoricHeckeElem_def, positiveParahoricHeckeElem_def,
    positiveParahoricHeckeElem_def,
    HeckeCosetModule.single_mul_single_of_mem_contractingSubmonoid R
      (positiveCocharacterSubmonoid_le_contractingSubmonoid hK hπ
        (mem_positiveCocharacterSubmonoid_iff.mpr ⟨a, ha, rfl⟩))
      (positiveCocharacterSubmonoid_le_contractingSubmonoid hK hπ
        (mem_positiveCocharacterSubmonoid_iff.mpr ⟨a', ha', rfl⟩))]
  congr 1
  exact HeckeCoset.mk_congr_val (blockCocharacter_add ϖ a a').symm

/-- **The `T_a` span the Hecke ring.** If `K` lies in the Jacobson radical and `ϖ` is the image of
`π ∈ O`, every element of the Hecke ring of `(Δ, 𝒬)` is a linear combination of the basis elements
`T_a` with `a` antitone. -/
theorem span_range_positiveParahoricHeckeElem (hK : K ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) :
    Submodule.span R
        (Set.range fun a : {a : β → ℤ // Antitone a} ↦
          positiveParahoricHeckeElem b K R ϖ a.property) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro F
  rw [← HeckeCosetModule.sum_single R F]
  refine Submodule.finsuppSum_mem _ _ _ _ fun D _ ↦ ?_
  obtain ⟨a, ha, rfl⟩ := exists_antitone_eq_mk_blockCocharacter hK hπ D
  rw [← HeckeCosetModule.smul_single_one, ← positiveParahoricHeckeElem_def R ϖ ha]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)

/-- **The Hecke ring of the positive parahoric monoid is commutative**, if `K` lies in the Jacobson
radical and `ϖ` is the image of `π ∈ O`: by
`TauCeti.positiveParahoricHeckeElem_mul`, the basis elements `T_a` multiply like the antitone
cocharacters `a` add. -/
theorem mul_comm_heckeRing_positiveParahoricMonoid (R : Type*) [CommSemiring R]
    [IsHeckeTriple (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))]
    (hK : K ≤ Ring.jacobson O) (hπ : algebraMap O L π = ϖ)
    (x y : HeckeRing (positiveParahoricMonoid b K ϖ)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L))) R) :
    x * y = y * x := by
  have hT (a a' : {a : β → ℤ // Antitone a}) :
      Commute (positiveParahoricHeckeElem b K R ϖ a.property)
        (positiveParahoricHeckeElem b K R ϖ a'.property) := by
    rw [Commute, SemiconjBy, positiveParahoricHeckeElem_mul R ϖ hK hπ,
      positiveParahoricHeckeElem_mul R ϖ hK hπ]
    refine positiveParahoricHeckeElem_congr R ϖ _ _ ?_
    rw [add_comm a.val]
  have hspan := span_range_positiveParahoricHeckeElem (b := b) (K := K) R ϖ hK hπ
  refine (Commute.span_left (R := R) (fun _ hu ↦ ?_) x (hspan ▸ Submodule.mem_top)).eq
  refine Commute.span_right (R := R) (fun _ hv ↦ ?_) y (hspan ▸ Submodule.mem_top)
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨a', rfl⟩ := hv
  exact hT a a'

end HeckeRing

end TauCeti
