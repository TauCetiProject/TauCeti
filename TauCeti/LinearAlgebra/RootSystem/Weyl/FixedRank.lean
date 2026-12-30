/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.LinearAlgebra.Dimension.FixedSubmodule
import TauCeti.LinearAlgebra.RootSystem.DualAction
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Ranks of fixed cocharacter lattices under twists by the Weyl group

Let `P` be a root pairing with coweight space `N` and Weyl group `W`, and let `g` be an automorphism
of `P`. For `u ∈ W` this file compares the ranks of the fixed vectors `N^g` and `N^(u g)`.

If `u` is a product of `k` reflections, the two ranks differ by at most `k`, since a reflection
fixes a hyperplane. If `P` is a root datum and `g` preserves a base, then `rank N^(u g) ≤ rank N^g`:
the dominant element of the Weyl orbit of a vector fixed by `u g` is fixed by `g`.

The vectors fixed by an automorphism are written as the fixed submodule of its coweight map, which
is the inverse of its action on `N`.

## Main results

* `RootPairing.rank_fixedSubmodule_coweightMap_le_rank_mul_add_length`,
  `RootPairing.rank_fixedSubmodule_coweightMap_mul_le_rank_add_length`,
  `RootPairing.finrank_fixedSubmodule_coweightMap_le_finrank_mul_add_length` and
  `RootPairing.finrank_fixedSubmodule_coweightMap_mul_le_finrank_add_length`: **the twist by a
  product of `k` reflections changes the rank by at most `k`.**
* `RootPairing.Base.rank_fixedSubmodule_coweightMap_mul_le` and
  `RootPairing.Base.finrank_fixedSubmodule_coweightMap_mul_le`: **the twist by an element of the
  Weyl group does not increase the rank** if the automorphism preserves a base.
-/

public section

open Module Set TauCeti

universe u

namespace RootPairing

section CommRing

variable {ι R M : Type*} {N : Type u} [CommRing R] [HasRankNullity.{u} R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (g : P.Aut) {l : List ι} {u : P.weylGroup}

/-- **Each reflection in a word for `u` lowers the rank of the fixed vectors by at most one**: the
rank of the vectors fixed by `g` is at most the rank for `u g` plus the length of the word. -/
theorem rank_fixedSubmodule_coweightMap_le_rank_mul_add_length
    (h : u = (l.map (weylGroup.ofIdx P)).prod) :
    Module.rank R (LinearMap.fixedSubmodule g.coweightMap) ≤
      Module.rank R (LinearMap.fixedSubmodule (u * g : P.Aut).coweightMap) + l.length := by
  -- Over the zero ring all ranks are `1`.
  cases subsingleton_or_nontrivial R
  · simp [rank_subsingleton]
  subst h
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, Subgroup.coe_one, one_mul]
    simp
  | cons i l ih =>
    refine ih.trans ?_
    have hmul : (((weylGroup.ofIdx P i : P.Aut) *
        ((l.map (weylGroup.ofIdx P)).prod * g : P.Aut)).toHom.coweightMap) =
        ((l.map (weylGroup.ofIdx P)).prod * g : P.Aut).toHom.coweightMap ∘ₗ
          (weylGroup.ofIdx P i : P.Aut).toHom.coweightMap :=
      LinearMap.ext fun y ↦ by simp [Equiv.mul_eq_comp]
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, mul_assoc, hmul]
    push_cast [List.length_cons]
    rw [add_comm (l.length : Cardinal), ← add_assoc]
    gcongr
    refine (LinearMap.rank_fixedSubmodule_le_rank_fixedSubmodule_comp_add _
      (weylGroup.ofIdx P i : P.Aut).coweightMap).trans ?_
    refine add_le_add_right ?_ _
    -- The differences `s y - y` for the reflection `s` in `αᵢ` are multiples of `αᵢ^∨`.
    rw [LinearMap.fixedSubmodule_eq_ker, (LinearMap.quotKerEquivRange _).rank_eq]
    refine (Submodule.rank_mono (t := Submodule.span R {P.coroot i}) ?_).trans
      ((rank_span_le _).trans (by simp))
    rintro _ ⟨y, rfl⟩
    have h : (weylGroup.ofIdx P i : P.Aut).coweightMap y = P.coreflection i y := by
      rw [weylGroup.coe_ofIdx, ← Equiv.coweightEquiv_apply, Equiv.reflection_coweightEquiv]
    refine Submodule.mem_span_singleton.mpr ⟨-P.root' i y, ?_⟩
    rw [LinearMap.sub_apply, h, coreflection_apply, LinearMap.id_apply, sub_sub_cancel_left,
      neg_smul]

/-- **Each reflection in a word for `u` raises the rank of the fixed vectors by at most one**: the
rank of the vectors fixed by `u g` is at most the rank for `g` plus the length of the word. -/
theorem rank_fixedSubmodule_coweightMap_mul_le_rank_add_length
    (h : u = (l.map (weylGroup.ofIdx P)).prod) :
    Module.rank R (LinearMap.fixedSubmodule (u * g : P.Aut).coweightMap) ≤
      Module.rank R (LinearMap.fixedSubmodule g.coweightMap) + l.length := by
  have hinv : u⁻¹ = (l.reverse.map (weylGroup.ofIdx P)).prod := by
    rw [h, List.prod_inv_reverse, List.map_reverse, List.map_map]
    congr 3
    ext i : 1
    simp
  have h := rank_fixedSubmodule_coweightMap_le_rank_mul_add_length (u * g : P.Aut) hinv
  rwa [Subgroup.coe_inv, inv_mul_cancel_left, List.length_reverse] at h

/-- The bound `RootPairing.rank_fixedSubmodule_coweightMap_le_rank_mul_add_length` for `finrank`. It
holds also if the ranks are infinite. -/
theorem finrank_fixedSubmodule_coweightMap_le_finrank_mul_add_length
    (h : u = (l.map (weylGroup.ofIdx P)).prod) :
    finrank R (LinearMap.fixedSubmodule g.coweightMap) ≤
      finrank R (LinearMap.fixedSubmodule (u * g : P.Aut).coweightMap) + l.length :=
  Cardinal.toNat_le_toNat_add (rank_fixedSubmodule_coweightMap_le_rank_mul_add_length g h)
    (rank_fixedSubmodule_coweightMap_mul_le_rank_add_length g h)

/-- The bound `RootPairing.rank_fixedSubmodule_coweightMap_mul_le_rank_add_length` for `finrank`. It
holds also if the ranks are infinite. -/
theorem finrank_fixedSubmodule_coweightMap_mul_le_finrank_add_length
    (h : u = (l.map (weylGroup.ofIdx P)).prod) :
    finrank R (LinearMap.fixedSubmodule (u * g : P.Aut).coweightMap) ≤
      finrank R (LinearMap.fixedSubmodule g.coweightMap) + l.length :=
  Cardinal.toNat_le_toNat_add (rank_fixedSubmodule_coweightMap_mul_le_rank_add_length g h)
    (rank_fixedSubmodule_coweightMap_le_rank_mul_add_length g h)

end CommRing

namespace Base

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {δ : P.Aut}

/-- **If `δ` preserves a base, twisting `δ` by an element of the Weyl group does not increase the
rank of the lattice of fixed vectors.** -/
theorem rank_fixedSubmodule_coweightMap_mul_le (hδ : δ ∈ b.basedAut)
    (u : P.weylGroup) : Module.rank ℤ (LinearMap.fixedSubmodule (u * δ : P.Aut).coweightMap) ≤
      Module.rank ℤ (LinearMap.fixedSubmodule δ.coweightMap) := by
  have := b.isReduced
  have := P.flip_isReduced
  have : Finite P.flip.weylGroup := P.flip.finite_weylGroup_of_base b.flip
  have := Fintype.ofFinite P.flip.weylGroup
  set S := LinearMap.fixedSubmodule (u * δ : P.Aut).coweightMap with hS
  set T := LinearMap.fixedSubmodule δ.coweightMap with hT
  -- The dominant element of the Weyl orbit of a vector fixed by `u δ` is fixed by `δ`. So `S` is
  -- the union of the finitely many submodules `S ∩ v⁻¹ T`, for `v` in the Weyl group.
  let p (v : P.flip.weylGroup) : Submodule ℤ S :=
    T.comap ((P.flip.weylGroupRootRep v : N →ₗ[ℤ] N) ∘ₗ S.subtype)
  have hcover : ⋃ v ∈ Finset.univ, (p v : Set S) = univ := by
    refine eq_univ_of_forall fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨v, hv⟩ := P.flip.dominantRepresentative_mem_orbit b.flip y
    beta_reduce at hv
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    refine ⟨v, ?_⟩
    have hy' : weylGroupFlipEquiv P u • Equiv.autFlip P δ • y = y := by
      rw [hS, LinearMap.mem_fixedSubmodule_iff, ← Equiv.coweightEquiv_apply] at hy
      rw [Subgroup.smul_def, coe_weylGroupFlipEquiv_apply, ← mul_smul, ← map_mul,
        Equiv.autFlip_smul_coweight, LinearEquiv.symm_apply_eq, hy]
    have hd : Equiv.autFlip P δ • v • y = v • y := by
      rw [hv, ← dominantRepresentative_smul_of_mem_basedAut _ _
        (Base.autFlip_mem_basedAut_flip_iff.mpr hδ),
        ← dominantRepresentative_weylGroup_smul _ _ (weylGroupFlipEquiv P u), hy']
    rw [Equiv.autFlip_smul_coweight, LinearEquiv.symm_apply_eq, Equiv.coweightEquiv_apply,
      eq_comm] at hd
    simpa [p, hT] using hd
  -- One of them has finite index, by the lemma of B. H. Neumann, and it embeds in `T`.
  obtain ⟨v, -, hv⟩ := Submodule.exists_finiteIndex_of_cover hcover
  have : Finite (S ⧸ p v) := AddSubgroup.finite_quotient_of_finiteIndex
  have h0 : Module.rank ℤ (S ⧸ p v) = 0 := by
    rw [Module.rank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int]
    exact isAddTorsion_of_finite
  rw [← Submodule.rank_quotient_add_rank (p v), h0, zero_add]
  refine LinearMap.rank_le_of_injective
    ((P.flip.weylGroupRootRep v ∘ₗ S.subtype).restrict (p := p v) (q := T) fun _ h ↦ h) ?_
  exact fun x y h ↦ Subtype.ext <| Subtype.ext <|
    (P.flip.weylGroupRootRep.apply_bijective v).injective congr(($h : N))

/-- The bound `RootPairing.Base.rank_fixedSubmodule_coweightMap_mul_le` for `finrank`. It holds also
if the ranks are infinite. -/
theorem finrank_fixedSubmodule_coweightMap_mul_le (hδ : δ ∈ b.basedAut) (u : P.weylGroup) :
    finrank ℤ (LinearMap.fixedSubmodule (u * δ : P.Aut).coweightMap) ≤
      finrank ℤ (LinearMap.fixedSubmodule δ.coweightMap) := by
  have := b.isReduced
  obtain ⟨l, hl, -⟩ := exists_wordProd_eq_and_length_eq_ncard_inversions P b u
  have h : u = ((l.map (↑)).map (weylGroup.ofIdx P)).prod := by
    rw [List.map_map, Function.comp_def, ← b.wordProd_def, hl]
  exact Cardinal.toNat_le_toNat_add (m := 0)
    (by simpa using rank_fixedSubmodule_coweightMap_mul_le hδ u)
    (rank_fixedSubmodule_coweightMap_le_rank_mul_add_length δ h)

end Base

end RootPairing
