/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.Group.Submonoid.GroupCompletion
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.SetInterval
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.LinearAlgebra.Basis.Order

/-!
# Gordan's lemma: finiteness of preimages and saturations of submonoids

This file establishes three forms of Gordan's lemma:

* **Preimages under homomorphisms**: the preimage of a finitely generated additive submonoid under a
  homomorphism from a finitely generated commutative monoid is finitely generated, provided the
  target is cancellative (`AddSubmonoid.FG.comap`). For instance, since the nonnegative integer
  vectors form a finitely generated submonoid of `ℤⁿ`, finitely many integral linear inequalities
  on a finitely generated abelian group cut out a finitely generated additive submonoid. The proof
  uses Mathlib's `AddSubmonoid.fg_iff_exists_fin_addMonoidHom` to parametrize both monoids by finite
  products of naturals, and `AddSubmonoid.fg_eqLocusM` to impose equality of their images (the
  slack-variable form of Gordan's lemma).
* **Inequalities on a group that need not be commutative**: let `v : Z → A` be a homomorphism from
  an arbitrary group to a finitely generated abelian group. The submonoid of `Z` cut out by finitely
  many integral linear inequalities on `v z` has the same image in `A` as some finitely generated
  submonoid of it (`MonoidHom.exists_fg_forall_nonneg`). It need not be finitely generated itself,
  since it contains the kernel of `v`. The proof applies the first form to the range of `v`.
* **Bounded shifts and saturations**: for any finitely generated submonoid `T ≤ S.powSaturation`,
  finitely many elements of `T` represent every element of `T` up to a factor in `S`
  (`Submonoid.FG.exists_finset_subset_forall_exists_mul`). For a finitely generated submonoid `S` of
  a free abelian group `L`, Euclidean division of natural generator coefficients bounds
  representatives of `S.nsmulSaturation` modulo `S` inside a finite coordinate box over the basis
  support of the generators, yielding a finite set `F ⊆ S.nsmulSaturation` with
  `S.nsmulSaturation = F + S` (`AddSubmonoid.FG.exists_finset_subset_nsmulSaturation_add`).
  Consequently `S.nsmulSaturation` is finitely generated (`AddSubmonoid.FG.nsmulSaturation`), and
  for any finitely generated submonoid `S` of an arbitrary abelian group `G`, pulling back along a
  finite free presentation `(Fin n → ℤ) →+ G` shows that its saturation inside
  `AddSubgroup.closure (S : Set G)` is finitely generated
  (`AddSubmonoid.FG.nsmulSaturation_inf_closure`).

## Main results

* `AddSubmonoid.FG.comap`: preimages of finitely generated additive submonoids are finitely
  generated when the source monoid is finitely generated and the target is cancellative.
* `AddSubmonoid.fg_iInf_comap` and `AddSubmonoid.fg_iInf_comap_nonneg`: the same for finitely many
  homomorphisms at once, and for the solutions of finitely many integral linear inequalities on a
  finitely generated commutative monoid.
* `MonoidHom.exists_fg_forall_nonneg`: for a homomorphism from a group to a finitely generated
  abelian group, the elements whose image satisfies finitely many integral linear inequalities have
  the same image as a finitely generated submonoid of them.
* `Submonoid.exists_finset_inclusion_mul` and `AddSubmonoid.exists_finset_inclusion_add`:
  restricting an ambient finite translate covering of `T` over `S ≤ T` to the subtype `T`.
* `Submonoid.FG.exists_finset_subset_forall_exists_mul` and
  `AddSubmonoid.FG.exists_finset_subset_forall_exists_add`: finite set of remainders for
  `T ≤ S.powSaturation` when `T` is finitely generated.
* `AddSubmonoid.FG.exists_finset_subset_nsmulSaturation_add` and
  `AddSubmonoid.FG.exists_finset_subset_nsmulSaturation_inf_closure_add`: bounded-shift covering of
  saturations over `S`.
* `AddSubmonoid.FG.nsmulSaturation` and `AddSubmonoid.FG.nsmulSaturation_inf_closure`: Gordan's
  finiteness theorem for saturations.

## References

* W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*, Chapter 2, affine monoids and
  Gordan's lemma.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Proposition 6.1.2.
* W. Fulton, *Introduction to Toric Varieties*, §1.2, Proposition 1.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §1.2, Proposition 1.2.17.
-/

public section

/-- The preimage of a finitely generated additive submonoid of a cancellative commutative monoid
under a homomorphism from a finitely generated commutative monoid is finitely generated. -/
theorem AddSubmonoid.FG.comap {M G : Type*} [AddCommMonoid M] [AddCommMonoid G]
    [IsCancelAdd G] [AddMonoid.FG M] {P : AddSubmonoid G} (hP : P.FG) (f : M →+ G) :
    (P.comap f).FG := by
  obtain ⟨n, q, hq⟩ := AddSubmonoid.fg_iff_exists_fin_addMonoidHom.mp
    (AddMonoid.FG.fg_top (M := M))
  obtain ⟨k, g, rfl⟩ := AddSubmonoid.fg_iff_exists_fin_addMonoidHom.mp hP
  -- Pair a parameter of `M` with a slack vector parametrizing `P`, and keep the pairs whose
  -- images under `f` and `g` agree.
  let π := q.comp (AddMonoidHom.fst _ (Fin k → ℕ))
  convert (AddSubmonoid.fg_eqLocusM (f.comp π) (g.comp (.snd ..))).map π
  ext x
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := AddMonoidHom.mrange_eq_top.mp hq x
    exact ⟨(a, b), hb.symm, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha.symm⟩

/-- **Gordan's lemma for finitely many conditions.** Finitely many homomorphisms from a finitely
generated commutative monoid to cancellative commutative monoids, and a finitely generated additive
submonoid of each target, cut out a finitely generated additive submonoid. -/
theorem AddSubmonoid.fg_iInf_comap {ι M : Type*} {G : ι → Type*} [Finite ι] [AddCommMonoid M]
    [∀ i, AddCommMonoid (G i)] [∀ i, IsCancelAdd (G i)] [AddMonoid.FG M]
    {P : ∀ i, AddSubmonoid (G i)} (hP : ∀ i, (P i).FG) (f : ∀ i, M →+ G i) :
    (⨅ i, (P i).comap (f i)).FG := by
  convert (AddSubmonoid.FG.pi hP).comap (AddMonoidHom.pi f)
  ext x
  simp [AddSubmonoid.mem_iInf, AddSubmonoid.mem_pi]

/-- **Gordan's lemma for integral inequalities.** The solutions of finitely many homogeneous
integral linear inequalities in a finitely generated commutative monoid form a finitely generated
additive submonoid. -/
theorem AddSubmonoid.fg_iInf_comap_nonneg {ι M : Type*} [Finite ι] [AddCommMonoid M]
    [AddMonoid.FG M] (f : ι → M →+ ℤ) : (⨅ i, (AddSubmonoid.nonneg ℤ).comap (f i)).FG := by
  refine AddSubmonoid.fg_iInf_comap (fun _ ↦ ?_) f
  convert (AddMonoid.FG.fg_top (M := ℕ)).map (Nat.castAddMonoidHom ℤ)
  rw [← AddMonoidHom.mrange_eq_map]
  exact SetLike.coe_injective Nat.range_cast_int.symm

/-- A finitely generated submonoid of the range of a homomorphism is the image of a finitely
generated submonoid. -/
@[to_additive
/-- A finitely generated additive submonoid of the range of a homomorphism is the image of a
finitely generated additive submonoid. -/]
theorem Submonoid.FG.exists_fg_map_eq_of_le_mrange {M N : Type*} [Monoid M] [Monoid N]
    {P : Submonoid N} (hP : P.FG) {f : M →* N} (hPf : P ≤ MonoidHom.mrange f) :
    ∃ S : Submonoid M, S.FG ∧ S.map f = P := by
  obtain ⟨T, rfl, hT⟩ := (Submonoid.fg_iff P).1 hP
  obtain ⟨U, -, hU, rfl⟩ := (Set.exists_subset_image_finite_and (s := Set.univ) (f := f)
    (p := (· = T))).1 ⟨T, by simpa using Submonoid.closure_le.1 hPf, hT, rfl⟩
  exact ⟨.closure U, (Submonoid.fg_iff _).2 ⟨U, rfl, hU⟩, MonoidHom.map_mclosure f U⟩

/-- **Gordan's lemma for a homomorphism to a finitely generated abelian group.** Let
`v : Z → A` be a homomorphism from a group, not necessarily commutative, to a finitely generated
abelian group, and let `P` be the submonoid of `Z` cut out by finitely many integral linear
inequalities on `v z`. There is a finitely generated submonoid of `P` with the same image
in `A` as `P`. -/
theorem MonoidHom.exists_fg_forall_nonneg {Z A κ : Type*} [Group Z] [AddCommGroup A]
    [AddGroup.FG A] [Finite κ] (v : Z →* Multiplicative A) (f : κ → A →+ ℤ) :
    ∃ S : Submonoid Z, S.FG ∧ (∀ s ∈ S, ∀ k, 0 ≤ f k (v s).toAdd) ∧
      ∀ z, (∀ k, 0 ≤ f k (v z).toAdd) → ∃ s ∈ S, v s = v z := by
  let B : AddSubgroup A := v.range.toAddSubgroup'
  have : AddMonoid.FG B := AddGroup.fg_iff_addMonoid_fg.1 inferInstance
  let P : AddSubmonoid A :=
    (⨅ k, (AddSubmonoid.nonneg ℤ).comap ((f k).comp B.subtype)).map B.subtype
  have hP : P.FG := (AddSubmonoid.fg_iInf_comap_nonneg fun k ↦ (f k).comp B.subtype).map B.subtype
  have mem_P (x : Multiplicative A) :
      x ∈ AddSubmonoid.toSubmonoid P ↔ (∀ k, 0 ≤ f k x.toAdd) ∧ ∃ z, v z = x := by
    rw [← SetLike.mem_coe, AddSubmonoid.coe_toSubmonoid_apply, Set.mem_preimage, SetLike.mem_coe]
    simp [P, B, AddSubmonoid.mem_iInf]
  obtain ⟨S, hS, hSP⟩ := ((AddSubmonoid.fg_iff_mul_fg P).1 hP).exists_fg_map_eq_of_le_mrange
    (f := v) fun x hx ↦ ((mem_P x).1 hx).2
  have key (z : Z) : (∃ s ∈ S, v s = v z) ↔ ∀ k, 0 ≤ f k (v z).toAdd := by
    rw [← Submonoid.mem_map, hSP, mem_P]
    exact and_iff_left ⟨z, rfl⟩
  exact ⟨S, hS, fun s hs ↦ (key s).1 ⟨s, hs, rfl⟩, fun z ↦ (key z).2⟩

namespace Submonoid

/-- Given submonoids `S ≤ T` of `M`, an ambient covering of `T` by finitely many left translates
of `S` restricts to a finite covering of the subtype `T` along `Submonoid.inclusion hST`. -/
@[to_additive
/-- Given additive submonoids `S ≤ T` of `M`, an ambient covering of `T` by finitely many shifts
of `S` restricts to a finite covering of the subtype `T` along `AddSubmonoid.inclusion hST`. -/]
theorem exists_finset_inclusion_mul {M : Type*} [MulOneClass M] {S T : Submonoid M}
    (hST : S ≤ T) (hF : ∃ F : Finset M, (F : Set M) ⊆ T ∧ ∀ x ∈ T, ∃ z ∈ F, ∃ s ∈ S, x = z * s) :
    ∃ F : Finset T, ∀ x : T, ∃ z ∈ F, ∃ s : S, x = z * Submonoid.inclusion hST s := by
  classical
  obtain ⟨F, hF_sub, hF_mul⟩ := hF
  refine ⟨F.subtype (· ∈ T), fun x => ?_⟩
  obtain ⟨z, hz, s, hs, hxz⟩ := hF_mul x.val x.property
  exact ⟨⟨z, hF_sub hz⟩, Finset.mem_subtype.mpr hz, ⟨s, hs⟩, Subtype.ext hxz⟩

/-- If `T` is a finitely generated submonoid contained in `S.powSaturation`, there is a finite
subset `F ⊆ T` such that every element of `T` factors as `z * y` with `z ∈ F` and `y ∈ S`. -/
@[to_additive /-- If `T` is a finitely generated additive submonoid contained in
`S.nsmulSaturation`, there is a finite subset `F ⊆ T` such that every element of `T` decomposes as
`z + y` with `z ∈ F` and `y ∈ S`. -/]
theorem FG.exists_finset_subset_forall_exists_mul {M : Type*} [CommMonoid M]
    {S T : Submonoid M} (hT : T.FG) (hTS : T ≤ S.powSaturation) :
    ∃ F : Finset M, (F : Set M) ⊆ T ∧ ∀ x ∈ T, ∃ z ∈ F, ∃ y ∈ S, x = z * y := by
  classical
  obtain ⟨s, rfl⟩ := Submonoid.isMulFG_iff.mp hT
  choose d hd_pos hd_mem using fun a : s ↦
    Submonoid.mem_powSaturation.mp (hTS (Submonoid.subset_closure a.property))
  have : ∀ a : s, NeZero (d a) := fun a ↦ ⟨(hd_pos a).ne'⟩
  let F : Finset M :=
    Finset.univ.image fun r : (∀ a : s, Fin (d a)) ↦ ∏ a : s, (a : M) ^ (r a : ℕ)
  refine ⟨F, ?_, fun x hx ↦ ?_⟩
  · intro _ h
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp h
    exact Submonoid.prod_mem _ fun a _ ↦ pow_mem (Submonoid.subset_closure a.property) _
  · obtain ⟨c, -, rfl⟩ := Submonoid.mem_closure_finset.mp hx
    let r : ∀ a : s, Fin (d a) := fun a ↦ ⟨c a % d a, Nat.mod_lt _ (hd_pos a)⟩
    refine ⟨∏ a : s, (a : M) ^ (r a : ℕ), Finset.mem_image_of_mem _ (Finset.mem_univ r),
      ∏ a : s, ((a : M) ^ d a) ^ (c a / d a), S.prod_mem fun a _ ↦ pow_mem (hd_mem a) _, ?_⟩
    rw [← Finset.prod_attach, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← pow_mul, ← pow_add, add_comm, Nat.div_add_mod]

end Submonoid

namespace AddSubmonoid

section AmbientLattice

variable {L : Type*} [AddCommGroup L] [Module.Free ℤ L]

/-- **Bounded shifts for submonoid saturation.** If `S` is a finitely generated submonoid of a
free abelian group `L`, there is a finite subset `F ⊆ S.nsmulSaturation` such that every element of
`S.nsmulSaturation` is of the form `z + s` with `z ∈ F` and `s ∈ S`. -/
theorem FG.exists_finset_subset_nsmulSaturation_add {S : AddSubmonoid L} (hS : S.FG) :
    ∃ F : Finset L, (F : Set L) ⊆ S.nsmulSaturation ∧
      ∀ x ∈ S.nsmulSaturation, ∃ z ∈ F, ∃ s ∈ S, x = z + s := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  obtain ⟨m, g, hg⟩ := fg_iff_exists_fin_addMonoidHom.mp hS
  let a : Fin m → L := fun j => g (Pi.single j 1)
  have hg_eq (k : Fin m → ℕ) : g k = ∑ j, k j • a j := by
    simp_rw [a, ← map_nsmul, ← map_sum, ← pi_eq_sum_univ']
  let J : Finset ι := Finset.univ.biUnion fun j => (b.repr (a j)).support
  let B : ι → ℤ := fun i => ∑ j, |b.repr (a j) i|
  have hB (i : ι) (hi : i ∉ J) : B i = 0 := by
    simp only [J, Finset.mem_biUnion, Finset.mem_univ, true_and, Finsupp.mem_support_iff,
      not_exists, not_not] at hi
    simp [B, hi]
  let box : Finset (J → ℤ) := Fintype.piFinset fun i => Finset.Icc (-B i.val) (B i.val)
  have hfin : {z : L | z ∈ S.nsmulSaturation ∧ ∀ i, |b.repr z i| ≤ B i}.Finite := by
    refine box.finite_toSet.of_injOn (f := fun z (i : J) => b.repr z i.val)
      (fun z hz => Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp (hz.2 i.val)))
      fun z₁ hz₁ z₂ hz₂ heq => b.repr.injective <| Finsupp.ext fun i => ?_
    by_cases hi : i ∈ J
    · exact congrFun heq ⟨i, hi⟩
    · exact (abs_nonpos_iff.mp ((hz₁.2 i).trans_eq (hB i hi))).trans
        (abs_nonpos_iff.mp ((hz₂.2 i).trans_eq (hB i hi))).symm
  refine ⟨hfin.toFinset, fun z hz => ((Set.Finite.mem_toFinset hfin).mp hz).1, fun x hx => ?_⟩
  obtain ⟨n, hn, hnx⟩ := mem_nsmulSaturation.mp hx
  rw [← hg, AddMonoidHom.mem_mrange] at hnx
  obtain ⟨k, hk⟩ := hnx
  let q : Fin m → ℕ := fun j => k j / n
  let r : Fin m → ℕ := fun j => k j % n
  let s : L := g q
  let z : L := x - s
  have hqr : n • q + r = k := by
    ext j
    simp [q, r, Nat.div_add_mod]
  have hnz : n • z = g r := by
    have hmap := congrArg g hqr
    simp only [map_add, map_nsmul, hk] at hmap
    simp [z, s, smul_sub, ← hmap]
  have hz_sat : z ∈ S.nsmulSaturation :=
    mem_nsmulSaturation.mpr ⟨n, hn, hnz ▸ hg ▸ ⟨r, rfl⟩⟩
  have hz_bound : ∀ i, |b.repr z i| ≤ B i :=
    b.abs_repr_le_of_nsmul_eq_sum hn (fun j _ => (Nat.mod_lt _ hn).le) (hnz.trans (hg_eq r))
  exact ⟨z, (Set.Finite.mem_toFinset hfin).mpr ⟨hz_sat, hz_bound⟩,
    s, hg ▸ ⟨q, rfl⟩, (sub_add_cancel x s).symm⟩

/-- **Gordan's lemma for submonoid saturation.** In a free abelian group `L`, the saturation of any
finitely generated additive submonoid `S` is finitely generated. -/
theorem FG.nsmulSaturation {S : AddSubmonoid L} (hS : S.FG) : S.nsmulSaturation.FG := by
  classical
  obtain ⟨F, hF_sub, hF_add⟩ := hS.exists_finset_subset_nsmulSaturation_add
  obtain ⟨T, hT⟩ := isAddFG_iff.mp hS
  refine isAddFG_iff.mpr ⟨F ∪ T, le_antisymm ?_ (fun x hx => ?_)⟩
  · rw [closure_le, Finset.coe_union]
    exact Set.union_subset hF_sub (hT ▸ subset_closure |>.trans S.le_nsmulSaturation)
  · obtain ⟨z, hz, s, hs, rfl⟩ := hF_add x hx
    refine add_mem (subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ hz))) ?_
    exact closure_mono (Finset.subset_union_right (s₁ := F)) (hT ▸ hs)

end AmbientLattice

section GeneratedGroup

variable {G : Type*} [AddCommGroup G]

/-- In any abelian group `G`, the saturation of a finitely generated submonoid `S` inside
`AddSubgroup.closure (S : Set G)` is finitely generated. -/
theorem FG.nsmulSaturation_inf_closure {S : AddSubmonoid G} (hS : S.FG) :
    (S.nsmulSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid).FG := by
  obtain ⟨n, π, hπ⟩ := AddSubgroup.fg_iff_exists_fin_addMonoidHom.mp hS.addSubgroupClosure
  have hrange : AddMonoidHom.mrange π = (AddSubgroup.closure (S : Set G)).toAddSubmonoid := by
    ext x
    simp [← hπ]
  have hfg := ((hS.comap π).nsmulSaturation).map π
  rwa [S.nsmulSaturation_comap π, map_comap_eq, hrange] at hfg

/-- In any abelian group `G`, the saturation of the pullback of a finitely generated submonoid `S`
to `AddSubgroup.closure (S : Set G)` is finitely generated. -/
theorem FG.nsmulSaturation_comap_subtype_closure {S : AddSubmonoid G} (hS : S.FG) :
    (S.comap (AddSubgroup.closure (S : Set G)).subtype).nsmulSaturation.FG :=
  (isAddFG_congr S.nsmulSaturationInfClosureEquiv).mp hS.nsmulSaturation_inf_closure

/-- In any abelian group `G`, the saturation of a finitely generated submonoid `S` inside
`AddSubgroup.closure (S : Set G)` is covered by finitely many shifts of `S`. -/
theorem FG.exists_finset_subset_nsmulSaturation_inf_closure_add {S : AddSubmonoid G} (hS : S.FG) :
    ∃ F : Finset G,
      (F : Set G) ⊆ S.nsmulSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid ∧
        ∀ x ∈ S.nsmulSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid,
          ∃ z ∈ F, ∃ s ∈ S, x = z + s :=
  hS.nsmulSaturation_inf_closure.exists_finset_subset_forall_exists_add inf_le_left

end GeneratedGroup

end AddSubmonoid
