/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Discrete.Families
public import TauCeti.Condensed.Light.Solid.Basic

import TauCeti.Condensed.Light.Solid.Discrete

/-!
# Maps from the countable product of discrete coefficients into solid modules

Let `∏_ℕ R` be the countable product of discrete copies of the coefficient ring `R`, formed in
light condensed modules. It is light solid, as a limit of discrete modules
(`TauCeti.isLightSolid_pi_locallyConstant`). The unit vectors `e_k` form a null sequence in it,
the map `TauCeti.nullSeqToPi R : nullSeq R ⟶ ∏_ℕ R`.

When `R` is a quotient of `ℤ`, for instance the lifted integers `ULift ℤ` in any universe or
`ZMod n`, two maps from `∏_ℕ R` into a light solid module agree as soon as they agree on this null
sequence (`TauCeti.nullSeqToPi_hom_ext`). Equivalently, the map from the light solidification of
`nullSeq R` to `∏_ℕ R` induced by `nullSeqToPi R` is an epimorphism of light solid modules. This is
one half of the identification of the free light solid module on the null sequence with `∏_ℕ ℤ`,
part of Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1); the other half is that every map out of
`nullSeq R` into a light solid module extends to `∏_ℕ R`.

The proof writes every family of coefficient vectors as an infinite sum of unit vectors. Let
`n : S → ℕ^ℕ` be a locally constant family over a light profinite set `S`. Send the index
`Nat.pair k j` to `k` when `j < n_k`, and to the limit point otherwise. This reindexing is
continuous, so it turns the null sequence `(e_k)` into a family of null sequences in which `e_k`
occurs `n_k` times. The tail sums of that family exist coefficientwise in `∏_ℕ R`. Their first
term is `n`, and one minus the shift sends them to the reindexed family. After composition with a
map `f` that kills the null sequence, the tail sums therefore solve the homogeneous difference
equation, and solidity of the target forces them to vanish. In particular `f` kills `n`. Over a
quotient of `ℤ` every family of coefficient vectors is a difference of two such families.

Some hypothesis on `R` is needed. Over `ℚ` the sequences with bounded denominators form a solid
submodule of `∏_ℕ ℚ` containing the unit vectors. The quotient map onto the nonzero solid
cokernel kills the null sequence, but it is not zero.
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory LightCondensed Filter Topology OnePoint

namespace TauCeti

section Multiplicity

variable {S : Type*} [TopologicalSpace S]

/-- The reindexing of the convergent sequence that sends the index `Nat.pair k j` to `k` when
`j < n k x`, and every other index to the limit point. Each `k` is hit exactly `n k x` times. -/
private def multiplicityFun (n : ℕ → S → ℕ) (p : S × OnePoint ℕ) : OnePoint ℕ :=
  p.2.elim ∞ fun m ↦
    if (Nat.unpair m).2 < n (Nat.unpair m).1 p.1 then ((Nat.unpair m).1 : OnePoint ℕ) else ∞

/-- Near the limit point the reindexing tends to the limit point: over a compact space, only
finitely many indices reach any finite set of targets. -/
private lemma tendsto_multiplicityFun_nhds_infty [CompactSpace S] (n : ℕ → S → ℕ)
    (hn : ∀ k, IsLocallyConstant (n k)) (x : S) :
    Tendsto (multiplicityFun n) (𝓝 (x, ∞)) (𝓝 ∞) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro s ⟨-, hs⟩
  obtain ⟨K, hK⟩ := hs.finite_of_discrete.bddAbove
  -- A uniform bound for the multiplicities of the finitely many targets up to `K`.
  obtain ⟨B, hB⟩ : ∃ B, ∀ k ≤ K, ∀ x, n k x ≤ B := by
    have h k : ∃ b, ∀ x, n k x ≤ b := by
      obtain ⟨b, hb⟩ := (hn k).range_finite.bddAbove
      exact ⟨b, fun x ↦ hb ⟨x, rfl⟩⟩
    choose b hb using h
    exact ⟨(Finset.range (K + 1)).sup b, fun k hk x ↦
      (hb k x).trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))⟩
  have hN : ((↑) '' (Set.Iio ((max K B + 1) ^ 2))ᶜ ∪ {∞} : Set (OnePoint ℕ)) ∈ 𝓝 ∞ :=
    OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_discrete _, (Set.finite_Iio _).isCompact⟩
  filter_upwards [prod_mem_nhds Filter.univ_mem hN]
  rintro ⟨x', y'⟩ ⟨-, hy'⟩
  induction y' using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe m =>
    simp only [multiplicityFun, OnePoint.elim_some]
    split_ifs with hm
    · refine Or.inl ⟨_, fun hk ↦ ?_, rfl⟩
      -- An index reaching a target `k ≤ K` is `Nat.pair k j` with `j < B`, so it is small.
      have hKk := hK hk
      have hm' := Nat.pair_lt_max_add_one_sq (Nat.unpair m).1 (Nat.unpair m).2
      rw [Nat.pair_unpair] at hm'
      have : (max (Nat.unpair m).1 (Nat.unpair m).2 + 1) ^ 2 ≤ (max K B + 1) ^ 2 := by
        gcongr
        exact (hm.trans_le (hB _ hKk x')).le
      rcases hy' with ⟨m', hm'', he⟩ | he
      · cases OnePoint.coe_injective he
        exact hm'' (hm'.trans_le this)
      · exact absurd (Set.mem_singleton_iff.mp he) (OnePoint.coe_ne_infty m)
    · exact Or.inr rfl

/-- Away from the limit point the reindexing is locally constant in the parameter. -/
private lemma continuousAt_multiplicityFun_coe (n : ℕ → S → ℕ)
    (hn : ∀ k, IsLocallyConstant (n k)) (x : S) (m : ℕ) :
    ContinuousAt (multiplicityFun n) (x, (m : OnePoint ℕ)) := by
  have hopen : IsOpen ({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa using OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete {m})
  have hcont : Continuous fun x' : S ↦
      if (Nat.unpair m).2 < n (Nat.unpair m).1 x' then ((Nat.unpair m).1 : OnePoint ℕ) else ∞ :=
    ((hn _).comp fun v ↦ if (Nat.unpair m).2 < v then ((Nat.unpair m).1 : OnePoint ℕ)
      else ∞).continuous
  refine (hcont.comp continuous_fst).continuousAt.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hopen.mem_nhds rfl)]
  rintro ⟨x', y'⟩ (rfl : y' = _)
  rfl

/-- Over a compact space, locally constant multiplicities give a continuous reindexing. -/
private lemma continuous_multiplicityFun [CompactSpace S] (n : ℕ → S → ℕ)
    (hn : ∀ k, IsLocallyConstant (n k)) : Continuous (multiplicityFun n) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  induction y using OnePoint.rec with
  | infty => exact tendsto_multiplicityFun_nhds_infty n hn x
  | coe m => exact continuousAt_multiplicityFun_coe n hn x m

end Multiplicity

section TailCount

variable (R : Type*) [CommRing R]

/-- The number of `j < v` with `m ≤ Nat.pair k j`, in `R`: the tail from `m` on of the
reindexed null sequence counts the copies of `e_k` it contains. -/
private def tailCount (k m v : ℕ) : R :=
  ∑ j ∈ Finset.range v, if m ≤ Nat.pair k j then 1 else 0

private lemma tailCount_sub (k m v : ℕ) :
    tailCount R k m v - tailCount R k (m + 1) v =
      if (Nat.unpair m).1 = k ∧ (Nat.unpair m).2 < v then 1 else 0 := by
  rw [tailCount, tailCount, ← Finset.sum_sub_distrib]
  have key (j : ℕ) : Nat.pair k j = m ↔ (Nat.unpair m).1 = k ∧ j = (Nat.unpair m).2 := by
    constructor
    · rintro rfl
      simp [Nat.unpair_pair]
    · rintro ⟨h, rfl⟩
      rw [← h, Nat.pair_unpair]
  calc ∑ j ∈ Finset.range v,
        ((if m ≤ Nat.pair k j then (1 : R) else 0) - if m + 1 ≤ Nat.pair k j then 1 else 0)
      = ∑ j ∈ Finset.range v, if Nat.pair k j = m then (1 : R) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> first | omega | simp
    _ = _ := by
        simp_rw [key]
        by_cases h : (Nat.unpair m).1 = k <;> simp [h]

/-- With multiplicities `v`, one minus the shift sends the tail counts in coordinate `k` to the
coordinate `k` of the reindexed null sequence, whose term `m` is `e_{(unpair m).1}` when
`(unpair m).2 < v (unpair m).1` and zero otherwise. -/
private lemma tailCount_sub_eq_single (v : ℕ → ℕ) (k m : ℕ) :
    tailCount R k m (v k) - tailCount R k (m + 1) (v k) =
      if (Nat.unpair m).2 < v (Nat.unpair m).1 then Finsupp.single k (1 : R) (Nat.unpair m).1
      else 0 := by
  rw [tailCount_sub, Finsupp.single_apply]
  by_cases hk : k = (Nat.unpair m).1
  · subst hk
    simp
  · simp [hk, Ne.symm hk]

private lemma tailCount_zero (k v : ℕ) : tailCount R k 0 v = v := by
  simp [tailCount]

private lemma tailCount_eq_zero {k m v : ℕ} (h : Nat.pair k v ≤ m) : tailCount R k m v = 0 :=
  Finset.sum_eq_zero fun _ hj ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'
    (not_le.mpr ((Nat.pair_lt_pair_right k (Finset.mem_range.mp hj)).trans_le h))

end TailCount

variable (R : Type u) [CommRing R]

/-- The null sequence of unit vectors `e_k` in the countable product of discrete copies of `R`. -/
noncomputable def nullSeqToPi :
    nullSeq R ⟶ ∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) :=
  Pi.lift fun k ↦ (ModuleCat.nullSeqHomEquivFinsupp (ModuleCat.of R R)).symm (Finsupp.single k 1)

/-- The `k`th coordinate of the null sequence of unit vectors is the indicator of `k`. -/
@[reassoc (attr := simp)]
lemma nullSeqToPi_comp_π (k : ℕ) :
    nullSeqToPi R ≫ Pi.π _ k =
      (ModuleCat.nullSeqHomEquivFinsupp (ModuleCat.of R R)).symm (Finsupp.single k 1) :=
  Pi.lift_comp_π _ _

/-- A product of discrete light condensed modules is light solid. -/
lemma isLightSolid_pi_locallyConstant {ι : Type u} (M : ι → ModuleCat.{u} R) :
    IsLightSolid (∏ᶜ fun i ↦ (LightCondMod.LocallyConstant.functor R).obj (M i)) :=
  IsLightSolid.prop_of_isLimit (limit.isLimit _) fun i ↦
    ModuleCat.isLightSolid_locallyConstant (M i.as)

variable {R} {S : LightProfinite.{u}}

/-- The reindexing `multiplicityFun` as a family of pointed self-maps of the lifted sequence. -/
private noncomputable def multiplicityMap (n : ℕ → LocallyConstant S ℕ) :
    S ⊗ liftedSequence.{u} ⟶ liftedSequence.{u} :=
  ConcreteCategory.ofHom
    (⟨fun p : (S ⊗ liftedSequence.{u} : LightProfinite.{u}) ↦
      liftedSequenceEquiv.symm (multiplicityFun (fun k ↦ n k) (p.1, liftedSequenceEquiv p.2)),
      liftedSequenceEquiv.symm.continuous.comp
        ((continuous_multiplicityFun _ fun k ↦ (n k).isLocallyConstant).comp
          (continuous_fst.prodMk (liftedSequenceEquiv.continuous.comp continuous_snd)))⟩ :
      C((S ⊗ liftedSequence.{u} : LightProfinite.{u}), liftedSequence.{u}))

private lemma multiplicityMap_apply_infty (n : ℕ → LocallyConstant S ℕ) (x : S) :
    multiplicityMap n (x, sequenceInfty) = sequenceInfty := by
  simp [multiplicityMap, multiplicityFun]

private lemma multiplicityMap_apply_point (n : ℕ → LocallyConstant S ℕ) (x : S) (m : ℕ) :
    multiplicityMap n (x, sequencePoint m) =
      if (Nat.unpair m).2 < n (Nat.unpair m).1 x then sequencePoint (Nat.unpair m).1
      else sequenceInfty := by
  simp only [multiplicityMap, multiplicityFun, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
    liftedSequenceEquiv_apply_point, OnePoint.elim_some]
  split_ifs <;> simp

variable (R) in
/-- The tail counts of the reindexed null sequence in coordinate `k`, as a finitely supported
sequence of locally constant coefficients. -/
private noncomputable def tailFinsupp (n : ℕ → LocallyConstant S ℕ) (k : ℕ) :
    ℕ →₀ LocallyConstant S R :=
  Finsupp.ofSupportFinite (fun m ↦ (n k).map (tailCount R k m)) (by
    obtain ⟨b, hb⟩ := (n k).range_finite.bddAbove
    refine (Set.finite_Iio (Nat.pair k b)).subset fun m hm ↦
      Set.mem_Iio.mpr (not_le.mp fun h ↦ hm ?_)
    ext x
    exact tailCount_eq_zero R
      ((StrictMono.monotone (fun _ _ h ↦ Nat.pair_lt_pair_right k h) (hb ⟨x, rfl⟩)).trans h))

private lemma tailFinsupp_apply (n : ℕ → LocallyConstant S ℕ) (k m : ℕ) (x : S) :
    tailFinsupp R n k m x = tailCount R k m (n k x) := (rfl)

/-- The map from the free module on `S` to `∏_ℕ R` with the given coordinate functions. -/
private noncomputable def piSection (c : ℕ → LocallyConstant S R) :
    (free R).obj S.toCondensed ⟶
      ∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) :=
  Pi.lift fun k ↦ S.freeModuleHomEquiv.symm
    (((ModuleCat.of R R).lightLocallyConstantSectionsEquiv S).symm (c k))

private lemma piSection_sub (c c' : ℕ → LocallyConstant S R) :
    piSection (c - c') = piSection c - piSection c' := by
  refine Pi.hom_ext _ _ fun k ↦ ?_
  simp [piSection, Preadditive.sub_comp]

/-- Every map from the free module on `S` to `∏_ℕ R` is given by its coordinate functions. -/
private lemma piSection_coordinates
    (a : (free R).obj S.toCondensed ⟶
      ∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) :
    piSection (fun k ↦ (ModuleCat.of R R).lightLocallyConstantSectionsEquiv S
      (S.freeModuleHomEquiv (a ≫ Pi.π _ k))) = a := by
  refine Pi.hom_ext _ _ fun k ↦ ?_
  simp [piSection]

/-- The core of the summation argument: a map from `∏_ℕ R` into a light solid module that kills
the null sequence of unit vectors kills every family of natural-number coefficient vectors. -/
private lemma piSection_natCast_comp_eq_zero {M : LightCondMod R} (hM : IsLightSolid M)
    {f : (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶ M}
    (hf : nullSeqToPi R ≫ f = 0) (n : ℕ → LocallyConstant S ℕ) :
    piSection (fun k ↦ (n k).map (Nat.cast : ℕ → R)) ≫ f = 0 := by
  let E := ModuleCat.nullSeqDiscreteTensorHomEquivFinsupp (ModuleCat.of R R) S
  have hφ := multiplicityMap_apply_infty n
  -- The tail sums of the reindexed null sequence, coordinatewise in `∏_ℕ R`.
  let X : nullSeq R ⊗ (free R).obj S.toCondensed ⟶
      ∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) :=
    Pi.lift fun k ↦ E.symm (tailFinsupp R n k)
  -- One minus the shift sends the tail sums to the reindexed null sequence.
  have hX : X - (nullShift R ▷ _) ≫ X = nullSeqFamilyMap R (multiplicityMap n) ≫ nullSeqToPi R := by
    refine Pi.hom_ext _ _ fun k ↦ E.injective ?_
    rw [Preadditive.sub_comp, assoc, Pi.lift_comp_π, assoc, nullSeqToPi_comp_π,
      ModuleCat.nullSeqDiscreteTensorHomEquivFinsupp_difference, AddEquiv.apply_symm_apply]
    ext m x
    rw [ModuleCat.nullSeqDiscreteTensorHomEquivFinsupp_nullSeqFamilyMap_comp _ _ hφ,
      multiplicityMap_apply_point, Finsupp.oneSubShiftEquiv_apply, Finsupp.oneSubShift_apply,
      LocallyConstant.sub_apply, tailFinsupp_apply, tailFinsupp_apply,
      tailCount_sub_eq_single R (fun k ↦ n k x)]
    split_ifs
    · rw [ModuleCat.reducedLightFreeHomEquiv_nullSeqHomEquivFinsupp_symm_apply]
    · rw [ModuleCat.lightLocallyConstantSectionsEquiv_reducedLightFreeHomEquiv_sequenceInfty]
  -- The first terms of the tail sums are the coefficient vectors.
  have hhead : nullSeqHeadFamily R S ≫ X = piSection (fun k ↦ (n k).map (Nat.cast : ℕ → R)) := by
    refine Pi.hom_ext _ _ fun k ↦ ?_
    rw [assoc, Pi.lift_comp_π, piSection, Pi.lift_comp_π]
    apply S.freeModuleHomEquiv.injective
    apply ((ModuleCat.of R R).lightLocallyConstantSectionsEquiv S).injective
    ext x
    rw [← ModuleCat.nullSeqDiscreteTensorHomEquivFinsupp_apply_zero, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, tailFinsupp_apply, tailCount_zero,
      LocallyConstant.map_apply, Function.comp_apply]
  -- Solidity: the tail sums composed with `f` solve the homogeneous difference equation.
  have hXf : X ≫ f = 0 := by
    apply ((isLightSolid_iff_bijective M).mp hM S).injective
    simp only [comp_zero, sub_zero]
    rw [← assoc, ← Preadditive.sub_comp, hX, assoc, hf, comp_zero]
  rw [← hhead, assoc, hXf, comp_zero]

/-- Two maps from the countable product of discrete copies of `R` into a light solid module agree
as soon as they agree on the null sequence of unit vectors, provided `R` is a quotient of `ℤ`. -/
theorem nullSeqToPi_hom_ext (hR : Function.Surjective (Int.cast : ℤ → R)) {M : LightCondMod R}
    (hM : IsLightSolid M)
    {f g : (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶ M}
    (h : nullSeqToPi R ≫ f = nullSeqToPi R ≫ g) : f = g := by
  rw [← sub_eq_zero]
  have hd : nullSeqToPi R ≫ (f - g) = 0 := by rw [Preadditive.comp_sub, h, sub_self]
  -- Every map from a free test module to the product is killed, by splitting its integer
  -- coordinates into positive and negative parts.
  have hsec (S : LightProfinite.{u}) (a : (free R).obj S.toCondensed ⟶ _) : a ≫ (f - g) = 0 := by
    let c k := (ModuleCat.of R R).lightLocallyConstantSectionsEquiv S
      (S.freeModuleHomEquiv (a ≫ Pi.π _ k))
    let z k : LocallyConstant S ℤ := (c k).map (Function.surjInv hR)
    have hc : c = (fun k ↦ ((z k).map Int.toNat).map (Nat.cast : ℕ → R)) -
        (fun k ↦ ((z k).map fun i ↦ (-i).toNat).map (Nat.cast : ℕ → R)) := by
      ext k x
      have := congrArg (Int.cast : ℤ → R) (Int.toNat_sub_toNat_neg (Function.surjInv hR (c k x)))
      push_cast at this
      simp only [z, Pi.sub_apply, LocallyConstant.sub_apply, LocallyConstant.map_apply,
        Function.comp_apply, this, Function.surjInv_eq hR]
    have ha : piSection c = a := piSection_coordinates a
    rw [← ha, hc, piSection_sub, Preadditive.sub_comp, piSection_natCast_comp_eq_zero hM hd,
      piSection_natCast_comp_eq_zero hM hd, sub_zero]
  ext S s
  rw [← AddEquiv.apply_symm_apply (S.unop.freeModuleHomEquiv) s]
  rw [← LightProfinite.freeModuleHomEquiv_postcomp, hsec]
  simp

end TauCeti
