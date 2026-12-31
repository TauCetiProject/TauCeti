/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.LocallyConstant
public import TauCeti.Condensed.Light.NullSequence.Discrete.Families
public import TauCeti.Condensed.Light.Solid.Basic

import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.Monoidal
import TauCeti.Condensed.Light.NullSequence.Projective
import TauCeti.Condensed.Light.Solid.Discrete
import TauCeti.Condensed.Light.Solid.Summation

/-!
# Maps from the countable product of discrete coefficients into solid modules

Let `∏_ℕ R` be the countable product of discrete copies of the coefficient ring `R`, formed in
light condensed modules. It is light solid, as a limit of discrete modules
(`TauCeti.isLightSolid_pi_locallyConstant`). The unit vectors `e_k` form a null sequence in it,
the map `TauCeti.nullSeqToPi R : nullSeq R ⟶ ∏_ℕ R`. Read as locally constant functions, the
coordinates of its composite with a map `T ⟶ ℕ∪{∞}` are the indicator functions of the points of
the sequence
(`TauCeti.freeModuleHomLocallyConstantEquiv_free_map_comp_nullSeqToPi_π_apply`).

When `R` is a quotient of `ℤ`, for instance the lifted integers `ULift ℤ` in any universe or
`ZMod n`, restriction along this null sequence is a bijection from maps `∏_ℕ R ⟶ M` to maps
`nullSeq R ⟶ M` for every light solid module `M` (`TauCeti.nullSeqToPi_comp_bijective`). In other
words `nullSeqToPi R` exhibits `∏_ℕ R` as the light solidification of `nullSeq R`, the
identification of the free light solid module on the null sequence with `∏_ℕ ℤ` in
Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1). The two halves are:

* two maps from `∏_ℕ R` into a light solid module agree as soon as they agree on the null
  sequence (`TauCeti.nullSeqToPi_hom_ext`);
* every map from `nullSeq R` into a light solid module extends to `∏_ℕ R`
  (`TauCeti.exists_nullSeqToPi_comp_eq`).

The product `∏_ℕ R` is not the discrete module on the product module: when `R` is nontrivial, the
comparison map from the latter is not an epimorphism
(`TauCeti.not_epi_piComparison_locallyConstant`), since the null sequence of unit vectors does not
lift to a discrete module, where null sequences have finitely supported coefficients. Its cokernel
receives no nonzero map from the discrete module `R`
(`TauCeti.hom_cokernel_piComparison_locallyConstant_eq_zero`).

Uniqueness writes every family of coefficient vectors as an infinite sum of unit vectors. Let
`n : S → ℕ^ℕ` be a family over a light profinite set `S` for which each coordinate `n_k : S → ℕ` is
locally constant; `n` itself need not be locally constant, and can take infinitely many values. Send
the index `Nat.pair k j` to `k` when `j < n_k`, and to the limit point otherwise. This reindexing is
continuous, so it turns the null sequence `(e_k)` into a family of null sequences in which `e_k`
occurs `n_k` times. The tail sums of that family exist coefficientwise in `∏_ℕ R`. Their first
term is `n`, and one minus the shift sends them to the reindexed family. After composition with a
map `f` that kills the null sequence, the tail sums therefore solve the homogeneous difference
equation, and solidity of the target forces them to vanish. In particular `f` kills `n`. Over a
quotient of `ℤ` every family of coefficient vectors is a difference of two such families.

Existence uses the same sums inside the target. Let `y` be the null sequence in a light solid
module `M` that represents a map `nullSeq R ⟶ M`. For multiplicities `n` over `S`, each `n_m`
locally constant, form `∑_m n_m • y_m` in `M` as a double sum (`TauCeti.IsLightSolid.sum`): for each
`m` the sum of `n_m` copies of `y_m`, then the sum over `m`. This is additive in `n`. The
`n_m + n'_m` copies split into the first `n_m` and the remaining `n'_m`, and interchanging the sum
over the positions of the remaining copies with the sum over the copies themselves
(`TauCeti.IsLightSolid.sum_sum_sub_map_natShift`) moves them back to the start. Over a quotient of
`ℤ` these sums define a linear map on the sections of `∏_ℕ R`, natural in `S`, which sends the unit
vectors to `y`.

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

/-- Over a compact space, multiplicities `n k` that are locally constant for each `k` give a
continuous reindexing. -/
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
  · simp [Ne.symm hk]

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

/-- The comparison map from the discrete module on the product `∏_ℕ R` to the product of the
discrete modules `R`, formed in light condensed modules, is not an epimorphism when `R` is
nontrivial. -/
theorem not_epi_piComparison_locallyConstant [Nontrivial R] :
    ¬ Epi (piComparison (LightCondMod.LocallyConstant.functor R) fun _ : ℕ ↦ ModuleCat.of R R) := by
  intro _
  -- The null-sequence module is projective, so the null sequence of unit vectors lifts to the
  -- discrete module, where it has finitely supported coefficients.
  have hℓ := Projective.factorThru_comp (nullSeqToPi R)
    (piComparison (LightCondMod.LocallyConstant.functor R) fun _ : ℕ ↦ ModuleCat.of R R)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (ModuleCat.nullSeqHomEquivFinsupp _
    (Projective.factorThru (nullSeqToPi R)
      (piComparison (LightCondMod.LocallyConstant.functor R) fun _ : ℕ ↦ ModuleCat.of R R))).support
  -- The `n`th coefficient of the lift is `0`, while its image in the `n`th coordinate is the unit
  -- vector at `n`.
  have h := DFunLike.congr_fun (congrArg (fun g ↦ (ModuleCat.of R R).nullSeqHomEquivFinsupp
    (g ≫ Pi.π _ n)) hℓ) n
  rw [Category.assoc, piComparison_comp_π, ModuleCat.nullSeqHomEquivFinsupp_postcomp,
    nullSeqToPi_comp_π, AddEquiv.apply_symm_apply, Finsupp.mapRange_apply,
    Finsupp.notMem_support_iff.mp hn, map_zero, Finsupp.single_eq_same] at h
  exact zero_ne_one h

/-- Every map from the discrete module `R` to the cokernel of the comparison map from the
discrete module on `∏_ℕ R` to the product of the discrete modules `R` is zero. -/
theorem hom_cokernel_piComparison_locallyConstant_eq_zero
    (g : (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) ⟶
      cokernel (piComparison (LightCondMod.LocallyConstant.functor R)
        fun _ : ℕ ↦ ModuleCat.of R R)) :
    g = 0 := by
  -- Lift `g` to the product, as the discrete module `R` is projective. Since the discrete module
  -- functor is fully faithful, the lift factors through the comparison map.
  obtain ⟨g', rfl⟩ : ∃ g', g' ≫ cokernel.π _ = g := ⟨_, Projective.factorThru_comp _ _⟩
  have hg' : (LightCondMod.LocallyConstant.functor R).map
      (Pi.lift fun n ↦ (LightCondMod.LocallyConstant.functor R).preimage (g' ≫ Pi.π _ n)) ≫
        piComparison _ _ = g' := by
    rw [map_lift_piComparison]
    exact Pi.hom_ext _ _ fun n ↦ by rw [Pi.lift_comp_π, Functor.map_preimage]
  rw [← hg', Category.assoc, cokernel.condition, comp_zero]

open Classical LightProfinite in
/-- The coordinates of the composite of a map to the null sequence with `nullSeqToPi` are the
indicator functions of the points of the null sequence. -/
lemma freeModuleHomLocallyConstantEquiv_free_map_comp_nullSeqToPi_π_apply
    {T : LightProfinite.{u}} (h : T ⟶ liftedSequence.{u}) (j : ℕ) (x : T) :
    T.freeModuleHomLocallyConstantEquiv _ ((free R).map (lightProfiniteToLightCondSet.map h) ≫
      (toReducedLightFree R).app (Under.mk inftyPoint.{u}) ≫ nullSeqToPi R ≫ Pi.π _ j) x =
      if h x = sequencePoint j then 1 else 0 := by
  rw [freeModuleHomLocallyConstantEquiv_comp, nullSeqToPi_comp_π,
    ← (reducedLightFreeHomEquiv R _ _).symm_apply_apply
      ((ModuleCat.nullSeqHomEquivFinsupp _).symm _),
    toReducedLightFree_comp_reducedLightFreeHomEquiv_symm, freeModuleHomLocallyConstantEquiv_apply]
  simp only [Under.mk_right, AddEquiv.apply_symm_apply]
  generalize h x = c
  induction c using liftedSequence_cases with
  | hpoint n =>
    refine (ModuleCat.reducedLightFreeHomEquiv_nullSeqHomEquivFinsupp_symm_apply _ _ n).trans ?_
    simp only [Finsupp.single_apply, sequencePoint_inj, eq_comm]
  | hinfty =>
    exact (ModuleCat.lightLocallyConstantSectionsEquiv_reducedLightFreeHomEquiv_sequenceInfty _
      _).trans (ite_eq_right (sequenceInfty_ne_sequencePoint j)).symm

/-- A product of discrete light condensed modules is light solid. -/
lemma isLightSolid_pi_locallyConstant {ι : Type*} (M : ι → ModuleCat.{u} R)
    [HasProduct fun i ↦ (LightCondMod.LocallyConstant.functor R).obj (M i)] :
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
      sub_apply, tailFinsupp_apply, tailFinsupp_apply,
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
      simp only [z, Pi.sub_apply, sub_apply, LocallyConstant.map_apply,
        Function.comp_apply, this, Function.surjInv_eq hR]
    have ha : piSection c = a := piSection_coordinates a
    rw [← ha, hc, piSection_sub, Preadditive.sub_comp, piSection_natCast_comp_eq_zero hM hd,
      piSection_natCast_comp_eq_zero hM hd, sub_zero]
  ext S s
  rw [← AddEquiv.apply_symm_apply (S.unop.freeModuleHomEquiv) s]
  rw [← LightProfinite.freeModuleHomEquiv_postcomp, hsec]
  simp

end TauCeti

namespace TauCeti

open CartesianMonoidalCategory Opposite LightProfinite

variable {R : Type u} [CommRing R] {M : LightCondMod R}

section Restrict

/-- A subset of `ℕ∪{∞} × Y` is clopen if its first coordinates are bounded finite points and its
slices over them are clopen. -/
private lemma isClopen_of_bounded {Y : LightProfinite.{u}}
    {A : Set (liftedSequence.{u} ⊗ Y : LightProfinite.{u})} (N : ℕ)
    (hN : ∀ i y, prodMk i y ∈ A → ∃ j ≤ N, i = sequencePoint j)
    (hA : ∀ j, IsClopen {y : Y | prodMk (sequencePoint j) y ∈ A}) : IsClopen A := by
  have h : A = ⋃ j ∈ Finset.range (N + 1), (fst liftedSequence Y) ⁻¹' {sequencePoint j} ∩
      (snd liftedSequence Y) ⁻¹' {y | prodMk (sequencePoint j) y ∈ A} := by
    ext p
    induction p using prodMk_induction with | h i y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      fst_prodMk, snd_prodMk, Set.mem_ofPred_eq, Finset.mem_range, exists_prop]
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := hN i y h
      exact ⟨j, by omega, rfl, h⟩
    · rintro ⟨j, -, rfl, h⟩
      exact h
  rw [h]
  exact isClopen_biUnion_finset fun j _ ↦
    ((isClopen_singleton_sequencePoint j).preimage (fst liftedSequence Y).hom.hom.continuous).inter
      ((hA j).preimage (snd liftedSequence Y).hom.hom.continuous)

open Classical in
/-- The family `g` on the locus where `P` holds, and the copy of the parameter at infinity
elsewhere. -/
private noncomputable def seqRestrict {W Y : LightProfinite.{u}} (g : W ⟶ liftedSequence.{u} ⊗ Y)
    (P : W → Prop)
    (hP : ∀ k, IsClopen {w | P w ∧ fst liftedSequence Y (g w) = sequencePoint k}) :
    W ⟶ liftedSequence.{u} ⊗ Y :=
  lift (ConcreteCategory.ofHom (⟨fun w ↦ if P w then fst liftedSequence Y (g w) else sequenceInfty,
    continuous_of_isClopen_preimage_sequencePoint fun k ↦ by
      convert hP k using 1
      ext w
      by_cases h : P w <;> simp [h, (sequencePoint_ne_sequenceInfty k).symm]⟩ :
      C(W, liftedSequence.{u}))) (g ≫ snd _ _)

open Classical in
private lemma seqRestrict_apply {W Y : LightProfinite.{u}} (g : W ⟶ liftedSequence.{u} ⊗ Y)
    (P : W → Prop)
    (hP : ∀ k, IsClopen {w | P w ∧ fst liftedSequence Y (g w) = sequencePoint k}) (w : W) :
    seqRestrict g P hP w =
      if P w then g w else prodMk sequenceInfty (snd liftedSequence Y (g w)) := by
  rw [seqRestrict, LightProfinite.lift_apply]
  split_ifs with h
  · simp only [ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk, h, ↓reduceIte,
      ConcreteCategory.comp_apply]
    generalize g w = p
    induction p using prodMk_induction with | h a b
    rw [fst_prodMk, snd_prodMk]
  · simp [h]

variable {X : LightProfinite.{u}}

/-- The points `(r, m, x)` of `ℕ∪{∞} × ℕ∪{∞} × X` with finite `r` and `m` satisfying `Q r m x`. -/
private def restrictSet₂ (Q : ℕ → ℕ → X → Prop) :
    Set (liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ X) : LightProfinite.{u}) :=
  {p | ∃ r m, fst liftedSequence (liftedSequence ⊗ X) p = sequencePoint r ∧
    fst liftedSequence X (snd liftedSequence (liftedSequence ⊗ X) p) = sequencePoint m ∧
    Q r m (snd liftedSequence X (snd liftedSequence (liftedSequence ⊗ X) p))}

@[simp]
private lemma prodMk_mem_restrictSet₂ (Q : ℕ → ℕ → X → Prop) (r m : liftedSequence.{u}) (x : X) :
    prodMk r (prodMk m x) ∈ restrictSet₂ Q ↔
      ∃ r' m', r = sequencePoint r' ∧ m = sequencePoint m' ∧ Q r' m' x := by
  simp [restrictSet₂]

private lemma isClopen_restrictSet₂ (Q : ℕ → ℕ → X → Prop)
    (hQ : ∀ r m, IsClopen {x | Q r m x}) (hb : ∀ m, ∃ N, ∀ r x, Q r m x → r ≤ N) (k : ℕ) :
    IsClopen {p | p ∈ restrictSet₂.{u} Q ∧ fst liftedSequence X
      (snd liftedSequence (liftedSequence ⊗ X) p) = sequencePoint k} := by
  obtain ⟨N, hN⟩ := hb k
  refine isClopen_of_bounded N (fun i y h ↦ ?_) fun j ↦ ?_
  · induction y using prodMk_induction with | h m x
    simp only [Set.mem_ofPred_eq, prodMk_mem_restrictSet₂, snd_prodMk, fst_prodMk] at h
    obtain ⟨⟨r, m', rfl, rfl, hQ⟩, hk⟩ := h
    cases sequencePoint_injective hk
    exact ⟨r, hN r _ hQ, rfl⟩
  · refine isClopen_of_bounded k (fun i y h ↦ ⟨k, le_rfl, by simpa using h.2⟩) fun l ↦ ?_
    by_cases hl : l = k
    · subst hl
      convert hQ j l using 1
      ext x
      simp
    · convert isClopen_empty (X := X) using 1
      ext x
      simp [hl]

/-- The family on `ℕ∪{∞} × ℕ∪{∞} × X` that is `(m, x)` at `(r, m, x)` when `r` and `m` are finite
with `Q r m x`, and the point `(∞, x)` elsewhere. -/
private noncomputable def restrict₂ (Q : ℕ → ℕ → X → Prop)
    (hQ : ∀ r m, IsClopen {x | Q r m x}) (hb : ∀ m, ∃ N, ∀ r x, Q r m x → r ≤ N) :
    liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ X) ⟶ liftedSequence.{u} ⊗ X :=
  seqRestrict (snd _ _) (· ∈ restrictSet₂ Q) (isClopen_restrictSet₂ Q hQ hb)

variable {Q : ℕ → ℕ → X → Prop} {hQ : ∀ r m, IsClopen {x | Q r m x}}
  {hb : ∀ m, ∃ N, ∀ r x, Q r m x → r ≤ N}

open Classical in
private lemma restrict₂_apply_point (r m : ℕ) (x : X) :
    restrict₂ Q hQ hb (prodMk (sequencePoint r) (prodMk (sequencePoint m) x)) =
      if Q r m x then prodMk (sequencePoint m) x else prodMk sequenceInfty x := by
  rw [restrict₂, seqRestrict_apply]
  by_cases h : Q r m x
  · rw [ite_eq_left (by simpa using h), ite_eq_left h, snd_prodMk]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, snd_prodMk, snd_prodMk]

private lemma restrict₂_apply_of_infty (r m : liftedSequence.{u}) (x : X)
    (h : r = sequenceInfty ∨ m = sequenceInfty) :
    restrict₂ Q hQ hb (prodMk r (prodMk m x)) = prodMk sequenceInfty x := by
  rw [restrict₂, seqRestrict_apply, ite_eq_right, snd_prodMk, snd_prodMk]
  rcases h with rfl | rfl <;> simp

/-- The family on `ℕ∪{∞} × ℕ∪{∞} × ℕ∪{∞} × X` that is `(m, x)` at `(r, s, m, x)` when `r`, `s`
and `m` are finite with `Q r s m x`, and the point `(∞, x)` elsewhere. -/
private noncomputable def restrict₃ (Q : ℕ → ℕ → ℕ → X → Prop)
    (hQ : ∀ r s m, IsClopen {x | Q r s m x})
    (hb : ∀ m, ∃ N, ∀ r s x, Q r s m x → r ≤ N ∧ s ≤ N) :
    liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ X)) ⟶
      liftedSequence.{u} ⊗ X :=
  seqRestrict (snd _ _ ≫ snd _ _)
    (fun p ↦ ∃ r, fst liftedSequence (liftedSequence ⊗ (liftedSequence ⊗ X)) p = sequencePoint r ∧
      snd liftedSequence (liftedSequence ⊗ (liftedSequence ⊗ X)) p ∈ restrictSet₂ (Q r))
    fun k ↦ by
      obtain ⟨N, hN⟩ := hb k
      refine isClopen_of_bounded N (fun i y h ↦ ?_) fun j ↦ ?_
      · induction y using prodMk_induction with | h s y
        induction y using prodMk_induction with | h m x
        simp only [Set.mem_ofPred_eq, fst_prodMk, snd_prodMk, prodMk_mem_restrictSet₂,
          ConcreteCategory.comp_apply] at h
        obtain ⟨⟨r, rfl, s', m', rfl, rfl, hQ⟩, hk⟩ := h
        cases sequencePoint_injective hk
        exact ⟨r, (hN r s' _ hQ).1, rfl⟩
      · convert isClopen_restrictSet₂ (Q j) (hQ j) (fun m ↦ ?_) k using 1
        · ext y
          simp
        · obtain ⟨N', hN'⟩ := hb m
          exact ⟨N', fun s x h ↦ (hN' j s x h).2⟩

variable {Q₃ : ℕ → ℕ → ℕ → X → Prop} {hQ₃ : ∀ r s m, IsClopen {x | Q₃ r s m x}}
  {hb₃ : ∀ m, ∃ N, ∀ r s x, Q₃ r s m x → r ≤ N ∧ s ≤ N}

open Classical in
private lemma restrict₃_apply_point (r s m : ℕ) (x : X) :
    restrict₃ Q₃ hQ₃ hb₃
        (prodMk (sequencePoint r) (prodMk (sequencePoint s) (prodMk (sequencePoint m) x))) =
      if Q₃ r s m x then prodMk (sequencePoint m) x else prodMk sequenceInfty x := by
  rw [restrict₃, seqRestrict_apply]
  by_cases h : Q₃ r s m x
  · rw [ite_eq_left (by simpa using h), ite_eq_left h, ConcreteCategory.comp_apply, snd_prodMk,
      snd_prodMk]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, ConcreteCategory.comp_apply, snd_prodMk,
      snd_prodMk, snd_prodMk]

private lemma restrict₃_apply_of_infty (r s m : liftedSequence.{u}) (x : X)
    (h : r = sequenceInfty ∨ s = sequenceInfty ∨ m = sequenceInfty) :
    restrict₃ Q₃ hQ₃ hb₃ (prodMk r (prodMk s (prodMk m x))) = prodMk sequenceInfty x := by
  rw [restrict₃, seqRestrict_apply, ite_eq_right, ConcreteCategory.comp_apply, snd_prodMk,
    snd_prodMk, snd_prodMk]
  rcases h with rfl | rfl | rfl <;> simp

end Restrict

section Multiplicity

variable {X : LightProfinite.{u}}

/-- The family `(r, m, x) ↦ (m, x)` for `r < n_m(x)`: for each `m`, the null sequence with
`n_m(x)` copies of the `m`th term. -/
private noncomputable def multMap (n : ℕ → LocallyConstant X ℕ) :
    liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ X) ⟶ liftedSequence.{u} ⊗ X :=
  restrict₂ (fun r m x ↦ r < n m x)
    (fun r m ↦ (isClopen_discrete {v : ℕ | r < v}).preimage (n m).continuous)
    fun m ↦ Exists.imp (fun _ hB _ x h ↦ (h.trans_le (hB ⟨x, rfl⟩)).le)
      (n m).range_finite.bddAbove

@[simp]
private lemma multMap_apply_point (n : ℕ → LocallyConstant X ℕ) (r m : ℕ) (x : X) :
    multMap n (prodMk (sequencePoint r) (prodMk (sequencePoint m) x)) =
      if r < n m x then prodMk (sequencePoint m) x else prodMk sequenceInfty x :=
  (restrict₂_apply_point r m x).trans (ite_congr rfl (fun _ ↦ rfl) fun _ ↦ rfl)

@[simp]
private lemma multMap_apply_infty_left (n : ℕ → LocallyConstant X ℕ)
    (m : liftedSequence.{u}) (x : X) :
    multMap n (prodMk sequenceInfty (prodMk m x)) = prodMk sequenceInfty x :=
  restrict₂_apply_of_infty _ _ x (Or.inl rfl)

@[simp]
private lemma multMap_apply_infty_mid (n : ℕ → LocallyConstant X ℕ)
    (r : liftedSequence.{u}) (x : X) :
    multMap n (prodMk r (prodMk sequenceInfty x)) = prodMk sequenceInfty x :=
  restrict₂_apply_of_infty _ _ x (Or.inr rfl)

/-- The family `(r, m, x) ↦ (m, x)` for `n_m(x) ≤ r < n_m(x) + n'_m(x)`. -/
private noncomputable def shiftedMultMap (n n' : ℕ → LocallyConstant X ℕ) :
    liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ X) ⟶ liftedSequence.{u} ⊗ X :=
  restrict₂ (fun r m x ↦ n m x ≤ r ∧ r < n m x + n' m x)
    (fun r m ↦ (isClopen_discrete {v : ℕ × ℕ | v.1 ≤ r ∧ r < v.1 + v.2}).preimage
      ((n m).continuous.prodMk (n' m).continuous))
    fun m ↦ Exists.imp (fun _ hB _ x h ↦
      (h.2.trans_le (hB ⟨x, rfl⟩)).le)
      (n m + n' m).range_finite.bddAbove

@[simp]
private lemma shiftedMultMap_apply_point (n n' : ℕ → LocallyConstant X ℕ) (r m : ℕ) (x : X) :
    shiftedMultMap n n' (prodMk (sequencePoint r) (prodMk (sequencePoint m) x)) =
      if n m x ≤ r ∧ r < n m x + n' m x then prodMk (sequencePoint m) x
      else prodMk sequenceInfty x :=
  (restrict₂_apply_point r m x).trans (ite_congr rfl (fun _ ↦ rfl) fun _ ↦ rfl)

@[simp]
private lemma shiftedMultMap_apply_infty_left (n n' : ℕ → LocallyConstant X ℕ)
    (m : liftedSequence.{u}) (x : X) :
    shiftedMultMap n n' (prodMk sequenceInfty (prodMk m x)) = prodMk sequenceInfty x :=
  restrict₂_apply_of_infty _ _ x (Or.inl rfl)

@[simp]
private lemma shiftedMultMap_apply_infty_mid (n n' : ℕ → LocallyConstant X ℕ)
    (r : liftedSequence.{u}) (x : X) :
    shiftedMultMap n n' (prodMk r (prodMk sequenceInfty x)) = prodMk sequenceInfty x :=
  restrict₂_apply_of_infty _ _ x (Or.inr rfl)

/-- An upper bound for the values of `n + n'` bounds `n x + n' x` at every point. -/
private lemma add_le_of_mem_upperBounds_range {n n' : LocallyConstant X ℕ} {B : ℕ}
    (hB : B ∈ upperBounds (Set.range (n + n'))) (x : X) : n x + n' x ≤ B := by
  simpa only [add_apply] using hB ⟨x, rfl⟩

/-- The family `(r, s, m, x) ↦ (m, x)` for `n_m(x) + s ≤ r < n_m(x) + n'_m(x)`: the tail of
`shiftedMultMap` from its `s`th copy on. -/
private noncomputable def shiftedMultTailMap (n n' : ℕ → LocallyConstant X ℕ) :
    liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ X)) ⟶
      liftedSequence.{u} ⊗ X :=
  restrict₃ (fun r s m x ↦ n m x + s ≤ r ∧ r < n m x + n' m x)
    (fun r s m ↦ (isClopen_discrete {v : ℕ × ℕ | v.1 + s ≤ r ∧ r < v.1 + v.2}).preimage
      ((n m).continuous.prodMk (n' m).continuous))
    fun m ↦ Exists.imp (fun _ hB _ _ x h ↦ by
      have := add_le_of_mem_upperBounds_range hB x
      omega) (n m + n' m).range_finite.bddAbove

@[simp]
private lemma shiftedMultTailMap_apply_point (n n' : ℕ → LocallyConstant X ℕ) (r s m : ℕ) (x : X) :
    shiftedMultTailMap n n'
        (prodMk (sequencePoint r) (prodMk (sequencePoint s) (prodMk (sequencePoint m) x))) =
      if n m x + s ≤ r ∧ r < n m x + n' m x then prodMk (sequencePoint m) x
      else prodMk sequenceInfty x :=
  (restrict₃_apply_point r s m x).trans (ite_congr rfl (fun _ ↦ rfl) fun _ ↦ rfl)

@[simp]
private lemma shiftedMultTailMap_apply_infty₁ (n n' : ℕ → LocallyConstant X ℕ)
    (s m : liftedSequence.{u}) (x : X) :
    shiftedMultTailMap n n' (prodMk sequenceInfty (prodMk s (prodMk m x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inl rfl)

@[simp]
private lemma shiftedMultTailMap_apply_infty₂ (n n' : ℕ → LocallyConstant X ℕ)
    (r m : liftedSequence.{u}) (x : X) :
    shiftedMultTailMap n n' (prodMk r (prodMk sequenceInfty (prodMk m x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inr (Or.inl rfl))

@[simp]
private lemma shiftedMultTailMap_apply_infty₃ (n n' : ℕ → LocallyConstant X ℕ)
    (r s : liftedSequence.{u}) (x : X) :
    shiftedMultTailMap n n' (prodMk r (prodMk s (prodMk sequenceInfty x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inr (Or.inr rfl))

/-- The family `(r, s, m, x) ↦ (m, x)` for `r = n_m(x) + s` and `s < n'_m(x)`: the `s`th copy
in `shiftedMultMap`. -/
private noncomputable def shiftedMultStepMap (n n' : ℕ → LocallyConstant X ℕ) :
    liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ X)) ⟶
      liftedSequence.{u} ⊗ X :=
  restrict₃ (fun r s m x ↦ r = n m x + s ∧ s < n' m x)
    (fun r s m ↦ (isClopen_discrete {v : ℕ × ℕ | r = v.1 + s ∧ s < v.2}).preimage
      ((n m).continuous.prodMk (n' m).continuous))
    fun m ↦ Exists.imp (fun _ hB _ _ x h ↦ by
      have := add_le_of_mem_upperBounds_range hB x
      omega) (n m + n' m).range_finite.bddAbove

@[simp]
private lemma shiftedMultStepMap_apply_point (n n' : ℕ → LocallyConstant X ℕ) (r s m : ℕ) (x : X) :
    shiftedMultStepMap n n'
        (prodMk (sequencePoint r) (prodMk (sequencePoint s) (prodMk (sequencePoint m) x))) =
      if r = n m x + s ∧ s < n' m x then prodMk (sequencePoint m) x else prodMk sequenceInfty x :=
  (restrict₃_apply_point r s m x).trans (ite_congr rfl (fun _ ↦ rfl) fun _ ↦ rfl)

@[simp]
private lemma shiftedMultStepMap_apply_infty₁ (n n' : ℕ → LocallyConstant X ℕ)
    (s m : liftedSequence.{u}) (x : X) :
    shiftedMultStepMap n n' (prodMk sequenceInfty (prodMk s (prodMk m x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inl rfl)

@[simp]
private lemma shiftedMultStepMap_apply_infty₂ (n n' : ℕ → LocallyConstant X ℕ)
    (r m : liftedSequence.{u}) (x : X) :
    shiftedMultStepMap n n' (prodMk r (prodMk sequenceInfty (prodMk m x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inr (Or.inl rfl))

@[simp]
private lemma shiftedMultStepMap_apply_infty₃ (n n' : ℕ → LocallyConstant X ℕ)
    (r s : liftedSequence.{u}) (x : X) :
    shiftedMultStepMap n n' (prodMk r (prodMk s (prodMk sequenceInfty x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inr (Or.inr rfl))

/-- The family `(r, s, m, x) ↦ (m, x)` for `r ≤ n_m(x) + s` and `s < n'_m(x)`: the tail sums
of `shiftedMultStepMap`, as a family of single copies. -/
private noncomputable def shiftedMultHeadMap (n n' : ℕ → LocallyConstant X ℕ) :
    liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ (liftedSequence.{u} ⊗ X)) ⟶
      liftedSequence.{u} ⊗ X :=
  restrict₃ (fun r s m x ↦ r ≤ n m x + s ∧ s < n' m x)
    (fun r s m ↦ (isClopen_discrete {v : ℕ × ℕ | r ≤ v.1 + s ∧ s < v.2}).preimage
      ((n m).continuous.prodMk (n' m).continuous))
    fun m ↦ Exists.imp (fun _ hB _ _ x h ↦ by
      have := add_le_of_mem_upperBounds_range hB x
      omega) (n m + n' m).range_finite.bddAbove

@[simp]
private lemma shiftedMultHeadMap_apply_point (n n' : ℕ → LocallyConstant X ℕ) (r s m : ℕ) (x : X) :
    shiftedMultHeadMap n n'
        (prodMk (sequencePoint r) (prodMk (sequencePoint s) (prodMk (sequencePoint m) x))) =
      if r ≤ n m x + s ∧ s < n' m x then prodMk (sequencePoint m) x else prodMk sequenceInfty x :=
  (restrict₃_apply_point r s m x).trans (ite_congr rfl (fun _ ↦ rfl) fun _ ↦ rfl)

@[simp]
private lemma shiftedMultHeadMap_apply_infty₁ (n n' : ℕ → LocallyConstant X ℕ)
    (s m : liftedSequence.{u}) (x : X) :
    shiftedMultHeadMap n n' (prodMk sequenceInfty (prodMk s (prodMk m x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inl rfl)

@[simp]
private lemma shiftedMultHeadMap_apply_infty₂ (n n' : ℕ → LocallyConstant X ℕ)
    (r m : liftedSequence.{u}) (x : X) :
    shiftedMultHeadMap n n' (prodMk r (prodMk sequenceInfty (prodMk m x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inr (Or.inl rfl))

@[simp]
private lemma shiftedMultHeadMap_apply_infty₃ (n n' : ℕ → LocallyConstant X ℕ)
    (r s : liftedSequence.{u}) (x : X) :
    shiftedMultHeadMap n n' (prodMk r (prodMk s (prodMk sequenceInfty x))) =
      prodMk sequenceInfty x :=
  restrict₃_apply_of_infty _ _ _ x (Or.inr (Or.inr rfl))

end Multiplicity

section MultSum

variable {X : LightProfinite.{u}}

/-- Restricting a family of null sequences along `g ≫ f` gives zero when `f ∘ g` lands at
infinity. -/
private lemma map_map_eq_zero {Y W W' : LightProfinite.{u}}
    {y : M.obj.obj (op (liftedSequence ⊗ Y))} (hy : M.obj.map (inftyPoint ▷ Y).op y = 0)
    (f : W ⟶ liftedSequence ⊗ Y) (g : W' ⟶ W)
    (h : ∀ w, fst liftedSequence Y (f (g w)) = sequenceInfty) :
    M.obj.map g.op (M.obj.map f.op y) = 0 := by
  rw [LightCondMod.map_map]
  exact map_eq_zero_of_fst_eq_sequenceInfty hy _ h

variable {y : M.obj.obj (op (liftedSequence ⊗ X))} (hy : M.obj.map (inftyPoint ▷ X).op y = 0)
include hy

private lemma map_multMap_add (n n' : ℕ → LocallyConstant X ℕ) :
    M.obj.map (multMap (n + n')).op y =
      M.obj.map (multMap n).op y + M.obj.map (shiftedMultMap n n').op y := by
  refine map_eq_map_add_map hy _ _ _ fun p ↦ ?_
  induction p using prodMk_induction with | h r p
  induction p using prodMk_induction with | h m x
  induction r using liftedSequence_cases with
  | hinfty => simp
  | hpoint r =>
    induction m using liftedSequence_cases with
    | hinfty => simp
    | hpoint m =>
      simp only [multMap_apply_point, shiftedMultMap_apply_point, Pi.add_apply,
        FunLike.coe_add]
      split_ifs <;> simp <;> omega

omit hy in
/-- The tail of `shiftedMultTailMap` from the first copy on is `shiftedMultMap`. -/
private lemma whiskerLeft_sequenceHead_comp_shiftedMultTailMap (n n' : ℕ → LocallyConstant X ℕ) :
    (liftedSequence ◁ sequenceHead (liftedSequence ⊗ X)) ≫ shiftedMultTailMap n n' =
      shiftedMultMap n n' := by
  refine LightProfinite.hom_ext₃ fun r m x ↦ ?_
  rw [ConcreteCategory.comp_apply, whiskerLeft_prodMk, sequenceHead_apply]
  induction r using liftedSequence_cases with
  | hinfty => simp
  | hpoint r =>
    induction m using liftedSequence_cases with
    | hinfty => simp
    | hpoint m => simp

/-- The differences of the tails of `shiftedMultMap` are its single copies. -/
private lemma map_shiftedMultTailMap_sub (n n' : ℕ → LocallyConstant X ℕ) :
    M.obj.map (shiftedMultTailMap n n').op y -
      M.obj.map (liftedSequence ◁ (natShift ▷ (liftedSequence ⊗ X))).op
        (M.obj.map (shiftedMultTailMap n n').op y) =
      M.obj.map (shiftedMultStepMap n n').op y := by
  rw [LightCondMod.map_map, map_eq_map_add_map hy (shiftedMultStepMap n n')
      ((liftedSequence ◁ (natShift ▷ (liftedSequence ⊗ X))) ≫ shiftedMultTailMap n n')
      (shiftedMultTailMap n n') fun p ↦ ?_, add_sub_cancel_right]
  induction p using prodMk_induction with | h r p
  induction p using prodMk_induction with | h s p
  induction p using prodMk_induction with | h m x
  rw [ConcreteCategory.comp_apply, whiskerLeft_prodMk, whiskerRight_prodMk]
  induction r using liftedSequence_cases with
  | hinfty => simp
  | hpoint r =>
    induction s using liftedSequence_cases with
    | hinfty => simp
    | hpoint s =>
      induction m using liftedSequence_cases with
      | hinfty => simp
      | hpoint m =>
        simp only [shiftedMultTailMap_apply_point, shiftedMultStepMap_apply_point,
          natShift_apply_sequencePoint]
        split_ifs <;> simp <;> omega

/-- A single copy sums to itself: summing the `s`th copy of `shiftedMultMap` over its position
gives `multMap n'` at `s`. -/
private lemma sum_map_shiftedMultStepMap (hM : IsLightSolid M) (n n' : ℕ → LocallyConstant X ℕ) :
    hM.sum (M.obj.map (shiftedMultStepMap n n').op y) = M.obj.map (multMap n').op y := by
  rw [hM.sum_map_eq hy (shiftedMultStepMap n n') (shiftedMultHeadMap n n')
    (fun p ↦ ?_) (fun p ↦ ?_) fun i p ↦ ?_]
  · rw [show sequenceHead _ ≫ shiftedMultHeadMap n n' = multMap n' from
      LightProfinite.hom_ext₃ fun s m x ↦ ?_]
    rw [ConcreteCategory.comp_apply, sequenceHead_apply]
    induction s using liftedSequence_cases with
    | hinfty => simp
    | hpoint s =>
      induction m using liftedSequence_cases with
      | hinfty => simp
      | hpoint m => simp
  · induction p using prodMk_induction with | h s p
    induction p using prodMk_induction with | h m x
    rw [shiftedMultStepMap_apply_infty₁, fst_prodMk]
  · induction p using prodMk_induction with | h s p
    induction p using prodMk_induction with | h m x
    rw [shiftedMultHeadMap_apply_infty₁, fst_prodMk]
  · induction p using prodMk_induction with | h s p
    induction p using prodMk_induction with | h m x
    induction s using liftedSequence_cases with
    | hinfty => simp
    | hpoint s =>
      induction m using liftedSequence_cases with
      | hinfty => simp
      | hpoint m =>
        simp only [shiftedMultHeadMap_apply_point, shiftedMultStepMap_apply_point]
        split_ifs <;> simp <;> omega

/-- Moving the copies by `n_m(x)` places does not change the sum over them. -/
private lemma sum_map_shiftedMultMap (hM : IsLightSolid M) (n n' : ℕ → LocallyConstant X ℕ) :
    hM.sum (M.obj.map (shiftedMultMap n n').op y) = hM.sum (M.obj.map (multMap n').op y) := by
  have hZ₁ : M.obj.map (inftyPoint ▷ (liftedSequence ⊗ (liftedSequence ⊗ X))).op
      (M.obj.map (shiftedMultTailMap n n').op y) = 0 :=
    map_map_eq_zero hy _ _ fun p ↦ by
      induction p using prodMk_induction with | h a p
      induction p using prodMk_induction with | h s p
      induction p using prodMk_induction with | h m x
      rw [whiskerRight_prodMk, inftyPoint_apply, shiftedMultTailMap_apply_infty₁, fst_prodMk]
  have hZ₂ : M.obj.map (liftedSequence ◁ (inftyPoint ▷ (liftedSequence ⊗ X))).op
      (M.obj.map (shiftedMultTailMap n n').op y) = 0 :=
    map_map_eq_zero hy _ _ fun p ↦ by
      induction p using prodMk_induction with | h r p
      induction p using prodMk_induction with | h a p
      induction p using prodMk_induction with | h m x
      rw [whiskerLeft_prodMk, whiskerRight_prodMk, inftyPoint_apply,
        shiftedMultTailMap_apply_infty₂, fst_prodMk]
  -- Interchange the sum over the positions with the sum over the copies.
  have h := hM.sum_sum_sub_map_natShift hZ₁ hZ₂
  rw [map_shiftedMultTailMap_sub hy, sum_map_shiftedMultStepMap hy hM, LightCondMod.map_map,
    whiskerLeft_sequenceHead_comp_shiftedMultTailMap] at h
  exact h.symm

omit hy in
/-- The sum `∑_m n_m(x) • y_m(x)` of a family `y` of null sequences with natural multiplicities
`n_m`, each locally constant, formed as the double sum over `m` and over `n_m(x)` copies. -/
private noncomputable def multSum (hM : IsLightSolid M) (y : M.obj.obj (op (liftedSequence ⊗ X)))
    (n : ℕ → LocallyConstant X ℕ) : M.obj.obj (op X) :=
  hM.sum (hM.sum (M.obj.map (multMap n).op y))

private lemma map_multMap_inftyPoint₁ (n : ℕ → LocallyConstant X ℕ) :
    M.obj.map (inftyPoint ▷ (liftedSequence ⊗ X)).op (M.obj.map (multMap n).op y) = 0 :=
  map_map_eq_zero hy _ _ fun p ↦ by
    induction p using prodMk_induction with | h a p
    induction p using prodMk_induction with | h m x
    rw [whiskerRight_prodMk, inftyPoint_apply, multMap_apply_infty_left, fst_prodMk]

private lemma map_multMap_inftyPoint₂ (n : ℕ → LocallyConstant X ℕ) :
    M.obj.map (liftedSequence ◁ (inftyPoint ▷ X)).op (M.obj.map (multMap n).op y) = 0 :=
  map_map_eq_zero hy _ _ fun p ↦ by
    induction p using prodMk_induction with | h r p
    induction p using prodMk_induction with | h a x
    rw [whiskerLeft_prodMk, whiskerRight_prodMk, inftyPoint_apply, multMap_apply_infty_mid,
      fst_prodMk]

private lemma map_shiftedMultMap_inftyPoint₁ (n n' : ℕ → LocallyConstant X ℕ) :
    M.obj.map (inftyPoint ▷ (liftedSequence ⊗ X)).op (M.obj.map (shiftedMultMap n n').op y) = 0 :=
  map_map_eq_zero hy _ _ fun p ↦ by
    induction p using prodMk_induction with | h a p
    induction p using prodMk_induction with | h m x
    rw [whiskerRight_prodMk, inftyPoint_apply, shiftedMultMap_apply_infty_left, fst_prodMk]

private lemma map_shiftedMultMap_inftyPoint₂ (n n' : ℕ → LocallyConstant X ℕ) :
    M.obj.map (liftedSequence ◁ (inftyPoint ▷ X)).op (M.obj.map (shiftedMultMap n n').op y) = 0 :=
  map_map_eq_zero hy _ _ fun p ↦ by
    induction p using prodMk_induction with | h r p
    induction p using prodMk_induction with | h a x
    rw [whiskerLeft_prodMk, whiskerRight_prodMk, inftyPoint_apply, shiftedMultMap_apply_infty_mid,
      fst_prodMk]

/-- Sums with multiplicities are additive in the multiplicities. -/
private lemma multSum_add (hM : IsLightSolid M) (n n' : ℕ → LocallyConstant X ℕ) :
    multSum hM y (n + n') = multSum hM y n + multSum hM y n' := by
  rw [multSum, map_multMap_add hy, hM.sum_add (map_multMap_inftyPoint₁ hy n)
      (map_shiftedMultMap_inftyPoint₁ hy n n'),
    hM.sum_add (hM.map_inftyPoint_sum (map_multMap_inftyPoint₁ hy n)
      (map_multMap_inftyPoint₂ hy n))
      (hM.map_inftyPoint_sum (map_shiftedMultMap_inftyPoint₁ hy n n')
        (map_shiftedMultMap_inftyPoint₂ hy n n')),
    sum_map_shiftedMultMap hy hM, multSum, multSum]

omit hy in
/-- Sums with multiplicities commute with restriction of the parameter. -/
private lemma map_multSum (hM : IsLightSolid M) {y : M.obj.obj (op (liftedSequence ⊗ X))}
    (hy : M.obj.map (inftyPoint ▷ X).op y = 0) {X' : LightProfinite.{u}} (g : X' ⟶ X)
    (n : ℕ → LocallyConstant X ℕ) :
    M.obj.map g.op (multSum hM y n) =
      multSum hM (M.obj.map (liftedSequence ◁ g).op y) fun k ↦ (n k).comap g.hom.hom := by
  have hmap : (liftedSequence ◁ (liftedSequence ◁ g)) ≫ multMap n =
      multMap (fun k ↦ (n k).comap g.hom.hom) ≫ (liftedSequence ◁ g) := by
    refine LightProfinite.hom_ext₃ fun r m x ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, whiskerLeft_prodMk,
      whiskerLeft_prodMk]
    induction r using liftedSequence_cases with
    | hinfty => simp
    | hpoint r =>
      induction m using liftedSequence_cases with
      | hinfty => simp
      | hpoint m =>
        rw [multMap_apply_point, multMap_apply_point]
        split_ifs with h₁ h₂ h₂
        · rw [whiskerLeft_prodMk]
        · exact absurd h₁ h₂
        · exact absurd h₂ h₁
        · rw [whiskerLeft_prodMk]
  rw [multSum, hM.map_sum g (hM.map_inftyPoint_sum (map_multMap_inftyPoint₁ hy n)
      (map_multMap_inftyPoint₂ hy n)),
    hM.map_sum _ (map_multMap_inftyPoint₁ hy n), LightCondMod.map_map, hmap,
    ← LightCondMod.map_map, multSum]

omit hy in
/-- The family `(m, x) ↦ (x, x)` for finite `m ≤ x`, and `(∞, x)` elsewhere: the tail sums of
the null sequence that is the diagonal at `x`. -/
private noncomputable def diagTailMap :
    liftedSequence.{u} ⊗ liftedSequence.{u} ⟶ liftedSequence.{u} ⊗ liftedSequence.{u} :=
  seqRestrict (lift (snd _ _) (snd _ _))
    (fun p ↦ ∃ m x, fst liftedSequence liftedSequence p = sequencePoint m ∧
      snd liftedSequence liftedSequence p = sequencePoint x ∧ m ≤ x) fun k ↦ by
    refine isClopen_of_bounded k (fun i y h ↦ ?_) fun j ↦ ?_
    · simp only [Set.mem_ofPred_eq, fst_prodMk, snd_prodMk, LightProfinite.lift_apply] at h
      obtain ⟨⟨m, x, rfl, rfl, hmx⟩, hk⟩ := h
      cases sequencePoint_injective hk
      exact ⟨m, hmx, rfl⟩
    · by_cases hj : j ≤ k
      · convert isClopen_singleton_sequencePoint k using 1
        ext x
        simp only [Set.mem_ofPred_eq, fst_prodMk, snd_prodMk, LightProfinite.lift_apply,
          sequencePoint_inj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro rfl
          exact ⟨⟨j, k, rfl, rfl, hj⟩, rfl⟩
      · convert isClopen_empty (X := liftedSequence.{u}) using 1
        ext x
        simp only [Set.mem_ofPred_eq, fst_prodMk, snd_prodMk, LightProfinite.lift_apply,
          sequencePoint_inj, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨m, x', rfl, rfl, hm⟩ h
        exact hj (hm.trans (sequencePoint_injective h).le)

omit hy in
private lemma diagTailMap_apply_point (m x : ℕ) :
    diagTailMap.{u} (prodMk (sequencePoint m) (sequencePoint x)) =
      if m ≤ x then prodMk (sequencePoint x) (sequencePoint x)
      else prodMk sequenceInfty (sequencePoint x) := by
  rw [diagTailMap, seqRestrict_apply]
  by_cases h : m ≤ x
  · rw [ite_eq_left (by simpa using h), ite_eq_left h, LightProfinite.lift_apply, snd_prodMk]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, LightProfinite.lift_apply, snd_prodMk,
      snd_prodMk]

omit hy in
private lemma diagTailMap_apply_of_infty (m x : liftedSequence.{u})
    (h : m = sequenceInfty ∨ x = sequenceInfty) :
    diagTailMap.{u} (prodMk m x) = prodMk sequenceInfty x := by
  rw [diagTailMap, seqRestrict_apply, ite_eq_right, LightProfinite.lift_apply, snd_prodMk,
    snd_prodMk]
  rcases h with rfl | rfl <;> simp

omit hy in
/-- The indicator function of the `k`th point of the convergent sequence. -/
private noncomputable def pointIndicator (k : ℕ) : LocallyConstant liftedSequence.{u} ℕ :=
  LocallyConstant.charFn ℕ (isClopen_singleton_sequencePoint k)

omit hy in
open Classical in
private lemma pointIndicator_apply (k : ℕ) (x : liftedSequence.{u}) :
    pointIndicator k x = if x = sequencePoint k then 1 else 0 := by
  rw [pointIndicator, LocallyConstant.coe_charFn, Set.indicator_apply]
  simp

omit hy in
private lemma map_inftyPoint_map_fst {y₀ : M.obj.obj (op liftedSequence.{u})}
    (hy₀ : M.obj.map inftyPoint.op y₀ = 0) (S : LightProfinite.{u}) :
    M.obj.map (inftyPoint ▷ S).op (M.obj.map (fst liftedSequence S).op y₀) = 0 := by
  rw [LightCondMod.map_map, whiskerRight_fst, ← LightCondMod.map_map, hy₀, map_zero]

omit hy in
private lemma multMap_pointIndicator_apply_point (r m x : ℕ) :
    multMap pointIndicator (prodMk (sequencePoint r)
      (prodMk (sequencePoint m) (sequencePoint.{u} x))) =
      if r = 0 ∧ x = m then prodMk (sequencePoint m) (sequencePoint x)
      else prodMk sequenceInfty (sequencePoint x) := by
  rw [multMap_apply_point, pointIndicator_apply]
  by_cases hx : x = m <;> by_cases hr : r = 0 <;> simp [hx, hr]

omit hy in
/-- With multiplicity one at the diagonal, each inner sum has its single term at `r = 0`. -/
private lemma sum_map_multMap_pointIndicator (hM : IsLightSolid M)
    {y₀ : M.obj.obj (op liftedSequence.{u})} (hy₀ : M.obj.map inftyPoint.op y₀ = 0) :
    hM.sum (M.obj.map (multMap pointIndicator).op
      (M.obj.map (fst liftedSequence liftedSequence).op y₀)) =
      M.obj.map (sequenceHead _ ≫ multMap pointIndicator).op
        (M.obj.map (fst liftedSequence liftedSequence).op y₀) := by
  refine hM.sum_map_eq (map_inftyPoint_map_fst hy₀ _) _ _ (fun p ↦ ?_) (fun p ↦ ?_)
    fun r p ↦ ?_
  · induction p using prodMk_induction with | h m x
    rw [multMap_apply_infty_left, fst_prodMk]
  · induction p using prodMk_induction with | h m x
    rw [multMap_apply_infty_left, fst_prodMk]
  · induction p using prodMk_induction with | h m x
    induction m using liftedSequence_cases with
    | hinfty => simp
    | hpoint m =>
      induction x using liftedSequence_cases with
      | hinfty =>
        left
        simp [multMap_apply_point, pointIndicator_apply]
      | hpoint x =>
        rw [multMap_pointIndicator_apply_point, multMap_pointIndicator_apply_point]
        split_ifs <;> simp_all

omit hy in
/-- With multiplicity one at the diagonal, the outer sum has its single term at `m = x`. -/
private lemma sum_map_sequenceHead_multMap_pointIndicator (hM : IsLightSolid M)
    {y₀ : M.obj.obj (op liftedSequence.{u})} (hy₀ : M.obj.map inftyPoint.op y₀ = 0) :
    hM.sum (M.obj.map (sequenceHead _ ≫ multMap pointIndicator).op
      (M.obj.map (fst liftedSequence liftedSequence).op y₀)) =
      M.obj.map (sequenceHead _ ≫ diagTailMap).op
        (M.obj.map (fst liftedSequence liftedSequence).op y₀) := by
  refine hM.sum_map_eq (map_inftyPoint_map_fst hy₀ _) _ _ (fun x ↦ ?_) (fun x ↦ ?_)
    fun m x ↦ ?_
  · rw [ConcreteCategory.comp_apply, sequenceHead_apply, multMap_apply_infty_mid, fst_prodMk]
  · rw [diagTailMap_apply_of_infty _ _ (Or.inl rfl), fst_prodMk]
  · rw [ConcreteCategory.comp_apply, sequenceHead_apply]
    induction x using liftedSequence_cases with
    | hinfty =>
      rw [multMap_apply_point, diagTailMap_apply_of_infty _ _ (Or.inr rfl),
        diagTailMap_apply_of_infty _ _ (Or.inr rfl)]
      simp [pointIndicator_apply]
    | hpoint x =>
      rw [multMap_pointIndicator_apply_point, diagTailMap_apply_point, diagTailMap_apply_point]
      split_ifs <;> simp_all <;> omega

omit hy in
/-- Over the convergent sequence itself, the sum of a null sequence `y₀`, with multiplicity one
at the diagonal and zero elsewhere, is `y₀`. -/
private lemma multSum_pointIndicator (hM : IsLightSolid M)
    {y₀ : M.obj.obj (op liftedSequence.{u})} (hy₀ : M.obj.map inftyPoint.op y₀ = 0) :
    multSum hM (M.obj.map (fst liftedSequence liftedSequence).op y₀) pointIndicator = y₀ := by
  have hdiag : sequenceHead _ ≫ diagTailMap ≫ fst liftedSequence liftedSequence = 𝟙 _ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, sequenceHead_apply]
    induction x using liftedSequence_cases with
    | hinfty =>
      rw [diagTailMap_apply_of_infty _ _ (Or.inr rfl), fst_prodMk, ConcreteCategory.id_apply]
    | hpoint x =>
      rw [diagTailMap_apply_point, ite_eq_left (Nat.zero_le x), fst_prodMk,
        ConcreteCategory.id_apply]
  rw [multSum, sum_map_multMap_pointIndicator hM hy₀,
    sum_map_sequenceHead_multMap_pointIndicator hM hy₀, LightCondMod.map_map, Category.assoc,
    hdiag, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

end MultSum

section Extension

variable (hM : IsLightSolid M) {y₀ : M.obj.obj (op liftedSequence.{u})}
  (hy₀ : M.obj.map inftyPoint.op y₀ = 0)

/-- Sums with natural multiplicities of the null sequence `y₀`, as an additive map. -/
private noncomputable def natSum (S : LightProfinite.{u}) :
    (ℕ → LocallyConstant S ℕ) →+ M.obj.obj (op S) where
  toFun n := multSum hM (M.obj.map (fst liftedSequence S).op y₀) n
  map_zero' := by
    have h := multSum_add (map_inftyPoint_map_fst hy₀ S) hM 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' := multSum_add (map_inftyPoint_map_fst hy₀ S) hM

private lemma natSum_apply (S : LightProfinite.{u}) (n : ℕ → LocallyConstant S ℕ) :
    natSum hM hy₀ S n = multSum hM (M.obj.map (fst liftedSequence S).op y₀) n := (rfl)

private lemma map_natSum {S T : LightProfinite.{u}} (g : S ⟶ T) (n : ℕ → LocallyConstant T ℕ) :
    M.obj.map g.op (natSum hM hy₀ T n) = natSum hM hy₀ S fun k ↦ (n k).comap g.hom.hom := by
  rw [natSum_apply, map_multSum hM (map_inftyPoint_map_fst hy₀ T), LightCondMod.map_map,
    whiskerLeft_fst, natSum_apply]

/-- The positive part of an integer-valued sequence of locally constant functions. -/
private def posPart {S : LightProfinite.{u}} (z : ℕ → LocallyConstant S ℤ) :
    ℕ → LocallyConstant S ℕ :=
  fun k ↦ (z k).map Int.toNat

/-- The negative part of an integer-valued sequence of locally constant functions. -/
private def negPart {S : LightProfinite.{u}} (z : ℕ → LocallyConstant S ℤ) :
    ℕ → LocallyConstant S ℕ :=
  fun k ↦ (z k).map fun i ↦ (-i).toNat

private lemma posPart_comap {S T : LightProfinite.{u}} (g : S ⟶ T) (z : ℕ → LocallyConstant T ℤ) :
    (fun k ↦ (posPart z k).comap g.hom.hom) = posPart fun k ↦ (z k).comap g.hom.hom := by
  ext k x
  simp [posPart]

private lemma negPart_comap {S T : LightProfinite.{u}} (g : S ⟶ T) (z : ℕ → LocallyConstant T ℤ) :
    (fun k ↦ (negPart z k).comap g.hom.hom) = negPart fun k ↦ (z k).comap g.hom.hom := by
  ext k x
  simp [negPart]

/-- A difference of two natural-number sequences is summed as the difference of their sums. -/
private lemma natSum_pos_sub_neg {S : LightProfinite.{u}} (z : ℕ → LocallyConstant S ℤ)
    (a b : ℕ → LocallyConstant S ℕ) (h : ∀ k x, z k x = a k x - b k x) :
    natSum hM hy₀ S (posPart z) - natSum hM hy₀ S (negPart z) =
      natSum hM hy₀ S a - natSum hM hy₀ S b := by
  rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add]
  congr 1
  ext k x
  have := h k x
  simp only [posPart, negPart, Pi.add_apply, FunLike.coe_add, LocallyConstant.map_apply,
    Function.comp_apply]
  omega

/-- Sums with integer multiplicities of the null sequence `y₀`, as an additive map. -/
private noncomputable def intSum (S : LightProfinite.{u}) :
    (ℕ → LocallyConstant S ℤ) →+ M.obj.obj (op S) where
  toFun z := natSum hM hy₀ S (posPart z) - natSum hM hy₀ S (negPart z)
  map_zero' := by
    rw [natSum_pos_sub_neg hM hy₀ 0 0 0 fun k x ↦ by simp, sub_self]
  map_add' z w := by
    rw [natSum_pos_sub_neg hM hy₀ (z + w) (posPart z + posPart w) (negPart z + negPart w)
      fun k x ↦ by simp [posPart, negPart]; omega, map_add, map_add]
    abel

private lemma intSum_natCast {S : LightProfinite.{u}} (n : ℕ → LocallyConstant S ℕ) :
    intSum hM hy₀ S (fun k ↦ (n k).map Nat.cast) = natSum hM hy₀ S n := by
  rw [intSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    natSum_pos_sub_neg hM hy₀ _ n 0 fun k x ↦ by simp, map_zero, sub_zero]

private lemma map_intSum {S T : LightProfinite.{u}} (g : S ⟶ T) (z : ℕ → LocallyConstant T ℤ) :
    M.obj.map g.op (intSum hM hy₀ T z) = intSum hM hy₀ S fun k ↦ (z k).comap g.hom.hom := by
  simp only [intSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub, map_natSum, posPart_comap,
    negPart_comap]

/-- Integer multiplicities that vanish in `R` have sum zero. -/
private lemma intSum_eq_zero {S : LightProfinite.{u}} (z : ℕ → LocallyConstant S ℤ)
    (hz : ∀ k x, ((z k x : ℤ) : R) = 0) : intSum hM hy₀ S z = 0 := by
  have hdvd (k : ℕ) (x : S) : (ringChar R : ℤ) ∣ z k x :=
    (CharP.intCast_eq_zero_iff R (ringChar R) _).mp (hz k x)
  have hz' : z = (ringChar R : ℤ) • fun k ↦ (z k).map (· / (ringChar R : ℤ)) := by
    ext k x
    simp only [Pi.smul_apply, FunLike.coe_smul, LocallyConstant.map_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hdvd k x)).symm
  rw [hz', map_zsmul, ← Int.cast_smul_eq_zsmul R, Int.cast_natCast, CharP.cast_eq_zero R,
    zero_smul]

variable (hR : Function.Surjective (Int.cast : ℤ → R))

/-- Integer lifts of `R`-valued locally constant functions, chosen pointwise. -/
private noncomputable def intLift {S : LightProfinite.{u}} (c : ℕ → LocallyConstant S R) :
    ℕ → LocallyConstant S ℤ :=
  fun k ↦ (c k).map (Function.surjInv hR)

private lemma intLift_comap {S T : LightProfinite.{u}} (g : S ⟶ T) (c : ℕ → LocallyConstant T R) :
    (fun k ↦ (intLift hR c k).comap g.hom.hom) = intLift hR fun k ↦ (c k).comap g.hom.hom := by
  ext k x
  simp [intLift]

private lemma intLift_cast {S : LightProfinite.{u}} (c : ℕ → LocallyConstant S R) (k : ℕ)
    (x : S) : ((intLift hR c k x : ℤ) : R) = c k x :=
  Function.surjInv_eq hR _

/-- Sums of `R`-valued coefficient sequences against the null sequence `y₀`, as a linear map. -/
private noncomputable def coeffSum (S : LightProfinite.{u}) :
    (ℕ → LocallyConstant S R) →ₗ[R] M.obj.obj (op S) where
  toFun c := intSum hM hy₀ S (intLift hR c)
  map_add' c c' := by
    rw [← sub_eq_zero, ← map_add, ← map_sub]
    exact intSum_eq_zero hM hy₀ _ fun k x ↦ by
      simp [intLift_cast]
  map_smul' r c := by
    obtain ⟨i, rfl⟩ := hR r
    rw [RingHom.id_apply, Int.cast_smul_eq_zsmul R i (intSum hM hy₀ S _), ← map_zsmul,
      ← sub_eq_zero, ← map_sub]
    exact intSum_eq_zero hM hy₀ _ fun k x ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_apply,
        smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, intLift_cast]
      exact sub_self _

private lemma coeffSum_natCast {S : LightProfinite.{u}} (n : ℕ → LocallyConstant S ℕ) :
    coeffSum hM hy₀ hR S (fun k ↦ (n k).map Nat.cast) = natSum hM hy₀ S n := by
  rw [← intSum_natCast hM hy₀, ← sub_eq_zero, coeffSum, LinearMap.coe_mk, AddHom.coe_mk,
    ← map_sub]
  exact intSum_eq_zero hM hy₀ _ fun k x ↦ by simp [intLift_cast]

private lemma map_coeffSum {S T : LightProfinite.{u}} (g : S ⟶ T) (c : ℕ → LocallyConstant T R) :
    M.obj.map g.op (coeffSum hM hy₀ hR T c) =
      coeffSum hM hy₀ hR S fun k ↦ (c k).comap g.hom.hom := by
  simp only [coeffSum, LinearMap.coe_mk, AddHom.coe_mk, map_intSum, intLift_comap]

omit hy₀ in
/-- The coordinates of a section of the countable product of discrete copies of `R`. -/
private noncomputable def piCoords (S : LightProfinite.{u}) :
    (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)).obj.obj
      (op S) →ₗ[R] (ℕ → LocallyConstant S R) :=
  LinearMap.pi fun k ↦ ((ModuleCat.of R R).lightLocallyConstantSectionsEquiv S).toLinearMap ∘ₗ
    ((Pi.π (fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) k).hom.app
      (op S)).hom

private lemma piCoords_map {S T : LightProfinite.{u}} (g : S ⟶ T)
    (a : (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)).obj.obj
      (op T)) :
    piCoords S ((∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj
      (ModuleCat.of R R)).obj.map g.op a) = fun k ↦ (piCoords T a k).comap g.hom.hom := by
  ext k x
  simp only [piCoords, LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LocallyConstant.coe_comap]
  rw [← ConcreteCategory.comp_apply, NatTrans.naturality, ConcreteCategory.comp_apply,
    ModuleCat.lightLocallyConstantSectionsEquiv_map_apply]
  -- The sides differ only in the spelling of the coercions of `g` and of the projection to
  -- functions: `ConcreteCategory.hom` against the bundled `hom` fields used by `piCoords` and
  -- `LocallyConstant.comap`.
  rfl

/-- The extension to the countable product of discrete copies of `R` of the map out of the null
sequence represented by `y₀`. -/
private noncomputable def piExtension :
    (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶ M :=
  ObjectProperty.homMk
    { app S := ModuleCat.ofHom (coeffSum hM hy₀ hR S.unop ∘ₗ piCoords S.unop)
      naturality S T g := by
        ext a
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
          Function.comp_apply]
        rw [← Quiver.Hom.op_unop g, piCoords_map, map_coeffSum] }

private lemma piExtension_app (S : LightProfinite.{u})
    (a : (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)).obj.obj
      (op S)) :
    (piExtension hM hy₀ hR).hom.app (op S) a = coeffSum hM hy₀ hR S (piCoords S a) := (rfl)

end Extension

/-- The coordinates of the null sequence of unit vectors are the indicator functions of the points
of the sequence. -/
private lemma piCoords_nullSeqToPi :
    piCoords (Under.mk inftyPoint.{u}).right
        (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _ (nullSeqToPi R)).val =
      fun k ↦ (pointIndicator k).map Nat.cast := by
  ext k x
  simp only [piCoords, LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LocallyConstant.map_apply]
  rw [show ((Pi.π (fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R))
      k).hom.app (op (Under.mk inftyPoint.{u}).right)).hom
        (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _ (nullSeqToPi R)).val =
      (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _
        (nullSeqToPi R ≫ Pi.π _ k)).val from
    (reducedLightFreeHomEquiv_postcomp_val R _ _ _).symm, nullSeqToPi_comp_π]
  induction x using liftedSequence_cases with
  -- The base `(Under.mk inftyPoint).right` is `liftedSequence` by definition, so the evaluation
  -- lemmas apply through `Eq.trans`, which unifies the two.
  | hpoint n =>
    refine (ModuleCat.reducedLightFreeHomEquiv_nullSeqHomEquivFinsupp_symm_apply _ _ n).trans ?_
    rw [pointIndicator_apply, Finsupp.single_apply, sequencePoint_inj]
    split_ifs <;> simp_all [eq_comm]
  | hinfty =>
    refine (ModuleCat.lightLocallyConstantSectionsEquiv_reducedLightFreeHomEquiv_sequenceInfty
      _ _).trans ?_
    rw [pointIndicator_apply]
    simp

/-- Every map from the null sequence into a light solid module extends along the null sequence of
unit vectors to the countable product of discrete copies of `R`, provided `R` is a quotient of
`ℤ`. -/
theorem exists_nullSeqToPi_comp_eq (hR : Function.Surjective (Int.cast : ℤ → R))
    (hM : IsLightSolid M) (f : nullSeq R ⟶ M) : ∃ g, nullSeqToPi R ≫ g = f := by
  let s := reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M f
  have hy₀ : M.obj.map inftyPoint.op s.val = 0 := AddMonoidHom.mem_ker.mp s.property
  refine ⟨piExtension hM hy₀ hR, (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M).injective
    (Subtype.ext ?_)⟩
  rw [reducedLightFreeHomEquiv_postcomp_val, piExtension_app, piCoords_nullSeqToPi,
    coeffSum_natCast, natSum_apply]
  exact multSum_pointIndicator hM hy₀

/-- For a quotient `R` of `ℤ`, maps from the countable product of discrete copies of `R` into a
light solid module correspond to maps from the null sequence, by restriction along the null
sequence of unit vectors. -/
theorem nullSeqToPi_comp_bijective (hR : Function.Surjective (Int.cast : ℤ → R))
    (hM : IsLightSolid M) :
    Function.Bijective fun g : (∏ᶜ fun _ : ℕ ↦
      (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶ M ↦ nullSeqToPi R ≫ g :=
  ⟨fun _ _ h ↦ nullSeqToPi_hom_ext hR hM h, exists_nullSeqToPi_comp_eq hR hM⟩

end TauCeti
