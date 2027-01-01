/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Basic
public import TauCeti.Topology.Category.TopPair.FatWedge
public import TauCeti.Topology.Category.TopPair.Quotient
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The quotients of the word-length filtration of the James reduced product

Let `(X, x₀)` be a pointed space with closed basepoint, and let `J_r X` be the reduced words of
length at most `r` in the James reduced product `J X`
(`TauCeti.JamesReducedProduct.filtration`). This file identifies each quotient
`J_(r+1) X / J_r X` of consecutive stages with the `(r + 1)`-fold smash power of `X`, the quotient
of `Xʳ⁺¹` by its **fat wedge**, the words some letter of which is the basepoint
(`TauCeti.fatWedge`). These quotients compute the homology of `J X` stage by
stage, which is how the James model computes the homology of the loop space `ΩΣX`.

The identification rests on two facts.

* **Combinatorics.** A word of length `r + 1` reduces into `J_r X` exactly when it lies in the fat
  wedge (`TauCeti.JamesReducedProduct.mk_mem_filtration_iff_mem_fatWedge`), and two words outside
  the fat wedge with the same reduced word are equal (`TauCeti.JamesReducedProduct.mk_injOn`).
* **Topology.** The topology of `J X` is the final topology of the reductions of words of every
  length, but a set of words of length at most `r` is already tested by the words of length `r`
  (`TauCeti.JamesReducedProduct.isClosed_iff_of_subset_filtration`). So `J_r X` carries the
  quotient topology of the compactly generated power `k(Xʳ)`, and when `Xʳ` is compactly
  generated, for instance when `X` is metrizable or compact Hausdorff, the reduction of words
  `Xʳ → J_r X` is a quotient map
  (`TauCeti.JamesReducedProduct.isQuotientMap_filtrationMk`).

Both quotients are formed with `TopPair.ordinaryPairQuotient`, for the pairs
`(Xʳ⁺¹, fat wedge)` (`TauCeti.fatWedgePair`) and `(J_(r+1) X, J_r X)`
(`TauCeti.JamesReducedProduct.filtrationPair`).

## Main definitions

* `TauCeti.JamesReducedProduct.filtrationMk`: the reduction of words `Xʳ → J_r X`.
* `TauCeti.JamesReducedProduct.filtrationPair`: the pair `(J_(r+1) X, J_r X)`, functorial in pointed
  maps by `TauCeti.JamesReducedProduct.filtrationPairMap`. Its subspace is the stage `J_r X` by
  `TauCeti.JamesReducedProduct.filtrationPairSndIso`.
* `TauCeti.JamesReducedProduct.filtrationQuotientLetterMul`: left multiplication by a letter,
  `J_(r+1) X / J_r X → J_(r+2) X / J_(r+1) X`.
* `TauCeti.JamesReducedProduct.filtrationQuotientHomeomorph`: the homeomorphism
  `Xʳ⁺¹ / fat wedge ≃ₜ J_(r+1) X / J_r X` induced by the reduction of words.

## Main results

* `TauCeti.JamesReducedProduct.mk_mem_filtration_iff_mem_fatWedge`: the words of length `r + 1`
  reducing into `J_r X` form the fat wedge.
* `TauCeti.JamesReducedProduct.isClosed_iff_of_subset_filtration`: closed subsets of `J_r X` are
  detected by the words of length `r`.
* `TauCeti.JamesReducedProduct.isQuotientMap_of_forall_exists_lift`: a map onto `J_r X` along which
  compact families of words of length `r` lift is a quotient map.
* `TauCeti.JamesReducedProduct.isQuotientMap_filtrationMk`: `Xʳ → J_r X` is a quotient map.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C.
-/

public section

noncomputable section

universe v u

open Set Topology
open scoped CategoryTheory

namespace TauCeti

namespace JamesReducedProduct

variable {X : Type u} {x₀ : X}

/-- A word of length `r + 1` reduces into the stage `J_r X` of the word-length filtration exactly
when one of its letters is the basepoint. -/
theorem mk_mem_filtration_iff_mem_fatWedge {r : ℕ} {v : Fin (r + 1) → X} :
    mk v ∈ filtration X x₀ r ↔ v ∈ fatWedge X x₀ (r + 1) := by
  classical
  refine ⟨fun h => ?_, fun hv => ?_⟩
  · by_contra hv
    rw [notMem_fatWedge_iff] at hv
    rw [mem_filtration_iff, length_mk, Finset.filter_true_of_mem fun i _ => hv i,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  · obtain ⟨i, hi⟩ := mem_fatWedge_iff.1 hv
    rw [← mk_removeNth_of_eq_basepoint hi]
    exact mk_mem_filtration _

variable (x₀) in
/-- The reduced word of a word of length `r`, as a point of the stage `J_r X` of the word-length
filtration. -/
def filtrationMk {r : ℕ} (v : Fin r → X) : filtration X x₀ r :=
  ⟨mk v, mk_mem_filtration v⟩

@[simp]
theorem coe_filtrationMk {r : ℕ} (v : Fin r → X) :
    (filtrationMk x₀ v : JamesReducedProduct X x₀) = mk v :=
  (rfl)

/-- Every reduced word of length at most `r` is the reduced word of a word of length `r`. -/
theorem filtrationMk_surjective {r : ℕ} :
    Function.Surjective (filtrationMk x₀ : (Fin r → X) → filtration X x₀ r) := fun w => by
  obtain ⟨v, hv⟩ : (w : JamesReducedProduct X x₀) ∈ range (mk : (Fin r → X) → _) := by
    rw [range_mk]
    exact w.property
  exact ⟨v, Subtype.ext hv⟩

/-! ### The topology of the stages of the filtration -/

section Topology

variable [TopologicalSpace X]

/-- The induced map on a stage applies the based map to each letter before reduction. -/
@[simp]
theorem filtrationMap_filtrationMk {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) {r : ℕ} (v : Fin r → X) :
    filtrationMap f hf r (filtrationMk x₀ v) = filtrationMk y₀ (f ∘ v) := by
  apply Subtype.ext
  simp

/-- **The stage `J_r X` carries the quotient topology of `k(Xʳ)`.** When the basepoint is closed,
a set of reduced words of length at most `r` is closed in `J X` as soon as its preimages under the
reductions of the continuous families of words of length `r` over compact Hausdorff spaces are
closed: words of other lengths need not be tested. -/
theorem isClosed_iff_of_subset_filtration (h : IsClosed ({x₀} : Set X)) {r : ℕ}
    {s : Set (JamesReducedProduct X x₀)} (hs : s ⊆ filtration X x₀ r) :
    IsClosed s ↔ ∀ (S : CompHaus.{u}) (g : C(S, Fin r → X)),
      IsClosed ((fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' s) := by
  refine ⟨fun hc S g => isClosed_iff.1 hc r S g, fun H => isClosed_iff.2 fun n => ?_⟩
  -- The test of closedness by the families of words of length `n`.
  let Test : ℕ → Prop := fun n => ∀ (S : CompHaus.{u}) (g : C(S, Fin n → X)),
    IsClosed ((fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' s)
  -- Appending the basepoint passes the test from length `n + 1` down to length `n`.
  have down (n : ℕ) (hn : Test (n + 1)) : Test n := fun S g => by
    have := hn S ⟨fun t => Fin.snoc (g t) x₀, g.continuous.finSnoc continuous_const⟩
    simpa only [ContinuousMap.coe_mk, mk_snoc_basepoint] using this
  -- From length `r` on, a word reducing into `s` has a letter equal to the basepoint, and
  -- deleting it passes the test from length `n` up to length `n + 1`.
  have up (n : ℕ) (hrn : r ≤ n) (hn : Test n) : Test (n + 1) := fun S g => by
    have hpre : (fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' s =
        ⋃ i, {t | g t i = x₀} ∩
          (fun t => (mk (i.removeNth (g t)) : JamesReducedProduct X x₀)) ⁻¹' s := by
      ext t
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ht => ?_, fun ⟨i, hi, ht⟩ => ?_⟩
      · obtain ⟨i, hi⟩ := mem_fatWedge_iff.1 <|
          mk_mem_filtration_iff_mem_fatWedge.1 (filtration_monotone hrn (hs ht))
        exact ⟨i, hi, by rwa [mk_removeNth_of_eq_basepoint hi]⟩
      · rwa [← mk_removeNth_of_eq_basepoint hi]
    rw [hpre]
    exact isClosed_iUnion_of_finite fun i =>
      (h.preimage ((continuous_apply i).comp g.continuous)).inter
        (hn S ⟨fun t => i.removeNth (g t),
          continuous_pi fun _ => (continuous_apply _).comp g.continuous⟩)
  rcases le_total n r with hnr | hrn
  · exact Nat.decreasingInduction (motive := fun k _ => Test k) (fun k _ hk => down k hk) H hnr
  · exact Nat.le_induction (motive := fun k _ => Test k) H (fun k hk => up k hk) n hrn

/-- When the basepoint is closed, the reduced words of the words of length `r` with all letters in a
closed set `s` form a closed set. -/
theorem isClosed_image_mk_univ_pi (h : IsClosed ({x₀} : Set X)) {r : ℕ} {s : Set X}
    (hs : IsClosed s) :
    IsClosed ((mk : (Fin r → X) → JamesReducedProduct X x₀) '' univ.pi fun _ ↦ s) := by
  refine (isClosed_iff_of_subset_filtration h
    (image_subset_iff.2 fun v _ ↦ mk_mem_filtration v)).2 fun S g ↦ ?_
  have hpre : (fun t ↦ (mk (g t) : JamesReducedProduct X x₀)) ⁻¹'
      ((mk : (Fin r → X) → _) '' univ.pi fun _ ↦ s) =
      g ⁻¹' univ.pi fun _ ↦ s := by
    ext t
    refine ⟨fun ⟨v, hv, hvt⟩ i _ ↦ ?_, fun ht ↦ ⟨g t, ht, rfl⟩⟩
    -- Every letter of `g t`, the basepoint included, is a letter of `v`.
    obtain ⟨j, hj⟩ : ∃ j, v j = g t i := by
      by_cases hi : g t i = x₀
      · obtain _ | r := r
        · exact i.elim0
        · obtain ⟨j, hj⟩ := mem_fatWedge_iff.1 <| mk_mem_filtration_iff_mem_fatWedge.1 <|
            mem_of_eq_of_mem hvt (mk_mem_filtration_iff_mem_fatWedge.2 (mem_fatWedge_iff.2 ⟨i, hi⟩))
          exact ⟨j, hj.trans hi.symm⟩
      · exact (mem_toList_freeMonoidEquiv_mk v ⟨g t i, hi⟩).1
          (hvt ▸ (mem_toList_freeMonoidEquiv_mk (g t) ⟨g t i, hi⟩).2 ⟨i, rfl⟩)
    exact mem_of_eq_of_mem hj.symm (hv j (mem_univ j))
  rw [hpre]
  exact (isClosed_set_pi fun _ _ ↦ hs).preimage g.continuous

/-- When `Xʳ` is compactly generated, the reduction of words of length `r` is continuous. -/
@[fun_prop]
theorem continuous_filtrationMk {r : ℕ} [UCompactlyGeneratedSpace.{u} (Fin r → X)] :
    Continuous (filtrationMk x₀ : (Fin r → X) → filtration X x₀ r) :=
  (continuous_mk continuous_id).subtype_mk _

/-- **A criterion for quotient maps onto the stages.** When the basepoint is closed, a continuous
map `q : Z → J_r X` is a quotient map as soon as the reductions of the continuous families of words
of length `r` over compact Hausdorff spaces lift along `q`. -/
theorem isQuotientMap_of_forall_exists_lift (h : IsClosed ({x₀} : Set X)) {r : ℕ} {Z : Type v}
    [TopologicalSpace Z] {q : Z → filtration X x₀ r} (hq : Continuous q)
    (H : ∀ (S : CompHaus.{u}) (g : C(S, Fin r → X)), ∃ g' : C(S, Z), ∀ t,
      (q (g' t) : JamesReducedProduct X x₀) = mk (g t)) :
    IsQuotientMap q := by
  refine isQuotientMap_iff_isClosed.2 ⟨fun w => ?_, fun s =>
    ⟨fun hs => hs.preimage hq, fun hs => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := filtrationMk_surjective w
    obtain ⟨g', hg'⟩ := H (CompHaus.of PUnit.{u + 1}) (.const _ v)
    exact ⟨g' PUnit.unit, Subtype.ext ((hg' _).trans (coe_filtrationMk v).symm)⟩
  · rw [(isClosed_filtration h r).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
      isClosed_iff_of_subset_filtration h (image_subset_iff.2 fun w _ => w.property)]
    intro S g
    obtain ⟨g', hg'⟩ := H S g
    have hpre : (fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' (Subtype.val '' s) =
        g' ⁻¹' (q ⁻¹' s) := by
      ext t
      refine ⟨fun ⟨w, hw, hwt⟩ => ?_, fun ht => ⟨_, ht, hg' t⟩⟩
      rwa [mem_preimage, mem_preimage, Subtype.ext ((hg' t).trans hwt.symm)]
    rw [hpre]
    exact hs.preimage g'.continuous

/-- When the basepoint is closed and `Xʳ` is compactly generated, the reduction of words of length
`r` is a quotient map `Xʳ → J_r X` onto the `r`-th stage of the word-length filtration. -/
theorem isQuotientMap_filtrationMk (h : IsClosed ({x₀} : Set X)) {r : ℕ}
    [UCompactlyGeneratedSpace.{u} (Fin r → X)] :
    IsQuotientMap (filtrationMk x₀ : (Fin r → X) → filtration X x₀ r) :=
  isQuotientMap_of_forall_exists_lift h continuous_filtrationMk fun _ g =>
    ⟨g, fun _ => coe_filtrationMk _⟩

/-! ### The filtration quotients -/

variable (X x₀) in
/-- The pair `(J_(r+1) X, J_r X)` of consecutive stages of the word-length filtration. -/
abbrev filtrationPair (r : ℕ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (filtration X x₀ (r + 1)))
    {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r}

instance (r : ℕ) : Nonempty (filtrationPair X x₀ r).snd :=
  ⟨⟨⟨1, one_mem_filtration _⟩, one_mem_filtration _⟩⟩

variable (X x₀) in
/-- The subspace of the pair `(J_(r+1) X, J_r X)` is the stage `J_r X`. -/
def filtrationPairSndIso (r : ℕ) :
    TopCat.of (filtration X x₀ r) ≅ (filtrationPair X x₀ r).snd :=
  TopCat.isoOfHomeo (Homeomorph.Set.preimageVal (filtration_monotone r.le_succ)).symm

-- Not a simp lemma: `simp` first unfolds the subspace of the pair in the implicit arguments of the
-- left-hand side.
/-- `filtrationPairSndIso` views a word of `J_r X` as a word of `J_(r+1) X`. -/
theorem coe_filtrationPairSndIso_hom (r : ℕ) (w : filtration X x₀ r) :
    ((filtrationPairSndIso X x₀ r).hom w).val = ⟨w, filtration_monotone r.le_succ w.property⟩ :=
  congrArg Subtype.val (Homeomorph.Set.preimageVal_symm_apply (filtration_monotone r.le_succ) w)

-- Not a simp lemma: `simp` first unfolds the subspace of the pair in the implicit arguments of the
-- left-hand side.
/-- The inverse of `filtrationPairSndIso` does not change the underlying word. -/
theorem coe_filtrationPairSndIso_inv (r : ℕ) (w : (filtrationPair X x₀ r).snd) :
    ((filtrationPairSndIso X x₀ r).inv w : JamesReducedProduct X x₀) = w.val.val :=
  congrArg Subtype.val (Homeomorph.Set.preimageVal_apply (filtration_monotone r.le_succ) w)

/-- Through `filtrationPairSndIso`, the structure map of the pair `(J_(r+1) X, J_r X)` is the
inclusion of stages. -/
@[reassoc]
theorem filtrationPairSndIso_hom_comp_map (r : ℕ) :
    (filtrationPairSndIso X x₀ r).hom ≫ (filtrationPair X x₀ r).map =
      TopCat.ofHom (ContinuousMap.inclusion (filtration_monotone r.le_succ)) :=
  -- The structure map of a pair `TopPair.ofSubset` is the inclusion by definition.
  TopCat.ext (coe_filtrationPairSndIso_hom r)

section Map

open CategoryTheory

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)

/-- The map of stages induced by a pointed map carries `J_r X` into `J_r Y`. -/
theorem mapsTo_filtrationMap (r : ℕ) :
    MapsTo (TopCat.ofHom (filtrationMap f hf (r + 1)))
      {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r}
      {w | (w : JamesReducedProduct Y y₀) ∈ filtration Y y₀ r} :=
  fun w hw ↦ (congrArg (· ∈ filtration Y y₀ r) (coe_filtrationMap f hf (r + 1) w)).mpr
    (mapsTo_map_filtration f hf r hw)

/-- The map of pairs `(J_(r+1) X, J_r X) ⟶ (J_(r+1) Y, J_r Y)` induced by a pointed map. -/
def filtrationPairMap (r : ℕ) : filtrationPair X x₀ r ⟶ filtrationPair Y y₀ r :=
  TopPair.ofSubsetMap (TopCat.ofHom (filtrationMap f hf (r + 1))) (mapsTo_filtrationMap f hf r)

theorem filtrationPairMap_eq_ofSubsetMap (r : ℕ) : filtrationPairMap f hf r =
    TopPair.ofSubsetMap (TopCat.ofHom (filtrationMap f hf (r + 1))) (mapsTo_filtrationMap f hf r) :=
  (rfl)

@[simp]
theorem filtrationPairMap_fst_apply (r : ℕ) (w : filtration X x₀ (r + 1)) :
    TopPair.Hom.fst (filtrationPairMap f hf r) w = filtrationMap f hf (r + 1) w :=
  TopPair.ofSubsetMap_fst_apply _ _ _

theorem filtrationPairMap_fst (r : ℕ) : TopPair.Hom.fst (filtrationPairMap f hf r) =
    TopCat.ofHom (filtrationMap f hf (r + 1)) :=
  TopPair.ofSubsetMap_fst _ _

@[simp]
theorem filtrationPairMap_id (r : ℕ) :
    filtrationPairMap (ContinuousMap.id X) (ContinuousMap.id_apply x₀) r =
      𝟙 (filtrationPair X x₀ r) :=
  TopPair.hom_ext_of_fst _ <| (filtrationPairMap_fst _ _ r).trans
    (congrArg TopCat.ofHom (filtrationMap_id (r + 1)))

theorem filtrationPairMap_comp {Z : Type u} [TopologicalSpace Z] {z₀ : Z} (g : C(Y, Z))
    (hg : g y₀ = z₀) (r : ℕ) :
    filtrationPairMap (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) r =
      filtrationPairMap f hf r ≫ filtrationPairMap g hg r :=
  TopPair.hom_ext_of_fst _ <| by
    rw [TopPair.Hom.fst_comp, filtrationPairMap_fst, filtrationPairMap_fst, filtrationPairMap_fst,
      filtrationMap_comp g hg f hf, TopCat.ofHom_comp]

end Map

/-! ### Multiplication by a letter on the filtration quotients -/

section LetterMul

/-- Left multiplication by the letter `x`, as a map `J_r X → J_(r+1) X`. -/
def filtrationLetterMul (x : X) (r : ℕ) : C(filtration X x₀ r, filtration X x₀ (r + 1)) where
  toFun w := ⟨letter x * (w : JamesReducedProduct X x₀), letter_mul_mem_filtration x w.property⟩
  continuous_toFun := ((continuous_const_mul _).comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_filtrationLetterMul (x : X) {r : ℕ} (w : filtration X x₀ r) :
    (filtrationLetterMul x r w : JamesReducedProduct X x₀) =
      letter x * (w : JamesReducedProduct X x₀) :=
  (rfl)

/-- Left multiplication by the letter `x` on the filtration quotients,
`J_(r+1) X / J_r X → J_(r+2) X / J_(r+1) X`: the class of a word `w` goes to the class of `x w`. -/
def filtrationQuotientLetterMul (x : X) (r : ℕ) :
    C((filtrationPair X x₀ r).ordinaryPairQuotient,
      (filtrationPair X x₀ (r + 1)).ordinaryPairQuotient) :=
  (TopPair.ordinaryPairQuotientMap <|
    TopPair.ofSubsetMap (TopCat.ofHom (filtrationLetterMul (x₀ := x₀) x (r + 1)))
      fun _ hw => letter_mul_mem_filtration x hw).hom

@[simp]
theorem filtrationQuotientLetterMul_π (x : X) {r : ℕ} (w : filtration X x₀ (r + 1)) :
    filtrationQuotientLetterMul x r ((filtrationPair X x₀ r).ordinaryPairQuotientπ w) =
      (filtrationPair X x₀ (r + 1)).ordinaryPairQuotientπ (filtrationLetterMul x (r + 1) w) :=
  (TopPair.ordinaryPairQuotientπ_naturality_apply _ _).trans
    (congrArg _ (TopPair.ofSubsetMap_fst_apply _ _ _))

@[simp]
theorem filtrationQuotientLetterMul_basepoint (x : X) (r : ℕ) :
    filtrationQuotientLetterMul x r (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint =
      (filtrationPair X x₀ (r + 1)).ordinaryPairQuotientBasepoint :=
  TopPair.ordinaryPairQuotientMap_basepoint _

/-- A reduced word of length at most `r + 1` is collapsed to the basepoint of
`J_(r+1) X / J_r X` exactly when its length is at most `r`. -/
theorem filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff {r : ℕ}
    {w : filtration X x₀ (r + 1)} :
    (filtrationPair X x₀ r).ordinaryPairQuotientπ w =
        (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint ↔
      (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r := by
  refine ((filtrationPair X x₀ r).ordinaryPairQuotientπ_eq_basepoint_iff w).trans ?_
  rw [TopPair.range_ofSubset_map]
  -- The subspace of the pair is by definition the stage `J_r X`.
  exact Iff.rfl

/-- The basepoint of `J_(r+1) X / J_r X` is closed when that of `X` is. -/
theorem isClosed_singleton_filtrationPair_ordinaryPairQuotientBasepoint
    (h : IsClosed ({x₀} : Set X)) (r : ℕ) :
    IsClosed ({(filtrationPair X x₀ r).ordinaryPairQuotientBasepoint} :
      Set (filtrationPair X x₀ r).ordinaryPairQuotient) := by
  rw [TopPair.isClosed_singleton_ordinaryPairQuotientBasepoint_iff, TopPair.range_ofSubset_map]
  exact (isClosed_filtration h r).preimage continuous_subtypeVal

/-- Multiplication by the letter of the basepoint, the unit, is constant on the filtration
quotients: it carries `J_(r+1) X` into itself. -/
@[simp]
theorem filtrationQuotientLetterMul_basepoint_left (r : ℕ)
    (z : (filtrationPair X x₀ r).ordinaryPairQuotient) :
    filtrationQuotientLetterMul x₀ r z =
      (filtrationPair X x₀ (r + 1)).ordinaryPairQuotientBasepoint := by
  obtain ⟨w, rfl⟩ := (filtrationPair X x₀ r).isQuotientMap_ordinaryPairQuotientπ.surjective z
  rw [filtrationQuotientLetterMul_π, filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff,
    coe_filtrationLetterMul, letter_basepoint, one_mul]
  exact w.property

/-- Multiplication by a letter other than the basepoint collapses only the basepoint of a
filtration quotient. -/
theorem filtrationQuotientLetterMul_eq_basepoint_iff {x : X} (hx : x ≠ x₀) {r : ℕ}
    {z : (filtrationPair X x₀ r).ordinaryPairQuotient} :
    filtrationQuotientLetterMul x r z =
        (filtrationPair X x₀ (r + 1)).ordinaryPairQuotientBasepoint ↔
      z = (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint := by
  obtain ⟨w, rfl⟩ := (filtrationPair X x₀ r).isQuotientMap_ordinaryPairQuotientπ.surjective z
  rw [filtrationQuotientLetterMul_π, filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff,
    filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff, coe_filtrationLetterMul,
    mem_filtration_iff, mem_filtration_iff, length_mul, length_letter_of_ne hx]
  omega

/-- Multiplication by a letter on the filtration quotients is jointly continuous when the letter
runs through a continuous family parametrized by a locally compact and compactly generated space. -/
theorem continuous_filtrationQuotientLetterMul {K : Type v} [TopologicalSpace K]
    [LocallyCompactSpace K] [UCompactlyGeneratedSpace.{u} K]
    {g : K → X} (hg : Continuous g) (r : ℕ) :
    Continuous fun p : K × (filtrationPair X x₀ r).ordinaryPairQuotient =>
      filtrationQuotientLetterMul (g p.1) r p.2 := by
  refine (filtrationPair X x₀ r).isQuotientMap_ordinaryPairQuotientπ.continuous_lift_prod_right ?_
  simp only [filtrationQuotientLetterMul_π]
  refine (filtrationPair X x₀ (r + 1)).ordinaryPairQuotientπ.hom.continuous.comp
    (Continuous.subtype_mk ?_ _)
  exact (continuous_mul_left_prod (continuous_letter hg)).comp
    ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst)

end LetterMul

variable (h : IsClosed ({x₀} : Set X)) (r : ℕ) [UCompactlyGeneratedSpace.{u} (Fin (r + 1) → X)]

/-- The map `Xʳ⁺¹ / fat wedge → J_(r+1) X / J_r X` induced by the reduction of words. -/
private def filtrationQuotientMap :
    (fatWedgePair X x₀ (r + 1)).ordinaryPairQuotient ⟶
      (filtrationPair X x₀ r).ordinaryPairQuotient :=
  TopPair.ordinaryPairQuotientMap <| TopPair.ofSubsetMap
    (TopCat.ofHom ⟨filtrationMk x₀, continuous_filtrationMk⟩)
    fun _ hv => mk_mem_filtration_iff_mem_fatWedge.2 hv

private theorem filtrationQuotientMap_π (v : Fin (r + 1) → X) :
    filtrationQuotientMap r ((fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientπ v) =
      (filtrationPair X x₀ r).ordinaryPairQuotientπ (filtrationMk x₀ v) :=
  (TopPair.ordinaryPairQuotientπ_naturality_apply _ _).trans
    (congrArg _ (TopPair.ofSubsetMap_fst_apply _ _ _))

include h in
private theorem isHomeomorph_filtrationQuotientMap :
    IsHomeomorph (filtrationQuotientMap (x₀ := x₀) r) := by
  have hπP := (fatWedgePair X x₀ (r + 1)).isQuotientMap_ordinaryPairQuotientπ
  rw [isHomeomorph_iff_isQuotientMap_injective]
  refine ⟨IsQuotientMap.of_comp (fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientπ.hom.continuous
    (filtrationQuotientMap r).hom.continuous ?_, ?_⟩
  · have hcomp : filtrationQuotientMap r ∘ (fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientπ =
        (filtrationPair X x₀ r).ordinaryPairQuotientπ ∘ filtrationMk x₀ :=
      funext (filtrationQuotientMap_π r)
    rw [hcomp]
    exact (filtrationPair X x₀ r).isQuotientMap_ordinaryPairQuotientπ.comp
      (isQuotientMap_filtrationMk h)
  · intro z₁ z₂ hz
    obtain ⟨v, rfl⟩ : ∃ v : Fin (r + 1) → X,
        (fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientπ v = z₁ := hπP.surjective z₁
    obtain ⟨w, rfl⟩ : ∃ w : Fin (r + 1) → X,
        (fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientπ w = z₂ := hπP.surjective z₂
    rw [filtrationQuotientMap_π, filtrationQuotientMap_π] at hz
    replace hz := ((filtrationPair X x₀ r).ordinaryPairQuotientπ_eq_iff
      (filtrationMk x₀ v) (filtrationMk x₀ w)).1 hz
    refine ((fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientπ_eq_iff v w).2 ?_
    rw [TopPair.range_ofSubset_map] at hz ⊢
    rcases hz with hz | ⟨hv, hw⟩
    · have hmk : (mk v : JamesReducedProduct X x₀) = mk w := congrArg Subtype.val hz
      by_cases hv : v ∈ fatWedge X x₀ (r + 1)
      · have hw : w ∈ fatWedge X x₀ (r + 1) := by
          rw [← mk_mem_filtration_iff_mem_fatWedge, ← hmk]
          exact mk_mem_filtration_iff_mem_fatWedge.2 hv
        exact Or.inr ⟨hv, hw⟩
      · have hw : w ∉ fatWedge X x₀ (r + 1) := fun hw => hv <| by
          rw [← mk_mem_filtration_iff_mem_fatWedge, hmk]
          exact mk_mem_filtration_iff_mem_fatWedge.2 hw
        exact Or.inl (mk_injOn (notMem_fatWedge_iff.1 hv) (notMem_fatWedge_iff.1 hw) hmk)
    · exact Or.inr
        ⟨mk_mem_filtration_iff_mem_fatWedge.1 hv, mk_mem_filtration_iff_mem_fatWedge.1 hw⟩

/-- **The filtration quotients of the James reduced product are smash powers.** For a pointed
space with closed basepoint whose power `Xʳ⁺¹` is compactly generated, the reduction of words
induces a homeomorphism from the quotient of `Xʳ⁺¹` by its fat wedge, the `(r + 1)`-fold smash
power of `X`, onto the quotient `J_(r+1) X / J_r X` of consecutive stages of the word-length
filtration. -/
def filtrationQuotientHomeomorph :
    (fatWedgePair X x₀ (r + 1)).ordinaryPairQuotient ≃ₜ
      (filtrationPair X x₀ r).ordinaryPairQuotient :=
  (isHomeomorph_filtrationQuotientMap h r).homeomorph

@[simp]
theorem filtrationQuotientHomeomorph_π (v : Fin (r + 1) → X) :
    filtrationQuotientHomeomorph h r ((fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientπ v) =
      (filtrationPair X x₀ r).ordinaryPairQuotientπ (filtrationMk x₀ v) :=
  filtrationQuotientMap_π r v

@[simp]
theorem filtrationQuotientHomeomorph_symm_π (v : Fin (r + 1) → X) :
    (filtrationQuotientHomeomorph h r).symm
        ((filtrationPair X x₀ r).ordinaryPairQuotientπ (filtrationMk x₀ v)) =
      (fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientπ v := by
  rw [Homeomorph.symm_apply_eq, filtrationQuotientHomeomorph_π]

@[simp]
theorem filtrationQuotientHomeomorph_basepoint :
    filtrationQuotientHomeomorph h r (fatWedgePair X x₀ (r + 1)).ordinaryPairQuotientBasepoint =
      (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint :=
  TopPair.ordinaryPairQuotientMap_basepoint _

end Topology

end JamesReducedProduct

end TauCeti
