/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.BalmerFavi.Idempotent

import TauCeti.CategoryTheory.Triangulated.Triangle.Tensor

/-!
# Balmer–Favi support

Let `T` be a rigidly-compactly generated tensor triangulated category, and let `K` be the category
of its compact objects. The support of an object of `K` is a closed subset of the Balmer spectrum
`Spc K`. Balmer and Favi extend it to all objects of `T`: a point `P` belongs to the support of `X`
if `X ⊗ g_{P} ≠ 0`, where `g_{P}` is the Balmer–Favi idempotent of `P`. The support of an object of
`T` need not be closed.

The definition reads "for a Balmer–Favi idempotent `G` of `P`, the object `X ⊗ G` is not zero".
Since two such idempotents are isomorphic, this holds for one of them if and only if it holds for
all of them.

Only a weakly visible point, one whose singleton is a difference of two Thomason subsets, has a
Balmer–Favi idempotent. A point that is not weakly visible does not belong to the support of any
object, so this support is meant for spectra in which all points are weakly visible, the *weakly
noetherian* ones. Most of the rules hold without this condition. It is an explicit hypothesis where
it is needed, namely for the support of the unit and of the objects of `K`. It holds for noetherian
spectra, by `TauCeti.isLocallyClosed_singleton_inverseTopology_of_noetherian`.

The objects supported in a given subset of the spectrum form a localizing tensor ideal
(`TauCeti.Spc.isLocalizingTensorIdeal_balmerFaviSupp_subset`). This contains the rules for shifts,
triangles, retracts, coproducts and tensor products. It is also the hypothesis on a support function
in `TauCeti/CategoryTheory/Triangulated/ThickTensor/Stratification.lean`, so the results of that
file apply to Balmer–Favi support.

The setting is a fully faithful monoidal triangle functor `i : K ⥤ T` as in
`TauCeti/CategoryTheory/Triangulated/BalmerSpectrum/Thomason.lean`.

## Main declarations

* `TauCeti.Spc.balmerFaviSupp`: the Balmer–Favi support of an object of `T`;
* `TauCeti.Spc.IsBalmerFaviIdempotent.mem_balmerFaviSupp_iff`: it can be computed with any
  Balmer–Favi idempotent of the point;
* `TauCeti.Spc.balmerFaviSupp_tensorObj_of_isBalmerFaviIdempotent`: tensoring with a Balmer–Favi
  idempotent of `W` intersects the support with `W`. The cases of the idempotents `e_Y` and `f_Y`
  are `TauCeti.Spc.balmerFaviSupp_tensorObj_of_isLeftIdempotent` and
  `TauCeti.Spc.balmerFaviSupp_tensorObj_of_isRightIdempotent`;
* `TauCeti.Spc.IsBalmerFaviIdempotent.balmerFaviSupp_eq_singleton`: the support of a Balmer–Favi
  idempotent of `P` is `{P}`;
* `TauCeti.Spc.balmerFaviSupp_obj_tensorObj`: the **half tensor formula**
  `Supp (x ⊗ X) = supp x ∩ Supp X` for `x` in `K`;
* `TauCeti.Spc.balmerFaviSupp_obj`: the two supports agree on `K`.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Definition 7.16 and Proposition 7.17.
* T. Barthel, D. Heard and B. Sanders, *Stratification in tensor triangular geometry with
  applications to spectral Mackey functors*, Camb. J. Math. 11 (2023),
  [arXiv:2106.15540](https://arxiv.org/abs/2106.15540), Definition 2.11, Remark 2.12, Lemma 2.13
  and Lemma 2.18.
-/

public section

universe v u

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set Topology

variable {K : Type*} [Category* K] [HasZeroObject K] [Preadditive K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [MonoidalCategory K]
  {T : Type u} [Category.{v} T] [HasZeroObject T] [Preadditive T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [MonoidalCategory T]
  (i : K ⥤ T)

/-- The Balmer–Favi support of an object `X` of `T`: the set of the points `P` of the Balmer
spectrum of `K` such that `X ⊗ G` is not zero for a Balmer–Favi idempotent `G` of `P`. By
`TauCeti.Spc.IsBalmerFaviIdempotent.mem_balmerFaviSupp_iff`, the choice of `G` does not matter. -/
def balmerFaviSupp (X : T) : Set (Spc K) :=
  {P | ∃ G, IsBalmerFaviIdempotent i {P} G ∧ ¬ IsZero (X ⊗ G)}

variable {i}

/-- The defining formula of `TauCeti.Spc.balmerFaviSupp`. -/
lemma mem_balmerFaviSupp_iff {X : T} {P : Spc K} :
    P ∈ balmerFaviSupp i X ↔ ∃ G, IsBalmerFaviIdempotent i {P} G ∧ ¬ IsZero (X ⊗ G) := Iff.rfl

/-- The points of a Balmer–Favi support are weakly visible. -/
lemma isLocallyClosed_singleton_of_mem_balmerFaviSupp {X : T} {P : Spc K}
    (hP : P ∈ balmerFaviSupp i X) : @IsLocallyClosed _ (inverseTopology (Spc K)) {P} := by
  obtain ⟨_, hG, -⟩ := mem_balmerFaviSupp_iff.1 hP
  exact hG.isLocallyClosed

/-- The Balmer–Favi support of a retract is contained in the support of the object. -/
lemma balmerFaviSupp_subset_of_retract {X Y : T} (r : Retract X Y) :
    balmerFaviSupp i X ⊆ balmerFaviSupp i Y := fun _ ⟨G, hG, hX⟩ ↦
  ⟨G, hG, fun hY ↦ hX (prop_of_retract _ (r.map (tensorRight G)) hY)⟩

/-- Isomorphic objects have the same Balmer–Favi support. -/
lemma balmerFaviSupp_congr {X Y : T} (e : X ≅ Y) : balmerFaviSupp i X = balmerFaviSupp i Y :=
  (balmerFaviSupp_subset_of_retract e.retract).antisymm
    (balmerFaviSupp_subset_of_retract e.symm.retract)

variable [BraidedCategory T]

/-! ### The axioms of a support function -/

section Axioms

variable (i) in
/-- The objects supported in `W` are those that are killed by the Balmer–Favi idempotents of the
points outside `W`. -/
private lemma balmerFaviSupp_subset_eq_iInf (W : Set (Spc K)) :
    (fun X : T ↦ balmerFaviSupp i X ⊆ W) =
      ⨅ G : {G : T // ∃ P ∉ W, IsBalmerFaviIdempotent i {P} G}, (tensorLeft G.val).kernel := by
  ext X
  simp only [iInf_apply, iInf_Prop_eq, Subtype.forall]
  refine ⟨fun h G ⟨P, hP, hG⟩ ↦ ?_, fun h P ⟨G, hG, hX⟩ ↦ ?_⟩
  · by_contra hX
    exact hP (h ⟨G, hG, fun h ↦ hX (h.of_iso (β_ G X))⟩)
  · by_contra hP
    exact hX ((h G ⟨P, hP, hG⟩).of_iso (β_ X G))

variable [∀ X : T, (tensorLeft X).CommShift ℤ] [∀ X : T, (tensorLeft X).IsTriangulated]

variable (i) in
/-- The objects of `T` whose Balmer–Favi support is contained in a given subset of the spectrum
form a thick tensor ideal. -/
instance isThickTensorIdeal_balmerFaviSupp_subset (W : Set (Spc K)) :
    IsThickTensorIdeal (fun X : T ↦ balmerFaviSupp i X ⊆ W) := by
  rw [balmerFaviSupp_subset_eq_iInf]
  infer_instance

variable (i) in
/-- If the tensor product of `T` preserves small coproducts, then the objects of `T` whose
Balmer–Favi support is contained in a given subset of the spectrum form a localizing tensor
ideal. -/
instance isLocalizingTensorIdeal_balmerFaviSupp_subset
    [∀ (X : T) (J : Type v), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
    (W : Set (Spc K)) : IsLocalizingTensorIdeal (fun X : T ↦ balmerFaviSupp i X ⊆ W) := by
  rw [balmerFaviSupp_subset_eq_iInf]
  infer_instance

lemma balmerFaviSupp_eq_empty_of_isZero {X : T} (hX : IsZero X) : balmerFaviSupp i X = ∅ :=
  subset_empty_iff.1 (prop_of_isZero (fun X : T ↦ balmerFaviSupp i X ⊆ ∅) hX)

variable (i) in
/-- If the Balmer spectrum of `K` is empty, then every object of `T` is zero. -/
theorem isZero_of_isEmpty [IsEmpty (Spc K)] [i.Monoidal] [i.Full] [i.Faithful] [i.CommShift ℤ]
    [i.IsTriangulated] (X : T) : IsZero X := by
  let := BraidedCategory.ofFullyFaithful i
  obtain ⟨_, _⟩ := i.exists_commShift_isTriangulated_tensorLeft
  have h : IsZero (𝟙_ T) := (i.map_isZero (Spc.isEmpty_iff.1 ‹_›)).of_iso (Functor.Monoidal.εIso i)
  exact ((tensorLeft X).map_isZero h).of_iso (ρ_ X).symm

open ZeroObject in
@[simp]
lemma balmerFaviSupp_zero : balmerFaviSupp i (0 : T) = ∅ :=
  balmerFaviSupp_eq_empty_of_isZero (isZero_zero T)

@[simp]
lemma balmerFaviSupp_shift (X : T) (n : ℤ) : balmerFaviSupp i (X⟦n⟧) = balmerFaviSupp i X := by
  have key (W : Set (Spc K)) : balmerFaviSupp i (X⟦n⟧) ⊆ W ↔ balmerFaviSupp i X ⊆ W :=
    prop_shift_iff_of_isStableUnderShift (fun X : T ↦ balmerFaviSupp i X ⊆ W) X n
  exact ((key _).2 subset_rfl).antisymm ((key _).1 subset_rfl)

/-- The Balmer–Favi support of the third object of a distinguished triangle is contained in the
union of the supports of the other two. -/
lemma balmerFaviSupp_obj₃_subset (S : Triangle T) (hS : S ∈ distTriang T) :
    balmerFaviSupp i S.obj₃ ⊆ balmerFaviSupp i S.obj₁ ∪ balmerFaviSupp i S.obj₂ :=
  ext_of_isTriangulatedClosed₃
    (fun X : T ↦ balmerFaviSupp i X ⊆ balmerFaviSupp i S.obj₁ ∪ balmerFaviSupp i S.obj₂) S hS
    subset_union_left subset_union_right

/-- The Balmer–Favi support of a biproduct is the union of the supports of the summands. -/
@[simp]
lemma balmerFaviSupp_biprod (X Y : T) :
    balmerFaviSupp i (X ⊞ Y) = balmerFaviSupp i X ∪ balmerFaviSupp i Y :=
  (ext_of_isTriangulatedClosed₂
    (fun Z : T ↦ balmerFaviSupp i Z ⊆ balmerFaviSupp i X ∪ balmerFaviSupp i Y) _
    (binaryBiproductTriangle_distinguished X Y) subset_union_left subset_union_right).antisymm
    (union_subset
      (balmerFaviSupp_subset_of_retract (BinaryBiproduct.bicone X Y).retract_left)
      (balmerFaviSupp_subset_of_retract (BinaryBiproduct.bicone X Y).retract_right))

/-- The support of a tensor product is contained in the intersection of the supports. For a factor
in `K`, this is an equality by `TauCeti.Spc.balmerFaviSupp_obj_tensorObj`. -/
lemma balmerFaviSupp_tensorObj_subset (X Y : T) :
    balmerFaviSupp i (X ⊗ Y) ⊆ balmerFaviSupp i X ∩ balmerFaviSupp i Y := by
  have key (X Y : T) : balmerFaviSupp i (X ⊗ Y) ⊆ balmerFaviSupp i Y :=
    prop_tensor_of_tensorLE_top (P := fun Z : T ↦ balmerFaviSupp i Z ⊆ balmerFaviSupp i Y)
      (Q := fun Z : T ↦ balmerFaviSupp i Z ⊆ balmerFaviSupp i Y) X subset_rfl
  exact subset_inter ((balmerFaviSupp_congr (β_ X Y)).trans_subset (key Y X)) (key X Y)

/-- The Balmer–Favi support of a small coproduct is the union of the supports of the summands. -/
@[simp]
lemma balmerFaviSupp_sigmaObj
    [∀ (X : T) (J : Type v), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
    {J : Type v} (X : J → T) [HasCoproduct X] :
    balmerFaviSupp i (∐ X) = ⋃ j, balmerFaviSupp i (X j) := by
  classical
  refine subset_antisymm ?_ (iUnion_subset fun j ↦ balmerFaviSupp_subset_of_retract
    ⟨Sigma.ι X j, Sigma.desc (Pi.single j (𝟙 (X j))), by simp⟩)
  exact prop_colimit (fun Y : T ↦ balmerFaviSupp i Y ⊆ ⋃ j, balmerFaviSupp i (X j)) _
    fun j ↦ subset_iUnion_of_subset j.as subset_rfl

end Axioms

/-! ### Independence of the idempotent -/

variable [∀ X : T, (tensorLeft X).CommShift ℤ] [∀ X : T, (tensorLeft X).IsTriangulated]
  [∀ (X : T) (J : Type v), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [i.Monoidal] [RightRigidCategory K] [i.Full] [i.Faithful] [i.CommShift ℤ]
  [i.IsTriangulated] [HasCoproducts.{v} T] [EssentiallySmall.{v} K]
  (hi : i.essImage.localizingClosure = ⊤) (h₁ : IsCompactForCoproducts (𝟙_ T))
  {P : Spc K} {W : Set (Spc K)} {G : T}

include hi h₁

/-- **The Balmer–Favi support can be computed with any Balmer–Favi idempotent of the point.** -/
theorem IsBalmerFaviIdempotent.mem_balmerFaviSupp_iff (hG : IsBalmerFaviIdempotent i {P} G)
    (X : T) : P ∈ balmerFaviSupp i X ↔ ¬ IsZero (X ⊗ G) := by
  refine ⟨fun ⟨G', hG', h⟩ ↦ ?_, fun h ↦ ⟨G, hG, h⟩⟩
  obtain ⟨e⟩ := hG.nonempty_iso hi h₁ hG'
  rwa [(whiskerLeftIso X e).isZero_iff]

/-- The Balmer–Favi support of the unit is the set of the weakly visible points. -/
theorem mem_balmerFaviSupp_unit_iff :
    P ∈ balmerFaviSupp i (𝟙_ T) ↔ @IsLocallyClosed _ (inverseTopology (Spc K)) {P} := by
  rw [← exists_isBalmerFaviIdempotent_iff i hi h₁, Spc.mem_balmerFaviSupp_iff]
  refine exists_congr fun G ↦ and_iff_left_of_imp fun hG ↦ ?_
  have := hasCoproductsOfShape_of_small.{v} T ℕ
  rw [(λ_ G).isZero_iff, hG.isZero_iff hi h₁]
  exact (singleton_nonempty P).ne_empty

/-- If all points of the spectrum are weakly visible, then the support of the unit is the whole
spectrum. -/
theorem balmerFaviSupp_unit
    (hK : ∀ P : Spc K, @IsLocallyClosed _ (inverseTopology (Spc K)) {P}) :
    balmerFaviSupp i (𝟙_ T) = univ :=
  eq_univ_of_forall fun P ↦ (mem_balmerFaviSupp_unit_iff hi h₁).2 (hK P)

/-- If the spectrum has only one point, then this point belongs to the support of all nonzero
objects. -/
theorem mem_balmerFaviSupp_iff_of_subsingleton [Subsingleton (Spc K)] (P : Spc K) (X : T) :
    P ∈ balmerFaviSupp i X ↔ ¬ IsZero X := by
  have h : IsBalmerFaviIdempotent i {P} (𝟙_ T) := by
    rw [Subsingleton.eq_univ_of_nonempty (singleton_nonempty P)]
    exact isBalmerFaviIdempotent_univ
  rw [h.mem_balmerFaviSupp_iff hi h₁, (ρ_ X).isZero_iff]

/-! ### Tensoring with idempotents -/

/-- **Tensoring with a Balmer–Favi idempotent of `W` intersects the support with `W`.** -/
theorem balmerFaviSupp_tensorObj_of_isBalmerFaviIdempotent (hG : IsBalmerFaviIdempotent i W G)
    (X : T) : balmerFaviSupp i (X ⊗ G) = balmerFaviSupp i X ∩ W := by
  have := hasCoproductsOfShape_of_small.{v} T ℕ
  ext P
  have key {H : T} (hH : IsBalmerFaviIdempotent i {P} H) :
      IsZero ((X ⊗ G) ⊗ H) ↔ (P ∈ W → IsZero (X ⊗ H)) := by
    rw [(α_ X G H).isZero_iff]
    by_cases hP : P ∈ W
    · obtain ⟨e⟩ := hG.nonempty_tensorObj_iso hi h₁ hH (singleton_subset_iff.2 hP)
      simp [hP, (whiskerLeftIso X e).isZero_iff]
    · simpa [hP] using (tensorLeft X).map_isZero (((hG.tensorObj hi h₁ hH).isZero_iff hi h₁).2
        (inter_singleton_of_notMem hP))
  simp only [mem_inter_iff, Spc.mem_balmerFaviSupp_iff]
  grind

/-- Tensoring with the left idempotent `e_Y` of a Thomason subset `Y` intersects the support with
`Y`. -/
theorem balmerFaviSupp_tensorObj_of_isLeftIdempotent {Y : Set (Spc K)}
    (hY : IsOpen[inverseTopology (Spc K)] Y) {E : T}
    (hE : (localizingSupportedOn i Y).IsLeftIdempotent E) (X : T) :
    balmerFaviSupp i (X ⊗ E) = balmerFaviSupp i X ∩ Y :=
  balmerFaviSupp_tensorObj_of_isBalmerFaviIdempotent hi h₁
    (isBalmerFaviIdempotent_of_isLeftIdempotent hY hE) X

/-- Tensoring with the right idempotent `f_Y` of a Thomason subset `Y` removes `Y` from the
support. -/
theorem balmerFaviSupp_tensorObj_of_isRightIdempotent {Y : Set (Spc K)}
    (hY : IsOpen[inverseTopology (Spc K)] Y) {F : T}
    (hF : (localizingSupportedOn i Y).IsRightIdempotent F) (X : T) :
    balmerFaviSupp i (X ⊗ F) = balmerFaviSupp i X \ Y :=
  balmerFaviSupp_tensorObj_of_isBalmerFaviIdempotent hi h₁ (isBalmerFaviIdempotent_compl hY hF) X

/-- The Balmer–Favi support of a Balmer–Favi idempotent of `W` consists of the weakly visible points
of `W`. -/
theorem IsBalmerFaviIdempotent.balmerFaviSupp_eq (hG : IsBalmerFaviIdempotent i W G) :
    balmerFaviSupp i G = {P ∈ W | @IsLocallyClosed _ (inverseTopology (Spc K)) {P}} := by
  ext P
  rw [← balmerFaviSupp_congr (λ_ G), balmerFaviSupp_tensorObj_of_isBalmerFaviIdempotent hi h₁ hG,
    mem_inter_iff, mem_balmerFaviSupp_unit_iff hi h₁, and_comm, mem_sep_iff]

/-- The Balmer–Favi support of a Balmer–Favi idempotent of a point is this point. -/
theorem IsBalmerFaviIdempotent.balmerFaviSupp_eq_singleton
    (hG : IsBalmerFaviIdempotent i {P} G) : balmerFaviSupp i G = {P} := by
  rw [hG.balmerFaviSupp_eq hi h₁, sep_eq_self_iff_mem_true]
  rintro _ rfl
  exact hG.isLocallyClosed

/-! ### Objects of `K` -/

/-- **The half tensor formula.** For `X` in `K` and `Y` in `T`, the support of the tensor product is
the intersection of the support of `X` in the Balmer spectrum with the Balmer–Favi support of
`Y`. -/
theorem balmerFaviSupp_obj_tensorObj (X : K) (Y : T) :
    balmerFaviSupp i (i.obj X ⊗ Y) = supp X ∩ balmerFaviSupp i Y := by
  have := hasCoproductsOfShape_of_small.{v} T ℕ
  let := BraidedCategory.ofFullyFaithful i
  obtain ⟨_, _⟩ := i.exists_commShift_isTriangulated_tensorLeft
  have hX : IsOpen[inverseTopology (Spc K)] (supp X) :=
    isOpen_inverseTopology_of_isClosed (isClosed_supp X) (isCompact_compl_supp X)
  ext P
  have key {G : T} (hG : IsBalmerFaviIdempotent i {P} G) :
      IsZero ((i.obj X ⊗ Y) ⊗ G) ↔ (P ∈ supp X → IsZero (Y ⊗ G)) := by
    rw [(α_ (i.obj X) Y G).isZero_iff]
    refine ⟨fun h hP ↦ ?_, fun h ↦ ?_⟩
    · -- The objects killed by `Y ⊗ G` form an ideal that contains `X`, so it contains `T_(supp X)`,
      -- and `G` lies in `T_(supp X)`.
      have hle : localizingSupportedOn i (supp X) ≤
          (tensorLeft (Y ⊗ G)).kernel :=
        (localizingSupportedOn_supp_le_iff i).2 (h.of_iso (β_ _ _))
      obtain ⟨e⟩ := hG.nonempty_tensorObj_iso hi h₁ hG subset_rfl
      exact (hle G ((hG.localizingSupportedOn_iff hi h₁ hX).2 (singleton_subset_iff.2 hP))).of_iso
        (whiskerLeftIso Y e.symm ≪≫ (α_ Y G G).symm)
    · by_cases hP : P ∈ supp X
      · exact (tensorLeft (i.obj X)).map_isZero (h hP)
      · -- `X` lies in `T_(supp X)`, and `G` is right orthogonal to it.
        have := isLocalizingTensorIdeal_rightOrthogonal_localizingSupportedOn i hi h₁ (supp X)
        exact isZero_tensorObj_of_rightOrthogonal (localizingSupportedOn_obj i subset_rfl)
          (prop_tensor_of_tensorLE_top Y ((hG.rightOrthogonal_localizingSupportedOn_iff hi h₁ hX).2
            (disjoint_singleton_left.2 hP)))
  simp only [mem_inter_iff, Spc.mem_balmerFaviSupp_iff]
  grind

/-- **Balmer–Favi support extends the support of the Balmer spectrum.** If all points of the
spectrum are weakly visible, then the Balmer–Favi support of an object of `K` is its support in the
Balmer spectrum. -/
theorem balmerFaviSupp_obj (hK : ∀ P : Spc K, @IsLocallyClosed _ (inverseTopology (Spc K)) {P})
    (X : K) : balmerFaviSupp i (i.obj X) = supp X := by
  rw [← balmerFaviSupp_congr (ρ_ (i.obj X)), balmerFaviSupp_obj_tensorObj hi h₁,
    balmerFaviSupp_unit hi h₁ hK, inter_univ]

end TauCeti.Spc
