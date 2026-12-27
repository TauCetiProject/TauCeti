/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.Algebra.Homology.DieudonneComplex.Colimits
public import TauCeti.Algebra.Homology.DieudonneComplex.Decalage
public import TauCeti.Algebra.Homology.DieudonneComplex.TorsionFreeQuotient
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.Algebra.Homology.CochainComplex.NormalizedDecalage.Colimits
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.CategoryTheory.ObjectProperty.Reflective

/-!
# The saturation of a Dieudonné complex

Every Dieudonné complex `M` has a *saturation* (Bhatt–Lurie–Mathew): a morphism `M ⟶ Sat(M)` to a
saturated Dieudonné complex through which every morphism from `M` to a saturated Dieudonné complex
factors uniquely. So `Sat` is left adjoint to the inclusion of saturated Dieudonné complexes.

When `M` is `p`-torsion-free, `Sat(M)` is the colimit of the sequence
`M ⟶ E_p(M) ⟶ E_p(E_p(M)) ⟶ ⋯` of iterated normalized décalages, whose transition maps are given
by the Frobenius. In general it is the colimit of this sequence for the largest `p`-torsion-free
quotient `M / M[p^∞]`. An element `x` of `M` becomes zero in `Sat(M)` iff `pʳ Fᵏ x = 0` for some
`r` and `k`, and every element of `Sat(M)` is carried into the image of `M` by a power of the
Frobenius.

The saturated de Rham–Witt complex is the strict completion of a saturation.

## Main definitions

* `TauCeti.DieudonneComplex.decalageSequence`: the sequence of iterated normalized décalages of a
  `p`-torsion-free Dieudonné complex.
* `TauCeti.DieudonneComplex.saturation`: the saturation `Sat(M)`.
* `TauCeti.DieudonneComplex.toSaturation`: the unit `M ⟶ Sat(M)`.
* `TauCeti.DieudonneComplex.saturationHomEquiv`: the universal property.
* `TauCeti.DieudonneComplex.saturationIsoColimit`: for `p`-torsion-free `M`, `Sat(M)` is the
  colimit of the iterated décalages of `M`.
* `TauCeti.DieudonneComplex.saturationFunctor` and
  `TauCeti.DieudonneComplex.saturationAdjunction`: saturation as a left adjoint.

## Main results

* `TauCeti.DieudonneComplex.isSaturated_saturation`: `Sat(M)` is saturated.
* `TauCeti.DieudonneComplex.isIso_toSaturation_iff`: the unit is an isomorphism iff `M` is
  saturated.
* `TauCeti.DieudonneComplex.toSaturation_f_apply_eq_zero_iff` and
  `TauCeti.DieudonneComplex.exists_toSaturation_eq_F_iterate`: the kernel and the image of the
  unit.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  arXiv:1805.05501, §2.3, Proposition 2.3.1 and Corollary 2.3.2.
-/

public section

open CategoryTheory Limits CochainComplex

universe u

namespace TauCeti

namespace DieudonneComplex

variable {p : ℕ} {M N K : DieudonneComplex.{u} p}

section Sequence

variable (hM : ∀ n, IsSMulRegular (M.X n) p)

variable (M) in
/-- The iterated normalized décalages `M`, `E_p(M)`, `E_p(E_p(M))`, … of a `p`-torsion-free
Dieudonné complex `M`, together with the fact that they are `p`-torsion-free. -/
@[expose]
noncomputable def iteratedDecalage :
    ℕ → {N : DieudonneComplex.{u} p // ∀ n, IsSMulRegular (N.X n) p}
  | 0 => ⟨M, hM⟩
  | k + 1 => ⟨(iteratedDecalage k).val.decalage (iteratedDecalage k).property,
      isSMulRegular_decalage (iteratedDecalage k).property⟩

lemma iteratedDecalage_zero : M.iteratedDecalage hM 0 = ⟨M, hM⟩ :=
  rfl

/-- The `(k + 1)`-st iterated décalage is the normalized décalage of the `k`-th. -/
lemma iteratedDecalage_succ (k : ℕ) :
    (M.iteratedDecalage hM (k + 1)).val =
      (M.iteratedDecalage hM k).val.decalage (M.iteratedDecalage hM k).property :=
  rfl

variable (M) in
/-- The sequence `M ⟶ E_p(M) ⟶ E_p(E_p(M)) ⟶ ⋯` of iterated normalized décalages of a
`p`-torsion-free Dieudonné complex `M`; each transition map is the Frobenius `α_F : N ⟶ E_p(N)` of
its source `N`. -/
@[expose, simps! obj]
noncomputable def decalageSequence : ℕ ⥤ DieudonneComplex.{u} p :=
  Functor.ofSequence (X := fun k ↦ (M.iteratedDecalage hM k).val)
    fun k ↦ (M.iteratedDecalage hM k).val.toDecalage (M.iteratedDecalage hM k).property

@[simp]
lemma decalageSequence_map_succ (k : ℕ) :
    (M.decalageSequence hM).map (homOfLE (Nat.le_add_right k 1)) =
      (M.iteratedDecalage hM k).val.toDecalage (M.iteratedDecalage hM k).property :=
  Functor.ofSequence_map_homOfLE_succ _ k

section Cocone

variable {hM} (c : Cocone (M.decalageSequence hM))

/-- The morphism from `M` to the apex of a cocone on its sequence of iterated décalages. -/
def decalageSequenceι : M ⟶ c.pt :=
  c.ι.app 0

/-- The morphism from `M` to the apex of a cocone is the leg at `0`. -/
lemma decalageSequenceι_eq : decalageSequenceι c = c.ι.app 0 :=
  (rfl)

/-- The leg at `k` of a cocone on the sequence of iterated décalages. -/
private noncomputable def stageι (k : ℕ) : (M.iteratedDecalage hM k).val ⟶ c.pt :=
  c.ι.app k

private lemma toDecalage_comp_stageι (k : ℕ) :
    (M.iteratedDecalage hM k).val.toDecalage (M.iteratedDecalage hM k).property ≫ stageι c (k + 1) =
      stageι c k := by
  rw [← decalageSequence_map_succ]
  exact c.w _

/-- The Frobenius of the apex sends the image of `x ∈ E_p(N)` to the image of `x ∈ N`, for `N` the
`k`-th iterated décalage. -/
private lemma F_stageι_succ_apply (k : ℕ) {n : ℤ} (x : (M.iteratedDecalage hM (k + 1)).val.X n) :
    (c.pt.F n).hom (((stageι c (k + 1)).hom.f n).hom x) =
      ((stageι c k).hom.f n).hom x.val := by
  -- With `y ∈ N` the element underlying `x`, `F (ι x) = ι (F x) = ι (α_F y)`.
  refine ((stageι c (k + 1)).comm_F_apply n x).symm.trans ?_
  refine (congrArg ((stageι c (k + 1)).hom.f n).hom
    (toDecalage_f_val (M.iteratedDecalage hM k).property x).symm).trans ?_
  exact congrArg (fun g ↦ (g.hom.f n).hom x.val) (toDecalage_comp_stageι c k)

/-- The transition map over `m` steps vanishes on the elements killed by `Fᵐ`. -/
private lemma decalageSequence_map_f_apply_eq_zero_iff (k m : ℕ) {n : ℤ}
    (x : (M.iteratedDecalage hM k).val.X n) :
    (((M.decalageSequence hM).map (homOfLE (Nat.le_add_right k m))).hom.f n).hom x = 0 ↔
      (⇑((M.iteratedDecalage hM k).val.F n).hom)^[m] x = 0 := by
  induction m generalizing x with
  | zero =>
    have : (M.decalageSequence hM).map (homOfLE (Nat.le_add_right k 0)) = 𝟙 _ :=
      (M.decalageSequence hM).map_id k
    rw [this, id_hom, HomologicalComplex.id_f, Function.iterate_zero_apply]
    -- `x` lives in the `k`-th iterated décalage, which is `(M.decalageSequence hM).obj k` by
    -- unfolding `decalageSequence`. `rw` does not unfold it, so `id_apply` is given as a term.
    exact Eq.congr_left (AddCommGrpCat.id_apply _ x)
  | succ m ih =>
    rw [Function.iterate_succ_apply, ← ih]
    have h : (M.decalageSequence hM).map (homOfLE (Nat.le_add_right k (m + 1))) =
        (M.decalageSequence hM).map (homOfLE (Nat.le_add_right k m)) ≫
          (M.decalageSequence hM).map (homOfLE (Nat.le_add_right (k + m) 1)) := by
      -- The endpoints `k + (m + 1)` and `(k + m) + 1` agree by definition of addition.
      rw [← Functor.map_comp, homOfLE_comp]
    rw [h, decalageSequence_map_succ]
    -- The element underlying `α_F y` is `F y`, and the transition maps commute with `F`.
    refine Subtype.ext_iff.trans (Eq.congr_left ?_)
    exact (toDecalage_f_apply _ _).trans (Hom.comm_F_apply _ n x).symm

variable {c}

section IsColimit

variable (hc : IsColimit c)

include hc

/-- Every element of the colimit comes from an iterated décalage. -/
private lemma exists_stageι_eq {n : ℤ} (z : c.pt.X n) :
    ∃ (k : ℕ) (x : (M.iteratedDecalage hM k).val.X n), ((stageι c k).hom.f n).hom x = z :=
  HomologicalComplex.isColimit_exists_rep (isColimitOfPreserves (forget p) hc) z

private lemma stageι_f_apply_eq_zero_iff (k : ℕ) {n : ℤ} (x : (M.iteratedDecalage hM k).val.X n) :
    ((stageι c k).hom.f n).hom x = 0 ↔
      ∃ m, (⇑((M.iteratedDecalage hM k).val.F n).hom)^[m] x = 0 := by
  have h := HomologicalComplex.isColimit_ι_eq_iff (isColimitOfPreserves (forget p) hc) (j := k) x 0
  rw [map_zero] at h
  refine h.trans ⟨fun ⟨j, f, hf⟩ ↦ ?_, fun ⟨m, hm⟩ ↦
    ⟨k + m, homOfLE (Nat.le_add_right k m), ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
    exact ⟨m, (decalageSequence_map_f_apply_eq_zero_iff k m x).1 (hf.trans (map_zero _))⟩
  · exact ((decalageSequence_map_f_apply_eq_zero_iff k m x).2 hm).trans (map_zero _).symm

/-- The colimit of the iterated normalized décalages of a `p`-torsion-free Dieudonné complex is
saturated. -/
lemma isSaturated_of_isColimit_decalageSequence : c.pt.IsSaturated := by
  have hc' := isColimitOfPreserves (forget p) hc
  refine ⟨fun n ↦ HomologicalComplex.isSMulRegular_of_isColimit hc' fun k ↦
    (M.iteratedDecalage hM k).property n, fun n ↦
      (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun n z hz ↦ ?_⟩
  · obtain ⟨k, x, rfl⟩ := exists_stageι_eq hc z
    obtain ⟨m, hm⟩ := (stageι_f_apply_eq_zero_iff hc k _).1
      (((stageι c k).comm_F_apply n x).trans hz)
    exact (stageι_f_apply_eq_zero_iff hc k x).2
      ⟨m + 1, (Function.iterate_succ_apply _ _ _).trans hm⟩
  · obtain ⟨k, x, hx, rfl⟩ := isColimit_exists_rep_mem_decalageAddSubgroup hc' hz
    exact ⟨((stageι c (k + 1)).hom.f n).hom ⟨x, hx⟩, F_stageι_succ_apply c k ⟨x, hx⟩⟩

/-- An element of `M` vanishes in the colimit of the iterated normalized décalages iff it is
killed by a power of the Frobenius. -/
lemma decalageSequenceι_f_apply_eq_zero_iff {n : ℤ} (x : M.X n) :
    ((decalageSequenceι c).hom.f n).hom x = 0 ↔ ∃ k, (⇑(M.F n).hom)^[k] x = 0 :=
  stageι_f_apply_eq_zero_iff hc 0 x

/-- Every element of the colimit of the iterated normalized décalages of `M` is carried into the
image of `M` by a power of the Frobenius. -/
lemma exists_decalageSequenceι_eq_F_iterate {n : ℤ} (z : c.pt.X n) :
    ∃ (k : ℕ) (x : M.X n),
      ((decalageSequenceι c).hom.f n).hom x = (⇑(c.pt.F n).hom)^[k] z := by
  obtain ⟨k, x, rfl⟩ := exists_stageι_eq hc z
  refine ⟨k, ?_⟩
  induction k with
  | zero => exact ⟨x, rfl⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih x.val
    refine ⟨y, hy.trans ?_⟩
    rw [Function.iterate_succ_apply]
    exact congrArg _ (F_stageι_succ_apply c k x).symm

/-- Morphisms from the colimit of the iterated normalized décalages of `M` to a Dieudonné complex
with injective Frobenius, for instance a saturated one, are determined by their restrictions to
`M`. -/
lemma decalageSequence_hom_ext (hK : ∀ n, Function.Injective (K.F n).hom) {g g' : c.pt ⟶ K}
    (h : decalageSequenceι c ≫ g = decalageSequenceι c ≫ g') : g = g' := by
  -- The leg at `k` is `stageι c k`, whose source is stated as an iterated décalage.
  suffices h : ∀ k, stageι c k ≫ g = stageι c k ≫ g' from hc.hom_ext h
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    have hk (g : c.pt ⟶ K) :
        (M.iteratedDecalage hM k).val.toDecalage (M.iteratedDecalage hM k).property ≫
          stageι c (k + 1) ≫ g = stageι c k ≫ g :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (toDecalage_comp_stageι c k))
    exact decalage_hom_ext (M.iteratedDecalage hM k).property hK
      ((hk g).trans (ih.trans (hk g').symm))

end IsColimit

/-- The extensions of a morphism from `M` to a saturated Dieudonné complex to the iterated
normalized décalages of `M`. -/
private noncomputable def iteratedDecalageDesc (hK : K.IsSaturated) (f : M ⟶ K) :
    ∀ k, (M.iteratedDecalage hM k).val ⟶ K
  | 0 => f
  | k + 1 => hK.decalageDesc (M.iteratedDecalage hM k).property (iteratedDecalageDesc hK f k)

/-- The factorization through the colimit of the iterated normalized décalages of `M` of a
morphism from `M` to a saturated Dieudonné complex. -/
noncomputable def decalageSequenceDesc (hc : IsColimit c) (hK : K.IsSaturated) (f : M ⟶ K) :
    c.pt ⟶ K :=
  hc.desc
    { pt := K
      ι := NatTrans.ofSequence (iteratedDecalageDesc hK f) fun k ↦ by
        rw [decalageSequence_map_succ]
        exact (hK.toDecalage_comp_decalageDesc _ _).trans (Category.comp_id _).symm }

@[reassoc (attr := simp)]
lemma decalageSequenceι_comp_decalageSequenceDesc (hc : IsColimit c) (hK : K.IsSaturated)
    (f : M ⟶ K) : decalageSequenceι c ≫ decalageSequenceDesc hc hK f = f :=
  hc.fac _ 0

end Cocone

end Sequence

section Saturation

variable (M) in
/-- The colimit cocone on the iterated normalized décalages of `M / M[p^∞]`. -/
private noncomputable def saturationCocone :
    Cocone (M.torsionFreeQuotient.decalageSequence M.isSMulRegular_torsionFreeQuotient) :=
  colimit.cocone _

variable (M) in
private noncomputable def isColimitSaturationCocone : IsColimit M.saturationCocone :=
  colimit.isColimit _

variable (M) in
/-- The saturation `Sat(M)` of a Dieudonné complex `M`: the colimit of the iterated normalized
décalages of its largest `p`-torsion-free quotient. -/
noncomputable def saturation : DieudonneComplex.{u} p :=
  M.saturationCocone.pt

variable (M) in
/-- The canonical morphism `M ⟶ Sat(M)`. -/
noncomputable def toSaturation : M ⟶ M.saturation :=
  M.toTorsionFreeQuotient ≫ decalageSequenceι M.saturationCocone

/-- Composition with `M ⟶ Sat(M)` is composition with the projection to `M / M[p^∞]` and with the
map to the colimit of its iterated décalages. -/
private lemma toSaturation_comp (g : M.saturation ⟶ K) :
    M.toSaturation ≫ g = M.toTorsionFreeQuotient ≫ decalageSequenceι M.saturationCocone ≫ g :=
  Category.assoc _ _ _

variable (M) in
/-- The saturation of a Dieudonné complex is saturated. -/
lemma isSaturated_saturation : M.saturation.IsSaturated :=
  isSaturated_of_isColimit_decalageSequence M.isColimitSaturationCocone

/-- An element `x` of `M` vanishes in `Sat(M)` iff `pʳ Fᵏ x = 0` for some `r` and `k`. -/
@[simp]
lemma toSaturation_f_apply_eq_zero_iff {n : ℤ} {x : M.X n} :
    (M.toSaturation.hom.f n).hom x = 0 ↔ ∃ k r : ℕ, p ^ r • (⇑(M.F n).hom)^[k] x = 0 := by
  have h (k : ℕ) : (⇑(M.torsionFreeQuotient.F n).hom)^[k]
      ((M.toTorsionFreeQuotient.hom.f n).hom x) =
        (M.toTorsionFreeQuotient.hom.f n).hom ((⇑(M.F n).hom)^[k] x) :=
    (Function.Semiconj.iterate_right (M.toTorsionFreeQuotient.comm_F_apply n) k x).symm
  refine (decalageSequenceι_f_apply_eq_zero_iff M.isColimitSaturationCocone _).trans ?_
  exact exists_congr fun k ↦ (Eq.congr_left (h k)).trans
    M.toTorsionFreeQuotient_f_apply_eq_zero_iff

/-- Every element of `Sat(M)` is carried into the image of `M` by a power of the Frobenius. -/
lemma exists_toSaturation_eq_F_iterate {n : ℤ} (z : M.saturation.X n) :
    ∃ (k : ℕ) (x : M.X n),
      (M.toSaturation.hom.f n).hom x = (⇑(M.saturation.F n).hom)^[k] z := by
  obtain ⟨k, y, hy⟩ := exists_decalageSequenceι_eq_F_iterate M.isColimitSaturationCocone z
  obtain ⟨x, rfl⟩ := M.toTorsionFreeQuotient_f_surjective n y
  exact ⟨k, x, hy⟩

/-- Morphisms from `Sat(M)` to a Dieudonné complex with injective Frobenius, for instance a
saturated one, are determined by their composites with `M ⟶ Sat(M)`. -/
lemma saturation_hom_ext (hK : ∀ n, Function.Injective (K.F n).hom) {g g' : M.saturation ⟶ K}
    (h : M.toSaturation ≫ g = M.toSaturation ≫ g') : g = g' :=
  decalageSequence_hom_ext M.isColimitSaturationCocone hK <| torsionFreeQuotient_hom_ext <| by
    rw [← toSaturation_comp, ← toSaturation_comp, h]

/-- The factorization `Sat(M) ⟶ K` of a morphism `M ⟶ K` to a saturated Dieudonné complex. -/
noncomputable def saturationDesc (hK : K.IsSaturated) (f : M ⟶ K) : M.saturation ⟶ K :=
  decalageSequenceDesc M.isColimitSaturationCocone hK (torsionFreeQuotientDesc hK.isSMulRegular f)

@[reassoc (attr := simp)]
lemma toSaturation_comp_saturationDesc (hK : K.IsSaturated) (f : M ⟶ K) :
    M.toSaturation ≫ saturationDesc hK f = f := by
  rw [toSaturation_comp, saturationDesc, decalageSequenceι_comp_decalageSequenceDesc,
    toTorsionFreeQuotient_comp_torsionFreeQuotientDesc]

/-- For a saturated Dieudonné complex `K`, precomposition with `M ⟶ Sat(M)` is a bijection
`(Sat(M) ⟶ K) ≃ (M ⟶ K)` (Bhatt–Lurie–Mathew, Proposition 2.3.1). -/
noncomputable def saturationHomEquiv (hK : K.IsSaturated) : (M.saturation ⟶ K) ≃ (M ⟶ K) where
  toFun g := M.toSaturation ≫ g
  invFun f := saturationDesc hK f
  left_inv _ := saturation_hom_ext hK.injective_F (toSaturation_comp_saturationDesc hK _)
  right_inv f := toSaturation_comp_saturationDesc hK f

@[simp]
lemma saturationHomEquiv_apply (hK : K.IsSaturated) (g : M.saturation ⟶ K) :
    saturationHomEquiv hK g = M.toSaturation ≫ g :=
  (rfl)

@[simp]
lemma saturationHomEquiv_symm_apply (hK : K.IsSaturated) (f : M ⟶ K) :
    (saturationHomEquiv hK).symm f = saturationDesc hK f :=
  (rfl)

variable (M) in
/-- For a `p`-torsion-free Dieudonné complex `M`, the saturation `Sat(M)` is the colimit of the
sequence `M ⟶ E_p(M) ⟶ E_p(E_p(M)) ⟶ ⋯`. -/
noncomputable def saturationIsoColimit (hM : ∀ n, IsSMulRegular (M.X n) p) :
    M.saturation ≅ colimit (M.decalageSequence hM) :=
  have hc := colimit.isColimit (M.decalageSequence hM)
  { hom := saturationDesc (isSaturated_of_isColimit_decalageSequence hc) (decalageSequenceι _)
    inv := decalageSequenceDesc hc M.isSaturated_saturation M.toSaturation
    hom_inv_id := saturation_hom_ext M.isSaturated_saturation.injective_F (by simp)
    inv_hom_id := decalageSequence_hom_ext hc
      (isSaturated_of_isColimit_decalageSequence hc).injective_F (by simp) }

variable (M) in
/-- For a `p`-torsion-free Dieudonné complex `M`, the cochain complex underlying `Sat(M)` is the
colimit in cochain complexes of the sequence `M ⟶ E_p(M) ⟶ E_p(E_p(M)) ⟶ ⋯`. -/
noncomputable def saturationForgetIsoColimit (hM : ∀ n, IsSMulRegular (M.X n) p) :
    M.saturation.toCochainComplex ≅ colimit (M.decalageSequence hM ⋙ forget p) :=
  (forget p).mapIso (M.saturationIsoColimit hM) ≪≫ preservesColimitIso (forget p) _

@[reassoc (attr := simp)]
lemma toSaturation_comp_saturationIsoColimit_hom (hM : ∀ n, IsSMulRegular (M.X n) p) :
    M.toSaturation ≫ (M.saturationIsoColimit hM).hom =
      colimit.ι (M.decalageSequence hM) 0 :=
  toSaturation_comp_saturationDesc _ _

@[reassoc (attr := simp)]
lemma toSaturation_hom_comp_saturationForgetIsoColimit_hom
    (hM : ∀ n, IsSMulRegular (M.X n) p) :
    M.toSaturation.hom ≫ (M.saturationForgetIsoColimit hM).hom =
      colimit.ι (M.decalageSequence hM ⋙ forget p) 0 := by
  have h : (forget p).map M.toSaturation ≫ (forget p).map (M.saturationIsoColimit hM).hom ≫
      (preservesColimitIso (forget p) (M.decalageSequence hM)).hom =
        colimit.ι (M.decalageSequence hM ⋙ forget p) 0 := by
    rw [← Functor.map_comp_assoc, toSaturation_comp_saturationIsoColimit_hom]
    -- `M` is the term at `0` of the sequence by unfolding `decalageSequence`, which `rw` does
    -- not do.
    exact ι_preservesColimitIso_hom (forget p) _ 0
  -- This is the claim, by the definitions of `saturationForgetIsoColimit` and of `forget`: the
  -- functor `forget p` sends `f` to `f.hom`.
  exact h

end Saturation

section Functoriality

/-- The morphism `Sat(M) ⟶ Sat(N)` induced by a morphism `M ⟶ N` of Dieudonné complexes. -/
noncomputable def saturationMap (f : M ⟶ N) : M.saturation ⟶ N.saturation :=
  saturationDesc N.isSaturated_saturation (f ≫ N.toSaturation)

/-- The canonical morphism `M ⟶ Sat(M)` is natural in `M`. -/
@[reassoc (attr := simp)]
lemma toSaturation_comp_saturationMap (f : M ⟶ N) :
    M.toSaturation ≫ saturationMap f = f ≫ N.toSaturation :=
  toSaturation_comp_saturationDesc _ _

@[simp]
lemma saturationMap_id : saturationMap (𝟙 M) = 𝟙 M.saturation :=
  saturation_hom_ext M.isSaturated_saturation.injective_F (by simp)

@[simp]
lemma saturationMap_comp (f : M ⟶ N) (g : N ⟶ K) :
    saturationMap (f ≫ g) = saturationMap f ≫ saturationMap g :=
  saturation_hom_ext K.isSaturated_saturation.injective_F (by simp)

@[reassoc (attr := simp)]
lemma saturationMap_comp_saturationDesc (hK : K.IsSaturated) (f : M ⟶ N) (g : N ⟶ K) :
    saturationMap f ≫ saturationDesc hK g = saturationDesc hK (f ≫ g) :=
  saturation_hom_ext hK.injective_F (by simp)

/-- The factorization of `f ≫ g` through `Sat(M)` is the factorization of `f` followed by `g`. -/
@[reassoc]
lemma saturationDesc_comp (hN : N.IsSaturated) (hK : K.IsSaturated) (f : M ⟶ N) (g : N ⟶ K) :
    saturationDesc hN f ≫ g = saturationDesc hK (f ≫ g) :=
  saturation_hom_ext hK.injective_F (by simp)

@[simp]
lemma saturationDesc_toSaturation :
    saturationDesc M.isSaturated_saturation M.toSaturation = 𝟙 M.saturation :=
  saturation_hom_ext M.isSaturated_saturation.injective_F (by simp)

variable (p) in
/-- The saturation functor from Dieudonné complexes to saturated Dieudonné complexes. -/
@[expose, simps! obj_obj map_hom]
noncomputable def saturationFunctor : DieudonneComplex.{u} p ⥤ Saturated.{u} p :=
  ObjectProperty.lift _
    { obj M := M.saturation
      map f := saturationMap f } isSaturated_saturation

variable (p) in
/-- The canonical morphisms `M ⟶ Sat(M)` as a natural transformation. -/
private noncomputable def toSaturationNatTrans :
    𝟭 (DieudonneComplex.{u} p) ⟶ saturationFunctor.{u} p ⋙ saturatedInclusion.{u} p where
  app M := M.toSaturation
  naturality _ _ f := (toSaturation_comp_saturationMap f).symm

variable (p) in
/-- Saturation is left adjoint to the inclusion of saturated Dieudonné complexes into all
Dieudonné complexes (Bhatt–Lurie–Mathew, Corollary 2.3.2). -/
noncomputable def saturationAdjunction :
    saturationFunctor.{u} p ⊣ saturatedInclusion.{u} p :=
  ObjectProperty.adjunctionOfBijectiveComp (toSaturationNatTrans p) isSaturated_saturation
    fun _ _ hK ↦ (saturationHomEquiv hK).bijective

@[simp]
lemma saturationAdjunction_unit_app (M : DieudonneComplex.{u} p) :
    (saturationAdjunction p).unit.app M = M.toSaturation :=
  ObjectProperty.adjunctionOfBijectiveComp_unit_app (toSaturationNatTrans p) _ _ M

/-- The canonical morphism `M ⟶ Sat(M)` is an isomorphism iff `M` is saturated. -/
lemma isIso_toSaturation_iff : IsIso M.toSaturation ↔ M.IsSaturated := by
  rw [← saturationAdjunction_unit_app]
  exact ObjectProperty.isIso_unit_app_iff (saturationAdjunction p) M

@[simp]
lemma saturationAdjunction_counit_app_hom (K : Saturated.{u} p) :
    ((saturationAdjunction p).counit.app K).hom = saturationDesc K.property (𝟙 K.obj) := by
  refine saturation_hom_ext K.property.injective_F ?_
  rw [toSaturation_comp_saturationDesc, ← saturationAdjunction_unit_app]
  exact (saturationAdjunction p).right_triangle_components K

/-- Saturated Dieudonné complexes form a reflective subcategory of Dieudonné complexes. -/
noncomputable instance : Reflective (saturatedInclusion.{u} p) where
  L := saturationFunctor p
  adj := saturationAdjunction p

end Functoriality

end DieudonneComplex

end TauCeti
