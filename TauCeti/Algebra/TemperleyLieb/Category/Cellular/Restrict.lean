/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Gram
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Glue
public import TauCeti.Combinatorics.PlanarMatching.InsertArc

/-!
# Restriction of Temperley–Lieb Gram matrices

Deleting the last boundary point of a half-diagram splits the cell basis into those whose last
point is a defect and those whose last point ends an arc. Adjoining a last defect to two
half-diagrams adds a straight strand on the right of the diagram obtained by gluing them
(`TauCeti.TLDiagram.mk_glue_lastDefectEquiv_symm`). Consequently, on the half-diagrams whose last
point is a defect, the Gram matrix of the cell with `k + 1` through strands of the algebra on
`n + 1` strands is the Gram matrix of the cell with `k` through strands of the algebra on `n`
strands (`TauCeti.TLAlg.gramMatrix_cellularBasis_lastDefectEquiv_symm`). This holds over every
commutative ring and at every loop value.

## Main results

* `TauCeti.HalfDiagram.defectOrderIso_lastDefectEquiv_symm`: adjoining a last defect preserves
  the order-preserving correspondence between defects.
* `TauCeti.TLDiagram.mk_glue_lastDefectEquiv_symm`: gluing commutes with adjoining a last defect
  and adding a straight strand.
* `TauCeti.TLAlg.gramMatrix_cellularBasis_lastDefectEquiv_symm`: the Gram matrix restricts to the
  smaller Gram matrix on the half-diagrams with a last defect.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §4.
-/

public section

namespace TauCeti

namespace HalfDiagram

variable {n m k : ℕ}

/-- The extension of a defect: the same point, as a defect after adjoining a last defect. -/
private def extendDefect (B : HalfDiagram n k) (i : {i : Fin n // B.val i = i}) :
    {j : Fin (n + 1) // ((lastDefectEquiv n k).symm B).val.val j = j} :=
  ⟨i.val.castSucc, by rw [lastDefectEquiv_symm_apply_castSucc, i.property]⟩

private theorem eq_of_ncard_Iio_eq {α : Type*} [LinearOrder α] [Finite α] {x y : α}
    (h : (Set.Iio x).ncard = (Set.Iio y).ncard) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub : Set.Iio x ⊂ Set.Iio y :=
      ⟨fun _ hz => lt_trans hz hlt, fun hs => lt_irrefl x (hs hlt)⟩
    exact (Set.ncard_lt_ncard hsub (Set.toFinite _)).ne h
  · have hsub : Set.Iio y ⊂ Set.Iio x :=
      ⟨fun _ hz => lt_trans hz hlt, fun hs => lt_irrefl y (hs hlt)⟩
    exact (Set.ncard_lt_ncard hsub (Set.toFinite _)).ne h.symm

private theorem ncard_Iio_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : α ≃o β) (x : α) : (Set.Iio (f x)).ncard = (Set.Iio x).ncard := by
  have himage : f '' Set.Iio x = Set.Iio (f x) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact f.lt_iff_lt.mpr hz
    · intro hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      change f.symm y < x
      rw [← f.lt_iff_lt, f.apply_symm_apply]
      exact hy
  rw [← himage, Set.ncard_image_of_injective _ f.injective]

private theorem ncard_Iio_extendDefect (B : HalfDiagram n k) (i : {i : Fin n // B.val i = i}) :
    (Set.Iio (extendDefect B i)).ncard = (Set.Iio i).ncard := by
  have himage : extendDefect B '' Set.Iio i = Set.Iio (extendDefect B i) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (z.val.castSucc : Fin (n + 1)) < i.val.castSucc
      exact Fin.castSucc_lt_castSucc_iff.mpr hz
    · intro hy
      change y.val < i.val.castSucc at hy
      have hlt : (y.val : ℕ) < n := by
        have := i.val.isLt
        simp only [Fin.lt_def, Fin.val_castSucc] at hy
        omega
      let z : Fin n := ⟨y.val, hlt⟩
      have hz : z.castSucc = y.val := Fin.ext rfl
      have hfix : B.val z = z := by
        apply Fin.castSucc_injective n
        rw [← lastDefectEquiv_symm_apply_castSucc, hz]
        exact y.property
      refine ⟨⟨z, hfix⟩, ?_, Subtype.ext hz⟩
      change z < i.val
      simpa only [Fin.lt_def, Fin.val_castSucc] using hy
  have hinj : Function.Injective (extendDefect B) := by
    intro a b hab
    apply Subtype.ext
    apply Fin.castSucc_injective n
    exact congrArg Subtype.val hab
  rw [← himage, Set.ncard_image_of_injective _ hinj]

/-- **Adjoining a last defect preserves the correspondence of defects.** For half-diagrams
`B` on `n` points and `T` on `m` points, each with `k` defects, adjoining a defect at the new
last point of both sends each old defect of `B` to the same defect of `T` as before. -/
theorem defectOrderIso_lastDefectEquiv_symm (B : HalfDiagram n k) (T : HalfDiagram m k)
    (i : {i : Fin n // B.val i = i})
    (hi : ((lastDefectEquiv n k).symm B).val.val i.val.castSucc = i.val.castSucc) :
    (((lastDefectEquiv n k).symm B).val.defectOrderIso
        ((lastDefectEquiv m k).symm T).val ⟨i.val.castSucc, hi⟩).val =
      (B.defectOrderIso T i).val.castSucc := by
  let Φ := ((lastDefectEquiv n k).symm B).val.defectOrderIso
    ((lastDefectEquiv m k).symm T).val
  have h : Φ (extendDefect B i) = extendDefect T (B.defectOrderIso T i) := by
    apply eq_of_ncard_Iio_eq
    rw [ncard_Iio_orderIso, ncard_Iio_extendDefect, ncard_Iio_extendDefect,
      ncard_Iio_orderIso]
  exact congrArg Subtype.val h

private theorem defectOrderIso_symm (B : HalfDiagram n k) (T : HalfDiagram m k) :
    (B.defectOrderIso T).symm = T.defectOrderIso B := by
  ext j
  have h := ncard_Iio_orderIso (B.defectOrderIso T) ((B.defectOrderIso T).symm j)
  rw [OrderIso.apply_symm_apply] at h
  have he : (B.defectOrderIso T).symm j = T.defectOrderIso B j := by
    apply eq_of_ncard_Iio_eq
    rw [← h, ncard_Iio_orderIso]
  exact congrArg Subtype.val he

private theorem defectOrderIso_last (D : HalfDiagram n k) (T : HalfDiagram m k) :
    (((lastDefectEquiv n k).symm D).val.defectOrderIso
      ((lastDefectEquiv m k).symm T).val
      ⟨Fin.last n, lastDefectEquiv_symm_apply_last D⟩).val = Fin.last m := by
  let Φ := ((lastDefectEquiv n k).symm D).val.defectOrderIso
    ((lastDefectEquiv m k).symm T).val
  let j := Φ ⟨Fin.last n, lastDefectEquiv_symm_apply_last D⟩
  apply le_antisymm (Fin.le_last _)
  have htop : (⟨Fin.last m, lastDefectEquiv_symm_apply_last T⟩ :
      {j : Fin (m + 1) // ((lastDefectEquiv m k).symm T).val.val j = j}) =
      Φ (Φ.symm ⟨Fin.last m, lastDefectEquiv_symm_apply_last T⟩) :=
    (Φ.apply_symm_apply _).symm
  have hle : (Φ.symm ⟨Fin.last m, lastDefectEquiv_symm_apply_last T⟩) ≤
      ⟨Fin.last n, lastDefectEquiv_symm_apply_last D⟩ := by
    exact Subtype.mk_le_mk.mpr (Fin.le_last _)
  have := Φ.monotone hle
  rw [← htop] at this
  exact this

end HalfDiagram

namespace TLDiagram

variable {n m k : ℕ}

/-- **Gluing commutes with adjoining a last defect.** Adjoining a defect after the last point of
the bottom half-diagram `B` and of the top half-diagram `T`, both with `k` defects, and gluing
the results gives the diagram glued from `B` and `T` with one straight strand added on its right.
The number `c` of closed circles is unchanged. -/
theorem mk_glue_lastDefectEquiv_symm (B : HalfDiagram n k) (T : HalfDiagram m k) (c : ℕ) :
    (⟨((HalfDiagram.lastDefectEquiv n k).symm B).val.glue
        ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩ : TLDiagram (n + 1) (m + 1)) =
      (⟨B.glue T, c⟩ : TLDiagram n m).tensor (id 1) := by
  let B' := ((HalfDiagram.lastDefectEquiv n k).symm B).val
  let T' := ((HalfDiagram.lastDefectEquiv m k).symm T).val
  let F : TLDiagram n m := ⟨B.glue T, c⟩
  have hbottom : ∀ x : Fin ((n + 1) + (m + 1)), (x : ℕ) < n + 1 →
      (B'.glue T').val.val x = (F.tensor (id 1)).matching.val.val x := by
    intro x hx
    apply Fin.ext
    by_cases hxn : (x : ℕ) < n
    · let i : Fin n := ⟨x, hxn⟩
      have hx' : x = i.castSucc.castAdd (m + 1) := Fin.ext rfl
      have hl := B'.glue_apply_bottom T' i.castSucc
      have hr := B.glue_apply_bottom T i
      have ht := coe_matching_tensor_id_one F (i.castAdd m) x (by
        simp [i, hxn])
      rw [ht, hx', hl]
      change ((B'.glue T').val.val (i.castSucc.castAdd (m + 1)) : ℕ) =
        if ((B.glue T).val.val (i.castAdd m) : ℕ) < n then
          ((B.glue T).val.val (i.castAdd m) : ℕ)
        else ((B.glue T).val.val (i.castAdd m) : ℕ) + 2
      rw [hl, hr]
      have hfix : B'.val i.castSucc = i.castSucc ↔ B.val i = i := by
        dsimp [B']
        rw [HalfDiagram.lastDefectEquiv_symm_apply_castSucc]
        exact (Fin.castSucc_injective n).eq_iff
      by_cases hi : B.val i = i
      · rw [dite_eq_left (hfix.mpr hi), dite_eq_left hi]
        dsimp only
        rw [HalfDiagram.defectOrderIso_lastDefectEquiv_symm B T ⟨i, hi⟩ (hfix.mpr hi)]
        have := (B.defectOrderIso T ⟨i, hi⟩).val.isLt
        simp only [Fin.val_castSucc]
        split_ifs <;> omega
      · rw [dite_eq_right (fun h => hi (hfix.mp h)), dite_eq_right hi]
        dsimp [B']
        rw [HalfDiagram.lastDefectEquiv_symm_apply_castSucc]
        have := (B.val i).isLt
        simp only [Fin.val_castAdd, Fin.val_castSucc]
        split_ifs <;> omega
    · have hx' : x = (Fin.last n).castAdd (m + 1) := by
        apply Fin.ext
        simp only [Fin.val_castAdd, Fin.val_last]
        omega
      have hl := B'.glue_apply_bottom T' (Fin.last n)
      have hlast : B'.val (Fin.last n) = Fin.last n :=
        HalfDiagram.lastDefectEquiv_symm_apply_last B
      rw [hx', hl, dite_eq_left hlast]
      have hr := coe_matching_tensor_id_one_last F
      have he : (Fin.last n).castAdd (m + 1) =
          (⟨n, by omega⟩ : Fin ((n + 1) + (m + 1))) := Fin.ext rfl
      rw [he, hr]
      dsimp only
      rw [HalfDiagram.defectOrderIso_last B T]
      simp only [Fin.val_last]
      omega
  ext : 1
  · apply PlanarMatching.ext
    intro x
    by_cases hx : (x : ℕ) < n + 1
    · exact hbottom x hx
    · by_cases hxn : (x : ℕ) = n + 1
      · apply Fin.ext
        have hl := B'.glue_apply_top T' (Fin.last m)
        have hlast : T'.val (Fin.last m) = Fin.last m :=
          HalfDiagram.lastDefectEquiv_symm_apply_last T
        have he : x = (⟨(n + 1) + (m + 1) - 1 - Fin.last m, by omega⟩ :
            Fin ((n + 1) + (m + 1))) := by
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [he, hl, dite_eq_left hlast, HalfDiagram.defectOrderIso_symm]
        change _ = _
        rw [HalfDiagram.defectOrderIso_last T B]
        have hr := coe_matching_tensor_id_one_last_top F
        have he' : (⟨(n + 1) + (m + 1) - 1 - Fin.last m, by omega⟩ :
            Fin ((n + 1) + (m + 1))) = ⟨n + 1, by omega⟩ := by
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [he', hr]
        rfl
      · let j : Fin m := ⟨(n + 1) + (m + 1) - 1 - x, by
            have := x.isLt
            omega⟩
        let y : Fin (n + m) := ⟨n + m - 1 - j, by omega⟩
        have hj := j.isLt
        have hxlt := x.isLt
        have hy : n ≤ (y : ℕ) := by dsimp [y]; omega
        have hxy : (x : ℕ) = if (y : ℕ) < n then (y : ℕ) else (y : ℕ) + 2 := by
          rw [ite_eq_right (by omega)]
          dsimp [y, j]
          omega
        apply Fin.ext
        have hl := B'.glue_apply_top T' j.castSucc
        have hr := B.glue_apply_top T j
        have he : x = (⟨(n + 1) + (m + 1) - 1 - j.castSucc, by omega⟩ :
            Fin ((n + 1) + (m + 1))) := by
          apply Fin.ext
          simp only [Fin.val_castSucc]
          dsimp [j]
          omega
        rw [coe_matching_tensor_id_one F y x hxy, he, hl]
        change _ = if ((B.glue T).val.val y : ℕ) < n then
          ((B.glue T).val.val y : ℕ) else ((B.glue T).val.val y : ℕ) + 2
        have hry : (B.glue T).val.val y =
            if h : T.val j = j then (T.defectOrderIso B ⟨j, h⟩).val.castAdd m
            else ⟨n + m - 1 - T.val j, by have := (T.val j).isLt; omega⟩ := by
          dsimp only [y]
          rw [hr, HalfDiagram.defectOrderIso_symm]
        rw [hry, HalfDiagram.defectOrderIso_symm]
        have hfix : T'.val j.castSucc = j.castSucc ↔ T.val j = j := by
          dsimp [T']
          rw [HalfDiagram.lastDefectEquiv_symm_apply_castSucc]
          exact (Fin.castSucc_injective n).eq_iff
        by_cases h : T.val j = j
        · rw [dite_eq_left (hfix.mpr h), dite_eq_left h]
          dsimp only
          rw [HalfDiagram.defectOrderIso_lastDefectEquiv_symm T B ⟨j, h⟩ (hfix.mpr h)]
          have := (T.defectOrderIso B ⟨j, h⟩).val.isLt
          simp only [Fin.val_castAdd, Fin.val_castSucc]
          split_ifs <;> omega
        · rw [dite_eq_right (fun hh => h (hfix.mp hh)), dite_eq_right h]
          dsimp only
          have hT : T'.val j.castSucc = (T.val j).castSucc :=
            HalfDiagram.lastDefectEquiv_symm_apply_castSucc T j
          rw [hT]
          have := (T.val j).isLt
          simp only [Fin.val_castSucc]
          split_ifs <;> omega
  · simp [circles_tensor]

end TLDiagram

namespace TLAlg

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- **Restricting the Gram matrix to half-diagrams with a last defect.** Over any commutative
ring `R` and at every loop value `δ`, take two half-diagrams `t` and `u` on `n` points with
`k` defects and adjoin a defect after the last point of each. Their entry in the Gram matrix of
the cell with `k + 1` through strands on `n + 1` strands equals the original entry: the added
defects are joined by one additional through strand and create no circle. -/
@[simp]
theorem gramMatrix_cellularBasis_lastDefectEquiv_symm (k : Fin (n + 1))
    (t u : HalfDiagram n k) :
    (cellularBasis R δ (n + 1)).gramMatrix k.succ
        ((HalfDiagram.lastDefectEquiv n k).symm t).val
        ((HalfDiagram.lastDefectEquiv n k).symm u).val =
      (cellularBasis R δ n).gramMatrix k t u := by
  have hid : ((HalfDiagram.lastDefectEquiv k k).symm (HalfDiagram.id k)).val =
      HalfDiagram.id (k + 1) :=
    Subsingleton.elim _ _
  have hu := TLDiagram.mk_glue_lastDefectEquiv_symm (HalfDiagram.id k) u 0
  have ht := TLDiagram.mk_glue_lastDefectEquiv_symm t (HalfDiagram.id k) 0
  rw [hid] at hu ht
  rw [gramMatrix_cellularBasis, gramMatrix_cellularBasis]
  -- The index `k.succ` has value `k + 1` by definition.
  change (if (((⟨(HalfDiagram.id (k + 1)).glue
        ((HalfDiagram.lastDefectEquiv n k).symm u).val, 0⟩ :
          TLDiagram (k + 1) (n + 1)).comp
        ⟨((HalfDiagram.lastDefectEquiv n k).symm t).val.glue
          (HalfDiagram.id (k + 1)), 0⟩).through = (k : ℕ) + 1) then
      δ ^ (((⟨(HalfDiagram.id (k + 1)).glue
        ((HalfDiagram.lastDefectEquiv n k).symm u).val, 0⟩ :
          TLDiagram (k + 1) (n + 1)).comp
        ⟨((HalfDiagram.lastDefectEquiv n k).symm t).val.glue
          (HalfDiagram.id (k + 1)), 0⟩).circles) else 0) = _
  rw [hu, ht, TLDiagram.tensor_comp_tensor, TLDiagram.id_comp,
    TLDiagram.through_tensor_id_one, TLDiagram.circles_tensor, TLDiagram.circles_id, add_zero]
  simp only [Nat.add_right_cancel_iff]

end TLAlg

end TauCeti
