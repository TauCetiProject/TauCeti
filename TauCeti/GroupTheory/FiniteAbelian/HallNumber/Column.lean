/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.HallNumber.Basic
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.GroupTheory.Index.Comap
import TauCeti.Data.ZMod.MulCastHom

/-!
# Hall coefficients for elementary abelian subgroups

For a subgroup `R` of the group `G` of type `λ`, the successive indices in the filtration
`R ∩ p^j G` determine the type `μ` of the quotient. At step `j` the index times
`p ^ μ'_{j+1}` equals `p ^ λ'_{j+1}`. This describes the subgroups to count without having
to construct isomorphisms from the quotients.

When `p R = 0` these indices are bounded by the corresponding indices for the whole socle
`G[p]`. Hence the columns of `μ` interlace those of `λ`. Conversely, a vertical strip gives
a quotient by reducing each cyclic factor. Thus the Hall coefficient with subgroup type
`(1^m)` is positive exactly for vertical strips of size `m`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter II, §4.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.4, for the
  analogous filtration in the nilpotent module case.
-/

public section

namespace TauCeti

open YoungDiagram FinAbPGroupClass

variable {p m : ℕ}

/-- The single column of height `m`, representing the elementary abelian group of rank `m`
at a prime `p`. -/
abbrev columnClass (m : ℕ) : FinAbPGroupClass := ⟨m, Nat.Partition.ones m⟩

/-- The size of the column class is its height. -/
@[simp]
theorem fst_columnClass (m : ℕ) : (columnClass m).1 = m := (rfl)

/-- The partition of a column class has all parts equal to one. -/
@[simp]
theorem snd_columnClass (m : ℕ) : (columnClass m).2 = Nat.Partition.ones m := (rfl)

/-- The empty column represents the trivial group. -/
@[simp]
theorem columnClass_zero : columnClass 0 = 0 :=
  eq_zero_iff.mpr rfl

/-- An abelian group has type `(1^m)` exactly when it has order `p^m` and is killed by `p`. -/
theorem nonempty_addEquiv_columnClass_iff (hp : p.Prime) (G : Type*) [AddCommGroup G] :
    Nonempty (G ≃+ (columnClass m).toGroup p) ↔
      Nat.card G = p ^ m ∧ ∀ x : G, p • x = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨e⟩
    have hc := (Nat.card_congr e.toEquiv).trans (card_toGroup p (columnClass m))
    have : Finite G := Finite.of_equiv _ e.symm.toEquiv
    have ht : AddSubgroup.torsionBy G (p : ℤ) = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_congr (e.torsionByCongr p).toEquiv, card_torsionBy_prime, hc]
      simp [Nat.Partition.ones_parts]
    exact ⟨hc, fun x ↦ AddSubgroup.torsionBy.nsmul_iff.mp (ht ▸ AddSubgroup.mem_top x)⟩
  · rintro ⟨hc, hk⟩
    have : Finite G := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ hp.ne_zero)
    obtain ⟨⟨n, μ⟩, ⟨e⟩⟩ := exists_nonempty_addEquiv_toGroup hp G (IsAddPGroup.of_card hc)
    have hn : n = m := Nat.pow_right_injective hp.two_le <|
      (card_toGroup p ⟨n, μ⟩).symm.trans ((Nat.card_congr e.toEquiv).symm.trans hc)
    subst n
    have ht : AddSubgroup.torsionBy G (p : ℤ) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (hk x)
    have hμ : μ.parts.card = m := by
      have h := card_torsionBy_prime (p := p) ⟨m, μ⟩
      rw [← Nat.card_congr (e.torsionByCongr p).toEquiv, ht, AddSubgroup.card_top, hc] at h
      exact Nat.pow_right_injective hp.two_le h.symm
    have : μ = Nat.Partition.ones m := by
      apply (μ.sum_pow_parts_eq_self_iff (k := 0) (by decide)).mp
      simp [hμ]
    subst μ
    exact ⟨e⟩

namespace FinAbPGroupClass

attribute [local instance] AddSubgroup.isFiniteRelIndex_of_finiteIndex

variable {A B : FinAbPGroupClass} {R : AddSubgroup (A.toGroup p)}

/-- Multiplication by `p^j` maps the preimage of `R` onto `p^j G ∩ R` with fibres of
order `|G[p^j]|`. -/
private theorem card_comap_pow [NeZero p] (A : FinAbPGroupClass)
    (R : AddSubgroup (A.toGroup p)) (j : ℕ) :
    Nat.card (R.comap (nsmulAddMonoidHom (p ^ j))) =
      p ^ (A.2.parts.map (min j)).sum *
        Nat.card ((nsmulAddMonoidHom (p ^ j)).range ⊓ R :) := by
  rw [AddSubgroup.natCard_comap, natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy]
  -- The additive torsion subgroup is the underlying subgroup of the ℤ-torsion submodule.
  exact congrArg (· * _) (card_torsionBy_pow (p := p) A j)

/-- The order of the `j`-th step of the socle flag is the power of `p` given by column `j`
(columns numbered from zero). -/
theorem card_range_nsmul_pow_inf_torsionBy [NeZero p] (A : FinAbPGroupClass) (j : ℕ) :
    Nat.card ((nsmulAddMonoidHom (p ^ j)).range ⊓
      AddSubgroup.torsionBy (A.toGroup p) (p : ℤ) :) = p ^ (ofPartition A.2).colLen j := by
  have h := card_comap_pow A (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)) j
  have heq : (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).comap
      (nsmulAddMonoidHom (p ^ j)) =
      AddSubgroup.torsionBy (A.toGroup p) (↑(p ^ (j + 1) : ℕ)) := by
    ext
    simp only [AddSubgroup.mem_comap, AddSubgroup.torsionBy.nsmul_iff, nsmulAddMonoidHom_apply,
      pow_succ', mul_smul]
  rw [heq, card_torsionBy_pow, Multiset.sum_map_min_add_one, pow_add,
    Multiset.countP_eq_card_filter, ← colLen_ofPartition] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne p)) h.symm

/-- The same preimage is a union of cosets indexed by the `p^j`-torsion of the quotient. -/
private theorem card_comap_pow_of_quotient [NeZero p] (e : (A.toGroup p ⧸ R) ≃+ B.toGroup p)
    (j : ℕ) :
    Nat.card (R.comap (nsmulAddMonoidHom (p ^ j))) =
      Nat.card R * p ^ (B.2.parts.map (min j)).sum := by
  let T := AddSubgroup.torsionBy (A.toGroup p ⧸ R) (↑(p ^ j : ℕ))
  have heq : R.comap (nsmulAddMonoidHom (p ^ j)) = T.comap (QuotientAddGroup.mk' R) := by
    ext x
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, AddSubgroup.torsionBy.nsmul_iff,
      ← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      nsmulAddMonoidHom_apply]
  rw [heq, AddSubgroup.natCard_comap_of_le_range, QuotientAddGroup.ker_mk',
    Nat.card_congr (e.torsionByCongr _).toEquiv, card_torsionBy_pow]
  rw [AddMonoidHom.range_eq_top.mpr (QuotientAddGroup.mk'_surjective R)]
  exact le_top

/-- A quotient of type `B` determines the indices of the filtration of `R` by its
intersections with `p^j G`. The index at step `j` accounts for the difference of the
two column lengths. -/
theorem pow_colLen_mul_relIndex_of_quotient [NeZero p] (e : (A.toGroup p ⧸ R) ≃+ B.toGroup p)
    (j : ℕ) :
    p ^ (ofPartition B.2).colLen j *
      (nsmulAddMonoidHom (p ^ (j + 1))).range.relIndex
        ((nsmulAddMonoidHom (p ^ j)).range ⊓ R) = p ^ (ofPartition A.2).colLen j := by
  let P (i : ℕ) := (nsmulAddMonoidHom (α := A.toGroup p) (p ^ i)).range
  have hle : P (j + 1) ≤ P j :=
    range_nsmulAddMonoidHom_le_of_dvd (pow_dvd_pow p j.le_succ)
  have hi := (P (j + 1)).relIndex_mul_card (P j ⊓ R)
  rw [← inf_assoc, inf_eq_left.mpr hle] at hi
  have h (i : ℕ) := (card_comap_pow A R i).symm.trans (card_comap_pow_of_quotient e i)
  have hs := h (j + 1)
  simp only [Multiset.sum_map_min_add_one, Multiset.countP_eq_card_filter,
    ← colLen_ofPartition, pow_add, pow_one, ← mul_assoc] at hs
  -- Cancel the old torsion order and the new intersection order.
  apply mul_right_cancel₀ (Nat.card_pos (α := ↥(P (j + 1) ⊓ R))).ne'
  rw [mul_assoc, hi]
  apply mul_left_cancel₀ (pow_ne_zero (A.2.parts.map (min j)).sum (NeZero.ne p))
  rw [← mul_assoc, mul_right_comm, h j, ← mul_assoc]
  exact hs.symm

/-- **Cotype criterion.** The quotient by `R` has type `B` if and only if the successive
indices of `R ∩ p^j G` give the prescribed differences of column lengths. -/
theorem nonempty_quotient_addEquiv_toGroup_iff (hp : p.Prime) (A B : FinAbPGroupClass)
    (R : AddSubgroup (A.toGroup p)) :
    Nonempty ((A.toGroup p ⧸ R) ≃+ B.toGroup p) ↔
      ∀ j : ℕ, p ^ (ofPartition B.2).colLen j *
        (nsmulAddMonoidHom (p ^ (j + 1))).range.relIndex
          ((nsmulAddMonoidHom (p ^ j)).range ⊓ R) = p ^ (ofPartition A.2).colLen j := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun ⟨e⟩ ↦ pow_colLen_mul_relIndex_of_quotient e, fun h ↦ ?_⟩
  obtain ⟨C, ⟨e⟩⟩ := exists_nonempty_addEquiv_toGroup hp (A.toGroup p ⧸ R)
    ((IsAddPGroup.of_card (card_toGroup p A)).to_quotient R)
  have heq : ofPartition B.2 = ofPartition C.2 := by
    apply transpose_eq_iff.mp
    apply rowLen_injective
    funext j
    rw [rowLen_transpose, rowLen_transpose]
    exact Nat.pow_right_injective hp.two_le <| mul_right_cancel₀ AddSubgroup.relIndex_ne_zero
      ((h j).trans (pow_colLen_mul_relIndex_of_quotient e j).symm)
  have hBC : B = C := sigmaPartition_ext (by
    rw [← shapePartition_ofPartition_parts B.2, heq, shapePartition_ofPartition_parts])
  subst B
  exact ⟨e⟩

/-- A kernel killed by `p` removes at most one cell from each row of the ambient type. -/
theorem isVerticalStrip_of_quotient (hp : 1 < p) (e : (A.toGroup p ⧸ R) ≃+ B.toGroup p)
    (hR : R ≤ AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)) :
    (ofPartition A.2).IsVerticalStrip (ofPartition B.2) := by
  have : NeZero p := ⟨by omega⟩
  rw [isVerticalStrip_iff_interlacedBy_transpose, interlacedBy_iff]
  intro j
  rw [rowLen_transpose, rowLen_transpose, rowLen_transpose]
  let P (i : ℕ) := (nsmulAddMonoidHom (α := A.toGroup p) (p ^ i)).range
  let T := AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)
  have h := pow_colLen_mul_relIndex_of_quotient e j
  constructor
  · -- Compare the index for R to that for the entire socle.
    have hle : P (j + 1) ≤ P j :=
      range_nsmulAddMonoidHom_le_of_dvd (pow_dvd_pow p j.le_succ)
    have hi := (P (j + 1)).relIndex_mul_card (P j ⊓ T)
    rw [← inf_assoc, inf_eq_left.mpr hle, card_range_nsmul_pow_inf_torsionBy,
      card_range_nsmul_pow_inf_torsionBy, mul_comm] at hi
    apply (Nat.pow_le_pow_iff_right hp).mp
    apply le_of_mul_le_mul_right _ (AddSubgroup.relIndex_pos (H := P (j + 1)) (K := P j ⊓ T))
    rw [hi, ← h]
    exact Nat.mul_le_mul_left _ (AddSubgroup.relIndex_le_of_le_right
      (inf_le_inf_left _ hR) AddSubgroup.relIndex_ne_zero)
  · apply (Nat.pow_le_pow_iff_right hp).mp
    rw [← h]
    exact Nat.le_mul_of_pos_right _ AddSubgroup.relIndex_pos

/-- Padding the cyclic decomposition with trivial factors gives one factor for every row
index, so that different types can be compared coordinatewise. -/
theorem nonempty_toGroup_addEquiv_pi_rowLen (p : ℕ) (A : FinAbPGroupClass) :
    Nonempty (A.toGroup p ≃+ ((i : ℕ) → ZMod (p ^ (ofPartition A.2).rowLen i))) := by
  let l := A.2.parts.sort (· ≥ ·)
  let Y (i : ℕ) := ZMod (p ^ (ofPartition A.2).rowLen i)
  have h (i : {i : ℕ // ¬ i < l.length}) : Subsingleton (Y i) := by
    dsimp only [Y]
    rw [rowLen_ofPartition, List.getD_eq_default _ _ (not_lt.mp i.property), pow_zero]
    infer_instance
  -- Split off the trivial tail. The remaining subtype is indexed by Fin l.length.
  let e := RingEquiv.piEquivPiSubtypeProd (· < l.length) Y
  refine ⟨(AddEquiv.piCongrRight ?_).trans ((RingEquiv.piCongrLeft
    (fun i : {i // i < l.length} ↦ Y i) Fin.equivSubtype).toAddEquiv.trans
      ((RingEquiv.prodZeroRing _ _).toAddEquiv.trans e.symm.toAddEquiv))⟩
  intro i
  exact (ZMod.ringEquivCongr (by
    simp only [Fin.equivSubtype_apply, rowLen_ofPartition, List.getD_eq_getElem _ _ i.isLt,
      Fin.getElem_fin])).toAddEquiv

/-- A vertical strip gives a surjection of the representatives whose kernel is killed by
`p`. Each cyclic factor loses at most one power of `p`. -/
theorem exists_surjective_of_isVerticalStrip (p : ℕ)
    (h : (ofPartition A.2).IsVerticalStrip (ofPartition B.2)) :
    ∃ f : A.toGroup p →+ B.toGroup p, Function.Surjective f ∧ ∀ x ∈ f.ker, p • x = 0 := by
  obtain ⟨e⟩ := nonempty_toGroup_addEquiv_pi_rowLen p A
  obtain ⟨d⟩ := nonempty_toGroup_addEquiv_pi_rowLen p B
  let a := (ofPartition A.2).rowLen
  let b := (ofPartition B.2).rowLen
  have hd (i : ℕ) : p ^ b i ∣ p ^ a i := pow_dvd_pow _ (h.rowLen_le i)
  let g := AddMonoidHom.piMap fun i ↦ (ZMod.castHom (hd i) (ZMod (p ^ b i))).toAddMonoidHom
  have hg : Function.Surjective g :=
    Function.Surjective.piMap fun i ↦ ZMod.castHom_surjective (hd i)
  refine ⟨d.symm.toAddMonoidHom.comp (g.comp e.toAddMonoidHom),
    d.symm.surjective.comp (hg.comp e.surjective), ?_⟩
  intro x hx
  have he : g (e x) = 0 := by
    simpa only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      EmbeddingLike.map_eq_zero_iff] using hx
  apply e.injective
  rw [map_nsmul, map_zero]
  funext i
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  -- A multiple of p^(b i) is killed by p since a i ≤ b i + 1.
  obtain ⟨c, hc⟩ := (ZMod.castHom_eq_zero_iff_natCast_dvd (p ^ b i)
    (pow_sub_mul_pow p (h.rowLen_le i)) (e x i)).mp (by
      simpa only [g, AddMonoidHom.piMap_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, Pi.zero_apply] using congrFun he i)
  have hz : (p : ZMod (p ^ a i)) * ↑(p ^ b i) = 0 := by
    rw [Nat.cast_pow, ← pow_succ']
    exact ZMod.natCast_pow_eq_zero_of_le p (h.rowLen_le_succ i)
  rw [hc, ← mul_assoc, hz, zero_mul]

end FinAbPGroupClass

/-- **Support of Hall coefficients with elementary subgroup.** A subgroup of type `(1^m)`
and cotype `B` occurs in type `A` exactly when `A / B` is a vertical strip of size `m`. -/
theorem hallCoeff_columnClass_pos_iff (hp : p.Prime) (A B : FinAbPGroupClass) (m : ℕ) :
    0 < hallCoeff p A B (columnClass m) ↔
      (ofPartition A.2).IsVerticalStrip (ofPartition B.2) ∧ A.1 = B.1 + m := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hallCoeff_def, hallNumber_def, Nat.card_pos_iff, and_iff_left (by infer_instance)]
  constructor
  · rintro ⟨R, ⟨e⟩, hR⟩
    obtain ⟨hc, hk⟩ := (nonempty_addEquiv_columnClass_iff hp R).mp hR
    refine ⟨isVerticalStrip_of_quotient hp.one_lt e ?_, ?_⟩
    · intro x hx
      exact AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Subtype.val (hk ⟨x, hx⟩))
    · have ho := R.card_eq_card_quotient_mul_card_addSubgroup
      rw [Nat.card_congr e.toEquiv, card_toGroup, card_toGroup, hc, ← pow_add] at ho
      exact Nat.pow_right_injective hp.two_le ho
  · rintro ⟨h, hm⟩
    obtain ⟨f, hf, hk⟩ := exists_surjective_of_isVerticalStrip p h
    refine ⟨f.ker, ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hf⟩,
      (nonempty_addEquiv_columnClass_iff hp f.ker).mpr ⟨?_, ?_⟩⟩
    · have hc := AddSubgroup.card_ker_mul_card_of_surjective hf
      rw [card_toGroup, card_toGroup, congrArg (p ^ ·) hm, pow_add, mul_comm] at hc
      exact mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hc
    · exact fun x ↦ Subtype.ext (hk x x.property)

end TauCeti
