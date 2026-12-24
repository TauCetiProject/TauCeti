/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.GroupTheory.FixedSubgroup.Coset
import TauCeti.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-!
# Deligne–Lusztig points

For an endomorphism `F` and a subgroup `U`, the cosets `gU` with `g⁻¹ F(g) ∈ U F(U)` form a
`G^F`-set. Each has a representative in the smaller Lang preimage `g⁻¹ F(g) ∈ F(U)`.
The fibre over `gU` through such a representative is exactly `g (U ∩ F(U))`.

For a Borel subgroup `B = T U` with rational maximal torus `T`, these two point sets for
`U` and `B` are the sets of geometric points of the varieties usually denoted by `Y_U` and
`X_B`. We work with abstract groups throughout, allowing `F` to move `U`.
Lang surjectivity on a stable normalizing subgroup `T` gives surjectivity of the projection
(`surjOn_deligneLusztigPoints`). If only the identity of `T` lies in `U F(U)`, its fixed
subgroup acts simply transitively on each nonempty fibre
(`quotientMapOfLE_eq_iff_existsUnique_fixed_smul`). Right multiplication uses Mathlib’s
action of the opposite normalizer on left cosets.

## References

* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, §1.
* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), Definition 14.2 and the models following it, pp. 61–62.
-/

public section

open TauCeti Subgroup MulOpposite
open scoped Pointwise

namespace MonoidHom

variable {G : Type*} [Group G] (F : G →* G) (U : Subgroup G)

/-- The Deligne–Lusztig locus of cosets `gU` satisfying `g⁻¹ F(g) ∈ U F(U)`, with the action
of `G^F`. Its carrier is the image of the smaller Lang preimage `{g | g⁻¹ F(g) ∈ F(U)}`.
Use `mk_mem_deligneLusztigPoints_iff` to test an arbitrary representative. -/
def deligneLusztigPoints : SubMulAction (fixedSubgroup F) (G ⧸ U) where
  carrier := QuotientGroup.mk '' {g | g⁻¹ * F g ∈ U.map F}
  smul_mem' a _ := by
    rintro ⟨g, hg, rfl⟩
    refine ⟨a * g, ?_, ?_⟩
    · simpa [map_mul, mem_fixedSubgroup.mp a.property, mul_assoc] using hg
    · rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Every point has a representative in the Lang preimage of `F(U)`. Use this form to
choose a lift, and `mk_mem_deligneLusztigPoints_iff` to test a given representative. -/
theorem mem_deligneLusztigPoints_iff {q : G ⧸ U} :
    q ∈ F.deligneLusztigPoints U ↔ ∃ g : G, g⁻¹ * F g ∈ U.map F ∧ (g : G ⧸ U) = q :=
  Iff.rfl

/-- The Lang condition on any representative, including when `F(U) ≠ U`. -/
@[simp]
theorem mk_mem_deligneLusztigPoints_iff (g : G) :
    (g : G ⧸ U) ∈ F.deligneLusztigPoints U ↔ g⁻¹ * F g ∈ (U : Set G) * (U.map F : Set G) := by
  rw [mem_deligneLusztigPoints_iff]
  constructor
  · rintro ⟨x, hx, he⟩
    have hu := QuotientGroup.eq.mp he.symm
    refine ⟨g⁻¹ * x, hu, _, (U.map F).mul_mem hx
      ((U.map F).inv_mem (mem_map_of_mem F hu)), ?_⟩
    rw [map_mul, map_inv]
    group
  · rintro ⟨u, hu, v, hv, he⟩
    refine ⟨g * u, ?_, QuotientGroup.mk_mul_of_mem g hu⟩
    have hlang : (g * u)⁻¹ * F (g * u) = u⁻¹ * (g⁻¹ * F g) * F u := by
      rw [map_mul]
      group
    rw [hlang, ← he, inv_mul_cancel_left]
    exact (U.map F).mul_mem hv (mem_map_of_mem F hu)

/-- The fibres of the map from the smaller Lang preimage to the point locus are precisely
the left cosets of `U ∩ F(U)`. -/
theorem inv_mul_map_mem_and_mk_eq_iff {g : G} (hg : g⁻¹ * F g ∈ U.map F) (x : G) :
    x⁻¹ * F x ∈ U.map F ∧ (g : G ⧸ U) = x ↔ g⁻¹ * x ∈ U ⊓ U.map F := by
  rw [QuotientGroup.eq, mem_inf, and_comm]
  refine and_congr_right fun hu ↦ ?_
  have h := (U.map F).mul_mem hg (mem_map_of_mem F hu)
  have he : g⁻¹ * x * (x⁻¹ * F x) = g⁻¹ * F g * F (g⁻¹ * x) := by
    simp [mul_assoc]
  rw [← he] at h
  exact ⟨fun hx ↦ ((U.map F).mul_mem_cancel_right hx).mp h,
    fun hx ↦ ((U.map F).mul_mem_cancel_left hx).mp h⟩

/-- For a stable subgroup the locus is the fixed coset set. In particular,
`fixedSubgroupQuotientEquivFixedPoints` applies when the Lang map covers `U`. -/
theorem coe_deligneLusztigPoints_eq_fixedPoints (hU : U ≤ U.comap F) :
    (F.deligneLusztigPoints U : Set (G ⧸ U)) = Function.fixedPoints (F.cosetMap hU) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    rw [SetLike.mem_coe, mk_mem_deligneLusztigPoints_iff, mk_mem_fixedPoints_cosetMap_iff]
    constructor
    · rintro ⟨u, hu, _, ⟨v, hv, rfl⟩, he⟩
      exact he ▸ U.mul_mem hu (hU hv)
    · exact fun hg ↦ Set.subset_mul_left (U : Set G) (U.map F).one_mem hg

/-- Passing to a larger subgroup carries the point locus into the corresponding locus. -/
theorem mapsTo_deligneLusztigPoints {B : Subgroup G} (h : U ≤ B) :
    Set.MapsTo (quotientMapOfLE h) (F.deligneLusztigPoints U) (F.deligneLusztigPoints B) := by
  intro q hq
  obtain ⟨g, hg, rfl⟩ := (F.mem_deligneLusztigPoints_iff U).mp hq
  exact (F.mem_deligneLusztigPoints_iff B).mpr
    ⟨g, map_mono h hg, (quotientMapOfLE_apply_mk h g).symm⟩

/-- If the Lang map covers the stable subgroup `T` normalizing `U`, every point for
`T ⊔ U` lifts to a point for `U`. No uniqueness of torus coordinates is needed here. -/
theorem surjOn_deligneLusztigPoints {T : Subgroup G} (hn : T ≤ normalizer U)
    (hF : T ≤ T.comap F) (hLang : Set.SurjOn (fun t ↦ t⁻¹ * F t) (T : Set G) T) :
    Set.SurjOn (quotientMapOfLE (le_sup_right : U ≤ T ⊔ U))
      (F.deligneLusztigPoints U) (F.deligneLusztigPoints (T ⊔ U)) := by
  intro q hq
  obtain ⟨g, ⟨b, hb, he⟩, rfl⟩ := (F.mem_deligneLusztigPoints_iff _).mp hq
  have hb' : b ∈ (T : Set G) * (U : Set G) := by
    rw [← coe_mul_of_left_le_normalizer_right T U hn]
    exact hb
  obtain ⟨t, ht, u, hu, rfl⟩ := hb'
  obtain ⟨x, hx, hxF⟩ := hLang (hF ht)
  -- Removing x from the representative leaves the conjugate of F(u) by F(x).
  refine ⟨((g * x⁻¹ : G) : G ⧸ U), (F.mem_deligneLusztigPoints_iff U).mpr
    ⟨g * x⁻¹, ?_, rfl⟩, ?_⟩
  · have hnx := U.le_normalizer_map F (mem_map_of_mem F (hn hx))
    have hxu := (mem_normalizer_iff.mp hnx (F u)).mp (mem_map_of_mem F hu)
    have hcorr : x * F t = F x := by rw [← hxF, mul_inv_cancel_left]
    have hdefect : (g * x⁻¹)⁻¹ * F (g * x⁻¹) = F x * F u * (F x)⁻¹ := by
      calc
        _ = x * (g⁻¹ * F g) * (F x)⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [← he, map_mul, ← mul_assoc, hcorr]
    exact hdefect.symm ▸ hxu
  · rw [quotientMapOfLE_apply_mk]
    exact QuotientGroup.mk_mul_of_mem g ((le_sup_left : T ≤ T ⊔ U) (T.inv_mem hx))

private theorem op_smul_mk {U : Subgroup G} {t : G}
    (ht : MulOpposite.op t ∈ (normalizer (U : Set G)).op) (g : G) :
    (⟨MulOpposite.op t, ht⟩ : (normalizer (U : Set G)).op) • (g : G ⧸ U) =
      ((g * t : G) : G ⧸ U) := by
  rw [MulAction.Quotient.smul_mk, Subgroup.smul_def, smul_eq_mul_unop, unop_op]

/-- Right translation of a point by a normalizer element stays in the locus exactly
when the translating element itself represents a point. -/
theorem op_smul_mem_deligneLusztigPoints_iff
    {t : G} (ht : t ∈ normalizer U) {q : G ⧸ U} (hq : q ∈ F.deligneLusztigPoints U) :
    (⟨MulOpposite.op t, mem_op.mpr ht⟩ : (normalizer (U : Set G)).op) • q ∈
      F.deligneLusztigPoints U ↔ t⁻¹ * F t ∈ (U : Set G) * (U.map F : Set G) := by
  obtain ⟨g, hg, rfl⟩ := (F.mem_deligneLusztigPoints_iff U).mp hq
  have hn := U.le_normalizer_map F (mem_map_of_mem F ht)
  have hc := (mem_normalizer_iff''.mp hn _).mp hg
  rw [op_smul_mk, mk_mem_deligneLusztigPoints_iff]
  have he : (g * t)⁻¹ * F (g * t) = t⁻¹ * F t * ((F t)⁻¹ * (g⁻¹ * F g) * F t) := by
    rw [map_mul]
    group
  rw [he, mul_mem_mul_subgroup_iff hc]

/-- The right translations by fixed normalizer elements preserve the point locus. -/
theorem mapsTo_op_smul_deligneLusztigPoints
    {t : G} (ht : t ∈ normalizer U) (hf : F t = t) :
    Set.MapsTo (fun q : G ⧸ U ↦
      (⟨MulOpposite.op t, mem_op.mpr ht⟩ : (normalizer (U : Set G)).op) • q)
      (F.deligneLusztigPoints U) (F.deligneLusztigPoints U) := by
  intro q hq
  apply (F.op_smul_mem_deligneLusztigPoints_iff U ht hq).mpr
  rw [hf, inv_mul_cancel]
  exact Set.subset_mul_left (U : Set G) (U.map F).one_mem U.one_mem

/-- Simple transitivity on each nonempty fibre of the projection to the locus for `T ⊔ U`.
The separation hypothesis says that the only torus element in `U F(U)` is the identity.
Surjectivity of the Lang map is unnecessary for this part. -/
theorem quotientMapOfLE_eq_iff_existsUnique_fixed_smul {T : Subgroup G} (hn : T ≤ normalizer U)
    (hF : T ≤ T.comap F)
    (hsep : ∀ t ∈ T, t ∈ (U : Set G) * (U.map F : Set G) → t = 1)
    {q r : G ⧸ U} (hq : q ∈ F.deligneLusztigPoints U) (hr : r ∈ F.deligneLusztigPoints U) :
    quotientMapOfLE (le_sup_right : U ≤ T ⊔ U) q = quotientMapOfLE le_sup_right r ↔
      ∃! t : ↥(T ⊓ fixedSubgroup F),
        (⟨MulOpposite.op (t : G), mem_op.mpr (hn (mem_inf.mp t.property).1)⟩ :
          (normalizer (U : Set G)).op) • q = r := by
  obtain ⟨g, _, rfl⟩ := (F.mem_deligneLusztigPoints_iff U).mp hq
  simp only [op_smul_mk]
  constructor
  case mpr =>
    rintro ⟨t, rfl, _⟩
    rw [quotientMapOfLE_apply_mk, quotientMapOfLE_apply_mk]
    exact (QuotientGroup.mk_mul_of_mem g ((le_sup_left : T ≤ T ⊔ U) t.property.1)).symm
  intro he
  obtain ⟨x, _, rfl⟩ := (F.mem_deligneLusztigPoints_iff U).mp hr
  rw [quotientMapOfLE_apply_mk, quotientMapOfLE_apply_mk, QuotientGroup.eq] at he
  have hmem : g⁻¹ * x ∈ (T : Set G) * (U : Set G) := by
    rw [← coe_mul_of_left_le_normalizer_right T U hn]
    exact he
  obtain ⟨t, ht, u, hu, htu⟩ := Set.mem_mul.mp hmem
  have heq : ((g * t : G) : G ⧸ U) = x := by
    rw [← QuotientGroup.mk_mul_of_mem (g * t) hu, mul_assoc, htu, mul_inv_cancel_left]
  have hL := (F.op_smul_mem_deligneLusztigPoints_iff U (hn ht) hq).mp
    (by simpa only [op_smul_mk, heq] using hr)
  have hf : F t = t := (inv_mul_eq_one.mp (hsep _ (T.mul_mem (T.inv_mem ht) (hF ht)) hL)).symm
  refine ⟨⟨t, ht, mem_fixedSubgroup.mpr hf⟩, heq, ?_⟩
  intro s hs
  rw [← heq, QuotientGroup.mk_mul_left_cancel_iff, QuotientGroup.eq] at hs
  exact Subtype.ext (inv_mul_eq_one.mp (hsep _ (T.mul_mem (T.inv_mem s.property.1) ht)
    (Set.subset_mul_left (U : Set G) (U.map F).one_mem hs)))

end MonoidHom
