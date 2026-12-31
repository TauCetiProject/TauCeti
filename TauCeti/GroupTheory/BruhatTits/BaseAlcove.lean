/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.Facet

/-!
# Base alcoves and depth-zero root groups

A base alcove is an alcove with a chosen interior point. The root groups entering the
Iwahori subgroup are independent of this choice. In fact the depth-zero groups
determine the entire facet, and reverse inclusion of these families detects its faces.

For a multipliable root a jump of the filtration need not be an affine-root constant.
We show that each jump nevertheless cuts out a wall, by passing to a positive multiple
of the root. Thus the comparison works for nonreduced systems as well.

See Bruhat–Tits, *Groupes réductifs sur un corps local I*, §§6.2 and 6.4.
-/

public section

namespace TauCeti.BruhatTits

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} {G : Type*} [Group G] {D : RootDatum P G} {φ : Valuation D}

namespace Valuation

/-- A value which is not maximal on any doubled-root coset is contributed by the
doubled root itself, with twice the valuation. -/
theorem exists_two_mul_mem_valueSet_of_notMem_primedValueSet {i : ι} {k : ℝ}
    (hk : k ∈ φ.valueSet i) (h : k ∉ φ.primedValueSet i) :
    ∃ j, P.root j = (2 : ℝ) • P.root i ∧ 2 * k ∈ φ.valueSet j := by
  obtain ⟨j, hj⟩ : ∃ j, P.root j = (2 : ℝ) • P.root i := by
    by_contra! hn
    exact h ((φ.primedValueSet_eq_valueSet_of_forall_root_ne_two_smul hn).symm ▸ hk)
  obtain ⟨u, hu⟩ := φ.mem_valueSet_iff.mp hk
  have hn := φ.mem_primedValueSet_iff.not.mp h
  obtain ⟨v, hv⟩ := not_forall.mp (fun hv ↦ hn ⟨u, hu, hv⟩)
  let w := Subgroup.inclusion (D.doubleRootSubgroup_le i) v
  have hlt : (k : WithTop ℝ) < φ i (u * w) := lt_of_not_ge hv
  have hw : φ i w = k := by
    have hl := φ.min_le_apply_mul i u⁻¹ (u * w)
    have hr := φ.min_le_apply_mul i (u * w) w⁻¹
    rw [φ.apply_inv, hu, inv_mul_cancel_left, min_eq_left hlt.le] at hl
    rw [φ.apply_inv, mul_inv_cancel_right, hu] at hr
    exact le_antisymm (le_of_not_gt fun ht ↦ (lt_min hlt ht).not_ge hr) hl
  have hvj : (v : G) ∈ D.U j := D.doubleRootSubgroup_eq hj ▸ v.property
  refine ⟨j, hj, φ.apply_mem_valueSet (u := ⟨v, hvj⟩) ?_⟩
  rw [φ.apply_eq_two_smul i j hj, two_mul, ← two_nsmul, WithTop.coe_nsmul]
  exact congrArg (2 • ·) hw

/-- Every filtration jump gives an affine root after positive rescaling. Taking the
largest available scale avoids any assumption on the possible root length ratios. -/
theorem exists_affineRoot_of_mem_valueSet [Finite ι] {i : ι} {k : ℝ} (hk : k ∈ φ.valueSet i) :
    ∃ (α : AffineRoot φ) (c : ℝ), 0 < c ∧ P.root α.gradient = c • P.root i ∧
      ∀ x, α.eval x = c * (P.root' i x.displacement + k) := by
  let s := {c : ℝ | 0 < c ∧ ∃ j, P.root j = c • P.root i ∧ c * k ∈ φ.valueSet j}
  have hs : s.Finite := by
    refine Set.Finite.of_finite_image
      ((Set.finite_range P.root).subset ?_) (smul_left_injective ℝ (P.ne_zero i)).injOn
    rintro _ ⟨c, ⟨-, j, hj, -⟩, rfl⟩
    exact ⟨j, hj⟩
  have hone : 1 ∈ s := ⟨one_pos, i, by simp, by simpa using hk⟩
  obtain ⟨c, ⟨hc, j, hj, hck⟩, hmax⟩ := Set.exists_max_image s id hs ⟨1, hone⟩
  suffices c * k ∈ φ.primedValueSet j by
    refine ⟨⟨j, c * k, this⟩, c, hc, hj, fun x ↦ ?_⟩
    simp [AffineRoot.eval_def, RootPairing.root', hj, mul_add]
  by_contra hn
  obtain ⟨l, hl, hlk⟩ := exists_two_mul_mem_valueSet_of_notMem_primedValueSet hck hn
  have hle : 2 * c ≤ c := hmax _ ⟨by positivity, l, by rw [hl, hj, mul_smul],
    by rwa [mul_assoc]⟩
  linarith

end Valuation

namespace Apartment

-- In testing inclusion it suffices to consider the nonidentity elements, which
-- have finite value at the reference point of the apartment.
private theorem le_of_forall_apply_eq_coe {i : ι} {H K : Subgroup G} (hle : H ≤ D.U i)
    (h : ∀ (u : D.U i) (k : ℝ), φ i u = k → (u : G) ∈ H → (u : G) ∈ K) : H ≤ K := by
  intro g hg
  by_cases hg1 : g = 1
  · exact hg1.symm ▸ one_mem _
  let u : D.U i := ⟨g, hle hg⟩
  obtain ⟨k, hk⟩ := φ.exists_apply_eq_coe (u := u) (fun e ↦ hg1 (congrArg Subtype.val e))
  exact h u k hk hg

/-- Inclusion of depth-zero groups tests nonnegativity at every jump of the valuation. -/
theorem filtration_zero_le_iff {x y : Apartment φ} {i : ι} :
    x.val.filtration i 0 ≤ y.val.filtration i 0 ↔
      ∀ k ∈ φ.valueSet i, 0 ≤ P.root' i x.displacement + k →
        0 ≤ P.root' i y.displacement + k := by
  have mem (z : Apartment φ) (u : D.U i) {k : ℝ} (hu : φ i u = k) :
      (u : G) ∈ z.val.filtration i 0 ↔ 0 ≤ P.root' i z.displacement + k := by
    rw [z.val.coe_mem_filtration_iff, val_apply, hu, ← WithTop.coe_add,
      WithTop.coe_le_coe, add_comm]
  constructor
  · intro h k hk hx
    obtain ⟨u, hu⟩ := φ.mem_valueSet_iff.mp hk
    exact (mem y u hu).mp (h ((mem x u hu).mpr hx))
  · intro h
    refine le_of_forall_apply_eq_coe (φ := φ) (x.val.filtration_le_U i 0) fun u k hk hg ↦ ?_
    exact (mem y u hk).mpr (h k (φ.apply_mem_valueSet hk) ((mem x u hk).mp hg))

/-- Opposite roots exchange the weak and strict depth-zero tests, reversing inclusion. -/
theorem filtrationGT_zero_le_iff {x y : Apartment φ} {i : ι} :
    x.val.filtrationGT i 0 ≤ y.val.filtrationGT i 0 ↔
      y.val.filtration (P.reflectionPerm i i) 0 ≤ x.val.filtration (P.reflectionPerm i i) 0 := by
  have opp (z : Apartment φ) (k : ℝ) :
      0 ≤ P.root' (P.reflectionPerm i i) z.displacement + -k ↔
        ¬ 0 < P.root' i z.displacement + k := by
    simp only [RootPairing.root', P.root_reflectionPerm, P.reflection_apply_self, map_neg,
      LinearMap.neg_apply, not_lt]
    constructor <;> intro h <;> linarith
  have mem (z : Apartment φ) (u : D.U i) {k : ℝ} (hu : φ i u = k) :
      (u : G) ∈ z.val.filtrationGT i 0 ↔ 0 < P.root' i z.displacement + k := by
    rw [z.val.coe_mem_filtrationGT_iff, val_apply, hu, ← WithTop.coe_add,
      WithTop.coe_lt_coe, add_comm]
  rw [filtration_zero_le_iff, φ.valueSet_neg]
  constructor
  · intro h k hk
    obtain ⟨u, hu⟩ := φ.mem_valueSet_iff.mp (Set.mem_neg.mp hk)
    rw [← neg_neg k, opp, opp, ← mem y u hu, ← mem x u hu]
    exact mt (@h _)
  · intro h
    refine le_of_forall_apply_eq_coe (φ := φ)
      ((x.val.filtrationGT_le_filtration i 0).trans (x.val.filtration_le_U i 0)) fun u k hk hg ↦ ?_
    have hn := h (-k) (Set.mem_neg.mpr (by rw [neg_neg]; exact φ.apply_mem_valueSet hk))
    rw [opp, opp, ← mem y u hk, ← mem x u hk] at hn
    exact not_imp_not.mp hn hg

/-- The depth-zero root groups detect the face relation. -/
theorem facet_le_of_filtration_le {x y : Apartment φ}
    (h : ∀ i, y.val.filtration i 0 ≤ x.val.filtration i 0) : x.facet ≤ y.facet := by
  refine Facet.le_def.mpr fun α ↦ ?_
  rw [Facet.sign_facet, Facet.sign_facet]
  rcases lt_trichotomy (α.eval x) 0 with hx | hx | hx
  · have hy : α.eval y < 0 := by
      contrapose! hx
      exact (α.rootSubgroup_le_filtration_iff x 0).mp
        (((α.rootSubgroup_le_filtration_iff y 0).mpr hx).trans (h _))
    exact Or.inr ((sign_eq_neg_one_iff.mpr hx).trans (sign_eq_neg_one_iff.mpr hy).symm)
  · exact Or.inl (sign_eq_zero_iff.mpr hx)
  · have hy := (α.rootSubgroup_le_filtrationGT_iff y 0).mp
      (((α.rootSubgroup_le_filtrationGT_iff x 0).mpr hx).trans
        (filtrationGT_zero_le_iff.mpr (h _)))
    exact Or.inr ((sign_eq_one_iff.mpr hx).trans (sign_eq_one_iff.mpr hy).symm)

variable [Finite ι]

/-- Passing to a face enlarges each depth-zero group, and conversely. -/
theorem facet_le_iff_filtration_le {x y : Apartment φ} :
    x.facet ≤ y.facet ↔ ∀ i, y.val.filtration i 0 ≤ x.val.filtration i 0 := by
  refine ⟨fun h i ↦ filtration_zero_le_iff.mpr fun k hk hy ↦ ?_, facet_le_of_filtration_le⟩
  obtain ⟨α, c, hc, -, eval⟩ := Valuation.exists_affineRoot_of_mem_valueSet hk
  have hα := Facet.le_def.mp h α
  rw [Facet.sign_facet, Facet.sign_facet, eval, eval] at hα
  apply (mul_nonneg_iff_of_pos_left hc).mp
  rw [← sign_nonneg_iff]
  rcases hα with e | e
  · exact e.ge
  · rw [e, sign_nonneg_iff]
    exact mul_nonneg hc.le hy

/-- Two points have the same depth-zero root groups exactly on the same facet. -/
theorem facet_eq_facet_iff_filtration_eq {x y : Apartment φ} :
    x.facet = y.facet ↔ ∀ i, x.val.filtration i 0 = y.val.filtration i 0 := by
  simp only [le_antisymm_iff, facet_le_iff_filtration_le, forall_and, and_comm]

/-- A point is interior to an alcove exactly when there is no jump at depth zero
in any root direction. -/
theorem isAlcove_facet_iff_filtration_eq_filtrationGT {x : Apartment φ} :
    x.facet.IsAlcove ↔ ∀ i, x.val.filtration i 0 = x.val.filtrationGT i 0 := by
  rw [Facet.isAlcove_facet_iff, Facet.mem_wall_iff]
  constructor
  · intro hx i
    refine le_antisymm (fun g hg ↦ ?_) (x.val.filtrationGT_le_filtration i 0)
    obtain ⟨hu, hv⟩ := x.val.mem_filtration_iff.mp hg
    refine x.val.mem_filtrationGT_iff.mpr ⟨hu, hv.lt_of_ne fun he ↦ hx ?_⟩
    have hk := x.val.apply_mem_valueSet (u := ⟨g, hu⟩) he.symm
    rw [val_def, Valuation.valueSet_shift] at hk
    obtain ⟨k, hk, heq⟩ := hk
    obtain ⟨α, c, -, -, eval⟩ := Valuation.exists_affineRoot_of_mem_valueSet hk
    have hz : P.root' i x.displacement + k = 0 := (add_comm _ _).trans heq
    exact ⟨α, by rw [eval, hz, mul_zero]⟩
  · rintro h ⟨α, hα⟩
    obtain ⟨hle, hn⟩ := (α.mem_wall_iff_rootSubgroup_le x).mp (AffineRoot.mem_wall_iff.mpr hα)
    exact hn (hle.trans_eq (h _))

end Apartment

/-- An alcove with a chosen point. Its facet is determined by the point, including
in apartments with central directions where the closed alcove may have no vertices. -/
@[ext]
structure BaseAlcove (φ : Valuation D) where
  /-- The chosen interior point. -/
  point : Apartment φ
  /-- No wall contains the chosen point. -/
  isAlcove : point.facet.IsAlcove

namespace BaseAlcove

/-- The closed alcove, including the carriers of all faces in the facet order. -/
def closure (C : BaseAlcove φ) : Set (Apartment φ) :=
  {x | x.facet ≤ C.point.facet}

@[simp]
theorem mem_closure_iff {C : BaseAlcove φ} {x : Apartment φ} :
    x ∈ C.closure ↔ x.facet ≤ C.point.facet :=
  Iff.rfl

/-- A point lies in the closed alcove exactly when the segment from it to the
chosen point, excluding its initial endpoint, stays in the open alcove. -/
theorem mem_closure_iff_forall_lineMap_mem {C : BaseAlcove φ} {x : Apartment φ} :
    x ∈ C.closure ↔ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      AffineMap.lineMap x C.point t ∈ C.point.facet.carrier :=
  mem_closure_iff.trans
    ⟨fun h _ ↦ Facet.lineMap_mem_carrier_of_le h (Facet.mem_carrier_facet x)
      (Facet.mem_carrier_facet C.point),
      Facet.le_of_forall_lineMap_mem (Facet.mem_carrier_facet x)⟩

variable [Finite ι]

/-- The closed alcove is precisely where all of its depth-zero groups persist. -/
theorem mem_closure_iff_filtration_le {C : BaseAlcove φ} {x : Apartment φ} :
    x ∈ C.closure ↔ ∀ i, C.point.val.filtration i 0 ≤ x.val.filtration i 0 :=
  mem_closure_iff.trans Apartment.facet_le_iff_filtration_le

/-- The root groups at an interior point agree with the strict depth-zero groups
throughout the open alcove. -/
theorem filtration_eq_filtrationGT (C : BaseAlcove φ) {x : Apartment φ}
    (hx : x ∈ C.point.facet.carrier) (i : ι) :
    x.val.filtration i 0 = C.point.val.filtrationGT i 0 :=
  (Apartment.facet_eq_facet_iff_filtration_eq.mp (Facet.mem_carrier.mp hx) i).trans
    (Apartment.isAlcove_facet_iff_filtration_eq_filtrationGT.mp C.isAlcove i)

end BaseAlcove

/-- Every point of a discrete apartment with finitely many roots is in a closed alcove. -/
theorem exists_baseAlcove [Finite ι] (hφ : φ.IsDiscrete) (x : Apartment φ) :
    ∃ C : BaseAlcove φ, x ∈ C.closure := by
  obtain ⟨F, hF, hx⟩ := Facet.exists_isAlcove_le hφ x.facet
  obtain ⟨y, rfl⟩ := Apartment.facet_surjective F
  exact ⟨⟨y, hF⟩, BaseAlcove.mem_closure_iff.mpr hx⟩

end TauCeti.BruhatTits
