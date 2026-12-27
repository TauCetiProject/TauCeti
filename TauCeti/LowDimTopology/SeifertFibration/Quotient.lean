/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.SeifertFibration
public import TauCeti.Topology.Maps.OpenQuotient
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Algebra.Group.Coprime
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Local quotient discs of Seifert fibrations

For coprime integers `p` and `q`, with `q > 0`, the function
`(z, w) ↦ z ^ q * w ^ (-p)` identifies the orbit space of the model fibred solid torus
`V(p, q)` with the closed unit disc.  This file records the quotient homeomorphism, its marked
core, boundary, and meridional slice, and the local charts it induces from saturated Seifert
charts.

The coordinate is derived from the angular action in P. Orlik, *Seifert Manifolds*, Lecture Notes
in Mathematics 291 (1972), Sections 1.4 and 1.7.  Orlik's slice theorem in Section 1.4 and
orbit-space lemma in Section 1.9 supply the local quotient interpretation; the explicit complex
formula is the invariant monomial for the two angular weights.
-/

public section

open Metric Set Topology

namespace TauCeti.SolidTorus

/-- The invariant disc coordinate on the model fibred solid torus `V(p, q)`. -/
noncomputable def discCoordinate (p q : ℤ) (hq : 0 < q) (a : SolidTorus) :
    closedBall (0 : ℂ) 1 :=
  ⟨(a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_zpow, Complex.norm_zpow,
      Circle.norm_coe, one_zpow, mul_one]
    by_cases ha : ‖(a.1 : ℂ)‖ = 0
    · simp [ha, zero_zpow q hq.ne']
    · exact zpow_le_one₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha))
        (mem_closedBall_zero_iff.1 a.1.property) hq.le⟩

@[simp]
theorem coe_discCoordinate (p q : ℤ) (hq : 0 < q) (a : SolidTorus) :
    (discCoordinate p q hq a : ℂ) = (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) := by
  simp [discCoordinate]

/-- The invariant disc coordinate is continuous. -/
theorem continuous_discCoordinate (p q : ℤ) (hq : 0 < q) :
    Continuous (discCoordinate p q hq) := by
  apply Continuous.subtype_mk
  have hfirst : Continuous fun a : SolidTorus => (a.1 : ℂ) ^ q := by
    rw [← Int.toNat_of_nonneg hq.le]
    exact ((continuous_subtypeVal : Continuous fun z : closedBall (0 : ℂ) 1 => (z : ℂ)).comp
      continuous_fst).pow q.toNat
  have hsecond : Continuous fun a : SolidTorus => (a.2 : ℂ) ^ (-p) :=
    (continuous_subtypeVal.comp ((continuous_snd : Continuous fun a : SolidTorus => a.2).zpow
      (-p)))
  exact hfirst.mul hsecond

/-- Every point of the closed unit disc is represented by the meridional slice of `V(p, q)`. -/
theorem discCoordinate_surjective {p q : ℤ} (hq : 0 < q) :
    Function.Surjective (discCoordinate p q hq) := by
  intro y
  let n := q.toNat
  have hn : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn⟩
  obtain ⟨z, hz⟩ := (Complex.isOpenQuotientMap_pow n).surjective (y : ℂ)
  have hz_norm : ‖z‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg z) hn]
    have hz' : ‖z ^ n‖ ≤ 1 := by
      rw [show z ^ n = (y : ℂ) from hz]
      exact mem_closedBall_zero_iff.1 y.property
    simpa only [norm_pow] using hz'
  refine ⟨(⟨z, mem_closedBall_zero_iff.2 hz_norm⟩, 1), Subtype.ext ?_⟩
  change z ^ q * (1 : ℂ) ^ (-p) = (y : ℂ)
  have hqn : (n : ℤ) = q := Int.toNat_of_nonneg hq.le
  rw [← hqn]
  change z ^ n * (1 : ℂ) ^ (-p) = (y : ℂ)
  change z ^ n = (y : ℂ) at hz
  rw [hz]
  simp

/-- The disc coordinate is constant on every model fibre. -/
theorem discCoordinate_eq_of_fiberSetoid {p q : ℤ} {a b : SolidTorus}
    (hq : 0 < q) (h : fiberSetoid p q a b) :
    discCoordinate p q hq a = discCoordinate p q hq b := by
  obtain ⟨t, hz, hw⟩ := fiberSetoid_iff.mp h
  apply Subtype.ext
  simp only [coe_discCoordinate]
  rw [← hz, ← hw]
  change (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) =
    (((t : ℂ) ^ p * (a.1 : ℂ)) ^ q) *
      (((t : ℂ) ^ q * (a.2 : ℂ)) ^ (-p))
  rw [mul_zpow, mul_zpow]
  rw [← zpow_mul, ← zpow_mul, show q * -p = -(p * q) by ring]
  have htcancel : (t : ℂ) ^ (p * q) * (t : ℂ) ^ (-(p * q)) = 1 := by
    rw [← zpow_add₀ (Circle.coe_ne_zero t)]
    simp
  calc
    (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) =
        ((t : ℂ) ^ (p * q) * (t : ℂ) ^ (-(p * q))) *
          ((a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p)) := by rw [htcancel]; simp
    _ = (t : ℂ) ^ (p * q) * (a.1 : ℂ) ^ q *
        ((t : ℂ) ^ (-(p * q)) * (a.2 : ℂ) ^ (-p)) := by ring

private theorem fiberSetoid_of_discCoordinate_eq_of_fst_eq_zero {p q : ℤ} (hq : 0 < q)
    {a b : SolidTorus} (ha : (a.1 : ℂ) = 0)
    (hc : (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) = (b.1 : ℂ) ^ q * (b.2 : ℂ) ^ (-p)) :
    fiberSetoid p q a b := by
  rw [ha, zero_zpow q hq.ne', zero_mul] at hc
  have hbpow : (b.1 : ℂ) ^ q = 0 :=
    (mul_eq_zero.mp hc.symm).resolve_right (zpow_ne_zero _ (Circle.coe_ne_zero b.2))
  have hb : (b.1 : ℂ) = 0 := (zpow_eq_zero_iff hq.ne').mp hbpow
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨t, ht⟩ := (Circle.isQuotientCoveringMap_zpow q).surjective (b.2 * a.2⁻¹)
  apply fiberSetoid_iff.mpr
  refine ⟨t, by simp [ha, hb], ?_⟩
  change t ^ q = b.2 * a.2⁻¹ at ht
  rw [ht]
  exact inv_mul_cancel_right _ _

private theorem fiberSetoid_of_discCoordinate_eq_of_fst_ne_zero {p q : ℤ} (hq : 0 < q)
    (hpq : IsCoprime p q) {a b : SolidTorus} (ha : (a.1 : ℂ) ≠ 0)
    (hc : (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) = (b.1 : ℂ) ^ q * (b.2 : ℂ) ^ (-p)) :
    fiberSetoid p q a b := by
  have hb : (b.1 : ℂ) ≠ 0 := by
    intro hb
    rw [hb, zero_zpow q hq.ne', zero_mul] at hc
    exact ha ((zpow_eq_zero_iff hq.ne').mp <|
      (mul_eq_zero.mp hc).resolve_right (zpow_ne_zero _ (Circle.coe_ne_zero a.2)))
  have hnormPow : ‖(a.1 : ℂ)‖ ^ q = ‖(b.1 : ℂ)‖ ^ q := by
    simpa only [norm_mul, Complex.norm_zpow, Circle.norm_coe, one_zpow, mul_one] using
      congrArg norm hc
  have hnorm : ‖(a.1 : ℂ)‖ = ‖(b.1 : ℂ)‖ :=
    (zpow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq.ne').mp hnormPow
  let u : Circle := ⟨(b.1 : ℂ) / (a.1 : ℂ), by
    apply mem_sphere_zero_iff_norm.2
    rw [norm_div, ← hnorm, div_self (norm_ne_zero_iff.mpr ha)]⟩
  let v : Circle := b.2 * a.2⁻¹
  have huv : u ^ q = v ^ p := by
    apply Circle.coe_injective
    change ((b.1 : ℂ) / (a.1 : ℂ)) ^ q = ((b.2 * a.2⁻¹ : Circle) : ℂ) ^ p
    simp only [Circle.coe_mul, Circle.coe_inv]
    rw [div_zpow, mul_zpow, inv_zpow]
    rw [zpow_neg, zpow_neg, ← div_eq_mul_inv, ← div_eq_mul_inv] at hc
    field_simp at hc ⊢
    simpa [mul_comm, mul_left_comm, mul_assoc] using hc.symm
  obtain ⟨i, j, hij⟩ := hpq
  let t : Circle := u ^ i * v ^ j
  have htp : t ^ p = u :=
    _root_.Commute.zpow_mul_zpow_zpow_eq_of_zpow_eq_zpow (Commute.all u v) huv
      (by simpa [add_comm, mul_comm] using hij)
  have htq : t ^ q = v := by
    simpa [t, mul_comm] using
      _root_.Commute.zpow_mul_zpow_zpow_eq_of_zpow_eq_zpow (Commute.all v u) huv.symm hij
  apply fiberSetoid_iff.mpr
  refine ⟨t, ?_, ?_⟩
  · rw [htp]
    exact div_mul_cancel₀ _ ha
  · rw [htq]
    exact inv_mul_cancel_right _ _

/-- Two points of the model solid torus have the same disc coordinate exactly when they lie in
the same fibre.  The proof includes the core, where the disc coordinate vanishes. -/
theorem discCoordinate_eq_iff_fiberSetoid {p q : ℤ} (hq : 0 < q) (hpq : IsCoprime p q)
    {a b : SolidTorus} :
    discCoordinate p q hq a = discCoordinate p q hq b ↔ fiberSetoid p q a b := by
  refine ⟨fun h ↦ ?_, discCoordinate_eq_of_fiberSetoid hq⟩
  have hc : (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) =
      (b.1 : ℂ) ^ q * (b.2 : ℂ) ^ (-p) := congrArg Subtype.val h
  exact (eq_or_ne (a.1 : ℂ) 0).elim
    (fun ha ↦ fiberSetoid_of_discCoordinate_eq_of_fst_eq_zero hq ha hc)
    (fun ha ↦ fiberSetoid_of_discCoordinate_eq_of_fst_ne_zero hq hpq ha hc)

/-- The disc coordinate is a quotient map. -/
theorem isQuotientMap_discCoordinate {p q : ℤ} (hq : 0 < q) :
    IsQuotientMap (discCoordinate p q hq) :=
  .of_surjective_continuous (discCoordinate_surjective hq) (continuous_discCoordinate p q hq)

/-- The disc coordinate as a continuous map. -/
noncomputable def discCoordinateMap (p q : ℤ) (hq : 0 < q) :
    C(SolidTorus, closedBall (0 : ℂ) 1) :=
  ⟨discCoordinate p q hq, continuous_discCoordinate p q hq⟩

theorem isQuotientMap_discCoordinateMap {p q : ℤ} (hq : 0 < q) :
    IsQuotientMap (discCoordinateMap p q hq) :=
  isQuotientMap_discCoordinate hq

/-- The orbit space of the model fibred solid torus is the closed unit disc. -/
noncomputable def quotientHomeomorph {p q : ℤ} (hq : 0 < q) (hpq : IsCoprime p q) :
    Quotient (fiberSetoid p q) ≃ₜ closedBall (0 : ℂ) 1 := by
  exact (Homeomorph.Quotient.congrRight fun a b ↦
    (discCoordinate_eq_iff_fiberSetoid hq hpq).symm).trans
      (isQuotientMap_discCoordinateMap hq).homeomorph

@[simp]
theorem quotientHomeomorph_mk {p q : ℤ} (hq : 0 < q) (hpq : IsCoprime p q)
    (a : SolidTorus) :
    quotientHomeomorph hq hpq (Quotient.mk (fiberSetoid p q) a) = discCoordinate p q hq a := by
  let hrel : ∀ a b : SolidTorus,
      fiberSetoid p q a b ↔ Setoid.ker (discCoordinateMap p q hq) a b :=
    fun _ _ ↦ (discCoordinate_eq_iff_fiberSetoid hq hpq).symm
  change (isQuotientMap_discCoordinateMap hq).homeomorph
    ((Homeomorph.Quotient.congrRight hrel) (Quotient.mk (fiberSetoid p q) a)) = _
  rw [Homeomorph.Quotient.congrRight_mk, IsQuotientMap.homeomorph_apply]
  rfl

/-- The core fibre is the marked origin of the quotient disc. -/
@[simp]
theorem quotientHomeomorph_core {p q : ℤ} (hq : 0 < q) (hpq : IsCoprime p q)
    (w : Circle) :
    quotientHomeomorph hq hpq
      (Quotient.mk (fiberSetoid p q) (⟨0, mem_closedBall_self zero_le_one⟩, w)) = 0 := by
  apply Subtype.ext
  simp [discCoordinate, zero_zpow q hq.ne']

/-- On the meridional slice `w = 1`, the quotient coordinate is `z ↦ z ^ q`. -/
@[simp]
theorem quotientHomeomorph_meridionalSlice {p q : ℤ} (hq : 0 < q)
    (hpq : IsCoprime p q) (z : closedBall (0 : ℂ) 1) :
    (quotientHomeomorph hq hpq
      (Quotient.mk (fiberSetoid p q) (z, 1)) : ℂ) = (z : ℂ) ^ q := by
  simp [discCoordinate]

/-- A model point maps to the boundary circle of the quotient disc exactly when its disc
coordinate lies on the boundary circle of the solid torus. -/
theorem norm_quotientHomeomorph_mk_eq_one_iff {p q : ℤ} (hq : 0 < q)
    (hpq : IsCoprime p q) (a : SolidTorus) :
    ‖(quotientHomeomorph hq hpq (Quotient.mk (fiberSetoid p q) a) : ℂ)‖ = 1 ↔
      ‖(a.1 : ℂ)‖ = 1 := by
  rw [quotientHomeomorph_mk]
  simp only [coe_discCoordinate, norm_mul, Complex.norm_zpow, Circle.norm_coe, one_zpow, mul_one]
  rw [zpow_eq_one_iff_of_ne_zero₀ hq.ne']
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exfalso
      have : (0 : ℝ) ≤ -1 := h ▸ norm_nonneg (a.1 : ℂ)
      norm_num at this
  · exact fun h ↦ Or.inl h

end TauCeti.SolidTorus

namespace TauCeti

open SolidTorus

variable {M : Type*} [TopologicalSpace M]

private noncomputable def quotientComapHomeomorphImageOfPreimageImageEq
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : IsQuotientMap f) (s : Set X) (hs : IsOpen s) (hpre : f ⁻¹' (f '' s) = s) :
    Quotient ((Setoid.ker f).comap (Subtype.val : s → X)) ≃ₜ f '' s := by
  have himage : IsOpen (f '' s) := by
    apply hf.isOpen_preimage.mp
    rw [hpre]
    exact hs
  let g : C(s, f '' s) :=
    ⟨fun x ↦ ⟨f x, x, x.property, rfl⟩,
      (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hg : IsQuotientMap g := by
    let E : (f ⁻¹' (f '' s)) ≃ₜ s := Homeomorph.setCongr hpre
    have hrestrict := hf.restrictPreimage_isOpen himage
    change IsQuotientMap g
    have hfun : (g : s → f '' s) = (Set.restrictPreimage (f '' s) f) ∘ E.symm := by
      rfl
    rw [hfun]
    exact hrestrict.comp E.symm.isQuotientMap
  exact (Homeomorph.Quotient.congrRight fun x y ↦ by
    simp only [Setoid.comap_rel, Setoid.ker_def]
    constructor
    · exact fun h ↦ Subtype.ext h
    · exact fun h ↦ congrArg Subtype.val h).trans hg.homeomorph

private theorem quotientComapHomeomorphImageOfPreimageImageEq_mk
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : IsQuotientMap f) (s : Set X) (hs : IsOpen s) (hpre : f ⁻¹' (f '' s) = s)
    (x : s) :
    quotientComapHomeomorphImageOfPreimageImageEq f hf s hs hpre
      (Quotient.mk ((Setoid.ker f).comap (Subtype.val : s → X)) x) =
        ⟨f x, x, x.property, rfl⟩ := by
  unfold quotientComapHomeomorphImageOfPreimageImageEq
  rw [Homeomorph.trans_apply]
  rw [Homeomorph.Quotient.congrRight_mk]
  rw [IsQuotientMap.homeomorph_apply]
  rfl

/-- The open part of the orbit space covered by a saturated Seifert chart. -/
def quotientChartSource (r : Setoid M) (e : OpenPartialHomeomorph M SolidTorus) :
    Set (Quotient r) :=
  Quotient.mk' '' e.source

/-- The relatively open part of the quotient disc covered by a saturated Seifert chart. -/
noncomputable def quotientChartTarget (p q : ℤ) (hq : 0 < q)
    (e : OpenPartialHomeomorph M SolidTorus) : Set (closedBall (0 : ℂ) 1) :=
  discCoordinate p q hq '' e.target

theorem IsSeifertChart.preimage_quotientChartSource {r : Setoid M} {p q : ℤ}
    {e : OpenPartialHomeomorph M SolidTorus} (he : IsSeifertChart r p q e) :
    Quotient.mk' ⁻¹' quotientChartSource r e = e.source := by
  ext y
  constructor
  · rintro ⟨z, hz, hzy⟩
    exact he.source_saturated z hz y (Quotient.exact hzy)
  · intro hy
    exact ⟨y, hy, rfl⟩

theorem IsSeifertChart.preimage_quotientChartTarget {r : Setoid M} {p q : ℤ}
    {e : OpenPartialHomeomorph M SolidTorus} (he : IsSeifertChart r p q e)
    (hq : 0 < q) (hpq : IsCoprime p q) :
    discCoordinate p q hq ⁻¹' quotientChartTarget p q hq e = e.target := by
  ext a
  constructor
  · rintro ⟨b, hb, hba⟩
    exact he.target_saturated b hb a
      ((discCoordinate_eq_iff_fiberSetoid hq hpq).mp hba)
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem IsSeifertChart.isOpen_quotientChartSource {r : Setoid M} {p q : ℤ}
    {e : OpenPartialHomeomorph M SolidTorus} (he : IsSeifertChart r p q e) :
    IsOpen (quotientChartSource r e) := by
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  rw [he.preimage_quotientChartSource]
  exact e.open_source

theorem IsSeifertChart.isOpen_quotientChartTarget {r : Setoid M} {p q : ℤ}
    {e : OpenPartialHomeomorph M SolidTorus} (he : IsSeifertChart r p q e)
    (hq : 0 < q) (hpq : IsCoprime p q) :
    IsOpen (quotientChartTarget p q hq e) := by
  apply (isQuotientMap_discCoordinate hq).isOpen_preimage.mp
  rw [he.preimage_quotientChartTarget hq hpq]
  exact e.open_target

private noncomputable def IsSeifertChart.sourceQuotientHomeomorph
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) :
    Quotient (r.comap (Subtype.val : e.source → M)) ≃ₜ quotientChartSource r e := by
  let f : C(M, Quotient r) := ⟨Quotient.mk', continuous_quotient_mk'⟩
  refine (Homeomorph.Quotient.congrRight fun x y ↦ ?_).trans
    (quotientComapHomeomorphImageOfPreimageImageEq f isQuotientMap_quotient_mk'
      e.source e.open_source he.preimage_quotientChartSource)
  rw [Setoid.comap_rel, Setoid.comap_rel, Setoid.ker_def]
  exact (@Quotient.eq M r x.val y.val).symm

private noncomputable def IsSeifertChart.targetQuotientHomeomorph
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (hq : 0 < q) (hpq : IsCoprime p q) :
    Quotient ((fiberSetoid p q).comap (Subtype.val : e.target → SolidTorus)) ≃ₜ
      quotientChartTarget p q hq e := by
  refine (Homeomorph.Quotient.congrRight fun x y ↦ ?_).trans
    (quotientComapHomeomorphImageOfPreimageImageEq (discCoordinateMap p q hq)
      (isQuotientMap_discCoordinateMap hq) e.target e.open_target
      (he.preimage_quotientChartTarget hq hpq))
  rw [Setoid.comap_rel, Setoid.comap_rel, Setoid.ker_def]
  exact (discCoordinate_eq_iff_fiberSetoid hq hpq).symm

private theorem IsSeifertChart.sourceQuotientHomeomorph_mk
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (y : e.source) :
    he.sourceQuotientHomeomorph
      (Quotient.mk (r.comap (Subtype.val : e.source → M)) y) =
        ⟨Quotient.mk' y.val, y.val, y.property, rfl⟩ := by
  let f : C(M, Quotient r) := ⟨Quotient.mk', continuous_quotient_mk'⟩
  let hpre : f ⁻¹' (f '' e.source) = e.source := he.preimage_quotientChartSource
  change ((Homeomorph.Quotient.congrRight _).trans
    (quotientComapHomeomorphImageOfPreimageImageEq f isQuotientMap_quotient_mk'
      e.source e.open_source hpre)) (Quotient.mk _ y) = _
  rw [Homeomorph.trans_apply]
  change quotientComapHomeomorphImageOfPreimageImageEq f isQuotientMap_quotient_mk'
    e.source e.open_source hpre (Quotient.mk ((Setoid.ker f).comap _) y) = _
  exact quotientComapHomeomorphImageOfPreimageImageEq_mk
    (f := f) isQuotientMap_quotient_mk' e.source e.open_source hpre y

private theorem IsSeifertChart.targetQuotientHomeomorph_mk
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (hq : 0 < q) (hpq : IsCoprime p q) (a : e.target) :
    he.targetQuotientHomeomorph hq hpq
      (Quotient.mk ((fiberSetoid p q).comap (Subtype.val : e.target → SolidTorus)) a) =
        ⟨discCoordinate p q hq a.val, a.val, a.property, rfl⟩ := by
  let f := discCoordinateMap p q hq
  let hpre : f ⁻¹' (f '' e.target) = e.target := he.preimage_quotientChartTarget hq hpq
  change ((Homeomorph.Quotient.congrRight _).trans
    (quotientComapHomeomorphImageOfPreimageImageEq f (isQuotientMap_discCoordinateMap hq)
      e.target e.open_target hpre)) (Quotient.mk _ a) = _
  rw [Homeomorph.trans_apply]
  change quotientComapHomeomorphImageOfPreimageImageEq f
    (isQuotientMap_discCoordinateMap hq) e.target e.open_target hpre
      (Quotient.mk ((Setoid.ker f).comap _) a) = _
  exact quotientComapHomeomorphImageOfPreimageImageEq_mk
    (f := f) (isQuotientMap_discCoordinateMap hq) e.target e.open_target hpre a

/-- The homeomorphism between the open base patch and the relatively open quotient-disc patch
induced by a saturated Seifert chart. -/
noncomputable def IsSeifertChart.quotientChartHomeomorph
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (hq : 0 < q) (hpq : IsCoprime p q) :
    quotientChartSource r e ≃ₜ quotientChartTarget p q hq e :=
  he.sourceQuotientHomeomorph.symm |>.trans <|
    (Homeomorph.Quotient.congr e.toHomeomorphSourceTarget fun x y ↦
      he.rel_iff x x.property y y.property) |>.trans <|
    he.targetQuotientHomeomorph hq hpq

private theorem IsSeifertChart.quotientChartHomeomorph_apply
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (hq : 0 < q) (hpq : IsCoprime p q)
    (y : e.source) :
    he.quotientChartHomeomorph hq hpq
      ⟨Quotient.mk' y.val, y.val, y.property, rfl⟩ =
        ⟨discCoordinate p q hq (e y.val), e y.val, e.map_source y.property, rfl⟩ := by
  unfold IsSeifertChart.quotientChartHomeomorph
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
  rw [← he.sourceQuotientHomeomorph_mk y, Homeomorph.symm_apply_apply]
  change he.targetQuotientHomeomorph hq hpq
    (Quotient.mk ((fiberSetoid p q).comap (Subtype.val : e.target → SolidTorus))
      ⟨e y.val, e.map_source y.property⟩) = _
  exact he.targetQuotientHomeomorph_mk hq hpq _

/-- A saturated Seifert chart induces an actual local chart from the orbit space to the closed
disc.  Its target is open in the relative topology of the closed disc. -/
noncomputable def IsSeifertChart.quotientChart
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (hq : 0 < q) (hpq : IsCoprime p q)
    (x : M) (hx : x ∈ e.source) :
    OpenPartialHomeomorph (Quotient r) (closedBall (0 : ℂ) 1) := by
  let S : TopologicalSpace.Opens (Quotient r) :=
    ⟨quotientChartSource r e, he.isOpen_quotientChartSource⟩
  let T : TopologicalSpace.Opens (closedBall (0 : ℂ) 1) :=
    ⟨quotientChartTarget p q hq e, he.isOpen_quotientChartTarget hq hpq⟩
  have hS : Nonempty S :=
    ⟨⟨Quotient.mk' x, x, hx, rfl⟩⟩
  have hT : Nonempty T :=
    ⟨⟨discCoordinate p q hq (e x), e x, e.map_source hx, rfl⟩⟩
  exact ((S.openPartialHomeomorphSubtypeCoe hS).symm.trans
    (he.quotientChartHomeomorph hq hpq).toOpenPartialHomeomorph).trans
      (T.openPartialHomeomorphSubtypeCoe hT)

@[simp]
theorem IsSeifertChart.quotientChart_source
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (hq : 0 < q) (hpq : IsCoprime p q)
    (x : M) (hx : x ∈ e.source) :
    (he.quotientChart hq hpq x hx).source = quotientChartSource r e := by
  simp [IsSeifertChart.quotientChart]

@[simp]
theorem IsSeifertChart.quotientChart_target
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (hq : 0 < q) (hpq : IsCoprime p q)
    (x : M) (hx : x ∈ e.source) :
    (he.quotientChart hq hpq x hx).target = quotientChartTarget p q hq e := by
  simp [IsSeifertChart.quotientChart]

@[simp]
theorem IsSeifertChart.quotientChart_mk
    {r : Setoid M} {p q : ℤ} {e : OpenPartialHomeomorph M SolidTorus}
    (he : IsSeifertChart r p q e) (hq : 0 < q) (hpq : IsCoprime p q)
    (x : M) (hx : x ∈ e.source) (y : M) (hy : y ∈ e.source) :
    he.quotientChart hq hpq x hx (Quotient.mk' y) = discCoordinate p q hq (e y) := by
  let S : TopologicalSpace.Opens (Quotient r) :=
    ⟨quotientChartSource r e, he.isOpen_quotientChartSource⟩
  let T : TopologicalSpace.Opens (closedBall (0 : ℂ) 1) :=
    ⟨quotientChartTarget p q hq e, he.isOpen_quotientChartTarget hq hpq⟩
  have hS : Nonempty S := ⟨⟨Quotient.mk' x, x, hx, rfl⟩⟩
  have hT : Nonempty T :=
    ⟨⟨discCoordinate p q hq (e x), e x, e.map_source hx, rfl⟩⟩
  have hyS : Quotient.mk' y ∈ S := ⟨y, hy, rfl⟩
  have hinv : (S.openPartialHomeomorphSubtypeCoe hS).symm (Quotient.mk' y) =
      ⟨Quotient.mk' y, hyS⟩ := by
    apply Subtype.ext
    apply (S.openPartialHomeomorphSubtypeCoe hS).right_inv
    simpa using hyS
  change (T.openPartialHomeomorphSubtypeCoe hT)
    (he.quotientChartHomeomorph hq hpq
      ((S.openPartialHomeomorphSubtypeCoe hS).symm (Quotient.mk' y))) = _
  rw [hinv]
  exact congrArg Subtype.val
    (he.quotientChartHomeomorph_apply hq hpq ⟨y, hy⟩)

end TauCeti
