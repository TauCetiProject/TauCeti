/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.BranchComplex.Cone
public import TauCeti.AlgebraicTopology.BranchComplex.DualComplex
public import TauCeti.Topology.Constructions.OpenCone
import TauCeti.Geometry.Convex.ConvexSpace.NonnegativeWeights
import TauCeti.Logic.Function.Extend

/-!
# Radial coordinates for a branch complex

The dual complex is the slice of total weight one in the cone complex. Scaling this
slice parametrizes the complement of the rank-zero cells. When there is just one such
cell, the parametrization extends to a homeomorphism from the open cone.
-/

public section

open CategoryTheory Convexity Topology
open scoped NNReal

universe u

noncomputable section

namespace TauCeti.BranchComplex

variable {B : BranchComplex.{u}}

namespace DualComplex

private theorem cone_mk_restrict {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n)
    (w : StdSimplex ℝ (Fin m)) :
    Cone.mk (B.restrict f c) (fun i ↦ Real.toNNReal (w.weights i)) =
      Cone.mk c (fun i ↦ Real.toNNReal ((w.map f).weights i)) := by
  rw [Cone.mk_restrict]
  congr 1
  simp_rw [StdSimplex.weights_map_eq_extend f.injective]
  exact (Function.comp_extend_zero Real.toNNReal Real.toNNReal_zero f
    (fun i ↦ w.weights i)).symm

/-- Regard simplex coordinates as nonnegative weights on the same cell. -/
def toConeComplex : B.DualComplex → B.ConeComplex :=
  lift (fun c w ↦ Cone.mk c (fun i ↦ Real.toNNReal (w.weights i))) cone_mk_restrict

@[simp]
theorem toConeComplex_mk {n : ℕ} (c : B.cell n) (w : StdSimplex ℝ (Fin n)) :
    toConeComplex (mk c w) = Cone.mk c (fun i ↦ Real.toNNReal (w.weights i)) :=
  lift_mk _ cone_mk_restrict c w

@[fun_prop]
theorem continuous_toConeComplex : Continuous (toConeComplex (B := B)) :=
  continuous_lift _ cone_mk_restrict fun c ↦ (Cone.continuous_mk c).comp
    (continuous_pi fun i ↦ continuous_real_toNNReal.comp (StdSimplex.continuous_weights_apply ℝ i))

@[simp]
theorem totalWeight_toConeComplex (q : B.DualComplex) : q.toConeComplex.totalWeight = 1 := by
  refine induction (fun c w ↦ ?_) q
  apply NNReal.eq
  simp [Real.coe_toNNReal _ (w.nonneg _), w.total_of_fintype]

@[simp]
theorem map_toConeComplex {D : BranchComplex.{u}} (φ : B ⟶ D) (q : B.DualComplex) :
    Cone.map φ q.toConeComplex = (map φ q).toConeComplex := by
  refine induction (fun c w ↦ ?_) q
  simp

/-- Distinct points of the dual complex have distinct images in the cone complex. -/
theorem toConeComplex_injective : Function.Injective (toConeComplex (B := B)) := by
  intro x y h
  obtain ⟨_, c, w, hw, rfl⟩ := exists_mk_weights_ne_zero x
  obtain ⟨_, d, v, hv, rfl⟩ := exists_mk_weights_ne_zero y
  rw [toConeComplex_mk, toConeComplex_mk] at h
  obtain ⟨e, he, heq⟩ := (Cone.mk_eq_mk_iff_of_ne_zero
    (fun i ↦ (Real.toNNReal_pos.mpr (lt_of_le_of_ne (w.nonneg i) (hw i).symm)).ne')
    (fun j ↦ (Real.toNNReal_pos.mpr (lt_of_le_of_ne (v.nonneg j) (hv j).symm)).ne')).mp h
  refine (mk_eq_mk_iff_of_weights_ne_zero c w hw d v hv).mpr ⟨e, he.symm, ?_⟩
  exact (StdSimplex.map_equiv_eq_iff e w v).mpr fun i ↦
    (Real.toNNReal_eq_toNNReal_iff (v.nonneg _) (w.nonneg _)).mp (heq i).symm

@[simp]
theorem toConeComplex_inj {x y : B.DualComplex} :
    x.toConeComplex = y.toConeComplex ↔ x = y :=
  toConeComplex_injective.eq_iff

end DualComplex

namespace Cone

open DualComplex

private theorem totalWeight_smul_toConeComplex (r : ℝ≥0) (q : B.DualComplex) :
    totalWeight (r • q.toConeComplex) = r := by
  rw [totalWeight_smul, totalWeight_toConeComplex, smul_eq_mul, mul_one]

/-- Every point of nonzero weight has a radial representation. -/
theorem exists_smul_toConeComplex {x : B.ConeComplex} (hx : x.totalWeight ≠ 0) :
    ∃ q : B.DualComplex, x.totalWeight • q.toConeComplex = x := by
  revert hx
  refine Cone.induction (fun {n} c w h ↦ ?_) x
  cases n with
  | zero => simp [totalWeight_mk] at h
  | succ n =>
    obtain ⟨⟨v, r⟩, rfl⟩ :=
      (StdSimplex.isQuotientMap_mul_toNNReal_weights (ι := Fin (n + 1))).surjective w
    have he : r • (DualComplex.mk c v).toConeComplex =
        Cone.mk c (fun i ↦ r * Real.toNNReal (v.weights i)) := by
      simp only [toConeComplex_mk, smul_mk, Pi.smul_def, smul_eq_mul]
    refine ⟨DualComplex.mk c v, ?_⟩
    rw [← he, totalWeight_smul_toConeComplex]

/-- The nonzero radial coordinate and the unit-weight point are uniquely determined. -/
theorem smul_toConeComplex_inj {x y : B.DualComplex} {r s : ℝ≥0} (hr : r ≠ 0) :
    r • x.toConeComplex = s • y.toConeComplex ↔ x = y ∧ r = s := by
  constructor
  · intro h
    have hrs : r = s := by simpa only [totalWeight_smul_toConeComplex] using congrArg totalWeight h
    subst s
    exact ⟨toConeComplex_injective (MulAction.injective₀ hr h), rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A set in the cone complex is open iff its preimage under `(q, r) ↦ r • q.toConeComplex`
on `DualComplex × ℝ≥0` is open. -/
theorem isOpen_iff_smul_toConeComplex {s : Set B.ConeComplex} :
    IsOpen s ↔ IsOpen ((fun p : B.DualComplex × ℝ≥0 ↦ p.2 • p.1.toConeComplex) ⁻¹' s) := by
  refine ⟨fun h ↦ h.preimage (continuous_snd.smul (continuous_toConeComplex.comp continuous_fst)),
    fun h ↦ isOpen_iff.mpr ?_⟩
  intro n c
  cases n with
  | zero => exact isOpen_discrete _
  | succ n =>
    rw [← (StdSimplex.isQuotientMap_mul_toNNReal_weights
      (ι := Fin (n + 1))).isCoinducing.isOpen_preimage]
    have hc := h.preimage ((DualComplex.continuous_mk c).prodMap (continuous_id' (X := ℝ≥0)))
    simpa only [Set.preimage_preimage, Function.comp_def, Prod.map_fst, Prod.map_snd,
      id_eq, toConeComplex_mk, smul_mk, Pi.smul_def, smul_eq_mul] using hc

/-- Positive dilations of the dual complex embed openly into the cone complex. -/
theorem isOpenEmbedding_smul_toConeComplex :
    IsOpenEmbedding (fun p : B.DualComplex × Set.Ioi (0 : ℝ≥0) ↦ p.2.val • p.1.toConeComplex) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_toConeComplex.comp continuous_fst)) ?_ ?_
  · rintro ⟨x, r⟩ ⟨y, s⟩ h
    obtain ⟨hxy, hrs⟩ := (smul_toConeComplex_inj (ne_of_gt r.property)).mp h
    exact Prod.ext hxy (Subtype.ext hrs)
  intro s hs
  rw [isOpen_iff_smul_toConeComplex]
  have ho : IsOpenEmbedding (Prod.map (id : B.DualComplex → B.DualComplex)
      (Subtype.val : Set.Ioi (0 : ℝ≥0) → ℝ≥0)) :=
    IsOpenEmbedding.id.prodMap (isOpen_Ioi.isOpenEmbedding_subtypeVal)
  convert ho.isOpenMap s hs using 1
  ext ⟨y, t⟩
  constructor
  · rintro ⟨⟨x, r⟩, hxr, h⟩
    obtain ⟨hxy, hrs⟩ := (smul_toConeComplex_inj (ne_of_gt r.property)).mp h
    exact ⟨(x, r), hxr, Prod.ext hxy hrs⟩
  · rintro ⟨⟨x, r⟩, hxr, he⟩
    exact ⟨(x, r), hxr, congrArg
      (fun p : B.DualComplex × ℝ≥0 ↦ p.2 • p.1.toConeComplex) he⟩

end Cone

open Cone

/-- Radial coordinates on the complement of the rank-zero cells. -/
def posHomeomorph (B : BranchComplex.{u}) :
    B.DualComplex × Set.Ioi (0 : ℝ≥0) ≃ₜ {x : B.ConeComplex // x.totalWeight ≠ 0} :=
  have he := isOpenEmbedding_smul_toConeComplex.isEmbedding.codRestrict
    {x : B.ConeComplex | x.totalWeight ≠ 0} (fun p ↦ by
      rw [Set.mem_ofPred_eq, totalWeight_smul_toConeComplex]
      exact ne_of_gt p.2.property)
  he.toHomeomorphOfSurjective fun x ↦ by
    obtain ⟨q, hq⟩ := exists_smul_toConeComplex x.property
    have hp : (0 : ℝ≥0) < x.val.totalWeight := pos_iff_ne_zero.mpr x.property
    exact ⟨(q, ⟨x.val.totalWeight, hp⟩), Subtype.ext hq⟩

@[simp]
theorem posHomeomorph_apply (p : B.DualComplex × Set.Ioi (0 : ℝ≥0)) :
    (posHomeomorph B p).val = p.2.val • p.1.toConeComplex := (rfl)

/-- The inverse radial homeomorphism recovers the simplex point and its positive radius. -/
@[simp]
theorem posHomeomorph_symm_smul_toConeComplex (q : B.DualComplex) {r : ℝ≥0}
    (h : (r • q.toConeComplex).totalWeight ≠ 0) :
    (posHomeomorph B).symm ⟨r • q.toConeComplex, h⟩ =
      (q, ⟨r, Set.mem_Ioi.mpr (pos_iff_ne_zero.mpr
        (by simpa only [totalWeight_smul_toConeComplex] using h))⟩) := by
  apply (posHomeomorph B).symm_apply_eq.mpr
  apply Subtype.ext
  rw [posHomeomorph_apply]

/-- The inverse radial homeomorphism sends a unit-weight point to radius one. -/
@[simp]
theorem posHomeomorph_symm_toConeComplex (q : B.DualComplex) (h : q.toConeComplex.totalWeight ≠ 0) :
    (posHomeomorph B).symm ⟨q.toConeComplex, h⟩ = (q, ⟨1, Set.mem_Ioi.mpr one_pos⟩) := by
  simpa only [one_smul] using
    posHomeomorph_symm_smul_toConeComplex q (r := 1) (by simpa only [one_smul] using h)

/-- The radial coordinate recovers the sum of the weights. -/
@[simp]
theorem posHomeomorph_symm_snd (x : {x : B.ConeComplex // x.totalWeight ≠ 0}) :
    ((posHomeomorph B).symm x).2.val = x.val.totalWeight := by
  obtain ⟨p, rfl⟩ := (posHomeomorph B).surjective x
  rw [Homeomorph.symm_apply_apply, posHomeomorph_apply, totalWeight_smul_toConeComplex]

/-- The simplex coordinate divides the weights by their sum. -/
@[simp]
theorem toConeComplex_posHomeomorph_symm_fst
    (x : {x : B.ConeComplex // x.totalWeight ≠ 0}) :
    ((posHomeomorph B).symm x).1.toConeComplex = x.val.totalWeight⁻¹ • x.val := by
  obtain ⟨p, rfl⟩ := (posHomeomorph B).surjective x
  rw [Homeomorph.symm_apply_apply, posHomeomorph_apply, totalWeight_smul_toConeComplex,
    inv_smul_smul₀ (ne_of_gt (Set.mem_Ioi.mp p.2.property))]

namespace DualComplex

/-- The dual complex embeds in the cone complex at radius one. -/
theorem isEmbedding_toConeComplex : IsEmbedding (toConeComplex (B := B)) := by
  have he := (isOpenEmbedding_smul_toConeComplex (B := B)).isEmbedding.comp
    (isEmbedding_prodMkLeft (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ≥0)))
  simpa only [Function.comp_def, one_smul] using he

end DualComplex

open DualComplex (totalWeight_toConeComplex isEmbedding_toConeComplex)

/-- The dual complex identifies with the slice of total weight one. -/
def unitWeightHomeomorph (B : BranchComplex.{u}) :
    B.DualComplex ≃ₜ {x : B.ConeComplex // x.totalWeight = 1} :=
  have he := isEmbedding_toConeComplex.codRestrict
    {x : B.ConeComplex | x.totalWeight = 1} totalWeight_toConeComplex
  he.toHomeomorphOfSurjective fun x ↦ by
    obtain ⟨q, hq⟩ := exists_smul_toConeComplex (x.property.trans_ne one_ne_zero)
    rw [x.property, one_smul] at hq
    exact ⟨q, Subtype.ext hq⟩

@[simp]
theorem unitWeightHomeomorph_apply (q : B.DualComplex) :
    (unitWeightHomeomorph B q).val = q.toConeComplex := (rfl)

/-- The inverse unit-weight homeomorphism recovers a point of the dual complex. -/
@[simp]
theorem unitWeightHomeomorph_symm_toConeComplex (q : B.DualComplex)
    (h : q.toConeComplex.totalWeight = 1) :
    (unitWeightHomeomorph B).symm ⟨q.toConeComplex, h⟩ = q :=
  (unitWeightHomeomorph B).symm_apply_eq.mpr (Subtype.ext (unitWeightHomeomorph_apply q).symm)

@[simp]
theorem toConeComplex_unitWeightHomeomorph_symm
    (x : {x : B.ConeComplex // x.totalWeight = 1}) :
    ((unitWeightHomeomorph B).symm x).toConeComplex = x.val := by
  rw [← unitWeightHomeomorph_apply, Homeomorph.apply_symm_apply]

variable [Unique (B.cell 0)]

private def fromOpenCone : OpenCone B.DualComplex → B.ConeComplex :=
  OpenCone.lift (mk (n := 0) default Fin.elim0) (fun q r ↦ r • q.toConeComplex)
    (fun q ↦ Cone.zero_smul q.toConeComplex)

private theorem totalWeight_fromOpenCone (x : OpenCone B.DualComplex) :
    (fromOpenCone x).totalWeight = x.height := by
  refine OpenCone.induction ?_ (fun q r ↦ ?_) x
  · simp [fromOpenCone, totalWeight_mk]
  · simp [fromOpenCone]

private theorem fromOpenCone_bijective : Function.Bijective (fromOpenCone (B := B)) := by
  constructor
  · intro x y he
    have hh : x.height = y.height := by
      simpa only [totalWeight_fromOpenCone] using congrArg totalWeight he
    rcases OpenCone.eq_apex_or_exists_pos x with rfl | ⟨q, r, hr, rfl⟩
    · exact ((OpenCone.height_eq_zero_iff y).mp (hh.symm.trans OpenCone.height_apex)).symm
    rcases OpenCone.eq_apex_or_exists_pos y with rfl | ⟨p, t, _, rfl⟩
    · rw [OpenCone.height_mk, OpenCone.height_apex] at hh
      exact (hr.ne' hh).elim
    simp only [fromOpenCone, OpenCone.lift_mk] at he
    obtain ⟨rfl, rfl⟩ := (smul_toConeComplex_inj hr.ne').mp he
    rfl
  · intro x
    by_cases h : x.totalWeight = 0
    · exact ⟨OpenCone.apex _, (OpenCone.lift_apex ..).trans
        ((totalWeight_eq_zero_iff_eq_mk_default x).mp h).symm⟩
    obtain ⟨q, hq⟩ := exists_smul_toConeComplex h
    exact ⟨OpenCone.mk q x.totalWeight, (OpenCone.lift_mk ..).trans hq⟩

/-- When the rank-zero cell is unique, the cone complex is the open cone on the dual
complex, including when the latter is empty. -/
def coneHomeomorph (B : BranchComplex.{u}) [Unique (B.cell 0)] :
    OpenCone B.DualComplex ≃ₜ B.ConeComplex :=
  (Equiv.ofBijective fromOpenCone fromOpenCone_bijective).toHomeomorph fun s ↦ by
    rw [OpenCone.isOpen_iff, isOpen_iff_smul_toConeComplex]
    simp only [Set.preimage_preimage, Equiv.ofBijective_apply,
      fromOpenCone, OpenCone.lift_mk]

private theorem coneHomeomorph_eq_fromOpenCone (x : OpenCone B.DualComplex) :
    coneHomeomorph B x = fromOpenCone x := by
  simp only [coneHomeomorph, Equiv.toHomeomorph_apply, Equiv.ofBijective_apply]

@[simp]
theorem coneHomeomorph_mk (q : B.DualComplex) (r : ℝ≥0) :
    coneHomeomorph B (OpenCone.mk q r) = r • q.toConeComplex := by
  simp only [coneHomeomorph_eq_fromOpenCone, fromOpenCone, OpenCone.lift_mk]

@[simp]
theorem coneHomeomorph_apex :
    coneHomeomorph B (OpenCone.apex _) = mk (n := 0) default Fin.elim0 := by
  simp only [coneHomeomorph_eq_fromOpenCone, fromOpenCone, OpenCone.lift_apex]

@[simp]
theorem coneHomeomorph_symm_smul_toConeComplex (q : B.DualComplex) (r : ℝ≥0) :
    (coneHomeomorph B).symm (r • q.toConeComplex) = OpenCone.mk q r :=
  (coneHomeomorph B).symm_apply_eq.mpr (coneHomeomorph_mk q r).symm

/-- At unit weight the inverse radial identification has height one. -/
@[simp]
theorem coneHomeomorph_symm_toConeComplex (q : B.DualComplex) :
    (coneHomeomorph B).symm q.toConeComplex = OpenCone.mk q 1 := by
  simpa only [one_smul] using (coneHomeomorph_symm_smul_toConeComplex q 1)

@[simp]
theorem coneHomeomorph_symm_mk_default :
    (coneHomeomorph B).symm (mk (n := 0) default Fin.elim0) = OpenCone.apex _ :=
  (coneHomeomorph B).symm_apply_eq.mpr coneHomeomorph_apex.symm

/-- Radial coordinates intertwine the nonnegative scalar actions, including at the apex. -/
@[simp]
theorem coneHomeomorph_smul (a : ℝ≥0) (x : OpenCone B.DualComplex) :
    B.coneHomeomorph (a • x) = a • B.coneHomeomorph x := by
  refine OpenCone.induction ?_ (fun q r ↦ ?_) x
  · simp only [OpenCone.smul_apex, coneHomeomorph_apex, Cone.smul_mk, mk_rankZero_eq_mk_default]
  · rw [OpenCone.smul_mk, coneHomeomorph_mk, coneHomeomorph_mk, smul_smul]

@[simp]
theorem totalWeight_coneHomeomorph (x : OpenCone B.DualComplex) :
    (coneHomeomorph B x).totalWeight = x.height := by
  rw [coneHomeomorph_eq_fromOpenCone, totalWeight_fromOpenCone]

/-- The inverse radial identification sends total weight to cone height. -/
@[simp]
theorem height_coneHomeomorph_symm (x : B.ConeComplex) :
    ((coneHomeomorph B).symm x).height = x.totalWeight := by
  rw [← totalWeight_coneHomeomorph, Homeomorph.apply_symm_apply]

/-- The radial identification commutes with maps of branch complexes. -/
@[simp]
theorem map_coneHomeomorph {D : BranchComplex.{u}} [Unique (D.cell 0)] (φ : B ⟶ D)
    (x : OpenCone B.DualComplex) :
    map φ (coneHomeomorph B x) = coneHomeomorph D (OpenCone.map (DualComplex.map φ) x) := by
  refine OpenCone.induction ?_ (fun q r ↦ ?_) x
  · simp only [coneHomeomorph_apex, map_mk, OpenCone.map_apex, mk_rankZero_eq_mk_default]
  · rw [coneHomeomorph_mk, OpenCone.map_mk, coneHomeomorph_mk, Cone.map_smul,
      DualComplex.map_toConeComplex]

end TauCeti.BranchComplex
