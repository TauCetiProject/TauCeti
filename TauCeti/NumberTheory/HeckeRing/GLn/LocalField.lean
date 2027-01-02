/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.CoordinateBox
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.Ring.Card
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Iwahori
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# `GL_n` over the ring of integers of a nonarchimedean local field

Let `F` be a nonarchimedean local field with ring of integers `𝒪[F]`. This file records that
`GL_n(𝒪[F])`, as the subgroup `HeckeRing.GLn.integralGL 𝒪[F] F n` of `GL_n(F)`, is open and
compact. These are hypotheses on a level in the theory of smooth representations and their Hecke
algebras. The remaining ones need no further statement here. A compact group has invertible
pro-order in every `ℚ`-algebra (`TauCeti.hasUnitProOrder_of_algebra`). As `𝒪[F]` is a discrete
valuation ring with finite residue field, `GL_n(𝒪[F])` is commensurated by `GL_n(F)`
(`HeckeRing.GLn.instIsHeckeTripleTopIntegralGL`), and its Hecke algebra is commutative
(`Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer`).

The group `Z GL_n(𝒪[F])`, for the centre `Z` of `GL_n(F)`, is open, and compact modulo `Z`. The
Iwahori subgroup of `GL_n(F)`, the matrices in `GL_n(𝒪[F])` that are upper triangular modulo the
maximal ideal, is open and compact as well.

## Main results

* `HeckeRing.GLn.isOpen_integralGL_integer`: `GL_n(𝒪[F])` is open in `GL_n(F)`.
* `HeckeRing.GLn.isOpen_withCenter_integralGL_integer`: so is the subgroup which `GL_n(𝒪[F])`
  generates together with the centre.
* `HeckeRing.GLn.compactSpace_integralGL_integer`, `HeckeRing.GLn.isCompact_integralGL_integer`:
  `GL_n(𝒪[F])` is compact.
* `HeckeRing.GLn.isOpen_center_sup_integralGL_integer`,
  `HeckeRing.GLn.isCompact_image_center_sup_integralGL_integer`: `Z GL_n(𝒪[F])` is open, and compact
  modulo `Z`.
* `HeckeRing.GLn.normalizedValuation_det_eq_one_of_mem_integralGL`: the determinant of an element
  of `GL_n(𝒪[F])` has valuation zero.
* `HeckeRing.GLn.exists_forall_le_toAdd_normalizedValuation_of_row_mem`: a row of `diag(t) k`, for
  `k ∈ GL_n(𝒪[F])`, lies in a compact set only if the order of the entry of `t` is bounded below.
* `HeckeRing.GLn.smul_mem_valuationBox_iff`: `GL_n(𝒪[F])` preserves the boxes `(P ^ m)^n`, where
  `P ^ m = {a | valuation F a ≤ uniformizer F ^ m}`.
* `HeckeRing.GLn.exists_mem_integralGL_smul_eq_add_single_dotProduct`,
  `HeckeRing.GLn.exists_valuationBox_forall_exists_mem_smul_eq_add_single_dotProduct`: the matrix
  `1 + eᵢ ᵗc` is integral for `c ∈ (P ^ 1)^n`, and close to `1` for `c` small.
* `HeckeRing.GLn.isOpen_map_iwahori_integer`, `HeckeRing.GLn.isCompact_map_iwahori_integer`: the
  Iwahori subgroup of `GL_n(F)` is open and compact.
* `HeckeRing.GLn.isOpen_map_iwahoriOne_integer`,
  `HeckeRing.GLn.isCompact_map_iwahoriOne_integer`: so is the pro-`p` Iwahori subgroup.
* `HeckeRing.GLn.hasUnitProOrder_map_iwahoriOne_integer`: the pro-`p` Iwahori subgroup has
  invertible pro-order in `A` if the order of the residue field is a unit of `A`. By
  `TauCeti.HasUnitProOrder.map_iwahoriOne_integer` this also holds if the Iwahori subgroup has
  invertible pro-order.
* `TauCeti.HasUnitProOrder.map_iwahori_integer`,
  `TauCeti.HasUnitProOrder.isUnit_natCard_GL_residueField`: if `GL_n(𝒪[F])` has invertible pro-order
  in `A`, then so does the Iwahori subgroup, and the order of `GL_n` of the residue field is a unit
  of `A`.
* `TauCeti.HasUnitProOrder.isUnit_natCard_residueField_of_integralGL`,
  `TauCeti.HasUnitProOrder.isUnit_two_of_integralGL`: if `n` has at least two elements and
  `GL_n(𝒪[F])` has invertible pro-order in `A`, then the order of the residue field and `2` are
  units of `A`.
-/

public section

open Matrix TauCeti Topology ValuativeRel

universe u

namespace HeckeRing.GLn

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : Type u) [Fintype n] [DecidableEq n]

/-- `GL_n(𝒪[F])` is open in `GL_n(F)` for a nonarchimedean local field `F`. -/
theorem isOpen_integralGL_integer : IsOpen (integralGL 𝒪[F] F n : Set (GL n F)) :=
  isOpen_integralGL n (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal

/-- The subgroup of `GL_n(F)` generated by `GL_n(𝒪[F])` and the centre is open for a nonarchimedean
local field `F`. -/
theorem isOpen_withCenter_integralGL_integer :
    IsOpen ((integralGL 𝒪[F] F n).withCenter : Set (GL n F)) :=
  Subgroup.isOpen_mono (Subgroup.le_withCenter _) (isOpen_integralGL_integer F n)

/-- `GL_n(𝒪[F])` is compact for a nonarchimedean local field `F`. -/
instance compactSpace_integralGL_integer : CompactSpace (integralGL 𝒪[F] F n) :=
  compactSpace_integralGL n continuous_subtypeVal

/-- `GL_n(𝒪[F])` is a compact subset of `GL_n(F)`. -/
theorem isCompact_integralGL_integer : IsCompact (integralGL 𝒪[F] F n : Set (GL n F)) :=
  isCompact_iff_compactSpace.2 (compactSpace_integralGL_integer F n)

/-- The group `Z GL_n(𝒪[F])`, for the centre `Z` of `GL_n(F)`, is open in `GL_n(F)`. -/
theorem isOpen_center_sup_integralGL_integer :
    IsOpen ((Subgroup.center (GL n F) ⊔ integralGL 𝒪[F] F n : Subgroup (GL n F)) : Set (GL n F)) :=
  Subgroup.isOpen_mono le_sup_right (isOpen_integralGL_integer F n)

/-- The group `Z GL_n(𝒪[F])`, for the centre `Z` of `GL_n(F)`, is compact modulo `Z`. -/
theorem isCompact_image_center_sup_integralGL_integer :
    IsCompact ((↑) '' ((Subgroup.center (GL n F) ⊔ integralGL 𝒪[F] F n : Subgroup (GL n F)) :
      Set (GL n F)) : Set (GL n F ⧸ Subgroup.center (GL n F))) := by
  -- `Z GL_n(𝒪[F])` and `GL_n(𝒪[F])` have the same image modulo `Z`.
  simp only [← QuotientGroup.coe_mk', ← Subgroup.coe_map]
  rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq, Subgroup.coe_map,
    QuotientGroup.coe_mk']
  exact (isCompact_integralGL_integer F n).image QuotientGroup.continuous_mk

variable {F n} in
/-- The determinant of an element of `GL_n(𝒪[F])` has valuation zero. -/
theorem normalizedValuation_det_eq_one_of_mem_integralGL {k : GL n F}
    (hk : k ∈ integralGL 𝒪[F] F n) :
    normalizedValuation F (GeneralLinearGroup.det k) = 1 := by
  obtain ⟨k, rfl⟩ := hk
  rw [normalizedValuation_eq_one_iff, GeneralLinearGroup.map_det, Units.coe_map,
    MonoidHom.coe_ofClass]
  exact (Valuation.integer.integers (valuation F)).valuation_unit _

variable {F n} in
/-- Let `F` be a nonarchimedean local field, `i` an index and `E` a compact set of vectors. For
`k ∈ GL_n(𝒪[F])`, the row `i` of `diag(t) k` lies in `E` only if the order of `tᵢ` is bounded below
by a constant that does not depend on `t` and `k`. -/
theorem exists_forall_le_toAdd_normalizedValuation_of_row_mem (i : n) {E : Set (n → F)}
    (hE : IsCompact E) :
    ∃ c : ℤ, ∀ (t : n → Fˣ), ∀ k ∈ integralGL 𝒪[F] F n,
      ((GeneralLinearGroup.diagonal t * k : GL n F) : Matrix n n F).row i ∈ E →
        c ≤ (normalizedValuation F (t i)).toAdd := by
  -- The entry `tᵢ` is the coordinate `i` of `x k⁻¹`, for `x` the row `i` of `diag(t) k`.
  have hcont : Continuous fun p : (n → F) × GL n F ↦
      (p.1 ᵥ* ((p.2⁻¹ : GL n F) : Matrix n n F)) i :=
    (continuous_apply i).comp
      (continuous_fst.matrix_vecMul (Units.continuous_coe_inv.comp continuous_snd))
  obtain ⟨c, hc⟩ := ((hE.prod (isCompact_integralGL_integer F n)).image
    hcont).exists_subset_setOf_valuation_le_uniformizer_zpow
  refine ⟨c, fun t k hk hmem ↦
    (valuation_le_uniformizer_zpow_iff _ _).1 (hc ⟨(_, k), ⟨hmem, hk⟩, ?_⟩)⟩
  have h : ((GeneralLinearGroup.diagonal t * k : GL n F) : Matrix n n F).row i ᵥ*
      (k⁻¹ : GL n F) =
        ((GeneralLinearGroup.diagonal t * k * k⁻¹ : GL n F) : Matrix n n F).row i := by
    rw [Units.val_mul (_ * k), Matrix.row_mul_eq_vecMul_row]
  rw [mul_inv_cancel_right] at h
  exact (congr_fun h i).trans (by simp [GeneralLinearGroup.coe_diagonal_apply])

section CoordinateBox

variable {F n}

/-- The matrices in `GL_n(𝒪[F])` preserve the coordinate boxes. -/
theorem smul_mem_valuationBox_iff {k : GL n F} (hk : k ∈ integralGL 𝒪[F] F n) {m : ℤ} {x : n → F} :
    k • x ∈ valuationBox F n m ↔ x ∈ valuationBox F n m := by
  obtain ⟨k, rfl⟩ := hk
  simpa only [mem_valuationBox, Units.smul_def, smul_eq_mulVec] using
    (Valuation.integer.integers (valuation F)).forall_map_mulVec_le_iff k

omit [Fintype n] [DecidableEq n] in
private theorem valuation_apply_lt_one {c : n → F} (hc : c ∈ valuationBox F n 1) (j : n) :
    valuation F (c j) < 1 :=
  ((mem_valuationBox.1 hc j).trans_eq (zpow_one _)).trans_lt uniformizer_lt_one

omit [Fintype n] [DecidableEq n] in
private theorem one_add_apply_ne_zero {c : n → F} (hc : c ∈ valuationBox F n 1) (j : n) :
    1 + c j ≠ 0 := fun h ↦ by
  have hlt := valuation_apply_lt_one hc j
  rw [eq_neg_of_add_eq_zero_right h] at hlt
  simp at hlt

/-- The matrix `1 + eᵢ ᵗc` of the map `x ↦ x + (c ⬝ᵥ x) eᵢ`, for `c ∈ (P ^ 1)^n`. -/
private noncomputable def oneAddSingleGL (i : n) (c : valuationBox F n 1) : GL n F :=
  oneSubVecMulVecGL (-Units.mk0 _ (one_add_apply_ne_zero c.property i)) (Pi.single i 1) (-c.val)
    (by simp)

private theorem oneAddSingleGL_smul (i : n) (c : valuationBox F n 1) (x : n → F) :
    oneAddSingleGL i c • x = x + Pi.single (M := fun _ ↦ F) i (c.val ⬝ᵥ x) := by
  rw [Units.smul_def, oneAddSingleGL, coe_oneSubVecMulVecGL, smul_eq_mulVec,
    one_sub_vecMulVec_mulVec]
  simp [← Pi.single_smul]

private theorem oneAddSingleGL_mem_integralGL (i : n) (c : valuationBox F n 1) :
    oneAddSingleGL i c ∈ integralGL 𝒪[F] F n := by
  have hc (j : n) : valuation F (c.val j) < 1 := valuation_apply_lt_one c.property j
  let c₀ (j : n) : 𝒪[F] := ⟨c.val j, (Valuation.mem_integer_iff _ _).2 (hc j).le⟩
  refine mem_integralGL_iff.2 ⟨1 - vecMulVec (Pi.single i 1) (-c₀), ?_, ?_⟩
  · have hm : -c₀ i ∈ 𝓂[F] := neg_mem ((valuation F).mem_maximalIdeal_iff.2 (hc i))
    rw [det_one_sub_vecMulVec]
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).1 hm)
  · ext j k
    rw [oneAddSingleGL, coe_oneSubVecMulVecGL]
    rcases eq_or_ne j i with rfl | hj <;> rcases eq_or_ne j k with rfl | hk <;>
      simp [vecMulVec_apply, Algebra.algebraMap_ofSubring, c₀, *]

private theorem continuous_oneAddSingleGL (i : n) :
    Continuous (oneAddSingleGL i : valuationBox F n 1 → GL n F) := by
  have hi : Continuous fun c : valuationBox F n 1 ↦ c.val i :=
    (continuous_apply i).comp continuous_subtypeVal
  have hneg : Continuous fun c : valuationBox F n 1 ↦ -c.val := continuous_subtypeVal.neg
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [Function.comp_def, oneAddSingleGL, coe_oneSubVecMulVecGL]
    exact continuous_const.sub (continuous_const.matrix_vecMulVec hneg)
  · simp only [oneAddSingleGL, coe_oneSubVecMulVecGL_inv, inv_neg, Units.val_neg,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    exact continuous_const.sub (continuous_const.matrix_vecMulVec
      (((continuous_const.add hi).inv₀ fun c ↦ one_add_apply_ne_zero c.property i).neg.smul hneg))

/-- For `c ∈ (P ^ 1)^n` the map `x ↦ x + (c ⬝ᵥ x) eᵢ` is given by a matrix in `GL_n(𝒪[F])`. -/
theorem exists_mem_integralGL_smul_eq_add_single_dotProduct (i : n) {c : n → F}
    (hc : c ∈ valuationBox F n 1) :
    ∃ g ∈ integralGL 𝒪[F] F n, ∀ x, g • x = x + Pi.single (M := fun _ ↦ F) i (c ⬝ᵥ x) :=
  ⟨_, oneAddSingleGL_mem_integralGL i ⟨c, hc⟩, oneAddSingleGL_smul i ⟨c, hc⟩⟩

/-- The matrices of the maps `x ↦ x + (c ⬝ᵥ x) eᵢ` lie in a given neighbourhood of `1` in `GL_n(F)`
when `c` is small. -/
theorem exists_valuationBox_forall_exists_mem_smul_eq_add_single_dotProduct (i : n)
    {U : Set (GL n F)} (hU : U ∈ 𝓝 1) : ∃ r : ℤ, ∀ c ∈ valuationBox F n r, ∃ g ∈ U,
      ∀ x, g • x = x + Pi.single (M := fun _ ↦ F) i (c ⬝ᵥ x) := by
  have h0 : oneAddSingleGL i (0 : valuationBox F n 1) = 1 := Units.ext (by simp [oneAddSingleGL])
  have hU' : oneAddSingleGL i ⁻¹' U ∈ 𝓝 (0 : valuationBox F n 1) :=
    (continuous_oneAddSingleGL i).continuousAt.preimage_mem_nhds (by rwa [h0])
  obtain ⟨s, hs, hsU⟩ := (mem_nhds_subtype _ _ _).1 hU'
  obtain ⟨r, -, hr⟩ := (hasBasis_nhds_zero_valuationBox F n).mem_iff.1 hs
  exact ⟨max r 1, fun c hc ↦ ⟨_, hsU (a := ⟨c, valuationBox_anti (le_max_right r 1) hc⟩)
    (hr (valuationBox_anti (le_max_left r 1) hc)), oneAddSingleGL_smul i _⟩⟩

end CoordinateBox

section Iwahori

variable (m : Type*) [Fintype m] [LinearOrder m]

/-- The Iwahori subgroup of `GL_m(F)` is open for a nonarchimedean local field `F`. -/
theorem isOpen_map_iwahori_integer :
    IsOpen ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- For the uniform structure of `F` as a topological group, `Valued.v` is by definition the
  -- canonical valuation of `F`, and its valuation subring has the elements of `𝒪[F]`.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  exact isOpen_map_iwahori (K := F) (m := m)

/-- The Iwahori subgroup of `GL_m(F)` is compact for a nonarchimedean local field `F`. -/
theorem isCompact_map_iwahori_integer :
    IsCompact ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- See `HeckeRing.GLn.isOpen_map_iwahori_integer` for the uniform structure.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  have : CompactSpace (Valued.v (R := F)).valuationSubring :=
    inferInstanceAs (CompactSpace 𝒪[F])
  exact isCompact_map_iwahori (K := F) (m := m)

/-- The Iwahori subgroup of `GL_m(F)` is a compact space for a nonarchimedean local field `F`. -/
instance compactSpace_map_iwahori_integer :
    CompactSpace ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) :=
  isCompact_iff_compactSpace.1 (isCompact_map_iwahori_integer F m)

variable {F m} in
/-- If `GL_m(𝒪[F])` has invertible pro-order in `A`, then so does the Iwahori subgroup of
`GL_m(F)`. -/
theorem _root_.TauCeti.HasUnitProOrder.map_iwahori_integer {A : Type*} [Semiring A]
    (hA : HasUnitProOrder A (integralGL 𝒪[F] F m)) :
    HasUnitProOrder A ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) :=
  hA.of_le_of_isOpen_subgroupOf (Subgroup.map_le_range _ _)
    ((isOpen_map_iwahori_integer F m).preimage continuous_subtypeVal)

/-- The pro-`p` Iwahori subgroup of `GL_m(F)` is open for a nonarchimedean local field `F`. -/
theorem isOpen_map_iwahoriOne_integer :
    IsOpen ((iwahoriOne m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- See `HeckeRing.GLn.isOpen_map_iwahori_integer` for the uniform structure.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  exact isOpen_map_iwahoriOne (K := F) (m := m)

/-- The pro-`p` Iwahori subgroup of `GL_m(F)` is compact for a nonarchimedean local field `F`. -/
theorem isCompact_map_iwahoriOne_integer :
    IsCompact ((iwahoriOne m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- See `HeckeRing.GLn.isOpen_map_iwahori_integer` for the uniform structure.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  have : CompactSpace (Valued.v (R := F)).valuationSubring :=
    inferInstanceAs (CompactSpace 𝒪[F])
  exact isCompact_map_iwahoriOne (K := F) (m := m)

/-- The pro-`p` Iwahori subgroup of `GL_m(F)` is a compact space for a nonarchimedean local field
`F`. -/
instance compactSpace_map_iwahoriOne_integer :
    CompactSpace ((iwahoriOne m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) :=
  isCompact_iff_compactSpace.1 (isCompact_map_iwahoriOne_integer F m)

variable {F m} in
/-- If the order of the residue field of `F` is a unit in `A`, or equivalently if the residue
characteristic `p` is, then the pro-`p` Iwahori subgroup of `GL_m(F)` has invertible pro-order in
`A`. The Iwahori subgroup itself need not have invertible pro-order. -/
theorem hasUnitProOrder_map_iwahoriOne_integer {A : Type*} [Semiring A]
    (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    HasUnitProOrder A ((iwahoriOne m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) := by
  have : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.char_is_prime 𝓀[F] _⟩
  let φ := GeneralLinearGroup.map (n := m) (algebraMap 𝒪[F] F)
  have hφ : Continuous φ := Continuous.generalLinearGroup_map continuous_subtypeVal
  have hp : IsProP (ringChar 𝓀[F]) ((iwahoriOne m 𝒪[F]).map φ) :=
    (isProP_iwahoriOne (isAdic_maximalIdeal F) _).of_surjective (φ.subgroupMap _)
      ((hφ.comp continuous_subtypeVal).subtype_mk _) (φ.subgroupMap_surjective _)
  exact hp.hasUnitProOrder (hq.natCast_of_dvd (ringChar_dvd_natCard _))

variable {F m} in
/-- If the Iwahori subgroup of `GL_m(F)` has invertible pro-order in `A`, then so does the pro-`p`
Iwahori subgroup. -/
theorem _root_.TauCeti.HasUnitProOrder.map_iwahoriOne_integer {A : Type*} [Semiring A]
    (hA : HasUnitProOrder A ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)))) :
    HasUnitProOrder A ((iwahoriOne m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) :=
  hA.of_le_of_isOpen_subgroupOf (Subgroup.map_mono iwahoriOne_le_iwahori)
    ((isOpen_map_iwahoriOne_integer F m).preimage continuous_subtypeVal)

end Iwahori

variable {F n} in
/-- If `GL_n(𝒪[F])` has invertible pro-order in `A`, then the order of its quotient `GL_n(𝓀[F])`,
for the residue field `𝓀[F]`, is a unit of `A`. -/
theorem _root_.TauCeti.HasUnitProOrder.isUnit_natCard_GL_residueField {A : Type*} [Semiring A]
    (hA : HasUnitProOrder A (integralGL 𝒪[F] F n)) : IsUnit (Nat.card (GL n 𝓀[F]) : A) := by
  let N := (GeneralLinearGroup.map (n := n) (IsLocalRing.residue 𝒪[F])).ker
  let φ := GeneralLinearGroup.map (n := n) (algebraMap 𝒪[F] F)
  have hN : IsOpen (N.map φ : Set (GL n F)) := by
    -- See `HeckeRing.GLn.isOpen_map_iwahori_integer` for the uniform structure.
    let := IsTopologicalAddGroup.rightUniformSpace F
    have := isUniformAddGroup_of_addCommGroup (G := F)
    exact isOpen_map_ker_residue (K := F) (m := n)
  have hcard : (N.map φ).relIndex (integralGL 𝒪[F] F n) = Nat.card (GL n 𝓀[F]) := by
    rw [integralGL, MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _
      (GeneralLinearGroup.map_injective (FaithfulSMul.algebraMap_injective 𝒪[F] F)),
      Subgroup.relIndex_top_right, Subgroup.index_ker, MonoidHom.range_eq_top.2
        (GeneralLinearGroup.map_surjective _ IsLocalRing.residue_surjective), Subgroup.card_top]
  exact hcard ▸ hA.isUnit_index (H := (N.map φ).subgroupOf _) (hN.preimage continuous_subtypeVal)

section Nontrivial

variable {F n} [Nontrivial n] {A : Type*} [Semiring A]

/-- If `GL_n(𝒪[F])` has invertible pro-order in `A`, for an index type `n` with at least two
elements, then the order of the residue field is a unit of `A`. -/
theorem _root_.TauCeti.HasUnitProOrder.isUnit_natCard_residueField_of_integralGL
    (hA : HasUnitProOrder A (integralGL 𝒪[F] F n)) : IsUnit (Nat.card 𝓀[F] : A) := by
  -- The order of the residue field divides that of `GL_n(𝓀[F])`.
  refine hA.isUnit_natCard_GL_residueField.natCast_of_dvd ?_
  rw [natCard_GL]
  exact (dvd_pow_self _ (Nat.choose_pos Fintype.one_lt_card).ne').mul_right _

/-- If `GL_n(𝒪[F])` has invertible pro-order in `A`, for an index type `n` with at least two
elements, then `2` is a unit of `A`. -/
theorem _root_.TauCeti.HasUnitProOrder.isUnit_two_of_integralGL
    (hA : HasUnitProOrder A (integralGL 𝒪[F] F n)) : IsUnit (2 : A) := by
  -- For the order `q` of the residue field, both `q` and `q - 1` divide the order of `GL_n(𝓀[F])`.
  refine Nat.cast_ofNat (R := A) (n := 2) ▸ ?_
  rcases Nat.even_or_odd (Nat.card 𝓀[F]) with h | h
  · exact hA.isUnit_natCard_residueField_of_integralGL.natCast_of_dvd h.two_dvd
  · refine hA.isUnit_natCard_GL_residueField.natCast_of_dvd (dvd_trans ?_
      (natCard_pow_sub_one_dvd_natCard_GL 𝓀[F] le_rfl Fintype.card_pos))
    rw [pow_one]
    exact (Nat.Odd.sub_odd h odd_one).two_dvd

end Nontrivial

end HeckeRing.GLn
