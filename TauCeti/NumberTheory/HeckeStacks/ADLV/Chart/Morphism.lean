/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.CommAlgCat.Perfect.AffineLine
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Chart.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.LatticeStratification
import Mathlib.Algebra.Field.ULift
import TauCeti.NumberTheory.HeckeStacks.ADLV.Chart.Bijective
import TauCeti.NumberTheory.HeckeStacks.ADLV.StratumNonempty
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# The chart of a stratum of superbasic lattices as a morphism

Let `p` be a prime, let `m` be coprime to `h`, let `b` be the superbasic element of `GL_h` of slope
`m / h` over the Witt vectors (`TauCeti.ADLV.wittSuperbasicElement`), and let `σ` be a power of the
Witt vector Frobenius. Let `E = (A, φ)` be an extended semi-module for `μ` with set of chart indices
`V`. Over a field with a valuation, `TauCeti.ExtendedSemiModule.chartLattice` attaches to integral
coordinates indexed by `V` a lattice with set of leading indices `A`. This file constructs this
chart over rings `S` with `p = 0`, with coordinates in `S`, and for perfect `S` as a morphism
`TauCeti.ExtendedSemiModule.superbasicChart` from the perfect affine space `𝔸^V` to the Witt vector
affine Grassmannian. It takes values in the bounded locus `X_{≤μ}(b)`, and it restricts to a
monomorphism from an open subfunctor of `𝔸^V`, the preimage of `X_μ(b)`, to the stratum of `E` in
degree `0` (`TauCeti.ADLV.superbasicStratum`), which is bijective on points over perfect fields. For
cyclic `E` the open subfunctor is all of `𝔸^V`.

## The construction

The approximate solutions `TauCeti.ExtendedSemiModule.chartFamily` of the chart relations make sense
over the ring `W(S)[1/p]`, for the Teichmüller representatives of the coordinates, and commute with
base change in `S`. The matrix of their values on the residue basis of `A` has a determinant whose
valuation at each perfect field point of `S` is `0`, since `A` is normalized. So the determinant is
a unit (`TauCeti.WittVector.isUnit_of_forall_awayAddVal_eq`), and the columns of the matrix span a
lattice over `W(S)`.

At a perfect field point let `M` be this lattice and let `ν` be the relative position of `M` and
`bσ(M)`. The label of `M` for `ν` has the same semi-module as `E` and a function that is at least
`φ`. Counting the elements of `A` at which these functions are less than `n`, for all `n`, shows
that `ν` is majorized by `μ`. If `ν = μ`, then the functions agree.

## Main definitions

* `TauCeti.ExtendedSemiModule.wittChart`: the lattice over `W(S)` with given coordinates in `S`.
* `TauCeti.ExtendedSemiModule.superbasicChart`: the chart, as a map of functors.
* `TauCeti.ExtendedSemiModule.superbasicChartDomain`: the preimage of the stratum of `E`.
* `TauCeti.ExtendedSemiModule.superbasicStratumChart`: the chart, from its domain to the stratum.

## Main results

* `TauCeti.ExtendedSemiModule.toSubmodule_wittChart`: the lattice is the span over `W(S)` of the
  values of the approximate solution `TauCeti.ExtendedSemiModule.chartFamily` on the residue basis.
* `TauCeti.ExtendedSemiModule.awayNatCastBaseChange_wittChart`: the chart commutes with base change.
* `TauCeti.ExtendedSemiModule.coe_chartLattice_eq_wittChart`: comparison with
  `TauCeti.ExtendedSemiModule.chartLattice` over a perfect field.
* `TauCeti.ExtendedSemiModule.range_superbasicChart_le`: the chart takes values in `X_{≤μ}(b)`.
* `TauCeti.ExtendedSemiModule.mem_superbasicChartDomain_iff_mem_wittSphericalLocus`,
  `TauCeti.ExtendedSemiModule.exists_ideal_comp_mem_superbasicChartDomain_iff`: the domain is the
  preimage of `X_μ(b)`, and it is open.
* `TauCeti.ExtendedSemiModule.IsCyclic.superbasicChartDomain_eq_top`: for cyclic `E` the domain is
  the whole affine space.
* `TauCeti.ExtendedSemiModule.mono_superbasicStratumChart` and
  `TauCeti.ExtendedSemiModule.bijective_superbasicStratumChart_app`: the chart of the stratum is a
  monomorphism, and it is bijective on points over perfect fields.
* `TauCeti.ExtendedSemiModule.nonempty_superbasicChartDomain_obj`: the domain has a point over every
  perfect `k`-algebra.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Theorem 4.3.
* [Zhu17] X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), 403–492, §3.1.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.ExtendedSemiModule

open ADLV AffineGrassmannian ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

variable {m h : ℕ} [NeZero h] {μ : Fin h → ℕ} {E : ExtendedSemiModule m h μ}

/-! ### The chart over a ring -/

section Ring

variable {S T ι : Type*} [CommRing S] [CommRing T]

variable (p) in
/-- The Teichmüller representatives in `W(S)[1/p]` of a family of coordinates in `S`. -/
noncomputable def teichmullerCoordinates (t : ι → S) : ι → Localization.Away (p : 𝕎 S) :=
  fun i ↦ algebraMap (𝕎 S) _ (WittVector.teichmuller p (t i))

/-- The value of the family of Teichmüller representatives at an index. -/
@[simp]
theorem teichmullerCoordinates_apply (t : ι → S) (i : ι) :
    teichmullerCoordinates p t i = algebraMap (𝕎 S) _ (WittVector.teichmuller p (t i)) :=
  (rfl)

/-- Teichmüller representatives are compatible with ring maps `S → T`. -/
theorem awayNatCastMap_comp_teichmullerCoordinates (f : S →+* T) (t : ι → S) :
    Localization.awayNatCastMap p (WittVector.map f) ∘ teichmullerCoordinates p t =
      teichmullerCoordinates p (f ∘ t) := by
  ext i
  simp

variable (p) in
/-- The matrix over `W(S)[1/p]` whose columns are the vectors `F b`, for `b` in the residue basis of
`A`, of the approximate solution `F` of index `chartDepth` of the chart relations for `ϖ = p`, the
`r`-th power of the Frobenius, and the Teichmüller representatives of the coordinates `t`. -/
noncomputable def wittChartMatrix (hmh : m.Coprime h) (r : ℕ) (t : E.chartIndices → S) :
    Matrix (Fin h) (Fin h) (Localization.Away (p : 𝕎 S)) :=
  (Matrix.of fun i : Fin h ↦ chartFamily hmh
    (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r))
    (p : Localization.Away (p : 𝕎 S)) (teichmullerCoordinates p t) E.chartDepth
      (semiModuleCycle m h E.A i))ᵀ

variable (hmh : m.Coprime h) (r : ℕ)

/-- The columns of the matrix of the chart are the values of the approximate solution of the chart
relations on the cycle through the residue basis of `A`. -/
theorem col_wittChartMatrix (t : E.chartIndices → S) :
    (wittChartMatrix p hmh r t).col = fun j : Fin h ↦ chartFamily hmh
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r))
      (p : Localization.Away (p : 𝕎 S)) (teichmullerCoordinates p t) E.chartDepth
        (semiModuleCycle m h E.A j) :=
  (rfl)

/-- The entries of the matrix of the chart. -/
theorem wittChartMatrix_apply (t : E.chartIndices → S) (i j : Fin h) :
    wittChartMatrix p hmh r t i j = chartFamily hmh
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r))
      (p : Localization.Away (p : 𝕎 S)) (teichmullerCoordinates p t) E.chartDepth
        (semiModuleCycle m h E.A j) i :=
  (rfl)

/-- The matrix of the chart is compatible with ring maps `S → T`. -/
theorem map_wittChartMatrix (f : S →+* T) (t : E.chartIndices → S) :
    (wittChartMatrix p hmh r t).map (Localization.awayNatCastMap p (WittVector.map f)) =
      wittChartMatrix p hmh r (f ∘ t) := by
  have hσ : (Localization.awayNatCastMap p (WittVector.map f)).comp
        (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r)) =
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 T →+* 𝕎 T) ^ r)).comp
        (Localization.awayNatCastMap p (WittVector.map f)) := by
    rw [← Localization.awayNatCastMap_comp, ← Localization.awayNatCastMap_comp,
      WittVector.map_comp_frobenius_pow]
  have hp : IsUnit (p : Localization.Away (p : 𝕎 S)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 S)) (p : 𝕎 S)
  ext i j
  have := congrFun (comp_chartFamily hmh (x := teichmullerCoordinates p t) hσ hp E.chartDepth
    (semiModuleCycle m h E.A j)) i
  rw [map_natCast, awayNatCastMap_comp_teichmullerCoordinates, Function.comp_apply] at this
  rw [Matrix.map_apply, wittChartMatrix_apply, this, wittChartMatrix_apply]

end Ring

/-! ### The chart over a perfect field -/

section Field

variable {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

/-- Teichmüller representatives are integral. -/
theorem awayAddVal_teichmullerCoordinates_nonneg {ι : Type*} (t : ι → K) (i : ι) :
    0 ≤ WittVector.awayAddVal p K (teichmullerCoordinates p t i) :=
  WittVector.integers_awayAddVal.zero_le_map_algebraMap _

/-- Over a perfect field the determinant of the matrix of the chart has valuation `0`. -/
theorem awayAddVal_det_wittChartMatrix (hmh : m.Coprime h) (r : ℕ) (t : E.chartIndices → K) :
    WittVector.awayAddVal p K (wittChartMatrix p hmh r t).det = 0 := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  rw [wittChartMatrix, Matrix.det_transpose]
  exact (isChartFamily_chartFamily (WittVector.awayAddVal_awayNatCastMap _)
    WittVector.awayAddVal_natCast_p hmh
    (awayAddVal_teichmullerCoordinates_nonneg t) E.chartDepth).map_det_eq_zero
      (WittVector.awayAddVal_awayNatCastMap _) WittVector.awayAddVal_natCast_p hmh
      (awayAddVal_teichmullerCoordinates_nonneg t) le_rfl

end Field

/-! ### The chart -/

section Chart

variable {S : Type u} [CommRing S]

/-- Over a ring in which `p = 0`, the matrix of the chart is invertible. -/
theorem isUnit_det_wittChartMatrix (hmh : m.Coprime h) (r : ℕ) (hS : (p : S) = 0)
    (t : E.chartIndices → S) : IsUnit (wittChartMatrix p hmh r t).det :=
  -- The determinant has valuation `0` at all perfect field points.
  WittVector.isUnit_of_forall_awayAddVal_eq (n := 0) hS fun K _ _ _ φ ↦ by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_wittChartMatrix,
      awayAddVal_det_wittChartMatrix, WithTop.coe_zero]

variable [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))]

/-- **Viehmann's chart over a ring** `S` with `p = 0` for which `W(S)` embeds in `W(S)[1/p]`, for
instance a perfect one: the lattice over `W(S)` with coordinates `t`. It is spanned by the columns
of the matrix `TauCeti.ExtendedSemiModule.wittChartMatrix`. Over a perfect field it consists of the
vectors of `TauCeti.ExtendedSemiModule.chartLattice` for the Teichmüller representatives of `t`
(`TauCeti.ExtendedSemiModule.coe_chartLattice_eq_wittChart`). -/
noncomputable def wittChart (hmh : m.Coprime h) (r : ℕ) (hS : (p : S) = 0)
    (t : E.chartIndices → S) : ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin h → Localization.Away (p : 𝕎 S)) :=
  GeneralLinearGroup.mk'' (wittChartMatrix p hmh r t) (isUnit_det_wittChartMatrix hmh r hS t) •
    standard (𝕎 S) (Localization.Away (p : 𝕎 S)) (Fin h)

/-- The chart over `S` is the translate of the standard lattice by the matrix of the chart. -/
theorem wittChart_def (hmh : m.Coprime h) (r : ℕ) (hS : (p : S) = 0) (t : E.chartIndices → S) :
    wittChart hmh r hS t =
      GeneralLinearGroup.mk'' (wittChartMatrix p hmh r t) (isUnit_det_wittChartMatrix hmh r hS t) •
        standard (𝕎 S) (Localization.Away (p : 𝕎 S)) (Fin h) :=
  (rfl)

/-- The chart over `S` is spanned over `W(S)` by the values of the approximate solution of the chart
relations on the residue basis of `A`. -/
theorem toSubmodule_wittChart (hmh : m.Coprime h) (r : ℕ) (hS : (p : S) = 0)
    (t : E.chartIndices → S) :
    (wittChart hmh r hS t).toSubmodule = Submodule.span (𝕎 S) (chartFamily hmh
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r))
      (p : Localization.Away (p : 𝕎 S)) (teichmullerCoordinates p t) E.chartDepth ''
        residueBasis h E.A) := by
  rw [wittChart_def, GeneralLinearGroup.toSubmodule_smul_standard_eq_coefficientLattice,
    ← GeneralLinearGroup.span_range_col_eq_coefficientLattice,
    E.isNormalizedSemiModule.toIsSemiModule.image_residueBasis_eq_range hmh,
    GeneralLinearGroup.val_mk'', col_wittChartMatrix]

/-- The chart commutes with base change: the base change along `f : S → T` of the lattice with
coordinates `t` is the lattice with coordinates `f ∘ t`. -/
theorem awayNatCastBaseChange_wittChart {T : Type w} [CommRing T]
    [FaithfulSMul (WittVector p T) (Localization.Away (p : WittVector p T))]
    (hmh : m.Coprime h) (r : ℕ) (hS : (p : S) = 0) (hT : (p : T) = 0) (f : S →+* T)
    (t : E.chartIndices → S) :
    (wittChart hmh r hS t).awayNatCastBaseChange (WittVector.map f) =
      wittChart hmh r hT (f ∘ t) := by
  rw [wittChart_def, awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard, wittChart_def]
  congr 1
  ext i j
  simp [← map_wittChartMatrix hmh r f t]

end Chart

/-! ### Points over a perfect field -/

section Point

variable {K : Type u} [Field K] [CharP K p] [PerfectRing K p]

/-- Over a perfect field `K`, the lattice `TauCeti.ExtendedSemiModule.chartLattice` over the integer
subring of `W(K)[1/p]`, for the Teichmüller representatives of `t`, and the value at `t` of the
chart over `W(K)` have the same vectors. -/
theorem coe_chartLattice_eq_wittChart (hmh : m.Coprime h) (r : ℕ) (t : E.chartIndices → K) :
    letI := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
    (E.chartLattice (WittVector.awayAddVal p K)
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
      (p : Localization.Away (p : 𝕎 K)) (teichmullerCoordinates p t) :
        Set (Fin h → Localization.Away (p : 𝕎 K))) =
      wittChart hmh r (CharP.cast_eq_zero K p) t := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  rw [← (isChartFamily_chartFamily (WittVector.awayAddVal_awayNatCastMap _)
    WittVector.awayAddVal_natCast_p hmh (awayAddVal_teichmullerCoordinates_nonneg t)
      E.chartDepth).span_image_residueBasis_eq le_rfl
      (WittVector.awayAddVal_awayNatCastMap _) WittVector.awayAddVal_natCast_p hmh
      (awayAddVal_teichmullerCoordinates_nonneg t),
    E.isNormalizedSemiModule.toIsSemiModule.image_residueBasis_eq_range hmh, wittChart_def,
    GeneralLinearGroup.coe_smul_standard_eq_coefficientLattice_integer
      WittVector.integers_awayAddVal, ← GeneralLinearGroup.span_range_col_eq_coefficientLattice,
    GeneralLinearGroup.val_mk'', col_wittChartMatrix]

/-- A lattice in the image of the chart has label `E` in degree `0` exactly when it lies in
`X_μ(b)`. -/
theorem hasSuperbasicLabel_wittChart_iff (hmh : m.Coprime h) (r : ℕ)
    (t : E.chartIndices → K) :
    HasSuperbasicLabel r 0 E (wittChart hmh r (CharP.cast_eq_zero K p) t) ↔
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) (fun i ↦ (μ i : ℤ))
        (wittChart hmh r (CharP.cast_eq_zero K p) t)
        (wittFrobeniusTwist r (wittSuperbasicElement p h m K)
          (wittChart hmh r (CharP.cast_eq_zero K p) t)) := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  have hN := coe_chartLattice_eq_wittChart hmh r t
  have hσ := WittVector.awayAddVal_awayNatCastMap ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)
  have hx := awayAddVal_teichmullerCoordinates_nonneg t
  rw [← hasHodgeType_iff_hasRelativePosition hN, hasSuperbasicLabel_zero_iff hN]
  exact and_iff_left_of_imp fun hM ↦
    ⟨leadingIndices_chartLattice hσ WittVector.awayAddVal_natCast_p hmh hx,
      frobeniusDivisibility_chartLattice hσ WittVector.awayAddVal_natCast_p hmh hx hM⟩

/-- **The chart takes values in** `X_{≤μ}(b)`: the relative position of a chart lattice `M` and
`bσ(M)` is majorized by `μ`. -/
theorem hasRelativePositionLE_wittChart (hmh : m.Coprime h) (r : ℕ)
    (t : E.chartIndices → K) :
    HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) (fun i ↦ (μ i : ℤ))
      (wittChart hmh r (CharP.cast_eq_zero K p) t)
      (wittFrobeniusTwist r (wittSuperbasicElement p h m K)
        (wittChart hmh r (CharP.cast_eq_zero K p) t)) := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  have hN := coe_chartLattice_eq_wittChart hmh r t
  have hσ := WittVector.awayAddVal_awayNatCastMap ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)
  have hϖ := WittVector.awayAddVal_natCast_p (p := p) (k := K)
  have hx := awayAddVal_teichmullerCoordinates_nonneg t
  have hA := leadingIndices_chartLattice hσ hϖ hmh hx
  set M := wittChart hmh r (CharP.cast_eq_zero K p) t
  obtain ⟨ν, hν⟩ := exists_hasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
    M (wittFrobeniusTwist r (wittSuperbasicElement p h m K) M) (WittVector.irreducible p)
  -- The lattice is stable under `bσ`, so that the entries of `ν` are nonnegative.
  have hp := (WittVector.irreducible (k := K) p).not_isUnit
  lift ν to Fin h → ℕ using (hν.ge_iff_nonneg hp).mp fun z hz ↦ by
    rw [← SetLike.mem_coe, coe_wittFrobeniusTwist_wittSuperbasicElement, map_natCast, ← hN] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← SetLike.mem_coe, ← hN]
    exact superbasicFrobenius_mem_chartLattice hσ hϖ hmh hx hy
  -- Its label `E'` for `ν` has the same semi-module as `E`, and its function `φ_M` is at least that
  -- of `E`. This gives the majorization.
  obtain ⟨E', hE', -⟩ := existsUnique_hasSuperbasicLabel hν
  rw [hE'.isNormalizedSemiModule_leadingIndices_iff.mp
    (by rw [← hN, hA]; exact E.isNormalizedSemiModule)] at hE'
  obtain ⟨-, hA', hφ'⟩ := (hasSuperbasicLabel_zero_iff hN).mp hE'
  obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
  obtain ⟨seq', hseq'⟩ := E'.exists_isSequenceDecomposition
  rw [← hA', hA] at hseq'
  refine hasRelativePositionLE_iff.mpr ⟨_, hν, majorizes_natCast_iff_forall_sum_min_le.mpr
    ⟨?_, hseq.sum_min_le_sum_min hseq' fun a _ ↦ hφ' ▸
      φ_le_frobeniusDivisibility_chartLattice hσ hϖ hmh hx a⟩⟩
  -- Both types have sum `m`.
  have hsum {κ : Fin h → ℕ} (E₁ : ExtendedSemiModule m h κ) : ∑ i, κ i = m := by
    obtain ⟨g, -, hg, -⟩ := exists_mem_affineDeligneLusztigPoints_of_extendedSemiModule
      (ϖ := Units.mk0 _ (AddValuation.ne_zero_of_map_eq_one hϖ)) hσ hϖ hmh E₁
    exact sum_eq_of_mem_affineDeligneLusztigPoints hσ (by simp [hϖ]) hg
  exact (hsum E').trans (hsum E).symm

/-- **The chart is bijective on points over a perfect field** ([Vie06, Theorem 4.3], on points): it
is a bijection from the set of coordinates whose lattice has label `E` in degree `0` onto the set of
all lattices with this label. -/
theorem bijOn_wittChart (hmh : m.Coprime h) (r : ℕ) :
    Set.BijOn (wittChart (E := E) hmh r (CharP.cast_eq_zero K p))
      {t | HasSuperbasicLabel r 0 E (wittChart hmh r (CharP.cast_eq_zero K p) t)}
      {M | HasSuperbasicLabel r 0 E M} := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  have hbij := E.bijOn_chartLattice (WittVector.awayAddVal_awayNatCastMap
      ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)) WittVector.awayAddVal_natCast_p hmh
    (fun s : K ↦ WittVector.integers_awayAddVal.zero_le_map_algebraMap (WittVector.teichmuller p s))
    fun _ ↦ WittVector.existsUnique_awayAddVal_sub_teichmuller_pos
  -- `N t` is the chart lattice over the integer subring of `W(K)[1/p]`.
  set N := fun t : E.chartIndices → K ↦ E.chartLattice (WittVector.awayAddVal p K)
    (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r))
    (p : Localization.Away (p : 𝕎 K)) (teichmullerCoordinates p t)
  have hN (t : E.chartIndices → K) : (N t : Set (Fin h → Localization.Away (p : 𝕎 K))) =
      wittChart hmh r (CharP.cast_eq_zero K p) t :=
    coe_chartLattice_eq_wittChart hmh r t
  have hlabel {t : E.chartIndices → K}
      (ht : HasSuperbasicLabel r 0 E (wittChart hmh r (CharP.cast_eq_zero K p) t)) :=
    ((hasSuperbasicLabel_zero_iff (hN t)).mp ht).1
  refine ⟨fun _ ht ↦ ht, fun t ht t' ht' heq ↦ hbij.injOn (hlabel ht) (hlabel ht') ?_,
    fun M hM ↦ ?_⟩
  · exact SetLike.coe_injective ((hN t).trans ((congrArg _ heq).trans (hN t').symm))
  · obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) M
    have hg := (GeneralLinearGroup.coe_smul_standard_eq_coefficientLattice_integer
      WittVector.integers_awayAddVal g).symm
    obtain ⟨t, -, ht⟩ := hbij.surjOn ((hasSuperbasicLabel_zero_iff hg).mp hM)
    have hMt : wittChart hmh r (CharP.cast_eq_zero K p) t =
        g • standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin h) :=
      SetLike.coe_injective ((hN t).symm.trans ((congrArg _ ht).trans hg))
    exact ⟨t, (hMt ▸ hM : HasSuperbasicLabel r 0 E (wittChart hmh r _ t)), hMt⟩

/-- For a cyclic extended semi-module all lattices in the image of the chart have label `E`. -/
theorem IsCyclic.hasSuperbasicLabel_wittChart (hE : E.IsCyclic) (hmh : m.Coprime h) (r : ℕ)
    (t : E.chartIndices → K) :
    HasSuperbasicLabel r 0 E (wittChart hmh r (CharP.cast_eq_zero K p) t) := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  rw [hasSuperbasicLabel_wittChart_iff, ← hasHodgeType_iff_hasRelativePosition
    (coe_chartLattice_eq_wittChart hmh r t)]
  exact hE.hasHodgeType_chartLattice (WittVector.awayAddVal_awayNatCastMap _)
    WittVector.awayAddVal_natCast_p hmh (awayAddVal_teichmullerCoordinates_nonneg t)

/-- Over every perfect field some lattice in the image of the chart has label `E`. -/
theorem exists_hasSuperbasicLabel_wittChart (hmh : m.Coprime h) (r : ℕ) :
    ∃ t : E.chartIndices → K,
      HasSuperbasicLabel r 0 E (wittChart hmh r (CharP.cast_eq_zero K p) t) := by
  let := IsFractionRing.toField (𝕎 K) (K := Localization.Away (p : 𝕎 K))
  obtain ⟨t, ht⟩ := E.exists_hasHodgeType_chartLattice (WittVector.awayAddVal_awayNatCastMap
      ((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r)) WittVector.awayAddVal_natCast_p hmh
    fun _ hc ↦ (WittVector.existsUnique_awayAddVal_sub_teichmuller_pos hc).exists
  exact ⟨t, (hasSuperbasicLabel_wittChart_iff hmh r t).mpr
    ((hasHodgeType_iff_hasRelativePosition (coe_chartLattice_eq_wittChart hmh r t)).mp ht)⟩

end Point

/-! ### The chart as a morphism of functors -/

section Functor

variable {k : Type v} [CommRing k]
  {S T : (_root_.CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

variable (E k) in
/-- **Viehmann's chart as a morphism**: the map from the affine space with coordinates indexed by
the chart indices of `E` to the Witt vector affine Grassmannian, on perfect `k`-algebras, which
sends `t : E.chartIndices → S` to the lattice `TauCeti.ExtendedSemiModule.wittChart` over `W(S)`. -/
noncomputable def superbasicChart (hmh : m.Coprime h) (r : ℕ) :
    CommAlgCat.PerfectFpAlgCat.affineSpace.{w} p k E.chartIndices ⟶
      perfectAlgebraWittLatticeFunctor.{v, w} p h k where
  app S := ↾fun t ↦ wittChart (S := S.obj) hmh r S.property.natCast_eq_zero t
  naturality S T f := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      perfectAlgebraWittLatticeFunctor_map_apply]
    -- By definition of `affineSpace`, its map for `f` is `t ↦ f ∘ t`.
    exact (awayNatCastBaseChange_wittChart hmh r S.property.natCast_eq_zero
      T.property.natCast_eq_zero (f.hom.hom : S.obj →+* T.obj) t).symm

variable {hmh : m.Coprime h} {r : ℕ}

/-- The value of the chart at a perfect `k`-algebra `S`. -/
@[simp↓]
theorem superbasicChart_app_apply (t : E.chartIndices → S.obj) :
    (superbasicChart E k hmh r).app S t = wittChart hmh r S.property.natCast_eq_zero t :=
  (rfl)

/-- The lattices in the image of the chart lie in the bounded spherical locus `X_{≤μ}(b)`. -/
theorem wittChart_mem_wittBoundedSphericalLocus (t : E.chartIndices → S.obj) :
    wittChart hmh r S.property.natCast_eq_zero t ∈
      (wittBoundedSphericalLocus r (wittSuperbasicElement p h m k) (fun i ↦ (μ i : ℤ))).obj S := by
  rw [mem_wittBoundedSphericalLocus, wittMapGL_wittSuperbasicElement,
    hasWittRelativePositionLE_iff]
  intro K _ _ _ φ
  rw [awayNatCastBaseChange_wittFrobeniusTwist_wittSuperbasicElement,
    awayNatCastBaseChange_wittChart hmh r _ (CharP.cast_eq_zero K p)]
  exact hasRelativePositionLE_wittChart hmh r _

/-- The chart takes values in the bounded spherical locus `X_{≤μ}(b)`. -/
theorem range_superbasicChart_le : Subfunctor.range (superbasicChart.{v, w} (p := p) E k hmh r) ≤
    wittBoundedSphericalLocus r (wittSuperbasicElement p h m k) (fun i ↦ (μ i : ℤ)) := by
  rintro S _ ⟨(t : E.chartIndices → S.obj), rfl⟩
  rw [superbasicChart_app_apply]
  exact wittChart_mem_wittBoundedSphericalLocus t

variable (E k hmh r) in
/-- The domain of the chart: the subfunctor of the affine space of the coordinates whose lattice
lies in the stratum of `E` in degree `0`. It is open
(`TauCeti.ExtendedSemiModule.exists_ideal_comp_mem_superbasicChartDomain_iff`). -/
noncomputable def superbasicChartDomain :
    Subfunctor (CommAlgCat.PerfectFpAlgCat.affineSpace.{w} p k E.chartIndices) :=
  (superbasicStratum r 0 E k).preimage (superbasicChart E k hmh r)

/-- Coordinates lie in the domain of the chart exactly when their lattice lies in the stratum of
`E`. -/
@[simp↓]
theorem mem_superbasicChartDomain_iff {t : E.chartIndices → S.obj} :
    t ∈ (superbasicChartDomain E k hmh r).obj S ↔
      wittChart hmh r S.property.natCast_eq_zero t ∈ (superbasicStratum r 0 E k).obj S :=
  Set.mem_preimage.trans (by rw [superbasicChart_app_apply])

/-- Coordinates lie in the domain of the chart exactly when their lattice lies in `X_μ(b)`. -/
theorem mem_superbasicChartDomain_iff_mem_wittSphericalLocus
    {t : E.chartIndices → S.obj} : t ∈ (superbasicChartDomain E k hmh r).obj S ↔
      wittChart hmh r S.property.natCast_eq_zero t ∈
        (wittSphericalLocus r (wittSuperbasicElement p h m k) (fun i ↦ (μ i : ℤ))).obj S := by
  rw [mem_superbasicChartDomain_iff, mem_superbasicStratum, mem_wittSphericalLocus,
    wittMapGL_wittSuperbasicElement, hasWittRelativePosition_iff]
  refine forall₅_congr fun K _ _ _ φ ↦ ?_
  rw [awayNatCastBaseChange_wittFrobeniusTwist_wittSuperbasicElement,
    awayNatCastBaseChange_wittChart hmh r _ (CharP.cast_eq_zero K p),
    hasSuperbasicLabel_wittChart_iff]

/-- **The domain of the chart is open**: for coordinates `t` in `S` there is an ideal `J` of `S`
such that the image of `t` under `f : S → T` lies in the domain exactly when `J` generates the unit
ideal of `T`. -/
theorem exists_ideal_comp_mem_superbasicChartDomain_iff (t : E.chartIndices → S.obj) :
    ∃ J : Ideal S.obj, ∀ {T : (_root_.CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (f.hom.hom ∘ t : E.chartIndices → T.obj) ∈
        (superbasicChartDomain E k hmh r).obj T ↔ J.map (f.hom.hom : S.obj →+* T.obj) = ⊤ := by
  obtain ⟨J, hJ⟩ := exists_ideal_map_mem_wittSphericalLocus_iff r (wittSuperbasicElement p h m k)
    (fun i ↦ (μ i : ℤ)) (wittChart (S := S.obj) hmh r S.property.natCast_eq_zero t)
  refine ⟨J, fun {T} f ↦ ?_⟩
  have hf := (perfectAlgebraWittLatticeFunctor_map_apply f _).trans
    (awayNatCastBaseChange_wittChart hmh r S.property.natCast_eq_zero T.property.natCast_eq_zero
      (f.hom.hom : S.obj →+* T.obj) t)
  rw [mem_superbasicChartDomain_iff_mem_wittSphericalLocus]
  exact hf ▸ (hJ f).trans (and_iff_right (hf ▸ wittChart_mem_wittBoundedSphericalLocus _))

/-- For a cyclic extended semi-module the domain of the chart is the whole affine space. -/
theorem IsCyclic.superbasicChartDomain_eq_top (hE : E.IsCyclic) :
    superbasicChartDomain.{v, w} (p := p) E k hmh r = ⊤ := by
  ext S (t : E.chartIndices → S.obj)
  refine iff_of_true (mem_superbasicChartDomain_iff.mpr (mem_superbasicStratum.mpr
    fun K _ _ _ φ ↦ ?_)) trivial
  rw [awayNatCastBaseChange_wittChart hmh r _ (CharP.cast_eq_zero K p)]
  exact hE.hasSuperbasicLabel_wittChart hmh r _

variable (E k hmh r) in
/-- **The chart of the stratum**: the map from the domain of the chart to the stratum of `E` in
degree `0`. It is a monomorphism, and it is bijective on points over perfect fields
(`TauCeti.ExtendedSemiModule.bijective_superbasicStratumChart_app`). -/
noncomputable def superbasicStratumChart :
    (superbasicChartDomain.{v, w} (p := p) E k hmh r).toFunctor ⟶
      (superbasicStratum r 0 E k).toFunctor :=
  (superbasicStratum r 0 E k).fromPreimage (superbasicChart E k hmh r)

/-- The chart of the stratum is the restriction of the chart to its domain. -/
@[reassoc (attr := simp)]
theorem superbasicStratumChart_ι : superbasicStratumChart.{v, w} (p := p) E k hmh r ≫
    (superbasicStratum r 0 E k).ι =
      (superbasicChartDomain E k hmh r).ι ≫ superbasicChart E k hmh r :=
  Subfunctor.fromPreimage_ι _ _

/-- The value of the chart of the stratum at a perfect `k`-algebra `S`. -/
@[simp↓]
theorem coe_superbasicStratumChart_app_apply
    (t : (superbasicChartDomain E k hmh r).toFunctor.obj S) :
    ((superbasicStratumChart E k hmh r).app S t).val =
      wittChart hmh r S.property.natCast_eq_zero t.val :=
  (Subfunctor.coe_fromPreimage_app_apply _ _ _).trans (superbasicChart_app_apply _)

/-- **The chart of the stratum is a monomorphism.** -/
instance mono_superbasicStratumChart :
    Mono (superbasicStratumChart.{v, w} (p := p) E k hmh r) := by
  rw [NatTrans.mono_iff_mono_app]
  intro S
  rw [mono_iff_injective]
  rintro ⟨(t : E.chartIndices → S.obj), ht⟩ ⟨(t' : E.chartIndices → S.obj), ht'⟩ heq
  have heq : wittChart hmh r S.property.natCast_eq_zero t =
      wittChart hmh r S.property.natCast_eq_zero t' := by
    simpa only [coe_superbasicStratumChart_app_apply] using congrArg Subtype.val heq
  -- Coordinates in a perfect ring are determined by their images in perfect fields, where the chart
  -- is injective.
  refine Subtype.ext (funext fun i ↦ sub_eq_zero.mp
    (eq_zero_of_forall_map_perfectField_eq_zero p S.property.natCast_eq_zero fun K _ _ _ φ ↦ ?_))
  have hφ := mem_superbasicStratum.mp (mem_superbasicChartDomain_iff.mp ht) φ
  have hφ' := mem_superbasicStratum.mp (mem_superbasicChartDomain_iff.mp ht') φ
  rw [awayNatCastBaseChange_wittChart hmh r _ (CharP.cast_eq_zero K p)] at hφ hφ'
  have := congrArg (awayNatCastBaseChange (WittVector.map φ)) heq
  rw [awayNatCastBaseChange_wittChart hmh r _ (CharP.cast_eq_zero K p),
    awayNatCastBaseChange_wittChart hmh r _ (CharP.cast_eq_zero K p)] at this
  rw [map_sub, sub_eq_zero]
  exact congrFun ((bijOn_wittChart hmh r).injOn hφ hφ' this) i

/-- **The chart of the stratum is bijective on points over perfect fields.** -/
theorem bijective_superbasicStratumChart_app {K : Type w} [Field K] [Algebra k K]
    (hK : _root_.CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)) :
    Function.Bijective ((superbasicStratumChart E k hmh r).app ⟨CommAlgCat.of k K, hK⟩) := by
  have : PerfectRing K p := hK.perfectRing
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hK.natCast_eq_zero
  refine ⟨(mono_iff_injective _).mp inferInstance, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨t, -, rfl⟩ := (bijOn_wittChart hmh r).surjOn
    (mem_superbasicStratum_field_iff.mp hM)
  exact ⟨⟨t, mem_superbasicChartDomain_iff.mpr hM⟩,
    Subtype.ext (coe_superbasicStratumChart_app_apply _)⟩

variable (S) in
/-- The domain of the chart has a point over every perfect `k`-algebra. -/
theorem nonempty_superbasicChartDomain_obj :
    ((superbasicChartDomain E k hmh r).obj S).Nonempty := by
  -- The chart over `F = 𝔽_p` has a point with label `E`, and its image in `S` lies in the domain.
  obtain ⟨F, _, _, _, ⟨f⟩⟩ : ∃ (F : Type w) (_ : Field F) (_ : CharP F p) (_ : PerfectRing F p),
      Nonempty (F →+* S.obj) := by
    obtain ⟨q, _⟩ := CharP.exists S.obj
    have hq : q ∣ p := (CharP.cast_eq_zero_iff S.obj q p).mp S.property.natCast_eq_zero
    exact ⟨ULift (ZMod p), inferInstance, inferInstance, .ofFiniteOfIsReduced p _,
      ⟨(ZMod.castHom hq S.obj).comp ULift.ringEquiv.toRingHom⟩⟩
  have hF : _root_.CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of F F) :=
    _root_.CommAlgCat.isPerfectFpAlgebra_iff.mpr ⟨inferInstance, CharP.cast_eq_zero F p⟩
  obtain ⟨t, ht⟩ := exists_hasSuperbasicLabel_wittChart (E := E) (K := F) hmh r
  refine ⟨f ∘ t, mem_superbasicChartDomain_iff.mpr (mem_superbasicStratum.mpr fun K _ _ _ φ ↦ ?_)⟩
  have := mem_superbasicStratum.mp (mem_superbasicStratum_field_iff (hK := hF).mpr ht) (φ.comp f)
  rw [awayNatCastBaseChange_wittChart hmh r _ (CharP.cast_eq_zero K p)] at this ⊢
  exact this

end Functor

end TauCeti.ExtendedSemiModule
