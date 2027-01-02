/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Shift
public import TauCeti.Geometry.Hodge.Conjugation.DirectSum
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Algebra
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Bigrading
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz

/-!
# The Dolbeault algebra of a complex manifold

Let `J` be a smooth almost complex structure on `M` with `d = ∂ + ∂bar` on the complex-valued smooth
forms of all degrees. These forms, with the wedge product, complex conjugation of the values and the
operators `∂` and `∂bar`, are a real Dolbeault algebra in the sense of
`TauCeti.Hodge.DolbeaultAlgebra`, bigraded by the types `(p,q)`. The total differential of this
algebra is the exterior derivative, and its unit is the constant function `1`, which is real and
closed. Pullback along a smooth pseudoholomorphic map preserves all of this structure, and is
functorial.

The equation `d = ∂ + ∂bar` holds if `M` is finite-dimensional and the Nijenhuis tensor of `J`
vanishes
(`TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero`), and for
the almost complex structure of a complex manifold
(`TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold`). The
Dolbeault algebra of a complex manifold is the special case of the latter, for which the
pseudoholomorphic maps are the holomorphic ones.

The constructions of `TauCeti.Hodge.DolbeaultAlgebra`, such as the twisted real forms and the
Deligne complexes with their products, therefore apply to `M`. The differential of the Deligne
complex in the critical degree is `-2 ∂∂bar`.

## Main definitions

* `TauCeti.SmoothForm.conjugation`: complex conjugation of the values of the complex-valued smooth
  `k`-forms, as a conjugation of a complex vector space.
* `TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebra`: the Dolbeault algebra of an almost
  complex structure with `d = ∂ + ∂bar`.
* `TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebraOfComplexManifold`: the Dolbeault algebra
  of a complex manifold.
* `TauCeti.SmoothAlmostComplexStructure.mpullbackDolbeaultHom`: pullback along a pseudoholomorphic
  map, as a morphism of Dolbeault complexes.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebra_d_of`: the total differential is the
  exterior derivative.
* `TauCeti.SmoothAlmostComplexStructure.mem_totalPiece_typePiece_iff`: the sum of the types `(p,q)`
  with `p + q = k` is the space of `k`-forms.
* `TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebra_conj_one`,
  `TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebra_del_one`,
  `TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebra_delBar_one` and
  `TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebra_d_one`: the constant function `1` is real
  and killed by `∂`, `∂bar` and `d`.
* `TauCeti.SmoothAlmostComplexStructure.mpullbackDolbeaultHom_mul`,
  `TauCeti.SmoothAlmostComplexStructure.mpullbackDolbeaultHom_one`,
  `TauCeti.SmoothAlmostComplexStructure.mpullbackDolbeaultHom_id` and
  `TauCeti.SmoothAlmostComplexStructure.mpullbackDolbeaultHom_comp`: pseudoholomorphic pullback is
  multiplicative, unital and functorial.
* `TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebra_deligneDiff_of`: the differential of the
  Deligne complex in the critical degree.

## References

* J. I. Burgos Gil, *Arithmetic Chow rings and Deligne–Beilinson cohomology*, J. Algebraic Geom.
  6 (1997), 335–377.
* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), §5.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.3 and 2.6.
-/

public section

noncomputable section

open scoped ContDiff Manifold DirectSum TauCeti.ComplexManifold

namespace TauCeti

open Hodge

namespace SmoothForm

section Conjugation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

variable (I M) in
/-- Complex conjugation of the values of the complex-valued smooth `k`-forms. -/
def conjugation (k : ℕ) : Conjugation (SmoothForm I M ℂ k) where
  toEquiv := LinearEquiv.ofInvolutive
    { mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) with map_smul' := mapCoeff_conj_smul }
    mapCoeff_conj_mapCoeff_conj
  involutive := mapCoeff_conj_mapCoeff_conj

/-- The conjugation of smooth forms is complex conjugation of the coefficients. -/
@[simp]
theorem conjugation_toEquiv_apply {k : ℕ} (φ : SmoothForm I M ℂ k) :
    (conjugation I M k).toEquiv φ = mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ :=
  (rfl)

/-- Complex conjugation is multiplicative on the algebra of complex-valued smooth forms. -/
theorem directSum_conjugation_mul (x y : ⨁ k, SmoothForm I M ℂ k) :
    (Conjugation.directSum (conjugation I M)).toEquiv (x * y) =
      (Conjugation.directSum (conjugation I M)).toEquiv x *
        (Conjugation.directSum (conjugation I M)).toEquiv y := by
  simp only [Conjugation.directSum_toEquiv_eq_map]
  exact TauCeti.DirectSum.map_mul_of_forall_gMul _ (fun φ ψ ↦ by
    simpa only [gMul_mul, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
      conjugation_toEquiv_apply] using mapCoeff_conj_wedgeWith_mul φ ψ) x y

end Conjugation

end SmoothForm

namespace SmoothAlmostComplexStructure

open SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) {k : ℕ}

/-- The operator `∂` on the direct sum of the complex-valued smooth forms of all degrees. -/
private def totalDel : (⨁ k, SmoothForm I M ℂ k) →ₗ[ℂ] ⨁ k, SmoothForm I M ℂ k :=
  DirectSum.shiftLinearMap 1 fun _ ↦ J.del

/-- The operator `∂bar` on the direct sum of the complex-valued smooth forms of all degrees. -/
private def totalDelBar : (⨁ k, SmoothForm I M ℂ k) →ₗ[ℂ] ⨁ k, SmoothForm I M ℂ k :=
  DirectSum.shiftLinearMap 1 fun _ ↦ J.delBar

@[simp]
private theorem totalDel_of (φ : SmoothForm I M ℂ k) :
    J.totalDel (DirectSum.of _ k φ) = DirectSum.of _ (k + 1) (J.del φ) := by
  rw [← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ, totalDel, DirectSum.shiftLinearMap_lof]

@[simp]
private theorem totalDelBar_of (φ : SmoothForm I M ℂ k) :
    J.totalDelBar (DirectSum.of _ k φ) = DirectSum.of _ (k + 1) (J.delBar φ) := by
  rw [← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ, totalDelBar, DirectSum.shiftLinearMap_lof]

private theorem directSum_conjugation_mem {r s : ℤ} {x : ⨁ k, SmoothForm I M ℂ k}
    (hx : x ∈ J.typePiece (r, s)) :
    (Conjugation.directSum (conjugation I M)).toEquiv x ∈ J.typePiece (s, r) :=
  map_mem_of_mem_typePiece _ _ (fun i ↦ J.typePiece (i.2, i.1))
    (fun hφ ↦ by
      rw [Conjugation.directSum_toEquiv_of]
      exact (hφ.mapCoeff_of_map_smul_conj (by simp)).mem_typePiece) hx

private theorem totalDel_mem {r s : ℤ} {x : ⨁ k, SmoothForm I M ℂ k}
    (hx : x ∈ J.typePiece (r, s)) :
    J.totalDel x ∈ J.typePiece (r + 1, s) :=
  map_mem_of_mem_typePiece _ _ (fun i ↦ J.typePiece (i.1 + 1, i.2))
    (fun hφ ↦ by rw [totalDel_of]; exact_mod_cast hφ.del.mem_typePiece) hx

private theorem totalDelBar_mem {r s : ℤ} {x : ⨁ k, SmoothForm I M ℂ k}
    (hx : x ∈ J.typePiece (r, s)) :
    J.totalDelBar x ∈ J.typePiece (r, s + 1) :=
  map_mem_of_mem_typePiece _ _ (fun i ↦ J.typePiece (i.1, i.2 + 1))
    (fun hφ ↦ by rw [totalDelBar_of]; exact_mod_cast hφ.delBar.mem_typePiece) hx

private theorem directSum_conjugation_totalDel (x : ⨁ k, SmoothForm I M ℂ k) :
    (Conjugation.directSum (conjugation I M)).toEquiv (J.totalDel x) =
      J.totalDelBar ((Conjugation.directSum (conjugation I M)).toEquiv x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero]
  | of k φ =>
    rw [totalDel_of, Conjugation.directSum_toEquiv_of, Conjugation.directSum_toEquiv_of,
      totalDelBar_of]
    exact congrArg _ (mapCoeff_del_of_map_smul_conj J
      (L := (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (by simp) φ)
  | add x y hx hy => rw [LinearMap.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
      LinearMap.map_add, hx, hy]

/-- The graded Leibniz rule for the product with a form of degree `k`. -/
private theorem totalDel_of_mul (φ : SmoothForm I M ℂ k) (y : ⨁ k, SmoothForm I M ℂ k) :
    J.totalDel (DirectSum.of _ k φ * y) =
      J.totalDel (DirectSum.of _ k φ) * y +
        (-1 : ℝ) ^ k • (DirectSum.of _ k φ * J.totalDel y) := by
  induction y using DirectSum.induction_on with
  | zero => rw [mul_zero, LinearMap.map_zero, mul_zero, mul_zero, smul_zero, add_zero]
  | of l ψ =>
    rw [totalDel_of, totalDel_of, of_mul_of, of_mul_of, of_mul_of, totalDel_of,
      del_wedgeWith _ (by simp [mul_assoc]) (by simp [mul_left_comm]), map_add,
      DirectSum.of_smul, TauCeti.DirectSum.of_cast, TauCeti.DirectSum.of_cast]
  | add y z hy hz =>
    rw [mul_add, LinearMap.map_add, hy, hz, LinearMap.map_add, mul_add, mul_add, smul_add]
    exact add_add_add_comm _ _ _ _

private theorem totalDel_mul {r s : ℤ} {x : ⨁ k, SmoothForm I M ℂ k}
    (hx : x ∈ J.typePiece (r, s)) (y : ⨁ k, SmoothForm I M ℂ k) :
    J.totalDel (x * y) = J.totalDel x * y + (r + s).negOnePow • (x * J.totalDel y) := by
  rcases J.mem_typePiece_iff.1 hx with rfl | ⟨p, q, k, φ, hφ, h, rfl⟩
  · rw [zero_mul, LinearMap.map_zero, zero_mul, zero_mul, smul_zero, add_zero]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [totalDel_of_mul, ← Nat.cast_add, hφ.add_eq, negOnePow_smul_eq_negOnePowCast_smul (R := ℝ),
      negOnePowCast_eq_intCast, Int.cast_negOnePow_natCast]

private theorem mul_comm_of_mem_typePiece {i j : ℤ × ℤ} {x y : ⨁ k, SmoothForm I M ℂ k}
    (hx : x ∈ J.typePiece i) (hy : y ∈ J.typePiece j) :
    y * x = ((i.1 + i.2) * (j.1 + j.2)).negOnePow • (x * y) := by
  rcases J.mem_typePiece_iff.1 hx with rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩
  · rw [mul_zero, zero_mul, smul_zero]
  rcases J.mem_typePiece_iff.1 hy with rfl | ⟨r, s, l, ψ, hψ, rfl, rfl⟩
  · rw [mul_zero, zero_mul, smul_zero]
  simp only [← Nat.cast_add, ← Nat.cast_mul, hφ.add_eq, hψ.add_eq]
  rw [negOnePow_smul_eq_negOnePowCast_smul (R := ℝ), negOnePowCast_eq_intCast,
    Int.cast_negOnePow_natCast, of_mul_of_comm, mul_comm l k]

/-- The sum of the types `(p,q)` with `p + q = k` is the space of `k`-forms. -/
theorem mem_totalPiece_typePiece_iff {x : ⨁ k, SmoothForm I M ℂ k} :
    x ∈ DolbeaultComplex.totalPiece J.typePiece k ↔
      ∃ φ : SmoothForm I M ℂ k, DirectSum.of _ k φ = x := by
  constructor
  · intro hx
    refine Submodule.iSup_induction _ (motive := fun x ↦ ∃ φ, DirectSum.of _ k φ = x)
      (DolbeaultComplex.mem_totalPiece.1 hx) ?_ ⟨0, map_zero _⟩ ?_
    · rintro ⟨i, hi : i.1 + i.2 = k⟩ y hy
      rcases J.mem_typePiece_iff.1 hy with rfl | ⟨p, q, l, φ, hφ, rfl, rfl⟩
      · exact ⟨0, map_zero _⟩
      · have hpq : (p + q : ℤ) = k := hi
        obtain rfl : l = k := by rw [← hφ.add_eq]; exact_mod_cast hpq
        exact ⟨φ, rfl⟩
    · rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
      exact ⟨φ + ψ, map_add _ _ _⟩
  · rintro ⟨φ, rfl⟩
    rw [← J.sum_typeProjection φ, map_sum]
    refine Submodule.sum_mem _ fun pq hpq ↦ ?_
    have h := DolbeaultComplex.mem_totalPiece_of_mem
      (J.of_typeProjection_mem_typePiece pq.1 pq.2 φ)
    rwa [← Nat.cast_add, Finset.mem_antidiagonal.1 hpq] at h

/-! ### The Dolbeault algebra when `d = ∂ + ∂bar` -/

section DelAddDelBar

variable {J}
  (hd : ∀ (k : ℕ) (φ : SmoothForm I M ℂ k), mextDerivₗ I k φ = J.del φ + J.delBar φ)

include hd in
private theorem totalDel_totalDel (x : ⨁ k, SmoothForm I M ℂ k) :
    J.totalDel (J.totalDel x) = 0 :=
  DirectSum.shiftLinearMap_shiftLinearMap_eq_zero 1 1 (fun k ↦
    del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar (hd k) (hd (k + 1))) x

include hd in
private theorem totalDelBar_totalDelBar (x : ⨁ k, SmoothForm I M ℂ k) :
    J.totalDelBar (J.totalDelBar x) = 0 :=
  DirectSum.shiftLinearMap_shiftLinearMap_eq_zero 1 1 (fun k ↦
    delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar (hd k) (hd (k + 1))) x

include hd in
private theorem totalDel_totalDelBar_add_totalDelBar_totalDel (x : ⨁ k, SmoothForm I M ℂ k) :
    J.totalDel (J.totalDelBar x) + J.totalDelBar (J.totalDel x) = 0 := by
  refine LinearMap.congr_fun
    (f := J.totalDel ∘ₗ J.totalDelBar + J.totalDelBar ∘ₗ J.totalDel) (g := 0)
    (DirectSum.linearMap_ext ℂ fun k ↦ LinearMap.ext fun φ ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.lof_eq_of, totalDel_of,
    totalDelBar_of, ← AddMonoidHom.map_add, AddMonoidHom.map_zero, LinearMap.zero_apply,
    del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar (hd k) (hd (k + 1))]

variable (J) in
/-- **The Dolbeault algebra of an integrable almost complex structure.** If `d = ∂ + ∂bar` for `J`,
the complex-valued smooth forms of all degrees on `M`, bigraded by type, with the wedge product,
complex conjugation of the values and the operators `∂` and `∂bar`, are a Dolbeault algebra. -/
def dolbeaultAlgebra : DolbeaultAlgebra J.typePiece where
  conj := .directSum (conjugation I M)
  conj_mem := J.directSum_conjugation_mem
  del := J.totalDel
  delBar := J.totalDelBar
  del_mem := J.totalDel_mem
  delBar_mem := J.totalDelBar_mem
  del_del := totalDel_totalDel hd
  delBar_delBar := totalDelBar_totalDelBar hd
  del_delBar_add_delBar_del := totalDel_totalDelBar_add_totalDelBar_totalDel hd
  conj_del := J.directSum_conjugation_totalDel
  conj_mul := directSum_conjugation_mul
  del_mul := J.totalDel_mul
  mul_comm_of_mem := J.mul_comm_of_mem_typePiece

/-- The conjugation of the Dolbeault algebra conjugates the values of each form. -/
@[simp]
theorem dolbeaultAlgebra_conj_of (φ : SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).conj.toEquiv (DirectSum.of _ k φ) =
      DirectSum.of _ k (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) :=
  Conjugation.directSum_toEquiv_of _ _ _

/-- The conjugation of the Dolbeault algebra acts on the component of each degree. -/
@[simp]
theorem dolbeaultAlgebra_conj_apply (x : ⨁ k, SmoothForm I M ℂ k) (k : ℕ) :
    (J.dolbeaultAlgebra hd).conj.toEquiv x k = mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (x k) :=
  Conjugation.directSum_toEquiv_apply _ x k

/-- The operator `∂` of the Dolbeault algebra is `∂` on the forms of each degree. -/
@[simp]
theorem dolbeaultAlgebra_del_of (φ : SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).del (DirectSum.of _ k φ) = DirectSum.of _ (k + 1) (J.del φ) :=
  J.totalDel_of φ

/-- The operator `∂bar` of the Dolbeault algebra is `∂bar` on the forms of each degree. -/
@[simp]
theorem dolbeaultAlgebra_delBar_of (φ : SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).delBar (DirectSum.of _ k φ) = DirectSum.of _ (k + 1) (J.delBar φ) :=
  J.totalDelBar_of φ

/-- The operator `∂` of the Dolbeault algebra has no component of degree `0`. -/
@[simp]
theorem dolbeaultAlgebra_del_apply_zero (x : ⨁ k, SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).del x 0 = 0 :=
  DirectSum.shiftLinearMap_apply_of_forall_ne 1 _ x Nat.succ_ne_zero

/-- The operator `∂bar` of the Dolbeault algebra has no component of degree `0`. -/
@[simp]
theorem dolbeaultAlgebra_delBar_apply_zero (x : ⨁ k, SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).delBar x 0 = 0 :=
  DirectSum.shiftLinearMap_apply_of_forall_ne 1 _ x Nat.succ_ne_zero

/-- The total differential of the Dolbeault algebra is the exterior derivative. -/
@[simp]
theorem dolbeaultAlgebra_d_of (φ : SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).d (DirectSum.of _ k φ) =
      DirectSum.of _ (k + 1) (mextDerivₗ I k φ) := by
  rw [DolbeaultComplex.d_apply, dolbeaultAlgebra_del_of, dolbeaultAlgebra_delBar_of, ← map_add, hd]

/-- The constant function `1` is real. -/
@[simp]
theorem dolbeaultAlgebra_conj_one : (J.dolbeaultAlgebra hd).conj.toEquiv 1 = 1 :=
  (J.dolbeaultAlgebra hd).conj_eq_of_mul_eq SetLike.GradedOne.one_mem one_mul

/-- The constant function `1` is killed by `∂`. -/
@[simp]
theorem dolbeaultAlgebra_del_one : (J.dolbeaultAlgebra hd).del 1 = 0 := by
  simpa using (J.dolbeaultAlgebra hd).del_mul (r := 0) (s := 0) SetLike.GradedOne.one_mem 1

/-- The constant function `1` is killed by `∂bar`. -/
@[simp]
theorem dolbeaultAlgebra_delBar_one : (J.dolbeaultAlgebra hd).delBar 1 = 0 := by
  simpa using (J.dolbeaultAlgebra hd).delBar_mul (r := 0) (s := 0) SetLike.GradedOne.one_mem 1

/-- The constant function `1` is closed. -/
@[simp]
theorem dolbeaultAlgebra_d_one : (J.dolbeaultAlgebra hd).d 1 = 0 :=
  (J.dolbeaultAlgebra hd).d_eq_zero_of_mul_eq SetLike.GradedOne.one_mem one_mul

/-- In the critical degree `n = 2p - 1`, the differential of the Deligne complex is `-2 ∂∂bar`.
For a function `f` and `p = 1` it is `-2 ∂∂bar f`. -/
theorem dolbeaultAlgebra_deligneDiff_of {p n : ℤ} (h : n + 1 = 2 * p)
    (φ : SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).deligneDiff p n (DirectSum.of _ k φ) =
      DirectSum.of _ (k + 1 + 1) (-(2 • J.del (J.delBar φ))) := by
  rw [DolbeaultComplex.deligneDiff_of_eq h, dolbeaultAlgebra_delBar_of, dolbeaultAlgebra_del_of,
    map_neg, map_nsmul]

end DelAddDelBar

/-- **The Dolbeault algebra of a complex manifold**, as the special case of
`TauCeti.SmoothAlmostComplexStructure.dolbeaultAlgebra` for multiplication by `i`. -/
abbrev dolbeaultAlgebraOfComplexManifold (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    DolbeaultAlgebra (ofComplexManifold E M).typePiece :=
  (ofComplexManifold E M).dolbeaultAlgebra fun _ ↦ mextDerivₗ_eq_del_add_delBar_ofComplexManifold

/-! ### Pullback along pseudoholomorphic maps -/

section Pullback

variable {J}
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {J' : SmoothAlmostComplexStructure I' M'}
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M'']
  {J'' : SmoothAlmostComplexStructure I'' M''}
  (hd : ∀ (k : ℕ) (φ : SmoothForm I M ℂ k), mextDerivₗ I k φ = J.del φ + J.delBar φ)
  (hd' : ∀ (k : ℕ) (φ : SmoothForm I' M' ℂ k), mextDerivₗ I' k φ = J'.del φ + J'.delBar φ)
  (hd'' : ∀ (k : ℕ) (φ : SmoothForm I'' M'' ℂ k), mextDerivₗ I'' k φ = J''.del φ + J''.delBar φ)

/-- **Pseudoholomorphic pullback.** Pullback of complex-valued smooth forms along a smooth
pseudoholomorphic map `f : M → M'`, as a morphism of Dolbeault complexes. For complex manifolds
this is pullback along a holomorphic map. -/
def mpullbackDolbeaultHom (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hJ : IsPseudoholomorphic J J' f) :
    DolbeaultComplex.Hom (J'.dolbeaultAlgebra hd').toDolbeaultComplex
      (J.dolbeaultAlgebra hd).toDolbeaultComplex where
  toLinearMap := (mpullbackAlgHom ℂ ℂ f hf).toLinearMap
  map_mem' hx := map_mem_of_mem_typePiece _ _ _ (fun hφ ↦ by
    rw [AlgHom.toLinearMap_apply, mpullbackAlgHom_of]
    exact (hφ.mpullback hf hJ).mem_typePiece) hx
  map_conj' x := DFinsupp.ext fun k ↦ by
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, mpullbackAlgHom_apply,
      dolbeaultAlgebra_conj_apply, dolbeaultAlgebra_conj_apply, mpullbackAlgHom_apply,
      SmoothForm.mpullback_mapCoeff]
  -- By definition, `∂` and `∂bar` of the Dolbeault algebra are the shifts along `del` and `delBar`.
  map_del' := mpullbackAlgHom_shiftLinearMap f hf 1 fun _ ↦ mpullback_del _ hf hJ
  map_delBar' := mpullbackAlgHom_shiftLinearMap f hf 1 fun _ ↦ mpullback_delBar _ hf hJ

variable {f : M → M'} (hf : ContMDiff I I' ∞ f) (hJ : IsPseudoholomorphic J J' f)

/-- The morphism of Dolbeault complexes induced by a pseudoholomorphic map is pullback of forms. -/
@[simp]
theorem mpullbackDolbeaultHom_apply (x : ⨁ k, SmoothForm I' M' ℂ k) :
    mpullbackDolbeaultHom hd hd' f hf hJ x = mpullbackAlgHom ℂ ℂ f hf x :=
  (rfl)

/-- Pseudoholomorphic pullback is multiplicative. It therefore induces ring homomorphisms on Deligne
cohomology, by `TauCeti.Hodge.DolbeaultComplex.Hom.deligneCohomologyNonUnitalRingHom`. -/
theorem mpullbackDolbeaultHom_mul (x y : ⨁ k, SmoothForm I' M' ℂ k) :
    mpullbackDolbeaultHom hd hd' f hf hJ (x * y) =
      mpullbackDolbeaultHom hd hd' f hf hJ x * mpullbackDolbeaultHom hd hd' f hf hJ y := by
  simp

/-- Pseudoholomorphic pullback preserves the constant function `1`. -/
theorem mpullbackDolbeaultHom_one : mpullbackDolbeaultHom hd hd' f hf hJ 1 = 1 := by
  simp

/-- Pullback along the identity is the identity. -/
@[simp]
theorem mpullbackDolbeaultHom_id :
    mpullbackDolbeaultHom hd hd id contMDiff_id (isPseudoholomorphic_id J) =
      DolbeaultComplex.Hom.id (J.dolbeaultAlgebra hd).toDolbeaultComplex :=
  DolbeaultComplex.Hom.ext fun x ↦ by simp

/-- Pullback along a composition of pseudoholomorphic maps is the composition of the pullbacks. -/
theorem mpullbackDolbeaultHom_comp {g : M' → M''} (hg : ContMDiff I' I'' ∞ g)
    (hJ' : IsPseudoholomorphic J' J'' g) :
    mpullbackDolbeaultHom hd hd'' (g ∘ f) (hg.comp hf) (hJ'.comp hJ) =
      (mpullbackDolbeaultHom hd hd' f hf hJ).comp (mpullbackDolbeaultHom hd' hd'' g hg hJ') :=
  DolbeaultComplex.Hom.ext fun x ↦ by simp [mpullbackAlgHom_comp f g hf hg]

end Pullback

end SmoothAlmostComplexStructure

end TauCeti
