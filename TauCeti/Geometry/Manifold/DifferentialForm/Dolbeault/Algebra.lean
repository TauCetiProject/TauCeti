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
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz

/-!
# The Dolbeault algebra of a complex manifold

Let `M` be a complex manifold. Its complex-valued smooth forms of all degrees, with the wedge
product, complex conjugation of the values and the operators `∂` and `∂bar`, are a real Dolbeault
algebra in the sense of `TauCeti.Hodge.DolbeaultAlgebra`, bigraded by the types `(p,q)`. The total
differential of this algebra is the exterior derivative, and its unit is the constant function `1`,
which is real and closed. Pullback along a holomorphic map preserves all of this structure, and is
functorial.

The constructions of `TauCeti.Hodge.DolbeaultAlgebra`, such as the twisted real forms and the
Deligne complexes with their products, therefore apply to `M`. The differential of the Deligne
complex in the critical degree is `-2 ∂∂bar`.

## Main definitions

* `TauCeti.SmoothForm.conjugation`: complex conjugation of the values of the complex-valued smooth
  `k`-forms, as a conjugation of a complex vector space.
* `TauCeti.SmoothForm.dolbeaultAlgebra`: the Dolbeault algebra of a complex manifold.
* `TauCeti.SmoothForm.mpullbackDolbeaultHom`: pullback along a holomorphic map, as a morphism of
  Dolbeault complexes.

## Main results

* `TauCeti.SmoothForm.dolbeaultAlgebra_d_of`: the total differential is the exterior derivative.
* `TauCeti.SmoothForm.mem_totalPiece_typePiece_iff`: the sum of the types `(p,q)` with `p + q = k`
  is the space of `k`-forms.
* `TauCeti.SmoothForm.dolbeaultAlgebra_conj_one` and `TauCeti.SmoothForm.dolbeaultAlgebra_d_one`:
  the constant function `1` is real and closed.
* `TauCeti.SmoothForm.mpullbackDolbeaultHom_mul`, `TauCeti.SmoothForm.mpullbackDolbeaultHom_one`,
  `TauCeti.SmoothForm.mpullbackDolbeaultHom_id` and
  `TauCeti.SmoothForm.mpullbackDolbeaultHom_comp`: holomorphic pullback is multiplicative, unital
  and functorial.
* `TauCeti.SmoothForm.dolbeaultAlgebra_deligneDiff_of`: the differential of the Deligne complex in
  the critical degree.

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

open Hodge SmoothAlmostComplexStructure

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
  exact TauCeti.DirectSum.map_mul_of_forall_gMul _ mapCoeff_conj_wedgeWith_mul x y

end Conjugation

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The operator `∂` on the direct sum of the complex-valued smooth forms of all degrees. -/
private def totalDel : (⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) →ₗ[ℂ] ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k :=
  DirectSum.shiftLinearMap 1 fun _ ↦ (ofComplexManifold E M).del

/-- The operator `∂bar` on the direct sum of the complex-valued smooth forms of all degrees. -/
private def totalDelBar : (⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) →ₗ[ℂ] ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k :=
  DirectSum.shiftLinearMap 1 fun _ ↦ (ofComplexManifold E M).delBar

variable {E M} {k : ℕ}

@[simp]
private theorem totalDel_of (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalDel E M (DirectSum.of _ k φ) = DirectSum.of _ (k + 1) ((ofComplexManifold E M).del φ) :=
  DirectSum.shiftLinearMap_lof _ _ _ _

@[simp]
private theorem totalDelBar_of (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalDelBar E M (DirectSum.of _ k φ) =
      DirectSum.of _ (k + 1) ((ofComplexManifold E M).delBar φ) :=
  DirectSum.shiftLinearMap_lof _ _ _ _

private theorem directSum_conjugation_mem {r s : ℤ} {x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hx : x ∈ (ofComplexManifold E M).typePiece (r, s)) :
    (Conjugation.directSum (conjugation 𝓘(ℝ, E) M)).toEquiv x ∈
      (ofComplexManifold E M).typePiece (s, r) := by
  rcases mem_typePiece_iff _ |>.1 hx with rfl | ⟨p, q, k, φ, hφ, h, rfl⟩
  · rw [LinearEquiv.map_zero]
    exact zero_mem _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Conjugation.directSum_toEquiv_of]
    exact (hφ.mapCoeff_of_map_smul_conj (by simp)).of_mem_typePiece

private theorem totalDel_mem {r s : ℤ} {x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hx : x ∈ (ofComplexManifold E M).typePiece (r, s)) :
    totalDel E M x ∈ (ofComplexManifold E M).typePiece (r + 1, s) := by
  rcases mem_typePiece_iff _ |>.1 hx with rfl | ⟨p, q, k, φ, hφ, h, rfl⟩
  · rw [LinearMap.map_zero]
    exact zero_mem _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [totalDel_of]
    exact_mod_cast hφ.del.of_mem_typePiece

private theorem totalDelBar_mem {r s : ℤ} {x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hx : x ∈ (ofComplexManifold E M).typePiece (r, s)) :
    totalDelBar E M x ∈ (ofComplexManifold E M).typePiece (r, s + 1) := by
  rcases mem_typePiece_iff _ |>.1 hx with rfl | ⟨p, q, k, φ, hφ, h, rfl⟩
  · rw [LinearMap.map_zero]
    exact zero_mem _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [totalDelBar_of]
    exact_mod_cast hφ.delBar.of_mem_typePiece

private theorem totalDel_totalDel (x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalDel E M (totalDel E M x) = 0 := by
  refine LinearMap.congr_fun (f := totalDel E M ∘ₗ totalDel E M) (g := 0)
    (DirectSum.linearMap_ext ℂ fun k ↦ LinearMap.ext fun φ ↦ ?_) x
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, totalDel_of, del_del_ofComplexManifold,
    AddMonoidHom.map_zero, LinearMap.zero_apply]

private theorem totalDelBar_totalDelBar (x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalDelBar E M (totalDelBar E M x) = 0 := by
  refine LinearMap.congr_fun (f := totalDelBar E M ∘ₗ totalDelBar E M) (g := 0)
    (DirectSum.linearMap_ext ℂ fun k ↦ LinearMap.ext fun φ ↦ ?_) x
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, totalDelBar_of,
    delBar_delBar_ofComplexManifold, AddMonoidHom.map_zero, LinearMap.zero_apply]

private theorem totalDel_totalDelBar_add_totalDelBar_totalDel
    (x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalDel E M (totalDelBar E M x) + totalDelBar E M (totalDel E M x) = 0 := by
  refine LinearMap.congr_fun
    (f := totalDel E M ∘ₗ totalDelBar E M + totalDelBar E M ∘ₗ totalDel E M) (g := 0)
    (DirectSum.linearMap_ext ℂ fun k ↦ LinearMap.ext fun φ ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.lof_eq_of, totalDel_of,
    totalDelBar_of, ← AddMonoidHom.map_add, del_delBar_add_delBar_del_ofComplexManifold,
    AddMonoidHom.map_zero, LinearMap.zero_apply]

private theorem directSum_conjugation_totalDel (x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (Conjugation.directSum (conjugation 𝓘(ℝ, E) M)).toEquiv (totalDel E M x) =
      totalDelBar E M ((Conjugation.directSum (conjugation 𝓘(ℝ, E) M)).toEquiv x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero]
  | of k φ =>
    rw [totalDel_of, Conjugation.directSum_toEquiv_of, Conjugation.directSum_toEquiv_of,
      totalDelBar_of]
    exact congrArg _ (mapCoeff_del_of_map_smul_conj (ofComplexManifold E M)
      (L := (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (by simp) φ)
  | add x y hx hy => rw [LinearMap.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
      LinearMap.map_add, hx, hy]

/-- The graded Leibniz rule for the product with a form of degree `k`. -/
private theorem totalDel_of_mul (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (y : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalDel E M (DirectSum.of _ k φ * y) =
      totalDel E M (DirectSum.of _ k φ) * y +
        (-1 : ℝ) ^ k • (DirectSum.of _ k φ * totalDel E M y) := by
  have hcast {a b : ℕ} (h : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a) :
      DirectSum.of (fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) b
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h η) =
          DirectSum.of _ a η :=
    DirectSum.of_eq_of_gradedMonoid_eq (gradedMonoid_mk_cast h η)
  induction y using DirectSum.induction_on with
  | zero => rw [mul_zero, LinearMap.map_zero, mul_zero, mul_zero, smul_zero, add_zero]
  | of l ψ =>
    rw [totalDel_of, totalDel_of, of_mul_of, of_mul_of, of_mul_of, totalDel_of,
      del_wedgeWith _ (by simp [mul_assoc]) (by simp [mul_left_comm]), map_add,
      DirectSum.of_smul, hcast, hcast]
  | add y z hy hz =>
    rw [mul_add, LinearMap.map_add, hy, hz, LinearMap.map_add, mul_add, mul_add, smul_add]
    exact add_add_add_comm _ _ _ _

/-- The sign `(-1) ^ k` acts in the same way as a unit of `ℤ` and as a real number. -/
private theorem negOnePow_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ) (v : V) :
    (k : ℤ).negOnePow • v = (-1 : ℝ) ^ k • v := by
  rw [Units.smul_def, Int.coe_negOnePow_natCast, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

private theorem totalDel_mul {r s : ℤ} {x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hx : x ∈ (ofComplexManifold E M).typePiece (r, s)) (y : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalDel E M (x * y) = totalDel E M x * y + (r + s).negOnePow • (x * totalDel E M y) := by
  rcases mem_typePiece_iff _ |>.1 hx with rfl | ⟨p, q, k, φ, hφ, h, rfl⟩
  · rw [zero_mul, LinearMap.map_zero, zero_mul, zero_mul, smul_zero, add_zero]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [totalDel_of_mul, ← Nat.cast_add, hφ.add_eq, negOnePow_smul]

private theorem mul_comm_of_mem_typePiece {i j : ℤ × ℤ} {x y : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hx : x ∈ (ofComplexManifold E M).typePiece i)
    (hy : y ∈ (ofComplexManifold E M).typePiece j) :
    y * x = ((i.1 + i.2) * (j.1 + j.2)).negOnePow • (x * y) := by
  rcases mem_typePiece_iff _ |>.1 hx with rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩
  · rw [mul_zero, zero_mul, smul_zero]
  rcases mem_typePiece_iff _ |>.1 hy with rfl | ⟨r, s, l, ψ, hψ, rfl, rfl⟩
  · rw [mul_zero, zero_mul, smul_zero]
  simp only [← Nat.cast_add, ← Nat.cast_mul, hφ.add_eq, hψ.add_eq, negOnePow_smul]
  rw [of_mul_of_comm, mul_comm l k]

variable (E M) in
/-- **The Dolbeault algebra of a complex manifold.** The complex-valued smooth forms of all degrees
on `M`, bigraded by type, with the wedge product, complex conjugation of the values and the
operators `∂` and `∂bar`. -/
def dolbeaultAlgebra : DolbeaultAlgebra (ofComplexManifold E M).typePiece where
  conj := .directSum (conjugation 𝓘(ℝ, E) M)
  conj_mem := directSum_conjugation_mem
  del := totalDel E M
  delBar := totalDelBar E M
  del_mem := totalDel_mem
  delBar_mem := totalDelBar_mem
  del_del := totalDel_totalDel
  delBar_delBar := totalDelBar_totalDelBar
  del_delBar_add_delBar_del := totalDel_totalDelBar_add_totalDelBar_totalDel
  conj_del := directSum_conjugation_totalDel
  conj_mul := directSum_conjugation_mul
  del_mul := totalDel_mul
  mul_comm_of_mem := mul_comm_of_mem_typePiece

/-- The conjugation of the Dolbeault algebra conjugates the values of each form. -/
@[simp]
theorem dolbeaultAlgebra_conj_of (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (dolbeaultAlgebra E M).conj.toEquiv (DirectSum.of _ k φ) =
      DirectSum.of _ k (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) :=
  Conjugation.directSum_toEquiv_of _ _ _

/-- The conjugation of the Dolbeault algebra acts on the component of each degree. -/
@[simp]
theorem dolbeaultAlgebra_conj_apply (x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) (k : ℕ) :
    (dolbeaultAlgebra E M).conj.toEquiv x k = mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (x k) :=
  Conjugation.directSum_toEquiv_apply _ x k

/-- The operator `∂` of the Dolbeault algebra is `∂` on the forms of each degree. -/
@[simp]
theorem dolbeaultAlgebra_del_of (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (dolbeaultAlgebra E M).del (DirectSum.of _ k φ) =
      DirectSum.of _ (k + 1) ((ofComplexManifold E M).del φ) :=
  totalDel_of φ

/-- The operator `∂bar` of the Dolbeault algebra is `∂bar` on the forms of each degree. -/
@[simp]
theorem dolbeaultAlgebra_delBar_of (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (dolbeaultAlgebra E M).delBar (DirectSum.of _ k φ) =
      DirectSum.of _ (k + 1) ((ofComplexManifold E M).delBar φ) :=
  totalDelBar_of φ

/-- The total differential of the Dolbeault algebra is the exterior derivative. -/
@[simp]
theorem dolbeaultAlgebra_d_of (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (dolbeaultAlgebra E M).d (DirectSum.of _ k φ) =
      DirectSum.of _ (k + 1) (mextDerivₗ 𝓘(ℝ, E) k φ) := by
  rw [DolbeaultComplex.d_apply, dolbeaultAlgebra_del_of, dolbeaultAlgebra_delBar_of, ← map_add,
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold]

/-- The constant function `1` is real. -/
@[simp]
theorem dolbeaultAlgebra_conj_one : (dolbeaultAlgebra E M).conj.toEquiv 1 = 1 :=
  (dolbeaultAlgebra E M).conj_eq_of_mul_eq SetLike.GradedOne.one_mem one_mul

/-- The constant function `1` is closed. -/
@[simp]
theorem dolbeaultAlgebra_d_one : (dolbeaultAlgebra E M).d 1 = 0 := by
  have h := (dolbeaultAlgebra E M).d_mul (r := 0) (s := 0) SetLike.GradedOne.one_mem 1
  rwa [mul_one, mul_one, one_mul, add_zero, Int.negOnePow_zero, one_smul, left_eq_add] at h

/-- The sum of the types `(p,q)` with `p + q = k` is the space of `k`-forms. -/
theorem mem_totalPiece_typePiece_iff {x : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k} :
    x ∈ DolbeaultComplex.totalPiece (ofComplexManifold E M).typePiece k ↔
      ∃ φ : SmoothForm 𝓘(ℝ, E) M ℂ k, DirectSum.of _ k φ = x := by
  constructor
  · intro hx
    refine Submodule.iSup_induction _ (motive := fun x ↦ ∃ φ, DirectSum.of _ k φ = x)
      (DolbeaultComplex.mem_totalPiece.1 hx) ?_ ⟨0, map_zero _⟩ ?_
    · rintro ⟨i, hi : i.1 + i.2 = k⟩ y hy
      rcases mem_typePiece_iff _ |>.1 hy with rfl | ⟨p, q, l, φ, hφ, rfl, rfl⟩
      · exact ⟨0, map_zero _⟩
      · have hpq : (p + q : ℤ) = k := hi
        obtain rfl : l = k := by rw [← hφ.add_eq]; exact_mod_cast hpq
        exact ⟨φ, rfl⟩
    · rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
      exact ⟨φ + ψ, map_add _ _ _⟩
  · rintro ⟨φ, rfl⟩
    rw [← (ofComplexManifold E M).sum_typeProjection φ, map_sum]
    refine Submodule.sum_mem _ fun pq hpq ↦ ?_
    have h := DolbeaultComplex.mem_totalPiece_of_mem
      ((ofComplexManifold E M).of_typeProjection_mem_typePiece pq.1 pq.2 φ)
    rwa [← Nat.cast_add, Finset.mem_antidiagonal.1 hpq] at h

/-- In the critical degree `n = 2p - 1`, the differential of the Deligne complex of a complex
manifold is `-2 ∂∂bar`. For a function `f` and `p = 1` it is `-2 ∂∂bar f`. -/
theorem dolbeaultAlgebra_deligneDiff_of {p n : ℤ} (h : n + 1 = 2 * p)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (dolbeaultAlgebra E M).deligneDiff p n (DirectSum.of _ k φ) =
      DirectSum.of _ (k + 1 + 1)
        (-(2 • (ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ))) := by
  rw [DolbeaultComplex.deligneDiff_of_eq h, dolbeaultAlgebra_delBar_of, dolbeaultAlgebra_del_of,
    map_neg, map_nsmul]

/-! ### Holomorphic pullback -/

section Pullback

variable {E' M' E'' M'' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M']
  [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M'] [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℂ, E'') ∞ M'']

/-- **Holomorphic pullback.** Pullback of complex-valued smooth forms along a holomorphic map
`f : M → M'`, as a morphism of Dolbeault complexes. -/
def mpullbackDolbeaultHom (f : M → M') (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) :
    DolbeaultComplex.Hom (dolbeaultAlgebra E' M').toDolbeaultComplex
      (dolbeaultAlgebra E M).toDolbeaultComplex where
  toLinearMap := (mpullbackAlgHom ℂ ℂ f hf).toLinearMap
  map_mem' {i x} hx := by
    rcases mem_typePiece_iff _ |>.1 hx with rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩
    · rw [LinearMap.map_zero]
      exact zero_mem _
    · rw [AlgHom.toLinearMap_apply, mpullbackAlgHom_of]
      exact (hφ.mpullback hf hJ).of_mem_typePiece
  map_conj' x := DFinsupp.ext fun k ↦ by
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, mpullbackAlgHom_apply,
      dolbeaultAlgebra_conj_apply, dolbeaultAlgebra_conj_apply, mpullbackAlgHom_apply,
      mpullback_mapCoeff]
  map_del' x := by
    refine LinearMap.congr_fun (f := (mpullbackAlgHom ℂ ℂ f hf).toLinearMap ∘ₗ totalDel E' M')
      (g := totalDel E M ∘ₗ (mpullbackAlgHom ℂ ℂ f hf).toLinearMap)
      (DirectSum.linearMap_ext ℂ fun k ↦ LinearMap.ext fun φ ↦ ?_) x
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, totalDel_of, AlgHom.toLinearMap_apply,
      mpullbackAlgHom_of]
    exact congrArg _ (mpullback_del _ hf hJ φ)
  map_delBar' x := by
    refine LinearMap.congr_fun (f := (mpullbackAlgHom ℂ ℂ f hf).toLinearMap ∘ₗ totalDelBar E' M')
      (g := totalDelBar E M ∘ₗ (mpullbackAlgHom ℂ ℂ f hf).toLinearMap)
      (DirectSum.linearMap_ext ℂ fun k ↦ LinearMap.ext fun φ ↦ ?_) x
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, totalDelBar_of,
      AlgHom.toLinearMap_apply, mpullbackAlgHom_of]
    exact congrArg _ (mpullback_delBar _ hf hJ φ)

variable {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
  (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)

/-- The morphism of Dolbeault complexes induced by a holomorphic map is pullback of forms. -/
@[simp]
theorem mpullbackDolbeaultHom_apply (x : ⨁ k, SmoothForm 𝓘(ℝ, E') M' ℂ k) :
    mpullbackDolbeaultHom f hf hJ x = mpullbackAlgHom ℂ ℂ f hf x :=
  (rfl)

/-- Holomorphic pullback is multiplicative. It therefore induces ring homomorphisms on Deligne
cohomology, by `TauCeti.Hodge.DolbeaultComplex.Hom.deligneCohomologyNonUnitalRingHom`. -/
theorem mpullbackDolbeaultHom_mul (x y : ⨁ k, SmoothForm 𝓘(ℝ, E') M' ℂ k) :
    mpullbackDolbeaultHom f hf hJ (x * y) =
      mpullbackDolbeaultHom f hf hJ x * mpullbackDolbeaultHom f hf hJ y := by
  simp

/-- Holomorphic pullback preserves the constant function `1`. -/
theorem mpullbackDolbeaultHom_one : mpullbackDolbeaultHom f hf hJ 1 = 1 := by
  simp

/-- Pullback along the identity is the identity. -/
@[simp]
theorem mpullbackDolbeaultHom_id :
    mpullbackDolbeaultHom id contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M)) =
      DolbeaultComplex.Hom.id (dolbeaultAlgebra E M).toDolbeaultComplex :=
  DolbeaultComplex.Hom.ext fun x ↦ by simp

/-- Pullback along a composition of holomorphic maps is the composition of the pullbacks. -/
theorem mpullbackDolbeaultHom_comp {g : M' → M''} (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g) :
    mpullbackDolbeaultHom (g ∘ f) (hg.comp hf) (hJ'.comp hJ) =
      (mpullbackDolbeaultHom f hf hJ).comp (mpullbackDolbeaultHom g hg hJ') :=
  DolbeaultComplex.Hom.ext fun x ↦ by simp [mpullbackAlgHom_comp f g hf hg]

end Pullback

end SmoothForm

end TauCeti
