/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Real special orthogonal matrices as Euclidean operators

Over `ℝ`, the topological group isomorphism `TauCeti.matrixUnitaryContinuousMulEquivEuclidean`
induced by `Matrix.toEuclideanCLM` restricts to determinant-one subgroups, identifying the matrix
special orthogonal group `Matrix.specialOrthogonalGroup ι ℝ` with the operator-norm special
orthogonal group `TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ ι)`.

## Main definitions

* `TauCeti.matrixSpecialOrthogonalContinuousMulEquivEuclidean`: topological group isomorphism
  between real special orthogonal matrices and
  `TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ ι)`.
* `TauCeti.sphereRotationUnitary`: the rotation `TauCeti.sphereRotation b y` as an orthogonal
  operator of `ℝᴺ`, taking `b` to `y` (`TauCeti.sphereRotationUnitary_apply_of_ne`) and depending
  continuously on `y` away from `-b` (`TauCeti.continuousOn_sphereRotationUnitary`).

## Main results

* `Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec`: a real special orthogonal matrix acts on
  `EuclideanSpace ℝ ι` by matrix-vector multiplication of coordinates.
* `MvPolynomial.eval_smul_eq_eval_linearSubst`: evaluating a polynomial at `k • x` for
  `k ∈ SO(ι)` is evaluating its linear substitution `MvPolynomial.linearSubst k` at `x`.
* `TauCeti.exists_mem_stabilizer_smul_eq`: in dimension at least three, the rotations fixing a
  vector `η` act transitively on each set `{x : ⟪η, x⟫ = a, |x| = r}`. The rotation is a product
  of two reflections: in `x - y`, which exchanges `x` and `y`, and in a nonzero vector orthogonal
  to `η` and `y`.
* `TauCeti.apply_eq_of_inner_eq_of_norm_eq`: consequently, in dimension at least three, a
  function invariant under the rotations fixing `η` takes the same value at two points with the
  same inner product with `η` and the same norm.
* `TauCeti.exists_mul_mul_eq_iff_inner`: in dimension at least three, the double cosets of the
  stabilizer `K_η` of `η` are classified by `⟪η, g η⟫`: `h ∈ K_η g K_η` exactly when
  `⟪η, g η⟫ = ⟪η, h η⟫`.
* `TauCeti.exists_inv_eq_stabilizer_mul_mul`: consequently every `g⁻¹` lies in `K_η g K_η`, which
  is Gel'fand's criterion for the pair `(SO(ι), K_η)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9, p. 22.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §7, p. 22.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §9.1, p. 323.
-/

public section

noncomputable section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- Real special orthogonal `ι × ι` matrices and the special orthogonal operator group of
`EuclideanSpace ℝ ι` are isomorphic as topological groups via `Matrix.toEuclideanCLM`. -/
def matrixSpecialOrthogonalContinuousMulEquivEuclidean :
    Matrix.specialOrthogonalGroup ι ℝ ≃ₜ* specialOrthogonalGroup (EuclideanSpace ℝ ι) where
  toFun A :=
    ⟨matrixUnitaryContinuousMulEquivEuclidean ι ℝ ⟨A.val, A.property.1⟩,
      mem_specialOrthogonalGroup_iff.2 <| by
        rw [coe_matrixUnitaryContinuousMulEquivEuclidean, Matrix.det_toEuclideanCLM]
        exact A.property.2⟩
  invFun g :=
    ⟨((matrixUnitaryContinuousMulEquivEuclidean ι ℝ).symm g.val).val,
      ((matrixUnitaryContinuousMulEquivEuclidean ι ℝ).symm g.val).property,
      MonoidHom.mem_mker.2 <| by
        have hg : (g.val : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).det = 1 :=
          mem_specialOrthogonalGroup_iff.1 g.property
        simpa [coe_matrixUnitaryContinuousMulEquivEuclidean_symm,
          ← Matrix.det_toEuclideanCLM (ι := ι) (𝕜 := ℝ)] using hg⟩
  left_inv A := Subtype.ext <| by
    simpa only [coe_matrixUnitaryContinuousMulEquivEuclidean,
      coe_matrixUnitaryContinuousMulEquivEuclidean_symm] using
      StarAlgEquiv.symm_apply_apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A.val
  right_inv g := Subtype.ext <| Subtype.ext <| by
    simpa only [coe_matrixUnitaryContinuousMulEquivEuclidean,
      coe_matrixUnitaryContinuousMulEquivEuclidean_symm] using
      StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) g.val.val
  map_mul' A B := Subtype.ext <| Subtype.ext <| by
    simp only [Submonoid.coe_mul, Subgroup.coe_mul,
      coe_matrixUnitaryContinuousMulEquivEuclidean]
    exact map_mul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A.val B.val
  continuous_toFun :=
    ((matrixUnitaryContinuousMulEquivEuclidean ι ℝ).continuous.comp
      (continuous_subtypeVal.subtype_mk fun A ↦ A.property.1)).subtype_mk _
  continuous_invFun :=
    (continuous_subtypeVal.comp
      ((matrixUnitaryContinuousMulEquivEuclidean ι ℝ).symm.continuous.comp
        continuous_subtypeVal)).subtype_mk _

/-- The underlying continuous linear map of `matrixSpecialOrthogonalContinuousMulEquivEuclidean` is
`Matrix.toEuclideanCLM`. -/
@[simp]
theorem coe_matrixSpecialOrthogonalContinuousMulEquivEuclidean
    (A : Matrix.specialOrthogonalGroup ι ℝ) :
    ((matrixSpecialOrthogonalContinuousMulEquivEuclidean ι A :
        unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A : Matrix ι ι ℝ) :=
  coe_matrixUnitaryContinuousMulEquivEuclidean ⟨A.val, A.property.1⟩

/-- The underlying matrix of `(matrixSpecialOrthogonalContinuousMulEquivEuclidean ι).symm` is given
by `Matrix.toEuclideanCLM.symm`. -/
@[simp]
theorem coe_matrixSpecialOrthogonalContinuousMulEquivEuclidean_symm
    (g : specialOrthogonalGroup (EuclideanSpace ℝ ι)) :
    (((matrixSpecialOrthogonalContinuousMulEquivEuclidean ι).symm g :
        Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) =
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
        ((g : unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  coe_matrixUnitaryContinuousMulEquivEuclidean_symm g.val

/-! ### Rotations taking one unit vector to another -/

section Rotation

open Metric

variable {N : ℕ}

/-- The rotation `sphereRotation b y` of `ℝᴺ` taking the unit vector `b` to the unit vector
`y ≠ -b`, as an orthogonal operator. -/
noncomputable def sphereRotationUnitary (b y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
  (matrixSpecialOrthogonalContinuousMulEquivEuclidean (Fin N) (sphereRotation b y) :
    unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))

/-- `sphereRotationUnitary b y` is the image of the special orthogonal matrix
`sphereRotation b y`, so it lies in `TauCeti.specialOrthogonalGroup`. -/
theorem sphereRotationUnitary_def (b y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    sphereRotationUnitary b y =
      (matrixSpecialOrthogonalContinuousMulEquivEuclidean (Fin N) (sphereRotation b y) :
        unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) :=
  (rfl)

/-- The underlying continuous linear map of `sphereRotationUnitary b y` is the matrix
`sphereRotation b y` acting through `Matrix.toEuclideanCLM`. -/
@[simp]
theorem coe_sphereRotationUnitary (b y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    (sphereRotationUnitary b y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
        (sphereRotation b y : Matrix (Fin N) (Fin N) ℝ) := by
  rw [sphereRotationUnitary_def, coe_matrixSpecialOrthogonalContinuousMulEquivEuclidean]

/-- The operator `sphereRotationUnitary b y` takes `b` to `y` when `y ≠ -b`. -/
theorem sphereRotationUnitary_apply_of_ne {b y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    (h : y ≠ -b) :
    (sphereRotationUnitary b y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) b =
      y := by
  rw [coe_sphereRotationUnitary,
    ← WithLp.toLp_ofLp (p := 2) (b : EuclideanSpace ℝ (Fin N)), Matrix.toEuclideanCLM_toLp,
    sphereRotation_mulVec h, WithLp.toLp_ofLp]

/-- The operator `sphereRotationUnitary b y` depends continuously on `y` away from `-b`. -/
theorem continuousOn_sphereRotationUnitary (b : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ContinuousOn (sphereRotationUnitary b) {-b}ᶜ :=
  continuous_subtypeVal.comp_continuousOn
    ((matrixSpecialOrthogonalContinuousMulEquivEuclidean (Fin N)).continuous.comp_continuousOn
      (continuousOn_sphereRotation b))

end Rotation

/-! ### Rotations fixing a vector -/

section Stabilizer

open _root_.Matrix
open scoped InnerProductSpace Matrix.UnitaryGroup

/-- A real special orthogonal matrix acts on `EuclideanSpace ℝ ι` by matrix-vector
multiplication of coordinates. -/
theorem _root_.Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec
    (k : Matrix.specialOrthogonalGroup ι ℝ) (z : EuclideanSpace ℝ ι) :
    k • z = WithLp.toLp 2 ((k : Matrix ι ι ℝ) *ᵥ WithLp.ofLp z) := by
  rw [Submonoid.smul_def, ← WithLp.toLp_ofLp (p := 2) ((k : Matrix ι ι ℝ) • z),
    WithLp.ofLp_smul, Matrix.smul_eq_mulVec]

/-- Evaluating a polynomial at `k • x` for a rotation `k ∈ SO(ι)` is evaluating its linear
substitution along `k` at `x`. -/
theorem _root_.MvPolynomial.eval_smul_eq_eval_linearSubst
    (k : Matrix.specialOrthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) (q : MvPolynomial ι ℝ) :
    MvPolynomial.eval (fun i ↦ (k • x) i) q =
      MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.linearSubst (k : Matrix ι ι ℝ) q) := by
  rw [MvPolynomial.eval_linearSubst, Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec]

/-- **The stabilizer of `η` is transitive on the parallel spheres.** In dimension at least three,
two vectors `x` and `y` with the same inner product with `η` and the same norm are related by a
rotation fixing `η`. -/
theorem exists_mem_stabilizer_smul_eq (hι : 3 ≤ Fintype.card ι) {η x y : EuclideanSpace ℝ ι}
    (hinner : ⟪η, x⟫_ℝ = ⟪η, y⟫_ℝ) (hnorm : ‖x‖ = ‖y‖) :
    ∃ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η, k • x = y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨1, one_mem _, one_smul _ _⟩
  -- a nonzero vector `w` orthogonal to `η` and `y`, which exists in dimension at least three
  obtain ⟨w, hwK, hw0⟩ := exists_ne_zero_mem_orthogonal_pair (𝕜 := ℝ)
    (by rwa [finrank_euclideanSpace]) η y
  have hwη : ⟪w, η⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hwK η (Submodule.subset_span (by simp))
  have hwy : ⟪w, y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hwK y (Submodule.subset_span (by simp))
  -- the reflection in `v = x - y` exchanges `x` and `y`, as `|x| = |y|`, and fixes `η`
  set v := x - y with hv
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 hxy)
  have hvx : ⟪v, v⟫_ℝ = 2 * ⟪v, x⟫_ℝ := by
    have : ⟪x, x⟫_ℝ = ⟪y, y⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
    simp only [hv, inner_sub_left, inner_sub_right, real_inner_comm x y] at this ⊢
    linarith
  have hvη : ⟪v, η⟫_ℝ = 0 := by
    rw [hv, inner_sub_left, real_inner_comm, hinner, real_inner_comm, sub_self]
  have hc : 2 / (WithLp.ofLp w ⬝ᵥ WithLp.ofLp w) * (WithLp.ofLp w ⬝ᵥ WithLp.ofLp w) = 2 :=
    div_mul_cancel₀ _ (by rwa [EuclideanSpace.ofLp_dotProduct_ofLp, inner_self_ne_zero])
  have hd : 2 / (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v) * (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v) = 2 :=
    div_mul_cancel₀ _ (by rwa [EuclideanSpace.ofLp_dotProduct_ofLp])
  have hRv : reflectionMatrix (WithLp.ofLp v) (2 / (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v)) *ᵥ
      WithLp.ofLp x = WithLp.ofLp y := by
    have h1 : 2 / ⟪v, v⟫_ℝ * ⟪v, x⟫_ℝ = 1 := by
      have hvx0 : ⟪v, x⟫_ℝ ≠ 0 := fun h ↦ hvv (by rw [hvx, h, mul_zero])
      rw [hvx]
      field_simp
    rw [reflectionMatrix_mulVec]
    simp only [EuclideanSpace.ofLp_dotProduct_ofLp, h1, one_smul]
    rw [hv, WithLp.ofLp_sub, sub_sub_cancel]
  refine ⟨reflectionPair _ _ _ _ hc hd, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec,
      coe_reflectionPair, ← mulVec_mulVec]
    simp only [reflectionMatrix_mulVec, EuclideanSpace.ofLp_dotProduct_ofLp, hvη, hwη, mul_zero,
      zero_smul, sub_zero, WithLp.toLp_ofLp]
  · rw [Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec, coe_reflectionPair, ← mulVec_mulVec,
      hRv, reflectionMatrix_mulVec]
    simp only [EuclideanSpace.ofLp_dotProduct_ofLp, hwy, mul_zero, zero_smul, sub_zero,
      WithLp.toLp_ofLp]

/-- In dimension at least three, a function invariant under the rotations fixing `η` takes the
same value at two vectors with the same inner product with `η` and the same norm. -/
theorem apply_eq_of_inner_eq_of_norm_eq {α : Type*} (hι : 3 ≤ Fintype.card ι)
    {η : EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → α}
    (hf : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η, ∀ x, f (k • x) = f x)
    {x y : EuclideanSpace ℝ ι} (hinner : ⟪η, x⟫_ℝ = ⟪η, y⟫_ℝ) (hnorm : ‖x‖ = ‖y‖) :
    f x = f y := by
  obtain ⟨k, hk, rfl⟩ := exists_mem_stabilizer_smul_eq hι hinner hnorm
  exact (hf k hk x).symm

/-- **Double cosets of the stabilizer.** In dimension at least three, `h` lies in the double
coset `K_η g K_η` of the stabilizer `K_η` of `η` in `SO(ι)` exactly when
`⟪η, g η⟫ = ⟪η, h η⟫`. -/
theorem exists_mul_mul_eq_iff_inner (hι : 3 ≤ Fintype.card ι) (η : EuclideanSpace ℝ ι)
    (g h : Matrix.specialOrthogonalGroup ι ℝ) :
    (∃ k₁ ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η,
      ∃ k₂ ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η, h = k₁ * g * k₂) ↔
      ⟪η, g • η⟫_ℝ = ⟪η, h • η⟫_ℝ := by
  -- `h ∈ K_η g K_η` exactly when `h η` and `g η` lie in one `K_η`-orbit
  have hdc := orbitRel_smul_iff_mem_doubleCoset_stabilizer
    (MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η) η h g
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.mem_doubleCoset,
    SetLike.mem_coe] at hdc
  rw [← hdc]
  constructor
  · rintro ⟨⟨k, hk⟩, hkg⟩
    rw [Subgroup.mk_smul] at hkg
    rw [← hkg, ← inner_smul_smul_of_isIsometricSMul (𝕜 := ℝ) k η,
      MulAction.mem_stabilizer_iff.mp hk]
  · intro hinner
    obtain ⟨k, hk, hkg⟩ := exists_mem_stabilizer_smul_eq hι hinner
      (by rw [IsIsometricSMul.norm_smul, IsIsometricSMul.norm_smul])
    exact ⟨⟨k, hk⟩, by rwa [Subgroup.mk_smul]⟩

/-- **Gel'fand's criterion for `(SO(ι), K_η)`.** In dimension at least three, every `g⁻¹` lies in
the double coset `K_η g K_η` of the stabilizer `K_η` of `η`, since
`⟪η, g⁻¹ η⟫ = ⟪g η, η⟫ = ⟪η, g η⟫`. -/
theorem exists_inv_eq_stabilizer_mul_mul (hι : 3 ≤ Fintype.card ι) (η : EuclideanSpace ℝ ι)
    (g : Matrix.specialOrthogonalGroup ι ℝ) :
    ∃ k₁ ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η,
      ∃ k₂ ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η, g⁻¹ = k₁ * g * k₂ :=
  (exists_mul_mul_eq_iff_inner hι η g g⁻¹).2 <| by
    rw [← inner_smul_smul_of_isIsometricSMul (𝕜 := ℝ) g η (g⁻¹ • η), smul_inv_smul,
      real_inner_comm]

end Stabilizer

end TauCeti
