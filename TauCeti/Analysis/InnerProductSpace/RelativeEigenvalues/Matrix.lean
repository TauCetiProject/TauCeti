/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Sorted
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Relative eigenvalues of Hermitian matrices

For a positive definite reference matrix, conjugating a Hermitian matrix by the inverse
square root of the reference converts relative eigenvalues to ordinary eigenvalues.
This change of metric varies continuously on positive definite reference matrices.
In a finite basis, a Hermitian form with positive real part on nonzero vectors has a positive
definite matrix, so it can serve as the reference.
-/

public section

noncomputable section

open Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)

/-- A Hermitian matrix expressed relative to the metric with Gram matrix `G`. -/
def relativeHermitianMatrix (G : Matrix ι ι 𝕜) (A : Hermitian) : Hermitian :=
  selfAdjointConjugate ℝ (((CFC.sqrt G)⁻¹)ᴴ) A

/-- Normalize the metric by congruence with its inverse square root. -/
@[simp]
theorem coe_relativeHermitianMatrix (G : Matrix ι ι 𝕜) (A : Hermitian) :
    (relativeHermitianMatrix G A : Matrix ι ι 𝕜) =
      ((CFC.sqrt G)⁻¹)ᴴ * (A : Matrix ι ι 𝕜) * (CFC.sqrt G)⁻¹ := by
  rw [relativeHermitianMatrix, coe_selfAdjointConjugate_apply, conjTranspose_conjTranspose]

/-- Metric normalization commutes with subtraction of Hermitian matrices. -/
theorem relativeHermitianMatrix_sub (G : Matrix ι ι 𝕜) (A B : Hermitian) :
    relativeHermitianMatrix G (A - B) =
      relativeHermitianMatrix G A - relativeHermitianMatrix G B := by
  unfold relativeHermitianMatrix
  exact map_sub _ _ _

/-- Normalizing a rank-one Hermitian matrix applies the inverse square root to its vector. -/
theorem coe_relativeHermitianMatrix_vecMulVec (G : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    (relativeHermitianMatrix G
      ⟨vecMulVec v (star v), (posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩ :
        Matrix ι ι 𝕜) =
      vecMulVec (((CFC.sqrt G)⁻¹)ᴴ *ᵥ v) (star (((CFC.sqrt G)⁻¹)ᴴ *ᵥ v)) := by
  rw [coe_relativeHermitianMatrix, mul_vecMulVec, vecMulVec_mul, star_mulVec,
    conjTranspose_conjTranspose]

/-- The normalized Hermitian matrix depends continuously on both matrices when the reference is
positive definite. -/
theorem continuousOn_relativeHermitianMatrix :
    ContinuousOn (fun p : Matrix ι ι 𝕜 × Hermitian ↦ relativeHermitianMatrix p.1 p.2)
      ({G : Matrix ι ι 𝕜 | G.PosDef} ×ˢ univ) := by
  have hinv : ContinuousOn (fun p : Matrix ι ι 𝕜 × Hermitian ↦ (CFC.sqrt p.1 : Matrix ι ι 𝕜)⁻¹)
      ({G : Matrix ι ι 𝕜 | G.PosDef} ×ˢ univ) :=
    continuousOn_inv_sqrt_posDef.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hmat := ((continuous_id.matrix_conjTranspose.comp_continuousOn hinv).mul
    (continuous_subtypeVal.comp continuous_snd).continuousOn).mul hinv
  rw [continuousOn_iff_continuous_domRestrict] at hmat ⊢
  apply continuous_induced_rng.2
  refine hmat.congr fun p ↦ ?_
  simpa only [Set.domRestrict_apply, Function.comp_apply, id_eq, Pi.mul_apply]
    using (coe_relativeHermitianMatrix p.val.1 p.val.2).symm


/-- The decreasing spectrum of the normalized matrix is a relative eigenvalue vector for
the two original matrix forms. -/
theorem isRelEigenvalueVector_relativeHermitianMatrix
    {G : Matrix ι ι 𝕜} (hG : G.PosDef) (A : Hermitian) :
    let e : Fin (Module.finrank 𝕜 (ι → 𝕜)) ≃o Fin (Fintype.card ι) :=
      Fin.castOrderIso (by simp)
    TauCeti.IsRelEigenvalueVector
      (fun u v : ι → 𝕜 ↦ star u ⬝ᵥ (G *ᵥ v))
      (fun u v : ι → 𝕜 ↦ star u ⬝ᵥ ((A : Matrix ι ι 𝕜) *ᵥ v))
      ((relativeHermitianMatrix G A).property.isHermitian.eigenvalues₀ ∘ e) := by
  let e : Fin (Module.finrank 𝕜 (ι → 𝕜)) ≃o Fin (Fintype.card ι) :=
    Fin.castOrderIso (by simp)
  let N : Matrix ι ι 𝕜 := (CFC.sqrt G)⁻¹
  let C := relativeHermitianMatrix G A
  let hC := C.property.isHermitian
  obtain ⟨b, hb⟩ := hC.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  have hN : Nᴴ = N := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G)).isHermitian.inv.eq
  have hmetric : Nᴴ * G * N = 1 := calc
    Nᴴ * G * N = N * G * Nᴴ := by rw [hN]
    _ = 1 := hG.inv_sqrt_mul_mul_conjTranspose_inv_sqrt
  have hinner (i j : Fin (Module.finrank 𝕜 (ι → 𝕜))) :
      star ⇑(b (e i)) ⬝ᵥ ⇑(b (e j)) = if i = j then 1 else 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, b.inner_eq_ite]
    simp only [e.injective.eq_iff]
  apply (TauCeti.isRelEigenvalueVector_def _ _ _).mpr
  refine ⟨fun i ↦ N *ᵥ ⇑(b (e i)), fun i j ↦ ⟨?_, ?_⟩⟩
  · rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, hmetric, one_mulVec, hinner]
  · rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, ← coe_relativeHermitianMatrix,
      hb, dotProduct_smul, hinner]
    split_ifs with hij
    · subst j
      simp [e, C]
    · simp

end Matrix

namespace Module.Basis

open Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)

/-- The matrix of a Hermitian sesquilinear form with positive real part on nonzero vectors is
positive definite, in any finite basis. -/
theorem posDef_toMatrix₂ {E : Type*} [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E)
    {g : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜} (hg : g.IsSymm) (hpos : ∀ v, v ≠ 0 → 0 < RCLike.re (g v v)) :
    (LinearMap.toMatrix₂ b b g).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨(LinearMap.isSymm_iff_isHermitian_toMatrix b).mp hg, fun x hx ↦ ?_⟩
  rw [star_dotProduct_toMatrix₂_mulVec]
  have hv : b.equivFun.symm x ≠ 0 := fun h ↦
    hx (b.equivFun.symm.injective (h.trans (map_zero _).symm))
  exact RCLike.pos_iff.mpr ⟨hpos _ hv, RCLike.conj_eq_iff_im.mp (LinearMap.isSymm_def.mp hg _ _)⟩

/-- In any finite basis, the sorted relative eigenvalues of two sesquilinear forms are the
ordered eigenvalues of the normalized Hermitian matrix of the second form. -/
theorem relEigenvalueVector_eq_relativeHermitianMatrix
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E)
    (g a : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜)
    (hg : (LinearMap.toMatrix₂ b b g).PosDef) (ha : a.IsSymm) :
    let e : Fin (Module.finrank 𝕜 E) ≃o Fin (Fintype.card ι) :=
      Fin.castOrderIso (Module.finrank_eq_card_basis b)
    let A : Hermitian :=
      ⟨LinearMap.toMatrix₂ b b a,
        ((LinearMap.isSymm_iff_isHermitian_toMatrix b).mp ha).isSelfAdjoint⟩
    TauCeti.relEigenvalueVector (g · ·) (a · ·) =
      (relativeHermitianMatrix (LinearMap.toMatrix₂ b b g) A).property.isHermitian.eigenvalues₀
        ∘ e := by
  let e : Fin (Module.finrank 𝕜 E) ≃o Fin (Fintype.card ι) :=
    Fin.castOrderIso (Module.finrank_eq_card_basis b)
  let eπ : Fin (Module.finrank 𝕜 (ι → 𝕜)) ≃o Fin (Fintype.card ι) :=
    Fin.castOrderIso (by simp)
  let ρ := e.trans eπ.symm
  let A : Hermitian :=
    ⟨LinearMap.toMatrix₂ b b a, ((LinearMap.isSymm_iff_isHermitian_toMatrix b).mp ha).isSelfAdjoint⟩
  let C := relativeHermitianMatrix (LinearMap.toMatrix₂ b b g) A
  have hmatrix := isRelEigenvalueVector_relativeHermitianMatrix hg A
  obtain ⟨u, hu⟩ := (TauCeti.isRelEigenvalueVector_def _ _ _).mp hmatrix
  -- The conclusion uses the same order isomorphism and bundled matrix as the local definitions
  -- `e` and `A`. Fold the normalized matrix into `C` to apply its spectral-order theorem.
  change TauCeti.relEigenvalueVector (g · ·) (a · ·) = C.property.isHermitian.eigenvalues₀ ∘ e
  apply TauCeti.IsRelEigenvalueVector.relEigenvalueVector_eq
    (h := g) (a := a) _ (C.property.isHermitian.eigenvalues₀_antitone.comp_monotone e.monotone)
  refine (TauCeti.isRelEigenvalueVector_def _ _ _).mpr
    ⟨fun i ↦ b.equivFun.symm (u (ρ i)), fun i j ↦ ?_⟩
  have hidx : (Fin.castOrderIso (by simp : Module.finrank 𝕜 (ι → 𝕜) = Fintype.card ι))
      (ρ i) = e i := eπ.apply_symm_apply _
  have hA : (A : Matrix ι ι 𝕜) = LinearMap.toMatrix₂ b b a := rfl
  have h := hu (ρ i) (ρ j)
  simpa only [hA, star_dotProduct_toMatrix₂_mulVec, ρ.injective.eq_iff, Function.comp_apply,
    hidx] using h

end Module.Basis
