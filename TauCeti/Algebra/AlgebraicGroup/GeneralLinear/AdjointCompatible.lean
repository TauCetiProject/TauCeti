/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
import TauCeti.Algebra.Algebra.StrictPositivity
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.RealOrbit
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.ZpowInjective
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Coordinates in which a representation of `GLₙ` is compatible with adjoints

Let `φ` be a representation of the algebraic group `GLₙ` on `kᵐ`, for a commutative ring `k` with a
homomorphism to `ℂ`, and let `ρ : GLₙ(ℂ) → GLₘ(ℂ)` be its complex points. There is an invertible
matrix `q` such that `ρ' = q ρ q⁻¹` satisfies `ρ'(g*) = ρ'(g)*` for every `g`, where `*` is the
conjugate transpose (`TauCeti.GeneralLinear.exists_forall_star_conj_matrixHom_complex`). In other
words, `ℂᵐ` has a Hermitian inner product for which the conjugate transpose of `GLₙ(ℂ)` is the
adjoint. If the homomorphism takes values in `ℝ`, for instance for `k = ℤ` or `ℚ`, then `q` can be
chosen real (`TauCeti.GeneralLinear.exists_forall_star_conj_matrixHom`), so the inner product comes
from one on `ℝᵐ`, for which the transpose of `GLₙ(ℝ)` is the adjoint. This is the starting point of
the study of vectors of least norm in the orbits of `ρ`.

The proof has two steps. The image of `U(n)` is compact, so it preserves a positive definite
Hermitian form on `ℂᵐ`, which gives `q` with `ρ'(U(n)) ⊆ U(m)`. In the real case, `U(n)` is stable
under complex conjugation, so the sum of the form and its conjugate is preserved too; that form is
real, and gives a real `q`. Then the weight spaces of the diagonal torus are orthogonal, since
distinct characters `t ↦ ∏ⱼ tⱼ ^ dⱼ` already differ on the diagonal matrices of `U(n)`. So `ρ'` maps
positive real diagonal matrices to self-adjoint matrices, and the decomposition
`GLₙ(ℂ) = U(n) A U(n)` gives the result.

## Main results

* `TauCeti.GeneralLinear.exists_forall_star_conj_matrixHom_complex`: a change of coordinates in
  which the representation commutes with the conjugate transpose.
* `TauCeti.GeneralLinear.exists_forall_star_conj_matrixHom`: a real change of coordinates in which
  the representation commutes with the conjugate transpose.

## References

* G. D. Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), 44–55.
* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, §1.
-/

public section

open Matrix Matrix.GeneralLinearGroup
open scoped ComplexOrder MatrixOrder Pointwise

namespace TauCeti.GeneralLinear

variable {k : Type*} [CommRing k] [Algebra k ℂ] {m n : ℕ}
  (φ : coordinateHopfAlgebra k m →ₐc[k] coordinateHopfAlgebra k n)

/-- **A complex unitary structure.** After a complex change of coordinates `q` of `ℂᵐ`, a
representation of `GLₙ` over `k` maps `U(n)` into `U(m)`. -/
private theorem exists_forall_conj_mem_unitarySubgroup_complex :
    ∃ q : GL (Fin m) ℂ, ∀ u ∈ unitarySubgroup (GL (Fin n) ℂ),
      q * matrixHom φ ℂ u * q⁻¹ ∈ unitarySubgroup (GL (Fin m) ℂ) := by
  have hc : IsCompact ((unitarySubgroup (GL (Fin n) ℂ)).map (matrixHom φ ℂ) :
      Set (GL (Fin m) ℂ)) := by
    rw [Subgroup.coe_map]
    exact maximal_isCompact_unitarySubgroup.1.image (continuous_matrixHom φ)
  obtain ⟨q, hq⟩ := exists_conj_smul_le_unitarySubgroup hc
  exact ⟨q, fun u hu ↦
    hq (Subgroup.smul_mem_pointwise_smul _ _ _ (Subgroup.mem_map_of_mem _ hu))⟩

/-- **A real unitary structure.** After a real change of coordinates `q` of `ℝᵐ`, a representation
of `GLₙ` over `k` maps `U(n)` into `U(m)`. -/
private theorem exists_forall_conj_mem_unitarySubgroup [Algebra k ℝ] [IsScalarTower k ℝ ℂ] :
    ∃ q : GL (Fin m) ℝ, ∀ u ∈ unitarySubgroup (GL (Fin n) ℂ),
      map (algebraMap ℝ ℂ) q * matrixHom φ ℂ u * (map (algebraMap ℝ ℂ) q)⁻¹ ∈
        unitarySubgroup (GL (Fin m) ℂ) := by
  obtain ⟨b, hb⟩ := exists_forall_conj_mem_unitarySubgroup_complex φ
  -- `H = star b * b` is preserved by the image of the unitary group, and so is its conjugate.
  have hH (u) (hu : u ∈ unitarySubgroup (GL (Fin n) ℂ)) :
      star (matrixHom φ ℂ u) * (star b * b) * matrixHom φ ℂ u = star b * b := by
    have h := hb u hu
    rw [← MulAut.conj_apply, Units.conj_mem_unitarySubgroup_iff] at h
    ext1
    rwa [Units.val_mul, Units.val_mul, Units.val_mul, Units.coe_star, Units.coe_star]
  have hσσ (x : GL (Fin n) ℂ) : map (starRingEnd ℂ) (map (starRingEnd ℂ) x) = x := by ext; simp
  have hσu (u : GL (Fin n) ℂ) (hu : u ∈ unitarySubgroup (GL (Fin n) ℂ)) :
      map (starRingEnd ℂ) u ∈ unitarySubgroup (GL (Fin n) ℂ) :=
    (map_mem_unitarySubgroup_iff (starRingEnd ℂ).injective (fun _ ↦ by simp)).2 hu
  have hHσ (u) (hu : u ∈ unitarySubgroup (GL (Fin n) ℂ)) :
      star (matrixHom φ ℂ u) * map (starRingEnd ℂ) (star b * b) * matrixHom φ ℂ u =
        map (starRingEnd ℂ) (star b * b) := by
    have h := congrArg (GeneralLinearGroup.map (starRingEnd ℂ)) (hH _ (hσu u hu))
    rwa [map_mul, map_mul, ← GeneralLinearGroup.star_map (fun _ ↦ by simp),
      map_starRingEnd_matrixHom, hσσ] at h
  let S : Matrix (Fin m) (Fin m) ℂ := ((star b * b : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) +
    ((map (starRingEnd ℂ) (star b * b) : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
  have hS : S.PosDef := by
    simp only [S, map_mul, ← GeneralLinearGroup.star_map (f := starRingEnd ℂ) (fun _ ↦ by simp),
      Units.val_mul, Units.coe_star]
    refine (Units.isStrictlyPositive_star_mul b).posDef.add ?_
    exact (Units.isStrictlyPositive_star_mul _).posDef
  have hSre : S.map (starRingEnd ℂ) = S := by
    ext i j
    simp only [S, Matrix.map_apply, Matrix.add_apply, GeneralLinearGroup.map_apply, map_add,
      Complex.conj_conj, add_comm]
  obtain ⟨q, hQ⟩ := hS.exists_star_map_mul_map_eq hSre
  rw [Units.val_mul, Units.coe_star] at hQ
  refine ⟨q, fun u hu ↦ ?_⟩
  rw [← MulAut.conj_apply, Units.conj_mem_unitarySubgroup_iff, hQ]
  have h1 := congrArg Units.val (hH u hu)
  have h2 := congrArg Units.val (hHσ u hu)
  rw [Units.val_mul, Units.val_mul, Units.coe_star] at h1 h2
  rw [mul_add, add_mul, h1, h2]

/-- **Weight vectors with different characters are orthogonal.** Suppose that a representation of
`GLₙ` over `k` maps `U(n)` into `U(m)` in the coordinates of `ℂᵐ` given by `q`, and that the
diagonal torus acts on the columns of `p` through the characters `t ↦ ∏ j, t j ^ d i j`. If the
columns `i` and `j` of `q * p` are not orthogonal, then `d i = d j`. -/
private theorem weight_eq_of_conjTranspose_mul_self_apply_ne_zero {q p : GL (Fin m) ℂ}
    (hq : ∀ u ∈ unitarySubgroup (GL (Fin n) ℂ),
      q * matrixHom φ ℂ u * q⁻¹ ∈ unitarySubgroup (GL (Fin m) ℂ)) {d : Fin m → Fin n → ℤ}
    (hp : ∀ t : Fin n → ℂˣ, matrixHom φ ℂ (GeneralLinearGroup.diagonal t) =
      p * GeneralLinearGroup.diagonal (fun i ↦ ∏ j, t j ^ d i j) * p⁻¹)
    {i j : Fin m} (hij : ((q * p).valᴴ * (q * p).val) i j ≠ 0) : d i = d j := by
  funext k
  -- Test on the diagonal matrix with entry `u = exp I` in place `k` and `1` elsewhere.
  let u : ℂˣ := Units.mk0 (Complex.exp Complex.I) (Complex.exp_ne_zero _)
  have hu : star (u : ℂ) * u = 1 := by
    simp [u, ← Complex.exp_conj, ← Complex.exp_add]
  let t : Fin n → ℂˣ := Pi.mulSingle k u
  have htu (i) : ∏ j, t j ^ d i j = u ^ d i k := by
    rw [Finset.prod_eq_single k (fun j _ hj ↦ by simp [t, hj]) (by simp)]
    simp [t]
  have htU : GeneralLinearGroup.diagonal t ∈ unitarySubgroup (GL (Fin n) ℂ) := by
    rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, coe_diagonal_apply]
    refine diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 fun j ↦ ?_)
    rcases eq_or_ne j k with rfl | hj
    · simpa [t] using (Units.isUnit u).mem_unitary_of_star_mul_self hu
    · simp [t, hj]
  have hR : q * p * GeneralLinearGroup.diagonal (fun i ↦ ∏ j, t j ^ d i j) * (q * p)⁻¹ ∈
      unitarySubgroup (GL (Fin m) ℂ) := by
    simpa only [hp, _root_.mul_inv_rev, mul_assoc] using hq _ htU
  have h := congrFun (congrFun ((Units.conj_mem_unitarySubgroup_iff (q * p) _).1 hR) i) j
  simp only [coe_diagonal_apply, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, htu] at h
  have h1 : star ((u : ℂ) ^ d i k) * (u : ℂ) ^ d j k = 1 := by
    refine mul_right_cancel₀ hij ?_
    rw [one_mul, mul_right_comm]
    simpa only [Pi.star_apply, Units.val_zpow_eq_zpow_val] using h
  have h2 : star ((u : ℂ) ^ d i k) * (u : ℂ) ^ d i k = 1 := by
    rw [star_zpow₀, ← mul_zpow, hu, _root_.one_zpow]
  exact Complex.exp_I_zpow_injective
    (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h2.trans h1.symm))

/-- If a representation of `GLₙ` over `k` maps `U(n)` into `U(m)` in the coordinates given by `q`,
then it maps diagonal matrices with real entries to self-adjoint matrices in these coordinates. -/
private theorem star_conj_matrixHom_diagonal {q : GL (Fin m) ℂ}
    (hq : ∀ u ∈ unitarySubgroup (GL (Fin n) ℂ),
      q * matrixHom φ ℂ u * q⁻¹ ∈ unitarySubgroup (GL (Fin m) ℂ))
    (t : Fin n → ℂˣ) (ht : ∀ i, star (t i) = t i) :
    star (q * matrixHom φ ℂ (GeneralLinearGroup.diagonal t) * q⁻¹) =
      q * matrixHom φ ℂ (GeneralLinearGroup.diagonal t) * q⁻¹ := by
  -- The torus acts through characters after base change to the field `ℂ`.
  obtain ⟨p, d, hp'⟩ := exists_matrixHom_diagonal_eq
    (((coordinateHopfAlgebraBaseChangeBialgEquiv k ℂ n).toBialgHom.comp
      (Bialgebra.TensorProduct.map (.id ℂ ℂ) φ)).comp
        (coordinateHopfAlgebraBaseChangeBialgEquiv k ℂ m).symm.toBialgHom)
  have hp (t : Fin n → ℂˣ) : matrixHom φ ℂ (GeneralLinearGroup.diagonal t) =
      p * GeneralLinearGroup.diagonal (fun i ↦ ∏ j, t j ^ d i j) * p⁻¹ := by
    rw [← matrixHom_baseChange φ ℂ, hp' ℂ t, Algebra.algebraMap_self, GeneralLinearGroup.map_id,
      MonoidHom.id_apply]
  set R : GL (Fin m) ℂ := q * p with hR
  let D (t : Fin n → ℂˣ) : GL (Fin m) ℂ := GeneralLinearGroup.diagonal fun i ↦ ∏ j, t j ^ d i j
  have hD (t : Fin n → ℂˣ) :
      q * matrixHom φ ℂ (GeneralLinearGroup.diagonal t) * q⁻¹ = R * D t * R⁻¹ := by
    rw [hp t]
    simp only [hR, D, _root_.mul_inv_rev, mul_assoc]
  -- The Gram matrix of `R` is supported on pairs of equal characters.
  have hcomm : star (D t) * (star R * R) = star R * R * D t := by
    refine Units.ext ?_
    ext i j
    simp only [Units.val_mul, Units.coe_star, D, coe_diagonal_apply, star_eq_conjTranspose,
      diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    by_cases hij : (R.valᴴ * R.val) i j = 0
    · simp [hij]
    · rw [mul_comm]
      congr 1
      simp [weight_eq_of_conjTranspose_mul_self_apply_ne_zero φ hq hp hij,
        ← Units.coe_star, ht]
  rw [hD, star_mul, star_mul, star_inv]
  calc _ = (star R)⁻¹ * (star (D t) * (star R * R)) * R⁻¹ := by group
    _ = _ := by rw [hcomm]; group

/-- If a representation of `GLₙ` over `k` maps `U(n)` into `U(m)` in the coordinates given by `q`,
then in these coordinates it commutes with the conjugate transpose. -/
private theorem star_conj_matrixHom {q : GL (Fin m) ℂ}
    (hq : ∀ u ∈ unitarySubgroup (GL (Fin n) ℂ),
      q * matrixHom φ ℂ u * q⁻¹ ∈ unitarySubgroup (GL (Fin m) ℂ)) (g : GL (Fin n) ℂ) :
    star (q * matrixHom φ ℂ g * q⁻¹) = q * matrixHom φ ℂ (star g) * q⁻¹ := by
  obtain ⟨d, ⟨hd, -, U, V, hg⟩, -⟩ :=
    existsUnique_pos_antitone_and_eq_unitary_mul_diagonal_mul_unitary g
  let ψ : GL (Fin n) ℂ →* GL (Fin m) ℂ := (MulAut.conj q).toMonoidHom.comp (matrixHom φ ℂ)
  have hψq (g) : ψ g = q * matrixHom φ ℂ g * q⁻¹ := by
    simp only [ψ, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulAut.conj_apply]
  rw [← hψq, ← hψq]
  have hψ (u) (hu : u ∈ unitarySubgroup (GL (Fin n) ℂ)) : star (ψ u) = ψ (star u) := by
    have h1 := (mem_unitarySubgroup_iff_starInv_eq _).1 hu
    have h2 := (mem_unitarySubgroup_iff_starInv_eq _).1 (hq u hu)
    rw [starInv_apply, inv_eq_iff_eq_inv] at h1 h2
    rw [h1, map_inv, hψq, h2]
  let t (i : Fin n) : ℂˣ := Units.mk0 (d i : ℂ) (by exact_mod_cast (hd i).ne')
  have ht (i) : star (t i) = t i := Units.ext <| by simp [t, Units.coe_star]
  have hW (W : unitaryGroup (Fin n) ℂ) : Unitary.toUnits W ∈ unitarySubgroup (GL (Fin n) ℂ) := by
    rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Unitary.val_toUnits_apply]
    exact W.property
  have hg' : g = Unitary.toUnits U * GeneralLinearGroup.diagonal t * Unitary.toUnits V :=
    Units.ext <| by
      rw [Units.val_mul, Units.val_mul, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply,
        coe_diagonal_apply]
      exact hg
  have hdt : star (GeneralLinearGroup.diagonal t : GL (Fin n) ℂ) = GeneralLinearGroup.diagonal t :=
    Units.ext <| by simp [star_eq_conjTranspose, diagonal_conjTranspose, t]
  have hψt : star (ψ (GeneralLinearGroup.diagonal t)) = ψ (GeneralLinearGroup.diagonal t) := by
    rw [hψq, star_conj_matrixHom_diagonal φ hq t ht]
  rw [hg']
  simp only [map_mul, star_mul, hψ _ (hW _), hψt, hdt]

/-- **Coordinates compatible with adjoints.** For a representation of `GLₙ` on `kᵐ`, for a
commutative ring `k` with a homomorphism to `ℂ`, there is a complex change of coordinates `q` after
which the image of `star g` is the conjugate transpose of the image of `g`, for every complex matrix
`g`. If the homomorphism takes values in `ℝ`, then `q` can be chosen real, see
`TauCeti.GeneralLinear.exists_forall_star_conj_matrixHom`. -/
theorem exists_forall_star_conj_matrixHom_complex :
    ∃ q : GL (Fin m) ℂ, ∀ g : GL (Fin n) ℂ,
      star (q * matrixHom φ ℂ g * q⁻¹) = q * matrixHom φ ℂ (star g) * q⁻¹ :=
  (exists_forall_conj_mem_unitarySubgroup_complex φ).imp fun _ hq ↦ star_conj_matrixHom φ hq

/-- **Real coordinates compatible with adjoints.** For a representation of `GLₙ` on `kᵐ`, for a
commutative ring `k` with a homomorphism to `ℝ`, there is a real change of coordinates `q` after
which the image of `star g` is the conjugate transpose of the image of `g`, for every complex matrix
`g`. -/
theorem exists_forall_star_conj_matrixHom [Algebra k ℝ] [IsScalarTower k ℝ ℂ] :
    ∃ q : GL (Fin m) ℝ, ∀ g : GL (Fin n) ℂ,
      star (map (algebraMap ℝ ℂ) q * matrixHom φ ℂ g * (map (algebraMap ℝ ℂ) q)⁻¹) =
        map (algebraMap ℝ ℂ) q * matrixHom φ ℂ (star g) * (map (algebraMap ℝ ℂ) q)⁻¹ :=
  (exists_forall_conj_mem_unitarySubgroup φ).imp fun _ hq ↦ star_conj_matrixHom φ hq

end TauCeti.GeneralLinear
