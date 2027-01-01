/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.CompactType
public import TauCeti.QuantumGroups.OqSL2.LadderComodule
public import TauCeti.QuantumGroups.UqSl2.LadderModule.NormalizedBasis
import TauCeti.Algebra.Coalgebra.Comodule.Unitarization
import TauCeti.LinearAlgebra.BilinearMap.Gram.Congruence
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Unitarity of the ladder comodules in the invariant metric

Let `q` be a real parameter with `q - q⁻¹ ≠ 0`, and `β` a unit with `star β = q⁻¹ β⁻¹`, so
that the Hopf pairing `TauCeti.UqSl2.hopfPairing` respects the compact real forms of `U_q(sl₂)`
and `SU_q(2)`. For a finite comodule realization `R` of the positive ladder module `L_m⁺`
(`TauCeti.UqSl2.LadderComodule`), this file identifies the bases of `L_m⁺` whose transported
coefficient matrix in `O_q(SL₂)` is unitary: they are exactly the bases that are orthogonal for
the invariant metric `TauCeti.UqSl2.LadderModule.invariantForm`, with all vectors of the same
positive length (`TauCeti.UqSl2.LadderComodule.coefficientMatrix_map_mem_unitary_iff`). In
particular the coefficient matrix in the orthonormal basis `vⱼ / √hⱼ`
(`TauCeti.UqSl2.LadderModule.normalizedBasis`) is unitary
(`TauCeti.UqSl2.LadderComodule.coefficientMatrix_normalizedBasis_mem_unitary`), whatever the
realization.

## Proof outline

Both directions compare a metric with the invariant one. A basis with unitary coefficient matrix
defines a metric, the one making it orthonormal, in which `x*` acts by the adjoint of `x`
(`TauCeti.UqSl2.toMatrix_pairedAction_star`). Such a real parameter is generic
(`TauCeti.isGenericQuantumParameter_of_sub_inv_ne_zero`), so every such metric is a multiple of
`invariantForm` (`TauCeti.UqSl2.LadderModule.eq_smul_invariantForm`). Conversely, the
Haar functional of the compact-type core `O_q(SL₂)` unitarizes the realization
(`TauCeti.Comodule.exists_basis_coefficientMatrix_mem_unitary`), so some basis has unitary
coefficient matrix. It is then orthogonal of constant length for `invariantForm`, so it differs
from any other such basis by a multiple of a unitary matrix, and such a change of basis
preserves unitarity of the coefficient matrix
(`Module.Basis.coefficientMatrix_mem_unitary_of_smul_toMatrix_mem_unitary`).

## Main results

* `TauCeti.UqSl2.LadderComodule.coefficientMatrix_map_mem_unitary_iff`: the bases of `L_m⁺` with
  unitary transported coefficient matrix are exactly the bases orthogonal of constant positive
  length for `invariantForm`.
* `TauCeti.UqSl2.LadderComodule.coefficientMatrix_normalizedBasis_mem_unitary`: the coefficient
  matrix in the orthonormal basis of the invariant metric is unitary.

## References

* A. Klimyk and K. Schmüdgen, *Quantum Groups and Their Representations*, Springer, 1997,
  Chapter 4 for the corepresentations of `SU_q(2)`, and Section 11.1 for the unitarizability of
  finite-dimensional corepresentations of compact quantum group algebras.
* T. Timmermann, *An Invitation to Quantum Groups and Duality*, EMS, 2008, Section 3.2, for
  unitarization by the Haar functional.
-/

public section

open Module TauCeti Matrix
open scoped ComplexOrder

namespace TauCeti.UqSl2

open OqSL2

variable {q : ℝ} {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace LadderComodule

/-- The Hermitian form on `L_m⁺` for which the basis `b` is orthonormal. -/
private noncomputable def basisForm (b : Basis ι ℂ (LadderModule (q : ℂ) m 1)) :
    LadderModule (q : ℂ) m 1 →ₗ⋆[ℂ] LadderModule (q : ℂ) m 1 →ₗ[ℂ] ℂ :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b b 1

variable [Fact ((q : ℂ) ≠ 0)] {hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0} {β : ℂˣ}

/-- The metric making a basis with unitary transported coefficient matrix orthonormal is
invariant for the compact real form. -/
private theorem basisForm_smul (hβ : star (β : ℂ) = (q : ℂ)⁻¹ * (β : ℂ)⁻¹)
    (R : LadderComodule (q : ℂ) hq β m) (b : Basis ι ℂ (LadderModule (q : ℂ) m 1))
    (hb : Comodule.coefficientMatrix (C := OqSL2 (q : ℂ)) (b.map R.equiv) ∈
      unitary (Matrix ι ι (OqSL2 (q : ℂ))))
    (a : UqSl2 (q : ℂ)) (v w : LadderModule (q : ℂ) m 1) :
    basisForm b (a • v) w = basisForm b v (star a • w) := by
  -- In `b`, the ladder action of `x` has the matrix of the paired action in the transported basis.
  have hX (x : UqSl2 (q : ℂ)) : LinearMap.toMatrix b b (LadderModule.rep (q : ℂ) m 1 x) =
      LinearMap.toMatrix (b.map R.equiv) (b.map R.equiv) (pairedAction hq β x) := by
    rw [toMatrix_pairedAction, R.hopfPairing_coefficientMatrix_map]
  have hrepr (x : UqSl2 (q : ℂ)) (u : LadderModule (q : ℂ) m 1) :
      ⇑(b.repr (x • u)) = LinearMap.toMatrix b b (LadderModule.rep (q : ℂ) m 1 x) *ᵥ
        ⇑(b.repr u) := by
    rw [LadderModule.smul_def, LinearMap.toMatrix_mulVec_repr]
  -- In coordinates, `basisForm b` is the dot product `star x ⬝ᵥ y`.
  rw [basisForm, toLinearMapₛₗ₂_one_apply, toLinearMapₛₗ₂_one_apply]
  simp only [starRingEnd_apply, ← Pi.star_apply ⇑(b.repr _), ← dotProduct.eq_1]
  rw [hrepr, hrepr, hX, hX, toMatrix_pairedAction_star hq β hβ _ hb, star_mulVec,
    dotProduct_mulVec]

/-- The metric making a basis with unitary transported coefficient matrix orthonormal is a
positive multiple of the invariant metric. -/
private theorem exists_basisForm_eq_smul (hβ : star (β : ℂ) = (q : ℂ)⁻¹ * (β : ℂ)⁻¹)
    (R : LadderComodule (q : ℂ) hq β m) (b : Basis ι ℂ (LadderModule (q : ℂ) m 1))
    (hb : Comodule.coefficientMatrix (C := OqSL2 (q : ℂ)) (b.map R.equiv) ∈
      unitary (Matrix ι ι (OqSL2 (q : ℂ)))) :
    ∃ s : ℝ, 0 < s ∧ basisForm b = (s : ℂ) • LadderModule.invariantForm q m := by
  -- A real parameter with `q - q⁻¹ ≠ 0` is generic, so invariant metrics are unique up to scalars.
  have hgen : IsGenericQuantumParameter (q : ℂ) :=
    (isGenericQuantumParameter_map_iff (f := Complex.ofRealHom) Complex.ofReal_injective).mpr
      (isGenericQuantumParameter_of_sub_inv_ne_zero (by exact_mod_cast hq))
  have hB := LadderModule.eq_smul_invariantForm hgen (basisForm b)
    (basisForm_smul hβ R b hb)
  set c := basisForm b (LadderModule.vec (q : ℂ) m 1 0) (LadderModule.vec (q : ℂ) m 1 0)
    with hc_def
  have hv : ⇑(b.repr (LadderModule.vec (q : ℂ) m 1 0)) ≠ 0 := by
    simp [LadderModule.vec_eq_zero_iff]
  have hc : 0 < c := by
    rw [hc_def, basisForm, toLinearMapₛₗ₂_one_apply]
    simp only [starRingEnd_apply, ← Pi.star_apply ⇑(b.repr _), ← dotProduct.eq_1]
    exact dotProduct_star_self_pos_iff.mpr hv
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hc
  refine ⟨c.re, hre, ?_⟩
  rw [hB]
  congr 1
  exact Complex.ext (by simp) (by simp [← him])

/-- A basis with unitary transported coefficient matrix is orthogonal for the invariant metric,
with all vectors of the same positive squared length. -/
private theorem exists_invariantForm_eq_of_mem_unitary (hβ : star (β : ℂ) = (q : ℂ)⁻¹ * (β : ℂ)⁻¹)
    (R : LadderComodule (q : ℂ) hq β m) (b : Basis ι ℂ (LadderModule (q : ℂ) m 1))
    (hb : Comodule.coefficientMatrix (C := OqSL2 (q : ℂ)) (b.map R.equiv) ∈
      unitary (Matrix ι ι (OqSL2 (q : ℂ)))) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, LadderModule.invariantForm q m (b i) (b j) =
      if i = j then (r : ℂ) else 0 := by
  obtain ⟨s, hs, hB⟩ := exists_basisForm_eq_smul hβ R b hb
  refine ⟨s⁻¹, inv_pos.mpr hs, fun i j ↦ ?_⟩
  have h := LinearMap.congr_fun₂ hB (b i) (b j)
  rw [basisForm, Matrix.toLinearMapₛₗ₂_apply_basis, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, Matrix.one_apply] at h
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [← inv_mul_cancel_left₀ hs' (LadderModule.invariantForm q m (b i) (b j)), ← h]
  split_ifs <;> simp

/-- **Unitary bases of a ladder comodule.** For real `q`, the coefficient matrix of a realization
of `L_m⁺` in the basis transported from a basis `b` of `L_m⁺` is unitary exactly when `b` is
orthogonal for the invariant metric, with all vectors of the same positive squared length. -/
theorem coefficientMatrix_map_mem_unitary_iff (hβ : star (β : ℂ) = (q : ℂ)⁻¹ * (β : ℂ)⁻¹)
    (R : LadderComodule (q : ℂ) hq β m) (b : Basis ι ℂ (LadderModule (q : ℂ) m 1)) :
    Comodule.coefficientMatrix (C := OqSL2 (q : ℂ)) (b.map R.equiv) ∈
        unitary (Matrix ι ι (OqSL2 (q : ℂ))) ↔
      ∃ r : ℝ, 0 < r ∧ ∀ i j, LadderModule.invariantForm q m (b i) (b j) =
        if i = j then (r : ℂ) else 0 := by
  refine ⟨exists_invariantForm_eq_of_mem_unitary hβ R b, ?_⟩
  rintro ⟨r, hr, hbr⟩
  -- The Haar functional of the compact-type core unitarizes the realization: some basis `c`
  -- has unitary coefficient matrix.
  let H := (nonempty_algebraicHaar (q : ℂ)).some
  obtain ⟨c, hc⟩ := Comodule.exists_basis_coefficientMatrix_mem_unitary
    H.isRightInvariantIntegral H.toLinearMap_ne_zero H.map_star_mul_self_nonneg (b.map R.equiv)
  set b' := c.map R.equiv.symm
  have hb' : b'.map R.equiv = c := by ext i; simp [b']
  obtain ⟨s, hs, hB⟩ := exists_basisForm_eq_smul hβ R b' (hb' ▸ hc)
  -- The change of basis `T` from `c` to the transported `b` satisfies `Tᴴ T = s r`, so
  -- `T / √(s r)` is unitary.
  have hT : c.toMatrix (b.map R.equiv) = b'.toMatrix b := by
    rw [← hb', Basis.toMatrix_map]
    congr 1
    ext i
    simp
  have hTT : (b'.toMatrix b)ᴴ * b'.toMatrix b = ((s * r : ℝ) : ℂ) • 1 := by
    have h := LinearMap.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix (basisForm b') b' b' b b
      LinearMap.id LinearMap.id
    have h1 : LinearMap.toMatrix₂ b' b' (basisForm b') = 1 := LinearMap.toMatrix₂_toLinearMapₛₗ₂ ..
    rw [LinearMap.toMatrix_id_eq_basis_toMatrix, h1, Matrix.mul_one, hB] at h
    rw [h]
    ext i j
    simp [hbr, Matrix.one_apply]
  have hsr : 0 < s * r := mul_pos hs hr
  set μ : ℂ := Complex.ofReal (Real.sqrt (s * r))⁻¹ with hμ_def
  have hμ : star μ * μ * ((s * r : ℝ) : ℂ) = 1 := by
    rw [hμ_def, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast show (Real.sqrt (s * r))⁻¹ * (Real.sqrt (s * r))⁻¹ * (s * r) = 1 by
      rw [← mul_inv, Real.mul_self_sqrt hsr.le, inv_mul_cancel₀ hsr.ne']
  have hP : (μ • b'.toMatrix b)ᴴ * (μ • b'.toMatrix b) = 1 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hTT, smul_smul, smul_smul, hμ,
      one_smul]
  refine (b.map R.equiv).coefficientMatrix_mem_unitary_of_smul_toMatrix_mem_unitary c hc μ ?_
  rw [hT]
  exact Matrix.mem_unitary_iff_conjTranspose.mpr ⟨hP, mul_eq_one_comm.mp hP⟩

/-- **Unitarity in the invariant metric.** For positive real `q`, the coefficient matrix
of a realization of `L_m⁺` in the basis `vⱼ / √hⱼ`, orthonormal for the invariant metric, is
unitary. -/
theorem coefficientMatrix_normalizedBasis_mem_unitary (hpos : 0 < q)
    (hβ : star (β : ℂ) = (q : ℂ)⁻¹ * (β : ℂ)⁻¹) (R : LadderComodule (q : ℂ) hq β m) :
    Comodule.coefficientMatrix (C := OqSL2 (q : ℂ))
        ((LadderModule.normalizedBasis hpos (by exact_mod_cast hq) m).map R.equiv) ∈
      unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) (OqSL2 (q : ℂ))) :=
  (coefficientMatrix_map_mem_unitary_iff hβ R _).mpr ⟨1, one_pos, fun i j ↦ by
    rw [LadderModule.invariantForm_normalizedBasis, Complex.ofReal_one]⟩

end LadderComodule

end TauCeti.UqSl2
