/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent

/-!
# Conjugation of the Bessel unipotent group by a diagonal isometry

Let `D` be an isometry of the split form whose matrix and whose inverse's matrix are diagonal.
Conjugation by `D` scales the entry `(f_a, f_{a+1})` of an isometry `v` by the two diagonal
entries (`TauCeti.besselSimpleRootSum_conj_diagonal`), and it maps the Bessel unipotent group
`besselU ϱ T` into itself (`TauCeti.conj_mem_besselU_of_diagonal`). The quotients `w_q⁻¹ w_p` of two
split Weyl elements of the same length are such isometries
(`TauCeti.coe_inv_splitWeylElement_mul_splitWeylElement`). For `j ≤ a + 1` and `s` in the
Heisenberg group `𝒩_a` of floor `a`, conjugation by the quotient of two Weyl elements of length `j`
multiplies the sum `σ₀(s)` of the entries just above the diagonal of the frame block
(`TauCeti.besselSimpleRootSum`) by `p_a / q_a` if `a < j`, and by `1` otherwise
(`TauCeti.besselSimpleRootSum_conj_inv_splitWeylElement_mul_splitWeylElement`). This gives the
frequency on `𝒩_a` of a character twisted by such a quotient
(`TauCeti.besselSimpleRootSum_conj_inv_splitWeylElement_mul_splitWeylElement_sub_besselSimpleRootSum_pow`).

## Attribution

The statements on the quotients `w_q⁻¹ w_p` and `𝒩_a` are adapted from
leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), file `src/New/Spanning/Frames/QuadricPlancherel.lean`
(`New.Floors.Gauge.simpleRootSum_weylRatio_conj`).
-/

@[expose] public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- Let `D` be an isometry whose matrix and whose inverse's matrix are diagonal, with diagonals `d`
and `d'`. Then the simple root sum of `D v D⁻¹` is `∑_a d(f_a) v(f_a, f_{a+1}) d'(f_{a+1})`. -/
theorem besselSimpleRootSum_conj_diagonal {D : unitaryGroupOf (splitGram ϱ T)}
    {d d' : BesselIndex ϱ κ → R}
    (hD : ((D : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      diagonal d)
    (hD' : (((D⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) = diagonal d')
    (v : unitaryGroupOf (splitGram ϱ T)) :
    besselSimpleRootSum (D * v * D⁻¹) = ∑ a : Fin ϱ, d (besselFrame a.castSucc) *
      ((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (besselFrame a.castSucc) (besselFrame a.succ) * d' (besselFrame a.succ) := by
  rw [besselSimpleRootSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, hD, hD',
    mul_diagonal, diagonal_mul]

/-- Conjugation by an isometry whose inverse has a diagonal matrix maps `besselU ϱ T` into
itself. -/
theorem conj_mem_besselU_of_diagonal {D u : unitaryGroupOf (splitGram ϱ T)}
    {d' : BesselIndex ϱ κ → R}
    (hD' : (((D⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) = diagonal d')
    (hu : u ∈ besselU ϱ T) : D * u * D⁻¹ ∈ besselU ϱ T := by
  have h_tri : ((D⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) ∈
      blockTriangularGroup R (splitLevel (ϱ := ϱ) (μ := κ ⊕ Unit)) := by
    rw [mem_blockTriangularGroup_iff, hD']
    exact blockTriangular_diagonal d'
  exact (Subgroup.mem_normalizer_iff.1
    (inv_mem_iff.1 (mem_normalizer_besselU_of_mem_blockTriangularGroup h_tri)) u).1 hu

/-- Let `j ≤ a + 1` and `s ∈ 𝒩_a`. Conjugation by the quotient `w_q⁻¹ w_p` of two Weyl elements
of length `j` multiplies the sum `σ₀(s)` of the entries just above the diagonal of the frame block
by `p_a / q_a` if `a < j`, and by `1` otherwise. -/
theorem besselSimpleRootSum_conj_inv_splitWeylElement_mul_splitWeylElement {j : ℕ} {a : Fin ϱ}
    (hj : j ≤ a + 1) (p q : Fin ϱ → Rˣ) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorUnipotent ϱ T a) :
    besselSimpleRootSum ((splitWeylElement j q T)⁻¹ * splitWeylElement j p T * s *
        ((splitWeylElement j q T)⁻¹ * splitWeylElement j p T)⁻¹) =
      (if (a : ℕ) < j then ((p a / q a : Rˣ) : R) else 1) * besselSimpleRootSum s := by
  have hD' : ((((splitWeylElement j q T)⁻¹ * splitWeylElement j p T)⁻¹ :
      unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R).val =
        diagonal (splitWeylRatio j q p) := by
    rw [_root_.mul_inv_rev, inv_inv, coe_inv_splitWeylElement_mul_splitWeylElement j q T p]
  -- the diagonal entry of `w_p⁻¹ w_q` at `f_{a+1}` is `1`, as `f_{a+1}` is not exchanged
  have h_succ : splitWeylRatio j q p (besselFrame (κ := κ) a.succ) = 1 := by
    rcases Fin.eq_castSucc_or_eq_last a.succ with ⟨c, hc⟩ | hc
    · have hc' : (c : ℕ) = a + 1 := by simpa using (congrArg Fin.val hc).symm
      rw [hc, besselFrame_castSucc, splitWeylRatio_inl]
      exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
    · rw [hc, besselFrame_last]
      exact splitWeylRatio_middle j q p _
  rw [besselSimpleRootSum_conj_diagonal
    (coe_inv_splitWeylElement_mul_splitWeylElement j p T q) hD',
    Finset.sum_eq_single a (fun b _ hba ↦ by
      rw [apply_besselFrame_castSucc_besselFrame_succ_eq_zero_of_mem_floorUnipotent_of_ne hs hba,
        mul_zero, zero_mul]) (by simp),
    besselSimpleRootSum_of_mem_floorUnipotent hs, h_succ, mul_one, besselFrame_castSucc,
    splitWeylRatio_inl]

/-- **The frequency of a quotient of Weyl elements.** Let `j ≤ a + 1`, let `w = w_q⁻¹ w_p` be the
quotient of two Weyl elements of length `j`, and let `σ₀` be the sum of the entries just above the
diagonal of the frame block. For `s ∈ 𝒩_a`, `σ₀(w s w⁻¹) - σ₀(s^ε)` is `(p_a / q_a - ε) σ₀(s)` if
`a < j`, and `(1 - ε) σ₀(s)` otherwise. -/
theorem
  besselSimpleRootSum_conj_inv_splitWeylElement_mul_splitWeylElement_sub_besselSimpleRootSum_pow
    {j : ℕ} {a : Fin ϱ} (hj : j ≤ a + 1) (p q : Fin ϱ → Rˣ) (ε : ℕ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a) :
    besselSimpleRootSum ((splitWeylElement j q T)⁻¹ * splitWeylElement j p T * s *
        ((splitWeylElement j q T)⁻¹ * splitWeylElement j p T)⁻¹) - besselSimpleRootSum (s ^ ε) =
      ((if (a : ℕ) < j then ((p a / q a : Rˣ) : R) else 1) - ε) * besselSimpleRootSum s := by
  rw [besselSimpleRootSum_conj_inv_splitWeylElement_mul_splitWeylElement hj p q hs,
    besselSimpleRootSum_pow (unipotentBelow_le_partialUnitriangularSubgroup _ _
      (mem_floorUnipotent.1 hs).2)]
  ring

end TauCeti
