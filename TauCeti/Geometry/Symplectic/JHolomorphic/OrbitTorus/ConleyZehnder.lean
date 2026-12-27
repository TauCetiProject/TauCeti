/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Parity
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight
import TauCeti.Data.SignType.Parity
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex

/-!
# Four-twist labels of orbit tori from Conley–Zehnder indices

Let `φ` be an area-preserving diffeomorphism of a closed surface and `γ` a periodic orbit of `φ`
with linearized return map `B`, a real symplectic `2 × 2` matrix, read in the coordinates
`Fin 1 ⊕ Fin 1` of `TauCeti.GLSymplectic`. In a symplectic trivialization of the tangent bundle
along the orbit, the linearized flow of the suspension along `γ` traversed `k` times is a path of
symplectic matrices from the identity to `B ^ k`, and its Conley–Zehnder index `CZ(γᵏ)` is an
integer whenever `B ^ k` has no eigenvalue `1`. The parity of the index is the Lefschetz sign of
the fixed point of the `k`-th iterate of the return map,

`sign det (1 - B ^ k) = (-1) ^ (1 - CZ(γᵏ))`

(`TauCeti.GLSymplectic.sign_det_one_sub_eq_negOnePow`), so it depends only on the endpoint
`B ^ k`, not on the path. This file expresses the four-twist label of the orbit torus `S¹ × γ`
and its local series through these indices.

The determinant signs that the return map prescribes on the sign characters of the orbit torus
(`TauCeti.orbitTorusTwistSign`) are `sgn det (1 - B)` on the trivial character and
`sgn det (1 + B)` on the character nontrivial on `γ` only. Since
`det (1 - B ^ 2) = det (1 - B) det (1 + B)`, both are read off from the indices `CZ(γ)` and
`CZ(γ²)` of the orbit and its double:

* the untwisted sign is `(-1) ^ (1 - CZ(γ))`, so it is positive exactly when `CZ(γ)` is odd
  (`TauCeti.orbitTorusTwistSign_zero_eq_negOnePow`);
* the twist label is `1` when `CZ(γ) + CZ(γ²)` is odd and `0` otherwise
  (`TauCeti.twistLabel_orbitTorusTwistSign_eq_ite_odd`).

In particular the positive hyperbolic orbits, of label `(-, 0)`, are those of even index
(`TauCeti.GLSymplectic.two_lt_trace_iff_even_conleyZehnderIndex_fin_one`), while the elliptic
and negative hyperbolic orbits have odd index, and a negative hyperbolic orbit is told apart from
an elliptic one by the parity of `CZ(γ) + CZ(γ²)`.

**The local zeta factor.** When every iterate of `B` is nondegenerate, the local series
`f = f_(σ, i)` of the orbit torus, with `σ = (CZ(γ) odd)` and `i` the parity of `CZ(γ) + CZ(γ²)`,
satisfies

`t f'(t) = f(t) ∑_{k ≥ 1} (-1) ^ (1 - CZ(γᵏ)) t ^ k`

(`TauCeti.X_mul_derivative_torusWeightSeries_of_conleyZehnderIndex_eq`). Over `ℚ` this says that
`log f = ∑_{k ≥ 1} (-1) ^ (1 - CZ(γᵏ)) t ^ k / k`: the local series of the label prescribed by
`det (1 ∓ B)` is the factor of the orbit in the dynamical zeta function, with each iterate counted
by the parity of its Conley–Zehnder index. This is the form of the local factors in which the
indices of the orbits, rather than the determinant signs of their return maps, enter the comparison
of the curve count of `S¹ × Y_φ` with the zeta function of `φ`.

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the statements here are about
the label that the signs of `det (1 ∓ B)` prescribe. For the return map of a closed orbit, this is
the label defined by the determinant signs of the twisted normal operators of the orbit torus when
the vertical restriction of the block almost complex structure does not depend on `s` along the
torus (`TauCeti.Geometry.Symplectic.Manifold.Suspension.OrbitTorus.Label`); for other block
structures this comparison is not done. That the index `CZ` used here agrees with the convention
`CZ = -μ_RS` in the trivialization of the suspension is not proved here.

## Main results

* `TauCeti.orbitTorusTwistSign_zero_eq_negOnePow`: the untwisted sign of the orbit torus is
  `(-1) ^ (1 - CZ(γ))`.
* `TauCeti.twistLabel_orbitTorusTwistSign_eq_ite_odd`: its twist label is the parity of
  `CZ(γ) + CZ(γ²)`.
* `TauCeti.X_mul_derivative_torusWeightSeries_of_conleyZehnderIndex_eq`: the logarithmic
  derivative of the local series is `∑_{k ≥ 1} (-1) ^ (1 - CZ(γᵏ)) t ^ k`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Section 2.4.
-/

public section

open PowerSeries Matrix

namespace TauCeti

variable {B : GLSymplectic (Fin 1) ℝ}

/-- **The untwisted sign of an orbit torus is the parity of the index.** If a path `γ` of
symplectic matrices from the identity to the return map `B`, without the eigenvalue `1`, has
Conley–Zehnder index the integer `k`, then the sign of the orbit torus on the trivial character is
`(-1) ^ (1 - k)`: positive exactly when `k` is odd. -/
theorem orbitTorusTwistSign_zero_eq_negOnePow (γ : Path 1 B)
    (hB : (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠ 0)
    {k : ℤ} (hk : GLSymplectic.conleyZehnderIndex γ = k) :
    (orbitTorusTwistSign (reindex finSumFinEquiv finSumFinEquiv
        ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) 0 : ℤ) =
      (1 - k).negOnePow := by
  rw [orbitTorusTwistSign_zero, det_one_sub_reindex,
    GLSymplectic.sign_det_one_sub_eq_negOnePow γ hB hk, Fintype.card_fin, Nat.cast_one]

/-- **The twist label of an orbit torus is the parity of `CZ(γ) + CZ(γ²)`.** If paths of
symplectic matrices from the identity to the return map `B` and to `B ^ 2`, where `B ^ 2` has no
eigenvalue `1`, have Conley–Zehnder indices the integers `k₁` and `k₂`, then the twist label of the
signs of the orbit torus is `1` when `k₁ + k₂` is odd and `0` when it is even. -/
theorem twistLabel_orbitTorusTwistSign_eq_ite_odd (γ₁ : Path 1 B) (γ₂ : Path 1 (B ^ 2))
    (hB : (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ^ 2).det ≠ 0)
    {k₁ k₂ : ℤ} (h₁ : GLSymplectic.conleyZehnderIndex γ₁ = k₁)
    (h₂ : GLSymplectic.conleyZehnderIndex γ₂ = k₂) :
    twistLabel (by simp) (orbitTorusTwistSign (reindex finSumFinEquiv finSumFinEquiv
        ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))) =
      if Odd (k₁ + k₂) then 1 else 0 := by
  have hs := GLSymplectic.sign_det_one_add_eq_negOnePow γ₁ γ₂ hB h₁ h₂
  have hiff : (1 + ((B : GL (Fin 1 ⊕ Fin 1) ℝ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det < 0 ↔ Odd (k₁ + k₂) := by
    rw [← sign_eq_neg_one_iff, SignType.eq_neg_one_iff_odd_of_coe_eq_negOnePow hs]
  simp only [twistLabel_orbitTorusTwistSign, det_one_add_reindex, hiff]

/-- **Orbit-torus weights are local zeta factors, with the label from Conley–Zehnder indices.**
Let `γ k` be paths of symplectic matrices from the identity to the iterates `B ^ k` of the return
map, all nondegenerate, with Conley–Zehnder indices the integers `c k` for `k ≥ 1`. Then the local
series `f = f_(σ, i)` with `σ = (c 1 odd)` and `i` the parity of `c 1 + c 2` satisfies
`t f' = f ∑_{k ≥ 1} (-1) ^ (1 - c k) t ^ k`. -/
theorem X_mul_derivative_torusWeightSeries_of_conleyZehnderIndex_eq
    (γ : ∀ k : ℕ, Path 1 (B ^ k)) {c : ℕ → ℤ}
    (hc : ∀ k ≠ 0, GLSymplectic.conleyZehnderIndex (γ k) = c k)
    (hB : ∀ k ≠ 0, (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ^ k).det ≠ 0) :
    X * d⁄dX (torusWeightSeries (decide (Odd (c 1))) (if Odd (c 1 + c 2) then 1 else 0)) =
      torusWeightSeries (decide (Odd (c 1))) (if Odd (c 1 + c 2) then 1 else 0) *
        mk fun k ↦ if k = 0 then 0 else ((1 - c k).negOnePow : ℤ) := by
  set M := ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
  have hpow (k : ℕ) :
      (((B ^ k : GLSymplectic (Fin 1) ℝ) : GL (Fin 1 ⊕ Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = M ^ k := by
    simp [M]
  have hP (k : ℕ) (hk : k ≠ 0) : (1 - reindex finSumFinEquiv finSumFinEquiv M ^ k).det ≠ 0 := by
    rw [det_one_sub_reindex_pow]
    exact hB k hk
  have hdet : (reindex finSumFinEquiv finSumFinEquiv M).det = 1 := by
    rw [det_reindex_self]
    exact SymplecticGroup.det_eq_one (GLSymplectic.mem_iff_mem_symplecticGroup.1 B.property)
  have h₁ : GLSymplectic.conleyZehnderIndex ((γ 1).cast rfl (pow_one B).symm) = c 1 := by
    rw [GLSymplectic.conleyZehnderIndex_cast, hc 1 one_ne_zero]
  have hσ : orbitTorusTwistSign (reindex finSumFinEquiv finSumFinEquiv M) 0 = 1 ↔ Odd (c 1) := by
    have hs := orbitTorusTwistSign_zero_eq_negOnePow _ (by simpa using hB 1 one_ne_zero) h₁
    rw [SignType.eq_one_iff_even_of_coe_eq_negOnePow hs]
    simp [Int.even_sub, parity_simps]
  have key := X_mul_derivative_torusWeightSeries_orbitTorusTwistSign hdet hP
  rw [decide_eq_decide.2 hσ, twistLabel_orbitTorusTwistSign_eq_ite_odd _ (γ 2)
    (hB 2 two_ne_zero) h₁ (hc 2 two_ne_zero)] at key
  rw [key]
  congr 2
  ext k
  split_ifs with hk
  · rfl
  · have hs := GLSymplectic.sign_det_one_sub_eq_negOnePow (γ k) (by rw [hpow]; exact hB k hk)
      (hc k hk)
    rw [hpow, Fintype.card_fin, Nat.cast_one] at hs
    rw [det_one_sub_reindex_pow, hs]

end TauCeti
