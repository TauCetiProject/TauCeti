/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Discriminant.Height
public import TauCeti.NumberTheory.LocalField.Discriminant.Integral
public import TauCeti.NumberTheory.LocalField.Herbrand.Means
public import TauCeti.NumberTheory.LocalField.Herbrand.VertexField

/-!
# The means of the Swan slopes are the means of the vertex fields

Let `L/K` be a finite separable extension of nonarchimedean local fields inside a finite Galois
extension `M/K`, with Swan slopes `s_1 ≤ ⋯ ≤ s_w` and residue characteristic `p`. The mean
`m(L/K) = H(L/K) / e(L/K)` is the normalized height. With `f` the residue degree and `e` the
ramification index of `L/K`, the discriminant exponent is `c = f (e - 1 + e m(L/K))`, in which the
wild contribution is `f e m(L/K)`. This file identifies `m(L/K)` with the last mean
`m_w = ∑_{j ≤ w} (p - 1) s_j / p^{w+1-j}` of the Swan slopes (`TauCeti.slopeMean`).

The earlier means `m_k` have the same meaning for the vertex fields of `L/K`
(`TauCeti.NumberTheory.LocalField.Herbrand.VertexField`): if `s_k < v ≤ s_{k+1}`, the fixed field
`E ⊆ L` of `G^v H`, where `G = Gal(M/K)` and `H = Gal(M/L)`, has mean `m_k`.

## Main results

* `TauCeti.mean_eq_slopeMean`: `m(L/K) = m_w`.
* `TauCeti.natCast_height_eq_ramificationIndex_mul_slopeMean`: the **height identity**
  `H(L/K) = e(L/K) m_w`.
* `TauCeti.mean_eq_slopeMean_of_embeddingSubgroup_eq`: the mean of a vertex field is `m_k`.

## References

* J. W. Jones and D. P. Roberts, *A database of local fields*, J. Symbolic Comput. 41 (2006),
  80–97 (arXiv:math/0309309), §§3–4.
* The LMFDB Collaboration, *The L-functions and modular forms database*, local-field knowls
  `lf.herbrand_invariant` and `lf.means`.
-/

public section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification

namespace TauCeti

variable (K L M : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K M] [Module.Finite K M] [IsGalois K M]

/-! ### The mean is the last mean of the Swan slopes -/

/-- **The mean of `L/K` is the last mean of its Swan slopes.** For a separable extension `L/K`
inside a finite Galois extension `M/K`, `m(L/K) = ∑_{1 ≤ j ≤ w} (p - 1) s_j / p ^ (w + 1 - j)`,
where `s_1 ≤ ⋯ ≤ s_w` are the Swan slopes of `L/K` and `p = ringChar 𝓀[K]`. -/
theorem mean_eq_slopeMean [Algebra.IsSeparable K L] :
    mean K L =
      slopeMean (ringChar 𝓀[K]) (swanSlope K L M) (wildRamificationExponent K L) := by
  have hf : (inertiaDegree K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 inertiaDegree_pos.ne'
  have he : (ramificationIndex K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ramificationIndex_pos.ne'
  have hsum : (slopeMean (ringChar 𝓀[K]) (swanSlope K L M) (wildRamificationExponent K L) : ℝ) =
      ∑ i : Fin (artinSlopeList K L M).length, ((ringChar 𝓀[K] : ℝ) - 1) *
        ((artinSlopeList K L M).get i - 1) /
          (ringChar 𝓀[K] : ℝ) ^ ((artinSlopeList K L M).length - i.val) := by
    rw [slopeMean_def, ← length_artinSlopeList K L M, Finset.sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.get_eq_getElem, getElem_artinSlopeList, add_sub_cancel_right]
  have hc := congrArg ((↑) : ℚ → ℝ) (natCast_discriminantExponent_eq_inertiaDegree_mul_mean K L)
  push_cast at hc
  rw [discriminantExponent_eq_sum_artinSlopeList K L M, ← hsum, mul_add, mul_assoc,
    add_right_inj, mul_right_inj' hf, mul_right_inj' he] at hc
  exact_mod_cast hc.symm

/-- **The height identity.** For a separable extension `L/K` inside a finite Galois extension
`M/K`, `H(L/K) = e(L/K) m_w`, where `m_w` is the last mean of the Swan slopes of `L/K`. -/
theorem natCast_height_eq_ramificationIndex_mul_slopeMean [Algebra.IsSeparable K L] :
    (height K L : ℚ) = ramificationIndex K L *
      slopeMean (ringChar 𝓀[K]) (swanSlope K L M) (wildRamificationExponent K L) := by
  rw [← mean_eq_slopeMean K L M, ramificationIndex_mul_mean]

/-! ### Vertex fields -/

section VertexField

variable {K L M}
variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [ValuativeExtension K E] [Algebra E M] [IsScalarTower K E M]
  {v : RamificationIndexDomain}

/-- **The `k`-th mean of `L/K` is the mean of its `k`-th vertex field.** If `Gal(M/E) = G^v H` with
`v` in `(s_k, s_{k+1}]`, or in `(s_w, ∞)` for `k = w`, then
`m(E/K) = m_k = ∑_{1 ≤ j ≤ k} (p - 1) s_j / p ^ (k + 1 - j)`, for the Swan slopes `s_j` of `L/K`. -/
theorem mean_eq_slopeMean_of_embeddingSubgroup_eq [Algebra.IsSeparable K E]
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    {k : ℕ} (hk : k ≤ wildRamificationExponent K L) (hv₁ : (swanSlope K L M k : ℝ) < v)
    (hv₂ : k < wildRamificationExponent K L → (v : ℝ) ≤ swanSlope K L M (k + 1)) :
    mean K E = slopeMean (ringChar 𝓀[K]) (swanSlope K L M) k := by
  have hw : wildRamificationExponent K E = k :=
    (wildRamificationExponent_of_embeddingSubgroup_eq hE).trans
      (countP_swanSlopes_lt_eq K L M hk hv₁ hv₂)
  rw [mean_eq_slopeMean K E M, hw, slopeMean_def, slopeMean_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [swanSlope_of_embeddingSubgroup_eq hE (hw ▸ Finset.mem_range.1 hj)]

end VertexField

end TauCeti
