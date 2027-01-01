/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Normed.Module.FiniteDimension.Monomial
import TauCeti.Analysis.Normed.Module.Multilinear.Basis
import TauCeti.LinearAlgebra.Multilinear.Basis

/-!
# The Schwartz topology in coordinates

Let `b` be a basis of a finite-dimensional real normed space `E`, indexed by `Fin d`. For
multi-indices `α β : Fin d → ℕ`, the monomial `x ^ α` is `∏ i, b.repr x i ^ α i`, and the coordinate
partial derivative `∂ ^ β f` of a Schwartz function `f` is its iterated derivative
`∂^{b ∘ TauCeti.multiIndexWord β} f` along the basis vectors, each `b i` occurring `β i` times.
The classical seminorms of Schwartz space are

`p_{α,β}(f) = sup_x |x ^ α| ‖∂ ^ β f x‖` (`SchwartzMap.coordSeminorm`).

They define the same topology as the seminorms `sup_x ‖x‖ ^ k ‖D ^ n f x‖` of Mathlib
(`SchwartzMap.withSeminorms_coordSeminorm`), with explicit constants in both directions. Order by
order in the derivative:

* `p_{α,β}` is at most a constant times the seminorm of order `(|α|, |β|)`
  (`SchwartzMap.coordSeminorm_le_mul_seminorm`);
* the seminorm of order `(k, n)` is at most a constant times the sum of `p_{0,β}` and of
  `p_{k e_i,β}` over the coordinates `i`, where `k e_i` is the multi-index `Pi.single i k` and `β`
  runs through the multi-indices of the words of length `n`
  (`SchwartzMap.seminorm_le_mul_sum_coordSeminorm`). Thus only the weight `1` and the pure powers
  `|x_i| ^ k` of the coordinates are needed.

For the derivatives, an iterated derivative along a word of basis vectors depends only on the
multi-index of the word (`SchwartzMap.iteratedLineDerivOp_comp_eq_multiIndexWord`), and the
coordinate partial derivatives of order `n` span all iterated derivatives of order `n` along
constant vectors (`SchwartzMap.iteratedLineDerivOp_eq_sum_multiIndexWord`).
-/

public section

open LineDeriv TauCeti
open scoped SchwartzMap

namespace SchwartzMap

variable {𝕜 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {d : ℕ}

/-- The iterated derivative of a Schwartz function along a word in the vectors `v i` depends only on
the multi-index of the word. -/
theorem iteratedLineDerivOp_comp_eq_multiIndexWord {n : ℕ} (v : Fin d → E) (r : Fin n → Fin d)
    (f : 𝓢(E, F)) : ∂^{v ∘ r} f = ∂^{v ∘ multiIndexWord (wordMultiIndex r)} f := by
  ext x
  rw [iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDerivOp_eq_iteratedFDeriv,
    ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (mod_cast f.smooth _),
    ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (mod_cast f.smooth _),
    ← List.map_ofFn, ← List.map_ofFn,
    ((ofFn_perm_ofFn_multiIndexWord r).map v).iteratedFDerivAlong_eq
      (n := n) (mod_cast f.smooth _) (by simp)]

/-- The coordinate partial derivatives of order `n` span the iterated derivatives of order `n` along
constant vectors: `∂^{v} f` is the sum over the words `r` of length `n` of the products of
coordinates `∏ j, b.repr (v j) (r j)` times the partial derivative for the multi-index of `r`. -/
theorem iteratedLineDerivOp_eq_sum_multiIndexWord {n : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (v : Fin n → E) (f : 𝓢(E, F)) :
    ∂^{v} f = ∑ r : Fin n → Fin d,
      (∏ j, b.repr (v j) (r j)) • ∂^{b ∘ multiIndexWord (wordMultiIndex r)} f := by
  ext x
  simp_rw [← iteratedLineDerivOp_comp_eq_multiIndexWord]
  simpa [iteratedLineDerivOp_eq_iteratedFDeriv, Function.comp_def] using
    (iteratedFDeriv ℝ n f x).toMultilinearMap.apply_eq_sum_prod_repr_smul (fun _ ↦ b) v

variable [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (𝕜) in
/-- The seminorm `p_{α,β}(f) = sup_x |x ^ α| ‖∂ ^ β f x‖` on Schwartz space, for multi-indices
`α` and `β` and the coordinates of a basis `b`. It is the supremum seminorm of `x ^ α ∂ ^ β f`; see
`SchwartzMap.coordSeminorm_le_iff` for its characterization by pointwise bounds. -/
noncomputable def coordSeminorm (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) :
    Seminorm 𝕜 𝓢(E, F) :=
  (SchwartzMap.seminorm 𝕜 0 0).comp
    (smulLeftCLM F (fun x ↦ ((∏ i, b.repr x i ^ α i : ℝ) : 𝕜)) ∘L
      iteratedLineDerivOpCLM 𝕜 𝓢(E, F) (b ∘ multiIndexWord β)).toLinearMap

/-- The seminorm `p_{α,β}(f)` is the least upper bound of `|x ^ α| ‖∂ ^ β f x‖`. -/
theorem coordSeminorm_le_iff {b : Module.Basis (Fin d) ℝ E} {α β : Fin d → ℕ} {f : 𝓢(E, F)}
    {M : ℝ} : coordSeminorm 𝕜 b α β f ≤ M ↔
      ∀ x, |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖ ≤ M := by
  have : FiniteDimensional ℝ E := .of_basis b
  have hα : (fun x ↦ ((∏ i, b.repr x i ^ α i : ℝ) : 𝕜)).HasTemperateGrowth :=
    (RCLike.hasTemperateGrowth_ofReal 𝕜).comp <| Function.HasTemperateGrowth.prod _ fun i _ ↦
      (Function.HasTemperateGrowth.basis_repr .id b i).fun_pow _
  have key (x : E) : ‖smulLeftCLM F (fun x ↦ ((∏ i, b.repr x i ^ α i : ℝ) : 𝕜))
      (∂^{b ∘ multiIndexWord β} f) x‖ =
      |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖ := by
    rw [smulLeftCLM_apply_apply hα, norm_smul, RCLike.norm_ofReal]
  simp_rw [← key]
  refine ⟨fun h x ↦ (norm_le_seminorm 𝕜 _ x).trans h, fun h ↦ ?_⟩
  exact seminorm_le_bound 𝕜 0 0 _ ((norm_nonneg _).trans (h 0)) fun x ↦ by simpa using h x

variable (𝕜) in
/-- The seminorm `p_{α,β}(f)` bounds `|x ^ α| ‖∂ ^ β f x‖` at every point `x`. -/
theorem le_coordSeminorm (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) (f : 𝓢(E, F)) (x : E) :
    |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖ ≤ coordSeminorm 𝕜 b α β f :=
  coordSeminorm_le_iff.1 le_rfl x

/-- The seminorm `p_{α,β}` is at most a constant times the seminorm `sup_x ‖x‖ ^ k ‖D ^ n f x‖` with
`k = |α|` and `n = |β|`. -/
theorem coordSeminorm_le_mul_seminorm (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ)
    (f : 𝓢(E, F)) :
    coordSeminorm 𝕜 b α β f ≤ ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ (∑ i, α i) *
      (∏ i, ‖b i‖ ^ β i) * SchwartzMap.seminorm 𝕜 (∑ i, α i) (∑ i, β i) f := by
  refine coordSeminorm_le_iff.2 fun x ↦ ?_
  have hα := b.norm_prod_repr_pow_le x α
  rw [Real.norm_eq_abs, mul_pow] at hα
  have hβ : ‖(∂^{b ∘ multiIndexWord β} f) x‖ ≤
      ‖iteratedFDeriv ℝ (∑ i, β i) f x‖ * ∏ i, ‖b i‖ ^ β i := by
    rw [iteratedLineDerivOp_eq_iteratedFDeriv, ← prod_multiIndexWord β fun i ↦ ‖b i‖]
    exact (iteratedFDeriv ℝ _ f x).le_opNorm _
  calc |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖
      ≤ (‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ (∑ i, α i) * ‖x‖ ^ (∑ i, α i)) *
        (‖iteratedFDeriv ℝ (∑ i, β i) f x‖ * ∏ i, ‖b i‖ ^ β i) := by gcongr
    _ = ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ (∑ i, α i) * (∏ i, ‖b i‖ ^ β i) *
        (‖x‖ ^ (∑ i, α i) * ‖iteratedFDeriv ℝ (∑ i, β i) f x‖) := by ring
    _ ≤ _ := by gcongr; exact le_seminorm 𝕜 _ _ f x

/-- The seminorm `sup_x ‖x‖ ^ k ‖D ^ n f x‖` is at most a constant times the sum, over the
multi-indices `β` of the words of length `n`, of `p_{0,β}` and of `‖b i‖ ^ k p_{k e_i,β}` for all
coordinates `i`, where `k e_i` is `Pi.single i k`. -/
theorem seminorm_le_mul_sum_coordSeminorm (b : Module.Basis (Fin d) ℝ E) (k n : ℕ) (f : 𝓢(E, F)) :
    SchwartzMap.seminorm 𝕜 k n f ≤
      (d + 1) ^ (k - 1) * ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ n *
        ∑ r : Fin n → Fin d, (coordSeminorm 𝕜 b 0 (wordMultiIndex r) f +
          ∑ i, ‖b i‖ ^ k * coordSeminorm 𝕜 b (Pi.single i k) (wordMultiIndex r) f) := by
  refine seminorm_le_bound 𝕜 k n f (by positivity) fun x ↦ ?_
  have hk : ‖x‖ ^ k ≤ (d + 1) ^ (k - 1) * (1 + ∑ i, (‖b i‖ * ‖b.repr x i‖) ^ k) := by
    refine (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k).trans ?_
    simpa using b.one_add_norm_pow_le x k
  have hn := (iteratedFDeriv ℝ n f x).opNorm_le_prod_mul_sum_norm_apply_basis fun _ ↦ b
  rw [Fin.prod_const] at hn
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
      ≤ ((d + 1) ^ (k - 1) * (1 + ∑ i, (‖b i‖ * ‖b.repr x i‖) ^ k)) *
        (‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ n *
          ∑ r : Fin n → Fin d, ‖iteratedFDeriv ℝ n f x fun j ↦ b (r j)‖) := by gcongr
    _ = (d + 1) ^ (k - 1) * ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ n *
        ∑ r : Fin n → Fin d, (1 + ∑ i, (‖b i‖ * ‖b.repr x i‖) ^ k) *
          ‖(∂^{b ∘ multiIndexWord (wordMultiIndex r)} f) x‖ := by
        simp_rw [← iteratedLineDerivOp_comp_eq_multiIndexWord,
          iteratedLineDerivOp_eq_iteratedFDeriv, ← Finset.mul_sum, Function.comp_def]
        ring
    _ ≤ _ := by
        gcongr with r
        rw [add_mul, one_mul, Finset.sum_mul]
        refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
        · simpa using le_coordSeminorm 𝕜 b 0 (wordMultiIndex r) f x
        · rw [mul_pow, mul_assoc]
          gcongr
          simpa [Pi.single_apply, pow_ite] using
            le_coordSeminorm 𝕜 b (Pi.single i k) (wordMultiIndex r) f x

variable (𝕜 F) in
/-- The seminorms `p_{α,β}(f) = sup_x |x ^ α| ‖∂ ^ β f x‖`, for all multi-indices `α` and `β` in the
coordinates of a basis `b`, define the topology of Schwartz space. -/
theorem withSeminorms_coordSeminorm (b : Module.Basis (Fin d) ℝ E) :
    WithSeminorms fun m : (Fin d → ℕ) × (Fin d → ℕ) ↦
      (coordSeminorm 𝕜 b m.1 m.2 : Seminorm 𝕜 𝓢(E, F)) := by
  classical
  refine (schwartz_withSeminorms 𝕜 E F).congr (Seminorm.IsBounded.of_real fun m ↦ ?_)
    (Seminorm.IsBounded.of_real fun ⟨k, n⟩ ↦ ?_)
  · refine ⟨{(∑ i, m.1 i, ∑ i, m.2 i)}, ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ (∑ i, m.1 i) *
      (∏ i, ‖b i‖ ^ m.2 i), fun f ↦ ?_⟩
    simpa using coordSeminorm_le_mul_seminorm b m.1 m.2 f
  · -- The weights `1` and `x_i ^ k`, and the multi-indices of the words of length `n`.
    let s : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
      insert 0 (Finset.univ.image fun i ↦ Pi.single i k) ×ˢ
        Finset.univ.image fun r : Fin n → Fin d ↦ wordMultiIndex r
    refine ⟨s, (d + 1) ^ (k - 1) * ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ n *
      ∑ _r : Fin n → Fin d, (1 + ∑ i, ‖b i‖ ^ k), fun f ↦ ?_⟩
    let p (m : (Fin d → ℕ) × (Fin d → ℕ)) : Seminorm 𝕜 𝓢(E, F) := coordSeminorm 𝕜 b m.1 m.2
    have hs (m : (Fin d → ℕ) × (Fin d → ℕ)) (hm : m ∈ s) : p m f ≤ s.sup p f :=
      Seminorm.le_finset_sup_apply hm
    refine (seminorm_le_mul_sum_coordSeminorm b k n f).trans ?_
    rw [mul_assoc _ (∑ _r : Fin n → Fin d, _), Finset.sum_mul]
    gcongr with r
    rw [add_mul, one_mul, Finset.sum_mul]
    gcongr with i
    · exact hs (0, wordMultiIndex r) (by simp [s])
    · exact hs (Pi.single i k, wordMultiIndex r) (by simp [s])

end SchwartzMap
