/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.Normed.Module.Alternating.Dual
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Comass of forms and mass of `k`-vectors

Let `E` be a finite-dimensional real inner product space. Mathlib equips the `k`-vectors
`⋀[ℝ]^k E` with the Gram inner product, `⟪v₁ ∧ ⋯ ∧ vₖ, w₁ ∧ ⋯ ∧ wₖ⟫ = det ⟪vⱼ, wᵢ⟫`, so that
`‖v₁ ∧ ⋯ ∧ vₖ‖` is the `k`-dimensional volume of the parallelepiped spanned by the `vᵢ`. This file
relates that norm to the two norms of geometric measure theory.

* The *comass* of a form `ω : E [⋀^Fin k]→L[ℝ] F` is the supremum of `‖ω v‖` over the families `v`
  whose wedge `v₁ ∧ ⋯ ∧ vₖ` has norm at most one. It is the native operator norm of `ω`:
  `ContinuousAlternatingMap.opNorm_le_iff_le_mul_norm_ιMulti`. One direction is Hadamard's
  inequality `exteriorPower.norm_ιMulti_le_prod_norm`; the other writes `v` in an orthonormal
  basis of its span, where `ω` is a multiple of the determinant. Thus the operator norm used for
  the mass of currents is Federer's comass, and no second norm on forms is needed.
* The *mass* of a `k`-vector `ξ` is the dual norm of the comass: the norm of `ξ` as a functional
  on forms, through `exteriorPower.formDualEquiv`. It agrees with the inner product norm on
  wedges of vectors (`exteriorPower.norm_formDualEquiv_ιMulti`) and is compared with it in general
  by
  `‖ξ‖ ≤ ‖ξ‖_mass ≤ √(n choose k) ‖ξ‖` with `n = finrank ℝ E`
  (`exteriorPower.norm_le_norm_formDualEquiv`, `exteriorPower.norm_formDualEquiv_le`). Dually the
  comass of the form `v ↦ ⟪η, v₁ ∧ ⋯ ∧ vₖ⟫` is at most `‖η‖`
  (`TauCeti.norm_alternatingFormEquiv_le`), with equality for simple `η` and in degree one.
* The *Hilbert norm* of a real form `φ` is `√⟨φ, φ⟩` for the pointwise inner product of forms
  `TauCeti.alternatingFormInner`, the norm of the `k`-vector representing `φ`. It is comparable
  with the comass by `‖φ‖ ≤ √⟨φ, φ⟩ ≤ √(n choose k) ‖φ‖`: the lower bound is the previous item,
  and the upper bound bounds `‖η‖² = ⟪η, η⟫` by the mass of `η` times the comass of its form.

## Main results

* `ContinuousAlternatingMap.le_opNorm_mul_norm_ιMulti`: `‖ω v‖ ≤ ‖ω‖ * ‖v₁ ∧ ⋯ ∧ vₖ‖`.
* `ContinuousAlternatingMap.opNorm_le_iff_le_mul_norm_ιMulti`: the operator norm is the comass.
* `ContinuousAlternatingMap.norm_eq_norm_apply_orthonormalBasis`: the comass of a top-degree form
  is the norm of its value on an orthonormal basis, over `ℝ` or `ℂ`.
* `ContinuousAlternatingMap.norm_apply_eq_norm_apply_orthonormalBasis_span`: a form has values of
  the same norm on an orthonormal family and on any orthonormal basis of its span.
* `exteriorPower.norm_formDualEquiv_ιMulti`: the mass of a wedge of vectors is its volume.
* `exteriorPower.formVectorPairing`: the pairing of forms with `k`-vectors as a continuous bilinear
  map.
* `exteriorPower.norm_le_norm_formDualEquiv`, `exteriorPower.norm_formDualEquiv_le`: the mass of
  `k`-vectors is comparable with the inner product norm.
* `TauCeti.norm_alternatingFormEquiv_ιMulti`, `TauCeti.norm_alternatingFormEquiv_one`: the comass
  of the form of a simple `k`-vector, or of any `1`-vector, is its norm.
* `ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one`: in degree one, the Hilbert norm of
  a real form is its comass.
* `ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self`,
  `ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le`: comass and Hilbert norm of real
  forms are comparable, `‖φ‖ ≤ √⟨φ, φ⟩ ≤ √(n choose k) ‖φ‖`.
* `ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le`: a bound
  `|φ(u, w)| ≤ B |u| |w|` of a two-form gives `√⟨φ, φ⟩ ≤ √(n choose 2) B`. In dimension four this
  is `ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_sqrt_six_mul`: `√⟨φ, φ⟩ ≤ √6 B`.

## References

* H. Federer, *Geometric Measure Theory*, §1.8.1.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContinuousAlternatingMap

/-- **The comass of a top-degree form** is the norm of its value on any orthonormal basis `b`.
In particular a real top-degree form has comass `|ω b|`. -/
theorem norm_eq_norm_apply_orthonormalBasis {ι : Type*} [Fintype ι] (ω : E [⋀^ι]→L[𝕜] F)
    (b : OrthonormalBasis ι 𝕜 E) : ‖ω‖ = ‖ω b‖ := by
  classical
  refine le_antisymm (ω.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_) ?_
  · obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' 𝕜 (ω v)
    have hgb : ‖g (ω b)‖ ≤ ‖ω b‖ :=
      (g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
    calc ‖ω v‖ = ‖g (ω v)‖ := by simp [hgv]
      _ = ‖b.toBasis.det v‖ * ‖g (ω b)‖ := by
        rw [← norm_mul]
        simpa using congrArg norm
          ((g.compContinuousAlternatingMap ω).apply_eq_det_mul b.toBasis v)
      _ ≤ ‖ω b‖ * ∏ i, ‖v i‖ := by
        rw [mul_comm]
        gcongr
        exact b.norm_det_le_prod_norm v
  · simpa [b.norm_eq_one] using ω.le_opNorm b

end ContinuousAlternatingMap

end RCLike

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace ContinuousAlternatingMap

/-- The comass bound for real-valued forms: `|ω v| ≤ ‖ω‖ * ‖v₁ ∧ ⋯ ∧ vₖ‖`. -/
private theorem abs_apply_le_opNorm_mul_norm_ιMulti (ω : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E) :
    |ω v| ≤ ‖ω‖ * ‖ιMulti ℝ k v‖ := by
  -- On the span `W` of an independent family `v`, with an orthonormal basis `b`, the form is
  -- `ω b` times the determinant in `b`, and the determinant of `v` has absolute value
  -- `‖v₁ ∧ ⋯ ∧ vₖ‖`.
  by_cases hv : LinearIndependent ℝ v
  swap
  · have hω : ω v = 0 := by
      simpa [coe_toAlternatingMap] using ω.toAlternatingMap.map_linearDependent v hv
    rw [hω, abs_zero]
    positivity
  set W := Submodule.span ℝ (Set.range v)
  let w : Fin k → W := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let b : OrthonormalBasis (Fin k) ℝ W := (stdOrthonormalBasis ℝ W).reindex
    (finCongr (by simpa using finrank_span_eq_card hv))
  let f : W [⋀^Fin k]→ₗ[ℝ] ℝ := ω.toAlternatingMap.compLinearMap W.subtype
  have hf : ω v = f b * b.toBasis.det w := by
    simpa [f, w, mul_comm] using DFunLike.congr_fun (f.eq_smul_basis_det b.toBasis) w
  have hb : |f b| ≤ ‖ω‖ := by
    have hbi (i : Fin k) : ‖(b i : E)‖ = 1 := by rw [Submodule.norm_coe, b.norm_eq_one]
    simpa [f, hbi] using ω.le_opNorm (fun i ↦ (b i : E))
  have hdet : |b.toBasis.det w| = ‖ιMulti ℝ k v‖ := by
    have hgram : Matrix.gram ℝ w = Matrix.gram ℝ v := by
      ext i j
      simp [Matrix.gram, w]
    rw [← Real.norm_eq_abs]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_ιMulti_sq, ← hgram, b.det_gram_eq_norm_det_sq w]
    simp
  rw [hf, abs_mul, ← hdet]
  gcongr

/-- The value of a form on `(v₁, …, vₖ)` is bounded by its operator norm times the volume
`‖v₁ ∧ ⋯ ∧ vₖ‖`, which may be much smaller than `‖v₁‖ ⋯ ‖vₖ‖`. -/
theorem le_opNorm_mul_norm_ιMulti (ω : E [⋀^Fin k]→L[ℝ] F) (v : Fin k → E) :
    ‖ω v‖ ≤ ‖ω‖ * ‖ιMulti ℝ k v‖ := by
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ (ω v)
  have hgω : ‖g.compContinuousAlternatingMap ω‖ ≤ ‖ω‖ :=
    (g.norm_compContinuousAlternatingMap_le ω).trans (mul_le_of_le_one_left (norm_nonneg ω) hg)
  calc ‖ω v‖ = g (ω v) := by simpa using hgv.symm
    _ ≤ |g.compContinuousAlternatingMap ω v| := le_abs_self _
    _ ≤ ‖g.compContinuousAlternatingMap ω‖ * ‖ιMulti ℝ k v‖ :=
      abs_apply_le_opNorm_mul_norm_ιMulti _ v
    _ ≤ ‖ω‖ * ‖ιMulti ℝ k v‖ := by gcongr

/-- **The operator norm of a form is its comass**: `‖ω‖ ≤ C` exactly when
`‖ω v‖ ≤ C ‖v₁ ∧ ⋯ ∧ vₖ‖` for every family `v`, so `‖ω‖` is the supremum of `‖ω v‖` over the
families whose wedge has norm at most one. -/
theorem opNorm_le_iff_le_mul_norm_ιMulti {ω : E [⋀^Fin k]→L[ℝ] F} {C : ℝ} (hC : 0 ≤ C) :
    ‖ω‖ ≤ C ↔ ∀ v : Fin k → E, ‖ω v‖ ≤ C * ‖ιMulti ℝ k v‖ := by
  refine ⟨fun h v ↦ (ω.le_opNorm_mul_norm_ιMulti v).trans (by gcongr), fun h ↦ ?_⟩
  exact ω.opNorm_le_bound hC fun v ↦ (h v).trans (by gcongr; exact norm_ιMulti_le_prod_norm v)

omit [FiniteDimensional ℝ E] in
/-- A form takes values of the same norm on an orthonormal family `u` and on any orthonormal basis
`c` of the span of `u`: both are orthonormal bases of that span. -/
theorem norm_apply_eq_norm_apply_orthonormalBasis_span {ι : Type*} [Fintype ι]
    (ω : E [⋀^ι]→L[ℝ] F) {u : ι → E} (hu : Orthonormal ℝ u)
    (c : OrthonormalBasis ι ℝ (Submodule.span ℝ (Set.range u))) :
    ‖ω u‖ = ‖ω fun i ↦ (c i : E)‖ := by
  let W := Submodule.span ℝ (Set.range u)
  let x : ι → W := fun i ↦ ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hx : Set.range x = Subtype.val ⁻¹' Set.range u := by
    ext ⟨y, hy⟩
    simp [x, Subtype.ext_iff]
  let b := OrthonormalBasis.mk (orthonormal_span hu)
    (by rw [hx, Submodule.span_span_coe_preimage])
  let ωW := ω.compContinuousLinearMap W.subtypeL
  have h := (ωW.norm_eq_norm_apply_orthonormalBasis b).symm.trans
    (ωW.norm_eq_norm_apply_orthonormalBasis c)
  simpa [ωW, b, Function.comp_def] using h

end ContinuousAlternatingMap

namespace TauCeti

/-- The comass of the form `v ↦ ⟪η, v₁ ∧ ⋯ ∧ vₖ⟫` is at most the norm of `η`. -/
theorem norm_alternatingFormEquiv_le (η : ⋀[ℝ]^k E) : ‖alternatingFormEquiv E k η‖ ≤ ‖η‖ :=
  (alternatingFormEquiv E k η).opNorm_le_bound (norm_nonneg η) fun v ↦ by
    rw [alternatingFormEquiv_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_ιMulti_le_prod_norm v)

/-- **The comass of the form of a simple `k`-vector is its volume**: the form
`v ↦ ⟪u₁ ∧ ⋯ ∧ uₖ, v₁ ∧ ⋯ ∧ vₖ⟫` has comass `‖u₁ ∧ ⋯ ∧ uₖ‖`, so the bound
`TauCeti.norm_alternatingFormEquiv_le` is attained. -/
@[simp]
theorem norm_alternatingFormEquiv_ιMulti (u : Fin k → E) :
    ‖alternatingFormEquiv E k (ιMulti ℝ k u)‖ = ‖ιMulti ℝ k u‖ := by
  refine le_antisymm (norm_alternatingFormEquiv_le _) ?_
  rcases (norm_nonneg (ιMulti ℝ k u)).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h
  calc ‖ιMulti ℝ k u‖ * ‖ιMulti ℝ k u‖ = alternatingFormEquiv E k (ιMulti ℝ k u) u := by
        rw [alternatingFormEquiv_apply, real_inner_self_eq_norm_mul_norm]
    _ ≤ ‖alternatingFormEquiv E k (ιMulti ℝ k u) u‖ := Real.le_norm_self _
    _ ≤ _ := (alternatingFormEquiv E k (ιMulti ℝ k u)).le_opNorm_mul_norm_ιMulti u

/-- **In degree one, comass and Hilbert norm coincide**: for `η : ⋀[ℝ]^1 E`, the form
`v ↦ ⟪η, v₁⟫` has comass `‖η‖`. -/
@[simp]
theorem norm_alternatingFormEquiv_one (η : ⋀[ℝ]^1 E) : ‖alternatingFormEquiv E 1 η‖ = ‖η‖ := by
  rw [← (oneEquiv ℝ E).symm_apply_apply η, oneEquiv_symm_apply, norm_alternatingFormEquiv_ιMulti]

/-- The linear map on `⋀ᵏ E` induced by the form of a `k`-vector `a` is the inner product with
`a`. -/
theorem continuousAlternatingMapLinearEquiv_alternatingFormEquiv (a : ⋀[ℝ]^k E) :
    continuousAlternatingMapLinearEquiv ℝ E k ℝ (alternatingFormEquiv E k a) =
      innerₗ (⋀[ℝ]^k E) a := by
  ext v
  simp

/-- **Expansion of a vector-valued form in an orthonormal basis** `(cᵢ)` of `⋀ᵏ E`:
`α = ∑ᵢ ⟪cᵢ, ·⟫ α(cᵢ)`, where `⟪cᵢ, ·⟫` is the real form of `cᵢ` and `α(cᵢ)` is the value of the
linear map on `⋀ᵏ E` induced by `α`. -/
theorem sum_smulRight_alternatingFormEquiv {N ι : Type*} [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul ℝ N] [Fintype ι]
    (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k E)) (α : E [⋀^Fin k]→L[ℝ] N) :
    ∑ i, (alternatingFormEquiv E k (c i)).smulRight
      (continuousAlternatingMapLinearEquiv ℝ E k N α (c i)) = α := by
  ext v
  rw [sum_apply, ← continuousAlternatingMapLinearEquiv_apply_ιMulti,
    ← c.sum_repr' (ιMulti ℝ k v), _root_.map_sum]
  simp [alternatingFormEquiv_apply]

end TauCeti

namespace exteriorPower

/-- A `k`-vector `ξ` pairs with the form `v ↦ ⟪η, v₁ ∧ ⋯ ∧ vₖ⟫` to `⟪η, ξ⟫`. -/
@[simp]
theorem formDualEquiv_alternatingFormEquiv (ξ η : ⋀[ℝ]^k E) :
    formDualEquiv ℝ E k ξ (TauCeti.alternatingFormEquiv E k η) = ⟪η, ξ⟫ := by
  rw [formDualEquiv_apply, TauCeti.continuousAlternatingMapLinearEquiv_alternatingFormEquiv,
    innerₗ_apply_apply]

/-- The inner product pairing is bounded by the mass of `ξ` times the comass of the form
associated to `η`. -/
theorem inner_le_norm_formDualEquiv_mul (ξ η : ⋀[ℝ]^k E) :
    ⟪η, ξ⟫ ≤ ‖formDualEquiv ℝ E k ξ‖ * ‖TauCeti.alternatingFormEquiv E k η‖ := by
  rw [← formDualEquiv_alternatingFormEquiv]
  exact (Real.le_norm_self _).trans ((formDualEquiv ℝ E k ξ).le_opNorm _)

/-- The inner product norm of a `k`-vector is at most its mass, the norm of `ξ` as a functional
on forms. -/
theorem norm_le_norm_formDualEquiv (ξ : ⋀[ℝ]^k E) : ‖ξ‖ ≤ ‖formDualEquiv ℝ E k ξ‖ := by
  rcases (norm_nonneg ξ).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg (formDualEquiv ℝ E k ξ)
  refine le_of_mul_le_mul_right ?_ h
  calc ‖ξ‖ * ‖ξ‖ = ⟪ξ, ξ⟫ := real_inner_self_eq_norm_mul_norm ξ |>.symm
    _ ≤ ‖formDualEquiv ℝ E k ξ‖ * ‖TauCeti.alternatingFormEquiv E k ξ‖ :=
      inner_le_norm_formDualEquiv_mul ξ ξ
    _ ≤ ‖formDualEquiv ℝ E k ξ‖ * ‖ξ‖ := by gcongr; exact TauCeti.norm_alternatingFormEquiv_le ξ

/-- **The mass of a simple `k`-vector is its volume**: as a functional on forms, `v₁ ∧ ⋯ ∧ vₖ` has
norm `‖v₁ ∧ ⋯ ∧ vₖ‖`. -/
@[simp]
theorem norm_formDualEquiv_ιMulti (v : Fin k → E) :
    ‖formDualEquiv ℝ E k (ιMulti ℝ k v)‖ = ‖ιMulti ℝ k v‖ := by
  refine le_antisymm ?_ (norm_le_norm_formDualEquiv _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ω ↦ ?_
  rw [formDualEquiv_ιMulti_apply, mul_comm]
  exact ω.le_opNorm_mul_norm_ιMulti v

/-- The mass of a `k`-vector is at most `√(n choose k)` times its inner product norm, where
`n = finrank ℝ E`. -/
theorem norm_formDualEquiv_le (ξ : ⋀[ℝ]^k E) :
    ‖formDualEquiv ℝ E k ξ‖ ≤ √((finrank ℝ E).choose k) * ‖ξ‖ := by
  set B := (stdOrthonormalBasis ℝ E).exteriorPower k
  -- Each vector of the orthonormal basis `B` of `⋀ᵏ E` is a wedge of vectors, so has mass one.
  have hB (s) : ‖formDualEquiv ℝ E k (B s)‖ = 1 := by
    have : B s = ιMulti_family ℝ k (stdOrthonormalBasis ℝ E) s := by
      rw [← B.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, coe_basis,
        OrthonormalBasis.coe_toBasis]
    rw [← B.norm_eq_one s, this, ιMulti_family, norm_formDualEquiv_ιMulti]
  have hcard : Fintype.card (Set.powersetCard (Fin (finrank ℝ E)) k) = (finrank ℝ E).choose k := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  -- Cauchy–Schwarz and Parseval bound the `ℓ¹` norm of the coefficients of `ξ` in `B`.
  have hsum : ∑ s, |⟪B s, ξ⟫| ≤ √((finrank ℝ E).choose k) * ‖ξ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg ξ), ← B.sum_sq_norm_inner_right ξ,
      ← Real.sqrt_mul (by positivity), ← hcard]
    refine Real.le_sqrt_of_sq_le ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s ↦ |⟪B s, ξ⟫|)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ω ↦ ?_
  have hω (s) : |formDualEquiv ℝ E k (B s) ω| ≤ ‖ω‖ := by
    simpa [hB, Real.norm_eq_abs] using (formDualEquiv ℝ E k (B s)).le_opNorm ω
  calc ‖formDualEquiv ℝ E k ξ ω‖ = |∑ s, ⟪B s, ξ⟫ * formDualEquiv ℝ E k (B s) ω| := by
        conv_lhs => rw [← B.sum_repr' ξ]
        simp [Real.norm_eq_abs]
    _ ≤ ∑ s, |⟪B s, ξ⟫| * ‖ω‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [abs_mul]
      gcongr
      exact hω s
    _ = (∑ s, |⟪B s, ξ⟫|) * ‖ω‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by gcongr

/-- The pairing `⟨ω, ξ⟩` of a real `k`-form with a `k`-vector, with
`⟨ω, v₁ ∧ ⋯ ∧ vₖ⟩ = ω(v₁, …, vₖ)` (`exteriorPower.formVectorPairing_ιMulti`), as a continuous
bilinear map. For fixed `ξ` it is the functional `formDualEquiv ℝ E k ξ` whose norm is the mass of
`ξ`. -/
noncomputable def formVectorPairing : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (formDualEquiv ℝ E k).toLinearMap).flip

/-- The pairing of a form with `ξ` is the evaluation of `formDualEquiv ℝ E k ξ`. -/
theorem formVectorPairing_apply (ω : E [⋀^Fin k]→L[ℝ] ℝ) (ξ : ⋀[ℝ]^k E) :
    formVectorPairing ω ξ = formDualEquiv ℝ E k ξ ω := by
  simp [formVectorPairing]

/-- A form pairs with the wedge `v₁ ∧ ⋯ ∧ vₖ` to its value at `(v₁, …, vₖ)`. -/
@[simp]
theorem formVectorPairing_ιMulti (ω : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E) :
    formVectorPairing ω (ιMulti ℝ k v) = ω v := by
  simp [formVectorPairing_apply]

end exteriorPower

namespace TauCeti

/-- The norm of a `k`-vector `η` is at most `√(n choose k)` times the comass of its form
`v ↦ ⟪η, v₁ ∧ ⋯ ∧ vₖ⟫`, where `n = finrank ℝ E`. -/
theorem norm_le_sqrt_choose_mul_norm_alternatingFormEquiv (η : ⋀[ℝ]^k E) :
    ‖η‖ ≤ √((finrank ℝ E).choose k) * ‖alternatingFormEquiv E k η‖ := by
  rcases (norm_nonneg η).eq_or_lt with h | h
  · rw [← h]
    positivity
  refine le_of_mul_le_mul_right ?_ h
  calc ‖η‖ * ‖η‖ = ⟪η, η⟫ := (real_inner_self_eq_norm_mul_norm η).symm
    _ ≤ ‖formDualEquiv ℝ E k η‖ * ‖alternatingFormEquiv E k η‖ :=
      inner_le_norm_formDualEquiv_mul η η
    _ ≤ √((finrank ℝ E).choose k) * ‖η‖ * ‖alternatingFormEquiv E k η‖ := by
      gcongr
      exact norm_formDualEquiv_le η
    _ = √((finrank ℝ E).choose k) * ‖alternatingFormEquiv E k η‖ * ‖η‖ := by ring

end TauCeti

namespace ContinuousAlternatingMap

open TauCeti

/-- **Comass is at most the Hilbert norm**: a real form has comass at most `√⟨φ, φ⟩`, its norm
for the pointwise inner product of forms. -/
theorem norm_le_sqrt_alternatingFormInner_self (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    ‖φ‖ ≤ √(alternatingFormInner E k φ φ) := by
  rw [sqrt_alternatingFormInner_self]
  simpa using norm_alternatingFormEquiv_le ((alternatingFormEquiv E k).symm φ)

/-- **The Hilbert norm is at most `√(n choose k)` times the comass**: a real `k`-form on a space of
dimension `n` satisfies `√⟨φ, φ⟩ ≤ √(n choose k) ‖φ‖`. -/
theorem sqrt_alternatingFormInner_self_le (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    √(alternatingFormInner E k φ φ) ≤ √((finrank ℝ E).choose k) * ‖φ‖ := by
  rw [sqrt_alternatingFormInner_self]
  simpa using norm_le_sqrt_choose_mul_norm_alternatingFormEquiv ((alternatingFormEquiv E k).symm φ)

/-- A pointwise bound `|φ(u, w)| ≤ B |u| |w|` of a two-form on a space of dimension `n` gives
`|φ| ≤ √(n choose 2) B`. -/
theorem sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le {φ : E [⋀^Fin 2]→L[ℝ] ℝ}
    {B : ℝ} (h : ∀ u w, |φ ![u, w]| ≤ B * ‖u‖ * ‖w‖) :
    √(alternatingFormInner E 2 φ φ) ≤ √((finrank ℝ E).choose 2) * B := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simpa [finrank_zero_of_subsingleton] using φ.sqrt_alternatingFormInner_self_le
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  have hB : 0 ≤ B := by simpa [hu] using (abs_nonneg _).trans (h u u)
  refine φ.sqrt_alternatingFormInner_self_le.trans ?_
  gcongr
  refine φ.opNorm_le_bound hB fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, Fin.prod_univ_two, ← mul_assoc]
  exact h _ _

/-- A pointwise bound `|φ(u, w)| ≤ B |u| |w|` of a two-form on a four-dimensional space gives
`|φ| ≤ √6 B`, since `4 choose 2 = 6`. -/
theorem sqrt_alternatingFormInner_self_le_sqrt_six_mul (hE : finrank ℝ E = 4)
    {φ : E [⋀^Fin 2]→L[ℝ] ℝ} {B : ℝ} (h : ∀ u w, |φ ![u, w]| ≤ B * ‖u‖ * ‖w‖) :
    √(alternatingFormInner E 2 φ φ) ≤ √6 * B := by
  simpa [hE, Nat.choose_two_right] using
    sqrt_alternatingFormInner_self_le_of_forall_abs_apply_le h

/-- In degree one, the `1`-vector representing a real `1`-form has norm equal to the comass of
the form. -/
@[simp]
theorem norm_alternatingFormEquiv_symm_one (φ : E [⋀^Fin 1]→L[ℝ] ℝ) :
    ‖(alternatingFormEquiv E 1).symm φ‖ = ‖φ‖ := by
  rw [← norm_alternatingFormEquiv_one, LinearEquiv.apply_symm_apply]

/-- **In degree one, the Hilbert norm of a real form is its comass**: `√⟨φ, φ⟩ = ‖φ‖` for every
real `1`-form `φ`. -/
@[simp]
theorem sqrt_alternatingFormInner_self_one (φ : E [⋀^Fin 1]→L[ℝ] ℝ) :
    √(alternatingFormInner E 1 φ φ) = ‖φ‖ := by
  rw [sqrt_alternatingFormInner_self, norm_alternatingFormEquiv_symm_one]

end ContinuousAlternatingMap
