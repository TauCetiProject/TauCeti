/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum
public import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Algebra.Star.PartialIsometry
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Orthogonal
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.HilbertSum
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# C⋆-algebras on which the compact operators act nondegenerately

Let `H` be a complex Hilbert space of infinite dimension and let the C⋆-algebra `K(H)` of compact
operators act on a C⋆-algebra `B` by multipliers, through a nondegenerate star homomorphism
`ρ : K(H) → 𝓜(ℂ, B)`. The main example is `B = A ⊗min K(H)`, with `ρ(k) = 1 ⊗ k`. Then `B`, as a
right Hilbert module over itself, is the Hilbert direct sum of countably many copies of itself
(`NonUnitalStarAlgHom.IsMultiplierNondegenerate.nonempty_unitary_hilbertSum`).

Indeed `H ≅ ℓ²(ℕ, H)` provides isometries `v₀, v₁, …` of `H` with pairwise orthogonal ranges whose
range projections sum strongly to `1`. The extension of `ρ` to `𝓜(ℂ, K(H)) = B(H)` turns them into
multipliers `V₀, V₁, …` of `B` with `(V i)* V j = δ i j`. For compact `k` the sum `∑ₙ vₙ vₙ* k`
converges to `k` in norm, so the ranges of the `Vₙ` span a dense subspace of `B`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 12.2.
* J. A. Mingo and W. J. Phillips, *Equivariant triviality theorems for Hilbert C⋆-modules*,
  Proc. Amer. Math. Soc. **91** (1984), 225–230.
-/

public section

noncomputable section

open Filter Topology TauCeti
open scoped MultiplierAlgebra CStarAlgebra lp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A zero or infinite-dimensional Hilbert space `H` has isometries `vₙ` with pairwise orthogonal
ranges, such that `∑ₙ vₙ vₙ* k = k` in norm for every compact operator `k`. -/
private theorem exists_orthogonal_isometries (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    ∃ v : ℕ → H →L[ℂ] H, (∀ n, star (v n) * v n = 1) ∧
      (Pairwise fun m n ↦ star (v m) * v n = 0) ∧
      ∀ k : H →L[ℂ] H, IsCompactOperator k → HasSum (fun n ↦ v n * star (v n) * k) k := by
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_lp_nat_self_iff.mpr hH
  let v (n : ℕ) : H →L[ℂ] H := (e.symm : ℓ²(ℕ, H) →L[ℂ] H) ∘L
    lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 n
  have hv (n : ℕ) (x : H) : v n x = e.symm (lp.single 2 n x) := by simp [v]
  have hv' (n : ℕ) (x : H) : star (v n) x = e x n := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hv,
      ← e.inner_map_eq_flip]
    exact lp.inner_single_right _ _ _
  have h1 (n : ℕ) : star (v n) * v n = 1 := by ext x; simp [hv, hv']
  have h0 : Pairwise fun m n ↦ star (v m) * v n = 0 := fun m n hmn ↦ by
    ext x; simp [hv, hv', hmn]
  refine ⟨v, h1, h0, fun k hk ↦ ?_⟩
  have hp (n : ℕ) : IsStarProjection (v n * star (v n)) :=
    (IsStarPartialIsometry.of_star_mul_self_eq_one (h1 n)).isStarProjection_mul_star_self
  have hP (s : Finset ℕ) : IsStarProjection (∑ n ∈ s, v n * star (v n)) :=
    .sum (fun n _ ↦ hp n) fun m _ n _ hmn ↦
      ((hp m).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hp n).isSelfAdjoint).mpr <| by
        rw [mul_assoc, ← mul_assoc (star _), h0 hmn, zero_mul, mul_zero]
  have hlim (x : H) : HasSum (fun n ↦ (v n * star (v n)) x) x := by
    simpa [hv, hv'] using (lp.hasSum_single ENNReal.ofNat_ne_top (e x)).mapL
      (e.symm : ℓ²(ℕ, H) →L[ℂ] H)
  have h := ContinuousLinearMap.tendsto_comp_of_isCompactOperator (l := atTop) (C := 1)
    (A := fun s : Finset ℕ ↦ ∑ n ∈ s, v n * star (v n)) (A₀ := .id ℂ H)
    (.of_forall fun s ↦ (hP s).norm_le) (fun x ↦ by simpa [HasSum] using hlim x) hk
  simpa only [HasSum, SummationFilter.unconditional_filter, ← ContinuousLinearMap.mul_def,
    Finset.sum_mul, ← ContinuousLinearMap.one_def, one_mul] using h

namespace NonUnitalStarAlgHom.IsMultiplierNondegenerate

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {ρ : compactOperatorIdeal ℂ H →⋆ₙₐ[ℂ] 𝓜(ℂ, B)}

/-- If the compact operators on a zero or infinite-dimensional Hilbert space act nondegenerately on
`B` by multipliers, then `B` is, as a right Hilbert module over itself, the Hilbert direct sum of
countably many copies of itself. -/
theorem nonempty_unitary_hilbertSum (hρ : ρ.IsMultiplierNondegenerate)
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    Nonempty (CStarModuleUnitary Bᵐᵒᵖ (hilbertSum Bᵐᵒᵖ fun _ : ℕ ↦ B) B) := by
  obtain ⟨v, h1, h0, hv⟩ := exists_orthogonal_isometries hH
  let ψ : (H →L[ℂ] H) →⋆ₐ[ℂ] 𝓜(ℂ, B) :=
    (ρ.extendToMultiplier hρ).comp (compactOperatorIdeal.multiplierStarAlgEquiv H).symm.toStarAlgHom
  let Ψ : (H →L[ℂ] H) →⋆ₐ[ℂ] AdjointableMap Bᵐᵒᵖ B B :=
    (AdjointableMap.multiplierMulOppositeStarAlgEquiv B).symm.toStarAlgHom.comp ψ
  have hΨ (m n : ℕ) : (Ψ (v m)).adjoint.comp (Ψ (v n)) = Ψ (star (v m) * v n) := by
    rw [map_mul, map_star, AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def]
  let c (T : H →L[ℂ] H) (k : compactOperatorIdeal ℂ H) : compactOperatorIdeal ℂ H :=
    ⟨T * (k : H →L[ℂ] H), (compactOperatorIdeal ℂ H).mul_mem_left _ _ k.property⟩
  have hψ (T : H →L[ℂ] H) (k : compactOperatorIdeal ℂ H) (b : B) :
      Ψ T ((ρ k).fst b) = (ρ (c T k)).fst b := by
    have : ((compactOperatorIdeal.multiplierStarAlgEquiv H).symm T).fst k = c T k :=
      Subtype.ext (by simp [c])
    simp [Ψ, ψ, this]
  refine ⟨(hilbertSum.unitaryOfOrthogonal (V := fun n ↦ Ψ (v n)) (fun n ↦ ?_) (fun m n hmn ↦ ?_)
    ?_).symm⟩
  · rw [hΨ, h1, map_one, AdjointableMap.one_def]
  · simp only [hΨ, h0 hmn, map_zero]
  · -- every `ρ k b = ∑ₙ Vₙ (Vₙ* ρ k b)` is in the closed span of the ranges of the `Vₙ`
    refine dense_closure.mp <|
      (NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.mp hρ).mono ?_
    rw [← Submodule.topologicalClosure_coe, SetLike.coe_subset_coe, Submodule.span_le]
    refine Set.iUnion_subset fun k ↦ Set.range_subset_iff.mpr fun b ↦ ?_
    have hk : HasSum (fun n ↦ c (v n * star (v n)) k) k :=
      (NonUnitalStarAlgHom.isometry _ (compactOperatorIdeal ℂ H).starAlgHom_injective
        ).isUniformInducing.isInducing.hasSum_iff _ _ |>.mp <| by
          simpa [Function.comp_def, c] using hv k (mem_compactOperatorIdeal.mp k.property)
    have hn (n : ℕ) : (ρ (c (v n * star (v n)) k)).fst b =
        Ψ (v n) (Ψ (star (v n)) ((ρ k).fst b)) := by
      rw [← hψ, map_mul, mul_apply_eq_comp]
    let ev : 𝓜(ℂ, B) →+ B :=
      { toFun m := m.fst b, map_zero' := by simp, map_add' _ _ := by simp }
    refine mem_closure_of_tendsto ((hk.map ρ (map_continuous ρ)).map ev
      (DoubleCentralizer.continuous_toProd.fst.clm_apply continuous_const))
      (.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ Submodule.subset_span <|
        Set.mem_iUnion.mpr ⟨n, Ψ (star (v n)) ((ρ k).fst b), (hn n).symm⟩)

end NonUnitalStarAlgHom.IsMultiplierNondegenerate
