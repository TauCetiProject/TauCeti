/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.RationalSubspace
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.HilbertFunction
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Coordinates on the subgroup spanned by the grid points of a subspace

In the rank argument of Waldschmidt's lower bound for linear forms in logarithms (W00 §9.2.3), the
zero estimate is applied on the group `W × 𝔾ₘ`, where `W = V · y + K e₀` is spanned by the grid
points `s · y` of the indices `s` in a subspace `V ⊆ Kᵐ` containing the coefficient vector
`c = (β₁, …, β_{m-1}, -1)` and by the direction `e₀` of the derivatives. The zero estimate of
`TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.ZeroEstimate` is written on the
ambient group `Kᵐ × 𝔾ₘ`, with grid points `TauCeti.waldschmidtPoint b s` and torus points
`α^s = α₁^(s₁) ⋯ αₘ^(sₘ)`. This file puts the data on `W × 𝔾ₘ` into the same form, in a
smaller number `d ≤ dim V` of coordinates.

**Restriction.** Polynomials on `Kᵐ × K` restrict along `A × id` for an affine map
`A : Kᵈ → Kᵐ` (`AffineMap.optionCompMvPolynomial`), without raising the bidegree. When the linear
part of `A` fixes `e₀`, the restriction commutes with the invariant derivation
`D = ∂/∂z₀ + Y ∂/∂Y` (`TauCeti.waldschmidtDerivation_optionCompMvPolynomial`).

**Coordinates on `W`.** The indices `s` of the rank argument are integral points of `V`
(`Submodule.intPoints`), a free `ℤ`-module. Choosing a `ℤ`-basis and putting `e₀` first,
`TauCeti.exists_linearMap_waldschmidtPoint_eq` gives an injective linear map `ψ : Kᵈ → W` with
`ψ e₀ = e₀`, data `b' ∈ Kᵈ` and `α' ∈ (Kˣ)ᵈ`, and an additive map `φ : ℤᵐ → ℤᵈ` such that for every
integral point `s` of `V`

`ψ (φ(s) · y') = s · y` and `α'^φ(s) = α^s`,

where `y'` is the grid of `b'` (`TauCeti.waldschmidtPoint b' (φ s)`). The basis vectors of the
lattice are sent to independent vectors together with `e₀`, except possibly one, which is placed
last, in the slot of the coefficient vector `b'` of `y'`: this happens when the grid points of the
lattice and `e₀` are linearly dependent, which forces `c` to lie in the span of the lattice.

## Main results

* `TauCeti.waldschmidtDerivation_optionCompMvPolynomial`,
  `TauCeti.iterate_waldschmidtDerivation_optionCompMvPolynomial`: restriction commutes with the
  invariant derivation and its iterates.
* `TauCeti.exists_linearMap_waldschmidtPoint_eq`: the grid points and torus points of the integral
  points of `V` in coordinates on `W`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial Module Set Submodule

namespace TauCeti

section Restrict

variable {R : Type*} [CommRing R] {n n' : ℕ}

/-- **The restriction commutes with the invariant derivation** `D = ∂/∂z₀ + Y ∂/∂Y` along an
affine map `A` whose linear part fixes `e₀`, by the chain rule. -/
theorem waldschmidtDerivation_optionCompMvPolynomial
    {A : (Fin (n' + 1) → R) →ᵃ[R] Fin (n + 1) → R} (hA : A.linear (Pi.single 0 1) = Pi.single 0 1)
    (F : MvPolynomial (Option (Fin (n + 1))) R) :
    waldschmidtDerivation (A.optionCompMvPolynomial F) =
      A.optionCompMvPolynomial (waldschmidtDerivation F) := by
  classical
  rw [waldschmidtDerivation_apply, waldschmidtDerivation_apply, map_add, map_mul,
    AffineMap.optionCompMvPolynomial_X_none, AffineMap.optionCompMvPolynomial_apply,
    AffineMap.optionCompMvPolynomial_apply, AffineMap.optionCompMvPolynomial_apply, pderiv_aeval,
    pderiv_aeval, Fintype.sum_option, Fintype.sum_option]
  congr 1
  · simp [pderiv_X, AffineMap.toMvPolynomial_eq_sum, Pi.single_apply, hA, Finset.sum_ite_eq']
  · simp [pderiv_X, AffineMap.toMvPolynomial_eq_sum]

/-- **The restriction commutes with the iterates of the invariant derivation** along an affine
map whose linear part fixes `e₀`. -/
theorem iterate_waldschmidtDerivation_optionCompMvPolynomial
    {A : (Fin (n' + 1) → R) →ᵃ[R] Fin (n + 1) → R} (hA : A.linear (Pi.single 0 1) = Pi.single 0 1)
    (k : ℕ) (F : MvPolynomial (Option (Fin (n + 1))) R) :
    waldschmidtDerivation^[k] (A.optionCompMvPolynomial F) =
      A.optionCompMvPolynomial (waldschmidtDerivation^[k] F) :=
  (Function.Semiconj.iterate_right (f := A.optionCompMvPolynomial)
    (fun F ↦ (waldschmidtDerivation_optionCompMvPolynomial hA F).symm) k F).symm

end Restrict

section Coordinates

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **A lattice basis adapted to a vector in its span.** Let `μ₀, …, μ_{r-1}` be integral points of
`V`, linearly independent over `K`, with an additive coordinate map `φ` such that every integral
point `s` of `V` is `∑ₖ φ(s)ₖ μₖ`, and let a nonzero vector `c ∈ Kᵐ` lie in their `K`-span. Then
there is a family `μ'₀, …, μ'_{r'}` of integral points of `V` with such a coordinate map, such that
`μ'₀, …, μ'_{r'-1}` are linearly independent over `K` with `c` outside their span, while `μ'_{r'}`
lies in their span plus `K c`. -/
private theorem exists_intPoints_family_of_mem_span {V : Submodule K (Fin (n + 1) → K)}
    {c : Fin (n + 1) → K} (hc : c ≠ 0) {r : ℕ} {μ : Fin r → Fin (n + 1) → ℤ}
    {φ : (Fin (n + 1) → ℤ) →ₗ[ℤ] Fin r → ℤ} (hμ : ∀ k, μ k ∈ V.intPoints)
    (hφ : ∀ s ∈ V.intPoints, ∑ k, φ s k • μ k = s)
    (hu : LinearIndependent K fun k i ↦ (μ k i : K))
    (hcu : c ∈ span K (range fun k i ↦ (μ k i : K))) :
    ∃ (r : ℕ) (μ : Fin (r + 1) → Fin (n + 1) → ℤ) (φ : (Fin (n + 1) → ℤ) →ₗ[ℤ] Fin (r + 1) → ℤ),
      (∀ k, μ k ∈ V.intPoints) ∧ (∀ s ∈ V.intPoints, ∑ k, φ s k • μ k = s) ∧
      LinearIndependent K (fun (k : Fin r) i ↦ (μ k.castSucc i : K)) ∧
      c ∉ span K (range fun (k : Fin r) i ↦ (μ k.castSucc i : K)) ∧
      (fun i ↦ (μ (Fin.last r) i : K)) ∈
        span K (range fun (k : Fin r) i ↦ (μ k.castSucc i : K)) ⊔ K ∙ c := by
  classical
  set u : Fin r → Fin (n + 1) → K := fun k i ↦ (μ k i : K)
  -- `c` has a nonzero coordinate `γ k₀` in the basis; put `μ k₀` last.
  obtain ⟨γ, hγ⟩ := (mem_span_range_iff_exists_fun K).1 hcu
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, γ k₀ ≠ 0 := by
    by_contra! h
    exact hc (by rw [← hγ]; simp [h])
  cases r with
  | zero => exact k₀.elim0
  | succ r =>
  set σ := Equiv.swap k₀ (Fin.last r)
  set v : Fin (r + 1) → Fin (n + 1) → K := u ∘ σ
  have hv : LinearIndependent K v := hu.comp σ σ.injective
  have hγv : ∑ k : Fin r, γ (σ k.castSucc) • v k.castSucc + γ k₀ • v (Fin.last r) = c := by
    rw [← hγ, ← Equiv.sum_comp σ, Fin.sum_univ_castSucc]
    simp [v, σ]
  have hlast : v (Fin.last r) ∉ span K (range fun k : Fin r ↦ v k.castSucc) := by
    have h := hv
    rw [← Fin.snoc_init_self v, linearIndependent_finSnoc] at h
    exact h.2
  have hmem : ∑ k : Fin r, γ (σ k.castSucc) • v k.castSucc ∈
      span K (range fun k : Fin r ↦ v k.castSucc) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (subset_span ⟨k, rfl⟩)
  refine ⟨r, fun k ↦ μ (σ k), LinearMap.funLeft ℤ ℤ σ ∘ₗ φ, fun k ↦ hμ (σ k),
    fun s hs ↦ ?_, hv.comp _ (Fin.castSucc_injective r), fun hc' ↦ ?_, ?_⟩
  · simpa [LinearMap.funLeft_apply] using
      (Equiv.sum_comp σ fun k ↦ φ s k • μ k).trans (hφ s hs)
  · refine hlast ((Submodule.smul_mem_iff _ hk₀).1 ?_)
    have := Submodule.sub_mem _ hc' hmem
    rwa [← hγv, add_sub_cancel_left] at this
  · have h : v (Fin.last r) = (γ k₀)⁻¹ • c - (γ k₀)⁻¹ • ∑ k : Fin r, γ (σ k.castSucc) •
        v k.castSucc := by
      rw [← hγv, smul_add, smul_smul, inv_mul_cancel₀ hk₀, one_smul, add_sub_cancel_left]
    have hv' : v (Fin.last r) ∈ span K (range fun k : Fin r ↦ v k.castSucc) ⊔ K ∙ c := by
      rw [h, sub_eq_add_neg, ← neg_smul]
      exact add_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self c)))
        (mem_sup_left (smul_mem _ _ hmem))
    simpa [v, u] using hv'

/-- **A lattice basis adapted to a vector.** For a subspace `V ⊆ Kᵐ` and a nonzero vector
`c ∈ Kᵐ`, there is a family `μ₀, …, μ_r` of integral points of `V` with an additive coordinate map
`φ`, so that every integral point `s` of `V` is `∑ₖ φ(s)ₖ μₖ`, such that `μ₀, …, μ_{r-1}` are
linearly independent over `K` with `c` outside their span, while `μ_r` lies in their span plus
`K c`. -/
private theorem exists_intPoints_family (V : Submodule K (Fin (n + 1) → K))
    {c : Fin (n + 1) → K} (hc : c ≠ 0) :
    ∃ (r : ℕ) (μ : Fin (r + 1) → Fin (n + 1) → ℤ) (φ : (Fin (n + 1) → ℤ) →ₗ[ℤ] Fin (r + 1) → ℤ),
      (∀ k, μ k ∈ V.intPoints) ∧ (∀ s ∈ V.intPoints, ∑ k, φ s k • μ k = s) ∧
      LinearIndependent K (fun (k : Fin r) i ↦ (μ k.castSucc i : K)) ∧
      c ∉ span K (range fun (k : Fin r) i ↦ (μ k.castSucc i : K)) ∧
      (fun i ↦ (μ (Fin.last r) i : K)) ∈
        span K (range fun (k : Fin r) i ↦ (μ k.castSucc i : K)) ⊔ K ∙ c := by
  obtain ⟨r, μ, φ₀, hμ, hφ₀, hu⟩ := V.exists_intPoints_basis
  -- If `c` lies in the span of the lattice, reorder a lattice basis so that `c` has a nonzero last
  -- coordinate.
  by_cases hcu : c ∈ span K (range fun k i ↦ (μ k i : K))
  · exact exists_intPoints_family_of_mem_span hc hμ hφ₀ hu hcu
  -- `c` is outside the span of the lattice: append the zero vector.
  let φ : (Fin (n + 1) → ℤ) →ₗ[ℤ] Fin (r + 1) → ℤ :=
    { toFun s := Fin.snoc (φ₀ s) 0
      map_add' s t := by
        rw [map_add]
        ext k
        induction k using Fin.lastCases <;> simp
      map_smul' a s := by
        rw [map_smul]
        ext k
        induction k using Fin.lastCases <;> simp }
  refine ⟨r, Fin.snoc μ 0, φ, fun k ↦ ?_, fun s hs ↦ ?_, by simpa using hu, by simpa using hcu, ?_⟩
  · induction k using Fin.lastCases with
    | last => simp
    | cast k => simp [hμ]
  · simpa [Fin.sum_univ_castSucc, φ] using hφ₀ s hs
  · convert Submodule.zero_mem _ using 1
    ext i
    simp

variable (b : Fin (n + 1) → K)

omit [CharZero K] in
/-- The vectors `x` of the span of a family `u` of vectors not containing the coefficient vector
`c = (β₁, …, β_{m-1}, -1)` whose grid points `x · y` lie on the line `K e₀` are zero: such an
`x` is a multiple of `c`. -/
private theorem eq_zero_of_mem_span_of_waldschmidtPointMap_mem {r : ℕ}
    {u : Fin r → Fin (n + 1) → K}
    (hc : Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) ∉ span K (range u))
    {x : Fin (n + 1) → K} (hx : x ∈ span K (range u))
    (hxy : waldschmidtPointMap b x ∈ K ∙ Pi.single 0 1) : x = 0 := by
  rw [← mem_comap, comap_waldschmidtPointMap_span_single, mem_span_singleton] at hxy
  obtain ⟨t, rfl⟩ := hxy
  rcases eq_or_ne t 0 with rfl | ht
  · exact zero_smul _ _
  · exact (hc ((smul_mem_iff _ ht).1 hx)).elim

omit [CharZero K] in
/-- If the coefficient vector `c = (β₁, …, β_{m-1}, -1)` lies outside the span of linearly
independent vectors `u₀, …, u_{r-1}`, then `e₀, u₀ · y, …, u_{r-1} · y` are linearly
independent. -/
private theorem linearIndependent_finCons_waldschmidtPointMap {r : ℕ}
    {u : Fin r → Fin (n + 1) → K} (hu : LinearIndependent K u)
    (hc : Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) ∉ span K (range u)) :
    LinearIndependent K (Fin.cons (Pi.single 0 1) fun k ↦ waldschmidtPointMap b (u k) :
      Fin (r + 1) → Fin (n + 1) → K) := by
  refine linearIndependent_finCons.2 ⟨hu.map ?_, fun he ↦ ?_⟩
  · refine Submodule.disjoint_def.2 fun x hx hx0 ↦
      eq_zero_of_mem_span_of_waldschmidtPointMap_mem b hc hx ?_
    rw [LinearMap.mem_ker.1 hx0]
    exact zero_mem _
  · rw [range_comp', span_image] at he
    obtain ⟨x, hx, hxe⟩ := mem_map.1 he
    have h0 := eq_zero_of_mem_span_of_waldschmidtPointMap_mem b hc hx
      (hxe ▸ mem_span_singleton_self _)
    rw [h0, map_zero] at hxe
    exact absurd (congrFun hxe.symm (0 : Fin (n + 1))) (by simp)

omit [CharZero K] in
/-- The grid points `x · y` of the vectors `x` of `span(u₀, …, u_{r-1}) + K c` lie in the span of
`e₀, u₀ · y, …, u_{r-1} · y`. -/
private theorem span_sup_le_comap_span_finCons {r : ℕ} (u : Fin r → Fin (n + 1) → K) :
    span K (range u) ⊔ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) ≤
      (span K (range (Fin.cons (Pi.single 0 1) fun k ↦ waldschmidtPointMap b (u k) :
        Fin (r + 1) → Fin (n + 1) → K))).comap (waldschmidtPointMap b) := by
  refine sup_le (span_le.2 ?_) ((span_singleton_le_iff_mem _ _).2 ?_)
  · rintro _ ⟨k, rfl⟩
    exact subset_span ⟨k.succ, by simp⟩
  · have he₀ : Pi.single 0 1 ∈ span K (range (Fin.cons (Pi.single 0 1) fun k ↦
        waldschmidtPointMap b (u k) : Fin (r + 1) → Fin (n + 1) → K)) :=
      subset_span ⟨0, by simp⟩
    exact Submodule.comap_mono ((span_singleton_le_iff_mem _ _).2 he₀)
      ((comap_waldschmidtPointMap_span_single b).ge (mem_span_singleton_self _))

/-- **Coordinates on `W = V · y + K e₀`.** For a subspace `V ⊆ Kᵐ`, a coefficient vector
`b = (β₀, …, β_{m-1})` and `α ∈ (Kˣ)ᵐ`, there are `d = n' + 1`, an injective linear map
`ψ : Kᵈ → W` with `ψ e₀ = e₀`, data `b' ∈ Kᵈ` and `α' ∈ (Kˣ)ᵈ`, and an additive map
`φ : ℤᵐ → ℤᵈ`, such that every integral point `s` of `V` has grid point and torus point

`ψ (φ(s) · y') = s · y` and `α'^φ(s) = α^s`,

where `y'` is the grid of `b'`. The grid points and torus points thus take the same form in the
coordinates on `W` as on the ambient group, so that Philippon's inequality at a component can be
applied with `n'` in place of `n`. -/
theorem exists_linearMap_waldschmidtPoint_eq (α : Fin (n + 1) → Kˣ)
    (V : Submodule K (Fin (n + 1) → K)) :
    ∃ (n' : ℕ) (ψ : (Fin (n' + 1) → K) →ₗ[K] Fin (n + 1) → K) (b' : Fin (n' + 1) → K)
      (α' : Fin (n' + 1) → Kˣ) (φ : (Fin (n + 1) → ℤ) →+ Fin (n' + 1) → ℤ),
      Function.Injective ψ ∧ ψ (Pi.single 0 1) = Pi.single 0 1 ∧
      LinearMap.range ψ ≤ V.map (waldschmidtPointMap b) ⊔ K ∙ Pi.single 0 1 ∧
      ∀ s ∈ V.intPoints, ψ (waldschmidtPoint b' (φ s)) = waldschmidtPoint b s ∧
        ∏ j, α' j ^ φ s j = ∏ j, α j ^ s j := by
  classical
  set c : Fin (n + 1) → K := Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)
  have hc : c ≠ 0 := fun h ↦ by simpa [c] using congrFun h (Fin.last n)
  obtain ⟨r, μ, φ, hμ, hφ, hind, hcu, hlast⟩ := exists_intPoints_family V hc
  set u : Fin r → Fin (n + 1) → K := fun k i ↦ (μ k.castSucc i : K)
  set f : Fin (r + 1) → Fin (n + 1) → K :=
    Fin.cons (Pi.single 0 1) fun k ↦ waldschmidtPointMap b (u k)
  have hf : LinearIndependent K f := linearIndependent_finCons_waldschmidtPointMap b hind hcu
  set ψ := Fintype.linearCombination K f
  -- The grid point of `μ_r` lies in the span of the family.
  obtain ⟨b', hb'⟩ :
      waldschmidtPointMap b (fun i ↦ (μ (Fin.last r) i : K)) ∈ LinearMap.range ψ := by
    rw [Fintype.range_linearCombination]
    exact span_sup_le_comap_span_finCons b u hlast
  -- On the basis vectors, `ψ` composed with the grid of `b'` is the grid of `b`.
  have hsingle (k : Fin (r + 1)) :
      ψ (waldschmidtPointMap b' (Pi.single k 1)) =
        waldschmidtPointMap b (fun i ↦ (μ k i : K)) := by
    induction k using Fin.lastCases with
    | last =>
      rw [← hb']
      congr 1
      ext i
      cases i using Fin.cases <;> simp [Fin.castSucc_ne_last]
    | cast k =>
      have : waldschmidtPointMap b' (Pi.single k.castSucc 1) = Pi.single k.succ 1 := by
        ext i
        cases i using Fin.cases <;> simp [Pi.single_apply, Fin.castSucc_ne_last, Fin.succ_inj]
      rw [this]
      simp [ψ, f, u]
  refine ⟨r, ψ, b', fun k ↦ ∏ j, α j ^ μ k j, φ.toAddMonoidHom,
    linearIndependent_iff_injective_fintypeLinearCombination.1 hf, by simp [ψ, f], ?_,
    fun s hs ↦ ⟨?_, ?_⟩⟩
  · rw [Fintype.range_linearCombination, span_le]
    rintro _ ⟨k, rfl⟩
    induction k using Fin.cases with
    | zero => exact mem_sup_right (mem_span_singleton_self _)
    | succ k => exact mem_sup_left (mem_map_of_mem (by simpa [u] using hμ k.castSucc))
  · have hcast : (fun i ↦ (s i : K)) = ∑ k, (φ s k : K) • fun i ↦ (μ k i : K) := by
      conv_lhs => rw [← hφ s hs]
      ext i
      simp [Finset.sum_apply]
    rw [← waldschmidtPointMap_intCast, ← waldschmidtPointMap_intCast, hcast,
      LinearMap.toAddMonoidHom_coe, pi_eq_sum_univ' fun i ↦ (φ s i : K)]
    simp only [map_sum, map_smul, hsingle]
  · rw [LinearMap.toAddMonoidHom_coe, Finset.prod_prod_zpow _ _ (fun j _ ↦ Group.isUnit (α j))]
    conv_rhs => rw [← hφ s hs]
    simp [Finset.sum_apply, mul_comm]

end Coordinates

end TauCeti
