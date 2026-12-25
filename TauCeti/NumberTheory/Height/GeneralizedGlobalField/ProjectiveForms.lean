/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.LinearAlgebra.Projectivization.Forms
public import TauCeti.NumberTheory.Height.Class
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.NormalizedHeight
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.Nullstellensatz
import TauCeti.FieldTheory.IntermediateField.Algebraic
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.CoordinateChange
import TauCeti.NumberTheory.Height.Monomials

/-!
# Normalized heights under projective forms

Let `K` be a generalized global field and `Ω` an algebraic extension of `K`. A finite family of
forms of degree `d` over `K` without a common nonzero zero multiplies the normalized height `h_K` of
tuples and of projective points over `Ω` by `d`, up to an error bounded uniformly over all points
with coordinates in `Ω`. As for the height relative to a fixed field
(`TauCeti.NumberTheory.Height.ProjectiveForms`), this also holds on the zero set of a system of
homogeneous equations over `K`, if the forms have no common nonzero zero there.

The values of forms are linear in the values of the monomials of degree `d`, with matrix over `K`.
So both inequalities follow from the bound for matrix-vector products over `K`
(`Height.GeneralizedGlobalField.normalizedHeight_mulVec_le`), whose constant does not depend on the
point. For the lower bound this is applied to a Nullstellensatz certificate, which expresses a power
of each variable through the forms with coefficients that are forms over `K`.

## Main results

* `Height.GeneralizedGlobalField.normalizedHeight_finsuppProd_le` and
  `Height.GeneralizedGlobalField.normalizedHeight_finsuppProd_eq`: the values of monomials of degree
  `d` have normalized height at most `d` times that of the point, with equality if all pure `d`-th
  powers occur, as for the Veronese embedding.
* `Height.GeneralizedGlobalField.exists_normalizedHeight_aeval_le`: the upper bound for forms.
* `Height.GeneralizedGlobalField.exists_normalizedHeight_aeval_ge_of_zeroLocus`: the lower bound.
* `Height.GeneralizedGlobalField.exists_abs_normalizedHeight_aeval_sub_le`: both bounds.
* `Height.GeneralizedGlobalField.exists_abs_normalizedHeight_projectiveFormsMap_sub_le`: both bounds
  for projective points.
* `TauCeti.HeightClass.pullback_projectiveFormsMap_mk_normalizedHeight`: the class of `h_K` pulls
  back to `d` times the class of `h_K`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open MvPolynomial

namespace Height.GeneralizedGlobalField

open AdmissibleAbsValues Matrix

variable {K : Type*} [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {σ ι κ : Type*} [Finite σ] {d : ℕ}

section Monomials

variable [Finite κ] {s : κ → σ →₀ ℕ}

/-- The values at `x` of a finite family of monomials of degree `d` form a tuple of normalized
height at most `d` times that of `x`. -/
theorem normalizedHeight_finsuppProd_le (hs : ∀ k, (s k).degree = d) (x : σ → Ω) :
    normalizedHeight K (fun k ↦ (s k).prod fun i n ↦ x i ^ n) ≤ d * normalizedHeight K x := by
  obtain ⟨F, _, y, rfl⟩ := IntermediateField.exists_finiteDimensional_val_comp_eq (F := K) x
    fun _ ↦ Algebra.IsIntegral.isIntegral _
  have hy : (fun k ↦ (s k).prod fun i n ↦ (F.val ∘ y) i ^ n) =
      F.val ∘ fun k ↦ (s k).prod fun i n ↦ y i ^ n := by
    funext k
    simp only [Function.comp_apply, map_finsuppProd, map_pow]
  have h := letI := extendAbsValues K F; logHeight_finsuppProd_le hs y
  rw [hy, normalizedHeight_algHom_comp K F F.val, normalizedHeight_algHom_comp K F F.val,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The values at `x` of a finite family of monomials of degree `d` that contains every pure power
`Xᵢ ^ d` form a tuple of normalized height exactly `d` times that of `x`. -/
theorem normalizedHeight_finsuppProd_eq (hs : ∀ k, (s k).degree = d)
    (hpow : ∀ i, ∃ k, s k = Finsupp.single i d) (x : σ → Ω) :
    normalizedHeight K (fun k ↦ (s k).prod fun i n ↦ x i ^ n) = d * normalizedHeight K x := by
  refine le_antisymm (normalizedHeight_finsuppProd_le hs x) ?_
  choose g hg using hpow
  have hx : x ^ d = (fun k ↦ (s k).prod fun i n ↦ x i ^ n) ∘ g := by
    funext i
    simp [hg, Finsupp.prod_single_index]
  rw [← normalizedHeight_pow, hx]
  exact normalizedHeight_comp_le K g _

end Monomials

variable [Finite ι]

omit [GeneralizedGlobalField K] [Algebra.IsAlgebraic K Ω] [Finite σ] in
/-- The values of a finite family of forms of degree `d` over `K` are linear in the values of
finitely many monomials of degree `d`, with matrix the coefficient matrix over `K`. -/
private theorem exists_aeval_eq_mulVec (F : ι → MvPolynomial σ K)
    (hF : ∀ j, (F j).IsHomogeneous d) :
    ∃ (S : Finset (σ →₀ ℕ)) (A : Matrix ι S K), (∀ s : S, s.val.degree = d) ∧
      ∀ x : σ → Ω, (fun j ↦ aeval x (F j)) =
        A.map (algebraMap K Ω) *ᵥ fun s : S ↦ s.val.prod fun i n ↦ x i ^ n := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun j ↦ (F j).support
  refine ⟨S, Matrix.of fun j s ↦ (F j).coeff s.val, fun ⟨s, hs⟩ ↦ ?_, fun x ↦ funext fun j ↦ ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hs
    by_contra h
    exact mem_support_iff.mp hj ((hF j).coeff_eq_zero h)
  · calc aeval x (F j)
        = ∑ s ∈ (F j).support, algebraMap K Ω ((F j).coeff s) * s.prod fun i n ↦ x i ^ n := by
          rw [aeval_def, eval₂_eq]
          rfl -- `Finsupp.prod` is the product over the support
      _ = ∑ s ∈ S, algebraMap K Ω ((F j).coeff s) * s.prod fun i n ↦ x i ^ n :=
          Finset.sum_subset
            (Finset.subset_biUnion_of_mem (fun j ↦ (F j).support) (Finset.mem_univ j))
            fun s _ hs ↦ by rw [notMem_support_iff.mp hs, map_zero, zero_mul]
      _ = ∑ s : S, algebraMap K Ω ((F j).coeff s.val) * s.val.prod fun i n ↦ x i ^ n :=
          (Finset.sum_coe_sort S _).symm
      _ = _ := by simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]

/-- **Upper bound for the height of the values of forms.** The values of a finite family of forms of
degree `d` over `K` have normalized height at most `d` times that of the point, plus a constant. -/
theorem exists_normalizedHeight_aeval_le (F : ι → MvPolynomial σ K)
    (hF : ∀ j, (F j).IsHomogeneous d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → Ω,
      normalizedHeight K (fun j ↦ aeval x (F j)) ≤ d * normalizedHeight K x + C := by
  obtain ⟨S, A, hS, hA⟩ := exists_aeval_eq_mulVec (Ω := Ω) F hF
  refine ⟨totalWeight K * Real.log (Nat.card S) + A.logHeight,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) A.logHeight_nonneg,
    fun x ↦ ?_⟩
  rw [hA x]
  linarith [normalizedHeight_mulVec_le A fun s : S ↦ s.val.prod fun i n ↦ x i ^ n,
    normalizedHeight_finsuppProd_le (K := K) hS x]

omit [GeneralizedGlobalField K] [Algebra.IsAlgebraic K Ω] in
/-- **The Nullstellensatz certificate in matrix form.** If forms `F j` of degree `d` over `K` have
no common nonzero zero on the zero set of the homogeneous equations `S`, then for some `n ≥ d` the
powers `x i ^ n` of the coordinates of a point `x` of that zero set are linear, with matrix over
`K`, in the products of monomials of degree `n - d` in `x` and values `F j x`. -/
private theorem exists_pow_eq_mulVec [Fintype ι] (S : Set (MvPolynomial σ K))
    (hS : ∀ P ∈ S, ∃ e, P.IsHomogeneous e) (F : ι → MvPolynomial σ K)
    (hF : ∀ j, (F j).IsHomogeneous d)
    (hzero : zeroLocus (AlgebraicClosure K) (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ (n : ℕ) (T : Finset (σ →₀ ℕ)) (B : Matrix σ (T × ι) K), d ≤ n ∧
      (∀ t : T, t.val.degree = n - d) ∧ ∀ x : σ → Ω, (∀ P ∈ S, aeval x P = 0) →
        x ^ n = B.map (algebraMap K Ω) *ᵥ
          fun p : T × ι ↦ (p.1.val.prod fun i e ↦ x i ^ e) * aeval x (F p.2) := by
  -- `X k ^ n ≡ ∑ j, G j k * F j` modulo the equations, with `G j k` a form of degree `n - d`.
  obtain ⟨n, hn, G, hG, hcert⟩ :=
    TauCeti.exists_homogeneous_coordinate_certificate S hS F hF hzero
  obtain ⟨T, A, hT, hA⟩ :=
    exists_aeval_eq_mulVec (Ω := Ω) (fun p : σ × ι ↦ G p.2 p.1) fun p ↦ hG p.2 p.1
  refine ⟨n, T, Matrix.of fun k p ↦ A (k, p.2) p.1, hn, hT, fun x hx ↦ funext fun k ↦ ?_⟩
  let M (t : T) : Ω := t.val.prod fun i e ↦ x i ^ e
  let φ : MvPolynomial σ K →+* Ω := (aeval x : MvPolynomial σ K →ₐ[K] Ω)
  have hker : Ideal.span S ≤ RingHom.ker φ :=
    Ideal.span_le.mpr fun P hP ↦ RingHom.mem_ker.mpr (hx P hP)
  have hk : aeval x (X k ^ n - ∑ j, G j k * F j) = 0 := RingHom.mem_ker.mp (hker (hcert k))
  rw [map_sub, map_pow, aeval_X, map_sum, sub_eq_zero] at hk
  have hGk (j : ι) : aeval x (G j k) = ∑ t : T, algebraMap K Ω (A (k, j) t) * M t := by
    simpa only [M, mulVec, dotProduct, Matrix.map_apply] using congrFun (hA x) (k, j)
  calc (x ^ n) k
      = ∑ j, aeval x (G j k * F j) := hk
    _ = ∑ j, ∑ t : T, algebraMap K Ω (A (k, j) t) * (M t * aeval x (F j)) := by
        simp only [map_mul, hGk, Finset.sum_mul, mul_assoc]
    _ = ∑ p : T × ι, algebraMap K Ω (A (k, p.2) p.1) * (M p.1 * aeval x (F p.2)) := by
        rw [Fintype.sum_prod_type_right]
    _ = _ := by simp only [M, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]

/-- **Lower bound for the height of the values of forms.** If forms of degree `d` over `K` have no
common nonzero zero over `AlgebraicClosure K` on the zero set of the homogeneous equations `S` over
`K`, then at the points of that zero set over `Ω` their values have normalized height at least `d`
times that of the point, minus a constant. In degree zero no hypothesis is needed. -/
theorem exists_normalizedHeight_aeval_ge_of_zeroLocus (S : Set (MvPolynomial σ K))
    (hS : d ≠ 0 → ∀ P ∈ S, ∃ e, P.IsHomogeneous e) (F : ι → MvPolynomial σ K)
    (hF : d ≠ 0 → ∀ j, (F j).IsHomogeneous d)
    (hzero : d ≠ 0 →
      zeroLocus (AlgebraicClosure K) (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → Ω, (∀ P ∈ S, aeval x P = 0) →
      d * normalizedHeight K x ≤ normalizedHeight K (fun j ↦ aeval x (F j)) + C := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, le_rfl, fun x _ ↦ by simpa using normalizedHeight_nonneg K _⟩
  have := Fintype.ofFinite ι
  obtain ⟨n, T, B, hn, hT, hB⟩ := exists_pow_eq_mulVec (Ω := Ω) S (hS hd) F (hF hd) (hzero hd)
  refine ⟨totalWeight K * Real.log (Nat.card (T × ι)) + B.logHeight,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) B.logHeight_nonneg,
    fun x hx ↦ ?_⟩
  let M (t : T) : Ω := t.val.prod fun i e ↦ x i ^ e
  have h₁ := normalizedHeight_mulVec_le B fun p : T × ι ↦ M p.1 * aeval x (F p.2)
  rw [← hB x hx, normalizedHeight_pow] at h₁
  have h₂ := normalizedHeight_fun_mul_le K M fun j ↦ aeval x (F j)
  have h₃ : normalizedHeight K M ≤ ((n - d : ℕ) : ℝ) * normalizedHeight K x :=
    normalizedHeight_finsuppProd_le hT x
  rw [Nat.cast_sub hn, sub_mul] at h₃
  linarith

/-- **Forms of degree `d` multiply `h_K` by `d` up to a bounded error.** This holds at the points
over `Ω` of the zero set of the homogeneous equations `S` over `K`. In positive degree, the forms
must have no common nonzero zero over `AlgebraicClosure K` on that set. -/
theorem exists_abs_normalizedHeight_aeval_sub_le (S : Set (MvPolynomial σ K))
    (hS : d ≠ 0 → ∀ P ∈ S, ∃ e, P.IsHomogeneous e) (F : ι → MvPolynomial σ K)
    (hF : ∀ j, (F j).IsHomogeneous d)
    (hzero : d ≠ 0 →
      zeroLocus (AlgebraicClosure K) (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → Ω, (∀ P ∈ S, aeval x P = 0) →
      |normalizedHeight K (fun j ↦ aeval x (F j)) - d * normalizedHeight K x| ≤ C := by
  obtain ⟨C₁, hC₁, hu⟩ := exists_normalizedHeight_aeval_le (Ω := Ω) F hF
  obtain ⟨C₂, -, hl⟩ :=
    exists_normalizedHeight_aeval_ge_of_zeroLocus (Ω := Ω) S hS F (fun _ ↦ hF) hzero
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hl x hx, le_max_right C₁ C₂]
  · linarith [hu x, le_max_left C₁ C₂]

/-- **Projective maps given by forms over `K` multiply `h_K` by their degree up to a bounded
error.** The forms of degree `d` over `K` must have no common zero in projective space over `Ω`, so
that they define a map there, and in positive degree none over `AlgebraicClosure K`. -/
theorem exists_abs_normalizedHeight_projectiveFormsMap_sub_le (F : ι → MvPolynomial σ K)
    (hF : ∀ j, (F j).IsHomogeneous d)
    (hbase : ∀ x : σ → Ω, x ≠ 0 → (fun j ↦ eval x ((F j).map (algebraMap K Ω))) ≠ 0)
    (hzero : d ≠ 0 → zeroLocus (AlgebraicClosure K) (Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Projectivization Ω (σ → Ω),
      |Projectivization.normalizedHeight K (TauCeti.projectiveFormsMap
          (fun j ↦ (F j).map (algebraMap K Ω)) (fun j ↦ (hF j).map _) hbase x) -
        d * Projectivization.normalizedHeight K x| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_abs_normalizedHeight_aeval_sub_le (Ω := Ω) ∅ (by simp) F hF
    (by simpa using hzero)
  refine ⟨C, hC, fun x ↦ ?_⟩
  rw [← x.mk_rep, TauCeti.projectiveFormsMap_mk, Projectivization.normalizedHeight_mk,
    Projectivization.normalizedHeight_mk]
  simpa only [eval_map, ← aeval_def] using h x.rep (by simp)

end Height.GeneralizedGlobalField

namespace TauCeti.HeightClass

open Height

variable {K : Type*} [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {σ ι : Type*} [Finite σ] [Finite ι] {d : ℕ}

/-- **Forms of degree `d` pull the class of `h_K` back to `d` times the class of `h_K`.** The
hypotheses on the forms are those of
`Height.GeneralizedGlobalField.exists_abs_normalizedHeight_projectiveFormsMap_sub_le`. -/
theorem pullback_projectiveFormsMap_mk_normalizedHeight (F : ι → MvPolynomial σ K)
    (hF : ∀ j, (F j).IsHomogeneous d)
    (hbase : ∀ x : σ → Ω, x ≠ 0 → (fun j ↦ eval x ((F j).map (algebraMap K Ω))) ≠ 0)
    (hzero : d ≠ 0 → zeroLocus (AlgebraicClosure K) (Ideal.span (Set.range F)) ⊆ {0}) :
    pullback (projectiveFormsMap (fun j ↦ (F j).map (algebraMap K Ω)) (fun j ↦ (hF j).map _) hbase)
        (mk (Projectivization.normalizedHeight K)) =
      (d : ℝ) • mk (Projectivization.normalizedHeight K) := by
  obtain ⟨C, -, h⟩ :=
    GeneralizedGlobalField.exists_abs_normalizedHeight_projectiveFormsMap_sub_le F hF hbase hzero
  rw [pullback_mk, ← Submodule.Quotient.mk_smul, mk_eq_mk_iff]
  exact ⟨C, h⟩

end TauCeti.HeightClass

/-! ### Examples -/

section Examples

open Height Height.GeneralizedGlobalField

/-- The Veronese embedding `[x : y] ↦ [x² : xy : y²]` exactly doubles the normalized height. -/
example (K : Type*) [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (x y : Ω) :
    normalizedHeight K ![x ^ 2, x * y, y ^ 2] = 2 * normalizedHeight K ![x, y] := by
  let s : Fin 3 → Fin 2 →₀ ℕ := ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1,
    Finsupp.single 1 2]
  have hs (k : Fin 3) : (s k).degree = 2 := by
    fin_cases k <;> simp [s, map_add, Finsupp.degree_single]
  have hpow (i : Fin 2) : ∃ k, s k = Finsupp.single i 2 := by
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
  have hv : ![x ^ 2, x * y, y ^ 2] = fun k ↦ (s k).prod fun i n ↦ ![x, y] i ^ n := by
    funext k
    fin_cases k <;> simp [s, Finsupp.prod_add_index', Finsupp.prod_single_index, pow_add]
  rw [hv, normalizedHeight_finsuppProd_eq hs hpow, Nat.cast_ofNat]

end Examples
