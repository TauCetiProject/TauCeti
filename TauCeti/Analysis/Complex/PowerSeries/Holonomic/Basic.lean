/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.MeromorphicBasis
public import TauCeti.RingTheory.Derivation.LinearSystem
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Derivation
import TauCeti.RingTheory.Derivation.Wronskian.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Holonomic power series with full meromorphic solution bases

Let `k` be a field of complex scalars, `K` a `k`-algebra and `U ⊆ ℂ`. A power series `f ∈ K⟦X⟧` is
*holonomic on `U`* over `k` (`PowerSeries.IsHolonomicOn k U f`) if it satisfies some nonzero linear
differential equation with coefficients in `k[X]` that has a full basis of meromorphic solutions at
every point of `U`. Only the singular points in `U`, where the leading coefficient vanishes, impose
a condition (`PowerSeries.isHolonomicOn_iff_forall_aeval_eq_zero_imp`). The other solutions of the
equation may have poles, and different equations may be used for different series.

These series form a `K`-algebra (`PowerSeries.holonomicSubalgebra`), which contains the polynomials
over `K` (`PowerSeries.isHolonomicOn_polynomial`). It is closed under multiplication by any rational
function with coefficients in `k` that has no pole at the origin, even one with poles in `U`
(`PowerSeries.IsHolonomicOn.of_smul_eq_smul`). In particular the expansions of such rational
functions are holonomic on every set (`PowerSeries.isHolonomicOn_of_coe_eq`). This fails for
rational functions with coefficients in `K`: if `k = ℚ` and `K = ℂ`, then `1 / (1 - π X)` is not
holonomic on any set, because every solution of an equation over `ℚ[X]` extends analytically to the
transcendental point `1 / π`, where the leading coefficient does not vanish.

To see that the sum and the product of two holonomic series `f` and `g` are holonomic, replace their
equations by first-order linear systems. An invertible matrix of meromorphic solutions exists for
the direct sum and for the tensor product of two systems as soon as one exists for each of them, and
it provides a full meromorphic solution basis for the scalar equation of `f + g` or `f * g`
extracted from the system (`PowerSeries.IsHolonomicOn.of_isSystemSolution`).

The field `k` can be replaced by a larger field that maps to `K` and to `ℂ`
(`PowerSeries.IsHolonomicOn.tower_top`), and the coefficients `K` of the series can be extended
(`PowerSeries.IsHolonomicOn.map`).

## Main definitions

* `PowerSeries.IsHolonomicOn k U f`: the series `f` satisfies a linear differential equation over
  `k[X]` that has a full meromorphic solution basis at every point of `U`.
* `PowerSeries.holonomicSubalgebra k K U`: the `K`-algebra of these series.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Definition 2.0.4, pp. 635–636.
* M. van der Put, M. F. Singer, *Galois Theory of Linear Differential Equations*, Grundlehren der
  mathematischen Wissenschaften 328, Springer, 2003, §2.1.
-/

public section

open Matrix Polynomial TauCeti TauCeti.meromorphicGerms
open scoped Kronecker LaurentSeries RatFunc

namespace PowerSeries

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K] [Algebra k ℂ] {U V : Set ℂ}
  {f g : K⟦X⟧}

/-! ### The definition -/

variable (k U) in
/-- A power series `f` is *holonomic on `U`* over `k` if it satisfies a linear differential equation
`∑ i ≤ n, pᵢ • f⁽ⁱ⁾ = 0` with `pᵢ ∈ k[X]` and `pₙ ≠ 0` that has a full meromorphic solution basis
at every point of `U`. -/
def IsHolonomicOn (f : K⟦X⟧) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → k[X]), p (Fin.last n) ≠ 0 ∧ ∑ i, p i • (d⁄dX)^[i] f = 0 ∧
    ∀ α ∈ U, HasMeromorphicSolutionBasisAt fun i ↦ ofPolynomial k α (p i)

/-- Unfolding `IsHolonomicOn`. -/
theorem isHolonomicOn_def : IsHolonomicOn k U f ↔
    ∃ (n : ℕ) (p : Fin (n + 1) → k[X]), p (Fin.last n) ≠ 0 ∧ ∑ i, p i • (d⁄dX)^[i] f = 0 ∧
      ∀ α ∈ U, HasMeromorphicSolutionBasisAt fun i ↦ ofPolynomial k α (p i) :=
  Iff.rfl

/-- The condition of being holonomic on `U` only concerns the singular points in `U` of the
differential equation, where its leading coefficient vanishes. -/
theorem isHolonomicOn_iff_forall_aeval_eq_zero_imp : IsHolonomicOn k U f ↔
    ∃ (n : ℕ) (p : Fin (n + 1) → k[X]), p (Fin.last n) ≠ 0 ∧ ∑ i, p i • (d⁄dX)^[i] f = 0 ∧
      ∀ α ∈ U, Polynomial.aeval α (p (Fin.last n)) = 0 →
        HasMeromorphicSolutionBasisAt fun i ↦ ofPolynomial k α (p i) := by
  refine exists₂_congr fun n p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun α _ ↦ ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  exact (eq_or_ne _ 0).elim h hasMeromorphicSolutionBasisAt_ofPolynomial_of_aeval_ne_zero

/-- A series that is holonomic on `U` is D-finite. -/
theorem IsHolonomicOn.isDFinite (hf : IsHolonomicOn k U f) : IsDFinite k f :=
  let ⟨n, p, hp, h, _⟩ := hf
  isDFinite_def.2 ⟨n, p, hp, h⟩

/-- A series that is holonomic on `U` is holonomic on every subset of `U`. -/
theorem IsHolonomicOn.mono (hf : IsHolonomicOn k U f) (h : V ⊆ U) : IsHolonomicOn k V f :=
  let ⟨n, p, hp, hpf, hU⟩ := hf
  ⟨n, p, hp, hpf, fun α hα ↦ hU α (h hα)⟩

/-- A series that is holonomic on `U` over `k` is holonomic on `U` over any field `k'` between `k`
and `K` whose map to `ℂ` extends that of `k`. -/
theorem IsHolonomicOn.tower_top {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' K]
    [IsScalarTower k k' K] [Algebra k' ℂ] [IsScalarTower k k' ℂ] (hf : IsHolonomicOn k U f) :
    IsHolonomicOn k' U f := by
  obtain ⟨n, p, hp, hpf, hU⟩ := hf
  refine ⟨n, fun i ↦ (p i).map (algebraMap k k'),
    (Polynomial.map_ne_zero_iff (algebraMap k k').injective).2 hp, ?_, fun α hα ↦ ?_⟩
  · simpa only [polynomial_map_algebraMap_smul] using hpf
  · simpa only [ofPolynomial_map_algebraMap] using hU α hα

/-- Applying a homomorphism `σ : K → K'` that is compatible with the maps from `k` to the
coefficients of a series preserves being holonomic on `U`. -/
protected theorem IsHolonomicOn.map {K' : Type*} [CommRing K'] [Algebra k K']
    (hf : IsHolonomicOn k U f) (σ : K →+* K')
    (hσ : ∀ x, σ (algebraMap k K x) = algebraMap k K' x) : IsHolonomicOn k U (map σ f) := by
  obtain ⟨n, p, hp, hpf, hU⟩ := hf
  refine ⟨n, p, hp, ?_, hU⟩
  simp only [iterate_derivative_map, ← map_polynomial_smul σ hσ, ← map_sum, hpf, map_zero]

/-- Being holonomic on the empty set is the same as being D-finite. -/
@[simp]
theorem isHolonomicOn_empty : IsHolonomicOn k ∅ f ↔ IsDFinite k f := by
  simp [isHolonomicOn_def, isDFinite_def]

/-- Polynomials with coefficients in `K` are holonomic on every set. -/
@[simp]
theorem isHolonomicOn_polynomial (P : K[X]) : IsHolonomicOn k U (P : K⟦X⟧) := by
  refine isHolonomicOn_iff_forall_aeval_eq_zero_imp.2
    ⟨P.natDegree + 1, Pi.single (Fin.last _) 1, by simp, ?_, fun α _ h ↦ by simp at h⟩
  rw [Finset.sum_eq_single (Fin.last _) (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp [iterate_derivative_coe, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _),
    -Function.iterate_succ]

/-- The image of a polynomial over `k` is holonomic on every set. -/
@[simp]
theorem isHolonomicOn_algebraMap (P : k[X]) : IsHolonomicOn k U (algebraMap k[X] K⟦X⟧ P) := by
  rw [algebraMap_apply', ← Polynomial.polynomial_map_coe]
  exact isHolonomicOn_polynomial _

/-- The zero series is holonomic on every set. -/
@[simp]
theorem isHolonomicOn_zero : IsHolonomicOn k U (0 : K⟦X⟧) := by
  simpa using isHolonomicOn_polynomial (k := k) (U := U) (0 : K[X])

/-- The constant series `1` is holonomic on every set. -/
@[simp]
theorem isHolonomicOn_one : IsHolonomicOn k U (1 : K⟦X⟧) := by
  simpa using isHolonomicOn_polynomial (k := k) (U := U) (1 : K[X])

/-- Constant series are holonomic on every set. -/
@[simp]
theorem isHolonomicOn_C (c : K) : IsHolonomicOn k U (C c : K⟦X⟧) := by
  simpa using isHolonomicOn_polynomial (k := k) (U := U) (Polynomial.C c)

/-- The variable is holonomic on every set. -/
@[simp]
theorem isHolonomicOn_X : IsHolonomicOn k U (X : K⟦X⟧) := by
  simpa using isHolonomicOn_polynomial (k := k) (U := U) (Polynomial.X : K[X])

/-! ### Linear systems -/

/-- **The system criterion.** Suppose that the entries of a vector `y` of power series satisfy a
linear differential system `q y' = M y` over `k[X]`, and that at each point of `U` the system has an
invertible matrix of meromorphic solutions. Then every quotient `b⁻¹ (c · y)` of a linear form in
`y` by a nonzero polynomial, if it is a power series, is holonomic on `U`. -/
theorem IsHolonomicOn.of_isSystemSolution {ι : Type*} [Fintype ι] [DecidableEq ι] {q b : k[X]}
    (hq : q ≠ 0) (hb : b ≠ 0) {M : Matrix ι ι k[X]} {y : Matrix ι Unit K⟦X⟧}
    (hy : Derivation.IsSystemSolution d⁄dX (algebraMap k[X] K⟦X⟧) q M y)
    (hU : ∀ α ∈ U, ∃ Y : Matrix ι ι (meromorphicGerms ℂ α),
      Derivation.IsSystemSolution derivation (ofPolynomial k α) q M Y ∧ IsUnit Y.det)
    {c : ι → k[X]} (hf : b • f = ∑ i, c i • y i ()) : IsHolonomicOn k U f := by
  obtain ⟨n, p, hp, h₁, h₂⟩ := Derivation.exists_equation_linearForm
    (Polynomial.mkDerivation k (1 : k[X])) hq b M c
  refine ⟨n, p, hp, ?_, fun α hα ↦ ?_⟩
  · simp only [Algebra.smul_def] at hf ⊢
    have hD (a : k[X]) : d⁄dX (algebraMap k[X] K⟦X⟧ a) =
        algebraMap k[X] K⟦X⟧ (Polynomial.mkDerivation k (1 : k[X]) a) := by
      rw [Polynomial.mkDerivation_one_eq_derivative, derivative_algebraMap_polynomial]
    have hreg : algebraMap k[X] K⟦X⟧ b ∈ nonZeroDivisors K⟦X⟧ :=
      mem_nonZeroDivisors_iff_right.2 fun x hx ↦ by
        rwa [mul_comm x, ← Algebra.smul_def, smul_eq_zero_iff_right hb] at hx
    exact h₁ K⟦X⟧ K d⁄dX _ hD hreg hy hf
  · obtain ⟨Y, hY, hdet⟩ := hU α hα
    refine hasMeromorphicSolutionBasisAt_def.2 <|
      h₂ _ ℂ derivation (ofPolynomial k α) (ofPolynomial_injective α) (fun a ↦ ?_) hY hdet
    rw [Polynomial.mkDerivation_one_eq_derivative, derivation_ofPolynomial]

/-- A series that is holonomic on `U` is a quotient of a linear form in the solution of a linear
system that has an invertible matrix of meromorphic solutions at each point of `U`. -/
theorem IsHolonomicOn.exists_isSystemSolution (hf : IsHolonomicOn k U f) :
    ∃ (n : ℕ) (q : k[X]) (M : Matrix (Fin n) (Fin n) k[X]) (c : Fin n → k[X])
      (y : Matrix (Fin n) Unit K⟦X⟧), q ≠ 0 ∧
      Derivation.IsSystemSolution d⁄dX (algebraMap k[X] K⟦X⟧) q M y ∧
      q • f = ∑ i, c i • y i () ∧ ∀ α ∈ U, ∃ Y : Matrix (Fin n) (Fin n) (meromorphicGerms ℂ α),
        Derivation.IsSystemSolution derivation (ofPolynomial k α) q M Y ∧ IsUnit Y.det := by
  obtain ⟨n, p, hp, hpf, hU⟩ := hf
  refine ⟨n, p (Fin.last n), Derivation.equationCompanion p,
    fun i ↦ if i.val = 0 then p (Fin.last n) else 0, _, hp,
    Derivation.isSystemSolution_equationCompanion (y := fun _ ↦ f)
      fun _ ↦ by simpa only [Algebra.smul_def] using hpf, ?_, fun α hα ↦ ?_⟩
  · cases n with
    | zero => simpa using hpf
    | succ n => simp
  · obtain ⟨y, hy, hsol⟩ := hasMeromorphicSolutionBasisAt_def.1 (hU α hα)
    refine ⟨_, Derivation.isSystemSolution_equationCompanion hsol, isUnit_iff_ne_zero.2 ?_⟩
    simpa [Derivation.wronskian_def] using
      Derivation.wronskian_ne_zero_of_linearIndependent _ (fun _ ↦ derivation_eq_zero_iff.1) hy

/-! ### Closure properties -/

/-- The sum of two series that are holonomic on `U` is holonomic on `U`. -/
theorem IsHolonomicOn.add (hf : IsHolonomicOn k U f) (hg : IsHolonomicOn k U g) :
    IsHolonomicOn k U (f + g) := by
  obtain ⟨m, q, M, c, y, hq, hy, hfy, hU⟩ := hf.exists_isSystemSolution
  obtain ⟨n, r, N, d, z, hr, hz, hgz, hV⟩ := hg.exists_isSystemSolution
  refine .of_isSystemSolution (mul_ne_zero hr hq) (mul_ne_zero hr hq)
    ((hy.mul_left r).fromRows (hz.mul_right q)) (fun α hα ↦ ?_)
    (c := Sum.elim (r • c) (q • d)) ?_
  · obtain ⟨Y, hY, hYu⟩ := hU α hα
    obtain ⟨Z, hZ, hZu⟩ := hV α hα
    exact ⟨_, (hY.mul_left r).fromBlocks (hZ.mul_right q), by
      rw [Matrix.det_fromBlocks_zero₂₁]
      exact hYu.mul hZu⟩
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fromRows_apply_inl,
      fromRows_apply_inr, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, ← hfy, ← hgz]
    rw [smul_add, mul_smul r q f, mul_comm r q, mul_smul q r g]

/-- The product of two series that are holonomic on `U` is holonomic on `U`. -/
theorem IsHolonomicOn.mul (hf : IsHolonomicOn k U f) (hg : IsHolonomicOn k U g) :
    IsHolonomicOn k U (f * g) := by
  obtain ⟨m, q, M, c, y, hq, hy, hfy, hU⟩ := hf.exists_isSystemSolution
  obtain ⟨n, r, N, d, z, hr, hz, hgz, hV⟩ := hg.exists_isSystemSolution
  refine .of_isSystemSolution (mul_ne_zero hr hq) (mul_ne_zero hr hq)
    (M := (r • M) ⊗ₖ (1 : Matrix (Fin n) (Fin n) k[X]) +
      (1 : Matrix (Fin m) (Fin m) k[X]) ⊗ₖ (q • N))
    (y := (y ⊗ₖ z).submatrix id fun _ ↦ ((), ())) (c := fun i ↦ c i.1 * d i.2)
    ?_ (fun α hα ↦ ?_) ?_
  · exact ((hy.mul_left r).kronecker (hz.mul_right q)).submatrix_right _
  · obtain ⟨Y, hY, hYu⟩ := hU α hα
    obtain ⟨Z, hZ, hZu⟩ := hV α hα
    refine ⟨_, (hY.mul_left r).kronecker (hZ.mul_right q), ?_⟩
    rw [Matrix.det_kronecker]
    exact (hYu.pow _).mul (hZu.pow _)
  · rw [Fintype.sum_prod_type]
    simp only [submatrix_apply, id_eq, kroneckerMap_apply]
    simp only [← smul_mul_smul_comm, ← Finset.mul_sum, ← Finset.sum_mul, ← hfy, ← hgz]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm r q]

/-- A multiple of a series that is holonomic on `U` by any constant in `K` is holonomic on `U`. -/
protected theorem IsHolonomicOn.smul (hf : IsHolonomicOn k U f) (c : K) :
    IsHolonomicOn k U (c • f) := by
  rw [smul_eq_C_mul]
  exact (isHolonomicOn_C c).mul hf

/-- If `f` is holonomic on `U` and `b • g = a • f` for polynomials `a` and `b ≠ 0` with coefficients
in `k`, then `g` is holonomic on `U`. In particular a product of `f` with a rational function that
has coefficients in `k` and no pole at the origin is holonomic on `U`, whether or not the rational
function has poles in `U`. -/
theorem IsHolonomicOn.of_smul_eq_smul (hf : IsHolonomicOn k U f) {a b : k[X]} (hb : b ≠ 0)
    (h : b • g = a • f) : IsHolonomicOn k U g := by
  obtain ⟨m, q, M, c, y, hq, hy, hfy, hU⟩ := hf.exists_isSystemSolution
  refine .of_isSystemSolution hq (mul_ne_zero hq hb) hy hU (c := a • c) ?_
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, ← hfy]
  rw [mul_smul q b g, h, smul_comm q a f]

/-- The expansion at the origin of a rational function with coefficients in `k` and without a pole
there is holonomic on every set, even one that contains poles of the function. -/
theorem isHolonomicOn_of_coe_eq {f : k⟦X⟧} {p : k⟮X⟯} (hp : (f : k⸨X⸩) = p) :
    IsHolonomicOn k U f := by
  have hf : (p.denom : k⟦X⟧) * f = p.num := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
    rw [coe_mul, hp, RatFunc.coe_coe, RatFunc.coe_coe, ← _root_.map_mul]
    exact congrArg _ ((div_eq_iff (RatFunc.algebraMap_ne_zero p.denom_ne_zero)).1
      p.num_div_denom |>.trans (mul_comm _ _)).symm
  refine isHolonomicOn_one.of_smul_eq_smul (a := p.num) (b := p.denom) p.denom_ne_zero ?_
  simpa [Algebra.smul_def, algebraMap_apply'] using hf

/-- Multiplication by a nonzero polynomial with coefficients in `k` preserves and reflects being
holonomic on `U`. -/
theorem isHolonomicOn_polynomial_smul_iff {p : k[X]} (hp : p ≠ 0) :
    IsHolonomicOn k U (p • f) ↔ IsHolonomicOn k U f :=
  ⟨fun h ↦ h.of_smul_eq_smul (a := 1) hp (one_smul _ _).symm,
    fun h ↦ h.of_smul_eq_smul (b := 1) one_ne_zero (one_smul _ _)⟩

/-- The negative of a series that is holonomic on `U` is holonomic on `U`. -/
theorem IsHolonomicOn.neg (hf : IsHolonomicOn k U f) : IsHolonomicOn k U (-f) :=
  hf.of_smul_eq_smul (a := -1) (b := 1) one_ne_zero (by rw [neg_smul, one_smul, one_smul])

/-- The difference of two series that are holonomic on `U` is holonomic on `U`. -/
theorem IsHolonomicOn.sub (hf : IsHolonomicOn k U f) (hg : IsHolonomicOn k U g) :
    IsHolonomicOn k U (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

variable (k K U) in
/-- The `K`-algebra of power series over `K` that are holonomic on `U`, with equations over `k`. -/
def holonomicSubalgebra : Subalgebra K K⟦X⟧ where
  carrier := {f | IsHolonomicOn k U f}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' c := isHolonomicOn_C c

/-- Membership in the algebra of holonomic series on `U`. -/
@[simp]
theorem mem_holonomicSubalgebra : f ∈ holonomicSubalgebra k K U ↔ IsHolonomicOn k U f :=
  Iff.rfl

variable (k K) in
/-- The algebra of holonomic series on `U` shrinks as `U` grows. -/
theorem holonomicSubalgebra_antitone : Antitone (holonomicSubalgebra k K) :=
  fun _ _ h _ hf ↦ hf.mono h

end PowerSeries
