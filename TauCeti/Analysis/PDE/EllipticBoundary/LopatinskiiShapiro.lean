/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Wronskian
public import TauCeti.Analysis.PDE.EllipticBoundary.HalfLineSolution
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# The Lopatinskii–Shapiro condition at one tangential frequency

Let `p` be the polynomial `τ ↦ L°(ξ′ + nτ)` of a scalar elliptic operator with coefficients frozen
at a boundary point, at a tangential frequency `ξ′ ≠ 0`, and let `q h`, `h ∈ ι`, be the polynomials
`τ ↦ B°_h(ξ′ + nτ)` of the boundary operators. The pair satisfies the **Lopatinskii–Shapiro
condition** at `ξ′` (`Polynomial.IsLopatinskiiShapiroAt p q`) when for every boundary datum
`c : ι → ℂ` there is exactly one bounded solution `v` of `p(D_t) v = 0` on the half-line with
`(q h)(D_t) v (0) = c h` for every `h`.

When `p` has no real root the bounded solutions are the solutions of `M⁺(D_t) v = 0`, a space of
dimension `m⁺ = deg M⁺`, and the condition says that the boundary map
`v ↦ ((q h)(D_t) v (0))_h` (`Polynomial.lopatinskiiShapiroMap`) is a linear bijection from that
space onto `ι → ℂ` (`Polynomial.isLopatinskiiShapiroAt_iff_bijective`). In particular it forces
the number of boundary conditions to be `m⁺`
(`Polynomial.IsLopatinskiiShapiroAt.natDegree_plusFactor_eq`), it fails when `p` and all the
`q h` share a root in the closed upper half-plane
(`Polynomial.not_isLopatinskiiShapiroAt_of_isRoot`), and it is unchanged when the boundary
operators are replaced by an invertible linear combination of them
(`Polynomial.isLopatinskiiShapiroAt_sum_C_mul_iff`). The Dirichlet conditions
`D_t^k v (0)`, `k < m⁺`, always satisfy it (`Polynomial.isLopatinskiiShapiroAt_X_pow`), by
uniqueness for the initial value problem.

**The algebraic form.** On the solutions of `M⁺(D_t) v = 0` the operator `(q h)(D_t)` only sees
the remainder of `q h` modulo `M⁺`, and `(r, v) ↦ r(D_t) v (0)` pairs the polynomials of degree
`< m⁺` perfectly with these solutions. So when there are `m⁺` boundary operators (that is, as
many as roots of `p` in the upper half-plane, `Polynomial.natDegree_plusFactor_eq_upperRootCount`)
the condition holds exactly when the remainders `q h %ₘ M⁺` are linearly independent
(`Polynomial.isLopatinskiiShapiroAt_iff_linearIndependent`), a condition on polynomials that no
longer mentions the differential equation. With a single root `a` in the upper half-plane and a
single boundary operator `q`, it reads `q(a) ≠ 0`
(`Polynomial.isLopatinskiiShapiroAt_iff_eval_ne_zero`). With a double root `a` and two boundary
operators `q₀`, `q₁`, it reads `(q₀ q₁' - q₀' q₁)(a) ≠ 0`, the Wronskian of the pair at `a`
(`Polynomial.isLopatinskiiShapiroAt_iff_eval_wronskian_ne_zero`).

## References

* Ya. B. Lopatinskii, *On a method of reducing boundary problems for a system of differential
  equations of elliptic type to regular integral equations*, Ukrain. Mat. Ž. 5 (1953).
* Z. Ya. Shapiro, *On general boundary problems for equations of elliptic type*, Izv. Akad. Nauk
  SSSR Ser. Mat. 17 (1953).
* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl.
  Math. 17 (1964), Section 1.
* J. T. Wloka, B. Rowley, B. Lawruk, *Boundary value problems for elliptic systems*, Cambridge
  University Press (1995), Chapters 9 and 10.
-/

public section

noncomputable section

open Complex
open scoped ContDiff Matrix

namespace Polynomial

variable {ι : Type*} {p : ℂ[X]} {q : ι → ℂ[X]}

/-- **The Lopatinskii–Shapiro condition at one tangential frequency**: for every `c : ι → ℂ`
there is exactly one bounded solution `v` of `p(D_t) v = 0` on the half-line with
`(q h)(D_t) v (0) = c h` for every `h`. -/
def IsLopatinskiiShapiroAt (p : ℂ[X]) (q : ι → ℂ[X]) : Prop :=
  ∀ c : ι → ℂ, ∃! v : ℝ → ℂ, IsBoundedHalfLineSolution p v ∧ ∀ h, polyDerivOp (q h) v 0 = c h

theorem isLopatinskiiShapiroAt_def :
    IsLopatinskiiShapiroAt p q ↔
      ∀ c : ι → ℂ, ∃! v : ℝ → ℂ, IsBoundedHalfLineSolution p v ∧
        ∀ h, polyDerivOp (q h) v 0 = c h :=
  (Iff.rfl)

/-- The boundary map `v ↦ ((q h)(D_t) v (0))_h` on the solutions of `M⁺(D_t) v = 0`, which are
the bounded solutions of `p(D_t) v = 0` when `p` has no real root. -/
def lopatinskiiShapiroMap (p : ℂ[X]) (q : ι → ℂ[X]) :
    polyDerivOpKer (plusFactor p) →ₗ[ℂ] ι → ℂ where
  toFun v h := polyDerivOp (q h) v 0
  map_add' v w := by
    ext h
    rw [Submodule.coe_add, polyDerivOp_add_right (mem_polyDerivOpKer.mp v.property).1
      (mem_polyDerivOpKer.mp w.property).1]
    rfl
  map_smul' c v := by
    ext h
    rw [Submodule.coe_smul, polyDerivOp_smul_right]
    rfl

@[simp]
theorem lopatinskiiShapiroMap_apply (v : polyDerivOpKer (plusFactor p)) (h : ι) :
    lopatinskiiShapiroMap p q v h = polyDerivOp (q h) v 0 :=
  (rfl)

/-- If `p` has no real root, the Lopatinskii–Shapiro condition says that the boundary map is a
bijection from the bounded solutions onto the boundary data. -/
theorem isLopatinskiiShapiroAt_iff_bijective (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) :
    IsLopatinskiiShapiroAt p q ↔ Function.Bijective (lopatinskiiShapiroMap p q) := by
  have hmem : ∀ v, IsBoundedHalfLineSolution p v ↔ v ∈ polyDerivOpKer (plusFactor p) :=
    fun v ↦ (isBoundedHalfLineSolution_iff hreal).trans mem_polyDerivOpKer.symm
  constructor
  · intro h
    refine ⟨fun v w hvw ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨u, -, hu⟩ := h (lopatinskiiShapiroMap p q v)
      have hv := hu v ⟨(hmem v).mpr v.property, fun k ↦ rfl⟩
      have hw := hu w ⟨(hmem w).mpr w.property, fun k ↦ (congrFun hvw k).symm⟩
      exact Subtype.ext (hv.trans hw.symm)
    · obtain ⟨u, ⟨hu, huc⟩, -⟩ := h c
      exact ⟨⟨u, (hmem u).mp hu⟩, _root_.funext huc⟩
  · intro hb c
    obtain ⟨v, hv⟩ := hb.2 c
    refine ⟨v, ⟨(hmem v).mpr v.property, fun k ↦ congrFun hv k⟩, fun u hu ↦ ?_⟩
    have := @hb.1 ⟨u, (hmem u).mp hu.1⟩ v
      (_root_.funext fun k ↦ (hu.2 k).trans (congrFun hv k).symm)
    exact congrArg Subtype.val this

/-- **The count.** If `p` has no real root and the Lopatinskii–Shapiro condition holds with the
boundary operators indexed by `ι`, then `p` has exactly `card ι` roots in the upper half-plane,
counted with multiplicity (`Polynomial.natDegree_plusFactor`). -/
theorem IsLopatinskiiShapiroAt.natDegree_plusFactor_eq [Fintype ι]
    (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) (h : IsLopatinskiiShapiroAt p q) :
    (plusFactor p).natDegree = Fintype.card ι := by
  have hb := (isLopatinskiiShapiroAt_iff_bijective hreal).mp h
  have := finiteDimensional_polyDerivOpKer (plusFactor_ne_zero p)
  rw [← finrank_polyDerivOpKer (plusFactor p), (LinearEquiv.ofBijective _ hb).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

/-- **A common root in the closed upper half-plane.** If `p` and every boundary polynomial `q h`
vanish at some `σ` with `0 ≤ Im σ`, the Lopatinskii–Shapiro condition fails: the solution `e^{iσt}`
of `p(D_t) v = 0`, bounded on `[0, ∞)`, and the solution `0` both have vanishing boundary data. -/
theorem not_isLopatinskiiShapiroAt_of_isRoot {σ : ℂ} (hσ : 0 ≤ σ.im) (hp : p.IsRoot σ)
    (hq : ∀ h, (q h).IsRoot σ) : ¬IsLopatinskiiShapiroAt p q := by
  intro H
  have he : IsBoundedHalfLineSolution p (fun t : ℝ ↦ exp (I * σ * t)) := by
    obtain ⟨hs, heq⟩ := mem_polyDerivOpKer.mp (cexp_mem_polyDerivOpKer hp)
    refine isBoundedHalfLineSolution_def.mpr ⟨hs, heq, 1, fun t ht ↦ ?_⟩
    rw [norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonneg hσ (Set.mem_Ici.mp ht)
  have h0 : IsBoundedHalfLineSolution p 0 :=
    isBoundedHalfLineSolution_def.mpr ⟨contDiff_const, fun t ↦ by simp, 0, fun t _ ↦ by simp⟩
  have := (H 0).unique ⟨he, fun h ↦ by simp [polyDerivOp_cexp, (hq h).eq_zero]⟩
    ⟨h0, fun h ↦ by simp⟩
  simpa using congrFun this 0

/-- If one of the boundary polynomials is zero, the Lopatinskii–Shapiro condition fails: the
boundary datum `1` cannot be attained on that component. -/
theorem not_isLopatinskiiShapiroAt_of_eq_zero {ι : Type*} {p : ℂ[X]} {q : ι → ℂ[X]} {i : ι}
    (hq : q i = 0) : ¬IsLopatinskiiShapiroAt p q := by
  intro H
  obtain ⟨v, ⟨-, hv⟩, -⟩ := H (fun _ => 1)
  have hi := hv i
  rw [hq] at hi
  simp at hi

/-- **Invariance.** Replacing the boundary operators by an invertible linear combination of them
does not change the Lopatinskii–Shapiro condition. -/
theorem isLopatinskiiShapiroAt_sum_C_mul_iff [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : IsUnit G.det) :
    IsLopatinskiiShapiroAt p (fun h ↦ ∑ k, C (G h k) * q k) ↔ IsLopatinskiiShapiroAt p q := by
  have hb : ∀ (v : ℝ → ℂ) (c : ι → ℂ),
      (∀ h, polyDerivOp (∑ k, C (G h k) * q k) v 0 = c h) ↔
        ∀ h, polyDerivOp (q h) v 0 = (G⁻¹ *ᵥ c) h := by
    intro v c
    have hsum : ∀ h, polyDerivOp (∑ k, C (G h k) * q k) v 0 =
        (G *ᵥ fun k ↦ polyDerivOp (q k) v 0) h := by
      intro h
      simp [polyDerivOp_finset_sum, Matrix.mulVec, dotProduct]
    simp only [hsum, ← _root_.funext_iff]
    constructor
    · rintro rfl
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
    · intro h
      rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  simp only [IsLopatinskiiShapiroAt, hb]
  constructor
  · intro H c
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG] using H (G *ᵥ c)
  · exact fun H c ↦ H _

/-- With `m⁺` boundary operators, the boundary map is bijective as soon as every solution of
`M⁺(D_t) v = 0` in its kernel has vanishing initial data `D_t^k v (0)`, `k < m⁺`. -/
private theorem bijective_lopatinskiiShapiroMap_of_iteratedDeriv_eq_zero [Fintype ι]
    (hm : (plusFactor p).natDegree = Fintype.card ι)
    (h : ∀ v : polyDerivOpKer (plusFactor p), lopatinskiiShapiroMap p q v = 0 →
      ∀ k < (plusFactor p).natDegree, iteratedDeriv k (v : ℝ → ℂ) 0 = 0) :
    Function.Bijective (lopatinskiiShapiroMap p q) := by
  have := finiteDimensional_polyDerivOpKer (plusFactor_ne_zero p)
  have hinj : Function.Injective (lopatinskiiShapiroMap p q) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' := mem_polyDerivOpKer.mp v.property
    exact Subtype.ext (eq_zero_of_polyDerivOp_eq_zero_of_iteratedDeriv_eq_zero
      (plusFactor_ne_zero p) hv'.1 hv'.2 (t₀ := 0) (h v hv))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_polyDerivOpKer, hm, Module.finrank_fintype_fun_eq_card])).mp hinj⟩

/-- **The Dirichlet conditions.** If `p` has no real root, the conditions `D_t^k v (0) = c_k`,
`k < m⁺ = deg M⁺`, satisfy the Lopatinskii–Shapiro condition: a solution of `M⁺(D_t) v = 0` is
determined by its first `m⁺` derivatives at `0`. -/
theorem isLopatinskiiShapiroAt_X_pow (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) :
    IsLopatinskiiShapiroAt p fun k : Fin (plusFactor p).natDegree ↦ X ^ (k : ℕ) := by
  rw [isLopatinskiiShapiroAt_iff_bijective hreal]
  refine bijective_lopatinskiiShapiroMap_of_iteratedDeriv_eq_zero (Fintype.card_fin _).symm
    fun v hv k hk ↦ ?_
  have := congrFun hv ⟨k, hk⟩
  rw [lopatinskiiShapiroMap_apply, polyDerivOp_X_pow] at this
  simpa using this

/-- The boundary map pairs a combination of the remainders of the `q h` modulo `M⁺` with a solution
of `M⁺(D_t) v = 0` through the boundary values `(q h)(D_t) v (0)`. -/
private theorem polyDerivOp_sum_smul_modByMonic_plusFactor [Fintype ι] (g : ι → ℂ)
    (v : polyDerivOpKer (plusFactor p)) :
    polyDerivOp (∑ h, g h • (q h %ₘ plusFactor p)) v 0 =
      ∑ h, g h * lopatinskiiShapiroMap p q v h := by
  simp only [polyDerivOp_finset_sum, Finset.sum_apply, smul_eq_C_mul, polyDerivOp_C_mul,
    polyDerivOp_modByMonic_of_mem_polyDerivOpKer v.property, Pi.smul_apply, smul_eq_mul,
    lopatinskiiShapiroMap_apply]

/-- **The algebraic form.** If `p` has no real root and as many roots in the upper half-plane as
there are boundary operators, the Lopatinskii–Shapiro condition holds exactly when the remainders
of the boundary polynomials `q h` modulo `M⁺ = Polynomial.plusFactor p` are linearly independent.

Without the count the condition fails whatever the `q h` are
(`Polynomial.IsLopatinskiiShapiroAt.natDegree_plusFactor_eq`). -/
theorem isLopatinskiiShapiroAt_iff_linearIndependent [Fintype ι]
    (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) (hm : upperRootCount p = Fintype.card ι) :
    IsLopatinskiiShapiroAt p q ↔ LinearIndependent ℂ fun h ↦ q h %ₘ plusFactor p := by
  rw [← natDegree_plusFactor_eq_upperRootCount] at hm
  rw [isLopatinskiiShapiroAt_iff_bijective hreal]
  constructor
  · -- Test a vanishing combination against the solutions with data `Pi.single h 1`.
    intro hb
    classical
    refine Fintype.linearIndependent_iff.mpr fun g hg h ↦ ?_
    obtain ⟨v, hv⟩ := hb.2 (Pi.single h 1)
    have := polyDerivOp_sum_smul_modByMonic_plusFactor (q := q) g v
    rw [hg, polyDerivOp_zero, hv] at this
    simpa [Pi.single_apply] using this.symm
  · -- The `m⁺` independent remainders span the polynomials of degree `< m⁺`, so a solution in
    -- the kernel of the boundary map has vanishing initial data.
    intro hli
    have hspan : Submodule.span ℂ (Set.range fun h ↦ q h %ₘ plusFactor p) =
        degreeLT ℂ (plusFactor p).natDegree := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨h, rfl⟩
        exact modByMonic_mem_degreeLT (monic_plusFactor p) _
      · rw [finrank_span_eq_card hli, finrank_degreeLT, hm]
    refine bijective_lopatinskiiShapiroMap_of_iteratedDeriv_eq_zero hm fun v hv k hk ↦ ?_
    have hk' : X ^ k ∈ Submodule.span ℂ (Set.range fun h ↦ q h %ₘ plusFactor p) := by
      rw [hspan, mem_degreeLT, degree_X_pow]
      exact_mod_cast hk
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hk'
    have := polyDerivOp_sum_smul_modByMonic_plusFactor (q := q) g v
    rw [hg, hv, polyDerivOp_X_pow] at this
    simpa using this

/-- **One boundary operator.** If `p` has no real root and a single root `a` in the upper
half-plane, so that `M⁺ = X - a`, a single boundary operator `q` satisfies the
Lopatinskii–Shapiro condition exactly when `q(a) ≠ 0`: the bounded solutions are the multiples
of `e^{iat}`, on which `q(D_t)` acts as multiplication by `q(a)`. -/
theorem isLopatinskiiShapiroAt_iff_eval_ne_zero [Unique ι] {a : ℂ}
    (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) (ha : plusFactor p = X - C a) :
    IsLopatinskiiShapiroAt p q ↔ (q default).eval a ≠ 0 := by
  have hm : upperRootCount p = Fintype.card ι := by
    rw [← natDegree_plusFactor_eq_upperRootCount, ha, natDegree_X_sub_C, Fintype.card_unique]
  rw [isLopatinskiiShapiroAt_iff_linearIndependent hreal hm, linearIndependent_unique_iff, ha,
    modByMonic_X_sub_C_eq_C_eval, ne_eq, C_eq_zero]

/-- **A double root.** If `p` has no real root and a single root `a` in the upper half-plane, of
multiplicity two, so that `M⁺ = (X - a)²`, two boundary operators `q 0` and `q 1` satisfy the
Lopatinskii–Shapiro condition exactly when their Wronskian `q₀ q₁' - q₀' q₁` does not vanish at
`a`. The remainder of `q h` modulo `(X - a)²` is `(q h)(a) + (q h)'(a) (X - a)`
(`Polynomial.modByMonic_X_sub_C_sq`), and the Wronskian at `a` is the determinant of these
coordinates. -/
theorem isLopatinskiiShapiroAt_iff_eval_wronskian_ne_zero {q : Fin 2 → ℂ[X]} {a : ℂ}
    (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) (ha : plusFactor p = (X - C a) ^ 2) :
    IsLopatinskiiShapiroAt p q ↔ ((q 0).wronskian (q 1)).eval a ≠ 0 := by
  have hm : upperRootCount p = Fintype.card (Fin 2) := by
    rw [← natDegree_plusFactor_eq_upperRootCount, ha, (monic_X_sub_C a).natDegree_pow,
      natDegree_X_sub_C, Fintype.card_fin]
  -- The remainder of `q h` modulo `(X - a)²` has the coordinates `q h (a)` and `(q h)' (a)` in
  -- the basis `1, X - a`; these coordinates form the rows of the matrix `A`.
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun h ↦ ![(q h).eval a, (q h).derivative.eval a]
  let ψ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ[X] :=
    Fintype.linearCombination ℂ fun k : Fin 2 ↦ (X - C a) ^ (k : ℕ)
  have hψ : LinearMap.ker ψ = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective (g := TauCeti.taylorJet a 2)
      (TauCeti.taylorJet_sum_smul_X_sub_C_pow a))
  have hrem : (fun h ↦ q h %ₘ plusFactor p) = ψ ∘ A.row := by
    ext1 h
    simp [ha, modByMonic_X_sub_C_sq, ψ, A, Fintype.linearCombination_apply, smul_eq_C_mul]
  have hdet : A.det = ((q 0).wronskian (q 1)).eval a := by
    simp [A, Matrix.det_fin_two, wronskian]
  rw [isLopatinskiiShapiroAt_iff_linearIndependent hreal hm, hrem,
    LinearMap.linearIndependent_iff ψ hψ, Matrix.linearIndependent_row_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]

end Polynomial
