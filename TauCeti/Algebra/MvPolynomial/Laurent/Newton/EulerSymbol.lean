/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.FaceEval
public import TauCeti.Algebra.MvPolynomial.Laurent.TwistedDeRham
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.MvPolynomial.Laurent.Newton.FiniteType
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Nondegeneracy and the leading forms of the Euler derivatives

Let `φ` be a Laurent polynomial in the variables `x_1, …, x_n`, with Newton polytope `Δ`,
and let `gr` be the associated graded ring of the Newton filtration of the cone algebra
(`TauCeti.LaurentRing.NewtonGraded`). The Euler derivatives `θ_i φ`, where `θ_i = x_i ∂/∂x_i`,
have Newton height at most one. Let `F_i` be the symbol of `θ_i φ` in degree one
(`TauCeti.LaurentRing.newtonEulerSymbol`). This file proves that, over an algebraically closed
field, `φ` is Newton nondegenerate if and only if `gr / (F_1, …, F_n)` is finite dimensional
(`TauCeti.LaurentRing.isNewtonNondegenerate_iff_finite_quotient`).

When `Δ` is full dimensional, `gr` has dimension `n`, so this says that `φ` is nondegenerate exactly
when `F_1, …, F_n` is a homogeneous system of parameters of `gr`. This is the geometric half of
Kouchnirenko's theorem that `F_1, …, F_n` is then a regular sequence on `gr`; the other half, not
proved here, is that `gr` is Cohen–Macaulay. The equivalence does not require `Δ` to be full
dimensional, and it holds for any number of variables, since only finitely many occur in `φ`.

## Proof

By `TauCeti.LaurentRing.NewtonGraded.exists_eq_faceEval`, a point of `gr` is the evaluation at a
point `z` of the torus along a face `σ` of `Δ` not containing the origin, and there `F_i` has the
value `(θ_i φ_σ)(z)`. The empty face gives the point at which all `x^m` with `m ≠ 0` vanish, the
vertex of `Spec gr`. So nondegeneracy says that the `F_i` have no common zero other than the vertex
(`TauCeti.LaurentRing.isNewtonNondegenerate_iff_forall_algHom`). If this holds, then by the
Nullstellensatz the monomials `x^m` with `m ≠ 0` are nilpotent modulo the `F_i`, and the quotient,
a finitely generated algebra, is finite dimensional. Conversely, if the quotient is finite, then
only finitely many of its homogeneous parts are nonzero, so for each `m ≠ 0` some `x^{nm}` lies in
the ideal `(F_1, …, F_n)`, and `x^m` vanishes at all of its zeros. This direction holds over every
commutative ring. The other one needs the field to be algebraically closed: `(x² + y²)²` is
nondegenerate over `ℝ`, where nondegeneracy only tests real points, but not over `ℂ`.

## References

* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §2.
* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997), §2.
-/

public section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### The leading forms of the Euler derivatives -/

section EulerSymbol

variable [CommRing R] (φ : LaurentRing R K)

/-- The **leading form of the Euler derivative** `θ_i φ`: its symbol in degree `1` in the
associated graded ring of the Newton filtration. It is `0` if `θ_i φ` has Newton height less
than `1`. -/
noncomputable def newtonEulerSymbol (i : K) : NewtonGraded φ :=
  newtonSymbol φ 1 ⟨eulerDerivation i φ, eulerDerivation_self_mem_newtonFiltration_one φ i⟩

theorem newtonEulerSymbol_def (i : K) :
    newtonEulerSymbol φ i = newtonSymbol φ 1
      ⟨eulerDerivation i φ, eulerDerivation_self_mem_newtonFiltration_one φ i⟩ := (rfl)

/-- The leading form of `θ_i φ` is homogeneous of Newton degree `1`. -/
theorem newtonEulerSymbol_mem_newtonGradedPiece (i : K) :
    newtonEulerSymbol φ i ∈ newtonGradedPiece φ 1 :=
  range_newtonSymbol (φ := φ) 1 ▸ LinearMap.mem_range_self _ _

variable {φ}

namespace NewtonGraded

/-- The coordinate of the leading form of `θ_i φ` on `x^m` is `m_i` times the coefficient of `x^m`
in `φ` when `h(m) = 1`, and `0` otherwise. -/
@[simp]
theorem basis_repr_newtonEulerSymbol (i : K) (m : newtonConeMonoid φ) :
    (basis φ).repr (newtonEulerSymbol φ i) m =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = 1 then
        ((m : K →₀ ℤ) i : R) * φ.coeff m else 0 := by
  rw [newtonEulerSymbol_def, basis_repr_newtonSymbol, coeff_eulerDerivation]

/-- At a point `z` of the face `σ = {x ∈ Δ(φ) | l x = 1}`, the leading form of `θ_i φ` takes the
value at `z` of the Euler derivative `θ_i φ_σ` of the face polynomial. -/
theorem faceEval_newtonEulerSymbol {A : Type*} [CommRing A] [Algebra R A]
    (l : Module.Dual ℝ (K → ℝ)) (hl : ∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1)
    (z : K → Aˣ) (i : K) :
    faceEval l hl z (newtonEulerSymbol φ i) =
      aeval z (eulerDerivation i (facePolynomial φ {x | x ∈ newtonPolytope φ ∧ l x = 1})) := by
  rw [newtonEulerSymbol_def, faceEval_newtonSymbol_one, eulerDerivation_facePolynomial]

end NewtonGraded

end EulerSymbol

open NewtonGraded

/-! ### Nondegeneracy in terms of points of the graded ring -/

section Points

/-- `φ` is Newton nondegenerate exactly when, among the evaluations of `gr` along the faces of
`Δ(φ)` not containing the origin, only those at the vertex, where every `x^m` with `m ≠ 0` vanishes,
are common zeros of the leading forms of the Euler derivatives of `φ`. -/
theorem isNewtonNondegenerate_iff_forall_faceEval [CommRing R]
    {φ : LaurentRing R K} :
    IsNewtonNondegenerate φ ↔ ∀ (l : Module.Dual ℝ (K → ℝ))
      (hl : ∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1) (z : K → Rˣ),
      (∀ i, faceEval l hl z (newtonEulerSymbol φ i) = 0) →
        ∀ m, m ≠ 0 → faceEval l hl z (basis φ m) = 0 := by
  nontriviality R using Subsingleton.elim φ 0, isNewtonNondegenerate_zero
  rw [isNewtonNondegenerate_iff]
  refine ⟨fun hnd l hl z hz m hm ↦ ?_, fun h σ hσ hne h0 z ↦ ?_⟩
  · by_contra hm0
    rw [← ne_eq, faceEval_basis_ne_zero_iff] at hm0
    have hmC := mem_newtonConeMonoid.1 m.property
    set g := gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) with hg
    have hpos : 0 < g := by
      by_contra! hg0
      exact hm (Subtype.ext (latticePoint_eq_zero_iff.1
        (eq_zero_of_mem_hull_newtonPolytope_of_gauge_le_zero hmC hg0)))
    -- `σ = {x ∈ Δ | l x = 1}` is a nonempty exposed face, containing `m / h(m)`
    obtain ⟨i, hi⟩ := hnd {x | x ∈ newtonPolytope φ ∧ l x = 1}
      (isExposed_newtonPolytope_setOf_apply_eq l
        (newtonPolytope_subset_of_convex (convex_halfSpace_le l.isLinear 1) (by simp) hl))
      ⟨g⁻¹ • latticePoint (m : K →₀ ℤ), (Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne' _ _).1
          ((mem_hull_newtonPolytope_and_gauge_le_iff φ).1 ⟨hmC, hg.ge⟩).2,
        by rw [map_smul, hm0, smul_eq_mul, inv_mul_cancel₀ hpos.ne']⟩
      (fun h ↦ by simpa using h.2) z
    exact hi ((faceEval_newtonEulerSymbol l hl z i).symm.trans (hz i))
  · by_contra! hz
    obtain ⟨t, ht, htσ⟩ := exists_mem_support_latticePoint_mem_of_isExposed hσ hne h0
    obtain ⟨l, c, hc, hle, rfl⟩ :=
      hσ.eq_setOf_apply_eq_of_zero_notMem hne (zero_mem_newtonPolytope φ) h0
    -- rescale the functional exposing `σ` so that its value on `σ` is `1`
    let l' : Module.Dual ℝ (K → ℝ) := c⁻¹ • l.toLinearMap
    have hl' (x : K → ℝ) : l' x = 1 ↔ l x = c := by
      simp [l', inv_mul_eq_one₀ hc.ne', eq_comm]
    have hl : ∀ t ∈ φ.coeff.support, l' (latticePoint t) ≤ 1 := fun t ht ↦ by
      simpa [l', inv_mul_le_one₀ hc] using hle _ (latticePoint_mem_newtonPolytope ht)
    have htC := mem_newtonConeMonoid_of_mem_support ht
    have ht1 : l' (latticePoint t) = 1 := (hl' _).2 htσ.2
    refine (faceEval_basis_ne_zero_iff l' hl z (m := ⟨t, htC⟩)).2 ?_
      (h l' hl z (fun i ↦ ?_) ⟨t, htC⟩ fun h0 ↦ ?_)
    · refine (apply_latticePoint_le_gauge_newtonPolytope hl ⟨t, htC⟩).antisymm ?_
      rw [ht1]
      exact gauge_le_one_of_mem htσ.1
    · simpa only [faceEval_newtonEulerSymbol, hl'] using hz i
    · rw [show t = 0 from congrArg Subtype.val h0] at ht1
      simp at ht1

/-- Over a field `k`, `φ` is Newton nondegenerate exactly when the leading forms of its Euler
derivatives have no common zero among the `k`-points of the Newton graded ring other than the
vertex, the point at which every `x^m` with `m ≠ 0` vanishes. -/
theorem isNewtonNondegenerate_iff_forall_algHom {k : Type*} [Field k]
    {φ : LaurentRing k K} :
    IsNewtonNondegenerate φ ↔ ∀ χ : NewtonGraded φ →ₐ[k] k,
      (∀ i, χ (newtonEulerSymbol φ i) = 0) → ∀ m, m ≠ 0 → χ (basis φ m) = 0 := by
  rw [isNewtonNondegenerate_iff_forall_faceEval]
  refine ⟨fun h χ ↦ ?_, fun h l hl z ↦ h _⟩
  obtain ⟨l, hl, z, rfl⟩ := exists_eq_faceEval χ
  exact h l hl z

end Points

/-! ### Nondegeneracy and finiteness of the quotient -/

section Finite

/-- If the quotient of the Newton graded ring by the leading forms of the Euler derivatives of `φ`
is a finite module, then `φ` is Newton nondegenerate. The coefficients may be any commutative
ring. -/
theorem isNewtonNondegenerate_of_finite_quotient [CommRing R] {φ : LaurentRing R K}
    [Module.Finite R (NewtonGraded φ ⧸ Ideal.span (Set.range (newtonEulerSymbol φ)))] :
    IsNewtonNondegenerate φ := by
  nontriviality R using Subsingleton.elim φ 0, isNewtonNondegenerate_zero
  classical
  refine isNewtonNondegenerate_iff_forall_faceEval.2 fun l hl z hz m hm ↦ ?_
  set I := Ideal.span (Set.range (newtonEulerSymbol φ))
  have hIhom : I.IsHomogeneous (newtonGradedPiece φ) := Ideal.homogeneous_span _ _ <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, newtonEulerSymbol_mem_newtonGradedPiece φ i⟩
  have hker : I ≤ RingHom.ker (faceEval l hl z) := Ideal.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact hz i
  by_contra hm0
  rw [← ne_eq, faceEval_basis_ne_zero_iff] at hm0
  set g := gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ))
  have hg0 : g ≠ 0 := fun h ↦ hm (Subtype.ext (latticePoint_eq_zero_iff.1
    (eq_zero_of_mem_hull_newtonPolytope_of_gauge_le_zero (mem_newtonConeMonoid.1 m.property) h.le)))
  -- the quotient has only finitely many nonzero homogeneous parts, so some `x^{nm}` is in `I`
  have hfin := InternalGrading.finite_piece_ne_bot
    ⟨_, GradedAlgebra.isInternal_quotientPiece (newtonGradedPiece φ) I hIhom⟩
  obtain ⟨n, hn⟩ := (hfin.preimage (f := fun n : ℕ ↦ (n : ℝ) * g)
    fun a _ b _ h ↦ Nat.cast_injective (mul_right_cancel₀ hg0 h)).infinite_compl.nonempty
  have hgn : gauge (newtonPolytope φ) (latticePoint ((n • m : newtonConeMonoid φ) : K →₀ ℤ)) =
      n * g := by
    rw [AddSubmonoidClass.coe_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      gauge_smul_of_nonneg n.cast_nonneg, smul_eq_mul]
  have hmem : basis φ (n • m) ∈ I := (GradedAlgebra.quotientPiece_eq_bot_iff _ _).1
    (not_not.1 hn) _ (by simpa only [hgn] using basis_mem_newtonGradedPiece (n • m))
  refine (faceEval_basis_ne_zero_iff l hl z (m := n • m)).2 ?_ (hker hmem)
  rw [hgn, AddSubmonoidClass.coe_nsmul, map_nsmul, map_nsmul, hm0, nsmul_eq_mul]

variable {k : Type*} [Field k] [IsAlgClosed k] {φ : LaurentRing k K}

/-- **The leading forms of a nondegenerate Laurent polynomial cut out a finite scheme.** If `φ` is
Newton nondegenerate over an algebraically closed field, then the quotient of the Newton graded ring
by the leading forms of the Euler derivatives of `φ` is finite dimensional. -/
theorem IsNewtonNondegenerate.finite_quotient (h : IsNewtonNondegenerate φ) :
    Module.Finite k (NewtonGraded φ ⧸ Ideal.span (Set.range (newtonEulerSymbol φ))) := by
  set I := Ideal.span (Set.range (newtonEulerSymbol φ))
  have hint (m : newtonConeMonoid φ) : IsIntegral k (Ideal.Quotient.mkₐ k I (basis φ m)) := by
    obtain rfl | hm := eq_or_ne m 0
    · rw [basis_zero, map_one]
      exact isIntegral_one
    obtain ⟨n, hn⟩ := (mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := k) I _).2
      fun χ hχ ↦ isNewtonNondegenerate_iff_forall_algHom.1 h χ
        (fun i ↦ hχ (Ideal.subset_span ⟨i, rfl⟩)) m hm
    refine ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, ?_⟩
    rw [Polynomial.eval₂_X_pow, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hn
  have hle : ⊤ ≤ (integralClosure k (NewtonGraded φ ⧸ I)).toSubmodule.comap
      (Ideal.Quotient.mkₐ k I).toLinearMap := by
    rw [← (basis φ).span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact hint m
  have : Algebra.IsIntegral k (NewtonGraded φ ⧸ I) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
    exact hle (Submodule.mem_top (x := x))
  exact Algebra.IsIntegral.finite

/-- **Kouchnirenko's criterion.** Over an algebraically closed field, a Laurent polynomial `φ` is
Newton nondegenerate if and only if the quotient of the Newton graded ring by the leading forms of
the Euler derivatives of `φ` is finite dimensional. -/
theorem isNewtonNondegenerate_iff_finite_quotient :
    IsNewtonNondegenerate φ ↔
      Module.Finite k (NewtonGraded φ ⧸ Ideal.span (Set.range (newtonEulerSymbol φ))) :=
  ⟨IsNewtonNondegenerate.finite_quotient, fun _ ↦ isNewtonNondegenerate_of_finite_quotient⟩

end Finite

/-- For `φ = (x + y)²`, which is degenerate over every nontrivial ring, the quotient of the Newton
graded ring by the leading forms of `θ_x φ = 2x(x + y)` and `θ_y φ = 2y(x + y)` is not finite. -/
theorem not_finite_quotient_X_add_X_sq [CommRing R] [Nontrivial R] :
    ¬ Module.Finite R (NewtonGraded ((X 0 + X 1) ^ 2 : LaurentRing R (Fin 2)) ⧸
      Ideal.span (Set.range (newtonEulerSymbol ((X 0 + X 1) ^ 2 : LaurentRing R (Fin 2))))) :=
  fun _ ↦ not_isNewtonNondegenerate_X_add_X_sq (isNewtonNondegenerate_of_finite_quotient (R := R))

end TauCeti.LaurentRing
