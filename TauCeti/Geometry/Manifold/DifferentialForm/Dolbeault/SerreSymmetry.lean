/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Dolbeault.Hodge
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis.Pullback

/-!
# Serre symmetry of the Hodge numbers of a compact complex manifold

Let `M` be a compact complex manifold of complex dimension `n`. Its Hodge numbers
`h^{p,q} = dim H^{p,q}_∂bar(M)` are finite (`TauCeti.finiteDimensional_dolbeaultCohomology`), and
they satisfy the **Serre symmetry** `h^{p,q} = h^{n-p,n-q}` for `p, q ≤ n`
(`TauCeti.finrank_dolbeaultCohomology_serre`): the dual Hodge-diamond symmetry. The statement
involves no metric.

The proof chooses one. The manifold is read in charts in `ℝ²ⁿ` through a diffeomorphism
`Φ : N ≃ M`, and the pulled-back almost complex structure `J = Φ^* J_M` on `N` is integrable.
Pullback along `Φ` identifies the forms of each type on `M` and on `N`, compatibly with `∂bar`, so
it identifies the cohomology of `∂bar` in each bidegree. On `N` take a Riemannian metric for which
`J` is an isometry
(`TauCeti.SmoothAlmostComplexStructure.exists_contMDiffRiemannianMetric_compatible`), and the
pullback of the canonical orientation of `M` (`TauCeti.complexManifoldOrientation`). The conjugate
Hodge star of harmonic representatives is then a conjugate-linear isomorphism from the cohomology in
bidegree `(p,q)` onto the one in bidegree `(n - p, n - q)`: in the namespace
`TauCeti.SmoothAlmostComplexStructure`, `finrank_ker_delBarType_quotient_range_eq` for `0 < q < n`,
and `finrank_ker_delBarType_zero_eq_finrank_ker_delBarType_quotient_range` for the bidegrees
`(p, 0)` and `(n - p, n)`. The resulting equality of dimensions does not depend on the choices.

## Main results

* `TauCeti.finrank_dolbeaultCohomology_serre`: `h^{p,q} = h^{n-p,n-q}` for `p, q ≤ n` on a compact
  complex manifold of complex dimension `n`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (7.3) and (8.12).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 4.1.
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter V, §2.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff TauCeti.ComplexManifold RealInnerProductSpace

namespace TauCeti

open SmoothAlmostComplexStructure

-- As in `TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex`, inferring the coefficient
-- ring through nested submodules of smooth forms exceeds the default instance budget, so it is
-- fixed in these two instances.
/-- The additive group of the forms of type `(p,q)`, with complex coefficients fixed. -/
local instance instAddCommGroupTypeFormsComplex {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (J : SmoothAlmostComplexStructure I M) (p q : ℕ) :
    AddCommGroup (J.typeForms (F := ℂ) p q) :=
  Submodule.addCommGroup _

/-- Quotients of the `∂bar`-closed forms of type `(p,q)`, with complex coefficients fixed. -/
local instance instHasQuotientKerDelBarTypeComplex {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (J : SmoothAlmostComplexStructure I M) (p q : ℕ) :
    HasQuotient ↥(LinearMap.ker (J.delBarType (F := ℂ) p q))
      (Submodule ℂ ↥(LinearMap.ker (J.delBarType (F := ℂ) p q))) :=
  Submodule.hasQuotient (R := ℂ) (M := ↥(LinearMap.ker (J.delBarType (F := ℂ) p q)))

open Dolbeault

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Serre symmetry `h^{p,q} = h^{p',q'}`, `p + p' = n = q + q'`, read on a compact oriented
Riemannian manifold `N` with charts in `ℝᵐ` and a diffeomorphism `Φ : N ≃ M` for which the
pulled-back structure `Φ^* J_M` is skew-adjoint. -/
private theorem finrank_dolbeaultCohomology_eq_of_diffeomorph [FiniteDimensional ℂ E] {m : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace m) N]
    [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N] [T2Space N] [CompactSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace m) ∞ (CoordinateSpace m)
      (fun x : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace m) x)]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace m), 𝓘(ℝ, E)⟯ M)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace m) N (Fin (2 * finrank ℂ E)))
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, CoordinateSpace m) x),
      ⟪pullback Φ (ofComplexManifold E M) x u, v⟫ =
        -⟪u, pullback Φ (ofComplexManifold E M) x v⟫)
    {p q p' q' : ℕ} (hp : p + p' = finrank ℂ E) (hq : q + q' = finrank ℂ E) :
    finrank ℂ (dolbeaultCohomology E M ℂ p q) = finrank ℂ (dolbeaultCohomology E M ℂ p' q') := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  set J := ofComplexManifold E M
  have hN : (pullback Φ J).nijenhuis = 0 :=
    (nijenhuis_pullback_eq_zero_iff Φ J).2 nijenhuis_ofComplexManifold
  -- Bidegrees `(p, q + 1)` are cohomology of `∂bar` on `N`.
  have hsucc (p q : ℕ) : finrank ℂ (dolbeaultCohomology E M ℂ p (q + 1)) =
      finrank ℂ (LinearMap.ker ((pullback Φ J).delBarType (F := ℂ) p (q + 1)) ⧸
        (LinearMap.range ((pullback Φ J).delBarType (F := ℂ) p q)).comap
          (LinearMap.ker ((pullback Φ J).delBarType (F := ℂ) p (q + 1))).subtype) := by
    rw [← (dolbeaultCohomology.quotientEquiv (E := E) (M := M) (F := ℂ) p (q + 1)).finrank_eq,
      ← ((pullback Φ J).kerDelBarTypeQuotientRangePullbackEquiv Φ
        (isPseudoholomorphic_pullback Φ J) p q).finrank_eq]
    exact (Submodule.subquotientEquivOfEq _ _ _ _ (exactForms_succ_eq_range p q)
      (closedForms_eq_ker p (q + 1))).finrank_eq
  -- Bidegrees `(p, 0)` are the `∂bar`-closed forms on `N`.
  have hzero (p : ℕ) : finrank ℂ (dolbeaultCohomology E M ℂ p 0) =
      finrank ℂ (LinearMap.ker ((pullback Φ J).delBarType (F := ℂ) p 0)) := by
    rw [← (dolbeaultCohomology.mkZeroEquiv (E := E) (M := M) (F := ℂ) p).finrank_eq,
      closedForms_eq_ker]
    exact (LinearMap.kerEquivOfComp
      (mpullbackTypeEquiv Φ (isPseudoholomorphic_pullback Φ J) p 0)
      (mpullbackTypeEquiv Φ (isPseudoholomorphic_pullback Φ J) p 1)
      (LinearMap.ext fun φ ↦
        ((pullback Φ J).delBarType_mpullbackTypeEquiv Φ (isPseudoholomorphic_pullback Φ J) p 0
          φ).symm)).finrank_eq
  rcases q with _ | q <;> rcases q' with _ | q'
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
    rfl
  · rw [hzero, hsucc]
    exact (pullback Φ J).finrank_ker_delBarType_zero_eq_finrank_ker_delBarType_quotient_range o hJ
      hN hp (by omega)
  · rw [hzero, hsucc]
    exact ((pullback Φ J).finrank_ker_delBarType_zero_eq_finrank_ker_delBarType_quotient_range o
      hJ hN (by omega : p' + p = finrank ℂ E) (by omega)).symm
  · rw [hsucc, hsucc]
    exact (pullback Φ J).finrank_ker_delBarType_quotient_range_eq o hJ hN hp hq

variable [T2Space M] [CompactSpace M]

/-- **Serre symmetry of the Hodge numbers.** On a compact complex manifold `M` of complex dimension
`n`, the Dolbeault cohomology spaces in bidegrees `(p, q)` and `(n - p, n - q)` have the same
dimension, `h^{p,q} = h^{n-p,n-q}`, for `p, q ≤ n`. -/
theorem finrank_dolbeaultCohomology_serre {p q : ℕ} (hp : p ≤ finrank ℂ E)
    (hq : q ≤ finrank ℂ E) :
    finrank ℂ (dolbeaultCohomology E M ℂ p q) =
      finrank ℂ (dolbeaultCohomology E M ℂ (finrank ℂ E - p) (finrank ℂ E - q)) := by
  -- If `E` is infinite dimensional, then `finrank ℂ E = 0` and both sides are `h^{0,0}`.
  by_cases hE : FiniteDimensional ℂ E
  swap
  · rw [finrank_of_not_finite hE] at hp hq ⊢
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨Nat.le_zero.1 hp, Nat.le_zero.1 hq⟩
    rfl
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  -- Read `M` in charts in `ℝ²ⁿ`.
  obtain ⟨N, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_modelWithCornersSelf_of_finrank_eq 𝓘(ℝ, E) M
    (F' := CoordinateSpace (finrank ℝ E)) (by simp)
  have : T2Space N := Φ.toHomeomorph.symm.t2Space
  have : CompactSpace N := Φ.toHomeomorph.symm.compactSpace
  set J := ofComplexManifold E M
  -- A metric on `N` for which `Φ^* J` is an isometry, hence skew-adjoint.
  obtain ⟨g, hg⟩ := (pullback Φ J).exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let : RiemannianBundle
      (fun x : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace (finrank ℝ E)) x) :=
    ⟨g.toRiemannianMetric⟩
  refine finrank_dolbeaultCohomology_eq_of_diffeomorph Φ
    ((complexManifoldOrientation E M).pullback (Φ.contMDiff.of_le (by simp))
      (fun _ ↦ Φ.isInvertible_mfderiv (by simp)) (by simp [finrank_real_of_complex]))
    (fun x u v ↦ ?_) (by omega) (by omega)
  -- The inner product of the installed metric is `g.inner` by definition.
  have h : ⟪pullback Φ J x (pullback Φ J x u), pullback Φ J x v⟫ = ⟪pullback Φ J x u, v⟫ :=
    hg x _ v
  rw [← h, apply_apply, inner_neg_left]

end TauCeti
