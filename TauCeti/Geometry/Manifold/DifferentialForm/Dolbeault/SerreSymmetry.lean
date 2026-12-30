/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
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
  Chapter V, Theorem 4.8.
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

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (J : SmoothAlmostComplexStructure I M)
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] (Φ : N ≃ₘ⟮I', I⟯ M)

/-- Pullback along a diffeomorphism `Φ` identifies the forms of type `(p,q)` for `J` with those
for `Φ^* J`. -/
private def mpullbackTypeEquiv (p q : ℕ) :
    J.typeForms (F := ℂ) p q ≃ₗ[ℂ] (pullback Φ J).typeForms (F := ℂ) p q :=
  LinearEquiv.ofLinearMap (mpullbackType Φ.contMDiff (isPseudoholomorphic_pullback Φ J) p q)
    (mpullbackType Φ.symm.contMDiff ((isPseudoholomorphic_pullback Φ J).diffeomorph_symm (by simp))
      p q)
    (by
      rw [← mpullbackType_comp, mpullbackType_congr (by ext; simp) _ _ contMDiff_id
        (isPseudoholomorphic_id _), mpullbackType_id])
    (by
      rw [← mpullbackType_comp, mpullbackType_congr (by ext; simp) _ _ contMDiff_id
        (isPseudoholomorphic_id _), mpullbackType_id])

/-- Pullback of type forms along `Φ` intertwines `∂bar` for `J` and for `Φ^* J`. -/
private theorem delBarType_mpullbackTypeEquiv (p q : ℕ) (φ : J.typeForms (F := ℂ) p q) :
    (pullback Φ J).delBarType p q (mpullbackTypeEquiv J Φ p q φ) =
      mpullbackTypeEquiv J Φ p (q + 1) (J.delBarType p q φ) :=
  (pullback Φ J).delBarType_mpullbackType Φ.contMDiff (isPseudoholomorphic_pullback Φ J) p q φ

/-- Pullback along `Φ` carries the `∂bar`-closed forms of type `(p,q)` for `J` onto those for
`Φ^* J`. -/
private theorem map_ker_delBarType_mpullbackTypeEquiv (p q : ℕ) :
    (LinearMap.ker (J.delBarType (F := ℂ) p q)).map
        (mpullbackTypeEquiv J Φ p q : J.typeForms (F := ℂ) p q →ₗ[ℂ] _) =
      LinearMap.ker ((pullback Φ J).delBarType (F := ℂ) p q) := by
  ext ψ
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
    ← (mpullbackTypeEquiv J Φ p (q + 1)).map_eq_zero_iff, ← delBarType_mpullbackTypeEquiv,
    LinearEquiv.apply_symm_apply]

/-- Pullback along `Φ` identifies the `∂bar`-closed forms of type `(p,q)` for `J` and for
`Φ^* J`. -/
private def kerDelBarTypePullbackEquiv (p q : ℕ) :
    LinearMap.ker (J.delBarType (F := ℂ) p q) ≃ₗ[ℂ]
      LinearMap.ker ((pullback Φ J).delBarType (F := ℂ) p q) :=
  (mpullbackTypeEquiv J Φ p q).ofSubmodules _ _ (map_ker_delBarType_mpullbackTypeEquiv J Φ p q)

/-- Pullback along `Φ` identifies the cohomology of `∂bar` in bidegree `(p, q + 1)` for `J` and
for `Φ^* J`. -/
private def kerDelBarTypeQuotientRangePullbackEquiv (p q : ℕ) :
    (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) ⧸
        (LinearMap.range (J.delBarType (F := ℂ) p q)).comap
          (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1))).subtype) ≃ₗ[ℂ]
      (LinearMap.ker ((pullback Φ J).delBarType (F := ℂ) p (q + 1)) ⧸
        (LinearMap.range ((pullback Φ J).delBarType (F := ℂ) p q)).comap
          (LinearMap.ker ((pullback Φ J).delBarType (F := ℂ) p (q + 1))).subtype) :=
  Submodule.Quotient.equiv _ _ (kerDelBarTypePullbackEquiv J Φ p (q + 1)) <| by
    ext ψ
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.subtype_apply, kerDelBarTypePullbackEquiv, LinearEquiv.ofSubmodules_symm_apply]
    constructor
    · rintro ⟨α, hα⟩
      exact ⟨mpullbackTypeEquiv J Φ p q α, by
        rw [delBarType_mpullbackTypeEquiv, hα, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨β, hβ⟩
      refine ⟨(mpullbackTypeEquiv J Φ p q).symm β, (mpullbackTypeEquiv J Φ p (q + 1)).injective ?_⟩
      rw [← delBarType_mpullbackTypeEquiv, LinearEquiv.apply_symm_apply, hβ,
        LinearEquiv.apply_symm_apply]

end SmoothAlmostComplexStructure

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
      ← (kerDelBarTypeQuotientRangePullbackEquiv J Φ p q).finrank_eq]
    -- `closedForms` and `exactForms` are the kernel and the image of `∂bar`, but the quotient
    -- comparison fixes an instance on the quotient of `closedForms`, so `rw` cannot replace them.
    have key : ∀ K L : Submodule ℂ (J.typeForms (F := ℂ) p (q + 1)),
        K = LinearMap.ker (J.delBarType p (q + 1)) → L = LinearMap.range (J.delBarType p q) →
        finrank ℂ (K ⧸ L.comap K.subtype) =
          finrank ℂ (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) ⧸
            (LinearMap.range (J.delBarType (F := ℂ) p q)).comap
              (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1))).subtype) := by
      rintro K L rfl rfl
      rfl
    exact key _ _ (closedForms_eq_ker p (q + 1)) (exactForms_succ_eq_range p q)
  -- Bidegrees `(p, 0)` are the `∂bar`-closed forms on `N`.
  have hzero (p : ℕ) : finrank ℂ (dolbeaultCohomology E M ℂ p 0) =
      finrank ℂ (LinearMap.ker ((pullback Φ J).delBarType (F := ℂ) p 0)) := by
    rw [← (dolbeaultCohomology.mkZeroEquiv (E := E) (M := M) (F := ℂ) p).finrank_eq,
      closedForms_eq_ker]
    exact (kerDelBarTypePullbackEquiv J Φ p 0).finrank_eq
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
