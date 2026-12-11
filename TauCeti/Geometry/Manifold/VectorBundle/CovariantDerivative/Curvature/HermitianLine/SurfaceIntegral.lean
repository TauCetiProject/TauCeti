/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.EulerNumber
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Pullback

/-!
# The curvature integral of a Hermitian line over a closed surface mapped into the base

Let `(V, J, ∇)` be a Hermitian line over a manifold `M` of any dimension
(`CovariantDerivative.IsHermitianLine`), with real curvature form `f`, so that `i F_∇ = -f`, and
orient the real plane bundle `V` by the frames `(v, J v)`. For a smooth map `g : N → M` from a
closed surface oriented by `oN`, this file proves

`∫_N g^* f = -2π ⟨e(V), g_*[N]⟩`, that is `∫_N g^* (i F_∇ / 2π) = ⟨c₁(V), g_*[N]⟩`

(`CovariantDerivative.IsHermitianLine.`
`integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`),
where `e(V)` is the Euler class of the oriented plane bundle `V`, the first Chern class of the
complex line `(V, J)`, and `⟨e(V), g_*[N]⟩` its Kronecker pairing with the image of the
fundamental class of `N`. This is rank-one Chern–Weil, read on every singular homology class of
`M` represented by a closed oriented surface.

The pulled-back line `g^*V` is a Hermitian line over `N` with curvature form `g^* f`
(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_pullback`), oriented by the pulled-back
orientation, whose Euler class is the pullback of `e(V)`
(`TauCeti.VectorBundleOrientation.eulerClass_pullback`). So the formula on `M` is the formula on
the closed surface `N`
(`CovariantDerivative.IsHermitianLine.`
`integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`) together
with the naturality `⟨g^* c, [N]⟩ = ⟨c, g_*[N]⟩` of the Kronecker pairing
(`TauCeti.HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap`).

Consequently the curvature integral over a closed surface is a topological invariant of the map:

* it is `-2π` times an integer;
* it is the same for continuously homotopic smooth maps, and for any two unitary connections on
  `(V, J)`
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mpullback_lineCurvatureForm_eq_of_homotopic`);
* it vanishes when the Euler class of `V` has finite order, for instance when `V` is trivial
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mpullback_lineCurvatureForm_eq_zero_of_isOfFinAddOrder`): real Chern–Weil
  integrals cannot see a torsion first Chern class.

## Main results

* `CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`:
  `∫_N g^* f = -2π ⟨e(V), g_*[N]⟩`.
* `CovariantDerivative.IsHermitianLine.integralTopForm_mpullback_lineCurvatureForm_eq_of_homotopic`:
  the integral depends only on the homotopy class of `g`, not on the unitary connection.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §11 (the global angular form and the Euler class).
-/

public section

open Bundle Module TauCeti
open scoped ContDiff Manifold Real

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {N : Type} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [T2Space N]
  [CompactSpace N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}

/-- **The curvature integral of a Hermitian line over a closed surface mapped into the base is
`-2π` times the Euler class evaluated on the image of the fundamental class.** Let `(V, J, ∇)` be a
Hermitian line over `M` with real curvature form `f` (so that `i F_∇ = -f`), oriented by `o` as a
complex line, and let `g : N → M` be a smooth map from a closed surface oriented by `oN`. Then
`∫_N g^* f = -2π ⟨e(V), g_*[N]⟩`, that is `∫_N g^* (i F_∇ / 2π) = ⟨c₁(V), g_*[N]⟩`. -/
theorem
    integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    (g : C^∞⟮𝓘(ℝ, X), N; I, M⟯) :
    integralTopForm oN (mpullback 𝓘(ℝ, X) I g (cov.lineCurvatureForm J)) =
      -(2 * π * ((oN.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g)
          (o.eulerClass hL.finrank_eq_two)).down) := by
  rw [← hL.lineCurvatureForm_pullback g,
    integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass hX oN
      (hL.pullback g) (o.pullback (ContinuousMap.ofClass g))
      (fun y ↦ by rw [VectorBundleOrientation.pullback_apply]; exact hJo (g y)),
    VectorBundleOrientation.eulerClass_pullback,
    HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap]

/-- **The curvature integral over a closed surface is a homotopy invariant of the map and does
not depend on the unitary connection.** For two unitary connections `∇` and `∇'` on the same
line `(V, J)`, with real curvature forms `f` and `f'`, and two smooth maps `g₀` and `g₁` from a
closed oriented surface that are homotopic through continuous maps, `∫_N g₀^* f' = ∫_N g₁^* f`. -/
theorem integralTopForm_mpullback_lineCurvatureForm_eq_of_homotopic
    {cov' : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov' ∞]
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (hL : cov.IsHermitianLine J) (hL' : cov'.IsHermitianLine J)
    (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    {g₀ g₁ : C^∞⟮𝓘(ℝ, X), N; I, M⟯}
    (h : (ContinuousMap.ofClass g₀).Homotopic (ContinuousMap.ofClass g₁)) :
    integralTopForm oN (mpullback 𝓘(ℝ, X) I g₀ (cov'.lineCurvatureForm J)) =
      integralTopForm oN (mpullback 𝓘(ℝ, X) I g₁ (cov.lineCurvatureForm J)) := by
  rw [integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
      hX oN hL' o hJo g₀,
    integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
      hX oN hL o hJo g₁,
    HomologicalOrientation.evalFundamentalClass_eq_of_homotopic _ hX _ h]

/-- **A torsion Euler class has zero curvature integrals over closed surfaces.** If the Euler
class of the line `(V, J)`, its first Chern class, has finite order, for instance if `V` is
trivial, then `∫_N g^* f = 0` for every smooth map `g` from a closed oriented surface. -/
theorem integralTopForm_mpullback_lineCurvatureForm_eq_zero_of_isOfFinAddOrder
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    (he : IsOfFinAddOrder (o.eulerClass hL.finrank_eq_two)) (g : C^∞⟮𝓘(ℝ, X), N; I, M⟯) :
    integralTopForm oN (mpullback 𝓘(ℝ, X) I g (cov.lineCurvatureForm J)) = 0 := by
  -- The evaluation `x` of the Euler class is killed by the order `n > 0` of the class, and it
  -- lies in the torsion-free group `ℤ`.
  obtain ⟨n, hn, hne⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 he
  set x := (oN.toHomologicalOrientation hX).evalFundamentalClass hX
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g) (o.eulerClass hL.finrank_eq_two)
  have hx : (n : ℤ) * x.down = 0 := by
    have h := congrArg ULift.down (congrArg ((oN.toHomologicalOrientation hX).evalFundamentalClass
      hX (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g)) hne)
    rw [map_nsmul, map_zero] at h
    exact (nsmul_eq_mul _ _).symm.trans h
  rw [integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
      hX oN hL o hJo g, (mul_eq_zero.1 hx).resolve_left (by exact_mod_cast hn.ne')]
  simp

end CovariantDerivative.IsHermitianLine
