/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.Prod

/-!
# Twisted products on balanced products of Hamiltonian torus manifolds

Let a torus `T` act on `(M, σ)` with moment map `μ`, and freely on `N` with orbit manifold
`B = N / T`. The balanced product `Y = N ×_T M`, the quotient of `N × M` by the diagonal action,
fibres over `B` with fibre `M`, and `T` acts on it through the second factor. This file extends the
form `σ` and the moment map `μ` from the fibres to `Y`.

Let `A` be a connection form on `N`, with values in the Lie algebra `𝔱` and normalized by
`A(ξ_N) = -ξ`, and let `τ` be a two-form on `N`. The **twisted product** of these data is the
two-form

`pr₁^* τ + pr₂^* σ + ∑ᵢ pr₁^* Aᵢ ∧ pr₂^* dμᵢ`

on `N × M`, for the components `Aᵢ` and `μᵢ` of `A` and `μ` in a basis of `𝔱` and its dual basis
(`TauCeti.SmoothTwoForm.twistedProd`). It is the product form `pr₁^* τ + pr₂^* σ` twisted by the
connection. Completing the square gives, on tangent vectors `(u, v)` and `(u', v')`, the value

`τ(u, u') + σ(v + A(u)_M, v' + A(u')_M)`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.eval₂_twistedProd_eq_add`). So if `σ` is nondegenerate
and the kernel of `τ` at each point is the tangent space of the orbit of `T` in `N`, as for the
pullback of a nondegenerate form on `B`, then the kernel of the twisted product at each point is
the tangent space of the diagonal orbit. For invariant `τ` and `A` it is then the pullback of a
unique nondegenerate two-form `η` on `Y`. The action of `T` on `(Y, η)` has the moment map
`[n, x] ↦ μ x`.

The twisted product is not Sternberg's coupling form, and it is not closed in general, even for
closed `τ` and `σ`: Sternberg's closed coupling form on `Y` differs from it by the curvature term
`⟨μ, dA⟩`, which can destroy nondegeneracy unless `τ` is replaced by a large multiple.
Nondegenerate two-forms with a moment map suffice for the Morse theory of the components of the
moment map, which is the use made of `η` in
`TauCeti.SmoothTwoForm.HamiltonianTorusData.bettiNumber_balancedProduct_eq_sum`.

The balanced product enters through a surjective submersion `π : N × M → Y` whose fibres are the
diagonal orbits.

## Main definitions

* `TauCeti.SmoothTwoForm.twistedProd`: the twisted product on `N × M`.

## Main results

* `TauCeti.SmoothTwoForm.twistedProd_def`: the defining formula.
* `TauCeti.SmoothTwoForm.eval₂_twistedProd`: the twisted product on tangent vectors.
* `TauCeti.SmoothTwoForm.mpullback_prodMap_twistedProd`: naturality under product maps.

The following are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `eval₂_twistedProd_eq_add`: the values of the twisted product, with the square completed.
* `isMomentMap_twistedProd`: the action of the torus on the second factor of `N × M` has the moment
  map `(n, x) ↦ μ x`.
* `ker_bilinFormAt_twistedProd`: its kernel at each point is the tangent space of the diagonal
  orbit.
* `existsUnique_mpullback_eq_twistedProd`: it descends to a nondegenerate form on `Y`.
* `of_mpullback_eq_twistedProd`: the descended moment map is a moment map of the action of `T` on
  `Y` for the descended form.

## References

* S. Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proceedings of the National Academy of Sciences 74 (1977),
  5253–5254.
* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press,
  2017, § 6.4.
-/

public section

noncomputable section

open Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

section Definition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IN ∞ N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold J ∞ M] {μ : M → Module.Dual ℝ V}

/-- The differential `dμ^ξ` of a component of `μ`, as a smooth one-form. -/
private def componentDifferential (hμ : ∀ ξ, ContMDiff J 𝓘(ℝ) ∞ fun x ↦ μ x ξ) (ξ : V) :
    SmoothForm J M ℝ 1 :=
  mextDerivₗ J 0 (SmoothForm.ofFunction (show C^∞⟮J, M; ℝ⟯ from ⟨fun x ↦ μ x ξ, hμ ξ⟩))

/-- The **twisted product** `pr₁^* τ + pr₂^* σ + ∑ᵢ pr₁^* Aᵢ ∧ pr₂^* dμᵢ` on `N × M` of two-forms
`τ` on `N` and `σ` on `M`, a one-form `A` on `N` with values in `V` and a smooth map `μ` from `M` to
the dual of `V`. The sum runs over the components of `A` and `μ` in a basis of `V` and its dual
basis (`TauCeti.SmoothTwoForm.twistedProd_def`); `TauCeti.SmoothTwoForm.eval₂_twistedProd` gives
the values without a basis. Unlike Sternberg's coupling form it has no curvature term `⟨μ, dA⟩`, so
it need not be closed. -/
def twistedProd (τ : SmoothTwoForm IN N) (A : SmoothForm IN N V 1) (σ : SmoothTwoForm J M)
    (μ : M → Module.Dual ℝ V) (hμ : ∀ ξ, ContMDiff J 𝓘(ℝ) ∞ fun x ↦ μ x ξ) :
    SmoothTwoForm (IN.prod J) (N × M) :=
  prod τ σ + ∑ i, SmoothForm.wedge
    (SmoothForm.mpullback Prod.fst contMDiff_fst
      (SmoothForm.mapCoeff (LinearMap.toContinuousLinearMap ((finBasis ℝ V).coord i)) A))
    (SmoothForm.mpullback Prod.snd contMDiff_snd (componentDifferential hμ (finBasis ℝ V i)))

/-- The defining formula of the twisted product: `pr₁^* τ + pr₂^* σ + ∑ᵢ pr₁^* Aᵢ ∧ pr₂^* dμᵢ`,
for the components `Aᵢ` and `μᵢ` of `A` and `μ` in the basis `finBasis ℝ V` and its dual basis. -/
theorem twistedProd_def (τ : SmoothTwoForm IN N) (A : SmoothForm IN N V 1)
    (σ : SmoothTwoForm J M) (μ : M → Module.Dual ℝ V)
    (hμ : ∀ ξ, ContMDiff J 𝓘(ℝ) ∞ fun x ↦ μ x ξ) :
    twistedProd τ A σ μ hμ = prod τ σ + ∑ i, SmoothForm.wedge
      (SmoothForm.mpullback Prod.fst contMDiff_fst
        (SmoothForm.mapCoeff (LinearMap.toContinuousLinearMap ((finBasis ℝ V).coord i)) A))
      (SmoothForm.mpullback Prod.snd contMDiff_snd
        (mextDerivₗ J 0 (SmoothForm.ofFunction ⟨fun x ↦ μ x (finBasis ℝ V i), hμ _⟩))) :=
  (rfl)

omit [FiniteDimensional ℝ V] in
private theorem componentDifferential_val_apply (hμ : ∀ ξ, ContMDiff J 𝓘(ℝ) ∞ fun x ↦ μ x ξ)
    (ξ : V) (x : M) (v : TangentSpace J x) :
    (componentDifferential hμ ξ).val x ![v] = mvfderiv J (fun x ↦ μ x ξ) x v :=
  (congrArg (fun φ : RoughForm J M ℝ 1 ↦ φ x ![v]) ((mextDerivₗ_apply (I := J) 0 _).trans
    (congrArg mextDeriv (SmoothForm.coe_ofFunction _)))).trans
      (mextDeriv_ofFunction_apply (I := J) (F := ℝ) (fun x ↦ μ x ξ) x v)

variable {τ : SmoothTwoForm IN N} {A : SmoothForm IN N V 1} {σ : SmoothTwoForm J M}
  {hμ : ∀ ξ, ContMDiff J 𝓘(ℝ) ∞ fun x ↦ μ x ξ}

omit [IsManifold J ∞ M] in
/-- The differential of `μ^ξ` at `x` is linear in `ξ`: it is the combination of the differentials
of the components of `μ` along a basis. -/
private theorem sum_coord_mul_mvfderiv (hμ : ∀ ξ, ContMDiff J 𝓘(ℝ) ∞ fun x ↦ μ x ξ) (x : M)
    (ξ : V) (v : TangentSpace J x) :
    ∑ i, (finBasis ℝ V).coord i ξ * mvfderiv J (fun y ↦ μ y (finBasis ℝ V i)) x v =
      mvfderiv J (fun y ↦ μ y ξ) x v := by
  have h (i) : MDifferentiableAt J 𝓘(ℝ) (fun y ↦ μ y (finBasis ℝ V i)) x :=
    (hμ _).mdifferentiableAt (by simp)
  have hsum : (fun y ↦ μ y ξ) = fun y ↦ ∑ i,
      ((finBasis ℝ V).coord i ξ • fun y ↦ μ y (finBasis ℝ V i)) y := by
    funext y
    refine (congrArg (μ y) ((finBasis ℝ V).sum_repr ξ)).symm.trans ?_
    simp only [map_sum, map_smul, Pi.smul_apply, Basis.coord_apply]
  rw [hsum, mvfderiv_fun_sum fun i _ ↦ (h i).const_smul _, FunLike.coe_sum, Finset.sum_apply]
  simp only [mvfderiv_const_smul_field, _root_.smul_apply, smul_eq_mul]

/-- **Values of the twisted product.** On tangent vectors `(u, v)` and `(u', v')` at `(n, x)` the
twisted product is `τ(u, u') + σ(v, v') + (dμ^{A(u)}(v') - dμ^{A(u')}(v))`. -/
theorem eval₂_twistedProd (p : N × M) (w w' : TangentSpace (IN.prod J) p) :
    (twistedProd τ A σ μ hμ).eval₂ p w w' =
      τ.eval₂ p.1 (Manifold.tangentSpaceProdEquiv p w).1 (Manifold.tangentSpaceProdEquiv p w').1 +
        σ.eval₂ p.2 (Manifold.tangentSpaceProdEquiv p w).2
          (Manifold.tangentSpaceProdEquiv p w').2 +
        (mvfderiv J (fun x ↦ μ x (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w).1])) p.2
            (Manifold.tangentSpaceProdEquiv p w').2 -
          mvfderiv J (fun x ↦ μ x (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w').1])) p.2
            (Manifold.tangentSpaceProdEquiv p w).2) := by
  have hA (i) (u : TangentSpace (IN.prod J) p) :
      (SmoothForm.mpullback Prod.fst contMDiff_fst (SmoothForm.mapCoeff
        (LinearMap.toContinuousLinearMap ((finBasis ℝ V).coord i)) A)).val p ![u] =
      (finBasis ℝ V).coord i (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p u).1]) := by
    simp only [SmoothForm.mpullback_fst_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.vec_single_eq_const]
  have hd (i) (u : TangentSpace (IN.prod J) p) :
      (SmoothForm.mpullback Prod.snd contMDiff_snd
        (componentDifferential hμ (finBasis ℝ V i))).val p ![u] =
      mvfderiv J (fun x ↦ μ x (finBasis ℝ V i)) p.2 (Manifold.tangentSpaceProdEquiv p u).2 := by
    simp only [SmoothForm.mpullback_snd_apply, Matrix.vec_single_eq_const]
    rw [← Matrix.vec_single_eq_const, componentDifferential_val_apply]
  rw [twistedProd, SmoothBundleForm.eval₂_add, eval₂_prod, SmoothBundleForm.eval₂_sum]
  simp only [SmoothForm.eval₂_wedge_one_one, Finset.sum_sub_distrib, hA, hd,
    sum_coord_mul_mvfderiv hμ]

/-- **Naturality of the twisted product.** For smooth maps `φ : N₀ → N` and `ψ : M₀ → M`, the
pullback of the twisted product of `τ`, `A`, `σ` and `μ` along `φ × ψ` is the twisted product of
`φ^* τ`, `φ^* A`, `ψ^* σ` and `μ ∘ ψ`. -/
theorem mpullback_prodMap_twistedProd {EN₀ HN₀ : Type*} [NormedAddCommGroup EN₀]
    [NormedSpace ℝ EN₀] [TopologicalSpace HN₀] {IN₀ : ModelWithCorners ℝ EN₀ HN₀} {N₀ : Type*}
    [TopologicalSpace N₀] [ChartedSpace HN₀ N₀] [IsManifold IN₀ ∞ N₀] {EM₀ HM₀ : Type*}
    [NormedAddCommGroup EM₀] [NormedSpace ℝ EM₀] [TopologicalSpace HM₀]
    {J₀ : ModelWithCorners ℝ EM₀ HM₀} {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace HM₀ M₀]
    [IsManifold J₀ ∞ M₀] {φ : N₀ → N} {ψ : M₀ → M} (hφ : ContMDiff IN₀ IN ∞ φ)
    (hψ : ContMDiff J₀ J ∞ ψ) :
    SmoothForm.mpullback (Prod.map φ ψ) (hφ.prodMap hψ) (twistedProd τ A σ μ hμ) =
      twistedProd (SmoothForm.mpullback φ hφ τ) (SmoothForm.mpullback φ hφ A)
        (SmoothForm.mpullback ψ hψ σ) (μ ∘ ψ) (fun ξ ↦ (hμ ξ).comp hψ) := by
  refine SmoothBundleForm.ext_eval₂ fun p w w' ↦ ?_
  have hc (u : TangentSpace (IN₀.prod J₀) p) : Manifold.tangentSpaceProdEquiv (Prod.map φ ψ p)
      (mfderiv (IN₀.prod J₀) (IN.prod J) (Prod.map φ ψ) p u) =
      (mfderiv IN₀ IN φ p.1 (Manifold.tangentSpaceProdEquiv p u).1,
        mfderiv J₀ J ψ p.2 (Manifold.tangentSpaceProdEquiv p u).2) := by
    rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
      mfderiv_prodMap (hφ.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))]
    -- `ContinuousLinearMap.prodMap` acts componentwise by definition.
    rfl
  have hdμ (ξ : V) (v : TangentSpace J₀ p.2) :
      mvfderiv J₀ (fun x ↦ (μ ∘ ψ) x ξ) p.2 v =
        mvfderiv J (fun x ↦ μ x ξ) (ψ p.2) (mfderiv J₀ J ψ p.2 v) :=
    mvfderiv_comp_apply p.2 ((hμ ξ).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp)) v
  rw [SmoothForm.eval₂_mpullback, eval₂_twistedProd, eval₂_twistedProd, hc, hc]
  simp only [Prod.map_fst, Prod.map_snd, hdμ, SmoothForm.mpullback_apply_one φ hφ,
    SmoothForm.eval₂_mpullback φ hφ, SmoothForm.eval₂_mpullback ψ hψ]

/-- Invariance of the twisted product under self-maps `φ × ψ` preserving the data, the special
case of `TauCeti.SmoothTwoForm.mpullback_prodMap_twistedProd` used for the descent. -/
private theorem mpullback_prodMap_twistedProd_of_eq {φ : N → N} {ψ : M → M}
    (hφ : ContMDiff IN IN ∞ φ) (hψ : ContMDiff J J ∞ ψ) (hτ : SmoothForm.mpullback φ hφ τ = τ)
    (hA : SmoothForm.mpullback φ hφ A = A) (hσ : SmoothForm.mpullback ψ hψ σ = σ)
    (hμψ : ∀ x, μ (ψ x) = μ x) :
    SmoothForm.mpullback (Prod.map φ ψ) (hφ.prodMap hψ) (twistedProd τ A σ μ hμ) =
      twistedProd τ A σ μ hμ := by
  rw [mpullback_prodMap_twistedProd hφ hψ, hτ, hA, hσ]
  congr 1
  exact funext hμψ

end Definition

section Hamiltonian

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N]
  [ContMDiffSMul I IN ∞ G N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {τ : SmoothTwoForm IN N} {A : SmoothForm IN N E 1} {σ : SmoothTwoForm J M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

namespace HamiltonianTorusData

omit [FiniteDimensional ℝ EN] [MulAction G N] [ContMDiffSMul I IN ∞ G N] in
/-- **Completing the square in the twisted product.** For Hamiltonian torus data, the twisted
product on tangent vectors `(u, v)` and `(u', v')` at `(n, x)` is
`τ(u, u') + σ(v + A(u)_M, v' + A(u')_M)`. -/
theorem eval₂_twistedProd_eq_add (h : σ.HamiltonianTorusData μ) (p : N × M)
    (w w' : TangentSpace (IN.prod J) p) :
    (twistedProd τ A σ μ h.contMDiff).eval₂ p w w' =
      τ.eval₂ p.1 (Manifold.tangentSpaceProdEquiv p w).1 (Manifold.tangentSpaceProdEquiv p w').1 +
        σ.eval₂ p.2
          ((Manifold.tangentSpaceProdEquiv p w).2 + fundamentalVectorField (I := I) (G := G) J
            (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w).1]) p.2)
          ((Manifold.tangentSpaceProdEquiv p w').2 + fundamentalVectorField (I := I) (G := G) J
            (A.val p.1 ![(Manifold.tangentSpaceProdEquiv p w').1]) p.2) := by
  have hμ (ξ : GroupLieAlgebra I G) (v : TangentSpace J p.2) :
      σ.eval₂ p.2 (fundamentalVectorField J ξ p.2) v = mvfderiv J (fun x ↦ μ x ξ) p.2 v := by
    rw [← h.eval₂_apply, InfinitesimalAction.fundamental_apply]
  have key (a b : GroupLieAlgebra I G) (v v' : TangentSpace J p.2) :
      σ.eval₂ p.2 v v' + (mvfderiv J (fun x ↦ μ x a) p.2 v' - mvfderiv J (fun x ↦ μ x b) p.2 v) =
        σ.eval₂ p.2 (v + fundamentalVectorField J a p.2) (v' + fundamentalVectorField J b p.2) := by
    rw [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
      SmoothBundleForm.eval₂_add_right, h.eval₂_fundamentalVectorField_fundamentalVectorField,
      SmoothBundleForm.eval₂_swap σ p.2 v (fundamentalVectorField J b p.2), hμ, hμ]
    ring
  -- The values `A.val p.1 ![_]` lie in `E`, which is `GroupLieAlgebra I G` by definition, so they
  -- are the Lie algebra elements `a` and `b` of `key`. The two sides differ in how this type is
  -- written, so the step goes through `congrArg` instead of `rw`.
  refine (eval₂_twistedProd p w w').trans ?_
  rw [add_assoc]
  exact congrArg _ (key _ _ _ _)

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ EN] [MulAction G N]
  [ContMDiffSMul I IN ∞ G N] [FiniteDimensional ℝ EM] [IsManifold J ∞ M]
  [ContMDiffSMul I J ∞ G M] in
/-- The fundamental vector field of `A(0) = 0` vanishes. -/
private theorem fundamentalVectorField_apply_val_zero (A : SmoothForm IN N E 1) (n : N) (x : M) :
    fundamentalVectorField (I := I) (G := G) J (A.val n ![(0 : TangentSpace IN n)]) x = 0 :=
  -- `A.val n ![0] = 0` is an equation in `E`, which is `GroupLieAlgebra I G` by definition; the
  -- function of `congrArg` is stated on `GroupLieAlgebra I G` so that it applies to it.
  (congrArg (fun ξ : GroupLieAlgebra I G ↦ fundamentalVectorField J ξ x)
    ((A.val n).map_coord_zero 0 rfl)).trans (congrFun fundamentalVectorField_zero x)

omit [FiniteDimensional ℝ EN] [MulAction G N] [ContMDiffSMul I IN ∞ G N] in
/-- **The moment map of the twisted product.** For Hamiltonian torus data `(σ, μ)`, the action of
the torus on the second factor of `N × M`, whose infinitesimal action is `ξ ↦ (0, ξ_M)`, has the
moment map `(n, x) ↦ μ x` for the twisted product of `τ`, `A` and `σ`. -/
theorem isMomentMap_twistedProd [CompleteSpace EN] (h : σ.HamiltonianTorusData μ) :
    (twistedProd τ A σ μ h.contMDiff).IsMomentMap
      ((0 : InfinitesimalAction (GroupLieAlgebra I G) IN N).prod
        (InfinitesimalAction.fundamental I G J M)) (fun p ↦ μ p.2) where
  contMDiff ξ := (h.contMDiff ξ).comp contMDiff_snd
  isHamiltonianVectorField ξ := isHamiltonianVectorField_iff.2 fun p w ↦ by
    -- The infinitesimal action of `ξ` at `p` is `(0, ξ_M(p.2))`, and `A(0) = 0`.
    have hξ : Manifold.tangentSpaceProdEquiv p
        (((0 : InfinitesimalAction (GroupLieAlgebra I G) IN N).prod
          (InfinitesimalAction.fundamental I G J M)) ξ p) =
          (0, fundamentalVectorField J ξ p.2) := by
      rw [InfinitesimalAction.prod_apply, Manifold.tangentSpaceProdEquiv_prodVectorField,
        InfinitesimalAction.zero_apply, InfinitesimalAction.fundamental_apply, Pi.zero_apply]
    have hξ₁ : (Manifold.tangentSpaceProdEquiv p
        (((0 : InfinitesimalAction (GroupLieAlgebra I G) IN N).prod
          (InfinitesimalAction.fundamental I G J M)) ξ p)).1 = 0 := congrArg Prod.fst hξ
    have hξ₂ : (Manifold.tangentSpaceProdEquiv p
        (((0 : InfinitesimalAction (GroupLieAlgebra I G) IN N).prod
          (InfinitesimalAction.fundamental I G J M)) ξ p)).2 = fundamentalVectorField J ξ p.2 :=
      congrArg Prod.snd hξ
    rw [h.eval₂_twistedProd_eq_add, hξ₁, hξ₂, SmoothBundleForm.eval₂_zero_left, zero_add,
      fundamentalVectorField_apply_val_zero A p.1 p.2, add_zero, SmoothBundleForm.eval₂_add_right]
    -- `ξ_M` is `σ`-orthogonal to `A(u)_M`. The value `A(u)` lies in `E`, which is
    -- `GroupLieAlgebra I G` by definition; the two types are written differently, so the
    -- vanishing is applied through `congrArg` instead of `rw`.
    refine (congrArg _ (h.eval₂_fundamentalVectorField_fundamentalVectorField ξ _ p.2)).trans ?_
    rw [add_zero, ← InfinitesimalAction.fundamental_apply, h.eval₂_apply,
      Manifold.tangentSpaceProdEquiv_apply]
    exact (mvfderiv_comp_snd_apply (fun x ↦ μ x ξ) p w).symm

/-- **The kernel of the twisted product.** Let `σ` be nondegenerate, let the kernel of `τ` at each
point be the tangent space of the orbit of `G` in `N`, and let `A(ξ_N) = -ξ`. Then the kernel of
the twisted product at each point is the tangent space of the orbit of the diagonal action of `G`
on `N × M`. -/
theorem ker_bilinFormAt_twistedProd (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (hτ : ∀ n, LinearMap.ker (τ.bilinFormAt n) =
      (InfinitesimalAction.fundamental I G IN N).orbitTangent n)
    (hA : ∀ n (ξ : GroupLieAlgebra I G), A.val n ![fundamentalVectorField IN ξ n] = -ξ)
    (p : N × M) :
    LinearMap.ker ((twistedProd τ A σ μ h.contMDiff).bilinFormAt p) =
      (InfinitesimalAction.fundamental I G (IN.prod J) (N × M)).orbitTangent p := by
  have hτ' (u : TangentSpace IN p.1) :
      (∀ u', τ.eval₂ p.1 u u' = 0) ↔
        ∃ ξ, fundamentalVectorField (I := I) (G := G) IN ξ p.1 = u := by
    have := congrArg (u ∈ ·) (hτ p.1)
    simpa only [SmoothForm.mem_ker_bilinFormAt_iff, InfinitesimalAction.mem_orbitTangent_iff,
      InfinitesimalAction.fundamental_apply, SmoothBundleForm.eval₂_apply, eq_iff_iff] using this
  have hσ' (v : TangentSpace J p.2) (hv : ∀ v', σ.eval₂ p.2 v v' = 0) : v = 0 :=
    (hσ.nondegenerate_bilinFormAt p.2).1 v fun v' ↦ (σ.bilinFormAt_apply p.2 v v').trans (hv v')
  ext w
  rw [SmoothForm.mem_ker_bilinFormAt_iff, InfinitesimalAction.mem_orbitTangent_iff]
  simp only [← SmoothBundleForm.eval₂_apply, h.eval₂_twistedProd_eq_add,
    InfinitesimalAction.fundamental_apply, fundamentalVectorField_prod]
  constructor
  · intro hw
    have hA0 := fundamentalVectorField_apply_val_zero (I := I) (G := G) (J := J) A p.1 p.2
    -- Pairing with `(0, v')` gives `v = -A(u)_M`, and then pairing with `(u', 0)` gives `u = ξ_N`.
    have hv := hσ' _ fun v' ↦ by
      have := hw ((Manifold.tangentSpaceProdEquiv p).symm (0, v'))
      rwa [ContinuousLinearEquiv.apply_symm_apply, SmoothBundleForm.eval₂_zero_right, zero_add,
        hA0, add_zero] at this
    obtain ⟨ξ, hξ⟩ := (hτ' (Manifold.tangentSpaceProdEquiv p w).1).1 fun u' ↦ by
      have := hw ((Manifold.tangentSpaceProdEquiv p).symm (u', 0))
      rwa [ContinuousLinearEquiv.apply_symm_apply, hv, SmoothBundleForm.eval₂_zero_left,
        add_zero] at this
    refine ⟨ξ, (Manifold.tangentSpaceProdEquiv p).injective ?_⟩
    rw [Manifold.tangentSpaceProdEquiv_prodVectorField]
    refine Prod.ext hξ ?_
    rw [← hξ, hA, fundamentalVectorField_neg, Pi.neg_apply, add_neg_eq_zero] at hv
    exact hv.symm
  · rintro ⟨ξ, rfl⟩ w'
    rw [Manifold.tangentSpaceProdEquiv_prodVectorField, hA, fundamentalVectorField_neg,
      Pi.neg_apply, add_neg_cancel, SmoothBundleForm.eval₂_zero_left, add_zero]
    exact (hτ' _).2 ⟨ξ, rfl⟩ _

section Descent

variable [IN.Boundaryless] [J.Boundaryless]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [FiniteDimensional ℝ EY] [TopologicalSpace HY]
  {K : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold K ∞ Y] {π : N × M → Y} {η : SmoothTwoForm K Y}

omit [FiniteDimensional ℝ EY] in
/-- **The twisted product descends to the balanced product.** Let `G` act freely and properly on
`N`, and let `π : N × M → Y` be a surjective submersion whose fibres are the orbits of the diagonal
action. Let `σ` be nondegenerate, let `τ` be invariant with kernel at each point the tangent space
of the orbit, and let `A` be invariant with `A(ξ_N) = -ξ`. Then there is a unique two-form `η` on
`Y` whose pullback is the twisted product, and it is nondegenerate. -/
theorem existsUnique_mpullback_eq_twistedProd [ProperSMul G N] [IsCancelSMul G N] [T2Space M]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (hπ : IsSubmersion (IN.prod J) K ∞ π) (hsurj : Surjective π)
    (hfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q)
    (hτ : ∀ n, LinearMap.ker (τ.bilinFormAt n) =
      (InfinitesimalAction.fundamental I G IN N).orbitTangent n)
    (hA : ∀ n (ξ : GroupLieAlgebra I G), A.val n ![fundamentalVectorField IN ξ n] = -ξ)
    (hτG : ∀ g : G, SmoothForm.mpullback (fun n : N ↦ g • n)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) τ = τ)
    (hAG : ∀ g : G, SmoothForm.mpullback (fun n : N ↦ g • n)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) A = A) :
    ∃! η : SmoothTwoForm K Y,
      SmoothForm.mpullback π hπ.contMDiff η = twistedProd τ A σ μ h.contMDiff ∧
        η.IsNondegenerate := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have hker := ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion I hπ hfib
  have hkerc := h.ker_bilinFormAt_twistedProd hσ hτ hA
  obtain ⟨η, hη, huniq⟩ := hπ.existsUnique_mpullback_eq (I := I) (G := G)
    (α := twistedProd τ A σ μ h.contMDiff) hsurj
    (fun g p ↦ ((hfib p (g • p)).2 ⟨g, rfl⟩).symm) (fun p q ↦ (hfib p q).1)
    (fun p ↦ (hker p).le)
    (fun g ↦ mpullback_prodMap_twistedProd_of_eq (ContMDiffSMul.contMDiff_const_smul (I := I) g)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) (hτG g) (hAG g) (h.mpullback_smul g)
      (h.apply_smul_eq g))
    (fun p v j hj ↦ apply_eq_zero_of_le_ker_bilinFormAt (hkerc p).ge v hj)
  refine ⟨η, ⟨hη, ?_⟩, fun η' hη' ↦ huniq η' hη'.1⟩
  rw [isNondegenerate_iff_forall_ker_bilinFormAt_mpullback hπ.contMDiff hsurj
    (hπ.surjective_mfderiv (by simp)), hη]
  exact fun p ↦ (hkerc p).trans (hker p).symm

omit [FiniteDimensional ℝ EN] [MulAction G N] [ContMDiffSMul I IN ∞ G N] in
/-- **The moment map of a balanced product.** Let `π : N × M → Y` be a surjective submersion, let
`G` act on `Y` by `g • π (n, x) = π (n, g • x)`, and let `η` be a two-form on `Y` whose pullback is
the twisted product of `τ`, `A` and Hamiltonian torus data `(σ, μ)`. Then the action of `G` on
`(Y, η)` has the moment map `π (n, x) ↦ μ x`. -/
theorem of_mpullback_eq_twistedProd [CompleteSpace EN] [MulAction G Y] [ContMDiffSMul I K ∞ G Y]
    (h : σ.HamiltonianTorusData μ) (hπ : IsSubmersion (IN.prod J) K ∞ π) (hsurj : Surjective π)
    (hπsmul : ∀ (g : G) n x, g • π (n, x) = π (n, g • x))
    (hη : SmoothForm.mpullback π hπ.contMDiff η = twistedProd τ A σ μ h.contMDiff)
    {μY : Y → Module.Dual ℝ (GroupLieAlgebra I G)} (hμY : ∀ n x, μY (π (n, x)) = μ x) :
    η.HamiltonianTorusData μY := by
  refine hamiltonianTorusData_iff.2 ⟨fun g ↦ ?_, ?_, fun g y ↦ ?_⟩
  · refine SmoothForm.mpullback_injective_of_surjective hπ.contMDiff hsurj
      (hπ.surjective_mfderiv (by simp)) ?_
    rw [SmoothForm.mpullback_mpullback_of_comp_eq hπ.contMDiff
      (ContMDiffSMul.contMDiff_const_smul (I := I) g)
      (contMDiff_id.prodMap (ContMDiffSMul.contMDiff_const_smul (I := I) g)) hπ.contMDiff
      (funext fun p ↦ hπsmul g p.1 p.2), hη]
    exact mpullback_prodMap_twistedProd_of_eq contMDiff_id _
      (LinearMap.congr_fun SmoothForm.mpullback_id τ)
      (LinearMap.congr_fun SmoothForm.mpullback_id A)
      (h.mpullback_smul g) (h.apply_smul_eq g)
  · -- The moment map descends from `N × M` along `π`: the vector `(0, ξ_M)` lifts `ξ_Y`.
    refine (h.isMomentMap_twistedProd (τ := τ) (A := A)).of_comp_eq contMDiff_id hπ
      (hη.trans (LinearMap.congr_fun SmoothForm.mpullback_id _).symm) hsurj
      (fun ξ p ↦ ⟨((0 : InfinitesimalAction (GroupLieAlgebra I G) IN N).prod
        (InfinitesimalAction.fundamental I G J M)) ξ p, by rw [mfderiv_id]; rfl, ?_⟩)
      (funext fun p ↦ (hμY p.1 p.2).symm)
    rw [InfinitesimalAction.prod_apply, InfinitesimalAction.zero_apply,
      InfinitesimalAction.fundamental_apply, InfinitesimalAction.fundamental_apply,
      ← Manifold.tangentSpaceProdEquiv_symm_eq_prodVectorField,
      Manifold.tangentSpaceProdEquiv_symm_apply, Pi.zero_apply]
    exact mfderiv_zero_fundamentalVectorField_of_map_smul
      (hπ.contMDiff.mdifferentiableAt (by simp))
      (ContMDiffSMul.mdifferentiableAt_smul_const (n := ∞) (by simp) p.2 1)
      (fun g ↦ (hπsmul g p.1 p.2).symm) ξ
  · obtain ⟨⟨n, x⟩, rfl⟩ := hsurj y
    rw [hπsmul, hμY, hμY, h.apply_smul_eq]

end Descent

end HamiltonianTorusData

end Hamiltonian

end TauCeti.SmoothTwoForm
