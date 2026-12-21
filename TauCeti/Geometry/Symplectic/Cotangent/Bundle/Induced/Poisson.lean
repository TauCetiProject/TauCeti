/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Level
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
import TauCeti.Algebra.Lie.Coadjoint
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# Invariant functions and Poisson brackets on the local model

Let `Y = G ×_K (𝔪* × V)` be the Marle–Guillemin–Sternberg local model of a Hamiltonian action near
the orbit of a point with stabilizer `K`, symplectic slice `V` and momentum value `ν`, with the
induced form `τ` (`TauCeti.CotangentBundle.balancedProductInducedForm`) and the momentum map
`μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)`. Bates and Lerman show that near the orbit the
singular reduced space `μ⁻¹(O) / G` is the reduced space `μ_V⁻¹(0) / K` of the slice, as a space
with a Poisson algebra of smooth functions: restriction along the inclusion `ι : v ↦ [1, 0, v]` of
the slice identifies `C^∞(Y)^G` modulo the functions vanishing on the level with `C^∞(V)^K` modulo
the functions vanishing on `μ_V⁻¹(0)`, and the identification respects the Poisson brackets
(Bates–Lerman, Theorem 15). This file proves this in the local model.

* Restriction along `ι` is onto: every `K`-invariant smooth function `h` on `V` is the restriction
  of the `G`-invariant smooth function `[g, a, v] ↦ h v` on `Y`
  (`TauCeti.BalancedProduct.exists_contMDiff_mk_toRightTranslation_eq`, applied to `h ∘ pr_V`).
* At a value `ν` fixed by the coadjoint action, two `G`-invariant functions on `Y` agree on the
  level `μ_Y⁻¹(ν)` exactly when their restrictions agree on `μ_V⁻¹(0)`
  (`TauCeti.CotangentBundle.eqOn_preimage_balancedProductInducedMomentMap_iff`), since the level
  is `G ×_K ({0} × μ_V⁻¹(0))` (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`).
* Restriction along `ι` takes the Poisson bracket of `τ` to that of `ω_V` on the zero level:
  for `G`-invariant `H₁`, `H₂` differentiable at `ι v` with `μ_V(v) = 0`, where `τ` is
  nondegenerate, `{H₁, H₂}_τ (ι v) = {H₁ ∘ ι, H₂ ∘ ι}_(ω_V) (v)`
  (`TauCeti.CotangentBundle.poissonBracket_balancedProductInducedForm_mk_one_zero`).

The bracket statement holds at every value `ν` with `j(𝔪) ⊆ 𝔤_ν` for a section `j` of `P`,
coadjoint-fixed or not.

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `eqOn_preimage_balancedProductInducedMomentMap_iff`: invariant functions agree on the level of
  `μ_Y` at a coadjoint-fixed value exactly when their restrictions to the slice agree on
  `μ_V⁻¹(0)`.
* `poissonBracket_balancedProductInducedForm_mk_one_zero`: restriction to the slice takes the
  Poisson bracket of the local model to that of the slice on the zero level of `μ_V`.

## Implementation notes

The Hamiltonian vector field `X` of `H₂` at `ι v` is the image `[ξ, (b, u)]` of a tangent vector of
`G × (𝔪* × V)`. By `G`-invariance `dH₂` only sees the fibre component, so with the formula for `τ`
at `[1, n]` (`TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_mfderiv_one`) the equation
`τ(X, ·) = dH₂` says that `df(b, u) = ν ∘ ad_ξ`. On `𝔨`, which fixes `ν`, this gives
`dμ_V(v)(u) = 0`, and on `j(𝔪) ⊆ 𝔤_ν` it gives `b = 0`. The fibre components of the equation say
that `u + (R ξ)_V v` is the Hamiltonian vector field of `H₂ ∘ ι` for `ω_V`, and `(R ξ)_V v` is
tangent to the `K`-orbit, along which `H₁ ∘ ι` is constant.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, Theorem 15 and its proof; pp. 14–15 of arXiv dg-ga/9407003v1.
-/

public section

noncomputable section

open Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A `G`-invariant function on `G ×_K N` is `[g, n] ↦ H [1, n]`. -/
private theorem comp_quotientMk_of_smul_invariant {G : Type*} [Group G] {K : Subgroup G}
    {N : Type*} [MulAction K N] {β : Type*} {H : BalancedProduct K K.RightTranslation N → β}
    (hH : ∀ (g : G) y, H (g • y) = H y) :
    H ∘ Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N)) =
      (fun n ↦ H (BalancedProduct.mk K (K.toRightTranslation 1) n)) ∘ Prod.snd := by
  funext x
  rw [comp_apply, BalancedProduct.quotientMk_eq_mk_toRightTranslation, comp_apply]
  simpa using hH (K.toRightTranslation.symm x.1) (BalancedProduct.mk K (K.toRightTranslation 1) x.2)

/-- The derivative of `u ↦ h (0, u)` at `v` is that of `h` at `(0, v)` on `(0, w)`. -/
private theorem mvfderiv_zero_prod {𝔪 V : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {h : StrongDual ℝ 𝔪 × V → ℝ} {v : V}
    (hd : DifferentiableAt ℝ h ((0 : StrongDual ℝ 𝔪), v)) (w : V) :
    mvfderiv 𝓘(ℝ, V) (fun u ↦ h ((0 : StrongDual ℝ 𝔪), u)) v w =
      mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) h ((0 : StrongDual ℝ 𝔪), v)
        ((0 : StrongDual ℝ 𝔪), w) := by
  have hc := hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : StrongDual ℝ 𝔪) v)
  exact (mvfderiv_eq_fderiv_apply _ v w).trans ((DFunLike.congr_fun hc.fderiv w).trans
    (mvfderiv_eq_fderiv_apply h ((0 : StrongDual ℝ 𝔪), v) ((0 : StrongDual ℝ 𝔪), w)).symm)

/-- The Hamiltonian vector field for `ω_V` of `u ↦ h (0, u)` at `v` is `x` when, for every `w`,
the derivative of `h` at `(0, v)` on `(0, w)` is `ω_V(x, w)`. -/
private theorem hamiltonianVectorField_constSmooth_eq {𝔪 V : Type*} [NormedAddCommGroup 𝔪]
    [NormedSpace ℝ 𝔪] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ωV : SymplecticForm V) {h : StrongDual ℝ 𝔪 × V → ℝ} {v x : V}
    (hd : DifferentiableAt ℝ h ((0 : StrongDual ℝ 𝔪), v))
    (hx : ∀ w : V, mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) h ((0 : StrongDual ℝ 𝔪), v)
      ((0 : StrongDual ℝ 𝔪), w) = ωV x w) :
    ωV.constSmooth.hamiltonianVectorField (fun u ↦ h ((0 : StrongDual ℝ 𝔪), u)) v = x := by
  rw [SmoothTwoForm.hamiltonianVectorField_def]
  refine ((SymplecticForm.isNondegenerate_constSmooth ωV).isInvertible_flat
    v).inverse_apply_eq.2 (ContinuousLinearMap.ext fun w ↦ ?_)
  exact (mvfderiv_zero_prod hd w).trans ((hx w).trans ((SmoothTwoForm.flat_apply _ _ _ _).trans
    (SymplecticForm.fromTangentSpace_constSmooth_apply ωV v _ _)).symm)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {hfK : ∀ (k : K) (p : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • p) =
    localModelMap ωV ν P R p ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun p ↦ (localModelMap ωV ν P R p : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

/-! ### Invariant functions on the level -/

variable (hμ) in
include hμ in
/-- **Invariant functions on the level of the local model are functions on the zero level of the
slice.** Let `K` act on `V` by linear symplectomorphisms, let `P` be onto and let `ν` be fixed by
the coadjoint action of `G`. Then two `G`-invariant functions on `G ×_K (𝔪* × V)` agree on the
level `μ_Y⁻¹(ν)` exactly when their restrictions along `v ↦ [1, 0, v]` agree on `μ_V⁻¹(0)`. -/
theorem eqOn_preimage_balancedProductInducedMomentMap_iff
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (hP : Surjective P)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    {β : Type*} {H₁ H₂ : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) → β}
    (hH₁ : ∀ (g : G) y, H₁ (g • y) = H₁ y) (hH₂ : ∀ (g : G) y, H₂ (g • y) = H₂ y) :
    Set.EqOn H₁ H₂ (balancedProductInducedMomentMap G hfK ⁻¹' {(ν : E →ₗ[ℝ] ℝ)}) ↔
      Set.EqOn
        (fun v ↦ H₁ (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)))
        (fun v ↦ H₂ (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)))
        (SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV ⁻¹' {0}) := by
  refine ⟨fun h v hv ↦ h ((balancedProductInducedMomentMap_eq_iff hμ hω hP hν _).2
    ⟨1, v, hv, rfl⟩), fun h y hy ↦ ?_⟩
  obtain ⟨g, v, hv, rfl⟩ := (balancedProductInducedMomentMap_eq_iff hμ hω hP hν y).1 hy
  -- `[g, 0, v] = g • [1, 0, v]`, and both functions are invariant.
  have hg := BalancedProduct.smul_mk_toRightTranslation (K := K) g 1
    ((0 : StrongDual ℝ 𝔪), v)
  rw [mul_one] at hg
  rw [← hg, hH₁, hH₂]
  exact h hv

variable (hfK hμ) in
include hfK hμ in
/-- **The `𝔪*`-component of a lift of a Hamiltonian vector field vanishes.** Let `K` act on `V` by
linear symplectomorphisms and let `j` be a section of `P` with image in `𝔤_ν`. If the derivative of
the fibre map at `(0, v)` on `(b, u)` is `ν ∘ ad_ξ`, then `b = 0`. -/
private theorem eq_zero_of_mvfderiv_localModelMap_eq
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} (hj : ∀ m, P (j m) = m)
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    {v : V} {ξ : GroupLieAlgebra I G} {b : StrongDual ℝ 𝔪} {u : V}
    (hdf : ∀ ζ : GroupLieAlgebra I G, mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (localModelMap ωV ν P R)
      ((0 : StrongDual ℝ 𝔪), v) (b, u) ζ = ν (⁅ξ, ζ⁆ : GroupLieAlgebra I G)) :
    b = 0 := by
  -- On `𝔨`, which fixes `ν`, the derivative of the fibre map is that of `μ_V`, so it vanishes.
  have hKν := coe_mem_stabilizer_coadjointRepresentation hfK
  have hdμ (κ : GroupLieAlgebra 𝓘(ℝ, F) K) :
      ωV (fundamentalLinearMap 𝓘(ℝ, F) K V κ v) u = 0 := by
    have hfun : (fun p : StrongDual ℝ 𝔪 × V ↦
        localModelMap ωV ν P R p (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ)) =
        fun p ↦ ν (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) +
          SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2 κ :=
      funext fun p ↦ LinearMap.congr_fun (localModelMap_comp_eq_add_linearActionMomentMap
        (fun k ↦ hω k) hμ p) κ
    have hconst (c : ℝ) : mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (fun p : StrongDual ℝ 𝔪 × V ↦
        c + SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV p.2 κ)
        ((0 : StrongDual ℝ 𝔪), v) (b, u) = ωV (fundamentalLinearMap 𝓘(ℝ, F) K V κ v) u := by
      refine (mvfderiv_eq_fderiv_apply _ ((0 : StrongDual ℝ 𝔪), v) (b, u)).trans ?_
      rw [fderiv_const_add]
      exact (mvfderiv_eq_fderiv_apply _ ((0 : StrongDual ℝ 𝔪), v) (b, u)).symm.trans
        (mvfderiv_linearActionMomentMap_snd_apply ωV (fun k ↦ hω k) κ _ (b, u))
    refine (hconst _).symm.trans ((congrArg (fun g ↦ mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) g
      ((0 : StrongDual ℝ 𝔪), v) (b, u)) hfun).symm.trans ((mvfderiv_clm_apply_const
        ((contDiff_localModelMap ωV ν P R).contMDiff.mdifferentiableAt
          (x := ((0 : StrongDual ℝ 𝔪), v)) (by simp)) _ _).trans ((hdf _).trans ?_)))
    refine (Module.Dual.lie_apply_eq_apply_lie (L := GroupLieAlgebra I G) (ν : E →ₗ[ℝ] ℝ) _
      ξ).symm.trans ((LinearMap.congr_fun ((mem_lieAnnihilator _ _).1
        (Lie.groupLieAlgebraMap_mem_lieAnnihilator (φ := K.subtype) hKν κ)) ξ).trans ?_)
    exact LinearMap.zero_apply _
  -- On `j(𝔪) ⊆ 𝔤_ν`, the derivative of the fibre map is `b`.
  refine ContinuousLinearMap.ext fun m ↦ ?_
  have h : b (P (j m)) + ωV (fundamentalLinearMap 𝓘(ℝ, F) K V (R (j m)) v) u =
      ν (⁅ξ, j m⁆ : GroupLieAlgebra I G) :=
    (mvfderiv_localModelMap_apply ωV ν P R (fun k ↦ hω k) ((0 : StrongDual ℝ 𝔪), v) (b, u)
      (j m)).symm.trans (hdf (j m))
  rw [hj, hdμ, add_zero] at h
  refine h.trans ((congrArg ν (lie_skew (L := GroupLieAlgebra I G) ξ (j m)).symm).trans
    ((map_neg ν _).trans ?_))
  exact (congrArg Neg.neg (hjν m ξ)).trans (by simp)

/-! ### The Poisson bracket on the zero level of the slice -/

variable [I.Boundaryless] [IsClosed (K : Set G)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [FiniteDimensional ℝ 𝔪]
  {hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R)}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun p : StrongDual ℝ 𝔪 × V ↦ k • p)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV}

omit [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] in
/-- **The derivative of an invariant function only sees the fibre.** For a `G`-invariant function
`H` on `G ×_K N` differentiable at `[1, n]`, the derivative of `H` on the image of a tangent vector
`(ξ, c)` of `G × N` at `(1, n)` is the derivative of `n ↦ H [1, n]` on `c`. -/
private theorem mvfderiv_mfderiv_quotientMk_of_smul_invariant
    {H : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) → ℝ}
    (hH : ∀ (g : G) y, H (g • y) = H y) (n : StrongDual ℝ 𝔪 × V) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) 𝓘(ℝ) H
        (BalancedProduct.mk K (K.toRightTranslation 1) n) →
      ∀ w : TangentSpace (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (K.toRightTranslation 1, n),
      mvfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) H
          (BalancedProduct.mk K (K.toRightTranslation 1) n)
          (mfderiv (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
            𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
            (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V))))
            (K.toRightTranslation 1, n) w) =
        mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V)
          (fun n ↦ H (BalancedProduct.mk K (K.toRightTranslation 1) n)) n w.2 := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  intro hd w
  have hq := (BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K)
    (Z := StrongDual ℝ 𝔪 × V) (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)).contMDiff
  have hj : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ)
      (fun n ↦ H (BalancedProduct.mk K (K.toRightTranslation 1) n)) n :=
    hd.comp n ((BalancedProduct.contMDiff_mk_rightTranslation (I := I)
      (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F) 1).mdifferentiableAt (by simp))
  refine (mvfderiv_comp_apply (g := H)
    (f := Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V))))
    (K.toRightTranslation 1, n) hd ((hq _).mdifferentiableAt (by simp)) w).symm.trans ?_
  rw [comp_quotientMk_of_smul_invariant hH, mvfderiv_comp_apply _ hj mdifferentiableAt_snd w,
    mfderiv_snd]
  rfl

/-- **The equation `τ(X, ·) = dH` on a lift of `X`.** Let `H` be a `G`-invariant function on `Y`
differentiable at `[1, 0, v]`, with `μ_V(v) = 0` and `τ` nondegenerate at `[1, 0, v]`, and let
`(ξ, b, u)` at `(1, 0, v)` map to the Hamiltonian vector field of `H` at `[1, 0, v]`. Then the
derivative of the fibre map at `(0, v)` on `(b, u)` is `ν ∘ ad_ξ`, and the derivative of
`n ↦ H [1, n]` at `(0, v)` on `(0, w)` is `ω_V(u + (R ξ)_V v, w)`. -/
private theorem mvfderiv_eq_of_mfderiv_eq_hamiltonianVectorField
    {H : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) → ℝ}
    (hH : ∀ (g : G) y, H (g • y) = H y) {v : V}
    (hv : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0)
    (ξ : GroupLieAlgebra I G) (b : StrongDual ℝ 𝔪) (u : V) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) 𝓘(ℝ) H
        (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) →
      ((balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).bilinFormAt
        (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))).Nondegenerate →
      mfderiv (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V))))
          (K.toRightTranslation 1, ((0 : StrongDual ℝ 𝔪), v)) (ξ, b, u) =
        (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).hamiltonianVectorField
          H (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) →
      (∀ ζ : GroupLieAlgebra I G, mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (localModelMap ωV ν P R)
          ((0 : StrongDual ℝ 𝔪), v) (b, u) ζ = ν (⁅ξ, ζ⁆ : GroupLieAlgebra I G)) ∧
        ∀ w : V, mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V)
          (fun n ↦ H (BalancedProduct.mk K (K.toRightTranslation 1) n))
          ((0 : StrongDual ℝ 𝔪), v) ((0 : StrongDual ℝ 𝔪), w) =
            ωV (u + fundamentalLinearMap 𝓘(ℝ, F) K V (R ξ) v) w := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  intro hd hnd hw₀
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  have hfn : localModelMap ωV ν P R ((0 : StrongDual ℝ 𝔪), v) = ν := by
    ext ζ
    simp [localModelMap_apply, hv]
  have hinv := SmoothTwoForm.isInvertible_flat_iff.2 hnd
  -- The formula for `τ` at `[1, 0, v]`, evaluated on the lift and on the image of `(ζ, a, w)`.
  have hkey (ζ : GroupLieAlgebra I G) (a : StrongDual ℝ 𝔪) (w : V) :
      a (P ξ) + ωV (fundamentalLinearMap 𝓘(ℝ, F) K V (R ξ) v) w -
          mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (localModelMap ωV ν P R) ((0 : StrongDual ℝ 𝔪), v)
            (b, u) ζ +
          Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (ν : E →ₗ[ℝ] ℝ) ξ ζ + ωV u w =
        mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V)
          (fun n ↦ H (BalancedProduct.mk K (K.toRightTranslation 1) n))
          ((0 : StrongDual ℝ 𝔪), v) (a, w) := by
    have h := eval₂_balancedProductInducedForm_mfderiv_one (hf := hf) (hfK := hfK) (hσK := hσK)
      (hμ := hμ) ((0 : StrongDual ℝ 𝔪), v) (ξ, b, u) (ζ, a, w)
    rw [hw₀, SmoothTwoForm.eval₂_hamiltonianVectorField_of_isInvertible hinv,
      mvfderiv_mfderiv_quotientMk_of_smul_invariant hH _ hd (ζ, a, w), hfn,
      eval₂_localModelForm ωV ((0 : StrongDual ℝ 𝔪), v) (b, u) (a, w),
      mvfderiv_localModelMap_apply ωV ν P R (fun k ↦ hω k) ((0 : StrongDual ℝ 𝔪), v) (a, w) ξ]
      at h
    exact h.symm
  have hz₁ : mvfderiv 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (localModelMap ωV ν P R)
      ((0 : StrongDual ℝ 𝔪), v) (b, u) (0 : GroupLieAlgebra I G) = 0 := map_zero _
  have hz₂ : Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (ν : E →ₗ[ℝ] ℝ) ξ
      (0 : GroupLieAlgebra I G) = 0 := map_zero _
  have hz₃ : (0 : StrongDual ℝ 𝔪) (P ξ) = 0 := zero_apply _
  refine ⟨fun ζ ↦ ?_, fun w ↦ ?_⟩
  · refine Eq.trans ?_ (Module.Dual.kirillovForm_apply (L := GroupLieAlgebra I G)
      (ν : E →ₗ[ℝ] ℝ) ξ ζ)
    linarith [hkey ζ 0 0, hkey 0 0 0]
  · have hsplit : ωV (u + fundamentalLinearMap 𝓘(ℝ, F) K V (R ξ) v) w =
        ωV u w + ωV (fundamentalLinearMap 𝓘(ℝ, F) K V (R ξ) v) w :=
      LinearMap.map_add₂ _ _ _ _
    linarith [hkey 0 0 w]

/-- A `G`-invariant function on `G ×_K (𝔪* × V)`, restricted along `u ↦ [1, 0, u]`, has zero
derivative along the `K`-orbit of `v`. -/
private theorem mvfderiv_mk_zero_fundamentalLinearMap_eq_zero
    {H : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) → ℝ}
    (hH : ∀ (g : G) y, H (g • y) = H y) {v : V} (κ : GroupLieAlgebra 𝓘(ℝ, F) K) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) 𝓘(ℝ) H
        (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) →
      mvfderiv 𝓘(ℝ, V)
        (fun u ↦ H (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u))) v
        (fundamentalLinearMap 𝓘(ℝ, F) K V κ v) = 0 := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  intro hd
  have hd' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ)
      (fun u ↦ H (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u))) v :=
    hd.comp v (((BalancedProduct.contMDiff_mk_rightTranslation (I := I)
      (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F) (1 : G)).comp
        (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp))
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField, NormedSpace.fromTangentSpace_apply]
  refine mvfderiv_fundamentalVectorField_eq_zero_of_smul_invariant hd'
    ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) (n := ∞)
      v).mdifferentiableAt (by simp)) (fun k ↦ ?_) _
  have hk : (((0 : StrongDual ℝ 𝔪), k • v) : StrongDual ℝ 𝔪 × V) =
      k • ((0 : StrongDual ℝ 𝔪), v) := by
    rw [Prod.smul_mk, smul_zero]
  rw [hk, BalancedProduct.mk_toRightTranslation_one_smul, hH]

/-- **Restriction to the slice is a Poisson map on the zero level** (Bates–Lerman, Theorem 15).
Let `j : 𝔪 → 𝔤` be a section of `P` with image in the coadjoint stabilizer `𝔤_ν`, let `H₁` and `H₂`
be `G`-invariant functions on the local model `Y = G ×_K (𝔪* × V)`, and let `v` lie on the zero
level of the quadratic momentum map `μ_V` of the slice. If `H₁` and `H₂` are differentiable at
`[1, 0, v]` and the induced form `τ` of `Y` is nondegenerate there, then the Poisson bracket of `H₁`
and `H₂` for `τ` at `[1, 0, v]` is the Poisson bracket for `ω_V` at `v` of their restrictions along
`u ↦ [1, 0, u]`. -/
theorem poissonBracket_balancedProductInducedForm_mk_one_zero
    {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} (hj : ∀ m, P (j m) = m)
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    {H₁ H₂ : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) → ℝ}
    (hH₁ : ∀ (g : G) y, H₁ (g • y) = H₁ y) (hH₂ : ∀ (g : G) y, H₂ (g • y) = H₂ y)
    {v : V} (hv : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) 𝓘(ℝ) H₁
        (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) →
      MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) 𝓘(ℝ)
        H₂ (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) →
      ((balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).bilinFormAt
        (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))).Nondegenerate →
      (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).poissonBracket H₁ H₂
          (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) =
        ωV.constSmooth.poissonBracket
          (fun u ↦ H₁ (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u)))
          (fun u ↦ H₂ (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u)))
          v := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  intro hd₁ hd₂ hnd
  have hmk := (BalancedProduct.contMDiff_mk_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F) (1 : G)).mdifferentiableAt
      (x := ((0 : StrongDual ℝ 𝔪), v)) (by simp)
  have hh₁ : DifferentiableAt ℝ (fun n ↦ H₁ (BalancedProduct.mk K (K.toRightTranslation 1) n))
      ((0 : StrongDual ℝ 𝔪), v) := (hd₁.comp _ hmk).differentiableAt
  have hh₂ : DifferentiableAt ℝ (fun n ↦ H₂ (BalancedProduct.mk K (K.toRightTranslation 1) n))
      ((0 : StrongDual ℝ 𝔪), v) := (hd₂.comp _ hmk).differentiableAt
  -- Lift the Hamiltonian vector field of `H₂` at `[1, 0, v]` to `(ξ, b, u)` at `(1, 0, v)`.
  obtain ⟨⟨ξ, b, u⟩, hw₀⟩ := (BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K)
    (Z := StrongDual ℝ 𝔪 × V) (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
      (F := F)).surjective_mfderiv (by simp) (K.toRightTranslation 1, ((0 : StrongDual ℝ 𝔪), v))
    ((balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).hamiltonianVectorField
      H₂ (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)))
  obtain ⟨hdf, hdh⟩ := mvfderiv_eq_of_mfderiv_eq_hamiltonianVectorField hH₂ hv ξ b u hd₂ hnd hw₀
  -- The `𝔪*`-component vanishes, and `u + (R ξ)_V v` is the Hamiltonian vector field of `H₂ ∘ ι`.
  obtain rfl := eq_zero_of_mvfderiv_localModelMap_eq hfK hμ
    (fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)) hj hjν hdf
  rw [SmoothTwoForm.poissonBracket_eq_mvfderiv, SmoothTwoForm.poissonBracket_eq_mvfderiv, ← hw₀,
    hamiltonianVectorField_constSmooth_eq ωV hh₂ hdh]
  refine (mvfderiv_mfderiv_quotientMk_of_smul_invariant hH₁ _ hd₁ _).trans
    ((mvfderiv_zero_prod hh₁ u).symm.trans ?_)
  -- `(R ξ)_V v` is tangent to the `K`-orbit of `v`, along which `H₁ ∘ ι` is constant.
  refine Eq.trans ?_ ((map_add (mvfderiv 𝓘(ℝ, V)
    (fun u ↦ H₁ (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u))) v)
    u (fundamentalLinearMap 𝓘(ℝ, F) K V (R ξ) v)).trans (congrArg₂ (· + ·) rfl
      (mvfderiv_mk_zero_fundamentalLinearMap_eq_zero hH₁ (R ξ) hd₁))).symm
  exact (add_zero _).symm

end TauCeti.CotangentBundle
