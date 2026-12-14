/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.BalancedProduct
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Checks: the Marle–Guillemin–Sternberg model with trivial and with full stabilizer

Near the orbit of a point `p` with stabilizer `H` and momentum value `ν`, a proper Hamiltonian
action of a Lie group `G` is modelled on `Y = G ×_H (𝔪* × V)`, with the two-form `Ω` descended
from `-d⟨f, θ⟩ + pr^* ω_V` on `G × (𝔪* × V)`, where `θ` is the left Maurer–Cartan form and
`f(a, v) = ν + a + μ_V(v)` (`TauCeti.CotangentBundle.balancedProductInducedForm`). This file
checks the two extreme cases of the model.

**Trivial stabilizer, the cotangent bundle.** For `H` trivial and `ν = 0`, the coadjoint
stabilizer is `K = G`, so `𝔪 = 𝔤`, `𝔮 = 0` and `V = 0`: the model is `Y = G × 𝔤*`, with fibre map
`f = id`, the primitive `λ = ⟨η, θ⟩` (`TauCeti.CotangentBundle.inducedLiouvilleForm`) and
`Ω = -dλ`, the canonical form of `T*G` in the left trivialization
(`TauCeti.CotangentBundle.inducedForm_id_zero`). At `(1, η)` the Maurer–Cartan form is the
identity, and on tangent vectors `(ξ, a)` and `(ζ, b)`

`dλ((ξ, a), (ζ, b)) = a(ζ) - b(ξ) - η ⁅ξ, ζ⁆`

(`TauCeti.Examples.LocalModel.eval₂_mextDerivₗ_inducedLiouvilleForm_id_one`), so at `(1, 0)` the
form `Ω = -dλ` is `b(ξ) - a(ζ)`
(`TauCeti.Examples.LocalModel.eval₂_inducedForm_id_one_zero`), the pairing of `𝔪 = 𝔤` with `𝔪*`.
For a momentum value `ν ≠ 0` the fibre map is `η ↦ ν + η`, and the term `⟨ν, θ⟩` of the primitive
adds the Kirillov–Kostant–Souriau term `ν ⁅ξ, ζ⁆`:

`Ω((ξ, a), (ζ, b)) = b(ξ) - a(ζ) + ν ⁅ξ, ζ⁆` at `(1, 0)`

(`TauCeti.Examples.LocalModel.eval₂_inducedForm_const_add_one_zero`, the case `η = 0` of
`TauCeti.Examples.LocalModel.eval₂_inducedForm_const_add_one`).

**Full stabilizer, the quadratic model.** At a fixed point `p`, `H = K = G` and `𝔪 = 𝔮 = 0`. Let
`G` act linearly on a symplectic vector space `(V, ω_V)` by linear symplectomorphisms, with
quadratic momentum map `μ_V(v)(ξ) = ½ ω_V(ξ_V v, v)`
(`TauCeti.SymplecticForm.linearActionMomentMap`), and let `ν ∈ 𝔤*` be fixed by the coadjoint
action. The model is the balanced product `Y = G ×_G V` with fibre map `v ↦ ν + μ_V(v)`
(`TauCeti.Examples.LocalModel.fixedPointMomentumMap`), for the subgroup `K` of `G` that is all of
`G`, with any Lie group structure making it act smoothly on `G`. Then `Y = V`: the inclusion
`v ↦ [1, v]` of the fibre is a diffeomorphism `V ≃ Y`, with inverse `[g, v] ↦ g • v`
(`TauCeti.Examples.LocalModel.fixedPointModelDiffeomorph`). It carries `Ω` to `ω_V`
(`TauCeti.Examples.LocalModel.mpullback_fixedPointModelDiffeomorph_balancedProductInducedForm`)
and the momentum map `[g, v] ↦ Ad*_g (ν + μ_V(v))` of `Y` to `ν + μ_V`
(`TauCeti.Examples.LocalModel.balancedProductInducedMomentumMap_fixedPointModelDiffeomorph`). No
compactness of `G` is used; at a fixed point of a proper action the stabilizer `G` is compact.

For the circle acting on `V = ℂ` by `e^{it}`, with `ω(v, w) = Im (conj v w)`, the quadratic
momentum map on the generator of `t ↦ e^{it}` is
`μ_V(z) = ½ ω(i z, z) = -½ |z|²`
(`TauCeti.Examples.LocalModel.linearActionMomentumMap_circle_complex`), the momentum map of the
circle acting on `ℂ` (`TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`).

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the local model `G ×_H (𝔪* × V)`, its form and its momentum map).
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
-/

public section

noncomputable section

open Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.Examples.LocalModel

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open CotangentBundle

/-! ### Trivial stabilizer: the cotangent bundle `G × 𝔤*` -/

section Cotangent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The fibre map `η ↦ ν + η` of the model `G × 𝔤*` at the momentum value `ν` is smooth. -/
theorem contMDiff_const_add (ν : E →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ fun η : E →L[ℝ] ℝ ↦ ν + η :=
  (contDiff_const.add contDiff_id).contMDiff

variable [CompleteSpace E]

/-- The induced form of `G × 𝔤*` at `(1, η)`, for a fibre map whose derivative at `η` is the
identity and `σ = 0`. -/
private theorem eval₂_inducedForm_one_of_mvfderiv {f : (E →L[ℝ] ℝ) → E →L[ℝ] ℝ}
    (hf : ContMDiff 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f) (η : E →L[ℝ] ℝ)
    (hd : ∀ u : TangentSpace 𝓘(ℝ, E →L[ℝ] ℝ) η, mvfderiv 𝓘(ℝ, E →L[ℝ] ℝ) f η u = u)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ((1 : G), η)) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) hf).eval₂ (1, η) v w =
      (w.2 : E →L[ℝ] ℝ) v.1 - (v.2 : E →L[ℝ] ℝ) w.1 +
        f η (⁅show GroupLieAlgebra I G from v.1, show GroupLieAlgebra I G from w.1⁆ :
          GroupLieAlgebra I G) := by
  -- The tangent space at `(1, η)` is a product only up to unfolding, so we avoid rewriting.
  refine (eval₂_inducedForm_one hf η v w).trans ?_
  refine (congrArg₂ (· + ·) rfl (SmoothBundleForm.eval₂_zero η v.2 w.2)).trans
    ((add_zero _).trans ?_)
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (congrArg (· v.1) (hd w.2)) (congrArg (· w.1) (hd v.2)))
    (Module.Dual.kirillovForm_apply _ _ _)

/-- **The form of the model `G × 𝔤*` at the momentum value `ν`.** For the fibre map
`η ↦ ν + η`, the induced form at `(1, η)` pairs `(ξ, a)` and `(ζ, b)` to
`b(ξ) - a(ζ) + (ν + η) ⁅ξ, ζ⁆`. -/
theorem eval₂_inducedForm_const_add_one (ν η : E →L[ℝ] ℝ) (ξ ζ : GroupLieAlgebra I G)
    (a b : E →L[ℝ] ℝ) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
        (contMDiff_const_add ν)).eval₂ ((1 : G), η) (ξ, a) (ζ, b) =
      b ξ - a ζ + (ν + η) (⁅ξ, ζ⁆ : GroupLieAlgebra I G) :=
  eval₂_inducedForm_one_of_mvfderiv _ η (fun u ↦ by
    rw [mvfderiv_const_add, mvfderiv_eq_fderiv_apply, fderiv_fun_id]
    rfl) (ξ, a) (ζ, b)

/-- **The KKS term of the model.** At `(1, 0)`, the form of the model `G × 𝔤*` at the momentum
value `ν` is `b(ξ) - a(ζ) + ν ⁅ξ, ζ⁆`: the term `⟨ν, θ⟩` of the primitive contributes
`ν ⁅ξ, ζ⁆`. -/
theorem eval₂_inducedForm_const_add_one_zero (ν : E →L[ℝ] ℝ) (ξ ζ : GroupLieAlgebra I G)
    (a b : E →L[ℝ] ℝ) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
        (contMDiff_const_add ν)).eval₂ ((1 : G), (0 : E →L[ℝ] ℝ)) (ξ, a) (ζ, b) =
      b ξ - a ζ + ν (⁅ξ, ζ⁆ : GroupLieAlgebra I G) := by
  rw [eval₂_inducedForm_const_add_one, add_zero]

/-- **The cotangent bundle at the identity.** For the fibre map `id`, the induced form at `(1, η)`
pairs `(ξ, a)` and `(ζ, b)` to `b(ξ) - a(ζ) + η ⁅ξ, ζ⁆`. -/
theorem eval₂_inducedForm_id_one (η : E →L[ℝ] ℝ) (ξ ζ : GroupLieAlgebra I G) (a b : E →L[ℝ] ℝ) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) contMDiff_id).eval₂
        ((1 : G), η) (ξ, a) (ζ, b) =
      b ξ - a ζ + η (⁅ξ, ζ⁆ : GroupLieAlgebra I G) :=
  eval₂_inducedForm_one_of_mvfderiv _ η (fun u ↦ by
    rw [mvfderiv_eq_fderiv_apply, fderiv_id]
    rfl) (ξ, a) (ζ, b)

/-- **The differential of the primitive `λ = ⟨η, θ⟩`.** At `(1, η)` it pairs `(ξ, a)` and `(ζ, b)`
to `a(ζ) - b(ξ) - η ⁅ξ, ζ⁆`: with `σ = 0` the induced form is `-dλ`. -/
theorem eval₂_mextDerivₗ_inducedLiouvilleForm_id_one (η : E →L[ℝ] ℝ) (ξ ζ : GroupLieAlgebra I G)
    (a b : E →L[ℝ] ℝ) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (inducedLiouvilleForm I G contMDiff_id)).eval₂
        ((1 : G), η) (ξ, a) (ζ, b) =
      a ζ - b ξ - η (⁅ξ, ζ⁆ : GroupLieAlgebra I G) := by
  have h := eval₂_inducedForm_id_one (I := I) (G := G) η ξ ζ a b
  rw [inducedForm_def, map_zero, add_zero] at h
  have hneg := SmoothBundleForm.eval₂_neg
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (inducedLiouvilleForm I G contMDiff_id))
    ((1 : G), η) (ξ, a) (ζ, b)
  linear_combination hneg - h

/-- **The cotangent bundle at the base point.** At `(1, 0)`, the form `Ω = -dλ` of the model
`G × 𝔤*` with trivial stabilizer and `ν = 0` is `b(ξ) - a(ζ)`, the pairing of `𝔤` with `𝔤*`. -/
theorem eval₂_inducedForm_id_one_zero (ξ ζ : GroupLieAlgebra I G) (a b : E →L[ℝ] ℝ) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) contMDiff_id).eval₂
        ((1 : G), (0 : E →L[ℝ] ℝ)) (ξ, a) (ζ, b) =
      b ξ - a ζ := by
  rw [eval₂_inducedForm_id_one]
  exact add_zero _

end Cotangent

/-! ### Full stabilizer: the quadratic model `G ×_G V` -/

section FixedPoint

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) ∞ G V]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  (ωV : SymplecticForm V)

variable (I G) in
/-- The fibre momentum map `v ↦ ν + μ_V(v)` of the quadratic model at a fixed point with
momentum value `ν`, where `μ_V(v)(ξ) = ½ ω_V(ξ_V v, v)` is the quadratic momentum map of the linear
action of `G` on `V`. -/
def fixedPointMomentumMap (ν : E →L[ℝ] ℝ) (v : V) : E →L[ℝ] ℝ :=
  -- The composite with the identity of `E` reads `μ_V(v)`, a functional on `𝔤 = T_1 G`, on the
  -- model space `E` of `G`.
  ν + LinearMap.toContinuousLinearMap
    ((SymplecticForm.linearActionMomentMap I G ωV v).comp (LinearMap.id : E →ₗ[ℝ] E))

omit [I.Boundaryless] [LieGroup I ∞ G] [FiniteDimensional ℝ V] in
/-- The fibre momentum map of the quadratic model is `ν + μ_V(v)`. -/
@[simp]
theorem fixedPointMomentumMap_apply (ν : E →L[ℝ] ℝ) (v : V) (ξ : E) :
    fixedPointMomentumMap I G ωV ν v ξ =
      ν ξ + SymplecticForm.linearActionMomentMap I G ωV v ξ :=
  (rfl)

variable {ωV} (hω : ∀ (g : G) (u w : V), ωV (g • u) (g • w) = ωV u w) (ν : E →L[ℝ] ℝ)

omit [I.Boundaryless] [LieGroup I ∞ G] [IsClosed (K : Set G)] [FiniteDimensional ℝ F]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] in
/-- The fibre momentum map of the quadratic model is smooth: each component
`v ↦ ν ξ + ½ ω_V(ξ_V v, v)` is a quadratic function of `v`, shifted by a constant. -/
theorem contMDiff_fixedPointMomentumMap :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fixedPointMomentumMap I G ωV ν) := by
  refine contMDiff_iff_contDiff.2 (contDiff_clm_apply_iff.2 fun ξ ↦ ?_)
  let B := ωV.toBilinForm.toContinuousBilinearMap
  let A := LinearMap.toContinuousLinearMap (fundamentalLinearMap I G V ξ)
  have h : ContDiff ℝ ∞ fun v ↦ B (A v) v := (B.contDiff.comp A.contDiff).clm_apply contDiff_id
  convert (contDiff_const (c := ν ξ)).add (h.div_const 2) using 1
  funext v
  simp only [B, A, fixedPointMomentumMap_apply, LinearMap.toContinuousBilinearMap_apply,
    LinearMap.coe_toContinuousLinearMap']
  exact congrArg (ν ξ + ·) (ωV.linearActionMomentMap_apply (I := I) (G := G) v ξ)

include hω in
omit [I.Boundaryless] [IsClosed (K : Set G)] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] in
/-- **The fibre momentum map is equivariant**: `ν + μ_V(g • v) = Ad*_g (ν + μ_V(v))` for every
`g` when `ν` is fixed by the coadjoint action. -/
theorem fixedPointMomentumMap_smul
    (hν : ∀ g : G, ν.comp (Lie.adjointContinuousLinearMap (I := I) g⁻¹) = ν) (g : G) (v : V) :
    fixedPointMomentumMap I G ωV ν (g • v) =
      (fixedPointMomentumMap I G ωV ν v).comp (Lie.adjointContinuousLinearMap (I := I) g⁻¹) := by
  ext ξ
  have hμ := (ωV.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).apply_smul g v
  rw [fixedPointMomentumMap_apply, hμ]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun (hν g) ξ).symm
    (Lie.coadjointRepresentation_apply g _ ξ)

include hω in
omit [I.Boundaryless] [IsClosed (K : Set G)] in
/-- **The fibre momentum map restricts to the momentum map of `K`**: `v ↦ (ν + μ_V(v)) ∘ dι` is
a momentum map of the action of `K` on `(V, ω_V)`, for the inclusion `ι : K → G`. -/
theorem isMomentumMap_fixedPointMomentumMap :
    ωV.constSmooth.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, V) V)
      fun v ↦ (fixedPointMomentumMap I G ωV ν v : E →ₗ[ℝ] ℝ) ∘ₗ
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap := by
  have h := ((ωV.isMomentMap_linearActionMomentMap (I := I) (G := G) hω).comp_monoidHom
    K.subtype
    ((SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (n := ∞) K).mdifferentiableAt
      (by simp))
    fun _ _ ↦ rfl).add_const
    ((ν : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
  convert h using 1
  funext v
  ext κ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact add_comm _ _

variable {ν} {hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fixedPointMomentumMap I G ωV ν)}
  {hfK : ∀ (k : K) (v : V), fixedPointMomentumMap I G ωV ν (k • v) =
    fixedPointMomentumMap I G ωV ν v ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun v : V ↦ k • v)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) ωV.constSmooth = ωV.constSmooth}
  {hμ : ωV.constSmooth.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, V) V)
    fun v ↦ (fixedPointMomentumMap I G ωV ν v : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

variable (K F) in
/-- **The quadratic model is the slice.** When `K` is all of `G`, the inclusion `v ↦ [1, v]` of
the fibre is a diffeomorphism `V ≃ G ×_K V`, with inverse `[g, v] ↦ g • v`. -/
def fixedPointModelDiffeomorph (hK : ∀ g : G, g ∈ K) :
    letI := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    V ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V))⟯
      BalancedProduct K K.RightTranslation V :=
  letI := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
  (BalancedProduct.liftDiffeomorphRightTranslationOfForallMem K V I 𝓘(ℝ, V) F hK
    (Diffeomorph.refl 𝓘(ℝ, V) V ∞) fun _ _ ↦ rfl).symm

omit [SMulCommClass G ℝ V] in
/-- The diffeomorphism `TauCeti.Examples.LocalModel.fixedPointModelDiffeomorph` is the inclusion
`v ↦ [1, v]` of the fibre. -/
@[simp]
theorem fixedPointModelDiffeomorph_apply (hK : ∀ g : G, g ∈ K) (v : V) :
    fixedPointModelDiffeomorph (I := I) K F hK v =
      BalancedProduct.mk K (K.toRightTranslation 1) v :=
  BalancedProduct.liftDiffeomorphRightTranslationOfForallMem_symm_apply (I := I) (F := F) hK _ _ v

/-- **The quadratic model carries the slice form.** The diffeomorphism `V ≃ G ×_G V`,
`v ↦ [1, v]`, pulls the form `Ω` of the model back to `ω_V`. -/
theorem mpullback_fixedPointModelDiffeomorph_balancedProductInducedForm (hK : ∀ g : G, g ∈ K) :
    letI := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := V) (I := I)
      (IZ := 𝓘(ℝ, V)) (F := F)
    SmoothForm.mpullback (fixedPointModelDiffeomorph (I := I) K F hK)
        (fixedPointModelDiffeomorph (I := I) K F hK).contMDiff
        (balancedProductInducedForm I G ωV.constSmooth hf hfK hσK hμ) =
      ωV.constSmooth := by
  let _ := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
  convert mpullback_mk_one_balancedProductInducedForm (hf := hf) (hfK := hfK) (hσK := hσK)
    (hμ := hμ) using 3
  exact funext (fixedPointModelDiffeomorph_apply (I := I) (F := F) (V := V) hK)

/-- **The quadratic model has the momentum map `ν + μ_V`.** Along the diffeomorphism
`V ≃ G ×_G V`, the momentum map `[g, v] ↦ Ad*_g (ν + μ_V(v))` of the model is `ν + μ_V`. -/
theorem balancedProductInducedMomentumMap_fixedPointModelDiffeomorph (hK : ∀ g : G, g ∈ K)
    (v : V) (ξ : E) :
    balancedProductInducedMomentMap G hfK (fixedPointModelDiffeomorph (I := I) K F hK v) ξ =
      ν ξ + SymplecticForm.linearActionMomentMap I G ωV v ξ := by
  rw [fixedPointModelDiffeomorph_apply, balancedProductInducedMomentumMap_mk_one]
  rfl

end FixedPoint

/-! ### The circle acting on `ℂ` -/

open Complex in
/-- **The quadratic model of the circle acting on `ℂ`.** On the generator `ξ` of `t ↦ e^{it}`, the
quadratic momentum map of the circle acting on `(ℂ, Im (conj v w))` is
`μ_V(z)(ξ) = ½ ω(i z, z) = -½ |z|²`. -/
theorem linearActionMomentumMap_circle_complex (z : ℂ) {ξ : GroupLieAlgebra (𝓡 1) Circle}
    (hξ : mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) 1 ξ = I) :
    (imInnerSymplecticForm ℂ).linearActionMomentMap (𝓡 1) Circle z ξ =
        imInnerSymplecticForm ℂ (I * z) z / 2 ∧
      (imInnerSymplecticForm ℂ).linearActionMomentMap (𝓡 1) Circle z ξ = -(‖z‖ ^ 2 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [SymplecticForm.linearActionMomentMap_apply, fundamentalLinearMap_circle_apply, hξ,
      smul_eq_mul]
  · rw [imInnerSymplecticForm_linearActionMomentMap_circle, LinearMap.smul_apply,
      imCircleLieAlgebra_apply, hξ, I_im, smul_eq_mul, mul_one]

end TauCeti.Examples.LocalModel
