/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Fundamental vector fields of linear actions

Let a group `G` modelled on a manifold act `C¹` and linearly on a normed space `V`, that is, by a
`DistribMulAction` commuting with the scalars. The fundamental vector field
`ξ_V(v) = d_1(g ↦ g • v)(ξ)` (`TauCeti.fundamentalVectorField`) of every `ξ` in the Lie algebra is
then a linear vector field: `ξ_V(u + v) = ξ_V(u) + ξ_V(v)` and `ξ_V(c • v) = c • ξ_V(v)`, because
the orbit maps of `u + v` and `c • v` are the sum and the scalar multiple of the orbit maps of `u`
and `v`. The resulting endomorphism `ξ_V` of `V` is the derivative at the identity of the
representation `g ↦ (v ↦ g • v)`.

This file bundles these endomorphisms as a linear map from the Lie algebra to `V →ₗ V`
(`TauCeti.fundamentalLinearMap`). If the action preserves a continuous bilinear map `B`, then
every `ξ_V` is skew for `B`, `B (ξ_V u) w = -B u (ξ_V w)`
(`ContinuousLinearMap.apply_fundamentalLinearMap_left`): this is the derivative at the identity
of `B (g • u) (g • w) = B u w`. For a symplectic form it places `ξ_V` in the symplectic Lie algebra,
which is the input for the quadratic moment map of a linear symplectic representation. For an
action by isometries of a real or complex inner product space, every `ξ_V` is skew-adjoint for the
inner product (`TauCeti.inner_fundamentalLinearMap_left`). If instead
`B : V × W → U` is equivariant, `B (g • u) (g • w) = g • B u w`, then `ξ` acts on its values by
the Leibniz rule `ξ_U (B u w) = B (ξ_V u) w + B u (ξ_W w)`
(`ContinuousLinearMap.fundamentalLinearMap_apply_apply_eq_add`). If `G` acts linearly over a
second field of scalars, such as `ℂ` for a complex representation of a real Lie group, every `ξ_V`
is linear over it (`TauCeti.fundamentalLinearMap_apply_smul`).

The infinitesimal action computes the derivative of `y ↦ g y • u y` for maps `g` into `G` and `u`
into `V`: `d(g • u) = g • (du + θ(dg)_V u)`, where `θ(dg) = g⁻¹ dg` is the left Maurer–Cartan form
evaluated on `dg` (`TauCeti.mvfderiv_smul_apply_eq_smul_add_fundamentalLinearMap`). For a real Lie
group, it is moreover equivariant, `g • ξ_V(v) = (Ad_g ξ)_V(g • v)`
(`TauCeti.smul_fundamentalLinearMap`). These are the two identities behind the local expression
`d + ρ_*(A)` of a connection induced on an associated vector bundle. For a `C²` linear action of a
real Lie group, `ξ ↦ ξ_V` is moreover a Lie algebra homomorphism,
`⁅ξ, η⁆_V = ξ_V ∘ η_V - η_V ∘ ξ_V` (`TauCeti.fundamentalLinearMap_lie`), which turns the curvature
of a principal connection into the curvature of the induced connection.

## Main definitions

* `TauCeti.fundamentalLinearMap I G V`: the linear map `ξ ↦ ξ_V` from the Lie algebra of `G` to
  the endomorphisms of `V`, for a linear action of `G` on `V`.
* `TauCeti.fundamentalEnd I G V R ξ`: the endomorphism `ξ_V`, linear over a second field of scalars
  `R` commuting with the action.

## Main results

* `TauCeti.fundamentalLinearMap_apply_eq_fundamentalVectorField`: `fundamentalLinearMap I G V ξ`
  is the fundamental vector field `ξ_V`, read in `V`.
* `TauCeti.fundamentalLinearMap_apply_eq_zero_of_mem_fixedPoints`: `ξ_V` kills the vectors fixed by
  `G`.
* `ContinuousLinearMap.apply_fundamentalLinearMap_left`: an action preserving a continuous
  bilinear map acts infinitesimally by skew maps.
* `TauCeti.inner_fundamentalLinearMap_left`: an isometric linear action acts infinitesimally by
  skew-adjoint maps.
* `ContinuousLinearMap.map_fundamentalLinearMap`: an equivariant linear map intertwines the
  infinitesimal actions.
* `ContinuousLinearMap.fundamentalLinearMap_apply_apply_eq_add`: the Leibniz rule of the
  infinitesimal action on the values of an equivariant bilinear map.
* `TauCeti.fundamentalLinearMap_apply_smul`: the infinitesimal action is linear over every field of
  scalars commuting with the action.
* `TauCeti.smul_fundamentalLinearMap`: equivariance of the infinitesimal action under `Ad`.
* `TauCeti.apply_adjointContinuousLinearMap_eq_of_fundamentalLinearMap_eq_smul`: a linear form `L`
  with `ξ_V = L(ξ) J₀`, for a complex structure `J₀` commuting with the action, is `Ad`-invariant.
* `TauCeti.mvfderiv_smul_apply_eq_smul_add_fundamentalLinearMap`: the Leibniz rule for
  `y ↦ g y • u y`.
* `TauCeti.fundamentalLinearMap_mfderiv_apply`: along a map `φ` through the identity, `dφ v` acts
  on `u` by the derivative of `y ↦ φ y • u`.
* `MonoidHom.map_fundamentalLinearMap_groupLieAlgebraMap`: a linear map equivariant along a
  homomorphism `φ : K →* G` carries the action of `ξ ∈ Lie(K)` to that of `dφ ξ ∈ Lie(G)`.
* `MonoidHom.fundamentalLinearMap_groupLieAlgebraMap`: for an action through a homomorphism
  `φ : K →* G`, `ξ ∈ Lie(K)` acts as `dφ ξ ∈ Lie(G)` does.
* `MonoidHom.fundamentalLinearMap_groupLieAlgebraMap_apply_apply_eq_add`: the Leibniz rule for the
  action of `dφ ξ` on the values of a bilinear map equivariant along `φ`.
* `ContMDiffOn.fundamentalLinearMap_apply`: on a finite-dimensional `V`, the infinitesimal action
  `(ξ y)_V (u y)` is `C^n` in `y` when `ξ` and `u` are.
* `MDifferentiableAt.fundamentalLinearMap_apply`, `TauCeti.mvfderiv_fundamentalLinearMap_apply`: it
  is differentiable at a point when `ξ` and `u` are, with the product rule.
* `TauCeti.fundamentalLinearMap_lie`: the infinitesimal action is a Lie algebra homomorphism into
  the endomorphisms of `V`.
* `TauCeti.hasDerivAt_mulInvariantExp_smul_smul`: for a real Lie group, the curve
  `t ↦ exp (t ξ) • v` solves the linear differential equation `x' = ξ_V x`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 20 (the induced Lie algebra action and the differential of a
  representation).
-/

public section

noncomputable section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [DistribMulAction G V] [SMulCommClass G 𝕜 V] [ContMDiffSMul I 𝓘(𝕜, V) 1 G V]

namespace TauCeti

variable (I G V) in
/-- For a linear action of `G` on `V`, the linear map sending `ξ` in the Lie algebra to the
endomorphism `v ↦ d_1(g ↦ g • v)(ξ)` of `V`, the fundamental vector field `ξ_V` read in `V`
(`TauCeti.fundamentalLinearMap_apply_eq_fundamentalVectorField`). Each `ξ_V` is linear because the
orbit maps of `u + v` and `c • v` are the sum and the scalar multiple of those of `u` and `v`. This
is the derivative at the identity of the representation `g ↦ (v ↦ g • v)`. -/
def fundamentalLinearMap : GroupLieAlgebra I G →ₗ[𝕜] V →ₗ[𝕜] V where
  toFun ξ :=
    { toFun v := mvfderiv I (fun g : G ↦ g • v) 1 ξ
      map_add' u v := by
        have hu := (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := 𝓘(𝕜, V)) (n := 1) u)
          |>.mdifferentiableAt one_ne_zero (x := (1 : G))
        have hv := (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := 𝓘(𝕜, V)) (n := 1) v)
          |>.mdifferentiableAt one_ne_zero (x := (1 : G))
        have horbit : (fun g : G ↦ g • (u + v)) = (fun g : G ↦ g • u) + fun g : G ↦ g • v :=
          funext fun g ↦ smul_add g u v
        rw [horbit, mvfderiv_add hu hv, add_apply]
      map_smul' c v := by
        have horbit : (fun g : G ↦ g • (c • v)) = c • fun g : G ↦ g • v :=
          funext fun g ↦ smul_comm g c v
        rw [horbit, mvfderiv_const_smul_field, smul_apply, RingHom.id_apply] }
  map_add' ξ η := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
  map_smul' c ξ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The fundamental linear map evaluates to the derivative at the identity of the orbit map. -/
theorem fundamentalLinearMap_apply (ξ : GroupLieAlgebra I G) (v : V) :
    fundamentalLinearMap I G V ξ v = mvfderiv I (fun g : G ↦ g • v) 1 ξ :=
  (rfl)

/-- **The infinitesimal action is linear over the scalars of the representation.** If `G` also
acts linearly for a second division ring of scalars `R`, such as `ℂ` for a complex representation
of a real Lie group, then each `ξ_V` is `R`-linear: `ξ_V (c • v) = c • ξ_V v`. -/
theorem fundamentalLinearMap_apply_smul {R : Type*} [DivisionSemiring R] [Module R V]
    [SMulCommClass 𝕜 R V] [ContinuousConstSMul R V] [SMulCommClass G R V]
    (ξ : GroupLieAlgebra I G) (c : R) (v : V) :
    fundamentalLinearMap I G V ξ (c • v) = c • fundamentalLinearMap I G V ξ v := by
  have horbit : (fun g : G ↦ g • (c • v)) = c • fun g : G ↦ g • v :=
    funext fun g ↦ smul_comm g c v
  rw [fundamentalLinearMap_apply, fundamentalLinearMap_apply, horbit, mvfderiv_const_smul_field,
    smul_apply]

variable (I G V) in
/-- The infinitesimal action `ξ_V` of `ξ` in the Lie algebra (`TauCeti.fundamentalLinearMap`) as an
`R`-linear endomorphism of `V`, when `G` acts linearly over a second division ring of scalars `R`,
such as `ℂ` for a complex representation of a real Lie group. -/
def fundamentalEnd (R : Type*) [DivisionSemiring R] [Module R V]
    [SMulCommClass 𝕜 R V] [ContinuousConstSMul R V] [SMulCommClass G R V]
    (ξ : GroupLieAlgebra I G) : Module.End R V where
  toFun := fundamentalLinearMap I G V ξ
  map_add' := map_add _
  map_smul' := fundamentalLinearMap_apply_smul ξ

/-- `fundamentalEnd` acts as the infinitesimal action `fundamentalLinearMap`. -/
@[simp]
theorem fundamentalEnd_apply {R : Type*} [DivisionSemiring R] [Module R V]
    [SMulCommClass 𝕜 R V] [ContinuousConstSMul R V] [SMulCommClass G R V]
    (ξ : GroupLieAlgebra I G) (v : V) :
    fundamentalEnd I G V R ξ v = fundamentalLinearMap I G V ξ v :=
  (rfl)

/-- The fundamental linear map evaluates to the fundamental vector field, read in `V` through the
canonical identification of the tangent spaces of `V` with `V`. -/
theorem fundamentalLinearMap_apply_eq_fundamentalVectorField (ξ : GroupLieAlgebra I G) (v : V) :
    fundamentalLinearMap I G V ξ v =
      NormedSpace.fromTangentSpace v (fundamentalVectorField 𝓘(𝕜, V) ξ v) := by
  rw [fundamentalLinearMap_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    fundamentalVectorField_apply]
  exact (NormedSpace.fromTangentSpace_apply (𝕜 := 𝕜) v _).symm

/-- The infinitesimal action kills the vectors fixed by `G`: `ξ_V u = 0` for `u ∈ V^G`. -/
theorem fundamentalLinearMap_apply_eq_zero_of_mem_fixedPoints {u : V}
    (hu : u ∈ MulAction.fixedPoints G V) (ξ : GroupLieAlgebra I G) :
    fundamentalLinearMap I G V ξ u = 0 := by
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField,
    fundamentalVectorField_eq_zero_of_forall_smul_eq (MulAction.mem_fixedPoints.1 hu)]
  exact map_zero (NormedSpace.fromTangentSpace (𝕜 := 𝕜) u)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **The Leibniz rule for a linear action.** If `g : M → G` and `u : M → V` are differentiable at
`x`, the derivative of `y ↦ g y • u y` is

`d(g • u) v = g x • (du v + ξ_V (u x))`,  `ξ = θ (dg v)`,

where `θ (dg v) = d(L_{(g x)⁻¹}) (dg v)` is the left Maurer–Cartan form of `G` evaluated on
`dg v`, the left logarithmic derivative `g⁻¹ dg` of `g`. -/
theorem mvfderiv_smul_apply_eq_smul_add_fundamentalLinearMap [ContMDiffMul I 1 G] {g : M → G}
    {u : M → V} {x : M} (hg : MDifferentiableAt IM I g x)
    (hu : MDifferentiableAt IM 𝓘(𝕜, V) u x) (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ g y • u y) x v =
      g x • (mvfderiv IM u x v + fundamentalLinearMap I G V
        (mfderiv I I ((g x)⁻¹ * ·) (g x) (mfderiv IM I g x v)) (u x)) := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(𝕜, V)) (G := G) (M := V) 1
  have hact : MDifferentiableAt (I.prod 𝓘(𝕜, V)) 𝓘(𝕜, V) (fun p : G × V ↦ p.1 • p.2)
      (g x, u x) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := 𝓘(𝕜, V)) (n := 1)).mdifferentiableAt
      one_ne_zero
  -- The map is the action composed with `y ↦ (g y, u y)`, and its derivative is the sum of the
  -- partial derivatives of the action.
  refine (mvfderiv_comp_prodMk_apply (S := fun p : G × V ↦ p.1 • p.2) hact hg hu v).trans ?_
  -- The partial derivative in the group variable carries `dg v`, the left-invariant vector field
  -- of `ξ = θ (dg v)` at `g x`, to the action of `g x` on the fundamental vector field of `ξ`.
  set ξ : GroupLieAlgebra I G := mfderiv I I ((g x)⁻¹ * ·) (g x) (mfderiv IM I g x v)
  have hgroup := mfderiv_smul_mulInvariantVectorField (I := I) (I' := 𝓘(𝕜, V)) ξ (g x) (u x)
  rw [mulInvariantVectorField_mfderiv_inv_mul,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply] at hgroup
  -- The partial derivative in the vector variable is the action of `g x`, which is linear.
  rw [hgroup, mvfderiv_smul_left, mvfderiv_smul_left,
    ← fundamentalLinearMap_apply_eq_fundamentalVectorField, NormedSpace.fromTangentSpace_apply,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
    smul_add, add_comm]

/-- **The infinitesimal action along a map through the identity.** If `φ : M → G` is
differentiable at `x` with `φ x = 1`, the image `dφ_x v` acts on `u` by the derivative at `x` of
`y ↦ φ y • u`, by the chain rule for the orbit map of `u`. -/
theorem fundamentalLinearMap_mfderiv_apply {φ : M → G} {x : M}
    (hφ : MDifferentiableAt IM I φ x) (hx : φ x = 1) (v : TangentSpace IM x) (u : V) :
    fundamentalLinearMap I G V (mfderiv IM I φ x v) u = mvfderiv IM (fun y ↦ φ y • u) x v :=
  (mvfderiv_comp_apply_of_eq x
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := 𝓘(𝕜, V)) (n := 1) u).mdifferentiableAt
      one_ne_zero) hφ hx v).symm

/-- **Maps equivariant along a homomorphism intertwine the infinitesimal actions.** Let
`φ : K →* G` be a homomorphism differentiable at the identity, and `L : W → V` a continuous linear
map from a linear representation of `K` to one of `G` that is equivariant along `φ`,
`L (k • w) = φ k • L w`. Then `L (ξ_W w) = (dφ ξ)_V (L w)` for every `ξ ∈ Lie(K)`: the derivative
at the identity of the equivariance identity. -/
theorem _root_.MonoidHom.map_fundamentalLinearMap_groupLieAlgebraMap {EK HK : Type*}
    [NormedAddCommGroup EK] [NormedSpace 𝕜 EK] [TopologicalSpace HK]
    {IK : ModelWithCorners 𝕜 EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
    [Group K] {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [DistribMulAction K W]
    [SMulCommClass K 𝕜 W] [ContMDiffSMul IK 𝓘(𝕜, W) 1 K W]
    (φ : K →* G) (hφ : MDifferentiableAt IK I φ 1) (L : W →L[𝕜] V)
    (hL : ∀ (k : K) (w : W), L (k • w) = φ k • L w) (ξ : GroupLieAlgebra IK K) (w : W) :
    L (fundamentalLinearMap IK K W ξ w) =
      fundamentalLinearMap I G V (φ.groupLieAlgebraMap IK I ξ) (L w) := by
  have hw := (ContMDiffSMul.contMDiff_smul_const (I := IK) (I' := 𝓘(𝕜, W)) (n := 1) w)
    |>.mdifferentiableAt one_ne_zero (x := (1 : K))
  -- The orbit map of `L w` under `φ` is `L` composed with the orbit map of `w`.
  have horbit : (fun k : K ↦ φ k • L w) = L ∘ fun k : K ↦ k • w :=
    funext fun k ↦ (hL k w).symm
  rw [φ.groupLieAlgebraMap_apply, fundamentalLinearMap_mfderiv_apply hφ (map_one φ), horbit,
    L.mvfderiv_comp_apply hw, fundamentalLinearMap_apply]

/-- **The infinitesimal action through a homomorphism.** Let `K` act linearly on `V` through a
homomorphism `φ : K →* G` differentiable at the identity, `k • v = φ k • v`. Then `ξ ∈ Lie(K)`
acts on `V` as its image `dφ ξ ∈ Lie(G)` does: `(dφ ξ)_V = ξ_V`. -/
theorem _root_.MonoidHom.fundamentalLinearMap_groupLieAlgebraMap {EK HK : Type*}
    [NormedAddCommGroup EK] [NormedSpace 𝕜 EK] [TopologicalSpace HK]
    {IK : ModelWithCorners 𝕜 EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
    [Group K] [DistribMulAction K V] [SMulCommClass K 𝕜 V] [ContMDiffSMul IK 𝓘(𝕜, V) 1 K V]
    (φ : K →* G) (hφ : MDifferentiableAt IK I φ 1) (hsmul : ∀ (k : K) (v : V), k • v = φ k • v)
    (ξ : GroupLieAlgebra IK K) :
    fundamentalLinearMap I G V (φ.groupLieAlgebraMap IK I ξ) = fundamentalLinearMap IK K V ξ := by
  ext u
  exact (φ.map_fundamentalLinearMap_groupLieAlgebraMap hφ (ContinuousLinearMap.id 𝕜 V) hsmul ξ
    u).symm

/-- **The Leibniz rule along a homomorphism.** Let `φ : K →* G` be a homomorphism differentiable at
the identity, and `B : W₁ × W₂ → V` a continuous bilinear map from linear representations of `K` to
one of `G` that is equivariant along `φ`, `B (k • u) (k • w) = φ k • B u w`. Then the image `dφ ξ`
of `ξ ∈ Lie(K)` acts on the values of `B` by the Leibniz rule
`(dφ ξ)_V (B u w) = B (ξ_W₁ u) w + B u (ξ_W₂ w)`. -/
theorem _root_.MonoidHom.fundamentalLinearMap_groupLieAlgebraMap_apply_apply_eq_add
    {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace 𝕜 EK] [TopologicalSpace HK]
    {IK : ModelWithCorners 𝕜 EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
    [Group K] {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace 𝕜 W₁] [DistribMulAction K W₁]
    [SMulCommClass K 𝕜 W₁] [ContMDiffSMul IK 𝓘(𝕜, W₁) 1 K W₁] [NormedAddCommGroup W₂]
    [NormedSpace 𝕜 W₂] [DistribMulAction K W₂] [SMulCommClass K 𝕜 W₂]
    [ContMDiffSMul IK 𝓘(𝕜, W₂) 1 K W₂] (φ : K →* G) (hφ : MDifferentiableAt IK I φ 1)
    (B : W₁ →L[𝕜] W₂ →L[𝕜] V)
    (hB : ∀ (k : K) (u : W₁) (w : W₂), B (k • u) (k • w) = φ k • B u w)
    (ξ : GroupLieAlgebra IK K) (u : W₁) (w : W₂) :
    fundamentalLinearMap I G V (φ.groupLieAlgebraMap IK I ξ) (B u w) =
      B (fundamentalLinearMap IK K W₁ ξ u) w + B u (fundamentalLinearMap IK K W₂ ξ w) := by
  have hu := (ContMDiffSMul.contMDiff_smul_const (I := IK) (I' := 𝓘(𝕜, W₁)) (n := 1) u)
    |>.mdifferentiableAt one_ne_zero (x := (1 : K))
  have hw := (ContMDiffSMul.contMDiff_smul_const (I := IK) (I' := 𝓘(𝕜, W₂)) (n := 1) w)
    |>.mdifferentiableAt one_ne_zero (x := (1 : K))
  -- The orbit map of `B u w` under `φ` is `B` applied to the orbit maps of `u` and `w`, so its
  -- derivative is given by the product rule.
  have horbit : (fun k : K ↦ φ k • B u w) = fun k : K ↦ (B (k • u)) (k • w) :=
    funext fun k ↦ (hB k u w).symm
  have hBu : MDifferentiableAt IK 𝓘(𝕜, W₂ →L[𝕜] V) (fun k : K ↦ B (k • u)) 1 :=
    B.mdifferentiableAt.comp (1 : K) hu
  rw [φ.groupLieAlgebraMap_apply, fundamentalLinearMap_mfderiv_apply hφ (map_one φ), horbit,
    mvfderiv_clm_apply hBu hw, ← Function.comp_def B fun k : K ↦ k • u, B.mvfderiv_comp_apply hu,
    one_smul, one_smul, fundamentalLinearMap_apply, fundamentalLinearMap_apply]

variable (I G V) in
/-- The derivatives `d_1(g ↦ g • v)` of the orbit maps, which depend linearly on `v`, hence
continuously when `V` is finite-dimensional: the infinitesimal action as the continuous bilinear
map `v ↦ (ξ ↦ ξ_V v)`. -/
private def fundamentalBilinearMap [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V] : V →L[𝕜] E →L[𝕜] V :=
  LinearMap.toContinuousLinearMap
    { toFun v := mvfderiv I (fun g : G ↦ g • v) 1
      map_add' v w := ContinuousLinearMap.ext fun ξ ↦ map_add (fundamentalLinearMap I G V ξ) v w
      map_smul' c v :=
        ContinuousLinearMap.ext fun ξ ↦ map_smul (fundamentalLinearMap I G V ξ) c v }

private theorem fundamentalBilinearMap_apply_apply [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V]
    (v : V) (ξ : E) : fundamentalBilinearMap I G V v ξ = fundamentalLinearMap I G V ξ v :=
  (rfl)

/-- **The infinitesimal action is jointly smooth.** For a linear action of `G` on a
finite-dimensional space `V`, if `ξ : M → 𝔤` and `u : M → V` are `C^n` on `s`, then so is
`y ↦ (ξ y)_V (u y)`. -/
theorem _root_.ContMDiffOn.fundamentalLinearMap_apply [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V]
    {n : WithTop ℕ∞} {ξ : M → E} {u : M → V} {s : Set M}
    (hξ : ContMDiffOn IM 𝓘(𝕜, E) n ξ s) (hu : ContMDiffOn IM 𝓘(𝕜, V) n u s) :
    ContMDiffOn IM 𝓘(𝕜, V) n (fun y ↦ fundamentalLinearMap I G V (ξ y) (u y)) s :=
  ((fundamentalBilinearMap I G V).contMDiff.comp_contMDiffOn hu).clm_apply hξ
    |>.congr fun _ _ ↦ (fundamentalBilinearMap_apply_apply _ _).symm

/-- **The infinitesimal action is jointly differentiable.** For a linear action of `G` on a
finite-dimensional space `V`, if `ξ : M → 𝔤` and `u : M → V` are differentiable at `x`, then so is
`y ↦ (ξ y)_V (u y)`. -/
theorem _root_.MDifferentiableAt.fundamentalLinearMap_apply [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 V] {ξ : M → E} {u : M → V} {x : M}
    (hξ : MDifferentiableAt IM 𝓘(𝕜, E) ξ x) (hu : MDifferentiableAt IM 𝓘(𝕜, V) u x) :
    MDifferentiableAt IM 𝓘(𝕜, V) (fun y ↦ fundamentalLinearMap I G V (ξ y) (u y)) x :=
  ((fundamentalBilinearMap I G V).mdifferentiableAt.comp x hu).clm_apply hξ
    |>.congr_of_eventuallyEq (.of_forall fun _ ↦ (fundamentalBilinearMap_apply_apply _ _).symm)

/-- **The product rule for the infinitesimal action.** For a linear action of `G` on a
finite-dimensional space `V`, if `ξ : M → 𝔤` and `u : M → V` are differentiable at `x`, then

`d((ξ y)_V (u y)) v = (dξ v)_V (u x) + (ξ x)_V (du v)`. -/
theorem mvfderiv_fundamentalLinearMap_apply [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V]
    {ξ : M → E} {u : M → V} {x : M} (hξ : MDifferentiableAt IM 𝓘(𝕜, E) ξ x)
    (hu : MDifferentiableAt IM 𝓘(𝕜, V) u x) (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ fundamentalLinearMap I G V (ξ y) (u y)) x v =
      fundamentalLinearMap I G V (mvfderiv IM ξ x v) (u x) +
        fundamentalLinearMap I G V (ξ x) (mvfderiv IM u x v) := by
  have h := mvfderiv_clm_apply ((fundamentalBilinearMap I G V).mdifferentiableAt.comp x hu) hξ v
  rw [(fundamentalBilinearMap I G V).mvfderiv_comp_apply hu] at h
  simp only [Function.comp_apply, fundamentalBilinearMap_apply_apply] at h
  rw [h, add_comm]

end TauCeti

namespace TauCeti

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]

/-- **Equivariance of the infinitesimal action.** For a linear action of a Lie group,
`g • ξ_V(v) = (Ad_g ξ)_V(g • v)`: the action of `g` intertwines `ξ_V` with `(Ad_g ξ)_V`. -/
theorem smul_fundamentalLinearMap [LieGroup I 1 G] (g : G) (ξ : GroupLieAlgebra I G) (v : V) :
    g • fundamentalLinearMap I G V ξ v =
      fundamentalLinearMap I G V (Lie.adjointContinuousLinearMap g ξ) (g • v) := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := G) (M := V) 1
  have h := mfderiv_smul_fundamentalVectorField (I := I) (I' := 𝓘(ℝ, V)) g ξ v
  -- The action of `g` on `V` is linear, so it is its own derivative.
  conv_lhs at h => rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, mvfderiv_smul_left,
    ← fundamentalLinearMap_apply_eq_fundamentalVectorField]
  rw [h, fundamentalLinearMap_apply_eq_fundamentalVectorField, NormedSpace.fromTangentSpace_apply]

/-- **A scalar infinitesimal action is invariant under the adjoint action.** Let `G` act linearly
on `V`, commuting with a complex structure `J₀`, and suppose that the infinitesimal action is
`ξ_V = L(ξ) J₀` for a linear form `L` on the Lie algebra. Then `L ∘ Ad_g = L` for every `g ∈ G`:
the action of `g` intertwines `ξ_V` with `(Ad_g ξ)_V` and commutes with `J₀`, which is injective. -/
theorem apply_adjointContinuousLinearMap_eq_of_fundamentalLinearMap_eq_smul [LieGroup I 1 G]
    [Nontrivial V] {J₀ : V →L[ℝ] V} {L : E →L[ℝ] ℝ}
    (hJ₀ : ∀ (g : G) v, J₀ (g • v) = g • J₀ v) (hsq : ∀ a : V, J₀ (J₀ a) = -a)
    (hLJ : ∀ (ξ : E) (v : V), fundamentalLinearMap I G V ξ v = L ξ • J₀ v)
    (g : G) (ξ : E) : L (Lie.adjointContinuousLinearMap (I := I) g ξ) = L ξ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hJ : J₀ (g • v) ≠ 0 := fun h ↦ by
    have h' := hsq (g • v)
    rw [h, map_zero, eq_comm, neg_eq_zero, smul_eq_zero_iff_eq] at h'
    exact hv h'
  have h := smul_fundamentalLinearMap (I := I) g ξ v
  rw [hLJ ξ v, smul_comm, ← hJ₀] at h
  exact (smul_left_injective ℝ hJ
    (h.trans (hLJ (Lie.adjointContinuousLinearMap (I := I) g ξ) (g • v)))).symm

end Real

section Bracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]
  [ContMDiffSMul I 𝓘(ℝ, V) (minSmoothness ℝ 2) G V]

/-- **The infinitesimal action of a linear representation is a Lie algebra homomorphism**:
`⁅ξ, η⁆_V = ξ_V ∘ η_V - η_V ∘ ξ_V`, the commutator of the endomorphisms `ξ_V` and `η_V`. The
fundamental vector fields satisfy `[ξ_V, η_V] = -⁅ξ, η⁆_V`
(`TauCeti.mlieBracket_fundamentalVectorField`), and the linear vector fields `v ↦ A v` form the
infinitesimal action `TauCeti.InfinitesimalAction.linear` of `Module.End ℝ V`. -/
theorem fundamentalLinearMap_lie (ξ η : GroupLieAlgebra I G) :
    fundamentalLinearMap I G V ⁅ξ, η⁆ =
      ⁅fundamentalLinearMap I G V ξ, fundamentalLinearMap I G V η⁆ := by
  -- On `V` itself, the fundamental vector field of `ζ` is the linear vector field of `ζ_V`.
  have hfield (ζ : GroupLieAlgebra I G) : fundamentalVectorField 𝓘(ℝ, V) ζ =
      InfinitesimalAction.linear V (fundamentalLinearMap I G V ζ) := by
    funext w
    rw [InfinitesimalAction.linear_apply]
    exact (fundamentalLinearMap_apply_eq_fundamentalVectorField ζ w).symm
  have h := mlieBracket_fundamentalVectorField (M := V) (I' := 𝓘(ℝ, V)) ξ η
  rw [hfield, hfield, hfield] at h
  -- The bracket of `Module.End ℝ V` used by `InfinitesimalAction.linear` is the commutator.
  let := LieRing.ofAssociativeRing (A := Module.End ℝ V)
  have hlin := (InfinitesimalAction.linear V).map_lie (fundamentalLinearMap I G V ξ)
    (fundamentalLinearMap I G V η)
  rw [h, neg_neg] at hlin
  ext v
  have hv := congrFun hlin v
  rw [InfinitesimalAction.linear_apply, InfinitesimalAction.linear_apply] at hv
  -- `hv` is stated in `TangentSpace 𝓘(ℝ, V) v`, which is `V`.
  exact hv.symm

end Bracket

section Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]

/-- **The exponential flow of a linear action.** The curve `t ↦ exp (t ξ) • v` solves the linear
differential equation `x' = ξ_V x`. This is the case of a linear action of
`GroupLieAlgebra.isMIntegralCurve_mulInvariantExp_smul_smul`, read as a derivative in the vector
space `V`. -/
theorem hasDerivAt_mulInvariantExp_smul_smul (ξ : GroupLieAlgebra I G) (v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ mulInvariantExp (I := I) (s • ξ) • v)
      (fundamentalLinearMap I G V ξ (mulInvariantExp (I := I) (t • ξ) • v)) t := by
  have h := ξ.isMIntegralCurve_mulInvariantExp_smul_smul (I' := 𝓘(ℝ, V)) v
    (fun _ ↦ ContMDiffSMul.mdifferentiableAt_smul_const (n := 1) one_ne_zero _ 1) t
  refine hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv ?_)
  exact congrArg (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ))
    (fundamentalLinearMap_apply_eq_fundamentalVectorField (I := I) (V := V) ξ _).symm

end Exponential

end TauCeti

namespace ContinuousLinearMap

open TauCeti

/-- **Linear actions preserving a bilinear map act infinitesimally by skew maps.** If every element
of `G` preserves a continuous bilinear map `B`, that is `B (g • u) (g • w) = B u w`, then each
`ξ_V` is skew for `B`: `B (ξ_V u) w = -B u (ξ_V w)`. This is the derivative at the identity of the
invariance identity. -/
theorem apply_fundamentalLinearMap_left {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (B : V →L[𝕜] V →L[𝕜] F) (hB : ∀ (g : G) (u w : V), B (g • u) (g • w) = B u w)
    (ξ : GroupLieAlgebra I G) (u w : V) :
    B (fundamentalLinearMap I G V ξ u) w = -B u (fundamentalLinearMap I G V ξ w) := by
  have hu := (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := 𝓘(𝕜, V)) (n := 1) u)
    |>.mdifferentiableAt one_ne_zero (x := (1 : G))
  have hw := (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := 𝓘(𝕜, V)) (n := 1) w)
    |>.mdifferentiableAt one_ne_zero (x := (1 : G))
  -- The pair of orbit maps `g ↦ (g • u, g • w)` and its derivative, read componentwise.
  have hk : MDifferentiableAt I 𝓘(𝕜, V × V) (fun g : G ↦ (g • u, g • w)) 1 :=
    hu.prodMk_space hw
  have hfst := (ContinuousLinearMap.fst 𝕜 V V).mvfderiv_comp_apply hk ξ
  have hsnd := (ContinuousLinearMap.snd 𝕜 V V).mvfderiv_comp_apply hk ξ
  -- Composed with `B`, the pair of orbit maps is constant, so its derivative vanishes.
  have hconst : (fun p : V × V ↦ B p.1 p.2) ∘ (fun g : G ↦ (g • u, g • w)) = fun _ ↦ B u w :=
    funext fun g ↦ hB g u w
  have hzero := mvfderiv_comp_apply_of_differentiableAt (φ := fun p : V × V ↦ B p.1 p.2)
    (g := fun g : G ↦ (g • u, g • w)) (x := 1)
    (B.isBoundedBilinearMap.differentiableAt ((1 : G) • u, (1 : G) • w)) hk ξ
  rw [hconst, mvfderiv_const, B.isBoundedBilinearMap.fderiv,
    IsBoundedBilinearMap.deriv_apply] at hzero
  simp only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    one_smul] at hfst hsnd hzero
  rw [fundamentalLinearMap_apply, fundamentalLinearMap_apply, hfst, hsnd]
  rw [zero_apply, add_comm] at hzero
  exact eq_neg_of_add_eq_zero_left hzero.symm

/-- **Equivariant linear maps intertwine the infinitesimal actions.** If a continuous linear map
`L : V → W` between linear representations of `G` is equivariant, `L (g • v) = g • L v`, then
`L (ξ_V v) = ξ_W (L v)` for every `ξ` in the Lie algebra. This is the derivative at the identity
of the equivariance identity. -/
theorem map_fundamentalLinearMap {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [DistribMulAction G W] [SMulCommClass G 𝕜 W] [ContMDiffSMul I 𝓘(𝕜, W) 1 G W]
    (L : V →L[𝕜] W) (hL : ∀ (g : G) v, L (g • v) = g • L v) (ξ : GroupLieAlgebra I G) (v : V) :
    L (fundamentalLinearMap I G V ξ v) = fundamentalLinearMap I G W ξ (L v) := by
  -- The case `φ = id` of equivariance along a homomorphism.
  simpa using
    (MonoidHom.id G).map_fundamentalLinearMap_groupLieAlgebraMap mdifferentiableAt_id L hL ξ v

/-- **The Leibniz rule of the infinitesimal action for an equivariant bilinear map.** If a
continuous bilinear map `B : V × W → U` between linear representations of `G` is equivariant,
`B (g • u) (g • w) = g • B u w`, then each `ξ` acts on its values by the Leibniz rule
`ξ_U (B u w) = B (ξ_V u) w + B u (ξ_W w)`. This is the derivative at the identity of the
equivariance identity. -/
theorem fundamentalLinearMap_apply_apply_eq_add {W U : Type*} [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [DistribMulAction G W] [SMulCommClass G 𝕜 W]
    [ContMDiffSMul I 𝓘(𝕜, W) 1 G W] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [DistribMulAction G U] [SMulCommClass G 𝕜 U] [ContMDiffSMul I 𝓘(𝕜, U) 1 G U]
    (B : V →L[𝕜] W →L[𝕜] U) (hB : ∀ (g : G) (u : V) (w : W), B (g • u) (g • w) = g • B u w)
    (ξ : GroupLieAlgebra I G) (u : V) (w : W) :
    fundamentalLinearMap I G U ξ (B u w) =
      B (fundamentalLinearMap I G V ξ u) w + B u (fundamentalLinearMap I G W ξ w) := by
  -- The case `φ = id` of equivariance along a homomorphism.
  simpa using (MonoidHom.id G).fundamentalLinearMap_groupLieAlgebraMap_apply_apply_eq_add
    mdifferentiableAt_id B hB ξ u w

end ContinuousLinearMap

namespace TauCeti

section Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [SMulCommClass G 𝕜 V] [IsIsometricSMul G V]
  [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]

/-- **Isometric linear actions act infinitesimally by skew-adjoint maps.** If `G` acts on a real or
complex inner product space by isometries commuting with the scalars, then each `ξ_V` is
skew-adjoint: `⟪ξ_V u, w⟫ = -⟪u, ξ_V w⟫`. -/
theorem inner_fundamentalLinearMap_left (ξ : GroupLieAlgebra I G) (u w : V) :
    inner 𝕜 (fundamentalLinearMap I G V ξ u) w = -inner 𝕜 u (fundamentalLinearMap I G V ξ w) := by
  simpa using (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := V)).toContinuousLinearMap
    |>.apply_fundamentalLinearMap_left
      isBoundedBilinearMap_inner_toContinuousLinearMap_smul_smul ξ u w

end Inner

end TauCeti
