/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Prescribed
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm

/-!
# The tubular comparison of the local model with a neighbourhood of an orbit

Let a finite-dimensional real Lie group `G` act smoothly and properly on a manifold `M`, preserving
a two-form `σ`, and let `p ∈ M` have stabilizer `K = G_p`. The Marle–Guillemin–Sternberg local
model of the action near the orbit `G • p` is the balanced product

`Y = G ×_K (𝔪* × V)`

with its induced two-form `Ω` (`TauCeti.CotangentBundle.balancedProductInducedForm` for the fibre
form `TauCeti.CotangentBundle.localModelForm`), where `V` is a symplectic representation of `K`
and `𝔪` a `K`-invariant complement of `𝔨` in the coadjoint stabilizer of `ν = μ(p)`. Its tangent
space at the base point `[1, 0, 0]` is the model `(𝔪 × 𝔪*) × (𝔮 × V)` of the linear normal form
(`TauCeti.CotangentBundle.localModelTangentEquiv`), on which `Ω` is

`((m, a), (q, u)), ((m', b), (q', w)) ↦ b(m) - a(m') + ν ⁅q, q'⁆ + ω_V(u, w)`.

Suppose that `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` is a linear normal form of `σ` at `p` in these
coordinates: it carries this form to `σ_p`, it sends `((m, 0), (0, 0))` to the orbit direction
`(j m)_M(p)` and `((0, 0), (q, 0))` to `q_M(p)`, and it is `K`-equivariant on the fibre directions
`((0, a), (0, v))`. Identifications of this shape, with `V` the symplectic slice at `p` as an
algebraic representation of `K`, are constructed by the equivariant linear normal form
(`exists_equivariant_isSymplectomorphism_cotangent_prod_kirillov_prod_symplecticSlice`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

This file proves the **tubular comparison**
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm`):
there is a `G`-equivariant diffeomorphism `Φ` from a `G`-invariant open neighbourhood
`{[g, z] | z ∈ U}` of the zero orbit of `Y` onto an open subset of `M`, with `Φ [g, 0] = g • p`,
which matches the two forms as full tensors along the zero orbit:

`σ_{g • p}(dΦ X, dΦ Y) = Ω_{[g, 0]}(X, Y)` for all tangent vectors `X, Y` at `[g, 0]`.

The fibre directions `(a, v) ↦ e ((0, a), (0, v))` of `e` form a `K`-equivariant linear slice,
injective with range a complement of the orbit tangent space `𝔤 · p`, since the Lie algebra of `K`
acts trivially at `p` and `𝔤 = 𝔨 ⊕ j(𝔪) ⊕ 𝔮`. The tube with prescribed linear slice
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`) realizes
it, and its differential at `[1, 0]`, read through the tangent identification of the model, is
`e`. So the forms agree at the base point. Both are `G`-invariant and `Φ` is `G`-equivariant, so
they agree along the whole orbit
(`TauCeti.SmoothForm.eval₂_mfderiv_smul_eq_of_eval₂_mfderiv_eq`). No compactness of the orbit and
no nondegeneracy of `σ` are used.

The difference of `Φ^* σ` and `Ω` thus vanishes as a full tensor along the zero orbit, which is the
starting point of the equivariant relative Moser argument for the local normal form of a
Hamiltonian action near an orbit.

## Main results

* `TauCeti.CotangentBundle.exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm`:
  the tubular comparison of the local model with a neighbourhood of the orbit.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the local model and its comparison with a neighbourhood of an orbit).
-/

public section

noncomputable section

open Function Set Manifold MulAction Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {p : M}

/-! ### The linear slice of a linear normal form -/

variable (V 𝔮) in
/-- The fibre directions `(a, v) ↦ ((0, a), (0, v))` of the model `(𝔪 × 𝔪*) × (𝔮 × V)` of the
linear normal form, read on the fibre `𝔪* × V` of the local model. -/
private def localModelFiberInclusion : (StrongDual ℝ 𝔪 × V) →ₗ[ℝ] (𝔪 × Dual ℝ 𝔪) × (𝔮 × V) :=
  (LinearMap.inr ℝ 𝔪 (Dual ℝ 𝔪) ∘ₗ ContinuousLinearMap.coeLM ℝ).prodMap (LinearMap.inr ℝ 𝔮 V)

private theorem localModelFiberInclusion_apply (z : StrongDual ℝ 𝔪 × V) :
    localModelFiberInclusion V 𝔮 z = ((0, (z.1 : 𝔪 →ₗ[ℝ] ℝ)), (0, z.2)) :=
  (rfl)

variable [FiniteDimensional ℝ 𝔪] [FiniteDimensional ℝ V]

/-- The linear slice of a linear normal form `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M`: its restriction
`(a, v) ↦ e ((0, a), (0, v))` to the fibre directions, as a continuous linear map from the fibre
`𝔪* × V` of the local model. -/
private def localModelSlice (e : ((𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p) :
    (StrongDual ℝ 𝔪 × V) →L[ℝ] TangentSpace IM p :=
  LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ localModelFiberInclusion V 𝔮)

private theorem localModelSlice_apply (e : ((𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (z : StrongDual ℝ 𝔪 × V) :
    localModelSlice e z = e ((0, (z.1 : 𝔪 →ₗ[ℝ] ℝ)), (0, z.2)) :=
  (rfl)

private theorem localModelSlice_injective
    (e : ((𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p) :
    Injective (localModelSlice e) := by
  intro z z' h
  rw [localModelSlice_apply, localModelSlice_apply] at h
  simp only [e.injective.eq_iff, Prod.mk.injEq, true_and] at h
  exact Prod.ext (ContinuousLinearMap.coe_injective h.1) h.2

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [CompleteSpace EM] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M] {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G}

/-- The fibre directions of a linear normal form are a slice. Let `K ⊆ G_p`, let `j(𝔪) ⊕ 𝔮` be
a complement of the Lie algebra `𝔨` of `K` in `𝔤`, and let
`e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` send `((m, 0), (0, 0))` to `(j m)_M(p)` and `((0, 0), (q, 0))` to
`q_M(p)`. Then the orbit tangent space `𝔤 · p` and the range of the linear slice
`(a, v) ↦ e ((0, a), (0, v))` are complementary. -/
private theorem isCompl_orbitTangent_range_localModelSlice (hK : ∀ k : K, (k : G) • p = p)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (e : ((𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p) :
    IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent p)
      (LinearMap.range (localModelSlice e).toLinearMap) := by
  set a := InfinitesimalAction.fundamental I G IM M
  -- The Lie algebra of `K ⊆ G_p` acts trivially at `p`.
  have hκ (κ : GroupLieAlgebra 𝓘(ℝ, F) K) :
      a (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) p = 0 := by
    have : ContMDiffSMul I IM 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
    rw [InfinitesimalAction.fundamental_apply,
      K.subtype.fundamentalVectorField_groupLieAlgebraMap
        ((SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (n := ∞) K).mdifferentiableAt
          (by simp)) (fun _ _ ↦ rfl)]
    exact fundamentalVectorField_eq_zero_of_forall_smul_eq hK κ
  -- The orbit direction of `j m + q` is `e ((m, 0), (q, 0))`.
  have hjq (m : 𝔪) (q : 𝔮) : a (j m + q) p = e ((m, 0), (q, 0)) := by
    have h : (((m, 0), (q, 0)) : (𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) =
        ((m, 0), (0, 0)) + ((0, 0), (q, 0)) := by simp
    rw [map_add, Pi.add_apply, h, map_add, he𝔪, he𝔮]
  constructor
  · -- An orbit direction is `e ((m, 0), (q, 0))`, which is a fibre direction only when it is zero.
    rw [Submodule.disjoint_def]
    intro x hx hxL
    obtain ⟨ξ, rfl⟩ := (a.mem_orbitTangent_iff p).1 hx
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1 hxL
    obtain ⟨_, ⟨κ, rfl⟩, _, ⟨⟨m, q⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸
      Submodule.mem_top (x := ξ))
    -- `𝔨` is read through the linear map underlying `Lie(K) → 𝔤`.
    have hκ' : a ((K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap κ) p = 0 := hκ κ
    rw [map_add, Pi.add_apply, hκ', zero_add, LinearMap.coprod_apply, Submodule.subtype_apply,
      hjq] at hz ⊢
    have h := e.injective hz
    simp only [localModelFiberInclusion_apply, Prod.mk.injEq] at h
    rw [← h.1.1, ← h.2.1]
    simp
  · -- Every `e ((m, b), (q, v))` is the orbit direction of `j m + q` plus a fibre direction.
    rw [codisjoint_iff, eq_top_iff]
    rintro w -
    obtain ⟨⟨⟨m, b⟩, ⟨q, v⟩⟩, rfl⟩ := e.surjective w
    have h : (((m, b), (q, v)) : (𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) =
        ((m, 0), (q, 0)) + ((0, b), (0, v)) := by simp
    rw [h, map_add, ← hjq]
    refine Submodule.add_mem_sup (a.mem_orbitTangent p _) ⟨(LinearMap.toContinuousLinearMap b, v),
      ?_⟩
    simp [localModelSlice_apply]

/-! ### The tubular comparison -/

variable [I.Boundaryless] [IsClosed (K : Set G)] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R)}
  {hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV}
  {hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

omit [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] in
/-- A map `f : G ×_K (𝔪* × V) → M` whose differential at `[1, 0]` sends `dq(ξ, z)` to
`ξ_M(p) + e ((0, a), (0, v))`, for `z = (a, v)`, has differential `e` at `[1, 0]` when read through
the tangent identification `TauCeti.CotangentBundle.localModelTangentEquiv` of the model. -/
private theorem mfderiv_localModelTangentEquiv (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (e : ((𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    {f : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) → M}
    (hdf : ∀ (ξ : GroupLieAlgebra I G) (z : StrongDual ℝ 𝔪 × V),
      letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
        𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
      mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM f
          (BalancedProduct.mk K (K.toRightTranslation 1) 0)
          (mfderiv (I.prod 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
            𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
            (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × (StrongDual ℝ 𝔪 × V))))
            (K.toRightTranslation 1, 0) (ξ, z)) =
        InfinitesimalAction.fundamental I G IM M ξ p + localModelSlice e z)
    (x : (𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM f
        (BalancedProduct.mk K (K.toRightTranslation 1) 0)
        (localModelTangentEquiv (P := P) F hj hP𝔮 hC x) =
      e x := by
  obtain ⟨⟨m, b⟩, ⟨q, v⟩⟩ := x
  rw [localModelTangentEquiv_apply, hdf, localModelSlice_apply, map_add, Pi.add_apply,
    ← he𝔪, ← he𝔮, ← map_add, ← map_add, LinearMap.coe_toContinuousLinearMap]
  congr 1
  simp

/-- **The tubular comparison of the local model with a neighbourhood of an orbit.** Let `G` act
smoothly and properly on `M`, preserving a two-form `σ`, let `K = G_p`, modelled on a space of
the dimension of the isotropy algebra `𝔤_p`, and let `Y = G ×_K (𝔪* × V)` be the local model with
its induced form `Ω`, for a section `j` of
`P : 𝔤 → 𝔪` with `j(𝔪)` in the coadjoint stabilizer of `ν` and a subspace `𝔮 ⊆ ker P` such that
`𝔤 = 𝔨 ⊕ j(𝔪) ⊕ 𝔮`. Let `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` be a linear normal form of `σ` at `p`:

* `σ_p(e x, e y) = b(m) - a(m') + ν ⁅q, q'⁆ + ω_V(u, w)` for `x = ((m, a), (q, u))` and
  `y = ((m', b), (q', w))`;
* `e ((m, 0), (0, 0)) = (j m)_M(p)` and `e ((0, 0), (q, 0)) = q_M(p)`;
* `e ((0, k • a), (0, k • v)) = dk_p (e ((0, a), (0, v)))` for `k ∈ K`.

Then there are a `K`-invariant open neighbourhood `U` of `0` in `𝔪* × V` and a diffeomorphism `Φ`
from the `G`-invariant open set `{[g, z] | z ∈ U}` onto an open subset of `M`, which is the
restriction of a smooth map on all of `Y`, is `G`-equivariant, sends `[g, 0]` to `g • p`, has
differential `e` at `[1, 0]` in the tangent identification
`TauCeti.CotangentBundle.localModelTangentEquiv` of the model, and matches the forms along the zero
orbit: `σ_{g • p}(dΦ X, dΦ Y) = Ω_{[g, 0]}(X, Y)` for all tangent vectors `X`, `Y` at `[g, 0]`. -/
theorem exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm
    [IM.Boundaryless] [ProperSMul G M] {σ : SmoothTwoForm IM M}
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : (K : Set G) = stabilizer G p)
    (hF : finrank ℝ F = finrank ℝ ((InfinitesimalAction.fundamental I G IM M).isotropy p))
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (e : ((𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v)))) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ∃ (U : Set (StrongDual ℝ 𝔪 × V))
      (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM
        (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) M ∞),
      IsOpen U ∧ (0 : StrongDual ℝ 𝔪 × V) ∈ U ∧ (∀ k : K, ∀ z ∈ U, k • z ∈ U) ∧
      Φ.source = {y | ∃ g, ∃ z ∈ U, y = BalancedProduct.mk K (K.toRightTranslation g) z} ∧
      ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM ∞ Φ ∧
      (∀ (g : G) y, Φ (g • y) = g • Φ y) ∧
      (∀ g : G, Φ (BalancedProduct.mk K (K.toRightTranslation g) 0) = g • p) ∧
      (∀ x, mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ
          (BalancedProduct.mk K (K.toRightTranslation 1) 0)
          (localModelTangentEquiv (P := P) F hj hP𝔮 hC x) = e x) ∧
      ∀ (g : G) (X Y : TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        (BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V))),
        σ.eval₂ (Φ (BalancedProduct.mk K (K.toRightTranslation g) 0))
            (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ
              (BalancedProduct.mk K (K.toRightTranslation g) 0) X)
            (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ
              (BalancedProduct.mk K (K.toRightTranslation g) 0) Y) =
          (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂
            (BalancedProduct.mk K (K.toRightTranslation g) 0) X Y := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  have hp (k : K) : (k : G) • p = p := by
    have hk : (k : G) ∈ (stabilizer G p : Set G) := hK ▸ k.property
    exact MulAction.mem_stabilizer_iff.1 hk
  -- The fibre directions of `e` are a linear slice, realized by a tube with that differential.
  obtain ⟨ι, U, Φ, hι, hι0, -, hU, h0U, hUK, hΦ, hsource, -, -, hdΦ⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq hK hF
      (localModelSlice e) (localModelSlice_injective e)
      (isCompl_orbitTangent_range_localModelSlice hp hC e he𝔪 he𝔮) fun k z ↦ heK k z.1 z.2
  have hequiv (g : G) (y) : Φ (g • y) = g • Φ y := by
    rw [hΦ]
    exact BalancedProduct.liftRightTranslation_smul ι g y
  have hΦg (g : G) : Φ (BalancedProduct.mk K (K.toRightTranslation g) 0) = g • p := by
    rw [hΦ, BalancedProduct.liftRightTranslation_mk, hι0]
  set y₀ := BalancedProduct.mk K (K.toRightTranslation (1 : G)) (0 : StrongDual ℝ 𝔪 × V)
  set T := localModelTangentEquiv (P := P) (𝔮 := 𝔮) (V := V) F hj hP𝔮 hC
  -- At the base point the forms agree on all tangent vectors, since `e` and the tangent
  -- identification of the model both carry the form of the linear normal form.
  have hbase
      (X Y : TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) y₀) :
      σ.eval₂ (Φ y₀)
          (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ y₀ X)
          (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ y₀ Y) =
        (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ y₀ X Y := by
    obtain ⟨x, rfl⟩ := T.surjective X
    obtain ⟨x', rfl⟩ := T.surjective Y
    have hΦ₀ : Φ y₀ = p := by rw [hΦg, one_smul]
    rw [mfderiv_localModelTangentEquiv hj hP𝔮 hC e he𝔪 he𝔮 hdΦ,
      mfderiv_localModelTangentEquiv hj hP𝔮 hC e he𝔪 he𝔮 hdΦ,
      eval₂_balancedProductInducedForm_localModelTangentEquiv ωV ν P R hj hP𝔮 hC hjν, ← he, hΦ₀]
  -- Both forms are `G`-invariant and `Φ` is `G`-equivariant, so they agree along the orbit.
  have hmem : y₀ ∈ Φ.source := by
    rw [hsource]
    exact ⟨1, 0, h0U, rfl⟩
  refine ⟨U, Φ, hU, h0U, hUK, hsource, hΦ ▸ BalancedProduct.contMDiff_liftRightTranslation hι,
    hequiv, hΦg, mfderiv_localModelTangentEquiv hj hP𝔮 hC e he𝔪 he𝔮 hdΦ, fun g ↦ ?_⟩
  have hg : BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V) = g • y₀ := by
    rw [BalancedProduct.smul_mk_toRightTranslation, mul_one]
  rw [hg]
  exact SmoothForm.eval₂_mfderiv_smul_eq_of_eval₂_mfderiv_eq (I := I) hσ
    (fun k ↦ mpullback_smul_balancedProductInducedForm k) hequiv g
    (Φ.mdifferentiableAt (by simp) hmem) hbase

end TauCeti.CotangentBundle
