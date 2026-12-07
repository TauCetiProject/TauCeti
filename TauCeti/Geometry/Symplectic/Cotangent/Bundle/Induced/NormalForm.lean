/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Tube
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Orbit
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback

/-!
# The local normal form of a Hamiltonian action of a compact Lie group

Let a compact Lie group `G` act smoothly on a manifold `M`, preserving a closed two-form `σ` with a
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and moment value `ν = μ(p)`. The Marle–Guillemin–Sternberg
local model of the action near the orbit `G • p` is the balanced product

`Y = G ×_K (𝔪* × V)`

with its induced closed two-form `Ω` (`TauCeti.CotangentBundle.balancedProductInducedForm` for the
fibre form `TauCeti.CotangentBundle.localModelForm`) and its moment map
`μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)`
(`TauCeti.CotangentBundle.balancedProductInducedMomentMap`), where `V` is a symplectic
representation of `K` and `𝔪` a `K`-invariant complement of `𝔨` in the coadjoint stabilizer of `ν`.

This file proves the **local normal form** of the action
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`): given a
linear normal form `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` of `σ` at `p`, as in the tubular comparison
`TauCeti.CotangentBundle.exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm`,
there is a `G`-equivariant diffeomorphism `Φ` from a `G`-invariant open neighbourhood of `p` in `M`
onto an open subset of `Y`, with `Φ p = [1, 0, 0]`, which pulls `Ω` back to `σ` and carries `μ` to
the moment map of the model:

`Φ^* Ω = σ`  and  `μ_Y ∘ Φ = μ`.

The first identity does not involve `μ`: for any closed invariant two-form `σ`, nondegenerate at
`p`, with a linear normal form at `p` for some covector `ν`, an equivariant `Φ` with `Φ^* Ω = σ`
exists (`TauCeti.CotangentBundle.exists_partialDiffeomorph_eval₂_balancedProductInducedForm_eq`).

So near an orbit, a Hamiltonian action of a compact group is determined, up to equivariant
symplectomorphism intertwining the moment maps, by the linear data at a single point: the
stabilizer `K`, the moment value `ν` and the symplectic slice representation `V`.

The proof has two steps.

* **Moser's argument along the orbit.** The tubular comparison gives a smooth `G`-equivariant map
  `Ψ` from the model to `M`, a partial diffeomorphism near the zero orbit, with
  `Ψ [g, 0, 0] = g • p` and `Ψ^* σ = Ω` along the zero orbit. The equivariant Moser correction of
  two charts of a common model (`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_of_eval₂_eq`),
  applied to `Ψ` and to the identity of `Y`, turns it into an equivariant symplectomorphism `Φ`
  between invariant neighbourhoods of the two orbits.
* **Matching the moment maps.** The maps `μ_Y ∘ Φ` and `μ` are both moment maps of the action for
  `σ` on the source of `Φ`, since `Φ` is equivariant and symplectic, so their components differ by
  functions with zero differential. Both take the value `ν` at `p`, so they agree on the connected
  component of `p` in the source, and by coadjoint equivariance on its `G`-saturation, to which `Φ`
  is restricted.

Compactness of `G` is used in Moser's argument, for invariant neighbourhoods of the orbit and the
averaging of primitives; the stabilizer `K` may be disconnected, and so may `G`.

## Main results

* `TauCeti.CotangentBundle.exists_partialDiffeomorph_eval₂_balancedProductInducedForm_eq`: a
  neighbourhood of the orbit is equivariantly symplectomorphic to a neighbourhood of the zero orbit
  of the local model.
* `TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`: the local
  normal form of a Hamiltonian action of a compact Lie group near an orbit, intertwining the moment
  maps.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the local model and its moment map).
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 7.2 (the Marle–Guillemin–Sternberg normal form).
-/

public section

noncomputable section

open Function Set MulAction Module
open scoped ContDiff Manifold Pointwise

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}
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

/-- **The symplectic local normal form of an action of a compact Lie group near an orbit**
(Marle, Guillemin–Sternberg). Let a compact Lie group `G` act smoothly on `M`, preserving a closed
two-form `σ` which is nondegenerate at `p`, let `K = G_p`, modelled on a space of the dimension of
the isotropy algebra `𝔤_p`, and let `Y = G ×_K (𝔪* × V)` be the local model with its induced form
`Ω`, for a covector `ν`, a section `j` of `P : 𝔤 → 𝔪` with `j(𝔪)` in the coadjoint stabilizer of
`ν` and a subspace `𝔮 ⊆ ker P` such that `𝔤 = 𝔨 ⊕ j(𝔪) ⊕ 𝔮`. Let
`e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` be a linear normal form of `σ` at `p`:

* `σ_p(e x, e y) = b(m) - a(m') + ν ⁅q, q'⁆ + ω_V(u, w)` for `x = ((m, a), (q, u))` and
  `y = ((m', b), (q', w))`;
* `e ((m, 0), (0, 0)) = (j m)_M(p)` and `e ((0, 0), (q, 0)) = q_M(p)`;
* `e ((0, k • a), (0, k • v)) = dk_p (e ((0, a), (0, v)))` for `k ∈ K`.

Then there is a diffeomorphism `Φ` from a `G`-invariant open neighbourhood of `p` onto an open
subset of `Y`, which is `G`-equivariant, sends `p` to `[1, 0, 0]` and pulls `Ω` back to `σ`. -/
theorem exists_partialDiffeomorph_eval₂_balancedProductInducedForm_eq
    {σ : SmoothTwoForm IM M} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hnd : (σ.bilinFormAt p).Nondegenerate)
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
    ∃ Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
      p ∈ Φ.source ∧ Φ p = BalancedProduct.mk K (K.toRightTranslation 1) 0 ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      ∀ x ∈ Φ.source, ∀ v w : TangentSpace IM x,
        (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ (Φ x)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x v)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x w) =
          σ.eval₂ x v w := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  set J := 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
  set y₀ := BalancedProduct.mk K (K.toRightTranslation (1 : G)) (0 : StrongDual ℝ 𝔪 × V)
  -- The tube `Ψ : Y → M` matches the forms along the zero orbit.
  obtain ⟨U, Ψ, -, h0U, -, hsource, hΨ, hΨG, hΨg, hΨσ⟩ :=
    exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm (hf := hf) (hfK := hfK)
      (hσK := hσK) (hμ := hμ) hσ hK hF hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  have hΨ0 : Ψ y₀ = p := by rw [hΨg, one_smul]
  have hs (g : G) : g • y₀ ∈ Ψ.source := by
    rw [hsource]
    exact ⟨g, 0, h0U, by rw [BalancedProduct.smul_mk_toRightTranslation, mul_one]⟩
  -- Moser's argument corrects `Ψ⁻¹` to an equivariant symplectomorphism `Φ : M → Y`.
  set id₀ := (Diffeomorph.refl J (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V))
    ∞).toPartialDiffeomorph
  have hid : ⇑id₀ = id :=
    (Diffeomorph.coe_toPartialDiffeomorph _).trans (Diffeomorph.coe_refl _ _ _)
  obtain ⟨Φ, hp₀, hΦp, hΦG, hΦσ, -⟩ := SmoothTwoForm.exists_partialDiffeomorph_of_eval₂_eq
    (I := I) hσc (isClosed_balancedProductInducedForm (isClosed_localModelForm ωV)) hσ
    (fun g ↦ mpullback_smul_balancedProductInducedForm g) Ψ id₀ hΨ
    (by rw [hid]; exact contMDiff_id) hΨG (fun _ _ ↦ by rw [hid]; rfl) hs (fun _ ↦ by simp [id₀])
    (hΨ0 ▸ hnd) fun a b ↦ by
      rw [hid, mfderiv_id]
      exact (hΨσ 1 a b).symm
  rw [hΨ0] at hp₀
  exact ⟨Φ, hp₀, (hΨ0 ▸ hΦp).trans (congrFun hid y₀), hΦG, hΦσ⟩

/-- **The local normal form of a Hamiltonian action of a compact Lie group** (Marle,
Guillemin–Sternberg). Let a compact Lie group `G` act smoothly on `M`, preserving a closed two-form
`σ` with a coadjoint-equivariant moment map `μ`, let `σ` be nondegenerate at `p`, with stabilizer
`K = G_p`, modelled on a space of the dimension of the isotropy algebra `𝔤_p`, and moment value
`μ(p) = ν`. Let `Y = G ×_K (𝔪* × V)` be the local model with its induced form `Ω` and moment map
`μ_Y`, and let `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` be a linear normal form of `σ` at `p`, as in
`TauCeti.CotangentBundle.exists_partialDiffeomorph_eval₂_balancedProductInducedForm_eq`.

Then there is a diffeomorphism `Φ` from a `G`-invariant open neighbourhood of `p` onto an open
subset of `Y`, which is `G`-equivariant, sends `p` to `[1, 0, 0]`, pulls `Ω` back to `σ`, and
carries `μ` to the moment map of the model: `μ_Y (Φ x) = μ x`. -/
theorem exists_partialDiffeomorph_balancedProductInducedMomentMap_eq
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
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
    ∃ Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
      p ∈ Φ.source ∧ Φ p = BalancedProduct.mk K (K.toRightTranslation 1) 0 ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace IM x,
        (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ (Φ x)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x v)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x w) =
          σ.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  obtain ⟨Φ, hp, hΦp, hΦG, hΦσ⟩ := exists_partialDiffeomorph_eval₂_balancedProductInducedForm_eq
    (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hnd hK hF hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  -- `μ_Y ∘ Φ` and `μ` are moment maps of `σ` on the source of `Φ` which agree at `p`, so they
  -- agree on an invariant open neighbourhood `W` of `p`, to which `Φ` is restricted.
  obtain ⟨W, hW, hpW, hWG, hμW⟩ :=
    (isEquivariantMomentMap_balancedProductInducedForm (G := G) (σ := localModelForm 𝔪 ωV)
      (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ)).exists_isOpen_forall_apply_eq_of_apply_eq
      hμM Φ.open_source (fun x hx ↦ Φ.mdifferentiableAt (by simp) hx)
      (fun g x hx ↦ (hΦG g x hx).2) hΦσ hp (by
        rw [hΦp, balancedProductInducedMomentMap_localModelMap_mk_zero, hνp, map_one]
        -- `Ad*_1 ν = ν`, read on `𝔤 = E`.
        rfl)
  refine ⟨Φ.restrOpen W hW, by rw [PartialDiffeomorph.restrOpen_source]; exact ⟨hp, hpW⟩,
    by rw [PartialDiffeomorph.coe_restrOpen, hΦp], fun g x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩ <;>
    rw [PartialDiffeomorph.restrOpen_source] at hx <;> rw [PartialDiffeomorph.coe_restrOpen]
  · rw [PartialDiffeomorph.restrOpen_source]
    exact ⟨⟨(hΦG g x hx.1).1, hWG g x hx.2⟩, (hΦG g x hx.1).2⟩
  · exact hΦσ x hx.1
  · exact hμW x hx.2

end TauCeti.CotangentBundle
