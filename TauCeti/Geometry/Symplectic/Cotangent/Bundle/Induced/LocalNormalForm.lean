/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Tube
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Orbit

/-!
# The local normal form of a Hamiltonian action of a compact group

Let a compact Lie group `G` act smoothly on a manifold `M` preserving a closed two-form `σ`, and
let `p ∈ M` have stabilizer `K` and `σ` be nondegenerate at `p`. The Marle–Guillemin–Sternberg
local model of the action near the orbit `G • p` is the balanced product

`Y = G ×_K (𝔪* × V)`

with its induced closed two-form `Ω` (`TauCeti.CotangentBundle.balancedProductInducedForm` for the
fibre form `TauCeti.CotangentBundle.localModelForm`), built from a symplectic representation
`(V, ω_V)` of `K`, a complement `𝔪` of the Lie algebra `𝔨` of `K` in the coadjoint stabilizer of
`ν`, and a linear normal form `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` of `σ` at `p`, as in the tubular
comparison of `TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Tube`.

This file proves the **local normal form**: a `G`-invariant neighbourhood of the zero orbit of `Y`
is equivariantly symplectomorphic to a `G`-invariant neighbourhood of the orbit `G • p` in `M`
(`exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm_of_compactSpace`, in the
namespace `TauCeti.CotangentBundle`). That is, there is a `G`-equivariant partial diffeomorphism
`Φ : Y → M`, with invariant source containing the zero orbit, sending `[g, 0]` to `g • p` and
pulling `σ` back to `Ω` on its whole source. If moreover `μ` is a group-level moment map of the
action on `(M, σ)` with `μ(p) = ν`, then `Φ` can be chosen to intertwine `μ` with the moment map
`[g, a, v] ↦ Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of the model
(`TauCeti.CotangentBundle.balancedProductInducedMomentMap`): near the orbit of `p` the action and
its moment map are determined by the data `(K, ν, 𝔪, V)` of a linear normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap`).

The proof has three steps.

* **The tubular comparison.** The tube with the fibre directions of `e` as linear slice is a
  `G`-equivariant partial diffeomorphism `Ψ : Y → M` with `Ψ [g, 0] = g • p` along whose zero
  orbit `Ψ^* σ` and `Ω` agree as full tensors
  (`TauCeti.CotangentBundle.exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm`).
  In particular `Ω` is nondegenerate at `[1, 0]`, as `σ` is at `p`.
* **Moser's argument along the orbit.** The zero orbit of `Y` is compact, and Moser's argument
  along it (`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq`)
  corrects `Ψ` to an equivariant partial diffeomorphism `Φ`, with invariant source containing the
  zero orbit, which pulls `σ` back to `Ω` on its whole source and agrees with `Ψ` at `[1, 0]`.
* **The moment maps.** Along an equivariant symplectic partial diffeomorphism the moment maps
  `μ ∘ Φ` and `μ_Y` differ by a locally constant map, so they agree on an open set
  (`TauCeti.SmoothTwoForm.IsMomentMap.isOpen_setOf_mem_source_and_apply_eq`). By equivariance of
  both, this set is invariant, and it contains the zero orbit since `μ (g • p) = Ad*_g ν`.
  Restricting `Φ` to it gives the intertwining.

Compactness of `G` is used for the invariant neighbourhoods and the averaging in Moser's argument,
and to make the action on `M` proper.

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm_of_compactSpace`: the
  equivariant symplectic local normal form near the orbit of a point.
* `exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap`: the local normal form of a
  Hamiltonian action, intertwining the moment maps.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2.
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 7.2.
-/

public section

noncomputable section

open Function Set Manifold MulAction Module TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {p : M}
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [CompleteSpace EM] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M] {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G}
  [I.Boundaryless] [IsClosed (K : Set G)] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K]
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

/-- **The local normal form of a symplectic action of a compact group near an orbit.** Let a
compact Lie group `G` act smoothly on `M`, preserving a closed two-form `σ` nondegenerate at `p`,
let `K = G_p`, modelled on a space of the dimension of the isotropy algebra `𝔤_p`, and let
`Y = G ×_K (𝔪* × V)` be the local model with its induced form `Ω`, for a section `j` of
`P : 𝔤 → 𝔪` with `j(𝔪)` in the coadjoint stabilizer of `ν` and a subspace `𝔮 ⊆ ker P` such that
`𝔤 = 𝔨 ⊕ j(𝔪) ⊕ 𝔮`. Let `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` be a linear normal form of `σ` at `p`:

* `σ_p(e x, e y) = b(m) - a(m') + ν ⁅q, q'⁆ + ω_V(u, w)` for `x = ((m, a), (q, u))` and
  `y = ((m', b), (q', w))`;
* `e ((m, 0), (0, 0)) = (j m)_M(p)` and `e ((0, 0), (q, 0)) = q_M(p)`;
* `e ((0, k • a), (0, k • v)) = dk_p (e ((0, a), (0, v)))` for `k ∈ K`.

Then there is a `G`-equivariant partial diffeomorphism `Φ` from `Y` to `M`, whose source is a
`G`-invariant open set containing the zero orbit, which sends `[g, 0]` to `g • p` and pulls `σ`
back to `Ω` on its whole source: `σ_{Φ y}(dΦ X, dΦ Y) = Ω_y(X, Y)`. -/
theorem exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm_of_compactSpace
    [CompactSpace G] [IM.Boundaryless] [T2Space M] {σ : SmoothTwoForm IM M} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hnd : (σ.bilinFormAt p).Nondegenerate) (hK : (K : Set G) = stabilizer G p)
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
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM
        (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) M ∞,
      (∀ g : G, BalancedProduct.mk K (K.toRightTranslation g) 0 ∈ Φ.source) ∧
      (∀ g : G, ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y) ∧
      (∀ g : G, Φ (BalancedProduct.mk K (K.toRightTranslation g) 0) = g • p) ∧
      ∀ y ∈ Φ.source, ∀ X Y : TangentSpace
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) y,
        σ.eval₂ (Φ y)
            (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ y X)
            (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ y Y) =
          (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ y X Y := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  set Ω := balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ
  -- The tube `Ψ`, along whose zero orbit `Ψ^* σ` and `Ω` agree.
  obtain ⟨U, Ψ, -, h0U, -, hsrc, hΨG, hΨp, hΨσ⟩ :=
    exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm (hf := hf) (hfK := hfK)
      (hσK := hσK) (hμ := hμ) hσ hK hF hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  set y₀ : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) :=
    BalancedProduct.mk K (K.toRightTranslation 1) 0 with hy₀
  have hmk (g : G) :
      BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V) = g • y₀ := by
    rw [hy₀, BalancedProduct.smul_mk_toRightTranslation, mul_one]
  have hmem (g : G) : g • y₀ ∈ Ψ.source := hsrc ▸ ⟨g, 0, h0U, (hmk g).symm⟩
  have hΨ₀ : Ψ y₀ = p := by rw [hΨp, one_smul]
  -- `Ω` is nondegenerate at `y₀`, where it is the pullback of `σ` by `Ψ`.
  have hinv := Ψ.isInvertible_mfderiv (by simp) (by simpa using hmem 1)
  have hnd₀ : (Ω.bilinFormAt y₀).Nondegenerate :=
    (SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq
      ⟨hinv.injective, hinv.surjective⟩ (hΨσ 1)).2 (hΨ₀ ▸ hnd)
  -- Moser's argument along the zero orbit corrects `Ψ` to `Φ`, with `Φ^* σ = Ω` on its source.
  obtain ⟨Φ, hy₀Φ, hΦ₀, -, hΦG, hΦσ⟩ :=
    SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq (I := I)
      (isClosed_balancedProductInducedForm (isClosed_localModelForm ωV))
      (fun g ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans
        (congrArg Subtype.val (mpullback_smul_balancedProductInducedForm g)))
      hσc hσ Ψ hΨG hmem hnd₀ (hΨσ 1)
  refine ⟨Φ, fun g ↦ hmk g ▸ (hΦG g y₀ hy₀Φ).1, hΦG, fun g ↦ ?_, hΦσ⟩
  rw [hmk, (hΦG g y₀ hy₀Φ).2, hΦ₀, hΨ₀]

/-- **The local normal form of a Hamiltonian action of a compact group.** Under the hypotheses of
`exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm_of_compactSpace`, let
moreover `μ` be a group-level moment map of the action of `G` on `(M, σ)` with `μ(p) = ν`. Then the
equivariant symplectic partial diffeomorphism `Φ` from the local model `Y = G ×_K (𝔪* × V)` to `M`
can be chosen to intertwine the moment maps: `μ (Φ y) = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` for every
`y = [g, a, v]` of its source. -/
theorem exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap
    [CompactSpace G] [IM.Boundaryless] [T2Space M] {σ : SmoothTwoForm IM M} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hnd : (σ.bilinFormAt p).Nondegenerate) {μM : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (hμM : σ.IsEquivariantMomentMap μM) (hμp : μM p = (ν : E →ₗ[ℝ] ℝ))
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
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM
        (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) M ∞,
      (∀ g : G, BalancedProduct.mk K (K.toRightTranslation g) 0 ∈ Φ.source) ∧
      (∀ g : G, ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y) ∧
      (∀ g : G, Φ (BalancedProduct.mk K (K.toRightTranslation g) 0) = g • p) ∧
      (∀ y ∈ Φ.source, ∀ X Y : TangentSpace
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) y,
        σ.eval₂ (Φ y)
            (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ y X)
            (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ y Y) =
          (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ y X Y) ∧
      ∀ y ∈ Φ.source, μM (Φ y) = balancedProductInducedMomentMap G hfK y := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  obtain ⟨Φ, h0, hG, hp, hΦσ⟩ :=
    exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm_of_compactSpace
      (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hnd hK hF hj hP𝔮 hC hjν e he he𝔪
      he𝔮 heK
  have hμY := isEquivariantMomentMap_balancedProductInducedForm (I := I) (G := G) (F := F)
    (σ := localModelForm 𝔪 ωV) (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ)
  -- The points of the source at which `μM ∘ Φ` and the model moment map agree form an open set,
  -- invariant since both are equivariant.
  set S := {y | y ∈ Φ.source ∧ μM (Φ y) = balancedProductInducedMomentMap G hfK y}
  have hS : IsOpen S := hμM.toIsMomentMap.isOpen_setOf_mem_source_and_apply_eq
    hμY.toIsMomentMap Φ (fun y hy g ↦ (hG g y hy).2) hΦσ
  refine ⟨Φ.restrOpen S hS, ?_⟩
  simp only [PartialDiffeomorph.restrOpen_source, PartialDiffeomorph.coe_restrOpen, mem_inter_iff]
  refine ⟨fun g ↦ ⟨h0 g, h0 g, ?_⟩, fun g y hy ↦ ?_, hp, fun y hy ↦ ?_, fun y hy ↦ hy.2.2⟩
  · -- On the zero orbit both moment maps take the value `Ad*_g ν`.
    rw [hp, hμM.apply_smul, hμp, balancedProductInducedMomentMap_localModelMap_mk_zero]
  · obtain ⟨hy₁, -, hyμ⟩ := hy
    obtain ⟨hgy, hΦg⟩ := hG g y hy₁
    refine ⟨⟨hgy, hgy, ?_⟩, hΦg⟩
    rw [hΦg, hμM.apply_smul, hyμ, hμY.apply_smul]
  · -- The restriction of `Φ` has the same differential as `Φ`.
    rw [PartialDiffeomorph.coe_restrOpen]
    exact hΦσ y hy.1

end TauCeti.CotangentBundle
