/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Tube
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback
import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Orbit
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The local normal form of a Hamiltonian action of a compact group

Let a compact Lie group `G` act smoothly on a manifold `M`, preserving a closed two-form `σ` with
a coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and moment value `ν = μ(p)`. The
Marle–Guillemin–Sternberg local model of the action near the orbit `G • p` is the balanced
product

`Y = G ×_K (𝔪* × V)`

with its induced closed two-form `Ω` (`TauCeti.CotangentBundle.balancedProductInducedForm` for the
fibre form `TauCeti.CotangentBundle.localModelForm`) and its moment map

`μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)`

(`TauCeti.CotangentBundle.balancedProductInducedMomentMap`), where `V` is a symplectic
representation of `K` with quadratic moment map `μ_V`, and `𝔪` is a `K`-invariant complement of
`𝔨` in the coadjoint stabilizer `𝔤_ν`.

This file proves the **local normal form**
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap`):
given a linear normal form `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` of `σ` at `p`, as in the tubular
comparison
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm`),
there is a `G`-equivariant diffeomorphism `Φ` from a `G`-invariant open neighbourhood of the zero
orbit `{[g, 0, 0]}` of `Y` onto an open neighbourhood of `G • p` in `M`, with `Φ [g, 0, 0] = g • p`,
which is a symplectomorphism, `Φ^* σ = Ω`, and intertwines the moment maps, `μ ∘ Φ = μ_Y`. So
near an orbit a Hamiltonian action of a compact group is determined, up to equivariant
symplectomorphism preserving the moment maps, by its linear data at `p`: the stabilizer `K`, the
moment value `ν` and the symplectic slice representation `V`. The group `G` need not be connected.

The proof has three steps.

* **The tubular comparison.** The fibre directions of `e` are a linear slice, so a `G`-equivariant
  tube `Ψ : Y → M` realizes `e` as its differential at `[1, 0, 0]`. It matches `Ω` with `σ` as full
  tensors along the zero orbit, and so is a local diffeomorphism there along which `Ω` is
  nondegenerate, since `σ` is nondegenerate at `p`.
* **Moser's argument along the orbit.** The zero orbit is compact, the image of the smooth
  embedding of `G ⧸ G_{[1, 0, 0]}`. The equivariant Moser correction along a compact orbit
  (`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq`) turns `Ψ`
  into an equivariant partial diffeomorphism with invariant source containing the zero orbit,
  which pulls `σ` back to `Ω` on its whole source and agrees with `Ψ` along the orbit.
* **The moment maps.** Through an equivariant symplectomorphism the two moment maps `μ ∘ Φ` and
  `μ_Y` have the same differential, so their difference is locally constant
  (`TauCeti.SmoothTwoForm.IsMomentMap.eventually_apply_comp_eq`). They agree on the zero orbit:
  `μ (g • p) = Ad*_g ν = μ_Y [g, 0, 0]`. So they agree on an invariant open neighbourhood of it,
  to which `Φ` is restricted.

Compactness of `G` is used for the invariant neighbourhoods and the averaging in Moser's argument,
and for the compactness of the orbit. For a proper action of a noncompact group the orbit is
noncompact, and Moser's argument needs a separate treatment of the flow domain.

## Main results

* `TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap`:
  the local normal form of a Hamiltonian action of a compact group near an orbit.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the local model and the local normal form).
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 7.2.
-/

public section

noncomputable section

open Function Set Manifold MulAction Module Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-! ### Restricting to where the moment maps agree -/

/-- Let `Ψ` be an equivariant partial diffeomorphism with invariant source, whose differential
carries `σ` to `θ` there, and let two equivariant moment maps agree through `Ψ` at a point `y₀` of
its source. Then `Ψ` restricts to an invariant open neighbourhood of the orbit of `y₀` on which the
moment maps agree. -/
private theorem exists_restrOpen_apply_eq [FiniteDimensional ℝ E]
    [LieGroup I ∞ G] [CompleteSpace EY] [IsManifold J ∞ Y] [MulAction G Y]
    [ContMDiffSMul I J ∞ G Y] [CompleteSpace EM] [IsManifold IM ∞ M] [MulAction G M]
    [ContMDiffSMul I IM ∞ G M] {σ : SmoothTwoForm IM M} {θ : SmoothTwoForm J Y}
    {μ : M → Dual ℝ (GroupLieAlgebra I G)} {μ' : Y → Dual ℝ (GroupLieAlgebra I G)}
    (hμ : σ.IsEquivariantMomentMap μ) (hμ' : θ.IsEquivariantMomentMap μ')
    (Ψ : PartialDiffeomorph J IM Y M ∞)
    (hΨG : ∀ (g : G), ∀ y ∈ Ψ.source, g • y ∈ Ψ.source ∧ Ψ (g • y) = g • Ψ y)
    (hΨσ : ∀ y ∈ Ψ.source, ∀ v w : TangentSpace J y,
      σ.eval₂ (Ψ y) (mfderiv J IM Ψ y v) (mfderiv J IM Ψ y w) = θ.eval₂ y v w)
    {y₀ : Y} (hy₀ : y₀ ∈ Ψ.source) (h₀ : μ (Ψ y₀) = μ' y₀) :
    ∃ Φ : PartialDiffeomorph J IM Y M ∞, (∀ g : G, g • y₀ ∈ Φ.source) ∧ ⇑Φ = ⇑Ψ ∧
      Φ.source ⊆ Ψ.source ∧ (∀ (g : G), ∀ y ∈ Φ.source, g • y ∈ Φ.source) ∧
      ∀ y ∈ Φ.source, μ (Φ y) = μ' y := by
  -- Where the moment maps agree on the source is invariant, as both are equivariant.
  have hmem {g : G} {y : Y} (hy : y ∈ Ψ.source ∧ μ (Ψ y) = μ' y) :
      g • y ∈ Ψ.source ∧ μ (Ψ (g • y)) = μ' (g • y) := by
    obtain ⟨hgy, hΨg⟩ := hΨG g y hy.1
    exact ⟨hgy, by rw [hΨg, hμ.apply_smul, hμ'.apply_smul, hy.2]⟩
  -- It is open: the moment maps agree near each point where they agree.
  have hS : IsOpen {y | y ∈ Ψ.source ∧ μ (Ψ y) = μ' y} := isOpen_iff_mem_nhds.2 fun y hy ↦
    (hμ.toIsMomentMap.eventually_apply_comp_eq hμ'.toIsMomentMap Ψ.open_source
      (Ψ.contMDiffOn.mdifferentiableOn (by simp)) (fun z hz g ↦ (hΨG g z hz).2) hΨσ hy.1 hy.2).and
      (Ψ.open_source.mem_nhds hy.1) |>.mono fun _ h ↦ ⟨h.2, h.1⟩
  have hsource : (Ψ.restrOpen _ hS).source = {y | y ∈ Ψ.source ∧ μ (Ψ y) = μ' y} := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact inter_eq_right.2 fun y hy ↦ hy.1
  refine ⟨Ψ.restrOpen _ hS, fun g ↦ ?_, PartialDiffeomorph.coe_restrOpen _ hS, ?_,
    fun g y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hsource]
    exact hmem ⟨hy₀, h₀⟩
  · rw [hsource]
    exact fun y hy ↦ hy.1
  · rw [hsource] at hy ⊢
    exact hmem hy
  · rw [hsource] at hy
    rw [PartialDiffeomorph.coe_restrOpen]
    exact hy.2

/-! ### The local normal form -/

variable {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {p : M}
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [I.Boundaryless] [CompactSpace G] {K : Subgroup G}
  [IsClosed (K : Set G)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [CompleteSpace EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [T2Space M] [MulAction G M] [ContMDiffSMul I IM ∞ G M] {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G}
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

/-- The symplectic part of the local normal form: Moser's argument along the compact zero orbit
corrects the tube of the linear normal form `e` to an equivariant partial diffeomorphism from the
local model into `M`, with invariant source containing the zero orbit, sending `[g, 0, 0]` to
`g • p` and pulling `σ` back to the induced form `Ω` on its whole source. -/
private theorem exists_partialDiffeomorph_eval₂_mfderiv_eq_of_compactSpace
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
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM
        (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) M ∞,
      (∀ g : G, BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V) ∈
        Φ.source ∧ Φ (BalancedProduct.mk K (K.toRightTranslation g) 0) = g • p) ∧
      (∀ (g : G), ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y) ∧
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
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  -- The local model is Hausdorff since `K` acts continuously on the fibre.
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  set QY := 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
  set y₀ := BalancedProduct.mk K (K.toRightTranslation (1 : G)) (0 : StrongDual ℝ 𝔪 × V)
  have hmk (g : G) : BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V) =
      g • y₀ := by
    rw [BalancedProduct.smul_mk_toRightTranslation, mul_one]
  -- The tube `Ψ`, matching `Ω` with `σ` as full tensors along the zero orbit.
  obtain ⟨U, Ψ, -, h0U, -, hsource, hΨG, hΨp, hΨσ⟩ :=
    exists_partialDiffeomorph_eval₂_mfderiv_eq_balancedProductInducedForm (hf := hf)
      (hfK := hfK) (hσK := hσK) (hμ := hμ) hσ hK hF hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  have hsrc (g : G) : g • y₀ ∈ Ψ.source := hsource ▸ ⟨g, 0, h0U, (hmk g).symm⟩
  have hΨσ' (g : G) := hmk g ▸ hΨσ g
  -- `Ω` is nondegenerate at `y₀`, since `σ` is nondegenerate at `p` and `Ψ` matches the two forms
  -- through its invertible differential there.
  have hy₀ : Ψ y₀ = p := by rw [← one_smul G y₀, ← hmk, hΨp, one_smul]
  have hinv := Ψ.isInvertible_mfderiv (by simp) (one_smul G y₀ ▸ hsrc 1)
  have hndΩ := (SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq
    ⟨hinv.injective, hinv.surjective⟩ (one_smul G y₀ ▸ hΨσ' 1)).2 (hy₀ ▸ hnd)
  -- Moser's argument along the compact zero orbit corrects `Ψ` to an equivariant partial
  -- diffeomorphism pulling `σ` back to `Ω` on its whole invariant source.
  obtain ⟨Ψ', hΨ'0, hΨ'G, hΨ'σ⟩ :=
    SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq (I := I)
      (isClosed_balancedProductInducedForm (isClosed_localModelForm (𝔪 := 𝔪) ωV))
      (fun a ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans
        (congrArg Subtype.val (mpullback_smul_balancedProductInducedForm a)))
      hσc (fun a ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hσ a)))
      Ψ hsrc (fun a x _ _ ↦ hΨG a x) hndΩ hΨσ'
  exact ⟨Ψ', fun g ↦ hmk g ▸ ⟨(hΨ'0 g).1, by rw [(hΨ'0 g).2.1, ← hmk, hΨp]⟩, hΨ'G, hΨ'σ⟩

/-- **The local normal form of a Hamiltonian action of a compact group** (Marle,
Guillemin–Sternberg). Let a compact Lie group `G` act smoothly on a boundaryless Hausdorff manifold
`M`, preserving a closed two-form `σ` with coadjoint-equivariant moment map `μ`, and let
`p ∈ M` have stabilizer `K` and moment value `μ p = ν`, with `σ` nondegenerate at `p`. Let
`e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` be a linear normal form of `σ` at `p`: it carries the form
`b(m) - a(m') + ν ⁅q, q'⁆ + ω_V(u, w)` to `σ_p`, sends `((m, 0), (0, 0))` to `(j m)_M(p)` and
`((0, 0), (q, 0))` to `q_M(p)`, and is `K`-equivariant on the fibre directions. Then there is a
`G`-equivariant partial diffeomorphism `Φ` from the local model `Y = G ×_K (𝔪* × V)` into `M`,
with `G`-invariant source containing the zero orbit and `Φ [g, 0, 0] = g • p`, which pulls `σ`
back to the induced form `Ω` of `Y` and intertwines `μ` with the moment map
`[g, a, v] ↦ Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of `Y`. -/
theorem exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap {σ : SmoothTwoForm IM M}
    (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {μM : M → Dual ℝ (GroupLieAlgebra I G)} (hμM : σ.IsEquivariantMomentMap μM)
    (hμp : μM p = (ν : E →ₗ[ℝ] ℝ)) (hnd : (σ.bilinFormAt p).Nondegenerate)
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
      (∀ g : G, BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V) ∈
        Φ.source) ∧
      (∀ g : G, Φ (BalancedProduct.mk K (K.toRightTranslation g) 0) = g • p) ∧
      (∀ (g : G), ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y) ∧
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
  -- An equivariant partial diffeomorphism `Ψ` pulling `σ` back to `Ω`, by Moser's argument.
  obtain ⟨Ψ, hΨ0, hΨG, hΨσ⟩ := exists_partialDiffeomorph_eval₂_mfderiv_eq_of_compactSpace
    (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hnd hK hF hj hP𝔮 hC hjν e he he𝔪 he𝔮
    heK
  -- Restrict `Ψ` to where the moment maps agree, a neighbourhood of the zero orbit: they agree at
  -- `[1, 0, 0]`, where both are `ν`.
  obtain ⟨Φ, hΦ0, hΦ, hΦs, hΦG, hΦμ⟩ := exists_restrOpen_apply_eq hμM
    (isEquivariantMomentMap_balancedProductInducedForm (hf := hf) (hfK := hfK) (hσK := hσK)
      (hμ := hμ)) Ψ hΨG hΨσ (hΨ0 1).1
    (by
      rw [(hΨ0 1).2, one_smul, hμp, balancedProductInducedMomentMap_localModelMap_mk_zero,
        map_one]
      -- `Ad*_1 ν = ν`: the identity endomorphism applied to `ν`, read in `Dual ℝ 𝔤`.
      rfl)
  refine ⟨Φ, fun g ↦ ?_, fun g ↦ by rw [hΦ, (hΨ0 g).2], fun g y hy ↦
    ⟨hΦG g y hy, by rw [hΦ]; exact (hΨG g y (hΦs hy)).2⟩, fun y hy v w ↦ by
      rw [hΦ]; exact hΨσ y (hΦs hy) v w, hΦμ⟩
  have h := hΦ0 g
  rwa [BalancedProduct.smul_mk_toRightTranslation, mul_one] at h

end TauCeti.CotangentBundle
