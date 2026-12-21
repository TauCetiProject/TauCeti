/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Poisson
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Hamiltonian.CanonicalTransformation
import TauCeti.Logic.Equiv.PartialEquiv

/-!
# Poisson charts of a singular reduced space

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and momentum value `ν = μ(p)` fixed by the coadjoint
action of `G`. When `σ` is symplectic, the smooth functions on the singular reduced space
`μ⁻¹(ν) / G` are the `G`-invariant smooth functions on `M` modulo those vanishing on the level,
with the Poisson bracket of `σ` (`TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`).
Locally it is enough that `σ` be nondegenerate on a `G`-invariant open neighbourhood `U` of `p`,
with the invariant smooth functions on `U` in place of those on `M`. Near `G · p` the
reduced space is homeomorphic to the reduced space `μ_V⁻¹(0) / K` of the symplectic slice `V`
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`).
This file shows that this chart identifies the two reduced spaces as spaces with Poisson algebras
of smooth functions (Bates–Lerman, Theorem 15): the chart is a Poisson isomorphism onto its image.

**The slice map.** The chart `χ` is induced by a Marle–Guillemin–Sternberg normal form `Φ`, a
`G`-equivariant symplectic partial diffeomorphism from a `G`-invariant open neighbourhood `U` of
`p`, on which `σ` is nondegenerate, onto an open subset of the local model `Y = G ×_K (𝔪* × V)`
that contains `[1, 0, v]` whenever it contains a class `[g, a, v]`
(`exists_partialDiffeomorph_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`,
in the namespace `TauCeti.CotangentBundle`). On the open `K`-invariant neighbourhood `S` of `0` in
`V` where `[1, 0, v]` lies in the image of `Φ`, the slice map `ψ(v) = Φ⁻¹[1, 0, v]` is smooth and
`K`-equivariant, and `χ` sends the orbit of `ψ(v)` to `K · v` for `v ∈ μ_V⁻¹(0)`. So a
`G`-invariant function `f` on `U` induces on the reduced space the function that `χ` carries to
the one induced by `f ∘ ψ`, and the three statements below say that `f ↦ f ∘ ψ` induces an
isomorphism of Poisson algebras.

* **The vanishing ideals correspond.** Two invariant functions agree on the level `μ⁻¹(ν) ∩ U`
  exactly when their restrictions along `ψ` agree on `μ_V⁻¹(0) ∩ S`. This is set-theoretic: it
  holds for any partial equivalence into the model that is equivariant on its invariant source and
  carries a set `Z` onto the classes `[g, 0, v]` with `v ∈ L`
  (`TauCeti.CotangentBundle.eqOn_source_inter_iff_eqOn_symm_mk_one_zero`).
* **Restriction is onto.** Every `K`-invariant smooth function `h` on `S` is the restriction
  along `ψ` of an invariant smooth function on `U`, namely `x ↦ h v` for `Φ x = [g, a, v]`, which
  is defined because `v ∈ S` for every such class
  (`TauCeti.BalancedProduct.contMDiffOn_orbitRelQuotientLift_comp_orbitProj`).
* **Restriction is Poisson.** For invariant functions `f₁`, `f₂` differentiable at `ψ(v)`, with
  `μ_V(v) = 0`, `{f₁, f₂}_σ (ψ v) = {f₁ ∘ ψ, f₂ ∘ ψ}_(ω_V) (v)`. In the model this is
  `TauCeti.CotangentBundle.poissonBracket_balancedProductInducedForm_mk_one_zero`, which assumes
  the induced form `τ` of `Y` nondegenerate at `[1, 0, v]`. Here that hypothesis is discharged by
  the nondegeneracy of `σ` on `U`, because `Φ` pulls `τ` back to `σ` and has invertible
  differential. The bracket is transported along `Φ` by
  `TauCeti.SmoothTwoForm.IsSymplecticMapOn.poissonBracket_comp`, after extending `f ∘ Φ⁻¹` by `0`
  off the `G`-invariant image of `Φ` to a `G`-invariant function on `Y`.

## Main results

* `TauCeti.CotangentBundle.eqOn_source_inter_iff_eqOn_symm_mk_one_zero`: invariant functions
  agree on the part of a level in the source of an equivariant partial equivalence into the model
  exactly when their restrictions to the slice agree.
* `exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_poissonBracket`, in the
  namespace `TauCeti.CotangentBundle`: the chart of the singular reduced space at `G · p` with
  values in `μ_V⁻¹(0) / K`, with the slice map inducing it, along which restriction of invariant
  functions identifies the vanishing ideals, is onto and preserves Poisson brackets.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 and its proof; pp. 14–15 of arXiv dg-ga/9407003v1.
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 3 (the Poisson algebra `C^∞(M)^G / I^G` of the reduced space).
-/

public section

noncomputable section

open Function MulAction Set Topology
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.CotangentBundle

/-! ### Invariant functions through an equivariant partial equivalence into the model -/

/-- If `Φ` is equivariant on its invariant source and `f` is invariant there, the extension of
`f ∘ Φ⁻¹` by `0` off the target of `Φ` is invariant. -/
private theorem indicator_target_comp_symm_smul {G X Y β : Type*} [Group G] [MulAction G X]
    [MulAction G Y] [Zero β] {Φ : PartialEquiv X Y}
    (hΦ : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) {f : X → β}
    (hf : ∀ g : G, ∀ x ∈ Φ.source, f (g • x) = f x) (g : G) (y : Y) :
    Φ.target.indicator (f ∘ Φ.symm) (g • y) = Φ.target.indicator (f ∘ Φ.symm) y := by
  by_cases hy : y ∈ Φ.target
  · obtain ⟨hgy, hsymm⟩ := Φ.symm_map_of_intertwines (hΦ g) hy
    rw [indicator_of_mem hgy, indicator_of_mem hy, comp_apply, comp_apply, hsymm]
    exact hf g _ (Φ.map_target hy)
  · have hgy : g • y ∉ Φ.target := fun hgy ↦
      hy (inv_smul_smul g y ▸ (Φ.symm_map_of_intertwines (hΦ g⁻¹) hgy).1)
    rw [indicator_of_notMem hgy, indicator_of_notMem hy]

section Transport

variable {G : Type*} [Group G] {K : Subgroup G} {A V : Type*} [Zero A] [MulAction K A]
  [MulAction K V] {M : Type*} [MulAction G M]
  {Φ : PartialEquiv M (BalancedProduct K K.RightTranslation (A × V))}

/-- **Invariant functions on a level are functions on the slice.** Let `Φ` be a partial
equivalence from `M` into `G ×_K (A × V)`, equivariant on its `G`-invariant source, carrying the
points of a set `Z` in its source onto the classes `[g, 0, v]` with `v ∈ L`. Then two functions on
`M` that are invariant on the source of `Φ` agree on the part of `Z` in the source exactly when
their restrictions along `v ↦ Φ⁻¹[1, 0, v]` agree on the points `v ∈ L` with `[1, 0, v]` in the
target of `Φ`. -/
theorem eqOn_source_inter_iff_eqOn_symm_mk_one_zero
    (hΦ : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) {Z : Set M}
    {L : Set V} (hZ : ∀ x ∈ Φ.source, x ∈ Z ↔
      ∃ g : G, ∃ v ∈ L, Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : A), v))
    {β : Type*} {f₁ f₂ : M → β} (hf₁ : ∀ g : G, ∀ x ∈ Φ.source, f₁ (g • x) = f₁ x)
    (hf₂ : ∀ g : G, ∀ x ∈ Φ.source, f₂ (g • x) = f₂ x) :
    EqOn f₁ f₂ (Φ.source ∩ Z) ↔
      EqOn (fun v ↦ f₁ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : A), v))))
        (fun v ↦ f₂ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : A), v))))
        ({v | BalancedProduct.mk K (K.toRightTranslation 1) ((0 : A), v) ∈ Φ.target} ∩ L) := by
  refine ⟨fun h v ⟨hT, hv⟩ ↦ h ⟨Φ.map_target hT,
    (hZ _ (Φ.map_target hT)).2 ⟨1, v, hv, Φ.right_inv hT⟩⟩, fun h x ⟨hx, hxZ⟩ ↦ ?_⟩
  obtain ⟨g, v, hv, hΦx⟩ := (hZ x hx).1 hxZ
  -- `[1, 0, v] = g⁻¹ • Φ x = Φ (g⁻¹ • x)`, and both functions are invariant.
  obtain ⟨hgx, hg⟩ := hΦ g⁻¹ x hx
  rw [hΦx, BalancedProduct.smul_mk_toRightTranslation, inv_mul_cancel] at hg
  have h' : f₁ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : A), v))) =
      f₂ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : A), v))) :=
    h ⟨show _ ∈ Φ.target from hg ▸ Φ.map_source hgx, hv⟩
  rwa [← hg, Φ.left_inv hgx, hf₁ g⁻¹ x hx, hf₂ g⁻¹ x hx] at h'

end Transport

/-! ### Poisson charts of the reduced space near an orbit -/

section Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}

variable
  (hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R))
  (hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
  (hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV)
  (hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)

omit [CompleteSpace EM] [IM.Boundaryless] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] in
include hf hfK hσK hμ in
/-- **Restriction to the slice through a normal form is Poisson.** Let `Φ` be a `G`-equivariant
partial diffeomorphism from `M` into the local model `Y = G ×_K (𝔪* × V)` with invariant source,
pulling the induced form `τ` of `Y` back to `σ` there, and let `j` be a section of `P` with image in
the coadjoint stabilizer of `ν`. For functions `f₁`, `f₂` invariant on the source of `Φ` and
differentiable at `Φ⁻¹[1, 0, v]`, where `μ_V(v) = 0` and `σ` is nondegenerate, the Poisson bracket
of `f₁` and `f₂` at `Φ⁻¹[1, 0, v]` is the Poisson bracket for `ω_V` at `v` of their restrictions
along `u ↦ Φ⁻¹[1, 0, u]`. -/
private theorem poissonBracket_symm_mk_one_zero (hj : ∀ m, P (j m) = m)
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    {σ : SmoothTwoForm IM M} :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ∀ Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) →
      σ.IsSymplecticMapOn (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ) Φ
        Φ.source →
      ∀ {f₁ f₂ : M → ℝ}, (∀ g : G, ∀ x ∈ Φ.source, f₁ (g • x) = f₁ x) →
        (∀ g : G, ∀ x ∈ Φ.source, f₂ (g • x) = f₂ x) →
      ∀ {v : V}, BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈
          Φ.target →
        SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 →
        MDifferentiableAt IM 𝓘(ℝ) f₁
          (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) →
        MDifferentiableAt IM 𝓘(ℝ) f₂
          (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) →
        (σ.bilinFormAt
          (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
            ((0 : StrongDual ℝ 𝔪), v)))).Nondegenerate →
        σ.poissonBracket f₁ f₂
            (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) =
          ωV.constSmooth.poissonBracket
            (fun u ↦ f₁ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
              ((0 : StrongDual ℝ 𝔪), u))))
            (fun u ↦ f₂ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
              ((0 : StrongDual ℝ 𝔪), u)))) v := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  intro Φ hΦG hΦσ f₁ f₂ hf₁ hf₂ v hT hv hd₁ hd₂ hnd
  set ι : V → BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) :=
    fun u ↦ BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u)
  have hx : Φ.symm (ι v) ∈ Φ.source := Φ.map_target hT
  have hΦx : Φ (Φ.symm (ι v)) = ι v := Φ.right_inv hT
  -- Extend `f ∘ Φ⁻¹` by `0` off the invariant target of `Φ`: a `G`-invariant function on `Y`,
  -- equal to `f ∘ Φ⁻¹` near `ι v`, whose restriction to the slice is `u ↦ f (Φ⁻¹ (ι u))` near `v`.
  let ext (f : M → ℝ) := Φ.target.indicator (f ∘ Φ.symm)
  have hext_target (f : M → ℝ) : ext f =ᶠ[𝓝 (ι v)] f ∘ Φ.symm :=
    Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hT) fun y hy ↦ indicator_of_mem hy _
  have hιc : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
      ∞ ι :=
    (BalancedProduct.contMDiff_mk_rightTranslation (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
      (F := F) (1 : G)).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hext_slice (f : M → ℝ) :
      (fun u ↦ ext f (ι u)) =ᶠ[𝓝 v] fun u ↦ f (Φ.symm (ι u)) :=
    Filter.eventuallyEq_of_mem (hιc.continuous.continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds hT)) fun u (hu : ι u ∈ Φ.target) ↦
        indicator_of_mem hu (f ∘ Φ.symm)
  have hdext (f : M → ℝ) (hd : MDifferentiableAt IM 𝓘(ℝ) f (Φ.symm (ι v))) :
      MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) 𝓘(ℝ)
        (ext f) (ι v) :=
    (hd.comp (ι v) (Φ.symm.mdifferentiableAt (by simp) hT)).congr_of_eventuallyEq
      (hext_target f)
  -- `Φ` pulls `τ` back to `σ` and has invertible differential, so `τ` is nondegenerate at `ι v`.
  have hτ : ((balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).bilinFormAt
      (ι v)).Nondegenerate := by
    have hinv := Φ.isInvertible_mfderiv (by simp) hx
    rw [← hΦx]
    exact (SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq
      ⟨hinv.injective, hinv.surjective⟩ (hΦσ.apply hx)).1 hnd
  calc σ.poissonBracket f₁ f₂ (Φ.symm (ι v))
      = (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).poissonBracket
          (f₁ ∘ Φ.symm) (f₂ ∘ Φ.symm) (ι v) := by
        rw [← hΦσ.poissonBracket_comp_symm (by simp) hx, hΦx]
    _ = (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).poissonBracket
          (ext f₁) (ext f₂) (ι v) :=
        (hext_target f₁).symm.poissonBracket_eq _ (hext_target f₂).symm
    _ = ωV.constSmooth.poissonBracket (fun u ↦ ext f₁ (ι u)) (fun u ↦ ext f₂ (ι u)) v :=
        poissonBracket_balancedProductInducedForm_mk_one_zero hj hjν
          (indicator_target_comp_symm_smul (Φ := Φ.toPartialEquiv) hΦG hf₁)
          (indicator_target_comp_symm_smul (Φ := Φ.toPartialEquiv) hΦG hf₂) hv
          (hdext f₁ hd₁) (hdext f₂ hd₂) hτ
    _ = _ := (hext_slice f₁).poissonBracket_eq _ (hext_slice f₂)

omit [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] [CompleteSpace EM]
  [IM.Boundaryless] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] in
/-- **Restriction to the slice through an equivariant partial diffeomorphism is onto.** Let `Φ` be a
`G`-equivariant partial diffeomorphism from `M` into the local model `Y = G ×_K (𝔪* × V)` with
invariant source, whose target contains `[1, 0, v]` whenever it contains a class `[g, a, v]`, and
let `S` be the set of `v` with `[1, 0, v]` in the target. Every function `h` on `V` that is smooth
and `K`-invariant on `S` is, on `S`, the restriction along `v ↦ Φ⁻¹[1, 0, v]` of a function
invariant on the source of `Φ` and smooth there, namely `x ↦ h v` for `Φ x = [g, a, v]`. -/
private theorem exists_eq_comp_symm_mk_one_zero :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    ∀ Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) →
      (∀ (g : G) (a : StrongDual ℝ 𝔪) (v : V),
        BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ Φ.target →
          BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target) →
      ∀ {h : V → ℝ}, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ h
          {v | BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈
            Φ.target} →
        (∀ (k : K) (v : V),
          BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target →
            h (k • v) = h v) →
        ∃ f : M → ℝ, (∀ g : G, ∀ x ∈ Φ.source, f (g • x) = f x) ∧
          ContMDiffOn IM 𝓘(ℝ) ∞ f Φ.source ∧
          ∀ v : V, BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈
            Φ.target → f (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
              ((0 : StrongDual ℝ 𝔪), v))) = h v := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  intro Φ hΦG hΦT h hh hhK
  set S : Set V :=
    {v | BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target}
    with hS
  have hSo : IsOpen S := Φ.open_target.preimage
    ((BalancedProduct.contMDiff_mk_rightTranslation (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
      (F := F) (1 : G)).continuous.comp (continuous_const.prodMk continuous_id))
  -- `S` is `K`-invariant, as the target of `Φ` is `G`-invariant and `[1, 0, k v] = k [1, 0, v]`.
  have hSK (k : K) {v : V} (hv : v ∈ S) : k • v ∈ S := by
    have hkv : ((0 : StrongDual ℝ 𝔪), k • v) = k • ((0 : StrongDual ℝ 𝔪), v) := by
      rw [Prod.smul_mk, smul_zero]
    rw [hS, mem_ofPred_eq, hkv, BalancedProduct.mk_toRightTranslation_one_smul]
    exact (Φ.toPartialEquiv.symm_map_of_intertwines (hΦG k) hv).1
  -- Extended by `0` off `S`, `h` is `K`-invariant on all of `V`, and its extension
  -- `[g, a, v] ↦ h v` is smooth on the classes with `v ∈ S`, which contain the target of `Φ`.
  have hK' (k : K) (z : StrongDual ℝ 𝔪 × V) :
      (S.indicator h ∘ Prod.snd) (k • z) = (S.indicator h ∘ Prod.snd) z := by
    rw [comp_apply, comp_apply, Prod.smul_snd]
    by_cases hz : z.2 ∈ S
    · rw [indicator_of_mem (hSK k hz), indicator_of_mem hz, hhK k _ hz]
    · rw [indicator_of_notMem hz,
        indicator_of_notMem fun h' ↦ hz (inv_smul_smul k z.2 ▸ hSK k⁻¹ h')]
  have hH := BalancedProduct.contMDiffOn_orbitRelQuotientLift_comp_orbitProj (I := I)
    (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F) le_rfl (isOpen_univ.prod hSo)
    ((hh.congr fun v hv ↦ indicator_of_mem hv h).comp contDiff_snd.contMDiff.contMDiffOn
      fun z hz ↦ hz.2) hK'
  refine ⟨(MulAction.orbitRelQuotientLift (S.indicator h ∘ Prod.snd) hK' ∘
    BalancedProduct.orbitProj) ∘ Φ, fun g x hx ↦ ?_, hH.comp Φ.contMDiffOn fun x hx ↦ ?_,
    fun v hv ↦ ?_⟩
  · simp only [comp_apply, (hΦG g x hx).2, BalancedProduct.orbitProj_smul]
  · obtain ⟨g, ⟨a, v⟩, hy⟩ : ∃ (g : G) (z : StrongDual ℝ 𝔪 × V),
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) z :=
      BalancedProduct.induction_on_toRightTranslation (Φ x) fun g z ↦ ⟨g, z, rfl⟩
    have hy' : BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ Φ.target := by
      rw [← hy]
      exact Φ.map_source hx
    exact ⟨g, (a, v), ⟨mem_univ a, hΦT g a v hy'⟩, hy⟩
  · have hΦv : Φ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
        ((0 : StrongDual ℝ 𝔪), v))) =
        BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) :=
      Φ.right_inv hv
    simp only [comp_apply]
    rw [hΦv, BalancedProduct.orbitProj_mk, MulAction.orbitRelQuotientLift_mk, comp_apply]
    exact indicator_of_mem (s := S) hv h

include hf hfK hσK hμ in
/-- **The local charts of a singular reduced space are Poisson** (Bates–Lerman, Theorem 15).
Under the hypotheses of the Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let the
momentum value `ν = μ(p)` be fixed by the coadjoint action of `G`. Then there are a homeomorphism
`χ` from an open subset of the reduced space `μ⁻¹(ν) / G` onto an open subset of the reduced space
`μ_V⁻¹(0) / K` of the symplectic slice, a `G`-invariant open neighbourhood `U` of `p`, a
`K`-invariant open neighbourhood `S` of `0` in `V` and a smooth `K`-equivariant map `ψ : S → U`
with `ψ 0 = p`, where `σ` is nondegenerate on `U`, such that:
* the orbit of a point `x` of the level lies in the source of `χ` exactly when `x ∈ U`, and `χ`
  sends the orbit of `ψ v` to `K · v` for `v ∈ S ∩ μ_V⁻¹(0)`;
* two functions invariant on `U` agree on `U ∩ μ⁻¹(ν)` exactly when their restrictions along `ψ`
  agree on `S ∩ μ_V⁻¹(0)`;
* every function `K`-invariant and smooth on `S` is the restriction along `ψ` of a function
  invariant on `U` and smooth there;
* for functions `f₁`, `f₂` invariant on `U` and differentiable at `ψ v`, where `v ∈ S` has
  `μ_V(v) = 0`, `{f₁, f₂}_σ (ψ v) = {f₁ ∘ ψ, f₂ ∘ ψ}_(ω_V) (v)`;
* whenever `χ` sends `G · x` to `K · v`, the stabilizer `G_x` is conjugate in `G` to `K_v`.
So restriction along `ψ` induces an isomorphism from the algebra of invariant smooth functions on
`U` modulo those vanishing on the level onto the algebra of `K`-invariant smooth functions on `S`
modulo those vanishing on `μ_V⁻¹(0)` which preserves the Poisson brackets, and `χ` is the map of
reduced spaces it induces. -/
theorem exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_poissonBracket
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (e : ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v)))) :
    ∃ (χ : OpenPartialHomeomorph
        (orbitRel.Quotient G (hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)))
        (orbitRel.Quotient K ((ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
          fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
          ).orbitPreimageSubMulAction 0)))
      (U : Set M) (S : Set V) (ψ : V → M),
      IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      (∀ x ∈ U, (σ.bilinFormAt x).Nondegenerate) ∧
      IsOpen S ∧ (0 : V) ∈ S ∧ ψ 0 = p ∧ ContMDiffOn 𝓘(ℝ, V) IM ∞ ψ S ∧ MapsTo ψ S U ∧
      (∀ k : K, ∀ v ∈ S, k • v ∈ S ∧ ψ (k • v) = (k : G) • ψ v) ∧
      (∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source ↔ x ∈ U) ∧
      (∀ (v : V) (hv : v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
          fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
          ).orbitPreimageSubMulAction 0),
        v ∈ S → ∀ hx : ψ v ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ),
          χ (Quotient.mk _ ⟨ψ v, hx⟩) = Quotient.mk _ ⟨v, hv⟩) ∧
      (∀ f₁ f₂ : M → ℝ, (∀ g : G, ∀ x ∈ U, f₁ (g • x) = f₁ x) →
        (∀ g : G, ∀ x ∈ U, f₂ (g • x) = f₂ x) →
        (EqOn f₁ f₂ (U ∩ {x | μ x = (ν : E →ₗ[ℝ] ℝ)}) ↔
          EqOn (f₁ ∘ ψ) (f₂ ∘ ψ) (S ∩ SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV ⁻¹' {0}))) ∧
      (∀ h : V → ℝ, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ h S → (∀ k : K, ∀ v ∈ S, h (k • v) = h v) →
        ∃ f : M → ℝ, (∀ g : G, ∀ x ∈ U, f (g • x) = f x) ∧ ContMDiffOn IM 𝓘(ℝ) ∞ f U ∧
          EqOn (f ∘ ψ) h S) ∧
      (∀ f₁ f₂ : M → ℝ, (∀ g : G, ∀ x ∈ U, f₁ (g • x) = f₁ x) →
        (∀ g : G, ∀ x ∈ U, f₂ (g • x) = f₂ x) → ∀ v ∈ S,
        SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 →
        MDifferentiableAt IM 𝓘(ℝ) f₁ (ψ v) → MDifferentiableAt IM 𝓘(ℝ) f₂ (ψ v) →
        σ.poissonBracket f₁ f₂ (ψ v) = ωV.constSmooth.poissonBracket (f₁ ∘ ψ) (f₂ ∘ ψ) v) ∧
      ∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)) (v : V)
        (hv : v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
          fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
          ).orbitPreimageSubMulAction 0),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source → χ (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨v, hv⟩ →
          ∃ g : G, stabilizer G x =
            ((stabilizer K v).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  obtain ⟨Φ, χ, hp, hΦp, hΦG, hΦσ, hΦμ, hΦnd, hΦT, hχs, hχv, hχ⟩ :=
    exists_partialDiffeomorph_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction
      (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hν hK hj hP𝔮 hC hjν e he
      he𝔪 he𝔮 heK
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  -- The slice map `ψ = Φ⁻¹ ∘ ι`, with `ι v = [1, 0, v]`, on `S = ι⁻¹ (target of Φ)`.
  set ι : V → BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) :=
    fun u ↦ BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u) with hι
  have hιc : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
      ∞ ι :=
    (BalancedProduct.contMDiff_mk_rightTranslation (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V))
      (F := F) (1 : G)).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hιK (k : K) (v : V) : ι (k • v) = (k : G) • ι v := by
    rw [hι, ← BalancedProduct.mk_toRightTranslation_one_smul, Prod.smul_mk, smul_zero]
  have hι0 : ι 0 = Φ p := by rw [hΦp, hι, Prod.zero_eq_mk]
  -- Near `p`, the normal form carries the level `μ = ν` onto `G ×_K ({0} × μ_V⁻¹(0))`.
  have hlev (x : M) (hx : x ∈ Φ.source) : x ∈ {x | μ x = (ν : E →ₗ[ℝ] ℝ)} ↔
      ∃ g : G, ∃ v ∈ SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV ⁻¹' {0},
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v) := by
    rw [mem_ofPred_eq, ← hΦμ x hx,
      balancedProductInducedMomentMap_eq_iff hμ hω (fun m ↦ ⟨j m, hj m⟩) hν]
    simp only [mem_preimage, mem_singleton_iff]
  refine ⟨χ, Φ.source, ι ⁻¹' Φ.target, Φ.symm ∘ ι, Φ.open_source, hp,
    fun g x hx ↦ (hΦG g x hx).1, hΦnd, Φ.open_target.preimage hιc.continuous, ?_, ?_, ?_,
    fun v hv ↦ Φ.map_target hv, fun k v hv ↦ ?_, hχs, hχv, fun f₁ f₂ hf₁ hf₂ ↦
      eqOn_source_inter_iff_eqOn_symm_mk_one_zero (Φ := Φ.toPartialEquiv) hΦG hlev hf₁ hf₂,
    fun h hh hhK ↦ ?_, fun f₁ f₂ hf₁ hf₂ v hv hv0 hd₁ hd₂ ↦
      poissonBracket_symm_mk_one_zero hf hfK hσK hμ hj hjν Φ hΦG hΦσ hf₁ hf₂ hv hv0 hd₁ hd₂
        (hΦnd _ (Φ.map_target hv)), hχ⟩
  · rw [mem_preimage, hι0]
    exact Φ.map_source hp
  · rw [comp_apply, hι0]
    exact Φ.left_inv hp
  · exact Φ.symm.contMDiffOn.comp hιc.contMDiffOn fun v hv ↦ hv
  · obtain ⟨hkv, hsymm⟩ := Φ.toPartialEquiv.symm_map_of_intertwines (hΦG k) hv
    rw [mem_preimage, comp_apply, comp_apply, hιK]
    exact ⟨hkv, hsymm⟩
  · obtain ⟨f, hfG, hfs, hfh⟩ := exists_eq_comp_symm_mk_one_zero Φ hΦG hΦT hh
      fun k v hv ↦ hhK k v hv
    exact ⟨f, hfG, hfs, fun v hv ↦ hfh v hv⟩

end Manifold

end TauCeti.CotangentBundle
