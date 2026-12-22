/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Poisson
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PartialDiffeomorph
import TauCeti.Logic.Equiv.PartialEquiv

/-!
# The Poisson algebra of a singular reduced space near an orbit

Let a Lie group `G` act on a manifold `M` with a closed two-form `σ` and a coadjoint-equivariant
moment map `μ`, and let `Y = G ×_K (𝔪* × V)` be the Marle–Guillemin–Sternberg local model of the
action near the orbit of a point `p` with stabilizer `K`, symplectic slice `V` and moment value
`ν = μ(p)`, with its induced form `τ` (`TauCeti.CotangentBundle.balancedProductInducedForm`). The
local normal form
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`) gives a
`G`-equivariant partial diffeomorphism `Φ` from a `G`-invariant neighbourhood of `p` onto an
open subset of `Y` which pulls `τ` back to `σ` and carries `μ` to the moment map `μ_Y` of the model.
Following Arms, Cushman and Gotay, the smooth functions on the singular reduced space `μ⁻¹(ν) / G`
are the `G`-invariant smooth functions on `M` modulo those vanishing on the level, with the Poisson
bracket of `σ` (`TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`).

This file transports the local-model statements of
`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Poisson` to `M` along any such `Φ`, along the
map `s v = Φ⁻¹ [1, 0, v]` from the part of the slice whose image `[1, 0, v]` lies in the target of
`Φ`. Near the orbit of `p` they say that restriction along `s` identifies the Poisson algebra of the
singular reduced space with that of the reduced space `μ_V⁻¹(0) / K` of the slice, as in Bates and
Lerman's Theorem 15; the identification of the two quotient Lie algebras is not assembled here.

* **Brackets.** For `G`-invariant `H₁`, `H₂` differentiable at `s v`, with `μ_V(v) = 0` and `σ`
  nondegenerate at `s v`, the Poisson bracket of `σ` at `s v` is the Poisson bracket for `ω_V` at
  `v` of the restrictions `H₁ ∘ s` and `H₂ ∘ s`
  (`TauCeti.CotangentBundle.poissonBracket_symm_mk_one_zero`). The right-hand side involves only the
  slice, so restriction along `s` is compatible with the Poisson brackets.
* **Vanishing ideals.** At a value `ν` fixed by the coadjoint action, two `G`-invariant functions
  agree on the part of the level `μ⁻¹(ν)` in the source of `Φ` exactly when their restrictions along
  `s` agree on the part of `μ_V⁻¹(0)` where `s` is defined
  (`TauCeti.CotangentBundle.eqOn_source_inter_preimage_iff`).
* **Restriction is onto.** Every function `h` which is `K`-invariant and `C^m` on a subset `W` of
  the slice, containing `v` for every class `[g, a, v]` in the target of `Φ`, is the restriction
  along `s` of a `G`-invariant function on `M` which is `C^m` on the source of `Φ`
  (`TauCeti.CotangentBundle.exists_contMDiffOn_apply_symm_mk_one_zero_eq`). For `W` the whole slice
  this asks nothing of `Φ`.

**The Poisson charts.** The chart `χ` of `μ⁻¹(ν) / G` at `G · p` with values in `μ_V⁻¹(0) / K`
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`)
is induced by a normal form `Φ` restricted so that `σ` is nondegenerate on its source `U`, and so
that its target contains `[1, 0, v]` whenever it contains `[g, a, v]`
(`exists_partialDiffeomorph_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`,
in the namespace `TauCeti.CotangentBundle`). For this `Φ` the three statements above need no
further hypotheses: `σ` is nondegenerate at every `s v`, and `W` can be the set `S` of `v` with
`[1, 0, v]` in the target, so every function smooth and `K`-invariant on `S` is a restriction
(`exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_poissonBracket`, in the
namespace `TauCeti.CotangentBundle`).

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `poissonBracket_symm_mk_one_zero`: restriction to the slice along a symplectic normal form takes
  the Poisson bracket of `σ` to that of `ω_V` on the zero level of `μ_V`.
* `eqOn_source_inter_preimage_iff`: invariant functions agree on the level of `μ` near the orbit
  exactly when their restrictions to the slice agree on `μ_V⁻¹(0)`.
* `exists_contMDiffOn_apply_symm_mk_one_zero_eq`: invariant smooth functions on the slice are
  restrictions of invariant functions smooth near the orbit.
* `exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_poissonBracket`: the
  chart of the reduced space near `G · p`, with the three statements for its slice map.

## Implementation notes

The target of `Φ` is `G`-invariant, so extending `H ∘ Φ⁻¹` by zero from it gives a `G`-invariant
function on all of `Y`, to which the local-model statements apply; near the target it is
`H ∘ Φ⁻¹`, and only germs enter the statements.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, Theorem 15 and its proof; pp. 14–15 of arXiv dg-ga/9407003v1.
* J. M. Arms, R. H. Cushman, M. J. Gotay, *A universal reduction procedure for Hamiltonian group
  actions*, in *The Geometry of Hamiltonian Systems*, MSRI Publ. 22, Springer, 1991, 33–51.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Invariant functions along an equivariant partial equivalence -/

section Extension

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] {Φ : PartialEquiv X Y}
  (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)

open Classical in
/-- The extension by zero of `H ∘ Φ⁻¹` from the target of `Φ` to all of `Y`. -/
private def targetExtension (H : X → ℝ) : Y → ℝ :=
  Φ.target.piecewise (H ∘ Φ.symm) 0

/-- On the target of `Φ`, the extension by zero of `H ∘ Φ⁻¹` is `H ∘ Φ⁻¹`. -/
private theorem targetExtension_of_mem (H : X → ℝ) {y : Y} (hy : y ∈ Φ.target) :
    targetExtension (Φ := Φ) H y = H (Φ.symm y) := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hy

include hΦG in
/-- The extension by zero of `H ∘ Φ⁻¹` is invariant when `H` is. -/
private theorem targetExtension_smul {H : X → ℝ} (hH : ∀ (g : G) x, H (g • x) = H x) (g : G)
    (y : Y) : targetExtension (Φ := Φ) H (g • y) = targetExtension (Φ := Φ) H y := by
  classical
  by_cases hy : y ∈ Φ.target
  · obtain ⟨hgy, hsymm⟩ := Φ.symm_map_of_intertwines (f := (g • ·)) (A := (g • ·)) (hΦG g) hy
    rw [targetExtension_of_mem H hy, targetExtension_of_mem H hgy, hsymm, hH]
  · have hgy : g • y ∉ Φ.target := fun hgy ↦ hy <| by
      simpa using (Φ.symm_map_of_intertwines (f := (g⁻¹ • ·)) (A := (g⁻¹ • ·)) (hΦG g⁻¹) hgy).1
    simp only [targetExtension, Set.piecewise_eq_of_notMem _ _ _ hy,
      Set.piecewise_eq_of_notMem _ _ _ hgy, Pi.zero_apply]

end Extension

/-! ### The slice coordinates of a set of classes -/

section SliceCoordinates

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} {A V : Type*}
  [TopologicalSpace A] [TopologicalSpace V] [MulAction K A] [MulAction K V]
  {O : Set (BalancedProduct K K.RightTranslation (A × V))}

/-- The `v` with some class `[g, a, v]` in an open set of `G ×_K (A × V)` form an open set. -/
private theorem isOpen_setOf_exists_mk_mem (hO : IsOpen O) :
    IsOpen {v : V | ∃ (g : G) (a : A),
      BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ O} := by
  simp only [ofPred_exists]
  exact isOpen_iUnion fun g ↦ isOpen_iUnion fun a ↦ hO.preimage
    (BalancedProduct.continuous_mk.comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id)))

omit [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace V] in
/-- The `v` with some class `[g, a, v]` in a set of `G ×_K (A × V)` form a `K`-invariant set:
`[g, a, v] = [g k⁻¹, k a, k v]`. -/
private theorem smul_mem_setOf_exists_mk_mem (k : K) {v : V}
    (hv : v ∈ {v : V | ∃ (g : G) (a : A),
      BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ O}) :
    k • v ∈ {v : V | ∃ (g : G) (a : A),
      BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ O} := by
  obtain ⟨g, a, hv⟩ := hv
  refine ⟨g * (k : G)⁻¹, k • a, ?_⟩
  rwa [← Prod.smul_mk, ← BalancedProduct.mk_toRightTranslation_mul, inv_mul_cancel_right]

end SliceCoordinates

/-! ### Extensions along a partial diffeomorphism -/

section Differentiable

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {Φ : PartialDiffeomorph IM IN M N ∞}

/-- The extension by zero of `f ∘ Φ⁻¹` is `f ∘ Φ⁻¹` near every point of the target of `Φ`. -/
private theorem targetExtension_eventuallyEq {y : N} (hy : y ∈ Φ.target) (f : M → ℝ) :
    targetExtension (Φ := Φ.toPartialEquiv) f =ᶠ[𝓝 y] f ∘ Φ.symm :=
  Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hy) fun _ hy' ↦ targetExtension_of_mem f hy'

/-- The extension by zero of `f ∘ Φ⁻¹` is differentiable at `Φ x` when `f` is differentiable at a
point `x` of the source of `Φ`. -/
private theorem mdifferentiableAt_targetExtension {x : M} (hx : x ∈ Φ.source) {f : M → ℝ}
    (hf : MDifferentiableAt IM 𝓘(ℝ) f x) :
    MDifferentiableAt IN 𝓘(ℝ) (targetExtension (Φ := Φ.toPartialEquiv) f) (Φ x) :=
  (targetExtension_eventuallyEq (Φ.map_source hx) f).mdifferentiableAt_iff.2
    (Φ.mdifferentiableAt_comp_symm (by simp) hx hf)

end Differentiable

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
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  {σ : SmoothTwoForm IM M}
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

/-! ### Brackets -/

/-- **Restriction to the slice along a symplectic normal form is Poisson** (Bates–Lerman). Let `Φ`
be a `G`-equivariant partial diffeomorphism from a `G`-invariant open subset of `M` into the local
model `Y = G ×_K (𝔪* × V)`, and let `j` be a section of `P` with image in `𝔤_ν`. Let `v` lie on the
zero level of the moment map `μ_V` of the slice, with `[1, 0, v]` in the target of `Φ`, and put
`s u = Φ⁻¹ [1, 0, u]`. If `Φ` pulls the induced form `τ` of `Y` back to `σ` at `s v`, as the local
normal form of a Hamiltonian action provides, `σ` is nondegenerate at `s v` and the `G`-invariant
functions `H₁` and `H₂` are differentiable there, then the Poisson bracket of `H₁` and `H₂` for `σ`
at `s v` is the Poisson bracket for `ω_V` at `v` of `H₁ ∘ s` and `H₂ ∘ s`. -/
theorem poissonBracket_symm_mk_one_zero :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ∀ (Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞),
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) →
      ∀ {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G}, (∀ m, P (j m) = m) →
      (∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0) →
      ∀ {H₁ H₂ : M → ℝ}, (∀ (g : G) x, H₁ (g • x) = H₁ x) → (∀ (g : G) x, H₂ (g • x) = H₂ x) →
      ∀ {v : V}, SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 →
      BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target →
      (∀ a b : TangentSpace IM
          (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))),
        (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂
          (Φ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))))
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ
            (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) a)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ
            (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) b) =
          σ.eval₂ _ a b) →
      (σ.bilinFormAt (Φ.symm
        (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)))).Nondegenerate →
      MDifferentiableAt IM 𝓘(ℝ) H₁
        (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) →
      MDifferentiableAt IM 𝓘(ℝ) H₂
        (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) →
      σ.poissonBracket H₁ H₂
          (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) =
        ωV.constSmooth.poissonBracket
          (fun u ↦ H₁ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
            ((0 : StrongDual ℝ 𝔪), u))))
          (fun u ↦ H₂ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
            ((0 : StrongDual ℝ 𝔪), u)))) v := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  intro Φ hΦG j hj hjν H₁ H₂ hH₁ hH₂ v hv hvT hΦσ hnd hd₁ hd₂
  set y := BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)
  set x := Φ.symm y
  have hx : x ∈ Φ.source := Φ.map_target hvT
  have hxy : Φ x = y := Φ.right_inv hvT
  -- Pass to the model along `Φ`, where `H ∘ Φ⁻¹` extended by zero off the invariant target of `Φ`
  -- is a `G`-invariant function, and apply the local-model statement there.
  have hΦG' : ∀ g : G, ∀ x ∈ Φ.toPartialEquiv.source,
      g • x ∈ Φ.toPartialEquiv.source ∧ Φ.toPartialEquiv (g • x) = g • Φ.toPartialEquiv x :=
    hΦG
  have hd {H : M → ℝ} (hd : MDifferentiableAt IM 𝓘(ℝ) H x) :
      MDifferentiableAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) 𝓘(ℝ)
        (targetExtension (Φ := Φ.toPartialEquiv) H) y :=
    hxy ▸ mdifferentiableAt_targetExtension hx hd
  have hnd' : ((balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).bilinFormAt
      y).Nondegenerate :=
    have hΦ := Φ.isInvertible_mfderiv (by simp) hx
    hxy ▸ (SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq
      ⟨hΦ.injective, hΦ.surjective⟩ hΦσ).1 hnd
  have h₂ := poissonBracket_balancedProductInducedForm_mk_one_zero (hf := hf) hj hjν
    (targetExtension_smul hΦG' hH₁) (targetExtension_smul hΦG' hH₂) hv (hd hd₁) (hd hd₂) hnd'
  -- Near `v`, the restrictions of the extensions to the slice are `H ∘ s`.
  have hι : Continuous fun u : V ↦
      BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u) :=
    (contMDiff_mk_one_zero (I := I) (F := F)).continuous
  have hι' (H : M → ℝ) : (fun u ↦ targetExtension (Φ := Φ.toPartialEquiv) H
      (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u))) =ᶠ[𝓝 v]
      fun u ↦ H (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
        ((0 : StrongDual ℝ 𝔪), u))) :=
    (targetExtension_eventuallyEq hvT H).comp_tendsto hι.continuousAt
  rw [SmoothTwoForm.poissonBracket_eq_poissonBracket_comp_symm (by simp) hx hΦσ H₁ H₂, hxy,
    ← (targetExtension_eventuallyEq hvT H₁).poissonBracket_eq (targetExtension_eventuallyEq hvT H₂),
    h₂, (hι' H₁).poissonBracket_eq (hι' H₂)]

/-! ### Vanishing ideals -/

omit [I.Boundaryless] [IsClosed (K : Set G)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [FiniteDimensional ℝ 𝔪] [TopologicalSpace M] in
variable (hμ) in
include hμ in
/-- **Invariant functions on the level near an orbit are functions on the zero level of the
slice.** Let `K` act on `V` by linear symplectomorphisms, let `P` be onto and let `ν` be fixed by
the coadjoint action of `G`. Let `Φ` be a `G`-equivariant partial equivalence from a `G`-invariant
subset of `M` into the local model which carries `μ` to the moment map `μ_Y` of the model, and put
`s v = Φ⁻¹ [1, 0, v]`. Then two `G`-invariant functions on `M` agree on the part of the level
`μ⁻¹(ν)` in the source of `Φ` exactly when `H₁ ∘ s` and `H₂ ∘ s` agree at the points `v` of
`μ_V⁻¹(0)` with `[1, 0, v]` in the target of `Φ`. -/
theorem eqOn_source_inter_preimage_iff
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (hP : Surjective P)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    {Φ : PartialEquiv M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V))}
    (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x)
    {β : Type*} {H₁ H₂ : M → β} (hH₁ : ∀ (g : G) x, H₁ (g • x) = H₁ x)
    (hH₂ : ∀ (g : G) x, H₂ (g • x) = H₂ x) :
    EqOn H₁ H₂ (Φ.source ∩ μ ⁻¹' {(ν : E →ₗ[ℝ] ℝ)}) ↔
      EqOn
        (fun v ↦ H₁ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
          ((0 : StrongDual ℝ 𝔪), v))))
        (fun v ↦ H₂ (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
          ((0 : StrongDual ℝ 𝔪), v))))
        ({v | BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target} ∩
          SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV ⁻¹' {0}) := by
  refine ⟨fun h v ⟨hvT, hv⟩ ↦ h ⟨Φ.map_target hvT, ?_⟩, fun h x ⟨hx, hμx⟩ ↦ ?_⟩
  · -- `s v` lies on the level, since `μ (s v) = μ_Y [1, 0, v] = ν`.
    rw [mem_preimage, ← hΦμ _ (Φ.map_target hvT), Φ.right_inv hvT]
    exact (balancedProductInducedMomentMap_eq_iff hμ hω hP hν _).2 ⟨1, v, hv, rfl⟩
  · -- `Φ x = [g, 0, v]` with `μ_V(v) = 0`, so `[1, 0, v] = g⁻¹ • Φ x` lies in the invariant target
    -- of `Φ` and `s v = g⁻¹ • x`.
    obtain ⟨g, v, hv, hxv⟩ := (balancedProductInducedMomentMap_eq_iff hμ hω hP hν (Φ x)).1
      ((hΦμ x hx).trans hμx)
    have hgx : g⁻¹ • Φ x =
        BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) := by
      rw [hxv, BalancedProduct.smul_mk_toRightTranslation, inv_mul_cancel]
    obtain ⟨hvT, hsymm⟩ := Φ.symm_map_of_intertwines (f := (g⁻¹ • ·)) (A := (g⁻¹ • ·)) (hΦG g⁻¹)
      (Φ.map_source hx)
    rw [hgx] at hvT hsymm
    have := h ⟨hvT, hv⟩
    simp only [hsymm, Φ.left_inv hx, hH₁, hH₂] at this
    exact this

/-! ### Restriction is onto -/

omit [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] in
/-- **Invariant smooth functions on the slice are restrictions of invariant functions on `M`.**
Let `Φ` be a `G`-equivariant partial diffeomorphism from a `G`-invariant open subset of `M` into the
local model, and put `s v = Φ⁻¹ [1, 0, v]`. Let `W` be a subset of the slice containing `v` for
every class `[g, a, v]` in the target of `Φ`, such as the whole slice. For `m ≤ ∞`, every function
`h` which is `K`-invariant and `C^m` on `W` is `H ∘ s` on the points `v` with `[1, 0, v]` in the
target of `Φ`, for a `G`-invariant function `H` on `M` which is `C^m` on the source of `Φ`. -/
theorem exists_contMDiffOn_apply_symm_mk_one_zero_eq :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    ∀ (Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞),
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) →
      ∀ {W : Set V}, (∀ (g : G) (a : StrongDual ℝ 𝔪) (v : V),
        BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ Φ.target → v ∈ W) →
      ∀ {m : ℕ∞ω}, m ≤ ∞ → ∀ {h : V → ℝ}, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) m h W →
      (∀ k : K, ∀ v ∈ W, h (k • v) = h v) →
      ∃ H : M → ℝ, (∀ (g : G) x, H (g • x) = H x) ∧ ContMDiffOn IM 𝓘(ℝ) m H Φ.source ∧
        ∀ v, BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target →
          H (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) =
            h v := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  classical
  intro Φ hΦG W hΦW m hm h hh hK
  -- The set `T` of the `v` with some `[g, a, v]` in the target of `Φ` is open, `K`-invariant and
  -- contained in `W`.
  set T : Set V := {v | ∃ (g : G) (a : StrongDual ℝ 𝔪),
    BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ Φ.target}
  have hTo : IsOpen T := isOpen_setOf_exists_mk_mem Φ.open_target
  have hTK (k : K) {v : V} (hv : v ∈ T) : k • v ∈ T := smul_mem_setOf_exists_mk_mem k hv
  have hTW : T ⊆ W := fun v ⟨g, a, hv⟩ ↦ hΦW g a v hv
  -- Extended by zero off `T`, `h` is `K`-invariant on all of the slice. Its `G`-invariant
  -- extension `[g, a, v] ↦ h v` to the model is `C^m` on the classes with `v ∈ T`, which contain
  -- the target of `Φ`.
  have hK' (k : K) (z : StrongDual ℝ 𝔪 × V) :
      (T.indicator h ∘ Prod.snd) (k • z) = (T.indicator h ∘ Prod.snd) z := by
    rw [comp_apply, comp_apply, Prod.smul_snd]
    by_cases hz : z.2 ∈ T
    · rw [indicator_of_mem (hTK k hz), indicator_of_mem hz, hK k _ (hTW hz)]
    · rw [indicator_of_notMem hz,
        indicator_of_notMem fun h' ↦ hz (inv_smul_smul k z.2 ▸ hTK k⁻¹ h')]
  set h' := MulAction.orbitRelQuotientLift (T.indicator h ∘ Prod.snd) hK' ∘
    BalancedProduct.orbitProj (G := K) (E := K.RightTranslation)
  have hh' := BalancedProduct.contMDiffOn_orbitRelQuotientLift_comp_orbitProj (I := I)
    (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F) hm (isOpen_univ.prod hTo)
    (((hh.mono hTW).congr fun v hv ↦ indicator_of_mem hv h).comp
      contDiff_snd.contMDiff.contMDiffOn fun z hz ↦ hz.2) hK'
  have hh'G (g : G) (y : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) :
      h' (g • y) = h' y := by
    simp only [h', comp_apply, BalancedProduct.orbitProj_smul]
  -- Its pullback along `Φ`, extended by zero off the invariant source of `Φ`.
  have hΦG' : ∀ g : G, ∀ y ∈ Φ.toPartialEquiv.symm.source, g • y ∈ Φ.toPartialEquiv.symm.source ∧
      Φ.toPartialEquiv.symm (g • y) = g • Φ.toPartialEquiv.symm y :=
    fun g _ hy ↦ Φ.toPartialEquiv.symm_map_of_intertwines (f := (g • ·)) (A := (g • ·)) (hΦG g) hy
  refine ⟨targetExtension (Φ := Φ.toPartialEquiv.symm) h', targetExtension_smul hΦG' hh'G,
    (hh'.comp (Φ.contMDiffOn.of_le hm) fun x hx ↦ ?_).congr fun x hx ↦ ?_, fun v hvT ↦ ?_⟩
  · obtain ⟨g, ⟨a, v⟩, hy⟩ : ∃ (g : G) (z : StrongDual ℝ 𝔪 × V),
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) z :=
      BalancedProduct.induction_on_toRightTranslation (Φ x) fun g z ↦ ⟨g, z, rfl⟩
    exact ⟨g, (a, v), ⟨mem_univ a, g, a, hy ▸ Φ.map_source hx⟩, hy⟩
  · rw [targetExtension_of_mem h' hx]
    simp [h']
  · rw [targetExtension_of_mem h' (Φ.map_target hvT)]
    simp [Φ.right_inv hvT, h', indicator_of_mem (show v ∈ T from ⟨1, 0, hvT⟩)]

/-! ### The Poisson charts of the reduced space near an orbit -/

section Chart

variable [CompleteSpace EM] [IM.Boundaryless] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}

omit [FiniteDimensional ℝ EM] in
variable (hf hfK hσK hμ) in
include hf hfK hσK hμ in
open _root_.MulAction in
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
* two `G`-invariant functions agree on `U ∩ μ⁻¹(ν)` exactly when their restrictions along `ψ` agree
  on `S ∩ μ_V⁻¹(0)`;
* every function `K`-invariant and smooth on `S` is the restriction along `ψ` of a `G`-invariant
  function smooth on `U`;
* for `G`-invariant functions `f₁`, `f₂` differentiable at `ψ v`, where `v ∈ S` has `μ_V(v) = 0`,
  `{f₁, f₂}_σ (ψ v) = {f₁ ∘ ψ, f₂ ∘ ψ}_(ω_V) (v)`;
* whenever `χ` sends `G · x` to `K · v`, the stabilizer `G_x` is conjugate in `G` to `K_v`.

Bates–Lerman deduce from these statements that restriction along `ψ` induces an isomorphism of
the local Poisson algebras of the two reduced spaces; that isomorphism is not constructed here. -/
theorem exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_poissonBracket
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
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
      (∀ f₁ f₂ : M → ℝ, (∀ (g : G) x, f₁ (g • x) = f₁ x) → (∀ (g : G) x, f₂ (g • x) = f₂ x) →
        (EqOn f₁ f₂ (U ∩ μ ⁻¹' {(ν : E →ₗ[ℝ] ℝ)}) ↔
          EqOn (f₁ ∘ ψ) (f₂ ∘ ψ) (S ∩ SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV ⁻¹' {0}))) ∧
      (∀ h : V → ℝ, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ h S → (∀ k : K, ∀ v ∈ S, h (k • v) = h v) →
        ∃ f : M → ℝ, (∀ (g : G) x, f (g • x) = f x) ∧ ContMDiffOn IM 𝓘(ℝ) ∞ f U ∧
          EqOn (f ∘ ψ) h S) ∧
      (∀ f₁ f₂ : M → ℝ, (∀ (g : G) x, f₁ (g • x) = f₁ x) → (∀ (g : G) x, f₂ (g • x) = f₂ x) →
        ∀ v ∈ S, SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 →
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
  -- `T_p M` is finite-dimensional, being isomorphic to `(𝔪 × 𝔪*) × (𝔮 × V)` along `e`.
  have : FiniteDimensional ℝ EM := e.finiteDimensional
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
    contMDiff_mk_one_zero (I := I) (F := F)
  have hιK (k : K) (v : V) : ι (k • v) = (k : G) • ι v := mk_one_zero_smul k v
  have hι0 : ι 0 = Φ p := by rw [hΦp, hι, Prod.zero_eq_mk]
  -- `S` is `K`-invariant and `ψ` is `K`-equivariant, as the target of `Φ` is `G`-invariant and
  -- `ι (k v) = k ι v`.
  have hSK (k : K) {v : V} (hv : v ∈ ι ⁻¹' Φ.target) :
      k • v ∈ ι ⁻¹' Φ.target ∧ (Φ.symm ∘ ι) (k • v) = (k : G) • (Φ.symm ∘ ι) v := by
    obtain ⟨hkv, hsymm⟩ := Φ.toPartialEquiv.symm_map_of_intertwines (hΦG k) hv
    rw [mem_preimage, comp_apply, comp_apply, hιK]
    exact ⟨hkv, hsymm⟩
  refine ⟨χ, Φ.source, ι ⁻¹' Φ.target, Φ.symm ∘ ι, Φ.open_source, hp,
    fun g x hx ↦ (hΦG g x hx).1, hΦnd, Φ.open_target.preimage hιc.continuous, ?_, ?_,
    Φ.symm.contMDiffOn.comp hιc.contMDiffOn fun v hv ↦ hv, fun v hv ↦ Φ.map_target hv,
    fun k v hv ↦ hSK k hv, hχs, hχv, fun f₁ f₂ hf₁ hf₂ ↦
      eqOn_source_inter_preimage_iff hμ hω (fun m ↦ ⟨j m, hj m⟩) hν (Φ := Φ.toPartialEquiv) hΦG
        hΦμ hf₁ hf₂, fun h hh hhK ↦ ?_, fun f₁ f₂ hf₁ hf₂ v hv hv0 hd₁ hd₂ ↦
      poissonBracket_symm_mk_one_zero Φ hΦG hj hjν hf₁ hf₂ hv0 hv
        (hΦσ.apply (Φ.map_target hv)) (hΦnd _ (Φ.map_target hv)) hd₁ hd₂, hχ⟩
  · rw [mem_preimage, hι0]
    exact Φ.map_source hp
  · rw [comp_apply, hι0]
    exact Φ.left_inv hp
  · obtain ⟨f, hfG, hfs, hfh⟩ := exists_contMDiffOn_apply_symm_mk_one_zero_eq Φ hΦG hΦT le_rfl
      hh hhK
    exact ⟨f, hfG, hfs, fun v hv ↦ hfh v hv⟩

end Chart

end TauCeti.CotangentBundle
