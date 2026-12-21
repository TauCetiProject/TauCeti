/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Poisson
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Topology.Algebra.GroupAction.OpenPartialHomeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Flat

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
* **Restriction is onto.** Every `K`-invariant `C^m` function `h` on the slice is the restriction
  along `s` of a `G`-invariant function on `M` which is `C^m` on the source of `Φ`
  (`TauCeti.CotangentBundle.exists_contMDiffOn_apply_symm_mk_one_zero_eq`).

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `poissonBracket_symm_mk_one_zero`: restriction to the slice along a symplectic normal form takes
  the Poisson bracket of `σ` to that of `ω_V` on the zero level of `μ_V`.
* `eqOn_source_inter_preimage_iff`: invariant functions agree on the level of `μ` near the orbit
  exactly when their restrictions to the slice agree on `μ_V⁻¹(0)`.
* `exists_contMDiffOn_apply_symm_mk_one_zero_eq`: invariant smooth functions on the slice are
  restrictions of invariant functions smooth near the orbit.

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

include hΦG in
/-- The extension by zero of `H ∘ Φ⁻¹` is invariant when `H` is. -/
private theorem targetExtension_smul {H : X → ℝ} (hH : ∀ (g : G) x, H (g • x) = H x) (g : G)
    (y : Y) : targetExtension (Φ := Φ) H (g • y) = targetExtension (Φ := Φ) H y := by
  classical
  by_cases hy : y ∈ Φ.target
  · simp only [targetExtension, Set.piecewise_eq_of_mem _ _ _ hy,
      Set.piecewise_eq_of_mem _ _ _ (PartialEquiv.smul_mem_target hΦG g hy), comp_apply,
      PartialEquiv.symm_smul hΦG g hy, hH]
  · have hgy : g • y ∉ Φ.target := fun hgy ↦ hy <| by
      simpa using PartialEquiv.smul_mem_target hΦG g⁻¹ hgy
    simp only [targetExtension, Set.piecewise_eq_of_notMem _ _ _ hy,
      Set.piecewise_eq_of_notMem _ _ _ hgy, Pi.zero_apply]

end Extension

/-! ### Brackets along a symplectic partial diffeomorphism -/

section Symplectic

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {σ : SmoothTwoForm IM M} {τ : SmoothTwoForm IN N} {Φ : PartialDiffeomorph IM IN M N ∞}

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN]
  [IsManifold IN ∞ N] in
/-- The extension by zero of `f ∘ Φ⁻¹` is `f ∘ Φ⁻¹` near every point of the target of `Φ`. -/
private theorem targetExtension_eventuallyEq {y : N} (hy : y ∈ Φ.target) (f : M → ℝ) :
    targetExtension (Φ := Φ.toPartialEquiv) f =ᶠ[𝓝 y] f ∘ Φ.symm :=
  Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hy) fun y' hy' ↦ by
    simp [targetExtension, Set.piecewise, show y' ∈ Φ.toPartialEquiv.target from hy']

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ EN]
  [IsManifold IN ∞ N] in
/-- The extension by zero of `f ∘ Φ⁻¹` is differentiable at `Φ x` when `f` is differentiable at a
point `x` of the source of `Φ`. -/
private theorem mdifferentiableAt_targetExtension {x : M} (hx : x ∈ Φ.source) {f : M → ℝ}
    (hf : MDifferentiableAt IM 𝓘(ℝ) f x) :
    MDifferentiableAt IN 𝓘(ℝ) (targetExtension (Φ := Φ.toPartialEquiv) f) (Φ x) :=
  (targetExtension_eventuallyEq (Φ.map_source hx) f).mdifferentiableAt_iff.2
    (((Φ.left_inv hx).symm ▸ hf : MDifferentiableAt IM 𝓘(ℝ) f (Φ.symm (Φ x))).comp _
      (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source hx)))

variable (hΦσ : ∀ x ∈ Φ.source, ∀ a b : TangentSpace IM x,
  τ.eval₂ (Φ x) (mfderiv IM IN Φ x a) (mfderiv IM IN Φ x b) = σ.eval₂ x a b)
include hΦσ

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- A partial diffeomorphism pulling `τ` back to `σ` carries the points where `σ` is
nondegenerate to points where `τ` is nondegenerate. -/
private theorem nondegenerate_bilinFormAt_apply {x : M} (hx : x ∈ Φ.source)
    (hnd : (σ.bilinFormAt x).Nondegenerate) : (τ.bilinFormAt (Φ x)).Nondegenerate := by
  obtain ⟨e, he⟩ := (Φ.isLocalDiffeomorphAt _ _ _ hx).isInvertible_mfderiv (by simp)
  refine (SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_eq e.toLinearEquiv
    fun a b ↦ ?_).1 hnd
  rw [SmoothForm.bilinFormAt_apply, ← hΦσ x hx, ← he]
  -- The underlying map of `e` is the differential of `Φ`.
  rfl

/-- **Brackets along a symplectic partial diffeomorphism.** If `Φ` pulls `τ` back to `σ`, `σ` is
nondegenerate at a point `x` of the source of `Φ` and `f₁`, `f₂` are differentiable at `x`, then the
Poisson bracket of `f₁` and `f₂` for `σ` at `x` is the Poisson bracket for `τ` at `Φ x` of the
extensions by zero of `f₁ ∘ Φ⁻¹` and `f₂ ∘ Φ⁻¹`. -/
private theorem poissonBracket_eq_poissonBracket_targetExtension {x : M} (hx : x ∈ Φ.source)
    (hnd : (σ.bilinFormAt x).Nondegenerate) {f₁ f₂ : M → ℝ}
    (hf₁ : MDifferentiableAt IM 𝓘(ℝ) f₁ x) (hf₂ : MDifferentiableAt IM 𝓘(ℝ) f₂ x) :
    σ.poissonBracket f₁ f₂ x = τ.poissonBracket (targetExtension (Φ := Φ.toPartialEquiv) f₁)
      (targetExtension (Φ := Φ.toPartialEquiv) f₂) (Φ x) := by
  obtain ⟨e, he⟩ := (Φ.isLocalDiffeomorphAt _ _ _ hx).isInvertible_mfderiv (by simp)
  -- The extension of `f ∘ Φ⁻¹` pulls back to `f` near `x`, so `d(f ∘ Φ⁻¹)_{Φ x} ∘ dΦ_x = df_x`.
  have hfg {f : M → ℝ} (hf : MDifferentiableAt IM 𝓘(ℝ) f x) (u : TangentSpace IM x) :
      mvfderiv IN (targetExtension (Φ := Φ.toPartialEquiv) f) (Φ x) (mfderiv IM IN Φ x u) =
        mvfderiv IM f x u := by
    have hΦf : targetExtension (Φ := Φ.toPartialEquiv) f ∘ Φ =ᶠ[𝓝 x] f :=
      Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) fun x' hx' ↦ by
        have : Φ x' ∈ Φ.toPartialEquiv.target := Φ.map_source hx'
        simp [targetExtension, this, Φ.left_inv hx']
    rw [← mvfderiv_comp_apply x (mdifferentiableAt_targetExtension hx hf)
      (Φ.mdifferentiableAt (by simp) hx), hΦf.mvfderiv_eq]
  rw [SmoothTwoForm.poissonBracket_eq_mvfderiv, SmoothTwoForm.poissonBracket_eq_mvfderiv,
    ← SmoothTwoForm.map_hamiltonianVectorField_of_eval₂_of_isInvertible
      (SmoothTwoForm.isInvertible_flat_iff.2 hnd)
      (SmoothTwoForm.isInvertible_flat_iff.2 (nondegenerate_bilinFormAt_apply hΦσ hx hnd))
      (by rw [← he]; exact ⟨e.symm _, e.apply_symm_apply _⟩) (hΦσ x hx) (hfg hf₂), hfg hf₁]

end Symplectic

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
model `Y = G ×_K (𝔪* × V)` which pulls the induced form `τ` of `Y` back to `σ`, as the local normal
form of a Hamiltonian action provides, and let `j` be a section of `P` with image in `𝔤_ν`. Let `v`
lie on the zero level of the moment map `μ_V` of the slice, with `[1, 0, v]` in the target of `Φ`,
and put `s u = Φ⁻¹ [1, 0, u]`. If `σ` is nondegenerate at `s v` and the `G`-invariant functions `H₁`
and `H₂` are differentiable there, then the Poisson bracket of `H₁` and `H₂` for `σ` at `s v` is
the Poisson bracket for `ω_V` at `v` of `H₁ ∘ s` and `H₂ ∘ s`. -/
theorem poissonBracket_symm_mk_one_zero :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ∀ (Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞),
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) →
      (∀ x ∈ Φ.source, ∀ a b : TangentSpace IM x,
        (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ (Φ x)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x a)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x b) =
          σ.eval₂ x a b) →
      ∀ {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G}, (∀ m, P (j m) = m) →
      (∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0) →
      ∀ {H₁ H₂ : M → ℝ}, (∀ (g : G) x, H₁ (g • x) = H₁ x) → (∀ (g : G) x, H₂ (g • x) = H₂ x) →
      ∀ {v : V}, SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 →
      BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target →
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
  intro Φ hΦG hΦσ j hj hjν H₁ H₂ hH₁ hH₂ v hv hvT hnd hd₁ hd₂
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
      y).Nondegenerate := hxy ▸ nondegenerate_bilinFormAt_apply hΦσ hx hnd
  have h₂ := poissonBracket_balancedProductInducedForm_mk_one_zero (hf := hf) hj hjν
    (targetExtension_smul hΦG' hH₁) (targetExtension_smul hΦG' hH₂) hv (hd hd₁) (hd hd₂) hnd'
  -- Near `v`, the restrictions of the extensions to the slice are `H ∘ s`.
  have hι : Continuous fun u : V ↦
      BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u) :=
    (BalancedProduct.contMDiff_mk_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V) (I := I)
      (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F) 1).continuous.comp
        (continuous_const.prodMk continuous_id)
  have hι' (H : M → ℝ) : (fun u ↦ targetExtension (Φ := Φ.toPartialEquiv) H
      (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u))) =ᶠ[𝓝 v]
      fun u ↦ H (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
        ((0 : StrongDual ℝ 𝔪), u))) :=
    (targetExtension_eventuallyEq hvT H).comp_tendsto hι.continuousAt
  rw [poissonBracket_eq_poissonBracket_targetExtension hΦσ hx hnd hd₁ hd₂, hxy, h₂,
    SmoothTwoForm.poissonBracket_def, SmoothTwoForm.poissonBracket_def,
    (hι' H₁).hamiltonianVectorField_eq, (hι' H₂).hamiltonianVectorField_eq]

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
    have hvT := PartialEquiv.smul_mem_target hΦG g⁻¹ (Φ.map_source hx)
    have hsymm := PartialEquiv.symm_smul hΦG g⁻¹ (Φ.map_source hx)
    rw [hgx] at hvT hsymm
    have := h ⟨hvT, hv⟩
    simp only [hsymm, Φ.left_inv hx, hH₁, hH₂] at this
    exact this

/-! ### Restriction is onto -/

omit [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] in
/-- **Invariant smooth functions on the slice are restrictions of invariant functions on `M`.**
Let `Φ` be a `G`-equivariant partial diffeomorphism from a `G`-invariant open subset of `M` into the
local model, and put `s v = Φ⁻¹ [1, 0, v]`. For `m ≤ ∞`, every `K`-invariant `C^m` function `h` on
the slice is `H ∘ s` on the points `v` with `[1, 0, v]` in the target of `Φ`, for a `G`-invariant
function `H` on `M` which is `C^m` on the source of `Φ`. -/
theorem exists_contMDiffOn_apply_symm_mk_one_zero_eq :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    ∀ (Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞),
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) →
      ∀ {m : ℕ∞ω}, m ≤ ∞ → ∀ {h : V → ℝ}, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) m h →
      (∀ (k : K) v, h (k • v) = h v) →
      ∃ H : M → ℝ, (∀ (g : G) x, H (g • x) = H x) ∧ ContMDiffOn IM 𝓘(ℝ) m H Φ.source ∧
        ∀ v, BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target →
          H (Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v))) =
            h v := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  classical
  intro Φ hΦG m hm h hh hK
  -- The `G`-invariant extension `[g, a, v] ↦ h v` of `h` to the model is `C^m`.
  have hK' (k : K) (z : StrongDual ℝ 𝔪 × V) : (h ∘ Prod.snd) (k • z) = (h ∘ Prod.snd) z :=
    hK k z.2
  set h' := MulAction.orbitRelQuotientLift (h ∘ Prod.snd) hK' ∘
    BalancedProduct.orbitProj (G := K) (E := K.RightTranslation)
  have hh' : ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) 𝓘(ℝ) m h' :=
    BalancedProduct.contMDiff_orbitRelQuotientLift_comp_orbitProj (I := I)
      (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F) hm (hh.comp contDiff_snd.contMDiff) hK'
  have hh'G (g : G) (y : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) :
      h' (g • y) = h' y := by
    simp only [h', comp_apply, BalancedProduct.orbitProj_smul]
  -- Its pullback along `Φ`, extended by zero off the invariant source of `Φ`.
  have hΦG' : ∀ g : G, ∀ y ∈ Φ.toPartialEquiv.symm.source, g • y ∈ Φ.toPartialEquiv.symm.source ∧
      Φ.toPartialEquiv.symm (g • y) = g • Φ.toPartialEquiv.symm y :=
    fun g _ hy ↦ ⟨PartialEquiv.smul_mem_target (Φ := Φ.toPartialEquiv) hΦG g hy,
      PartialEquiv.symm_smul (Φ := Φ.toPartialEquiv) hΦG g hy⟩
  refine ⟨targetExtension (Φ := Φ.toPartialEquiv.symm) h', targetExtension_smul hΦG' hh'G,
    (hh'.comp_contMDiffOn (Φ.contMDiffOn.of_le hm)).congr fun x hx ↦ ?_, fun v hvT ↦ ?_⟩
  · simp [targetExtension, Set.piecewise, hx]
  · simp [targetExtension, Set.piecewise, Φ.map_target hvT, Φ.right_inv hvT, h']

end TauCeti.CotangentBundle
