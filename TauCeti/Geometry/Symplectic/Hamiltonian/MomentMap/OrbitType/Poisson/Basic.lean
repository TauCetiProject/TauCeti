/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.CanonicalTransformation

/-!
# Poisson brackets on the orbit-type strata of a moment level

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ` and a moment
map `μ : M → 𝔤*`, and let `K` be a subgroup of `G` preserving `σ`. In the singular reduction of
Lerman and Sjamaar, a level `μ⁻¹(c)` is cut into the orbit-type pieces `μ⁻¹(c) ∩ M_K`, whose
tangent spaces are `ker dμ_x ∩ (T_x M)^K`
(`exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), and each piece is projected onto a stratum of
the singular reduced space, which carries the symplectic form descended from `σ`. The smooth
functions on the reduced space are the invariant functions on `M` modulo those vanishing on the
level, with the Poisson bracket of `M` (`TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`).
This file shows that the strata are compatible with this bracket: the bracket of two invariant
functions restricts on each stratum to the Poisson bracket of the descended form.

* **Fixed Hamiltonian vectors.** If a group `K` acts by symplectic maps and `f` is invariant under
  the stabilizer of `x`, then the Hamiltonian vector field `X_f` is fixed at `x` by the
  differential of every element of that stabilizer: `X_f(x) ∈ (T_x M)^K`
  (`TauCeti.SmoothTwoForm.hamiltonianVectorField_mem_fixedTangentSubspace`). Indeed each `k • ·`
  is a symplectomorphism through which `f` factors and which fixes `x`, and Hamiltonian vector
  fields are natural under symplectomorphisms.
* **Tangency to the pieces.** If moreover `df_x` vanishes on the generated vector fields `ξ_M(x)`,
  as for a `G`-invariant `f`, then `X_f(x)` lies in `ker dμ_x` by Noether's theorem, hence in
  `ker dμ_x ∩ (T_x M)^K`
  (`hamiltonianVectorField_mem_ker_differential_inf_fixedTangentSubspace`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`).
* **Descent to the strata.** Let `i : Z → M` have tangent images `ker dμ ∩ (T M)^K`, as the
  inclusion of an orbit-type piece of a level does, and let `p : Z → Q` and a nondegenerate form
  `η` on `Q` satisfy `p^* η = i^* σ`, as the projection onto a stratum and its reduced form do.
  Let `σ` be nondegenerate and `dp_z` surjective. If `f` is `K`-invariant, `df_{i z}` vanishes on
  every `ξ_M(i z)` and `f ∘ i = F' ∘ p`, then `X_f(i z)` lifts to `Z`, and its lift projects to the
  Hamiltonian vector field of `F'`
  (`exists_mfderiv_eq_and_mfderiv_eq_hamiltonianVectorField_of_range_eq_inf_fixedTangentSubspace`,
  in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`). If `f ∘ i = F' ∘ p` and
  `g ∘ i = G' ∘ p`, where `g` (but not necessarily `f`) is `K`-invariant with `dg_{i z}` vanishing
  on every `ξ_M(i z)`, then `{F', G'}(p z) = {f, g}(i z)`
  (`poissonBracket_eq_of_mpullback_eq_of_range_eq_inf_fixedTangentSubspace`, in the same
  namespace).

These are the analogues on the orbit-type pieces of the reduction of Hamiltonian vector fields and
Poisson brackets on a regular level
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_mfderiv_eq_and_mfderiv_eq_hamiltonianVectorField`,
`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_of_mpullback_eq`), where the tangent spaces
are the whole kernels `ker dμ`. On a piece the kernel is cut down to its `K`-fixed part, and the
`K`-invariance of the Hamiltonian is what keeps its vector field inside. No properness,
compactness or regularity of the value is needed, and the statements are pointwise.

## Main results

* `TauCeti.SmoothTwoForm.hamiltonianVectorField_mem_fixedTangentSubspace`: the Hamiltonian vector
  field of an invariant function is fixed by the stabilizer.
* `hamiltonianVectorField_mem_ker_differential_inf_fixedTangentSubspace`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: it is tangent to the orbit-type pieces of the levels of `μ`.
* `exists_mfderiv_eq_and_mfderiv_eq_hamiltonianVectorField_of_range_eq_inf_fixedTangentSubspace`,
  in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`: it descends to the Hamiltonian vector field
  of the reduced function on a stratum.
* `poissonBracket_eq_of_mpullback_eq_of_range_eq_inf_fixedTangentSubspace`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: the Poisson bracket of invariant functions restricts on a
  stratum to the bracket of the reduced form.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 and Theorem 2.1 (the reduced space is a stratified symplectic space:
  each stratum is symplectic and its inclusion is a Poisson map).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15.
-/

public section

noncomputable section

open Function MulAction
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

/-! ### Hamiltonian vector fields of invariant functions at fixed points -/

section Fixed

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {K : Type*} [Group K] [MulAction K M] [ContMDiffConstSMul I ∞ K M] {σ : SmoothTwoForm I M}

/-- **The Hamiltonian vector field of an invariant function is fixed by the stabilizer.** Let a
group `K` act smoothly on `M`, let the elements of the stabilizer of `x` act by symplectic maps of
a two-form `σ`, and let `f` be invariant under them. Then the Hamiltonian vector field of `f` at
`x` is fixed by their differentials at `x`: `X_f(x) ∈ (T_x M)^K`. No nondegeneracy of `σ` and no
differentiability of `f` is needed. -/
theorem hamiltonianVectorField_mem_fixedTangentSubspace {f : M → ℝ} {x : M}
    (hσK : ∀ k ∈ stabilizer K x, σ.IsSymplecticMap σ (k • ·))
    (hfK : ∀ k ∈ stabilizer K x, ∀ y, f (k • y) = f y) :
    σ.hamiltonianVectorField f x ∈ fixedTangentSubspace I K x := by
  refine mem_fixedTangentSubspace.2 fun k hk ↦ ?_
  -- `y ↦ k • y` is a symplectomorphism through which `f` factors, so its differential carries
  -- `X_f(x)` to `X_f(k • x)`, and `k • x = x`.
  have hφ : σ.IsSymplectomorphism σ (Diffeomorph.constSmul I ∞ k) := by
    rw [isSymplectomorphism_iff, Diffeomorph.coe_constSmul]
    exact hσK k hk
  have h := hφ.mfderiv_hamiltonianVectorField_comp (by simp) f x
  rw [Diffeomorph.coe_constSmul, show (f ∘ fun y ↦ k • y) = f from funext (hfK k hk)] at h
  rw [h]
  beta_reduce
  rw [mem_stabilizer_iff.1 hk]

end Fixed

/-! ### Orbit-type pieces of a moment level -/

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {K : Subgroup G}
  (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)

include h hσK

/-- **Hamiltonian vector fields of invariant functions are tangent to the orbit-type pieces.** Let
`μ` be a moment map for `σ`, and let a subgroup `K` of `G` preserve `σ`. If `f` is `K`-invariant
and `df_x` vanishes on every generated vector field `ξ_M(x)`, as for a `G`-invariant `f`, then the
Hamiltonian vector field of `f` lies at `x` in `ker dμ_x ∩ (T_x M)^K`. When the stabilizer of `x`
in `G` is `K`, this is the tangent space at `x` of the orbit-type piece `μ⁻¹(μ x) ∩ M_K`, under the
hypotheses of `exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq` (in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). -/
theorem hamiltonianVectorField_mem_ker_differential_inf_fixedTangentSubspace {f : M → ℝ} {x : M}
    (hfK : ∀ k ∈ K, ∀ y, f (k • y) = f y)
    (hinv : ∀ ξ, mvfderiv I' f x (InfinitesimalAction.fundamental I G I' M ξ x) = 0) :
    σ.hamiltonianVectorField f x ∈
      LinearMap.ker (h.differential x) ⊓ fixedTangentSubspace I' K x := by
  -- `K` acts on `M` through its inclusion into `G`.
  have := ContMDiffSMul.contMDiffConstSMul (n := ∞) I (I' := I') (G := G) (M := M)
  refine ⟨?_, hamiltonianVectorField_mem_fixedTangentSubspace
    (fun k _ ↦ (isSymplecticMap_iff_mpullback_eq _).2 (hσK k k.property))
    fun k _ ↦ hfK k k.property⟩
  -- Where the flat map of `σ` is invertible, `dμ_x(X_f)(ξ) = -df_x(ξ_M(x)) = 0`; elsewhere
  -- `X_f(x) = 0`.
  by_cases hx : (σ.flat x).IsInvertible
  · refine LinearMap.ext fun ξ ↦ ?_
    rw [LinearMap.zero_apply, h.differential_apply_eq_eval₂, SmoothBundleForm.eval₂_swap,
      eval₂_hamiltonianVectorField_of_isInvertible hx, hinv, neg_zero]
  · rw [hamiltonianVectorField_eq_zero_of_not_isInvertible_flat hx]
    exact zero_mem _

variable {F H₀ Z E₁ H₁ Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ F H₀} [TopologicalSpace Z] [ChartedSpace H₀ Z] [IsManifold J ∞ Z]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace Q] [ChartedSpace H₁ Q] [IsManifold I₁ ∞ Q]
  {η : SmoothTwoForm I₁ Q} {i : Z → M} {p : Z → Q}
  (hi : ContMDiff J I' ∞ i) (hp : ContMDiff J I₁ ∞ p)
  (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) {z : Z}
  (hrange : LinearMap.range (mfderiv J I' i z).toLinearMap =
    LinearMap.ker (h.differential (i z)) ⊓ fixedTangentSubspace I' K (i z))

variable [FiniteDimensional ℝ E'] (hσ : σ.IsNondegenerate)

include hσ hpi hrange

/-- **Hamiltonian vector fields descend to the strata.** Let `i : Z → M` have tangent image
`ker dμ ∩ (T M)^K` at `z`, as the inclusion of an orbit-type piece of a level of `μ` does, and let
`p^* η = i^* σ` with `η` nondegenerate, as for the projection onto a stratum and its reduced form.
Let `f ∘ i = F' ∘ p`, where `f` is `K`-invariant and `df` vanishes at `i z` on every generated
vector field `ξ_M`, as for a `G`-invariant `f`. If `dp` is surjective at `z`, then there is a
tangent vector `Y` of `Z` at `z` such that `di Y` is the Hamiltonian vector field of `f` at `i z`
and `dp Y` is the Hamiltonian vector field of `F'` at `p z`. -/
theorem exists_mfderiv_eq_and_mfderiv_eq_hamiltonianVectorField_of_range_eq_inf_fixedTangentSubspace
    (hη : η.IsNondegenerate) {f : M → ℝ} {F' : Q → ℝ} (hfF : f ∘ i = F' ∘ p)
    (hf : MDifferentiableAt I' 𝓘(ℝ) f (i z)) (hF : MDifferentiableAt I₁ 𝓘(ℝ) F' (p z))
    (hsurj : Surjective (mfderiv J I₁ p z)) (hfK : ∀ k ∈ K, ∀ y, f (k • y) = f y)
    (hinv : ∀ ξ, mvfderiv I' f (i z) (InfinitesimalAction.fundamental I G I' M ξ (i z)) = 0) :
    ∃ Y : TangentSpace J z, mfderiv J I' i z Y = σ.hamiltonianVectorField f (i z) ∧
      mfderiv J I₁ p z Y = η.hamiltonianVectorField F' (p z) := by
  obtain ⟨Y, hY⟩ : σ.hamiltonianVectorField f (i z) ∈
      LinearMap.range (mfderiv J I' i z).toLinearMap :=
    hrange ▸ h.hamiltonianVectorField_mem_ker_differential_inf_fixedTangentSubspace hσK hfK hinv
  exact ⟨Y, hY, hη.mfderiv_eq_hamiltonianVectorField_of_mpullback_eq hi hp hpi
    (hσ.isHamiltonianVectorField_hamiltonianVectorField f) hfF hf hF hsurj hY⟩

/-- **The Poisson bracket restricts to the strata.** Let `i : Z → M` have tangent image
`ker dμ ∩ (T M)^K` at `z`, as the inclusion of an orbit-type piece of a level of `μ` does, and let
`p^* η = i^* σ` with `η` nondegenerate, as for the projection onto a stratum and its reduced form.
Let `f ∘ i = F' ∘ p` and `g ∘ i = G' ∘ p`, where `g` is `K`-invariant and `dg` vanishes at `i z` on
every generated vector field `ξ_M`, as for a `G`-invariant `g`. If `dp` is surjective at `z`, then
`{F', G'}(p z) = {f, g}(i z)`: on a stratum, the reduced function of the bracket of two invariant
functions is the bracket of their reduced functions. -/
theorem poissonBracket_eq_of_mpullback_eq_of_range_eq_inf_fixedTangentSubspace
    (hη : η.IsNondegenerate) {f g : M → ℝ} {F' G' : Q → ℝ}
    (hfF : f ∘ i = F' ∘ p) (hgG : g ∘ i = G' ∘ p) (hf : MDifferentiableAt I' 𝓘(ℝ) f (i z))
    (hF : MDifferentiableAt I₁ 𝓘(ℝ) F' (p z)) (hg : MDifferentiableAt I' 𝓘(ℝ) g (i z))
    (hG : MDifferentiableAt I₁ 𝓘(ℝ) G' (p z)) (hsurj : Surjective (mfderiv J I₁ p z))
    (hgK : ∀ k ∈ K, ∀ y, g (k • y) = g y)
    (hinv : ∀ ξ, mvfderiv I' g (i z) (InfinitesimalAction.fundamental I G I' M ξ (i z)) = 0) :
    η.poissonBracket F' G' (p z) = σ.poissonBracket f g (i z) :=
  hη.poissonBracket_eq_of_mpullback_eq hi hp hpi hσ hfF hgG hf hF hg hG hsurj <| hrange ▸
    h.hamiltonianVectorField_mem_ker_differential_inf_fixedTangentSubspace hσK hgK hinv

end IsMomentMap

end SmoothTwoForm

end TauCeti
