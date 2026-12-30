/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Manifold.Morse.Bott.Family
import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Morse.Prod
import TauCeti.Geometry.Manifold.Morse.Submersion
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Morse–Bott functions on balanced products

Let a Lie group `G` act smoothly on `N`, freely and properly, and on `M`. A function `f` on `M`
invariant under `G` defines a function `F'` on the balanced product `Y = N ×_G M`, the quotient of
`N × M` by the diagonal action, by `F' [n, x] = f x`. The balanced product fibres over `B = N / G`
with fibre `M`, and `F'` is `f` on each fibre. This file shows that if `f` is Morse–Bott and its
critical set consists of fixed points of `G`, then `F'` is Morse–Bott, with critical submanifolds
the products `B × S` for the critical submanifolds `S` of `f`, of the same index
(`TauCeti.IsMorseBottFamily.exists_balancedProduct`).

For the action of a torus `G` and the free `G`-manifolds `N = (S^{2n+1})^r` the spaces `N ×_G M`
are the finite-dimensional approximations of the Borel construction of `M`, and `F'` is the function
used to study the equivariant Morse theory of `f`.

The quotients are not constructed here. They enter through surjective submersions `ρ : N → B` and
`π : N × M → Y` whose fibres are the orbits of `G`. The quotient manifolds of the quotient manifold
theorem are examples (`TauCeti.BalancedProduct.isSubmersion_quotientMk`,
`ProperSMul.isSubmersion_quotientMk`).

## Main results

The first three results need no group: `π : N × M → Y` is any submersion and `F' (π (n, x)) = f x`.

* `TauCeti.mem_criticalPoints_iff_of_forall_apply_eq`: `π (n, x)` is critical for `F'` exactly when
  `x` is critical for `f`.
* `TauCeti.manifoldMorseIndex_eq_of_forall_apply_eq`: the Morse indices of `F'` at `π (n, x)` and
  of `f` at `x` agree.
* `TauCeti.finrank_ker_criticalHessian_add_of_forall_apply_eq`: the nullities of the Hessians
  differ by `dim Y - dim M`.
* `TauCeti.exists_smoothEmbedding_prod_apply_eq`: a compact submanifold `S` of fixed points of `G`
  in `M` gives an embedding `B × S → N ×_G M`, `([n], s) ↦ [n, s]`.
* `TauCeti.IsMorseBottFamily.exists_balancedProduct`: a Morse–Bott family of `f` consisting of fixed
  points of `G` gives a Morse–Bott family of `F'` with the same indices.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society of London A 308 (1983), 523–615, § 1.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
-/

public section

open Function Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Critical points of the descended function -/

section Descended

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {K : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {π : N × M → Y} {f : M → ℝ} {F' : Y → ℝ} (hπ : IsSubmersion (IN.prod IM) K ∞ π)
  (hf : ContMDiff IM 𝓘(ℝ) ∞ f) (hF' : ContMDiff K 𝓘(ℝ) ∞ F') (hF : ∀ n x, F' (π (n, x)) = f x)

include hπ hf hF' hF

/-- **Critical points of a descended function.** Let `π : N × M → Y` be a submersion and
`F' (π (n, x)) = f x`. Then `π (n, x)` is a critical point of `F'` exactly when `x` is a critical
point of `f`. -/
theorem mem_criticalPoints_iff_of_forall_apply_eq (n : N) (x : M) :
    π (n, x) ∈ criticalPoints K F' ↔ x ∈ criticalPoints IM f := by
  have hcomp : F' ∘ π = f ∘ Prod.snd := funext fun p ↦ hF p.1 p.2
  rw [← (hπ.isSubmersionAt (n, x)).mem_criticalPoints_comp_iff (by simp)
    (hF'.mdifferentiableAt (by simp)), hcomp]
  exact (isRegularPoint_snd (n, x)).mem_criticalPoints_comp_iff mdifferentiableAt_snd
    (hf.mdifferentiableAt (by simp))

variable [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [IN.Boundaryless] [IM.Boundaryless]
  [K.Boundaryless]

/-- **Morse indices of a descended function.** Let `π : N × M → Y` be a submersion and
`F' (π (n, x)) = f x`. At a critical point `x` of `f`, the Morse index of `F'` at `π (n, x)` is that
of `f` at `x`. -/
theorem manifoldMorseIndex_eq_of_forall_apply_eq (n : N) {x : M} (hx : x ∈ criticalPoints IM f) :
    manifoldMorseIndex K F' (π (n, x)) = manifoldMorseIndex IM f x := by
  have hcomp : F' ∘ π = f ∘ Prod.snd := funext fun p ↦ hF p.1 p.2
  have hreg : IsRegularPoint (IN.prod IM) K π (n, x) :=
    isRegularPoint_iff.2 (hπ.surjective_mfderiv (by simp) (n, x))
  rw [← hreg.manifoldMorseIndex_comp (hF'.contMDiffAt.of_le (by simp))
    (hπ.contMDiff.contMDiffAt.of_le (by simp))
    ((mem_criticalPoints_iff_of_forall_apply_eq hπ hf hF' hF n x).2 hx), hcomp,
    manifoldMorseIndex_comp_snd]

/-- **Nullities of a descended function.** Let `π : N × M → Y` be a submersion and
`F' (π (n, x)) = f x`. At a critical point `x` of `f`, the nullity of the Hessian of `F'` at
`π (n, x)` exceeds that of the Hessian of `f` at `x` by `dim Y - dim M`. -/
theorem finrank_ker_criticalHessian_add_of_forall_apply_eq [FiniteDimensional ℝ EY] (n : N) {x : M}
    (hx : x ∈ criticalPoints IM f) :
    finrank ℝ (criticalHessian K F' (π (n, x))).ker + finrank ℝ EM =
      finrank ℝ (criticalHessian IM f x).ker + finrank ℝ EY := by
  have hcomp : F' ∘ π = f ∘ Prod.snd := funext fun p ↦ hF p.1 p.2
  have hreg : IsRegularPoint (IN.prod IM) K π (n, x) :=
    isRegularPoint_iff.2 (hπ.surjective_mfderiv (by simp) (n, x))
  have h := hreg.ker_criticalHessian_comp (hF'.contMDiffAt.of_le (by simp))
    (hπ.contMDiff.contMDiffAt.of_le (by simp))
    ((mem_criticalPoints_iff_of_forall_apply_eq hπ hf hF' hF n x).2 hx)
  rw [hcomp, ker_criticalHessian_comp_snd (hf.contMDiffAt.of_le (by simp)) hx] at h
  -- Tangent spaces are their model spaces.
  have : FiniteDimensional ℝ (TangentSpace (IN.prod IM) (n, x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EN × EM))
  have : FiniteDimensional ℝ (TangentSpace IM x) := inferInstanceAs (FiniteDimensional ℝ EM)
  have : FiniteDimensional ℝ (TangentSpace K (π (n, x))) := inferInstanceAs (FiniteDimensional ℝ EY)
  have hsurj₁ := isRegularPoint_iff.1 (isRegularPoint_snd (I := IN) (J := IM) (n, x))
  have hsurj₂ := isRegularPoint_iff.1 hreg
  have h₁ := (mfderiv (IN.prod IM) IM Prod.snd (n, x)).toLinearMap.finrank_range_add_finrank_ker
  have h₂ := (mfderiv (IN.prod IM) K π (n, x)).toLinearMap.finrank_range_add_finrank_ker
  rw [show finrank ℝ _ = finrank ℝ EM from
    (congrArg (fun W : Submodule ℝ (TangentSpace IM x) ↦ finrank ℝ W)
      (LinearMap.range_eq_top.2 hsurj₁)).trans (finrank_top _ _)] at h₁
  rw [show finrank ℝ _ = finrank ℝ EY from
    (congrArg (fun W : Submodule ℝ (TangentSpace K (π (n, x))) ↦ finrank ℝ W)
      (LinearMap.range_eq_top.2 hsurj₂)).trans (finrank_top _ _)] at h₂
  have h₃ := congrArg (fun W : Submodule ℝ (TangentSpace (IN.prod IM) (n, x)) ↦ finrank ℝ W) h
  simp only [LinearMap.finrank_comap_of_surjective hsurj₁,
    LinearMap.finrank_comap_of_surjective hsurj₂] at h₃
  omega

end Descended

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N]
  [ContMDiffSMul I IN ∞ G N] [ProperSMul G N] [IsCancelSMul G N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] {ρ : N → B}
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY} [K.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold K ∞ Y] {π : N × M → Y}
  {F HS S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HS] {JS : ModelWithCorners ℝ F HS} [JS.Boundaryless]
  [TopologicalSpace S] [ChartedSpace HS S] [IsManifold JS ∞ S]

/-! ### Submanifolds of fixed points -/

section Embedding

variable (hρ : IsSubmersion IN IB ∞ ρ) (hρs : Surjective ρ)
  (hρfib : ∀ n n', ρ n = ρ n' ↔ ∃ g : G, g • n = n')
  (hπ : IsSubmersion (IN.prod IM) K ∞ π) (hπfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q)
  (i : SmoothEmbedding JS IM ∞ S M) (hfix : ∀ (g : G) s, g • i s = i s)

include I hρ hρfib hπ hπfib hfix in
omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [IsManifold IB ∞ B] [FiniteDimensional ℝ EY]
  [K.Boundaryless] [IsManifold K ∞ Y] [FiniteDimensional ℝ F] [JS.Boundaryless]
  [IsManifold JS ∞ S] in
/-- Along a submanifold `i` of fixed points of `G` in `M`, a tangent vector `(u, v)` of `N × S` with
`dπ (u, di v) = 0` has `dρ u = 0` and `v = 0`: the vector `(u, di v)` is tangent to an orbit, and
the orbit directions at a point of `N × M^G` are tangent to `N`. -/
private theorem mfderiv_eq_zero_and_snd_eq_zero (n : N) (s : S)
    (u : TangentSpace (IN.prod JS) (n, s))
    (hu : mfderiv (IN.prod IM) K π (Prod.map id i (n, s))
      (mfderiv (IN.prod JS) (IN.prod IM) (Prod.map (id : N → N) i) (n, s) u) = 0) :
    mfderiv IN IB ρ n u.1 = 0 ∧ u.2 = 0 := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have hu' : mfderiv (IN.prod JS) (IN.prod IM) (Prod.map (id : N → N) i) (n, s) u ∈
      (InfinitesimalAction.fundamental I G (IN.prod IM) (N × M)).orbitTangent
        (Prod.map id i (n, s)) := by
    rw [← ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion I hπ hπfib]
    exact hu
  obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hu'
  rw [InfinitesimalAction.fundamental_apply, fundamentalVectorField_prod] at hξ
  have hmap := mfderiv_prodMap (p := (n, s)) (mdifferentiableAt_id (I := IN))
    (i.contMDiff.mdifferentiableAt (by simp))
  -- The differential of `id × i` acts componentwise by definition.
  have h₁ : fundamentalVectorField IN ξ n = u.1 := by
    have := (congrArg Prod.fst hξ).trans (congrArg (fun L ↦ (L u).1) hmap)
    rw [mfderiv_id, Manifold.prodVectorField_fst] at this
    exact this
  have h₂ : fundamentalVectorField IM ξ (i s) = mfderiv JS IM i s u.2 := by
    have := (congrArg Prod.snd hξ).trans (congrArg (fun L ↦ (L u).2) hmap)
    rw [Manifold.prodVectorField_snd] at this
    exact this
  constructor
  · rw [← h₁]
    exact mfderiv_fundamentalVectorField_eq_zero_of_smul_invariant
      (hρ.contMDiff.mdifferentiableAt (by simp))
      (ContMDiffSMul.mdifferentiableAt_smul_const (n := ∞) (by simp) n 1)
      (fun g ↦ ((hρfib n (g • n)).2 ⟨g, rfl⟩).symm) ξ
  · refine i.isImmersion.mfderiv_injective (by simp) s ((h₂.symm.trans ?_).trans (map_zero _).symm)
    exact fundamentalVectorField_eq_zero_of_forall_smul_eq (fun g ↦ hfix g s) ξ

include I hρ hρs hρfib hπ hπfib hfix in
omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ F] in
/-- **Submanifolds of fixed points in a balanced product.** Let `G` act freely and properly on `N`
with orbit projection `ρ : N → B`, and let `π : N × M → Y` be the orbit projection of the diagonal
action. A compact submanifold `i : S → M` of fixed points of `G` gives an embedding
`j : B × S → Y` with `j (ρ n, s) = π (n, i s)`. -/
theorem exists_smoothEmbedding_prod_apply_eq [CompactSpace B] [CompactSpace S] [T2Space Y] :
    ∃ j : SmoothEmbedding (IB.prod JS) K ∞ (B × S) Y, ∀ n s, j (ρ n, s) = π (n, i s) := by
  let φ : B × S → Y := fun q ↦ π (surjInv hρs q.1, i q.2)
  have hφ (n : N) (s : S) : φ (ρ n, s) = π (n, i s) := by
    obtain ⟨g, hg⟩ := (hρfib _ _).1 (surjInv_eq hρs (ρ n))
    exact (hπfib _ _).2 ⟨g, Prod.ext hg (hfix g s)⟩
  have hρS : IsSubmersion (IN.prod JS) (IB.prod JS) ∞ (Prod.map ρ (id : S → S)) :=
    hρ.prodMap IsSubmersion.id
  have hρSs : Surjective (Prod.map ρ (id : S → S)) := hρs.prodMap surjective_id
  have hcomp : φ ∘ Prod.map ρ id = π ∘ Prod.map id i := funext fun p ↦ hφ p.1 p.2
  have hidi : ContMDiff (IN.prod JS) (IN.prod IM) ∞ (Prod.map (id : N → N) i) :=
    contMDiff_id.prodMap i.contMDiff
  have hsm : ContMDiff (IB.prod JS) K ∞ φ :=
    (hρS.contMDiff_comp_iff hρSs le_rfl).1 (hcomp ▸ hπ.contMDiff.comp hidi)
  have hinj : Injective φ := by
    rintro ⟨b, s⟩ ⟨b', s'⟩ h
    obtain ⟨n, rfl⟩ := hρs b
    obtain ⟨n', rfl⟩ := hρs b'
    rw [hφ, hφ] at h
    obtain ⟨g, hg⟩ := (hπfib _ _).1 h
    exact Prod.ext ((hρfib _ _).2 ⟨g, congrArg Prod.fst hg⟩)
      (i.isEmbedding.injective ((hfix g s).symm.trans (congrArg Prod.snd hg)))
  refine ⟨.ofIsSmoothEmbedding φ ⟨hsm.isImmersion_of_injective_mfderiv (by simp) fun q ↦ ?_,
    (hsm.continuous.isClosedEmbedding hinj).isEmbedding⟩, fun n s ↦ ?_⟩
  · obtain ⟨⟨n, s⟩, rfl⟩ := hρSs q
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    obtain ⟨u, rfl⟩ := hρS.surjective_mfderiv (by simp) (n, s) w
    -- `dφ (dρ u₁, u₂) = dπ (u₁, di u₂)`.
    obtain ⟨h₁, h₂⟩ := mfderiv_eq_zero_and_snd_eq_zero (I := I) hρ hρfib hπ hπfib i hfix n s u <| by
      rw [← mfderiv_comp_apply (n, s) (hπ.contMDiff.mdifferentiableAt (by simp))
        (hidi.mdifferentiableAt (by simp)), ← hcomp, mfderiv_comp_apply (n, s)
          (hsm.mdifferentiableAt (by simp)) (hρS.contMDiff.mdifferentiableAt (by simp))]
      exact hw
    rw [mfderiv_prodMap (hρ.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext h₁ h₂
  · rw [SmoothEmbedding.ofIsSmoothEmbedding_apply, hφ]

include I hρ hρs hρfib hπ hπfib in
omit [IB.Boundaryless] [IsManifold IB ∞ B] [JS.Boundaryless] [IsManifold JS ∞ S] in
/-- The embedding `B × S → Y` of a nondegenerate critical submanifold `S` of `f` is a nondegenerate
critical submanifold of the descended function: `dim Y = dim B + dim M`, so the nullity
`dim S + dim Y - dim M` is `dim B + dim S`. -/
private theorem isNondegenerateCriticalSubmanifold_prod {f : M → ℝ}
    {F' : Y → ℝ} (hf : ContMDiff IM 𝓘(ℝ) ∞ f) (hF' : ContMDiff K 𝓘(ℝ) ∞ F')
    (hF : ∀ n x, F' (π (n, x)) = f x) (hi : i.IsNondegenerateCriticalSubmanifold f)
    (j : SmoothEmbedding (IB.prod JS) K ∞ (B × S) Y) (hj : ∀ n s, j (ρ n, s) = π (n, i s)) :
    j.IsNondegenerateCriticalSubmanifold F' := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  refine (SmoothEmbedding.IsCriticalSubmanifold.isNondegenerateCriticalSubmanifold_iff_finrank_ker
    (by simp) ⟨fun _ ↦ hF'.contMDiffAt.of_le (by simp), fun ⟨b, s⟩ ↦ ?_⟩).2 fun ⟨b, s⟩ ↦ ?_
  · obtain ⟨n, rfl⟩ := hρs b
    have : Nonempty N := ⟨n⟩
    have : Nonempty M := ⟨i s⟩
    have h₁ := ProperSMul.finrank_eq_add_of_isSubmersion (I := I) hρ hρfib
    have h₂ := ProperSMul.finrank_eq_add_of_isSubmersion (I := I) hπ hπfib
    have h₃ := finrank_ker_criticalHessian_add_of_forall_apply_eq hπ hf hF' hF n
      (hi.mem_criticalPoints s)
    rw [(hi.toIsCriticalSubmanifold.isNondegenerateCriticalSubmanifold_iff_finrank_ker
      (by simp)).1 hi s] at h₃
    rw [finrank_prod] at h₂
    rw [hj, finrank_prod]
    omega
  · obtain ⟨n, rfl⟩ := hρs b
    rw [hj, mem_criticalPoints_iff_of_forall_apply_eq hπ hf hF' hF]
    exact hi.mem_criticalPoints s

end Embedding

/-! ### Morse–Bott families -/

section Family

variable {f : M → ℝ} {F' : Y → ℝ} {ι : Type*} {E₀ H₀ : ι → Type*} [∀ a, NormedAddCommGroup (E₀ a)]
  [∀ a, NormedSpace ℝ (E₀ a)] [∀ a, TopologicalSpace (H₀ a)]
  {J : ∀ a, ModelWithCorners ℝ (E₀ a) (H₀ a)} [∀ a, (J a).Boundaryless] {P : ι → Type*}
  [∀ a, TopologicalSpace (P a)] [∀ a, ChartedSpace (H₀ a) (P a)] [∀ a, IsManifold (J a) ∞ (P a)]
  {i : ∀ a, SmoothEmbedding (J a) IM ∞ (P a) M}

include I in
/-- **Morse–Bott functions on balanced products.** Let `G` act on `N` freely and properly with
compact connected orbit manifold `ρ : N → B`, let `G` act on the compact manifold `M`, and let
`π : N × M → Y` be the orbit projection of the diagonal action. Let `f` be a function on `M` with a
Morse–Bott family `i a : P a → M` consisting of fixed points of `G`, and let `F' (π (n, x)) = f x`.
Then `F'` has the Morse–Bott family `j a : B × P a → Y`, `j a (ρ n, s) = π (n, i a s)`, and the
piece `B × P a` has the index of `P a`. -/
theorem IsMorseBottFamily.exists_balancedProduct [CompactSpace M] [CompactSpace B]
    [ConnectedSpace B] [T2Space Y] (hi : IsMorseBottFamily i f)
    (hfix : ∀ a (g : G) s, g • i a s = i a s)
    (hρ : IsSubmersion IN IB ∞ ρ) (hρs : Surjective ρ)
    (hρfib : ∀ n n', ρ n = ρ n' ↔ ∃ g : G, g • n = n')
    (hπ : IsSubmersion (IN.prod IM) K ∞ π) (hπs : Surjective π)
    (hπfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q) (hF : ∀ n x, F' (π (n, x)) = f x) :
    ∃ (j : ∀ a, SmoothEmbedding (IB.prod (J a)) K ∞ (B × P a) Y) (hj : IsMorseBottFamily j F'),
      (∀ a n s, j a (ρ n, s) = π (n, i a s)) ∧ ∀ a, hj.index a = hi.index a := by
  have := hi.nonempty
  have := hi.preconnectedSpace
  have := hi.finiteDimensional_pieceModel
  have (a : ι) : CompactSpace (P a) :=
    hi.compactSpace_of_range_subset isCompact_univ (subset_univ (range (i a)))
  have hF' : ContMDiff K 𝓘(ℝ) ∞ F' := by
    refine (hπ.contMDiff_comp_iff hπs le_rfl).1 ?_
    rw [show F' ∘ π = f ∘ Prod.snd from funext fun p ↦ hF p.1 p.2]
    exact hi.contMDiff.comp contMDiff_snd
  have hcrit (n : N) (x : M) :=
    mem_criticalPoints_iff_of_forall_apply_eq hπ hi.contMDiff hF' hF n x
  choose j hj using fun a ↦
    exists_smoothEmbedding_prod_apply_eq (I := I) hρ hρs hρfib hπ hπfib (i a) (hfix a)
  obtain ⟨n₀, -⟩ := hρs (Classical.arbitrary B)
  have hfam : IsMorseBottFamily j F' := by
    refine .of_pairwise_disjoint (by simp) hF' (fun a ↦ isNondegenerateCriticalSubmanifold_prod
      (I := I) hρ hρs hρfib hπ hπfib (i a) hi.contMDiff hF' hF
        (hi.isNondegenerateCriticalSubmanifold a) (j a) (hj a)) (fun a b hab ↦ ?_) fun y hy ↦ ?_
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨⟨b, s⟩, rfl⟩ ⟨⟨b', s'⟩, h⟩
      obtain ⟨n, rfl⟩ := hρs b
      obtain ⟨n', rfl⟩ := hρs b'
      rw [hj, hj] at h
      obtain ⟨g, hg⟩ := (hπfib _ _).1 h
      exact hab (hi.eq_of_apply_eq (((hfix b g s').symm.trans (congrArg Prod.snd hg)).symm))
    · obtain ⟨⟨n, x⟩, rfl⟩ := hπs y
      obtain ⟨a, s, rfl⟩ := hi.mem_criticalPoints_iff.1 ((hcrit n x).1 hy)
      exact mem_iUnion.2 ⟨a, (ρ n, s), hj a n s⟩
  refine ⟨j, hfam, hj, fun a ↦ ?_⟩
  obtain ⟨s⟩ := hi.nonempty a
  rw [← hfam.manifoldMorseIndex_eq_index (by simp) a (ρ n₀, s), hj,
    ← hi.manifoldMorseIndex_eq_index (by simp) a s]
  exact manifoldMorseIndex_eq_of_forall_apply_eq hπ hi.contMDiff hF' hF n₀
    ((hi.isNondegenerateCriticalSubmanifold a).mem_criticalPoints s)

end Family

end TauCeti
