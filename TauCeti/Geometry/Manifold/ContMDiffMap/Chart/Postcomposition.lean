/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Banach
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod

/-!
# Smoothness of postcomposition on the normed spaces of `C^k` maps

Let `M` be a manifold with a finite chart atlas whose compact pieces have relative interiors
covering `M`, so that the vector-valued `C^k` maps on `M` form a normed space for the finite-atlas
`C^k` norm (`ContMDiffMap.finiteAtlasNormedAddCommGroup`). For a map `g : F → G` between real
normed spaces, postcomposition `u ↦ g ∘ u` sends `C^k` maps with values in `F` to `C^k` maps with
values in `G`; it is written `(ContMDiffMap.ofContDiff g hg).comp`, for `hg : ContDiff ℝ n g`.
This is the *omega lemma*: postcomposition is as smooth as `g` allows, with a loss of `k`
derivatives. The target `G` is assumed complete, so the `C^k` maps with values in `G` form a
Banach space (`ContMDiffMap.completeSpace_finiteAtlas`); the source `F` need not be complete, and
then the `C^k` maps with values in `F` need not form one.

* **Pointwise application.** A `C^k` family `A x : F →L[ℝ] G` acts on `C^k` maps by
  `f ↦ (x ↦ A x (f x))`, with the Leibniz bound `‖A f‖ ≤ 2 ^ k ‖A‖ ‖f‖` for the finite-atlas norms
  (`ContMDiffMap.finiteAtlasSeminorm_clmApplyLinearMap_le`). So pointwise application is a
  continuous bilinear map (`ContMDiffMap.clmApplyL`) of norm at most `2 ^ k`
  (`ContMDiffMap.opNorm_clmApplyL_le`).
* **The derivative.** If `g` is `C^(k + 1)`, postcomposition is differentiable, and its derivative
  at `u` is pointwise application of the `C^k` family `x ↦ Dg (u x)`:
  `D (g ∘ ·)_u v = (x ↦ Dg (u x) (v x))` (`ContMDiffMap.hasFDerivAt_compLeft`).
* **Smoothness.** If `g` is `C^(k + m)`, postcomposition is `C^m`
  (`ContMDiffMap.contDiff_compLeft`), and if `g` is smooth, so is postcomposition
  (`ContMDiffMap.contDiff_infty_compLeft`).

The derivative is computed from Hadamard's factorization `g q - g p = Φ (p, q) (q - p)`, where the
averaged derivative `Φ (p, q) = hadamardFactor g p q` is `C^k` jointly in `(p, q)` and equals
`Dg p` on the diagonal. So the remainder `g ∘ (u + v) - g ∘ u - Dg (u) v` is pointwise application
of `Φ (u, u + v) - Φ (u, u)` to `v`, and its norm is at most `2 ^ k ‖Φ (u, u + v) - Φ (u, u)‖ ‖v‖`.
Postcomposition by the fixed map `Φ` is continuous for the weak Whitney topology
(`ContMDiffMap.continuous_postcomp_manifoldWeakWhitney`), which is the topology of the finite-atlas
norm, so the first factor tends to `0` with `v`. No uniform estimate on the derivatives of `g` is
needed: the source pieces are compact. The smoothness follows by induction on `m`, since the
derivative is the composite of postcomposition by `Dg` with the continuous linear map
`ContMDiffMap.clmApplyL`.

The smoothness theorems take `F` and `G` in one universe: the induction replaces `G` by
`F →L[ℝ] G`.

## Main definitions

* `ContMDiffMap.clmApplyL`: pointwise application of a `C^k` family of continuous linear maps, as
  a continuous bilinear map for the finite-atlas norms.

## Main results

* `ContMDiffMap.finiteAtlasSeminorm_clmApplyLinearMap_le`: the Leibniz bound for the finite-atlas
  seminorm.
* `ContMDiffMap.opNorm_clmApplyL_le`: the norm of pointwise application is at most `2 ^ k`.
* `ContMDiffMap.hasFDerivAt_compLeft`, `ContMDiffMap.fderiv_compLeft`: the derivative of
  postcomposition.
* `ContMDiffMap.contDiff_compLeft`, `ContMDiffMap.contDiff_infty_compLeft`: postcomposition with
  a `C^(k + m)` map is `C^m`, and with a smooth map is smooth.

## References

* R. Abraham and J. Robbin, *Transversal mappings and flows*, W. A. Benjamin, 1967, Chapter II
  (the omega lemma).
* R. Abraham, J. E. Marsden and T. Ratiu, *Manifolds, Tensor Analysis, and Applications*,
  2nd ed., Applied Mathematical Sciences 75, Springer, 1988, §2.4 (the omega lemma).
-/

public section

open Set Filter Topology Asymptotics
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

universe u

namespace ContMDiffMap

section ClmApply

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {c : ι → M}
  {K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target}
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The **Leibniz bound** for the finite-atlas seminorm: pointwise application of a `C^n` family
of continuous linear maps to a `C^n` map has finite-atlas `C^k` seminorm at most `2 ^ k` times the
product of their seminorms. -/
theorem finiteAtlasSeminorm_clmApplyLinearMap_le {n : WithTop ℕ∞} [IsManifold I n M]
    (A : C^n⟮I, M; 𝓘(𝕜, F →L[𝕜] G), F →L[𝕜] G⟯) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (k : ℕ)
    (hk : k ≤ n) :
    finiteAtlasSeminorm c K k hk (clmApplyLinearMap A f) ≤
      2 ^ k * finiteAtlasSeminorm c K k hk A * finiteAtlasSeminorm c K k hk f := by
  have hr : 0 ≤ 2 ^ k * finiteAtlasSeminorm c K k hk A * finiteAtlasSeminorm c K k hk f := by
    have := apply_nonneg (finiteAtlasSeminorm (F := F →L[𝕜] G) c K k hk) A
    have := apply_nonneg (finiteAtlasSeminorm (F := F) c K k hk) f
    positivity
  refine (finiteAtlasSeminorm_le_iff c K k hk _ hr).mpr fun i ↦
    (chartCkSeminorm_le_iff (c i) (K i) k hk _ hr).mp
      ((chartCkSeminorm_clmApplyLinearMap_le A f (c i) (K i) k hk).trans ?_)
  gcongr
  · exact chartCkSeminorm_le_finiteAtlasSeminorm c K k hk i A
  · exact chartCkSeminorm_le_finiteAtlasSeminorm c K k hk i f

variable (k : ℕ) [IsManifold I k M]
  (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
    (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
      (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

/-- Pointwise application `(A, f) ↦ (x ↦ A x (f x))` of a `C^k` family of continuous linear maps
to a `C^k` map, as a continuous bilinear map for the finite-atlas `C^k` norms. Its norm is at
most `2 ^ k` (`ContMDiffMap.opNorm_clmApplyL_le`). -/
noncomputable def clmApplyL :
    letI := finiteAtlasNormedAddCommGroup (F := F →L[𝕜] G) k hK
    letI := finiteAtlasNormedSpace (F := F →L[𝕜] G) k hK
    letI := finiteAtlasNormedAddCommGroup (F := F) k hK
    letI := finiteAtlasNormedSpace (F := F) k hK
    letI := finiteAtlasNormedAddCommGroup (F := G) k hK
    letI := finiteAtlasNormedSpace (F := G) k hK
    C^k⟮I, M; 𝓘(𝕜, F →L[𝕜] G), F →L[𝕜] G⟯ →L[𝕜]
      C^k⟮I, M; 𝓘(𝕜, F), F⟯ →L[𝕜] C^k⟮I, M; 𝓘(𝕜, G), G⟯ :=
  letI := finiteAtlasNormedAddCommGroup (F := F →L[𝕜] G) k hK
  letI := finiteAtlasNormedSpace (F := F →L[𝕜] G) k hK
  letI := finiteAtlasNormedAddCommGroup (F := F) k hK
  letI := finiteAtlasNormedSpace (F := F) k hK
  letI := finiteAtlasNormedAddCommGroup (F := G) k hK
  letI := finiteAtlasNormedSpace (F := G) k hK
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun A f ↦ clmApplyLinearMap A f)
      (fun A₁ A₂ f ↦ ext fun x ↦ by simp)
      (fun a A f ↦ ext fun x ↦ by simp)
      (fun A f₁ f₂ ↦ map_add (clmApplyLinearMap A) f₁ f₂)
      (fun a A f ↦ map_smul (clmApplyLinearMap A) a f))
    (2 ^ k) fun A f ↦ finiteAtlasSeminorm_clmApplyLinearMap_le A f k le_rfl

@[simp]
theorem clmApplyL_apply (A : C^k⟮I, M; 𝓘(𝕜, F →L[𝕜] G), F →L[𝕜] G⟯)
    (f : C^k⟮I, M; 𝓘(𝕜, F), F⟯) :
    clmApplyL k hK A f = clmApplyLinearMap A f :=
  (rfl)

/-- The pointwise application operator has norm at most `2 ^ k`, by the Leibniz bound. -/
theorem opNorm_clmApplyL_le :
    letI := finiteAtlasNormedAddCommGroup (F := F →L[𝕜] G) k hK
    letI := finiteAtlasNormedSpace (F := F →L[𝕜] G) k hK
    letI := finiteAtlasNormedAddCommGroup (F := F) k hK
    letI := finiteAtlasNormedSpace (F := F) k hK
    letI := finiteAtlasNormedAddCommGroup (F := G) k hK
    letI := finiteAtlasNormedSpace (F := G) k hK
    ‖clmApplyL (F := F) (G := G) k hK‖ ≤ 2 ^ k :=
  letI := finiteAtlasNormedAddCommGroup (F := F →L[𝕜] G) k hK
  letI := finiteAtlasNormedSpace (F := F →L[𝕜] G) k hK
  letI := finiteAtlasNormedAddCommGroup (F := F) k hK
  letI := finiteAtlasNormedSpace (F := F) k hK
  letI := finiteAtlasNormedAddCommGroup (F := G) k hK
  letI := finiteAtlasNormedSpace (F := G) k hK
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

end ClmApply

section Postcomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {c : ι → M}
  {K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target}
  (k : ℕ) [IsManifold I k M]
  (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
    (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
      (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

include hK in
/-- **The derivative of postcomposition.** Give the `C^k` maps on `M` the norm of a finite atlas
whose compact pieces have relative interiors covering `M`. If `g : F → G` is `C^(k + 1)`, then
postcomposition `u ↦ g ∘ u` is differentiable at every `u`, with derivative the pointwise
application `v ↦ (x ↦ Dg (u x) (v x))` of the `C^k` family `Dg ∘ u`. -/
theorem hasFDerivAt_compLeft {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (g : F → G)
    (hg : ContDiff ℝ (k + 1) g) (u : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    letI := finiteAtlasNormedAddCommGroup (F := F) k hK
    letI := finiteAtlasNormedSpace (F := F) k hK
    letI := finiteAtlasNormedAddCommGroup (F := G) k hK
    letI := finiteAtlasNormedSpace (F := G) k hK
    HasFDerivAt (ofContDiff g (hg.of_le le_self_add)).comp
      (clmApplyL k hK ((ofContDiff (fderiv ℝ g) (hg.fderiv_right le_rfl)).comp u)) u := by
  let := finiteAtlasNormedAddCommGroup (F := F →L[ℝ] G) k hK
  let := finiteAtlasNormedSpace (F := F →L[ℝ] G) k hK
  let := finiteAtlasNormedAddCommGroup (F := F) k hK
  let := finiteAtlasNormedSpace (F := F) k hK
  let := finiteAtlasNormedAddCommGroup (F := G) k hK
  let := finiteAtlasNormedSpace (F := G) k hK
  -- The averaged derivative `Φ (p, q) = hadamardFactor g p (p + q)` is `C^k` jointly, and on
  -- `q = 0` it is the derivative of `g`.
  have hΦ : ContDiff ℝ k (fun z : F × F ↦ hadamardFactor g z.1 (z.1 + z.2)) :=
    (ContDiff.contDiff_hadamardFactor_uncurry_of_succ k g (by exact_mod_cast hg)).comp
      (contDiff_fst.prodMk (contDiff_fst.add contDiff_snd))
  set D := (ofContDiff (fderiv ℝ g) (hg.fderiv_right le_rfl)).comp u
  -- The remainder factor `R v = Φ ∘ (u, v) - Dg ∘ u`, which is continuous and vanishes at `0`.
  let R : C^k⟮I, M; 𝓘(ℝ, F), F⟯ → C^k⟮I, M; 𝓘(ℝ, F →L[ℝ] G), F →L[ℝ] G⟯ :=
    fun v ↦ (ofContDiff _ hΦ).comp (u.prodMkSpace v) - D
  have hR : Continuous R :=
    ((continuous_postcomp_manifoldWeakWhitney (ofContDiff _ hΦ)).comp
      ((continuous_prodMkSpace_manifoldWeakWhitney I M).comp
      (continuous_const.prodMk continuous_id))).sub continuous_const
  have hR₀ : R 0 = 0 := by
    ext x
    simp [R, D]
  -- The remainder of the linearization is the pointwise application of `R v` to `v`.
  have hrem (v : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
      (ofContDiff g (hg.of_le le_self_add)).comp (u + v) -
        (ofContDiff g (hg.of_le le_self_add)).comp u -
        clmApplyL k hK D v = clmApplyLinearMap (R v) v := by
    ext x
    have h := ContDiff.sub_eq_hadamardFactor_apply g (hg.of_le le_add_self) (u x) (u x + v x)
    simp only [add_sub_cancel_left] at h
    simp [R, D, h]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  have hlim : Tendsto (fun v ↦ ‖R v‖) (𝓝 0) (𝓝 0) := by
    simpa [hR₀] using (hR.tendsto 0).norm
  filter_upwards [hlim.eventually (ge_mem_nhds (by positivity : 0 < ε / 2 ^ k))] with v hv
  rw [hrem]
  calc ‖clmApplyLinearMap (R v) v‖ ≤ 2 ^ k * ‖R v‖ * ‖v‖ :=
        finiteAtlasSeminorm_clmApplyLinearMap_le (R v) v k le_rfl
    _ ≤ 2 ^ k * (ε / 2 ^ k) * ‖v‖ := by gcongr
    _ = ε * ‖v‖ := by field_simp

include hK in
/-- The derivative of postcomposition with a `C^(k + 1)` map `g` at `u` is the pointwise
application of `Dg ∘ u`. -/
theorem fderiv_compLeft {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (g : F → G)
    (hg : ContDiff ℝ (k + 1) g) (u : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    letI := finiteAtlasNormedAddCommGroup (F := F) k hK
    letI := finiteAtlasNormedSpace (F := F) k hK
    letI := finiteAtlasNormedAddCommGroup (F := G) k hK
    letI := finiteAtlasNormedSpace (F := G) k hK
    fderiv ℝ (ofContDiff g (hg.of_le le_self_add)).comp u =
      clmApplyL k hK ((ofContDiff (fderiv ℝ g) (hg.fderiv_right le_rfl)).comp u) :=
  (hasFDerivAt_compLeft k hK g hg u).fderiv

include hK in
/-- **The omega lemma.** Give the `C^k` maps on `M` the norm of a finite atlas whose compact pieces
have relative interiors covering `M`. If `g : F → G` is `C^(k + m)`, then postcomposition
`u ↦ g ∘ u` is a `C^m` map between the normed spaces of `C^k` maps. Only `G` is assumed
complete: the target is a Banach space, the source need not be one. -/
theorem contDiff_compLeft {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (m : ℕ) (g : F → G)
    (hg : ContDiff ℝ (k + m) g) :
    letI := finiteAtlasNormedAddCommGroup (F := F) k hK
    letI := finiteAtlasNormedSpace (F := F) k hK
    letI := finiteAtlasNormedAddCommGroup (F := G) k hK
    letI := finiteAtlasNormedSpace (F := G) k hK
    ContDiff ℝ m ((ofContDiff g (hg.of_le le_self_add)).comp (I := I) (M := M)) := by
  induction m generalizing G with
  | zero =>
    let := finiteAtlasNormedAddCommGroup (F := F) k hK
    let := finiteAtlasNormedSpace (F := F) k hK
    let := finiteAtlasNormedAddCommGroup (F := G) k hK
    let := finiteAtlasNormedSpace (F := G) k hK
    exact contDiff_zero.mpr (continuous_postcomp_manifoldWeakWhitney (ofContDiff g _))
  | succ m ih =>
    let := finiteAtlasNormedAddCommGroup (F := F →L[ℝ] G) k hK
    let := finiteAtlasNormedSpace (F := F →L[ℝ] G) k hK
    let := finiteAtlasNormedAddCommGroup (F := F) k hK
    let := finiteAtlasNormedSpace (F := F) k hK
    let := finiteAtlasNormedAddCommGroup (F := G) k hK
    let := finiteAtlasNormedSpace (F := G) k hK
    have hg₁ : ContDiff ℝ (k + 1) g := hg.of_le (by norm_cast; omega)
    -- The derivative of `g` is `C^(k + m)`, so postcomposition with it is `C^m`.
    have hDg : ContDiff ℝ (k + m) (fderiv ℝ g) :=
      hg.fderiv_right (by norm_cast)
    refine contDiff_succ_iff_hasFDerivAt.mpr
      ⟨fun u ↦ clmApplyL k hK ((ofContDiff (fderiv ℝ g) (hg₁.fderiv_right le_rfl)).comp u),
        (clmApplyL (F := F) (G := G) k hK).contDiff.comp (ih (fderiv ℝ g) hDg),
        fun u ↦ ?_⟩
    exact hasFDerivAt_compLeft k hK g hg₁ u

include hK in
/-- **The omega lemma for smooth maps.** If `g : F → G` is smooth, then postcomposition
`u ↦ g ∘ u` is a smooth map between the normed spaces of `C^k` maps, for the finite-atlas `C^k`
norms. Only `G` is assumed complete. -/
theorem contDiff_infty_compLeft {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (g : F → G)
    (hg : ContDiff ℝ ∞ g) :
    letI := finiteAtlasNormedAddCommGroup (F := F) k hK
    letI := finiteAtlasNormedSpace (F := F) k hK
    letI := finiteAtlasNormedAddCommGroup (F := G) k hK
    letI := finiteAtlasNormedSpace (F := G) k hK
    ContDiff ℝ ∞ ((ofContDiff g (contDiff_infty.mp hg k)).comp (I := I) (M := M)) := by
  let := finiteAtlasNormedAddCommGroup (F := F) k hK
  let := finiteAtlasNormedSpace (F := F) k hK
  let := finiteAtlasNormedAddCommGroup (F := G) k hK
  let := finiteAtlasNormedSpace (F := G) k hK
  exact contDiff_infty.mpr fun m ↦
    contDiff_compLeft k hK m g (by exact_mod_cast contDiff_infty.mp hg (k + m))

end Postcomposition

end ContMDiffMap
