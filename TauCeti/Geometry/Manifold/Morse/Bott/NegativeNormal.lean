/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Spectral.Normalization
public import TauCeti.Geometry.Manifold.Morse.Bott.Coordinates
public import TauCeti.Geometry.Manifold.Morse.Bott.Splitting
import TauCeti.LinearAlgebra.Projection
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Local negative normal projections and normal forms of a Morse–Bott submanifold

Let `i : S → M` be a nondegenerate critical submanifold of a function `f`. At each point of `S`
the normal Hessian is a nondegenerate symmetric bilinear form on the normal space, whose negative
index of inertia is the Morse index of `f` at `i s`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.sigNeg_normalHessian`). Given a fibre
metric on the normal bundle, the normal space therefore splits, orthogonally for the metric and for
the normal Hessian, into a **negative normal space**, on which the normal Hessian is negative
definite, and a positive normal space, on which it is positive definite. The negative normal
spaces are the fibres of the negative normal bundle along which the negative disc bundle of the
critical submanifold is attached.

This file shows that these splittings vary smoothly. In the preferred normal-bundle trivialization
at any point `s₀`, with fibre model `P`, write the fibre metric as a `C^k` family `G` of positive
definite bilinear forms on `P`. Then the projections onto the negative normal spaces along the
positive ones form a `C^k` family of operators on `P` over the base set of the trivialization (or
the part of it where `G` is given). Their ranges and kernels are the negative and positive
relative spectral subspaces of the normal Hessian, read in the trivialization, with respect to `G`
(`LinearMap.BilinForm.relativeSpectralSubspace`); their ranks are the Morse indices of `f` and
their nullities those of `-f`. The projections come from the real-analytic family of relative
spectral projections `TauCeti.exists_contDiffOn_range_eq_relativeSpectralSubspace`, applied to the
normal Hessian, which is a `C^k` family of nondegenerate forms in these coordinates
(`exists_contMDiffOn_normalHessian_normalSpaceTrivialization`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`).
No eigenbasis of the normal Hessian is chosen, so no smoothly varying eigenvectors are needed, and
`P` needs no inner product.

The same coordinates also bring the normal Hessian to normal form. There is a `C^k` family of
invertible operators on `P` preserving the negative and positive relative spectral subspaces which
carries the normal Hessian to `-G` on the first and to `G` on the second, so to the
positive-minus-negative fibre quadratic form `G (u⁺, u⁺) - G (u⁻, u⁻)`. It comes from the
canonical normalizing transport `ContinuousLinearMap.normalizingTransport` through
`TauCeti.exists_contDiffOn_apply_eq_of_mem_relativeSpectralSubspace`.

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* `exists_contMDiffOn_relativeNegativeSpectralProjection`: in each normal-bundle
  trivialization, the projections onto the negative normal spaces of a Morse–Bott submanifold
  relative to a `C^k` fibre metric form a `C^k` family, of rank the Morse index; their ranges and
  kernels are the negative and positive relative spectral subspaces.
* `exists_contMDiffOn_normalHessian_normalization`: in each normal-bundle trivialization, a `C^k`
  family of invertible operators carries the normal Hessian to the positive-minus-negative fibre
  quadratic form of a `C^k` fibre metric, and is determined by its listed properties.
* `normalSpaceTrivialization_symm_negativeSpectralProjection_apply`: in a normal-bundle
  trivialization, the negative spectral projection of the normal Hessian relative to a fibre
  metric `g` reads the projection onto the negative normal space for `g`
  (`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalSpace`) along the positive normal
  space for `g`.
* `exists_contMDiffOn_negativeNormalProjection`: these projections form a `C^k` family in
  each normal-bundle trivialization, whose ranges and kernels read the negative and positive
  normal spaces.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* A. Banyaga and D. E. Hurtubise, *Lectures on Morse Homology*, Kluwer, 2004, Section 3.5.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorem 15.1.
-/

public section

open Bundle Function Set InnerProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  [I.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J 1 S]

section NormedSpace

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The normal Hessian in the preferred normal-bundle trivialization `e` at `s₀`: a family `Q` of
symmetric nondegenerate forms on `P` which reads the normal Hessian in the coordinates of `e`, and
such that every real analytic function `Φ` of a symmetric nondegenerate form and a positive
definite symmetric form, evaluated at `(Q s, G s)`, is a `C^k` family over the intersection of `U`
with the base set of `e`. -/
private theorem exists_normalHessian_normalSpaceTrivialization_contMDiffOn {k : ℕ∞ω}
    [IsManifold I (k + 2) M] (h : i.IsNondegenerateCriticalSubmanifold f) (hk : k ≤ n)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) (k + 2) f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (s₀ : S)
    {U : Set S} {G : S → P →L[ℝ] P →L[ℝ] ℝ} (hG : ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P →L[ℝ] ℝ) k G U)
    (hGsymm : ∀ s ∈ U, ∀ u v, G s u v = G s v u) (hGpos : ∀ s ∈ U, ∀ u, u ≠ 0 → 0 < G s u u) :
    haveI : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
    ∃ Q : S → P →L[ℝ] P →L[ℝ] ℝ,
      (∀ Φ : (P →L[ℝ] P →L[ℝ] ℝ) × (P →L[ℝ] P →L[ℝ] ℝ) → P →L[ℝ] P,
        ContDiffOn ℝ ω Φ {x | (∀ u v, x.1 u v = x.1 v u) ∧ Function.Injective x.1 ∧
          (∀ u v, x.2 u v = x.2 v u) ∧ ∀ u, u ≠ 0 → 0 < x.2 u u} →
        ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k (fun s ↦ Φ (Q s, G s))
          (U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet)) ∧
      ∀ s ∈ U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet,
        (∀ u v, Q s u v = Q s v u) ∧ Function.Injective (Q s) ∧
        (∀ u v, h.normalHessian hn s ((i.normalSpaceTrivialization hn hdim s₀).symm s u)
          ((i.normalSpaceTrivialization hn hdim s₀).symm s v) = Q s u v) ∧
        (Q s).toBilinForm = (h.normalHessian hn s).compl₁₂
          ((i.normalSpaceTrivialization hn hdim s₀).symmₗ ℝ s)
          ((i.normalSpaceTrivialization hn hdim s₀).symmₗ ℝ s) := by
  have : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
  set e := i.normalSpaceTrivialization hn hdim s₀
  obtain ⟨Q, hQ, hrep⟩ :=
    h.exists_contMDiffOn_normalHessian_normalSpaceTrivialization hn hk hf hdim s₀
  have hmaps (s : S) (hs : s ∈ U ∩ e.baseSet) :
      (Q s, G s) ∈ {x : (P →L[ℝ] P →L[ℝ] ℝ) × (P →L[ℝ] P →L[ℝ] ℝ) |
        (∀ u v, x.1 u v = x.1 v u) ∧ Function.Injective x.1 ∧
          (∀ u v, x.2 u v = x.2 v u) ∧ ∀ u, u ≠ 0 → 0 < x.2 u u} :=
    ⟨fun u v ↦ ((hrep s hs.2).1 u v).2, (hrep s hs.2).2, hGsymm s hs.1, hGpos s hs.1⟩
  refine ⟨Q, fun Φ hΦ s hs ↦ ?_, fun s hs ↦ ?_⟩
  · -- Smoothness: compose the smooth dependence on the pair of forms with the pair of families.
    have hpair := ((hQ s hs.2).mono inter_subset_right).prodMk_space
      ((hG s hs.1).mono inter_subset_left)
    exact ((hΦ.of_le le_top).contDiffWithinAt (hmaps s hs)).comp_contMDiffWithinAt
      (f := fun s' ↦ (Q s', G s')) hpair fun s' hs' ↦ hmaps s' hs'
  -- In the trivialization the normal Hessian is `Q s`.
  have hN (u v : P) : h.normalHessian hn s (e.symm s u) (e.symm s v) = Q s u v :=
    ((hrep s hs.2).1 u v).1
  refine ⟨(hmaps s hs).1, (hmaps s hs).2.1, hN, ?_⟩
  ext u v
  rw [ContinuousLinearMap.toBilinForm_apply, LinearMap.compl₁₂_apply, e.symmₗ_apply hs.2,
    e.symmₗ_apply hs.2, hN]

/-- **The negative normal projections of a Morse–Bott submanifold are smooth.** Let `i` be a
nondegenerate critical submanifold of `f`, with `f` of class `C^{k+2}` along it and `k ≤ n`, and
let `G` be a `C^k` family of symmetric positive definite bilinear forms on the fibre model `P` over
a set `U`, for instance a fibre metric on the normal bundle read in the preferred normal-bundle
trivialization `e` at `s₀`. Write `N s u v` for the normal Hessian at `s` of the normal vectors
with coordinates `u` and `v`. Then there is a `C^k` family `p` of operators on `P` over the
intersection of `U` with the base set of `e` such that each `p s` is a projection whose range and
kernel are the negative and positive relative spectral subspaces of `N s` with respect to `G s`.
They are orthogonal for both `G s` and `N s`, with `N s` negative definite on the range and
positive definite on the kernel. The rank of `p s` is the Morse index of `f` at `i s`, and its
nullity is the Morse index of `-f`. -/
theorem exists_contMDiffOn_relativeNegativeSpectralProjection {k : ℕ∞ω}
    [IsManifold I (k + 2) M] (h : i.IsNondegenerateCriticalSubmanifold f) (hk : k ≤ n)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) (k + 2) f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (s₀ : S)
    {U : Set S} {G : S → P →L[ℝ] P →L[ℝ] ℝ} (hG : ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P →L[ℝ] ℝ) k G U)
    (hGsymm : ∀ s ∈ U, ∀ u v, G s u v = G s v u) (hGpos : ∀ s ∈ U, ∀ u, u ≠ 0 → 0 < G s u u) :
    haveI : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
    ∃ p : S → P →L[ℝ] P,
      ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k p (U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet) ∧
      ∀ s ∈ U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet,
        let e := i.normalSpaceTrivialization hn hdim s₀
        IsIdempotentElem (p s) ∧
        (p s).range = (G s).toBilinForm.relativeSpectralSubspace
          ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Iio 0) ∧
        (p s).ker = (G s).toBilinForm.relativeSpectralSubspace
          ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Ioi 0) ∧
        (∀ u v, G s (p s u) (v - p s v) = 0) ∧
        (∀ u v, h.normalHessian hn s (e.symm s (p s u)) (e.symm s (v - p s v)) = 0) ∧
        (∀ u, p s u ≠ 0 → h.normalHessian hn s (e.symm s (p s u)) (e.symm s (p s u)) < 0) ∧
        (∀ u, u - p s u ≠ 0 →
          0 < h.normalHessian hn s (e.symm s (u - p s u)) (e.symm s (u - p s u))) ∧
        Module.finrank ℝ (p s).range = manifoldMorseIndex I f (i s) ∧
        Module.finrank ℝ (p s).ker = manifoldMorseIndex I (-f) (i s) := by
  have : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
  obtain ⟨Q, hsmooth, hQ⟩ :=
    exists_normalHessian_normalSpaceTrivialization_contMDiffOn hn h hk hf hdim s₀ hG hGsymm hGpos
  set e := i.normalSpaceTrivialization hn hdim s₀
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_contDiffOn_range_eq_relativeSpectralSubspace (P := P)
  refine ⟨fun s ↦ Φ (Q s, G s), hsmooth Φ hΦ, fun s hs ↦ ?_⟩
  obtain ⟨hsymm, hinj, hN, hQN⟩ := hQ s hs
  obtain ⟨hidem, hrange, hker⟩ := hΦp (Q s) (G s) hsymm hinj (hGsymm s hs.1) (hGpos s hs.1)
  have hGs : (G s).toBilinForm.IsSymm :=
    ContinuousLinearMap.isSymm_toBilinForm_iff.mpr (hGsymm s hs.1)
  have hGp (v : P) (hv : v ≠ 0) : 0 < (G s).toBilinForm v v := hGpos s hs.1 v hv
  have hQs : (Q s).toBilinForm.IsSymm := ContinuousLinearMap.isSymm_toBilinForm_iff.mpr hsymm
  -- The range of `p s` is the negative relative spectral subspace, and the complement `v - p s v`
  -- of its value lies in its kernel, the positive one.
  have hmem (u : P) := hrange ▸ LinearMap.mem_range_self (Φ (Q s, G s) : P →ₗ[ℝ] P) u
  have hsub (v : P) : v - Φ (Q s, G s) v ∈
      (G s).toBilinForm.relativeSpectralSubspace (Q s).toBilinForm (Ioi 0) := by
    rw [← hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
    exact congr($(hidem.eq) v).symm
  -- The inverse trivialization at `s` is an isometry from `Q s` to the normal Hessian.
  let L : QuadraticMap.IsometryEquiv (Q s).toBilinForm.toQuadraticMap
      (h.normalHessian hn s).toQuadraticMap :=
    { (e.linearEquivAt ℝ s hs.2).symm with
      map_app' := fun u ↦ by
        simp only [LinearEquiv.toFun_eq_coe, Trivialization.linearEquivAt_symm_apply,
          LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply]
        exact hN u u }
  refine ⟨hidem, hrange.trans (by rw [hQN]), hker.trans (by rw [hQN]),
    fun u v ↦ (LinearMap.BilinForm.apply_eq_zero_of_mem_relativeSpectralSubspace hGs hQs
      Iio_disjoint_Ioi_same (hmem u) (hsub v)).1, fun u v ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_,
    ?_, ?_⟩
  · rw [hN]
    exact (LinearMap.BilinForm.apply_eq_zero_of_mem_relativeSpectralSubspace hGs hQs
      Iio_disjoint_Ioi_same (hmem u) (hsub v)).2
  · rw [hN]
    exact LinearMap.BilinForm.apply_self_neg_of_mem_relativeSpectralSubspace_Iio hGs hGp hQs
      (hmem u) hu
  · rw [hN]
    exact LinearMap.BilinForm.apply_self_pos_of_mem_relativeSpectralSubspace_Ioi hGs hGp hQs
      (hsub u) hu
  · rw [hrange, LinearMap.BilinForm.finrank_relativeSpectralSubspace_Iio hGs hGp hQs,
      QuadraticMap.Equivalent.sigNeg_eq ⟨L⟩, h.sigNeg_normalHessian hn s]
  · rw [hker, LinearMap.BilinForm.finrank_relativeSpectralSubspace_Ioi hGs hGp hQs,
      QuadraticMap.Equivalent.sigPos_eq ⟨L⟩, h.sigPos_normalHessian hn s]

/-- **The normal Hessian of a Morse–Bott submanifold in normal form.** Let `i` be a nondegenerate
critical submanifold of `f`, with `f` of class `C^{k+2}` along it and `k ≤ n`, and let `G` be a
`C^k` family of symmetric positive definite bilinear forms on the fibre model `P` over a set `U`,
for instance a fibre metric on the normal bundle read in the preferred normal-bundle
trivialization `e` at `s₀`. Write `N s u v` for the normal Hessian at `s` of the normal vectors
with coordinates `u` and `v`. Then there is a `C^k` family `Ψ` of invertible operators on `P` over
the intersection of `U` with the base set of `e`, each self-adjoint and positive definite for
`G s` and self-adjoint for `N s`, which maps the negative and the positive relative spectral
subspaces of `N s` with respect to `G s` into themselves, and carries `N s` to `-G s` on the
negative one and to `G s` on the positive one. Since these subspaces are complementary and
orthogonal for both `G s` and `N s`, this reads `N s (Ψ s w) (Ψ s w) = G s (w⁺, w⁺) - G s (w⁻, w⁻)`
for `w = w⁻ + w⁺`: in the coordinates `w = (Ψ s)⁻¹ u` the normal Hessian is the
positive-minus-negative fibre quadratic form. These properties determine each `Ψ s`: any operator
`L` on `P` with them, even without self-adjointness for `G s` and with positive definiteness
weakened to `0 ≤ G s (L u) u`, is `Ψ s`. -/
theorem exists_contMDiffOn_normalHessian_normalization {k : ℕ∞ω} [IsManifold I (k + 2) M]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hk : k ≤ n)
    (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) (k + 2) f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (s₀ : S)
    {U : Set S} {G : S → P →L[ℝ] P →L[ℝ] ℝ} (hG : ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P →L[ℝ] ℝ) k G U)
    (hGsymm : ∀ s ∈ U, ∀ u v, G s u v = G s v u) (hGpos : ∀ s ∈ U, ∀ u, u ≠ 0 → 0 < G s u u) :
    haveI : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
    ∃ Ψ : S → P →L[ℝ] P,
      ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k Ψ (U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet) ∧
      ∀ s ∈ U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet,
        let e := i.normalSpaceTrivialization hn hdim s₀
        IsUnit (Ψ s) ∧
        (∀ u v, G s (Ψ s u) v = G s u (Ψ s v)) ∧
        (∀ u, u ≠ 0 → 0 < G s (Ψ s u) u) ∧
        (∀ u v, h.normalHessian hn s (e.symm s (Ψ s u)) (e.symm s v) =
          h.normalHessian hn s (e.symm s u) (e.symm s (Ψ s v))) ∧
        (∀ u ∈ (G s).toBilinForm.relativeSpectralSubspace
            ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Iio 0),
          Ψ s u ∈ (G s).toBilinForm.relativeSpectralSubspace
            ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Iio 0) ∧
          h.normalHessian hn s (e.symm s (Ψ s u)) (e.symm s (Ψ s u)) = -G s u u) ∧
        (∀ u ∈ (G s).toBilinForm.relativeSpectralSubspace
            ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Ioi 0),
          Ψ s u ∈ (G s).toBilinForm.relativeSpectralSubspace
            ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Ioi 0) ∧
          h.normalHessian hn s (e.symm s (Ψ s u)) (e.symm s (Ψ s u)) = G s u u) ∧
        ∀ L : P →L[ℝ] P, (∀ u, 0 ≤ G s (L u) u) →
          (∀ u v, h.normalHessian hn s (e.symm s (L u)) (e.symm s v) =
            h.normalHessian hn s (e.symm s u) (e.symm s (L v))) →
          (∀ u ∈ (G s).toBilinForm.relativeSpectralSubspace
              ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Iio 0),
            L u ∈ (G s).toBilinForm.relativeSpectralSubspace
              ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Iio 0) ∧
            h.normalHessian hn s (e.symm s (L u)) (e.symm s (L u)) = -G s u u) →
          (∀ u ∈ (G s).toBilinForm.relativeSpectralSubspace
              ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Ioi 0),
            L u ∈ (G s).toBilinForm.relativeSpectralSubspace
              ((h.normalHessian hn s).compl₁₂ (e.symmₗ ℝ s) (e.symmₗ ℝ s)) (Ioi 0) ∧
            h.normalHessian hn s (e.symm s (L u)) (e.symm s (L u)) = G s u u) →
          L = Ψ s := by
  have : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
  obtain ⟨Q, hsmooth, hQ⟩ :=
    exists_normalHessian_normalSpaceTrivialization_contMDiffOn hn h hk hf hdim s₀ hG hGsymm hGpos
  set e := i.normalSpaceTrivialization hn hdim s₀
  obtain ⟨Ψ, hΨ, hΨp⟩ := exists_contDiffOn_apply_eq_of_mem_relativeSpectralSubspace (P := P)
  refine ⟨fun s ↦ Ψ (Q s, G s), hsmooth Ψ hΨ, fun s hs ↦ ?_⟩
  -- In the trivialization the normal Hessian is `Q s`.
  obtain ⟨hsymm, hinj, hN, hQN⟩ := hQ s hs
  obtain ⟨hunit, hGS, hGpos', hQS, hneg, hpos, huniq⟩ :=
    hΨp (Q s) (G s) hsymm hinj (hGsymm s hs.1) (hGpos s hs.1)
  refine ⟨hunit, hGS, hGpos', fun u v ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_,
    fun L hposL hNL hnegL hposL' ↦ huniq L hposL (fun u v ↦ ?_) (fun u hu ↦ ?_)
      (fun u hu ↦ ?_)⟩
  · rw [hN, hN]
    exact hQS u v
  · rw [← hQN] at hu ⊢
    rw [hN]
    exact hneg u hu
  · rw [← hQN] at hu ⊢
    rw [hN]
    exact hpos u hu
  -- Uniqueness: read the hypotheses on `L` through the trivialization.
  · rw [← hN, ← hN]
    exact hNL u v
  · rw [hQN] at hu ⊢
    rw [← hN]
    exact hnegL u hu
  · rw [hQN] at hu ⊢
    rw [← hN]
    exact hposL' u hu

omit [FiniteDimensional ℝ E'] [IsManifold J 1 S] [FiniteDimensional ℝ P] in
/-- A linear map into a normal space that carries the range and kernel of an idempotent `p` into
the negative and positive normal spaces for `g` intertwines `p` with the projection onto the
negative normal space along the positive one. -/
private theorem apply_eq_negativeNormalProjection_of_isIdempotentElem [IsManifold I 2 M]
    (h : i.IsNondegenerateCriticalSubmanifold f)
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)
    {s : S} {p : P →ₗ[ℝ] P} (hp : IsIdempotentElem p) (L : P →ₗ[ℝ] i.isImmersion.NormalSpace s hn)
    (hrange : ∀ x ∈ LinearMap.range p, L x ∈ h.negativeNormalSpace hn g s)
    (hker : ∀ x ∈ LinearMap.ker p, L x ∈ h.positiveNormalSpace hn g s) (u : P) :
    L (p u) = h.negativeNormalProjection hn g s (L u) := by
  have hφ := Submodule.projection_map_apply_of_mem (LinearMap.IsIdempotentElem.isCompl hp)
    (h.isCompl_negativeNormalSpace_positiveNormalSpace hn g g s) L.toAddMonoidHom hrange hker u
  rw [← h.negativeNormalProjection_def hn g s, ← LinearMap.IsIdempotentElem.eq_projection hp] at hφ
  exact hφ.symm

/-- **The projections onto the negative normal spaces are `C^k` in a normal-bundle
trivialization.** Let `i` be a nondegenerate critical submanifold of `f`, with `f` of class
`C^{k+2}` along it and `k ≤ n`, and let `g` be a fibre metric on its normal spaces, read in the
preferred normal-bundle trivialization `e` at `s₀` as a `C^k` family `G` of bilinear forms on the
fibre model `P` over a set `U`. Then over the intersection of `U` with the base set of `e` there is
a `C^k` family `p` of projections of `P` whose ranges and kernels read, through `e`, the negative
and positive normal spaces for `g`, and which reads the projection of the normal spaces onto the
negative normal spaces for `g` along the positive normal spaces for `g`. The rank of `p s` is the
Morse index of `f` at `i s`, and its nullity is the Morse index of `-f`. This identifies the family
of `exists_contMDiffOn_relativeNegativeSpectralProjection` for the fibre metric `g`. -/
theorem exists_contMDiffOn_negativeNormalProjection {k : ℕ∞ω} [IsManifold I (k + 2) M]
    (h : i.IsNondegenerateCriticalSubmanifold f)
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)
    (hk : k ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) (k + 2) f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (s₀ : S)
    {U : Set S} {G : S → P →L[ℝ] P →L[ℝ] ℝ}
    (hG : ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P →L[ℝ] ℝ) k G U)
    (hGg : haveI : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
      ∀ s ∈ U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet, ∀ u v,
      G s u v = g.inner s ((i.normalSpaceTrivialization hn hdim s₀).symm s u)
        ((i.normalSpaceTrivialization hn hdim s₀).symm s v)) :
    haveI : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
    ∃ p : S → P →L[ℝ] P,
      ContMDiffOn J 𝓘(ℝ, P →L[ℝ] P) k p (U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet) ∧
      ∀ s ∈ U ∩ (i.normalSpaceTrivialization hn hdim s₀).baseSet,
        let e := i.normalSpaceTrivialization hn hdim s₀
        IsIdempotentElem (p s) ∧
        h.negativeNormalSpace hn g s = (p s).range.map (e.symmₗ ℝ s) ∧
        h.positiveNormalSpace hn g s = (p s).ker.map (e.symmₗ ℝ s) ∧
        Module.finrank ℝ (p s).range = manifoldMorseIndex I f (i s) ∧
        Module.finrank ℝ (p s).ker = manifoldMorseIndex I (-f) (i s) ∧
        ∀ u, e.symm s (p s u) = h.negativeNormalProjection hn g s (e.symm s u) := by
  have : IsManifold I 2 M := .of_le (n := k + 2) le_add_self
  set e := i.normalSpaceTrivialization hn hdim s₀
  set V := U ∩ e.baseSet
  -- Over `V`, the family `G` is symmetric and positive definite, as the fibre metric is.
  have hGsymm (s : S) (hs : s ∈ V) (u v : P) : G s u v = G s v u := by
    rw [hGg s hs, hGg s hs, g.symm]
  have hGpos (s : S) (hs : s ∈ V) (u : P) (hu : u ≠ 0) : 0 < G s u u := by
    rw [hGg s hs, ← Trivialization.linearEquivAt_symm_apply (R := ℝ) e s hs.2]
    exact g.pos s _ ((map_ne_zero_iff _ (e.linearEquivAt ℝ s hs.2).symm.injective).2 hu)
  obtain ⟨p, hp, hprop⟩ := h.exists_contMDiffOn_relativeNegativeSpectralProjection hn
    hk hf hdim s₀ (hG.mono inter_subset_left) hGsymm hGpos
  rw [inter_assoc, inter_self] at hp hprop
  refine ⟨p, hp, fun s hs ↦ ?_⟩
  obtain ⟨hidem, hrange, hker, -, -, -, -, hrank, hnull⟩ := hprop s hs
  -- Pulled back along the inverse trivialization, the metric is `G s`.
  set L := (e.linearEquivAt ℝ s hs.2).symm
  have hL : (L : P →ₗ[ℝ] i.isImmersion.NormalSpace s hn) = e.symmₗ ℝ s :=
    e.coe_linearEquivAt_symm ℝ hs.2
  have hgL : (g.inner s).toBilinForm.compl₁₂ (L : P →ₗ[ℝ] i.isImmersion.NormalSpace s hn)
      (L : P →ₗ[ℝ] i.isImmersion.NormalSpace s hn) = (G s).toBilinForm := by
    ext u v
    rw [LinearMap.compl₁₂_apply, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.toBilinForm_apply, hGg s hs, LinearEquiv.coe_toLinearMap,
      Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_symm_apply]
  have hneg : h.negativeNormalSpace hn g s = (p s).range.map (e.symmₗ ℝ s) := by
    rw [IsCriticalSubmanifold.negativeNormalSpace_def, ← hL,
      ← LinearMap.BilinForm.map_relativeSpectralSubspace_compl₁₂ L, hgL, hL, hrange]
  have hpos : h.positiveNormalSpace hn g s = (p s).ker.map (e.symmₗ ℝ s) := by
    rw [IsCriticalSubmanifold.positiveNormalSpace_def, ← hL,
      ← LinearMap.BilinForm.map_relativeSpectralSubspace_compl₁₂ L, hgL, hL, hker]
  refine ⟨hidem, hneg, hpos, hrank, hnull, fun u ↦ ?_⟩
  rw [← e.symmₗ_apply (R := ℝ) hs.2, ← e.symmₗ_apply (R := ℝ) hs.2]
  exact h.apply_eq_negativeNormalProjection_of_isIdempotentElem hn g
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hidem) (e.symmₗ ℝ s)
    (fun x hx ↦ hneg ▸ Submodule.mem_map_of_mem hx) (fun x hx ↦ hpos ▸ Submodule.mem_map_of_mem hx)
    u

end NormedSpace

section InnerProductSpace

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The negative spectral projection in a normal-bundle trivialization.** Let `Q` be the normal
Hessian of a Morse–Bott submanifold at `s`, read in the preferred normal-bundle trivialization `e`
at `s₀`, and let `G` be a fibre metric `g` read in `e`. Then the negative spectral projection of
`Q` relative to `G` reads, through `e`, the projection of the normal space onto the negative normal
space for `g` along the positive normal space for `g`. -/
theorem normalSpaceTrivialization_symm_negativeSpectralProjection_apply [IsManifold I 2 M]
    (h : i.IsNondegenerateCriticalSubmanifold f)
        (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {s₀ s : S}
    (hs : s ∈ (i.normalSpaceTrivialization hn hdim s₀).baseSet) {Q G : P →L[ℝ] P →L[ℝ] ℝ}
    (hQ : ∀ u v, h.normalHessian hn s ((i.normalSpaceTrivialization hn hdim s₀).symm s u)
      ((i.normalSpaceTrivialization hn hdim s₀).symm s v) = Q u v)
    (hGg : ∀ u v, G u v = g.inner s ((i.normalSpaceTrivialization hn hdim s₀).symm s u)
      ((i.normalSpaceTrivialization hn hdim s₀).symm s v)) (u : P) :
    (i.normalSpaceTrivialization hn hdim s₀).symm s (Q.negativeSpectralProjection G u) =
      h.negativeNormalProjection hn g s ((i.normalSpaceTrivialization hn hdim s₀).symm s u) := by
  set e := i.normalSpaceTrivialization hn hdim s₀
  let L := e.linearEquivAt ℝ s hs
  have hL (w : P) : L.symm w = e.symm s w := Trivialization.linearEquivAt_symm_apply ..
  have hQ' (w w' : P) : Q w w' = h.normalHessian hn s (L.symm w) (L.symm w') := by
    rw [hL, hL, hQ]
  have hG' (w w' : P) : G w w' = g.inner s (L.symm w) (L.symm w') := by rw [hL, hL, hGg]
  have hne {w : P} (hw : w ≠ 0) : L.symm w ≠ 0 := (map_ne_zero_iff _ L.symm.injective).2 hw
  -- `Q` is symmetric and nondegenerate, and `G` is positive definite, as the normal Hessian and
  -- the fibre metric are.
  have hQsymm (w w' : P) : Q w w' = Q w' w := by
    rw [hQ', hQ', (h.isSymm_normalHessian hn s).eq]
  have hQinj : Injective Q := fun w w' hww' ↦ by
    have hker : L.symm (w - w') ∈ LinearMap.ker (h.normalHessian hn s) := by
      rw [LinearMap.mem_ker]
      ext x
      obtain ⟨v, rfl⟩ := L.symm.surjective x
      rw [map_sub, LinearMap.map_sub₂, LinearMap.zero_apply, ← hQ', ← hQ', hww', sub_self]
    rwa [h.ker_normalHessian hn s, Submodule.mem_bot, map_eq_zero_iff _ L.symm.injective,
      sub_eq_zero] at hker
  have hG : IsStrictlyPositive (continuousLinearMapOfBilin (𝕜 := ℝ) G) :=
    isStrictlyPositive_continuousLinearMapOfBilin_iff.mpr
      ⟨fun w w' ↦ by rw [hG', hG', g.symm], fun w hw ↦ by rw [hG']; exact g.pos s _ (hne hw)⟩
  -- `G` and `Q` are the fibre metric and the normal Hessian pulled back along `L.symm`, so `L.symm`
  -- carries their relative spectral subspaces onto those of the normal space.
  have hmap (Ω : Set ℝ) : (G.toBilinForm.relativeSpectralSubspace Q.toBilinForm Ω).map
      (L.symm : P →ₗ[ℝ] i.isImmersion.NormalSpace s hn) =
        (g.inner s).toBilinForm.relativeSpectralSubspace (h.normalHessian hn s) Ω := by
    rw [← LinearMap.BilinForm.map_relativeSpectralSubspace_compl₁₂ L.symm]
    congr 2 <;> ext w w' <;> simp [hG', hQ']
  -- So it carries the negative spectral projection, the projection onto its range along its
  -- kernel, to the projection onto the negative normal space along the positive one.
  have hidem := ContinuousLinearMap.IsIdempotentElem.toLinearMap
    (ContinuousLinearMap.isIdempotentElem_negativeSpectralProjection (q := Q) hG)
  have hrange := ContinuousLinearMap.range_negativeSpectralProjection hG hQsymm
  have hker := ContinuousLinearMap.ker_negativeSpectralProjection hG hQsymm hQinj
  rw [← hL, ← hL]
  exact h.apply_eq_negativeNormalProjection_of_isIdempotentElem hn g hidem L.symm.toLinearMap
    (fun x hx ↦ by
      rw [IsCriticalSubmanifold.negativeNormalSpace_def, ← hmap]
      exact Submodule.mem_map_of_mem (hrange ▸ hx))
    (fun x hx ↦ by
      rw [IsCriticalSubmanifold.positiveNormalSpace_def, ← hmap]
      exact Submodule.mem_map_of_mem (hker ▸ hx)) u

end InnerProductSpace

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
