/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Submersion
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Minimally degenerate critical points

Kirwan calls a function `f` on a manifold *minimally degenerate* along a piece of its critical
set when that piece is the set where `f` attains its minimum on a submanifold `Σ`, whose tangent
space at each point of the piece is a maximal subspace on which the Hessian of `f` is positive
semidefinite. This is the local condition behind Kirwan's Morse theory of the stratification by
the gradient flow of `f`, and the norm square of a moment map satisfies it.

`TauCeti.IsMinimallyDegenerateAt I f x₀` states this near a critical point `x₀`, with `Σ` cut out
as `Ψ⁻¹ S` by a map `Ψ` into a Euclidean space, smooth at `x₀` with surjective differential near
`x₀`, and a linear subspace `S`:

* near `x₀`, `f ≥ f x₀` on `Σ`;
* near `x₀`, the critical points of `f` are exactly the points of `Σ` where `f = f x₀`;
* at every critical point `y` near `x₀`, the critical Hessian of `f` is positive semidefinite on
  the tangent space `K_y = (dΨ_y)⁻¹ S` of `Σ`, and `dim K_y + ind_y f = dim M`, the largest
  dimension of such a subspace.

The condition is unchanged along a submersion `π : N → M`
(`TauCeti.isMinimallyDegenerateAt_comp_iff`): `f ∘ π` is minimally degenerate at `n₀` exactly when
`f` is at `π n₀`.

* **Pulling back** (`TauCeti.IsMinimallyDegenerateAt.comp`): `Ψ ∘ π` and `S` serve for `f ∘ π`.
  The critical points of `f ∘ π` are the points over critical points of `f`, its Hessian is the
  Hessian of `f` read through the surjection `dπ`, so it has the same Morse index, and the
  preimage of `K_y` under `dπ` gains the dimension of `ker dπ`.
* **Pushing forward** (`TauCeti.IsMinimallyDegenerateAt.of_comp`): read `f` through a local section
  `s` of `π` through `n₀`, so that `f = (f ∘ π) ∘ s` near `π n₀`. At a critical point the Hessian of
  `f ∘ π` vanishes on `ker dπ`, so `ker dπ` lies in its radical, and a maximal positive
  semidefinite subspace contains the radical
  (`QuadraticForm.radical_le_of_finrank_add_sigNeg_eq`). Hence `K` contains `ker dπ`, and
  `ds⁻¹ K` has the dimension of `K` minus that of `ker dπ`. The map `Ψ ∘ s` may fail to have
  surjective differential, since `Ψ` may vary along the fibres of `π`; following it by a
  surjection `L` with kernel `S` repairs this, and `L ∘ Ψ ∘ s` cuts out `s⁻¹ (Ψ⁻¹ S)` with the
  subspace `0`.

## Main definitions

* `TauCeti.IsMinimallyDegenerateAt I f x₀`: `f` is minimally degenerate near its critical point
  `x₀`.

## Main results

* `TauCeti.IsMinimallyDegenerateAt.comp`, `TauCeti.IsMinimallyDegenerateAt.of_comp` and
  `TauCeti.isMinimallyDegenerateAt_comp_iff`: minimal degeneracy along a submersion.
* `Diffeomorph.isMinimallyDegenerateAt_comp_iff`: minimal degeneracy is invariant under
  diffeomorphisms.

## References

* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984, §10 (minimally degenerate functions).
-/

public section

noncomputable section

open Filter Function Module Set Topology Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x₀ : M}

variable (I) in
/-- **Kirwan's minimal degeneracy near a critical point.** A real function `f` is minimally
degenerate at a critical point `x₀` when there are a map `Ψ` into a Euclidean space, smooth at
`x₀` with surjective differential at every point near `x₀`, and a linear subspace `S`, such that,
for `Σ = Ψ⁻¹ S`, near `x₀`:

* `f ≥ f x₀` on `Σ`;
* the critical points of `f` are exactly the points of `Σ` where `f = f x₀`;
* at every critical point `y`, the critical Hessian of `f` is positive semidefinite on
  `K_y = (dΨ_y)⁻¹ S`, the tangent space of `Σ`, and `dim K_y + ind_y f = dim M`, so that `K_y` is
  a maximal subspace on which the critical Hessian is positive semidefinite. -/
def IsMinimallyDegenerateAt (f : M → ℝ) (x₀ : M) : Prop :=
  mvfderiv I f x₀ = 0 ∧
    ∃ (m : ℕ) (Ψ : M → EuclideanSpace ℝ (Fin m)) (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Ψ x₀ ∧
      (∀ᶠ y in 𝓝 x₀, Surjective (mvfderiv I Ψ y)) ∧
      (∀ᶠ x in 𝓝 x₀, Ψ x ∈ S → f x₀ ≤ f x) ∧
      (∀ᶠ x in 𝓝 x₀, mvfderiv I f x = 0 ↔ Ψ x ∈ S ∧ f x = f x₀) ∧
      ∀ᶠ y in 𝓝 x₀, mvfderiv I f y = 0 →
        (∀ v : TangentSpace I y, mvfderiv I Ψ y v ∈ S → 0 ≤ criticalHessian I f y v v) ∧
        finrank ℝ (S.comap (mvfderiv I Ψ y : TangentSpace I y →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
          manifoldMorseIndex I f y = finrank ℝ E

/-- Unfolding `TauCeti.IsMinimallyDegenerateAt`. -/
theorem isMinimallyDegenerateAt_iff :
    IsMinimallyDegenerateAt I f x₀ ↔ mvfderiv I f x₀ = 0 ∧
      ∃ (m : ℕ) (Ψ : M → EuclideanSpace ℝ (Fin m)) (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
        ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Ψ x₀ ∧
        (∀ᶠ y in 𝓝 x₀, Surjective (mvfderiv I Ψ y)) ∧
        (∀ᶠ x in 𝓝 x₀, Ψ x ∈ S → f x₀ ≤ f x) ∧
        (∀ᶠ x in 𝓝 x₀, mvfderiv I f x = 0 ↔ Ψ x ∈ S ∧ f x = f x₀) ∧
        ∀ᶠ y in 𝓝 x₀, mvfderiv I f y = 0 →
          (∀ v : TangentSpace I y, mvfderiv I Ψ y v ∈ S → 0 ≤ criticalHessian I f y v v) ∧
          finrank ℝ (S.comap (mvfderiv I Ψ y : TangentSpace I y →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
            manifoldMorseIndex I f y = finrank ℝ E :=
  Iff.rfl

/-- A minimally degenerate point is a critical point. -/
theorem IsMinimallyDegenerateAt.mvfderiv_eq_zero (h : IsMinimallyDegenerateAt I f x₀) :
    mvfderiv I f x₀ = 0 :=
  h.1

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {π : N → M} {n₀ : N}

omit [I.Boundaryless] [IsManifold I ∞ M] [J.Boundaryless] [IsManifold J ∞ N] in
/-- Along a surjective differential `dπ_y`, the preimage of a subspace `K'` of `T_{π y} M` gains
the dimension of `ker dπ_y`, which is `dim N - dim M`. -/
private theorem finrank_comap_mfderiv_add_finrank {y : N} (hy : Surjective (mfderiv J I π y))
    (K' : Submodule ℝ (TangentSpace I (π y))) :
    finrank ℝ (K'.comap (mfderiv J I π y : TangentSpace J y →ₗ[ℝ] TangentSpace I (π y))) +
      finrank ℝ E = finrank ℝ K' + finrank ℝ E' := by
  -- Tangent spaces are their model spaces.
  have : FiniteDimensional ℝ (TangentSpace I (π y)) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace J y) := inferInstanceAs (FiniteDimensional ℝ E')
  have hE : finrank ℝ (TangentSpace I (π y)) = finrank ℝ E := rfl
  have hE' : finrank ℝ (TangentSpace J y) = finrank ℝ E' := rfl
  have hle := LinearMap.finrank_le_finrank_of_surjective hy
  rw [LinearMap.finrank_comap_of_surjective hy, LinearMap.finrank_ker_eq_sub_of_surjective _ hy]
  omega

omit [IsManifold J ∞ N] in
/-- **Minimal degeneracy pulls back along a submersion.** If `f` is `C²` at `π n₀` and minimally
degenerate there, and `π` is a smooth submersion at `n₀`, then `f ∘ π` is minimally degenerate at
`n₀`, with the same subspace and the map `Ψ ∘ π`. -/
theorem IsMinimallyDegenerateAt.comp (h : IsMinimallyDegenerateAt I f (π n₀))
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π n₀)) (hπ : IsSubmersionAt J I ∞ π n₀) :
    IsMinimallyDegenerateAt J (f ∘ π) n₀ := by
  obtain ⟨hcrit, m, Ψ, S, hΨ, hsurj, hmin, hiff, hhess⟩ := h
  have hT : Tendsto π (𝓝 n₀) (𝓝 (π n₀)) := hπ.contMDiffAt.continuousAt
  -- Near `n₀` the map `π` is a submersion, and near `π n₀` the map `f` is `C²` and `Ψ` is `C¹`.
  have hsub : ∀ᶠ y in 𝓝 n₀, IsSubmersionAt J I ∞ π y := isOpen_isSubmersionAt.mem_nhds hπ
  have hf2 : ∀ᶠ y in 𝓝 n₀, ContMDiffAt I 𝓘(ℝ) 2 f (π y) :=
    hT.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf)
  have hΨ1 : ∀ᶠ y in 𝓝 n₀, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 Ψ (π y) :=
    hT.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hΨ.of_le (by simp)))
  have hdΨ (y : N) (hy : IsSubmersionAt J I ∞ π y)
      (hΨy : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 Ψ (π y)) :
      mvfderiv J (Ψ ∘ π) y = (mvfderiv I Ψ (π y)).comp (mfderiv J I π y) :=
    mvfderiv_comp y (hΨy.mdifferentiableAt one_ne_zero)
      (hy.contMDiffAt.mdifferentiableAt (by simp))
  refine ⟨(hπ.mvfderiv_comp_eq_zero_iff (by simp) (hf.mdifferentiableAt two_ne_zero)).2 hcrit, m,
    Ψ ∘ π, S, hΨ.comp n₀ hπ.contMDiffAt, ?_, hT.eventually hmin, ?_, ?_⟩
  · filter_upwards [hsub, hΨ1, hT.eventually hsurj] with y hy hΨy hsy
    rw [hdΨ y hy hΨy, ContinuousLinearMap.coe_comp]
    exact hsy.comp (hy.surjective_mfderiv (by simp))
  · filter_upwards [hsub, hf2, hT.eventually hiff] with y hy hfy hiffy
    rw [hy.mvfderiv_comp_eq_zero_iff (by simp) (hfy.mdifferentiableAt two_ne_zero), hiffy]
    rfl
  · filter_upwards [hsub, hf2, hΨ1, hT.eventually hhess] with y hy hfy hΨy hhy hcy
    have hcy' := (hy.mvfderiv_comp_eq_zero_iff (by simp) (hfy.mdifferentiableAt two_ne_zero)).1 hcy
    obtain ⟨hpsd, hdim⟩ := hhy hcy'
    have hπ2 : ContMDiffAt J I 2 π y := hy.contMDiffAt.of_le (by simp)
    have hreg : IsRegularPoint J I π y := isRegularPoint_iff.2 (hy.surjective_mfderiv (by simp))
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · rw [criticalHessian_comp_apply rfl hfy hπ2 (mem_criticalPoints.2 hcy')]
      refine hpsd _ ?_
      rwa [hdΨ y hy hΨy] at hv
    · rw [hreg.manifoldMorseIndex_comp hfy hπ2 (mem_criticalPoints.2 hcy'), hdΨ y hy hΨy,
        ContinuousLinearMap.toLinearMap_comp, Submodule.comap_comp]
      have := finrank_comap_mfderiv_add_finrank (hy.surjective_mfderiv (by simp))
        (S.comap (mvfderiv I Ψ (π y) : TangentSpace I (π y) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))
      omega

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J ∞ N] in
/-- If `dπ ∘ dσ = id` at `x`, then `w - dσ (dπ w)` lies in `ker dπ` for every tangent vector `w`
at `σ x`. -/
private theorem sub_mfderiv_comp_mem_ker {σ : M → N} {x : M}
    (hdσ : ∀ v : TangentSpace I x, mfderiv J I π (σ x) (mfderiv I J σ x v) = v)
    (w : TangentSpace J (σ x)) :
    w - mfderiv I J σ x (mfderiv J I π (σ x) w) ∈
      LinearMap.ker (mfderiv J I π (σ x) :
        TangentSpace J (σ x) →ₗ[ℝ] TangentSpace I (π (σ x))) := by
  rw [LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.2 (hdσ _).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J ∞ N] in
/-- A step of `TauCeti.IsMinimallyDegenerateAt.of_comp`: if `dπ ∘ dσ = id` at `x` and
`K = dΨ⁻¹ S` contains `ker dπ`, then for a surjection `L` with kernel `S` the map `L ∘ Ψ ∘ σ` has
surjective differential at `x`. -/
private theorem surjective_mvfderiv_comp_comp {m k : ℕ} {σ : M → N}
    {Ψ : N → EuclideanSpace ℝ (Fin m)} {S : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)} (hLs : Surjective L)
    (hLker : LinearMap.ker (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) = S)
    {x : M} (hdσ : ∀ v : TangentSpace I x, mfderiv J I π (σ x) (mfderiv I J σ x v) = v)
    (hσd : MDifferentiableAt I J σ x)
    (hΨ : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Ψ (σ x))
    (hsurj : Surjective (mvfderiv J Ψ (σ x)))
    (hK : LinearMap.ker (mfderiv J I π (σ x) : TangentSpace J (σ x) →ₗ[ℝ] TangentSpace I (π (σ x)))
      ≤ S.comap (mvfderiv J Ψ (σ x) : TangentSpace J (σ x) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) :
    Surjective (mvfderiv I (L ∘ Ψ ∘ σ) x) := by
  intro z
  obtain ⟨u, rfl⟩ := hLs z
  obtain ⟨w, rfl⟩ := hsurj u
  let v : TangentSpace I x := mfderiv J I π (σ x) w
  refine ⟨v, ?_⟩
  -- `w - dσ (dπ w)` lies in `ker dπ ⊆ K`, so `L ∘ dΨ` does not distinguish it from `0`.
  have h0 := Submodule.mem_comap.1 (hK (sub_mfderiv_comp_mem_ker hdσ w))
  rw [← hLker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_sub,
    sub_eq_zero] at h0
  rw [L.mvfderiv_comp_apply (hΨ.comp x hσd), mvfderiv_comp_apply x hΨ hσd]
  exact h0.symm

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A step of `TauCeti.IsMinimallyDegenerateAt.of_comp`: at a critical point `x` of `f` with
`π (σ x) = x` and `dπ ∘ dσ = id`, if a subspace `K ⊇ ker dπ` of `T_{σ x} N` satisfies
`dim K + ind (f ∘ π) = dim N`, then `dσ⁻¹ K` satisfies `dim (dσ⁻¹ K) + ind f = dim M`. -/
private theorem finrank_comap_add_manifoldMorseIndex_eq {σ : M → N} {x : M}
    (hσx : π (σ x) = x) (hdσ : ∀ v : TangentSpace I x, mfderiv J I π (σ x) (mfderiv I J σ x v) = v)
    (hs : IsSubmersionAt J I ∞ π (σ x)) (hfx : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcx : mvfderiv I f x = 0) {K : Submodule ℝ (TangentSpace J (σ x))}
    (hK : LinearMap.ker (mfderiv J I π (σ x) :
      TangentSpace J (σ x) →ₗ[ℝ] TangentSpace I (π (σ x))) ≤ K)
    (hdim : finrank ℝ K + manifoldMorseIndex J (f ∘ π) (σ x) = finrank ℝ E') :
    finrank ℝ (K.comap (mfderiv I J σ x : TangentSpace I x →ₗ[ℝ] TangentSpace J (σ x))) +
      manifoldMorseIndex I f x = finrank ℝ E := by
  -- `K` is the preimage of `dσ⁻¹ K` under `dπ`, since `w - dσ (dπ w) ∈ ker dπ ⊆ K`.
  have hsub (w : TangentSpace J (σ x)) : w - mfderiv I J σ x (mfderiv J I π (σ x) w) ∈ K :=
    hK (sub_mfderiv_comp_mem_ker hdσ w)
  have hiff (w : TangentSpace J (σ x)) :
      w ∈ K ↔ mfderiv I J σ x (mfderiv J I π (σ x) w) ∈ K :=
    ⟨fun hw ↦ by simpa using K.sub_mem hw (hsub w), fun hw ↦ by simpa using K.add_mem hw (hsub w)⟩
  have hKeq : K = (K.comap (mfderiv I J σ x : TangentSpace I x →ₗ[ℝ] TangentSpace J (σ x))).comap
      (mfderiv J I π (σ x) : TangentSpace J (σ x) →ₗ[ℝ] TangentSpace I (π (σ x))) :=
    Submodule.ext hiff
  have hsurjπ := hs.surjective_mfderiv (by simp)
  have h1 : finrank ℝ K + finrank ℝ E = finrank ℝ (K.comap (mfderiv I J σ x :
      TangentSpace I x →ₗ[ℝ] TangentSpace J (σ x))) + finrank ℝ E' := by
    conv_lhs => rw [hKeq]
    -- `dσ⁻¹ K` is a subspace of `T_x M`, which is `T_{π (σ x)} M`: both tangent spaces are `E`.
    exact finrank_comap_mfderiv_add_finrank hsurjπ _
  have h4 : manifoldMorseIndex J (f ∘ π) (σ x) = manifoldMorseIndex I f x := by
    rw [(isRegularPoint_iff.2 hsurjπ).manifoldMorseIndex_comp (by rw [hσx]; exact hfx)
      (hs.contMDiffAt.of_le (by simp)) (mem_criticalPoints.2 (by rw [hσx]; exact hcx)), hσx]
  omega

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The pointwise step of `TauCeti.IsMinimallyDegenerateAt.of_comp`, at a critical point `x` of `f`
read through a local section `σ` of `π` with `π ∘ σ = id` near `x`. For a surjection `L` with
kernel `S`, the map `L ∘ Ψ ∘ σ` has surjective differential at `x`, and the preimage of `0` under
it is a maximal subspace on which the critical Hessian of `f` is positive semidefinite. -/
private theorem of_comp_aux {m k : ℕ} {σ : M → N} {Ψ : N → EuclideanSpace ℝ (Fin m)}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)} (hLs : Surjective L)
    (hLker : LinearMap.ker (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) = S)
    {x : M} (hπσ : ∀ᶠ y in 𝓝 x, π (σ y) = y) (hs : IsSubmersionAt J I ∞ π (σ x))
    (hσ : ContMDiffAt I J ∞ σ x) (hfx : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hΨ : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Ψ (σ x))
    (hsurj : Surjective (mvfderiv J Ψ (σ x))) (hcx : mvfderiv I f x = 0)
    (hpsd : ∀ v, mvfderiv J Ψ (σ x) v ∈ S → 0 ≤ criticalHessian J (f ∘ π) (σ x) v v)
    (hdim : finrank ℝ (S.comap (mvfderiv J Ψ (σ x) :
        TangentSpace J (σ x) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
      manifoldMorseIndex J (f ∘ π) (σ x) = finrank ℝ E') :
    Surjective (mvfderiv I (L ∘ Ψ ∘ σ) x) ∧
      (∀ v, mvfderiv I (L ∘ Ψ ∘ σ) x v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) →
        0 ≤ criticalHessian I f x v v) ∧
      finrank ℝ ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))).comap
          (mvfderiv I (L ∘ Ψ ∘ σ) x : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin k))) +
        manifoldMorseIndex I f x = finrank ℝ E := by
  have hσx : π (σ x) = x := hπσ.self_of_nhds
  have hσd : MDifferentiableAt I J σ x := hσ.mdifferentiableAt (by simp)
  have hπ2 : ContMDiffAt J I 2 π (σ x) := hs.contMDiffAt.of_le (by simp)
  have hfπ : ContMDiffAt I 𝓘(ℝ) 2 f (π (σ x)) := by rw [hσx]; exact hfx
  -- `π ∘ σ = id` near `x`, so `dπ ∘ dσ = id` and `f = (f ∘ π) ∘ σ` near `x`.
  have hdσ (v : TangentSpace I x) : mfderiv J I π (σ x) (mfderiv I J σ x v) = v := by
    have h1 : mfderiv I I (π ∘ σ) x = mfderiv I I id x := Filter.EventuallyEq.mfderiv_eq hπσ
    rw [mfderiv_comp x (hs.contMDiffAt.mdifferentiableAt (by simp)) hσd, mfderiv_id] at h1
    exact congr($h1 v)
  have hcπ : π (σ x) ∈ criticalPoints I f := by rw [hσx]; exact mem_criticalPoints.2 hcx
  have hcF : σ x ∈ criticalPoints J (f ∘ π) :=
    ((isRegularPoint_iff.2 (hs.surjective_mfderiv (by simp))).mem_criticalPoints_comp_iff
      (hs.contMDiffAt.mdifferentiableAt (by simp)) (hfπ.mdifferentiableAt two_ne_zero)).2 hcπ
  have hK := ker_mfderiv_le_of_finrank_add_manifoldMorseIndex_eq hπ2 hfπ hcπ hpsd hdim
  -- The differential of `L ∘ Ψ ∘ σ` vanishes on `v` exactly when `dσ v ∈ K`.
  have hmem (v : TangentSpace I x) : mvfderiv I (L ∘ Ψ ∘ σ) x v = 0 ↔
      mfderiv I J σ x v ∈ S.comap (mvfderiv J Ψ (σ x) : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
    rw [L.mvfderiv_comp_apply (hΨ.comp x hσd), mvfderiv_comp_apply x hΨ hσd, Submodule.mem_comap,
      ← hLker, LinearMap.mem_ker]
    rfl
  refine ⟨surjective_mvfderiv_comp_comp hLs hLker hdσ hσd hΨ hsurj hK, fun v hv ↦ ?_, ?_⟩
  · rw [Submodule.mem_bot, hmem] at hv
    rw [criticalHessian_congr_of_eventuallyEq
        (show f =ᶠ[𝓝 x] (f ∘ π) ∘ σ from hπσ.mono fun y hy ↦ by simp [hy]),
      criticalHessian_comp_apply rfl (hfπ.comp (σ x) hπ2) (hσ.of_le (by simp)) hcF]
    exact hpsd _ hv
  · have hcomap : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))).comap
        (mvfderiv I (L ∘ Ψ ∘ σ) x : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) =
          (S.comap (mvfderiv J Ψ (σ x) : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin m))).comap
            (mfderiv I J σ x : TangentSpace I x →ₗ[ℝ] TangentSpace J (σ x)) :=
      Submodule.ext fun v ↦ by rw [Submodule.mem_comap, Submodule.mem_bot]; exact hmem v
    rw [hcomap]
    exact finrank_comap_add_manifoldMorseIndex_eq hσx hdσ hs hfx hcx hK hdim

/-- A step of `TauCeti.IsMinimallyDegenerateAt.of_comp`: a subspace `S` of a Euclidean space is
the kernel of a continuous linear surjection `L` onto a Euclidean space, `V → V ⧸ S ≅ ℝᵏ`. -/
private theorem exists_surjective_ker_eq {m : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    ∃ (k : ℕ) (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)), Surjective L ∧
      LinearMap.ker (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) = S := by
  let e := LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin m) ⧸ S)
    (EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m) ⧸ S))))
    finrank_euclideanSpace_fin.symm
  refine ⟨_, LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ S.mkQ),
    e.surjective.comp S.mkQ_surjective, ?_⟩
  rw [LinearMap.coe_toContinuousLinearMap, LinearMap.ker_comp, LinearEquiv.ker,
    Submodule.comap_bot, Submodule.ker_mkQ]

/-- **Minimal degeneracy descends along a submersion.** If `π` is a smooth submersion at `n₀`, `f`
is `C²` at `π n₀` and `f ∘ π` is minimally degenerate at `n₀`, then `f` is minimally degenerate at
`π n₀`. For a local section `σ` of `π` through `n₀` and a surjection `L` with kernel `S`, the map
`L ∘ Ψ ∘ σ` serves, with the subspace `0`. -/
theorem IsMinimallyDegenerateAt.of_comp (h : IsMinimallyDegenerateAt J (f ∘ π) n₀)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π n₀)) (hπ : IsSubmersionAt J I ∞ π n₀) :
    IsMinimallyDegenerateAt I f (π n₀) := by
  obtain ⟨hcrit, m, Ψ, S, hΨ, hsurj, hmin, hiff, hhess⟩ := h
  obtain ⟨U, hU, hn₀U, σ, hσn₀, hσ, hπσ⟩ := hπ.exists_contMDiffOn_section
  obtain ⟨k, L, hLs, hLker⟩ := exists_surjective_ker_eq S
  have hUx : U ∈ 𝓝 (π n₀) := hU.mem_nhds hn₀U
  have hσc : Tendsto σ (𝓝 (π n₀)) (𝓝 n₀) := by
    simpa [hσn₀] using (hσ.continuousOn.continuousAt hUx).tendsto
  -- Near `π n₀`: `π ∘ σ = id`, `π` is a submersion at `σ x`, `f` is `C²` and `Ψ` is `C¹` at `σ x`.
  have hsub := hσc.eventually (isOpen_isSubmersionAt.mem_nhds hπ)
  have hf2 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  have hΨ1 := hσc.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hΨ.of_le (by simp)))
  have hcritpt : ∀ᶠ x in 𝓝 (π n₀), mvfderiv I f x = 0 →
      Surjective (mvfderiv I (L ∘ Ψ ∘ σ) x) ∧
      (∀ v, mvfderiv I (L ∘ Ψ ∘ σ) x v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) →
        0 ≤ criticalHessian I f x v v) ∧
      finrank ℝ ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))).comap
          (mvfderiv I (L ∘ Ψ ∘ σ) x : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin k))) +
        manifoldMorseIndex I f x = finrank ℝ E := by
    filter_upwards [hUx, hsub, hf2, hΨ1, hσc.eventually hsurj, hσc.eventually hhess] with
      x hx hs hfx hΨx hsx hhx hcx
    have hcF := (hs.mvfderiv_comp_eq_zero_iff (by simp)
      (by rw [hπσ x hx]; exact hfx.mdifferentiableAt two_ne_zero)).2 (by rwa [hπσ x hx])
    exact of_comp_aux hLs hLker (eventually_of_mem (hU.mem_nhds hx) hπσ) hs
      (hσ.contMDiffAt (hU.mem_nhds hx)) hfx (hΨx.mdifferentiableAt one_ne_zero) hsx hcx
      (hhx hcF).1 (hhx hcF).2
  have hcrit₀ : mvfderiv I f (π n₀) = 0 :=
    (hπ.mvfderiv_comp_eq_zero_iff (by simp) (hf.mdifferentiableAt two_ne_zero)).1 hcrit
  have hΨM : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (L ∘ Ψ ∘ σ) (π n₀) :=
    L.contMDiff.contMDiffAt.comp _ ((hσn₀ ▸ hΨ).comp _ (hσ.contMDiffAt hUx))
  refine ⟨hcrit₀, k, L ∘ Ψ ∘ σ, ⊥, hΨM, ?_, ?_, ?_, hcritpt.mono fun x hx hcx ↦ (hx hcx).2⟩
  · -- The differential is onto at `π n₀`, hence near it.
    exact ((isRegularPoint_iff_surjective_mvfderiv.2 (hcritpt.self_of_nhds hcrit₀).1
      ).eventually_isRegularPoint hΨM (by simp)).mono fun _ hy ↦
        isRegularPoint_iff_surjective_mvfderiv.1 hy
  · filter_upwards [hUx, hσc.eventually hmin] with x hx hmx hΨx
    have hS : Ψ (σ x) ∈ S := by
      rw [← hLker, LinearMap.mem_ker]
      exact (Submodule.mem_bot ℝ).1 hΨx
    simpa [hπσ x hx] using hmx hS
  · filter_upwards [hUx, hsub, hf2, hσc.eventually hiff] with x hx hs hfx hix
    have hcx : mvfderiv J (f ∘ π) (σ x) = 0 ↔ mvfderiv I f x = 0 := by
      rw [hs.mvfderiv_comp_eq_zero_iff (by simp)
        (by rw [hπσ x hx]; exact hfx.mdifferentiableAt two_ne_zero), hπσ x hx]
    rw [← hcx, hix, ← hLker]
    simp [hπσ x hx]

/-- **Minimal degeneracy along a submersion.** If `π` is a smooth submersion at `n₀` and `f` is
`C²` at `π n₀`, then `f ∘ π` is minimally degenerate at `n₀` exactly when `f` is minimally
degenerate at `π n₀`. -/
theorem isMinimallyDegenerateAt_comp_iff (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π n₀))
    (hπ : IsSubmersionAt J I ∞ π n₀) :
    IsMinimallyDegenerateAt J (f ∘ π) n₀ ↔ IsMinimallyDegenerateAt I f (π n₀) :=
  ⟨fun h ↦ h.of_comp hf hπ, fun h ↦ h.comp hf hπ⟩

/-- **Minimal degeneracy is invariant under diffeomorphisms.** For a smooth diffeomorphism `Φ` and
a function `f` which is `C²` at `Φ x`, the function `f ∘ Φ` is minimally degenerate at `x` exactly
when `f` is minimally degenerate at `Φ x`. -/
theorem _root_.Diffeomorph.isMinimallyDegenerateAt_comp_iff (Φ : N ≃ₘ⟮J, I⟯ M) {x : N}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (Φ x)) :
    IsMinimallyDegenerateAt J (f ∘ Φ) x ↔ IsMinimallyDegenerateAt I f (Φ x) :=
  TauCeti.isMinimallyDegenerateAt_comp_iff hf
    ((Φ.isLocalDiffeomorph.isSubmersion (by simp)).isSubmersionAt x)

end TauCeti
