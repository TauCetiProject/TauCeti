/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Induced connections preserve complex-multilinear forms

Let `V` and `W` be vector bundles over a manifold `M` with connections `∇`, and let `J_V` and
`J_W` be sections of `End(V)` and `End(W)` that commute with `∇`, that is, parallel endomorphisms.
A section `A` of the bundle of continuous multilinear maps `(V x)^ι → W x` *intertwines* `J_V`
with `J_W` in every slot when

`A(u₁, …, J_V uᵢ, …, uₖ) = J_W A(u₁, …, uₖ)` for every slot `i`.

This file shows that the connection induced on multilinear maps
(`CovariantDerivative.continuousMultilinearMap`) and on alternating maps
(`CovariantDerivative.continuousAlternatingMap`) preserves this condition: if `A` intertwines
`J_V` with `J_W` near `x`, then so does `∇_v A` at `x`
(`CovariantDerivative.continuousMultilinearMap_apply_update_apply`,
`CovariantDerivative.continuousAlternatingMap_apply_update_apply`). The proof evaluates
`∇_v A` on the family of sections obtained by replacing the `i`-th section `sᵢ` by `J_V sᵢ`.
In the evaluation rule
`(∇_v A)(s₁, …, sₖ) = ∇_v (A(s₁, …, sₖ)) - ∑ⱼ A(s₁, …, ∇_v sⱼ, …, sₖ)`, the first term is
`∇_v (J_W A(s)) = J_W ∇_v (A(s))`, the term `j = i` is `A(…, J_V ∇_v sᵢ, …)` because `J_V` is
parallel, and every term moves `J_V` out of the slot `i` as `J_W`.

**Complex forms and the canonical line.** The case of interest is a real vector bundle `V` with
a complex structure `J`, and `W` the trivial bundle `M × ℂ` with its flat connection `d`
(`CovariantDerivative.trivial`), for which multiplication by `i` is parallel
(`CovariantDerivative.trivial_comp_apply`). The `ℂ`-valued real alternating forms that intertwine
`J` with `i` are the forms that are complex multilinear on `(V, J)`. For an arbitrary connection
`∇` on `V`, its complex-linear part `∇ᶜ = ∇ - (1 / 2) J (∇J)`
(`CovariantDerivative.complexLinearPart`) makes `J` parallel, so the connection that `∇ᶜ` and `d`
induce on `ℂ`-valued alternating forms preserves the complex-multilinear forms
(`CovariantDerivative.complexLinearPart_continuousAlternatingMap_apply_update_apply`). In degree
`k` these are the forms of type `(k, 0)` on `(V, J)`. In the top complex degree `k = n`, for `V`
of real rank `2 n`, they form the canonical line `K = Λ^{n,0}`, so `∇ᶜ` induces a connection on
`K`. For the tangent bundle of an almost Hermitian manifold, with `∇` the Levi-Civita connection,
`∇ᶜ` is the first canonical Hermitian connection, which also induces Taubes's canonical connection
`A₀` on the anticanonical line `K⁻¹` of a symplectic four-manifold (Taubes, *The Seiberg–Witten
invariants and symplectic forms*; *SW ⇒ Gr*, §1(c)). Its identification with the determinant
connection of the canonical `Spinᶜ` structure, for which `D_(A₀) u₀ = 0`, is not made here.

No integrability of `J`, no metric and no torsion condition on `∇` are needed.

## Main results

* `CovariantDerivative.continuousMultilinearMap_apply_update_apply`: the induced connection on
  multilinear maps preserves sections intertwining parallel endomorphisms.
* `CovariantDerivative.continuousAlternatingMap_apply_update_apply`: the same for alternating
  maps.
* `CovariantDerivative.trivial_comp_apply`: the flat connections of trivial bundles commute with
  constant linear maps, so multiplication by `i` on `M × ℂ` is parallel.
* `CovariantDerivative.complexLinearPart_continuousAlternatingMap_apply_update_apply`: the
  connection induced by the complex-linear part `∇ᶜ` of a connection on `ℂ`-valued alternating
  forms preserves the forms that are complex multilinear on `(V, J)`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Chapter IX,
  Section 3 (almost complex connections).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1
  (1994), 809–822.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c).
-/

public section

noncomputable section

open Bundle FiberBundle Function Filter
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

section Trivial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The flat connection commutes with constant linear maps.** For a section `t : M → F` of
`M × F` differentiable at `x` and a fixed continuous linear map `L : F → G`, the flat connections
`d` of `M × F` and `M × G` satisfy `d (L ∘ t) = L (d t)` at `x`. For `F = G = ℂ` over `ℝ` and `L`
multiplication by `i`, this says that the complex structure of `M × ℂ` is parallel. -/
theorem trivial_comp_apply {t : Π x : M, Bundle.Trivial M F x} {x : M}
    (ht : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F (E := Bundle.Trivial M F) y (t y)) x)
    (L : F →L[𝕜] G) (v : TangentSpace I x) :
    trivial G (L ∘ t) x v = L (trivial F t x v) := by
  rw [Bundle.Trivial.mdifferentiableAt_section_iff] at ht
  simp only [trivial_apply, mvfderiv]
  rw [(L.hasMFDerivAt.comp x ht.hasMFDerivAt).mfderiv]
  rfl

end Trivial

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  {ι : Type*} [Fintype ι]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
  {JV : Π x : M, V x →L[𝕜] V x} {JW : Π x : M, W x →L[𝕜] W x}

/-- **The induced connection on multilinear maps preserves intertwining sections.** Let `J_V` and
`J_W` be endomorphisms of `V` and `W` that commute with the connections at `x`, with `J_V`
differentiable at `x`. If a section `A` of the bundle of continuous multilinear maps, differentiable
at `x`, satisfies `A(u₁, …, J_V uᵢ, …, uₖ) = J_W A(u₁, …, uₖ)` in every slot near `x`, then so
does its covariant derivative `∇_v A` at `x`. -/
theorem continuousMultilinearMap_apply_update_apply [DecidableEq ι]
    {A : Π x : M, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V x) (W x)} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G))
      (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
        (E := fun z ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V z) (W z)) y (A y)) x)
    (hJV : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
      (E := fun z ↦ V z →L[𝕜] V z) y (JV y)) x)
    (hcovV : ∀ {s : Π x : M, V x}, MDiffAt (T% s) x → ∀ v : TangentSpace I x,
      covV (fun y ↦ JV y (s y)) x v = JV x (covV s x v))
    (hcovW : ∀ {t : Π x : M, W x}, MDiffAt (T% t) x → ∀ v : TangentSpace I x,
      covW (fun y ↦ JW y (t y)) x v = JW x (covW t x v))
    (hAJ : ∀ᶠ y in 𝓝 x, ∀ (u : ι → V y) (i : ι), A y (update u i (JV y (u i))) = JW y (A y u))
    (v : TangentSpace I x) (u : ι → V x) (i : ι) :
    covV.continuousMultilinearMap ι covW A x v (update u i (JV x (u i))) =
      JW x (covV.continuousMultilinearMap ι covW A x v u) := by
  -- Extend `u` to sections `s`, and replace the `i`-th section by `J_V sᵢ`.
  set s : ι → Π y : M, V y := fun k ↦ extend F (u k)
  have hs : ∀ k, MDiffAt (T% (s k)) x := fun k ↦ mdifferentiableAt_extend ..
  set s' : ι → Π y : M, V y := update s i fun y ↦ JV y (s i y)
  have hs' : ∀ k, MDiffAt (T% (s' k)) x := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simpa [s'] using hJV.clm_bundle_apply (hs k)
    · simpa [s', hki] using hs k
  have hs'y (y : M) : (fun k ↦ s' k y) = update (fun k ↦ s k y) i (JV y (s i y)) := by
    funext k
    rcases eq_or_ne k i with rfl | hki <;> simp [s', *]
  have hsx : (fun k ↦ s k x) = u := funext fun k ↦ by simp [s]
  have hs'x : (fun k ↦ s' k x) = update u i (JV x (u i)) := by
    rw [hs'y, hsx]
    simp [s]
  -- The first term of the evaluation rule: `∇_v (A(s')) = J_W ∇_v (A(s))`.
  have hfirst : covW (fun y ↦ A y (fun k ↦ s' k y)) x v =
      JW x (covW (fun y ↦ A y (fun k ↦ s k y)) x v) := by
    have hev : ∀ᶠ y in 𝓝 x, A y (fun k ↦ s' k y) = JW y (A y (fun k ↦ s k y)) := by
      filter_upwards [hAJ] with y hy
      rw [hs'y, hy]
    rw [covW.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
      (hA.continuousMultilinearMap_bundle_apply hs') hev,
      hcovW (hA.continuousMultilinearMap_bundle_apply hs)]
  -- Each term of the sum moves `J_V` out of the slot `i` as `J_W`.
  have hterm (k : ι) :
      A x (update (update u i (JV x (u i))) k (covV (s' k) x v)) =
        JW x (A x (update u k (covV (s k) x v))) := by
    rcases eq_or_ne k i with rfl | hki
    · have hJs : covV (s' k) x v = JV x (covV (s k) x v) := by
        simpa [s'] using hcovV (hs k) v
      have hupd : update (update u k (JV x (u k))) k (JV x (covV (s k) x v)) =
          update (update u k (covV (s k) x v)) k
            (JV x (update u k (covV (s k) x v) k)) := by simp
      rw [hJs, hupd, hAJ.self_of_nhds]
    · have hs'k : s' k = s k := by simp [s', hki]
      have hupd : update (update u i (JV x (u i))) k (covV (s k) x v) =
          update (update u k (covV (s k) x v)) i
            (JV x (update u k (covV (s k) x v) i)) := by
        rw [update_comm hki.symm, update_of_ne hki.symm]
      rw [hs'k, hupd, hAJ.self_of_nhds]
  have h := continuousMultilinearMap_apply covV covW hA hs' v
  rw [hs'x] at h
  rw [h, hfirst, Finset.sum_congr rfl fun k _ ↦ hterm k, ← map_sum, ← map_sub,
    continuousMultilinearMap_apply_eq_extend covV covW hA]

/-- **The induced connection on alternating maps preserves intertwining sections.** Let `J_V` and
`J_W` be endomorphisms of `V` and `W` that commute with the connections at `x`, with `J_V`
differentiable at `x`. If a section `A` of the bundle of continuous alternating maps,
differentiable at `x`, satisfies `A(u₁, …, J_V uᵢ, …, uₖ) = J_W A(u₁, …, uₖ)` in every slot near
`x`, then so does its covariant derivative `∇_v A` at `x`. -/
theorem continuousAlternatingMap_apply_update_apply [DecidableEq ι]
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (hJV : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
      (E := fun z ↦ V z →L[𝕜] V z) y (JV y)) x)
    (hcovV : ∀ {s : Π x : M, V x}, MDiffAt (T% s) x → ∀ v : TangentSpace I x,
      covV (fun y ↦ JV y (s y)) x v = JV x (covV s x v))
    (hcovW : ∀ {t : Π x : M, W x}, MDiffAt (T% t) x → ∀ v : TangentSpace I x,
      covW (fun y ↦ JW y (t y)) x v = JW x (covW t x v))
    (hAJ : ∀ᶠ y in 𝓝 x, ∀ (u : ι → V y) (i : ι), A y (update u i (JV y (u i))) = JW y (A y u))
    (v : TangentSpace I x) (u : ι → V x) (i : ι) :
    covV.continuousAlternatingMap ι covW A x v (update u i (JV x (u i))) =
      JW x (covV.continuousAlternatingMap ι covW A x v u) := by
  have h := toContinuousMultilinearMap_continuousAlternatingMap_apply covV covW hA v
  have key := continuousMultilinearMap_apply_update_apply covV covW
    (A := fun y ↦ (A y).toContinuousMultilinearMap) hA.toContinuousMultilinearMap_bundle hJV
    hcovV hcovW (by simpa using hAJ) v u i
  rw [← h] at key
  simpa using key

end General

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  {ι : Type*} [Fintype ι]
  (cov : CovariantDerivative I F V) {J : Π x : M, V x →L[ℝ] V x}

/-- **The complex-linear part of a connection preserves complex-multilinear forms.** Let `J` be a
complex structure on `V`, differentiable at `x`, and `∇ᶜ` the complex-linear part of a connection
`∇` on `V`. If a `ℂ`-valued alternating form `A` on `V`, differentiable at `x`, is complex
multilinear on `(V, J)` near `x`, that is `A(u₁, …, J uᵢ, …, uₖ) = i A(u₁, …, uₖ)` in every slot,
then so is its covariant derivative at `x` for the connection induced by `∇ᶜ` and the flat
connection on `M × ℂ`. In the top complex degree these forms are the canonical line `Λ^{n,0}` of
`(V, J)`, so `∇ᶜ` induces a connection on it. -/
theorem complexLinearPart_continuousAlternatingMap_apply_update_apply [DecidableEq ι]
    {A : Π x : M, V x [⋀^ι]→L[ℝ] Bundle.Trivial M ℂ x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] ℂ))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] ℂ)
        (E := fun z ↦ V z [⋀^ι]→L[ℝ] Bundle.Trivial M ℂ z) y (A y)) x)
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y))
    (hAJ : ∀ᶠ y in 𝓝 x, ∀ (u : ι → V y) (i : ι),
      A y (update u i (J y (u i))) = Complex.I * A y u)
    (v : TangentSpace I x) (u : ι → V x) (i : ι) :
    (cov.complexLinearPart J).continuousAlternatingMap ι (trivial ℂ) A x v
        (update u i (J x (u i))) =
      Complex.I * (cov.complexLinearPart J).continuousAlternatingMap ι (trivial ℂ) A x v u :=
  continuousAlternatingMap_apply_update_apply (cov.complexLinearPart J) (trivial ℂ)
    (JW := fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ ℂ) hA hJ
    (fun hs v ↦ complexLinearPart_apply_comm hJ hJ2 hs v)
    (fun ht v ↦ trivial_comp_apply ht _ v) hAJ v u i

end Complex

end CovariantDerivative
