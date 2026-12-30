/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Pullback
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Tendsto
import TauCeti.Topology.VectorBundle.Tendsto.Rescale

/-!
# Pullbacks of closed cones of covectors are closed

Let `f : X → Y` be a `C¹` map of real manifolds, `Y` of finite dimension, and let `Γ` be a cone of
covectors of `Y`, closed in the complement of the zero section. If no covector of `Γ` is conormal to
`f`, that is, `η ∘ D f(x) ≠ 0` for `(f x, η) ∈ Γ`, then the pullback

`f^* Γ = {(x, η ∘ D f(x)) | (f x, η) ∈ Γ}`

(`ContMDiffMap.covectorPullback`) is again closed in the complement of the zero section
(`ContMDiffMap.isOpen_diff_covectorPullback`). Together with
`ContMDiffMap.smul_mem_covectorPullback` and `ContMDiffMap.ne_zero_of_mem_covectorPullback`, this
shows that `f^* Γ` satisfies the conditions imposed on `Γ`, so that it can be pulled back again.

This is the manifold version of `TauCeti.isOpen_diff_covectorPullback_of_leftInverse`, and holds
without a left inverse of `f`. Closedness is stated as openness of the set of nonzero covectors
outside the cone.

## The argument

Suppose that covectors `ηᵢ ∘ D f(xᵢ)` of `f^* Γ` converge to a nonzero covector `ξ` at `x`. The
`ηᵢ` need not be bounded, but along an ultrafilter, and after rescaling by positive factors, they
converge to a nonzero covector `η` at `f x` (`Bundle.exists_tendsto_mk_smul`), which lies in `Γ`
because `Γ` is a closed cone. Then `η ∘ D f(x)` is not zero, and `ξ` is a positive multiple of it
(`Bundle.exists_pos_tendsto_and_eq_smul`).

Both assumptions on `Γ` are needed. For `f(x) = x²` on the line, every covector at `f(0) = 0` is
conormal to `f`; if `Γ` is the cone of all covectors `η > 0`, the pullback contains `(x, 1)` for
`x > 0` but not `(0, 1)`. For the same `f`, the set `Γ = {(y, y^(-1/2)) | y > 0}` is
closed and contains no conormal covector, but is not a cone; its pullback contains `(x, 2)` for
`x > 0` but not `(0, 2)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4.
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Proposition 5.1.
-/

public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace ContMDiffMap

open TauCeti (CotangentBundle zeroSectionCompl mem_zeroSectionCompl isOpen_zeroSectionCompl)

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
  {n : ℕ∞ω} {f : C^n⟮I, X; J, Y⟯} {Γ : Set (CotangentBundle J Y)}

/-- **The pullback of a closed cone of covectors is closed.** Let `Γ` be a cone of covectors of
`Y`, closed in the complement of the zero section, none of which is conormal to `f`. Then
`f^* Γ` is closed in the complement of the zero section. -/
theorem isOpen_diff_covectorPullback (hn : n ≠ 0)
    (hΓ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
    (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \
      f.covectorPullback Γ) := by
  have hf : ContMDiff I J 1 f := f.contMDiff.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
  refine isOpen_iff_ultrafilter.2 fun ⟨x₀, ξ₀⟩ ⟨hξ₀, hp₀⟩ 𝒰 h𝒰 ↦ ?_
  have hξ₀' : ξ₀ ≠ 0 := mem_zeroSectionCompl.1 hξ₀
  -- Otherwise there are covectors `η p ∈ Γ` at `f x` with `p = (x, η p ∘ D f(x)) → (x₀, ξ₀)`.
  by_contra hmem
  have hΓ𝒰 : ∀ᶠ p in 𝒰, p ∈ f.covectorPullback Γ := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hmem,
      h𝒰 ((isOpen_zeroSectionCompl ℝ _ _).mem_nhds hξ₀)] with p hp hp0
    exact not_not.1 fun h ↦ hp ⟨hp0, h⟩
  simp only [mem_covectorPullback] at hΓ𝒰
  choose! η hη hηp using fun (p : CotangentBundle I X) (h : ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
    TotalSpace.mk (f p.proj) η ∈ Γ ∧ η ∘L mfderiv I J f p.proj = p.snd) ↦ h
  have hx : Tendsto (fun p : CotangentBundle I X ↦ p.proj) 𝒰 (𝓝 x₀) :=
    ((FiberBundle.continuous_proj _ _).tendsto _).mono_left h𝒰
  -- Rescale the `η p` to converge to a nonzero covector `η₀` at `f x₀`.
  obtain ⟨c, η₀, hc, hη₀, hlim⟩ := exists_tendsto_mk_smul (F := E' →L[ℝ] ℝ)
    (E := fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) (ξ := η) ((hf.continuous.tendsto x₀).comp hx)
    (hΓ𝒰.mono fun p hp h0 ↦ hN _ (hη p hp) p.proj rfl (by simp [h0]))
  -- It lies in `Γ`, so it is not conormal to `f`.
  have hη₀Γ : TotalSpace.mk (f x₀) η₀ ∈ Γ := by
    by_contra h
    have hnhds := hlim (hΓ.mem_nhds ⟨mem_zeroSectionCompl.2 hη₀, h⟩)
    obtain ⟨p, hp, hcp, -, hpΓ⟩ := (hΓ𝒰.and (hc.and hnhds)).exists
    exact hpΓ (hcone _ (hη p hp) _ hcp)
  -- The covectors `p` and their positive multiples `c p • p` both converge to nonzero covectors.
  have hlim' := TauCeti.CotangentBundle.tendsto_mk_comp_mfderiv hf.contMDiffAt hx hlim
  obtain ⟨t, ht, -, h⟩ := exists_pos_tendsto_and_eq_smul (F := E →L[ℝ] ℝ)
    (E := fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) (x := TotalSpace.proj) (ξ := TotalSpace.snd)
    (tendsto_id.mono_left h𝒰)
    (hlim'.congr' (hΓ𝒰.mono fun p hp ↦ by rw [ContinuousLinearMap.smul_comp, hηp p hp]))
    (hc.mono fun _ ↦ le_of_lt) hξ₀' (hN _ hη₀Γ x₀ rfl)
  refine hp₀ (mem_covectorPullback.2 ⟨t⁻¹ • η₀, hcone _ hη₀Γ _ (inv_pos.2 ht), ?_⟩)
  rw [ContinuousLinearMap.smul_comp, h, inv_smul_smul₀ ht.ne']

end ContMDiffMap
