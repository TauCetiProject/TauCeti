/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Tendsto

/-!
# Pushforwards of closed sets of covectors are closed

Let `f : X → Y` be a smooth map of real manifolds, `Y` Hausdorff of finite dimension, proper on a
set `C ⊆ X`: the part `C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is compact. Let `Γ` be a set of
covectors of `X`, closed in the complement of the zero section. Then the pushforward

`f_* (Γ, C) = {(f x, η) | x ∈ C, (x, η ∘ D f(x)) ∈ Γ, or η ≠ 0 and η ∘ D f(x) = 0}`

(`ContMDiffMap.covectorPushforward`) is closed in the complement of the zero section of `T*Y`
(`ContMDiffMap.isOpen_diff_covectorPushforward`). Together with
`ContMDiffMap.smul_mem_covectorPushforward` and `ContMDiffMap.ne_zero_of_mem_covectorPushforward`,
this shows that `f_* (Γ, C)` satisfies the conditions imposed on a cone `Γ` in the normal
topologies, so that it can be pushed forward again.

This is the manifold version of `TauCeti.isOpen_diff_covectorPushforward`, with a set `C` on which
`f` is proper in place of a compact set. Closedness is stated as openness of the set of nonzero
covectors outside the cone.

## The argument

Suppose that covectors `(f xᵢ, ηᵢ)` of `f_* (Γ, C)`, `xᵢ ∈ C`, converge to a nonzero covector
`(y, η)`. The points `xᵢ` eventually lie in the compact part of `C` over a compact neighbourhood of
`y`, so they accumulate at a point `x ∈ C`, and `f x = y`. Along a subfamily,
`ηᵢ ∘ D f(xᵢ) → η ∘ D f(x)`, which is therefore zero or a covector of `Γ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13.
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §6.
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
  [T2Space Y]
  {f : C^∞⟮I, X; J, Y⟯} {C : Set X} {Γ : Set (CotangentBundle I X)}

/-- **The pushforward of a closed set of covectors along a map proper on `C` is closed.** Let `Γ`
be a set of covectors of `X`, closed in the complement of the zero section, and let `C ∩ f⁻¹(K)` be
compact for every compact `K ⊆ Y`. Then `f_* (Γ, C)` is closed in the complement of the zero
section. -/
theorem isOpen_diff_covectorPushforward
    (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) :
    IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \
      f.covectorPushforward C Γ) := by
  refine isOpen_iff_ultrafilter.2 fun q₀ ⟨hq₀, hq₀Γ⟩ 𝒰 h𝒰 ↦ ?_
  -- Otherwise there are points `x q ∈ C` over the base points of the covectors `q ∈ f_* (Γ, C)`
  -- converging to `q₀`.
  by_contra hmem
  have hΓ𝒰 : ∀ᶠ q in 𝒰, q ∈ f.covectorPushforward C Γ := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hmem,
      h𝒰 ((isOpen_zeroSectionCompl ℝ _ _).mem_nhds hq₀)] with q hq hq0
    exact not_not.1 fun h ↦ hq ⟨hq0, h⟩
  have : Nonempty X := let ⟨_, hq⟩ := hΓ𝒰.exists; ⟨(mem_covectorPushforward.1 hq).choose⟩
  choose! x hxC hxq hx using fun (q : CotangentBundle J Y) (h : q ∈ f.covectorPushforward C Γ) ↦
    mem_covectorPushforward.1 h
  have hproj : Tendsto (fun q : CotangentBundle J Y ↦ q.proj) 𝒰 (𝓝 q₀.proj) :=
    ((FiberBundle.continuous_proj _ _).tendsto _).mono_left h𝒰
  have := Manifold.locallyCompact_of_finiteDimensional (M := Y) J
  -- They lie in a compact set, so they converge to a point `x₀ ∈ C` over the base point of `q₀`.
  obtain ⟨L, hL, hLq₀⟩ := exists_compact_mem_nhds q₀.proj
  have hxL : ∀ᶠ q in 𝒰, x q ∈ C ∩ f ⁻¹' L := by
    filter_upwards [hΓ𝒰, hproj hLq₀] with q hq hqL
    exact ⟨hxC q hq, by rwa [mem_preimage, hxq q hq]⟩
  obtain ⟨x₀, ⟨hx₀C, -⟩, hx₀⟩ :=
    (hC L hL).ultrafilter_le_nhds (𝒰.map x) (le_principal_iff.2 hxL)
  have hfx₀ : f x₀ = q₀.proj := tendsto_nhds_unique
    (((f.contMDiff.continuous.tendsto x₀).comp hx₀).congr' (hΓ𝒰.mono hxq)) hproj
  obtain ⟨y₀, η₀⟩ := q₀
  obtain rfl : f x₀ = y₀ := hfx₀
  -- The covectors `q` pull back to covectors converging to the pullback of `q₀`.
  have hlim : Tendsto (fun q : CotangentBundle J Y ↦
      (TotalSpace.mk (x q) (q.snd ∘L mfderiv I J f (x q)) : CotangentBundle I X)) 𝒰
      (𝓝 (TotalSpace.mk x₀ (η₀ ∘L mfderiv I J f x₀))) :=
    TauCeti.CotangentBundle.tendsto_mk_comp_mfderiv (η := fun q ↦ q.snd)
      (f.contMDiff.contMDiffAt.of_le (by simp)) hx₀
      ((tendsto_id.mono_left h𝒰).congr' (hΓ𝒰.mono fun q hq ↦
        TauCeti.CotangentBundle.ext (hxq q hq).symm fun _ ↦ rfl))
  -- Since `q₀` is not in `f_* (Γ, C)`, the limit is a nonzero covector outside the closed set `Γ`.
  simp only [mem_covectorPushforward, not_exists, not_and, not_or] at hq₀Γ
  obtain ⟨hΓ₀, h₀⟩ := hq₀Γ x₀ hx₀C rfl
  have hnhds := hlim (hΓ.mem_nhds
    ⟨mem_zeroSectionCompl.2 (h₀ (mem_zeroSectionCompl.1 hq₀)), hΓ₀⟩)
  obtain ⟨q, hq, hq0, hqΓ⟩ := (hΓ𝒰.and hnhds).exists
  exact (hx q hq).elim hqΓ fun h ↦ mem_zeroSectionCompl.1 hq0 h.2

end ContMDiffMap
