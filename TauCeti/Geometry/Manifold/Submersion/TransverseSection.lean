/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.LinearAlgebra.Submodule.CommonComplement

/-!
# Local sections of one map transverse to another

Let `s t : X → M` be maps between finite-dimensional manifolds, `X` boundaryless, which are `C^n`
(`1 ≤ n`) near a point `p` and whose differentials are both surjective at `p`. Then `s` has a `C^n`
local section `β` through `p`, defined on an open neighbourhood `U` of `s p`, along which `t` is an
injective `C^n` local diffeomorphism on `U`
(`TauCeti.exists_contMDiffOn_section_isLocalDiffeomorphOn_comp`).

The kernels `ker ds_p` and `ker dt_p` have the same dimension `dim X - dim M`, so they have a common
complement `W` in `T_p X`, the range of an injective `L : E → T_p X`
(`LinearMap.exists_injective_comp_of_surjective`). The affine slice through `p` in the direction
`W`, read in the chart at `p`, is a `C^n` map `ψ` from the model space of `M` to `X` whose
differential at `0` is `L`. Since `W` meets both kernels
trivially, `s ∘ ψ` and `t ∘ ψ` have injective differentials at `0` between spaces of equal
dimension, so by the inverse function theorem they are local diffeomorphisms there. The section is
`β = ψ ∘ (s ∘ ψ)⁻¹`, and `t ∘ β = (t ∘ ψ) ∘ (s ∘ ψ)⁻¹`.

Applied to the source and target maps of a Lie groupoid, this produces a local bisection through
every arrow.

## Main results

* `TauCeti.isLocalDiffeomorphAt_comp_extChartAt_symm_add`: a `C^n` map from `X` to `M` is a local
  diffeomorphism along every chart slice on whose direction its differential is injective.
* `TauCeti.exists_contMDiffOn_section_isLocalDiffeomorphOn_comp`: a `C^n` local section of `s`
  through `p` along which `t` is an injective local diffeomorphism.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.4.
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti

variable {𝕂 : Type*} [RCLike 𝕂] {E H F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕂 E] [FiniteDimensional 𝕂 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕂 E H}
  [NormedAddCommGroup F] [NormedSpace 𝕂 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕂 F G} [J.Boundaryless] {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J n X]

/-- **Slices transverse to a kernel.** Let `f : X → M` be `C^n` (`1 ≤ n`) on an open neighbourhood
`V` of `p`, where `X` is boundaryless and `M` is modelled on `E`. If `L : E →L[𝕂] F` is a direction
on which `df_p` is injective, then `f` is a `C^n` local diffeomorphism at `0` along the slice
`v ↦ φ⁻¹(φ p + L v)` through `p` in the direction of `L`, read in the chart `φ` at `p`. -/
theorem isLocalDiffeomorphAt_comp_extChartAt_symm_add {f : X → M} {V : Set X} (hn : 1 ≤ n)
    (hV : IsOpen V) (hf : ContMDiffOn J I n f V) {p : X} (hpV : p ∈ V) {L : E →L[𝕂] F}
    (hfL : Injective ((mfderiv J I f p).comp L)) :
    IsLocalDiffeomorphAt 𝓘(𝕂, E) I n
      (fun v ↦ f ((extChartAt J p).symm (extChartAt J p p + L v))) 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕂 E
  let ψ : E → X := fun v ↦ (extChartAt J p).symm (extChartAt J p p + L v)
  have hψ : ContMDiffOn 𝓘(𝕂, E) J n ψ _ := contMDiffOn_extChartAt_symm_add p L
  have hψ' : HasMFDerivAt 𝓘(𝕂, E) J ψ 0 L := hasMFDerivAt_extChartAt_symm_add p L
  have hψ0 : ψ 0 = p := by simp [ψ]
  -- The slice parameters sent into `V`, on which `f ∘ ψ` is `C^n`.
  have hD := hψ.continuousOn.isOpen_inter_preimage (isOpen_setOf_extChartAt_add_mem_target p L) hV
  have h0D : (0 : E) ∈ {v : E | extChartAt J p p + L v ∈ (extChartAt J p).target} ∩ ψ ⁻¹' V :=
    ⟨zero_mem_setOf_extChartAt_add_mem_target p L, mem_preimage.2 (hψ0.symm ▸ hpV)⟩
  refine isLocalDiffeomorphAt_of_injective_mfderiv
    (hf.comp (hψ.mono inter_subset_left) fun _ hv ↦ hv.2) hD h0D
    BoundarylessManifold.isInteriorPoint hn ?_ rfl
  have hcomp : mfderiv 𝓘(𝕂, E) I (f ∘ ψ) 0 = (mfderiv J I f p).comp L := by
    have hfp := (hf.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (zero_lt_one.trans_le hn).ne'
    rw [mfderiv_comp_of_eq hfp hψ'.mdifferentiableAt hψ0, hψ'.mfderiv, hψ0]
    -- The two sides differ only in writing `TangentSpace J p` for its definition `F`.
    rfl
  -- The goal is about the lambda `fun v ↦ f (ψ v)`, which is `f ∘ ψ` by `Function.comp_def`.
  rwa [← comp_def f ψ, hcomp]

variable [FiniteDimensional 𝕂 F]

/-- **Local sections transverse to a second map.** Let `s t : X → M` be `C^n` (`1 ≤ n`) on an open
neighbourhood `V` of `p`, where `X` is a boundaryless finite-dimensional manifold, with
differentials surjective at `p`. Then there is a `C^n` local section `β` of `s` through `p`,
defined on an open neighbourhood `U` of `s p`, along which `t` is an injective `C^n` local
diffeomorphism on `U`. -/
theorem exists_contMDiffOn_section_isLocalDiffeomorphOn_comp {s t : X → M} {V : Set X}
    (hn : 1 ≤ n) (hV : IsOpen V) (hs : ContMDiffOn J I n s V) (ht : ContMDiffOn J I n t V)
    {p : X} (hpV : p ∈ V) (hsp : Surjective (mfderiv J I s p))
    (htp : Surjective (mfderiv J I t p)) :
    ∃ (β : M → X) (U : Set M), IsOpen U ∧ s p ∈ U ∧ β (s p) = p ∧ ContMDiffOn I J n β U ∧
      (∀ x ∈ U, s (β x) = x) ∧ IsLocalDiffeomorphOn I I n (t ∘ β) U ∧ InjOn (t ∘ β) U := by
  -- The slice `ψ` through `p` in a direction `L` complementary to both kernels, along which `s`
  -- and `t` are local diffeomorphisms `Φ` and `Ψ` at `0`.
  -- Both differentials are maps `F →L[𝕂] E`, as the tangent spaces are the model spaces.
  let ds : F →L[𝕂] E := mfderiv J I s p
  let dt : F →L[𝕂] E := mfderiv J I t p
  obtain ⟨L₀, hsL, htL⟩ := LinearMap.exists_injective_comp_of_surjective
    (f := ds.toLinearMap) (g := dt.toLinearMap) hsp htp
  let L : E →L[𝕂] F := LinearMap.toContinuousLinearMap L₀
  let ψ : E → X := fun v ↦ (extChartAt J p).symm (extChartAt J p p + L v)
  have hD := isOpen_setOf_extChartAt_add_mem_target (I := J) p L
  have h0D := zero_mem_setOf_extChartAt_add_mem_target (I := J) p L
  have hψ : ContMDiffOn 𝓘(𝕂, E) J n ψ _ := contMDiffOn_extChartAt_symm_add p L
  have hψ0 : ψ 0 = p := by simp [ψ]
  obtain ⟨Φ, h0Φ, hΦD, hΦ⟩ := (isLocalDiffeomorphAt_comp_extChartAt_symm_add hn hV hs hpV
    (L := L) hsL).exists_partialDiffeomorph_eqOn hD h0D
  obtain ⟨Ψ, h0Ψ, -, hΨ⟩ := (isLocalDiffeomorphAt_comp_extChartAt_symm_add hn hV ht hpV
    (L := L) htL).exists_partialDiffeomorph_eqOn hD h0D
  have hΦ0 : Φ 0 = s p := (hΦ h0Φ).symm.trans (congrArg s hψ0)
  have hΦs0 : Φ.symm (s p) = 0 := hΦ0 ▸ Φ.left_inv h0Φ
  -- The section `ψ ∘ Φ⁻¹`, on the source of `Ψ ∘ Φ⁻¹`, along which `t` is `Ψ ∘ Φ⁻¹`.
  let T := Φ.symm.trans Ψ
  have hT : T.source = Φ.target ∩ Φ.symm ⁻¹' Ψ.source := by
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_toPartialEquiv,
      PartialEquiv.symm_source]
  have htT : EqOn (t ∘ ψ ∘ Φ.symm) T T.source := fun x hx ↦ hΨ (hT ▸ hx).2
  refine ⟨ψ ∘ Φ.symm, T.source, T.open_source, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hT ▸ ⟨hΦ0 ▸ Φ.map_source h0Φ, ?_⟩
    rw [mem_preimage, hΦs0]
    exact h0Ψ
  · rw [comp_apply, hΦs0, hψ0]
  · exact hψ.comp (Φ.symm.contMDiffOn.mono fun _ hx ↦ (hT ▸ hx).1)
      fun _ hx ↦ hΦD (Φ.map_target (hT ▸ hx).1)
  · intro x hx
    have hx' := (hT ▸ hx).1
    exact (hΦ (Φ.map_target hx')).trans (Φ.right_inv hx')
  · rintro ⟨x, hx⟩
    exact (T.isLocalDiffeomorphAt _ _ _ hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (T.open_source.mem_nhds hx) htT)
  · exact T.injOn.congr htT.symm

end TauCeti
