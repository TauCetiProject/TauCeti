/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.LinearAlgebra.Submodule.CommonComplement

/-!
# Local sections of one map transverse to another

Let `s t : X → M` be smooth maps between finite-dimensional manifolds, `X` boundaryless, whose
differentials are both surjective at a point `p`. Then `s` has a smooth local section `β` through
`p`, defined on an open neighbourhood `U` of `s p`, along which `t` is an injective local
diffeomorphism on `U` (`TauCeti.exists_contMDiffOn_section_isLocalDiffeomorphOn_comp`).

The kernels `ker ds_p` and `ker dt_p` have the same dimension `dim X - dim M`, so they have a common
complement `W` in `T_p X` (`Submodule.exists_isCompl_isCompl_of_finrank_eq`). The affine slice
through `p` in the direction `W`, read in the chart at `p`, is a smooth map `ψ` from the model space
of `M` to `X` whose differential at `0` is an isomorphism onto `W`. Since `W` meets both kernels
trivially, `s ∘ ψ` and `t ∘ ψ` have injective differentials at `0` between spaces of equal
dimension, so by the inverse function theorem they are local diffeomorphisms there. The section is
`β = ψ ∘ (s ∘ ψ)⁻¹`, and `t ∘ β = (t ∘ ψ) ∘ (s ∘ ψ)⁻¹`.

Applied to the source and target maps of a Lie groupoid, this produces a local bisection through
every arrow.

## Main results

* `TauCeti.isLocalDiffeomorphAt_comp_extChartAt_symm_add`: a smooth map from `X` to `M` is a local
  diffeomorphism along every chart slice on whose direction its differential is injective.
* `TauCeti.exists_contMDiffOn_section_isLocalDiffeomorphOn_comp`: a smooth local section of `s`
  through `p` along which `t` is an injective local diffeomorphism.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.4.
-/

public section

open Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The slice `v ↦ φ⁻¹(φ p + L v)` through `p` in the direction of `L`, in the chart `φ` at `p`, is
smooth on the open set of `v` for which `φ p + L v` lies in the chart target. -/
private theorem contMDiffOn_extChartAt_symm_add (p : X) (L : E →L[ℝ] F) :
    IsOpen {v : E | extChartAt J p p + L v ∈ (extChartAt J p).target} ∧
      (0 : E) ∈ {v : E | extChartAt J p p + L v ∈ (extChartAt J p).target} ∧
      ContMDiffOn 𝓘(ℝ, E) J ∞ (fun v ↦ (extChartAt J p).symm (extChartAt J p p + L v))
        {v : E | extChartAt J p p + L v ∈ (extChartAt J p).target} := by
  have hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ fun v : E ↦ extChartAt J p p + L v :=
    (contDiff_const.add L.contDiff).contMDiff
  exact ⟨(isOpen_extChartAt_target p).preimage hA.continuous, by simp,
    (contMDiffOn_extChartAt_symm p).comp hA.contMDiffOn fun _ hv ↦ hv⟩

/-- **Slices transverse to a kernel.** Let `f : X → M` be smooth, where `X` is boundaryless and `M`
is modelled on `E`. If `L : E →L[ℝ] F` is a direction on which `df_p` is injective, then `f` is a
local diffeomorphism at `0` along the slice `v ↦ φ⁻¹(φ p + L v)` through `p` in the direction of
`L`, read in the chart `φ` at `p`. -/
theorem isLocalDiffeomorphAt_comp_extChartAt_symm_add {f : X → M} (hf : ContMDiff J I ∞ f)
    (p : X) {L : E →L[ℝ] F} (hfL : Injective ((mfderiv J I f p).comp L)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun v ↦ f ((extChartAt J p).symm (extChartAt J p p + L v))) 0 := by
  let c := extChartAt J p
  let ψ : E → X := fun v ↦ c.symm (c p + L v)
  obtain ⟨hD, h0D, hψ⟩ := contMDiffOn_extChartAt_symm_add (J := J) p L
  have hψ0 : ψ 0 = p := by simp [ψ, c]
  -- The slice has differential `L` at `0`, since the inverse chart has differential `id` there.
  have hψ' : HasMFDerivAt 𝓘(ℝ, E) J ψ 0 L := by
    have hc := hasMFDerivAt_extChartAt_symm_self (I := J) p
    rw [show c p = c p + L 0 by simp] at hc
    exact (hc.comp 0 (L.hasFDerivAt.const_add (c p)).hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp L)
  refine isLocalDiffeomorphAt_of_injective_mfderiv (hf.comp_contMDiffOn hψ) hD h0D
    BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  have hcomp : mfderiv 𝓘(ℝ, E) I (f ∘ ψ) 0 = (mfderiv J I f p).comp L := by
    rw [mfderiv_comp_of_eq (hf.mdifferentiableAt (by simp)) hψ'.mdifferentiableAt hψ0,
      hψ'.mfderiv, hψ0]
    -- The two sides differ only in writing `TangentSpace J p` for its definition `F`.
    rfl
  change Injective (mfderiv 𝓘(ℝ, E) I (f ∘ ψ) 0)
  rwa [hcomp]

variable [FiniteDimensional ℝ F]

omit [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ X] in
/-- Two differentials `TX → TM` that are surjective at `p` are both injective along a common
direction `L : E →L[ℝ] F`, whose range is a common complement of their kernels. -/
private theorem exists_injective_mfderiv_comp {s t : X → M} {p : X}
    (hsp : Surjective (mfderiv J I s p)) (htp : Surjective (mfderiv J I t p)) :
    ∃ L : E →L[ℝ] F, Injective ((mfderiv J I s p).comp L) ∧
      Injective ((mfderiv J I t p).comp L) := by
  -- A common complement `W` of the two kernels, parametrised by an injective `L : E →L[ℝ] F`.
  have hks := (isRegularPoint_iff.2 hsp).finrank_ker_mfderiv_add_finrank
  have hkt := (isRegularPoint_iff.2 htp).finrank_ker_mfderiv_add_finrank
  obtain ⟨W, hWs, hWt⟩ := Submodule.exists_isCompl_isCompl_of_finrank_eq
    (mfderiv J I s p).ker (mfderiv J I t p).ker (by omega)
  have hW : finrank ℝ E = finrank ℝ W := by
    have := Submodule.finrank_add_eq_of_isCompl hWs
    -- The tangent space `TangentSpace J p` is `F` by definition.
    change _ = finrank ℝ F at this
    omega
  let e := LinearEquiv.ofFinrankEq E W hW
  let L : E →L[ℝ] F := LinearMap.toContinuousLinearMap (W.subtype ∘ₗ e.toLinearMap)
  have hL (v : E) : L v = ((e v : W) : TangentSpace J p) := rfl
  have hLinj : Injective L := fun v w hvw ↦ e.injective (Subtype.ext ((hL v).symm.trans
    (hvw.trans (hL w))))
  have hLW (v : E) : L v ∈ W := hL v ▸ (e v).property
  -- A differential whose kernel is complementary to `W` is injective along `L`.
  have hinj (f : X → M) (hfW : IsCompl (mfderiv J I f p).ker W) :
      Injective ((mfderiv J I f p).comp L) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hLinj ?_
    -- `hv` says `df_p (L v) = 0`, which is membership in the kernel by definition.
    have hker : L v ∈ (mfderiv J I f p).ker := hv
    exact ((Submodule.disjoint_def.1 hfW.disjoint) _ hker (hLW v)).trans L.map_zero.symm
  exact ⟨L, hinj s hWs, hinj t hWt⟩

/-- **Local sections transverse to a second map.** If `s t : X → M` are smooth maps from a
boundaryless finite-dimensional manifold whose differentials are surjective at `p`, then there is a
smooth local section `β` of `s` through `p`, defined on an open neighbourhood `U` of `s p`, along
which `t` is an injective local diffeomorphism on `U`. -/
theorem exists_contMDiffOn_section_isLocalDiffeomorphOn_comp {s t : X → M}
    (hs : ContMDiff J I ∞ s) (ht : ContMDiff J I ∞ t) {p : X}
    (hsp : Surjective (mfderiv J I s p)) (htp : Surjective (mfderiv J I t p)) :
    ∃ (β : M → X) (U : Set M), IsOpen U ∧ s p ∈ U ∧ β (s p) = p ∧ ContMDiffOn I J ∞ β U ∧
      (∀ x ∈ U, s (β x) = x) ∧ IsLocalDiffeomorphOn I I ∞ (t ∘ β) U ∧ InjOn (t ∘ β) U := by
  -- The slice `ψ` through `p` in a direction `L` complementary to both kernels, along which `s`
  -- and `t` are local diffeomorphisms `Φ` and `Ψ` at `0`.
  obtain ⟨L, hsL, htL⟩ := exists_injective_mfderiv_comp hsp htp
  let ψ : E → X := fun v ↦ (extChartAt J p).symm (extChartAt J p p + L v)
  obtain ⟨hD, h0D, hψ⟩ := contMDiffOn_extChartAt_symm_add (J := J) p L
  have hψ0 : ψ 0 = p := by simp [ψ]
  obtain ⟨Φ, h0Φ, hΦD, hΦ⟩ := (isLocalDiffeomorphAt_comp_extChartAt_symm_add hs p
    hsL).exists_partialDiffeomorph_eqOn hD h0D
  obtain ⟨Ψ, h0Ψ, -, hΨ⟩ := (isLocalDiffeomorphAt_comp_extChartAt_symm_add ht p
    htL).exists_partialDiffeomorph_eqOn hD h0D
  have hΦ0 : Φ 0 = s p := (hΦ h0Φ).symm.trans (congrArg s hψ0)
  have hΦs0 : Φ.symm (s p) = 0 := hΦ0 ▸ Φ.left_inv h0Φ
  -- The section `ψ ∘ Φ⁻¹`, on the source of `Ψ ∘ Φ⁻¹`, along which `t` is `Ψ ∘ Φ⁻¹`.
  let T := Φ.symm.trans Ψ
  have hT : T.source = Φ.target ∩ Φ.symm ⁻¹' Ψ.source := rfl
  have htT : EqOn (t ∘ ψ ∘ Φ.symm) T T.source := fun x hx ↦ hΨ hx.2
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
