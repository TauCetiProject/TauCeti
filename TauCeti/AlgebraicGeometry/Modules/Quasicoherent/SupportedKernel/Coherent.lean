/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Sets.Closeds
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.SupportedKernel.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Supported kernels of coherent modules

On a locally Noetherian scheme, the supported kernel of a coherent module along a quasi-compact
open immersion, and the quotient by it, are coherent. On a Noetherian scheme this splits a coherent
module `M` supported in a union `T₁ ∪ T₂` of closed subsets into pieces supported in `T₁` and in
`T₂`: the supported kernel along the complement of `T₂` is supported in `T₂`, and the quotient by
it is supported in `T₁`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isFinitePresentation_supportedKernel` and
  `AlgebraicGeometry.Scheme.Modules.isFinitePresentation_supportedQuotient`: coherence.
* `AlgebraicGeometry.Scheme.Modules.exists_shortExact_of_support_subset_union`: a coherent module
  supported in `T₁ ∪ T₂` is an extension of a coherent module supported in `T₁` by a coherent
  module supported in `T₂`.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Coherent

variable {Y V : Scheme.{u}} (N : Y.Modules) (j : V ⟶ Y) [IsOpenImmersion j] [IsLocallyNoetherian Y]
  [QuasiCompact j] [N.IsFinitePresentation]

/-- **The supported kernel of a coherent module is coherent** on a locally Noetherian scheme, along
a quasi-compact open immersion. -/
instance isFinitePresentation_supportedKernel : (N.supportedKernel j).IsFinitePresentation := by
  rw [supportedKernel_def]
  exact isFinitePresentation_kernel (M := N) (N := (pushforward j).obj (N.restrict j)) _

/-- **The quotient by the supported kernel of a coherent module is coherent** on a locally
Noetherian scheme, along a quasi-compact open immersion. -/
instance isFinitePresentation_supportedQuotient : (N.supportedQuotient j).IsFinitePresentation :=
  let φ : N ⟶ (pushforward j).obj (N.restrict j) := (restrictAdjunction j).unit.app N
  -- The supported quotient is `Abelian.coimage φ`, which is by definition the cokernel of the
  -- inclusion of the kernel of `φ`.
  inferInstanceAs (cokernel (kernel.ι φ)).IsFinitePresentation

end Coherent

variable {X : Scheme.{u}}

/-- If the support of a coherent module `M` lies in the union of closed sets `T₁` and `T₂`, then
`M` is an extension of a coherent module supported in `T₁` by a coherent module supported in
`T₂`. -/
theorem exists_shortExact_of_support_subset_union [IsNoetherian X] (M : X.Modules)
    [M.IsFinitePresentation] {T₁ T₂ : Closeds X}
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T₁ ∪ T₂) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧ S.X₂ = M ∧ S.X₁.IsFinitePresentation ∧
      S.X₃.IsFinitePresentation ∧ {x : X | Nontrivial (S.X₁.presheaf.stalk x)} ⊆ T₂ ∧
      {x : X | Nontrivial (S.X₃.presheaf.stalk x)} ⊆ T₁ := by
  let U : X.Opens := T₂.compl
  let j := U.ι
  let π := M.supportedQuotientπ j
  refine ⟨ShortComplex.mk (kernel.ι π) π (kernel.condition π),
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)
      mono_f := inferInstanceAs (Mono (kernel.ι π))
      epi_g := inferInstanceAs (Epi π) }, rfl, inferInstanceAs (kernel π).IsFinitePresentation,
    inferInstanceAs (M.supportedQuotient j).IsFinitePresentation,
    fun x (hx : Nontrivial _) ↦ ?_, fun x (hx : Nontrivial _) ↦ ?_⟩
  · -- `π` is an isomorphism on the complement of `T₂`.
    by_contra hxT
    have hbij := π.stalkₗ_bijective_of_isIso_restrictFunctor_map j (y := x)
      (by rw [Scheme.Opens.opensRange_ι]; exact hxT)
    exact not_nontrivial_iff_subsingleton.mpr
      (π.subsingleton_stalk_kernel_of_injective_stalkₗ hbij.1) hx
  · by_contra hxT
    refine not_nontrivial_iff_subsingleton.mpr (subsingleton_of_forall_eq 0 fun q ↦ ?_) hx
    obtain ⟨m, rfl⟩ := π.stalkₗ_surjective_of_epi x q
    obtain ⟨V, hxV, s, rfl⟩ := M.presheaf.exists_germ_eq m
    let W : X.Opens := V ⊓ T₁.compl
    have hxW : x ∈ W := ⟨hxV, hxT⟩
    let t := M.presheaf.map (homOfLE (inf_le_left : W ≤ V)).op s
    -- A section of `M` over `W ⊆ T₁ᶜ` vanishes on `W ∩ T₂ᶜ`, which misses the support of `M`.
    have ht : π.app W t = 0 := by
      rw [supportedQuotientπ_app_eq_zero_iff, mem_range_supportedKernelι_app_iff]
      refine TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
        _ _ _ fun y hy ↦ ?_
      have hyW : y ∈ W := j.image_preimage_le W hy
      have hyT₂ : y ∉ T₂ := by
        have := ((Scheme.Hom.image_preimage_eq_opensRange_inf j W).le hy).1
        rw [Scheme.Opens.opensRange_ι] at this
        exact this
      have : Subsingleton (M.presheaf.stalk y) := by
        by_contra h
        exact (hM (not_subsingleton_iff_nontrivial.mp h)).elim hyW.2 hyT₂
      exact Subsingleton.elim (α := M.presheaf.stalk y) _ _
    have hgerm : M.presheaf.germ V x hxV s = M.presheaf.germ W x hxW t :=
      (M.presheaf.germ_res_apply (homOfLE inf_le_left) x hxW s).symm
    rw [hgerm, Hom.stalkₗ_germ, ht, map_zero]

end AlgebraicGeometry.Scheme.Modules
