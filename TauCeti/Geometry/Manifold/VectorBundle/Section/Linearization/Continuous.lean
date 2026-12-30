/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Continuity of the linearization along the zero set

The linearization of a section `s` of a pulled-back bundle `b^* V` at a zero `x` is a linear map
`T_x M → V_{b x}`. For a `C¹` section these maps vary continuously along the zero set: together
they form a continuous map to the total space of `V` from the restriction of `TM` to
`{x | s x = 0}` (`TauCeti.continuousOn_sectionLinearization`). For a section transverse to zero this
is the bundle map `TM|_Z → V|_Z` whose kernel is the tangent bundle of the zero set `Z`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Section 12.
-/

public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X H M : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 X H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F EB HB B : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V IB]
  {b : M → B} {s : ∀ x, V (b x)}

/-- **The linearization of a `C¹` section is continuous along its zero set**, as a map from the
restriction of the tangent bundle to the total space of `V`. -/
theorem continuousOn_sectionLinearization
    (hs : ContMDiff I (IB.prod 𝓘(𝕜, F)) 1 fun x ↦ TotalSpace.mk' F (b x) (s x)) :
    ContinuousOn (fun p : TangentBundle I M ↦
        TotalSpace.mk' F (b p.proj) (sectionLinearization (F := F) I b s p.proj p.snd))
      {p | s p.proj = 0} := by
  have hb : Continuous b := (FiberBundle.continuous_proj F V).comp hs.continuous
  intro p₀ hp₀
  let e := trivializationAt F V (b p₀.proj)
  have hU : IsOpen (b ⁻¹' e.baseSet) := e.open_baseSet.preimage hb
  have hmem : p₀.proj ∈ b ⁻¹' e.baseSet := mem_baseSet_trivializationAt F V (b p₀.proj)
  -- The fibre coordinates of `s` near `p₀.proj`.
  let c : M → F := fun x ↦ (e ⟨b x, s x⟩).2
  have hc {x : M} (hx : x ∈ b ⁻¹' e.baseSet) : ContMDiffAt I 𝓘(𝕜, F) 1 c x :=
    ((e.contMDiffAt_iff (x₀ := x) (f := fun x ↦ TotalSpace.mk' F (b x) (s x))
      (e.mem_source.2 hx)).1 (hs x)).2
  refine (FiberBundle.continuousWithinAt_totalSpace F _).2
    ⟨(hb.comp (FiberBundle.continuous_proj X (TangentSpace I : M → Type _))).continuousWithinAt, ?_⟩
  have hT : ContinuousAt (fun p : TangentBundle I M ↦ mvfderiv I c p.proj p.snd) p₀ :=
    ((hc hmem).contMDiffAt_mvfderiv_apply (m := 0) (by simp)).continuousAt
  refine hT.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hp₀
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds <|
    (hU.preimage (FiberBundle.continuous_proj X (TangentSpace I : M → Type _))).mem_nhds hmem]
    with p hp hpU
  rw [← continuousLinearMapAt_comp_sectionLinearization hb.continuousAt hpU
    ((hc hpU).mdifferentiableAt one_ne_zero) hp, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e hpU]

end TauCeti
