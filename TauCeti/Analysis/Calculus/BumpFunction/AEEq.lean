/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Almost everywhere equality tested by smooth cutoffs

On a finite-dimensional real normed space, two functions agree almost everywhere on an open set `U`
as soon as their products with every smooth cutoff of compact support in `U` agree almost
everywhere (`IsOpen.ae_eq_restrict_of_forall_contDiff_smul_ae_eq`). The functions take values in
any type on which `ℝ` acts, for instance a real vector space. Near each point of `U` some
cutoff equals `1`, and countably many such neighbourhoods cover `U`.

This is how a statement about functions multiplied by cutoffs, such as the commutation of a trace
operator with smooth multiplication, becomes a statement about the functions themselves on `U`.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {U : Set X}
  {G : Type*} [MulAction ℝ G]

/-- **Equality almost everywhere on an open set, tested by cutoffs.** Two functions agree almost
everywhere on an open set `U` once their products with every smooth cutoff of compact support in
`U` agree almost everywhere. -/
theorem _root_.IsOpen.ae_eq_restrict_of_forall_contDiff_smul_ae_eq (hU : IsOpen U) {g h : X → G}
    (H : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (fun x => ψ x • g x) =ᵐ[μ] fun x => ψ x • h x) :
    g =ᵐ[μ.restrict U] h := by
  -- Near each point of `U` there is a cutoff supported in `U` and equal to one.
  choose! ψ hψ _ hone hcpt hts using fun x (hx : x ∈ U) =>
    (isCompact_singleton (x := x)).exists_contDiff_cutoff hU (singleton_subset_iff.2 hx)
  refine ae_restrict_of_subset_iUnion_isOpen (t := fun x : U => interior (ψ x ⁻¹' {1}))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hone x hx rfl⟩) fun x => ?_
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae (H _ (hψ x x.property) (hcpt x x.property) (hts x x.property))]
    with y hy hgh
  have hy1 : ψ x y = 1 := interior_subset hy
  simpa only [hy1, one_smul] using hgh

end TauCeti
