/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Regularity of sections of covering trivializations

If a bundle projection is a `C^n` local diffeomorphism, every inverse branch of any topological
trivialization is `C^n` on its base set. In particular, a topological covering which is a
`C^n` local diffeomorphism has `C^n` local sections on the same evenly covered neighborhoods;
there is no need to shrink the neighborhood separately for each sheet. When `n = ∞`, these
sections are smooth.

For an individual trivialization, local invertibility is needed only on its source.
No manifold structure on the fiber of the trivialization is required.

Maps lift through such coverings with the same regularity: a `C^n` map from a simply connected,
locally path-connected manifold has a `C^n` lift through every point of the fibre over the image
of a base point (`IsCoveringMap.exists_contMDiff_lift`). The continuous lift is the topological
one, and composing with the local inverses of the covering shows it is `C^n`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 4, smooth coverings.
-/

public section

open Set
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M B A : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace B] [ChartedSpace G B] [TopologicalSpace A]
  {p : M → B} {n : ℕ∞ω}

/-- Every inverse branch of a topological trivialization of a local diffeomorphism is `C^n`
on the entire base set of the trivialization. -/
theorem contMDiffOn_symm_prodMk_left (e : Trivialization A p)
    (hp : IsLocalDiffeomorphOn I J n p e.source) (a : A) :
    ContMDiffOn J I n (fun y ↦ e.toOpenPartialHomeomorph.symm (y, a)) e.baseSet := by
  have hcomp : ContMDiffOn J J n
      (p ∘ fun y ↦ e.toOpenPartialHomeomorph.symm (y, a)) e.baseSet :=
    contMDiffOn_id.congr fun y hy ↦ e.proj_symm_apply' hy
  exact (hp.comp_contMDiffOn_iff (fun _ hy ↦ e.map_target (e.mem_target.mpr hy))
    e.continuousOn_symm_prodMk_left).1 hcomp

end Bundle.Trivialization

namespace IsCoveringMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M B : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace B] [ChartedSpace G B] {p : M → B} {n : ℕ∞ω}

/-- A covering which is a `C^n` local diffeomorphism admits evenly covered neighborhoods with
`C^n` sections, labeled by their values in the fiber at the center. When `n = ∞`, these sections
are smooth. -/
theorem exists_trivialization_contMDiffOn_symm (hcover : IsCoveringMap p)
    (hp : IsLocalDiffeomorph I J n p) {y : B} (hy : y ∈ range p) :
    ∃ t : Bundle.Trivialization (p ⁻¹' {y}) p,
      y ∈ t.baseSet ∧
      (∀ a : p ⁻¹' {y}, t.toOpenPartialHomeomorph.symm (y, a) = a) ∧
      ∀ a : p ⁻¹' {y},
        ContMDiffOn J I n (fun z ↦ t.toOpenPartialHomeomorph.symm (z, a)) t.baseSet := by
  have : Nonempty (p ⁻¹' {y}) := by
    obtain ⟨x, hx⟩ := hy
    exact ⟨⟨x, hx⟩⟩
  let h := hcover y
  let t := h.toTrivialization
  have hy : y ∈ t.baseSet := h.mem_toTrivialization_baseSet
  refine ⟨t, hy, ?_, fun a ↦ t.contMDiffOn_symm_prodMk_left
    (hp.isLocalDiffeomorphOn t.source) a⟩
  rintro ⟨a, ha⟩
  have ha : p a = y := ha
  subst y
  have hlabel : (t a).2 = ⟨a, rfl⟩ := h.toTrivialization_apply
  simpa only [hlabel] using t.symm_apply_mk_proj (t.mem_source.mpr hy)

/-- **Smooth lifts through a covering.** Let `p` be a covering map which is a `C^n` local
diffeomorphism. A `C^n` map `f` from a simply connected, locally path-connected manifold `N` lifts
through `p` to a `C^n` map `g`, through any prescribed point `x₀` of the fibre over `f y₀`. -/
theorem exists_contMDiff_lift {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
    (hcover : IsCoveringMap p) (hp : IsLocalDiffeomorph I J n p) {f : N → B}
    (hf : ContMDiff I' J n f) (y₀ : N) {x₀ : M} (hx₀ : p x₀ = f y₀) :
    ∃ g : N → M, ContMDiff I' I n g ∧ p ∘ g = f ∧ g y₀ = x₀ := by
  obtain ⟨g, ⟨hg₀, hg⟩, -⟩ :=
    hcover.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ y₀ x₀ hx₀
  exact ⟨g, (hp.comp_contMDiff_iff g.continuous).1 (by rwa [hg]), hg, hg₀⟩

end IsCoveringMap

namespace IsLocalHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {E X : Type*} [TopologicalSpace E] [ChartedSpace HE E] [TopologicalSpace X] [ChartedSpace HB X]
  {n : ℕ∞ω}

/-- If a map is a `C^n` local diffeomorphism, each of its chosen local inverses is `C^n` on
its source. -/
theorem contMDiffOn_localInverseAt {p : E → X}
    (hp : IsLocalHomeomorph p) (hpd : IsLocalDiffeomorph IE IB n p) (e : E) :
    ContMDiffOn IB IE n (hp.localInverseAt e) (hp.localInverseAt e).source :=
  (hpd.comp_contMDiffOn_iff (hp.localInverseAt e).continuousOn).1 <|
    contMDiffOn_id.congr fun _ hx ↦ hp.apply_localInverseAt_of_mem hx

/-- Each chosen local inverse of a `C^n` local diffeomorphism is a local diffeomorphism at
every point of its source. -/
theorem isLocalDiffeomorphAt_localInverseAt {p : E → X}
    (hp : IsLocalHomeomorph p) (hpd : IsLocalDiffeomorph IE IB n p) (e : E) {x : X}
    (hx : x ∈ (hp.localInverseAt e).source) :
    IsLocalDiffeomorphAt IB IE n (hp.localInverseAt e) x :=
  (hp.localInverseAt e).isLocalDiffeomorphAt_of_contMDiffOn
    (hp.contMDiffOn_localInverseAt hpd e)
    (by simpa only [hp.localInverseAt_symm] using hpd.contMDiff.contMDiffOn) hx

end IsLocalHomeomorph
