/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Smoothing
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# Smooth tame almost complex structures are dense in the tame structures of finite regularity

Let `σ` be a nondegenerate smooth two-form on a compact manifold `M` without boundary, modelled on
a finite-dimensional real space. Transversality arguments for pseudoholomorphic curves first
produce regular almost complex structures of a finite regularity `Cⁿ`, by the Sard–Smale theorem
on the Banach manifold of `Cⁿ` structures, and then pass to smooth structures. That passage needs
the smooth structures to be dense in the `Cⁿ` ones. This file proves it for the structures tamed
by `σ`: every `Cⁿ` almost complex structure tamed by `σ` is a limit, in the `Cⁿ` topology
`TauCeti.ContMDiffAlmostComplexStructure.frameTopology` of any covering frame system of `End(TM)`,
of smooth almost complex structures tamed by `σ` (`TauCeti.ContMDiffAlmostComplexStructure.`
`mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology`). Equivalently, the smooth tame
structures are dense in the space of `Cⁿ` tame structures
(`TauCeti.ContMDiffAlmostComplexStructure.dense_setOf_exists_toContMDiff_eq_tames_frameTopology`).

Relative arguments perturb the structure only away from a closed set `S`, keeping its germ along
`S`, and their passage to smooth structures needs the relative statement: a `Cⁿ` tame structure
`J` that is already smooth near `S` is a limit of smooth tame structures equal to `J` near `S`
(`TauCeti.ContMDiffAlmostComplexStructure.`
`mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology`). The
absolute statement is its case `S = ∅`.

The proof reads the structures in a Cayley chart. Choose a smooth almost complex structure `J₀`
compatible with `σ` (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`). A `Cⁿ` structure
`J` tamed by `σ` has `J₀ + J` invertible at every point, so it has the Cayley coordinate
`η = (J₀ - J)(J₀ + J)⁻¹`, a `Cⁿ` section of `End(TM)`, and the Cayley parametrization
`η ↦ (1 + η)⁻¹ J₀ (1 + η)` recovers `J` from it
(`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam_cayleyCoord`).

* **Approximation of the coordinate.** The Cayley coordinate is a smooth function of `J₀` and
  `J` where `J₀ + J` is invertible (`ContMDiffAt.cayleyCoord_hom_bundle`), so `η` is smooth near
  `S`. A `Cⁿ` section smooth near a closed set is a limit of smooth sections equal to it near that
  set (`ContMDiffSection.mem_closure_setOf_contMDiff_and_eventually_eq`), so `η` is a limit of
  smooth sections equal to `η` near `S`.
* **The domain of the parametrization is open.** On the compact manifold `M`, the sections `η'`
  with `1 + η'` invertible everywhere form an open set
  (`ContMDiffSection.isOpen_setOf_forall_mem_isUnit_one_add_frameTopology`), on which the Cayley
  parametrization is continuous
  (`TauCeti.ContMDiffAlmostComplexStructure.continuous_cayleyParam_frameTopology`). It takes
  values in the almost complex structures for every such `η'`, antilinear for `J₀` or not, and it
  sends a smooth section to a smooth structure, since `J₀` is smooth
  (`TauCeti.ContMDiffAlmostComplexStructure.toContMDiff_toSmooth_cayleyParam`).
* **Tameness is open.** On a compact manifold, the structures tamed by `σ` form an open set in the
  `Cⁿ` topology (`TauCeti.SmoothTwoForm.IsNondegenerate.isOpen_setOf_tames_frameTopology`).

So the Cayley parametrizations of smooth sections near `η` are smooth structures near `J`, equal
to `J` near `S` when the sections equal `η` there, and tamed by `σ` once they are close enough to
`J`.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.`
  `mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology`: every `Cⁿ`
  almost complex structure tamed by `σ` and smooth near a closed set `S` is a limit of smooth almost
  complex structures tamed by `σ` and equal to it near `S`.
* `TauCeti.ContMDiffAlmostComplexStructure.`
  `mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology`: every `Cⁿ` almost complex
  structure tamed by `σ` is a limit of smooth almost complex structures tamed by `σ`.
* `TauCeti.ContMDiffAlmostComplexStructure.dense_setOf_exists_toContMDiff_eq_tames_frameTopology`:
  the smooth structures tamed by `σ` are dense in the space of `Cⁿ` structures tamed by `σ`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.2 (the passage from `C^ℓ` to smooth almost complex
  structures).
-/

public section

noncomputable section

open Bundle Filter Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞}
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **Smooth tame structures with a prescribed germ approximate the tame structures with that
germ.** On a compact manifold without boundary with finite-dimensional model, let `σ` be a
nondegenerate smooth two-form and `S` a closed set. Every `Cⁿ` almost complex structure `J` tamed
by `σ` and smooth near `S` lies in the closure, for the `Cⁿ` topology of a covering frame system of
`End(TM)`, of the smooth almost complex structures tamed by `σ` and equal to `J` near `S`. -/
theorem mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {S : Set M} (hS : IsClosed S)
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x))
    (hJS : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y
        (J.toEndomorphism y)) x) :
    let _ := frameTopology (n := n) e U hU
    J ∈ closure {J' : ContMDiffAlmostComplexStructure I n M |
      (∃ J'' : SmoothAlmostComplexStructure I M, J''.toContMDiff n = J') ∧
        (∀ x, (hσ.symplecticFormAt x).Tames (J'.almostComplexStructureAt x)) ∧
          ∀ᶠ x in 𝓝ˢ S, J'.toEndomorphism x = J.toEndomorphism x} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  -- The Cayley coordinate `η` of `J` relative to a smooth compatible structure `J₀`; it is smooth
  -- near `S`, like `J`.
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible
  let J₀' := J₀.toContMDiff n
  have hJJ (x : M) : IsUnit (J₀'.toEndomorphism x + J.toEndomorphism x) :=
    isUnit_add_of_tames hσ (hσ.compatible_toContMDiff h₀ n x).tames (hJ x)
  let η := J₀'.cayleyCoord J hJJ
  have hηS : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y
        (η y)) x := by
    filter_upwards [hJS] with x hx
    have hJJ' : IsUnit (J₀.toEndomorphism x + J.toEndomorphism x) := by
      simpa only [J₀', SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] using hJJ x
    refine (ContMDiffAt.cayleyCoord_hom_bundle (f := id) contMDiffAt_id
      (J₀.toEndomorphism.contMDiff x) hx hJJ').congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_)
    simp only [η, J₀', cayleyCoord_apply, id,
      SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]
  -- The Cayley parametrization, on the open set `O` of sections `η'` with `1 + η'` invertible.
  let O := {s : ContMDiffSection I (E →L[ℝ] E) n
    fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x | ∀ x, IsUnit (1 + s x)}
  have hO : IsOpen O := by
    simpa only [mem_univ, true_imp_iff] using
      ContMDiffSection.isOpen_setOf_forall_mem_isUnit_one_add_frameTopology (n := n) e U hU hcover
        isCompact_univ
  let Φ : O → ContMDiffAlmostComplexStructure I n M := fun s ↦ J₀'.cayleyParam s.val s.property
  have hΦ : Continuous Φ :=
    continuous_cayleyParam_frameTopology e U hU hcover (J₀ := fun _ ↦ J₀') (η := Subtype.val)
      (fun s ↦ s.property) continuous_const continuous_subtypeVal
  have hηO : η ∈ O := isUnit_one_add_cayleyCoord hJJ
  have hΦη : Φ ⟨η, hηO⟩ = J := cayleyParam_cayleyCoord hJJ
  rw [mem_closure_iff_nhds]
  intro N hN
  -- The structures near `J` are tame.
  have hT : {J' : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Tames (J'.almostComplexStructureAt x)} ∈ 𝓝 J :=
    (SmoothTwoForm.IsNondegenerate.isOpen_setOf_tames_frameTopology e U hU hσ hcover).mem_nhds hJ
  obtain ⟨W, hWN, hWo, hJW⟩ := mem_nhds_iff.mp (Filter.inter_mem hN hT)
  -- The sections whose Cayley parametrization lies in `W` form an open set containing `η`, which
  -- meets the smooth sections equal to `η` near `S`.
  have hA : IsOpen (Subtype.val '' (Φ ⁻¹' W)) := hO.isOpenMap_subtypeVal _ (hWo.preimage hΦ)
  obtain ⟨s, ⟨t, htW, rfl⟩, hs, hsS⟩ :=
    mem_closure_iff.1 (ContMDiffSection.mem_closure_setOf_contMDiff_and_eventually_eq e U hU η hS
      hηS) _ hA ⟨⟨η, hηO⟩, by simpa only [mem_preimage, hΦη] using hJW, rfl⟩
  refine ⟨Φ t, (hWN htW).1, ⟨_, toContMDiff_toSmooth_cayleyParam t.property hs⟩, (hWN htW).2, ?_⟩
  filter_upwards [hsS] with x hx
  rw [← hΦη]
  simp only [Φ, cayleyParam_toEndomorphism_apply, hx]

/-- **Smooth tame structures approximate every tame structure of finite regularity.** On a compact
manifold without boundary with finite-dimensional model, let `σ` be a nondegenerate smooth
two-form. Every `Cⁿ` almost complex structure tamed by `σ` lies in the closure, for the `Cⁿ`
topology of a covering frame system of `End(TM)`, of the smooth almost complex structures tamed by
`σ`. -/
theorem mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) :
    let _ := frameTopology (n := n) e U hU
    J ∈ closure {J' : ContMDiffAlmostComplexStructure I n M |
      (∃ J'' : SmoothAlmostComplexStructure I M, J''.toContMDiff n = J') ∧
        ∀ x, (hσ.symplecticFormAt x).Tames (J'.almostComplexStructureAt x)} := by
  intro _
  refine closure_mono ?_
    (mem_closure_setOf_exists_toContMDiff_eq_and_tames_and_eventually_eq_frameTopology e U hU hσ
      hcover isClosed_empty hJ (by simp))
  exact fun _ hJ' ↦ ⟨hJ'.1, hJ'.2.1⟩

/-- **Smooth tame structures are dense.** On a compact manifold without boundary with
finite-dimensional model, let `σ` be a nondegenerate smooth two-form. In the space of `Cⁿ` almost
complex structures tamed by `σ`, with the `Cⁿ` topology of a covering frame system of `End(TM)`,
the smooth structures form a dense set. -/
theorem dense_setOf_exists_toContMDiff_eq_tames_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    Dense {J : {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} |
      ∃ J' : SmoothAlmostComplexStructure I M, J'.toContMDiff n = J.val} := by
  intro _ J
  refine closure_subtype.mpr (closure_mono ?_
    (mem_closure_setOf_exists_toContMDiff_eq_and_tames_frameTopology e U hU hσ hcover J.property))
  rintro _ ⟨⟨J'', rfl⟩, hJ'⟩
  exact ⟨⟨J''.toContMDiff n, hJ'⟩, ⟨J'', rfl⟩, rfl⟩

end ContMDiffAlmostComplexStructure

end TauCeti
