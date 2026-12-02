/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The Lagrangian class of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`, and let `s` be a smooth section of `π`, with section map
`Φ_s : T*B → M`, `Φ_s(ξ) = (-ξ) • s(b)`. Duistermaat's Lagrangian class of `π` lives in the first
Čech cohomology of the sheaf `Z¹/Λ` of closed one-forms modulo the period lattice
(`TauCeti.closedFormModPresheaf J Λ`), and it is the obstruction to a global Lagrangian section.
This file provides the local Lagrangian sections through which a smooth section computes it.

Choose an open cover `(U i)` of `B` and smooth one-forms `α i` with `dα i = s^* σ` on `U i`, as
the Poincaré lemma allows near every point (`TauCeti.exists_primitiveCover`). Then
`s_i = Φ_s ∘ α i` is a Lagrangian section of `π` over `U i`
(`IsLagrangianTorusFibration.eval₂_mfderiv_sectionMapGraph_eq_zero`), and on `U i ∩ U j` the
section `s_j` is `s_i` moved by the closed one-form `α j - α i`
(`IsLagrangianTorusFibration.sectionMapGraph_sectionMapGraph`). The classes `[α j - α i]` modulo
the period lattice form the primitive cocycle of `s^* σ` (`TauCeti.primitiveCocycle`), the torsor
cocycle of the local Lagrangian sections `s_i`. Its class does not depend on the choice of the
primitives (`TauCeti.toHomology_primitiveCocycle_eq`). It is the image of the class of `s^* σ` in
`H¹(U; Z¹)` under the projection `Z¹ → Z¹/Λ` (`TauCeti.homologyMap_toHomology_primitiveCocycle`),
and it only depends on the de Rham class of `s^* σ`
(`TauCeti.toHomology_primitiveCocycle_eq_of_sub_mem_exactForms`); the class of `s^* σ` in
`H¹(U; Z¹)` vanishes exactly when `s^* σ` is exact
(`TauCeti.toHomology_primitiveCocycle_bot_eq_zero_iff`). The surjectivity of
`H²_dR(B) → H¹(U; Z¹)` is not formalized here.

A second smooth section `s'` is locally the section `s` moved by a one-form `a` with
`da = s^* σ - s'^* σ` (`IsLagrangianTorusFibration.exists_eventually_sectionMapGraph_eq`).

The torsor cocycle of arbitrary local Lagrangian sections, which needs no global section, is built
in `TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Torsor`. Since the
primitive cocycle is the torsor cocycle of the sections `Φ_s ∘ α i`, that file also derives that
the Lagrangian class does not depend on the section `s` and that it is the obstruction to a
Lagrangian section, equivalently to `π` being symplectomorphic over `B` to its model `T*B/Λ`, also
for the class `TauCeti.primitiveCechClass` of `s^* σ` in the Čech cohomology `H¹(B; Z¹/Λ)` of `B`,
independent of any cover. The comparison with the Chern class is not treated here.

## Main results

* `IsLagrangianTorusFibration.eval₂_mfderiv_sectionMapGraph_eq_zero`: the sections `Φ_s ∘ α i`
  moved by local primitives of `s^* σ` are Lagrangian.
* `IsLagrangianTorusFibration.exists_eventually_sectionMapGraph_eq`: a smooth section is locally
  the section `s` moved by a one-form.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Lagrangian class as the obstruction to a Lagrangian section).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2 (the Lagrangian class of a section, through `s^* σ`).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open CategoryTheory Opposite TopologicalSpace Function Set Filter
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

namespace IsLagrangianTorusFibration

variable [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B]
  [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed) {s : B → M}
  (hs : ∀ b, π (s b) = b) (hsm : ContMDiff J I ∞ s)

/-- Near a point where a smooth map `s'` is the section moved by a one-form `a`, it pulls `σ`
back to `s^* σ - da` there. -/
private theorem mpullback_apply_of_eventuallyEq_sectionMapGraph {s' : B → M}
    (hs'm : ContMDiff J I ∞ s') {a : SmoothForm J B ℝ 1} {y : B}
    (hy : s' =ᶠ[𝓝 y] h.sectionMapGraph hσc hs a) :
    (SmoothForm.mpullback s' hs'm σ).val y =
      (SmoothForm.mpullback s hsm σ).val y - (mextDerivₗ J 1 a).val y := by
  rw [SmoothForm.coe_mpullback, hy.mpullback_eq, ← SmoothForm.coe_mpullback _
    (h.contMDiff_sectionMapGraph hσc hs hsm a), h.mpullback_sectionMapGraph hσc hs hsm,
    AddSubgroupClass.coe_sub, Pi.sub_apply]

include hsm in
/-- **A smooth section is locally the section moved by a one-form `a`**: near every point `b`, a
smooth section `s'` is `Φ_s ∘ a` for a smooth one-form `a` on `B` whose exterior derivative is
`s^* σ - s'^* σ` near `b`. -/
theorem exists_eventually_sectionMapGraph_eq {s' : B → M} (hs'm : ContMDiff J I ∞ s')
    (hs' : ∀ b, π (s' b) = b) (b : B) :
    ∃ a : SmoothForm J B ℝ 1, ∀ᶠ y in 𝓝 b, h.sectionMapGraph hσc hs a y = s' y ∧
      (mextDerivₗ J 1 a).val y =
        (SmoothForm.mpullback s hsm σ).val y - (SmoothForm.mpullback s' hs'm σ).val y := by
  -- Lift `s'` near `b` through the local diffeomorphism `Φ_s`, and extend the lift by a bump.
  obtain ⟨W, -, hWo, hbW, c, hc, hcW⟩ := h.exists_contMDiffOn_sectionMap_eq hσc hs hsm isOpen_univ
    hs'm.contMDiffOn (fun y _ ↦ hs' y) (mem_univ b)
  have hcmk : ∀ y ∈ W, TotalSpace.mk' (F →L[ℝ] ℝ) y ((c y).snd : TangentSpace J y →L[ℝ] ℝ) = c y :=
    fun y hy ↦ TotalSpace.ext (hcW y hy).1.symm HEq.rfl
  obtain ⟨t, ha, -, -⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
    (V := fun y : B ↦ TangentSpace J y →L[ℝ] ℝ) (s := fun y ↦ (c y).snd) isCompact_singleton
    (by rw [nhdsSet_singleton]; exact hWo.mem_nhds hbW) (hc.congr hcmk)
  rw [nhdsSet_singleton] at ha
  obtain ⟨a, rfl⟩ := SmoothForm.degreeOneEquiv.surjective t
  -- Near `b`, the section moved by `a` is `s'`.
  have hga : ∀ᶠ y in 𝓝 b, h.sectionMapGraph hσc hs a y = s' y :=
    (ha.and (hWo.mem_nhds hbW)).mono fun y hy ↦ by
      rw [sectionMapGraph_apply, hy.1, hcmk y hy.2, (hcW y hy.2).2]
  refine ⟨a, (eventually_eventually_nhds.2 hga).mono
    fun y (hy : h.sectionMapGraph hσc hs a =ᶠ[𝓝 y] s') ↦ ⟨hy.self_of_nhds, ?_⟩⟩
  -- Like the moved section, `s'` pulls `σ` back to `s^* σ - da` at `y`.
  rw [h.mpullback_apply_of_eventuallyEq_sectionMapGraph hσc hs hsm hs'm hy.symm, sub_sub_cancel]

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1}
  (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y)

include hα in
/-- The sections `Φ_s ∘ α i` moved by local primitives `α i` of `s^* σ` are Lagrangian over the
`U i`. -/
theorem eval₂_mfderiv_sectionMapGraph_eq_zero (i : ι) (b : B) (hb : b ∈ U i)
    (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂ σ (h.sectionMapGraph hσc hs (α i) b)
      (mfderiv J I (h.sectionMapGraph hσc hs (α i)) b v)
      (mfderiv J I (h.sectionMapGraph hσc hs (α i)) b w) = 0 := by
  rw [← SmoothForm.eval₂_mpullback (h.sectionMapGraph hσc hs (α i))
      (h.contMDiff_sectionMapGraph hσc hs hsm (α i)) σ b v w,
    h.mpullback_sectionMapGraph hσc hs hsm, SmoothBundleForm.eval₂_sub,
    SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, hα i b hb, sub_self]

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate
