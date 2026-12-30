/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Gluing
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Topology.Sets.OpenCover

/-!
# Restricting a regular Lagrangian torus fibration to an open subset of the base

Let `σ` be a nondegenerate two-form on `M` and `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`).
Over an open subset `V` of the base, the restriction `π⁻¹(V) → V` of `π`, with the restriction of
`σ` to the open set `π⁻¹(V)`, is again a regular Lagrangian torus fibration
(`IsLagrangianTorusFibration.restrictPreimage` in `Symplectic.Lagrangian.Fibration`). This
works also for manifolds with boundary.

For the results on fibre actions, periods and local Lagrangian sections, assume in addition
that `σ` is closed, the source model is finite-dimensional and boundaryless, and the total
space is Hausdorff. The fibrewise action of the restriction is the restriction of that of `π`
(`IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage`), since the inclusion of `π⁻¹(V)` is
a symplectic map over the inclusion of `V`, whose differential is the identity; so the two
fibrations have the same period lattices
(`IsLagrangianTorusFibration.periodLattice_restrictPreimage`).

Sections of `π` over `V` are sections of the restricted fibration
(`Set.restrictSection`), which carries the whole theory
of sections of regular Lagrangian torus fibrations: section maps, moving a section by a one-form,
local primitives. Applied over a neighbourhood on which `π` has a smooth section, this gives
**local Lagrangian sections without a global section**: every point `b₀` of `B` has an open
neighbourhood `W` over which `π` has a smooth section `s` with `s^* σ = 0` on `W`
(`IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero`). A smooth
local section `s₀` exists near `b₀` because `π` is a surjective submersion; over its domain, `s₀`
moved by a local primitive of the closed form `s₀^* σ` is Lagrangian near `b₀`
(`IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero`, for the
restricted fibration). These local Lagrangian sections `s_i` over the members of an open cover are
the data of Duistermaat's torsor cocycle `s_j = s_i + t_ij`, whose class is the Lagrangian class of
a fibration that need not have any global section.

## Main results

* `IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage`,
  `IsLagrangianTorusFibration.periodLattice_restrictPreimage`: it has the fibre action and the
  period lattices of `π`.
* `IsLagrangianTorusFibration.coe_sectionMapGraph_restrictPreimage`,
  `IsLagrangianTorusFibration.comp_sectionMapGraph_restrictPreimage_eq`: in the ambient fibre the
  section graph of a one-form `a` on `V` moves the section by `-a`.
* `IsLagrangianTorusFibration.contMDiffAt_of_eq_fiberAction`,
  `IsLagrangianTorusFibration.contMDiffAt_and_eval₂_mfderiv_eq_neg`: moving a smooth local section
  by `-γ` for a smooth one-form `γ` on `B` gives a smooth local section. If the original section
  is Lagrangian, the new one pulls `σ` back to `-dγ`.
* `IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero` and
  `IsLagrangianTorusFibration.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero`: `π`
  has smooth Lagrangian sections over an open cover indexed by the points of the base.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (local Lagrangian sections and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  (h : hσ.IsLagrangianTorusFibration J π)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] (hσc : σ.IsClosed) (V : Opens B)

/-- **The fibre action of the restriction.** Over an open set `V` of the base, the action of a
covector `α` at `b ∈ V` on the fibre of the restriction `π⁻¹(V) → V` is the action of `α` on the
fibre of `π` over `b`. -/
@[simp]
theorem coe_fiberAction_restrictPreimage (b : V) (α : F →L[ℝ] ℝ)
    (x : ((V : Set B).restrictPreimage π : V.comap ⟨π, h.contMDiff.continuous⟩ → V) ⁻¹' {b}) :
    (((h.restrictPreimage V).fiberAction (hσc.mpullback _ _) b α x :
        V.comap ⟨π, h.contMDiff.continuous⟩) : M) =
      h.fiberAction hσc b α ⟨x, congrArg Subtype.val x.property⟩ := by
  have := (h.restrictPreimage V).apply_fiberAction_comp_mfderiv hσc
    contMDiff_subtypeVal rfl (hdim := rfl) rfl h b α x ⟨x, congrArg Subtype.val x.property⟩ rfl
  have hα : (α.comp (mfderiv J J (Subtype.val : V → B) b) : F →L[ℝ] ℝ) = α :=
    α.comp_mfderiv_subtype_val
  erw [hα] at this
  exact this

/-- **The period lattice of the restriction.** Over an open set `V` of the base, the restriction
`π⁻¹(V) → V` has the period lattices of `π`. -/
@[simp]
theorem periodLattice_restrictPreimage (b : V) :
    (h.restrictPreimage V).periodLattice (hσc.mpullback _ _) b = h.periodLattice hσc b := by
  have := (h.restrictPreimage V).periodLattice_eq_comap hσc
    contMDiff_subtypeVal rfl rfl
    (g := (Subtype.val : V → B)) rfl h (b := b) Subtype.val_injective.injOn
  rw [this]
  ext α
  rw [AddSubgroup.mem_comap]
  exact iff_of_eq (congrArg (· ∈ _) (α.comp_mfderiv_subtype_val (J := J) (x := b)).symm)

/-! ### Moving a section over an open set -/

section Local

variable {V} {s : B → M}
include hσc

/-- On the restricted fibration the graph of a one-form `a` moves the section `s` by `-a`
in the ambient fibre. -/
theorem coe_sectionMapGraph_restrictPreimage (hs : ∀ b ∈ V, π (s b) = b)
    (a : SmoothForm J V ℝ 1) (y : V) :
    let p : C(M, B) := ⟨π, h.contMDiff.continuous⟩
    ((h.restrictPreimage V).sectionMapGraph
        (hσc.mpullback (Subtype.val : V.comap p → M) contMDiff_subtypeVal)
        (Set.restrictPreimage_restrictSection p hs) a y : M) =
      h.fiberAction hσc y (-SmoothForm.degreeOneEquiv a y) ⟨s y, hs y y.property⟩ := by
  intro p
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : V.comap p → M) contMDiff_subtypeVal
  have hsV := Set.restrictPreimage_restrictSection p hs
  refine (congrArg Subtype.val ((h'.sectionMapGraph_apply hσc' hsV a y).trans
    (h'.sectionMap_mk hσc' hsV y _))).trans ?_
  refine (h.coe_fiberAction_restrictPreimage hσc V y _ _).trans ?_
  exact congrArg (fun x ↦ (h.fiberAction hσc y (-SmoothForm.degreeOneEquiv a y) x : M))
    (Subtype.ext (Set.val_restrictSection_apply p hs y))

/-- Over `V`, moving the restricted section by the restriction of a one-form `γ` on `B` is moving
`s` by `γ`: if `g y = (-γ_y) • s y` on `V`, the section map of the restricted fibration, read in
`M`, is `g` on `V`. -/
theorem comp_sectionMapGraph_restrictPreimage_eq (hs : ∀ b ∈ V, π (s b) = b)
    (γ : SmoothForm J B ℝ 1) {g : B → M} (hg : ∀ y (hy : y ∈ V),
      g y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩) :
    let p : C(M, B) := ⟨π, h.contMDiff.continuous⟩
    Subtype.val ∘ (h.restrictPreimage V).sectionMapGraph
        (hσc.mpullback (Subtype.val : V.comap p → M)
          contMDiff_subtypeVal) (Set.restrictPreimage_restrictSection p hs)
        (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ) =
      g ∘ Subtype.val := by
  intro p
  set γV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ
  refine funext fun y ↦ ?_
  have hγV : SmoothForm.degreeOneEquiv γV y = SmoothForm.degreeOneEquiv γ (y : B) :=
    (SmoothForm.degreeOneEquiv_mpullback contMDiff_subtypeVal γ y).trans
      (SmoothForm.degreeOneEquiv γ y).comp_mfderiv_subtype_val
  rw [Function.comp_apply, Function.comp_apply, hg y y.property]
  refine (h.coe_sectionMapGraph_restrictPreimage hσc hs γV y).trans ?_
  exact congrArg (fun β : F →L[ℝ] ℝ ↦ (h.fiberAction hσc y (-β) ⟨s y, hs y y.property⟩ : M)) hγV

/-- **Moving a smooth local section by a one-form gives a smooth local section.** Let `s` be a
smooth section of `π` over an open set `V`, and let `g` be `s` moved by a one-form `γ` on `B`:
`g y = (-γ_y) • s y`. Then `g` is smooth at every point of `V`. -/
theorem contMDiffAt_of_eq_fiberAction (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b) (γ : SmoothForm J B ℝ 1) {b : B} (hb : b ∈ V) {g : B → M}
    (hg : ∀ y (hy : y ∈ V),
      g y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩) :
    ContMDiffAt J I ∞ g b := by
  let p : C(M, B) := ⟨π, h.contMDiff.continuous⟩
  -- Over `V`, `g` is the restricted section moved by the restriction of `γ`.
  have h1 := (ContMDiffAt.subtypeVal_comp_iff _ _ (⟨b, hb⟩ : V)).2
    ((h.restrictPreimage V).contMDiff_sectionMapGraph
      (hσc.mpullback (Subtype.val : V.comap p → M)
        contMDiff_subtypeVal) (Set.restrictPreimage_restrictSection p hs)
      (p.contMDiff_restrictSection hsm hs)
      (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ) ⟨b, hb⟩)
  rw [h.comp_sectionMapGraph_restrictPreimage_eq hσc hs γ hg] at h1
  exact contMDiffAt_subtype_iff.1 h1

/-- **Moving a local Lagrangian section by a one-form.** Let `s` be a smooth section of `π` over
an open set `V` pulling `σ` back to zero there, and let `g` be `s` moved by a one-form `γ` on `B`:
`g y = (-γ_y) • s y`. Then at every point `b ∈ V`, `g` is smooth and pulls `σ` back to `-dγ`. -/
theorem contMDiffAt_and_eval₂_mfderiv_eq_neg (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b)
    (hL : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0)
    (γ : SmoothForm J B ℝ 1) {b : B} (hb : b ∈ V)
    {g : B → M} (hg : ∀ y (hy : y ∈ V),
      g y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩) :
    ContMDiffAt J I ∞ g b ∧ ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (g b) (mfderiv J I g b v) (mfderiv J I g b w) =
        -SmoothBundleForm.eval₂ (mextDerivₗ J 1 γ) b v w := by
  let p : C(M, B) := ⟨π, h.contMDiff.continuous⟩
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : V.comap p → M) contMDiff_subtypeVal
  have hsVm := p.contMDiff_restrictSection hsm hs
  -- Over `V`, `g` is the restricted section moved by the restriction `γV` of `γ`.
  set γV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ
  set m := h'.sectionMapGraph hσc' (Set.restrictPreimage_restrictSection p hs) γV
  have hm : Subtype.val ∘ m = g ∘ Subtype.val :=
    h.comp_sectionMapGraph_restrictPreimage_eq hσc hs γ hg
  refine ⟨h.contMDiffAt_of_eq_fiberAction hσc hsm hs γ hb hg, fun v w ↦ ?_⟩
  -- At `b`, `m` pulls back the restriction of `σ` to `sV^* σ - dγV = -dγV`.
  have e1 := (SmoothForm.eval₂_mpullback m (h'.contMDiff_sectionMapGraph hσc' _ hsVm γV)
    (SmoothForm.mpullback (Subtype.val : V.comap p → M)
      contMDiff_subtypeVal σ) ⟨b, hb⟩ v w).symm.trans
    (congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ (⟨b, hb⟩ : V) v w)
      (h'.mpullback_sectionMapGraph hσc' (Set.restrictPreimage_restrictSection p hs) hsVm γV))
  have key (u : TangentSpace J b) : mfderiv J I g b u = mfderiv J I m ⟨b, hb⟩ u :=
    (Manifold.mfderiv_apply_of_subtype_val_comp_eq (x := ⟨b, hb⟩) hm u).symm
  have hgb : g b = (m ⟨b, hb⟩ : M) := (congrFun hm ⟨b, hb⟩).symm
  rw [key, key, hgb, ← SmoothTwoForm.eval₂_mpullback_subtype_val]
  exact e1.trans (p.eval₂_mpullback_restrictSection_sub_mextDerivₗ hsm hs hb
    (hL b hb) γ v w)

end Local

/-! ### Local Lagrangian sections -/

include h hσc in
/-- **Local Lagrangian sections exist.** Every point `b₀` of the base of a regular Lagrangian torus
fibration `π` has an open neighbourhood `W` over which `π` has a smooth section `s` pulling `σ` back
to zero. No global section of `π` is needed. -/
theorem exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero
    (b₀ : B) :
    ∃ W : Set B, IsOpen W ∧ b₀ ∈ W ∧ ∃ s : B → M, ContMDiffOn J I ∞ s W ∧
      (∀ b ∈ W, π (s b) = b) ∧ ∀ b ∈ W, ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0 := by
  have := h.finiteDimensional_base b₀
  -- A smooth local section `s₀` of the submersion `π` over an open neighbourhood `U` of `b₀`.
  obtain ⟨U, hU, hb₀U, s₀, hs₀m, hs₀⟩ :=
    h.isSubmersion.exists_contMDiffOn_section_of_surjective h.surjective b₀
  set V : Opens B := ⟨U, hU⟩
  let p : C(M, B) := ⟨π, h.contMDiff.continuous⟩
  set W := V.comap p
  have h' := h.restrictPreimage V
  -- `s₀` is a global smooth section of the restriction of `π` over `U`.
  have hsV := Set.restrictPreimage_restrictSection p (S := (V : Set B)) (s := s₀) hs₀
  have hsVm := p.contMDiff_restrictSection (V := V) hs₀m hs₀
  -- Moving `s₀` by a primitive of `s₀^* σ` gives a section `s'` over `U`, Lagrangian near `b₀`.
  obtain ⟨α, hα⟩ := h'.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero
    (hσc.mpullback _ _) hsV hsVm (⟨b₀, hb₀U⟩ : V)
  set s' := h'.sectionMapGraph (hσc.mpullback _ _) hsV α
  -- Its extension to `B` by `s₀`.
  set s : B → M := Subtype.val.extend (fun b : V ↦ (s' b : M)) s₀
  have hss' : Subtype.val ∘ s' = s ∘ Subtype.val :=
    funext fun b ↦ (Subtype.val_injective.extend_apply _ _ b).symm
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hα
  obtain ⟨O, hO, hOo, hb₀O⟩ := eventually_nhds_iff.1
    (Filter.Eventually.and (hU.mem_nhds hb₀U : ∀ᶠ b in 𝓝 b₀, b ∈ U) hα)
  have hsb (b : B) (hb : b ∈ U) : s b = (s' ⟨b, hb⟩ : M) :=
    Subtype.val_injective.extend_apply _ _ (⟨b, hb⟩ : V)
  refine ⟨O, hOo, hb₀O, s, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb v w ↦ ?_⟩
  · have h1 : ContMDiffAt J I ∞ (Subtype.val ∘ s') (⟨b, (hO b hb).1⟩ : V) :=
      (ContMDiffAt.subtypeVal_comp_iff W s' _).2
        (h'.contMDiff_sectionMapGraph (hσc.mpullback _ _) hsV hsVm α _)
    rw [hss'] at h1
    exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt
  · rw [hsb b (hO b hb).1]
    exact congrArg Subtype.val
      (h'.proj_sectionMapGraph (hσc.mpullback _ _) hsV α ⟨b, (hO b hb).1⟩)
  · have key (u : TangentSpace J b) :
        mfderiv J I s b u = mfderiv J I s' (⟨b, (hO b hb).1⟩ : V) u :=
      (Manifold.mfderiv_apply_of_subtype_val_comp_eq (x := (⟨b, (hO b hb).1⟩ : V)) hss' u).symm
    rw [key, key, hsb b (hO b hb).1, ← SmoothTwoForm.eval₂_mpullback_subtype_val]
    exact (hO b hb).2 ⟨b, (hO b hb).1⟩ rfl v w

include h hσc in
/-- **Local Lagrangian sections over an open cover.** The base of a regular Lagrangian torus
fibration `π` has an open cover `(U b)`, indexed by its points, together with smooth sections
`s b` of `π` over the `U b` pulling `σ` back to zero. -/
theorem exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero :
    ∃ (U : B → Opens B) (s : B → B → M), IsOpenCover U ∧
      (∀ i, ContMDiffOn J I ∞ (s i) (U i)) ∧ (∀ i, ∀ b ∈ U i, π (s i b) = b) ∧
        ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
          SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0 := by
  choose W hW hbW s hsm hs hL using h.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  exact ⟨fun b ↦ ⟨W b, hW b⟩, s, IsOpenCover.of_forall_exists_mem fun b ↦ ⟨b, hbW b⟩, hsm, hs,
    hL⟩

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
