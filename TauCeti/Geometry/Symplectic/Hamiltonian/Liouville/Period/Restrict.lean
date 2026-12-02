/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Gluing
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Naturality
public import TauCeti.Geometry.Symplectic.Manifold.Opens
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Topology.Connected.Basic

/-!
# Restricting a regular Lagrangian torus fibration to an open subset of the base

Let `σ` be a nondegenerate two-form on a boundaryless manifold `M` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`).
Over an open subset `V` of the base, the restriction `π⁻¹(V) → V` of `π`, with the restriction of
`σ` to the open set `π⁻¹(V)`, is again a regular Lagrangian torus fibration
(`IsLagrangianTorusFibration.restrictPreimage`): it is a proper submersion, with the same
Lagrangian fibres. Its fibrewise action of the cotangent spaces is the restriction of that of `π`
(`IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage`), since the inclusion of `π⁻¹(V)` is
a symplectic map over the inclusion of `V`, whose differential is the identity; so the two
fibrations have the same period lattices
(`IsLagrangianTorusFibration.periodLattice_restrictPreimage`).

Sections of `π` over `V` are sections of the restricted fibration, which carries the whole theory
of sections of regular Lagrangian torus fibrations: section maps, moving a section by a one-form,
local primitives. Applied over a neighbourhood on which `π` has a smooth section, this gives
**local Lagrangian sections without a global section**: every point `b₀` of `B` has an open
neighbourhood `W` over which `π` has a smooth section `s` with `s^* σ = 0` on `W`
(`IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero`). A smooth
local section `s₀` exists near `b₀` because `π` is a surjective submersion; over its domain, `s₀`
moved by a local primitive of the closed form `s₀^* σ` is Lagrangian near `b₀`
(`IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero`, for the
restricted fibration). These local Lagrangian sections `s_i` over the members of an open cover are
the data of Duistermaat's torsor cocycle `s_j = s_i + t_ij` of a fibration that need not have any
global section, built in
`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Torsor`.

A section `s` of `π` over `V` is read as a global section of the restriction
(`IsLagrangianTorusFibration.restrictSection`), and a smooth section of the restriction extends to
a map `B → M` which is smooth on `V` with the same values and differentials there
(`IsLagrangianTorusFibration.exists_contMDiffOn_eq_restrictPreimage_extend`).

## Main results

* `IsLagrangianTorusFibration.restrictPreimage`: the restriction `π⁻¹(V) → V` is a regular
  Lagrangian torus fibration.
* `IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage`,
  `IsLagrangianTorusFibration.periodLattice_restrictPreimage`: it has the fibre action and the
  period lattices of `π`.
* `IsLagrangianTorusFibration.contMDiff_restrictSection`,
  `IsLagrangianTorusFibration.exists_contMDiffOn_eq_restrictPreimage_extend`: smooth sections over
  `V` are smooth sections of the restriction, and conversely after extension to `B`.
* `IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero`: `π` has
  smooth Lagrangian sections over a neighbourhood of every point of the base.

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
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  (h : hσ.IsLagrangianTorusFibration J π)

/-- **Restriction to an open subset of the base.** Over an open set `V` of the base of a regular
Lagrangian torus fibration `π`, the restriction `π⁻¹(V) → V` of `π` is a regular Lagrangian torus
fibration for the restriction of `σ` to the open set `π⁻¹(V)`. -/
theorem restrictPreimage (V : Opens B) :
    (hσ.mpullback_subtype_val (V.comap ⟨π, h.contMDiff.continuous⟩)).IsLagrangianTorusFibration J
      (fun x : V.comap ⟨π, h.contMDiff.continuous⟩ ↦ (⟨π x, x.property⟩ : V)) := by
  set W := V.comap ⟨π, h.contMDiff.continuous⟩
  set πV : W → V := fun x ↦ ⟨π x, x.property⟩
  have hπs : ContMDiff I J ∞ πV := ContMDiff.restrictPreimage h.contMDiff V
  have hdπ (x : W) (v : TangentSpace I x) : mfderiv I J πV x v = mfderiv I J π x v :=
    Manifold.mfderiv_restrictPreimage_apply h.contMDiff.continuous V v
  have hsurj (x : W) : Surjective (mfderiv I J πV x) := fun w ↦ by
    obtain ⟨v, hv⟩ := h.surjective_mfderiv x w
    exact ⟨v, (hdπ x v).trans hv⟩
  refine
    { isSubmersion :=
        (hπs.isSubmersionOfComplement_of_surjective_mfderiv (by simp) hsurj).isSubmersion
      isLagrangian_ker_mfderiv := fun x ↦ ?_
      isProperMap := h.isProperMap.restrictPreimage (V : Set B)
      isConnected_preimage_singleton := fun b ↦ ?_ }
  · have hω : (hσ.mpullback_subtype_val W).symplecticFormAt x = hσ.symplecticFormAt (x : M) :=
      SymplecticForm.toBilinForm_injective <| by
        rw [toBilinForm_symplecticFormAt, toBilinForm_symplecticFormAt,
          SmoothTwoForm.bilinFormAt_mpullback_subtype_val]
    have hker : (mfderiv I J πV x).ker = (mfderiv I J π x).ker := by
      ext v
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdπ]
      -- The tangent spaces at `πV x` in `V` and at `π x` in `B` are both the model space `F`, so
      -- the two vanishing conditions are the same statement.
      exact Iff.rfl
    rw [hω, hker]
    exact h.isLagrangian_ker_mfderiv x
  · have himage : Subtype.val '' (πV ⁻¹' {b}) = π ⁻¹' {(b : B)} :=
      (image_val_preimage_restrictPreimage (t := (V : Set B)) (f := π) (u := {b})).trans
        (by rw [image_singleton])
    exact Topology.IsInducing.subtypeVal.isConnected_image.1
      (himage ▸ h.isConnected_preimage_singleton b)

/-! ### Sections over an open subset of the base -/

section RestrictSection

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold J ∞ B]

variable (V : Opens B) {s : B → M} (hs : ∀ b ∈ V, π (s b) = b)

/-- **A section over an open set is a global section of the restriction.** A section `s` of `π`
over the open set `V`, as a global section of the restriction `π⁻¹(V) → V` (`restrictPreimage`). -/
@[expose]
def restrictSection (b : V) : V.comap ⟨π, h.contMDiff.continuous⟩ :=
  ⟨s b, show π (s b) ∈ V from (hs b b.property).symm ▸ b.property⟩

@[simp]
theorem coe_restrictSection (b : V) : (h.restrictSection V hs b : M) = s b :=
  (rfl)

/-- The restricted section is a section of the restriction `π⁻¹(V) → V`. -/
theorem proj_restrictSection (b : V) :
    (⟨π (h.restrictSection V hs b), (h.restrictSection V hs b).property⟩ : V) = b :=
  Subtype.ext (hs b b.property)

/-- A section smooth on `V` restricts to a smooth global section of `π⁻¹(V) → V`. -/
theorem contMDiff_restrictSection (hsm : ContMDiffOn J I ∞ s V) :
    ContMDiff J I ∞ (h.restrictSection V hs) :=
  fun b ↦ (ContMDiffAt.subtypeVal_comp_iff _ _ b).1 <| contMDiffAt_subtype_iff.2 <|
    hsm.contMDiffAt (V.isOpen.mem_nhds b.property)

/-- **Extending a section of the restriction.** A smooth map `s'` from `V` to `π⁻¹(V)`, extended
to `B` by a map `s₀` off `V`, is a map `g : B → M` with the values of `s'` on `V`, smooth on `V`,
whose differential at each point of `V` is that of `s'`. -/
theorem exists_contMDiffOn_eq_restrictPreimage_extend
    {s' : V → V.comap ⟨π, h.contMDiff.continuous⟩} (hs'm : ContMDiff J I ∞ s') (s₀ : B → M) :
    ∃ g : B → M, (∀ y (hy : y ∈ V), g y = s' ⟨y, hy⟩) ∧ (∀ y ∉ V, g y = s₀ y) ∧
      ContMDiffOn J I ∞ g V ∧
      ∀ y (hy : y ∈ V) (u : TangentSpace J y), mfderiv J I g y u = mfderiv J I s' ⟨y, hy⟩ u := by
  set g : B → M := Subtype.val.extend (fun b : V ↦ (s' b : M)) s₀
  have hgs' : Subtype.val ∘ s' = g ∘ Subtype.val :=
    funext fun b ↦ (Subtype.val_injective.extend_apply _ _ b).symm
  refine ⟨g, fun y hy ↦ Subtype.val_injective.extend_apply _ _ (⟨y, hy⟩ : V),
    fun y hy ↦ extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ hy (hb ▸ b.property),
    fun y hy ↦ (Manifold.contMDiffAt_extend_subtype_val_iff (x := (⟨y, hy⟩ : V)).2
      (contMDiff_subtypeVal.contMDiffAt.comp _ (hs'm _))).contMDiffWithinAt,
    fun y hy u ↦ (Manifold.mfderiv_apply_of_subtype_val_comp_eq (x := (⟨y, hy⟩ : V)) hgs' u).symm⟩

end RestrictSection

variable [T2Space M] [BoundarylessManifold I M] [T2Space B] (hσc : σ.IsClosed) (V : Opens B)

/-- **The fibre action of the restriction.** Over an open set `V` of the base, the action of a
covector `α` at `b ∈ V` on the fibre of the restriction `π⁻¹(V) → V` is the action of `α` on the
fibre of `π` over `b`. -/
@[simp]
theorem coe_fiberAction_restrictPreimage (b : V) (α : F →L[ℝ] ℝ)
    (x : (fun x : V.comap ⟨π, h.contMDiff.continuous⟩ ↦ (⟨π x, x.property⟩ : V)) ⁻¹' {b}) :
    (((h.restrictPreimage V).fiberAction (hσc.mpullback _ _) b α x :
        V.comap ⟨π, h.contMDiff.continuous⟩) : M) =
      h.fiberAction hσc b α ⟨x, congrArg Subtype.val x.property⟩ := by
  have := (h.restrictPreimage V).apply_fiberAction_comp_mfderiv (hσc.mpullback _ _) hσc
    contMDiff_subtypeVal rfl (fun z ↦ (bijective_mfderiv_subtype_val z).surjective) rfl h b α x
    ⟨x, congrArg Subtype.val x.property⟩ rfl
  have hα : (α.comp (mfderiv J J (Subtype.val : V → B) b) : F →L[ℝ] ℝ) = α :=
    α.comp_mfderiv_subtype_val
  rwa [hα] at this

/-- **The period lattice of the restriction.** Over an open set `V` of the base, the restriction
`π⁻¹(V) → V` has the period lattices of `π`. -/
@[simp]
theorem periodLattice_restrictPreimage (b : V) :
    (h.restrictPreimage V).periodLattice (hσc.mpullback _ _) b = h.periodLattice hσc b := by
  have := (h.restrictPreimage V).periodLattice_eq_comap (hσc.mpullback _ _) hσc
    contMDiff_subtypeVal rfl (fun z ↦ (bijective_mfderiv_subtype_val z).surjective)
    (g := (Subtype.val : V → B)) rfl h (b := b) Subtype.val_injective.injOn
  rw [this]
  ext α
  rw [AddSubgroup.mem_comap]
  exact iff_of_eq (congrArg (· ∈ _) (α.comp_mfderiv_subtype_val (J := J) (x := b)).symm)

include h hσc in
/-- **Local Lagrangian sections exist.** Every point `b₀` of the base of a regular Lagrangian torus
fibration `π` has an open neighbourhood `W` over which `π` has a smooth section `s` pulling `σ` back
to zero. No global section of `π` is needed. -/
theorem exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero [BoundarylessManifold J B]
    (b₀ : B) :
    ∃ W : Set B, IsOpen W ∧ b₀ ∈ W ∧ ∃ s : B → M, ContMDiffOn J I ∞ s W ∧
      (∀ b ∈ W, π (s b) = b) ∧ ∀ b ∈ W, ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0 := by
  -- A smooth local section `s₀` of the submersion `π` over an open neighbourhood `U` of `b₀`.
  obtain ⟨U, hU, hb₀U, s₀, hs₀m, hs₀⟩ :=
    h.isSubmersion.exists_contMDiffOn_section_of_surjective h.surjective b₀
  set V : Opens B := ⟨U, hU⟩
  have h' := h.restrictPreimage V
  -- `s₀` is a global smooth section of the restriction of `π` over `U`.
  have hsVm := h.contMDiff_restrictSection V hs₀ hs₀m
  -- Moving `s₀` by a primitive of `s₀^* σ` gives a section `s'` over `U`, Lagrangian near `b₀`.
  obtain ⟨α, hα⟩ := h'.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero
    (hσc.mpullback _ _) (h.proj_restrictSection V hs₀) hsVm (⟨b₀, hb₀U⟩ : V)
  set s' := h'.sectionMapGraph (hσc.mpullback _ _) (h.proj_restrictSection V hs₀) α
  -- Its extension to `B` by `s₀`.
  obtain ⟨s, hsb, -, hsm, hds⟩ := h.exists_contMDiffOn_eq_restrictPreimage_extend V
    (h'.contMDiff_sectionMapGraph (hσc.mpullback _ _) (h.proj_restrictSection V hs₀) hsVm α) s₀
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hα
  obtain ⟨O, hO, hOo, hb₀O⟩ := eventually_nhds_iff.1
    (Filter.Eventually.and (hU.mem_nhds hb₀U : ∀ᶠ b in 𝓝 b₀, b ∈ U) hα)
  refine ⟨O, hOo, hb₀O, s, hsm.mono fun b hb ↦ (hO b hb).1, fun b hb ↦ ?_, fun b hb v w ↦ ?_⟩
  · rw [hsb b (hO b hb).1]
    exact congrArg Subtype.val
      (h'.proj_sectionMapGraph (hσc.mpullback _ _) (h.proj_restrictSection V hs₀) α
        ⟨b, (hO b hb).1⟩)
  · rw [hds b (hO b hb).1, hds b (hO b hb).1, hsb b (hO b hb).1,
      ← SmoothTwoForm.eval₂_mpullback_subtype_val]
    exact (hO b hb).2 ⟨b, (hO b hb).1⟩ rfl v w

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
