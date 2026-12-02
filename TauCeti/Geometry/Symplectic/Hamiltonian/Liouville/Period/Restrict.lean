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
(`IsLagrangianTorusFibration.exists_isIsotropicSectionOn`), recorded by the isotropy predicate
`TauCeti.SmoothTwoForm.IsIsotropicSectionOn`; such a section is Lagrangian since `B` has half the
dimension of `M`. A smooth local section `s₀` exists near `b₀` because
`π` is a surjective submersion; over its domain, `s₀` moved by a local primitive of the closed form
`s₀^* σ` is Lagrangian near `b₀`
(`IsLagrangianTorusFibration.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero`, for the
restricted fibration), and a section of the restricted fibration over `V` pulling the restricted
form back to zero over an open set `O ⊆ V` extends to an isotropic section of `π` over `O`
(`TauCeti.SmoothTwoForm.isIsotropicSectionOn_extend`). These local Lagrangian sections `s_i` over
the members of an open cover are the data of Duistermaat's torsor cocycle `s_j = s_i + t_ij`, whose
class is the Lagrangian class of a fibration that need not have any global section.

## Main definitions

* `TauCeti.SmoothTwoForm.IsIsotropicSectionOn`: a smooth isotropic section over an open set, pulling
  the form back to zero.

## Main results

* `IsLagrangianTorusFibration.restrictPreimage`: the restriction `π⁻¹(V) → V` is a regular
  Lagrangian torus fibration.
* `IsLagrangianTorusFibration.coe_fiberAction_restrictPreimage`,
  `IsLagrangianTorusFibration.periodLattice_restrictPreimage`: it has the fibre action and the
  period lattices of `π`.
* `IsLagrangianTorusFibration.exists_isIsotropicSectionOn`: `π` has smooth Lagrangian sections
  over a neighbourhood of every point of the base.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, apart from
`TauCeti.SmoothTwoForm.IsIsotropicSectionOn` and
`TauCeti.SmoothTwoForm.isIsotropicSectionOn_extend`.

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

namespace TauCeti.SmoothTwoForm

section LagrangianSection

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]

variable (σ : SmoothTwoForm I M) (J) (π : M → B) in
/-- **A smooth isotropic section over an open set.** The map `s : B → M` is smooth on the open set
`V`, is a section of `π` over `V`, and pulls `σ` back to zero at every point of `V`. For a regular
Lagrangian torus fibration, a smooth section over `V` pulling `σ` back to zero has Lagrangian
tangent images, since the base has half the dimension of `M`; these are the local Lagrangian
sections of Duistermaat's torsor cocycle. -/
structure IsIsotropicSectionOn (V : Opens B) (s : B → M) : Prop where
  /-- The section is smooth on `V`. -/
  contMDiffOn : ContMDiffOn J I ∞ s V
  /-- The section is a section of `π` over `V`. -/
  proj_apply : ∀ b ∈ V, π (s b) = b
  /-- The section pulls `σ` back to zero at every point of `V`. -/
  eval₂_eq_zero : ∀ b ∈ V, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0

/-- An isotropic section over `V` is an isotropic section over every smaller open set. -/
theorem IsIsotropicSectionOn.mono {σ : SmoothTwoForm I M} {π : M → B} {V W : Opens B}
    {s : B → M} (hs : σ.IsIsotropicSectionOn J π V s) (hWV : W ≤ V) :
    σ.IsIsotropicSectionOn J π W s :=
  ⟨hs.contMDiffOn.mono hWV, fun b hb ↦ hs.proj_apply b (hWV hb),
    fun b hb ↦ hs.eval₂_eq_zero b (hWV hb)⟩

/-- **Extending a section of a restricted fibration.** Let `V` be an open set of `B` and `m` a
smooth section over `V` of the restriction `π⁻¹(V) → V` of a continuous map `π`, pulling the
restriction of `σ` to `π⁻¹(V)` back to zero over an open set `O ⊆ V`. Then the extension of `m` to
`B` by any map `s₀` off `V` is a smooth isotropic section of `π` over `O`. -/
theorem isIsotropicSectionOn_extend {σ : SmoothTwoForm I M} {π : M → B} (hπ : Continuous π)
    {V O : Opens B} (hOV : O ≤ V) {m : V → V.comap ⟨π, hπ⟩} (hm : ContMDiff J I ∞ m)
    (hmπ : ∀ b, π (m b) = b)
    (hm0 : ∀ b : V, (b : B) ∈ O → ∀ v w : TangentSpace J b, SmoothBundleForm.eval₂
      (SmoothForm.mpullback (Subtype.val : V.comap ⟨π, hπ⟩ → M) contMDiff_subtypeVal σ) (m b)
      (mfderiv J I m b v) (mfderiv J I m b w) = 0)
    (s₀ : B → M) :
    σ.IsIsotropicSectionOn J π O (Subtype.val.extend (fun b : V ↦ (m b : M)) s₀) := by
  set s := Subtype.val.extend (fun b : V ↦ (m b : M)) s₀
  have hms : Subtype.val ∘ m = s ∘ Subtype.val :=
    funext fun b ↦ (Subtype.val_injective.extend_apply _ _ b).symm
  have hsb (b : B) (hb : b ∈ V) : s b = (m ⟨b, hb⟩ : M) :=
    Subtype.val_injective.extend_apply _ _ (⟨b, hb⟩ : V)
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb v w ↦ ?_⟩
  · have h1 : ContMDiffAt J I ∞ (Subtype.val ∘ m) (⟨b, hOV hb⟩ : V) :=
      (ContMDiffAt.subtypeVal_comp_iff _ m _).2 (hm _)
    rw [hms] at h1
    exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt
  · rw [hsb b (hOV hb)]
    exact hmπ ⟨b, hOV hb⟩
  · have key (u : TangentSpace J b) : mfderiv J I s b u = mfderiv J I m (⟨b, hOV hb⟩ : V) u :=
      (Manifold.mfderiv_apply_of_subtype_val_comp_eq (x := (⟨b, hOV hb⟩ : V)) hms u).symm
    rw [key, key, hsb b (hOV hb), ← SmoothTwoForm.eval₂_mpullback_subtype_val]
    exact hm0 ⟨b, hOV hb⟩ hb v w

end LagrangianSection

end TauCeti.SmoothTwoForm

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
fibration `π` has an open neighbourhood `W` over which `π` has a smooth isotropic section `s`,
pulling `σ` back to zero, which is Lagrangian since `B` has half the dimension of `M`. No global
section of `π` is needed. -/
theorem exists_isIsotropicSectionOn [BoundarylessManifold J B] (b₀ : B) :
    ∃ W : Opens B, b₀ ∈ W ∧ ∃ s : B → M, σ.IsIsotropicSectionOn J π W s := by
  -- A smooth local section `s₀` of the submersion `π` over an open neighbourhood `U` of `b₀`.
  obtain ⟨U, hU, hb₀U, s₀, hs₀m, hs₀⟩ :=
    h.isSubmersion.exists_contMDiffOn_section_of_surjective h.surjective b₀
  set V : Opens B := ⟨U, hU⟩
  set W := V.comap ⟨π, h.contMDiff.continuous⟩
  have h' := h.restrictPreimage V
  -- `s₀` is a global smooth section of the restriction of `π` over `U`.
  set sV : V → W := fun b ↦ ⟨s₀ b, by simp [W, V, hs₀ b b.property]⟩
  have hsV : ∀ b, (⟨π (sV b), (sV b).property⟩ : V) = b := fun b ↦ Subtype.ext (hs₀ b b.property)
  have hsVm : ContMDiff J I ∞ sV := fun b ↦
    (ContMDiffAt.subtypeVal_comp_iff W sV b).1 <| contMDiffAt_subtype_iff.2 <|
      hs₀m.contMDiffAt (hU.mem_nhds b.property)
  -- Moving `s₀` by a primitive of `s₀^* σ` gives a section `s'` over `U`, Lagrangian near `b₀`.
  obtain ⟨α, hα⟩ := h'.exists_eventually_eval₂_mfderiv_sectionMapGraph_eq_zero
    (hσc.mpullback _ _) hsV hsVm (⟨b₀, hb₀U⟩ : V)
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hα
  obtain ⟨O, hO, hOo, hb₀O⟩ := eventually_nhds_iff.1
    (Filter.Eventually.and (hU.mem_nhds hb₀U : ∀ᶠ b in 𝓝 b₀, b ∈ U) hα)
  -- Its extension to `B` by `s₀` is Lagrangian over `O`.
  exact ⟨⟨O, hOo⟩, hb₀O, _, isIsotropicSectionOn_extend h.contMDiff.continuous
    (O := ⟨O, hOo⟩) (fun b hb ↦ (hO b hb).1)
    (h'.contMDiff_sectionMapGraph (hσc.mpullback _ _) hsV hsVm α)
    (fun b ↦ congrArg Subtype.val (h'.proj_sectionMapGraph (hσc.mpullback _ _) hsV α b))
    (fun b hb v w ↦ (hO b hb).2 b rfl v w) s₀⟩

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
