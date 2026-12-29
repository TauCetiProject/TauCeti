/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Neighborhood
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap

/-!
# Graphs of one-forms in the Weinstein chart of the diagonal

Let `σ` be a symplectic form on a Hausdorff, second-countable manifold `M`, which need not be
compact. Weinstein's theorem identifies a neighbourhood `U` of the diagonal of
`(M × M, pr₂^* σ - pr₁^* σ)` with a neighbourhood `V` of the zero section of `(T*M, ω = -dλ)` by a
symplectomorphism `φ : U ≃ V` sending `(x, x)` to the zero covector at `x`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`).
This file reads graphs of one-forms through such a chart, as graphs of maps of `M`.

Let `α` be a one-form whose graph `s_α : x ↦ α_x` lies in `V`, and let
`f₁ = pr₁ ∘ φ⁻¹ ∘ s_α` and `f₂ = pr₂ ∘ φ⁻¹ ∘ s_α` be the two components of the image of the graph
in `M × M`. Since `φ⁻¹` carries `ω` to `pr₂^* σ - pr₁^* σ` and `s_α^* ω = -dα`,

`f₂^* σ - f₁^* σ = -dα`

(`Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_section`). No smallness is needed for this
identity, only that the graph lies in `V`. It is the case `S = s_α` of the identity
`S₂^* σ - S₁^* σ = S^* ω` for the components of `φ⁻¹ ∘ S`, where `S` is any smooth map into `T*M`
with values in `V`, for instance a family of graphs
(`Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_comp`).

When `α` is small, both components are diffeomorphisms, and the image of the graph of `α` is then
the graph of the diffeomorphism `h = f₂ ∘ f₁⁻¹`: it consists of the points `(f₁ x, h (f₁ x))`. The
identity above becomes `f₁^* (h^* σ - σ) = -dα`, so `h` is a symplectomorphism exactly when `α`
is closed (`Diffeomorph.mpullback_mpullback_sub_of_symm_section_eq_graph`,
`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`). Smallness is stated for
smooth families: if `M` is compact and `α_p`, `p ∈ P`, is a smooth family of one-forms with
`α_{p₀} = 0`, then for all `p` near `p₀` the graph of `α_p` lies in `V`, both of its components
are diffeomorphisms, and its image is the graph of a diffeomorphism `h_p` with
`f₁^* (h_p^* σ - σ) = -dα_p`, symplectic exactly when `α_p` is closed
(`Diffeomorph.eventually_exists_symm_section_eq_graph`). At `p₀` the graph is the zero section,
whose image is the diagonal, and both components are the identity; compactness of `M` keeps them
diffeomorphisms nearby (`TauCeti.eventually_exists_diffeomorph_coe_eq`). Applied to the path
`t ↦ t α` of a closed one-form, this gives, for all `t` near `0`, symplectomorphisms `h_t` whose
graphs are the images of the graphs of `t α`
(`Diffeomorph.eventually_exists_symm_section_smul_eq_graph`).

Conversely, when `M` is compact, maps near the identity are read in the chart as one-forms. Let
`k_p`, `p ∈ P`, be a smooth family of maps of `M` with `k_{p₀} = id`. For all `p` near `p₀` the
graph `{(x, k_p x)}` lies in `U`, and its image under `φ` projects to `M` by a diffeomorphism `g`,
which is the identity at `p₀`. So the image of the graph of `k_p` is the graph of the one-form
`θ` with `θ_y = φ(g⁻¹ y, k_p (g⁻¹ y))`, and with `f = g⁻¹` the identity above reads
`f^* (k_p^* σ - σ) = -dθ`. Hence `k_p` preserves `σ` exactly when `θ` is closed
(`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph`). No map `k_p` is assumed to be a
diffeomorphism. The one-form is determined by the graph of `k_p`: a one-form whose graph is carried
into the graph of `k_p` by `φ⁻¹` is `θ` (`Diffeomorph.eq_of_symm_section_mem_graph`). The one-forms
`θ_p` depend smoothly on `p`, on an open neighbourhood of `p₀`, and `θ_{p₀} = 0`
(`Diffeomorph.exists_contMDiff_symm_section_eq_graph`), since `g⁻¹` is a smooth family together
with `g`.

**Compact supports.** None of this needs `M` to be compact, as long as the families have compact
support. The chart carries a covector back to the diagonal exactly when it is zero
(`Diffeomorph.symm_section_eq_iff_val_eq_zero`), so where a one-form vanishes both components of
the image of its graph are the identity. Let `α_p` vanish, for `p` near `p₀`, outside a fixed
compact set `K`. Then the components of the images of the graphs agree off `K` with those at
`p₀`, and maps near a diffeomorphism which agree with it off a fixed compact set are again
diffeomorphisms (`TauCeti.eventually_exists_diffeomorph_comp_of_mem_of_isCompact`). So for `p` near
`p₀` the image of the graph of `α_p` is the graph of a diffeomorphism `h_p` equal to the identity
outside `K`, and `f^* (h_p^* σ - σ) = -dα_p` as before
(`Diffeomorph.eventually_exists_symm_section_eq_graph_of_isCompact`). Conversely, maps `k_p` near
the identity which are the identity outside `K` are read as one-forms `θ_p` vanishing outside `K`,
depending smoothly on `p` (`Diffeomorph.exists_contMDiff_symm_section_eq_graph_of_isCompact`,
`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_of_isCompact`): the projection `g`
is the identity outside `K`, and there the graph of `k_p` is the diagonal, the image of the zero
section. The diffeomorphisms `f` and `h_p` lie in `Diffeomorph.fixingSubgroup Kᶜ`. The statements
for compact `M` are the case `K = M`.

## Main results

* `Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_comp`: the two components of the image of a
  map `S` into `V` pull `σ` back to forms differing by `S^* ω`.
* `Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_section`: the two components of the image of
  the graph of `α` pull `σ` back to forms differing by `-dα`.
* `Diffeomorph.mpullback_mpullback_sub_of_symm_section_eq_graph`,
  `Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`: if the image of the graph of
  `α` is the graph of a diffeomorphism `h`, then `h` preserves `σ` exactly when `α` is closed.
* `Diffeomorph.exists_symm_section_eq_of_eq_zero`: a chart sending the diagonal to the zero
  section carries the graph of the zero one-form back onto the diagonal.
* `Diffeomorph.symm_section_eq_iff_val_eq_zero`: such a chart carries a covector `α_x` back to
  `(x, x)` exactly when it is zero.
* `Diffeomorph.apply_eq_self_and_apply_eq_self_of_symm_section_eq_graph`: if the image of the graph
  of `α` is the graph of `h`, parametrized by `f`, then `f` and `h` fix every point where `α`
  vanishes.
* `Diffeomorph.eventually_exists_symm_section_eq_graph_of_isCompact`: in a smooth family of
  one-forms vanishing at `p₀` and, near `p₀`, outside a fixed compact set `K`, the images of the
  graphs near `p₀` are graphs of diffeomorphisms `h_p` equal to the identity outside `K`, symplectic
  exactly when the one-form is closed.
* `Diffeomorph.eventually_exists_symm_section_smul_eq_graph_of_isCompact`: for a closed one-form
  vanishing outside `K` and `t` near `0`, the image of the graph of `t α` is the graph of a
  symplectomorphism equal to the identity outside `K`.
* `Diffeomorph.eventually_exists_symm_section_eq_graph`: on a compact manifold, in a smooth family
  of one-forms vanishing at `p₀`, the images of the graphs near `p₀` are graphs of diffeomorphisms
  `h_p`, symplectic exactly when the one-form is closed.
* `Diffeomorph.eventually_exists_symm_section_smul_eq_graph`: on a compact manifold, for a closed
  one-form `α` and `t` near `0`, the image of the graph of `t α` is the graph of a
  symplectomorphism.
* `Diffeomorph.exists_contMDiff_symm_section_eq_graph`,
  `Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph`: on a compact manifold, in a
  smooth family of maps through the identity, the graphs of the maps near the identity are images
  of graphs of a smooth family of one-forms `θ`, closed exactly when the map preserves `σ`.
* `Diffeomorph.exists_contMDiff_symm_section_eq_graph_of_isCompact`,
  `Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_of_isCompact`: the same for maps
  equal to the identity outside a fixed compact set `K`, read as one-forms vanishing outside `K`,
  on a manifold which need not be compact.
* `Diffeomorph.exists_contMDiff_symm_section_eq_graph_of_proj`,
  `Diffeomorph.contMDiff_family_of_symm_section_eq_graph`: over a boundaryless parameter manifold
  modelled on a complete space, smooth families of maps whose graphs project by diffeomorphisms are
  read as smooth families of one-forms, and smooth families of one-forms whose images are graphs
  are read as smooth families of maps.
* `Diffeomorph.eq_of_symm_section_mem_graph`: the one-form whose graph is carried onto the graph of
  a map is unique.
* `Diffeomorph.eq_of_symm_section_eq_graph`: the diffeomorphism whose graph is the image of the
  graph of a one-form is unique.
* `Diffeomorph.exists_smoothForm_of_proj_eq`: a smooth map into `T*M` over the identity, with
  values `φ(u y)`, is the graph of a one-form carried by `φ⁻¹` onto `{u x}`.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Chapter 10 (the Weinstein chart of the diagonal and the flux homomorphism).
* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold IX ∞ X] in
/-- The image under the inverse of a chart `φ : U ≃ V` of a smooth map into `T*M` with values in
`V` is a smooth map into `M × M`. -/
theorem contMDiff_symm_comp {S : X → CotangentBundle I M}
    (hS : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S) (hSV : ∀ y, S y ∈ V) :
    ContMDiff IX (I.prod I) ∞ fun y ↦ (φ.symm ⟨S y, hSV y⟩ : M × M) :=
  contMDiff_subtypeVal.comp (φ.symm.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff V _).1 hS))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The image under the inverse of a chart `φ : U ≃ V` of the graph of a one-form `α` lying in
`V` is a smooth map `M → M × M`. -/
theorem contMDiff_symm_section {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V) :
    ContMDiff I (I.prod I) ∞ fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M) :=
  φ.contMDiff_symm_comp (SmoothForm.degreeOneEquiv α).contMDiff hα

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The Weinstein chart reads maps into `T*M` as pairs of maps.** Let `φ : U ≃ V` pull the
restriction of the canonical form `ω` of `T*M` back to the restriction of `pr₂^* σ - pr₁^* σ`, and
let `S : X → T*M` be a smooth map with values in `V`. Then the two components `S₁, S₂ : X → M` of
`φ⁻¹ ∘ S` satisfy `S₂^* σ - S₁^* σ = S^* ω`. -/
theorem mpullback_snd_sub_mpullback_fst_symm_comp
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {S : X → CotangentBundle I M} (hS : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S)
    (hSV : ∀ y, S y ∈ V) :
    SmoothForm.mpullback (fun y ↦ (φ.symm ⟨S y, hSV y⟩ : M × M).2)
        (contMDiff_snd.comp (φ.contMDiff_symm_comp hS hSV)) σ -
      SmoothForm.mpullback (fun y ↦ (φ.symm ⟨S y, hSV y⟩ : M × M).1)
        (contMDiff_fst.comp (φ.contMDiff_symm_comp hS hSV)) σ =
      SmoothForm.mpullback S hS (CotangentBundle.symplecticForm I M) := by
  -- Pull the chart equation back along `S`, read in `V`.
  have h := congrArg (SmoothForm.mpullback _
    ((ContMDiff.subtypeVal_comp_iff V fun y ↦ (⟨S y, hSV y⟩ : V)).1 hS))
    (SmoothForm.mpullback_symm_eq_of_mpullback_eq hφσ)
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback] at h
  -- The left side is `-(pr₁^* σ - pr₂^* σ)` pulled back along `φ⁻¹ ∘ S`, the right side is `S^* ω`.
  refine Eq.trans ?_ (h.trans (SmoothForm.mpullback_congr _ _ (funext fun _ ↦ rfl) _))
  rw [SmoothTwoForm.twistedProd_def, map_neg, map_sub, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, neg_sub]
  -- Both sides pull `σ` back along the same maps, written as composites on the right.
  exact congrArg₂ (· - ·) (SmoothForm.mpullback_congr _ _ (funext fun _ ↦ rfl) σ)
    (SmoothForm.mpullback_congr _ _ (funext fun _ ↦ rfl) σ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The Weinstein chart reads graphs of one-forms as pairs of maps.** Let `φ : U ≃ V` pull the
restriction of the canonical form `ω` of `T*M` back to the restriction of `pr₂^* σ - pr₁^* σ`, and
let the graph of a one-form `α` lie in `V`. Then the two components `f₁, f₂ : M → M` of the
image `φ⁻¹(α_x)` of the graph satisfy `f₂^* σ - f₁^* σ = -dα`. -/
theorem mpullback_snd_sub_mpullback_fst_symm_section
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V) :
    SmoothForm.mpullback (fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M).2)
        (contMDiff_snd.comp (φ.contMDiff_symm_section hα)) σ -
      SmoothForm.mpullback (fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M).1)
        (contMDiff_fst.comp (φ.contMDiff_symm_section hα)) σ =
      -mextDerivₗ I 1 α :=
  (φ.mpullback_snd_sub_mpullback_fst_symm_comp hφσ _ hα).trans
    (CotangentBundle.mpullback_symplecticForm α)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The Weinstein chart reads graphs of one-forms as graphs of maps.** Let `φ : U ≃ V` pull the
restriction of the canonical form `ω` of `T*M` back to the restriction of `pr₂^* σ - pr₁^* σ`, let
the graph of a one-form `α` lie in `V`, and let `f`, `h` be diffeomorphisms of `M` with
`φ⁻¹(α_x) = (f x, h (f x))`, so that the image of the graph of `α` is the graph of `h`. Then
`f^* (h^* σ - σ) = -dα`. -/
theorem mpullback_mpullback_sub_of_symm_section_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V)
    {f h : M ≃ₘ⟮I, I⟯ M} (hgraph : ∀ x, (φ.symm ⟨_, hα x⟩ : M × M) = (f x, h (f x))) :
    SmoothForm.mpullback f f.contMDiff (SmoothForm.mpullback h h.contMDiff σ - σ) =
      -mextDerivₗ I 1 α := by
  -- The two components of the image of the graph are `f` and `h ∘ f`.
  have hf : ⇑f = fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M).1 :=
    funext fun x ↦ (congrArg Prod.fst (hgraph x)).symm
  have hhf : ⇑h ∘ ⇑f = fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M).2 :=
    funext fun x ↦ (congrArg Prod.snd (hgraph x)).symm
  rw [map_sub, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (contMDiff_snd.comp (φ.contMDiff_symm_section hα)) hhf,
    SmoothForm.mpullback_congr _ (contMDiff_fst.comp (φ.contMDiff_symm_section hα)) hf]
  exact φ.mpullback_snd_sub_mpullback_fst_symm_section hφσ hα

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **A graph of a one-form in the Weinstein chart is symplectic exactly when the one-form is
closed.** Let `φ : U ≃ V` pull the restriction of the canonical form `ω` of `T*M` back to the
restriction of `pr₂^* σ - pr₁^* σ`, let the graph of a one-form `α` lie in `V`, and let `f`, `h`
be diffeomorphisms of `M` with `φ⁻¹(α_x) = (f x, h (f x))`. Then `h` preserves `σ` exactly when
`α` is closed. -/
theorem mpullback_eq_iff_isClosed_of_symm_section_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V)
    {f h : M ≃ₘ⟮I, I⟯ M} (hgraph : ∀ x, (φ.symm ⟨_, hα x⟩ : M × M) = (f x, h (f x))) :
    SmoothForm.mpullback h h.contMDiff σ = σ ↔ α.IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, ← neg_eq_zero,
    ← φ.mpullback_mpullback_sub_of_symm_section_eq_graph hφσ hα hgraph, ← sub_eq_zero]
  refine ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ ?_⟩
  -- Pullback along the diffeomorphism `f` is injective.
  have := congrArg (SmoothForm.mpullback f.symm f.symm.contMDiff) h0
  rwa [SmoothForm.mpullback_symm_mpullback, map_zero] at this

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The chart carries exactly the zero covectors back to the diagonal.** If the chart `φ` sends
each diagonal point `(x, x)` to the zero covector at `x` and the graph of a one-form `α` lies in
`V`, then `φ⁻¹` carries the covector `α_x` to `(x, x)` exactly when `α` vanishes at `x`. -/
theorem symm_section_eq_iff_val_eq_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V) {x : M} :
    (φ.symm ⟨_, hα x⟩ : M × M) = (x, x) ↔ α.val x = 0 := by
  rw [← SmoothForm.degreeOneEquiv_apply_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · -- `α_x` is the image under `φ` of `(x, x)`, the zero covector at `x`.
    have hv : (⟨_, hα x⟩ : V) = φ ⟨(x, x), (hφ₀ x).1⟩ := φ.symm_apply_eq.1 (Subtype.ext h)
    exact TotalSpace.mk_injective x ((congrArg Subtype.val hv).trans (hφ₀ x).2)
  · have hpt : (⟨_, hα x⟩ : V) = φ ⟨(x, x), (hφ₀ x).1⟩ := by
      refine Subtype.ext ((congrArg (TotalSpace.mk' (E →L[ℝ] ℝ) x) hx).trans ?_)
      rw [(hφ₀ x).2]
      simp [zeroSection]
    rw [hpt, φ.symm_apply_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The chart carries the zero section back to the diagonal.** If the chart `φ` sends each
diagonal point `(x, x)` to the zero covector at `x`, then the graph of a vanishing one-form `α`
lies in `V` and `φ⁻¹` carries it onto the diagonal. -/
theorem exists_symm_section_eq_of_eq_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {α : SmoothForm I M ℝ 1} (hα : α = 0) :
    ∃ hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V,
      ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (x, x) := by
  subst hα
  have hzero (x : M) : TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv 0 x) = φ ⟨(x, x), (hφ₀ x).1⟩ := by
    rw [(hφ₀ x).2]
    simp [zeroSection]
  have hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv 0 x) ∈ V :=
    fun x ↦ hzero x ▸ (φ _).property
  exact ⟨hV, fun _ ↦ (φ.symm_section_eq_iff_val_eq_zero hφ₀ hV).2 (by simp)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **Where a one-form vanishes, the image of its graph is fixed.** If the chart `φ` sends each
diagonal point `(x, x)` to the zero covector at `x`, the graph of `α` lies in `V`, its image under
`φ⁻¹` is the graph `φ⁻¹(α_x) = (f x, h (f x))` of maps `f h : M → M`, and `α` vanishes at `x`, then
`f x = x` and `h x = x`. -/
theorem apply_eq_self_and_apply_eq_self_of_symm_section_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V) {f h : M → M}
    {x : M} (hgraph : (φ.symm ⟨_, hα x⟩ : M × M) = (f x, h (f x))) (hx : α.val x = 0) :
    f x = x ∧ h x = x := by
  obtain ⟨h₁, h₂⟩ :=
    Prod.mk.inj (hgraph.symm.trans ((φ.symm_section_eq_iff_val_eq_zero hφ₀ hα).2 hx))
  exact ⟨h₁, (congrArg h h₁).symm.trans h₂⟩

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- In a smooth family of one-forms `α_p` vanishing at `p₀`, and for `p` near `p₀` outside a fixed
compact set `K`, for every `p` near `p₀` the graph of `α_p` lies in `V`, and its image under `φ⁻¹`
followed by a smooth map `pr : M × M → M` which is the identity on the diagonal, such as either
projection, is a diffeomorphism of `M`. -/
private theorem eventually_exists_diffeomorph_eq_comp_symm_section [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {α : P → SmoothForm I M ℝ 1}
    (hα : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (α q.1) q.2))
    {p₀ : P} (hα₀ : α p₀ = 0) {K : Set M} (hK : IsCompact K)
    (hαK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, (α p).val x = 0) {pr : M × M → M}
    (hpr : ContMDiff (I.prod I) I ∞ pr) (hpr₀ : ∀ x, pr (x, x) = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (α p) x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ x, f x = pr (φ.symm ⟨_, hV x⟩) := by
  -- At `p₀` the graph is the zero section, which the chart sends back to the diagonal.
  obtain ⟨hSV₀, hsymm₀⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ hα₀
  refine eventually_exists_diffeomorph_comp_of_mem_of_isCompact hα
    (ψ := fun v : V ↦ pr (φ.symm v : M × M)) (hpr.comp (contMDiff_subtypeVal.comp
      φ.symm.contMDiff)) (by simp) hSV₀ (Diffeomorph.refl I M ∞)
      (fun x ↦ (congrArg pr (hsymm₀ x)).trans (hpr₀ x)) hK ?_
  -- Outside `K` the graphs near `p₀` are the zero section, the graph at `p₀`.
  filter_upwards [hαK] with p hp x hx
  simp [hα₀, SmoothForm.degreeOneEquiv_apply_eq_zero_iff.2 (hp x hx)]

/-- **Graphs of small compactly supported one-forms in the Weinstein chart of the diagonal are
graphs of compactly supported diffeomorphisms.** Let `φ : U ≃ V` be a chart from a neighbourhood of
the diagonal of `M × M` to a neighbourhood of the zero section of `T*M`, sending `(x, x)` to the
zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`, as in Weinstein's theorem. Let
`α_p`, `p ∈ P`, be a smooth family of one-forms with `α_{p₀} = 0`, which for `p` near `p₀` vanish
outside a fixed compact set `K`. Then for every `p` near `p₀`, the graph of `α_p` lies in `V`, and
there are diffeomorphisms `f` and `h` of `M`, both equal to the identity outside `K`, such that the
image of the graph is `φ⁻¹(α_p x) = (f x, h (f x))`, the graph of `h`. Moreover
`f^* (h^* σ - σ) = -dα_p`, so `h` preserves `σ` exactly when `α_p` is closed. The manifold `M`
need not be compact. -/
theorem eventually_exists_symm_section_eq_graph_of_isCompact [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : P → SmoothForm I M ℝ 1}
    (hα : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (α q.1) q.2))
    {p₀ : P} (hα₀ : α p₀ = 0) {K : Set M} (hK : IsCompact K)
    (hαK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, (α p).val x = 0) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (α p) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))) ∧
      f ∈ Diffeomorph.fixingSubgroup Kᶜ ∧ h ∈ Diffeomorph.fixingSubgroup Kᶜ ∧
      SmoothForm.mpullback f f.contMDiff (SmoothForm.mpullback h h.contMDiff σ - σ) =
        -mextDerivₗ I 1 (α p) ∧
      (SmoothForm.mpullback h h.contMDiff σ = σ ↔ (α p).IsClosed) := by
  filter_upwards [φ.eventually_exists_diffeomorph_eq_comp_symm_section hφ₀ hα hα₀ hK hαK
      contMDiff_fst fun _ ↦ rfl, φ.eventually_exists_diffeomorph_eq_comp_symm_section hφ₀ hα hα₀
      hK hαK contMDiff_snd fun _ ↦ rfl, hαK] with p hp₁ hp₂ hpK
  obtain ⟨hV, f, hf⟩ := hp₁
  obtain ⟨_, g, hg⟩ := hp₂
  -- The two components of the image of the graph are `f` and `g`, and it is the graph of
  -- `h = g ∘ f⁻¹`.
  set h := f.symm.trans g with hh
  have hgraph (x : M) : (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x)) :=
    Prod.ext (hf x).symm (by simpa [hh] using (hg x).symm)
  -- Outside `K` the one-form vanishes, so the chart carries its graph to the diagonal.
  have hfix (x : M) (hx : x ∈ Kᶜ) : f x = x ∧ h x = x :=
    φ.apply_eq_self_and_apply_eq_self_of_symm_section_eq_graph hφ₀ hV (hgraph x) (hpK x hx)
  exact ⟨hV, f, h, hgraph, mem_fixingSubgroup_of_forall fun x hx ↦ (hfix x hx).1,
    mem_fixingSubgroup_of_forall fun x hx ↦ (hfix x hx).2,
    φ.mpullback_mpullback_sub_of_symm_section_eq_graph hφσ hV hgraph,
    φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV hgraph⟩

/-- **Graphs of small one-forms in the Weinstein chart of the diagonal are graphs of
diffeomorphisms.** Let `M` be compact and let `φ : U ≃ V` be a chart from a neighbourhood of the
diagonal of `M × M` to a neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero
covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`, as in Weinstein's theorem. Let
`α_p`, `p ∈ P`, be a smooth family of one-forms with `α_{p₀} = 0`. Then for every `p` near `p₀`,
the graph of `α_p` lies in `V`, and there are diffeomorphisms `f` and `h` of `M` such that the
image of the graph is `φ⁻¹(α_p x) = (f x, h (f x))`, the graph of `h`. Moreover
`f^* (h^* σ - σ) = -dα_p`, so `h` preserves `σ` exactly when `α_p` is closed. -/
theorem eventually_exists_symm_section_eq_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : P → SmoothForm I M ℝ 1}
    (hα : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (α q.1) q.2))
    {p₀ : P} (hα₀ : α p₀ = 0) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (α p) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))) ∧
      SmoothForm.mpullback f f.contMDiff (SmoothForm.mpullback h h.contMDiff σ - σ) =
        -mextDerivₗ I 1 (α p) ∧
      (SmoothForm.mpullback h h.contMDiff σ = σ ↔ (α p).IsClosed) :=
  (φ.eventually_exists_symm_section_eq_graph_of_isCompact hφ₀ hφσ hα hα₀ isCompact_univ
    (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)).mono
    fun _ ⟨hV, f, h, hgraph, _, _, hpull, hiff⟩ ↦ ⟨hV, f, h, hgraph, hpull, hiff⟩

/-- **Graphs of small multiples of a compactly supported closed one-form are graphs of compactly
supported symplectomorphisms.** Let `φ : U ≃ V` be a Weinstein chart of the diagonal, as in
`Diffeomorph.eventually_exists_symm_section_eq_graph_of_isCompact`. For a closed one-form `α` on
`M` vanishing outside a compact set `K`, and every `t` near `0`, the graph of `t • α` lies in `V`,
and its image under `φ⁻¹` is the graph of a diffeomorphism `h` of `M` which preserves `σ` and is
the identity outside `K`. -/
theorem eventually_exists_symm_section_smul_eq_graph_of_isCompact [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1} (hα : α.IsClosed) {K : Set M} (hK : IsCompact K)
    (hαK : ∀ x ∉ K, α.val x = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (t • α) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))) ∧
      f ∈ Diffeomorph.fixingSubgroup Kᶜ ∧ h ∈ Diffeomorph.fixingSubgroup Kᶜ ∧
      SmoothForm.mpullback h h.contMDiff σ = σ := by
  filter_upwards [φ.eventually_exists_symm_section_eq_graph_of_isCompact hφ₀ hφσ
    (α := fun t : ℝ ↦ t • α) (CotangentBundle.contMDiff_smul_section α) (zero_smul ℝ α) hK
    (.of_forall fun t x hx ↦ by simp [hαK x hx])] with t ht
  obtain ⟨hV, f, h, hgraph, hf, hh, -, hiff⟩ := ht
  refine ⟨hV, f, h, hgraph, hf, hh, hiff.2 ?_⟩
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_smul,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero α).1 hα, smul_zero]

/-- **Graphs of small multiples of a closed one-form are graphs of symplectomorphisms.** Let `M` be
compact and let `φ : U ≃ V` be a Weinstein chart of the diagonal, as in
`Diffeomorph.eventually_exists_symm_section_eq_graph`. For a closed one-form `α` on `M` and every
`t` near `0`, the graph of `t • α` lies in `V`, and its image under `φ⁻¹` is the graph of a
diffeomorphism `h` of `M` preserving `σ`. -/
theorem eventually_exists_symm_section_smul_eq_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1} (hα : α.IsClosed) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (t • α) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))) ∧
      SmoothForm.mpullback h h.contMDiff σ = σ :=
  (φ.eventually_exists_symm_section_smul_eq_graph_of_isCompact hφ₀ hφσ hα isCompact_univ
    fun x hx ↦ absurd (mem_univ x) hx).mono
    fun _ ⟨hV, f, h, hgraph, _, _, hσ⟩ ↦ ⟨hV, f, h, hgraph, hσ⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The image of a graph in the Weinstein chart determines the one-form.** Let `φ : U ≃ V` be a
chart into `T*M` and `k : M → M` a map. If the image under `φ⁻¹` of the graph of a one-form `α`
contains the whole graph `{(z, k z)}` of `k`, and the image of the graph of a one-form `β` lies in
it, then `β = α`. -/
theorem eq_of_symm_section_mem_graph {α β : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V)
    (hβ : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv β x) ∈ V) {k : M → M}
    (hαk : ∀ z, ∃ x, (φ.symm ⟨_, hα x⟩ : M × M) = (z, k z))
    (hβk : ∀ x, ∃ z, (φ.symm ⟨_, hβ x⟩ : M × M) = (z, k z)) : β = α := by
  refine SmoothForm.degreeOneEquiv.injective (ContMDiffSection.ext fun y ↦ ?_)
  obtain ⟨z, hz⟩ := hβk y
  obtain ⟨x, hx⟩ := hαk z
  -- The covectors `β_y` and `α_x` have the same image under the injective map `φ⁻¹`.
  have h : (⟨_, hβ y⟩ : V) = ⟨_, hα x⟩ := φ.symm.injective (Subtype.ext (hz.trans hx.symm))
  have h' := congrArg Subtype.val h
  obtain ⟨rfl, h''⟩ := TotalSpace.mk.inj h'
  exact eq_of_heq h''

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The image of a graph in the Weinstein chart determines the map.** Let `φ : U ≃ V` be a chart
into `T*M`. If the image under `φ⁻¹` of the graph of a one-form `α` is the graph of a diffeomorphism
`h`, parametrized as `(f x, h (f x))`, and the image of the graph of `β = α` is the graph of `h'`,
then `h = h'`. -/
theorem eq_of_symm_section_eq_graph {α β : SmoothForm I M ℝ 1} (hαβ : α = β)
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V)
    (hβ : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv β x) ∈ V)
    {f h f' h' : M ≃ₘ⟮I, I⟯ M} (hgr : ∀ x, (φ.symm ⟨_, hα x⟩ : M × M) = (f x, h (f x)))
    (hgr' : ∀ x, (φ.symm ⟨_, hβ x⟩ : M × M) = (f' x, h' (f' x))) : h = h' := by
  subst hαβ
  refine Diffeomorph.ext fun z ↦ ?_
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((hgr (f.symm z)).symm.trans (hgr' (f.symm z)))
  rwa [← h₁, f.apply_symm_apply] at h₂

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **A map into `T*M` over the identity is the graph of a one-form.** Let `φ : U ≃ V` be a chart
into `T*M`, and let `S : M → T*M` be a smooth map lying over the identity of `M`, whose value at `y`
is the image under `φ` of a point `u y` of `U`. Then `S` is the graph `x ↦ θ_x` of a one-form `θ`,
and the image under `φ⁻¹` of the graph of `θ`, which lies in `V`, consists of the points `u x`. -/
theorem exists_smoothForm_of_proj_eq {S : M → CotangentBundle I M}
    (hSc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S) (hproj : ∀ y, (S y).proj = y)
    {u : M → M × M} (hU : ∀ y, u y ∈ U) (hS : ∀ y, S y = φ ⟨u y, hU y⟩) :
    ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv θ x) ∈ V),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = u x) ∧
      ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv θ x) = S x := by
  -- Read over its base point, `S` is a smooth section of `T*M`.
  let S' : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ := ⟨S, hSc⟩
  obtain ⟨s, hs⟩ := (ContMDiffSection.mem_range_toContMDiffMap_iff
    (I := I) (F := E →L[ℝ] ℝ) (n := ∞)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (S := S')).2 hproj
  let θ : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm s
  have hθ (y : M) :
      TotalSpace.mk' (E →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv θ y) = S y := by
    simp only [θ, LinearEquiv.apply_symm_apply]
    have h := DFunLike.congr_fun hs y
    rw [ContMDiffSection.toContMDiffMap_apply] at h
    exact h
  have hV (y : M) : TotalSpace.mk' (E →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv θ y) ∈ V := by
    rw [hθ, hS]
    exact (φ _).property
  refine ⟨θ, hV, fun y ↦ ?_, hθ⟩
  have hpt : (⟨_, hV y⟩ : V) = φ ⟨u y, hU y⟩ := Subtype.ext ((hθ y).trans (hS y))
  rw [hpt, φ.symm_apply_apply]

/-- In a smooth family of maps `k_p` of `M` with `k_{p₀} = id`, which for `p` near `p₀` are the
identity outside a fixed compact set `K`, for every `p` near `p₀` the graph `{(x, k_p x)}` lies in
`U`, and its image under `φ` followed by the bundle projection `T*M → M` is a diffeomorphism of
`M`. -/
private theorem eventually_exists_diffeomorph_proj_graph [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) {K : Set M} (hK : IsCompact K)
    (hkK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, k p x = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hU : ∀ x, (x, k p x) ∈ U) (g : M ≃ₘ⟮I, I⟯ M),
      ∀ x, g x = (φ ⟨(x, k p x), hU x⟩ : CotangentBundle I M).proj := by
  -- At `p₀` the graph is the diagonal, which the chart sends to the zero section.
  have hGU₀ (x : M) : (x, k p₀ x) ∈ U := by simpa [hk₀] using (hφ₀ x).1
  have hproj₀ (x : M) : (φ ⟨(x, k p₀ x), hGU₀ x⟩ : CotangentBundle I M).proj = x := by
    have hpt : (⟨(x, k p₀ x), hGU₀ x⟩ : U) = ⟨(x, x), (hφ₀ x).1⟩ := Subtype.ext (by simp [hk₀])
    rw [hpt, (hφ₀ x).2, Bundle.zeroSection_proj]
  exact eventually_exists_diffeomorph_comp_of_mem_of_isCompact
    (u := fun q : P × M ↦ (q.2, k q.1 q.2)) (contMDiff_snd.prodMk hk)
    (ψ := fun u : U ↦ (φ u : CotangentBundle I M).proj)
    ((Bundle.contMDiff_proj _).comp (contMDiff_subtypeVal.comp φ.contMDiff)) (by simp) hGU₀
    (Diffeomorph.refl I M ∞) hproj₀ hK
    (hkK.mono fun _ hp x hx ↦ Prod.ext rfl ((hp x hx).trans (hk₀ x).symm))

/-- **Smooth families of maps are read in the chart as smooth families of one-forms.** Over an open
set `W` of parameters, let the graph of each map `k_p` lie in `U` and project to `M`, through `φ`
and the bundle projection, by a diffeomorphism `g_p`. Then the covectors
`θ_p y = φ(g_p⁻¹ y, k_p (g_p⁻¹ y))` form a smooth family of one-forms with graphs in `V`, whose
images under `φ⁻¹` are the graphs of the `k_p`. -/
theorem exists_contMDiff_symm_section_eq_graph_of_proj {W : Opens P} {k : P → M → M}
    (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2)
    (hU : ∀ (p : W) x, (x, k p x) ∈ U) (g : W → M ≃ₘ⟮I, I⟯ M)
    (hg : ∀ p x, g p x = (φ ⟨(x, k p x), hU p x⟩ : CotangentBundle I M).proj) :
    ∃ θ : W → SmoothForm I M ℝ 1,
      ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun q : W × M ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (SmoothForm.degreeOneEquiv (θ q.1) q.2)) ∧
      ∃ hV : ∀ p x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (θ p) x) ∈ V,
        ∀ p x, (φ.symm ⟨_, hV p x⟩ : M × M) = ((g p).symm x, k p ((g p).symm x)) := by
  have hkW : ContMDiff (IP.prod I) I ∞ fun q : W × M ↦ k q.1 q.2 :=
    hk.comp ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
  -- The graphs of the `k_p` form a smooth family in `U`, and the `g_p` and their inverses are
  -- smooth families of diffeomorphisms.
  have hgraphU : ContMDiff (IP.prod I) (I.prod I) ∞ fun q : W × M ↦
      (⟨(q.2, k q.1 q.2), hU q.1 q.2⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 (contMDiff_snd.prodMk hkW)
  have hgs : ContMDiff (IP.prod I) I ∞ fun q : W × M ↦ g q.1 q.2 :=
    ((Bundle.contMDiff_proj _).comp (contMDiff_subtypeVal.comp (φ.contMDiff.comp hgraphU))).congr
      fun q ↦ hg q.1 q.2
  have hgi := Diffeomorph.contMDiff_symm_family hgs (by simp)
  -- The covector over `y` is the image under `φ` of the point of the graph of `k_p` over
  -- `g_p⁻¹ y`; it depends smoothly on `(p, y)`.
  set S : W × M → CotangentBundle I M := fun q ↦
    φ ⟨((g q.1).symm q.2, k q.1 ((g q.1).symm q.2)), hU _ _⟩ with hS
  have hSproj (q : W × M) : (S q).proj = q.2 := by
    rw [hS, ← hg, (g q.1).apply_symm_apply]
  have hSc : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S :=
    contMDiff_subtypeVal.comp (φ.contMDiff.comp (hgraphU.comp (contMDiff_fst.prodMk hgi)))
  -- Read over its base point, each `S (p, ·)` is the graph of a one-form `θ_p`.
  choose θ hV hsymm hθ using fun p : W ↦ φ.exists_smoothForm_of_proj_eq
    (S := fun y ↦ S (p, y)) (hSc.comp (contMDiff_const.prodMk contMDiff_id))
    (fun y ↦ hSproj (p, y)) (u := fun y ↦ ((g p).symm y, k p ((g p).symm y))) (fun y ↦ hU p _)
    fun _ ↦ rfl
  exact ⟨θ, hSc.congr fun q ↦ hθ q.1 q.2, hV, hsymm⟩

/-- **Smooth families of one-forms are read in the chart as smooth families of maps.** Over a
boundaryless parameter manifold `P` modelled on a complete space, let the graphs of one-forms
`α_p`, `p ∈ P`, lie in `V` and depend smoothly on `(p, x)`, and let `f_p`, `h_p` be diffeomorphisms
of `M` with `φ⁻¹(α_p x) = (f_p x, h_p (f_p x))`: the image of the graph of `α_p` is the graph of
`h_p`. Then `(p, x) ↦ f_p x` and `(p, x) ↦ h_p x` are smooth. -/
theorem contMDiff_family_of_symm_section_eq_graph {α : P → SmoothForm I M ℝ 1}
    (hα : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (α q.1) q.2))
    (hV : ∀ p x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (α p) x) ∈ V)
    (f h : P → M ≃ₘ⟮I, I⟯ M)
    (hgr : ∀ p x, (φ.symm ⟨_, hV p x⟩ : M × M) = (f p x, h p (f p x))) :
    ContMDiff (IP.prod I) I ∞ (fun z : P × M ↦ f z.1 z.2) ∧
      ContMDiff (IP.prod I) I ∞ (fun z : P × M ↦ h z.1 z.2) := by
  -- The image of the graph of `α_p`, as a smooth function of `(p, x)`.
  have hQ : ContMDiff (IP.prod I) (I.prod I) ∞
      fun z : P × M ↦ (φ.symm ⟨_, hV z.1 z.2⟩ : M × M) :=
    φ.contMDiff_symm_comp hα fun z ↦ hV z.1 z.2
  have hf : ContMDiff (IP.prod I) I ∞ fun z : P × M ↦ f z.1 z.2 :=
    (contMDiff_fst.comp hQ).congr fun z ↦ (congrArg Prod.fst (hgr z.1 z.2)).symm
  -- The composites `h_p ∘ f_p` are the second components, and `h_p = (h_p ∘ f_p) ∘ f_p⁻¹`.
  have hg : ContMDiff (IP.prod I) I ∞ fun z : P × M ↦ ((f z.1).trans (h z.1)) z.2 :=
    (contMDiff_snd.comp hQ).congr fun z ↦ (congrArg Prod.snd (hgr z.1 z.2)).symm
  refine ⟨hf, (hg.comp (contMDiff_fst.prodMk
    (Diffeomorph.contMDiff_symm_family hf (by simp)))).congr fun z ↦ ?_⟩
  simp

/-- **Compactly supported maps near the identity are read in the Weinstein chart of the diagonal as
a smooth family of compactly supported one-forms.** Let `φ : U ≃ V` be a chart from a
neighbourhood of the diagonal of `M × M` to a neighbourhood of the zero section of `T*M`, sending
`(x, x)` to the zero covector at `x`. Let `k_p`, `p ∈ P`, be a smooth family of maps of `M` with
`k_{p₀} = id`, which for `p` near `p₀` are the identity outside a fixed compact set `K`. Then there
are an open neighbourhood `W` of `p₀`, one-forms `θ_p`, `p ∈ W`, depending smoothly on `p`, with
`θ_{p₀} = 0`, vanishing outside `K` and with graphs in `V`, and diffeomorphisms `f_p` of `M`, equal
to the identity outside `K`, such that `φ⁻¹(θ_p x) = (f_p x, k_p (f_p x))`: the image of the graph
of `θ_p` is the whole graph of `k_p`. Each `θ_p` is determined by this property
(`Diffeomorph.eq_of_symm_section_mem_graph`). The manifold `M` need not be compact. -/
theorem exists_contMDiff_symm_section_eq_graph_of_isCompact [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) {K : Set M} (hK : IsCompact K)
    (hkK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, k p x = x) :
    ∃ (W : Opens P) (hp₀ : p₀ ∈ W) (θ : W → SmoothForm I M ℝ 1),
      ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun q : W × M ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (SmoothForm.degreeOneEquiv (θ q.1) q.2)) ∧
      θ ⟨p₀, hp₀⟩ = 0 ∧ (∀ p, ∀ x ∉ K, (θ p).val x = 0) ∧
      ∃ (hV : ∀ p x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (θ p) x) ∈ V)
        (f : W → M ≃ₘ⟮I, I⟯ M), (∀ p, f p ∈ Diffeomorph.fixingSubgroup Kᶜ) ∧
          ∀ p x, (φ.symm ⟨_, hV p x⟩ : M × M) = (f p x, k p (f p x)) := by
  -- Let `W` be the interior of the set of `p` for which `k_p` is the identity outside `K`, and the
  -- graph of `k_p` lies in `U` and projects to `M` by a diffeomorphism `g_p`; choose these data
  -- on `W`.
  let W : Opens P := ⟨interior {p | (∀ x ∉ K, k p x = x) ∧
    ∃ (hU : ∀ x, (x, k p x) ∈ U) (g : M ≃ₘ⟮I, I⟯ M),
      ∀ x, g x = (φ ⟨(x, k p x), hU x⟩ : CotangentBundle I M).proj}, isOpen_interior⟩
  have hp₀ : p₀ ∈ W := mem_interior_iff_mem_nhds.2
    (hkK.and (φ.eventually_exists_diffeomorph_proj_graph hφ₀ hk hk₀ hK hkK))
  choose hkW hU g hg using fun p : W ↦ interior_subset p.property
  obtain ⟨θ, hθ, hV, hsymm⟩ := φ.exists_contMDiff_symm_section_eq_graph_of_proj hk hU g hg
  -- Outside `K`, `k_p` and hence `g_p` and its inverse are the identity.
  have hgK (p : W) (x : M) (hx : x ∉ K) : (g p).symm x = x := by
    refine (g p).symm_apply_eq.2 ((hg p x).trans ?_).symm
    have hpt : (⟨(x, k p x), hU p x⟩ : U) = ⟨(x, x), (hφ₀ x).1⟩ :=
      Subtype.ext (Prod.ext rfl (hkW p x hx))
    rw [hpt, (hφ₀ x).2, Bundle.zeroSection_proj]
  refine ⟨W, hp₀, θ, hθ, ?_, fun p x hx ↦ ?_, hV, fun p ↦ (g p).symm,
    fun p ↦ mem_fixingSubgroup_of_forall fun x hx ↦ hgK p x hx, hsymm⟩
  · -- At `p₀` the graph of `k_{p₀}` is the diagonal, the image of the zero section.
    obtain ⟨h0V, h0⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := 0) rfl
    exact φ.eq_of_symm_section_mem_graph h0V (hV ⟨p₀, hp₀⟩) (k := k p₀)
      (fun z ↦ ⟨z, by rw [h0, hk₀]⟩) fun x ↦ ⟨_, hsymm ⟨p₀, hp₀⟩ x⟩
  · -- Outside `K` the image of the graph of `θ_p` at `x` is the diagonal point `(x, x)`.
    refine (φ.symm_section_eq_iff_val_eq_zero hφ₀ (hV p)).1 ?_
    rw [hsymm p x, hgK p x hx, hkW p x hx]

/-- **Maps near the identity are read in the Weinstein chart of the diagonal as a smooth family of
one-forms.** Let `M` be compact and let `φ : U ≃ V` be a chart from a neighbourhood of the diagonal
of `M × M` to a neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero covector at
`x`. Let `k_p`, `p ∈ P`, be a smooth family of maps of `M` with `k_{p₀} = id`. Then there are an
open neighbourhood `W` of `p₀`, one-forms `θ_p`, `p ∈ W`, depending smoothly on `p`, with
`θ_{p₀} = 0` and graphs in `V`, and diffeomorphisms `f_p` of `M` such that
`φ⁻¹(θ_p x) = (f_p x, k_p (f_p x))`: the image of the graph of `θ_p` is the whole graph of `k_p`.
Each `θ_p` is determined by this property (`Diffeomorph.eq_of_symm_section_mem_graph`). -/
theorem exists_contMDiff_symm_section_eq_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) :
    ∃ (W : Opens P) (hp₀ : p₀ ∈ W) (θ : W → SmoothForm I M ℝ 1),
      ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun q : W × M ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (SmoothForm.degreeOneEquiv (θ q.1) q.2)) ∧
      θ ⟨p₀, hp₀⟩ = 0 ∧
      ∃ (hV : ∀ p x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (θ p) x) ∈ V)
        (f : W → M ≃ₘ⟮I, I⟯ M), ∀ p x, (φ.symm ⟨_, hV p x⟩ : M × M) = (f p x, k p (f p x)) := by
  obtain ⟨W, hp₀, θ, hθ, hθ₀, -, hV, f, -, hgraph⟩ :=
    φ.exists_contMDiff_symm_section_eq_graph_of_isCompact hφ₀ hk hk₀ isCompact_univ
      (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)
  exact ⟨W, hp₀, θ, hθ, hθ₀, hV, f, hgraph⟩

/-- **Compactly supported maps near the identity are read in the Weinstein chart of the diagonal as
compactly supported one-forms.** Let `φ : U ≃ V` be a chart from a neighbourhood of the diagonal of
`M × M` to a neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero covector at
`x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`, as in Weinstein's theorem. Let `k_p`, `p ∈ P`, be
a smooth family of maps of `M` with `k_{p₀} = id`, which for `p` near `p₀` are the identity outside
a fixed compact set `K`. Then for every `p` near `p₀` there are a one-form `θ` vanishing outside
`K`, whose graph lies in `V`, and a diffeomorphism `f` of `M`, equal to the identity outside `K`,
such that the image of the graph of `θ` is `φ⁻¹(θ_x) = (f x, k_p (f x))`, so that it is the whole
graph of `k_p`. Moreover `f^* (k_p^* σ - σ) = -dθ`, so `k_p` preserves `σ` exactly when `θ` is
closed. The one-form `θ` is unique (`Diffeomorph.eq_of_symm_section_mem_graph`), and the manifold
`M` need not be compact. -/
theorem eventually_exists_smoothForm_symm_section_eq_graph_of_isCompact [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) {K : Set M} (hK : IsCompact K)
    (hkK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, k p x = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧
      (∀ x ∉ K, θ.val x = 0) ∧ f ∈ Diffeomorph.fixingSubgroup Kᶜ ∧
      SmoothForm.mpullback f f.contMDiff
          (SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ - σ) =
        -mextDerivₗ I 1 θ ∧
      (SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ = σ ↔
        θ.IsClosed) := by
  obtain ⟨W, hp₀, θ, -, -, hθK, hV, f, hfK, hgraph⟩ :=
    φ.exists_contMDiff_symm_section_eq_graph_of_isCompact hφ₀ hk hk₀ hK hkK
  filter_upwards [W.isOpen.mem_nhds hp₀] with p hp
  have hkp : ContMDiff I I ∞ (k p) := hk.comp (contMDiff_const.prodMk contMDiff_id)
  set q : W := ⟨p, hp⟩
  have hf' : ⇑(f q) = fun y ↦ (φ.symm ⟨_, hV q y⟩ : M × M).1 := funext fun y ↦ by rw [hgraph]
  have hkf' : k p ∘ ⇑(f q) = fun y ↦ (φ.symm ⟨_, hV q y⟩ : M × M).2 :=
    funext fun y ↦ by rw [hgraph]; rfl
  have hpull : SmoothForm.mpullback (f q) (f q).contMDiff
      (SmoothForm.mpullback (k p) hkp σ - σ) = -mextDerivₗ I 1 (θ q) := by
    rw [map_sub, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (contMDiff_snd.comp (φ.contMDiff_symm_section (hV q))) hkf',
      SmoothForm.mpullback_congr _ (contMDiff_fst.comp (φ.contMDiff_symm_section (hV q))) hf']
    exact φ.mpullback_snd_sub_mpullback_fst_symm_section hφσ (hV q)
  refine ⟨θ q, hV q, f q, hgraph q, hθK q, hfK q, hpull, ?_⟩
  -- Pullback along the diffeomorphism `f` is injective.
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, ← neg_eq_zero, ← hpull, ← sub_eq_zero]
  refine ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ ?_⟩
  have := congrArg (SmoothForm.mpullback (f q).symm (f q).symm.contMDiff) h0
  rwa [SmoothForm.mpullback_symm_mpullback, map_zero] at this

/-- **Maps near the identity are read in the Weinstein chart of the diagonal as one-forms.** Let `M`
be compact and let `φ : U ≃ V` be a chart from a neighbourhood of the diagonal of `M × M` to a
neighbourhood of the zero section of `T*M`, sending `(x, x)` to the zero covector at `x` and
pulling `ω` back to `pr₂^* σ - pr₁^* σ`, as in Weinstein's theorem. Let `k_p`, `p ∈ P`, be a smooth
family of maps of `M` with `k_{p₀} = id`. Then for every `p` near `p₀` there are a one-form `θ`
whose graph lies in `V` and a diffeomorphism `f` of `M` such that the image of the graph of `θ` is
`φ⁻¹(θ_x) = (f x, k_p (f x))`, so that it is the whole graph of `k_p`. Moreover
`f^* (k_p^* σ - σ) = -dθ`, so `k_p` preserves `σ` exactly when `θ` is closed. The one-form `θ` is
unique (`Diffeomorph.eq_of_symm_section_mem_graph`). -/
theorem eventually_exists_smoothForm_symm_section_eq_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧
      SmoothForm.mpullback f f.contMDiff
          (SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ - σ) =
        -mextDerivₗ I 1 θ ∧
      (SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ = σ ↔
        θ.IsClosed) :=
  (φ.eventually_exists_smoothForm_symm_section_eq_graph_of_isCompact hφ₀ hφσ hk hk₀ isCompact_univ
    (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)).mono
    fun _ ⟨θ, hV, f, hgraph, _, _, hpull, hiff⟩ ↦ ⟨θ, hV, f, hgraph, hpull, hiff⟩

end Diffeomorph
