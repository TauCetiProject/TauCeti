/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Neighborhood
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Family

/-!
# Graphs of one-forms in the Weinstein chart of the diagonal

Let `σ` be a symplectic form on a compact manifold `M`. Weinstein's theorem identifies a
neighbourhood `U` of the diagonal of `(M × M, pr₂^* σ - pr₁^* σ)` with a neighbourhood `V` of the
zero section of `(T*M, ω = -dλ)` by a symplectomorphism `φ : U ≃ V` sending `(x, x)` to the zero
covector at `x` (`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`).
This file reads graphs of one-forms through such a chart, as graphs of maps of `M`.

Let `α` be a one-form whose graph `s_α : x ↦ α_x` lies in `V`, and let
`f₁ = pr₁ ∘ φ⁻¹ ∘ s_α` and `f₂ = pr₂ ∘ φ⁻¹ ∘ s_α` be the two components of the image of the graph
in `M × M`. Since `φ⁻¹` carries `ω` to `pr₂^* σ - pr₁^* σ` and `s_α^* ω = -dα`,

`f₂^* σ - f₁^* σ = -dα`

(`Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_section`). No smallness is needed for this
identity, only that the graph lies in `V`.

When `α` is small, both components are diffeomorphisms, and the image of the graph of `α` is then
the graph of the diffeomorphism `h = f₂ ∘ f₁⁻¹`: it consists of the points `(f₁ x, h (f₁ x))`. The
identity above becomes `f₁^* (h^* σ - σ) = -dα`, so `h` is a symplectomorphism exactly when `α`
is closed. Smallness is stated for smooth families: if `α_p`, `p ∈ P`, is a smooth family of
one-forms with `α_{p₀} = 0`, then for all `p` near `p₀` the graph of `α_p` lies in `V`, both of its
components are diffeomorphisms, and its image is the graph of a diffeomorphism `h_p` with
`f₁^* (h_p^* σ - σ) = -dα_p`, symplectic exactly when `α_p` is closed
(`Diffeomorph.eventually_exists_symm_section_eq_graph`). At `p₀` the graph is the zero section,
whose image is the diagonal, and both components are the identity; compactness of `M` keeps them
diffeomorphisms nearby (`TauCeti.eventually_exists_diffeomorph_coe_eq`). Applied to the path
`t ↦ t α` of a closed one-form, this gives, for all `t` near `0`, symplectomorphisms `h_t` whose
graphs are the images of the graphs of `t α`
(`Diffeomorph.eventually_exists_symm_section_smul_eq_graph`).

Conversely, maps near the identity are read in the chart as one-forms. Let `k_p`, `p ∈ P`, be a
smooth family of maps of `M` with `k_{p₀} = id`. For all `p` near `p₀` the graph `{(x, k_p x)}` lies
in `U`, and its image under `φ` projects to `M` by a diffeomorphism `g`, which is the identity at
`p₀`. So the image of the graph of `k_p` is the graph of the one-form `θ` with
`θ_y = φ(g⁻¹ y, k_p (g⁻¹ y))`, and with `f = g⁻¹` the identity above reads
`f^* (k_p^* σ - σ) = -dθ`. Hence `k_p` preserves `σ` exactly when `θ` is closed
(`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph`). No map `k_p` is assumed to be a
diffeomorphism. The one-form is determined by the graph of `k_p`: a one-form whose graph is carried
into the graph of `k_p` by `φ⁻¹` is `θ` (`Diffeomorph.eq_of_symm_section_mem_graph`).

## Main results

* `Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_section`: the two components of the image of
  the graph of `α` pull `σ` back to forms differing by `-dα`.
* `Diffeomorph.eventually_exists_symm_section_eq_graph`: in a smooth family of one-forms vanishing
  at `p₀`, the images of the graphs near `p₀` are graphs of diffeomorphisms `h_p`, symplectic
  exactly when the one-form is closed.
* `Diffeomorph.eventually_exists_symm_section_smul_eq_graph`: for a closed one-form `α` and `t`
  near `0`, the image of the graph of `t α` is the graph of a symplectomorphism.
* `Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph`: in a smooth family of maps
  through the identity, the graphs of the maps near the identity are images of graphs of one-forms
  `θ`, closed exactly when the map preserves `σ`.
* `Diffeomorph.eq_of_symm_section_mem_graph`: the one-form whose graph is carried onto the graph of
  a map is unique.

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The graph of a one-form `α` lying in an open set `V` of `T*M` is a smooth map into `V`. -/
private theorem contMDiff_section_mem {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun x ↦ (⟨_, hα x⟩ : V) :=
  (ContMDiff.subtypeVal_comp_iff V _).1 (SmoothForm.degreeOneEquiv α).contMDiff

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The image under the inverse of a chart `φ : U ≃ V` of the graph of a one-form `α` lying in
`V` is a smooth map `M → M × M`. -/
theorem contMDiff_symm_section {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V) :
    ContMDiff I (I.prod I) ∞ fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M) :=
  contMDiff_subtypeVal.comp (φ.symm.contMDiff.comp (contMDiff_section_mem hα))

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
      -mextDerivₗ I 1 α := by
  -- Pull the chart equation back along the graph of `α`, read in `V`.
  have h := congrArg (SmoothForm.mpullback _ (contMDiff_section_mem hα))
    (SmoothForm.mpullback_symm_eq_of_mpullback_eq hφσ)
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback] at h
  -- The left side is `-(pr₁^* σ - pr₂^* σ)` pulled back along the image of the graph, the right
  -- side is `ω` pulled back along the graph, which is `-dα`.
  refine Eq.trans ?_ (h.trans (CotangentBundle.mpullback_symplecticForm α))
  rw [SmoothTwoForm.twistedProd_def, map_neg, map_sub, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, neg_sub]
  -- Both sides pull `σ` back along the same maps, written as composites on the right.
  exact congrArg₂ (· - ·) (SmoothForm.mpullback_congr _ _ (funext fun _ ↦ rfl) σ)
    (SmoothForm.mpullback_congr _ _ (funext fun _ ↦ rfl) σ)

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- In a smooth family of one-forms `α_p` vanishing at `p₀`, for every `p` near `p₀` the graph of
`α_p` lies in `V`, and its image under `φ⁻¹` followed by a smooth map `pr : M × M → M` which is
the identity on the diagonal, such as either projection, is a diffeomorphism of `M`. -/
private theorem eventually_exists_diffeomorph_eq_comp_symm_section [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {α : P → SmoothForm I M ℝ 1}
    (hα : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (α q.1) q.2))
    {p₀ : P} (hα₀ : α p₀ = 0) {pr : M × M → M}
    (hpr : ContMDiff (I.prod I) I ∞ pr) (hpr₀ : ∀ x, pr (x, x) = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (α p) x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ x, f x = pr (φ.symm ⟨_, hV x⟩) := by
  classical
  set S : P × M → CotangentBundle I M := fun q ↦
    TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
      (SmoothForm.degreeOneEquiv (α q.1) q.2) with hS
  -- At `p₀` the graph is the zero section, which the chart sends back to the diagonal.
  have hS₀ (x : M) : S (p₀, x) = φ ⟨(x, x), (hφ₀ x).1⟩ := by
    rw [(hφ₀ x).2, hS]
    simp [hα₀, zeroSection]
  have hSV₀ (x : M) : S (p₀, x) ∈ V := hS₀ x ▸ (φ ⟨(x, x), (hφ₀ x).1⟩).property
  have hsymm₀ (x : M) : (φ.symm ⟨S (p₀, x), hSV₀ x⟩ : M × M) = (x, x) := by
    rw [show (⟨S (p₀, x), hSV₀ x⟩ : V) = φ ⟨(x, x), (hφ₀ x).1⟩ from Subtype.ext (hS₀ x),
      φ.symm_apply_apply]
  -- On the open set `s` where the graph lies in `V`, the component is a smooth family of maps,
  -- extended by the second projection off `s`; it is the identity at `p₀`.
  let s : Opens (P × M) := ⟨S ⁻¹' V, V.isOpen.preimage hα.continuous⟩
  have hc : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : s ↦ (⟨S q, q.property⟩ : V) :=
    (ContMDiff.subtypeVal_comp_iff V _).1 (hα.comp contMDiff_subtypeVal)
  let Φ (q : P × M) : M := if h : S q ∈ V then pr (φ.symm ⟨S q, h⟩) else q.2
  have hΦ : ContMDiffOn (IP.prod I) I ∞ Φ s := fun q hq ↦ by
    refine ((contMDiffAt_subtype_iff (U := s) (x := ⟨q, hq⟩)).1 ?_).contMDiffWithinAt
    have heq : (fun z : s ↦ Φ z) = fun z : s ↦ pr (φ.symm ⟨S z, z.property⟩) :=
      funext fun z ↦ dite_eq_left z.property
    rw [heq]
    exact (hpr.comp (contMDiff_subtypeVal.comp (φ.symm.contMDiff.comp hc))).contMDiffAt
  have hΦ₀ (x : M) : Φ (p₀, x) = Diffeomorph.refl I M ∞ x := by
    simp only [Φ, dite_eq_left (hSV₀ x), hsymm₀, hpr₀, Diffeomorph.coe_refl, id_eq]
  -- Near `p₀`, the whole graph lies in `V`.
  have hV : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ (univ : Set M), S (p, x) ∈ V :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      hα.continuous.continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds (hSV₀ x))
  filter_upwards [hV, eventually_exists_diffeomorph_coe_eq hΦ s.isOpen (by simp) hSV₀
    (Diffeomorph.refl I M ∞) hΦ₀] with p hpV ⟨f, hf⟩
  exact ⟨fun x ↦ hpV x (mem_univ x), f, fun x ↦ by rw [hf]; exact dite_eq_left _⟩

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
      (SmoothForm.mpullback h h.contMDiff σ = σ ↔ (α p).IsClosed) := by
  filter_upwards [φ.eventually_exists_diffeomorph_eq_comp_symm_section hφ₀ hα hα₀ contMDiff_fst
      fun _ ↦ rfl, φ.eventually_exists_diffeomorph_eq_comp_symm_section hφ₀ hα hα₀ contMDiff_snd
      fun _ ↦ rfl] with p hp₁ hp₂
  obtain ⟨hV, f, hf⟩ := hp₁
  obtain ⟨_, g, hg⟩ := hp₂
  -- The two components of the image of the graph are `f` and `g`, and it is the graph of
  -- `h = g ∘ f⁻¹`.
  have hf' : ⇑f = fun x ↦ (φ.symm ⟨_, hV x⟩ : M × M).1 := funext hf
  have hg' : ⇑g = fun x ↦ (φ.symm ⟨_, hV x⟩ : M × M).2 := funext hg
  set h := f.symm.trans g with hh
  have hhf : ⇑h ∘ ⇑f = ⇑g := funext fun x ↦ by simp [hh]
  have hpull : SmoothForm.mpullback f f.contMDiff (SmoothForm.mpullback h h.contMDiff σ - σ) =
      -mextDerivₗ I 1 (α p) := by
    rw [map_sub, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ g.contMDiff hhf,
      SmoothForm.mpullback_congr _ (contMDiff_snd.comp (φ.contMDiff_symm_section hV)) hg',
      SmoothForm.mpullback_congr _ (contMDiff_fst.comp (φ.contMDiff_symm_section hV)) hf']
    exact φ.mpullback_snd_sub_mpullback_fst_symm_section hφσ hV
  refine ⟨hV, f, h, fun x ↦ ?_, hpull, ?_⟩
  · exact Prod.ext (hf x).symm ((congrFun hhf x).trans (hg x)).symm
  · -- Pullback along the diffeomorphism `f` is injective.
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, ← neg_eq_zero, ← hpull, ← sub_eq_zero]
    refine ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ ?_⟩
    have := congrArg (SmoothForm.mpullback f.symm f.symm.contMDiff) h0
    rwa [SmoothForm.mpullback_symm_mpullback, map_zero] at this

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
      SmoothForm.mpullback h h.contMDiff σ = σ := by
  -- The sections of `t • α` form a smooth family in `(t, x)`.
  have hfam : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : ℝ × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (q.1 • α) q.2) := by
    refine (contMDiff_fst.smul_totalSpace (𝕜' := ℝ) (n := ∞)
      ((SmoothForm.degreeOneEquiv α).contMDiff.comp contMDiff_snd)).congr fun q ↦ ?_
    simp [map_smul]
  filter_upwards [φ.eventually_exists_symm_section_eq_graph hφ₀ hφσ (α := fun t : ℝ ↦ t • α) hfam
    (zero_smul ℝ α)]
    with t ht
  obtain ⟨hV, f, h, hgraph, -, hiff⟩ := ht
  refine ⟨hV, f, h, hgraph, hiff.2 ?_⟩
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_smul,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero α).1 hα, smul_zero]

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

/-- In a smooth family of maps `k_p` of `M` with `k_{p₀} = id`, for every `p` near `p₀` the graph
`{(x, k_p x)}` lies in `U`, and its image under `φ` followed by the bundle projection `T*M → M` is
a diffeomorphism of `M`. -/
private theorem eventually_exists_diffeomorph_proj_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hU : ∀ x, (x, k p x) ∈ U) (g : M ≃ₘ⟮I, I⟯ M),
      ∀ x, g x = (φ ⟨(x, k p x), hU x⟩ : CotangentBundle I M).proj := by
  classical
  set G : P × M → M × M := fun q ↦ (q.2, k q.1 q.2) with hG
  have hGc : ContMDiff (IP.prod I) (I.prod I) ∞ G := contMDiff_snd.prodMk hk
  -- At `p₀` the graph is the diagonal, which the chart sends to the zero section.
  have hGU₀ (x : M) : G (p₀, x) ∈ U := by simpa [hG, hk₀] using (hφ₀ x).1
  -- On the open set `s` where the graph lies in `U`, the base point of its image is a smooth
  -- family of maps, extended by the second projection off `s`; it is the identity at `p₀`.
  let s : Opens (P × M) := ⟨G ⁻¹' U, U.isOpen.preimage hGc.continuous⟩
  have hc : ContMDiff (IP.prod I) (I.prod I) ∞ fun q : s ↦ (⟨G q, q.property⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 (hGc.comp contMDiff_subtypeVal)
  let Φ (q : P × M) : M :=
    if h : G q ∈ U then (φ ⟨G q, h⟩ : CotangentBundle I M).proj else q.2
  have hΦ : ContMDiffOn (IP.prod I) I ∞ Φ s := fun q hq ↦ by
    refine ((contMDiffAt_subtype_iff (U := s) (x := ⟨q, hq⟩)).1 ?_).contMDiffWithinAt
    have heq : (fun z : s ↦ Φ z) =
        fun z : s ↦ (φ ⟨G z, z.property⟩ : CotangentBundle I M).proj :=
      funext fun z ↦ dite_eq_left z.property
    rw [heq]
    exact ((Bundle.contMDiff_proj _).comp
      (contMDiff_subtypeVal.comp (φ.contMDiff.comp hc))).contMDiffAt
  have hΦ₀ (x : M) : Φ (p₀, x) = Diffeomorph.refl I M ∞ x := by
    have hpt : (⟨G (p₀, x), hGU₀ x⟩ : U) = ⟨(x, x), (hφ₀ x).1⟩ :=
      Subtype.ext (by simp [hG, hk₀])
    rw [show Φ (p₀, x) = (φ ⟨G (p₀, x), hGU₀ x⟩ : CotangentBundle I M).proj from
      dite_eq_left (hGU₀ x), hpt, (hφ₀ x).2]
    rfl
  -- Near `p₀`, the whole graph lies in `U`.
  have hU : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ (univ : Set M), G (p, x) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      hGc.continuous.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (hGU₀ x))
  filter_upwards [hU, eventually_exists_diffeomorph_coe_eq hΦ s.isOpen (by simp) hGU₀
    (Diffeomorph.refl I M ∞) hΦ₀] with p hpU ⟨g, hg⟩
  exact ⟨fun x ↦ hpU x (mem_univ x), g, fun x ↦ by rw [hg]; exact dite_eq_left _⟩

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
        θ.IsClosed) := by
  filter_upwards [φ.eventually_exists_diffeomorph_proj_graph hφ₀ hk hk₀] with p ⟨hU, g, hg⟩
  have hkp : ContMDiff I I ∞ (k p) := hk.comp (contMDiff_const.prodMk contMDiff_id)
  -- The covector over `y` is the image under `φ` of the point of the graph of `k_p` over `g⁻¹ y`.
  set S : M → CotangentBundle I M := fun y ↦ φ ⟨(g.symm y, k p (g.symm y)), hU _⟩ with hS
  have hSproj (y : M) : (S y).proj = y := by
    rw [hS, ← hg, g.apply_symm_apply]
  have hSc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S :=
    contMDiff_subtypeVal.comp (φ.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff U _).1
      ((contMDiff_id.prodMk hkp).comp g.symm.contMDiff)))
  -- Read over its base point, `S` is a smooth section of `T*M`, the graph of a one-form `θ`.
  have hSmk (y : M) : TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) y (S y).snd = S y :=
    TotalSpace.ext (hSproj y).symm HEq.rfl
  let θ : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm
    ⟨fun y ↦ (S y).snd, hSc.congr hSmk⟩
  have hθ (y : M) : TotalSpace.mk' (E →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv θ y) = S y := by
    simp only [θ, LinearEquiv.apply_symm_apply]
    exact hSmk y
  have hV (y : M) : TotalSpace.mk' (E →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv θ y) ∈ V := by
    rw [hθ]
    exact (φ _).property
  have hsymm (y : M) : (φ.symm ⟨_, hV y⟩ : M × M) = (g.symm y, k p (g.symm y)) := by
    rw [show (⟨_, hV y⟩ : V) = φ ⟨(g.symm y, k p (g.symm y)), hU _⟩ from Subtype.ext (hθ y),
      φ.symm_apply_apply]
  have hf' : ⇑g.symm = fun y ↦ (φ.symm ⟨_, hV y⟩ : M × M).1 := funext fun y ↦ by rw [hsymm]
  have hkf' : k p ∘ ⇑g.symm = fun y ↦ (φ.symm ⟨_, hV y⟩ : M × M).2 :=
    funext fun y ↦ by rw [hsymm]; rfl
  have hpull : SmoothForm.mpullback g.symm g.symm.contMDiff
      (SmoothForm.mpullback (k p) hkp σ - σ) = -mextDerivₗ I 1 θ := by
    rw [map_sub, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (contMDiff_snd.comp (φ.contMDiff_symm_section hV)) hkf',
      SmoothForm.mpullback_congr _ (contMDiff_fst.comp (φ.contMDiff_symm_section hV)) hf']
    exact φ.mpullback_snd_sub_mpullback_fst_symm_section hφσ hV
  refine ⟨θ, hV, g.symm, hsymm, hpull, ?_⟩
  -- Pullback along the diffeomorphism `g⁻¹` is injective.
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, ← neg_eq_zero, ← hpull, ← sub_eq_zero]
  refine ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ ?_⟩
  have := congrArg (SmoothForm.mpullback g g.contMDiff) h0
  rwa [SmoothForm.mpullback_mpullback_symm, map_zero] at this

end Diffeomorph
