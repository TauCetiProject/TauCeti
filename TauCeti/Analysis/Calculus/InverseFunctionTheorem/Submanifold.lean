/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Charts of a submanifold from maps into its tangent space

Let `S` be a subset of a Banach space `E` which a local homeomorphism `φ` at `0`, tangent to the
identity, straightens onto a complete subspace `K`: near `0`, a point `a` lies in `S` if and only if
`φ a ∈ K`. So `S` is a submanifold near `0` with tangent space `K`. This file shows that every other
map `f : E → E`, `C^n` near `0` and tangent to the identity at `0`, which maps `S` into `K` is, near
`0`, again such a chart (`TauCeti.exists_openPartialHomeomorph_mem_iff_of_mapsTo`).

That `f` maps `S` into `K` gives one inclusion. For the other one, `f ∘ φ⁻¹` maps a neighbourhood of
`0` in `K` to `K` with derivative the identity, so by the inverse function theorem in `K` its values
fill a neighbourhood of `0` in `K`; as `f` is injective near `0`, a point near `0` with value in `K`
lies in `S`. The result allows one to correct a chart so that it is compatible with additional
structure, without following the construction of the chart.

## Main results

* `TauCeti.exists_openPartialHomeomorph_mem_iff_of_mapsTo`: a map tangent to the identity which
  sends a submanifold into its tangent space is a chart of the submanifold.
* `TauCeti.exists_openPartialHomeomorph_mem_iff_of_comp_eq`: a chart of a submanifold can be
  corrected to preserve the component along a projection that maps the submanifold into its tangent
  space.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- The surjectivity part of `exists_openPartialHomeomorph_mem_iff_of_mapsTo`: the map `f` sends the
points of `S` in a given neighbourhood `U` of `0` onto a neighbourhood of `0` in `K`. -/
private theorem eventually_exists_mem_apply_eq_of_mapsTo
    {φ : OpenPartialHomeomorph E E} (h0 : 0 ∈ φ.source) (hφ0 : φ 0 = 0)
    (hφ' : HasStrictFDerivAt φ (.id 𝕜 E) 0) {K : Submodule 𝕜 E} [CompleteSpace K] {S : Set E}
    (hS : ∀ a ∈ φ.source, φ a ∈ K ↔ a ∈ S) {f : E → E} (hf0 : f 0 = 0)
    (hf' : HasStrictFDerivAt f (.id 𝕜 E) 0) (hmaps : ∀ᶠ a in 𝓝 0, a ∈ S → f a ∈ K)
    {U : Set E} (hU : U ∈ 𝓝 0) : ∀ᶠ y : K in 𝓝 0, ∃ a ∈ S, a ∈ U ∧ f a = y := by
  have h0t : (0 : E) ∈ φ.target := hφ0 ▸ φ.map_source h0
  have hs0 : φ.symm 0 = 0 := by rw [← hφ0, φ.left_inv h0, hφ0]
  -- The strict derivative of `φ⁻¹` at `0`, hence that of `f ∘ φ⁻¹`, is the identity.
  have hφs : HasStrictFDerivAt φ.symm (.id 𝕜 E) 0 :=
    φ.hasStrictFDerivAt_symm (f' := .refl 𝕜 E) h0t (by rwa [hs0])
  have hcomp : HasStrictFDerivAt (f ∘ φ.symm) (.id 𝕜 E) 0 :=
    HasStrictFDerivAt.comp (g := f) (g' := .id 𝕜 E) (0 : E) (by rwa [hs0]) hφs
  -- The points of `K` near `0` which `φ⁻¹` maps into `U`; there `f ∘ φ⁻¹` has values in `K`.
  have hUk : ∀ᶠ k : K in 𝓝 0,
      (k : E) ∈ φ.target ∧ φ.symm k ∈ U ∧ (φ.symm k ∈ S → f (φ.symm k) ∈ K) := by
    have h1 : ∀ᶠ y in 𝓝 (0 : E),
        y ∈ φ.target ∧ φ.symm y ∈ U ∧ (φ.symm y ∈ S → f (φ.symm y) ∈ K) :=
      (φ.open_target.eventually_mem h0t).and
        (hφs.continuousAt.tendsto.eventually (hs0.symm ▸ (eventually_mem_set.2 hU).and hmaps))
    exact (K.subtypeL.continuous.tendsto' 0 0 (map_zero _)).eventually h1
  have hSk {k : K} (hk : (k : E) ∈ φ.target) : φ.symm k ∈ S :=
    (hS _ (φ.map_target hk)).1 (by rw [φ.right_inv hk]; exact k.property)
  have hmem : ∀ᶠ k : K in 𝓝 0, f (φ.symm k) ∈ K := hUk.mono fun k hk ↦
    hk.2.2 (hSk (k := k) hk.1)
  -- So it restricts to a map `g` from `K` to `K` near `0`, with derivative the identity.
  classical
  let g : K → K := fun k ↦ if h : f (φ.symm k) ∈ K then ⟨_, h⟩ else 0
  have hg : (fun k : K ↦ (g k : E)) =ᶠ[𝓝 0] fun k : K ↦ f (φ.symm k) :=
    hmem.mono fun k hk ↦ by simp only [g, dite_eq_left hk]
  have hg0 : g 0 = 0 := Subtype.ext <| by
    have h := hg.self_of_nhds
    simpa only [ZeroMemClass.coe_zero, hs0, hf0] using h
  have hg' : HasStrictFDerivAt g (.id 𝕜 K) 0 := by
    have h : HasStrictFDerivAt (fun k : K ↦ (g k : E)) K.subtypeL 0 :=
      (HasStrictFDerivAt.comp (g := f ∘ φ.symm) (g' := .id 𝕜 E) (0 : K) hcomp
        K.subtypeL.hasStrictFDerivAt).congr_of_eventuallyEq hg.symm
    exact .of_comp_of_isEmbedding (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt)
      K.subtypeL.hasStrictFDerivAt .subtypeVal h (.of_forall fun _ ↦ rfl)
  -- By the inverse function theorem in `K`, every point of `K` near `0` is a value of `f` on `S`.
  have h := hg'.map_nhds_eq_of_equiv (f' := .refl 𝕜 K)
  rw [hg0] at h
  rw [← h, eventually_map]
  filter_upwards [hUk, hg] with k hk hgk
  exact ⟨φ.symm k, hSk hk.1, hk.2.1, hgk.symm⟩

/-- **A map tangent to the identity which sends a submanifold into its tangent space is a chart of
the submanifold.** Let `φ` be a local homeomorphism of a Banach space at `0`, tangent to the
identity, with `a ∈ S ↔ φ a ∈ K` on its source, for a complete subspace `K`. Let `f` be a map which
is `C^n` on the source of `φ`, `n ≠ 0`, and tangent to the identity at `0`, with `f a ∈ K` for every
`a ∈ S` near `0`. Then `f` is near `0` a local homeomorphism `ψ` with `C^n` inverse and
`a ∈ S ↔ ψ a ∈ K` on its source. -/
theorem exists_openPartialHomeomorph_mem_iff_of_mapsTo {n : ℕ∞ω} (hn : n ≠ 0)
    {φ : OpenPartialHomeomorph E E} (h0 : 0 ∈ φ.source) (hφ0 : φ 0 = 0)
    (hφ' : HasStrictFDerivAt φ (.id 𝕜 E) 0) {K : Submodule 𝕜 E} [CompleteSpace K] {S : Set E}
    (hS : ∀ a ∈ φ.source, φ a ∈ K ↔ a ∈ S) {f : E → E}
    (hf : ContDiffOn 𝕜 n f φ.source) (hf0 : f 0 = 0) (hf' : HasFDerivAt f (.id 𝕜 E) 0)
    (hmaps : ∀ᶠ a in 𝓝 0, a ∈ S → f a ∈ K) :
    ∃ ψ : OpenPartialHomeomorph E E, ⇑ψ = f ∧ 0 ∈ ψ.source ∧ ψ.source ⊆ φ.source ∧
      ContDiffOn 𝕜 n ψ.symm ψ.target ∧ ∀ a ∈ ψ.source, ψ a ∈ K ↔ a ∈ S := by
  have hfs : HasStrictFDerivAt f (.id 𝕜 E) 0 :=
    (hf.contDiffAt (φ.open_source.mem_nhds h0)).hasStrictFDerivAt hf' hn
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hmaps
  -- `f` is a local homeomorphism near `0`, with source inside that of `φ` and inside `V`.
  obtain ⟨θ, hθf, hθ0, hθs, hθC⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (hf.mono inter_subset_left) (φ.open_source.inter hVo) ⟨h0, hV0⟩
    (ENat.one_le_iff_ne_zero_withTop.2 hn) (e := .refl 𝕜 E) hf'.fderiv.symm
  have hsurj := eventually_exists_mem_apply_eq_of_mapsTo h0 hφ0 hφ' hS hf0 hfs hmaps
    (θ.open_source.mem_nhds hθ0)
  rw [nhds_subtype_eq_comap, eventually_comap] at hsurj
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 hsurj
  -- Shrink the source of `θ` to the preimage of this neighbourhood.
  have hθW : IsOpen (θ.source ∩ θ ⁻¹' W) := θ.isOpen_inter_preimage hWo
  have hψf : ⇑(θ.restr (θ.source ∩ θ ⁻¹' W)) = f := by rw [OpenPartialHomeomorph.restr_apply, hθf]
  have hsource : (θ.restr (θ.source ∩ θ ⁻¹' W)).source = θ.source ∩ f ⁻¹' W := by
    rw [θ.restr_source' _ hθW, ← inter_assoc, inter_self, hθf]
  refine ⟨θ.restr (θ.source ∩ θ ⁻¹' W), hψf, ?_, ?_, ?_, fun a ha ↦ ?_⟩
  · exact hsource ▸ ⟨hθ0, by rwa [mem_preimage, hf0]⟩
  · exact hsource ▸ fun a ha ↦ (hθs ha.1).1
  · rw [θ.restr_symm_apply, θ.restr_target]
    exact hθC.mono inter_subset_left
  · rw [hsource] at ha
    rw [hψf]
    refine ⟨fun h ↦ ?_, hV a (hθs ha.1).2⟩
    obtain ⟨b, hbS, hb, hba⟩ := hW _ ha.2 ⟨f a, h⟩ rfl
    exact θ.injOn hb ha.1 (by rwa [hθf]) ▸ hbS

/-- **Correcting a chart along a projection.** Let `V` be a vector space with an injective linear
map `ι` to a Banach space `E`, for instance the smooth sections in a Sobolev space, let `P` be an
idempotent linear map of `V` which extends to a continuous linear map `p` of `E`, and let `H` be a
subspace of `V` with complete image which `P` preserves. Let `φ` be a local homeomorphism of `E` at
`0`, `C^n` on its source with `n ≠ 0` and tangent to the identity, which straightens a subset `S` of
`V` onto `H`, and suppose that `P` maps `S` into `H`.

Then there is another such local homeomorphism `ψ`, which preserves the `P`-component of the points
of `S`: for every `c`, it straightens the subset `{η ∈ S | P η = c}` onto `{ζ ∈ H | P ζ = c}`. It is
`φ` with the `p`-component of `φ a` replaced by that of `a`, on a smaller source. -/
theorem exists_openPartialHomeomorph_mem_iff_of_comp_eq {n : ℕ∞ω} (hn : n ≠ 0) {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] {ι : V →ₗ[𝕜] E} (hι : Function.Injective ι)
    {P : V →ₗ[𝕜] V} (hP : ∀ v, P (P v) = P v) {p : E →L[𝕜] E} (hp : ∀ v, p (ι v) = ι (P v))
    {H : Submodule 𝕜 V} [CompleteSpace (H.map ι)] (hPH : ∀ v ∈ H, P v ∈ H)
    {S : Set V} (hPS : ∀ v ∈ S, P v ∈ H) {φ : OpenPartialHomeomorph E E} (h0 : 0 ∈ φ.source)
    (hφ0 : φ 0 = 0) (hφ' : HasStrictFDerivAt φ (.id 𝕜 E) 0) (hφ : ContDiffOn 𝕜 n φ φ.source)
    (hS : ∀ a ∈ φ.source, φ a ∈ H.map ι ↔ a ∈ ι '' S) :
    ∃ ψ : OpenPartialHomeomorph E E, (⇑ψ = fun a ↦ φ a + p (a - φ a)) ∧ ψ.source ⊆ φ.source ∧
      0 ∈ ψ.source ∧ ψ 0 = 0 ∧ HasStrictFDerivAt ψ (.id 𝕜 E) 0 ∧
      ContDiffOn 𝕜 n ψ ψ.source ∧ ContDiffOn 𝕜 n ψ.symm ψ.target ∧
      ∀ c, ∀ a ∈ ψ.source,
        (∃ ζ ∈ H, P ζ = c ∧ ι ζ = ψ a) ↔ ∃ η ∈ S, P η = c ∧ ι η = a := by
  -- Replace the `P`-component of `φ a` by that of `a`.
  let f : E → E := fun a ↦ φ a + p (a - φ a)
  have hfC : ContDiffOn 𝕜 n f φ.source :=
    hφ.add (p.contDiff.comp_contDiffOn (contDiffOn_id.sub hφ))
  have hf0 : f 0 = 0 := by simp [f, hφ0]
  have hf' : HasStrictFDerivAt f (.id 𝕜 E) 0 := by
    have h := hφ'.add (p.hasStrictFDerivAt.comp 0 ((hasStrictFDerivAt_id (𝕜 := 𝕜) _).sub hφ'))
    rwa [sub_self, ContinuousLinearMap.comp_zero, add_zero] at h
  have key {η : V} (hη : η ∈ S) (hηφ : ι η ∈ φ.source) : ∃ ζ ∈ H, P ζ = P η ∧ ι ζ = f (ι η) := by
    obtain ⟨ζ, hζ, hζη⟩ : φ (ι η) ∈ H.map ι := (hS _ hηφ).2 ⟨η, hη, rfl⟩
    refine ⟨ζ + (P η - P ζ), add_mem hζ (sub_mem (hPS η hη) (hPH ζ hζ)), by simp [hP], ?_⟩
    simp only [f, map_add, map_sub, hp, ← hζη]
  obtain ⟨ψ, hψf, hψ0, hψφ, hψs, hψ⟩ := exists_openPartialHomeomorph_mem_iff_of_mapsTo
    (K := H.map ι) (S := ι '' S) hn h0 hφ0 hφ' hS hfC hf0
    hf'.hasFDerivAt ((φ.open_source.eventually_mem h0).mono fun a ha ⟨η, hη, hηa⟩ ↦ by
      obtain ⟨ζ, hζ, -, hζη⟩ := key hη (hηa ▸ ha)
      exact ⟨ζ, hζ, hηa ▸ hζη⟩)
  refine ⟨ψ, hψf, hψφ, hψ0, by rw [hψf, hf0], hψf ▸ hf', hψf ▸ hfC.mono hψφ, hψs,
    fun c a ha ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨ζ, hζ, rfl, hζa⟩
    obtain ⟨η, hη, rfl⟩ := (hψ a ha).1 ⟨ζ, hζ, hζa⟩
    obtain ⟨ζ', -, hζ', hζη⟩ := key hη (hψφ ha)
    obtain rfl : ζ' = ζ := hι (hζη.trans (by rw [hζa, hψf]))
    exact ⟨η, hη, hζ'.symm, rfl⟩
  · rintro ⟨η, hη, rfl, rfl⟩
    obtain ⟨ζ, hζ, hζ', hζη⟩ := key hη (hψφ ha)
    exact ⟨ζ, hζ, hζ', by rw [hψf, hζη]⟩

end TauCeti
