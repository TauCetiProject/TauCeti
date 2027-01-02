/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Form
public import TauCeti.RepresentationTheory.GFinite.Uniform

/-!
# Automorphic forms of a fixed type

Fix a level `J`, an ideal `𝔞` in the centre of the enveloping algebra and a representation `σ` of
`K`. The automorphic forms of level `J` that are killed by `𝔞` and lie in the sum of the images of
the `K`-equivariant maps from `σ` make up a space `automorphicFormsOfType`. For a finite set of
irreducible representations of `K` one takes `σ` to be their direct sum.

The space of all automorphic forms is the union of these spaces, for open `J`, ideals `𝔞` of finite
codimension and finite-dimensional `σ` (`IsAutomorphicForm.exists_mem_automorphicFormsOfType`).
Harish-Chandra's finiteness theorem asserts that each of them is finite-dimensional when `Γ` is an
arithmetic subgroup of a reductive group. The case of a compact quotient is in
`TauCeti.RepresentationTheory.Automorphic.CompactQuotient`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3 (i), p. 195.
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ L)
local notation "R" => rightTranslate I G D

variable {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}
  {W : Type*} [AddCommGroup W] [Module ℂ W]

variable (I Γ K) in
/-- **The automorphic forms of a fixed type**: those of level `J`, killed by the ideal `𝔞` of the
centre of the enveloping algebra, and of type `σ` under `K`, that is, in the `σ`-isotypic component
for right translation by `K`. The representation `σ` need not be irreducible. -/
def automorphicFormsOfType (h : ∀ x, 1 ≤ height x) (J : Subgroup D) (𝔞 : Ideal Z)
    (σ : Representation ℂ K W) : Submodule ℂ (adelicSmoothFunctions I G D) :=
  automorphicForms I Γ K h ⊓ leftInvariantLevel I Γ J ⊓
    (⨅ z ∈ 𝔞, LinearMap.ker (centralAction ℂ L (adelicSmoothFunctions I G D) z)) ⊓
      Representation.isotypicComponent ((R).comp ((MonoidHom.inl G D).comp K.subtype)) σ

variable {h : ∀ x, 1 ≤ height x} {J : Subgroup D} {σ : Representation ℂ K W}
  {f : adelicSmoothFunctions I G D}

-- This is not a `simp` lemma: with the whole library imported, `simp` looks for an instance of
-- `Module.Finite` for the space of all smooth functions on the left-hand side and times out.
theorem mem_automorphicFormsOfType {𝔞 : Ideal Z} :
    f ∈ automorphicFormsOfType I Γ K h J 𝔞 σ ↔
      IsAutomorphicForm Γ K height f ∧ f.val ∈ level I G J ∧
        (∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0) ∧
          f ∈ Representation.isotypicComponent
            ((R).comp ((MonoidHom.inl G D).comp K.subtype)) σ := by
  simp only [automorphicFormsOfType, Submodule.mem_inf, mem_automorphicForms,
    mem_leftInvariantLevel_iff, Submodule.mem_iInf, LinearMap.mem_ker, and_assoc]
  exact ⟨fun ⟨hf, _, hJ, hz, hσ⟩ ↦ ⟨hf, hJ, hz, hσ⟩,
    fun ⟨hf, hJ, hz, hσ⟩ ↦ ⟨hf, hf.left, hJ, hz, hσ⟩⟩

theorem automorphicFormsOfType_le_automorphicForms {𝔞 : Ideal Z} :
    automorphicFormsOfType I Γ K h J 𝔞 σ ≤ automorphicForms I Γ K h := fun _ hf ↦
  mem_automorphicForms.2 (mem_automorphicFormsOfType.1 hf).1

theorem automorphicFormsOfType_le_leftInvariantLevel {𝔞 : Ideal Z} :
    automorphicFormsOfType I Γ K h J 𝔞 σ ≤ leftInvariantLevel I Γ J := fun _ hf ↦
  have hf := mem_automorphicFormsOfType.1 hf
  mem_leftInvariantLevel_iff.2 ⟨hf.1.left, hf.2.1⟩

/-- Shrinking the level or the ideal, or replacing the type by one of which it is a quotient,
enlarges the space of forms. -/
theorem automorphicFormsOfType_anti {J' : Subgroup D} {𝔞 𝔞' : Ideal Z} {W' : Type*}
    [AddCommGroup W'] [Module ℂ W'] {σ' : Representation ℂ K W'} (hJ : J' ≤ J) (h𝔞 : 𝔞' ≤ 𝔞)
    (π : Representation.IntertwiningMap σ' σ) (hπ : Function.Surjective π) :
    automorphicFormsOfType I Γ K h J 𝔞 σ ≤ automorphicFormsOfType I Γ K h J' 𝔞' σ' := by
  intro f hf
  rw [mem_automorphicFormsOfType] at hf ⊢
  exact ⟨hf.1, level_antitone hJ hf.2.1, fun z hz ↦ hf.2.2.1 z (h𝔞 hz),
    Representation.isotypicComponent_le_of_surjective π hπ hf.2.2.2⟩

/-- Right translation by `t : D` takes forms of level `J` to forms of level `t J t⁻¹`, for the same
ideal and the same type, if it changes the height moderately. -/
theorem finiteRightTranslate_mem_automorphicFormsOfType {𝔞 : Ideal Z}
    (hf : f ∈ automorphicFormsOfType I Γ K h J 𝔞 σ) (t : D)
    (ht : HasModerateGrowth height fun x ↦ height (x * (1, t))) :
    finiteRightTranslate I G D t f ∈ automorphicFormsOfType I Γ K h (MulAut.conj t • J) 𝔞 σ := by
  obtain ⟨hf, hJ, h𝔞, hσ⟩ := mem_automorphicFormsOfType.1 hf
  refine mem_automorphicFormsOfType.2 ⟨?_, ?_, fun z hz ↦ ?_, ?_⟩
  · simpa using hf.rightTranslate_mk (fun x ↦ zero_le_one.trans (h x)) 1 t (by simpa using ht)
  · simpa using rightTranslate_mem_level hJ (1, t)
  · rw [centralAction_apply, ← finiteRightTranslate_representation, ← centralAction_apply, h𝔞 z hz,
      map_zero]
  · -- Translations by `D` and by `K` commute.
    let ρ := (R).comp ((MonoidHom.inl G D).comp K.subtype)
    let τ : Representation.IntertwiningMap ρ ρ := ⟨finiteRightTranslate I G D t, fun k ↦
      LinearMap.ext fun f ↦ by simpa [ρ] using finiteRightTranslate_rightTranslate t (k : G) f⟩
    have hτ : τ f = finiteRightTranslate I G D t f := by simp [τ]
    exact hτ ▸ τ.map_mem_isotypicComponent σ hσ

/-- **Every automorphic form has a type**: it lies in the space of forms for some open level, some
ideal of finite codimension and some finite-dimensional representation of `K`. -/
theorem IsAutomorphicForm.exists_mem_automorphicFormsOfType (hf : IsAutomorphicForm Γ K height f) :
    ∃ (J : OpenSubgroup D) (𝔞 : Ideal Z) (n : ℕ) (σ : Representation ℂ K (Fin n → ℂ)),
      Module.Finite ℂ (Z ⧸ 𝔞) ∧ f ∈ automorphicFormsOfType I Γ K h J.toSubgroup 𝔞 σ := by
  obtain ⟨J, hJ⟩ := mem_iff.1 f.property
  obtain ⟨𝔞, h𝔞, hf𝔞⟩ := isCenterFinite_iff.1 hf.centerFinite
  obtain ⟨n, σ, hσ⟩ := Representation.isGFinite_iff_exists_mem_isotypicComponent.1 hf.compactFinite
  exact ⟨J, 𝔞, n, σ, h𝔞, mem_automorphicFormsOfType.2 ⟨hf, hJ, hf𝔞, hσ⟩⟩

end TauCeti.adelicSmoothFunctions
