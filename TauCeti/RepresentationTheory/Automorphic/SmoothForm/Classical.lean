/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ClassicalForm
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Classical smooth automorphic forms on a Lie group

Let `Δ` be a subgroup of a real Lie group `G`, for instance an arithmetic subgroup, and let `H` be a
height on `G`. A *classical smooth automorphic form* for `Δ` is a smooth function on `Δ \ G` that is
finite under the centre of the enveloping algebra and has uniform moderate growth: one power of `H`
bounds all its derivatives `R(u) f`, for `u` in the enveloping algebra, up to constants depending on
`u`.

In contrast to a classical automorphic form (`TauCeti.IsClassicalAutomorphicForm`), it need not be
finite under a maximal compact subgroup, and the whole group `G` acts on these forms by right
translation. They are the components of the smooth automorphic forms on an adelic group
(`TauCeti.adelicSmoothFunctions.smoothAutomorphicForms`).

## Main definitions

* `TauCeti.IsClassicalSmoothAutomorphicForm Δ H f`: the conditions on a smooth function on `G`.
* `TauCeti.classicalSmoothAutomorphicForms I Δ H`: the space of these forms.
* `TauCeti.classicalSmoothAutomorphicFormsSubrepresentation I Δ H`: right translation by `G`.

## Main results

* `TauCeti.IsClassicalSmoothAutomorphicForm.representation`: derivatives of a form are forms.
* `TauCeti.map_smoothLeftTranslate_classicalSmoothAutomorphicForms`: left translation by `g` carries
  the forms for `Δ` onto those for `g Δ g⁻¹`.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§1.3 and 4.3.
-/

public section

noncomputable section

open Asymptotics Filter
open scoped ContDiff Manifold TensorProduct Pointwise

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Δ Δ' : Subgroup G} {H H' : GroupHeight G} {f g : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}

variable (Δ H) in
/-- The conditions for a smooth function on `G` to be a classical smooth automorphic form for
`Δ`. -/
structure IsClassicalSmoothAutomorphicForm (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) : Prop where
  /-- Invariance under left multiplication by elements of `Δ`. -/
  left : f ∈ smoothLeftInvariant I Δ
  /-- An ideal of finite codimension in the enveloping centre annihilates the function. -/
  centerFinite : UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f
  /-- One power of the height bounds all derivatives up to constants. -/
  growth : ∃ N : ℝ, ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
    UniversalEnvelopingAlgebra.representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
      C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ u f =O[⊤] fun x ↦ H x ^ N

namespace IsClassicalSmoothAutomorphicForm

/-- Constants are classical smooth automorphic forms. -/
@[simp]
theorem const (c : ℂ) :
    IsClassicalSmoothAutomorphicForm Δ H (complexSmoothConstants c : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) where
  left := mem_smoothLeftInvariant_iff.2 fun _ _ _ ↦ by simp
  centerFinite := Lie.isCenterFinite_complexSmoothConstants c
  growth := ⟨0, fun u ↦ by
    rw [Lie.representation_complexSmoothConstants]
    exact (isBigO_const_const (Coalgebra.counit (R := ℂ) u * c) (one_ne_zero (α := ℝ)) ⊤).congr
      (fun x ↦ by simp [ContMDiffMap.complex_smul_apply]) fun x ↦ (Real.rpow_zero _).symm⟩

@[simp]
theorem zero : IsClassicalSmoothAutomorphicForm Δ H (0 : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) := by
  simpa using const (Δ := Δ) (H := H) (I := I) 0

/-- The constant one is a classical smooth automorphic form. -/
@[simp]
theorem one : IsClassicalSmoothAutomorphicForm Δ H (1 : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) := by
  simpa using const (Δ := Δ) (H := H) (I := I) 1

theorem add (hf : IsClassicalSmoothAutomorphicForm Δ H f)
    (hg : IsClassicalSmoothAutomorphicForm Δ H g) :
    IsClassicalSmoothAutomorphicForm Δ H (f + g) where
  left := Submodule.add_mem _ hf.left hg.left
  centerFinite := hf.centerFinite.add hg.centerFinite
  growth := by
    obtain ⟨N, hN⟩ := hf.growth
    obtain ⟨N', hN'⟩ := hg.growth
    refine ⟨max N N', fun u ↦ ?_⟩
    rw [map_add, ContMDiffMap.coe_add]
    exact ((hN u).rpow_right_of_le (.of_forall H.one_le) (le_max_left _ _)).add
      ((hN' u).rpow_right_of_le (.of_forall H.one_le) (le_max_right _ _))

theorem smul (hf : IsClassicalSmoothAutomorphicForm Δ H f) (c : ℂ) :
    IsClassicalSmoothAutomorphicForm Δ H (c • f) where
  left := Submodule.smul_mem _ c hf.left
  centerFinite := hf.centerFinite.smul c
  growth := hf.growth.imp fun N hN u ↦ by
    exact ((hN u).const_smul_left c).congr_left fun x ↦ by
      rw [map_smul, ContMDiffMap.complex_smul_apply, Pi.smul_apply, smul_eq_mul]

/-- A classical smooth automorphic form has moderate growth. -/
theorem hasModerateGrowth (hf : IsClassicalSmoothAutomorphicForm Δ H f) :
    HasModerateGrowth H f := by
  obtain ⟨N, hN⟩ := hf.growth
  exact (HasModerateGrowth.iff_isBigO H.nonneg).2 ⟨max N 0, le_max_right _ _, by
    simpa using (hN 1).rpow_right_of_le (.of_forall H.one_le) (le_max_left N 0)⟩

/-- **The enveloping algebra preserves classical smooth automorphic forms.** -/
theorem representation (hf : IsClassicalSmoothAutomorphicForm Δ H f)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    IsClassicalSmoothAutomorphicForm Δ H
      (UniversalEnvelopingAlgebra.representation ℂ _ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ u f) where
  left := Lie.representation_mem_smoothLeftInvariant hf.left u
  centerFinite := hf.centerFinite.representation u
  growth := hf.growth.imp fun N hN v ↦ by
    simpa only [map_mul, mul_apply_eq_comp] using hN (v * u)

/-- A smaller group `Δ` has more classical smooth automorphic forms. -/
theorem mono (hf : IsClassicalSmoothAutomorphicForm Δ H f) (h : Δ' ≤ Δ) :
    IsClassicalSmoothAutomorphicForm Δ' H f :=
  { hf with left := smoothLeftInvariant_antitone h hf.left }

/-- If `g` arises from `f` by a substitution `φ`, together with its derivatives, and `H ∘ φ` is
bounded by a power of `H'`, then uniform moderate growth passes from `f` to `g`. -/
private theorem growth_of_comp {φ : G → G} (hφ : HasModerateGrowth H' fun x ↦ H (φ x))
    (hf : ∃ N : ℝ, ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
      UniversalEnvelopingAlgebra.representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
        C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ u f =O[⊤] fun x ↦ H x ^ N)
    (h : ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G), ∃ v,
      ∀ x, UniversalEnvelopingAlgebra.representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
        C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ u g x =
          UniversalEnvelopingAlgebra.representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
            C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ v f (φ x)) :
    ∃ N : ℝ, ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
      UniversalEnvelopingAlgebra.representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
        C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ u g =O[⊤] fun x ↦ H' x ^ N := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨k, hk⟩ := hφ.exists_rpow_isBigO_pow (fun x ↦ H.one_le (φ x)) N
  refine ⟨k, fun u ↦ ?_⟩
  obtain ⟨v, hv⟩ := h u
  exact (((hN v).comp_tendsto (k := φ) tendsto_top).congr_left fun x ↦ (hv x).symm).trans
    (by simpa using hk)

/-- A form for the height `H` is a form for every height that bounds `H` polynomially. -/
theorem of_hasModerateGrowth (hf : IsClassicalSmoothAutomorphicForm Δ H f)
    (h : HasModerateGrowth H' H) : IsClassicalSmoothAutomorphicForm Δ H' f :=
  { hf with growth := growth_of_comp (φ := id) h hf.growth fun u ↦ ⟨u, fun _ ↦ rfl⟩ }

/-- **Left translation by `a`** takes the forms for `Δ` to forms for `a Δ a⁻¹`. -/
theorem smoothLeftTranslate (hf : IsClassicalSmoothAutomorphicForm Δ H f) (a : G) :
    IsClassicalSmoothAutomorphicForm (MulAut.conj a • Δ) H (smoothLeftTranslate I G a f) where
  left := smoothLeftTranslate_mem_smoothLeftInvariant hf.left a
  centerFinite := Lie.isCenterFinite_smoothLeftTranslate hf.centerFinite a
  growth := growth_of_comp (H.hasModerateGrowth_self_comp_mul_left a⁻¹) hf.growth
    fun u ↦ ⟨u, fun x ↦ by rw [← Lie.smoothLeftTranslate_representation, smoothLeftTranslate_apply]⟩

/-- **Right translation by any `a ∈ G`** preserves the forms for `Δ`. -/
theorem smoothRightTranslate (hf : IsClassicalSmoothAutomorphicForm Δ H f) (a : G) :
    IsClassicalSmoothAutomorphicForm Δ H (smoothRightTranslate I G a f) where
  left := smoothRightTranslate_mem_smoothLeftInvariant hf.left a
  centerFinite := Lie.isCenterFinite_smoothRightTranslate hf.centerFinite a
  growth := growth_of_comp (H.hasModerateGrowth_self_comp_mul_right a) hf.growth
    fun u ↦ ⟨_, fun x ↦ by rw [Lie.representation_smoothRightTranslate, smoothRightTranslate_apply]⟩

/-- A classical smooth automorphic form is a classical automorphic form for a subgroup `K` of `G` if
and only if it is `K`-finite. -/
theorem isClassicalAutomorphicForm_iff_isGFinite (hf : IsClassicalSmoothAutomorphicForm Δ H f)
    {K : Subgroup G} : IsClassicalAutomorphicForm Δ K H f ↔
      Representation.IsGFinite ((TauCeti.smoothRightTranslate I G).comp K.subtype) f :=
  ⟨fun h ↦ h.compactFinite, fun h ↦ ⟨hf.left, h, hf.centerFinite, hf.hasModerateGrowth⟩⟩

end IsClassicalSmoothAutomorphicForm

variable (I Δ H) in
/-- The space of classical smooth automorphic forms for `Δ`. -/
def classicalSmoothAutomorphicForms : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  carrier := {f | IsClassicalSmoothAutomorphicForm Δ H f}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_classicalSmoothAutomorphicForms :
    f ∈ classicalSmoothAutomorphicForms I Δ H ↔ IsClassicalSmoothAutomorphicForm Δ H f :=
  Iff.rfl

/-- **Polynomially equivalent heights define the same classical smooth automorphic forms.** -/
theorem classicalSmoothAutomorphicForms_congr (h : HasModerateGrowth H' H)
    (h' : HasModerateGrowth H H') :
    classicalSmoothAutomorphicForms I Δ H = classicalSmoothAutomorphicForms I Δ H' :=
  le_antisymm (fun _ hf ↦ hf.of_hasModerateGrowth h) fun _ hf ↦ hf.of_hasModerateGrowth h'

/-- **Left translation by `a` carries the classical smooth automorphic forms for `Δ` onto those for
`a Δ a⁻¹`.** -/
theorem map_smoothLeftTranslate_classicalSmoothAutomorphicForms (a : G) :
    (classicalSmoothAutomorphicForms I Δ H).map (smoothLeftTranslate I G a) =
      classicalSmoothAutomorphicForms I (MulAut.conj a • Δ) H := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact hf.smoothLeftTranslate a
  · intro f hf
    refine ⟨smoothLeftTranslate I G a⁻¹ f, ?_, (smoothLeftTranslate I G).self_inv_apply a f⟩
    simpa only [map_inv, inv_smul_smul, SetLike.mem_coe, mem_classicalSmoothAutomorphicForms] using
      hf.smoothLeftTranslate a⁻¹

variable (I Δ H) in
/-- **The representation of `G` on the classical smooth automorphic forms by right translation.** -/
def classicalSmoothAutomorphicFormsSubrepresentation :
    Subrepresentation (smoothRightTranslate I G) where
  toSubmodule := classicalSmoothAutomorphicForms I Δ H
  apply_mem_toSubmodule a _ hf := hf.smoothRightTranslate a

@[simp]
theorem classicalSmoothAutomorphicFormsSubrepresentation_toSubmodule :
    (classicalSmoothAutomorphicFormsSubrepresentation I Δ H).toSubmodule =
      classicalSmoothAutomorphicForms I Δ H :=
  (rfl)

@[simp]
theorem mem_classicalSmoothAutomorphicFormsSubrepresentation :
    f ∈ classicalSmoothAutomorphicFormsSubrepresentation I Δ H ↔
      IsClassicalSmoothAutomorphicForm Δ H f :=
  Iff.rfl

end TauCeti
