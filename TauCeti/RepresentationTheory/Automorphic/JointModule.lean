/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.KFinite
public import TauCeti.RepresentationTheory.Automorphic.OneDimensional
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
import TauCeti.Geometry.Lie.RealReductive.Polar

/-!
# The joint module of automorphic forms

Let `G` be a real reductive group with maximal compact subgroup `K`, let `D` be the group of finite
adelic points, `Γ` a subgroup of `G × D` and `H` a height on `G × D`. The enveloping algebra of the
complexified Lie algebra `𝔤` of `G` preserves the automorphic forms: the only condition in question
is moderate growth, and all derivatives of an automorphic form grow at most like the form itself.
Right translation by `K` and by `D` preserves the automorphic forms as well. So they form a
submodule of the `(𝔤, K)`-module of all `K`-finite smooth functions of finite level, stable under
the commuting action of `D`.

An automorphic representation is an irreducible admissible subquotient of this joint module. The
file proves three facts on these subquotients. They do not change under twisting by a character of
`G × D` that is trivial on `Γ` and has moderate growth. The representation of such a character,
which is itself an automorphic form, is one of them. It occurs exactly once as a submodule: the
space of joint homomorphisms from it to the automorphic forms, whose dimension is
`TauCeti.GKModule.CommutingAction.multiplicity`, is one-dimensional. This does not count its
occurrences as a subquotient, of which there can be more. In particular the trivial representation
is an irreducible admissible subquotient, and it occurs exactly once as a submodule, which consists
of the constant functions.

The hypothesis on `K` is that it is the fixed subgroup of the Cartan involution of some
`TauCeti.Lie.ReductiveCartanDatum`. It enters through the theorem of Harish-Chandra on which the
growth of the derivatives rests. The module does not depend on the choice of the datum.

## Main definitions

* `TauCeti.adelicSmoothFunctions.automorphicFormsGKSubmodule`: the automorphic forms as a
  `(𝔤, K)`-submodule of `TauCeti.adelicSmoothFunctions.kFiniteModule`.
* `TauCeti.adelicSmoothFunctions.automorphicFormsAction`: the commuting action of `D` on it.
* `TauCeti.adelicSmoothFunctions.automorphicFormsIncl`: its inclusion in the space of all smooth
  functions of finite level.

## Main results

* `TauCeti.adelicSmoothFunctions.IsAutomorphicForm.representation`: the enveloping algebra preserves
  automorphic forms.
* `TauCeti.adelicSmoothFunctions.isStable_automorphicFormsGKSubmodule`: so does the finite adelic
  group.
* `isIrreducibleAdmissibleSubquotientOf_twist_automorphicFormsAction_iff`, in the namespace
  `TauCeti.adelicSmoothFunctions`: invariance of the irreducible admissible subquotients under
  twisting.
* `isIrreducibleAdmissibleSubquotientOf_ofCharacter_automorphicFormsAction` and
  `multiplicity_automorphicFormsAction_ofCharacter_eq_one`, in the namespace
  `TauCeti.adelicSmoothFunctions`: automorphic characters.
* `mem_jointInvariants_automorphicFormsAction_iff` and
  `multiplicity_automorphicFormsAction_eq_one_of_isTrivial`, in the namespace
  `TauCeti.adelicSmoothFunctions`: the invariant automorphic forms are the constants, and the
  trivial representation has multiplicity one.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2, 4.3 and 4.6.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra GKModule.CommutingAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {K : Subgroup G}
  {f : adelicSmoothFunctions I G D}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Stability under the enveloping algebra -/

section EnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The enveloping algebra preserves automorphic forms** on a real reductive group. -/
theorem IsAutomorphicForm.representation (hf : IsAutomorphicForm Γ K H f)
    (hK : ∃ C : Lie.ReductiveCartanDatum I G, C.fixedSubgroup = K)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    IsAutomorphicForm Γ K H
      (UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions I G D) u f) := by
  obtain ⟨C, rfl⟩ := hK
  rw [isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite] at hf ⊢
  refine ⟨representation_mem_smoothAutomorphicForms hf.1 u, ?_⟩
  rw [← mem_kFiniteFunctions] at hf ⊢
  have h := map_representation ℂ _ _ _ (kFiniteFunctions I D C.fixedSubgroup.subtype).incl u
    ⟨f, hf.2⟩
  rw [LieSubmodule.incl_apply, LieSubmodule.incl_apply] at h
  exact h ▸ Subtype.property _

/-- The complexified Lie algebra preserves automorphic forms on a real reductive group. -/
theorem IsAutomorphicForm.lie (hf : IsAutomorphicForm Γ K H f)
    (hK : ∃ C : Lie.ReductiveCartanDatum I G, C.fixedSubgroup = K)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) : IsAutomorphicForm Γ K H ⁅X, f⁆ := by
  rw [← representation_ι_apply ℂ]
  exact hf.representation hK _

end EnvelopingAlgebra

/-! ### The joint module -/

section Module

variable (H Γ) (hK : ∃ C : Lie.ReductiveCartanDatum I G, C.fixedSubgroup = K)

/-- **The automorphic forms as a `(𝔤, K)`-module**: a submodule of the `K`-finite smooth functions
of finite level, on which `𝔤` acts by right differentiation and `K` by right translation. The
hypothesis on `K` says that it is the fixed subgroup of the Cartan involution of a reductive Cartan
datum of `G`. -/
def automorphicFormsGKSubmodule : GKSubmodule (kFiniteModule I D K.subtype) where
  toLieSubmodule :=
    { (automorphicForms I Γ K H.one_le).comap
        (kFiniteFunctions I D K.subtype).toSubmodule.subtype with
      lie_mem := fun {X _} hf ↦ mem_automorphicForms.2 ((mem_automorphicForms.1 hf).lie hK X) }
  apply_mem k f hf := by
    refine mem_automorphicForms.2 ?_
    rw [Submodule.subtype_apply, coe_kFiniteModule_ρ_apply]
    exact (mem_automorphicForms.1 hf).rightTranslate_mk H.nonneg k 1
      (H.hasModerateGrowth_self_comp_mul_right _)

/-- The complex vector space of automorphic forms, as the carrier of the joint module. It is
declared because the search for it otherwise times out in statements about this module. -/
instance instModuleAutomorphicFormsGKSubmodule :
    Module ℂ (automorphicFormsGKSubmodule H Γ hK).toLieSubmodule :=
  SubmoduleClass.module _

@[simp]
theorem mem_automorphicFormsGKSubmodule {f : kFiniteFunctions I D K.subtype} :
    f ∈ automorphicFormsGKSubmodule H Γ hK ↔ IsAutomorphicForm Γ K H f.val :=
  mem_automorphicForms

/-- **The finite adelic points preserve the module of automorphic forms.** -/
theorem isStable_automorphicFormsGKSubmodule :
    (kFiniteAction I D K.subtype).IsStable (automorphicFormsGKSubmodule H Γ hK) := by
  refine (GKModule.CommutingAction.isStable_iff _).2 fun t f hf ↦ ?_
  rw [mem_automorphicFormsGKSubmodule] at hf ⊢
  rw [coe_kFiniteAction_ρ_apply, ← rightTranslate_one_mk]
  exact hf.rightTranslate_mk H.nonneg 1 t (H.hasModerateGrowth_self_comp_mul_right _)

/-- **The joint module of automorphic forms**: the action of the finite adelic points by right
translation on the `(𝔤, K)`-module of automorphic forms. Its irreducible admissible subquotients
(`TauCeti.GKModule.CommutingAction.IsIrreducibleAdmissibleSubquotientOf`) are the automorphic
representations. -/
abbrev automorphicFormsAction :
    ((kFiniteModule I D K.subtype).submodule (automorphicFormsGKSubmodule H Γ hK)).CommutingAction
      D :=
  (kFiniteAction I D K.subtype).submodule _ (isStable_automorphicFormsGKSubmodule H Γ hK)

/-- Every automorphic form has an open level, so the finite adelic points act smoothly. -/
instance isSmooth_automorphicFormsAction [SeparatelyContinuousMul D] :
    (automorphicFormsAction H Γ hK).ρ.IsSmooth :=
  (isSubquotientOf_submodule _ _ _).isSmooth

/-- The inclusion of the module of automorphic forms in the space of all smooth functions of finite
level. It commutes with `𝔤`, with `K` (`automorphicFormsIncl_module_ρ`) and with `D`
(`automorphicFormsIncl_action_ρ`). -/
def automorphicFormsIncl : (automorphicFormsGKSubmodule H Γ hK).toLieSubmodule
    →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ adelicSmoothFunctions I G D :=
  (kFiniteFunctions I D K.subtype).incl.comp (LieSubmodule.incl _)

@[simp]
theorem automorphicFormsIncl_apply (f : (automorphicFormsGKSubmodule H Γ hK).toLieSubmodule) :
    automorphicFormsIncl H Γ hK f = f.val.val :=
  (rfl)

theorem automorphicFormsIncl_injective : Function.Injective (automorphicFormsIncl H Γ hK) :=
  fun f g h ↦ Subtype.ext (Subtype.ext (by simpa using h))

/-- The image of the inclusion consists of all automorphic forms, since these are `K`-finite. -/
theorem mem_range_automorphicFormsIncl :
    f ∈ (automorphicFormsIncl H Γ hK).range ↔ IsAutomorphicForm Γ K H f := by
  rw [LieModuleHom.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    exact (mem_automorphicFormsGKSubmodule H Γ hK).1 g.property
  · exact fun hf ↦ ⟨⟨⟨f, mem_kFiniteFunctions.2 hf.compactFinite⟩,
      (mem_automorphicFormsGKSubmodule H Γ hK).2 hf⟩, automorphicFormsIncl_apply ..⟩

theorem automorphicFormsIncl_module_ρ (k : K)
    (f : (automorphicFormsGKSubmodule H Γ hK).toLieSubmodule) :
    automorphicFormsIncl H Γ hK (((kFiniteModule I D K.subtype).submodule _).ρ k f) =
      rightTranslate I G D (k, 1) (automorphicFormsIncl H Γ hK f) := by
  simp

theorem automorphicFormsIncl_action_ρ (t : D)
    (f : (automorphicFormsGKSubmodule H Γ hK).toLieSubmodule) :
    automorphicFormsIncl H Γ hK ((automorphicFormsAction H Γ hK).ρ t f) =
      finiteRightTranslate I G D t (automorphicFormsIncl H Γ hK f) := by
  simp

variable {H Γ}

/-- Automorphic forms for `Γ` are automorphic forms for every smaller subgroup. -/
theorem automorphicFormsGKSubmodule_anti (hΓ : Γ' ≤ Γ) :
    automorphicFormsGKSubmodule H Γ hK ≤ automorphicFormsGKSubmodule H Γ' hK := fun _ hf ↦
  (mem_automorphicFormsGKSubmodule H Γ' hK).2
    (((mem_automorphicFormsGKSubmodule H Γ hK).1 hf).of_le hΓ)

/-- **Polynomially equivalent heights define the same module of automorphic forms.** -/
theorem automorphicFormsGKSubmodule_height_change (h : HasModerateGrowth H' H)
    (h' : HasModerateGrowth H H') :
    automorphicFormsGKSubmodule H Γ hK = automorphicFormsGKSubmodule H' Γ hK :=
  GKSubmodule.ext fun _ ↦ by
    rw [mem_automorphicFormsGKSubmodule, mem_automorphicFormsGKSubmodule]
    exact IsAutomorphicForm.height_change H.nonneg H'.nonneg h h'

end Module

/-! ### Irreducible admissible subquotients -/

section Subquotient

variable (hK : ∃ C : Lie.ReductiveCartanDatum I G, C.fixedSubgroup = K)
  {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  {N : GKModule ((Lie.complexAd I G).comp K.subtype) W} {B : N.CommutingAction D}

/-- The irreducible admissible subquotients of the space of automorphic forms do not change when the
height is replaced by a polynomially equivalent one. -/
theorem isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_height_change
    (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    B.IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction H Γ hK) ↔
      B.IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction H' Γ hK) := by
  have e := automorphicFormsGKSubmodule_height_change (Γ := Γ) hK h h'
  exact ⟨fun ⟨hi, ha, hs⟩ ↦ ⟨hi, ha, hs.of_le _ e.le⟩,
    fun ⟨hi, ha, hs⟩ ↦ ⟨hi, ha, hs.of_le _ e.ge⟩⟩

variable [SeparatelyContinuousMul D]

/-- **Twisting preserves the irreducible admissible subquotients of the space of automorphic
forms**, for a smooth character of `G × D` which is trivial on `Γ` and has moderate growth. -/
theorem isIrreducibleAdmissibleSubquotientOf_twist_automorphicFormsAction_iff
    {χ : smoothCharacters I G D} (hΓ : Γ ≤ χ.val.ker)
    (hχ : HasModerateGrowth H fun p ↦ (χ.val p : ℂ)) :
    (B.twist (pairCharacter K.subtype χ) (finitePart χ)).IsIrreducibleAdmissibleSubquotientOf
        (automorphicFormsAction H Γ hK) ↔
      B.IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction H Γ hK) :=
  isIrreducibleAdmissibleSubquotientOf_twist_iff_of_mulCharacter_mem_range_iff χ
    (automorphicFormsIncl H Γ hK) (automorphicFormsIncl_injective H Γ hK)
    (automorphicFormsIncl_module_ρ H Γ hK) (automorphicFormsIncl_action_ρ H Γ hK) fun f ↦ by
      rw [mem_range_automorphicFormsIncl, mem_range_automorphicFormsIncl]
      exact isAutomorphicForm_mulCharacter_iff H.nonneg hΓ hχ <| by
        simpa [Function.comp_def] using
          hχ.comp (φ := (·⁻¹)) H.hasModerateGrowth_self_comp_inv H.nonneg

/-- **A character that is an automorphic form is an automorphic representation**: if `χ` is trivial
on `Γ` and has moderate growth, then its one-dimensional joint module is an irreducible admissible
subquotient of the space of automorphic forms. -/
theorem isIrreducibleAdmissibleSubquotientOf_ofCharacter_automorphicFormsAction
    {χ : smoothCharacters I G D} (hΓ : Γ ≤ χ.val.ker)
    (hχ : HasModerateGrowth H fun p ↦ (χ.val p : ℂ)) :
    (ofCharacter (pairCharacter K.subtype χ)
      (finitePart χ)).IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction H Γ hK) :=
  isIrreducibleAdmissibleSubquotientOf_ofCharacter (automorphicFormsIncl_injective H Γ hK)
    (automorphicFormsIncl_module_ρ H Γ hK) (automorphicFormsIncl_action_ρ H Γ hK) χ <|
      (mem_range_automorphicFormsIncl H Γ hK).2 (isAutomorphicForm_characterUnit_iff.2 ⟨hΓ, hχ⟩)

omit [ContinuousConstSMul (ConjAct D) D] [SeparatelyContinuousMul D] in
include hK in
private theorem connectedComponentOfOne_sup_range_subtype_eq_top [IsTopologicalGroup G] :
    Subgroup.connectedComponentOfOne G ⊔ K.subtype.range = ⊤ := by
  obtain ⟨C, rfl⟩ := hK
  rw [Subgroup.range_subtype, C.connectedComponentOfOne_sup_fixedSubgroup_eq_top]

omit [SeparatelyContinuousMul D] in
/-- **A character that is an automorphic form has multiplicity one** in the space of automorphic
forms. -/
theorem multiplicity_automorphicFormsAction_ofCharacter_eq_one
    {χ : smoothCharacters I G D} (hΓ : Γ ≤ χ.val.ker)
    (hχ : HasModerateGrowth H fun p ↦ (χ.val p : ℂ)) :
    (automorphicFormsAction H Γ hK).multiplicity
      (ofCharacter (pairCharacter K.subtype χ) (finitePart χ)) = 1 :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  multiplicity_ofCharacter_eq_one (automorphicFormsIncl_injective H Γ hK)
    (automorphicFormsIncl_module_ρ H Γ hK) (automorphicFormsIncl_action_ρ H Γ hK)
    (connectedComponentOfOne_sup_range_subtype_eq_top hK) χ <|
      (mem_range_automorphicFormsIncl H Γ hK).2 (isAutomorphicForm_characterUnit_iff.2 ⟨hΓ, hχ⟩)

omit [SeparatelyContinuousMul D] in
/-- **The automorphic forms invariant under the joint action are the constant functions.** -/
theorem mem_jointInvariants_automorphicFormsAction_iff
    {f : (automorphicFormsGKSubmodule H Γ hK).toLieSubmodule} :
    f ∈ (automorphicFormsAction H Γ hK).jointInvariants ↔
      ∃ c : ℂ, algebraMap ℂ (adelicSmoothFunctions I G D) c = f.val.val := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [← automorphicFormsIncl_apply]
  exact mem_jointInvariants_iff_exists_algebraMap_eq (automorphicFormsIncl_injective H Γ hK)
    (automorphicFormsIncl_module_ρ H Γ hK) (automorphicFormsIncl_action_ρ H Γ hK)
    (connectedComponentOfOne_sup_range_subtype_eq_top hK)

section Trivial

variable [LieModule.IsTrivial (ℂ ⊗[ℝ] GroupLieAlgebra I G) W] [N.ρ.IsTrivial] [B.ρ.IsTrivial]

omit [SeparatelyContinuousMul D] in
/-- **The trivial representation has multiplicity one** in the space of automorphic forms. By
`TauCeti.adelicSmoothFunctions.mem_jointInvariants_automorphicFormsAction_iff` it occurs as the
constant functions. -/
theorem multiplicity_automorphicFormsAction_eq_one_of_isTrivial (h : Module.finrank ℂ W = 1) :
    (automorphicFormsAction H Γ hK).multiplicity B = 1 :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  multiplicity_eq_one_of_isTrivial (automorphicFormsIncl_injective H Γ hK)
    (automorphicFormsIncl_module_ρ H Γ hK) (automorphicFormsIncl_action_ρ H Γ hK)
    (connectedComponentOfOne_sup_range_subtype_eq_top hK) h <|
      (mem_range_automorphicFormsIncl H Γ hK).2 .one

omit [SeparatelyContinuousMul D] in
/-- **The trivial representation is automorphic**: a one-dimensional joint module with trivial
actions is an irreducible admissible subquotient of the space of automorphic forms. -/
theorem isIrreducibleAdmissibleSubquotientOf_automorphicFormsAction_of_isTrivial
    (h : Module.finrank ℂ W = 1) :
    B.IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction H Γ hK) :=
  isIrreducibleAdmissibleSubquotientOf_of_isTrivial (automorphicFormsIncl_injective H Γ hK)
    (automorphicFormsIncl_module_ρ H Γ hK) (automorphicFormsIncl_action_ρ H Γ hK) h <|
      (mem_range_automorphicFormsIncl H Γ hK).2 .one

end Trivial

end Subquotient

end TauCeti.adelicSmoothFunctions
