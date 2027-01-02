/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.JointModule
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence
import TauCeti.RepresentationTheory.GKModule.CommutingAction.Constituent

/-!
# Occurrence of an automorphic representation

Fix a subgroup `K` of the archimedean group and a height on the product of the
archimedean and finite groups. We test occurrence inside the existing joint module
of compact-finite smooth functions of finite level. We allow any stable submodule
consisting of automorphic forms, so the test makes sense before establishing stability
of the full space of forms for the chosen subgroup and height.

For a group height and the fixed subgroup of a reductive Cartan datum, the module
`automorphicFormsAction` is available. In this case the criterion is exactly occurrence
as an irreducible admissible subquotient of that module.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979),
  §4.6, p. 196, for the definition by subquotient occurrence.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
variable {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}

open GKModule GKModule.CommutingAction

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

variable (I Γ K height) in
/-- An irreducible admissible representation is automorphic when it occurs as a subquotient
of a stable submodule of the compact-finite functions consisting of automorphic forms. -/
def IsAutomorphicRepresentation [LieRingModule L N] [LieModule ℂ L N]
    {M : GKModule (k := ℂ) (𝔤 := L) (K := K) ((Lie.complexAd I G).comp K.subtype) N}
    (B : M.CommutingAction D) : Prop :=
  ∃ (U : GKSubmodule (kFiniteModule I D K.subtype))
    (hU : (kFiniteAction I D K.subtype).IsStable U),
    (∀ f ∈ U, IsAutomorphicForm Γ K height f.val) ∧
      B.IsIrreducibleAdmissibleSubquotientOf ((kFiniteAction I D K.subtype).submodule U hU)

variable [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  {M : GKModule (k := ℂ) (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) (K := K)
    ((Lie.complexAd I G).comp K.subtype) N}
  (B : CommutingAction M D)

/-- Occurrence can be tested on stable submodules of the compact-finite functions. -/
theorem isAutomorphicRepresentation_iff :
    IsAutomorphicRepresentation I Γ K height B ↔
      ∃ (U : GKSubmodule (kFiniteModule I D K.subtype))
        (hU : (kFiniteAction I D K.subtype).IsStable U),
        (∀ f ∈ U, IsAutomorphicForm Γ K height f.val) ∧
          B.IsIrreducibleAdmissibleSubquotientOf ((kFiniteAction I D K.subtype).submodule U hU) :=
  Iff.rfl

/-- For the fixed subgroup of a reductive Cartan datum and a group height,
it suffices to test occurrence in the joint module of all automorphic forms. -/
theorem isAutomorphicRepresentation_iff_automorphicFormsAction
    (hK : ∃ C : Lie.ReductiveCartanDatum I G, C.fixedSubgroup = K) (H : GroupHeight (G × D)) :
    IsAutomorphicRepresentation I Γ K H B ↔
      B.IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction hK H Γ) := by
  rw [isAutomorphicRepresentation_iff, automorphicFormsAction_def]
  constructor
  · rintro ⟨U, hU, hforms, h⟩
    exact ⟨h.isIrreducible, h.isAdmissible,
      h.isSubquotientOf.of_le _ fun f hf ↦ mem_automorphicFormsGKSubmodule.mpr (hforms f hf)⟩
  · exact fun h ↦ ⟨_, _, fun _ hf ↦ mem_automorphicFormsGKSubmodule.mp hf, h⟩

variable {B} in
/-- Occurrence depends only on the isomorphism class of the candidate joint action. -/
theorem _root_.TauCeti.GKModule.CommutingAction.IsEquivalent.isAutomorphicRepresentation_iff
    {N' : Type*} [AddCommGroup N'] [Module ℂ N'] [LieRingModule L N'] [LieModule ℂ L N']
    {M' : GKModule (k := ℂ) (𝔤 := L) (K := K) ((Lie.complexAd I G).comp K.subtype) N'}
    {B' : M'.CommutingAction D} (h : B.IsEquivalent B') :
    IsAutomorphicRepresentation I Γ K height B ↔ IsAutomorphicRepresentation I Γ K height B' := by
  rw [adelicSmoothFunctions.isAutomorphicRepresentation_iff B,
    adelicSmoothFunctions.isAutomorphicRepresentation_iff B']
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ h.isIrreducibleAdmissibleSubquotientOf_iff

variable {B} in
/-- An automorphic representation is irreducible. -/
theorem IsAutomorphicRepresentation.isIrreducible
    (h : IsAutomorphicRepresentation I Γ K height B) : B.IsIrreducible := by
  obtain ⟨_, _, _, hB⟩ := (isAutomorphicRepresentation_iff B).mp h
  exact hB.isIrreducible

variable {B} in
/-- An automorphic representation is admissible. -/
theorem IsAutomorphicRepresentation.isAdmissible
    (h : IsAutomorphicRepresentation I Γ K height B) : B.IsAdmissible := by
  obtain ⟨_, _, _, hB⟩ := (isAutomorphicRepresentation_iff B).mp h
  exact hB.isAdmissible

variable {B} in
/-- A nonnegative height that polynomially dominates the original height
preserves occurrence of an automorphic representation. -/
theorem IsAutomorphicRepresentation.of_height_change
    (h : IsAutomorphicRepresentation I Γ K height B) {h' : G × D → ℝ}
    (h₀' : ∀ p, 0 ≤ h' p) (h₁ : HasModerateGrowth h' height) :
    IsAutomorphicRepresentation I Γ K h' B := by
  obtain ⟨U, hU, hforms, hB⟩ := (isAutomorphicRepresentation_iff B).mp h
  refine ⟨U, hU, fun f hf ↦ ?_, hB⟩
  have hform := hforms f hf
  exact { hform with growth := hform.growth.comp (φ := id) h₁ h₀' }

/-- Polynomially equivalent nonnegative heights give the same automorphic representations. -/
theorem isAutomorphicRepresentation_iff_of_height_change {h' : G × D → ℝ}
    (h₀ : ∀ p, 0 ≤ height p) (h₀' : ∀ p, 0 ≤ h' p)
    (h₁ : HasModerateGrowth h' height) (h₂ : HasModerateGrowth height h') :
    IsAutomorphicRepresentation I Γ K height B ↔ IsAutomorphicRepresentation I Γ K h' B := by
  exact ⟨fun h ↦ h.of_height_change h₀' h₁, fun h ↦ h.of_height_change h₀ h₂⟩

/-- An automorphic representation is an irreducible admissible quotient of a stable
submodule consisting of automorphic forms. -/
theorem isAutomorphicRepresentation_iff_exists_surjective :
    IsAutomorphicRepresentation I Γ K height B ↔
      B.IsIrreducible ∧ B.IsAdmissible ∧
        ∃ (U : GKSubmodule (kFiniteModule I D K.subtype))
          (hU : (kFiniteAction I D K.subtype).IsStable U)
          (q : ((kFiniteModule I D K.subtype).submodule U).Hom M),
          (∀ f ∈ U, IsAutomorphicForm Γ K height f.val) ∧
          ((kFiniteAction I D K.subtype).submodule U hU).ρ.IsIntertwiningMap B.ρ
            q.toLieModuleHom.toLinearMap ∧ Function.Surjective q := by
  rw [isAutomorphicRepresentation_iff]
  constructor
  · rintro ⟨V, hV, hforms, h⟩
    obtain ⟨U, hU, q, hle, hq, hs⟩ := (isSubquotientOf_submodule_iff hV).mp h.isSubquotientOf
    exact ⟨h.isIrreducible, h.isAdmissible, U, hU, q, fun f hf ↦ hforms f (hle hf), hq, hs⟩
  · rintro ⟨hi, ha, U, hU, q, hforms, hq, hs⟩
    exact ⟨U, hU, hforms, hi, ha, (IsSubquotientOf.refl _).of_surjective q hq hs⟩

/-- An irreducible admissible candidate occurs if a stable submodule of automorphic
forms admits a nonzero joint intertwiner to it. -/
theorem isAutomorphicRepresentation_iff_exists_ne_zero :
    IsAutomorphicRepresentation I Γ K height B ↔
      B.IsIrreducible ∧ B.IsAdmissible ∧
        ∃ (U : GKSubmodule (kFiniteModule I D K.subtype))
          (hU : (kFiniteAction I D K.subtype).IsStable U)
          (q : ((kFiniteModule I D K.subtype).submodule U).Hom M),
          (∀ f ∈ U, IsAutomorphicForm Γ K height f.val) ∧
          ((kFiniteAction I D K.subtype).submodule U hU).ρ.IsIntertwiningMap B.ρ
            q.toLieModuleHom.toLinearMap ∧ ∃ v, q v ≠ 0 := by
  constructor
  · intro h
    obtain ⟨hi, ha, U, hU, q, hforms, hq, hs⟩ :=
      (isAutomorphicRepresentation_iff_exists_surjective B).mp h
    have : Nontrivial N := hi.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : N)
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨hi, ha, U, hU, q, hforms, hq, v, hw⟩
  · rintro ⟨hi, ha, U, hU, q, hforms, hq, v, hv⟩
    exact ⟨U, hU, hforms, hi, ha,
      hi.isSubquotientOf_submodule_of_apply_ne_zero hU hq hv hU v.property⟩

end TauCeti.adelicSmoothFunctions
