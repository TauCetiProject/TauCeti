/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Form
public import TauCeti.RepresentationTheory.GKModule.CommutingAction
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Automorphic representations on a product of groups

Test occurrence on subspaces of genuine automorphic forms stable under
differentiation at infinity, the compact group and the finite adelic group.
The three actions are determined by the functions. Irreducibility and
admissibility are conditions on the candidate representation.

For a height bounded below by one, we construct a single ambient module as
the sum of all stable families.
It equals the full space of forms as soon as stability under differentiation and
the joint group action is known. The occurrence criterion itself does not assume
the analytic growth theorem for derivatives.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979),
  §4.6, p. 196, for the definition by subquotient occurrence.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "V" => (adelicSmoothFunctions I G D)
local notation "R" => rightTranslate I G D

variable {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}

open GKModule

variable (I Γ K height) in
/-- A space of actual automorphic forms stable under the joint action. -/
@[ext] structure StableForms where
  /-- The underlying subspace is stable under differentiation. -/
  W : LieSubmodule ℂ L V
  /-- Each function is an automorphic form. -/
  forms : ∀ f ∈ W, IsAutomorphicForm Γ K height f
  /-- Stability under right translation by the compact group at infinity. -/
  compact : ∀ k : K, ∀ f ∈ W, R (k.val, 1) f ∈ W
  /-- Stability under right translation at the finite places. -/
  finite : ∀ t : D, ∀ f ∈ W, R (1, t) f ∈ W

namespace StableForms

variable (A : StableForms I Γ K height)

/-- The representation by right translation at infinity restricted to the compact subgroup. -/
def compactPart : Subrepresentation ((R).comp ((MonoidHom.inl G D).comp K.subtype)) where
  toSubmodule := A.W.toSubmodule
  apply_mem_toSubmodule := A.compact

/-- Restrict right translations at the finite places to a stable family. -/
def finitePart : Subrepresentation ((R).comp (MonoidHom.inr G D)) where
  toSubmodule := A.W.toSubmodule
  apply_mem_toSubmodule := A.finite

@[simp]
theorem compactPart_toSubmodule : A.compactPart.toSubmodule = A.W.toSubmodule :=
  (rfl)

@[simp]
theorem mem_compactPart {f : V} : f ∈ A.compactPart ↔ f ∈ A.W :=
  Iff.rfl

@[simp]
theorem finitePart_toSubmodule : A.finitePart.toSubmodule = A.W.toSubmodule :=
  (rfl)

@[simp]
theorem mem_finitePart {f : V} : f ∈ A.finitePart ↔ f ∈ A.W :=
  Iff.rfl

/-- The compact group and the complex Lie algebra act on the stable family. -/
def atInfinity : GKModule (k := ℂ) (𝔤 := L) (K := K)
    ((Lie.complexAd I G).comp K.subtype) A.W where
  ρ := A.compactPart.toRepresentation
  map_lie k X v := Subtype.ext (rightTranslate_lie (k.val, 1) X v.val)
  isGFinite v := (A.compactPart.isGFinite_toRepresentation_iff v).2
    (A.forms v.val v.property).compactFinite

/-- The finite adelic action commutes with the two actions at infinity. -/
def joint : A.atInfinity.CommutingAction D where
  ρ := A.finitePart.toRepresentation
  map_lie t X v := by
    have h := finiteRightTranslate_lie t X v.val
    rw [← rightTranslate_one_mk] at h
    exact Subtype.ext h
  map_ρ t k v := by
    apply Subtype.ext
    exact DFunLike.congr_fun ((MonoidHom.commute_inl_inr k.val t).symm.map (R)).eq v.val

@[simp]
theorem atInfinity_apply_coe (k : K) (v : A.W) :
    (A.atInfinity.ρ k v).val = R (k.val, 1) v.val :=
  (rfl)

@[simp]
theorem joint_apply_coe (t : D) (v : A.W) :
    (A.joint.ρ t v).val = R (1, t) v.val :=
  (rfl)

/-- Each function has an open level, so the finite action is smooth. -/
instance instIsSmoothJoint [SeparatelyContinuousMul D] : A.joint.ρ.IsSmooth := by
  refine Representation.IsSmooth.of_injective (σ := finiteRightTranslate I G D)
    ⟨A.W.toSubmodule.subtype, fun t ↦ LinearMap.ext fun v ↦ ?_⟩ A.W.toSubmodule.injective_subtype
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.subtype_apply, joint_apply_coe, rightTranslate_one_mk]

variable (U : GKSubmodule A.atInfinity) (hU : A.joint.IsStable U)

include hU in
/-- A stable submodule of a family of forms is again a family of actual forms. -/
def restrict : StableForms I Γ K height where
  W := U.toLieSubmodule.map A.W.incl
  forms f hf := by
    obtain ⟨v, _, rfl⟩ := (LieSubmodule.mem_map _).mp hf
    exact A.forms _ v.property
  compact k f hf := by
    obtain ⟨v, hv, rfl⟩ := (LieSubmodule.mem_map _).mp hf
    refine (LieSubmodule.mem_map _).mpr ⟨A.atInfinity.ρ k v, U.apply_mem k hv, ?_⟩
    rw [LieSubmodule.incl_apply, LieSubmodule.incl_apply, atInfinity_apply_coe]
  finite t f hf := by
    obtain ⟨v, hv, rfl⟩ := (LieSubmodule.mem_map _).mp hf
    refine (LieSubmodule.mem_map _).mpr ⟨A.joint.ρ t v, (A.joint.isStable_iff.mp hU) t hv, ?_⟩
    rw [LieSubmodule.incl_apply, LieSubmodule.incl_apply, joint_apply_coe]

theorem mem_restrict_iff {f : V} :
    f ∈ (A.restrict U hU).W ↔ ∃ v : A.W, v ∈ U ∧ v.val = f := by
  -- The underlying Lie submodule of the restriction is the image under inclusion.
  change f ∈ U.toLieSubmodule.map A.W.incl ↔ _
  simp only [LieSubmodule.mem_map, LieSubmodule.incl_apply, GKSubmodule.mem_toLieSubmodule]

/-- Flattening two nested submodules gives a bijective joint intertwiner
which preserves the underlying function. -/
theorem restrict_equiv :
    ∃ q : (A.atInfinity.submodule U).Hom (A.restrict U hU).atInfinity,
      (A.joint.submodule U hU).ρ.IsIntertwiningMap (A.restrict U hU).joint.ρ
        q.toLieModuleHom.toLinearMap ∧ Function.Bijective q ∧
          ∀ v, (q v).val = v.val.val := by
  let e : U.toLieSubmodule ≃ₗ⁅ℂ,L⁆ (A.restrict U hU).W :=
    U.toLieSubmodule.equivMapOfInjective A.W.injective_incl
  have he (v : U.toLieSubmodule) : (e v).val = v.val.val := by
    -- The forward map of the equivalence into the image is the inclusion.
    change A.W.incl v.val = v.val.val
    rw [LieSubmodule.incl_apply]
  have hk (k : K) (v : U.toLieSubmodule) :
      e ((A.atInfinity.submodule U).ρ k v) = (A.restrict U hU).atInfinity.ρ k (e v) := by
    apply Subtype.ext
    rw [he, submodule_ρ_apply_coe, atInfinity_apply_coe, atInfinity_apply_coe, he]
  have ht (t : D) (v : U.toLieSubmodule) :
      e ((A.joint.submodule U hU).ρ t v) = (A.restrict U hU).joint.ρ t (e v) := by
    apply Subtype.ext
    rw [he, CommutingAction.submodule_ρ_apply_coe, joint_apply_coe, joint_apply_coe, he]
  obtain ⟨q, hq, hb, hval⟩ := CommutingAction.exists_bijective_hom_of_equiv
    (A := A.joint.submodule U hU) (B := (A.restrict U hU).joint) e hk ht
  exact ⟨q, hq, hb, fun v ↦ (congrArg Subtype.val (hval v)).trans (he v)⟩

private theorem map_mem_iSup (u : V →ₗ[ℂ] V)
    (hu : ∀ (A : StableForms I Γ K height) f, f ∈ A.W → u f ∈ A.W)
    (f : V) (hf : f ∈ ⨆ A : StableForms I Γ K height, A.W) :
    u f ∈ ⨆ A : StableForms I Γ K height, A.W := by
  have h := LinearMap.mapsTo_biSup_of_mapsTo
    (N := fun A : StableForms I Γ K height ↦ A.W.toSubmodule) (f := u)
    Set.univ (fun A _ ↦ hu A _)
  rw [iSup_univ, ← LieSubmodule.iSup_toSubmodule] at h
  exact h hf

variable (I Γ K) in
/-- The sum of all subspaces of automorphic forms stable under the three actions. -/
def largest (h : ∀ x, 1 ≤ height x) : StableForms I Γ K height where
  W := ⨆ A : StableForms I Γ K height, A.W
  forms _ hf := LieSubmodule.iSup_induction _ (motive := IsAutomorphicForm Γ K height)
    hf (fun A ↦ A.forms) IsAutomorphicForm.zero (fun _ _ hf hg ↦ hf.add hg h)
  compact k := map_mem_iSup _ (fun A ↦ A.compact k)
  finite t := map_mem_iSup _ (fun A ↦ A.finite t)

theorem le_largest (A : StableForms I Γ K height) (h : ∀ x, 1 ≤ height x) :
    A.W ≤ (largest I Γ K h).W :=
  le_iSup (fun A : StableForms I Γ K height ↦ A.W) A

/-- The largest stable family is the entire space of forms exactly when that space
is preserved by differentiation and the joint compact and finite action. -/
theorem largest_eq_automorphicForms_iff (h : ∀ x, 1 ≤ height x) :
    (largest I Γ K h).W.toSubmodule = automorphicForms I Γ K h ↔
      (∀ (X : L) (f : V), IsAutomorphicForm Γ K height f →
        IsAutomorphicForm Γ K height ⁅X, f⁆) ∧
      ∀ (k : K) (t : D) (f : V), IsAutomorphicForm Γ K height f →
        IsAutomorphicForm Γ K height (R (k.val, t) f) := by
  let A := largest I Γ K h
  constructor
  · intro he
    have mem (f : V) (hf : IsAutomorphicForm Γ K height f) : f ∈ A.W := by
      rw [← LieSubmodule.mem_toSubmodule, he]
      exact mem_automorphicForms.mpr hf
    refine ⟨fun X f hf ↦ A.forms _ (A.W.lie_mem (mem f hf)), ?_⟩
    intro k t f hf
    have hv := A.finite t _ (A.compact k f (mem f hf))
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one] at hv
    exact A.forms _ hv
  · rintro ⟨hl, hr⟩
    have mem (f : V) : f ∈ automorphicForms I Γ K h ↔ IsAutomorphicForm Γ K height f :=
      mem_automorphicForms
    let B : StableForms I Γ K height :=
      { W := ⟨automorphicForms I Γ K h, fun {X f} hf ↦ (mem _).mpr (hl X f ((mem f).mp hf))⟩
        forms := fun f hf ↦ (mem f).mp hf
        compact := fun k f hf ↦ (mem _).mpr (hr k 1 f ((mem f).mp hf))
        finite := fun t f hf ↦ (mem _).mpr (hr 1 t f ((mem f).mp hf)) }
    exact le_antisymm (fun f hf ↦ mem_automorphicForms.mpr (A.forms f hf)) (B.le_largest h)

end StableForms

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

variable (I Γ K height) in
/-- A candidate is automorphic if it occurs as an irreducible admissible
subquotient of a stable space of automorphic forms. -/
def IsAutomorphicRepresentation [LieRingModule L N] [LieModule ℂ L N]
    {M : GKModule (k := ℂ) (𝔤 := L) (K := K) ((Lie.complexAd I G).comp K.subtype) N}
    (B : M.CommutingAction D) : Prop :=
  ∃ A : StableForms I Γ K height, B.IsIrreducibleAdmissibleSubquotientOf A.joint

variable [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  {M : GKModule (k := ℂ) (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) (K := K)
    ((Lie.complexAd I G).comp K.subtype) N}
  (B : CommutingAction M D)

/-- Occurrence is tested on the spaces of forms carrying all three actions. -/
theorem isAutomorphicRepresentation_iff :
    IsAutomorphicRepresentation I Γ K height B ↔
      ∃ A : StableForms I Γ K height, B.IsIrreducibleAdmissibleSubquotientOf A.joint :=
  Iff.rfl

/-- For a height bounded below by one it suffices to test occurrence in the
single largest stable space of automorphic forms. -/
theorem isAutomorphicRepresentation_iff_largest (h : ∀ x, 1 ≤ height x) :
    IsAutomorphicRepresentation I Γ K height B ↔
      B.IsIrreducibleAdmissibleSubquotientOf (StableForms.largest I Γ K h).joint := by
  rw [isAutomorphicRepresentation_iff]
  refine ⟨?_, fun hB ↦ ⟨_, hB⟩⟩
  rintro ⟨A, hi, ha, hA⟩
  let i := LieSubmodule.inclusion (A.le_largest h)
  have hi' (v : A.W) : (i v).val = v.val := LieSubmodule.coe_inclusion _ v
  let q : A.atInfinity.Hom (StableForms.largest I Γ K h).atInfinity :=
    { toLieModuleHom := i
      map_ρ := fun k v ↦ by
        apply Subtype.ext
        rw [hi', StableForms.atInfinity_apply_coe, StableForms.atInfinity_apply_coe, hi'] }
  refine ⟨hi, ha, hA.of_injective q ⟨fun t v ↦ ?_⟩
    (LieSubmodule.inclusion_injective (A.le_largest h))⟩
  -- The underlying linear map of q is the same inclusion i.
  change i (A.joint.ρ t v) = (StableForms.largest I Γ K h).joint.ρ t (i v)
  apply Subtype.ext
  rw [hi', StableForms.joint_apply_coe, StableForms.joint_apply_coe, hi']

variable {B} in
/-- An automorphic representation is irreducible for the joint action. -/
theorem IsAutomorphicRepresentation.isIrreducible
    (h : IsAutomorphicRepresentation I Γ K height B) : B.IsIrreducible :=
  ((isAutomorphicRepresentation_iff B).mp h).choose_spec.isIrreducible

variable {B} in
/-- An automorphic representation is admissible for the joint action. -/
theorem IsAutomorphicRepresentation.isAdmissible
    (h : IsAutomorphicRepresentation I Γ K height B) : B.IsAdmissible :=
  ((isAutomorphicRepresentation_iff B).mp h).choose_spec.isAdmissible

variable {B} in
/-- A nonnegative height that polynomially dominates the original height
preserves occurrence of an automorphic representation. -/
theorem IsAutomorphicRepresentation.of_height_change
    (h : IsAutomorphicRepresentation I Γ K height B) {h' : G × D → ℝ}
    (h₀' : ∀ p, 0 ≤ h' p) (h₁ : HasModerateGrowth h' height) :
    IsAutomorphicRepresentation I Γ K h' B := by
  obtain ⟨A, hA⟩ := (isAutomorphicRepresentation_iff B).mp h
  refine ⟨{ A with forms := fun f hf ↦ ?_ }, hA⟩
  have hform := A.forms f hf
  exact { hform with growth := hform.growth.comp (φ := id) h₁ h₀' }

/-- Polynomially equivalent nonnegative heights give the same automorphic representations. -/
theorem isAutomorphicRepresentation_iff_of_height_change {h' : G × D → ℝ}
    (h₀ : ∀ p, 0 ≤ height p) (h₀' : ∀ p, 0 ≤ h' p)
    (h₁ : HasModerateGrowth h' height) (h₂ : HasModerateGrowth height h') :
    IsAutomorphicRepresentation I Γ K height B ↔ IsAutomorphicRepresentation I Γ K h' B := by
  exact ⟨fun h ↦ h.of_height_change h₀' h₁, fun h ↦ h.of_height_change h₀ h₂⟩

/-- An automorphic representation is precisely an irreducible admissible candidate
receiving a surjection from a stable family of forms intertwining all three actions. -/
theorem isAutomorphicRepresentation_iff_quotient :
    IsAutomorphicRepresentation I Γ K height B ↔
      B.IsIrreducible ∧ B.IsAdmissible ∧
        ∃ (A : StableForms I Γ K height) (q : A.atInfinity.Hom M),
          A.joint.ρ.IsIntertwiningMap B.ρ q.toLieModuleHom.toLinearMap ∧
            Function.Surjective q := by
  rw [isAutomorphicRepresentation_iff]
  constructor
  · rintro ⟨A, hi, ha, h⟩
    obtain ⟨U, hU, f, hf, hs⟩ := (A.joint.isSubquotientOf_iff B).mp h
    obtain ⟨q, hq, hb, _⟩ := A.restrict_equiv U hU
    have ht := CommutingAction.isIntertwiningMap_inverse q hq hb
    refine ⟨hi, ha, A.restrict U hU, f.comp (q.inverse hb), hf.comp_gkModuleHom ht, ?_⟩
    rw [Hom.coe_comp]
    exact hs.comp (q.inverse_bijective hb).2
  · rintro ⟨hi, ha, A, q, hq, hs⟩
    exact ⟨A, hi, ha, (CommutingAction.IsSubquotientOf.refl A.joint).of_surjective q hq hs⟩

/-- For an irreducible admissible candidate, occurrence is equivalent to receiving a
nonzero map from a stable family of forms intertwining all three actions. -/
theorem isAutomorphicRepresentation_iff_map :
    IsAutomorphicRepresentation I Γ K height B ↔
      B.IsIrreducible ∧ B.IsAdmissible ∧
        ∃ (A : StableForms I Γ K height) (q : A.atInfinity.Hom M),
          A.joint.ρ.IsIntertwiningMap B.ρ q.toLieModuleHom.toLinearMap ∧
            ∃ v, q v ≠ 0 := by
  rw [isAutomorphicRepresentation_iff_quotient]
  constructor
  · rintro ⟨hi, ha, A, q, hq, hs⟩
    have : Nontrivial N := hi.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : N)
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨hi, ha, A, q, hq, v, hw⟩
  · rintro ⟨hi, ha, A, q, hq, hn⟩
    exact ⟨hi, ha, A, q, hq, hi.surjective_of_exists_ne_zero hq hn⟩

end TauCeti.adelicSmoothFunctions
