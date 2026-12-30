/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.RepresentationTheory.Automorphic.Form
public import TauCeti.RepresentationTheory.GKModule.CommutingAction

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

-- Use the complex adjoint action for both the compact and finite factors.
private theorem rightTranslate_lie (y : G × D) (X : L) (f : V) :
    R y ⁅X, f⁆ = ⁅Lie.complexAd I G y.1 X, R y f⁆ := by
  rw [lie_eq_derivedAction, lie_eq_derivedAction, rightTranslate_derivedAction,
    ← Representation.toLieHom_apply, Lie.toLieHom_complexAd, ← LieEquiv.toLieHom_baseChange,
    LieEquiv.coe_toLieHom]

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
    have h := rightTranslate_lie (1, t) X v.val
    rw [map_one, one_apply_eq_self] at h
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
    exact (LieSubmodule.mem_map _).mpr ⟨A.atInfinity.ρ k v, U.apply_mem k hv, rfl⟩
  finite t f hf := by
    obtain ⟨v, hv, rfl⟩ := (LieSubmodule.mem_map _).mp hf
    exact (LieSubmodule.mem_map _).mpr ⟨A.joint.ρ t v, (A.joint.isStable_iff.mp hU) t hv, rfl⟩

-- Package the equivalence before specializing to nested submodules. This keeps instance
-- synthesis independent of the two different presentations of the same subspace.
private theorem exists_joint_equiv
    {𝔤 K D : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Monoid K] [Monoid D]
    {Ad : Representation ℂ K 𝔤} [Representation.IsLieAction Ad]
    {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [LieRingModule 𝔤 V₀] [LieModule ℂ 𝔤 V₀]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule 𝔤 W] [LieModule ℂ 𝔤 W]
    {M : GKModule Ad V₀} {N : GKModule Ad W}
    {B : M.CommutingAction D} {C : N.CommutingAction D} (e : V₀ ≃ₗ⁅ℂ,𝔤⁆ W)
    (hk : ∀ k v, e (M.ρ k v) = N.ρ k (e v))
    (ht : ∀ t v, e (B.ρ t v) = C.ρ t (e v)) :
    ∃ q : M.Hom N,
      B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap ∧ Function.Bijective q :=
  ⟨{ toLieModuleHom := e.toLieModuleHom, map_ρ := hk }, ⟨ht⟩, e.toLinearEquiv.bijective⟩

/-- Flattening two inclusions of Lie submodules respects the joint action. -/
theorem restrict_equiv :
    ∃ q : (A.atInfinity.submodule U).Hom (A.restrict U hU).atInfinity,
      (A.joint.submodule U hU).ρ.IsIntertwiningMap (A.restrict U hU).joint.ρ
        q.toLieModuleHom.toLinearMap ∧ Function.Bijective q := by
  let e : U.toLieSubmodule ≃ₗ⁅ℂ,L⁆ (A.restrict U hU).W :=
    U.toLieSubmodule.equivMapOfInjective A.W.injective_incl
  refine exists_joint_equiv e ?_ ?_
  · intro k v
    apply Subtype.ext
    exact congrArg (fun x : A.W ↦ x.val) (A.atInfinity.submodule_ρ_apply_coe U k v)
  · intro t v
    apply Subtype.ext
    exact congrArg (fun x : A.W ↦ x.val) (A.joint.submodule_ρ_apply_coe U hU t v)

private theorem map_mem_iSup (u : V →ₗ[ℂ] V)
    (hu : ∀ (A : StableForms I Γ K height) f, f ∈ A.W → u f ∈ A.W)
    (f : V) (hf : f ∈ ⨆ A : StableForms I Γ K height, A.W) :
    u f ∈ ⨆ A : StableForms I Γ K height, A.W := by
  refine LieSubmodule.iSup_induction _
    (motive := fun g ↦ u g ∈ ⨆ A : StableForms I Γ K height, A.W) hf ?_ ?_ ?_
  · exact fun A g hg ↦ LieSubmodule.mem_iSup_of_mem A (hu A g hg)
  · simp
  · intro g g' hg hg'
    rw [map_add]
    exact add_mem hg hg'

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
    have mem (f : V) (hf : IsAutomorphicForm Γ K height f) : f ∈ A.W :=
      show f ∈ A.W.toSubmodule from he.symm ▸ (mem_automorphicForms.mpr hf)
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
  let q : A.atInfinity.Hom (StableForms.largest I Γ K h).atInfinity :=
    ⟨LieSubmodule.inclusion (A.le_largest h), fun _ _ ↦ rfl⟩
  exact ⟨hi, ha, hA.of_injective q ⟨fun _ _ ↦ rfl⟩
    (LieSubmodule.inclusion_injective (A.le_largest h))⟩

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

/-- Polynomially equivalent nonnegative heights give the same automorphic representations. -/
theorem isAutomorphicRepresentation_iff_of_height_change {h' : G × D → ℝ}
    (h₀ : ∀ p, 0 ≤ height p) (h₀' : ∀ p, 0 ≤ h' p)
    (h₁ : HasModerateGrowth h' height) (h₂ : HasModerateGrowth height h') :
    IsAutomorphicRepresentation I Γ K height B ↔ IsAutomorphicRepresentation I Γ K h' B := by
  rw [isAutomorphicRepresentation_iff, isAutomorphicRepresentation_iff]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨{ A with forms := fun f hf ↦
      (IsAutomorphicForm.height_change h₀ h₀' h₁ h₂).mp (A.forms f hf) }, hA⟩
  · rintro ⟨A, hA⟩
    exact ⟨{ A with forms := fun f hf ↦
      (IsAutomorphicForm.height_change h₀ h₀' h₁ h₂).mpr (A.forms f hf) }, hA⟩

/-- Subquotient occurrence is exactly a quotient of some jointly stable family of forms. -/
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
    obtain ⟨q, hq, hb⟩ := A.restrict_equiv U hU
    have ht := CommutingAction.isIntertwiningMap_inverse q hq hb
    refine ⟨hi, ha, A.restrict U hU, f.comp (q.inverse hb), hf.comp_gkModuleHom ht, ?_⟩
    rw [Hom.coe_comp]
    exact hs.comp (q.inverse_bijective hb).2
  · rintro ⟨hi, ha, A, q, hq, hs⟩
    exact ⟨A, hi, ha, (CommutingAction.IsSubquotientOf.refl A.joint).of_surjective q hq hs⟩

/-- A nonzero map already suffices for an irreducible candidate. -/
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
