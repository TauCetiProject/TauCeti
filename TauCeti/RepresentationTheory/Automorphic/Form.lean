/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.RepresentationTheory.GFinite
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Automorphic forms on a product of groups

The parameters are subgroups `Γ ≤ G × D` and `K ≤ G` and a real-valued height.
In the adelic application `Γ` is the rational diagonal, `K` is a maximal compact
subgroup at infinity and the height comes from a faithful representation.

An automorphic form is a smooth function with a common open level on the finite
factor, invariant on the left under `Γ`, finite under right translation by `K`
and the enveloping centre, and of moderate growth. The last condition means
`‖f(x)‖ ≤ C · height(x)^r` for all `x` and some nonnegative real numbers `C` and `r`.
For a locally compact nonarchimedean finite factor the level can be taken
compact and open by `mem_iff_exists_isCompact_openSubgroup`.

The constant one satisfies `IsAutomorphicForm` for every height. If the height
is pointwise at least one, the forms constitute the subspace `automorphicForms`.
For two nonnegative heights `height` and `H'`, the bounds `HasModerateGrowth H' height`
and `HasModerateGrowth height H'` give the same forms.

Right translation by `y` conjugates `K` by its infinite component. The new height
`H'` can be any nonnegative height with `HasModerateGrowth H' (fun x ↦ height (x * y))`.

If every right translate of the height has moderate growth in the height, as for the height of a
representation, the forms are stable under right translation by the normalizer of `K` and by
`D`, and `D` acts smoothly (`automorphicFormsSubrepresentation`).

Moderate growth is imposed on the function itself. The growth estimates for
its derivatives are a separate analytic assertion.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*
  (1979), §§4.2 and 4.6.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct Pointwise

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "V" => (adelicSmoothFunctions I G D)
local notation "R" => rightTranslate I G D

variable {f g : adelicSmoothFunctions I G D}

variable {H' : G × D → ℝ}

/-- The translate by `y` has moderate growth in a nonnegative height `H'` if the
original height satisfies `HasModerateGrowth H' (fun x ↦ height (x * y))`. -/
theorem hasModerateGrowth_rightTranslate [Monoid G] [ContMDiffMul I ∞ G]
    {height : G × D → ℝ} (hf : HasModerateGrowth height f.val)
    (h : ∀ x, 0 ≤ H' x)
    (y : G × D) (hy : HasModerateGrowth H' (fun x ↦ height (x * y))) :
    HasModerateGrowth H' (R y f).val := by
  have e : (R y f).val = fun x ↦ f.val (x * y) := by
    funext x
    rw [rightTranslate_apply, Prod.mul_def]
  rw [e]
  exact hf.comp (φ := fun x ↦ x * y) hy h

variable [CompleteSpace E] [Group G] [LieGroup I ∞ G]

/-- Right translation by any element of `G × D` preserves finiteness under the
enveloping centre, even when `G` is disconnected. -/
theorem isCenterFinite_rightTranslate
    (hf : UniversalEnvelopingAlgebra.IsCenterFinite ℂ L f)
    (y : G × D) : UniversalEnvelopingAlgebra.IsCenterFinite ℂ L (R y f) := by
  -- The adjoint action preserves the centre as a subalgebra.
  let e := UniversalEnvelopingAlgebra.mapEquiv ℂ
    ((Lie.tangentAd (I := I) y.1).baseChange ℂ)
  refine hf.map_of_intertwining (R y) (Subalgebra.centerCongr e).surjective fun z ↦ ?_
  simp only [UniversalEnvelopingAlgebra.centralAction_apply]
  rw [rightTranslate_representation, ← UniversalEnvelopingAlgebra.mapEquiv_toAlgHom]
  exact congrArg (fun u ↦ UniversalEnvelopingAlgebra.representation ℂ L V u (R y f))
    (Subalgebra.centerCongr_apply_coe e z).symm

variable {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}

variable (Γ K height) in
/-- The automorphic form conditions on a smooth adelic function. -/
structure IsAutomorphicForm (f : V) : Prop where
  /-- Invariance under left multiplication by elements of `Γ`. -/
  left : f ∈ leftInvariant I Γ
  /-- The right translates by `K` span a finite-dimensional complex vector space. -/
  compactFinite : Representation.IsGFinite
    ((R).comp ((MonoidHom.inl G D).comp K.subtype)) f
  /-- A cofinite ideal of the enveloping centre annihilates the function. -/
  centerFinite : UniversalEnvelopingAlgebra.IsCenterFinite ℂ L f
  /-- For some real `C, r ≥ 0` and all `x`, we have `‖f(x)‖ ≤ C · height(x)^r`. -/
  growth : HasModerateGrowth height f.val

namespace IsAutomorphicForm

@[simp]
theorem zero : IsAutomorphicForm Γ K height (0 : V) :=
  ⟨(leftInvariant I Γ).zero_mem, Representation.IsGFinite.zero, .zero, HasModerateGrowth.zero⟩

/-- Two forms for the same `Γ`, `K` and height can be added when the height
is pointwise at least one. -/
theorem add (hf : IsAutomorphicForm Γ K height f) (hg : IsAutomorphicForm Γ K height g)
    (h : ∀ p, 1 ≤ height p) : IsAutomorphicForm Γ K height (f + g) :=
  ⟨(leftInvariant I Γ).add_mem hf.left hg.left, hf.compactFinite.add hg.compactFinite,
    hf.centerFinite.add hg.centerFinite, hf.growth.add hg.growth h⟩

theorem smul (hf : IsAutomorphicForm Γ K height f) (c : ℂ) :
    IsAutomorphicForm Γ K height (c • f) :=
  ⟨(leftInvariant I Γ).smul_mem c hf.left, hf.compactFinite.smul c, hf.centerFinite.smul c,
    hf.growth.const_smul c⟩

/-- If nonnegative heights satisfy `HasModerateGrowth h' height` and
`HasModerateGrowth height h'`, they give the same automorphic forms. -/
theorem height_change {h' : G × D → ℝ} (h₀ : ∀ p, 0 ≤ height p) (h₀' : ∀ p, 0 ≤ h' p)
    (h₁ : HasModerateGrowth h' height) (h₂ : HasModerateGrowth height h') :
    IsAutomorphicForm Γ K height f ↔ IsAutomorphicForm Γ K h' f := by
  have e := HasModerateGrowth.height_change (f := f.val) h₀ h₀' h₁ h₂
  exact ⟨fun hf ↦ { hf with growth := e.mp hf.growth },
    fun hf ↦ { hf with growth := e.mpr hf.growth }⟩

/-- The constant one is automorphic for every `Γ`, `K` and real-valued height. -/
@[simp]
theorem one : IsAutomorphicForm Γ K height (1 : V) := by
  refine ⟨mem_leftInvariant_iff.mpr (fun _ _ _ ↦ rfl), ?_, ?_,
    HasModerateGrowth.const (1 : ℂ)⟩
  · apply Representation.IsGFinite.of_forall_apply_mem (W := ℂ ∙ (1 : V))
    intro k
    rw [MonoidHom.comp_apply, rightTranslate_one]
    exact Submodule.mem_span_singleton_self _
  · apply UniversalEnvelopingAlgebra.IsCenterFinite.of_mem_centerEigenspace
      (χ := UniversalEnvelopingAlgebra.liftCharacter ℂ L 0)
    refine UniversalEnvelopingAlgebra.mem_centerEigenspace.mpr fun z ↦ ?_
    rw [UniversalEnvelopingAlgebra.liftCharacter_apply]
    refine LieHom.representation_apply_of_lie_eq_smul _ ?_ z.val
    intro X
    rw [lie_eq_derivedAction]
    apply adelicSmoothFunctions.ext
    intro t
    simp

/-- Translation by `y = (a, t)` takes forms for `K` and `height` to forms for `a K a⁻¹`
and a nonnegative `H'` when `HasModerateGrowth H' (fun x ↦ height (x * y))` holds. -/
theorem rightTranslate (hf : IsAutomorphicForm Γ K height f) (h : ∀ x, 0 ≤ H' x)
    (y : G × D) (hy : HasModerateGrowth H' (fun x ↦ height (x * y))) :
    IsAutomorphicForm Γ (MulAut.conj y.1 • K) H' (R y f) := by
  obtain ⟨a, t⟩ := y
  refine ⟨rightTranslate_mem_leftInvariant hf.left _, ?_,
    isCenterFinite_rightTranslate hf.centerFinite _,
    hasModerateGrowth_rightTranslate hf.growth h _ hy⟩
  let π : Representation ℂ K V := (R).comp ((MonoidHom.inl G D).comp K.subtype)
  let e := (Subgroup.equivSMul (MulAut.conj a) K).symm
  have := (Representation.isGFinite_iff (π.comp e.toMonoidHom) f).mp
    (hf.compactFinite.comp e.toMonoidHom)
  refine Representation.IsGFinite.of_apply_eq (R (a, t))
    (u := fun u ↦ (π.comp e.toMonoidHom) u f) ?_
  intro u
  simp only [π, MonoidHom.comp_apply, MonoidHom.inl_apply, Subgroup.subtype_apply,
    ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hu : (e u : G) = (MulAut.conj a)⁻¹ • (u : G) :=
    Subgroup.equivSMul_symm_apply_coe _ _ _
  rw [MulEquiv.coe_toMonoidHom, hu, MulAut.smul_def, MulAut.conj_inv_apply, ← mul_assoc,
    mul_inv_cancel_left]

/-- When `a` normalizes `K`, translation by `(a, t)` keeps `K` and changes the height
to any nonnegative `H'` with `HasModerateGrowth H' (fun x ↦ height (x * (a, t)))`.
This applies in particular to central elements at infinity. -/
theorem rightTranslate_mk_of_mem_normalizer (hf : IsAutomorphicForm Γ K height f)
    (h : ∀ x, 0 ≤ H' x) (a : G) (ha : a ∈ Subgroup.normalizer K) (t : D)
    (hy : HasModerateGrowth H' (fun x ↦ height (x * (a, t)))) :
    IsAutomorphicForm Γ K H' (R (a, t) f) := by
  have hK : MulAut.conj a • K = K := Subgroup.mem_normalizer_iff_map_conj_eq.mp ha
  simpa only [hK] using hf.rightTranslate h (a, t) hy

/-- Translation by `(k, t)` with `k ∈ K` keeps `K` and takes forms to forms for a
nonnegative height `H'` when `HasModerateGrowth H' (fun x ↦ height (x * (k, t)))` holds. -/
theorem rightTranslate_mk (hf : IsAutomorphicForm Γ K height f) (h : ∀ x, 0 ≤ H' x)
    (k : K) (t : D) (hy : HasModerateGrowth H' (fun x ↦ height (x * (k.val, t)))) :
    IsAutomorphicForm Γ K H' (R (k.val, t) f) :=
  hf.rightTranslate_mk_of_mem_normalizer h k.val (Subgroup.le_normalizer k.property) t hy

end IsAutomorphicForm

variable (I Γ K) in
/-- The space of automorphic forms as a subspace of the smooth functions.
The lower bound of one on the height permits adding bounds with different exponents. -/
def automorphicForms (h : ∀ x, 1 ≤ height x) : Submodule ℂ V where
  carrier := {f | IsAutomorphicForm Γ K height f}
  zero_mem' := IsAutomorphicForm.zero
  add_mem' hf hg := IsAutomorphicForm.add hf hg h
  smul_mem' c _ hf := IsAutomorphicForm.smul hf c

@[simp]
theorem mem_automorphicForms {h : ∀ x, 1 ≤ height x} :
    f ∈ automorphicForms I Γ K h ↔ IsAutomorphicForm Γ K height f :=
  (Iff.rfl)

/-! ### The action by right translation -/

/-- Suppose that the right translates of the height by `y` and `y⁻¹` have moderate growth in the
height. Then right translation by `y` carries the forms for `K` onto the forms for the conjugate
`y.1 K y.1⁻¹`. -/
theorem map_rightTranslate_automorphicForms {h : ∀ x, 1 ≤ height x} {y : G × D}
    (hy : HasModerateGrowth height fun x ↦ height (x * y))
    (hy' : HasModerateGrowth height fun x ↦ height (x * y⁻¹)) :
    (automorphicForms I Γ K h).map (R y) = automorphicForms I Γ (MulAut.conj y.1 • K) h := by
  have h₀ x := zero_le_one.trans (h x)
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact mem_automorphicForms.2 ((mem_automorphicForms.1 hf).rightTranslate h₀ y hy)
  · intro f hf
    refine ⟨R y⁻¹ f, mem_automorphicForms.2 ?_, (rightTranslate I G D).self_inv_apply y f⟩
    simpa only [Prod.fst_inv, map_inv, inv_smul_smul] using
      (mem_automorphicForms.1 hf).rightTranslate h₀ y⁻¹ hy'

variable (I Γ K) in
/-- **Right translation on the space of automorphic forms.** If the right translates of the
height by the normalizer of `K` in `G` and by `D` have moderate growth in the height, the space of
forms is stable under both groups. In particular `K` and the centre of `G` act. -/
def automorphicFormsSubrepresentation (h : ∀ x, 1 ≤ height x)
    (hy : ∀ y : Subgroup.normalizer (K : Set G) × D,
      HasModerateGrowth height fun x ↦ height (x * (y.1.val, y.2))) :
    Subrepresentation ((R).comp
      ((Subgroup.normalizer (K : Set G)).subtype.prodMap (MonoidHom.id D))) where
  toSubmodule := automorphicForms I Γ K h
  apply_mem_toSubmodule y _ hf := mem_automorphicForms.2 <|
    (mem_automorphicForms.1 hf).rightTranslate_mk_of_mem_normalizer
      (fun x ↦ zero_le_one.trans (h x)) y.1 y.1.property y.2 (hy _)

variable {h : ∀ x, 1 ≤ height x}
    {hy : ∀ y : Subgroup.normalizer (K : Set G) × D,
      HasModerateGrowth height fun x ↦ height (x * (y.1.val, y.2))}

@[simp]
theorem automorphicFormsSubrepresentation_toSubmodule :
    (automorphicFormsSubrepresentation I Γ K h hy).toSubmodule = automorphicForms I Γ K h :=
  (rfl)

@[simp]
theorem mem_automorphicFormsSubrepresentation :
    f ∈ automorphicFormsSubrepresentation I Γ K h hy ↔ IsAutomorphicForm Γ K height f := by
  rw [← Subrepresentation.mem_toSubmodule, automorphicFormsSubrepresentation_toSubmodule,
    mem_automorphicForms]

/-- The action of `D` on the space of automorphic forms is smooth: every form has an open level. -/
instance isSmooth_automorphicFormsSubrepresentation [SeparatelyContinuousMul D] :
    Representation.IsSmooth ((automorphicFormsSubrepresentation I Γ K h hy).toRepresentation.comp
      (MonoidHom.inr (Subgroup.normalizer (K : Set G)) D)) := by
  refine Representation.IsSmooth.of_injective (σ := finiteRightTranslate I G D)
    ⟨(automorphicFormsSubrepresentation I Γ K h hy).toSubmodule.subtype, fun t ↦
      LinearMap.ext fun v ↦ ?_⟩ (Submodule.injective_subtype _)
  simp [Subrepresentation.coe_toRepresentation_apply, ← rightTranslate_one_mk]

end TauCeti.adelicSmoothFunctions
