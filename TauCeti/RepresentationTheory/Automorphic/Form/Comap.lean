/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.RepresentationTheory.Automorphic.Comap
public import TauCeti.RepresentationTheory.Automorphic.Form
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Geometry.Lie.Functor

/-!
# Automorphic forms and a change of groups

Let `φ : P → G` be a smooth homomorphism of Lie groups whose differential at the identity is
bijective, and let `ψ : D' → D` be a continuous homomorphism of the finite variables. Pulling back
along `φ × ψ` preserves each of the conditions that define an automorphic form: left invariance,
finiteness under the compact subgroup, finiteness under the centre of the enveloping algebra and
moderate growth.

If `φ` and `ψ` are isomorphisms of topological groups, then the pullback is an isomorphism of the
algebras of smooth functions of finite level, and a function on `G × D` is an automorphic form
exactly when its pullback is one, for the corresponding subgroups and height. By automatic
smoothness nothing more than continuity is asked of `φ`. So the space of automorphic forms does not
depend on the coordinates in which the group of adelic points is written.

## Main definitions

* `TauCeti.adelicSmoothFunctions.comapEquiv`: the pullback along isomorphisms of topological groups,
  as an isomorphism of algebras.

## Main results

* `TauCeti.adelicSmoothFunctions.isGFinite_comap`: the pullback of a `K`-finite function is finite
  under every subgroup that `φ` maps into `K`.
* `TauCeti.adelicSmoothFunctions.isCenterFinite_comap`: the pullback of a function finite under the
  enveloping centre is finite under the enveloping centre.
* `TauCeti.adelicSmoothFunctions.IsAutomorphicForm.comap`: the pullback of an automorphic form is an
  automorphic form.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_comapEquiv_iff`: the equivalence for isomorphisms
  of topological groups.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [Group P] [LieGroup I' ∞ P]
  {D' : Type*} [Group D'] [TopologicalSpace D']

section Homomorphism

variable (φ : ContMDiffMonoidMorphism I' I ∞ P G) (ψ : D' →ₜ* D) {f : adelicSmoothFunctions I G D}

/-- The pullback of a function finite under right translation by `K` is finite under right
translation by every subgroup that `φ` maps into `K`. -/
theorem isGFinite_comap [ContinuousConstSMul (ConjAct D) D]
    [ContinuousConstSMul (ConjAct D') D'] {K : Subgroup G} {K' : Subgroup P}
    (hK : ∀ k ∈ K', φ k ∈ K)
    (hf : Representation.IsGFinite
      ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp K.subtype)) f) :
    Representation.IsGFinite
      ((rightTranslate I' P D').comp ((MonoidHom.inl P D').comp K'.subtype)) (comap φ ψ f) := by
  let p : K' →* K := (φ.toMonoidHom.comp K'.subtype).codRestrict K fun k ↦ hK k k.property
  have := (Representation.isGFinite_iff _ f).1 (hf.comp p)
  refine Representation.IsGFinite.of_apply_eq (comap φ ψ).toLinearMap
    (u := fun k ↦ (((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp K.subtype)).comp p) k f) fun k ↦ ?_
  have h := comap_rightTranslate φ ψ (k.val, 1) f
  rw [map_one] at h
  exact h.symm

/-- **Pullback along a homomorphism with bijective differential preserves finiteness under the
centre of the enveloping algebra.** -/
theorem isCenterFinite_comap [CompleteSpace E] [CompleteSpace E']
    (hφ : Function.Bijective (φ.toMonoidHom.groupLieAlgebraMap I' I))
    (hf : UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) :
    UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I' P) (comap φ ψ f) := by
  let e : GroupLieAlgebra I' P ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G :=
    LieEquiv.ofBijective φ.groupLieAlgebraLieHom (by simpa using hφ)
  have he : (e : GroupLieAlgebra I' P →ₗ[ℝ] GroupLieAlgebra I G) =
      (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap := φ.toLinearMap_groupLieAlgebraLieHom
  refine hf.map_of_map_lie (e.baseChange ℂ).symm (comap φ ψ).toLinearMap fun x v ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ y, e.baseChange ℂ y = x := ⟨_, (e.baseChange ℂ).apply_symm_apply x⟩
  rw [LieEquiv.symm_apply_apply, LieEquiv.baseChange_apply, he]
  exact comap_lie φ ψ y v

/-- **The pullback of an automorphic form is an automorphic form.** Let `φ : P → G` be a smooth
homomorphism with bijective differential and `ψ : D' → D` a continuous homomorphism. If `φ × ψ` maps
`Γ'` into `Γ` and `φ` maps `K'` into `K`, then the pullback of an automorphic form for `Γ`, `K` and
`height` is an automorphic form for `Γ'`, `K'` and every nonnegative height in which the pullback of
`height` has moderate growth. -/
theorem IsAutomorphicForm.comap [CompleteSpace E] [CompleteSpace E']
    [ContinuousConstSMul (ConjAct D) D] [ContinuousConstSMul (ConjAct D') D']
    {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}
    {Γ' : Subgroup (P × D')} {K' : Subgroup P} {height' : P × D' → ℝ}
    (hf : IsAutomorphicForm Γ K height f)
    (hφ : Function.Bijective (φ.toMonoidHom.groupLieAlgebraMap I' I))
    (hΓ : ∀ γ ∈ Γ', (φ γ.1, ψ γ.2) ∈ Γ) (hK : ∀ k ∈ K', φ k ∈ K) (h₀ : ∀ x, 0 ≤ height' x)
    (hh : HasModerateGrowth height' fun x ↦ height (φ x.1, ψ x.2)) :
    IsAutomorphicForm Γ' K' height' (comap φ ψ f) where
  left := mem_leftInvariant_iff.2 fun γ hγ ↦
    mem_leftInvariant_iff.1 (comap_mem_leftInvariant φ ψ hf.left) γ (hΓ γ hγ)
  compactFinite := isGFinite_comap φ ψ hK hf.compactFinite
  centerFinite := isCenterFinite_comap φ ψ hφ hf.centerFinite
  growth := by
    have h : (adelicSmoothFunctions.comap φ ψ f).val = f.val ∘ Prod.map φ ψ :=
      funext fun x ↦ comap_apply φ ψ f x
    rw [h]
    exact hf.growth.comp hh h₀

end Homomorphism

section Equivalence

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (e : P ≃ₜ* G) (ψ : D' ≃ₜ* D)

variable (I I') in
/-- **The pullback along isomorphisms of topological groups** `P ≃ G` and `D' ≃ D`, as an
isomorphism of the algebras of smooth functions of finite level. The Lie group structures of `P` and
`G` play no role beyond their topologies, by automatic smoothness. -/
def comapEquiv : adelicSmoothFunctions I G D ≃ₐ[ℂ] adelicSmoothFunctions I' P D' :=
  AlgEquiv.ofAlgHom
    (comap ((ContinuousMonoidHom.ofClass e).toContMDiffMonoidMorphism I' I)
      (ContinuousMonoidHom.ofClass ψ))
    (comap ((ContinuousMonoidHom.ofClass e.symm).toContMDiffMonoidMorphism I I')
      (ContinuousMonoidHom.ofClass ψ.symm))
    (AlgHom.ext fun f ↦ Subtype.ext (funext fun x ↦ by simp))
    (AlgHom.ext fun f ↦ Subtype.ext (funext fun x ↦ by simp))

@[simp]
theorem comapEquiv_apply (f : adelicSmoothFunctions I G D) (x : P × D') :
    (comapEquiv I I' e ψ f).val x = f.val (e x.1, ψ x.2) := by
  simp [comapEquiv]

@[simp]
theorem comapEquiv_symm :
    (comapEquiv I I' e ψ).symm = comapEquiv I' I e.symm ψ.symm :=
  (rfl)

theorem comapEquiv_symm_apply (f : adelicSmoothFunctions I' P D') (x : G × D) :
    ((comapEquiv I I' e ψ).symm f).val x = f.val (e.symm x.1, ψ.symm x.2) := by
  simp

variable [ContinuousConstSMul (ConjAct D) D] [ContinuousConstSMul (ConjAct D') D']
  {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}
  {Γ' : Subgroup (P × D')} {K' : Subgroup P} {height' : P × D' → ℝ}
  {e ψ} {f : adelicSmoothFunctions I G D}

private theorem IsAutomorphicForm.comapEquiv (hf : IsAutomorphicForm Γ K height f)
    (hΓ : ∀ γ ∈ Γ', (e γ.1, ψ γ.2) ∈ Γ) (hK : ∀ k ∈ K', e k ∈ K) (h₀ : ∀ x, 0 ≤ height x)
    (hh : ∀ x, height (e x.1, ψ x.2) = height' x) :
    IsAutomorphicForm Γ' K' height' (comapEquiv I I' e ψ f) := by
  have hd : Function.Bijective (((ContinuousMonoidHom.ofClass e).toContMDiffMonoidMorphism
      I' I).toMonoidHom.groupLieAlgebraMap I' I) := by
    let φ := (ContinuousMonoidHom.ofClass e).toContMDiffMonoidMorphism I' I
    have hφ : ⇑φ = e.toDiffeomorph I' I := by
      rw [ContinuousMulEquiv.coe_toDiffeomorph, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
      rfl
    have hloc : IsLocalDiffeomorphAt I' I ∞ φ 1 :=
      hφ ▸ (e.toDiffeomorph I' I).isLocalDiffeomorph 1
    rw [← MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt φ.toMonoidHom hloc (by simp)]
    exact (φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hloc (by simp)).bijective
  have h₀' x : 0 ≤ height' x := hh x ▸ h₀ _
  exact hf.comap _ _ hd (by simpa using hΓ) (by simpa using hK) h₀'
    (by simpa [hh] using HasModerateGrowth.height h₀')

/-- **Automorphic forms do not depend on the coordinates of the group.** Let `e : P ≃ G` and
`ψ : D' ≃ D` be isomorphisms of topological groups under which `Γ'`, `K'` and `height'` correspond
to `Γ`, `K` and the nonnegative function `height`. A smooth function of finite level on `G × D` is
an automorphic form exactly when its pullback to `P × D'` is one. -/
theorem isAutomorphicForm_comapEquiv_iff
    (hΓ : ∀ γ, γ ∈ Γ' ↔ (e γ.1, ψ γ.2) ∈ Γ) (hK : ∀ k, k ∈ K' ↔ e k ∈ K)
    (h₀ : ∀ x, 0 ≤ height x) (hh : ∀ x, height (e x.1, ψ x.2) = height' x) :
    IsAutomorphicForm Γ' K' height' (comapEquiv I I' e ψ f) ↔ IsAutomorphicForm Γ K height f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comapEquiv (fun γ ↦ (hΓ γ).1) (fun k ↦ (hK k).1) h₀ hh⟩
  have h := hf.comapEquiv (I' := I) (e := e.symm) (ψ := ψ.symm) (Γ' := Γ) (K' := K)
    (height' := height) (fun γ hγ ↦ (hΓ _).2 (by simpa using hγ))
    (fun k hk ↦ (hK _).2 (by simpa using hk)) (fun x ↦ hh x ▸ h₀ _) fun x ↦ by simp [← hh]
  rwa [← comapEquiv_symm, AlgEquiv.symm_apply_apply] at h

end Equivalence

end TauCeti.adelicSmoothFunctions
