/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
public import TauCeti.Geometry.Symplectic.Lagrangian.CoisotropicModel.Equivariant
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal.Coprod
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Extending equivariant maps between presymplectic vector spaces

Let a group `G` act by semisimple representations `ρ₁`, `ρ₂` on finite-dimensional real vector
spaces `E₁`, `E₂` with invariant alternating forms `B₁`, `B₂`, which may be degenerate. This file
extends equivariant linear maps out of a common representation `W` to an equivariant isomorphism
`E₁ ≃ E₂` carrying `B₂` to `B₁`.

* `LinearMap.BilinForm.IsAlt.exists_equivariant_linearEquiv_extend`: two injective equivariant maps
  `ι₁ : W → E₁` and `ι₂ : W → E₂` pulling back the same form, whose images contain every vector
  orthogonal to them, and which match the kernels of the forms, differ by an equivariant isometry
  `E₁ ≃ E₂`. For nondegenerate forms this is the equivariant Witt extension from coisotropic
  subspaces
  (`TauCeti.SymplecticForm.exists_equivariant_isSymplectomorphism_extend_of_isCoisotropic`).
* `LinearMap.BilinForm.IsAlt.exists_equivariant_linearEquiv_apply_eq`: the images need not contain
  their orthogonals, provided the missing directions are matched as well. Let `fᵢ : W → Eᵢ` be
  equivariant maps with the same kernel, pulling back the same form and matching the null vectors.
  Let `V` be a representation with a nondegenerate form, and let `jᵢ : V → Eᵢ` be equivariant linear
  isometries with values orthogonal to the image of `fᵢ`, such that the images of `fᵢ` and `jᵢ`
  together contain every vector orthogonal to the image of `fᵢ`. Then some equivariant isometry
  `E₁ ≃ E₂` carries `f₁` to `f₂` and `j₁` to `j₂`.

The second statement compares the tangent spaces at two points of manifolds with invariant closed
two-forms: there `W` is the Lie algebra of the acting group, `fᵢ` is the orbit map, and `V` is a
model of the symplectic slice.

## Proof

The space `E` with the form `B` is the zero section `E × 0` of its coisotropic model `E × (ker B)*`
(`LinearMap.BilinForm.IsAlt.coisotropicModel`), a symplectic vector space in which `E × 0` is the
orthogonal of `ker B × 0`. The equivariant Witt extension from coisotropic subspaces gives an
equivariant symplectomorphism of the two models extending `ι₁ w ↦ ι₂ w`. It matches the kernels of
the forms, so it matches their orthogonals, the zero sections, and restricts to `E₁ ≃ E₂`.

## References

* M. J. Gotay, *On coisotropic imbeddings of presymplectic manifolds*, Proceedings of the
  American Mathematical Society 84 (1982), 111–114.
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 7.1.
-/

public section

open Module TauCeti TauCeti.Representation TauCeti.SymplecticForm

namespace LinearMap.BilinForm.IsAlt

variable {G W E₁ E₂ : Type*} [Group G] [AddCommGroup W] [Module ℝ W] [AddCommGroup E₁]
  [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] {B₁ : LinearMap.BilinForm ℝ E₁}
  {B₂ : LinearMap.BilinForm ℝ E₂}

/-- The null vectors of an invariant form on a semisimple representation form a semisimple
representation. -/
private theorem isSemisimpleRepresentation_kerRepresentation {ρ₁ : Representation ℝ G E₁}
    [ρ₁.IsSemisimpleRepresentation] (hρ₁ : IsInvariantForm ρ₁ B₁) :
    hρ₁.kerRepresentation.IsSemisimpleRepresentation :=
  ((LinearMap.ker B₁).subtype.intertwiningMap_of_isIntertwiningMap hρ₁.kerRepresentation ρ₁
    fun g k ↦ by simp).isSemisimpleRepresentation_of_injective Subtype.val_injective

/-- **The equivariant Witt extension for degenerate alternating forms.** Let a group `G` act on
finite-dimensional spaces `E₁` and `E₂` by semisimple representations preserving alternating forms
`B₁` and `B₂`, and on `W` by a representation `σ`. Let `ι₁ : W → E₁` and `ι₂ : W → E₂` be injective
`G`-equivariant linear maps pulling back the same form, `B₂(ι₂ w, ι₂ w') = B₁(ι₁ w, ι₁ w')`, such
that `ι₁ w` is a null vector of `B₁` exactly when `ι₂ w` is one of `B₂`, and suppose that each image
contains every vector orthogonal to it. Then some `G`-equivariant linear isomorphism `e : E₁ ≃ E₂`
carries `B₂` to `B₁` and satisfies `e ∘ ι₁ = ι₂`. -/
theorem exists_equivariant_linearEquiv_extend [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hB₁ : B₁.IsAlt) (hB₂ : B₂.IsAlt) {ρ₁ : Representation ℝ G E₁} {ρ₂ : Representation ℝ G E₂}
    [ρ₁.IsSemisimpleRepresentation] [ρ₂.IsSemisimpleRepresentation]
    (hρ₁ : IsInvariantForm ρ₁ B₁) (hρ₂ : IsInvariantForm ρ₂ B₂) {σ : Representation ℝ G W}
    {ι₁ : W →ₗ[ℝ] E₁} {ι₂ : W →ₗ[ℝ] E₂} (hι₁ : Function.Injective ι₁)
    (hι₂ : Function.Injective ι₂) (hB : ∀ w w', B₂ (ι₂ w) (ι₂ w') = B₁ (ι₁ w) (ι₁ w'))
    (hker : ∀ w, B₁ (ι₁ w) = 0 ↔ B₂ (ι₂ w) = 0)
    (hC₁ : B₁.orthogonal (LinearMap.range ι₁) ≤ LinearMap.range ι₁)
    (hC₂ : B₂.orthogonal (LinearMap.range ι₂) ≤ LinearMap.range ι₂)
    (hισ₁ : ∀ g w, ι₁ (σ g w) = ρ₁ g (ι₁ w)) (hισ₂ : ∀ g w, ι₂ (σ g w) = ρ₂ g (ι₂ w)) :
    ∃ e : E₁ ≃ₗ[ℝ] E₂, (∀ v w, B₂ (e v) (e w) = B₁ v w) ∧ (∀ w, e (ι₁ w) = ι₂ w) ∧
      ∀ g v, e (ρ₁ g v) = ρ₂ g (e v) := by
  -- Embed both spaces as the zero sections of their coisotropic models.
  have hproj₁ := hρ₁.kerSubrepresentation.exists_equivariant_projection
  have hproj₂ := hρ₂.kerSubrepresentation.exists_equivariant_projection
  rw [hρ₁.toSubmodule_kerSubrepresentation] at hproj₁
  rw [hρ₂.toSubmodule_kerSubrepresentation] at hproj₂
  obtain ⟨P₁, hP₁, hPρ₁⟩ := hproj₁
  obtain ⟨P₂, hP₂, hPρ₂⟩ := hproj₂
  have := isSemisimpleRepresentation_kerRepresentation hρ₁
  have := isSemisimpleRepresentation_kerRepresentation hρ₂
  obtain ⟨e, he, heι, heρ⟩ := exists_equivariant_isSymplectomorphism_extend_of_isCoisotropic
    (hB₁.isInvariantForm_coisotropicModel hP₁ hρ₁ hPρ₁)
    (hB₂.isInvariantForm_coisotropicModel hP₂ hρ₂ hPρ₂) (σ := σ)
    (ι₁ := LinearMap.inl ℝ E₁ _ ∘ₗ ι₁) (ι₂ := LinearMap.inl ℝ E₂ _ ∘ₗ ι₂)
    (LinearMap.inl_injective.comp hι₁) (LinearMap.inl_injective.comp hι₂)
    (fun w w' ↦ by simpa using hB w w') (by
      rw [LinearMap.range_comp]
      exact hB₁.isCoisotropic_map_inl_coisotropicModel hP₁ hC₁)
    (by
      rw [LinearMap.range_comp]
      exact hB₂.isCoisotropic_map_inl_coisotropicModel hP₂ hC₂)
    (fun g w ↦ by simp [hισ₁]) (fun g w ↦ by simp [hισ₂])
  -- The images contain the kernels of the forms, so the extension matches these kernels.
  have hk₁ (k) (hk : k ∈ LinearMap.ker B₁) : k ∈ LinearMap.range ι₁ :=
    hC₁ (mem_orthogonal_iff.2 fun v _ ↦ hB₁.isRefl.apply_eq_zero_of_mem_ker v hk)
  have hk₂ (k) (hk : k ∈ LinearMap.ker B₂) : k ∈ LinearMap.range ι₂ :=
    hC₂ (mem_orthogonal_iff.2 fun v _ ↦ hB₂.isRefl.apply_eq_zero_of_mem_ker v hk)
  -- The extension preserves the zero sections.
  have h₁ (v : E₁) : e (v, 0) = ((e (v, 0)).1, 0) := Prod.ext rfl
    (hB₁.snd_apply_inl_eq_zero_of_isSymplectomorphism hP₁ hB₂ hP₂ he (fun k hk ↦ by
      obtain ⟨w, rfl⟩ := hk₂ k hk
      exact ⟨ι₁ w, (hker w).2 hk, heι w⟩) v)
  have h₂ (v : E₂) : e.symm (v, 0) = ((e.symm (v, 0)).1, 0) := Prod.ext rfl
    (hB₂.snd_apply_inl_eq_zero_of_isSymplectomorphism hP₂ hB₁ hP₁ he.symm (fun k hk ↦ by
      obtain ⟨w, rfl⟩ := hk₁ k hk
      exact ⟨ι₂ w, (hker w).1 hk, (LinearEquiv.symm_apply_eq e).2 (heι w).symm⟩) v)
  refine ⟨.ofLinearMap (LinearMap.fst ℝ _ _ ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl ℝ _ _)
    (LinearMap.fst ℝ _ _ ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _)
    (LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun v ↦ ?_), fun v w ↦ ?_, fun w ↦ ?_,
    fun g v ↦ ?_⟩
  · simp [← h₂]
  · simp [← h₁]
  · have h := he.apply (v, 0) (w, 0)
    rw [h₁ v, h₁ w] at h
    simpa using h
  · exact congrArg Prod.fst (heι w)
  · have h := heρ g (v, 0)
    rw [h₁ v] at h
    simpa using congrArg Prod.fst h

/-- **Presymplectic spaces with the same orbit map and slice are isomorphic.** Let a group `G` act
on finite-dimensional spaces `E₁` and `E₂` by semisimple representations preserving alternating
forms `B₁` and `B₂`. Let `f₁ : W → E₁` and `f₂ : W → E₂` be `G`-equivariant linear maps with the
same kernel, pulling back the same form, such that `f₁ w` is a null vector of `B₁` exactly when
`f₂ w` is one of `B₂`. Let `V` be a representation of `G` with a nondegenerate form `η`, and let
`j₁ : V → E₁` and `j₂ : V → E₂` be `G`-equivariant linear maps pulling `B₁` and `B₂` back to `η`,
with values orthogonal to the image of `fᵢ`, such that every vector orthogonal to the image of `fᵢ`
is the sum of a vector of this image and a vector `jᵢ v`. Then some `G`-equivariant linear
isomorphism `e : E₁ ≃ E₂` carries `B₂` to `B₁` and satisfies `e ∘ f₁ = f₂` and `e ∘ j₁ = j₂`. -/
theorem exists_equivariant_linearEquiv_apply_eq [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hB₁ : B₁.IsAlt) (hB₂ : B₂.IsAlt) {ρ₁ : Representation ℝ G E₁} {ρ₂ : Representation ℝ G E₂}
    [ρ₁.IsSemisimpleRepresentation] [ρ₂.IsSemisimpleRepresentation]
    (hρ₁ : IsInvariantForm ρ₁ B₁) (hρ₂ : IsInvariantForm ρ₂ B₂) {σ : Representation ℝ G W}
    {f₁ : W →ₗ[ℝ] E₁} {f₂ : W →ₗ[ℝ] E₂} (hfσ₁ : ∀ g w, f₁ (σ g w) = ρ₁ g (f₁ w))
    (hfσ₂ : ∀ g w, f₂ (σ g w) = ρ₂ g (f₂ w)) (hf : LinearMap.ker f₁ = LinearMap.ker f₂)
    (hfB : ∀ w w', B₂ (f₂ w) (f₂ w') = B₁ (f₁ w) (f₁ w'))
    (hker : ∀ w, B₁ (f₁ w) = 0 ↔ B₂ (f₂ w) = 0)
    {V : Type*} [AddCommGroup V] [Module ℝ V] {τ : Representation ℝ G V}
    {η : LinearMap.BilinForm ℝ V} (hη : η.SeparatingLeft) {j₁ : V →ₗ[ℝ] E₁} {j₂ : V →ₗ[ℝ] E₂}
    (hjτ₁ : ∀ g v, j₁ (τ g v) = ρ₁ g (j₁ v)) (hjτ₂ : ∀ g v, j₂ (τ g v) = ρ₂ g (j₂ v))
    (hjη₁ : ∀ v v', B₁ (j₁ v) (j₁ v') = η v v') (hjη₂ : ∀ v v', B₂ (j₂ v) (j₂ v') = η v v')
    (hfj₁ : ∀ w v, B₁ (f₁ w) (j₁ v) = 0) (hfj₂ : ∀ w v, B₂ (f₂ w) (j₂ v) = 0)
    (hC₁ : B₁.orthogonal (LinearMap.range f₁) ≤ LinearMap.range f₁ ⊔ LinearMap.range j₁)
    (hC₂ : B₂.orthogonal (LinearMap.range f₂) ≤ LinearMap.range f₂ ⊔ LinearMap.range j₂) :
    ∃ e : E₁ ≃ₗ[ℝ] E₂, (∀ v w, B₂ (e v) (e w) = B₁ v w) ∧ (∀ w, e (f₁ w) = f₂ w) ∧
      (∀ v, e (j₁ v) = j₂ v) ∧ ∀ g v, e (ρ₁ g v) = ρ₂ g (e v) := by
  let S : Subrepresentation σ := (f₁.intertwiningMap_of_isIntertwiningMap σ ρ₁ hfσ₁).ker
  -- The maps induced by `f₁` and `f₂` on the quotient by their common kernel are injective.
  let F₁ := S.toSubmodule.liftQ f₁ le_rfl
  let F₂ := S.toSubmodule.liftQ f₂ hf.le
  have hF₁w (w : W) : F₁ (Submodule.Quotient.mk w) = f₁ w := Submodule.liftQ_apply _ _ w
  have hF₂w (w : W) : F₂ (Submodule.Quotient.mk w) = f₂ w := Submodule.liftQ_apply _ _ w
  have hF₁ : LinearMap.range F₁ = LinearMap.range f₁ := Submodule.range_liftQ _ _ _
  have hF₂ : LinearMap.range F₂ = LinearMap.range f₂ := Submodule.range_liftQ _ _ _
  have hι₁ : Function.Injective (F₁.coprod j₁) := injective_coprod_of_separatingLeft hη hjη₁
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl))
    (Submodule.Quotient.mk_surjective _ |>.forall.2 fun w ↦ by simpa [hF₁w] using hfj₁ w)
  have hι₂ : Function.Injective (F₂.coprod j₂) := injective_coprod_of_separatingLeft hη hjη₂
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ hf))
    (Submodule.Quotient.mk_surjective _ |>.forall.2 fun w ↦ by simpa [hF₂w] using hfj₂ w)
  have hjf₁ (v : V) (w : W) : B₁ (j₁ v) (f₁ w) = 0 := hB₁.isRefl.eq_zero (hfj₁ w v)
  have hjf₂ (v : V) (w : W) : B₂ (j₂ v) (f₂ w) = 0 := hB₂.isRefl.eq_zero (hfj₂ w v)
  obtain ⟨e, he, heι, heρ⟩ := hB₁.exists_equivariant_linearEquiv_extend hB₂ hρ₁ hρ₂
    (σ := S.quotient.prod τ) hι₁ hι₂
    (by
      rintro ⟨x, v⟩ ⟨x', v'⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨w', rfl⟩ := Submodule.Quotient.mk_surjective _ x'
      simp [hF₁w, hF₂w, hfB, hfj₁, hfj₂, hjf₁, hjf₂, hjη₁, hjη₂])
    (by
      rintro ⟨x, v⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simpa [hF₁w, hF₂w] using (apply_add_eq_zero_iff_of_separatingLeft hη hjη₁ (hfj₁ w)).trans
        ((and_congr_right fun _ ↦ hker w).trans
          (apply_add_eq_zero_iff_of_separatingLeft hη hjη₂ (hfj₂ w)).symm))
    (by
      rw [LinearMap.range_coprod, hF₁]
      exact (B₁.orthogonal_le le_sup_left).trans hC₁)
    (by
      rw [LinearMap.range_coprod, hF₂]
      exact (B₂.orthogonal_le le_sup_left).trans hC₂)
    (by
      rintro g ⟨x, v⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp [hF₁w, hfσ₁, hjτ₁])
    (by
      rintro g ⟨x, v⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp [hF₂w, hfσ₂, hjτ₂])
  exact ⟨e, he, fun w ↦ by simpa [hF₁w, hF₂w] using heι (Submodule.Quotient.mk w, 0),
    fun v ↦ by simpa using heι (0, v), heρ⟩

end LinearMap.BilinForm.IsAlt
