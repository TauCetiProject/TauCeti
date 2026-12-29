/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Basic
public import TauCeti.RingTheory.Grassmannian.Dual
import TauCeti.AlgebraicGeometry.Grassmannian.Points
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Duality of transition schemes

Let `M` be a finite free module of constant rank `d` over a commutative ring `R`, with a perfect
bilinear form `B`. A point of the transition scheme
`TauCeti.AlgebraicGeometry.transitionScheme R M q s t α` over an `R`-algebra `A` is a family of
submodules `N i ⊆ A ⊗[R] M` with finite projective quotients of ranks `q i`, such that
`α a (N (s a)) ⊆ N (t a)` for every transition `a`. Taking orthogonals for the base change of `B`
turns such a family into a family of submodules of the complementary ranks
(`Module.Grassmannian.orthogonal`), and reverses every transition: if `α' b` is the adjoint of `α a`
for `B`, then `α a (N (s a)) ⊆ N (t a)` implies `α' b (N (t a)^⊥) ⊆ N (s a)^⊥`.

This file turns this into a morphism of transition schemes
(`TauCeti.AlgebraicGeometry.transitionSchemeDualHom`), for any reindexing of the family and of the
transitions. When both reindexings are bijections, the morphism attached to the flipped form goes
back, and the two are inverse isomorphisms
(`TauCeti.AlgebraicGeometry.transitionSchemeDualIso`), because the orthogonal of the orthogonal of
a point is the point itself.

For the incidence scheme of a periodic lattice chain `(Λ_i)` this is the duality of local models:
the orthogonals of the summands `F_i ⊆ Λ_i` for the perfect pairings of `Λ_i` with the dual
lattices `Λ_i^∨` form a point of the incidence scheme of the dual chain `(Λ_i^∨)`, with
complementary ranks.

## Main definitions

* `TauCeti.AlgebraicGeometry.transitionSchemeDualHom`: the morphism of transition schemes taking
  orthogonals.
* `TauCeti.AlgebraicGeometry.transitionSchemeDualIso`: the isomorphism of transition schemes taking
  orthogonals, for bijective reindexings.

## Main results

* `TauCeti.AlgebraicGeometry.mem_transitionSchemeHomEquiv_comp_transitionSchemeDualHom`: on
  affine points, `transitionSchemeDualHom` takes orthogonals.
* `TauCeti.AlgebraicGeometry.transitionSchemeDualHom_comp_transitionSchemeDualHom`: the morphism
  attached to the flipped form and the inverse reindexing is a left inverse.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27 and §3.29, for the duality of lattice-chain models.
* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] {d : ℕ} {n n' : ℕ} {q : Fin n → ℕ} {l : Fin n' → ℕ} {ι ι' : Type*}
  {s t : ι → Fin n} {α : ι → Module.End R M} {s' t' : ι' → Fin n'} {α' : ι' → Module.End R M}

section Hom

variable (B : LinearMap.BilinForm R M) [B.IsPerfPair]
  (hM : ∀ p, Module.rankAtStalk (R := R) M p = d) (e : Fin n' → Fin n)
  (hql : ∀ j, q (e j) + l j = d) (σ : ι' → ι) (hs : ∀ b, e (s' b) = t (σ b))
  (ht : ∀ b, e (t' b) = s (σ b)) (hα : ∀ b, LinearMap.IsAdjointPair B B (α (σ b)) (α' b))

include hs ht hα

/-- The orthogonals of a compatible family, reindexed by `e`, form a compatible family for the
adjoint transitions. -/
private noncomputable def dualFamily {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : ∀ i, G(q i, A ⊗[R] M; A) //
      ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule}) :
    {N' : ∀ j, G(l j, A ⊗[R] M; A) //
      ∀ b, (N' (s' b)).toSubmodule.map ((α' b).baseChange A) ≤ (N' (t' b)).toSubmodule} :=
  ⟨fun j ↦ (N.val (e j)).orthogonal
      (fun p ↦ (Module.rankAtStalk_baseChange p).trans ((hM _).trans (hql j).symm))
      (B.baseChange A), by
    rintro b _ ⟨y, hy, rfl⟩
    simp only [SetLike.mem_coe, mem_toSubmodule_orthogonal] at hy ⊢
    rw [ht b]
    intro x hx
    -- `α' b` is the adjoint of `α (σ b)`, which maps `N (s (σ b))` into `N (t (σ b))`
    rw [← (hα b).baseChange (A := A) x y]
    exact hy _ (by rw [hs b]; exact N.property (σ b) (Submodule.mem_map_of_mem hx))⟩

private theorem mem_dualFamily {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : ∀ i, G(q i, A ⊗[R] M; A) //
      ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule})
    (j : Fin n') (y : A ⊗[R] M) :
    y ∈ ((dualFamily B hM e hql σ hs ht hα N).val j).toSubmodule ↔
      ∀ x ∈ (N.val (e j)).toSubmodule, B.baseChange A x y = 0 :=
  mem_toSubmodule_orthogonal _ _ _

/-- The affine point of the target classifying the orthogonals of the point `g`. -/
private noncomputable def dualPoint (A : Type u) [CommRing A] [Algebra R A]
    (g : Spec (.of A) ⟶ (transitionScheme R M q s t α).left)
    (hg : g ≫ (transitionScheme R M q s t α).hom = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    Spec (.of A) ⟶ (transitionScheme R M l s' t' α').left :=
  (transitionSchemeHomEquiv.symm
    (dualFamily B hM e hql σ hs ht hα (transitionSchemeHomEquiv (Over.homMk g hg)))).left

private theorem dualPoint_comp (A A' : Type u) [CommRing A] [Algebra R A] [CommRing A']
    [Algebra R A'] (f : A →ₐ[R] A') (g : Spec (.of A) ⟶ (transitionScheme R M q s t α).left)
    hg hg' :
    dualPoint B hM e hql σ hs ht hα A' (Spec.map (CommRingCat.ofHom (f : A →+* A')) ≫ g) hg' =
      Spec.map (CommRingCat.ofHom (f : A →+* A')) ≫ dualPoint B hM e hql σ hs ht hα A g hg := by
  refine transitionScheme_hom_ext ?_ fun j ↦ ?_
  · simp only [dualPoint, Category.assoc, Over.w, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
  · simp only [dualPoint, Category.assoc, transitionSchemeHomEquiv_symm_apply_π, ← toSchemeHom_map]
    congr 1
    -- the orthogonal of the base change of a point is the base change of its orthogonal
    simp only [dualFamily]
    rw [transitionSchemeHomEquiv_apply_of_comp f (Over.homMk g hg)
      (Over.homMk (Spec.map (CommRingCat.ofHom (f : A →+* A')) ≫ g) hg') rfl]
    exact orthogonal_map B _ _ f _

/-- **The duality morphism of transition schemes.** Let `B` be a perfect bilinear form on the
finite free module `M` of constant rank `d`, and suppose that the reindexings `e` of the family and
`σ` of the transitions satisfy `e (s' b) = t (σ b)` and `e (t' b) = s (σ b)`, that `α' b` is the
adjoint of `α (σ b)` for `B`, and that `q (e j) + l j = d`. The morphism sends a compatible family
`(N i)ᵢ` for the transitions `α` to the family `(N (e j)^⊥)ⱼ` of orthogonals for the base change of
`B`, which is compatible for the transitions `α'`
(`TauCeti.AlgebraicGeometry.mem_transitionSchemeHomEquiv_comp_transitionSchemeDualHom`). -/
noncomputable def transitionSchemeDualHom :
    transitionScheme R M q s t α ⟶ transitionScheme R M l s' t' α' :=
  Over.homMk (Scheme.homOfAffinePointsOver (transitionScheme R M q s t α).hom
    (dualPoint B hM e hql σ hs ht hα) (dualPoint_comp B hM e hql σ hs ht hα)) <|
      Scheme.hom_ext_of_forall_spec_over (transitionScheme R M q s t α).hom fun A _ _ g hg ↦ by
        rw [Scheme.comp_homOfAffinePointsOver_assoc _ _ _ _ hg, hg, dualPoint, Over.w]
        rfl

/-- The duality morphism, after an affine point `g` over `A`, is the affine point classifying the
orthogonals of the family classified by `g`. -/
private theorem comp_transitionSchemeDualHom {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α) :
    g ≫ transitionSchemeDualHom B hM e hql σ hs ht hα =
      transitionSchemeHomEquiv.symm
        (dualFamily B hM e hql σ hs ht hα (transitionSchemeHomEquiv g)) :=
  Over.OverMorphism.ext <| (Scheme.comp_homOfAffinePointsOver _ _ _ _ (Over.w g)).trans <| by
    rw [dualPoint, Over.homMk_eta]

/-- **The duality morphism on points.** A vector `y` lies in the `j`th member of the family
classified by `g ≫ transitionSchemeDualHom` exactly when it is orthogonal, for the base change of
`B`, to the `e j`th member of the family classified by `g`. -/
@[simp]
theorem mem_transitionSchemeHomEquiv_comp_transitionSchemeDualHom {A : Type u} [CommRing A]
    [Algebra R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α)
    (j : Fin n') (y : A ⊗[R] M) :
    y ∈ ((transitionSchemeHomEquiv (g ≫ transitionSchemeDualHom B hM e hql σ hs ht hα)).val
        j).toSubmodule ↔
      ∀ x ∈ ((transitionSchemeHomEquiv g).val (e j)).toSubmodule, B.baseChange A x y = 0 := by
  rw [comp_transitionSchemeDualHom, Equiv.apply_symm_apply, mem_dualFamily]

end Hom

section Iso

variable {B₁ B₂ : LinearMap.BilinForm R M} [B₁.IsPerfPair] [B₂.IsPerfPair]
  {hM : ∀ p, Module.rankAtStalk (R := R) M p = d} {e : Fin n' → Fin n}
  {hql : ∀ j, q (e j) + l j = d} {σ : ι' → ι} {hs : ∀ b, e (s' b) = t (σ b)}
  {ht : ∀ b, e (t' b) = s (σ b)} {hα : ∀ b, LinearMap.IsAdjointPair B₁ B₁ (α (σ b)) (α' b)}
  {e' : Fin n → Fin n'} {hql' : ∀ i, l (e' i) + q i = d} {σ' : ι → ι'}
  {hs' : ∀ a, e' (s a) = t' (σ' a)} {ht' : ∀ a, e' (t a) = s' (σ' a)}
  {hα' : ∀ a, LinearMap.IsAdjointPair B₂ B₂ (α' (σ' a)) (α a)}

/-- **Duality is an involution.** If `B₂` is the flip of `B₁` and `e ∘ e'` is the identity, the
duality morphism for `B₁` and `e` followed by the duality morphism for `B₂` and `e'` is the
identity: the orthogonal of the orthogonal of a point is the point. -/
@[reassoc]
theorem transitionSchemeDualHom_comp_transitionSchemeDualHom (hB : B₂ = B₁.flip)
    (he : ∀ i, e (e' i) = i) :
    transitionSchemeDualHom B₁ hM e hql σ hs ht hα ≫
        transitionSchemeDualHom B₂ hM e' hql' σ' hs' ht' hα' = 𝟙 _ := by
  refine Over.OverMorphism.ext <|
    Scheme.hom_ext_of_forall_spec_over (transitionScheme R M q s t α).hom fun A _ _ g hg ↦ ?_
  suffices h : (Over.homMk g hg ≫ transitionSchemeDualHom B₁ hM e hql σ hs ht hα) ≫
      transitionSchemeDualHom B₂ hM e' hql' σ' hs' ht' hα' =
        (Over.homMk g hg : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ _) by
    simpa using congrArg CommaMorphism.left h
  refine transitionSchemeHomEquiv.injective
    (Subtype.ext (funext fun i ↦ (Module.Grassmannian.eq_of_le fun x hx ↦ ?_).symm))
  -- a vector of the `i`th member is orthogonal to the orthogonal of the `i`th member
  rw [mem_transitionSchemeHomEquiv_comp_transitionSchemeDualHom]
  intro y hy
  rw [mem_transitionSchemeHomEquiv_comp_transitionSchemeDualHom, he i] at hy
  rw [hB, LinearMap.BilinForm.baseChange_flip, LinearMap.BilinForm.flip_apply]
  exact hy x hx

variable (B₁ hM) in
/-- **The duality isomorphism of transition schemes.** For bijective reindexings `e` of the family
and `σ` of the transitions, the duality morphism `transitionSchemeDualHom` for a perfect form `B₁`
is an isomorphism, whose inverse is the duality morphism for the flipped form and the inverse
reindexings. -/
noncomputable def transitionSchemeDualIso (e : Fin n' ≃ Fin n) (hql : ∀ j, q (e j) + l j = d)
    (σ : ι' ≃ ι) (hs : ∀ b, e (s' b) = t (σ b)) (ht : ∀ b, e (t' b) = s (σ b))
    (hα : ∀ b, LinearMap.IsAdjointPair B₁ B₁ (α (σ b)) (α' b)) :
    transitionScheme R M q s t α ≅ transitionScheme R M l s' t' α' where
  hom := transitionSchemeDualHom B₁ hM e hql σ hs ht hα
  inv := transitionSchemeDualHom (LinearMap.flip B₁) hM e.symm
    (fun i ↦ by simpa [add_comm] using hql (e.symm i)) σ.symm
    (fun a ↦ e.symm_apply_eq.2 (by simpa using (ht (σ.symm a)).symm))
    (fun a ↦ e.symm_apply_eq.2 (by simpa using (hs (σ.symm a)).symm))
    (fun a x y ↦ by simpa using ((hα (σ.symm a)) y x).symm)
  hom_inv_id := transitionSchemeDualHom_comp_transitionSchemeDualHom
    (LinearMap.ext₂ fun _ _ ↦ rfl) e.apply_symm_apply
  inv_hom_id := transitionSchemeDualHom_comp_transitionSchemeDualHom
    (LinearMap.ext₂ fun _ _ ↦ rfl) e.symm_apply_apply

/-- The forward map of `transitionSchemeDualIso` is the duality morphism for `B₁`. -/
@[simp]
theorem transitionSchemeDualIso_hom (e : Fin n' ≃ Fin n) (hql : ∀ j, q (e j) + l j = d)
    (σ : ι' ≃ ι) (hs : ∀ b, e (s' b) = t (σ b)) (ht : ∀ b, e (t' b) = s (σ b))
    (hα : ∀ b, LinearMap.IsAdjointPair B₁ B₁ (α (σ b)) (α' b)) :
    (transitionSchemeDualIso B₁ hM e hql σ hs ht hα).hom =
      transitionSchemeDualHom B₁ hM e hql σ hs ht hα :=
  (rfl)

/-- The inverse of `transitionSchemeDualIso` is the duality morphism for the flipped form and the
inverse reindexings. -/
@[simp]
theorem transitionSchemeDualIso_inv (e : Fin n' ≃ Fin n) (hql : ∀ j, q (e j) + l j = d)
    (σ : ι' ≃ ι) (hs : ∀ b, e (s' b) = t (σ b)) (ht : ∀ b, e (t' b) = s (σ b))
    (hα : ∀ b, LinearMap.IsAdjointPair B₁ B₁ (α (σ b)) (α' b)) :
    (transitionSchemeDualIso B₁ hM e hql σ hs ht hα).inv =
      transitionSchemeDualHom (LinearMap.flip B₁) hM e.symm
        (fun i ↦ by simpa [add_comm] using hql (e.symm i)) σ.symm
        (fun a ↦ e.symm_apply_eq.2 (by simpa using (ht (σ.symm a)).symm))
        (fun a ↦ e.symm_apply_eq.2 (by simpa using (hs (σ.symm a)).symm))
        (fun a x y ↦ by simpa using ((hα (σ.symm a)) y x).symm) :=
  (rfl)

end Iso

end TauCeti.AlgebraicGeometry
