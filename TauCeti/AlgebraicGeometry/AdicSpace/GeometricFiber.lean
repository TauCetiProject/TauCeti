/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.CompletedAlgClosure
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField

/-!
# The Galois action on the base change of an adic space to the completed algebraic closure

Let `K` be a complete nontrivially normed ultrametric field, `C` its completed algebraic closure and
`p : X ⟶ Spa(K, K°)` an adic space over `K`. The *geometric fibre* of `X` is the fibre product
`X_C = X ×_{Spa(K, K°)} Spa(C, C°)`; it exists if `p` is locally of weakly finite type, in
particular if `X` is a rigid analytic space over `K`. An element `σ` of the absolute Galois group
`G_K` extends to a continuous automorphism of `C` and acts on `X_C` by

`σ_X := id_X × Spa(σ) : X_C ⟶ X_C`.

## Main definitions

* `TauCeti.AdicSpace.geometricFiber`: the fibre product `X_C`.
* `TauCeti.AdicSpace.geometricFiberGalois`: the morphism `σ_X`.
* `TauCeti.AdicSpace.geometricFiberAut`: the homomorphism `σ ↦ σ_X` from `G_K` to the opposite of
  the group of automorphisms of `X_C` over `X`.
* `TauCeti.AdicSpace.geometricFiberMap`: the base change `f_C` of a morphism `f` over `K`.

## Main results

* `TauCeti.AdicSpace.hasPullback_adicPoint`: `X_C` exists.
* `TauCeti.AdicSpace.geometricFiberGalois_fst`, `TauCeti.AdicSpace.geometricFiberGalois_snd`: `σ_X`
  lies over `X`, and over the automorphism `Spa(σ)` of `Spa(C, C°)`.
* `TauCeti.AdicSpace.geometricFiberGalois_one`, `TauCeti.AdicSpace.geometricFiberGalois_mul`: the
  group laws. Since `Spa` is contravariant, `(στ)_X` is `σ_X` followed by `τ_X`, so the action
  on `X_C` is a right action.
* `TauCeti.AdicSpace.geometricFiberGalois_geometricFiberMap`: `σ_X` is natural in `X`.
* `TauCeti.AdicSpace.surjective_geometricFiber_fst`: the projection `X_C ⟶ X` is surjective.
* `TauCeti.AdicSpace.geometricFiberGalois_snd_eq_snd_iff`: if `X` is nonempty, `σ_X` is a morphism
  over `Spa(C, C°)` only for `σ = 1`.
* `TauCeti.AdicSpace.geometricFiberGalois_injective`: if `X` is nonempty, the action is faithful.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*,
  Documenta Math. 1 (1996), §3.6.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

open Huber CompletedAlgClosure Field.absoluteGaloisGroup ValuationSpectrum

universe u

noncomputable section

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X X' X'' : AdicSpace.{u}}

/-- **Existence of the base change to `C`.** An adic space locally of weakly finite type over
`Spa(K, K°)` has a fibre product with `Spa(C, C°)`. -/
theorem hasPullback_adicPoint {p : X ⟶ ofNormedField K} (hp : LocallyOfWeaklyFiniteType p) :
    HasPullback p (adicPoint K) :=
  hasPullback_of_locallyOfWeaklyFiniteType_left_of_isAnalytic _ hp (.ofPair _ _)
    (isLocallyStablySheafy_ofPair _ isStablySheafyRing_of_isStronglyNoetherian)

section Galois

variable (p : X ⟶ ofNormedField K) [HasPullback p (adicPoint K)]

/-- **The geometric fibre of an adic space over `K`**: the fibre product
`X_C = X ×_{Spa(K, K°)} Spa(C, C°)`, for `C` the completed algebraic closure of `K`. -/
abbrev geometricFiber : AdicSpace.{u} := pullback p (adicPoint K)

/-- **The action of a Galois automorphism on `X_C`**: the morphism `σ_X = id_X × Spa(σ)`. -/
def geometricFiberGalois (σ : Field.absoluteGaloisGroup K) : geometricFiber p ⟶ geometricFiber p :=
  pullback.lift (pullback.fst p (adicPoint K)) (pullback.snd p (adicPoint K) ≫ σ.toAdicPointHom)
    (by simp [pullback.condition])

/-- `σ_X` is a morphism over `X`. -/
@[reassoc (attr := simp)]
theorem geometricFiberGalois_fst (σ : Field.absoluteGaloisGroup K) :
    geometricFiberGalois p σ ≫ pullback.fst p (adicPoint K) = pullback.fst p (adicPoint K) :=
  pullback.lift_fst ..

/-- `σ_X` covers the automorphism `Spa(σ)` of `Spa(C, C°)`. -/
@[reassoc (attr := simp)]
theorem geometricFiberGalois_snd (σ : Field.absoluteGaloisGroup K) :
    geometricFiberGalois p σ ≫ pullback.snd p (adicPoint K) =
      pullback.snd p (adicPoint K) ≫ σ.toAdicPointHom :=
  pullback.lift_snd ..

/-- The identity of `G_K` acts on `X_C` as the identity. -/
@[simp]
theorem geometricFiberGalois_one :
    geometricFiberGalois p (1 : Field.absoluteGaloisGroup K) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- `(στ)_X` is `σ_X` followed by `τ_X`: the action of `G_K` on `X_C` is a right action. -/
theorem geometricFiberGalois_mul (σ τ : Field.absoluteGaloisGroup K) :
    geometricFiberGalois p (σ * τ) = geometricFiberGalois p σ ≫ geometricFiberGalois p τ := by
  apply pullback.hom_ext <;> simp [toAdicPointHom_mul]

@[reassoc (attr := simp)]
theorem geometricFiberGalois_comp_inv (σ : Field.absoluteGaloisGroup K) :
    geometricFiberGalois p σ ≫ geometricFiberGalois p σ⁻¹ = 𝟙 _ := by
  rw [← geometricFiberGalois_mul, mul_inv_cancel, geometricFiberGalois_one]

@[reassoc (attr := simp)]
theorem geometricFiberGalois_inv_comp (σ : Field.absoluteGaloisGroup K) :
    geometricFiberGalois p σ⁻¹ ≫ geometricFiberGalois p σ = 𝟙 _ := by
  rw [← geometricFiberGalois_mul, inv_mul_cancel, geometricFiberGalois_one]

/-- `σ_X` is an isomorphism, with inverse `(σ⁻¹)_X`. -/
instance isIso_geometricFiberGalois (σ : Field.absoluteGaloisGroup K) :
    IsIso (geometricFiberGalois p σ) :=
  ⟨⟨geometricFiberGalois p σ⁻¹, by simp, by simp⟩⟩

/-- The inverse of `σ_X` is `(σ⁻¹)_X`. -/
theorem inv_geometricFiberGalois (σ : Field.absoluteGaloisGroup K) :
    inv (geometricFiberGalois p σ) = geometricFiberGalois p σ⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

/-- `σ_X` is the base change of the automorphism `Spa(σ)` of `Spa(C, C°)`. -/
theorem isPullback_geometricFiberGalois (σ : Field.absoluteGaloisGroup K) :
    IsPullback (geometricFiberGalois p σ) (pullback.snd p (adicPoint K))
      (pullback.snd p (adicPoint K)) σ.toAdicPointHom :=
  .of_horiz_isIso ⟨geometricFiberGalois_snd p σ⟩

/-- **The Galois action on `X_C`**, as the homomorphism `σ ↦ σ_X` from the absolute Galois group of
`K` to the opposite of the group of automorphisms of `X_C` over `X`. -/
def geometricFiberAut :
    Field.absoluteGaloisGroup K →* (Aut (Over.mk (pullback.fst p (adicPoint K))))ᵐᵒᵖ where
  toFun σ := .op <| .of <| Over.isoMk (asIso (geometricFiberGalois p σ))
    (geometricFiberGalois_fst p σ)
  map_one' := by
    refine MulOpposite.unop_injective (Aut.ext (Iso.ext ?_))
    exact Over.OverMorphism.ext (geometricFiberGalois_one p)
  map_mul' σ τ := by
    refine MulOpposite.unop_injective (Aut.ext (Iso.ext ?_))
    exact Over.OverMorphism.ext (geometricFiberGalois_mul p σ τ)

/-- `σ ∈ G_K` acts on `X_C` over `X` by `σ_X`. -/
@[simp]
theorem geometricFiberAut_apply_hom_left (σ : Field.absoluteGaloisGroup K) :
    (geometricFiberAut p σ).unop.asIso.hom.left = geometricFiberGalois p σ :=
  (rfl)

/-- If the absolute Galois group of `K` is trivial, it acts trivially. -/
theorem geometricFiberGalois_eq_id [Subsingleton (Field.absoluteGaloisGroup K)]
    (σ : Field.absoluteGaloisGroup K) : geometricFiberGalois p σ = 𝟙 _ := by
  rw [Subsingleton.elim σ 1, geometricFiberGalois_one]

/-- If `K` is algebraically closed, the Galois action on `X_C` is trivial. -/
theorem geometricFiberGalois_eq_id_of_isAlgClosed [IsAlgClosed K]
    (σ : Field.absoluteGaloisGroup K) : geometricFiberGalois p σ = 𝟙 _ := by
  have : Subsingleton (Field.absoluteGaloisGroup K) := ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2 x
    exact (AlgEquiv.commutes σ y).trans (AlgEquiv.commutes τ y).symm⟩
  exact geometricFiberGalois_eq_id p σ

end Galois

section Point

variable [HasPullback (𝟙 (ofNormedField K)) (adicPoint K)]

/-- For `X = Spa(K, K°)`, where `X_C ≅ Spa(C, C°)`, the action of `σ` on `X_C` is `Spa(σ)`. -/
theorem inv_snd_geometricFiberGalois_id_snd (σ : Field.absoluteGaloisGroup K) :
    inv (pullback.snd (𝟙 (ofNormedField K)) (adicPoint K)) ≫ geometricFiberGalois (𝟙 _) σ ≫
      pullback.snd (𝟙 (ofNormedField K)) (adicPoint K) = σ.toAdicPointHom := by
  simp

end Point

section Map

variable (p : X ⟶ ofNormedField K) (p' : X' ⟶ ofNormedField K) (p'' : X'' ⟶ ofNormedField K)
  [HasPullback p (adicPoint K)] [HasPullback p' (adicPoint K)] [HasPullback p'' (adicPoint K)]

/-- **Base change of morphisms to `C`.** For a morphism `f : X' ⟶ X` of adic spaces over `K`, the
morphism `f_C = f × id : X'_C ⟶ X_C`. -/
def geometricFiberMap (f : X' ⟶ X) (hf : f ≫ p = p') : geometricFiber p' ⟶ geometricFiber p :=
  pullback.lift (pullback.fst p' (adicPoint K) ≫ f) (pullback.snd p' (adicPoint K))
    (by rw [Category.assoc, hf, pullback.condition])

@[reassoc (attr := simp)]
theorem geometricFiberMap_fst (f : X' ⟶ X) (hf : f ≫ p = p') :
    geometricFiberMap p p' f hf ≫ pullback.fst p (adicPoint K) =
      pullback.fst p' (adicPoint K) ≫ f :=
  pullback.lift_fst ..

/-- `f_C` is a morphism over `Spa(C, C°)`. -/
@[reassoc (attr := simp)]
theorem geometricFiberMap_snd (f : X' ⟶ X) (hf : f ≫ p = p') :
    geometricFiberMap p p' f hf ≫ pullback.snd p (adicPoint K) =
      pullback.snd p' (adicPoint K) :=
  pullback.lift_snd ..

@[simp]
theorem geometricFiberMap_id : geometricFiberMap p p (𝟙 X) (Category.id_comp p) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

theorem geometricFiberMap_comp (g : X'' ⟶ X') (f : X' ⟶ X) (hg : g ≫ p' = p'')
    (hf : f ≫ p = p') :
    geometricFiberMap p p'' (g ≫ f) (by rw [Category.assoc, hf, hg]) =
      geometricFiberMap p' p'' g hg ≫ geometricFiberMap p p' f hf := by
  apply pullback.hom_ext <;> simp

/-- `f_C` is the base change of `f` along the projection `X_C ⟶ X`. -/
theorem isPullback_geometricFiberMap (f : X' ⟶ X) (hf : f ≫ p = p') :
    IsPullback (geometricFiberMap p p' f hf) (pullback.fst p' (adicPoint K))
      (pullback.fst p (adicPoint K)) f := by
  subst hf
  exact .of_right (by simpa using IsPullback.of_hasPullback (f ≫ p) (adicPoint K) |>.flip)
    (geometricFiberMap_fst p _ f rfl) (IsPullback.of_hasPullback p (adicPoint K)).flip

/-- **Naturality of the Galois action on `X_C`**: for a morphism `f : X' ⟶ X` over `K`, the
morphism `f_C` intertwines `σ_{X'}` and `σ_X`. -/
@[reassoc]
theorem geometricFiberGalois_geometricFiberMap (f : X' ⟶ X) (hf : f ≫ p = p')
    (σ : Field.absoluteGaloisGroup K) :
    geometricFiberGalois p' σ ≫ geometricFiberMap p p' f hf =
      geometricFiberMap p p' f hf ≫ geometricFiberGalois p σ := by
  apply pullback.hom_ext <;> simp

end Map

section Faithful

/-- **`G_K` acts freely on morphisms to `Spa(C, C°)`.** If `Z` is a nonempty locally stably sheafy
adic space and `q : Z ⟶ Spa(C, C°)` a morphism, then `Spa(σ) ∘ q = Spa(τ) ∘ q` only for `σ = τ`. -/
theorem comp_toAdicPointHom_injective {Z : AdicSpace.{u}} [Nonempty Z.obj]
    (hZ : Z.IsLocallyStablySheafy) (q : Z ⟶ ofNormedField (CompletedAlgClosure K)) :
    Function.Injective fun σ : Field.absoluteGaloisGroup K ↦ q ≫ σ.toAdicPointHom := by
  intro σ τ h
  obtain ⟨z⟩ := ‹Nonempty Z.obj›
  -- a nonempty affinoid open `Spa(B, B⁺)` of `Z`, and the ring homomorphism `C → B` of `q` on it
  obtain ⟨B, _, _, _, _, _, _, _, -, T, hT, i, -, ⟨b, -⟩, -⟩ :=
    hZ.exists_ofPair_isOpenImmersion (TopologicalSpace.Opens.mem_top z)
  have hB : Nontrivial B := by
    by_contra hB
    rw [not_nontrivial_iff_subsingleton] at hB
    exact Set.eq_empty_iff_forall_notMem.1
      ((spa_eq_empty_iff_subsingleton T.plus T.isRingOfIntegralElements).2 hB) _
      (ofPairHomeomorph T hT b).property
  let φ := (ofPairHomEquiv _ hT (i ≫ q)).toRingHom
  have hφ := congrArg (fun g ↦ (ofPairHomEquiv _ hT (i ≫ g)).toRingHom) h
  apply toContinuousAlgEquiv_injective
  refine ContinuousAlgEquiv.ext (funext fun x ↦ φ.injective ?_)
  simpa [φ, ← Category.assoc] using RingHom.congr_fun hφ x

variable {p : X ⟶ ofNormedField K} [HasPullback p (adicPoint K)]

/-- The geometric fibre of an adic space locally of weakly finite type over `K` is locally stably
sheafy. -/
theorem isLocallyStablySheafy_geometricFiber (hp : LocallyOfWeaklyFiniteType p) :
    (geometricFiber p).IsLocallyStablySheafy :=
  isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_left hp
    (.of_isAnalytic _ (.ofPair _ _))
    (isLocallyStablySheafy_ofPair _ isStablySheafyRing_of_isStronglyNoetherian)

/-- The projection `X_C ⟶ X` is surjective. -/
theorem surjective_geometricFiber_fst (hp : LocallyOfWeaklyFiniteType p) :
    Function.Surjective (pullback.fst p (adicPoint K)).hom.base := by
  intro x
  -- `Spa(K, K°)` is a point, and `Spa(C, C°)` is nonempty
  have : Subsingleton (spa (Pair.powerBounded K).plus) := by
    rw [Pair.powerBounded_plus]
    infer_instance
  have : Nonempty (spa (Pair.powerBounded (CompletedAlgClosure K)).plus) := by
    rw [Pair.powerBounded_plus]
    infer_instance
  obtain ⟨c⟩ := this
  obtain ⟨z, hz, -⟩ := exists_pullback_point (.of_hasPullback p (adicPoint K)) hp
    (.of_isAnalytic _ (.ofPair _ _))
    (isLocallyStablySheafy_ofPair _ isStablySheafyRing_of_isStronglyNoetherian) x
    ((ofPairHomeomorph _ _).symm c) ((ofPairHomeomorph _ _).injective (Subsingleton.elim _ _))
  exact ⟨z, hz⟩

/-- The geometric fibre of a nonempty adic space locally of weakly finite type over `K` is
nonempty. -/
theorem nonempty_geometricFiber [Nonempty X.obj] (hp : LocallyOfWeaklyFiniteType p) :
    Nonempty (geometricFiber p).obj :=
  (surjective_geometricFiber_fst hp).nonempty

/-- **The Galois action on `X_C` is not linear over `C`.** For a nonempty `X`, the morphism `σ_X` is
a morphism over `Spa(C, C°)` only for `σ = 1`. -/
theorem geometricFiberGalois_snd_eq_snd_iff [Nonempty X.obj] (hp : LocallyOfWeaklyFiniteType p)
    {σ : Field.absoluteGaloisGroup K} :
    geometricFiberGalois p σ ≫ pullback.snd p (adicPoint K) = pullback.snd p (adicPoint K) ↔
      σ = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have := nonempty_geometricFiber hp
  refine comp_toAdicPointHom_injective (isLocallyStablySheafy_geometricFiber hp)
    (pullback.snd p (adicPoint K)) ?_
  simpa using h

/-- **The Galois action on `X_C` is faithful** for a nonempty `X`. -/
theorem geometricFiberGalois_injective [Nonempty X.obj] (hp : LocallyOfWeaklyFiniteType p) :
    Function.Injective (geometricFiberGalois p) := by
  intro σ τ h
  have := nonempty_geometricFiber hp
  refine comp_toAdicPointHom_injective (isLocallyStablySheafy_geometricFiber hp)
    (pullback.snd p (adicPoint K)) ?_
  simpa using congrArg (· ≫ pullback.snd p (adicPoint K)) h

end Faithful

end

end TauCeti.AdicSpace
