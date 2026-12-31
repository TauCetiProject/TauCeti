/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple.Semidirect
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
public import TauCeti.GroupTheory.CrossedCocycle.Restriction.Coaction
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Inflation
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Characters of invariant functions on tuples

The construction `tupleCharacter` restricts a character of the invariant word algebra to the
coinvariants of each tuple action.
The evaluation criterion compares this restriction with the values of the invariant functions.
The character respects substitution of words, including reindexing the tuple.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.ComoduleAlgebra WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.InvariantWordAlgebra

/-- The functor of points of `Spec H`. -/
local notation "𝐏[" K ", " C "]" => HopfAlgebra.pointsFunctor (R := K) (H := C)

noncomputable section

variable {k H : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]

variable {Q : Type v} [Group Q] (φ : ∀ R : CommAlgCat.{u} k, Q →* MulAut (𝐏[k, H].obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (x : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q x) = φ T q (𝐏[k, H].map f x))

variable {Γ : Type w} [Group Γ] {η : Γ →* Q}

variable {B : Type*} [Semiring B] [Algebra k B]
  (χ : InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] B)

/-- The character of the coinvariant functions on tuples that `χ` gives at the tuple `δ`. -/
def tupleCharacter {n : ℕ} (δ : Fin n → Γ) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    coinvariants k H (⨂[k] _ : Fin n, H) →ₐ[k] B :=
  letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  (χ.comp (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift δ))).comp
    (cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) _
      (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift δ)))).symm.toAlgHom

/-- The tuple character evaluates any cocycle invariant through the canonical map. -/
@[simp low]
theorem tupleCharacter_cocycleInvariantsEquiv {n : ℕ} (δ : Fin n → Γ)
    (F : cocycleInvariants 𝐏[k, H] φ hφ (η.comp (FreeGroup.lift δ))) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    tupleCharacter φ hφ χ δ
      (cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) _
        (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift δ))) F) =
      χ (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift δ) F) := by
  -- Evaluate the composite at the image of F and cancel the inverse equivalence.
  let e := cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) _
    (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift δ)))
  exact congrArg (fun G ↦ χ (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift δ) G))
    (e.symm_apply_apply F)

/-- The character on the quotient sends an invariant to its value under `χ` at `δ`. -/
@[simp]
theorem tupleCharacter_cocycleInvariantsEquiv_toCocycleInvariants {n : ℕ} (δ : Fin n → Γ)
    (f : invariants 𝐏[k, H] φ hφ n) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    tupleCharacter φ hφ χ δ
      (cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) _
        (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift δ)))
        (toCocycleInvariants 𝐏[k, H] φ hφ (η.comp (FreeGroup.lift δ)) f)) =
      χ (ι 𝐏[k, H] φ hφ η δ f) := by
  rw [tupleCharacter_cocycleInvariantsEquiv]
  apply congrArg χ
  rw [ιCocycle_toCocycleInvariants, FreeGroup.lift_comp_of]

/-- The evaluation at `x` agrees with the character of `χ` at `δ` exactly when the invariant
functions have the values of `χ` at `x`. -/
theorem tupleEval_comp_val_eq_iff {S : CommAlgCat.{u} k}
    (χ : InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] S) {n : ℕ} (δ : Fin n → Γ)
    (x : Fin n → 𝐏[k, H].obj S) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    (tupleEval x).comp (coinvariants k H (⨂[k] _ : Fin n, H)).val = tupleCharacter φ hφ χ δ ↔
      ∀ f : invariants 𝐏[k, H] φ hφ n,
        f.val S (fun i ↦ ⟨x i, η (δ i)⟩) = χ (ι 𝐏[k, H] φ hφ η δ f) := by
  let θ := η.comp (FreeGroup.lift δ)
  let := (tupleAction φ hφ θ).toComoduleAlgebra
  let e : cocycleInvariants 𝐏[k, H] φ hφ θ ≃ₐ[k] coinvariants k H (⨂[k] _ : Fin n, H) :=
    cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ
      (cocycleCorepresentableBy φ hφ θ)
  have hx (f : invariants 𝐏[k, H] φ hφ n) :
      tupleEval x (e (toCocycleInvariants 𝐏[k, H] φ hφ θ f)).val =
        f.val S (fun i ↦ ⟨x i, η (δ i)⟩) := by
    let c : CrossedCocycle ((φ S).comp θ) := CrossedCocycle.ofFreeGroup x
    -- Projecting `CommAlgCat.ofHom (tupleEval x)` below gives `tupleEval x` by definition
    -- (`CommAlgCat.hom_ofHom`).
    have h₁ : (e.symm (e (toCocycleInvariants 𝐏[k, H] φ hφ θ f))).val S c =
        tupleEval x (e (toCocycleInvariants 𝐏[k, H] φ hφ θ f)).val :=
      (cocycleInvariantsEquiv_symm_apply 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ
        (cocycleCorepresentableBy φ hφ θ) S c _).trans
        (congrArg (fun p : CommAlgCat.of k (⨂[k] _ : Fin n, H) ⟶ S ↦ p.hom _)
          (cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup φ hφ θ S x))
    rw [e.symm_apply_apply] at h₁
    refine h₁.symm.trans ((toCocycleInvariants_apply 𝐏[k, H] φ hφ θ f _ c).trans
      (congrArg (f.val S) ?_))
    have ht := CrossedCocycle.toSemidirectHom_ofFreeGroup (β := φ S) (η := θ)
        (fun i ↦ ⟨x i, η (δ i)⟩) (fun i ↦ (congrArg η FreeGroup.lift_apply_of).symm)
    exact (congrArg (fun l : FreeGroup (Fin n) →* _ ↦ l ∘ FreeGroup.of) ht).trans
      (FreeGroup.lift_comp_of _)
  refine ⟨fun h f ↦ (hx f).symm.trans
      ((AlgHom.congr_fun h _).trans
        (tupleCharacter_cocycleInvariantsEquiv_toCocycleInvariants φ hφ χ δ f)),
    fun h ↦ AlgHom.ext fun a ↦ ?_⟩
  obtain ⟨F, rfl⟩ := e.surjective a
  obtain ⟨f, rfl⟩ := toCocycleInvariants_surjective 𝐏[k, H] φ hφ θ F
  exact (hx f).trans ((h f).trans
    (tupleCharacter_cocycleInvariantsEquiv_toCocycleInvariants φ hφ χ δ f).symm)

/-- Substituting words in a tuple commutes with the tuple character. -/
theorem tupleCharacter_comp_coinvariantsRestrictHom {n m : ℕ} (δ : Fin n → Γ) (ε : Fin m → Γ)
    (f : FreeGroup (Fin n) →* FreeGroup (Fin m))
    (hl : (FreeGroup.lift ε).comp f = FreeGroup.lift δ) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift ε))).toComoduleAlgebra
    (tupleCharacter φ hφ χ ε).comp
      (crossedCocycleFunctor.coinvariantsRestrictHom 𝐏[k, H] φ hφ (𝟙 _)
        (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift δ)))
        (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift ε)))
        f (by rw [MonoidHom.comp_assoc, hl])) = tupleCharacter φ hφ χ δ := by
  let θ := η.comp (FreeGroup.lift δ)
  let θ' := η.comp (FreeGroup.lift ε)
  let := (tupleAction φ hφ θ).toComoduleAlgebra
  let := (tupleAction φ hφ θ').toComoduleAlgebra
  let E := cocycleCorepresentableBy φ hφ θ
  let E' := cocycleCorepresentableBy φ hφ θ'
  let e := cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ E
  let e' := cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ' E'
  have he : θ'.comp f = θ := by
    dsimp only [θ, θ']
    rw [MonoidHom.comp_assoc, hl]
  let ρ := crossedCocycleFunctor.coinvariantsRestrictHom 𝐏[k, H] φ hφ (𝟙 _) E E' f he
  refine AlgHom.ext fun a ↦ ?_
  obtain ⟨F, rfl⟩ := e.surjective a
  have hm : ρ (e F) = e' (cocycleInvariantsMap 𝐏[k, H] φ hφ f he F) := by
    apply Subtype.ext
    refine (crossedCocycleFunctor.coe_coinvariantsRestrictHom_apply 𝐏[k, H] φ hφ (𝟙 _)
      E E' f he (e F)).trans ?_
    exact (cocycleInvariantsEquiv_map 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id)
      E E' f he F).symm
  -- Expose restriction on the image of the equivalence before evaluating both characters.
  change tupleCharacter φ hφ χ ε (ρ (e F)) = tupleCharacter φ hφ χ δ (e F)
  rw [hm]
  -- The local equivalences e and e′ abbreviate the two cocycleInvariantsEquiv maps.
  erw [tupleCharacter_cocycleInvariantsEquiv, tupleCharacter_cocycleInvariantsEquiv]
  exact congrArg χ (ιCocycle_cocycleInvariantsMap 𝐏[k, H] φ hφ η f hl F)

/-- The tuple character respects the map on coinvariants induced by a map of coordinates. -/
theorem tupleCharacter_comp_coinvariantsMap_fiberwiseMul {n m : ℕ} (δ : Fin n → Γ) (ε : Fin m → Γ)
    (g : Fin n → Fin m) (h : ε ∘ g = δ) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift ε))).toComoduleAlgebra
    ∀ hco, (tupleCharacter φ hφ χ ε).comp (coinvariantsMap (H := H)
      (PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : Fin m ↦ H) g) hco) =
      tupleCharacter φ hφ χ δ := by
  let θ := η.comp (FreeGroup.lift δ)
  let θ' := η.comp (FreeGroup.lift ε)
  let := (tupleAction φ hφ θ).toComoduleAlgebra
  let := (tupleAction φ hφ θ').toComoduleAlgebra
  let E := cocycleCorepresentableBy φ hφ θ
  let E' := cocycleCorepresentableBy φ hφ θ'
  have hl : (FreeGroup.lift ε).comp (FreeGroup.map g) = FreeGroup.lift δ := by
    rw [FreeGroup.lift_comp_map, h]
  have he : θ'.comp (FreeGroup.map g) = θ := by
    dsimp only [θ, θ']
    rw [MonoidHom.comp_assoc, hl]
  intro hco
  refine AlgHom.ext fun a ↦ ?_
  refine Eq.trans ?_ (AlgHom.congr_fun
    (tupleCharacter_comp_coinvariantsRestrictHom φ hφ χ δ ε (FreeGroup.map g) hl) a)
  apply congrArg (tupleCharacter φ hφ χ ε)
  apply Subtype.ext
  let f := PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : Fin m ↦ H) g
  refine (coe_coinvariantsMap (H := H) f hco a).trans ?_
  refine (AlgHom.congr_fun (fiberwiseMul_eq_comapHom φ hφ g he) a.val).trans ?_
  exact (crossedCocycleFunctor.coe_coinvariantsRestrictHom_apply 𝐏[k, H] φ hφ (𝟙 _)
    E E' (FreeGroup.map g) he a).symm

end

end TauCeti.InvariantWordAlgebra
