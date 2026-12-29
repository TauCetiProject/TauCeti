/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple.Semidirect
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Inflation
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Characters of invariant functions on tuples

A character of the invariant word algebra restricts to the coinvariants of each tuple action.
The evaluation criterion compares this restriction with the values of the invariant functions.
Restriction along a map of coordinates agrees with reindexing the tuple.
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

variable {Γ : Type w} [Group Γ] {η : Γ →* Q} (χ : InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] k)

/-- The character of the coinvariant functions on tuples that `χ` gives at the tuple `δ`. -/
def tupleCharacter {n : ℕ} (δ : Fin n → Γ) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    coinvariants k H (⨂[k] _ : Fin n, H) →ₐ[k] k :=
  letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  (χ.comp (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift δ))).comp
    (cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) _
      (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift δ)))).symm.toAlgHom

/-- The character on the quotient sends an invariant to its value under `χ` at `δ`. -/
@[simp]
theorem tupleCharacter_apply {n : ℕ} (δ : Fin n → Γ) (f : invariants 𝐏[k, H] φ hφ n) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    tupleCharacter φ hφ χ δ
      (cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) _
        (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift δ)))
        (toCocycleInvariants 𝐏[k, H] φ hφ (η.comp (FreeGroup.lift δ)) f)) =
      χ (ι 𝐏[k, H] φ hφ η δ f) := by
  let θ := η.comp (FreeGroup.lift δ)
  let := (tupleAction φ hφ θ).toComoduleAlgebra
  let e : cocycleInvariants 𝐏[k, H] φ hφ θ ≃ₐ[k] coinvariants k H (⨂[k] _ : Fin n, H) :=
    cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ
      (cocycleCorepresentableBy φ hφ θ)
  refine (congrArg (fun F ↦ χ (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift δ) F))
    (e.symm_apply_apply _)).trans (congrArg χ ?_)
  rw [ιCocycle_toCocycleInvariants, FreeGroup.lift_comp_of]

/-- The evaluation at `x` agrees with the character of `χ` at `δ` exactly when the invariant
functions have the values of `χ` at `x`. -/
theorem tupleEval_comp_val_eq_iff {n : ℕ} (δ : Fin n → Γ)
    (x : Fin n → 𝐏[k, H].obj (.of k k)) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    (tupleEval x).comp (coinvariants k H (⨂[k] _ : Fin n, H)).val = tupleCharacter φ hφ χ δ ↔
      ∀ f : invariants 𝐏[k, H] φ hφ n,
        f.val (.of k k) (fun i ↦ ⟨x i, η (δ i)⟩) = χ (ι 𝐏[k, H] φ hφ η δ f) := by
  let θ := η.comp (FreeGroup.lift δ)
  let := (tupleAction φ hφ θ).toComoduleAlgebra
  let e : cocycleInvariants 𝐏[k, H] φ hφ θ ≃ₐ[k] coinvariants k H (⨂[k] _ : Fin n, H) :=
    cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ
      (cocycleCorepresentableBy φ hφ θ)
  have hx (f : invariants 𝐏[k, H] φ hφ n) :
      tupleEval x (e (toCocycleInvariants 𝐏[k, H] φ hφ θ f)).val =
        f.val (.of k k) (fun i ↦ ⟨x i, η (δ i)⟩) := by
    let c : CrossedCocycle ((φ (.of k k)).comp θ) := CrossedCocycle.ofFreeGroup x
    have h₁ : (e.symm (e (toCocycleInvariants 𝐏[k, H] φ hφ θ f))).val (.of k k) c =
        tupleEval x (e (toCocycleInvariants 𝐏[k, H] φ hφ θ f)).val :=
      (cocycleInvariantsEquiv_symm_apply 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ
        (cocycleCorepresentableBy φ hφ θ) (.of k k) c _).trans
        (congrArg (fun p : CommAlgCat.of k (⨂[k] _ : Fin n, H) ⟶ .of k k ↦ p.hom _)
          (cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup φ hφ θ (.of k k) x))
    rw [e.symm_apply_apply] at h₁
    refine h₁.symm.trans ((toCocycleInvariants_apply 𝐏[k, H] φ hφ θ f _ c).trans
      (congrArg (f.val (.of k k)) (funext fun i ↦ SemidirectProduct.ext ?_ ?_)))
    · exact (c.left_toSemidirectHom _).trans (CrossedCocycle.ofFreeGroup_of x i)
    · exact (c.right_toSemidirectHom _).trans (congrArg η FreeGroup.lift_apply_of)
  refine ⟨fun h f ↦ (hx f).symm.trans
      ((AlgHom.congr_fun h _).trans (tupleCharacter_apply φ hφ χ δ f)),
    fun h ↦ AlgHom.ext fun a ↦ ?_⟩
  obtain ⟨F, rfl⟩ := e.surjective a
  obtain ⟨f, rfl⟩ := toCocycleInvariants_surjective 𝐏[k, H] φ hφ θ F
  exact (hx f).trans ((h f).trans (tupleCharacter_apply φ hφ χ δ f).symm)

/-- The tuple character respects restriction along a map of coordinates. -/
theorem tupleCharacter_comp_fiberwiseMul {n m : ℕ} (δ : Fin n → Γ) (ε : Fin m → Γ)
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
  let e := cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ E
  let e' := cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ' E'
  have hl : (FreeGroup.lift ε).comp (FreeGroup.map g) = FreeGroup.lift δ := by
    apply FreeGroup.ext_hom
    intro j
    simpa using congrFun h j
  have he : θ'.comp (FreeGroup.map g) = θ := by
    dsimp only [θ, θ']
    rw [MonoidHom.comp_assoc, hl]
  intro hco
  refine AlgHom.ext fun a ↦ ?_
  obtain ⟨F, rfl⟩ := e.surjective a
  let f := PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : Fin m ↦ H) g
  have hm : coinvariantsMap (H := H) f hco (e F) =
      e' (cocycleInvariantsMap 𝐏[k, H] φ hφ (FreeGroup.map g) he F) := by
    apply Subtype.ext
    -- Compose equalities explicitly across the bundled coordinate algebras.
    refine (coe_coinvariantsMap (H := H) f hco (e F)).trans ?_
    refine (AlgHom.congr_fun (fiberwiseMul_eq_comapHom φ hφ g he) (e F).val).trans ?_
    exact (cocycleInvariantsEquiv_map 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id)
      E E' (FreeGroup.map g) he F).symm
  -- Unfold both characters to expose the inverse equivalences needed for cancellation.
  change χ (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift ε)
    (e'.symm (coinvariantsMap (H := H) f hco (e F)))) =
      χ (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift δ) (e.symm (e F)))
  rw [hm, e'.symm_apply_apply, e.symm_apply_apply]
  exact congrArg χ (ιCocycle_cocycleInvariantsMap 𝐏[k, H] φ hφ η (FreeGroup.map g) hl F)

end

end TauCeti.InvariantWordAlgebra
