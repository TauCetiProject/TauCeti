/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
public import TauCeti.AlgebraicGeometry.Quotient.Character
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
import TauCeti.CategoryTheory.Yoneda
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.RingTheory.PiTensorProduct.FiniteType

/-!
# Closed representatives of a character of the invariant word algebra

Let `G = Spec H` be an affine group scheme over `k` with an action of a group `Q`, and let
`η : Γ →* Q` be a homomorphism of groups. A character `χ` of the algebra
`TauCeti.InvariantWordAlgebra` gives, for each tuple `δ` in `Γ`, a value for each function on tuples
in `G ⋊ Q` that is invariant under conjugation by `G`. This file studies the tuples of rational
points with these values and with a closed orbit. They are the first step in the reconstruction of a
crossed cocycle `Γ → G(k)` from `χ`.

## Main definitions

* `TauCeti.InvariantWordAlgebra.tupleAction`: the action of `G` on tuples by simultaneous
  conjugation in `G ⋊ Q`, on the component of a homomorphism from the free group to `Q`.
* `TauCeti.InvariantWordAlgebra.IsClosedRepresentative`: a tuple of rational points has a closed
  orbit, and the invariant functions have the values of `χ` at it.

## Main results

Let `k` be an algebraically closed field, and let `G` be linearly reductive of finite type.

* `TauCeti.InvariantWordAlgebra.exists_isClosedRepresentative`: each tuple `δ` in `Γ` has a closed
  representative.
* `TauCeti.InvariantWordAlgebra.IsClosedRepresentative.exists_eq_mul_mul_inv`: it is unique up to
  conjugation by a rational point of `G`.
* `TauCeti.InvariantWordAlgebra.exists_forall_existsUnique_isClosedRepresentative_append`: some
  tuple `δ` has a closed representative `x` that extends in exactly one way to a closed
  representative of `(δ, ε)`, for each tuple `ε`.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*, arXiv:2310.14886, the proof of Theorem 3.7.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, the proof of Theorem 4.5.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.3.8.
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

/-- The tensor power of `H` corepresents the tuples of points of `Spec H`. -/
private def tupleCorepresentableBy (n : ℕ) :
    (FunctorToTypes.pi fun _ : Fin n ↦
      (𝐏[k, H] : CommAlgCat.{u} k ⥤ _) ⋙ forget _root_.GrpCat).CorepresentableBy
      (CommAlgCat.of k (⨂[k] _ : Fin n, H)) where
  homEquiv {S} :=
    { toFun f i := AlgHom.mapValue f.hom (univTuple k H (Fin n) i)
      invFun x := CommAlgCat.ofHom (tupleEval (S := S) x)
      left_inv f := CommAlgCat.hom_ext <| PiTensorProduct.algHom_ext fun i ↦ by
        rw [CommAlgCat.hom_ofHom, ← univTuple_ofConv, tupleEval_comp_univTuple]
        simp
      right_inv x := funext fun i ↦ mapValue_tupleEval_univTuple (S := S) x i }
  homEquiv_comp g f := funext fun i ↦
    ((HopfAlgebra.pointsFunctor_map_eq_mapValue g _).trans
      (AlgHom.mapValue_mapValue _ _ _)).symm

variable {Q : Type v} [Group Q] (φ : ∀ R : CommAlgCat.{u} k, Q →* MulAut (𝐏[k, H].obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (x : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q x) = φ T q (𝐏[k, H].map f x))

/-- The tensor power of `H` corepresents the crossed cocycles of the free group, through their
values on the generators. -/
private def cocycleCorepresentableBy {n : ℕ} (θ : FreeGroup (Fin n) →* Q) :
    (crossedCocycleFunctor 𝐏[k, H] (fun R ↦ (φ R).comp θ)
      fun _ _ f γ x ↦ hφ f (θ γ) x).CorepresentableBy (CommAlgCat.of k (⨂[k] _ : Fin n, H)) :=
  (tupleCorepresentableBy n).ofIso (crossedCocycleFunctor.freeGroupIso _
    (fun R ↦ (φ R).comp θ) fun _ _ f γ x ↦ hφ f (θ γ) x).symm

/-- The point of the crossed cocycle with the values `x` on the generators is the evaluation at
`x`. -/
private theorem cocycleCorepresentableBy_symm_ofFreeGroup {n : ℕ} (θ : FreeGroup (Fin n) →* Q)
    (S : CommAlgCat.{u} k) (x : Fin n → 𝐏[k, H].obj S) :
    ((cocycleCorepresentableBy φ hφ θ).homEquiv (Y := S)).symm
        (CrossedCocycle.ofFreeGroup (α := (φ S).comp θ) x) =
      CommAlgCat.ofHom (tupleEval (S := S) x) :=
  ((tupleCorepresentableBy n).ofIso_homEquiv_symm_apply (crossedCocycleFunctor.freeGroupIso _
    (fun R ↦ (φ R).comp θ) fun _ _ f γ x ↦ hφ f (θ γ) x).symm _).trans <|
    congrArg ((tupleCorepresentableBy n).homEquiv (Y := S)).symm <|
      (crossedCocycleFunctor.freeGroupIso_hom_app_apply _ _ _ S _).trans
        (CrossedCocycle.freeGroupEquiv_ofFreeGroup (α := (φ S).comp θ) x)

/-- The action of `Spec H` on `n`-tuples of points by simultaneous conjugation in the semidirect
product with `Q`, on the component of `θ`. -/
def tupleAction {n : ℕ} (θ : FreeGroup (Fin n) →* Q) :
    NaturalAction k H (⨂[k] _ : Fin n, H) :=
  crossedCocycleFunctor.gaugeAction 𝐏[k, H] φ hφ (𝟙 _) θ (cocycleCorepresentableBy φ hφ θ)

/-- The point `g` moves the tuple `x` to the conjugate of `x` by `g⁻¹` in the semidirect product. -/
@[simp]
theorem tupleAction_act_tupleEval {n : ℕ} (θ : FreeGroup (Fin n) →* Q) (S : CommAlgCat.{u} k)
    (x : Fin n → 𝐏[k, H].obj S) (g : 𝐏[k, H].obj S) :
    (tupleAction φ hφ θ).act (tupleEval x) g =
      tupleEval fun i ↦ g⁻¹ * x i * (φ S (θ (FreeGroup.of i)) g⁻¹)⁻¹ := by
  have h := crossedCocycleFunctor.gaugeAction_act_homEquiv_symm 𝐏[k, H] φ hφ (𝟙 _) θ
    (cocycleCorepresentableBy φ hφ θ) (S := S)
    (CrossedCocycle.ofFreeGroup (α := (φ S).comp θ) x) g
  have h' : g⁻¹ • CrossedCocycle.ofFreeGroup (α := (φ S).comp θ) x =
      CrossedCocycle.ofFreeGroup (α := (φ S).comp θ)
        fun i ↦ g⁻¹ * x i * (φ S (θ (FreeGroup.of i)) g⁻¹)⁻¹ :=
    CrossedCocycle.smul_ofFreeGroup _ _
  have e₁ := congrArg CommAlgCat.Hom.hom
    (cocycleCorepresentableBy_symm_ofFreeGroup φ hφ θ S x)
  have e₂ := congrArg CommAlgCat.Hom.hom ((congrArg
    ((cocycleCorepresentableBy φ hφ θ).homEquiv (Y := S)).symm h').trans
      (cocycleCorepresentableBy_symm_ofFreeGroup φ hφ θ S _))
  exact (congrArg (fun p ↦ (tupleAction φ hφ θ).act p g) e₁).symm.trans (h.trans e₂)

omit [Group Q] in
/-- Each homomorphism from the tensor power is the evaluation at a tuple of points. -/
private theorem exists_tupleEval_eq {n : ℕ} {S : Type u} [CommRing S] [Algebra k S]
    (p : (⨂[k] _ : Fin n, H) →ₐ[k] S) :
    ∃ x : Fin n → WithConv (H →ₐ[k] S), tupleEval x = p :=
  ⟨fun i ↦ AlgHom.mapValue p (univTuple k H (Fin n) i), by
    rw [← comp_tupleEval, tupleEval_univTuple, AlgHom.comp_id]⟩

/-- The evaluation at a tuple of points determines the tuple. -/
private theorem tupleEval_injective {n : ℕ} {S : Type u} [CommRing S] [Algebra k S] :
    Function.Injective (tupleEval : (Fin n → WithConv (H →ₐ[k] S)) → _) := fun x y h ↦
  funext fun i ↦ by
    rw [← mapValue_tupleEval_univTuple x i, h, mapValue_tupleEval_univTuple]

/-- The reindexing of the coordinates of tuples commutes with the actions by conjugation. -/
theorem coact_fiberwiseMul {m n : ℕ} (g : Fin m → Fin n) {θ : FreeGroup (Fin m) →* Q}
    {θ' : FreeGroup (Fin n) →* Q} (h : ∀ i, θ' (.of (g i)) = θ (.of i)) (a : ⨂[k] _ : Fin m, H) :
    letI := (tupleAction φ hφ θ).toComoduleAlgebra
    letI := (tupleAction φ hφ θ').toComoduleAlgebra
    Comodule.coact (R := k) (C := H)
        (PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : Fin n ↦ H) g a) =
      Algebra.TensorProduct.map (PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : Fin n ↦ H) g)
        (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a) := by
  let f : (⨂[k] _ : Fin m, H) →ₐ[k] ⨂[k] _ : Fin n, H :=
    PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : Fin n ↦ H) g
  have hf (S : CommAlgCat.{u} k) (x : Fin n → WithConv (H →ₐ[k] S)) :
      (tupleEval x).comp f = tupleEval (x ∘ g) :=
    AlgHom.ext fun a ↦ tupleEval_fiberwiseMul g x a
  have hact (S : CommAlgCat.{u} k) (x : Fin n → 𝐏[k, H].obj S) (y : 𝐏[k, H].obj S) :
      (tupleAction φ hφ θ).act (tupleEval (x ∘ g)) y =
        tupleEval ((fun i ↦ y⁻¹ * x i * (φ S (θ' (.of i)) y⁻¹)⁻¹) ∘ g) :=
    (tupleAction_act_tupleEval φ hφ θ S (x ∘ g) y).trans
      (congrArg tupleEval (funext fun i ↦
        congrArg (fun q ↦ y⁻¹ * x (g i) * (φ S q y⁻¹)⁻¹) (h i).symm))
  -- The reindexing commutes with the actions on points with values in each algebra.
  have key (S : CommAlgCat.{u} k) (p : (⨂[k] _ : Fin n, H) →ₐ[k] S) (y : WithConv (H →ₐ[k] S)) :
      ((tupleAction φ hφ θ').act p y).comp f = (tupleAction φ hφ θ).act (p.comp f) y := by
    obtain ⟨x, rfl⟩ := exists_tupleEval_eq p
    rw [hf S x]
    exact (congrArg (·.comp f) (tupleAction_act_tupleEval φ hφ θ' S x y)).trans
      ((hf S _).trans (hact S x y).symm)
  have h₁ := key (.of k ((⨂[k] _ : Fin n, H) ⊗[k] H)) Algebra.TensorProduct.includeLeft
    (toConv Algebra.TensorProduct.includeRight)
  have h₂ := (tupleAction φ hφ θ).comp_act (Algebra.TensorProduct.map f (AlgHom.id k H))
    Algebra.TensorProduct.includeLeft (toConv Algebra.TensorProduct.includeRight)
  rw [Algebra.TensorProduct.map_comp_includeLeft, AlgHom.mapValue_apply, ofConv_toConv,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id] at h₂
  rw [NaturalAction.coact_toComoduleAlgebra, NaturalAction.coact_toComoduleAlgebra,
    NaturalAction.coactAlgHom_def, NaturalAction.coactAlgHom_def]
  exact AlgHom.congr_fun (h₁.trans h₂.symm) a

variable {Γ : Type w} [Group Γ] {η : Γ →* Q} (χ : InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] k)

/-- The character of the coinvariant functions on tuples that `χ` gives at the tuple `δ`. -/
private def tupleCharacter {n : ℕ} (δ : Fin n → Γ) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    coinvariants k H (⨂[k] _ : Fin n, H) →ₐ[k] k :=
  letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  (χ.comp (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift δ))).comp
    (cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) _
      (cocycleCorepresentableBy φ hφ (η.comp (FreeGroup.lift δ)))).symm.toAlgHom

/-- The evaluation at `x` agrees with the character of `χ` at `δ` exactly when the invariant
functions have the values of `χ` at `x`. -/
private theorem tupleEval_comp_val_eq_iff {n : ℕ} (δ : Fin n → Γ)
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
          (cocycleCorepresentableBy_symm_ofFreeGroup φ hφ θ (.of k k) x))
    rw [e.symm_apply_apply] at h₁
    refine h₁.symm.trans ((toCocycleInvariants_apply 𝐏[k, H] φ hφ θ f _ c).trans
      (congrArg (f.val (.of k k)) (funext fun i ↦ SemidirectProduct.ext ?_ ?_)))
    · exact (c.left_toSemidirectHom _).trans (CrossedCocycle.ofFreeGroup_of x i)
    · exact (c.right_toSemidirectHom _).trans (congrArg η FreeGroup.lift_apply_of)
  have hχ (f : invariants 𝐏[k, H] φ hφ n) :
      tupleCharacter φ hφ χ δ (e (toCocycleInvariants 𝐏[k, H] φ hφ θ f)) =
        χ (ι 𝐏[k, H] φ hφ η δ f) := by
    refine (congrArg (fun F ↦ χ (ιCocycle 𝐏[k, H] φ hφ η (FreeGroup.lift δ) F))
      (e.symm_apply_apply _)).trans (congrArg χ ?_)
    rw [ιCocycle_toCocycleInvariants, FreeGroup.lift_comp_of]
  refine ⟨fun h f ↦ (hx f).symm.trans ((AlgHom.congr_fun h _).trans (hχ f)),
    fun h ↦ AlgHom.ext fun a ↦ ?_⟩
  obtain ⟨F, rfl⟩ := e.surjective a
  obtain ⟨f, rfl⟩ := toCocycleInvariants_surjective 𝐏[k, H] φ hφ θ F
  exact (hx f).trans ((h f).trans (hχ f).symm)

/-- A tuple `x` of rational points is a closed representative of the character `χ` at the tuple `δ`
if its orbit under simultaneous conjugation is closed, and if the invariant functions have the
values of `χ` at `x`. -/
def IsClosedRepresentative {n : ℕ} (δ : Fin n → Γ) (x : Fin n → 𝐏[k, H].obj (.of k k)) : Prop :=
  letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  HasClosedOrbit H (tupleEval x) ∧
    ∀ f : invariants 𝐏[k, H] φ hφ n,
      f.val (.of k k) (fun i ↦ ⟨x i, η (δ i)⟩) = χ (ι 𝐏[k, H] φ hφ η δ f)

variable {φ hφ χ}

/-- The two conditions on a closed representative. -/
theorem isClosedRepresentative_iff {n : ℕ} {δ : Fin n → Γ} {x : Fin n → 𝐏[k, H].obj (.of k k)} :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    IsClosedRepresentative φ hφ χ δ x ↔ HasClosedOrbit H (tupleEval x) ∧
      ∀ f : invariants 𝐏[k, H] φ hφ n,
        f.val (.of k k) (fun i ↦ ⟨x i, η (δ i)⟩) = χ (ι 𝐏[k, H] φ hφ η δ f) :=
  Iff.rfl

/-- The condition on the invariant functions as an equality of characters of the coinvariants. -/
private theorem isClosedRepresentative_iff_comp_val_eq {n : ℕ} {δ : Fin n → Γ}
    {x : Fin n → 𝐏[k, H].obj (.of k k)} :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    IsClosedRepresentative φ hφ χ δ x ↔ HasClosedOrbit H (tupleEval x) ∧
      (tupleEval x).comp (coinvariants k H (⨂[k] _ : Fin n, H)).val = tupleCharacter φ hφ χ δ :=
  and_congr_right' (tupleEval_comp_val_eq_iff φ hφ χ δ x).symm

/-- If the invariant functions have the values of `χ` at `y`, then they have these values at each
reindexing of `y`. -/
private theorem forall_val_eq_comp {m n : ℕ} {δ : Fin n → Γ} {y : Fin n → 𝐏[k, H].obj (.of k k)}
    (hy : ∀ f : invariants 𝐏[k, H] φ hφ n,
      f.val (.of k k) (fun i ↦ ⟨y i, η (δ i)⟩) = χ (ι 𝐏[k, H] φ hφ η δ f)) (g : Fin m → Fin n)
    (f : invariants 𝐏[k, H] φ hφ m) :
    f.val (.of k k) (fun i ↦ ⟨y (g i), η (δ (g i))⟩) = χ (ι 𝐏[k, H] φ hφ η (δ ∘ g) f) := by
  rw [← ι_reindex, ← hy]
  exact (reindex_apply 𝐏[k, H] φ hφ g f _ fun i ↦ ⟨y i, η (δ i)⟩).symm

/-- The translate of the evaluation at `x` by `g` is the evaluation at the conjugate of `x` by
`g⁻¹`. -/
private theorem pointAct_tupleEval {n : ℕ} (δ : Fin n → Γ) (x : Fin n → 𝐏[k, H].obj (.of k k))
    (g : 𝐏[k, H].obj (.of k k)) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    (tupleEval x).pointAct g =
      tupleEval fun i ↦ g⁻¹ * x i * (φ (.of k k) (η (δ i)) g⁻¹)⁻¹ := by
  refine (NaturalAction.pointAct_toComoduleAlgebra _ _ g).trans
    ((tupleAction_act_tupleEval φ hφ _ (.of k k) x g).trans ?_)
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]

/-- The point `g⁻¹` fixes the evaluation at `x` exactly when the conjugation by `g` fixes `x`. -/
private theorem pointAct_inv_tupleEval_eq_iff {n : ℕ} (δ : Fin n → Γ)
    (x : Fin n → 𝐏[k, H].obj (.of k k)) (g : 𝐏[k, H].obj (.of k k)) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    (tupleEval x).pointAct g⁻¹ = tupleEval x ↔
      ∀ i, g * x i * (φ (.of k k) (η (δ i)) g)⁻¹ = x i := by
  have h := pointAct_tupleEval (φ := φ) (hφ := hφ) (η := η) δ x g⁻¹
  rw [inv_inv] at h
  exact (Eq.congr_left h).trans (tupleEval_injective.eq_iff.trans funext_iff)

/-- A conjugate of a tuple by a rational point is a closed representative exactly when the tuple
is. -/
@[simp]
theorem isClosedRepresentative_conj_iff {n : ℕ} {δ : Fin n → Γ} {x : Fin n → 𝐏[k, H].obj (.of k k)}
    (g : 𝐏[k, H].obj (.of k k)) :
    IsClosedRepresentative φ hφ χ δ (fun i ↦ g * x i * (φ (.of k k) (η (δ i)) g)⁻¹) ↔
      IsClosedRepresentative φ hφ χ δ x := by
  let := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  have h := pointAct_tupleEval (φ := φ) (hφ := hφ) (η := η) δ x g⁻¹
  rw [inv_inv] at h
  rw [isClosedRepresentative_iff_comp_val_eq, isClosedRepresentative_iff_comp_val_eq, ← h]
  refine and_congr (hasClosedOrbit_pointAct_iff _) (Eq.congr_left (AlgHom.ext fun a ↦ ?_))
  exact pointAct_apply_of_mem_coinvariants a.property _ _

end

noncomputable section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Group Q]
  {φ : ∀ R : CommAlgCat.{u} k, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (x : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q x) = φ T q (𝐏[k, H].map f x)}
  {Γ : Type w} [Group Γ] {η : Γ →* Q} (χ : InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] k)

/-- **Existence of closed representatives.** Let `Spec H` be a linearly reductive group of finite
type over an algebraically closed field `k`. Each character of the invariant word algebra has a
closed representative at each tuple in `Γ`. -/
theorem exists_isClosedRepresentative (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) {n : ℕ}
    (δ : Fin n → Γ) : ∃ x, IsClosedRepresentative φ hφ χ δ x := by
  let := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  obtain ⟨q, hq, hqχ⟩ := exists_hasClosedOrbit_comp_val_eq hH (tupleCharacter φ hφ χ δ)
  obtain ⟨x, rfl⟩ := exists_tupleEval_eq q
  exact ⟨x, isClosedRepresentative_iff_comp_val_eq.2 ⟨hq, hqχ⟩⟩

/-- The characters at `(δ, ε)` and at `δ` agree on the invariant functions of the first entries. -/
private theorem tupleCharacter_append_comp (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    {n m : ℕ} (δ : Fin n → Γ) (ε : Fin m → Γ)
    (f : (⨂[k] _ : Fin n, H) →ₐ[k] ⨂[k] _ : Fin (n + m), H)
    (hf : ∀ y : Fin (n + m) → 𝐏[k, H].obj (.of k k),
      (tupleEval y).comp f = tupleEval (y ∘ Fin.castAdd m)) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift (Fin.append δ ε)))).toComoduleAlgebra
    ∀ hco, (tupleCharacter φ hφ χ (Fin.append δ ε)).comp (coinvariantsMap (H := H) f hco) =
      tupleCharacter φ hφ χ δ := by
  let := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  let := (tupleAction φ hφ (η.comp (FreeGroup.lift (Fin.append δ ε)))).toComoduleAlgebra
  intro hco
  obtain ⟨y, hy⟩ := exists_isClosedRepresentative χ hH (Fin.append δ ε)
  have hy' := forall_val_eq_comp hy.2 (Fin.castAdd m)
  have hδ : Fin.append δ ε ∘ Fin.castAdd m = δ := funext (Fin.append_left δ ε)
  simp only [Fin.append_left, hδ] at hy'
  rw [← (tupleEval_comp_val_eq_iff φ hφ χ δ (y ∘ Fin.castAdd m)).2 hy',
    ← (isClosedRepresentative_iff_comp_val_eq.1 hy).2]
  exact AlgHom.ext fun a ↦ (congrArg (tupleEval y) (coe_coinvariantsMap f hco a)).trans
    (AlgHom.congr_fun (hf y) a)

variable {χ}

/-- **Uniqueness of closed representatives.** Let `Spec H` be a linearly reductive group of finite
type over an algebraically closed field `k`. Two closed representatives of a character at the same
tuple are conjugate by a rational point of `Spec H`. -/
theorem IsClosedRepresentative.exists_eq_mul_mul_inv
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) {n : ℕ} {δ : Fin n → Γ}
    {x y : Fin n → 𝐏[k, H].obj (.of k k)} (hx : IsClosedRepresentative φ hφ χ δ x)
    (hy : IsClosedRepresentative φ hφ χ δ y) :
    ∃ g : 𝐏[k, H].obj (.of k k), ∀ i, y i = g * x i * (φ (.of k k) (η (δ i)) g)⁻¹ := by
  let := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  rw [isClosedRepresentative_iff_comp_val_eq] at hx hy
  obtain ⟨g, hg⟩ := hx.1.exists_pointAct_eq hH hy.1 (hx.2.trans hy.2.symm)
  exact ⟨g⁻¹, congrFun (tupleEval_injective (hg.symm.trans (pointAct_tupleEval δ x g)))⟩

variable (χ)

/-- **Extremal tuple and unique extension.** Let `Spec H` be a linearly reductive group of finite
type over an algebraically closed field `k`, with an action of a group `Q`, and let `χ` be a
character of the invariant word algebra of `η : Γ →* Q`. There are a tuple `δ` in `Γ` and a closed
representative `x` of `χ` at `δ` such that, for each tuple `ε` in `Γ`, exactly one tuple `y` makes
`(x, y)` a closed representative at `(δ, ε)`. Each rational point of `Spec H` that fixes `x` under
the conjugation in the semidirect product also fixes this tuple `y`. -/
theorem exists_forall_existsUnique_isClosedRepresentative_append
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    ∃ (n : ℕ) (δ : Fin n → Γ) (x : Fin n → 𝐏[k, H].obj (.of k k)),
      IsClosedRepresentative φ hφ χ δ x ∧ ∀ (m : ℕ) (ε : Fin m → Γ),
        (∃! y, IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x y)) ∧
          ∀ y, IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x y) →
            ∀ g : 𝐏[k, H].obj (.of k k),
              (∀ i, g * x i * (φ (.of k k) (η (δ i)) g)⁻¹ = x i) →
                ∀ j, g * y j * (φ (.of k k) (η (ε j)) g)⁻¹ = y j := by
  let (c : Σ n, Fin n → Γ) : ComoduleAlgebra k H (⨂[k] _ : Fin c.1, H) :=
    (tupleAction φ hφ (η.comp (FreeGroup.lift c.2))).toComoduleAlgebra
  have : Nonempty (Σ n, Fin n → Γ) := ⟨⟨0, Fin.elim0⟩⟩
  obtain ⟨⟨n, δ⟩, q, hq, hqχ, key⟩ := exists_forall_existsUnique_hasClosedOrbit_comp_eq
    (A := fun c : Σ n, Fin n → Γ ↦ ⨂[k] _ : Fin c.1, H) hH fun c ↦ tupleCharacter φ hφ χ c.2
  obtain ⟨x, rfl⟩ : ∃ x : Fin n → 𝐏[k, H].obj (.of k k), tupleEval x = q := exists_tupleEval_eq q
  refine ⟨n, δ, x, isClosedRepresentative_iff_comp_val_eq.2 ⟨hq, hqχ⟩, fun m ε ↦ ?_⟩
  -- The restriction of tuples to the first `n` entries.
  let f : (⨂[k] _ : Fin n, H) →ₐ[k] ⨂[k] _ : Fin (n + m), H :=
    PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : Fin (n + m) ↦ H) (Fin.castAdd m)
  have hf (y : Fin (n + m) → 𝐏[k, H].obj (.of k k)) :
      (tupleEval y).comp f = tupleEval (y ∘ Fin.castAdd m) :=
    AlgHom.ext fun a ↦ tupleEval_fiberwiseMul (Fin.castAdd m) y a
  have hco := coact_fiberwiseMul φ hφ (Fin.castAdd m) (θ := η.comp (FreeGroup.lift δ))
    (θ' := η.comp (FreeGroup.lift (Fin.append δ ε))) fun i ↦ by simp
  obtain ⟨⟨r, ⟨⟨hr, hrχ⟩, hrx⟩, hu⟩, hstab⟩ :=
    key ⟨n + m, Fin.append δ ε⟩ f hco (tupleCharacter_append_comp χ hH δ ε f hf hco)
  have happ (y : Fin m → 𝐏[k, H].obj (.of k k)) :
      (tupleEval (Fin.append x y)).comp f = tupleEval x :=
    (hf _).trans (congrArg tupleEval (funext (Fin.append_left x y)))
  refine ⟨?_, fun y hy g hg j ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_tupleEval_eq r
    have hz : Fin.append x (z ∘ Fin.natAdd n) = z := by
      rw [← tupleEval_injective ((hf z).symm.trans hrx)]
      exact Fin.append_castAdd_natAdd
    refine ⟨z ∘ Fin.natAdd n, ?_, fun y hy ↦ ?_⟩
    · exact (congrArg (IsClosedRepresentative φ hφ χ (Fin.append δ ε)) hz).mpr
        (isClosedRepresentative_iff_comp_val_eq.2 ⟨hr, hrχ⟩)
    · have h := tupleEval_injective
        (hu _ ⟨isClosedRepresentative_iff_comp_val_eq.1 hy, happ y⟩)
      exact funext fun j ↦ (Fin.append_right x y j).symm.trans (congrFun h _)
  · obtain ⟨hy₁, hy₂⟩ := isClosedRepresentative_iff_comp_val_eq.1 hy
    have h := (pointAct_inv_tupleEval_eq_iff _ _ g).1 <|
      hstab _ hy₁ hy₂ (happ y) g⁻¹ ((pointAct_inv_tupleEval_eq_iff δ x g).2 hg)
    simpa only [Fin.append_right] using h (Fin.natAdd n j)

end

end TauCeti.InvariantWordAlgebra
