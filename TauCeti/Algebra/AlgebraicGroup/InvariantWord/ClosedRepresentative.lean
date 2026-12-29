/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple.Semidirect
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ClosedOrbit
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
public import TauCeti.AlgebraicGeometry.Quotient.Character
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

* `TauCeti.InvariantWordAlgebra.tupleCharacter`: the character on the coinvariants at a tuple.
* `TauCeti.InvariantWordAlgebra.IsClosedRepresentative`: a tuple of rational points has a closed
  orbit, and the invariant functions have the values of `χ` at it.

## Main results

The formula `tupleCharacter_apply` and the criterion `tupleEval_comp_val_eq_iff` compare the
character with invariant evaluations before imposing any closedness condition.

Let `k` be an algebraically closed field, and let `G` be geometrically reductive of finite type.

* `AlgHom.exists_isClosedRepresentative`: each tuple `δ` in `Γ` has a closed
  representative.
* `TauCeti.InvariantWordAlgebra.IsClosedRepresentative.exists_eq_mul_mul_inv`: it is unique up to
  conjugation by a rational point of `G`.
* `AlgHom.exists_forall_existsUnique_isClosedRepresentative_append`: some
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

/-- The orbit of a tuple is closed precisely when its free cocycle has closed gauge orbit. -/
theorem hasClosedOrbit_tupleEval_iff {n : ℕ} (θ : FreeGroup (Fin n) →* Q)
    (x : Fin n → 𝐏[k, H].obj (.of k k)) :
    letI := (tupleAction φ hφ θ).toComoduleAlgebra
    HasClosedOrbit H (tupleEval x) ↔
      crossedCocycleFunctor.HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _)
        (CrossedCocycle.ofFreeGroup (α := (φ (.of k k)).comp θ) x) := by
  let := (tupleAction φ hφ θ).toComoduleAlgebra
  rw [hasClosedOrbit_iff]
  symm
  apply crossedCocycleFunctor.hasClosedGaugeOrbit_iff 𝐏[k, H] φ hφ (𝟙 _)
    (cocycleCorepresentableBy φ hφ θ)
  rw [cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup]
  exact (tupleEval x).toUnit_comp_toSection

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
  rw [isClosedRepresentative_iff_comp_val_eq, isClosedRepresentative_iff_comp_val_eq]
  refine and_congr ?_ ?_
  · let θ := η.comp (FreeGroup.lift δ)
    rw [hasClosedOrbit_tupleEval_iff φ hφ θ, hasClosedOrbit_tupleEval_iff φ hφ θ]
    have hg := crossedCocycleFunctor.hasClosedGaugeOrbit_smul_iff 𝐏[k, H] φ hφ (𝟙 _) g
      (c := CrossedCocycle.ofFreeGroup (α := (φ (.of k k)).comp θ) x)
    -- The component of the identity natural transformation acts by the point itself.
    change crossedCocycleFunctor.HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _)
      (g • CrossedCocycle.ofFreeGroup (α := (φ (.of k k)).comp θ) x) ↔ _ at hg
    simpa only [CrossedCocycle.smul_ofFreeGroup, θ, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of] using hg
  · rw [← h]
    exact Eq.congr_left (AlgHom.ext fun a ↦ pointAct_apply_of_mem_coinvariants a.property _ _)

end

noncomputable section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Group Q]
  {φ : ∀ R : CommAlgCat.{u} k, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (x : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q x) = φ T q (𝐏[k, H].map f x)}
  {Γ : Type w} [Group Γ] {η : Γ →* Q} (χ : InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] k)

/-- **Existence of closed representatives.** Let `Spec H` be a geometrically reductive group of
finite type over an algebraically closed field `k`. Each character of the invariant word algebra
has a closed representative at each tuple in `Γ`. -/
theorem _root_.AlgHom.exists_isClosedRepresentative
    (hH : Bialgebra.IsGeometricallyReductive k H) {n : ℕ}
    (δ : Fin n → Γ) : ∃ x, IsClosedRepresentative φ hφ χ δ x := by
  let := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  obtain ⟨q, hq, hqχ⟩ := exists_hasClosedOrbit_comp_val_eq hH (tupleCharacter φ hφ χ δ)
  obtain ⟨x, rfl⟩ := tupleEval_surjective q
  exact ⟨x, isClosedRepresentative_iff_comp_val_eq.2 ⟨hq, hqχ⟩⟩

/-- The characters at `(δ, ε)` and at `δ` agree on the invariant functions of the first entries. -/
private theorem tupleCharacter_append_comp (hH : Bialgebra.IsGeometricallyReductive k H)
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
  obtain ⟨y, hy⟩ := AlgHom.exists_isClosedRepresentative χ hH (Fin.append δ ε)
  have hy' := forall_val_eq_comp hy.2 (Fin.castAdd m)
  have hδ : Fin.append δ ε ∘ Fin.castAdd m = δ := funext (Fin.append_left δ ε)
  simp only [Fin.append_left, hδ] at hy'
  rw [← (tupleEval_comp_val_eq_iff φ hφ χ δ (y ∘ Fin.castAdd m)).2 hy',
    ← (isClosedRepresentative_iff_comp_val_eq.1 hy).2]
  exact AlgHom.ext fun a ↦ (congrArg (tupleEval y) (coe_coinvariantsMap f hco a)).trans
    (AlgHom.congr_fun (hf y) a)

variable {χ}

/-- **Uniqueness of closed representatives.** Let `Spec H` be a geometrically reductive group of
finite type over an algebraically closed field `k`. Two closed representatives of a character at
the same tuple are conjugate by a rational point of `Spec H`. -/
theorem IsClosedRepresentative.exists_eq_mul_mul_inv
    (hH : Bialgebra.IsGeometricallyReductive k H) {n : ℕ} {δ : Fin n → Γ}
    {x y : Fin n → 𝐏[k, H].obj (.of k k)} (hx : IsClosedRepresentative φ hφ χ δ x)
    (hy : IsClosedRepresentative φ hφ χ δ y) :
    ∃ g : 𝐏[k, H].obj (.of k k), ∀ i, y i = g * x i * (φ (.of k k) (η (δ i)) g)⁻¹ := by
  let := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  rw [isClosedRepresentative_iff_comp_val_eq] at hx hy
  let θ := η.comp (FreeGroup.lift δ)
  have hval (F : cocycleInvariants 𝐏[k, H] φ hφ θ) :
      F.val (.of k k) (CrossedCocycle.ofFreeGroup x) =
        F.val (.of k k) (CrossedCocycle.ofFreeGroup y) := by
    let e : cocycleInvariants 𝐏[k, H] φ hφ θ ≃ₐ[k] coinvariants k H (⨂[k] _ : Fin n, H) :=
      cocycleInvariantsEquiv 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ
        (cocycleCorepresentableBy φ hφ θ)
    obtain ⟨a, rfl⟩ := e.symm.surjective F
    have he (z : Fin n → 𝐏[k, H].obj (.of k k)) :
        (e.symm a).val (.of k k) (CrossedCocycle.ofFreeGroup z) = tupleEval z a.val :=
      (cocycleInvariantsEquiv_symm_apply 𝐏[k, H] φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) θ
        (cocycleCorepresentableBy φ hφ θ) (.of k k) (CrossedCocycle.ofFreeGroup z) a).trans
        (congrArg (fun p : CommAlgCat.of k (⨂[k] _ : Fin n, H) ⟶ .of k k ↦ p.hom a.val)
          (cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup φ hφ θ (.of k k) z))
    exact (he x).trans ((AlgHom.congr_fun (hx.2.trans hy.2.symm) a).trans (he y).symm)
  obtain ⟨g, hg⟩ := exists_smul_eq_of_forall_val_eq hH (fun _ ↦ Function.surjective_id)
    ((hasClosedOrbit_tupleEval_iff φ hφ θ x).1 hx.1)
    ((hasClosedOrbit_tupleEval_iff φ hφ θ y).1 hy.1) hval
  rw [CrossedCocycle.smul_ofFreeGroup] at hg
  refine ⟨g, fun i ↦ ?_⟩
  simpa only [CrossedCocycle.ofFreeGroup_of, θ, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    using DFunLike.congr_fun hg.symm (FreeGroup.of i)

variable (χ)

/-- **Extremal tuple and unique extension.** Let `Spec H` be a geometrically reductive group of
finite type over an algebraically closed field `k`, with an action of a group `Q`, and let `χ` be
a character of the invariant word algebra of `η : Γ →* Q`. There are a tuple `δ` in `Γ` and a
closed representative `x` of `χ` at `δ` such that, for each tuple `ε` in `Γ`, exactly one tuple
`y` makes `(x, y)` a closed representative at `(δ, ε)`. Each rational point of `Spec H` that fixes
`x` under the conjugation in the semidirect product also fixes this tuple `y`. -/
theorem _root_.AlgHom.exists_forall_existsUnique_isClosedRepresentative_append
    (hH : Bialgebra.IsGeometricallyReductive k H) :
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
  obtain ⟨x, rfl⟩ : ∃ x : Fin n → 𝐏[k, H].obj (.of k k), tupleEval x = q := tupleEval_surjective q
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
  · obtain ⟨z, rfl⟩ := tupleEval_surjective r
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
