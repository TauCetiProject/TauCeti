/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Character
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ClosedOrbit
public import TauCeti.AlgebraicGeometry.Quotient.Character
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

* `TauCeti.InvariantWordAlgebra.IsClosedRepresentative`: a tuple of rational points has a closed
  orbit, and the invariant functions have the values of `χ` at it.

## Main results

* `TauCeti.InvariantWordAlgebra.isClosedRepresentative_iff_hasClosedGaugeOrbit`: the condition on
  the orbit in terms of the crossed cocycle of a free group.
* `TauCeti.InvariantWordAlgebra.isClosedRepresentative_evalCocycle_iff`: the values of a crossed
  cocycle `c` at a tuple are a closed representative of the evaluation at `c` if and only if they
  have a closed orbit.

Let `G` be geometrically reductive over a field `k`. The other results assume that
`k` is algebraically closed and that `G` is of finite type.

* `AlgHom.exists_isClosedRepresentative`: each tuple `δ` in `Γ` has a closed
  representative.
* `TauCeti.InvariantWordAlgebra.IsClosedRepresentative.exists_eq_mul_mul_inv`: over this field, two
  closed representatives of the same character at a tuple are conjugate by a rational point of `G`.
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
open TauCeti.crossedCocycleFunctor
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

/-- A tuple `x` is a closed representative at `δ` exactly when the crossed cocycle of the free group
with the values `x` has a closed gauge orbit, and the invariant functions have the values of `χ` at
`x`. The homomorphism `θ` with the values `η (δ i)` is a variable, so that the criterion applies to
each form of this homomorphism. -/
theorem isClosedRepresentative_iff_hasClosedGaugeOrbit {n : ℕ} {δ : Fin n → Γ}
    {x : Fin n → 𝐏[k, H].obj (.of k k)} {θ : FreeGroup (Fin n) →* Q}
    (hθ : η.comp (FreeGroup.lift δ) = θ) :
    IsClosedRepresentative φ hφ χ δ x ↔
      HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _) (θ := θ) (CrossedCocycle.ofFreeGroup x) ∧
        ∀ f : invariants 𝐏[k, H] φ hφ n,
          f.val (.of k k) (fun i ↦ ⟨x i, η (δ i)⟩) = χ (ι 𝐏[k, H] φ hφ η δ f) := by
  subst hθ
  exact isClosedRepresentative_iff.trans
    (and_congr_left' (hasClosedOrbit_tupleEval_iff φ hφ _ x))

/-- The values of a crossed cocycle `c` at a tuple `δ` are a closed representative of the evaluation
at `c` exactly when they have a closed orbit. -/
theorem isClosedRepresentative_evalCocycle_iff {c : CrossedCocycle ((φ (.of k k)).comp η)} {n : ℕ}
    {δ : Fin n → Γ} :
    IsClosedRepresentative φ hφ (evalCocycle c) δ (fun i ↦ c (δ i)) ↔
      HasClosedGaugeOrbit 𝐏[k, H] φ hφ (𝟙 _) (θ := η.comp (FreeGroup.lift δ))
        (c.comap (FreeGroup.lift δ)) := by
  have hc : c.comap (FreeGroup.lift δ) = CrossedCocycle.ofFreeGroup fun i ↦ c (δ i) :=
    (c.comap_eq_ofFreeGroup _).trans <| by simp only [FreeGroup.lift_apply_of]
  rw [isClosedRepresentative_iff_hasClosedGaugeOrbit rfl, hc]
  refine and_iff_left fun f ↦ ?_
  rw [evalCocycle_ι]
  exact congrArg (f.val (.of k k)) (funext fun i ↦ SemidirectProduct.ext
    (c.left_toSemidirectHom (δ i)).symm (c.right_toSemidirectHom (δ i)).symm)

/-- The condition on the invariant functions as an equality of characters of the coinvariants. -/
private theorem isClosedRepresentative_iff_comp_val_eq {n : ℕ} {δ : Fin n → Γ}
    {x : Fin n → 𝐏[k, H].obj (.of k k)} :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    IsClosedRepresentative φ hφ χ δ x ↔ HasClosedOrbit H (tupleEval x) ∧
      (tupleEval x).comp (coinvariants k H (⨂[k] _ : Fin n, H)).val =
        tupleCharacter (B := k) φ hφ χ δ :=
  and_congr_right' (tupleEval_comp_val_eq_iff (S := .of k k) φ hφ χ δ x).symm

/-- A conjugate of a tuple by a rational point is a closed representative exactly when the tuple
is. -/
@[simp]
theorem _root_.WithConv.isClosedRepresentative_conj_iff {n : ℕ} {δ : Fin n → Γ}
    {x : Fin n → 𝐏[k, H].obj (.of k k)}
    (g : 𝐏[k, H].obj (.of k k)) :
    IsClosedRepresentative φ hφ χ δ (fun i ↦ g * x i * (φ (.of k k) (η (δ i)) g)⁻¹) ↔
      IsClosedRepresentative φ hφ χ δ x := by
  let := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
  have h := pointAct_tupleEval (φ := φ) (hφ := hφ) (η := η) δ x g⁻¹
  rw [inv_inv] at h
  rw [isClosedRepresentative_iff_comp_val_eq, isClosedRepresentative_iff_comp_val_eq]
  refine and_congr ?_ ?_
  · rw [← h]
    -- The point functor evaluates to convolution points at the base algebra.
    exact WithConv.hasClosedOrbit_pointAct_iff (R := k) (H := H) (q := tupleEval x) g⁻¹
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
  obtain ⟨q, hq, hqχ⟩ :=
    exists_hasClosedOrbit_comp_val_eq hH (tupleCharacter (B := k) φ hφ χ δ)
  obtain ⟨x, rfl⟩ := tupleEval_surjective q
  exact ⟨x, isClosedRepresentative_iff_comp_val_eq.2 ⟨hq, hqχ⟩⟩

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
  obtain ⟨g, hg⟩ := HasClosedOrbit.exists_pointAct_eq hH hx.1 hy.1 (hx.2.trans hy.2.symm)
  rw [pointAct_tupleEval (φ := φ) (hφ := hφ) (η := η) δ x g] at hg
  exact ⟨g⁻¹, fun i ↦ congrFun (tupleEval_injective hg).symm i⟩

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
    (A := fun c : Σ n, Fin n → Γ ↦ ⨂[k] _ : Fin c.1, H) hH fun c ↦
      tupleCharacter (B := k) φ hφ χ c.2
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
    key ⟨n + m, Fin.append δ ε⟩ f hco
      (tupleCharacter_comp_coinvariantsMap_fiberwiseMul (B := k) φ hφ χ δ (Fin.append δ ε)
        (Fin.castAdd m) (funext (Fin.append_left δ ε)) hco)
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
