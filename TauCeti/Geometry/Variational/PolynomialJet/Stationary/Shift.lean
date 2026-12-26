/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Stationary.Basic
public import TauCeti.Geometry.Variational.PolynomialJet.Substitution
import TauCeti.RingTheory.Derivation.Shift

/-!
# First-order changes of fields

The substitution `uᵃ ↦ uᵃ + cₐ Dᵢuᵃ` acts independently on each field component.
Its transpose sends a source `qₐ` to `qₐ - cₐ Dᵢqₐ` for the coordinate density.
An entry `cₐ = 0` leaves the corresponding component unchanged. The formulas hold
over an arbitrary commutative ring.

At a given field the substituted density is stationary exactly when each transformed
Euler source lies in the kernel of its transpose. The converse for all fields and
densities holds precisely when each operator `1 - cₐ δᵢ` has zero kernel.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι α B : Type*}

section

variable [CommSemiring R]

/-- Add a constant multiple of the first jet in direction `i` to each field component. -/
def derivativeShift (i : ι) (c : α → R) (a : α) : PolynomialJet R ι α :=
  X (Sum.inr (a, 0)) + c a • X (Sum.inr (a, Finsupp.single i 1))

theorem derivativeShift_apply (i : ι) (c : α → R) (a : α) :
    derivativeShift i c a =
      X (Sum.inr (a, 0)) + c a • X (Sum.inr (a, Finsupp.single i 1)) := by
  rw [derivativeShift]

theorem derivativeShift_mem_stage (i : ι) (c : α → R) (a : α) :
    derivativeShift i c a ∈ stage R ι α 1 :=
  add_mem (X_field_mem_stage _ _ _ (by simp))
    ((stage R ι α 1).smul_mem (X_field_mem_stage _ _ _ (by simp)) _)

@[simp]
theorem derivativeShift_zero (i : ι) (a : α) :
    derivativeShift i (0 : α → R) a = X (Sum.inr (a, 0)) := by
  simp [derivativeShift]

variable [Fintype ι]
variable [CommSemiring B] [Algebra R B]
  (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
  (x : ι → B) (f : α → B)

@[simp]
theorem fieldEval_derivativeShift (i : ι) (c : α → R) (a : α) :
    fieldEval δ hδ x f (derivativeShift i c a) = f a + c a • δ i (f a) := by
  classical
  simp [derivativeShift, Finsupp.coe_single]

end

variable [CommRing R] [Fintype ι]

@[simp]
theorem substitution_derivativeShift_zero (i : ι) :
    substitution (derivativeShift i (0 : α → R)) = AlgHom.id R _ := by
  rw [show derivativeShift i (0 : α → R) = _ from funext (derivativeShift_zero i),
    substitution_X]

/-- Variations are shifted by the same first-order operator as the fields. -/
@[simp]
theorem evolutionaryDeriv_derivativeShift (Q : α → PolynomialJet R ι α)
    (i : ι) (c : α → R) (a : α) :
    evolutionaryDeriv Q (derivativeShift i c a) = Q a + c a • totalDeriv i (Q a) := by
  simp [derivativeShift]

/-- The transpose has no off-diagonal terms. On the diagonal the derivative changes sign. -/
@[simp]
theorem linearizationTranspose_derivativeShift [DecidableEq α] (i : ι) (c : α → R)
    (a b : α) (p : PolynomialJet R ι α) :
    linearizationTranspose (derivativeShift i c b) a p =
      if a = b then p - c a • totalDeriv i p else 0 := by
  by_cases h : a = b
  · subst b
    simp [derivativeShift, sub_eq_add_neg]
  · simp [derivativeShift, h]

/-- The Euler source of the pulled-back density is the transpose applied to the
substituted Euler source. This can have one more derivative than the latter. -/
theorem euler_substitution_derivativeShift (i : ι) (c : α → R) (a : α)
    (L : PolynomialJet R ι α) :
    euler a (substitution (derivativeShift i c) L) =
      substitution (derivativeShift i c) (euler a L) -
        c a • totalDeriv i (substitution (derivativeShift i c) (euler a L)) := by
  classical
  rw [euler_substitution, finsum_eq_single _ a]
  · simp
  · intro b hb
    simp [Ne.symm hb]

/-- The quadratic density `xᵢ uᵃ Dᵢuᵃ` has Euler source `-uᵃ` on the selected field.
This realizes the negative identity in any characteristic, even when the Euler
expression of the square vanishes. -/
theorem euler_X_base_mul_X_field_mul_totalDeriv [DecidableEq α] (i : ι) (a d : α) :
    euler d (X (Sum.inl i) * X (Sum.inr (a, 0)) *
      totalDeriv i (X (Sum.inr (a, 0))) : PolynomialJet R ι α) =
      if d = a then -X (Sum.inr (a, 0)) else 0 := by
  rw [euler_mul, linearizationTranspose_mul, linearizationTranspose_totalDeriv]
  by_cases h : d = a
  · subst d
    simp [Derivation.leibniz]
  · simp [h]

section

variable [CommSemiring B] [Algebra R B]
  (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
  (x : ι → B) (f : α → B)

/-- Evaluating a shifted expression at `f` equals evaluating the original expression
at the field with components `fᵃ + cₐ δᵢ fᵃ`. No coordinate identities are needed. -/
@[simp]
theorem fieldEval_substitution_derivativeShift (i : ι) (c : α → R)
    (p : PolynomialJet R ι α) :
    fieldEval δ hδ x f (substitution (derivativeShift i c) p) =
      fieldEval δ hδ x (fun a ↦ f a + c a • δ i (f a)) p := by
  have h : (fieldEval δ hδ x f).comp (substitution (derivativeShift i c)) =
      fieldEval δ hδ x (fun a ↦ f a + c a • δ i (f a)) := by
    refine MvPolynomial.algHom_ext ?_
    rintro (j | ⟨a, K⟩)
    · simp
    · classical
      simp [derivativeShift, add_comm (Finsupp.single i 1), FunLike.coe_add,
        Finsupp.coe_single, multiIndexDeriv_add_single]
  exact DFunLike.congr_fun h p

end

variable [DecidableEq ι] [CommRing B] [Algebra R B]
  (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
  (x : ι → B) (f : α → B)

/-- The Euler source of the substituted density at `f` is `q - cₐ δᵢ q`, where `q`
is the original Euler source evaluated at the shifted field. -/
theorem fieldEval_euler_substitution_derivativeShift
    (i : ι) (hx : ∀ j, δ i (x j) = if i = j then 1 else 0)
    (c : α → R) (a : α) (L : PolynomialJet R ι α) :
    fieldEval δ hδ x f (euler a (substitution (derivativeShift i c) L)) =
      let q := fieldEval δ hδ x (fun b ↦ f b + c b • δ i (f b)) (euler a L)
      q - c a • δ i q := by
  rw [euler_substitution_derivativeShift, map_sub, map_smul,
    ← apply_fieldEval _ _ _ _ i (fun j ↦ by
      rw [hx]
      by_cases h : i = j <;> simp [h]), fieldEval_substitution_derivativeShift]

variable {δ hδ x f}

/-- Stationarity of the pullback tests membership in the kernel of the transpose on
each component. The coordinate identity `δ i (x j) = [i = j]` is needed for every
coordinate `x j` and only for the derivation `δ i`. -/
theorem isStationary_substitution_derivativeShift_iff (i : ι)
    (hx : ∀ j, δ i (x j) = if i = j then 1 else 0) (c : α → R)
    (L : PolynomialJet R ι α) :
    IsStationary δ hδ x f (substitution (derivativeShift i c) L) ↔
      ∀ a, let q := fieldEval δ hδ x (fun b ↦ f b + c b • δ i (f b)) (euler a L)
           q - c a • δ i q = 0 := by
  rw [isStationary_iff]
  simp only [fieldEval_euler_substitution_derivativeShift _ _ _ _ i hx]

/-- The stationary converse for all densities and fields holds exactly when every
operator `1 - cₐ δᵢ` has zero kernel. -/
theorem forall_isStationary_substitution_derivativeShift_iff (i : ι)
    (hx : ∀ j, δ i (x j) = if i = j then 1 else 0) (c : α → R) :
    (∀ (f : α → B) (L : PolynomialJet R ι α),
      IsStationary δ hδ x f (substitution (derivativeShift i c) L) →
        IsStationary δ hδ x (fun d ↦ f d + c d • δ i (f d)) L) ↔
      ∀ (a : α) (q : B), q - c a • δ i q = 0 → q = 0 := by
  classical
  constructor
  · intro h a q hq
    by_contra hn
    obtain ⟨p, hp, hdp, u, hu⟩ := (δ i).exists_ne_zero_mem_range_add_smul
      (show δ i (x i) = 1 by simp [hx]) (sub_eq_zero.mp hq) hn
    -- One first-order quadratic test density per component suffices.
    let v : PolynomialJet R ι α := X (Sum.inr (a, 0))
    let L := X (Sum.inl i) * v * totalDeriv i v
    let g := fun d ↦ u + c d • δ i u
    have he (d : α) : fieldEval δ hδ x g (euler d L) = if d = a then -p else 0 := by
      dsimp only [L, v]
      rw [euler_X_base_mul_X_field_mul_totalDeriv]
      by_cases hd : d = a <;> simp [hd, g, hu]
    have hs : IsStationary δ hδ x (fun _ ↦ u) (substitution (derivativeShift i c) L) := by
      rw [isStationary_substitution_derivativeShift_iff i hx]
      intro d
      change fieldEval δ hδ x g (euler d L) - c d • δ i (fieldEval δ hδ x g (euler d L)) = 0
      rw [he]
      by_cases hd : d = a <;> simp [hd, ← hdp]
    have ho := h (fun _ ↦ u) L hs
    rw [isStationary_iff] at ho
    apply hp
    have h0 : fieldEval δ hδ x g (euler a L) = 0 := ho a
    simpa [he] using h0
  · intro h g L hs
    rw [isStationary_substitution_derivativeShift_iff i hx] at hs
    rw [isStationary_iff]
    exact fun a ↦ h a _ (hs a)

end

end TauCeti.PolynomialJet
