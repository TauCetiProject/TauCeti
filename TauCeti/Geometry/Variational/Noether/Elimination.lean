/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Noether.Triangular
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.LinearAlgebra.Pi

/-!
# Elimination over a coefficient ring

The commutative coefficient ring `S` is typically a finite jet stage. An embedding into
the differential algebra identifies the finite lists of equations
and coefficient jets. Each transformed dependent row is exactly a derivative of the
original transpose. Vanishing of the latter gives a reconstruction map, linear over
the coefficient ring, from the independent equations alone. No differential operator on
the coefficient ring is required.
-/

public section

open Finset

noncomputable section

namespace TauCeti.Noether

variable {ι γ δ S R A : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

section Data

variable [CommSemiring R] [CommSemiring A] [Algebra R A] [Semiring S]

/-- The data seen in the ambient differential algebra. Equations are needed through
order `q` and coefficients only through order strictly below `q`. -/
structure IsProlongation (d : ι → Derivation R A A)
    (hd : ∀ i j, Commute (d i : Module.End R A) (d j))
    (c : Coefficients ι γ δ A) (E : γ ⊕ δ → A) (f : S →+* A)
    (C : CoefficientIndex ι q → Coefficients ι γ δ S) (v : Slot ι γ δ q → S) : Prop where
  /-- All derivatives of every equation in the truncation. -/
  equation (l : γ ⊕ δ) (I : ↥(multiIndicesLE ι q)) :
    f (v (l, I)) = multiIndexDeriv d hd I.val (E l)
  /-- Derivatives of the first-order coefficients. -/
  first (I : CoefficientIndex ι q) (a : γ) (i : ι) (b : δ) :
    f ((C I).first a i b) = multiIndexDeriv d hd I.val (c.first a i b)
  /-- Derivatives of the undifferentiated coefficients. -/
  lower (I : CoefficientIndex ι q) (a : γ) (l : γ ⊕ δ) :
    f ((C I).lower a l) = multiIndexDeriv d hd I.val (c.lower a l)

variable {d : ι → Derivation R A A} {hd : ∀ i j, Commute (d i : Module.End R A) (d j)}
  {c : Coefficients ι γ δ A} {E : γ ⊕ δ → A} {f : S →+* A}
  {C : CoefficientIndex ι q → Coefficients ι γ δ S} {v : Slot ι γ δ q → S}

/-- An injective map into the ambient algebra determines both truncated families. -/
theorem IsProlongation.unique {C' : CoefficientIndex ι q → Coefficients ι γ δ S}
    {v' : Slot ι γ δ q → S} (h : IsProlongation d hd c E f C v)
    (h' : IsProlongation d hd c E f C' v') (hf : Function.Injective f) :
    C = C' ∧ v = v' := by
  constructor
  · funext I
    apply Coefficients.ext
    · funext a i b
      exact hf ((h.first I a i b).trans (h'.first I a i b).symm)
    · funext a l
      exact hf ((h.lower I a l).trans (h'.lower I a l).symm)
  · funext s
    obtain ⟨l, I⟩ := s
    exact hf ((h.equation l I).trans (h'.equation l I).symm)

private theorem map_entry (h : IsProlongation d hd c E f C v) (l : γ ⊕ δ)
    (I : ι → ℕ) (hI : ∑ i, I i ≤ q) :
    f (entry q l I v) = multiIndexDeriv d hd I (E l) := by
  rw [entry_apply, dite_eq_left (mem_multiIndicesLE.mpr hI)]
  exact h.equation l _

end Data

variable [CommRing S]

section

variable [CommSemiring R] [CommRing A] [Algebra R A] [Fintype γ] [Fintype δ]

variable {d : ι → Derivation R A A} {hd : ∀ i j, Commute (d i : Module.End R A) (d j)}
  {c : Coefficients ι γ δ A} {E : γ ⊕ δ → A} {f : S →+* A}
  {C : CoefficientIndex ι q → Coefficients ι γ δ S} {v : Slot ι γ δ q → S}

/-- The signed dependent rows compute the prolonged transpose, with no equations assumed. -/
theorem IsProlongation.map_normalForm (h : IsProlongation d hd c E f C v)
    (t : ι) (a : γ) (J : ι → ℕ) (hJ : ∑ i, J i < q) :
    f (normalForm t q C v (.inl a, raiseIndex t J hJ)) =
      multiIndexDeriv d hd J (transpose t d c E a) := by
  have hk (K : ι → ℕ) (hK : K ∈ Iic J) : ∑ i, K i < q :=
    lt_of_le_of_lt (sum_le_sum fun i _ ↦ mem_Iic.mp hK i) hJ
  rw [normalForm_dependent, transpose_apply, correction_apply]
  simp only [map_add, map_neg, h.equation, raiseIndex_val, multiIndexDeriv_add_single,
    mul_apply_eq_comp, Derivation.coeFn_coe]
  congr 1
  simp only [map_sum, map_nsmul, map_mul, multiIndexDeriv_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun K hK ↦ ?_
    have hr : ∑ j, (K + Pi.single i 1 : ι → ℕ) j ≤ q := by
      simpa [sum_add_distrib] using hk K hK
    rw [h.first, CoefficientIndex.sub_val, map_entry h _ _ hr, multiIndexDeriv_add_single,
      mul_apply_eq_comp, Derivation.coeFn_coe]
  · refine sum_congr rfl fun l _ ↦ sum_congr rfl fun K hK ↦ ?_
    rw [h.lower, CoefficientIndex.sub_val, map_entry h _ _ (hk K hK).le]

/-- A Noether identity kills every dependent row in the coefficient ring itself. -/
theorem IsProlongation.normalForm_eq_zero (h : IsProlongation d hd c E f C v)
    (hf : Function.Injective f) (t : ι) (hE : ∀ a, transpose t d c E a = 0)
    (s : Slot ι γ δ q) (hs : ¬Independent t s) : normalForm t q C v s = 0 := by
  obtain ⟨a, J, hJ, rfl⟩ := (not_independent_iff t s).mp hs
  apply hf
  rw [h.map_normalForm, hE, map_zero, map_zero]

end

variable (t : ι)

/-- Indices of the retained equations. -/
abbrev Kept (γ δ : Type*) (q : ℕ) := {s : Slot ι γ δ q // Independent t s}

/-- Indices of the eliminated equations, the codomain of `dependentEquiv`. The domain
labels them by an equation component and a multi-index of order below `q`. -/
abbrev Removed (γ δ : Type*) (q : ℕ) := {s : Slot ι γ δ q // ¬Independent t s}

variable [Fintype γ] [Fintype δ] (q : ℕ) (C : CoefficientIndex ι q → Coefficients ι γ δ S)

open scoped Classical in
/-- Group the transformed coordinates into independent equations and identities. -/
def adapted : (Slot ι γ δ q → S) ≃ₗ[S] (Kept t γ δ q → S) × (Removed t γ δ q → S) :=
  (normalForm t q C).trans (LinearEquiv.piEquivPiSubtypeProd S (Independent t) (fun _ ↦ S))

@[simp] theorem adapted_fst (v : Slot ι γ δ q → S) (i : Kept t γ δ q) :
    (adapted t q C v).1 i = v i.val := by
  simp [adapted, i.property]

@[simp] theorem adapted_snd (v : Slot ι γ δ q → S) (j : Removed t γ δ q) :
    (adapted t q C v).2 j = normalForm t q C v j.val := by
  simp [adapted]

/-- Extend independent data by zero relations and undo the change of basis. -/
def reconstruct : (Kept t γ δ q → S) →ₗ[S] (Slot ι γ δ q → S) :=
  (adapted t q C).symm.toLinearMap.comp (LinearMap.inl S _ _)

open scoped Classical in
/-- Reconstruct by solving the unitriangular system on the zero extension of the
retained data. The formula for `elimination_symm_apply` bounds the sum in each row. -/
theorem reconstruct_eq_elimination_symm (u : Kept t γ δ q → S) :
    reconstruct t q C u =
      (elimination t q C).symm (fun s ↦ if h : Independent t s then u ⟨s, h⟩ else 0) := by
  rw [reconstruct, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
    adapted, LinearEquiv.symm_trans_apply, normalForm_symm_eq]
  apply congrArg (elimination t q C).symm
  funext s
  by_cases h : Independent t s <;> simp [h]

/-- Every independent column has a unique extension satisfying the prolonged relations. -/
theorem reconstruct_eq_iff (u : Kept t γ δ q → S) (v : Slot ι γ δ q → S) :
    reconstruct t q C u = v ↔
      (∀ i : Kept t γ δ q, u i = v i.val) ∧
      ∀ j : Removed t γ δ q, normalForm t q C v j.val = 0 := by
  rw [reconstruct, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
    LinearEquiv.symm_apply_eq, Prod.mk.injEq]
  simp only [funext_iff, adapted_fst, Pi.zero_apply, adapted_snd, eq_comm (a := (0 : S))]

open scoped Classical in
/-- Explicit linear combinations over the coefficient ring of the retained equations.
The coefficients depend on the prolonged operator alone, even if the equations satisfy
further relations. -/
theorem eq_sum_reconstruct (v : Slot ι γ δ q → S)
    (h : ∀ s, ¬Independent t s → normalForm t q C v s = 0) (s : Slot ι γ δ q) :
    v s = ∑ i : Kept t γ δ q, v i.val *
      reconstruct t q C (fun j ↦ if i = j then 1 else 0) s := by
  have he : reconstruct t q C (fun i ↦ v i.val) = v :=
    (reconstruct_eq_iff t q C _ v).mpr ⟨fun _ ↦ rfl, fun j ↦ h _ j.property⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at he
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he.symm s

end TauCeti.Noether
