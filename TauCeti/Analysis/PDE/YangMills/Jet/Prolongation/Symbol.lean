/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Order
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Pi.Prod
public import Mathlib.Data.Fintype.BigOperators

/-!
# Diagonal blocks of prolonged systems

The coefficient array acts on ordered second derivatives. At each derivative
index use one of two small changes of basis in the equation components.
Only these two matrices must be invertible. The principal sum itself can
contain mixed entries. In a temporal equation only the double time derivatives
of evolution components must have zero coefficients.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

variable {σ α β 𝕜 : Type*} {m : ℕ}

/-- Coefficients indexed by equation, field component and two derivative axes. -/
abbrev Symbol (σ α β 𝕜 : Type*) :=
  (α ⊕ β) → (α ⊕ β) → Option σ → Option σ → 𝕜

/-- The remainder in each row only uses field jets below its principal order. -/
@[expose] def IsLowerOrder (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜) : Prop :=
  ∀ i, DependsOn (fun x ↦ R x i) {s | s.2.val.degree < (label i).2.val.degree + 2}

/-- A lower-order remainder is insensitive to the current and later leaders. -/
theorem IsLowerOrder.fill_eq {R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜}
    (hr : IsLowerOrder R) {p : σ} {i : Row σ α β m}
    (y : Free p α β m → 𝕜) {z w : Row σ α β m → 𝕜}
    (h : ∀ j, rank p j < rank p i → z j = w j) :
    R (fill p y z) i = R (fill p y w) i :=
  hr i fun _ hs ↦ (earlier_of_degree_lt p hs).fill_eq y h

section

variable [Semiring 𝕜]

section Blocks

variable (A : (α → 𝕜) ≃ₗ[𝕜] (α → 𝕜)) (B : (β → 𝕜) ≃ₗ[𝕜] (β → 𝕜))

/-- Apply the two linear maps separately at each derivative index. -/
def mix (x : Row σ α β m → 𝕜) : Row σ α β m → 𝕜
  | .inl (a, I) => A (fun c ↦ x (.inl (c, I))) a
  | .inr (b, I) => B (fun c ↦ x (.inr (c, I))) b

@[simp] theorem mix_inl (x : Row σ α β m → 𝕜) (a : α) (I : Multi σ m) :
    mix A B x (.inl (a, I)) = A (fun c ↦ x (.inl (c, I))) a := (rfl)

@[simp] theorem mix_inr (x : Row σ α β m → 𝕜) (b : β) (I : Multi (Option σ) m) :
    mix A B x (.inr (b, I)) = B (fun c ↦ x (.inr (c, I))) b := (rfl)

private def repeatBlock (ι : Type*) :
    (α × ι → 𝕜) ≃ₗ[𝕜] (α × ι → 𝕜) :=
  let e := LinearEquiv.curryProdComm 𝕜 𝕜 ι α
  e.trans ((LinearEquiv.piCongrRight fun _ : ι ↦ A).trans e.symm)

/-- Split the rows by sector, apply each block independently at every
derivative index, then reassemble the two families. -/
def diagonal : (Row σ α β m → 𝕜) ≃ₗ[𝕜] (Row σ α β m → 𝕜) :=
  let e := LinearEquiv.sumArrowLequivProdArrow (α × Multi σ m) (β × Multi (Option σ) m) 𝕜 𝕜
  e.trans (((repeatBlock A (Multi σ m)).prodCongr
    (repeatBlock B (Multi (Option σ) m))).trans e.symm)

/-- The bundled map acts on the temporal and evolution rows independently. -/
theorem diagonal_apply (x : Row σ α β m → 𝕜) :
    diagonal A B x = mix A B x := by
  funext i
  rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [diagonal, repeatBlock]

/-- Apply the two inverse blocks separately to undo the diagonal map. -/
theorem diagonal_symm_apply (x : Row σ α β m → 𝕜) :
    (diagonal A B).symm x = mix A.symm B.symm x := by
  funext i
  rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [diagonal, repeatBlock]

/-- Undoing both sector maps recovers every row of the original input. -/
@[simp] theorem mix_symm_mix (x : Row σ α β m → 𝕜) :
    mix A.symm B.symm (mix A B x) = x := by
  rw [← diagonal_symm_apply, ← diagonal_apply, LinearEquiv.symm_apply_apply]

/-- Neither a block nor its inverse mixes ranks. -/
theorem mix_eq_of_eq_on_rank (p : σ) (i : Row σ α β m) {x y : Row σ α β m → 𝕜}
    (h : ∀ j, rank p j = rank p i → x j = y j) : mix A B x i = mix A B y i := by
  rcases i with ⟨a, I⟩ | ⟨b, I⟩
  · exact congrArg (fun f ↦ A f a) (funext fun c ↦ h (.inl (c, I)) rfl)
  exact congrArg (fun f ↦ B f b) (funext fun c ↦ h (.inr (c, I)) rfl)

end Blocks

variable [Fintype α] [Fintype β]

/-- Regularity data for the two principal blocks, independent of prolongation order. -/
structure Blocks (p : σ) (K : Symbol σ α β 𝕜) where
  /-- Temporal block on the distinguished double spatial derivative. -/
  time : (α → 𝕜) ≃ₗ[𝕜] (α → 𝕜)
  /-- Evolution block on the double time derivative, including matter if present. -/
  evolution : (β → 𝕜) ≃ₗ[𝕜] (β → 𝕜)
  /-- A temporal row has no second time derivative of an evolution component. -/
  cancel (a : α) (b : β) : K (.inl a) (.inr b) none none = 0
  /-- Identification of the temporal block in the actual coefficients. -/
  time_apply (x : α → 𝕜) (a : α) :
    time x a = ∑ c, K (.inl a) (.inl c) (some p) (some p) * x c
  /-- Identification of the evolution block in the actual coefficients. -/
  evolution_apply (x : β → 𝕜) (b : β) :
    evolution x b = ∑ c, K (.inr b) (.inr c) none none * x c

variable [Fintype σ]

/-- The top-order terms of the prolonged equation. The sum uses ordered pairs,
so mixed derivatives occur with both coefficients. -/
def principal (K : Symbol σ α β 𝕜) (x : Slot σ α β (m + 2) → 𝕜) (i : Row σ α β m) : 𝕜 :=
  ∑ j, ∑ q : Option σ × Option σ,
    K (label i).1 j q.1 q.2 * x (j, shift (label i).2 q.1 q.2)

theorem principal_apply (K : Symbol σ α β 𝕜) (x : Slot σ α β (m + 2) → 𝕜) (i : Row σ α β m) :
    principal K x i = ∑ j, ∑ q : Option σ × Option σ,
      K (label i).1 j q.1 q.2 * x (j, shift (label i).2 q.1 q.2) := (rfl)

end

/-- Taking differences commutes with the principal sum at fixed coefficients. -/
theorem principal_sub [Ring 𝕜] [Fintype σ] [Fintype α] [Fintype β]
    (K : Symbol σ α β 𝕜) (x y : Slot σ α β (m + 2) → 𝕜) :
    principal K (x - y) = principal K x - principal K y := by
  funext i
  simp only [principal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end TauCeti.YangMillsJet.Prolongation
