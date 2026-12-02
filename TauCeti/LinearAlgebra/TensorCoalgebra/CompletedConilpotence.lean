/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Semi
public import TauCeti.LinearAlgebra.TensorCoalgebra.ReducedCompleted

/-!
# Nonconilpotence of completed reduced tensor words

The iterates `CompletedReducedTensorWords.iteratedDeconcatenation` take values in products over
positive block lengths, just as `CompletedReducedTensorWords.deconcatenation` does for one cut.
The coordinate with all block lengths one detects the component of length one more than the
number of cuts. Thus `CompletedReducedTensorWords.not_isConilpotent_of_nonzero_tensorPowers`
follows by taking a completed word with a nonzero component in every positive length.
-/

public section

open scoped TensorProduct

namespace TauCeti.CompletedReducedTensorWords

universe u v

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

local notation "Pos" => {n : ℕ // 0 < n}

/-- The sum of the positive lengths in a nonempty tuple of blocks. -/
def cutLength : (n : ℕ) → (Fin (n + 1) → Pos) → Pos
  | 0, p => p 0
  | n + 1, p => ⟨(p 0).val + (cutLength n (p ∘ Fin.succ)).val, Nat.add_pos_left (p 0).prop _⟩

/-- A tuple of `n + 1` single-letter blocks has total length `n + 1`. -/
@[simp] theorem cutLength_const_one (n : ℕ) : cutLength n (fun _ ↦ 1) = ⟨n + 1, n.succ_pos⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cutLength, Function.comp_def, ih]
    exact Subtype.ext (Nat.one_add (n + 1))

/-- The right-associated tensor product of the tensor powers of the prescribed block lengths. -/
noncomputable abbrev cutTarget : (n : ℕ) → (Fin (n + 1) → Pos) → SemimoduleCat.{max u v} R
  | 0, p => SemimoduleCat.of R (TensorPower R (p 0).val M)
  | n + 1, p => SemimoduleCat.of R
      (TensorPower R (p 0).val M ⊗[R] cutTarget n (p ∘ Fin.succ))

/-- Split the tensor power of total length `cutLength n p` into the prescribed blocks. -/
noncomputable def cutEquiv : (n : ℕ) → (p : Fin (n + 1) → Pos) →
    TensorPower R (cutLength n p).val M ≃ₗ[R] cutTarget R M n p
  | 0, _ => LinearEquiv.refl R _
  | n + 1, p => TensorPower.mulEquiv.symm.trans
      (TensorProduct.congr (LinearEquiv.refl R _) (cutEquiv n (p ∘ Fin.succ)))

/-- The `n`-fold reduced coproduct, with a coordinate for every tuple of `n + 1` positive
block lengths. -/
noncomputable def iteratedDeconcatenation (n : ℕ) : CompletedReducedTensorWords R M →ₗ[R]
    ∀ p : Fin (n + 1) → Pos, cutTarget R M n p :=
  LinearMap.pi fun p ↦ (cutEquiv R M n p).toLinearMap ∘ₗ LinearMap.proj (cutLength n p)

/-- The coordinate of the iterated reduced coproduct is the total-length component split into
its prescribed tensor factors. -/
@[simp] theorem iteratedDeconcatenation_apply (n : ℕ) (x : CompletedReducedTensorWords R M)
    (p : Fin (n + 1) → Pos) :
    iteratedDeconcatenation R M n x p = cutEquiv R M n p (x (cutLength n p)) := by
  rw [iteratedDeconcatenation]
  exact LinearMap.pi_apply _ _ _

/-- Successor iteration cuts off the first block by `deconcatenation` and splits the remaining
block into the tail of the tuple of lengths. -/
theorem iteratedDeconcatenation_succ (n : ℕ) (x : CompletedReducedTensorWords R M)
    (p : Fin (n + 2) → Pos) :
    iteratedDeconcatenation R M (n + 1) x p =
      TensorProduct.map LinearMap.id (cutEquiv R M n (p ∘ Fin.succ)).toLinearMap
        (deconcatenation R M x (p 0) (cutLength n (p ∘ Fin.succ))) := by
  rw [iteratedDeconcatenation_apply, deconcatenation_apply, cutEquiv]
  exact LinearEquiv.trans_apply _

/-- The coordinate with all blocks of length one detects the component of length `n + 1`. -/
theorem iteratedDeconcatenation_ne_zero_of_component_ne_zero (n : ℕ)
    {x : CompletedReducedTensorWords R M} (h : x ⟨n + 1, n.succ_pos⟩ ≠ 0) :
    iteratedDeconcatenation R M n x ≠ 0 := by
  intro hzero
  let p : Fin (n + 1) → Pos := fun _ ↦ 1
  have hp := congrArg (cutEquiv R M n p).symm (congrFun hzero p)
  have hcomponent : x (cutLength n p) = 0 := by
    simpa only [iteratedDeconcatenation_apply, LinearEquiv.symm_apply_apply, Pi.zero_apply,
      map_zero] using hp
  have hne (q : Pos) (hq : q = ⟨n + 1, n.succ_pos⟩) : x q ≠ 0 := by
    subst q
    exact h
  exact hne _ (cutLength_const_one n) hcomponent

/-- A completed reduced tensor coalgebra is conilpotent if some iterate of reduced
`iteratedDeconcatenation` vanishes on each element, with the iterate allowed to depend on it. -/
def IsConilpotent : Prop :=
  ∀ x : CompletedReducedTensorWords R M, ∃ n, iteratedDeconcatenation R M n x = 0

/-- Conilpotence means pointwise eventual vanishing of the iterated reduced coproduct. -/
@[simp] theorem isConilpotent_iff : IsConilpotent R M ↔
    ∀ x : CompletedReducedTensorWords R M, ∃ n, iteratedDeconcatenation R M n x = 0 :=
  Iff.rfl

/-- If every positive tensor power of `M` is nontrivial, a completed reduced word with a
nonzero component in every length survives every iterate of reduced deconcatenation. -/
theorem not_isConilpotent_of_nonzero_tensorPowers
    (h : ∀ n : ℕ, 0 < n → Nontrivial (TensorPower R n M)) : ¬ IsConilpotent R M := by
  classical
  have hex (p : Pos) : ∃ t : TensorPower R p.val M, t ≠ 0 :=
    @exists_ne _ (h p.val p.prop) 0
  choose x hx using hex
  intro hc
  obtain ⟨n, hn⟩ := (isConilpotent_iff R M).mp hc x
  exact iteratedDeconcatenation_ne_zero_of_component_ne_zero R M n (hx ⟨n + 1, n.succ_pos⟩) hn

end TauCeti.CompletedReducedTensorWords
