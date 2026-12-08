/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Semi
public import TauCeti.Algebra.Coalgebra.Conilpotent
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coassoc
public import TauCeti.LinearAlgebra.TensorCoalgebra.ReducedCompleted

/-!
# Nonconilpotence of completed reduced tensor words

The iterates `CompletedReducedTensorWords.iteratedDeconcatenation` take values in products over
positive block lengths, just as `CompletedReducedTensorWords.deconcatenation` does for one cut.
The coordinate with all block lengths one detects the component of length one more than the
number of cuts. Thus
`CompletedReducedTensorWords.not_isConilpotent_of_forall_nontrivial_tensorPower`
follows by taking a completed word with a nonzero component in every positive length.
-/

public section

open scoped TensorProduct

namespace TauCeti.CompletedReducedTensorWords

universe u v

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

local notation "Pos" => {n : ℕ // 0 < n}

/-- The sum of the positive lengths in a nonempty tuple of blocks. The index reduces in
tensor-power types so that the splitting equations need no casts. -/
abbrev cutLength : (n : ℕ) → (Fin (n + 1) → Pos) → Pos
  | 0, p => p 0
  | n + 1, p => p 0 + cutLength n (p ∘ Fin.succ)

-- Keep the length equations for explicit rewriting: simp already reduces the abbreviation.
/-- A single block has total length equal to its own length. -/
theorem cutLength_zero (p : Fin 1 → Pos) : cutLength 0 p = p 0 := by
  rw [cutLength]

/-- The total length of a tuple with at least two blocks is its first length plus the tail total. -/
theorem cutLength_succ (n : ℕ) (p : Fin (n + 2) → Pos) :
    cutLength (n + 1) p = p 0 + cutLength n (p ∘ Fin.succ) := by
  rw [cutLength]

/-- The successor total written as a positive subtype index, as used by deconcatenation. -/
theorem cutLength_succ_eq_mk (n : ℕ) (p : Fin (n + 2) → Pos) :
    cutLength (n + 1) p = ⟨(p 0).val + (cutLength n (p ∘ Fin.succ)).val,
      Nat.add_pos_left (p 0).prop _⟩ := by
  rw [cutLength_succ]
  exact Subtype.ext (Positive.coe_add _ _)

/-- The underlying natural number of the total length is the sum of the block lengths. -/
@[simp] theorem cutLength_val (n : ℕ) (p : Fin (n + 1) → Pos) :
    (cutLength n p).val = ∑ i, (p i).val := by
  induction n with
  | zero => rw [cutLength_zero]; simp
  | succ n ih =>
    rw [cutLength_succ, Fin.sum_univ_succ]
    exact congrArg ((p 0).val + ·) (ih (p ∘ Fin.succ))

/-- A tuple of `n + 1` single-letter blocks has total length `n + 1`. -/
@[simp] theorem cutLength_const_one (n : ℕ) : cutLength n (fun _ ↦ 1) = ⟨n + 1, n.succ_pos⟩ := by
  apply Subtype.ext
  simp

/-- The total length of a tuple of positive blocks is at least the number of blocks. -/
theorem le_cutLength_val (n : ℕ) (p : Fin (n + 1) → Pos) : n + 1 ≤ (cutLength n p).val := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ ↦ 1)
    (g := fun i ↦ (p i).val) fun i _ ↦ (p i).prop)

/-- Every length greater than the number of cuts is the total of a tuple of positive blocks. -/
theorem exists_cutLength_eq {n : ℕ} {q : Pos} (hq : n < q.val) : ∃ p, cutLength n p = q := by
  refine ⟨Fin.cons ⟨q.val - n, by omega⟩ (fun _ ↦ 1), Subtype.ext ?_⟩
  rw [cutLength_val, Fin.sum_univ_succ]
  simp [Nat.sub_add_cancel (Nat.le_of_lt hq)]

/-- The right-associated tensor product of the tensor powers of the prescribed block lengths. -/
noncomputable abbrev cutTarget : (n : ℕ) → (Fin (n + 1) → Pos) → SemimoduleCat.{max u v} R
  | 0, p => SemimoduleCat.of R (TensorPower R (p 0).val M)
  | n + 1, p => SemimoduleCat.of R
      (TensorPower R (p 0).val M ⊗[R] cutTarget n (p ∘ Fin.succ))

-- The same equations compute the inverse using `LinearEquiv.refl_symm` and
-- `LinearEquiv.trans_symm` and `TensorProduct.congr_symm`.
/-- Split the tensor power of total length `cutLength n p` into the prescribed blocks. -/
noncomputable def cutEquiv : (n : ℕ) → (p : Fin (n + 1) → Pos) →
    TensorPower R (cutLength n p).val M ≃ₗ[R] cutTarget R M n p
  | 0, _ => LinearEquiv.refl R _
  | n + 1, p => TensorPower.mulEquiv.symm.trans
      (TensorProduct.congr (LinearEquiv.refl R _) (cutEquiv n (p ∘ Fin.succ)))

/-- Splitting a tuple of one block is the identity equivalence. -/
@[simp] theorem cutEquiv_zero (p : Fin 1 → Pos) : cutEquiv R M 0 p = LinearEquiv.refl R _ := by
  rw [cutEquiv]

/-- Splitting a tuple of at least two blocks first separates its initial block. -/
@[simp] theorem cutEquiv_succ (n : ℕ) (p : Fin (n + 2) → Pos) :
    cutEquiv R M (n + 1) p = TensorPower.mulEquiv.symm.trans
      (TensorProduct.congr (LinearEquiv.refl R _) (cutEquiv R M n (p ∘ Fin.succ))) := by
  rw [cutEquiv]

/-- The `n`-fold reduced coproduct, with a coordinate for every tuple of `n + 1` positive
block lengths. -/
noncomputable def iteratedDeconcatenation (n : ℕ) : CompletedReducedTensorWords R M →ₗ[R]
    ∀ p : Fin (n + 1) → Pos, cutTarget R M n p :=
  LinearMap.pi fun p ↦ (cutEquiv R M n p).toLinearMap ∘ₗ LinearMap.proj (cutLength n p)

-- Keep the general formula out of simp so the zero-step rule can apply directly.
/-- The coordinate of the iterated reduced coproduct is the total-length component split into
its prescribed tensor factors. -/
theorem iteratedDeconcatenation_eq_cutEquiv (n : ℕ) (x : CompletedReducedTensorWords R M)
    (p : Fin (n + 1) → Pos) :
    iteratedDeconcatenation R M n x p = cutEquiv R M n p (x (cutLength n p)) := by
  rw [iteratedDeconcatenation, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap]

-- The index in the one-block tensor type reduces by the equation of `cutLength_zero`.
/-- With no cuts, the iterated reduced coproduct returns the indicated length component. -/
@[simp] theorem iteratedDeconcatenation_zero (x : CompletedReducedTensorWords R M)
    (p : Fin 1 → Pos) : iteratedDeconcatenation R M 0 x p = x (p 0) := by
  rw [iteratedDeconcatenation_eq_cutEquiv, cutEquiv_zero, LinearEquiv.refl_apply]

/-- Successor iteration cuts off the first block by `deconcatenation` and splits the remaining
block into the tail of the tuple of lengths. -/
theorem iteratedDeconcatenation_succ (n : ℕ) (x : CompletedReducedTensorWords R M)
    (p : Fin (n + 2) → Pos) :
    iteratedDeconcatenation R M (n + 1) x p =
      TensorProduct.map LinearMap.id (cutEquiv R M n (p ∘ Fin.succ)).toLinearMap
        (deconcatenation R M x (p 0) (cutLength n (p ∘ Fin.succ))) := by
  simp only [iteratedDeconcatenation_eq_cutEquiv, cutEquiv_succ, LinearEquiv.trans_apply,
    deconcatenation_apply, ← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_congr,
    LinearEquiv.refl_toLinearMap]
  have h := Eq.subst (motive := fun q ↦ HEq (x (cutLength (n + 1) p)) (x q))
    (cutLength_succ_eq_mk n p) HEq.rfl
  rw [eq_of_heq h]

-- Keep the vanishing criterion out of simp to avoid introducing a universal quantifier.
/-- The `n`-fold reduced coproduct vanishes exactly when all components of length
greater than `n` vanish. -/
theorem iteratedDeconcatenation_eq_zero_iff (n : ℕ) (x : CompletedReducedTensorWords R M) :
    iteratedDeconcatenation R M n x = 0 ↔ ∀ q : Pos, n < q.val → x q = 0 := by
  constructor
  · intro hx q hq
    obtain ⟨p, rfl⟩ := exists_cutLength_eq hq
    have hp := congrFun hx p
    rw [iteratedDeconcatenation_eq_cutEquiv, Pi.zero_apply, ← map_zero (cutEquiv R M n p)] at hp
    exact (cutEquiv R M n p).injective hp
  · intro hx
    funext p
    simp only [iteratedDeconcatenation_eq_cutEquiv, hx _ (le_cutLength_val n p), map_zero,
      Pi.zero_apply]

/-- Project each factor of a finite iterated coproduct onto its prescribed block length. -/
noncomputable def cutComponent : (n : ℕ) → (p : Fin (n + 1) → Pos) →
    TensorPower R (n + 1) (ReducedTensorWords R M) →ₗ[R] cutTarget R M n p
  | 0, p => ReducedTensorWords.component R M (p 0) ∘ₗ
      (TensorPower.oneEquiv R (ReducedTensorWords R M)).toLinearMap
  | n + 1, p => TensorProduct.map (cutComponent 0 (fun _ ↦ p 0))
      (cutComponent n (p ∘ Fin.succ)) ∘ₗ TensorPower.mulEquiv.symm.toLinearMap ∘ₗ
        (TensorPower.cast R (ReducedTensorWords R M) (Nat.add_comm (n + 1) 1)).toLinearMap

/-- With just one block, the projection extracts that length from the single finite word. -/
@[simp] theorem cutComponent_zero (p : Fin 1 → Pos) :
    cutComponent R M 0 p = ReducedTensorWords.component R M (p 0) ∘ₗ
      (TensorPower.oneEquiv R (ReducedTensorWords R M)).toLinearMap := by
  rw [cutComponent]

/-- A successor block projection first splits the tensor of finite words into its head and tail. -/
@[simp] theorem cutComponent_succ (n : ℕ) (p : Fin (n + 2) → Pos) :
    cutComponent R M (n + 1) p = TensorProduct.map (cutComponent R M 0 (fun _ ↦ p 0))
      (cutComponent R M n (p ∘ Fin.succ)) ∘ₗ TensorPower.mulEquiv.symm.toLinearMap ∘ₗ
        (TensorPower.cast R (ReducedTensorWords R M) (Nat.add_comm (n + 1) 1)).toLinearMap := by
  rw [cutComponent.eq_2, cutComponent_zero]

/-- Projecting the zeroth finite iterate just extracts the chosen length component. -/
theorem cutComponent_zero_comp_iteratedComul (p : Fin 1 → Pos) :
    cutComponent R M 0 p ∘ₗ (ReducedTensorWords.deconcatenation R M).iteratedComul 0 =
      ReducedTensorWords.component R M (p 0) := by
  simp only [cutComponent_zero, LinearMap.iteratedComul_zero, LinearMap.comp_assoc,
    LinearEquiv.comp_symm, LinearMap.comp_id]

/-- Projecting the finite iterate onto prescribed block lengths is equivalent to extracting
the total-length component and splitting it into those blocks. -/
theorem cutComponent_comp_iteratedComul (n : ℕ) (p : Fin (n + 1) → Pos) :
    cutComponent R M n p ∘ₗ (ReducedTensorWords.deconcatenation R M).iteratedComul n =
      (cutEquiv R M n p).toLinearMap ∘ₗ ReducedTensorWords.component R M (cutLength n p) := by
  induction n with
  | zero =>
    simpa only [cutEquiv_zero, LinearEquiv.refl_toLinearMap, LinearMap.id_comp] using
      cutComponent_zero_comp_iteratedComul R M p
  | succ n ih =>
    let Δ := ReducedTensorWords.deconcatenation R M
    have hΔ := Δ.iteratedComul_succ_add (ReducedTensorWords.deconcatenation_coassoc R M) 0 n
    dsimp only [Δ] at hΔ
    let q := cutLength n (p ∘ Fin.succ)
    let split := (cutEquiv R M n (p ∘ Fin.succ)).toLinearMap
    have h := Eq.subst (motive := fun k ↦ HEq (ReducedTensorWords.component R M
      (cutLength (n + 1) p)) (ReducedTensorWords.component R M k))
      (cutLength_succ_eq_mk n p) HEq.rfl
    calc
      _ = (TensorProduct.map (cutComponent R M 0 (fun _ ↦ p 0))
            (cutComponent R M n (p ∘ Fin.succ)) ∘ₗ
          TensorProduct.map (Δ.iteratedComul 0) (Δ.iteratedComul n)) ∘ₗ Δ := by
        simp only [cutComponent_succ, LinearMap.comp_assoc, Δ,
          LinearMap.cast_comp_iteratedComul _ (Nat.add_comm n 1), hΔ, LinearEquiv.symm_comp_assoc]
      _ = (TensorProduct.map LinearMap.id split ∘ₗ TensorProduct.map
            (ReducedTensorWords.component R M (p 0)) (ReducedTensorWords.component R M q)) ∘ₗ
          Δ := by
        simp only [← TensorProduct.map_comp, Δ, q, split, LinearMap.id_comp,
          cutComponent_zero_comp_iteratedComul R M (fun _ ↦ p 0), ih (p ∘ Fin.succ)]
      _ = _ := by
        simp only [LinearMap.comp_assoc, ReducedTensorWords.map_component_comp_deconcatenation,
          cutEquiv_succ, LinearEquiv.coe_trans, TensorProduct.toLinearMap_congr,
          LinearEquiv.refl_toLinearMap, eq_of_heq h, Δ, q, split]

/-- Each coordinate of the completed iterate on a finite word is the corresponding
block projection of the finite iterate. -/
theorem iteratedDeconcatenation_ofFinite (n : ℕ) (x : ReducedTensorWords R M)
    (p : Fin (n + 1) → Pos) :
    iteratedDeconcatenation R M n (ofFinite R M x) p =
      cutComponent R M n p ((ReducedTensorWords.deconcatenation R M).iteratedComul n x) := by
  have h := LinearMap.congr_fun (cutComponent_comp_iteratedComul R M n p) x
  simpa only [iteratedDeconcatenation_eq_cutEquiv, ofFinite_apply, ReducedTensorWords.component_def,
    ← DirectSum.apply_eq_component, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h.symm

/-- The coordinate with all blocks of length one detects the component of length `n + 1`. -/
theorem iteratedDeconcatenation_ne_zero_of_component_ne_zero (n : ℕ)
    {x : CompletedReducedTensorWords R M} (h : x ⟨n + 1, n.succ_pos⟩ ≠ 0) :
    iteratedDeconcatenation R M n x ≠ 0 := by
  intro hz
  have hc := (iteratedDeconcatenation_eq_zero_iff R M n x).mp hz
    (cutLength n (fun _ ↦ 1)) (le_cutLength_val n _)
  rw [cutLength_const_one] at hc
  exact h hc

/-- A completed reduced tensor coalgebra is conilpotent if some iterate of reduced
`iteratedDeconcatenation` vanishes on each element, with the iterate allowed to depend on it. -/
def IsConilpotent : Prop :=
  ∀ x : CompletedReducedTensorWords R M, ∃ n, iteratedDeconcatenation R M n x = 0

-- Keep the iff out of simp: introducing a universal and an existential quantifier would
-- obscure the named predicate, as with `LinearMap.isConilpotent_iff`.
/-- Conilpotence means pointwise eventual vanishing of the iterated reduced coproduct. -/
theorem isConilpotent_iff : IsConilpotent R M ↔
    ∀ x : CompletedReducedTensorWords R M, ∃ n, iteratedDeconcatenation R M n x = 0 :=
  Iff.rfl

/-- If every positive tensor power of `M` is nontrivial, a completed reduced word with a
nonzero component in every length survives every iterate of reduced deconcatenation. -/
theorem not_isConilpotent_of_forall_nontrivial_tensorPower
    (h : ∀ n : ℕ, 0 < n → Nontrivial (TensorPower R n M)) : ¬ IsConilpotent R M := by
  classical
  have hex (p : Pos) : ∃ t : TensorPower R p.val M, t ≠ 0 :=
    @exists_ne _ (h p.val p.prop) 0
  choose x hx using hex
  intro hc
  obtain ⟨n, hn⟩ := (isConilpotent_iff R M).mp hc x
  exact iteratedDeconcatenation_ne_zero_of_component_ne_zero R M n (hx ⟨n + 1, n.succ_pos⟩) hn

end TauCeti.CompletedReducedTensorWords
