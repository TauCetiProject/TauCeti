/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum
public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict

/-!
# The Bessel unipotent subgroup and the Bessel character

Let `D` be an orthogonal Bessel datum of index `ℓ` for a quadratic form `Q` over a ring in which
`2` is invertible, with isotropic vectors `e₁, …, e_ℓ`, dual vectors `e₋₁, …, e₋ℓ` and anisotropic
vector `w`, and write `B = QuadraticMap.associated Q` and `X = ⟨e₁, …, e_ℓ⟩`. The Bessel
coefficient attached to `D` integrates an automorphic form over the unipotent group `N_ℓ` of
special orthogonal transformations acting trivially on the successive quotients of the flag
`0 ⊂ ⟨e₁⟩ ⊂ ⋯ ⊂ X` and on `X^⊥ / X`, against the character

`n ↦ ψ (B (n e₂) e₋₁ + ⋯ + B (n e_ℓ) e₋₍ℓ₋₁₎ + B (n w) e₋ℓ)`

built from the adjacent flag coordinates and the pairing of `w` with the last dual vector. This
file defines `N_ℓ` and the additive homomorphism inside `ψ`, and proves the properties of this
character that the Bessel coefficient relies on.

## Main definitions

* `TauCeti.OrthogonalBesselDatum.besselUnipotent`: the subgroup `N_ℓ` of `SO(Q)`.
* `TauCeti.OrthogonalBesselDatum.characterVector`: the vectors `e₂, …, e_ℓ, w` whose images under
  `n` are paired with `e₋₁, …, e₋ℓ` in the character.
* `TauCeti.OrthogonalBesselDatum.besselCoordinate`: the homomorphism
  `n ↦ ∑ᵢ B (n (characterVector i)) e₋ᵢ` from `N_ℓ` to the additive group of scalars.
* `TauCeti.OrthogonalBesselDatum.besselCharacter`: its composite with an additive character `ψ`.

## Main results

* `TauCeti.OrthogonalBesselDatum.besselUnipotent_eq_bot`: for `ℓ = 0` the group `N₀` is trivial.
* `TauCeti.OrthogonalBesselDatum.map_flag_of_mem_besselUnipotent`: `N_ℓ` stabilizes the flag.
* `TauCeti.OrthogonalBesselDatum.mul_mul_inv_mem_besselUnipotent`: every special orthogonal
  transformation stabilizing the flag normalizes `N_ℓ`.
* `TauCeti.OrthogonalBesselDatum.besselCoordinate_mul_mul_inv`: conjugation by a special
  orthogonal transformation fixing every `eᵢ`, every `e₋ᵢ` and `w` preserves the character.
* `TauCeti.OrthogonalBesselDatum.besselUnipotent_map_isometryEquiv`,
  `TauCeti.OrthogonalBesselDatum.besselCoordinate_map_isometryEquiv`: transporting the datum along
  an isometric equivalence transports `N_ℓ` and the character by conjugation.
* `TauCeti.OrthogonalBesselDatum.transvection_mem_besselUnipotent`,
  `TauCeti.OrthogonalBesselDatum.besselCoordinate_transvection`: for `x` orthogonal to every
  `eᵢ`, the Eichler transvections `E_{eᵢ, x}` lie in `N_ℓ`, and `E_{e_ℓ, x}` has coordinate
  `-polar Q w x`.
* `TauCeti.OrthogonalBesselDatum.besselCoordinate_surjective`,
  `TauCeti.OrthogonalBesselDatum.besselCharacter_eq_one_iff`: when `ℓ ≠ 0` and `Q w` is a unit,
  the coordinate is surjective, so the Bessel character is trivial only for trivial `ψ`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.4 (the unipotent group `N_ℓ` and its character).
-/

public section

open Module QuadraticMap TauCeti.QuadraticMap

namespace TauCeti

namespace OrthogonalBesselDatum

universe u v w

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {Q : QuadraticForm R M} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

/-! ### Vectors orthogonal to the flag -/

/-- A vector orthogonal to every `eᵢ` is orthogonal to the whole flag. -/
theorem associated_eq_zero_of_mem_flag {v : M} (hv : ∀ i, associated Q (D.e i) v = 0) {j : ℕ}
    {x : M} (hx : x ∈ D.flag j) : associated Q x v = 0 := by
  have hle : D.flag j ≤ LinearMap.ker ((associated Q).flip v) :=
    D.flag_le_iff.mpr fun i _ ↦ by simpa using hv i
  simpa using hle hx

/-- The dual vector `e₋ᵢ` is orthogonal to `⟨e₁, …, e_{i-1}⟩`, the `i`-th subspace of the flag
(counting `i : Fin ℓ` from `0`). -/
theorem associated_f_eq_zero_of_mem_flag {i : Fin ℓ} {x : M} (hx : x ∈ D.flag i) :
    associated Q x (D.f i) = 0 := by
  have hle : D.flag i ≤ LinearMap.ker ((associated Q).flip (D.f i)) :=
    D.flag_le_iff.mpr fun k hk ↦ by simp [Fin.ne_of_lt (Fin.lt_def.mpr hk)]
  simpa using hle hx

/-! ### Linear maps unipotent along the flag -/

/-- If a linear map moves each `eᵢ` with `i < j` only within `⟨e₁, …, e_{i-1}⟩`, it maps the
`j`-th subspace of the flag into itself. -/
private theorem apply_mem_flag {g : M →ₗ[R] M} {j : ℕ}
    (hg : ∀ i : Fin ℓ, (i : ℕ) < j → g (D.e i) - D.e i ∈ D.flag i) {x : M} (hx : x ∈ D.flag j) :
    g x ∈ D.flag j := by
  have hle : D.flag j ≤ (D.flag j).comap g := by
    refine D.flag_le_iff.mpr fun i hi ↦ ?_
    rw [Submodule.mem_comap, ← sub_add_cancel (g (D.e i)) (D.e i)]
    exact add_mem (D.flag_mono hi.le (hg i hi)) (D.e_mem_flag hi)
  exact hle hx

/-- If a linear map moves each `eᵢ` with `i ≤ j` only within `⟨e₁, …, e_{i-1}⟩`, it moves every
vector of the `(j + 1)`-st subspace of the flag only within the `j`-th one. -/
private theorem apply_sub_mem_flag {g : M →ₗ[R] M} {j : ℕ}
    (hg : ∀ i : Fin ℓ, (i : ℕ) ≤ j → g (D.e i) - D.e i ∈ D.flag i) {x : M}
    (hx : x ∈ D.flag (j + 1)) : g x - x ∈ D.flag j := by
  have hle : D.flag (j + 1) ≤ (D.flag j).comap (g - LinearMap.id) :=
    D.flag_le_iff.mpr fun i hi ↦
      D.flag_mono (Nat.lt_succ_iff.mp hi) (hg i (Nat.lt_succ_iff.mp hi))
  simpa using hle hx

/-- The inverse of a linear automorphism moving each `eᵢ` only within `⟨e₁, …, e_{i-1}⟩` has the
same property. -/
private theorem symm_apply_e_sub_mem_flag {g : M ≃ₗ[R] M}
    (hg : ∀ i : Fin ℓ, g (D.e i) - D.e i ∈ D.flag i) (i : Fin ℓ) :
    g.symm (D.e i) - D.e i ∈ D.flag i := by
  -- Induct on a strict upper bound for `i`, since `g⁻¹ eᵢ - eᵢ = -g⁻¹ (g eᵢ - eᵢ)` and `g⁻¹`
  -- preserves `⟨e₁, …, e_{i-1}⟩` by the inductive hypothesis.
  suffices h : ∀ j : ℕ, ∀ i : Fin ℓ, (i : ℕ) < j → g.symm (D.e i) - D.e i ∈ D.flag i from
    h _ i (Nat.lt_succ_self _)
  intro j
  induction j with
  | zero => exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  | succ j ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih i hi
    · have hmem : g.symm (g (D.e i) - D.e i) ∈ D.flag i :=
        D.apply_mem_flag (g := g.symm.toLinearMap) ih (hg i)
      have heq : g.symm (D.e i) - D.e i = -g.symm (g (D.e i) - D.e i) := by simp
      rw [heq]
      exact neg_mem hmem

/-! ### The Bessel unipotent subgroup -/

/-- The *Bessel unipotent subgroup* `N_ℓ` of a Bessel datum: the special orthogonal
transformations `n` with `n eᵢ - eᵢ ∈ ⟨e₁, …, e_{i-1}⟩` for every `i` (that is,
`n (D.e i) - D.e i ∈ D.flag i` for `i : Fin ℓ`), and `n v - v ∈ X = ⟨e₁, …, e_ℓ⟩` for every `v`
orthogonal to all of the `eᵢ`. These conditions say that `n` acts trivially on the successive
quotients of the flag `0 ⊂ ⟨e₁⟩ ⊂ ⋯ ⊂ X` and on `X^⊥ / X`; they describe the unipotent radical of
the stabilizer of the flag. -/
def besselUnipotent : Subgroup (specialOrthogonalGroup Q) where
  carrier := {n | (∀ i : Fin ℓ, (n : M ≃ₗ[R] M) (D.e i) - D.e i ∈ D.flag i) ∧
    ∀ v, (∀ i, associated Q (D.e i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ D.flag ℓ}
  one_mem' := ⟨fun i ↦ by simp, fun v _ ↦ by simp⟩
  mul_mem' := by
    rintro n m ⟨hne, hnv⟩ ⟨hme, hmv⟩
    -- `(n * m) x - x = n (m x - x) + (n x - x)`, and `n` preserves each subspace of the flag.
    have key : ∀ x : M, ((n * m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) x - x =
        (n : M ≃ₗ[R] M) ((m : M ≃ₗ[R] M) x - x) + ((n : M ≃ₗ[R] M) x - x) := fun x ↦ by
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, map_sub]
      abel
    refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
    · rw [key]
      exact add_mem (D.apply_mem_flag (g := (n : M ≃ₗ[R] M).toLinearMap)
        (fun k _ ↦ hne k) (hme i)) (hne i)
    · rw [key]
      exact add_mem (D.apply_mem_flag (g := (n : M ≃ₗ[R] M).toLinearMap)
        (fun k _ ↦ hne k) (hmv v hv)) (hnv v hv)
  inv_mem' := by
    rintro n ⟨hne, hnv⟩
    have hsymm := D.symm_apply_e_sub_mem_flag hne
    refine ⟨fun i ↦ by simpa using hsymm i, fun v hv ↦ ?_⟩
    -- `n⁻¹ v - v = -n⁻¹ (n v - v)`, and `n⁻¹` preserves `X`.
    have hmem : (n : M ≃ₗ[R] M).symm ((n : M ≃ₗ[R] M) v - v) ∈ D.flag ℓ :=
      D.apply_mem_flag (g := (n : M ≃ₗ[R] M).symm.toLinearMap) (fun k _ ↦ hsymm k) (hnv v hv)
    have heq : ((n⁻¹ : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v - v =
        -(n : M ≃ₗ[R] M).symm ((n : M ≃ₗ[R] M) v - v) := by
      simp
    rw [heq]
    exact neg_mem hmem

@[simp]
theorem mem_besselUnipotent_iff {n : specialOrthogonalGroup Q} :
    n ∈ D.besselUnipotent ↔ (∀ i : Fin ℓ, (n : M ≃ₗ[R] M) (D.e i) - D.e i ∈ D.flag i) ∧
      ∀ v, (∀ i, associated Q (D.e i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ D.flag ℓ :=
  Iff.rfl

/-- An element of `N_ℓ` moves every vector of the `(j + 1)`-st subspace of the flag only within the
`j`-th one. -/
theorem apply_sub_mem_flag_of_mem_besselUnipotent {n : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) {j : ℕ} {x : M} (hx : x ∈ D.flag (j + 1)) :
    (n : M ≃ₗ[R] M) x - x ∈ D.flag j :=
  D.apply_sub_mem_flag (g := (n : M ≃ₗ[R] M).toLinearMap) (fun i _ ↦ hn.1 i) hx

/-- The group `N_ℓ` stabilizes every subspace of the flag. -/
theorem map_flag_of_mem_besselUnipotent {n : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) (j : ℕ) :
    (D.flag j).map ((n : M ≃ₗ[R] M) : M →ₗ[R] M) = D.flag j := by
  have hinv := (D.mem_besselUnipotent_iff.mp (D.besselUnipotent.inv_mem hn)).1
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx ↦
    D.apply_mem_flag (g := (n : M ≃ₗ[R] M).toLinearMap) (fun i _ ↦ hn.1 i) hx) fun x hx ↦ ?_
  refine ⟨((n⁻¹ : specialOrthogonalGroup Q) : M ≃ₗ[R] M) x,
    D.apply_mem_flag (g := ((n⁻¹ : specialOrthogonalGroup Q) : M ≃ₗ[R] M).toLinearMap)
      (fun i _ ↦ hinv i) hx, ?_⟩
  simp

/-- For a Bessel datum of index `0` the group `N₀` is trivial. -/
@[simp]
theorem besselUnipotent_eq_bot (D : OrthogonalBesselDatum Q 0) : D.besselUnipotent = ⊥ := by
  refine eq_bot_iff.mpr fun n hn ↦ ?_
  have h := hn.2
  simp only [IsEmpty.forall_iff, forall_const, flag_zero, Submodule.mem_bot, sub_eq_zero] at h
  exact Subgroup.mem_bot.mpr (Subtype.ext (LinearEquiv.ext h))

/-- Every special orthogonal transformation stabilizing each subspace of the flag normalizes the
group `N_ℓ`. -/
theorem mul_mul_inv_mem_besselUnipotent {g n : specialOrthogonalGroup Q}
    (hg : ∀ j, (D.flag j).map ((g : M ≃ₗ[R] M) : M →ₗ[R] M) = D.flag j)
    (hn : n ∈ D.besselUnipotent) : g * n * g⁻¹ ∈ D.besselUnipotent := by
  set G : M ≃ₗ[R] M := ↑g
  -- `g` and `g⁻¹` both preserve each subspace of the flag.
  have hG : ∀ {j x}, x ∈ D.flag j → G x ∈ D.flag j := fun {j} x hx ↦ by
    rw [← hg j]
    exact Submodule.mem_map_of_mem hx
  have hGsymm : ∀ {j x}, x ∈ D.flag j → G.symm x ∈ D.flag j := fun {j} x hx ↦ by
    rw [← hg j] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  have key : ∀ x : M, ((g * n * g⁻¹ : specialOrthogonalGroup Q) : M ≃ₗ[R] M) x - x =
      G ((n : M ≃ₗ[R] M) (G.symm x) - G.symm x) := fun x ↦ by
    simp [G, map_sub]
  have hGorth : ∀ x y, associated Q (G x) (G y) = associated Q x y :=
    associated_apply_of_mem_orthogonalGroup (specialOrthogonalGroup_le_orthogonalGroup Q g.prop)
  refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
  · rw [key]
    exact hG (D.apply_sub_mem_flag_of_mem_besselUnipotent hn
      (hGsymm (D.e_mem_flag (Nat.lt_succ_self i))))
  · rw [key]
    refine hG (hn.2 _ fun i ↦ ?_)
    -- `G⁻¹ v` is orthogonal to `eᵢ`, since `G eᵢ` lies in `X` and `v` is orthogonal to `X`.
    rw [← hGorth, LinearEquiv.apply_symm_apply]
    exact D.associated_eq_zero_of_mem_flag hv (hG (D.e_mem_flag (j := ℓ) i.isLt))

/-! ### The Bessel character -/

/-- The vectors paired with the dual vectors in the Bessel character: `characterVector i` is the
next vector `D.e (i + 1)` of the flag when `i + 1 < ℓ`, and the anisotropic vector `D.w` for the
last index. In the usual numbering these are `e₂, …, e_ℓ, w`. -/
def characterVector (i : Fin ℓ) : M :=
  if h : (i : ℕ) + 1 < ℓ then D.e ⟨i + 1, h⟩ else D.w

@[simp]
theorem characterVector_of_lt {i : Fin ℓ} (h : (i : ℕ) + 1 < ℓ) :
    D.characterVector i = D.e ⟨i + 1, h⟩ := by
  simp [characterVector, h]

@[simp]
theorem characterVector_of_add_one_eq {i : Fin ℓ} (h : (i : ℕ) + 1 = ℓ) :
    D.characterVector i = D.w := by
  simp [characterVector, h]

/-- `characterVector i` is orthogonal to the dual vector it is paired with. -/
@[simp]
theorem associated_characterVector_f (i : Fin ℓ) :
    associated Q (D.characterVector i) (D.f i) = 0 := by
  unfold characterVector
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp

@[simp]
theorem characterVector_map {Q' : QuadraticForm R N} (φ : Q →qᵢ Q') (i : Fin ℓ) :
    (D.map φ).characterVector i = φ (D.characterVector i) := by
  simp only [characterVector]
  split_ifs <;> simp

/-- An element of `N_ℓ` moves `characterVector i` only within the `(i + 1)`-st subspace of the
flag. -/
theorem apply_characterVector_sub_mem_flag {n : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) (i : Fin ℓ) :
    (n : M ≃ₗ[R] M) (D.characterVector i) - D.characterVector i ∈ D.flag (i + 1) := by
  by_cases h : (i : ℕ) + 1 < ℓ
  · rw [D.characterVector_of_lt h]
    exact hn.1 ⟨i + 1, h⟩
  · have h' : (i : ℕ) + 1 = ℓ := by omega
    rw [D.characterVector_of_add_one_eq h', h']
    exact hn.2 _ D.associated_e_w

/-- Each term of the Bessel character is additive on `N_ℓ`. -/
private theorem associated_mul_apply_characterVector {n m : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) (hm : m ∈ D.besselUnipotent) (i : Fin ℓ) :
    associated Q (((n * m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.characterVector i))
        (D.f i) =
      associated Q ((n : M ≃ₗ[R] M) (D.characterVector i)) (D.f i) +
        associated Q ((m : M ≃ₗ[R] M) (D.characterVector i)) (D.f i) := by
  -- With `x = m v - v ∈ ⟨e₁, …, e_{i+1}⟩`, `n x - x` lies in `⟨e₁, …, e_i⟩`, which `e₋ᵢ` pairs
  -- trivially, so `B ((n * m) v) e₋ᵢ = B (n v) e₋ᵢ + B x e₋ᵢ`.
  set v := D.characterVector i
  set x := (m : M ≃ₗ[R] M) v - v
  have hx : (n : M ≃ₗ[R] M) x - x ∈ D.flag i :=
    D.apply_sub_mem_flag_of_mem_besselUnipotent hn (D.apply_characterVector_sub_mem_flag hm i)
  have heq : ((n * m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v =
      (n : M ≃ₗ[R] M) v + ((n : M ≃ₗ[R] M) x - x) + ((m : M ≃ₗ[R] M) v - v) := by
    simp only [x, Subgroup.coe_mul, mul_apply_eq_comp, map_sub]
    abel
  rw [heq]
  simp only [map_add, LinearMap.add_apply, D.associated_f_eq_zero_of_mem_flag hx]
  simp [v]

/-- The *Bessel coordinate* of a Bessel datum: the homomorphism
`n ↦ ∑ᵢ B (n (characterVector i)) e₋ᵢ` from `N_ℓ` to the additive group of scalars, that is,
`n ↦ B (n e₂) e₋₁ + ⋯ + B (n e_ℓ) e₋₍ℓ₋₁₎ + B (n w) e₋ℓ`. The Bessel character is its composite
with an additive character (`besselCharacter`). -/
noncomputable def besselCoordinate : D.besselUnipotent →* Multiplicative R where
  toFun n := Multiplicative.ofAdd
    (∑ i, associated Q (((n : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.characterVector i))
      (D.f i))
  map_one' := by simp
  map_mul' n m := by
    rw [← ofAdd_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact D.associated_mul_apply_characterVector n.prop m.prop i

@[simp]
theorem toAdd_besselCoordinate (n : D.besselUnipotent) :
    (D.besselCoordinate n).toAdd =
      ∑ i, associated Q (((n : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.characterVector i))
        (D.f i) :=
  (rfl)

/-- The *Bessel character* of a Bessel datum attached to an additive character `ψ`:
`n ↦ ψ (B (n e₂) e₋₁ + ⋯ + B (n e_ℓ) e₋₍ℓ₋₁₎ + B (n w) e₋ℓ)` on `N_ℓ`. -/
noncomputable def besselCharacter {A : Type*} [CommMonoid A] (ψ : AddChar R A) :
    D.besselUnipotent →* A :=
  ψ.toMonoidHom.comp D.besselCoordinate

@[simp]
theorem besselCharacter_apply {A : Type*} [CommMonoid A] (ψ : AddChar R A)
    (n : D.besselUnipotent) :
    D.besselCharacter ψ n =
      ψ (∑ i, associated Q (((n : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.characterVector i))
        (D.f i)) :=
  (rfl)

/-- Conjugation by a special orthogonal transformation fixing every `eᵢ`, every `e₋ᵢ` and `w`
preserves the Bessel coordinate. Such a transformation stabilizes the flag
(`map_flag_of_apply_e`), so it normalizes `N_ℓ` (`mul_mul_inv_mem_besselUnipotent`). -/
theorem besselCoordinate_mul_mul_inv {g n : specialOrthogonalGroup Q}
    (he : ∀ i, (g : M ≃ₗ[R] M) (D.e i) = D.e i) (hf : ∀ i, (g : M ≃ₗ[R] M) (D.f i) = D.f i)
    (hw : (g : M ≃ₗ[R] M) D.w = D.w) (hn : n ∈ D.besselUnipotent) :
    D.besselCoordinate
        ⟨g * n * g⁻¹, D.mul_mul_inv_mem_besselUnipotent (D.map_flag_of_apply_e he) hn⟩ =
      D.besselCoordinate ⟨n, hn⟩ := by
  set G : M ≃ₗ[R] M := ↑g
  have hGorth : ∀ x y, associated Q (G x) (G y) = associated Q x y :=
    associated_apply_of_mem_orthogonalGroup (specialOrthogonalGroup_le_orthogonalGroup Q g.prop)
  have hv : ∀ i, G.symm (D.characterVector i) = D.characterVector i := fun i ↦ by
    rw [LinearEquiv.symm_apply_eq]
    unfold characterVector
    split_ifs
    exacts [(he _).symm, hw.symm]
  refine congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp, LinearEquiv.coe_inv]
  calc associated Q (G ((n : M ≃ₗ[R] M) (G.symm (D.characterVector i)))) (D.f i)
      = associated Q (G ((n : M ≃ₗ[R] M) (G.symm (D.characterVector i)))) (G (D.f i)) := by
        rw [hf i]
    _ = associated Q ((n : M ≃ₗ[R] M) (D.characterVector i)) (D.f i) := by rw [hGorth, hv]

/-! ### Transport along isometric equivalences -/

section Transport

variable {Q' : QuadraticForm R N} (φ : Q.IsometryEquiv Q')

/-- Transporting a Bessel datum along an isometric equivalence `φ` transports `N_ℓ` by
conjugation with `φ`. -/
theorem besselUnipotent_map_isometryEquiv :
    (D.map φ.toIsometry).besselUnipotent =
      D.besselUnipotent.map φ.specialOrthogonalGroupCongr.toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv, mem_besselUnipotent_iff, mem_besselUnipotent_iff]
  have hflag : ∀ j y, y ∈ (D.map φ.toIsometry).flag j ↔ φ.symm y ∈ D.flag j := fun j y ↦ by
    rw [flag_map]
    refine ⟨?_, fun h ↦ ⟨φ.symm y, h, by simp⟩⟩
    rintro ⟨z, hz, rfl⟩
    simpa using hz
  simp only [hflag, map_e, map_sub,
    QuadraticMap.IsometryEquiv.coe_specialOrthogonalGroupCongr_symm_apply,
    QuadraticMap.IsometryEquiv.toIsometry_apply, QuadraticMap.IsometryEquiv.symm_apply_apply]
  refine and_congr Iff.rfl ⟨fun h u hu ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa using h (φ u) fun i ↦ (φ.toIsometry.associated_apply (D.e i) u).trans (hu i)
  · obtain ⟨u, rfl⟩ := φ.surjective v
    simpa using h u fun i ↦ (φ.toIsometry.associated_apply (D.e i) u).symm.trans (hv i)

/-- Transporting a Bessel datum along an isometric equivalence `φ` transports its Bessel
coordinate: the coordinate of `φ n φ⁻¹` for the transported datum is the coordinate of `n`. -/
theorem besselCoordinate_map_isometryEquiv {n : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) :
    (D.map φ.toIsometry).besselCoordinate
        ⟨_, (D.besselUnipotent_map_isometryEquiv φ).ge (Subgroup.mem_map_of_mem _ hn)⟩ =
      D.besselCoordinate ⟨n, hn⟩ := by
  refine congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun i _ ↦ ?_)
  simpa using φ.toIsometry.associated_apply ((n : M ≃ₗ[R] M) (D.characterVector i)) (D.f i)

end Transport

/-! ### Nontriviality of the Bessel character -/

section Transvection

variable {x : M}

/-- For a flag vector `eᵢ` and a vector `x` orthogonal to every `eₖ`, the Eichler transvection
`E_{eᵢ, x}` lies in `N_ℓ`: it fixes every `eₖ` and moves each `v` orthogonal to the `eₖ` by a
multiple of `eᵢ`. -/
theorem transvection_mem_besselUnipotent (i : Fin ℓ) (hx : ∀ k, polar Q (D.e k) x = 0) :
    (⟨transvection Q (D.apply_e i) (hx i), transvection_mem_specialOrthogonalGroup _ _⟩ :
      specialOrthogonalGroup Q) ∈ D.besselUnipotent := by
  refine ⟨fun k ↦ ?_, fun v hv ↦ ?_⟩
  · have hk : polar Q (D.e k) (D.e i) = 0 := by
      simp [polar_eq_two_nsmul_associated]
    simp [hk, hx k]
  · have hvi : polar Q v (D.e i) = 0 := by
      rw [polar_comm, polar_eq_two_nsmul_associated, hv i, smul_zero]
    simpa [transvection_apply, hvi] using
      neg_mem (Submodule.smul_mem _ (polar Q v x) (D.e_mem_flag (j := ℓ) i.isLt))

/-- The Bessel coordinate of the Eichler transvection `E_{e_ℓ, x}` attached to the last flag
vector, for `x` orthogonal to every `eᵢ`, is `-polar Q w x`. -/
theorem besselCoordinate_transvection {i : Fin ℓ} (hi : (i : ℕ) + 1 = ℓ)
    (hx : ∀ k, polar Q (D.e k) x = 0) :
    D.besselCoordinate ⟨_, D.transvection_mem_besselUnipotent i hx⟩ =
      Multiplicative.ofAdd (-polar Q D.w x) := by
  refine congrArg Multiplicative.ofAdd ?_
  have hwi : polar Q D.w (D.e i) = 0 := by
    simp [polar_eq_two_nsmul_associated]
  rw [Finset.sum_eq_single i]
  · simp [D.characterVector_of_add_one_eq hi, transvection_apply, hwi]
  · intro k _ hk
    have hk' : (k : ℕ) + 1 < ℓ := by
      have := Fin.val_ne_of_ne hk
      omega
    have h₁ : polar Q (D.e ⟨k + 1, hk'⟩) (D.e i) = 0 := by
      simp [polar_eq_two_nsmul_associated]
    simp [D.characterVector_of_lt hk', h₁, hx, Fin.ext_iff]
  · simp

/-- When `ℓ ≠ 0` and `Q w` is a unit (for instance over a field), the Bessel coordinate is
surjective. -/
theorem besselCoordinate_surjective (hℓ : ℓ ≠ 0) (hw : IsUnit (Q D.w)) :
    Function.Surjective D.besselCoordinate := by
  intro r
  obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective r
  let i : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hi : (i : ℕ) + 1 = ℓ := by simp only [i]; omega
  -- Take `x = c • w` with `c = -r / (2 Q w)`, so that `-polar Q w x = r`.
  set c : R := -(r * ⅟2 * hw.unit⁻¹)
  have hx : ∀ k, polar Q (D.e k) (c • D.w) = 0 := fun k ↦ by
    simp [polar_eq_two_nsmul_associated]
  refine ⟨_, (D.besselCoordinate_transvection hi hx).trans (congrArg Multiplicative.ofAdd ?_)⟩
  rw [polar_smul_right, polar_self, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  calc -(c * (2 * Q D.w)) = r * (⅟2 * 2) * (↑hw.unit⁻¹ * Q D.w) := by simp only [c]; ring
    _ = r := by simp

/-- When `ℓ ≠ 0` and `Q w` is a unit, the Bessel character attached to `ψ` is trivial only when
`ψ` is. -/
theorem besselCharacter_eq_one_iff {A : Type*} [CommMonoid A] (ψ : AddChar R A) (hℓ : ℓ ≠ 0)
    (hw : IsUnit (Q D.w)) : D.besselCharacter ψ = 1 ↔ ψ = 1 := by
  refine ⟨fun h ↦ AddChar.eq_one_iff.mpr fun r ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := D.besselCoordinate_surjective hℓ hw (Multiplicative.ofAdd r)
    simpa [besselCharacter, hn] using DFunLike.congr_fun h n
  · ext n
    simp [h]

end Transvection

end OrthogonalBesselDatum

end TauCeti
