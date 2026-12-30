/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Topology
public import TauCeti.NumberTheory.Padics.MirabolicPsiModule.Restriction
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.Sets.Clopens
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.QuotientTower

/-!
# Restriction to clopen subsets of `ℤ_p` on a `(P(ℤ_p), φ, ψ)`-module

Let `M` be a `(P(ℤ_p), φ, ψ)`-module (`TauCeti.MirabolicPhiPsiModule`) and write
`u(b) = (1 b; 0 1)`. Its restrictions to residue balls `Res_{a + pⁿℤ_p} = u(a) φⁿ ψⁿ u(-a)`
(`TauCeti.MirabolicPhiPsiModule.resBall`) are summed here over the balls making up a clopen subset
`V ⊆ ℤ_p`, giving Colmez's restriction `Res_V` (`TauCeti.MirabolicPhiPsiModule.resClopen`).

Rather than choosing a decomposition of `V` into balls, `Res_V` is computed digit by digit:
splitting `ℤ_p` into the residue classes `i + pℤ_p`, `i ∈ ℤ/pℤ`, gives
`Res_V = ∑ᵢ u(i) φ Res_{Vᵢ} ψ u(-i)` with `Vᵢ = {z | i + p z ∈ V}`, and `Res_V` is the identity
or zero once `V` is `ℤ_p` or empty. A clopen subset is a union of residue classes modulo some
`pᴺ`, and after `N` digits the recursion stops; going further does not change the result, by the
partition law `∑ᵢ u(i) φ ψ u(-i) = id`.

This is the abstract form of restricting a measure on `ℤ_p` to `V`. In general:

* `Res_{ℤ_p} = id`, `Res_∅ = 0` and `Res_{V ∩ W} = Res_V Res_W`; in particular the `Res_V` are
  commuting idempotents;
* `Res_{V ∪ W} + Res_{V ∩ W} = Res_V + Res_W`, so `Res` is additive on disjoint clopens and
  `Res_{Vᶜ} = id - Res_V`;
* `g Res_V = Res_{g V} g` for every `g ∈ P(ℤ_p)`;
* `Res_V φ = φ Res_{p⁻¹V}`, and `Res_V = φ Res_{p⁻¹V} ψ` when `V ⊆ pℤ_p`;
* on the residue ball `a + pⁿℤ_p` it is the operator `u(a) φⁿ ψⁿ u(-a)`.

## Main definitions

* `TauCeti.MirabolicPhiPsiModule.resClopen`: the restriction `Res_V` to a clopen `V ⊆ ℤ_p`.

## Main results

* `TauCeti.MirabolicPhiPsiModule.resClopen_inf`: `Res_{V ∩ W} = Res_V Res_W`.
* `TauCeti.MirabolicPhiPsiModule.resClopen_sup_of_disjoint`: additivity on disjoint clopens.
* `TauCeti.MirabolicPhiPsiModule.ρ_comp_resClopen`: `g Res_V = Res_{g V} g` for `g ∈ P(ℤ_p)`.
* `TauCeti.MirabolicPhiPsiModule.resClopen_comp_φ`: `Res_V φ = φ Res_{p⁻¹V}`.
* `TauCeti.MirabolicPhiPsiModule.resClopen_residueClopen`: `Res_V` on a residue ball is
  `TauCeti.MirabolicPhiPsiModule.resBall`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  §I.3.3–I.3.4, in particular the laws before Proposition I.3.7.
-/

public noncomputable section

namespace TauCeti

namespace MirabolicPhiPsiModule

open AffineGroup TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (D : MirabolicPhiPsiModule p R M)

/-! ### Unions of residue classes -/

/-- `W` is a union of cosets of `pᴺℤ_p`. -/
private def IsSat (N : ℕ) (W : Set ℤ_[p]) : Prop :=
  ∀ x z : ℤ_[p], x + (p : ℤ_[p]) ^ N * z ∈ W ↔ x ∈ W

/-- The part `{z | i + p z ∈ W}` of `W` in the residue class of `i` modulo `p`, rescaled. -/
private def digit (i : ZMod p) (W : Set ℤ_[p]) : Set ℤ_[p] :=
  (fun z ↦ (i.val : ℤ_[p]) + p * z) ⁻¹' W

private theorem IsSat.succ {N : ℕ} {W : Set ℤ_[p]} (h : IsSat N W) : IsSat (N + 1) W :=
  fun x z ↦ by rw [pow_succ, mul_assoc]; exact h x _

private theorem IsSat.digit {N : ℕ} {W : Set ℤ_[p]} (h : IsSat (N + 1) W) (i : ZMod p) :
    IsSat N (digit i W) := fun x z ↦ by
  simp only [MirabolicPhiPsiModule.digit, Set.mem_preimage]
  rw [show (i.val : ℤ_[p]) + p * (x + p ^ N * z) = ((i.val : ℤ_[p]) + p * x) + p ^ (N + 1) * z
    by ring]
  exact h _ _

private theorem IsSat.preimage_smul {N : ℕ} {W : Set ℤ_[p]} (h : IsSat N W)
    (g : AffineGroup ℤ_[p]) : IsSat N ((fun x ↦ g⁻¹ • x) ⁻¹' W) := fun x z ↦ by
  simp only [Set.mem_preimage, smul_def]
  rw [show g⁻¹.left.toAdd + (g⁻¹.right : ℤ_[p]) * (x + p ^ N * z) =
    (g⁻¹.left.toAdd + g⁻¹.right * x) + p ^ N * (g⁻¹.right * z) by ring]
  exact h _ _

private theorem IsSat.of_le {N N' : ℕ} {W : Set ℤ_[p]} (h : IsSat N W) (hN : N ≤ N') :
    IsSat N' W := by
  induction hN with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- A clopen subset of `ℤ_p` is a union of residue classes modulo some `pᴺ`. -/
private theorem exists_isSat (V : Clopens ℤ_[p]) : ∃ N, IsSat N (V : Set ℤ_[p]) := by
  obtain ⟨N, t, ht⟩ := V.isClopen.exists_toZModPow_preimage_eq
  refine ⟨N, fun x z ↦ ?_⟩
  rw [← ht, Set.mem_preimage, Set.mem_preimage, map_add,
    (PadicInt.toZModPow_eq_zero_iff_dvd N _).mpr (dvd_mul_right _ _), add_zero]

/-! ### Two digit identities -/

/-- Distinct residues modulo `p` differ by a unit of `ℤ_p`. -/
private theorem isUnit_val_sub_val {i j : ZMod p} (h : i ≠ j) :
    IsUnit ((j.val : ℤ_[p]) - i.val) := by
  by_contra hu
  rw [PadicInt.not_isUnit_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_natCast,
    map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hu
  exact h hu.symm

/-- `ψ u(-i) u(j) φ` is the identity if `i = j` and zero otherwise, for residues `i, j` modulo
`p`. -/
private theorem ψ_ρ_ρ_φ_apply (i j : ZMod p) (z : M) :
    D.ψ (D.ρ ⟨.ofAdd (-(i.val : ℤ_[p])), 1⟩ (D.ρ ⟨.ofAdd (j.val : ℤ_[p]), 1⟩ (D.φ z))) =
      if i = j then z else 0 := by
  rw [D.ρ_ρ_apply]
  split_ifs with h
  · subst h
    rw [neg_add_cancel, D.ρ_zero_apply, ψ_φ_apply]
  · rw [neg_add_eq_sub, ← (isUnit_val_sub_val h).unit_spec, ψ_ρ_φ_apply_of_isUnit]

/-- `ψ u(-i) φ` is the identity if `i = 0` and zero otherwise. -/
private theorem ψ_ρ_φ_apply (i : ZMod p) (z : M) :
    D.ψ (D.ρ ⟨.ofAdd (-(i.val : ℤ_[p])), 1⟩ (D.φ z)) = if i = 0 then z else 0 := by
  have h := D.ψ_ρ_ρ_φ_apply i 0 z
  rwa [ZMod.val_zero, Nat.cast_zero, D.ρ_zero_apply] at h

/-- The partition law `∑_{i < p} u(i) φ ψ u(-i) = id`, indexed by `ℤ/pℤ`. -/
private theorem sum_ρ_φ_ψ_ρ_apply (z : M) :
    ∑ i : ZMod p, D.ρ ⟨.ofAdd (i.val : ℤ_[p]), 1⟩
      (D.φ (D.ψ (D.ρ ⟨.ofAdd (-(i.val : ℤ_[p])), 1⟩ z))) = z := by
  have h := LinearMap.congr_fun D.sum_ρ_comp_φ_comp_ψ_comp_ρ z
  rw [LinearMap.sum_apply, LinearMap.id_apply] at h
  refine Eq.trans ?_ h
  refine Finset.sum_nbij' (fun i ↦ i.val) (fun n ↦ (n : ZMod p)) (fun i _ ↦ ?_) (fun _ _ ↦
    Finset.mem_univ _) (fun i _ ↦ ZMod.natCast_zmod_val i) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_range.mpr (ZMod.val_lt i)
  · exact ZMod.val_cast_of_lt (Finset.mem_range.mp hn)

/-! ### The digit recursion -/

/-- The restriction to `W` computed with `N` digits: the identity or zero according to whether
`0 ∈ W` after `N` digits, and `∑ᵢ u(i) φ (Res_{{z | i + p z ∈ W}}) ψ u(-i)` before. It is the
restriction to `W` when `W` is a union of residue classes modulo `pᴺ`. -/
private def resLevel : ℕ → Set ℤ_[p] → M →ₗ[R] M
  | 0, W => open Classical in if (0 : ℤ_[p]) ∈ W then LinearMap.id else 0
  | N + 1, W => ∑ i : ZMod p, D.ρ ⟨.ofAdd (i.val : ℤ_[p]), 1⟩ ∘ₗ D.φ ∘ₗ
      resLevel N (digit i W) ∘ₗ D.ψ ∘ₗ D.ρ ⟨.ofAdd (-(i.val : ℤ_[p])), 1⟩

private theorem resLevel_zero_apply (W : Set ℤ_[p]) (z : M) :
    D.resLevel 0 W z = open Classical in if (0 : ℤ_[p]) ∈ W then z else 0 := by
  classical
  simp only [resLevel]
  split_ifs <;> rfl

private theorem resLevel_succ_apply (N : ℕ) (W : Set ℤ_[p]) (z : M) :
    D.resLevel (N + 1) W z = ∑ i : ZMod p, D.ρ ⟨.ofAdd (i.val : ℤ_[p]), 1⟩
      (D.φ (D.resLevel N (digit i W) (D.ψ (D.ρ ⟨.ofAdd (-(i.val : ℤ_[p])), 1⟩ z)))) := by
  simp only [resLevel, LinearMap.sum_apply, LinearMap.comp_apply]

private theorem resLevel_empty (N : ℕ) : D.resLevel N (∅ : Set ℤ_[p]) = 0 := by
  induction N with
  | zero => ext z; simp [resLevel_zero_apply]
  | succ N ih =>
    ext z
    simp [resLevel_succ_apply, digit, ih]

private theorem resLevel_univ (N : ℕ) : D.resLevel N (Set.univ : Set ℤ_[p]) = LinearMap.id := by
  induction N with
  | zero => ext z; simp [resLevel_zero_apply]
  | succ N ih =>
    ext z
    simp only [resLevel_succ_apply, digit, Set.preimage_univ, ih, LinearMap.id_apply]
    exact D.sum_ρ_φ_ψ_ρ_apply z

/-- A further digit does not change the restriction to a union of residue classes modulo
`pᴺ`. -/
private theorem resLevel_succ_of_isSat {N : ℕ} {W : Set ℤ_[p]} (h : IsSat N W) :
    D.resLevel (N + 1) W = D.resLevel N W := by
  classical
  induction N generalizing W with
  | zero =>
    have hd (i : ZMod p) : D.resLevel 0 (digit i W) = D.resLevel 0 W := by
      have hi : (0 : ℤ_[p]) ∈ digit i W ↔ (0 : ℤ_[p]) ∈ W := by
        simpa [digit] using h 0 (i.val : ℤ_[p])
      simp only [resLevel, hi]
    ext z
    simp only [resLevel_succ_apply, hd]
    by_cases h0 : (0 : ℤ_[p]) ∈ W
    · simpa [resLevel_zero_apply, h0] using D.sum_ρ_φ_ψ_ρ_apply z
    · simp [resLevel_zero_apply, h0]
  | succ N ih =>
    ext z
    rw [resLevel_succ_apply, resLevel_succ_apply]
    simp only [ih (h.digit _)]

private theorem resLevel_of_isSat_of_le {N N' : ℕ} {W : Set ℤ_[p]} (h : IsSat N W)
    (hN : N ≤ N') : D.resLevel N' W = D.resLevel N W := by
  induction hN with
  | refl => rfl
  | step hle ih => rw [D.resLevel_succ_of_isSat (h.of_le hle), ih]

/-- `Res_W Res_{W'} = Res_{W ∩ W'}` with `N` digits. -/
private theorem resLevel_resLevel_apply (N : ℕ) (W W' : Set ℤ_[p]) (z : M) :
    D.resLevel N W (D.resLevel N W' z) = D.resLevel N (W ∩ W') z := by
  classical
  induction N generalizing W W' z with
  | zero =>
    by_cases h : (0 : ℤ_[p]) ∈ W <;> by_cases h' : (0 : ℤ_[p]) ∈ W' <;>
      simp [resLevel_zero_apply, h, h']
  | succ N ih =>
    simp only [resLevel_succ_apply, map_sum, D.ψ_ρ_ρ_φ_apply, apply_ite, map_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih, digit, Set.preimage_inter]

/-- `Res_{W ∪ W'} + Res_{W ∩ W'} = Res_W + Res_{W'}` with `N` digits. -/
private theorem resLevel_union_add_inter (N : ℕ) (W W' : Set ℤ_[p]) :
    D.resLevel N (W ∪ W') + D.resLevel N (W ∩ W') = D.resLevel N W + D.resLevel N W' := by
  classical
  induction N generalizing W W' with
  | zero =>
    ext z
    by_cases h : (0 : ℤ_[p]) ∈ W <;> by_cases h' : (0 : ℤ_[p]) ∈ W' <;>
      simp [resLevel_zero_apply, h, h', add_comm]
  | succ N ih =>
    ext z
    have hd (i : ZMod p) (y : M) : D.resLevel N (digit i (W ∪ W')) y +
        D.resLevel N (digit i (W ∩ W')) y =
          D.resLevel N (digit i W) y + D.resLevel N (digit i W') y :=
      LinearMap.congr_fun (ih (digit i W) (digit i W')) y
    simp only [LinearMap.add_apply, resLevel_succ_apply, ← Finset.sum_add_distrib, ← map_add, hd]

/-- `Res_W φ = φ Res_{p⁻¹W}` with `N + 1` and `N` digits. -/
private theorem resLevel_succ_φ_apply (N : ℕ) (W : Set ℤ_[p]) (z : M) :
    D.resLevel (N + 1) W (D.φ z) = D.φ (D.resLevel N ((fun z ↦ (p : ℤ_[p]) * z) ⁻¹' W) z) := by
  simp only [resLevel_succ_apply, D.ψ_ρ_φ_apply, apply_ite, map_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ZMod.val_zero, Nat.cast_zero, D.ρ_zero_apply, digit, zero_add]

/-- `Res_W = φ Res_{p⁻¹W} ψ` when `W ⊆ pℤ_p`, with `N + 1` and `N` digits. -/
private theorem resLevel_succ_of_dvd (N : ℕ) {W : Set ℤ_[p]}
    (hW : ∀ x ∈ W, (p : ℤ_[p]) ∣ x) (z : M) :
    D.resLevel (N + 1) W z =
      D.φ (D.resLevel N ((fun z ↦ (p : ℤ_[p]) * z) ⁻¹' W) (D.ψ z)) := by
  have hd (i : ZMod p) (hi : i ≠ 0) : digit i W = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy ↦ hi ?_
    have h := (dvd_add_left (dvd_mul_right (p : ℤ_[p]) y)).mp (hW _ hy)
    rwa [← PadicInt.toZMod_eq_zero_iff_dvd, map_natCast, ZMod.natCast_zmod_val] at h
  rw [resLevel_succ_apply, Finset.sum_eq_single (0 : ZMod p)]
  · simp [digit]
  · intro i _ hi
    rw [hd i hi, resLevel_empty, LinearMap.zero_apply, map_zero, map_zero]
  · simp

/-- Every `g ∈ P(ℤ_p)` sends a residue `i` modulo `p` to `gbar • i`, up to an element of `pℤ_p`. -/
private theorem exists_smul_eq (g : AffineGroup ℤ_[p]) (i : ZMod p) :
    ∃ c : ℤ_[p], g • (i.val : ℤ_[p]) =
      ((map PadicInt.toZMod g • i).val : ℤ_[p]) + p * c := by
  have h : PadicInt.toZMod (g • (i.val : ℤ_[p]) -
      ((map PadicInt.toZMod g • i).val : ℤ_[p])) = 0 := by
    rw [map_sub, ← AffineGroup.map_smul, map_natCast, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨c, hc⟩ := (PadicInt.toZMod_eq_zero_iff_dvd _).mp h
  exact ⟨c, by rw [← hc]; ring⟩

/-- If `g • i = j + p c` for `g = (b, a) ∈ P(ℤ_p)`, then `g u(i) = u(j) (p c, a)`. -/
private theorem ρ_ρ_digit_apply {g : AffineGroup ℤ_[p]} {i j : ZMod p} {c : ℤ_[p]}
    (hc : g • (i.val : ℤ_[p]) = (j.val : ℤ_[p]) + p * c) (y : M) :
    D.ρ g (D.ρ ⟨.ofAdd (i.val : ℤ_[p]), 1⟩ y) =
      D.ρ ⟨.ofAdd (j.val : ℤ_[p]), 1⟩ (D.ρ ⟨.ofAdd ((p : ℤ_[p]) * c), g.right⟩ y) := by
  have hc' : g.left.toAdd + (g.right : ℤ_[p]) * i.val = j.val + p * c := by rw [← hc, smul_def]
  have e : g * ⟨.ofAdd (i.val : ℤ_[p]), 1⟩ =
      ⟨.ofAdd (j.val : ℤ_[p]), 1⟩ * ⟨.ofAdd ((p : ℤ_[p]) * c), g.right⟩ := by
    refine AffineGroup.ext ?_ (by simp)
    rw [toAdd_mul_left, toAdd_mul_left]
    simp only [toAdd_ofAdd, Units.val_one, one_mul]
    linear_combination hc'
  simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun k ↦ D.ρ k y) e

/-- If `g • i = j + p c` for `g = (b, a) ∈ P(ℤ_p)`, then `(p c, a) u(-i) = u(-j) g`. -/
private theorem ρ_ρ_neg_digit_apply {g : AffineGroup ℤ_[p]} {i j : ZMod p} {c : ℤ_[p]}
    (hc : g • (i.val : ℤ_[p]) = (j.val : ℤ_[p]) + p * c) (y : M) :
    D.ρ ⟨.ofAdd ((p : ℤ_[p]) * c), g.right⟩ (D.ρ ⟨.ofAdd (-(i.val : ℤ_[p])), 1⟩ y) =
      D.ρ ⟨.ofAdd (-(j.val : ℤ_[p])), 1⟩ (D.ρ g y) := by
  have hc' : g.left.toAdd + (g.right : ℤ_[p]) * i.val = j.val + p * c := by rw [← hc, smul_def]
  have e : (⟨.ofAdd ((p : ℤ_[p]) * c), g.right⟩ : AffineGroup ℤ_[p]) *
      ⟨.ofAdd (-(i.val : ℤ_[p])), 1⟩ = ⟨.ofAdd (-(j.val : ℤ_[p])), 1⟩ * g := by
    refine AffineGroup.ext ?_ (by simp)
    rw [toAdd_mul_left, toAdd_mul_left]
    simp only [toAdd_ofAdd, Units.val_one, one_mul]
    linear_combination -hc'
  simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun k ↦ D.ρ k y) e

/-- If `g • i = j + p c` for `g = (b, a) ∈ P(ℤ_p)`, then `(c, a)` carries the digit of `W` at
`i` to the digit of `g W` at `j`. -/
private theorem preimage_smul_digit (W : Set ℤ_[p]) {g : AffineGroup ℤ_[p]} {i j : ZMod p}
    {c : ℤ_[p]} (hc : g • (i.val : ℤ_[p]) = (j.val : ℤ_[p]) + p * c) :
    (fun x ↦ (⟨.ofAdd c, g.right⟩ : AffineGroup ℤ_[p])⁻¹ • x) ⁻¹' digit i W =
      digit j ((fun x ↦ g⁻¹ • x) ⁻¹' W) := by
  have hc' : g.left.toAdd + (g.right : ℤ_[p]) * i.val = j.val + p * c := by rw [← hc, smul_def]
  set h : AffineGroup ℤ_[p] := ⟨.ofAdd c, g.right⟩
  ext y
  obtain ⟨w, rfl⟩ : ∃ w, y = h • w := ⟨h⁻¹ • y, (smul_inv_smul h y).symm⟩
  simp only [digit, Set.mem_preimage, inv_smul_smul]
  rw [show (j.val : ℤ_[p]) + p * (h • w) = g • ((i.val : ℤ_[p]) + p * w) by
    simp only [smul_def, h, toAdd_ofAdd]
    linear_combination -hc', inv_smul_smul]

/-- `g Res_W = Res_{g W} g` for `g ∈ P(ℤ_p)` and a union `W` of residue classes modulo `pᴺ`. -/
private theorem ρ_resLevel_apply {N : ℕ} {W : Set ℤ_[p]} (hW : IsSat N W)
    (g : AffineGroup ℤ_[p]) (z : M) :
    D.ρ g (D.resLevel N W z) = D.resLevel N ((fun x ↦ g⁻¹ • x) ⁻¹' W) (D.ρ g z) := by
  classical
  induction N generalizing W g z with
  | zero =>
    have h0 : (0 : ℤ_[p]) ∈ (fun x ↦ g⁻¹ • x) ⁻¹' W ↔ (0 : ℤ_[p]) ∈ W := by
      simpa using hW 0 (g⁻¹ • (0 : ℤ_[p]))
    rw [resLevel_zero_apply, resLevel_zero_apply]
    simp only [h0]
    split_ifs <;> simp
  | succ N ih =>
    set gbar := map PadicInt.toZMod g
    set F : ZMod p → M := fun j ↦ D.ρ ⟨.ofAdd (j.val : ℤ_[p]), 1⟩ (D.φ (D.resLevel N
      (digit j ((fun x ↦ g⁻¹ • x) ⁻¹' W)) (D.ψ (D.ρ ⟨.ofAdd (-(j.val : ℤ_[p])), 1⟩ (D.ρ g z)))))
    have key (i : ZMod p) : D.ρ g (D.ρ ⟨.ofAdd (i.val : ℤ_[p]), 1⟩ (D.φ (D.resLevel N (digit i W)
        (D.ψ (D.ρ ⟨.ofAdd (-(i.val : ℤ_[p])), 1⟩ z))))) = F (gbar • i) := by
      obtain ⟨c, hc⟩ := exists_smul_eq g i
      rw [D.ρ_ρ_digit_apply hc, ← D.φ_ρ_apply, ih (hW.digit i), preimage_smul_digit W hc,
        ← MirabolicPsiModule.ψ_ρ_apply, D.ρ_ρ_neg_digit_apply hc]
    rw [resLevel_succ_apply, map_sum, Finset.sum_congr rfl fun i _ ↦ key i,
      resLevel_succ_apply]
    exact Equiv.sum_comp (MulAction.toPerm gbar) F

/-! ### Restriction to a clopen subset -/

/-- **Colmez's restriction `Res_V` to a clopen subset `V ⊆ ℤ_p`**: the sum of the restrictions
`u(a) φⁿ ψⁿ u(-a)` to the residue balls `a + pⁿℤ_p` making up `V`
(`TauCeti.MirabolicPhiPsiModule.resClopen_residueClopen`). It is computed by the recursion
`Res_V = ∑ᵢ u(i) φ Res_{{z | i + p z ∈ V}} ψ u(-i)` over the residues `i` modulo `p`, which stops
once `V` is `ℤ_p` or empty. -/
def resClopen (V : Clopens ℤ_[p]) : M →ₗ[R] M :=
  D.resLevel (exists_isSat V).choose V

private theorem resClopen_eq_resLevel {N : ℕ} {V : Clopens ℤ_[p]} (h : IsSat N (V : Set ℤ_[p])) :
    D.resClopen V = D.resLevel N V := by
  have h' := (exists_isSat V).choose_spec
  rw [resClopen, ← D.resLevel_of_isSat_of_le h' (le_max_left _ N),
    D.resLevel_of_isSat_of_le h (le_max_right _ N)]

private theorem coe_comap_mulLeft (V : Clopens ℤ_[p]) :
    ((V.comap (ContinuousMap.mulLeft (p : ℤ_[p])) : Clopens ℤ_[p]) : Set ℤ_[p]) =
      (fun z ↦ (p : ℤ_[p]) * z) ⁻¹' V := by
  rw [Clopens.coe_comap, ContinuousMap.coe_mulLeft]

private theorem coe_comap_toContinuousMap (g : AffineGroup ℤ_[p]) (V : Clopens ℤ_[p]) :
    ((V.comap g.toContinuousMap : Clopens ℤ_[p]) : Set ℤ_[p]) = (fun z ↦ g • z) ⁻¹' V := by
  ext
  simp

private theorem isSat_inf {N : ℕ} {V W : Clopens ℤ_[p]} (hV : IsSat N (V : Set ℤ_[p]))
    (hW : IsSat N (W : Set ℤ_[p])) : IsSat N ((V ⊓ W : Clopens ℤ_[p]) : Set ℤ_[p]) := by
  rw [Clopens.coe_inf]
  exact fun x z ↦ (hV x z).and (hW x z)

private theorem isSat_sup {N : ℕ} {V W : Clopens ℤ_[p]} (hV : IsSat N (V : Set ℤ_[p]))
    (hW : IsSat N (W : Set ℤ_[p])) : IsSat N ((V ⊔ W : Clopens ℤ_[p]) : Set ℤ_[p]) := by
  rw [Clopens.coe_sup]
  exact fun x z ↦ (hV x z).or (hW x z)

/-- Two clopen subsets are unions of residue classes modulo a common `pᴺ`. -/
private theorem exists_isSat₂ (V W : Clopens ℤ_[p]) :
    ∃ N, IsSat N (V : Set ℤ_[p]) ∧ IsSat N (W : Set ℤ_[p]) := by
  obtain ⟨N, hN⟩ := exists_isSat V
  obtain ⟨N', hN'⟩ := exists_isSat W
  exact ⟨max N N', hN.of_le (le_max_left _ _), hN'.of_le (le_max_right _ _)⟩

/-- Restriction to the empty set is zero. -/
@[simp]
theorem resClopen_bot : D.resClopen (⊥ : Clopens ℤ_[p]) = 0 := by
  rw [D.resClopen_eq_resLevel (N := 0) (fun _ _ ↦ Iff.rfl.trans (by simp))]
  exact D.resLevel_empty 0

/-- Restriction to `ℤ_p` is the identity. -/
@[simp]
theorem resClopen_top : D.resClopen (⊤ : Clopens ℤ_[p]) = LinearMap.id := by
  rw [D.resClopen_eq_resLevel (N := 0) (fun _ _ ↦ by simp)]
  exact D.resLevel_univ 0

/-- **`Res_{V ∩ W} = Res_V Res_W`**. -/
theorem resClopen_inf (V W : Clopens ℤ_[p]) :
    D.resClopen (V ⊓ W) = D.resClopen V ∘ₗ D.resClopen W := by
  obtain ⟨N, hV, hW⟩ := exists_isSat₂ V W
  ext z
  rw [LinearMap.comp_apply, D.resClopen_eq_resLevel hV, D.resClopen_eq_resLevel hW,
    D.resClopen_eq_resLevel (isSat_inf hV hW), D.resLevel_resLevel_apply, Clopens.coe_inf]

/-- Restrictions to clopen subsets commute. -/
theorem resClopen_comp_resClopen_comm (V W : Clopens ℤ_[p]) :
    D.resClopen V ∘ₗ D.resClopen W = D.resClopen W ∘ₗ D.resClopen V := by
  rw [← resClopen_inf, ← resClopen_inf, inf_comm]

/-- Restriction to a clopen subset is idempotent. -/
@[simp]
theorem resClopen_resClopen_apply (V : Clopens ℤ_[p]) (z : M) :
    D.resClopen V (D.resClopen V z) = D.resClopen V z := by
  rw [← LinearMap.comp_apply, ← resClopen_inf, inf_idem]

/-- **Inclusion–exclusion**: `Res_{V ∪ W} + Res_{V ∩ W} = Res_V + Res_W`. -/
theorem resClopen_sup_add_resClopen_inf (V W : Clopens ℤ_[p]) :
    D.resClopen (V ⊔ W) + D.resClopen (V ⊓ W) = D.resClopen V + D.resClopen W := by
  obtain ⟨N, hV, hW⟩ := exists_isSat₂ V W
  rw [D.resClopen_eq_resLevel hV, D.resClopen_eq_resLevel hW,
    D.resClopen_eq_resLevel (isSat_inf hV hW), D.resClopen_eq_resLevel (isSat_sup hV hW),
    Clopens.coe_inf, Clopens.coe_sup]
  exact D.resLevel_union_add_inter N V W

/-- **Additivity**: `Res_{V ∪ W} = Res_V + Res_W` for disjoint clopen subsets `V, W`. -/
theorem resClopen_sup_of_disjoint {V W : Clopens ℤ_[p]} (h : Disjoint V W) :
    D.resClopen (V ⊔ W) = D.resClopen V + D.resClopen W := by
  rw [← D.resClopen_sup_add_resClopen_inf, h.eq_bot, resClopen_bot, add_zero]

/-- **`Res_V φ = φ Res_{p⁻¹V}`**, where `p⁻¹V = {z | p z ∈ V}`. -/
theorem resClopen_comp_φ (V : Clopens ℤ_[p]) :
    D.resClopen V ∘ₗ D.φ =
      D.φ ∘ₗ D.resClopen (V.comap (ContinuousMap.mulLeft (p : ℤ_[p]))) := by
  obtain ⟨N, hN⟩ := exists_isSat V
  have hN' : IsSat N ((V.comap (ContinuousMap.mulLeft (p : ℤ_[p])) : Clopens ℤ_[p]) :
      Set ℤ_[p]) := by
    rw [coe_comap_mulLeft]
    simpa [digit] using hN.succ.digit 0
  ext z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.resClopen_eq_resLevel hN.succ,
    D.resLevel_succ_φ_apply, D.resClopen_eq_resLevel hN', coe_comap_mulLeft]

/-- **`Res_V = φ Res_{p⁻¹V} ψ` for `V ⊆ pℤ_p`**, where `p⁻¹V = {z | p z ∈ V}`. -/
theorem resClopen_eq_φ_comp_resClopen_comp_ψ {V : Clopens ℤ_[p]}
    (hV : ∀ x ∈ V, (p : ℤ_[p]) ∣ x) :
    D.resClopen V =
      D.φ ∘ₗ D.resClopen (V.comap (ContinuousMap.mulLeft (p : ℤ_[p]))) ∘ₗ D.ψ := by
  obtain ⟨N, hN⟩ := exists_isSat V
  have hN' : IsSat N ((V.comap (ContinuousMap.mulLeft (p : ℤ_[p])) : Clopens ℤ_[p]) :
      Set ℤ_[p]) := by
    rw [coe_comap_mulLeft]
    simpa [digit] using hN.succ.digit 0
  ext z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.resClopen_eq_resLevel hN.succ,
    D.resLevel_succ_of_dvd N hV, D.resClopen_eq_resLevel hN', coe_comap_mulLeft]

/-- **`g Res_V = Res_{g V} g`** for `g ∈ P(ℤ_p)`, where `g V = {x | g⁻¹ • x ∈ V}` is the image of
`V` under `x ↦ g • x`. -/
theorem ρ_comp_resClopen (g : AffineGroup ℤ_[p]) (V : Clopens ℤ_[p]) :
    D.ρ g ∘ₗ D.resClopen V = D.resClopen (V.comap g⁻¹.toContinuousMap) ∘ₗ D.ρ g := by
  obtain ⟨N, hN⟩ := exists_isSat V
  ext z
  have hN' : IsSat N ((V.comap g⁻¹.toContinuousMap : Clopens ℤ_[p]) : Set ℤ_[p]) := by
    rw [coe_comap_toContinuousMap]
    exact hN.preimage_smul g
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.resClopen_eq_resLevel hN,
    D.resClopen_eq_resLevel hN', D.ρ_resLevel_apply hN, coe_comap_toContinuousMap]

/-- Restriction to `pⁿℤ_p` is `φⁿ ψⁿ`. -/
theorem resClopen_residueClopen_zero (n : ℕ) :
    D.resClopen (PadicInt.residueClopen n 0) = (D.φ ^ n) ∘ₗ (D.ψ ^ n) := by
  induction n with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [show PadicInt.residueClopen 0 (0 : ZMod (p ^ 0)) = ⊤ from
      Clopens.ext (Set.eq_univ_of_forall fun x ↦
        (PadicInt.mem_residueClopen 0 0 x).mpr (Subsingleton.elim _ _)), resClopen_top, pow_zero,
      pow_zero, Module.End.one_eq_id, LinearMap.id_comp]
  | succ n ih =>
    have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hV (x : ℤ_[p]) (hx : x ∈ PadicInt.residueClopen (n + 1) 0) : (p : ℤ_[p]) ∣ x := by
      rw [PadicInt.mem_residueClopen, PadicInt.toZModPow_eq_zero_iff_dvd] at hx
      exact (dvd_pow_self _ n.succ_ne_zero).trans hx
    have hcomap : (PadicInt.residueClopen (n + 1) (0 : ZMod (p ^ (n + 1)))).comap
        (ContinuousMap.mulLeft (p : ℤ_[p])) = PadicInt.residueClopen n 0 := by
      refine Clopens.ext (Set.ext fun x ↦ ?_)
      rw [coe_comap_mulLeft, Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe,
        PadicInt.mem_residueClopen, PadicInt.mem_residueClopen,
        PadicInt.toZModPow_eq_zero_iff_dvd, PadicInt.toZModPow_eq_zero_iff_dvd, pow_succ']
      exact mul_dvd_mul_iff_left hp
    rw [D.resClopen_eq_φ_comp_resClopen_comp_ψ hV, hcomap, ih, pow_succ' D.φ, pow_succ D.ψ,
      Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- **Restriction to the residue ball `a + pⁿℤ_p`** is `u(a) φⁿ ψⁿ u(-a)`
(`TauCeti.MirabolicPhiPsiModule.resBall`). -/
theorem resClopen_residueClopen (n : ℕ) (a : ZMod (p ^ n)) :
    D.resClopen (PadicInt.residueClopen n a) = D.resBall n (a.val : ℤ_[p]) := by
  set u : AffineGroup ℤ_[p] := ⟨.ofAdd (a.val : ℤ_[p]), 1⟩
  have hball : PadicInt.residueClopen n a =
      (PadicInt.residueClopen n 0).comap u⁻¹.toContinuousMap := by
    refine Clopens.ext (Set.ext fun x ↦ ?_)
    have hx : u⁻¹ • x = x - (a.val : ℤ_[p]) := inv_smul_eq_iff.mpr (by simp [smul_def, u])
    rw [coe_comap_toContinuousMap, Set.mem_preimage, hx, SetLike.mem_coe, SetLike.mem_coe,
      PadicInt.mem_residueClopen, PadicInt.mem_residueClopen, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_eq_zero]
  have h := D.ρ_comp_resClopen u (PadicInt.residueClopen n 0)
  rw [← hball, resClopen_residueClopen_zero] at h
  ext z
  have hz := LinearMap.congr_fun h (D.ρ ⟨.ofAdd (-(a.val : ℤ_[p])), 1⟩ z)
  simp only [LinearMap.comp_apply, D.ρ_ρ_apply, add_neg_cancel, D.ρ_zero_apply, u] at hz
  rw [← hz, resBall_apply]

section AddCommGroup

variable {M : Type*} [AddCommGroup M] [Module R M] (D : MirabolicPhiPsiModule p R M)

/-- Restriction to the complement: `Res_{ℤ_p ∖ V} = id - Res_V`. -/
theorem resClopen_compl (V : Clopens ℤ_[p]) :
    D.resClopen Vᶜ = LinearMap.id - D.resClopen V := by
  rw [eq_sub_iff_add_eq, ← D.resClopen_sup_of_disjoint disjoint_compl_left, compl_sup_eq_top,
    resClopen_top]

end AddCommGroup

end MirabolicPhiPsiModule

end TauCeti
