/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.SerreWeight.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Iwahori.Classification
import TauCeti.NumberTheory.Padics.GeneralLinearGroup.SerreWeight.PrincipalSeries
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.Irreducible.Extension

/-!
# The irreducible smooth representations of `GL₂(ℤ_ℓ)` in characteristic `ℓ`

Let `ℓ` be a prime and `k` a field of characteristic `ℓ`, not necessarily algebraically closed.
This file proves that the Serre weights `σ_{n,m} = Sym^n k² ⊗ det^m` (`TauCeti.serreWeight`) with
`0 ≤ n ≤ ℓ - 1` and `m` modulo `ℓ - 1` are all the irreducible smooth representations of `GL₂(ℤ_ℓ)`
over `k` (BCDT, §1.3). There are `ℓ (ℓ - 1)` of them. They are the weights from which the smooth
mod `ℓ` representations of `GL₂(ℚ_ℓ)` are compactly induced.

The argument starts from a nonzero vector `v` of an irreducible smooth representation `V` on which
the Iwahori subgroup `U₀(ℓ)` acts by a character `χ_{m₁,m₂}`
(`TauCeti.exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul`). Its translates make `V` a quotient
of the functions on `𝔽_ℓ²` homogeneous of degree `n`, twisted by a power of the determinant, for the
`n` with `0 < n < ℓ` and `n ≡ m₂ - m₁` modulo `ℓ - 1`. These functions are an extension of the Serre
weight `σ_{ℓ-1-n,m₂}` by `σ_{n,m₂-n}` (`TauCeti.range_serreWeightToHomogeneousFunctions`), so `V` is
one of the two.

## Main results

* `TauCeti.isSmooth_serreWeight`: Serre weights are smooth.
* `TauCeti.exists_nonempty_equiv_serreWeight`: every irreducible smooth representation of
  `GL₂(ℤ_ℓ)` in characteristic `ℓ` is a Serre weight `σ_{n,m}` with `n < ℓ`.
* `TauCeti.existsUnique_nonempty_equiv_serreWeight`: the pair `(n, m)` is unique when moreover
  `0 ≤ m < ℓ - 1`.

## References

* C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over `ℚ`:
  wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), §1.3, p. 854.
-/

public section

open Matrix

namespace TauCeti

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type*} [Field k] [CharP k ℓ] {V : Type*} [AddCommGroup V]
  [Module k V] {ρ : Representation k (GL (Fin 2) ℤ_[ℓ]) V}

/-- **Serre weights are smooth**: a matrix congruent to the identity modulo `ℓ` acts trivially, and
these matrices form an open subgroup of `GL₂(ℤ_ℓ)`. -/
instance isSmooth_serreWeight (n : ℕ) (m : ℤ) : (serreWeight ℓ k n m).IsSmooth := by
  refine ⟨fun v ↦ Subgroup.isOpen_mono (H₁ := (GeneralLinearGroup.map (n := Fin 2)
    (PadicInt.toZMod (p := ℓ))).ker) (fun g hg ↦ ?_) ?_⟩
  · rw [Representation.mem_stabilizer, serreWeight_apply_eq_one hg, one_apply_eq_self]
  · rw [MonoidHom.coe_ker]
    exact (isOpen_discrete _).preimage
      (Continuous.generalLinearGroup_map PadicInt.continuous_toZMod)

/-- If `U₀(ℓ)` acts on `v` by `χ_{m₁,m₂}`, then the matrices fixing the first basis vector modulo
`ℓ`, which lie in `U₀(ℓ)`, act on `v` by `det^m₂`. -/
private theorem apply_eq_det_zpow_smul {m₁ m₂ : ℤ} {v : V}
    (hv : ∀ g : iwahori (Fin 2) ℤ_[ℓ],
      ρ (g : GL (Fin 2) ℤ_[ℓ]) v = (iwahoriCharacter ℓ k m₁ m₂ g : k) • v)
    {b : GL (Fin 2) ℤ_[ℓ]}
    (hb : (GeneralLinearGroup.map PadicInt.toZMod b : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ ![1, 0] =
      ![1, 0]) :
    ρ b v = ZMod.castHom dvd_rfl k
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod b) : ZMod ℓ) ^ m₂ • v := by
  have h0 : PadicInt.toZMod (b 0 0) = 1 := by simpa [mulVec, dotProduct] using congrFun hb 0
  have h1 : PadicInt.toZMod (b 1 0) = 0 := by simpa [mulVec, dotProduct] using congrFun hb 1
  have hmem : b ∈ iwahori (Fin 2) ℤ_[ℓ] := by
    rw [mem_upperTriangularCongruenceSubgroup_iff, ← PadicInt.ker_toZMod]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [hv ⟨b, hmem⟩, coe_iwahoriCharacter_apply]
  simp [GeneralLinearGroup.val_det_apply, det_fin_two, h0, h1]

/-- A vector `v` on which `U₀(ℓ)` acts by `χ_{m₁,m₂}` extends to a family of vectors indexed by
`𝔽_ℓ²`, with value `v` at the first basis vector, which `GL₂(ℤ_ℓ)` permutes up to the character
`det^m₂`. -/
private theorem exists_family_of_eigenvector {m₁ m₂ : ℤ} {v : V}
    (hv : ∀ g : iwahori (Fin 2) ℤ_[ℓ],
      ρ (g : GL (Fin 2) ℤ_[ℓ]) v = (iwahoriCharacter ℓ k m₁ m₂ g : k) • v) :
    ∃ u : (Fin 2 → ZMod ℓ) → V, u ![1, 0] = v ∧ ∀ g y, ρ g (u y) = ZMod.castHom dvd_rfl k
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ m₂ •
        u ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y) := by
  classical
  -- `o g` is the image of the first basis vector under `g`, and `d` is the determinant modulo `ℓ`.
  let o (g : GL (Fin 2) ℤ_[ℓ]) : Fin 2 → ZMod ℓ :=
    (GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ ![1, 0]
  let d (g : GL (Fin 2) ℤ_[ℓ]) : k := ZMod.castHom dvd_rfl k
    (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ)
  have ho (g h) : (GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ
      o h = o (g * h) := by simp [o, mulVec_mulVec]
  have hinv (g : GL (Fin 2) ℤ_[ℓ]) (y : Fin 2 → ZMod ℓ) :
      (GeneralLinearGroup.map PadicInt.toZMod g⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ
      ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y) = y := by
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      one_mulVec]
  have hd0 (g) : d g ^ m₂ ≠ 0 :=
    zpow_ne_zero _ ((map_ne_zero _).mpr
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g)).ne_zero)
  have hd (g h) : d (g * h) ^ m₂ = d g ^ m₂ * d h ^ m₂ := by simp [d, mul_zpow]
  let u (y : Fin 2 → ZMod ℓ) : V :=
    if h : ∃ g, o g = y then (d h.choose ^ m₂)⁻¹ • ρ h.choose v else 0
  -- The value of `u` at `o g` does not depend on the choice of `g`.
  have hu (g) : u (o g) = (d g ^ m₂)⁻¹ • ρ g v := by
    have h : ∃ h, o h = o g := ⟨g, rfl⟩
    have hb : ρ (g⁻¹ * h.choose) v = d (g⁻¹ * h.choose) ^ m₂ • v :=
      apply_eq_det_zpow_smul hv ((ho g⁻¹ h.choose).symm.trans (by rw [h.choose_spec, hinv]))
    have hg : g * (g⁻¹ * h.choose) = h.choose := mul_inv_cancel_left g _
    have hρg : ρ h.choose v = d (g⁻¹ * h.choose) ^ m₂ • ρ g v := by
      rw [← map_smul, ← hb, ← mul_apply_eq_comp, ← map_mul, hg]
    have hdg : d h.choose ^ m₂ = d g ^ m₂ * d (g⁻¹ * h.choose) ^ m₂ := by rw [← hd, hg]
    have hug : u (o g) = (d h.choose ^ m₂)⁻¹ • ρ h.choose v := dite_eq_left h
    rw [hug, hρg, hdg, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ (hd0 _), mul_one]
  refine ⟨u, by simpa [o, d] using hu 1, fun g y ↦ ?_⟩
  by_cases h : ∃ g, o g = y
  · obtain ⟨g', rfl⟩ := h
    rw [ho, hu, hu, hd, map_smul, map_mul, mul_apply_eq_comp, smul_smul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (hd0 g), one_mul]
  · have h' : ¬∃ g', o g' =
        (GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y :=
      fun ⟨g', hg'⟩ ↦ h ⟨g⁻¹ * g', by rw [← ho, hg', hinv]⟩
    have hy : u y = 0 := dite_eq_right h
    have hgy : u ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ
        y) = 0 := dite_eq_right h'
    rw [hy, map_zero, hgy, smul_zero]

/-- In the family of `TauCeti.exists_family_of_eigenvector`, the vector indexed by `(a, 0)` is
`a^(m₁ - m₂) v` for `a ≠ 0`: compare the actions of `diag(x, 1)`, for a lift `x` of `a`. -/
private theorem family_apply_eq_zpow_smul {m₁ m₂ : ℤ} {v : V}
    (hv : ∀ g : iwahori (Fin 2) ℤ_[ℓ],
      ρ (g : GL (Fin 2) ℤ_[ℓ]) v = (iwahoriCharacter ℓ k m₁ m₂ g : k) • v)
    {u : (Fin 2 → ZMod ℓ) → V} (hu1 : u ![1, 0] = v)
    (hu : ∀ g y, ρ g (u y) = ZMod.castHom dvd_rfl k
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ m₂ •
        u ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y))
    {r : ℕ} (hr : m₁ - m₂ ≡ r [ZMOD (ℓ - 1 : ℕ)]) {a : ZMod ℓ} (ha : a ≠ 0) :
    u ![a, 0] = ZMod.castHom dvd_rfl k a ^ r • v := by
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := ℓ)) a
  have hxu : IsUnit x := (isUnit_map_iff PadicInt.toZMod x).mp (hx ▸ ha.isUnit)
  have hca : ZMod.castHom dvd_rfl k a ≠ 0 := (map_ne_zero _).mpr ha
  set g : GL (Fin 2) ℤ_[ℓ] := GeneralLinearGroup.diagonal ![hxu.unit, 1]
  have h1 := hv ⟨g, diagGL_mem_upperTriangularCongruenceSubgroup _⟩
  have hdet : (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) = a := by
    simp [g, hx]
  have hg : (GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ
      ![1, 0] = ![a, 0] := by
    ext i; fin_cases i <;> simp [g, mulVec, dotProduct, hx]
  have h2 := hu g ![1, 0]
  rw [hu1, h1, hdet, hg, coe_iwahoriCharacter_apply] at h2
  have h3 : ZMod.castHom dvd_rfl k a ^ m₁ • v = ZMod.castHom dvd_rfl k a ^ m₂ • u ![a, 0] := by
    simpa [g, hx] using h2
  have hpow : ZMod.castHom dvd_rfl k a ^ (ℓ - 1) = 1 := by
    rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
  obtain ⟨q, hq⟩ := hr.dvd
  have hr' : (r : ℤ) = (ℓ - 1 : ℕ) * q + (-m₂ + m₁) := by linear_combination hq
  rw [← zpow_natCast, hr', zpow_add₀ hca, _root_.zpow_mul, zpow_natCast, hpow,
    _root_.one_zpow, one_mul, zpow_add₀ hca, mul_smul, h3, smul_smul, _root_.zpow_neg,
    inv_mul_cancel₀ (zpow_ne_zero _ hca), one_smul]
/-- **Every irreducible smooth representation of `GL₂(ℤ_ℓ)` in characteristic `ℓ` is a Serre
weight.** Let `k` be a field of characteristic `ℓ`, not necessarily algebraically closed. An
irreducible smooth representation of `GL₂(ℤ_ℓ)` over `k` is equivalent to
`σ_{n,m} = Sym^n k² ⊗ det^m` for some `n < ℓ` and `m : ℤ`. -/
theorem exists_nonempty_equiv_serreWeight [ρ.IsSmooth] (hρ : ρ.IsIrreducible) :
    ∃ n < ℓ, ∃ m : ℤ, Nonempty (ρ.Equiv (serreWeight ℓ k n m)) := by
  have := hρ.nontrivial
  have h2 := (Fact.out : ℓ.Prime).two_le
  -- An eigenvector `v` of `U₀(ℓ)`, and the family of vectors indexed by `𝔽_ℓ²` which it generates.
  obtain ⟨m₁, m₂, v, hv0, hv⟩ := exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul
    (ℓ := ℓ) (ρ.comp (iwahori (Fin 2) ℤ_[ℓ]).subtype)
  obtain ⟨u, hu1, hu⟩ := exists_family_of_eigenvector hv
  obtain ⟨n, hn, hnℓ, hmod⟩ : ∃ n : ℕ, 0 < n ∧ n < ℓ ∧
      m₁ - m₂ ≡ (ℓ - 1 - n : ℕ) [ZMOD (ℓ - 1 : ℕ)] := by
    have hpos : (0 : ℤ) < (ℓ - 1 : ℕ) := by omega
    have h0 := Int.emod_nonneg (m₁ - m₂) hpos.ne'
    have h1 := Int.emod_lt_of_pos (m₁ - m₂) hpos
    refine ⟨ℓ - 1 - ((m₁ - m₂) % (ℓ - 1 : ℕ)).toNat, by omega, by omega, ?_⟩
    have : ((ℓ - 1 - (ℓ - 1 - ((m₁ - m₂) % (ℓ - 1 : ℕ)).toNat) : ℕ) : ℤ) =
      (m₁ - m₂) % (ℓ - 1 : ℕ) := by omega
    rw [this]
    exact (Int.mod_modEq _ _).symm
  have hua (a : ZMod ℓ) (ha : a ≠ 0) :
      u ![a, 0] = ZMod.castHom dvd_rfl k a ^ (ℓ - 1 - n) • u ![1, 0] := by
    rw [hu1]
    exact family_apply_eq_zpow_smul hv hu1 hu hmod ha
  -- The resulting map from the homogeneous functions of degree `n` to `V` is nonzero.
  have hu' (g y) : ρ g (u y) = ZMod.castHom dvd_rfl k
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ (m₂ - n + n) •
        u ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y) := by
    rw [sub_add_cancel, hu]
  have hπ := homogeneousFunctionsLift_ne_zero hn hnℓ u hu' (hu1 ▸ hv0) hua
  have hnℓ' : ℓ - 1 - n < ℓ := by omega
  have := isIrreducible_serreWeight (k := k) hnℓ (m₂ - n)
  have := isIrreducible_serreWeight (k := k) hnℓ' (m₂ - n + n)
  rcases Representation.IsIrreducible.nonempty_equiv_or_nonempty_equiv_of_ker_le_range _ _
    (range_serreWeightToHomogeneousFunctions hnℓ (m₂ - n)).ge _ hπ with h | h
  exacts [⟨n, hnℓ, _, h⟩, ⟨_, hnℓ', _, h⟩]

/-- **Classification of the irreducible smooth representations of `GL₂(ℤ_ℓ)` in characteristic
`ℓ`**: each of them is equivalent to `σ_{n,m} = Sym^n k² ⊗ det^m` for exactly one pair `(n, m)` with
`0 ≤ n ≤ ℓ - 1` and `0 ≤ m < ℓ - 1`. Conversely these `ℓ (ℓ - 1)` representations are irreducible
(`TauCeti.isIrreducible_serreWeight`) and smooth (`TauCeti.isSmooth_serreWeight`). -/
theorem existsUnique_nonempty_equiv_serreWeight [ρ.IsSmooth] (hρ : ρ.IsIrreducible) :
    ∃! a : Fin ℓ × Fin (ℓ - 1), Nonempty (ρ.Equiv (serreWeight ℓ k a.1 (a.2 : ℕ))) := by
  obtain ⟨n, hn, m, ⟨e⟩⟩ := exists_nonempty_equiv_serreWeight hρ
  have h2 := (Fact.out : ℓ.Prime).two_le
  have hpos : (0 : ℤ) < (ℓ - 1 : ℕ) := by omega
  have h0 := Int.emod_nonneg m hpos.ne'
  have h1 := Int.emod_lt_of_pos m hpos
  have hm : ((m % (ℓ - 1 : ℕ)).toNat : ℤ) ≡ m [ZMOD (ℓ - 1 : ℕ)] := by
    rw [Int.toNat_of_nonneg h0]
    exact Int.mod_modEq _ _
  refine ⟨(⟨n, hn⟩, ⟨(m % (ℓ - 1 : ℕ)).toNat, by omega⟩), ?_, fun ⟨n', m'⟩ ⟨e'⟩ ↦ ?_⟩
  · exact ⟨e.trans ((nonempty_equiv_serreWeight_iff hn).mpr ⟨rfl, hm.symm⟩).some⟩
  · obtain ⟨hnn, hmm⟩ := (nonempty_equiv_serreWeight_iff hn).mp ⟨e.symm.trans e'⟩
    have := (Int.natCast_modEq_iff.mp (hm.trans hmm)).eq_of_lt_of_lt (by omega) m'.isLt
    exact Prod.ext (Fin.ext hnn.symm) (Fin.ext this.symm)

end TauCeti
