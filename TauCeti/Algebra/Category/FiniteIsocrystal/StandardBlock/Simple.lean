/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Simple
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.LinearAlgebra.Pi.Descent

/-!
# Simplicity of the standard blocks `D(s, r)`

Let `L` be a field with an automorphism `σ`, and let `π ∈ L` be nonzero and fixed by `σ`. This
file decides when the standard block `D(s, r)` of `TauCeti.FiniteIsocrystal.standardBlock` is a
simple finite isocrystal: if `σ` preserves a discrete valuation of rank one of which `π` is a
uniformizer, then for `r > 0` the block `D(s, r)` is simple exactly when `s` and `r` are coprime.

The argument for coprime `(s, r)` goes through sub-isocrystals. On `D(s, r)` the iterate `Φ ^ r`
is `π ^ s` times the coordinatewise action of `σ ^ r`, so a Frobenius-stable subspace `W` is
stable under coordinatewise `σ ^ r`. Coordinatewise descent
(`LinearMap.exists_basis_forall_apply_eq`) gives a basis of `W` whose coordinates are fixed by
`σ ^ r`, on which `Φ ^ r` acts as `π ^ s`.
So `W` is isoclinic of slope `s / r`, and the denominator of a Newton slope divides its
multiplicity (`LinearMap.HasNewtonSlopes.den_dvd_card_filter`): the denominator of `s / r`
divides `dim W`. For coprime `(s, r)` that denominator is `r = dim D(s, r)`, so `W` is `0` or
everything.

Conversely, if `r > 0`, `s = d m` and `r = d n` with `d > 1`, the vector
`w = ∑_(j < d) π ^ (-(m j)) • Φ ^ (j n) e_0` is nonzero and satisfies `Φ ^ n w = π ^ m • w`. The
endomorphism with `e_0 ↦ w` and the endomorphism with `e_0 ↦ Φ ^ n e_0 - π ^ m • e_0` are nonzero,
and the first one after the second one is zero. So the endomorphism ring of `D(s, r)` has zero
divisors, and `D(s, r)` is not simple by Schur's lemma. For instance `D(2, 2)` is not simple. The
block `D(s, 0)` is zero, hence not simple either. This direction needs no valuation. Under the
valuation hypothesis, for `r > 0`, the endomorphism ring of `D(s, r)` is therefore a domain exactly
when `s` and `r` are coprime.

In the motivating case `L` is the completion of the maximal unramified extension of a
nonarchimedean local field with uniformizer `π`, or `k((π))` in equal characteristic, and `σ` is
the arithmetic Frobenius. The coprime blocks are then the simple objects of the Dieudonné–Manin
classification, and by Schur's lemma (`CategoryTheory.isIso_of_hom_simple` and the
`DivisionRing (End X)` instance of `Mathlib.CategoryTheory.Preadditive.Schur`) their
endomorphism algebras are division algebras. The specialization to `k((X))` with the coefficient
Frobenius is `TauCeti.FiniteIsocrystal.simple_standardBlock_iff_of_coefficientFrobenius` in
`TauCeti.Algebra.Category.FiniteIsocrystal.EqualCharacteristic`.

## Main results

* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_restrict_standardBlock`: a Frobenius-stable subspace
  of `D(s, r)` has a basis on which `Φ ^ r` acts as `π ^ s`, so it has the constant Newton slopes
  `s / r`.
* `TauCeti.FiniteIsocrystal.standardBlock_den_dvd_finrank`: the denominator of `s / r` divides
  the dimension of every Frobenius-stable subspace of `D(s, r)`.
* `TauCeti.FiniteIsocrystal.simple_standardBlock`: `D(s, r)` is simple for coprime `(s, r)`.
* `TauCeti.FiniteIsocrystal.exists_ne_zero_frobenius_iterate_eq_zpow_smul`: for `d n > 0`, the
  block `D(d m, d n)` has a nonzero vector `w` with `Φ ^ n w = π ^ m • w`.
* `TauCeti.FiniteIsocrystal.not_noZeroDivisors_end_standardBlock`: for `r > 0`, the endomorphism
  ring of `D(s, r)` has zero divisors when `s` and `r` are not coprime.
* `TauCeti.FiniteIsocrystal.not_simple_standardBlock`: `D(s, r)` is not simple when `s` and `r`
  are not coprime.
* `TauCeti.FiniteIsocrystal.simple_standardBlock_iff`: for `r > 0`, `D(s, r)` is simple iff `s`
  and `r` are coprime.
* `TauCeti.FiniteIsocrystal.isDomain_end_standardBlock_iff`: for `r > 0`, the endomorphism ring of
  `D(s, r)` is a domain iff `s` and `r` are coprime.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3: the discussion before Proposition 8.2.6,
  Definition 8.2.7 and Proposition 8.2.8.
-/

public section

open CategoryTheory Function Module

universe u

namespace TauCeti

namespace FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {hπ : π ≠ 0} {s : ℤ} {r : ℕ}

/-! ### Sub-isocrystals of `D(s, r)` -/

section Sub

variable {W : Submodule L (standardBlock σ hπ s r)}

/-- **Sub-isocrystals of `D(s, r)` are isoclinic of slope `s / r`.** If `σ` fixes `π`, every
Frobenius-stable subspace `W` of `D(s, r)` has a basis on which `Φ ^ r` acts as `π ^ s`, so the
Frobenius of `W` has the constant Newton slopes `s / r`. -/
theorem hasNewtonSlopes_restrict_standardBlock (hσπ : σ π = π)
    (hW : ∀ x ∈ W, (standardBlock σ hπ s r).frobenius x ∈ W) :
    ((standardBlock σ hπ s r).frobenius.restrict hW).HasNewtonSlopes π
      fun _ : Fin (finrank L W) => (s : ℚ) / r := by
  set D := standardBlock σ hπ s r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- `D(s, 0)` is zero, so `W` has the empty basis.
    have h0 : finrank L W = 0 :=
      Nat.le_zero.1 ((Submodule.finrank_le W).trans_eq (finrank_standardBlock σ hπ s 0))
    exact LinearMap.hasNewtonSlopes_iff.2 ⟨finBasis L W, 1, fun _ => 0, one_pos,
      fun k => (Fin.cast h0 k).elim0, fun k => (Fin.cast h0 k).elim0⟩
  have hσπ' : σ.toRingEquiv π = π := by rw [AlgEquiv.coe_toRingEquiv]; exact hσπ
  -- In coordinates, `Φ ^ r x = π ^ s • σ ^ r x`.
  have hiter (x : D) : D.frobenius^[r] x = π ^ s • fun i => σ^[r] ((x : Fin r → L) i) := by
    funext i
    rw [standardBlock_frobenius, standardBlockFrobenius_iterate_rank_apply hσπ']
    simp
  have hWr (x : D) (hx : x ∈ W) : D.frobenius^[r] x ∈ W := Set.MapsTo.iterate hW r hx
  -- `W` is stable under coordinatewise `σ ^ r`, so it has a basis with `σ ^ r`-fixed coordinates.
  obtain ⟨b, hb⟩ := LinearMap.exists_basis_forall_apply_eq (W.subtype : W →ₗ[L] Fin r → L)
    (G := Unit) (fun _ => σ^[r]) (fun _ => iterate_map_zero σ r) (fun _ => iterate_map_one σ r)
    fun _ x => ⟨⟨π ^ (-s) • D.frobenius^[r] x, W.smul_mem _ (hWr x x.property)⟩, by
      simp [hiter, smul_smul, zpow_ne_zero s hπ]⟩
  refine LinearMap.hasNewtonSlopes_iff.2
    ⟨b, r, fun _ => s, hr, fun _ => by
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hr.ne')], fun k => ?_⟩
  have hsemi : Semiconj (Subtype.val : W → D) (D.frobenius.restrict hW) D.frobenius :=
    fun x => LinearMap.coe_restrict_apply hW x
  apply Subtype.val_injective
  rw [hsemi.iterate_right, hiter, Submodule.coe_smul]
  congr 1
  funext i
  exact hb k () i

/-- The denominator of `s / r` divides the dimension of every Frobenius-stable subspace of
`D(s, r)`, if `σ` fixes a uniformizer `π` of a discrete valuation of rank one which it
preserves. -/
theorem standardBlock_den_dvd_finrank {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπu : v.IsUniformizer π) (hσπ : σ π = π)
    (hW : ∀ x ∈ W, (standardBlock σ hπ s r).frobenius x ∈ W) :
    ((s : ℚ) / r).den ∣ finrank L W := by
  have h := (hasNewtonSlopes_restrict_standardBlock hσπ hW).den_dvd_card_filter
    (σ := (σ : L →+* L)) hv hπu ((s : ℚ) / r)
  simpa using h

end Sub

/-- **The coprime standard blocks are simple.** If `σ` fixes a uniformizer `π` of a discrete
valuation of rank one which it preserves, and `s` and `r > 0` are coprime, then `D(s, r)` is a
simple finite isocrystal. -/
theorem simple_standardBlock [NeZero r] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπu : v.IsUniformizer π) (hσπ : σ π = π) (hsr : s.natAbs.Coprime r) :
    Simple (standardBlock σ hπ s r) := by
  refine (simple_iff _).2 ⟨inferInstanceAs (Nontrivial (Fin r → L)), fun W hW => ?_⟩
  have hden : ((s : ℚ) / r).den = r := by
    have := Rat.den_div_eq_of_coprime (a := s) (b := r) (by exact_mod_cast Nat.pos_of_neZero r)
      (by simpa using hsr)
    exact_mod_cast this
  have hdvd := standardBlock_den_dvd_finrank hv hπu hσπ hW
  rw [hden] at hdvd
  have hle : finrank L W ≤ r := (Submodule.finrank_le W).trans_eq (finrank_standardBlock σ hπ s r)
  rcases Nat.eq_zero_or_pos (finrank L W) with h0 | hpos
  · exact Or.inl (Submodule.finrank_eq_zero.1 h0)
  · refine Or.inr (Submodule.eq_top_of_finrank_eq ?_)
    rw [finrank_standardBlock]
    exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)

/-! ### Non-coprime blocks -/

/-- If `0 < n` and `d * n ≤ r`, the coordinate at `e_0` of `∑_(j < d) c_j • Φ ^ (j n) e_0` in
`D(s, r)` is `c_0`: the vectors `Φ ^ (j n) e_0 = e_(j n)` with `0 < j` vanish there. -/
private theorem sum_smul_frobenius_iterate_single_zero_apply_zero [NeZero r] {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hdn : d * n ≤ r) (c : ℕ → L) :
    (∑ j ∈ Finset.range d,
      c j • (standardBlock σ hπ s r).frobenius^[j * n] (Pi.single 0 1) : Fin r → L) 0 = c 0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single 0]
  · simp only [zero_mul, iterate_zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
  · intro j hj hj0
    have hjn : j * n < r := (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hj) hn).trans_le hdn
    rw [Pi.smul_apply, standardBlock_frobenius_iterate_single_zero ⟨j * n, hjn⟩,
      Pi.single_eq_of_ne, smul_zero]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    exact fun h => hj0 ((Nat.mul_eq_zero.1 h.symm).resolve_right hn.ne')
  · exact fun h => (h (Finset.mem_range.2 hd)).elim

/-- If `σ` fixes `π`, the block `D(d m, d n)` with `d n > 0` has a nonzero vector `w` with
`Φ ^ n w = π ^ m • w`. So it receives a nonzero morphism from `D(m, n)` (`standardBlockLift`). -/
theorem exists_ne_zero_frobenius_iterate_eq_zpow_smul [NeZero r] (hσπ : σ π = π) {d n : ℕ} {m : ℤ}
    (hs : s = d * m) (hr : r = d * n) :
    ∃ w : standardBlock σ hπ s r, w ≠ 0 ∧
      (standardBlock σ hπ s r).frobenius^[n] w = π ^ m • w := by
  set D := standardBlock σ hπ s r
  obtain ⟨hd0, hn0⟩ := Nat.mul_ne_zero_iff.1 (hr ▸ NeZero.ne r)
  set e : D := Pi.single 0 1
  have he : D.frobenius^[d * n] e = π ^ ((d : ℤ) * m) • e := by
    rw [← hr, ← hs]
    exact standardBlock_frobenius_iterate_rank_single_zero
  have hw := frobenius_iterate_sum_smul_zpow_smul_frobenius_iterate hσπ hπ he (y := 1)
    fun _ => by simp
  simp only [Pi.one_apply, one_smul] at hw
  rw [Fin.sum_univ_eq_sum_range (fun j => π ^ (-(m * j)) • D.frobenius^[j * n] e)] at hw
  refine ⟨_, fun h => ?_, hw⟩
  -- The coordinate of `w` at `e_0` is `1`, from the term `j = 0`.
  have h0 := sum_smul_frobenius_iterate_single_zero_apply_zero (σ := σ) (hπ := hπ) (s := s)
    (Nat.pos_of_ne_zero hn0) (Nat.pos_of_ne_zero hd0) hr.ge fun j : ℕ => π ^ (-(m * j))
  rw [h] at h0
  have h1 : (1 : L) = (0 : D) 0 := by simpa using h0.symm
  -- The carrier of `D` is `Fin r → L`, whose zero vector is the zero function.
  exact one_ne_zero h1

/-- **The endomorphism ring of a non-coprime block has zero divisors.** If `σ` fixes `π` and `s` and
`r > 0` are not coprime, then `End D(s, r)` has zero divisors. -/
theorem not_noZeroDivisors_end_standardBlock [NeZero r] (hσπ : σ π = π)
    (hsr : ¬s.natAbs.Coprime r) : ¬NoZeroDivisors (End (standardBlock σ hπ s r)) := by
  intro _
  obtain ⟨d, hd, hds, n, hn⟩ := Nat.Prime.not_coprime_iff_dvd.1 hsr
  obtain ⟨m, hm⟩ := Int.natCast_dvd.2 hds
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left (hn ▸ NeZero.pos r)
  have hnr : n < r := hn ▸ lt_mul_left hn0 hd.one_lt
  have hfix (k : ℕ) (l : ℤ) : σ^[k] (π ^ l) = π ^ l := iterate_fixed (by rw [map_zpow₀, hσπ]) k
  set D := standardBlock σ hπ s r
  set e : D := Pi.single 0 1
  have he : D.frobenius^[r] e = π ^ s • e := standardBlock_frobenius_iterate_rank_single_zero
  obtain ⟨w, hw0, hw⟩ : ∃ w : D, w ≠ 0 ∧ D.frobenius^[n] w = π ^ m • w :=
    exists_ne_zero_frobenius_iterate_eq_zpow_smul (hπ := hπ) hσπ hm hn
  have hwr : D.frobenius^[r] w = π ^ s • w := by
    have h := LinearMap.iterate_mul_apply_eq_zpow_smul (by simpa using hσπ) hw d
    rwa [mul_comm n d, ← hn, mul_comm m, ← hm] at h
  have hur : D.frobenius^[r] (D.frobenius^[n] e - π ^ m • e) =
      π ^ s • (D.frobenius^[n] e - π ^ m • e) := by
    simp [iterate_map_sub, (Commute.iterate_iterate_self D.frobenius r n).eq e, he, hfix,
      frobenius_iterate_smul, smul_sub, smul_comm (π ^ m)]
  let f : End D := .of (standardBlockLift w hwr)
  let g : End D := .of (standardBlockLift _ hur)
  have hf : f.asHom.hom e = w := standardBlockLift_hom_single_zero w hwr
  have hg : g.asHom.hom e = D.frobenius^[n] e - π ^ m • e := standardBlockLift_hom_single_zero _ hur
  have hfn : f.asHom.hom (D.frobenius^[n] e) = π ^ m • w := by
    rw [Hom.hom_frobenius_iterate, hf, hw]
  have hfg : f * g = 0 := standardBlock_end_ext (by
    rw [End.mul_asHom, hom_comp, LinearMap.comp_apply, hg]
    simp [hf, hfn])
  rcases mul_eq_zero.1 hfg with h | h
  · exact hw0 (by simp [← hf, h])
  · -- `Φ ^ n e_0 = e_n` is not a multiple of `e_0`, because `0 < n < r`.
    have hne : (⟨n, hnr⟩ : Fin r) ≠ 0 := fun h => hn0.ne' (congrArg Fin.val h)
    have h0 : D.frobenius^[n] e = π ^ m • e := sub_eq_zero.1 (hg.symm.trans (by simp [h]))
    rw [standardBlock_frobenius_iterate_single_zero ⟨n, hnr⟩, Pi.smul_single_one] at h0
    simpa [hne] using Pi.single_eq_single_iff.1 h0

/-- **The non-coprime standard blocks are not simple.** If `σ` fixes `π` and `s` and `r` are not
coprime, then `D(s, r)` is not simple. The case `r = 0` is included. -/
theorem not_simple_standardBlock (hσπ : σ π = π) (hsr : ¬s.natAbs.Coprime r) :
    ¬Simple (standardBlock σ hπ s r) := by
  intro hsimple
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- `D(s, 0)` is zero, hence not simple.
    exact not_nontrivial (Fin 0 → L) ((simple_iff _).1 hsimple).1
  have : NeZero r := ⟨hr.ne'⟩
  -- By Schur's lemma the endomorphism ring would be a division ring.
  exact not_noZeroDivisors_end_standardBlock (hπ := hπ) hσπ hsr inferInstance

/-- **Simplicity of the standard blocks.** If `σ` fixes a uniformizer `π` of a discrete valuation
of rank one which it preserves, then for `r > 0` the standard block `D(s, r)` is simple exactly
when `s` and `r` are coprime. -/
theorem simple_standardBlock_iff [NeZero r] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπu : v.IsUniformizer π) (hσπ : σ π = π) :
    Simple (standardBlock σ hπ s r) ↔ s.natAbs.Coprime r :=
  ⟨fun h => by_contra fun hsr => not_simple_standardBlock hσπ hsr h,
    simple_standardBlock hv hπu hσπ⟩

/-- **The endomorphism ring of `D(s, r)` is a domain exactly when `s` and `r` are coprime**, for
`r > 0`, if `σ` fixes a uniformizer `π` of a discrete valuation of rank one which it preserves. It
is then a division ring, by the `DivisionRing (End X)` instance of
`Mathlib.CategoryTheory.Preadditive.Schur` and `simple_standardBlock`. -/
theorem isDomain_end_standardBlock_iff [NeZero r] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπu : v.IsUniformizer π) (hσπ : σ π = π) :
    IsDomain (End (standardBlock σ hπ s r)) ↔ s.natAbs.Coprime r := by
  refine ⟨fun _ => by_contra fun hsr =>
    not_noZeroDivisors_end_standardBlock (hπ := hπ) hσπ hsr inferInstance, fun hsr => ?_⟩
  have := simple_standardBlock (hπ := hπ) hv hπu hσπ hsr
  infer_instance

end FiniteIsocrystal

end TauCeti
