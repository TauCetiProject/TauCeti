/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Simple
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.RingTheory.Isocrystal.DecentBasis
public import TauCeti.RingTheory.LaurentSeries.CoefficientFrobenius
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.RingTheory.LaurentSeries.Basic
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

Conversely, if `d = gcd(s, r) > 1`, write `s = d s'` and `r = d r'`. The vector
`v = ∑_(j < d) π ^ (-(s' j)) Φ ^ (j r') e_0` satisfies `Φ ^ r' v = π ^ s' v`, so it is the image
of `e_0` under a morphism `D(s', r') → D(s, r)`, whose range is a nonzero Frobenius-stable
subspace of dimension at most `r' < r`. For instance `D(2, 2)` is not simple. This direction
needs no valuation.

In the motivating case `L` is the completion of the maximal unramified extension of a
nonarchimedean local field with uniformizer `π`, or `k((π))` in equal characteristic, and `σ` is
the arithmetic Frobenius. The coprime blocks are then the simple objects of the Dieudonné–Manin
classification, and by Schur's lemma (`CategoryTheory.isIso_of_hom_simple` and the
`DivisionRing (End X)` instance of `Mathlib.CategoryTheory.Preadditive.Schur`) their
endomorphism algebras are division algebras.

## Main results

* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_restrict_standardBlock`: a Frobenius-stable subspace
  of `D(s, r)` has a basis on which `Φ ^ r` acts as `π ^ s`, so it has the constant Newton slopes
  `s / r`.
* `TauCeti.FiniteIsocrystal.standardBlock_den_dvd_finrank`: the denominator of `s / r` divides
  the dimension of every Frobenius-stable subspace of `D(s, r)`.
* `TauCeti.FiniteIsocrystal.simple_standardBlock`: `D(s, r)` is simple for coprime `(s, r)`.
* `TauCeti.FiniteIsocrystal.frobenius_iterate_sum_zpow_smul_frobenius_iterate`: from a vector
  `e` with `Φ ^ (d n) e = π ^ (d m) e`, the sum `∑_(j < d) π ^ (-(m j)) Φ ^ (j n) e` satisfies
  `Φ ^ n v = π ^ m v`.
* `TauCeti.FiniteIsocrystal.not_simple_standardBlock`: `D(s, r)` is not simple when `s` and `r`
  are not coprime.
* `TauCeti.FiniteIsocrystal.simple_standardBlock_iff`: for `r > 0`, `D(s, r)` is simple iff `s`
  and `r` are coprime.
* `TauCeti.FiniteIsocrystal.simple_standardBlock_iff_of_coefficientFrobenius`: the same over
  `k((X))` with the coefficient `p ^ f`-Frobenius and `π = X`, where the `X`-adic valuation
  supplies the hypotheses.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, before Proposition 8.2.6 and Proposition 8.2.8.
-/

public section

open CategoryTheory Function Module
open scoped LaurentSeries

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
    (σ := (σ : L →+* L)) hv hπu hσπ ((s : ℚ) / r)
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

/-- If `σ` fixes `π ≠ 0` and `Φ ^ (d n) e = π ^ (d m) • e`, then the vector
`v = ∑_(j < d) π ^ (-(m j)) • Φ ^ (j n) e` satisfies `Φ ^ n v = π ^ m • v`. So a vector on which
`Φ ^ (d n)` acts by `π ^ (d m)` gives a morphism out of `D(m, n)`. -/
theorem frobenius_iterate_sum_zpow_smul_frobenius_iterate (hσπ : σ π = π) (hπ : π ≠ 0)
    {D : FiniteIsocrystal.{u} σ} {n d : ℕ} {m : ℤ} {e : D}
    (he : D.frobenius^[d * n] e = π ^ (d * m) • e) :
    D.frobenius^[n] (∑ j ∈ Finset.range d, π ^ (-(m * j)) • D.frobenius^[j * n] e) =
      π ^ m • ∑ j ∈ Finset.range d, π ^ (-(m * j)) • D.frobenius^[j * n] e := by
  have hσ (k : ℤ) : σ^[n] (π ^ k) = π ^ k := iterate_fixed (by rw [map_zpow₀, hσπ]) n
  rw [TauCeti.iterate_map_sum]
  simp only [frobenius_iterate_smul, hσ, ← iterate_add_apply]
  rcases d with _ | d
  · simp
  -- The last term of the left side wraps around to the first term of the right side.
  rw [Finset.sum_range_succ, Finset.sum_range_succ', smul_add, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← zpow_add₀ hπ]
    congr 2
    · push_cast
      ring
    · ring
  · rw [show n + d * n = (d + 1) * n by ring, he, smul_smul, ← zpow_add₀ hπ]
    simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero, zero_mul, iterate_zero_apply,
      one_smul]
    congr 2
    push_cast
    ring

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

/-- **The non-coprime standard blocks are not simple.** If `σ` fixes `π` and `s` and `r` are not
coprime, then `D(s, r)` is not simple. For `r > 0`, with `d = gcd(s, r)`, it receives a nonzero
morphism from `D(s / d, r / d)`, whose range is a proper nonzero sub-isocrystal; the block
`D(s, 0)` is zero. -/
theorem not_simple_standardBlock (hσπ : σ π = π) (hsr : ¬s.natAbs.Coprime r) :
    ¬Simple (standardBlock σ hπ s r) := by
  intro hsimple
  set D := standardBlock σ hπ s r
  set d := s.natAbs.gcd r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- `D(s, 0)` is zero, hence not simple.
    exact not_nontrivial (Fin 0 → L) ((simple_iff D).1 hsimple).1
  have : NeZero r := ⟨hr.ne'⟩
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hr
  have hd1 : d ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr hsr
  obtain ⟨r', hr'⟩ := Nat.gcd_dvd_right s.natAbs r
  obtain ⟨s', hs'⟩ := Int.natCast_dvd.2 (Nat.gcd_dvd_left s.natAbs r)
  have hr'0 : 0 < r' := Nat.pos_of_mul_pos_left (hr'.symm ▸ hr)
  have : NeZero r' := ⟨hr'0.ne'⟩
  have hr'r : r' < r := by
    rw [hr']
    exact lt_mul_left hr'0 (by omega)
  set e : D := Pi.single 0 1
  have he : D.frobenius^[d * r'] e = π ^ ((d : ℤ) * s') • e := by
    rw [← hr', ← hs']
    exact standardBlock_frobenius_iterate_rank_single_zero
  obtain ⟨w, hwdef⟩ : ∃ w : D, w = ∑ j ∈ Finset.range d, π ^ (-(s' * j)) • D.frobenius^[j * r'] e :=
    ⟨_, rfl⟩
  have hw := frobenius_iterate_sum_zpow_smul_frobenius_iterate hσπ hπ he
  rw [← hwdef] at hw
  -- The coordinate of `w` at `e_0` is `1`, from the term `j = 0`.
  have hw0 : w ≠ 0 := by
    intro h
    have h0 := sum_smul_frobenius_iterate_single_zero_apply_zero (σ := σ) (hπ := hπ) (s := s)
      hr'0 hd0 hr'.ge fun j : ℕ => π ^ (-(s' * j))
    rw [← hwdef, h] at h0
    have h1 : (1 : L) = (0 : D) 0 := by simpa using h0.symm
    -- The carrier of `D` is `Fin r → L`, whose zero vector is the zero function.
    exact one_ne_zero h1
  let f := standardBlockLift (σ := σ) (hπ := hπ) (s := s') (r := r') (D := D) w hw
  rcases (simple_iff D).1 hsimple |>.2 (LinearMap.range f.hom) fun _ => frobenius_mem_range f with
    h | h
  · apply hw0
    rw [← standardBlockLift_hom_single_zero (hπ := hπ) w hw, LinearMap.range_eq_bot.1 h,
      LinearMap.zero_apply]
  · have := LinearMap.finrank_range_le f.hom
    rw [h, finrank_top, finrank_standardBlock, finrank_standardBlock] at this
    omega

/-- **Simplicity of the standard blocks.** If `σ` fixes a uniformizer `π` of a discrete valuation
of rank one which it preserves, then for `r > 0` the standard block `D(s, r)` is simple exactly
when `s` and `r` are coprime. -/
theorem simple_standardBlock_iff [NeZero r] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπu : v.IsUniformizer π) (hσπ : σ π = π) :
    Simple (standardBlock σ hπ s r) ↔ s.natAbs.Coprime r :=
  ⟨fun h => by_contra fun hsr => not_simple_standardBlock hσπ hsr h,
    simple_standardBlock hv hπu hσπ⟩

end FiniteIsocrystal

end TauCeti

/-! ### Equal characteristic -/

namespace TauCeti.FiniteIsocrystal

variable {k : Type u} [Field k] {p : ℕ} [ExpChar k p] [PerfectRing k p] {f : ℕ}
  {E : Type*} [CommRing E] [Algebra E k⸨X⸩] {σ : k⸨X⸩ ≃ₐ[E] k⸨X⸩}

/-- **Simplicity of the equal-characteristic standard blocks.** Over `k((X))`, with `σ` the
coefficient `p ^ f`-Frobenius and `π = X`, the standard block `D(s, r)` with `r > 0` is simple
exactly when `s` and `r` are coprime. -/
theorem simple_standardBlock_iff_of_coefficientFrobenius
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    {hX : (HahnSeries.single 1 1 : k⸨X⸩) ≠ 0} {s : ℤ} {r : ℕ} [NeZero r] :
    Simple (standardBlock σ hX s r) ↔ s.natAbs.Coprime r := by
  have hσx (x : k⸨X⸩) : σ x = LaurentSeries.coefficientFrobenius p f x := by
    rw [← hσ, AlgEquiv.coe_toRingEquiv]
  refine simple_standardBlock_iff (v := Valued.v) (fun x => ?_)
    LaurentSeries.isUniformizer_single_one ?_
  · rw [hσx, LaurentSeries.valuation_coefficientFrobenius]
  · rw [hσx, LaurentSeries.coefficientFrobenius_single, one_pow]

end TauCeti.FiniteIsocrystal
