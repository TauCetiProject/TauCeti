/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Simple

/-!
# The coprime standard blocks are the ones whose endomorphism ring is a domain

Let `σ` be an automorphism of a field `L` over a commutative ring `E`, and let `π ∈ L` be nonzero
and fixed by `σ`. If `s` and `r > 0` have a common divisor `d > 1`, the endomorphism ring of the
standard block `D(s, r)` has zero divisors, whatever the fixed field of `σ` is.

Suppose moreover that `σ` preserves a discrete valuation of rank one on `L` with uniformizer `π`.
For coprime `s` and `r > 0` the block `D(s, r)` is then simple
(`TauCeti.FiniteIsocrystal.simple_standardBlock`), so its endomorphism ring is a division ring. So
under this hypothesis the endomorphism ring of `D(s, r)` is a domain exactly when `s` and `r` are
coprime.

For `s = d m` and `r = d n` with `d > 1`, the block `D(s, r)` has a nonzero vector `w` with
`Φ ^ n w = π ^ m • w` (`TauCeti.FiniteIsocrystal.exists_ne_zero_frobenius_iterate_eq_zpow_smul`).
The endomorphism with `e_0 ↦ w` and the endomorphism with `e_0 ↦ Φ ^ n e_0 - π ^ m • e_0` are
nonzero, and the first one after the second one is zero.

## Main results

* `TauCeti.FiniteIsocrystal.not_noZeroDivisors_end_standardBlock`: the endomorphism ring of a
  non-coprime block has zero divisors.
* `TauCeti.FiniteIsocrystal.isDomain_end_standardBlock_iff`: if `σ` preserves a discrete valuation
  of rank one and fixes its uniformizer `π`, the endomorphism ring of `D(s, r)` is a domain exactly
  when `s` and `r` are coprime.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7 and Proposition 8.2.8.
-/

public section

open CategoryTheory Function

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {hπ : π ≠ 0} {s : ℤ} {r : ℕ}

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
  obtain ⟨w, hw0, hw⟩ := exists_ne_zero_frobenius_iterate_eq_zpow_smul (hπ := hπ) hσπ hm hn
  have hwr : D.frobenius^[r] w = π ^ s • w := by
    have h := LinearMap.iterate_mul_apply_eq_zpow_smul (by simpa using hσπ) hw d
    rwa [mul_comm n d, ← hn, mul_comm m, ← hm] at h
  have hur : D.frobenius^[r] (D.frobenius^[n] e - π ^ m • e) =
      π ^ s • (D.frobenius^[n] e - π ^ m • e) := by
    rw [iterate_map_sub, ← iterate_add_apply, add_comm, iterate_add_apply, he,
      frobenius_iterate_smul, frobenius_iterate_smul, hfix, hfix, he, smul_sub,
      smul_comm (π ^ m)]
  let f : End D := .of (standardBlockLift w hwr)
  let g : End D := .of (standardBlockLift _ hur)
  have hf : f.asHom.hom e = w := standardBlockLift_hom_single_zero w hwr
  have hg : g.asHom.hom e = D.frobenius^[n] e - π ^ m • e := standardBlockLift_hom_single_zero _ hur
  have hfg : f * g = 0 := standardBlock_end_ext (by
    rw [End.mul_asHom, hom_comp, LinearMap.comp_apply, hg, map_sub, map_smul,
      Hom.hom_frobenius_iterate, hf, hw, sub_self, End.zero_asHom, hom_zero,
      LinearMap.zero_apply])
  rcases mul_eq_zero.1 hfg with h | h
  · exact hw0 (by rw [← hf, h, End.zero_asHom, hom_zero, LinearMap.zero_apply])
  · -- `Φ ^ n e_0 = e_n` is not a multiple of `e_0`, because `0 < n < r`.
    rw [h, End.zero_asHom, hom_zero, LinearMap.zero_apply, eq_comm, sub_eq_zero,
      standardBlock_frobenius_iterate_single_zero ⟨n, hnr⟩] at hg
    have hne : (⟨n, hnr⟩ : Fin r) ≠ 0 := fun h => hn0.ne' (congrArg Fin.val h)
    have h1 := congrFun hg ⟨n, hnr⟩
    rw [Pi.single_eq_same, Pi.smul_apply, show e ⟨n, hnr⟩ = 0 from Pi.single_eq_of_ne hne 1,
      smul_zero] at h1
    exact one_ne_zero h1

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

end TauCeti.FiniteIsocrystal
