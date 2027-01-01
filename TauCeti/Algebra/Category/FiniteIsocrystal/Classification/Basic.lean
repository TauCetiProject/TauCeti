/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes
import TauCeti.Algebra.BigOperators.Group.Finset.Defs

/-!
# The Dieudonné–Manin classification of finite isocrystals

Let `σ` be an automorphism of a field `L`, and let `π ∈ L` be nonzero. For a finite multiset `S` of
rational numbers, `TauCeti.FiniteIsocrystal.standardBlockSum σ hπ S` is the direct sum of the
standard blocks `D(q.num, q.den)` over the elements `q` of `S`, with multiplicity. The numerator and
denominator of a rational number are coprime, so these are the finite direct sums of blocks
`D(s, r)` with `r > 0` and `s` and `r` coprime.

A finite isocrystal is isomorphic to `standardBlockSum σ hπ S` exactly when its Frobenius has block
slopes `S` (`LinearMap.HasBlockSlopes`). This translates the results of
`TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes` on semilinear maps into statements about the
category of finite isocrystals. In particular, if `L` is the fraction field of a complete discrete
valuation ring with algebraically closed residue field, `π` is a uniformizer, and `σ` fixes `π` and
lifts a positive power of Frobenius, then every finite isocrystal is isomorphic to
`standardBlockSum σ hπ S` for exactly one multiset `S`.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockSum σ hπ S`: the direct sum of the blocks
  `D(q.num, q.den)` for `q` in `S`.

## Main results

* `TauCeti.FiniteIsocrystal.hasBlockSlopes_pi`,
  `TauCeti.FiniteIsocrystal.hasBlockSlopes_standardBlock`: the block slopes of a finite direct sum
  and of a coprime standard block.
* `TauCeti.FiniteIsocrystal.nonempty_iso_standardBlockSum_iff`,
  `TauCeti.FiniteIsocrystal.nonempty_iso_standardBlock_iff`,
  `TauCeti.FiniteIsocrystal.nonempty_iso_pi_standardBlock_iff`: an isocrystal is isomorphic to a
  direct sum of coprime blocks exactly when its Frobenius has the slopes of the blocks as block
  slopes.
* `TauCeti.FiniteIsocrystal.nonempty_iso_iff_of_hasBlockSlopes`: if `σ` fixes `π` and preserves a
  valuation `v` with `v π ≠ 1`, isocrystals with block slopes `S` and `T` are isomorphic exactly
  when `S = T`.
* `TauCeti.FiniteIsocrystal.existsUnique_nonempty_iso_standardBlockSum`: the Dieudonné–Manin
  classification over a complete discrete valuation ring.

The cases of `k((X))` and of the completed maximal unramified extension of a nonarchimedean local
field are in `TauCeti.Algebra.Category.FiniteIsocrystal.EqualCharacteristic` and
`TauCeti.Algebra.Category.FiniteIsocrystal.Classification.LocalField`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open CategoryTheory Function IsLocalRing Module

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] (σ : L ≃ₐ[E] L)
  {π : L} (hπ : π ≠ 0)

/-- The direct sum of the standard blocks `D(q.num, q.den)` over the elements `q` of a finite
multiset `S` of rational numbers, with multiplicity. -/
abbrev standardBlockSum (S : Multiset ℚ) : FiniteIsocrystal.{u} σ :=
  pi fun q : S => standardBlock σ hπ (q : ℚ).num (q : ℚ).den

variable {σ hπ} {D D' : FiniteIsocrystal.{u} σ} {S T : Multiset ℚ}

/-- The block slopes of a finite direct sum of isocrystals are the sum of the multisets of block
slopes. -/
theorem hasBlockSlopes_pi {I : Type} [Fintype I] {D : I → FiniteIsocrystal.{u} σ}
    {S : I → Multiset ℚ} (h : ∀ i, (D i).frobenius.HasBlockSlopes π (S i)) :
    (pi D).frobenius.HasBlockSlopes π (∑ i, S i) :=
  LinearMap.HasBlockSlopes.piMap (Ψ := piFrobenius D) (piFrobenius_apply D) h

/-- For coprime `s` and `r` with `r > 0`, the Frobenius of `D(s, r)` has the block slope `s / r`,
once. -/
theorem hasBlockSlopes_standardBlock {s : ℤ} {r : ℕ} (hr : 0 < r) (hsr : s.natAbs.Coprime r) :
    (standardBlock σ hπ s r).frobenius.HasBlockSlopes π {(s : ℚ) / r} :=
  LinearMap.hasBlockSlopes_standardBlockFrobenius hr hsr

/-- The Frobenius of a finite direct sum of blocks `D(s i, r i)`, with `r i > 0` and `s i` and `r i`
coprime, has block slopes `s i / r i`. -/
theorem hasBlockSlopes_pi_standardBlock {I : Type} [Fintype I] {s : I → ℤ} {r : I → ℕ}
    (hr : ∀ i, 0 < r i) (hsr : ∀ i, (s i).natAbs.Coprime (r i)) :
    (pi fun i => standardBlock σ hπ (s i) (r i)).frobenius.HasBlockSlopes π
      (Finset.univ.val.map fun i => (s i : ℚ) / r i) := by
  rw [← Finset.sum_multiset_map_singleton]
  exact hasBlockSlopes_pi fun i => hasBlockSlopes_standardBlock (hr i) (hsr i)

/-- The Frobenius of `standardBlockSum σ hπ S` has block slopes `S`. -/
theorem hasBlockSlopes_standardBlockSum :
    (standardBlockSum σ hπ S).frobenius.HasBlockSlopes π S := by
  simpa only [Rat.num_div_den, Multiset.map_univ_coe] using
    hasBlockSlopes_pi_standardBlock (hπ := hπ) (fun q : S => (q : ℚ).den_pos)
      fun q => (q : ℚ).reduced

/-- A finite isocrystal is isomorphic to the direct sum of blocks `D(s i, r i)`, with `r i > 0` and
`s i` and `r i` coprime, exactly when its Frobenius has block slopes `s i / r i`. -/
theorem nonempty_iso_pi_standardBlock_iff {I : Type} [Fintype I] {s : I → ℤ} {r : I → ℕ}
    (hr : ∀ i, 0 < r i) (hsr : ∀ i, (s i).natAbs.Coprime (r i)) :
    Nonempty (D ≅ pi fun i => standardBlock σ hπ (s i) (r i)) ↔
      D.frobenius.HasBlockSlopes π (Finset.univ.val.map fun i => (s i : ℚ) / r i) :=
  nonempty_iso_iff_exists_linearEquiv.trans
    (hasBlockSlopes_pi_standardBlock hr hsr).exists_linearEquiv_iff_hasBlockSlopes

/-- A finite isocrystal is isomorphic to the block `D(q.num, q.den)` exactly when its Frobenius has
the block slope `q`, once. -/
theorem nonempty_iso_standardBlock_iff {q : ℚ} :
    Nonempty (D ≅ standardBlock σ hπ q.num q.den) ↔ D.frobenius.HasBlockSlopes π {q} := by
  have h := hasBlockSlopes_standardBlock (σ := σ) (hπ := hπ) q.den_pos q.reduced
  rw [Rat.num_div_den] at h
  exact nonempty_iso_iff_exists_linearEquiv.trans h.exists_linearEquiv_iff_hasBlockSlopes

/-- A finite isocrystal is isomorphic to `standardBlockSum σ hπ S` exactly when its Frobenius has
block slopes `S`. -/
theorem nonempty_iso_standardBlockSum_iff :
    Nonempty (D ≅ standardBlockSum σ hπ S) ↔ D.frobenius.HasBlockSlopes π S :=
  nonempty_iso_iff_exists_linearEquiv.trans
    hasBlockSlopes_standardBlockSum.exists_linearEquiv_iff_hasBlockSlopes

/-- If `σ` fixes `π ≠ 0` and preserves a valuation `v` with `v π ≠ 1`, two finite isocrystals with
block slopes `S` and `T` are isomorphic exactly when `S = T`. -/
theorem nonempty_iso_iff_of_hasBlockSlopes {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (hD : D.frobenius.HasBlockSlopes π S) (hD' : D'.frobenius.HasBlockSlopes π T) :
    Nonempty (D ≅ D') ↔ S = T :=
  nonempty_iso_iff_exists_linearEquiv.trans (hD.exists_linearEquiv_iff hv hπ hvπ hσπ hD')

section IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {ϖ : O} [Algebra O L] [IsFractionRing O L]

/-- **The Dieudonné–Manin classification of finite isocrystals.** Let `O` be a complete discrete
valuation ring with algebraically closed residue field of characteristic `p`, let `φ` be an
endomorphism of `O` which fixes the uniformizer `ϖ` and lifts the `p ^ f`-power Frobenius, with
`f ≠ 0`, and let `σ` be an automorphism of the fraction field extending `φ`. Every finite isocrystal
over `σ` is a direct sum of blocks `D(s, r)` with `s` and `r` coprime, and the multiset of the
slopes `s / r` is unique. -/
theorem existsUnique_nonempty_iso_standardBlockSum
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hϖ : Irreducible ϖ) (hφϖ : φ ϖ = ϖ)
    {hϖL : algebraMap O L ϖ ≠ 0} (D : FiniteIsocrystal.{u} σ) :
    ∃! S : Multiset ℚ, Nonempty (D ≅ standardBlockSum σ hϖL S) := by
  simpa only [nonempty_iso_standardBlockSum_iff] using
    LinearMap.existsUnique_hasBlockSlopes hσ hf hφ hϖ hφϖ D.frobenius_injective

end IsDiscreteValuationRing

end TauCeti.FiniteIsocrystal
