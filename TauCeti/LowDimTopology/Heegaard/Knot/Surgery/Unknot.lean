/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery
public import TauCeti.LowDimTopology.Heegaard.Unknot

/-!
# The maps `v_s` and `h_s` of the unknot

The genus-zero diagram with two basepoints (`TauCeti.HeegaardRegionSystem.genusZero`) is a doubly
pointed diagram of the unknot. It has a single generator `x`, of Alexander grading `0`
(`TauCeti.HeegaardRegionSystem.isKnotGrading_genusZero`). This file computes the maps of its
integer surgery mapping cone (`TauCeti.LowDimTopology.Heegaard.Knot.Surgery`).

The subcomplex `A_s = C{max(i, j - s) ≤ 0}` of `CFK^∞` is spanned by the cells `[x, i, i]` with
`i ≤ m = min(0, s)`, so it is a copy of `𝔽₂[U]` with generator `[x, m, m]`. The vertical map sends
the cell `[x, i, i]` to `U ^ (-i) x` and the horizontal map sends it to `U ^ (s - i) x`. So the
vertical map is multiplication by `U ^ (-m) = U ^ max(0, -s)` and the horizontal map is
multiplication by `U ^ (s - m) = U ^ max(0, s)`. Precisely, the pairs `(v_s c, h_s c)` for `c` in
`A_s` are exactly the pairs `(U ^ max(0, -s) φ x, U ^ max(0, s) φ x)` for `φ ∈ 𝔽₂[U]`
(`TauCeti.HeegaardRegionSystem.range_knotSurgeryMaps_genusZero`). Since the vertical map is
injective (`TauCeti.HeegaardRegionSystem.knotSurgeryVerticalMap_injective`), this identifies `A_s`
with `𝔽₂[U]` and the two maps with these multiplications. Both basepoints lie in the single region,
so the diagrams pointed at `w` and at `z` are the same diagram, and the map `h_s` of the mapping
cone is the horizontal map itself.

These are the maps of the surgery mapping cone of the unknot whose completion over `𝔽₂[[U]]` is
`TauCeti.unknotSurgeryConeMap`, identified with the completed lattice complex of the one-vertex
plumbing in `TauCeti.LowDimTopology.Plumbing.Covector.UnknotSurgery`.

## Main results

* `TauCeti.HeegaardRegionSystem.exists_knotSurgeryMaps_genusZero_eq`: for every chain `c` of `A_s`
  there is `φ ∈ 𝔽₂[U]` with `v_s c = U ^ max(0, -s) φ x` and `h_s c = U ^ max(0, s) φ x`.
* `TauCeti.HeegaardRegionSystem.range_knotSurgeryMaps_genusZero`: every `φ` arises.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) (the complexes `A_s`
  and the maps `v_s` and `h_s`).
-/

public section

open Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

variable {B : Type*} {s : ℤ}

/-- A chain of `A_s` vanishes at every cell `[x, i, j]` with `0 < i` or `s < j`. -/
private theorem apply_eq_zero_of_mem_knotInfinitySurgerySubmodule
    (c : (genusZero B).knotInfinitySurgerySubmodule 0 s) {x : (genusZero B).Generator} {i j : ℤ}
    (h : 0 < i ∨ s < j) :
    (c : (genusZero B).Generator × ℤ × ℤ →₀ ZMod 2) (x, i, j) = 0 := by
  by_contra hc
  have := mem_knotInfinitySurgerySubmodule_iff.mp c.property (x, i, j)
    (Finsupp.mem_support_iff.mpr hc)
  simp only at this
  omega

/-- **The surgery maps of the unknot.** For every chain `c` of `A_s` of the genus-zero diagram there
is `φ ∈ 𝔽₂[U]` such that the vertical map sends `c` to `U ^ max(0, -s) φ x` and the horizontal map
sends it to `U ^ max(0, s) φ x`, for the single generator `x`. -/
theorem exists_knotSurgeryMaps_genusZero_eq (c : (genusZero B).knotInfinitySurgerySubmodule 0 s) :
    ∃ φ : (ZMod 2)[X],
      (genusZero B).knotSurgeryVerticalMap 0 s c = Finsupp.single default (X ^ (-s).toNat * φ) ∧
        (genusZero B).knotSurgeryHorizontalMap 0 s c =
          Finsupp.single default (X ^ s.toNat * φ) := by
  -- The coefficient of `U ^ d` in `v_s c` is that of `c` at `[x, -d, -d]`, which vanishes for
  -- `-d > s`: so `v_s c` is divisible by `U ^ max(0, -s)`.
  obtain ⟨φ, hφ⟩ : X ^ (-s).toNat ∣ (genusZero B).knotSurgeryVerticalMap 0 s c default :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => by
      rw [coeff_knotSurgeryVerticalMap_apply]
      exact apply_eq_zero_of_mem_knotInfinitySurgerySubmodule c (Or.inr (by simp; omega))
  refine ⟨φ, ?_, ?_⟩
  · refine Finsupp.ext fun y => ?_
    obtain rfl := Subsingleton.elim y default
    rw [Finsupp.single_eq_same, hφ]
  · -- The coefficient of `U ^ k` in `h_s c` is that of `c` at `[x, s - k, s - k]`, which is the
    -- coefficient of `U ^ (k - max(0, s))` in `φ`, and vanishes for `k < max(0, s)`.
    refine Finsupp.ext fun y => AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
    obtain rfl := Subsingleton.elim y default
    rw [Finsupp.single_eq_same, coeff_knotSurgeryHorizontalMap_apply, coeff_X_pow_mul']
    split_ifs with hk
    · have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff (k - s.toNat + (-s).toNat)) hφ
      simp only [coeff_knotSurgeryVerticalMap_apply, coeff_X_pow_mul, Pi.zero_apply,
        zero_sub] at hcoeff
      rw [← hcoeff]
      congr 2
      simp only [Pi.zero_apply, sub_zero, Prod.mk.injEq]
      omega
    · exact apply_eq_zero_of_mem_knotInfinitySurgerySubmodule c (Or.inl (by simp; omega))

/-- **The surgery maps of the unknot are multiplications by `U ^ max(0, -s)` and `U ^ max(0, s)`.**
The pairs `(v_s c, h_s c)` for the chains `c` of `A_s` of the genus-zero diagram are exactly the
pairs `(U ^ max(0, -s) φ x, U ^ max(0, s) φ x)` for `φ ∈ 𝔽₂[U]`. -/
theorem range_knotSurgeryMaps_genusZero :
    Set.range (fun c : (genusZero B).knotInfinitySurgerySubmodule 0 s =>
        ((genusZero B).knotSurgeryVerticalMap 0 s c,
          (genusZero B).knotSurgeryHorizontalMap 0 s c)) =
      Set.range fun φ : (ZMod 2)[X] =>
        (Finsupp.single default (X ^ (-s).toNat * φ),
          Finsupp.single default (X ^ s.toNat * φ)) := by
  ext ⟨p, q⟩
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨φ, hv, hh⟩ := exists_knotSurgeryMaps_genusZero_eq c
    exact ⟨φ, by rw [← hc]; simp only [hv, hh]⟩
  · rintro ⟨φ, hφ⟩
    -- The chain `U ^ max(0, -s) φ x` lies in the Alexander filtration level `F_s`, the image of
    -- the vertical map.
    have hmem : Finsupp.single default (X ^ (-s).toNat * φ) ∈
        LinearMap.range ((genusZero B).knotSurgeryVerticalMap 0 s) := by
      rw [range_knotSurgeryVerticalMap, Submodule.restrictScalars_mem,
        mem_knotMinusAlexanderFiltration_iff]
      intro x k hk
      obtain rfl := Subsingleton.elim x default
      rw [Finsupp.single_eq_same, coeff_X_pow_mul'] at hk
      split_ifs at hk with h
      · simp only [Pi.zero_apply, zero_sub]
        omega
      · exact absurd rfl hk
    obtain ⟨c, hc⟩ := hmem
    obtain ⟨φ', hv, hh⟩ := exists_knotSurgeryMaps_genusZero_eq c
    -- The vertical map determines `φ`, because `U ^ max(0, -s)` is not a zero divisor.
    have hφφ' : φ' = φ := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero)
      (Finsupp.single_injective _ (hv.symm.trans hc))
    refine ⟨c, ?_⟩
    rw [← hφ]
    simp only [hc, hh, hφφ']

end HeegaardRegionSystem

end TauCeti
