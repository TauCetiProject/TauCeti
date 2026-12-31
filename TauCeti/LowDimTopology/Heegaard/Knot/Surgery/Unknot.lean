/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Homology.SquareZero.SurgeryCone
public import TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery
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

**The completed cone.** Completing over power series, `A_s` and `B_s` become copies of `R[[U]]`,
`v_s` multiplication by `U ^ max(0, -s)` and `h_s : A_s → B_{s + n}` multiplication by
`U ^ max(0, s)`. The map `𝔻 = ∏ v_s + ∏ h_s` of the completed `n`-surgery mapping cone
(`TauCeti.surgeryConeMap`) built from these multiplications is `TauCeti.unknotSurgeryConeMap R n`.
It is defined directly by these multiplications. For `R = 𝔽₂`, that they are the completed maps of
the knot complexes of the genus-zero diagram, the completions `𝔄_s` of `A_s` being the completed
generalized Floer complexes, is
`TauCeti.HeegaardRegionSystem.completedKnotSurgeryConeMap_genusZero_apply` in
`TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Completed`. The cone is identified with the completed
lattice complex of the one-vertex plumbing in
`TauCeti.LowDimTopology.Plumbing.Covector.UnknotSurgery`.

## Main definitions

* `TauCeti.unknotSurgeryConeMap R n`: the map `𝔻 = ∏ v_s + ∏ h_s` of the completed `n`-surgery
  mapping cone of the unknot over `R[[U]]`.

## Main results

* `TauCeti.HeegaardRegionSystem.exists_knotSurgeryMaps_genusZero_eq`: for every chain `c` of `A_s`
  there is `φ ∈ 𝔽₂[U]` with `v_s c = U ^ max(0, -s) φ x` and `h_s c = U ^ max(0, s) φ x`.
* `TauCeti.HeegaardRegionSystem.range_knotSurgeryMaps_genusZero`: every `φ` arises.
* `TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_genusZero`: the differentials of the
  complexes `A⁻(H, s)` of the genus-zero diagram vanish.
* `TauCeti.unknotSurgeryConeMap_apply`: the component of `𝔻 a` at `t` is
  `U ^ max(0, -t) a_t + U ^ max(0, t - n) a_{t - n}`.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) (the complexes `A_s`
  and the maps `v_s` and `h_s`, and the mapping cone).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the completed mapping cone over power
  series, in the minus convention).
-/

public section

namespace TauCeti

/-! ### The completed surgery mapping cone of the unknot -/

section Cone

open PowerSeries

variable (R : Type*) [CommRing R] (n : ℤ)

/-- The map `𝔻 = ∏ v_s + ∏ h_s : ∏_s A_s → ∏_s B_s` of the completed `n`-surgery mapping cone of
the unknot over `R[[U]]`: every `A_s` and `B_s` is `R[[U]]`, the vertical map `v_s` is
multiplication by `U ^ max(0, -s)` and the horizontal map `h_s : A_s → B_{s + n}` is multiplication
by `U ^ max(0, s)`. These multiplications are given directly; on the knot complex of the unknot
they are the maps of `TauCeti.HeegaardRegionSystem.range_knotSurgeryMaps_genusZero`, before
completion, and for `R = 𝔽₂` the completed maps of the genus-zero diagram after it
(`TauCeti.HeegaardRegionSystem.completedKnotSurgeryConeMap_genusZero_apply`). -/
noncomputable def unknotSurgeryConeMap :
    (ℤ → PowerSeries R) →ₗ[PowerSeries R] ℤ → PowerSeries R :=
  surgeryConeMap (S := PowerSeries R) (A := fun _ : ℤ => PowerSeries R)
    (B := fun _ : ℤ => PowerSeries R) (n := n)
    (fun s => (X : PowerSeries R) ^ (-s).toNat • LinearMap.id)
    (fun s => (X : PowerSeries R) ^ s.toNat • LinearMap.id)

/-- The component of `𝔻 a` at `t` is `U ^ max(0, -t) a_t + U ^ max(0, t - n) a_{t - n}`: the
vertical map out of `A_t` and the horizontal map out of `A_{t - n}`. -/
@[simp]
theorem unknotSurgeryConeMap_apply (a : ℤ → PowerSeries R) (t : ℤ) :
    unknotSurgeryConeMap R n a t = X ^ (-t).toNat * a t + X ^ (t - n).toNat * a (t - n) := by
  have h := surgeryConeMap_apply_add (S := PowerSeries R) (A := fun _ : ℤ => PowerSeries R)
    (B := fun _ : ℤ => PowerSeries R) (n := n)
    (fun s => (X : PowerSeries R) ^ (-s).toNat • LinearMap.id)
    (fun s => (X : PowerSeries R) ^ s.toNat • LinearMap.id) a (t - n)
  rw [sub_add_cancel] at h
  simpa [unknotSurgeryConeMap] using h

end Cone

end TauCeti

/-! ### The maps `v_s` and `h_s` of the genus-zero diagram -/

open Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

variable {B : Type*} {s : ℤ}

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
      exact apply_eq_zero_of_mem_knotInfinitySurgerySubmodule c.property (Or.inr (by simp; omega))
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
    · exact apply_eq_zero_of_mem_knotInfinitySurgerySubmodule c.property (Or.inl (by simp; omega))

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

/-- **The differentials of the complexes `A⁻(H, s)` of the genus-zero diagram vanish**, for any
sets of basepoints of the components and any functions in place of the Alexander gradings: with
region Euler characteristic `2`, no domain is counted. -/
@[simp]
theorem linkSurgeryDifferential_genusZero {K : Type*} [Fintype K] (ws : K → Finset B)
    (A : K → (genusZero B).Generator → ℤ) (s : K → ℤ) :
    (genusZero B).linkSurgeryDifferential (fun _ => 2) ws A s = 0 :=
  Finsupp.lhom_ext fun x a => Finsupp.ext fun y => by
    rw [linkSurgeryDifferential_single_apply, linkSurgeryCoefficient_def, minusDomains_genusZero,
      finsum_mem_empty, mul_zero, LinearMap.zero_apply, _root_.zero_apply]

end HeegaardRegionSystem

end TauCeti
