/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Arced
public import TauCeti.LowDimTopology.Bordered.Domain
import TauCeti.Algebra.BigOperators.Fin

/-!
# Domains and admissibility of arced bordered Heegaard diagrams

An arced bordered Heegaard diagram `H` of Lipshitz, Ozsváth and Thurston has two boundary circles
`∂_L Σ` and `∂_R Σ`, carrying the ends of the left and of the right `α`-arcs, and in place of a
basepoint an arc `z` from `∂_L Σ` to `∂_R Σ` in the complement of the `α`- and `β`-curves.
Lipshitz, Ozsváth and Thurston study its domains through the *drilled* diagram `H_dr`: deleting a
neighbourhood of `z` leaves a bordered Heegaard diagram with one boundary circle, made of
`∂_L Σ`, `∂_R Σ` and the two push-offs `z₊` and `z₋` of `z`, whose pointed matched circle is
`Z_L # Z_R`. With the basepoint on `z₊`, the boundary points are the `l` ends of the left arcs,
followed by the `r` ends of the right arcs, and the interval between the last left point and the
first right point runs along `z₋`. The doubly pointed diagram `H_dr2` takes both `z₊` and `z₋` as
basepoints, and the domains of `H` are the domains of `H_dr` crossing neither of them.

So this file works with the incidence data `TauCeti.BorderedHeegaardRegionSystem` of a drilled
diagram with `l + r` boundary points. The region of the first basepoint `z₊` is that of the outer
intervals, `H.borderRegion 0`, and the region of the second basepoint `z₋` is that of the interval
`l`, the *junction region* `TauCeti.BorderedHeegaardRegionSystem.junctionRegion`. The border class
`∂^∂ D` of a domain splits into its left part `∂^∂_L D`, at the points of `Z_L`, and its right part
`∂^∂_R D`, at the points of `Z_R`
(`TauCeti.BorderedHeegaardRegionSystem.leftBorderClass`,
`TauCeti.BorderedHeegaardRegionSystem.rightBorderClass`).

* **The two basepoints.** The left border class sums to the multiplicity at `z₊` minus that at
  `z₋`, and the right border class to the multiplicity at `z₋` minus that at `z₊`
  (`TauCeti.BorderedHeegaardRegionSystem.sum_leftBorderClass`,
  `TauCeti.BorderedHeegaardRegionSystem.sum_rightBorderClass`). So a domain avoiding `z₊` whose left
  or right border class vanishes also avoids `z₋`.
* **Periodic domains.** The periodic domains of `H` are the periodic domains of `H_dr` with
  multiplicity zero at `z₋` (`TauCeti.BorderedHeegaardRegionSystem.arcedPeriodicDomains`). Among
  them, the left-provincial ones have vanishing left border class and the right-provincial ones
  vanishing right border class
  (`TauCeti.BorderedHeegaardRegionSystem.leftProvincialPeriodicDomains`,
  `TauCeti.BorderedHeegaardRegionSystem.rightProvincialPeriodicDomains`); by the previous point
  they are just the periodic domains of `H_dr` with that border class. The periodic domains that are
  both are the provincial periodic domains of `H_dr` (in the namespace
  `TauCeti.BorderedHeegaardRegionSystem`,
  `leftProvincialPeriodicDomains_inf_rightProvincialPeriodicDomains`).
* **Admissibility.** `H` is *admissible* when every nonzero periodic domain of `H` has both
  positive and negative coefficients, *left admissible* when every nonzero right-provincial
  periodic domain does, and *right admissible* when every nonzero left-provincial periodic domain
  does; it is *provincially admissible* when `H_dr` is
  (`TauCeti.BorderedHeegaardRegionSystem.ArcedAdmissible`,
  `TauCeti.BorderedHeegaardRegionSystem.LeftAdmissible`,
  `TauCeti.BorderedHeegaardRegionSystem.RightAdmissible`). Admissibility of `H_dr` implies
  admissibility of `H`, which implies left and right admissibility, each of which implies
  provincial admissibility.
* **Finiteness.** Domains from `x` to `y` with prescribed multiplicities at `z₊` and `z₋` form a
  coset of the periodic domains of `H`; prescribing in addition the right (or left) border class,
  they form a coset of the right-provincial (or left-provincial) periodic domains, and then the
  multiplicity at `z₋` is determined by the rest. Hence in an admissible diagram there are finitely
  many nonnegative domains from `x` to `y` with given multiplicities at the two basepoints, in a
  left admissible one finitely many with given multiplicity at `z₊` and given right border class,
  and in a right admissible one finitely many with given multiplicity at `z₊` and given left border
  class. Lipshitz, Ozsváth and Thurston define the bimodules `CFAA(H)`, `CFDD(H)` and `CFDA(H)`
  of a provincially admissible arced diagram by counts over such nonnegative domains, and show that
  admissibility, left admissibility and right admissibility make them bounded, left bounded and
  right bounded. Prescribing the border class on one side only, as here, is the finiteness on the
  other side: in `CFDA(H)`, type `D` on the left and type `A` on the right, the Reeb chords of the
  type `A` inputs prescribe the right border class, and those of the type `D` outputs are free.
* **Occupancies.** When the arcs are `ArcL ⊕ ArcR`, with the left arcs exactly those ending at the
  left points (`TauCeti.BorderedHeegaardRegionSystem.IsSideCompatible`), as in a drilled diagram,
  the left points are matched by the left arcs and the right points by the right arcs
  (`TauCeti.BorderedHeegaardRegionSystem.IsSideCompatible.leftMatching`,
  `TauCeti.BorderedHeegaardRegionSystem.IsSideCompatible.rightMatching`). Pushed forward along
  the left matching, the left border class of a domain from `x` to `y` is the indicator of the left
  occupancy `o_L(y)` minus that of `o_L(x)`, and likewise on the right
  (`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.pushBoundary_leftBorderClass`,
  `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.pushBoundary_rightBorderClass`).

As in `TauCeti.LowDimTopology.Bordered.Domain`, the data does not assert that it comes from an
actual arced diagram; that identification is geometric and is not formalized here.

## Main definitions

In the namespace `TauCeti.BorderedHeegaardRegionSystem`:

* `junctionRegion`: the region of the second basepoint `z₋`.
* `leftBorderClass`, `rightBorderClass`: the two parts of the border class.
* `arcedPeriodicDomains`, `leftProvincialPeriodicDomains`, `rightProvincialPeriodicDomains`: the
  periodic, left-provincial periodic and right-provincial periodic domains of the arced diagram.
* `ArcedAdmissible`, `LeftAdmissible`, `RightAdmissible`: the admissibility conditions.
* `IsSideCompatible`: the left arcs are those ending at the left points.
* `IsSideCompatible.leftMatching`, `IsSideCompatible.rightMatching`: the matchings of the left and
  of the right points.

## Main results

In the namespace `TauCeti.BorderedHeegaardRegionSystem`:

* `sum_leftBorderClass`, `sum_rightBorderClass`: the border classes and the two basepoints.
* `leftProvincialPeriodicDomains_inf_rightProvincialPeriodicDomains`: left- and right-provincial
  means provincial.
* `Admissible.arcedAdmissible`, `ArcedAdmissible.leftAdmissible`,
  `ArcedAdmissible.rightAdmissible`, `LeftAdmissible.provinciallyAdmissible`,
  `RightAdmissible.provinciallyAdmissible`: the implications between the admissibility conditions.
* `ArcedAdmissible.finite_setOf_isDomainBetween_basepoint_eq_junctionRegion_eq_nonneg`,
  `LeftAdmissible.finite_setOf_isDomainBetween_basepoint_eq_rightBorderClass_eq_nonneg`,
  `RightAdmissible.finite_setOf_isDomainBetween_basepoint_eq_leftBorderClass_eq_nonneg`: the
  finiteness of nonnegative domains.
* `IsDomainBetween.pushBoundary_leftBorderClass`,
  `IsDomainBetween.pushBoundary_rightBorderClass`: the border classes and the occupancies.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598),
  Definitions 5.4, 5.5, 5.8, 5.9 and 5.12 and §5.1: arced bordered Heegaard diagrams, drilling,
  their periodic, left- and right-provincial domains and the admissibility conditions.
* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §4.4:
  admissibility and provincial admissibility of bordered diagrams with one boundary circle.
-/

public section

open Finset

namespace TauCeti

namespace BorderedHeegaardRegionSystem

variable {g l r : ℕ} {Arc AlphaCircle Point Region : Type*}
  (H : BorderedHeegaardRegionSystem g (l + r) Arc AlphaCircle Point Region)

/-! ### The second basepoint and the two border classes -/

section BorderClass

/-- The region of the second basepoint `z₋` of a drilled diagram: the region beside the interval
`l` of the boundary, between the last of the `l` left points and the first of the `r` right
points. -/
def junctionRegion : Region :=
  H.borderRegion ⟨l, by omega⟩

theorem junctionRegion_def : H.junctionRegion = H.borderRegion ⟨l, by omega⟩ :=
  (rfl)

/-- The left border class `∂^∂_L D` of a domain: its border class at the `l` left points. -/
def leftBorderClass : (Region → ℤ) →+ (Fin l → ℤ) where
  toFun D i := H.borderClass D (Fin.castAdd r i)
  map_zero' := by ext; simp only [map_zero, Pi.zero_apply]
  map_add' D E := by ext; simp only [map_add, Pi.add_apply]

/-- The right border class `∂^∂_R D` of a domain: its border class at the `r` right points. -/
def rightBorderClass : (Region → ℤ) →+ (Fin r → ℤ) where
  toFun D i := H.borderClass D (Fin.natAdd l i)
  map_zero' := by ext; simp only [map_zero, Pi.zero_apply]
  map_add' D E := by ext; simp only [map_add, Pi.add_apply]

@[simp]
theorem leftBorderClass_apply (D : Region → ℤ) (i : Fin l) :
    H.leftBorderClass D i = H.borderClass D (Fin.castAdd r i) :=
  (rfl)

@[simp]
theorem rightBorderClass_apply (D : Region → ℤ) (i : Fin r) :
    H.rightBorderClass D i = H.borderClass D (Fin.natAdd l i) :=
  (rfl)

/-- The border class vanishes exactly when its left and right parts do. -/
theorem borderClass_eq_zero_iff (D : Region → ℤ) :
    H.borderClass D = 0 ↔ H.leftBorderClass D = 0 ∧ H.rightBorderClass D = 0 := by
  simp only [funext_iff, Pi.zero_apply, leftBorderClass_apply, rightBorderClass_apply]
  exact Fin.forall_fin_add _

/-- **The left border class and the two basepoints.** The left border class of a domain sums to
its multiplicity at the first basepoint `z₊` minus that at the second basepoint `z₋`. -/
theorem sum_leftBorderClass (D : Region → ℤ) :
    ∑ i, H.leftBorderClass D i = D (H.borderRegion 0) - D H.junctionRegion := by
  have h := Fin.sum_univ_castSucc_sub_succ fun j : Fin (l + 1) =>
    D (H.borderRegion (Fin.castLE (by omega) j))
  have hcs (i : Fin l) :
      (Fin.castAdd r i).castSucc = Fin.castLE (by omega) i.castSucc := by
    ext
    simp
  have hs (i : Fin l) : (Fin.castAdd r i).succ = Fin.castLE (by omega) i.succ := by
    ext
    simp
  have hzero : Fin.castLE (by omega) (0 : Fin (l + 1)) = (0 : Fin (l + r + 1)) := by
    ext
    simp
  have hlast : Fin.castLE (by omega) (Fin.last l) = (⟨l, by omega⟩ : Fin (l + r + 1)) := by
    ext
    simp
  simp only [leftBorderClass_apply, borderClass_apply, hcs, hs, h, hzero, hlast, junctionRegion_def]

/-- **The right border class and the two basepoints.** The right border class of a domain sums to
its multiplicity at the second basepoint `z₋` minus that at the first basepoint `z₊`. -/
theorem sum_rightBorderClass (D : Region → ℤ) :
    ∑ i, H.rightBorderClass D i = D H.junctionRegion - D (H.borderRegion 0) := by
  have h := H.sum_borderClass D
  rw [Fin.sum_univ_add] at h
  have hl := H.sum_leftBorderClass D
  simp only [leftBorderClass_apply, rightBorderClass_apply] at hl ⊢
  linarith

/-- A domain with vanishing left border class has the same multiplicity at the two basepoints. -/
theorem apply_junctionRegion_eq_of_leftBorderClass_eq_zero {D : Region → ℤ}
    (hD : H.leftBorderClass D = 0) : D H.junctionRegion = D (H.borderRegion 0) := by
  have := H.sum_leftBorderClass D
  simp only [hD, Pi.zero_apply, sum_const_zero] at this
  linarith

/-- A domain with vanishing right border class has the same multiplicity at the two basepoints. -/
theorem apply_junctionRegion_eq_of_rightBorderClass_eq_zero {D : Region → ℤ}
    (hD : H.rightBorderClass D = 0) : D H.junctionRegion = D (H.borderRegion 0) := by
  have := H.sum_rightBorderClass D
  simp only [hD, Pi.zero_apply, sum_const_zero] at this
  linarith

end BorderClass

/-! ### Periodic, left-provincial and right-provincial domains -/

section Periodic

/-- The periodic domains of an arced diagram: the periodic domains of its drilled diagram with
multiplicity zero at the second basepoint `z₋` as well. -/
def arcedPeriodicDomains : AddSubgroup (Region → ℤ) :=
  H.periodicDomains ⊓ (Pi.evalAddMonoidHom (fun _ => ℤ) H.junctionRegion).ker

/-- The left-provincial periodic domains of an arced diagram: the periodic domains whose left
border class vanishes. -/
def leftProvincialPeriodicDomains : AddSubgroup (Region → ℤ) :=
  H.periodicDomains ⊓ H.leftBorderClass.ker

/-- The right-provincial periodic domains of an arced diagram: the periodic domains whose right
border class vanishes. -/
def rightProvincialPeriodicDomains : AddSubgroup (Region → ℤ) :=
  H.periodicDomains ⊓ H.rightBorderClass.ker

@[simp]
theorem mem_arcedPeriodicDomains_iff {P : Region → ℤ} :
    P ∈ H.arcedPeriodicDomains ↔ P ∈ H.periodicDomains ∧ P H.junctionRegion = 0 := by
  rw [arcedPeriodicDomains, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, Pi.evalAddMonoidHom_apply]

@[simp]
theorem mem_leftProvincialPeriodicDomains_iff {P : Region → ℤ} :
    P ∈ H.leftProvincialPeriodicDomains ↔ P ∈ H.periodicDomains ∧ H.leftBorderClass P = 0 := by
  rw [leftProvincialPeriodicDomains, AddSubgroup.mem_inf, AddMonoidHom.mem_ker]

@[simp]
theorem mem_rightProvincialPeriodicDomains_iff {P : Region → ℤ} :
    P ∈ H.rightProvincialPeriodicDomains ↔ P ∈ H.periodicDomains ∧ H.rightBorderClass P = 0 := by
  rw [rightProvincialPeriodicDomains, AddSubgroup.mem_inf, AddMonoidHom.mem_ker]

theorem arcedPeriodicDomains_le_periodicDomains : H.arcedPeriodicDomains ≤ H.periodicDomains :=
  inf_le_left

/-- A periodic domain with vanishing left border class avoids the second basepoint as well. -/
theorem leftProvincialPeriodicDomains_le_arcedPeriodicDomains :
    H.leftProvincialPeriodicDomains ≤ H.arcedPeriodicDomains := fun P hP => by
  rw [mem_leftProvincialPeriodicDomains_iff] at hP
  rw [mem_arcedPeriodicDomains_iff, H.apply_junctionRegion_eq_of_leftBorderClass_eq_zero hP.2]
  exact ⟨hP.1, (H.mem_periodicDomains_iff.mp hP.1).1⟩

/-- A periodic domain with vanishing right border class avoids the second basepoint as well. -/
theorem rightProvincialPeriodicDomains_le_arcedPeriodicDomains :
    H.rightProvincialPeriodicDomains ≤ H.arcedPeriodicDomains := fun P hP => by
  rw [mem_rightProvincialPeriodicDomains_iff] at hP
  rw [mem_arcedPeriodicDomains_iff, H.apply_junctionRegion_eq_of_rightBorderClass_eq_zero hP.2]
  exact ⟨hP.1, (H.mem_periodicDomains_iff.mp hP.1).1⟩

theorem provincialPeriodicDomains_le_leftProvincialPeriodicDomains :
    H.provincialPeriodicDomains ≤ H.leftProvincialPeriodicDomains := fun P hP => by
  rw [mem_provincialPeriodicDomains_iff, borderClass_eq_zero_iff] at hP
  exact (H.mem_leftProvincialPeriodicDomains_iff).mpr ⟨hP.1, hP.2.1⟩

theorem provincialPeriodicDomains_le_rightProvincialPeriodicDomains :
    H.provincialPeriodicDomains ≤ H.rightProvincialPeriodicDomains := fun P hP => by
  rw [mem_provincialPeriodicDomains_iff, borderClass_eq_zero_iff] at hP
  exact (H.mem_rightProvincialPeriodicDomains_iff).mpr ⟨hP.1, hP.2.2⟩

/-- The periodic domains that are both left- and right-provincial are the provincial periodic
domains of the drilled diagram. -/
theorem leftProvincialPeriodicDomains_inf_rightProvincialPeriodicDomains :
    H.leftProvincialPeriodicDomains ⊓ H.rightProvincialPeriodicDomains =
      H.provincialPeriodicDomains := by
  ext P
  simp only [AddSubgroup.mem_inf, mem_leftProvincialPeriodicDomains_iff,
    mem_rightProvincialPeriodicDomains_iff, mem_provincialPeriodicDomains_iff,
    borderClass_eq_zero_iff]
  tauto

variable {H} [Finite Point] {x y : H.Generator} {D D' : Region → ℤ}

/-- Given a domain `D` connecting `x` to `y`, another domain `D'` connects `x` to `y` with the same
multiplicities as `D` at the two basepoints exactly when `D' - D` is a periodic domain of the arced
diagram. -/
theorem IsDomainBetween.sub_mem_arcedPeriodicDomains_iff (hD : H.IsDomainBetween x y D) :
    D' - D ∈ H.arcedPeriodicDomains ↔ H.IsDomainBetween x y D' ∧
      D' (H.borderRegion 0) = D (H.borderRegion 0) ∧ D' H.junctionRegion = D H.junctionRegion := by
  rw [mem_arcedPeriodicDomains_iff, hD.sub_mem_periodicDomains_iff, Pi.sub_apply, sub_eq_zero,
    and_assoc]

/-- Given a domain `D` connecting `x` to `y`, another domain `D'` connects `x` to `y` with the same
multiplicity as `D` at the first basepoint and the same left border class exactly when `D' - D`
is a left-provincial periodic domain. -/
theorem IsDomainBetween.sub_mem_leftProvincialPeriodicDomains_iff
    (hD : H.IsDomainBetween x y D) :
    D' - D ∈ H.leftProvincialPeriodicDomains ↔ H.IsDomainBetween x y D' ∧
      D' (H.borderRegion 0) = D (H.borderRegion 0) ∧
        H.leftBorderClass D' = H.leftBorderClass D := by
  rw [mem_leftProvincialPeriodicDomains_iff, hD.sub_mem_periodicDomains_iff, map_sub, sub_eq_zero,
    and_assoc]

/-- Given a domain `D` connecting `x` to `y`, another domain `D'` connects `x` to `y` with the same
multiplicity as `D` at the first basepoint and the same right border class exactly when `D' - D`
is a right-provincial periodic domain. -/
theorem IsDomainBetween.sub_mem_rightProvincialPeriodicDomains_iff
    (hD : H.IsDomainBetween x y D) :
    D' - D ∈ H.rightProvincialPeriodicDomains ↔ H.IsDomainBetween x y D' ∧
      D' (H.borderRegion 0) = D (H.borderRegion 0) ∧
        H.rightBorderClass D' = H.rightBorderClass D := by
  rw [mem_rightProvincialPeriodicDomains_iff, hD.sub_mem_periodicDomains_iff, map_sub,
    sub_eq_zero, and_assoc]

end Periodic

/-! ### Admissibility -/

section Admissible

/-- The arced diagram is admissible when every nonzero periodic domain of it, a periodic domain of
the drilled diagram avoiding both basepoints, has both positive and negative coefficients. -/
def ArcedAdmissible : Prop :=
  ∀ P ∈ H.arcedPeriodicDomains, P ≠ 0 → (∃ q, 0 < P q) ∧ ∃ q, P q < 0

/-- The arced diagram is left admissible when every nonzero right-provincial periodic domain has
both positive and negative coefficients. -/
def LeftAdmissible : Prop :=
  ∀ P ∈ H.rightProvincialPeriodicDomains, P ≠ 0 → (∃ q, 0 < P q) ∧ ∃ q, P q < 0

/-- The arced diagram is right admissible when every nonzero left-provincial periodic domain has
both positive and negative coefficients. -/
def RightAdmissible : Prop :=
  ∀ P ∈ H.leftProvincialPeriodicDomains, P ≠ 0 → (∃ q, 0 < P q) ∧ ∃ q, P q < 0

/-- An arced diagram is admissible exactly when its only nonnegative periodic domain is zero. -/
theorem arcedAdmissible_iff :
    H.ArcedAdmissible ↔ ∀ P ∈ H.arcedPeriodicDomains, 0 ≤ P → P = 0 :=
  H.arcedPeriodicDomains.forall_exists_pos_and_neg_iff_forall_nonneg_eq_zero

/-- An arced diagram is left admissible exactly when its only nonnegative right-provincial
periodic domain is zero. -/
theorem leftAdmissible_iff :
    H.LeftAdmissible ↔ ∀ P ∈ H.rightProvincialPeriodicDomains, 0 ≤ P → P = 0 :=
  H.rightProvincialPeriodicDomains.forall_exists_pos_and_neg_iff_forall_nonneg_eq_zero

/-- An arced diagram is right admissible exactly when its only nonnegative left-provincial
periodic domain is zero. -/
theorem rightAdmissible_iff :
    H.RightAdmissible ↔ ∀ P ∈ H.leftProvincialPeriodicDomains, 0 ≤ P → P = 0 :=
  H.leftProvincialPeriodicDomains.forall_exists_pos_and_neg_iff_forall_nonneg_eq_zero

/-- An arced diagram is admissible exactly when it has finitely many nonnegative periodic
domains. -/
theorem arcedAdmissible_iff_finite_setOf_mem_arcedPeriodicDomains_nonneg :
    H.ArcedAdmissible ↔ {P | P ∈ H.arcedPeriodicDomains ∧ 0 ≤ P}.Finite :=
  H.arcedAdmissible_iff.trans H.arcedPeriodicDomains.finite_setOf_mem_nonneg_iff.symm

/-- An arced diagram is left admissible exactly when it has finitely many nonnegative
right-provincial periodic domains. -/
theorem leftAdmissible_iff_finite_setOf_mem_rightProvincialPeriodicDomains_nonneg :
    H.LeftAdmissible ↔ {P | P ∈ H.rightProvincialPeriodicDomains ∧ 0 ≤ P}.Finite :=
  H.leftAdmissible_iff.trans H.rightProvincialPeriodicDomains.finite_setOf_mem_nonneg_iff.symm

/-- An arced diagram is right admissible exactly when it has finitely many nonnegative
left-provincial periodic domains. -/
theorem rightAdmissible_iff_finite_setOf_mem_leftProvincialPeriodicDomains_nonneg :
    H.RightAdmissible ↔ {P | P ∈ H.leftProvincialPeriodicDomains ∧ 0 ≤ P}.Finite :=
  H.rightAdmissible_iff.trans H.leftProvincialPeriodicDomains.finite_setOf_mem_nonneg_iff.symm

variable {H}

/-- If the drilled diagram is admissible with its single basepoint `z₊`, the arced diagram is
admissible. -/
theorem Admissible.arcedAdmissible (h : H.Admissible) : H.ArcedAdmissible :=
  H.arcedAdmissible_iff.mpr fun P hP =>
    H.admissible_iff.mp h P (H.arcedPeriodicDomains_le_periodicDomains hP)

/-- An admissible arced diagram is left admissible. -/
theorem ArcedAdmissible.leftAdmissible (h : H.ArcedAdmissible) : H.LeftAdmissible :=
  fun P hP => h P (H.rightProvincialPeriodicDomains_le_arcedPeriodicDomains hP)

/-- An admissible arced diagram is right admissible. -/
theorem ArcedAdmissible.rightAdmissible (h : H.ArcedAdmissible) : H.RightAdmissible :=
  fun P hP => h P (H.leftProvincialPeriodicDomains_le_arcedPeriodicDomains hP)

/-- A left admissible arced diagram is provincially admissible. -/
theorem LeftAdmissible.provinciallyAdmissible (h : H.LeftAdmissible) :
    H.ProvinciallyAdmissible :=
  H.provinciallyAdmissible_iff.mpr fun P hP =>
    H.leftAdmissible_iff.mp h P (H.provincialPeriodicDomains_le_rightProvincialPeriodicDomains hP)

/-- A right admissible arced diagram is provincially admissible. -/
theorem RightAdmissible.provinciallyAdmissible (h : H.RightAdmissible) :
    H.ProvinciallyAdmissible :=
  H.provinciallyAdmissible_iff.mpr fun P hP =>
    H.rightAdmissible_iff.mp h P (H.provincialPeriodicDomains_le_leftProvincialPeriodicDomains hP)

variable [Finite Point] [Finite Region]

/-- **Finiteness in an admissible arced diagram.** In an admissible arced diagram, there are only
finitely many nonnegative domains connecting `x` to `y` with given multiplicities at the two
basepoints. -/
theorem ArcedAdmissible.finite_setOf_isDomainBetween_basepoint_eq_junctionRegion_eq_nonneg
    (h : H.ArcedAdmissible) (x y : H.Generator) (m m' : ℤ) :
    {D | 0 ≤ D ∧ H.IsDomainBetween x y D ∧ D (H.borderRegion 0) = m ∧
      D H.junctionRegion = m'}.Finite :=
  AddSubgroup.finite_of_forall_sub_mem (H.arcedAdmissible_iff.mp h) (fun _ hD => hD.1)
    fun _ hD _ hD' => hD.2.1.sub_mem_arcedPeriodicDomains_iff.mpr
      ⟨hD'.2.1, hD'.2.2.1.trans hD.2.2.1.symm, hD'.2.2.2.trans hD.2.2.2.symm⟩

/-- **Finiteness in a left admissible arced diagram.** In a left admissible arced diagram, there
are only finitely many nonnegative domains connecting `x` to `y` with a given multiplicity at the
first basepoint and a given right border class. -/
theorem LeftAdmissible.finite_setOf_isDomainBetween_basepoint_eq_rightBorderClass_eq_nonneg
    (h : H.LeftAdmissible) (x y : H.Generator) (m : ℤ) (δ : Fin r → ℤ) :
    {D | 0 ≤ D ∧ H.IsDomainBetween x y D ∧ D (H.borderRegion 0) = m ∧
      H.rightBorderClass D = δ}.Finite :=
  AddSubgroup.finite_of_forall_sub_mem (H.leftAdmissible_iff.mp h) (fun _ hD => hD.1)
    fun _ hD _ hD' => hD.2.1.sub_mem_rightProvincialPeriodicDomains_iff.mpr
      ⟨hD'.2.1, hD'.2.2.1.trans hD.2.2.1.symm, hD'.2.2.2.trans hD.2.2.2.symm⟩

/-- **Finiteness in a right admissible arced diagram.** In a right admissible arced diagram, there
are only finitely many nonnegative domains connecting `x` to `y` with a given multiplicity at the
first basepoint and a given left border class. -/
theorem RightAdmissible.finite_setOf_isDomainBetween_basepoint_eq_leftBorderClass_eq_nonneg
    (h : H.RightAdmissible) (x y : H.Generator) (m : ℤ) (δ : Fin l → ℤ) :
    {D | 0 ≤ D ∧ H.IsDomainBetween x y D ∧ D (H.borderRegion 0) = m ∧
      H.leftBorderClass D = δ}.Finite :=
  AddSubgroup.finite_of_forall_sub_mem (H.rightAdmissible_iff.mp h) (fun _ hD => hD.1)
    fun _ hD _ hD' => hD.2.1.sub_mem_leftProvincialPeriodicDomains_iff.mpr
      ⟨hD'.2.1, hD'.2.2.1.trans hD.2.2.1.symm, hD'.2.2.2.trans hD.2.2.2.symm⟩

end Admissible

/-! ### The border classes and the occupancies -/

section SideCompatible

variable {ArcL ArcR : Type*}
  (H : BorderedHeegaardRegionSystem g (l + r) (ArcL ⊕ ArcR) AlphaCircle Point Region)

/-- The left arcs `ArcL` are exactly the arcs ending at the first `l` points of the boundary, and
so the right arcs `ArcR` are those ending at the last `r` points: both ends of a left arc are left
points and both ends of a right arc are right points, and no arc runs between the two sides. This
is the case for the drilled diagram of an arced diagram. -/
def IsSideCompatible : Prop :=
  ∀ i : Fin (l + r), (H.matching i).isLeft ↔ (i : ℕ) < l

theorem isSideCompatible_iff :
    H.IsSideCompatible ↔ ∀ i : Fin (l + r), (H.matching i).isLeft ↔ (i : ℕ) < l :=
  Iff.rfl

variable {H}

/-- The matching `M_L` of the `l` left points by the left arcs, when the arcs are side
compatible. -/
def IsSideCompatible.leftMatching (hH : H.IsSideCompatible) (i : Fin l) : ArcL :=
  (H.matching (Fin.castAdd r i)).getLeft ((hH _).mpr (by simp))

/-- The matching `M_R` of the `r` right points by the right arcs, when the arcs are side
compatible. -/
def IsSideCompatible.rightMatching (hH : H.IsSideCompatible) (i : Fin r) : ArcR :=
  (H.matching (Fin.natAdd l i)).getRight
    (by simpa using (hH (Fin.natAdd l i)).not.mpr (by simp))

@[simp]
theorem IsSideCompatible.inl_leftMatching (hH : H.IsSideCompatible) (i : Fin l) :
    Sum.inl (hH.leftMatching i) = H.matching (Fin.castAdd r i) :=
  Sum.inl_getLeft _ _

@[simp]
theorem IsSideCompatible.inr_rightMatching (hH : H.IsSideCompatible) (i : Fin r) :
    Sum.inr (hH.rightMatching i) = H.matching (Fin.natAdd l i) :=
  Sum.inr_getRight _ _

theorem IsSideCompatible.leftMatching_eq_iff (hH : H.IsSideCompatible) {i : Fin l} {a : ArcL} :
    hH.leftMatching i = a ↔ H.matching (Fin.castAdd r i) = .inl a := by
  rw [← hH.inl_leftMatching, Sum.inl.injEq]

theorem IsSideCompatible.rightMatching_eq_iff (hH : H.IsSideCompatible) {i : Fin r} {a : ArcR} :
    hH.rightMatching i = a ↔ H.matching (Fin.natAdd l i) = .inr a := by
  rw [← hH.inr_rightMatching, Sum.inr.injEq]

/-- When the arcs are side compatible, adding the left border class over the two ends of a left
arc gives the border class added up over its two ends: both ends are left points. -/
theorem IsSideCompatible.pushBoundary_leftBorderClass_apply [DecidableEq ArcL] [DecidableEq ArcR]
    (hH : H.IsSideCompatible) (D : Region → ℤ) (a : ArcL) :
    StrandGradingGroup.pushBoundary hH.leftMatching (H.leftBorderClass D) a =
      StrandGradingGroup.pushBoundary H.matching (H.borderClass D) (.inl a) := by
  simp only [StrandGradingGroup.pushBoundary_apply, leftBorderClass_apply, hH.leftMatching_eq_iff]
  refine Finset.sum_nbij (Fin.castAdd r) (fun i hi => by simpa using hi)
    (fun i _ j _ hij => Fin.castAdd_injective _ _ hij) (fun j hj => ?_) fun _ _ => rfl
  have hj' : H.matching j = .inl a := by simpa using hj
  have hlt : (j : ℕ) < l := (H.isSideCompatible_iff.mp hH j).mp (by simp [hj'])
  exact ⟨⟨j, hlt⟩, by simpa [Fin.castAdd_mk] using hj', by ext; simp⟩

/-- When the arcs are side compatible, adding the right border class over the two ends of a right
arc gives the border class added up over its two ends: both ends are right points. -/
theorem IsSideCompatible.pushBoundary_rightBorderClass_apply [DecidableEq ArcL] [DecidableEq ArcR]
    (hH : H.IsSideCompatible) (D : Region → ℤ) (a : ArcR) :
    StrandGradingGroup.pushBoundary hH.rightMatching (H.rightBorderClass D) a =
      StrandGradingGroup.pushBoundary H.matching (H.borderClass D) (.inr a) := by
  simp only [StrandGradingGroup.pushBoundary_apply, rightBorderClass_apply,
    hH.rightMatching_eq_iff]
  refine Finset.sum_nbij (Fin.natAdd l) (fun i hi => by simpa using hi)
    (fun i _ j _ hij => Fin.natAdd_injective _ _ hij) (fun j hj => ?_) fun _ _ => rfl
  have hj' : H.matching j = .inr a := by simpa using hj
  have hle : l ≤ (j : ℕ) := not_lt.mp fun h => by
    simpa [hj'] using (H.isSideCompatible_iff.mp hH j).mpr h
  refine ⟨⟨j - l, by omega⟩, ?_, ?_⟩
  · have : Fin.natAdd l ⟨j - l, by omega⟩ = j := by ext; simp; omega
    simpa [this] using hj'
  · ext
    simp
    omega

/-- **The left border class and the left occupancies.** When the arcs are side compatible, pushed
forward along the left matching `M_L`, the left border class of a domain from `x` to `y` is the
indicator of the left arcs occupied by `y` minus that of the left arcs occupied by `x`. -/
theorem IsDomainBetween.pushBoundary_leftBorderClass [Finite Point] [DecidableEq ArcL]
    (hH : H.IsSideCompatible) {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) :
    StrandGradingGroup.pushBoundary hH.leftMatching (H.leftBorderClass D) =
      fun a =>
        (if a ∈ H.occupiedLeft y then 1 else 0) - (if a ∈ H.occupiedLeft x then 1 else 0) := by
  classical
  ext a
  rw [hH.pushBoundary_leftBorderClass_apply, hD.pushBoundary_borderClass]
  simp only [← BorderedHeegaardIntersectionSystem.occupiedLeft_disjSum_occupiedRight,
    Finset.inl_mem_disjSum]

/-- **The right border class and the right occupancies.** When the arcs are side compatible,
pushed forward along the right matching `M_R`, the right border class of a domain from `x` to `y`
is the indicator of the right arcs occupied by `y` minus that of the right arcs occupied by `x`. -/
theorem IsDomainBetween.pushBoundary_rightBorderClass [Finite Point] [DecidableEq ArcR]
    (hH : H.IsSideCompatible) {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) :
    StrandGradingGroup.pushBoundary hH.rightMatching (H.rightBorderClass D) =
      fun a =>
        (if a ∈ H.occupiedRight y then 1 else 0) - (if a ∈ H.occupiedRight x then 1 else 0) := by
  classical
  ext a
  rw [hH.pushBoundary_rightBorderClass_apply, hD.pushBoundary_borderClass]
  simp only [← BorderedHeegaardIntersectionSystem.occupiedLeft_disjSum_occupiedRight,
    Finset.inr_mem_disjSum]

end SideCompatible

end BorderedHeegaardRegionSystem

end TauCeti
