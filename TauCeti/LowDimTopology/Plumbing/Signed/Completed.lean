/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import TauCeti.Algebra.Homology.SquareZero.Bockstein.Tor
public import TauCeti.LowDimTopology.Plumbing.Signed.Differential
public import TauCeti.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.CompletedLinearCombination
import Mathlib.RingTheory.ZMod
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# The completed oriented lattice complex and its reduction modulo two

The oriented lattice complex of a plumbing graph (`TauCeti.PlumbingGraph.signedLatticeDifferential`)
is the free `R[U]`-module on the cubes `(x, S)` of the lattice `V → ℤ`. This file constructs its
**completion** over `R[[U]]`: a completed chain is an arbitrary function from the cubes to
`R[[U]]`, the full direct product over the cubes, with no condition on its support. This is the
carrier on which Zemke compares lattice homology with Heegaard Floer homology, here for an
arbitrary coefficient ring and with Némethi's signs.

The differential extends to the product because every cube is a face of only finitely many cubes:
`(y, T)` is the lower face of `(y, T ∪ {v})` and the upper face of `(y - E_v, T ∪ {v})` for
`v ∉ T`, and of no other cube
(`TauCeti.PlumbingCube.finite_setOf_signedWeightedBoundaryOnGenerator_apply_ne_zero`). So the
completed boundary

`(∂ c) D = ∑ᶠ C, ⟨∂ C, D⟩ c C`

(`TauCeti.PlumbingCube.completedSignedWeightedBoundary`), where `⟨∂ C, D⟩ ∈ R[U]` is the
coefficient of `D` in the oriented weighted boundary of `C`, is a finite sum in every component:
it is the completion `TauCeti.completedLinearCombination` of the column-finite boundary.
It is constructed for every cube weight, squares to zero for a face-monotone weight
(`TauCeti.PlumbingCube.completedSignedWeightedBoundary_comp_self`), extends the boundary of
finitely supported chains (`TauCeti.PlumbingCube.completedSignedWeightedBoundary_coe`), and is
natural in the coefficient ring
(`TauCeti.PlumbingCube.completedSignedWeightedBoundary_completedChainMap`). For the characteristic
weight it is the completed oriented lattice differential
(`TauCeti.PlumbingGraph.completedSignedLatticeDifferential`).

The second half of the file reduces the completed complex over `ℤ[[U]]` modulo two. Reducing
every coefficient of a power series modulo two is onto, with kernel the multiples of `2`
(`PowerSeries.ker_map_of_ker_eq_span_singleton`), and `2` acts injectively on the completed
integral chains, so there is a short exact sequence of completed complexes

`0 → C(ℤ[[U]]) --2--> C(ℤ[[U]]) --> C(𝔽₂[[U]]) → 0`.

Writing `H_ℤ` and `H_𝔽₂` for the homologies of the completed complexes over `ℤ[[U]]` and
`𝔽₂[[U]]`, the reduction on homology
(`TauCeti.PlumbingGraph.completedLatticeHomologyReduction`) and the Bockstein map
(`TauCeti.PlumbingGraph.completedLatticeBockstein`) form an exact sequence

`H_ℤ --2--> H_ℤ --> H_𝔽₂ --β--> H_ℤ --2--> H_ℤ`,

and there is a universal coefficient sequence

`0 → H_ℤ ⧸ 2 H_ℤ → H_𝔽₂ → Tor₁^{ℤ[[U]]}(H_ℤ, ℤ[[U]] ⧸ (2)) → 0`,

with last map `TauCeti.PlumbingGraph.completedLatticeTorOneMap`. So the completed
characteristic-two lattice homology is the reduction of the completed integral one exactly when
the latter has no `2`-torsion (`TauCeti.PlumbingGraph.completedLatticeBockstein_eq_zero_iff`). This
is the completed counterpart of the comparison of the finitely supported complexes in
`TauCeti.LowDimTopology.Plumbing.Signed.Reduction`; it compares the chain complexes and does not
assume that completion commutes with homology.

## Main definitions

* `TauCeti.PlumbingCube.completedSignedWeightedBoundary`: the completed oriented weighted
  boundary on the functions from the cubes to `R[[U]]`.
* `TauCeti.PlumbingGraph.completedSignedLatticeDifferential`: the completed oriented lattice
  differential.
* `TauCeti.PlumbingGraph.completedLatticeHomologyReduction`,
  `TauCeti.PlumbingGraph.completedLatticeBockstein` and
  `TauCeti.PlumbingGraph.completedLatticeTorOneMap`: the reduction modulo two, the Bockstein map
  and the `Tor₁` map of the completed lattice homology.

## Main results

* `TauCeti.PlumbingCube.completedSignedWeightedBoundary_apply`: the components of the completed
  boundary.
* `TauCeti.PlumbingCube.completedSignedWeightedBoundary_apply_eq_sum`: the components of the
  completed boundary as sums over the directions, from the two cofaces in each direction.
* `TauCeti.PlumbingCube.completedSignedWeightedBoundary_comp_self`: `∂ ∘ ∂ = 0` for a
  face-monotone weight.
* `TauCeti.PlumbingCube.completedSignedWeightedBoundary_coe`: the completed boundary extends the
  boundary of finitely supported chains.
* `TauCeti.PlumbingCube.completedSignedWeightedBoundary_completedChainMap`: naturality in the
  coefficient ring.
* `TauCeti.PlumbingGraph.exact_two_smul_completedLatticeHomologyReduction`,
  `TauCeti.PlumbingGraph.exact_completedLatticeHomologyReduction_completedLatticeBockstein` and
  `TauCeti.PlumbingGraph.exact_completedLatticeBockstein_two_smul`: the Bockstein triangle.
* `TauCeti.PlumbingGraph.completedLatticeBockstein_eq_zero_iff`: every completed
  characteristic-two class is a reduction exactly when the completed integral lattice homology
  has no `2`-torsion.
* `TauCeti.PlumbingGraph.exact_completedLatticeHomologyReduction_completedLatticeTorOneMap`: the
  `Tor₁` term of the universal coefficient sequence.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*, Publ. Res. Inst. Math. Sci.
  **44** (2008), [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3 (the oriented
  lattice complex over `ℤ[U]`).
* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2.3 (the lattice complex over `𝔽[[U]]`,
  as a direct product over the generators).
-/

public section

open Polynomial

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} [LinearOrder V] [Finite V] (R : Type*) [CommRing R]

/-! ### Completed chains and the completed boundary -/

/-- The **completed oriented weighted boundary** on the completed chains, the functions from the
cubes to `R[[U]]`: the completion (`TauCeti.completedLinearCombination`) of the oriented weighted
boundary, whose component at a cube `D` is the finite sum, over the cubes `C` whose boundary
involves `D`, of the coefficient of `D` in the boundary of `C` times the component of the chain at
`C` (`completedSignedWeightedBoundary_apply`). -/
noncomputable def completedSignedWeightedBoundary (w : PlumbingCube V → ℤ) :
    (PlumbingCube V → PowerSeries R) →ₗ[PowerSeries R] PlumbingCube V → PowerSeries R :=
  completedLinearCombination (signedWeightedBoundaryOnGenerator R w)
    (finite_setOf_signedWeightedBoundaryOnGenerator_apply_ne_zero R w)

/-- The completed boundary is the completion of the boundaries of the cubes. -/
theorem completedSignedWeightedBoundary_eq_completedLinearCombination (w : PlumbingCube V → ℤ) :
    completedSignedWeightedBoundary R w =
      completedLinearCombination (signedWeightedBoundaryOnGenerator R w)
        (finite_setOf_signedWeightedBoundaryOnGenerator_apply_ne_zero R w) := by
  rw [completedSignedWeightedBoundary]

variable {R}

/-- **The components of the completed boundary.** The component at `D` is the sum, over all cubes
`C`, of the coefficient of `D` in the boundary of `C` times the component of the chain at `C`;
only finitely many terms are nonzero
(`finite_setOf_signedWeightedBoundaryOnGenerator_apply_ne_zero`). -/
theorem completedSignedWeightedBoundary_apply (w : PlumbingCube V → ℤ)
    (c : PlumbingCube V → PowerSeries R) (D : PlumbingCube V) :
    completedSignedWeightedBoundary R w c D =
      ∑ᶠ C, (signedWeightedBoundaryOnGenerator R w C D : PowerSeries R) * c C :=
  completedLinearCombination_apply _ c D

/-- The completed boundary of the completed chain supported at a single cube `C` with value `φ`
is `φ` times the boundary of `C`, read as power series. -/
@[simp]
theorem completedSignedWeightedBoundary_single [DecidableEq (PlumbingCube V)]
    (w : PlumbingCube V → ℤ) (C : PlumbingCube V) (φ : PowerSeries R) :
    completedSignedWeightedBoundary R w (Pi.single C φ) =
      fun D => φ * (signedWeightedBoundaryOnGenerator R w C D : PowerSeries R) :=
  completedLinearCombination_single _ C φ

/-- **The completed boundary extends the boundary of finitely supported chains**: reading the
coefficients of a finitely supported chain as power series intertwines the two boundaries. -/
theorem completedSignedWeightedBoundary_coe (w : PlumbingCube V → ℤ)
    (x : PlumbingCube V →₀ R[X]) :
    completedSignedWeightedBoundary R w (fun C => (x C : PowerSeries R)) =
      fun D => (signedWeightedBoundary R w x D : PowerSeries R) := by
  rw [signedWeightedBoundary_eq_linearCombination]
  exact completedLinearCombination_coe _ x

/-- **The completed boundary squares to zero** for a face-monotone weight, since the boundary of
finitely supported chains does (`signedWeightedBoundary_comp_self`). -/
theorem completedSignedWeightedBoundary_comp_self {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) :
    completedSignedWeightedBoundary R w ∘ₗ completedSignedWeightedBoundary R w = 0 :=
  completedLinearCombination_comp_self _ <| by
    rw [← signedWeightedBoundary_eq_linearCombination]
    exact signedWeightedBoundary_comp_self hw

/-- The completed boundary of the completed boundary of any completed chain vanishes, for a
face-monotone weight. -/
@[simp]
theorem completedSignedWeightedBoundary_completedSignedWeightedBoundary {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) (c : PlumbingCube V → PowerSeries R) :
    completedSignedWeightedBoundary R w (completedSignedWeightedBoundary R w c) = 0 :=
  LinearMap.congr_fun (completedSignedWeightedBoundary_comp_self hw) c

/-! ### Change of coefficients -/

section ChangeOfCoefficients

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- **Naturality of the completed boundary in the coefficient ring**: applying a ring
homomorphism to all coefficients intertwines the completed boundaries over the two rings. -/
@[simp]
theorem completedSignedWeightedBoundary_completedChainMap (w : PlumbingCube V → ℤ)
    (c : PlumbingCube V → PowerSeries R) :
    completedSignedWeightedBoundary S w (completedChainMap (PlumbingCube V) f c) =
      completedChainMap (PlumbingCube V) f (completedSignedWeightedBoundary R w c) :=
  completedLinearCombination_completedChainMap _ f _
    (mapRange_signedWeightedBoundaryOnGenerator f w) c

/-- Naturality of the completed boundary, as an identity of semilinear maps. -/
theorem completedChainMap_comp_completedSignedWeightedBoundary (w : PlumbingCube V → ℤ) :
    completedChainMap (PlumbingCube V) f ∘ₛₗ completedSignedWeightedBoundary R w =
      completedSignedWeightedBoundary S w ∘ₛₗ completedChainMap (PlumbingCube V) f :=
  LinearMap.ext fun c => (completedSignedWeightedBoundary_completedChainMap f w c).symm

end ChangeOfCoefficients

/-! ### The components of the completed boundary, explicitly -/

section Components

variable {V : Type*} [LinearOrder V] [Fintype V] {R : Type*} [CommRing R]

/-- The coefficient of a cube `D` in the oriented weighted boundary of a cube `C`, as a sum over all
directions `v`: only the directions `v` not in `D` for which `C` is one of the two cofaces of `D` in
the direction `v` contribute. -/
private theorem signedWeightedBoundaryOnGenerator_apply_eq_sum (w : PlumbingCube V → ℤ)
    (C D : PlumbingCube V) [DecidableEq (PlumbingCube V)] :
    signedWeightedBoundaryOnGenerator R w C D =
      ∑ v ∈ D.directionsᶜ, (-1) ^ C.directionIndex v *
        ((if C = ⟨D.base, insert v D.directions⟩ then Polynomial.X ^ (w C - w D).toNat else 0) -
          if C = ⟨D.base - Pi.single v 1, insert v D.directions⟩ then
            Polynomial.X ^ (w C - w D).toNat else 0) := by
  have hlower (v : V) : (v ∈ C.directions ∧ D = ⟨C.base, C.directions.erase v⟩) ↔
      v ∉ D.directions ∧ C = ⟨D.base, insert v D.directions⟩ := by
    constructor
    · rintro ⟨hv, rfl⟩
      simp [Finset.insert_erase hv]
    · rintro ⟨hv, rfl⟩
      simp [Finset.erase_insert hv]
  have hupper (v : V) :
      (v ∈ C.directions ∧ D = ⟨C.base + Pi.single v 1, C.directions.erase v⟩) ↔
        v ∉ D.directions ∧ C = ⟨D.base - Pi.single v 1, insert v D.directions⟩ := by
    constructor
    · rintro ⟨hv, rfl⟩
      simp [Finset.insert_erase hv]
    · rintro ⟨hv, rfl⟩
      simp [Finset.erase_insert hv]
  rw [signedWeightedBoundaryOnGenerator_eq_sum, _root_.sum_apply, ← Fintype.sum_ite_mem,
    ← Fintype.sum_ite_mem D.directionsᶜ]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [smul_apply, sub_apply, Finsupp.single_apply, smul_eq_mul, Finset.mem_compl]
  -- The nested conditions on the two sides agree by `hlower` and `hupper`.
  have key {p q r t : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable t]
      {a b : Polynomial R} (h : p ∧ q ↔ r ∧ t) (hab : q → a = b) :
      (if p then (if q then a else 0) else 0) = if r then (if t then b else 0) else 0 := by
    grind
  have h₁ := key (hlower v) fun h ↦ by rw [h]
    (a := Polynomial.X ^ (w C - w ⟨C.base, C.directions.erase v⟩).toNat)
    (b := Polynomial.X ^ (w C - w D).toNat)
  have h₂ := key (hupper v) fun h ↦ by rw [h]
    (a := Polynomial.X ^ (w C - w ⟨C.base + Pi.single v 1, C.directions.erase v⟩).toNat)
    (b := Polynomial.X ^ (w C - w D).toNat)
  have key' {p r : Prop} [Decidable p] [Decidable r] {a b a' b' s : Polynomial R}
      (h₁ : (if p then a else 0) = if r then a' else 0)
      (h₂ : (if p then b else 0) = if r then b' else 0) :
      (if p then s * (a - b) else 0) = if r then s * (a' - b') else 0 := by
    rw [← mul_ite_zero, ← mul_ite_zero]
    congr 1
    split_ifs at * <;> grind
  exact key' h₁ h₂

/-- **The components of the completed boundary, explicitly.** The component at the cube `(y, E)` of
the completed oriented weighted boundary of a completed chain `c` is the sum over the directions
`v ∉ E` of the contributions of the two cofaces `(y, E ∪ {v})` and `(y - E_v, E ∪ {v})`, which have
`(y, E)` as their lower and upper face in the direction `v`. -/
theorem completedSignedWeightedBoundary_apply_eq_sum (w : PlumbingCube V → ℤ)
    (c : PlumbingCube V → PowerSeries R) (D : PlumbingCube V) :
    completedSignedWeightedBoundary R w c D =
      ∑ v ∈ D.directionsᶜ, (-1) ^ directionIndex ⟨D.base, insert v D.directions⟩ v *
        (PowerSeries.X ^ (w ⟨D.base, insert v D.directions⟩ - w D).toNat *
            c ⟨D.base, insert v D.directions⟩ -
          PowerSeries.X ^ (w ⟨D.base - Pi.single v 1, insert v D.directions⟩ - w D).toNat *
            c ⟨D.base - Pi.single v 1, insert v D.directions⟩) := by
  classical
  rw [completedSignedWeightedBoundary_apply]
  have hsum (C : PlumbingCube V) :
      (signedWeightedBoundaryOnGenerator R w C D : PowerSeries R) * c C =
        ∑ v ∈ D.directionsᶜ,
          ((if C = ⟨D.base, insert v D.directions⟩ then
              (-1) ^ C.directionIndex v * (PowerSeries.X ^ (w C - w D).toNat * c C) else 0) -
            if C = ⟨D.base - Pi.single v 1, insert v D.directions⟩ then
              (-1) ^ C.directionIndex v * (PowerSeries.X ^ (w C - w D).toNat * c C) else 0) := by
    rw [signedWeightedBoundaryOnGenerator_apply_eq_sum, ← Polynomial.coeToPowerSeries.ringHom_apply,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp [mul_assoc]
  have hfin (E : PlumbingCube V) (f : PlumbingCube V → PowerSeries R) :
      (Function.support fun C ↦ if C = E then f C else 0).Finite :=
    (Set.finite_singleton E).subset fun C hC ↦ by simp_all
  have hsingle (E : PlumbingCube V) (f : PlumbingCube V → PowerSeries R) :
      ∑ᶠ C, (if C = E then f C else 0) = f E := by
    rw [finsum_eq_single _ E fun C hC ↦ by simp [hC]]
    simp
  simp_rw [hsum]
  rw [finsum_sum_comm _ _ fun v _ ↦ ((hfin _ _).union (hfin _ _)).subset
    (Function.support_sub _ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [finsum_sub_distrib (hfin _ _) (hfin _ _), hsingle, hsingle, mul_sub]
  simp

end Components

end PlumbingCube

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V] (R : Type*) [CommRing R]

/-! ### The completed oriented lattice differential -/

/-- The **completed oriented lattice differential** over `R[[U]]` on the functions from the
plumbing cubes to `R[[U]]`: the completed oriented weighted boundary for the characteristic cube
weight. -/
noncomputable def completedSignedLatticeDifferential (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    (PlumbingCube V → PowerSeries R) →ₗ[PowerSeries R] PlumbingCube V → PowerSeries R :=
  PlumbingCube.completedSignedWeightedBoundary R (PlumbingCube.characteristicWeight P k)

/-- The completed oriented lattice differential is the completed oriented weighted boundary for
the characteristic cube weight. -/
theorem completedSignedLatticeDifferential_eq_completedSignedWeightedBoundary
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.completedSignedLatticeDifferential R k =
      PlumbingCube.completedSignedWeightedBoundary R (PlumbingCube.characteristicWeight P k) := by
  rw [completedSignedLatticeDifferential]

/-- The components of the completed oriented lattice differential: the component at `D` is the
sum, over all cubes `C`, of the coefficient of `D` in the oriented lattice differential of `C`
times the component of the chain at `C`. -/
theorem completedSignedLatticeDifferential_apply (P : PlumbingGraph V)
    (k : P.characteristicVectors) (c : PlumbingCube V → PowerSeries R) (D : PlumbingCube V) :
    P.completedSignedLatticeDifferential R k c D =
      ∑ᶠ C, (P.signedLatticeDifferentialOnGenerator R k C D : PowerSeries R) * c C := by
  simp only [completedSignedLatticeDifferential,
    PlumbingCube.completedSignedWeightedBoundary_apply,
    signedLatticeDifferentialOnGenerator_eq_signedWeightedBoundaryOnGenerator]

/-- The completed oriented lattice differential of the completed chain supported at a single cube
`C` with value `φ` is `φ` times the oriented lattice differential of `C`, read as power series. -/
@[simp]
theorem completedSignedLatticeDifferential_single [DecidableEq (PlumbingCube V)]
    (P : PlumbingGraph V) (k : P.characteristicVectors) (C : PlumbingCube V) (φ : PowerSeries R) :
    P.completedSignedLatticeDifferential R k (Pi.single C φ) =
      fun D => φ * (P.signedLatticeDifferentialOnGenerator R k C D : PowerSeries R) := by
  rw [completedSignedLatticeDifferential_eq_completedSignedWeightedBoundary,
    PlumbingCube.completedSignedWeightedBoundary_single,
    signedLatticeDifferentialOnGenerator_eq_signedWeightedBoundaryOnGenerator]

/-- **The completed oriented lattice differential squares to zero.** -/
theorem completedSignedLatticeDifferential_comp_self (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    P.completedSignedLatticeDifferential R k ∘ₗ P.completedSignedLatticeDifferential R k = 0 :=
  PlumbingCube.completedSignedWeightedBoundary_comp_self
    (P.isFaceMonotone_plumbingCube_characteristicWeight k)

/-- The completed oriented lattice differential of the completed oriented lattice differential of
any completed chain vanishes. -/
@[simp]
theorem completedSignedLatticeDifferential_completedSignedLatticeDifferential
    (P : PlumbingGraph V) (k : P.characteristicVectors) (c : PlumbingCube V → PowerSeries R) :
    P.completedSignedLatticeDifferential R k (P.completedSignedLatticeDifferential R k c) = 0 :=
  LinearMap.congr_fun (P.completedSignedLatticeDifferential_comp_self R k) c

/-- **The completed oriented lattice differential extends the oriented lattice differential**:
reading the coefficients of a finitely supported chain as power series is a chain map. -/
theorem completedSignedLatticeDifferential_coe (P : PlumbingGraph V)
    (k : P.characteristicVectors) (x : PlumbingCube V →₀ R[X]) :
    P.completedSignedLatticeDifferential R k (fun C => (x C : PowerSeries R)) =
      fun D => (P.signedLatticeDifferential R k x D : PowerSeries R) := by
  rw [completedSignedLatticeDifferential, PlumbingCube.completedSignedWeightedBoundary_coe,
    signedLatticeDifferential_eq_signedWeightedBoundary]

variable {R} in
/-- Applying a ring homomorphism to all coefficients of a completed chain intertwines the completed
oriented lattice differentials over the two coefficient rings. -/
@[simp]
theorem completedSignedLatticeDifferential_completedChainMap {S : Type*} [CommRing S]
    (f : R →+* S) (P : PlumbingGraph V) (k : P.characteristicVectors)
    (c : PlumbingCube V → PowerSeries R) :
    P.completedSignedLatticeDifferential S k (completedChainMap (PlumbingCube V) f c) =
      completedChainMap (PlumbingCube V) f (P.completedSignedLatticeDifferential R k c) :=
  PlumbingCube.completedSignedWeightedBoundary_completedChainMap f _ c

variable {R} in
/-- Applying a ring homomorphism to all coefficients intertwines the completed oriented lattice
differentials over the two coefficient rings. -/
theorem completedChainMap_comp_completedSignedLatticeDifferential {S : Type*} [CommRing S]
    (f : R →+* S) (P : PlumbingGraph V) (k : P.characteristicVectors) :
    completedChainMap (PlumbingCube V) f ∘ₛₗ P.completedSignedLatticeDifferential R k =
      P.completedSignedLatticeDifferential S k ∘ₛₗ completedChainMap (PlumbingCube V) f :=
  PlumbingCube.completedChainMap_comp_completedSignedWeightedBoundary f _

/-! ### Reduction modulo two of the completed complex -/

omit [LinearOrder V] [Fintype V] in
/-- The completed integral chains that reduce to zero modulo two are the doubles of completed
integral chains: the case `u = 2` of
`TauCeti.exact_smul_completedChainMap_of_ker_eq_span_singleton`, with `C 2` written as `2`. -/
private theorem exact_two_smul_completedChainMap :
    Function.Exact ((2 : PowerSeries ℤ) • · : (PlumbingCube V → PowerSeries ℤ) → _)
      (completedChainMap (PlumbingCube V) (Int.castRingHom (ZMod 2))) := by
  simpa only [Nat.cast_ofNat, map_ofNat] using
    exact_smul_completedChainMap_of_ker_eq_span_singleton (ZMod.ker_intCastRingHom 2)

variable (P : PlumbingGraph V) (k : P.characteristicVectors)

/-- The **reduction modulo two on completed homology**: the map from the homology of the completed
oriented lattice complex over `ℤ[[U]]` to that over `𝔽₂[[U]]` induced by reducing the
coefficients of completed cycles modulo two. -/
noncomputable def completedLatticeHomologyReduction :
    (P.completedSignedLatticeDifferential ℤ k).homology
        (P.completedSignedLatticeDifferential_comp_self ℤ k) →ₛₗ[
      PowerSeries.map (Int.castRingHom (ZMod 2))]
      (P.completedSignedLatticeDifferential (ZMod 2) k).homology
        (P.completedSignedLatticeDifferential_comp_self (ZMod 2) k) :=
  LinearMap.homologyMap (completedChainMap (PlumbingCube V) (Int.castRingHom (ZMod 2)))
    (P.completedSignedLatticeDifferential_comp_self ℤ k)
    (P.completedSignedLatticeDifferential_comp_self (ZMod 2) k)
    (completedChainMap_comp_completedSignedLatticeDifferential _ P k)

/-- The reduction modulo two on completed homology sends the class of a completed integral cycle
to the class of its reduction. -/
theorem completedLatticeHomologyReduction_homologyπ {a : PlumbingCube V → PowerSeries ℤ}
    (ha : a ∈ LinearMap.ker (P.completedSignedLatticeDifferential ℤ k))
    (ha' : completedChainMap (PlumbingCube V) (Int.castRingHom (ZMod 2)) a ∈
      LinearMap.ker (P.completedSignedLatticeDifferential (ZMod 2) k)) :
    P.completedLatticeHomologyReduction k
        ((P.completedSignedLatticeDifferential ℤ k).homologyπ _ ⟨a, ha⟩) =
      (P.completedSignedLatticeDifferential (ZMod 2) k).homologyπ _
        ⟨completedChainMap (PlumbingCube V) (Int.castRingHom (ZMod 2)) a, ha'⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ ha

/-- The **Bockstein map** from the completed characteristic-two lattice homology to the completed
integral one: the class of the reduction of a completed integral chain `b` with `∂ b = 2 a` goes
to the class of `a` (`completedLatticeBockstein_homologyπ`). It is the connecting map of the short
exact sequence of completed complexes `0 → C(ℤ[[U]]) --2--> C(ℤ[[U]]) --> C(𝔽₂[[U]]) → 0`. -/
noncomputable def completedLatticeBockstein :
    (P.completedSignedLatticeDifferential (ZMod 2) k).homology
        (P.completedSignedLatticeDifferential_comp_self (ZMod 2) k) →+
      (P.completedSignedLatticeDifferential ℤ k).homology
        (P.completedSignedLatticeDifferential_comp_self ℤ k) :=
  LinearMap.bockstein (P.completedSignedLatticeDifferential_comp_self ℤ k)
    (P.completedSignedLatticeDifferential_comp_self (ZMod 2) k)
    (IsSMulRegular.of_ne_zero two_ne_zero)
    (completedChainMap_surjective ZMod.intCast_surjective) exact_two_smul_completedChainMap
    (completedChainMap_comp_completedSignedLatticeDifferential _ P k)

/-- **The Bockstein map on classes.** If the completed integral chains `a` and `b` satisfy
`∂ b = 2 a`, the Bockstein of the class of the reduction of `b` is the class of `a`. -/
theorem completedLatticeBockstein_homologyπ {a b : PlumbingCube V → PowerSeries ℤ}
    (hab : P.completedSignedLatticeDifferential ℤ k b = (2 : PowerSeries ℤ) • a)
    (hb : completedChainMap (PlumbingCube V) (Int.castRingHom (ZMod 2)) b ∈
      LinearMap.ker (P.completedSignedLatticeDifferential (ZMod 2) k))
    (ha : a ∈ LinearMap.ker (P.completedSignedLatticeDifferential ℤ k)) :
    P.completedLatticeBockstein k ((P.completedSignedLatticeDifferential (ZMod 2) k).homologyπ _
        ⟨completedChainMap (PlumbingCube V) (Int.castRingHom (ZMod 2)) b, hb⟩) =
      (P.completedSignedLatticeDifferential ℤ k).homologyπ _ ⟨a, ha⟩ :=
  LinearMap.bockstein_homologyπ _ _ _ _ _ _ hab hb ha

/-- **The Bockstein map is semilinear in the reverse direction**: scaling a completed
characteristic-two class by the reduction of `s ∈ ℤ[[U]]` scales its Bockstein by `s`. -/
theorem completedLatticeBockstein_smul (s : PowerSeries ℤ)
    (x : (P.completedSignedLatticeDifferential (ZMod 2) k).homology
      (P.completedSignedLatticeDifferential_comp_self (ZMod 2) k)) :
    P.completedLatticeBockstein k (PowerSeries.map (Int.castRingHom (ZMod 2)) s • x) =
      s • P.completedLatticeBockstein k x :=
  LinearMap.bockstein_smul _ _ _ _ _ _ s x

/-- **Exactness at the completed integral homology.** A completed integral class reduces to zero
modulo two exactly when it is twice a completed integral class. -/
theorem exact_two_smul_completedLatticeHomologyReduction :
    Function.Exact
      ((2 : PowerSeries ℤ) • · :
        (P.completedSignedLatticeDifferential ℤ k).homology
            (P.completedSignedLatticeDifferential_comp_self ℤ k) →
          (P.completedSignedLatticeDifferential ℤ k).homology
            (P.completedSignedLatticeDifferential_comp_self ℤ k))
      (P.completedLatticeHomologyReduction k) :=
  LinearMap.exact_smul_homologyMap _ _ (IsSMulRegular.of_ne_zero two_ne_zero)
    (completedChainMap_surjective ZMod.intCast_surjective) exact_two_smul_completedChainMap _

/-- **Exactness at the completed characteristic-two homology.** A completed characteristic-two
class is the reduction of a completed integral class exactly when its Bockstein vanishes. -/
theorem exact_completedLatticeHomologyReduction_completedLatticeBockstein :
    Function.Exact (P.completedLatticeHomologyReduction k) (P.completedLatticeBockstein k) :=
  LinearMap.exact_homologyMap_bockstein _ _ _ _ _ _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins of the completed
characteristic-two classes are exactly the completed integral classes killed by `2`. -/
theorem exact_completedLatticeBockstein_two_smul :
    Function.Exact (P.completedLatticeBockstein k)
      ((2 : PowerSeries ℤ) • · :
        (P.completedSignedLatticeDifferential ℤ k).homology
            (P.completedSignedLatticeDifferential_comp_self ℤ k) →
          (P.completedSignedLatticeDifferential ℤ k).homology
            (P.completedSignedLatticeDifferential_comp_self ℤ k)) :=
  LinearMap.exact_bockstein_smul _ _ _ _ _ _

/-- **Reducing modulo two commutes with completed lattice homology exactly without `2`-torsion.**
The Bockstein map vanishes, so that every completed characteristic-two class is the reduction of
a completed integral class, exactly when `2` acts injectively on the completed integral lattice
homology. -/
theorem completedLatticeBockstein_eq_zero_iff :
    P.completedLatticeBockstein k = 0 ↔
      IsSMulRegular
        ((P.completedSignedLatticeDifferential ℤ k).homology
          (P.completedSignedLatticeDifferential_comp_self ℤ k))
        (2 : PowerSeries ℤ) :=
  LinearMap.bockstein_eq_zero_iff _ _ _ _ _ _

/-- **The reduction modulo two on completed homology is onto exactly without `2`-torsion.** -/
theorem completedLatticeHomologyReduction_surjective_iff :
    Function.Surjective (P.completedLatticeHomologyReduction k) ↔
      IsSMulRegular
        ((P.completedSignedLatticeDifferential ℤ k).homology
          (P.completedSignedLatticeDifferential_comp_self ℤ k))
        (2 : PowerSeries ℤ) :=
  LinearMap.homologyMap_surjective_iff_isSMulRegular _ _ (IsSMulRegular.of_ne_zero two_ne_zero)
    (completedChainMap_surjective ZMod.intCast_surjective) exact_two_smul_completedChainMap _

end PlumbingGraph

/-! ### The `Tor` term

Mathlib's `Tor` is defined for modules in the universe of the ring, so this section takes the
vertices, on which the completed integral lattice homology is built as a `ℤ[[U]]`-module, in
`Type`. -/

namespace PlumbingGraph

open CategoryTheory

variable {V : Type} [LinearOrder V] [Fintype V] (P : PlumbingGraph V) (k : P.characteristicVectors)

/-- **The derived reduction modulo two of completed lattice homology.** The map from the completed
characteristic-two lattice homology to `Tor₁^{ℤ[[U]]}(H_ℤ, ℤ[[U]] ⧸ (2))`, where `H_ℤ` is the
homology of the completed oriented lattice complex over `ℤ[[U]]`: the Bockstein map
`completedLatticeBockstein`, whose values are the `2`-torsion of `H_ℤ`, followed by the
identification of that torsion with `Tor₁` (`ModuleCat.torOneQuotientSpanSingletonIso`). It is
onto (`completedLatticeTorOneMap_surjective`), and its kernel is the image of `H_ℤ`
(`exact_completedLatticeHomologyReduction_completedLatticeTorOneMap`). -/
noncomputable def completedLatticeTorOneMap :
    (P.completedSignedLatticeDifferential (ZMod 2) k).homology
        (P.completedSignedLatticeDifferential_comp_self (ZMod 2) k) →+
      ((Tor (ModuleCat.{0} (PowerSeries ℤ)) 1).obj
        (ModuleCat.of (PowerSeries ℤ)
          ((P.completedSignedLatticeDifferential ℤ k).homology
            (P.completedSignedLatticeDifferential_comp_self ℤ k)))).obj
        (ModuleCat.of (PowerSeries ℤ) (PowerSeries ℤ ⧸ Ideal.span {(2 : PowerSeries ℤ)})) :=
  LinearMap.bocksteinTorOneMap (P.completedSignedLatticeDifferential_comp_self ℤ k)
    (P.completedSignedLatticeDifferential_comp_self (ZMod 2) k)
    (IsSMulRegular.of_ne_zero two_ne_zero) (IsSMulRegular.of_ne_zero two_ne_zero)
    (completedChainMap_surjective ZMod.intCast_surjective)
    exact_two_smul_completedChainMap
    (completedChainMap_comp_completedSignedLatticeDifferential _ P k)

/-- The identification of `Tor₁` with the `2`-torsion of the completed integral lattice homology
(`ModuleCat.torOneQuotientSpanSingletonIso`) sends the `Tor₁` class of a completed
characteristic-two class to its Bockstein. -/
@[simp]
theorem coe_torOneQuotientSpanSingletonIso_completedLatticeTorOneMap
    (x : (P.completedSignedLatticeDifferential (ZMod 2) k).homology
      (P.completedSignedLatticeDifferential_comp_self (ZMod 2) k)) :
    ((ModuleCat.torOneQuotientSpanSingletonIso (IsSMulRegular.of_ne_zero two_ne_zero)
        (ModuleCat.of (PowerSeries ℤ)
          ((P.completedSignedLatticeDifferential ℤ k).homology
            (P.completedSignedLatticeDifferential_comp_self ℤ k)))).toLinearEquiv
        (P.completedLatticeTorOneMap k x) :
          (P.completedSignedLatticeDifferential ℤ k).homology
            (P.completedSignedLatticeDifferential_comp_self ℤ k)) =
      P.completedLatticeBockstein k x :=
  LinearMap.coe_torOneQuotientSpanSingletonIso_bocksteinTorOneMap _ _ _ _ _ _ _ x

/-- The map from the completed characteristic-two lattice homology to
`Tor₁^{ℤ[[U]]}(H_ℤ, ℤ[[U]] ⧸ (2))` is onto. -/
theorem completedLatticeTorOneMap_surjective :
    Function.Surjective (P.completedLatticeTorOneMap k) :=
  LinearMap.bocksteinTorOneMap_surjective _ _ _ _ _ _ _

/-- **Exactness at the completed characteristic-two homology, through `Tor₁`.** A completed
characteristic-two class is the reduction of a completed integral class exactly when its `Tor₁`
class vanishes. -/
theorem exact_completedLatticeHomologyReduction_completedLatticeTorOneMap :
    Function.Exact (P.completedLatticeHomologyReduction k) (P.completedLatticeTorOneMap k) :=
  LinearMap.exact_homologyMap_bocksteinTorOneMap _ _ _ _ _ _ _

end PlumbingGraph

end TauCeti
