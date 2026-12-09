/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Bockstein
public import TauCeti.LowDimTopology.Plumbing.Differential
public import TauCeti.RingTheory.Regular.Tor
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.ZMod
import TauCeti.LinearAlgebra.Finsupp.MapRange

/-!
# Reducing the integral lattice complex modulo two

The oriented lattice complex of a plumbing graph with linearly ordered vertices
(`TauCeti.PlumbingGraph.signedLatticeDifferential`) over `ℤ[U]` reduces modulo two to the
characteristic-two lattice complex over `𝔽₂[U]` (`TauCeti.PlumbingGraph.latticeDifferential`):
reducing every coefficient modulo two is a chain map, by
`TauCeti.PlumbingGraph.signedLatticeDifferential_mapRange` and
`TauCeti.PlumbingGraph.signedLatticeDifferential_zmod_two`. This file computes what this reduction
does to homology. The reduction of chains is onto, its kernel is the set of even chains, and `2`
acts injectively on the integral chains, so there is a short exact sequence of complexes

`0 → C(ℤ[U]) --2--> C(ℤ[U]) --> C(𝔽₂[U]) → 0`,

and the Bockstein triangle of `TauCeti.Algebra.Homology.SquareZero.Bockstein` applies. Writing
`H_ℤ` for the homology of the oriented complex over `ℤ[U]` and `H_𝔽₂` for the characteristic-two
lattice homology, the reduction on homology (`TauCeti.PlumbingGraph.latticeHomologyReduction`) and
the Bockstein map (`TauCeti.PlumbingGraph.latticeBockstein`) form an exact sequence

`H_ℤ --2--> H_ℤ --> H_𝔽₂ --β--> H_ℤ --2--> H_ℤ`

(`TauCeti.PlumbingGraph.exact_two_smul_latticeHomologyReduction`,
`TauCeti.PlumbingGraph.exact_latticeHomologyReduction_latticeBockstein` and
`TauCeti.PlumbingGraph.exact_latticeBockstein_two_smul`). Equivalently there is a universal
coefficient sequence

`0 → H_ℤ ⧸ 2 H_ℤ → H_𝔽₂ → Tor₁^{ℤ[U]}(H_ℤ, ℤ[U] ⧸ (2)) → 0`,

whose last map is `TauCeti.PlumbingGraph.latticeTorOneMap`
(`TauCeti.PlumbingGraph.latticeTorOneMap_surjective` and
`TauCeti.PlumbingGraph.exact_latticeHomologyReduction_latticeTorOneMap`), with
`ℤ[U] ⧸ (2) = 𝔽₂[U]`. So the characteristic-two lattice homology is the reduction of the integral
lattice homology only up to `Tor`: every class of `H_𝔽₂` is a reduction exactly when `H_ℤ` has no
`2`-torsion (`TauCeti.PlumbingGraph.latticeBockstein_eq_zero_iff`). The homology of the reduced
chains is not in general the reduction of the integral homology.

The homology modules here are the concrete quotients `ker ∂ ⧸ im ∂` (`LinearMap.homology`). The
lattice short complexes are the short complexes of their differentials
(`TauCeti.PlumbingGraph.signedLatticeShortComplex_eq_shortComplex` and
`TauCeti.PlumbingGraph.latticeShortComplex_eq_shortComplex`), so `LinearMap.homologyIso`
identifies these quotients with `TauCeti.PlumbingGraph.signedLatticeHomology` and
`TauCeti.PlumbingGraph.latticeHomology`.

## Main definitions

* `TauCeti.PlumbingGraph.latticeHomologyReduction`: the reduction modulo two on homology.
* `TauCeti.PlumbingGraph.latticeBockstein`: the Bockstein map from the characteristic-two lattice
  homology to the integral one.
* `TauCeti.PlumbingGraph.latticeTorOneMap`: the map from the characteristic-two lattice homology
  onto `Tor₁` of the integral one against `ℤ[U] ⧸ (2)`.

## Main results

* `TauCeti.PlumbingGraph.latticeBockstein_homologyπ`: the Bockstein map on classes.
* `TauCeti.PlumbingGraph.exact_two_smul_latticeHomologyReduction`,
  `TauCeti.PlumbingGraph.exact_latticeHomologyReduction_latticeBockstein` and
  `TauCeti.PlumbingGraph.exact_latticeBockstein_two_smul`: the Bockstein triangle.
* `TauCeti.PlumbingGraph.latticeBockstein_eq_zero_iff`: every characteristic-two class is the
  reduction of an integral one exactly when the integral lattice homology has no `2`-torsion.
* `TauCeti.PlumbingGraph.latticeTorOneMap_surjective` and
  `TauCeti.PlumbingGraph.exact_latticeHomologyReduction_latticeTorOneMap`: the `Tor₁` term of
  the universal coefficient sequence.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*, Publ. Res. Inst. Math. Sci.
  **44** (2008), [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3 (the oriented
  lattice complex over `ℤ[U]`).
-/

public section

open Polynomial

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*}

/-! ### Reducing integral chains modulo two -/

/-- Multiplication by `2` on `ℤ[U]` is injective. -/
private theorem isSMulRegular_two_intPolynomial : IsSMulRegular ℤ[X] (2 : ℤ[X]) :=
  (isRegular_iff_ne_zero.mpr two_ne_zero).left.isSMulRegular

/-- Reducing the coefficients of integral chains modulo two is onto. -/
private theorem mapRange_reduction_surjective :
    Function.Surjective (Finsupp.mapRange.linearMap
      (mapRingHom (Int.castRingHom (ZMod 2))).toSemilinearMap :
        (PlumbingCube V →₀ ℤ[X]) → PlumbingCube V →₀ (ZMod 2)[X]) :=
  Finsupp.mapRange_surjective _ (map_zero _) (map_surjective _ ZMod.intCast_surjective)

/-- An integral chain reduces to zero modulo two exactly when it is twice an integral chain. -/
private theorem exact_two_smul_mapRange_reduction :
    Function.Exact ((2 : ℤ[X]) • · : (PlumbingCube V →₀ ℤ[X]) → PlumbingCube V →₀ ℤ[X])
      (Finsupp.mapRange.linearMap (mapRingHom (Int.castRingHom (ZMod 2))).toSemilinearMap) := by
  have hker : RingHom.ker (mapRingHom (Int.castRingHom (ZMod 2))) = Ideal.span {(2 : ℤ[X])} := by
    rw [ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
      Nat.cast_ofNat, C_ofNat]
  exact Finsupp.exact_smul_mapRange_of_ker_eq_span_singleton hker

variable [LinearOrder V] [Fintype V]

/-- Reducing the coefficients modulo two is a chain map from the oriented lattice complex over
`ℤ[U]` to the characteristic-two lattice complex. -/
private theorem mapRange_reduction_comp_signedLatticeDifferential (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    Finsupp.mapRange.linearMap (mapRingHom (Int.castRingHom (ZMod 2))).toSemilinearMap ∘ₛₗ
        P.signedLatticeDifferential ℤ k =
      P.latticeDifferential k ∘ₛₗ
        Finsupp.mapRange.linearMap (mapRingHom (Int.castRingHom (ZMod 2))).toSemilinearMap :=
  LinearMap.ext fun c ↦ by simp [← signedLatticeDifferential_zmod_two]

/-! ### The Bockstein triangle -/

variable (P : PlumbingGraph V) (k : P.characteristicVectors)

/-- The **reduction modulo two on homology**: the map from the homology of the oriented lattice
complex over `ℤ[U]` to the characteristic-two lattice homology induced by reducing the
coefficients of cycles modulo two. -/
noncomputable def latticeHomologyReduction :
    (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k) →ₛₗ[
      mapRingHom (Int.castRingHom (ZMod 2))]
      (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k) :=
  LinearMap.homologyMap
    (Finsupp.mapRange.linearMap (mapRingHom (Int.castRingHom (ZMod 2))).toSemilinearMap)
    (P.signedLatticeDifferential_comp_self ℤ k) (P.latticeDifferential_comp_self k)
    (mapRange_reduction_comp_signedLatticeDifferential P k)

/-- The reduction modulo two on homology sends the class of an integral cycle to the class of its
reduction. -/
theorem latticeHomologyReduction_homologyπ {a : PlumbingCube V →₀ ℤ[X]}
    (ha : a ∈ LinearMap.ker (P.signedLatticeDifferential ℤ k))
    (ha' : a.mapRange (Polynomial.map (Int.castRingHom (ZMod 2))) (Polynomial.map_zero _) ∈
      LinearMap.ker (P.latticeDifferential k)) :
    P.latticeHomologyReduction k ((P.signedLatticeDifferential ℤ k).homologyπ _ ⟨a, ha⟩) =
      (P.latticeDifferential k).homologyπ _
        ⟨a.mapRange (Polynomial.map (Int.castRingHom (ZMod 2))) (Polynomial.map_zero _), ha'⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ ha

/-- The **Bockstein map** from the characteristic-two lattice homology to the homology of the
oriented lattice complex over `ℤ[U]`: the class of the reduction of an integral chain `b` with
`∂ b = 2 a` goes to the class of `a` (`latticeBockstein_homologyπ`). It is the connecting map of
the short exact sequence of complexes `0 → C(ℤ[U]) --2--> C(ℤ[U]) --> C(𝔽₂[U]) → 0`. -/
noncomputable def latticeBockstein :
    (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k) →+
      (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k) :=
  LinearMap.bockstein (P.signedLatticeDifferential_comp_self ℤ k)
    (P.latticeDifferential_comp_self k) isSMulRegular_two_intPolynomial.finsupp
    mapRange_reduction_surjective exact_two_smul_mapRange_reduction
    (mapRange_reduction_comp_signedLatticeDifferential P k)

/-- **The Bockstein map on classes.** If the integral chains `a` and `b` satisfy `∂ b = 2 a`, the
Bockstein of the class of the reduction of `b` is the class of `a`. -/
theorem latticeBockstein_homologyπ {a b : PlumbingCube V →₀ ℤ[X]}
    (hab : P.signedLatticeDifferential ℤ k b = (2 : ℤ[X]) • a)
    (hb : b.mapRange (Polynomial.map (Int.castRingHom (ZMod 2))) (Polynomial.map_zero _) ∈
      LinearMap.ker (P.latticeDifferential k))
    (ha : a ∈ LinearMap.ker (P.signedLatticeDifferential ℤ k)) :
    P.latticeBockstein k ((P.latticeDifferential k).homologyπ _
        ⟨b.mapRange (Polynomial.map (Int.castRingHom (ZMod 2))) (Polynomial.map_zero _), hb⟩) =
      (P.signedLatticeDifferential ℤ k).homologyπ _ ⟨a, ha⟩ :=
  LinearMap.bockstein_homologyπ _ _ _ _ _ _ hab hb ha

/-- **The Bockstein map is semilinear in the reverse direction**: scaling a characteristic-two
class by the reduction of `s ∈ ℤ[U]` scales its Bockstein by `s`. -/
theorem latticeBockstein_smul (s : ℤ[X])
    (x : (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k)) :
    P.latticeBockstein k (mapRingHom (Int.castRingHom (ZMod 2)) s • x) =
      s • P.latticeBockstein k x :=
  LinearMap.bockstein_smul _ _ _ _ _ _ s x

/-- **Exactness at the integral homology.** An integral class reduces to zero modulo two exactly
when it is twice an integral class. -/
theorem exact_two_smul_latticeHomologyReduction :
    Function.Exact
      ((2 : ℤ[X]) • · :
        (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k) →
          (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k))
      (P.latticeHomologyReduction k) :=
  LinearMap.exact_smul_homologyMap _ _ isSMulRegular_two_intPolynomial.finsupp
    mapRange_reduction_surjective exact_two_smul_mapRange_reduction _

/-- **Exactness at the characteristic-two homology.** A characteristic-two class is the reduction
of an integral class exactly when its Bockstein vanishes. -/
theorem exact_latticeHomologyReduction_latticeBockstein :
    Function.Exact (P.latticeHomologyReduction k) (P.latticeBockstein k) :=
  LinearMap.exact_homologyMap_bockstein _ _ _ _ _ _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins of the characteristic-two
classes are exactly the integral classes killed by `2`. -/
theorem exact_latticeBockstein_two_smul :
    Function.Exact (P.latticeBockstein k)
      ((2 : ℤ[X]) • · :
        (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k) →
          (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k)) :=
  LinearMap.exact_bockstein_smul _ _ _ _ _ _

/-- **Reducing modulo two commutes with lattice homology exactly without `2`-torsion.** The
Bockstein map vanishes, so that every characteristic-two class is the reduction of an integral
class, exactly when `2` acts injectively on the integral lattice homology. -/
theorem latticeBockstein_eq_zero_iff :
    P.latticeBockstein k = 0 ↔
      IsSMulRegular
        ((P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k))
        (2 : ℤ[X]) :=
  LinearMap.bockstein_eq_zero_iff _ _ _ _ _ _

/-- **The reduction modulo two on homology is onto exactly without `2`-torsion.** -/
theorem latticeHomologyReduction_surjective_iff :
    Function.Surjective (P.latticeHomologyReduction k) ↔
      IsSMulRegular
        ((P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k))
        (2 : ℤ[X]) :=
  LinearMap.homologyMap_surjective_iff_isSMulRegular _ _ isSMulRegular_two_intPolynomial.finsupp
    mapRange_reduction_surjective exact_two_smul_mapRange_reduction _

end PlumbingGraph

/-! ### The `Tor` term

Mathlib's `Tor` is defined for modules in the universe of the ring, so this section takes the
vertices, on which the integral lattice homology is built as a `ℤ[U]`-module, in `Type`. -/

namespace PlumbingGraph

open CategoryTheory

variable {V : Type} [LinearOrder V] [Fintype V] (P : PlumbingGraph V) (k : P.characteristicVectors)

/-- The identification `ModuleCat.torOneQuotientSpanSingletonIso` of
`Tor₁^{ℤ[U]}(H_ℤ, ℤ[U] ⧸ (2))` with the `2`-torsion of the integral lattice homology `H_ℤ`. -/
private noncomputable def latticeTorOneEquiv :=
  (ModuleCat.torOneQuotientSpanSingletonIso isSMulRegular_two_intPolynomial
    (ModuleCat.of ℤ[X]
      ((P.signedLatticeDifferential ℤ k).homology
        (P.signedLatticeDifferential_comp_self ℤ k)))).toLinearEquiv

/-- **The derived reduction modulo two.** The map from the characteristic-two lattice homology to
`Tor₁^{ℤ[U]}(H_ℤ, ℤ[U] ⧸ (2))`, where `H_ℤ` is the homology of the oriented lattice complex over
`ℤ[U]` and `ℤ[U] ⧸ (2) = 𝔽₂[U]`: the Bockstein map `latticeBockstein`, whose values are the
`2`-torsion of `H_ℤ`, followed by the identification of that torsion with `Tor₁`
(`ModuleCat.torOneQuotientSpanSingletonIso`). It is onto (`latticeTorOneMap_surjective`), and its
kernel is the image of `H_ℤ` (`exact_latticeHomologyReduction_latticeTorOneMap`). -/
noncomputable def latticeTorOneMap :
    (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k) →+
      ((Tor (ModuleCat.{0} ℤ[X]) 1).obj
        (ModuleCat.of ℤ[X]
          ((P.signedLatticeDifferential ℤ k).homology
            (P.signedLatticeDifferential_comp_self ℤ k)))).obj
        (ModuleCat.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(2 : ℤ[X])})) :=
  (P.latticeTorOneEquiv k).symm.toAddMonoidHom.comp
    ((P.latticeBockstein k).codRestrict (Submodule.torsionBy _ _ _) fun x ↦
      Submodule.mem_torsionBy_iff _ _ |>.mpr <|
        (P.exact_latticeBockstein_two_smul k _).mpr ⟨x, rfl⟩)

/-- The identification of `Tor₁` with the `2`-torsion of the integral lattice homology
(`ModuleCat.torOneQuotientSpanSingletonIso`) sends the `Tor₁` class of a characteristic-two class
to its Bockstein. -/
@[simp]
theorem coe_torOneQuotientSpanSingletonIso_latticeTorOneMap
    (x : (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k)) :
    ((ModuleCat.torOneQuotientSpanSingletonIso
        (isRegular_iff_ne_zero.mpr two_ne_zero).left.isSMulRegular
        (ModuleCat.of ℤ[X]
          ((P.signedLatticeDifferential ℤ k).homology
            (P.signedLatticeDifferential_comp_self ℤ k)))).toLinearEquiv
        (P.latticeTorOneMap k x) :
          (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k)) =
      P.latticeBockstein k x := by
  simp [latticeTorOneMap, latticeTorOneEquiv]

/-- The map from the characteristic-two lattice homology to `Tor₁^{ℤ[U]}(H_ℤ, ℤ[U] ⧸ (2))` is
onto. -/
theorem latticeTorOneMap_surjective : Function.Surjective (P.latticeTorOneMap k) := by
  intro y
  obtain ⟨x, hx⟩ := (P.exact_latticeBockstein_two_smul k _).mp
    ((Submodule.mem_torsionBy_iff _ _).mp (P.latticeTorOneEquiv k y).property)
  exact ⟨x, (P.latticeTorOneEquiv k).injective
    (Subtype.ext ((P.coe_torOneQuotientSpanSingletonIso_latticeTorOneMap k x).trans hx))⟩

/-- **Exactness at the characteristic-two homology, through `Tor₁`.** A characteristic-two class is
the reduction of an integral class exactly when its `Tor₁` class vanishes. -/
theorem exact_latticeHomologyReduction_latticeTorOneMap :
    Function.Exact (P.latticeHomologyReduction k) (P.latticeTorOneMap k) := by
  intro x
  rw [← P.exact_latticeHomologyReduction_latticeBockstein k x,
    ← coe_torOneQuotientSpanSingletonIso_latticeTorOneMap, ZeroMemClass.coe_eq_zero,
    LinearEquiv.map_eq_zero_iff]

end PlumbingGraph

end TauCeti
