/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Homotopy.CWType.HomotopyFiber
import TauCeti.AlgebraicTopology.Homotopy.CWType.Pointed
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.BottSamelson.Basic
import TauCeti.AlgebraicTopology.JamesReducedProduct.AbelianSpace
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.JamesReducedProduct.CWComplex
import TauCeti.AlgebraicTopology.JamesReducedProduct.LetterMultiplication
import TauCeti.RingTheory.PrincipalIdealDomain.Basic
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.Constructions.UnreducedSuspension.Reduced
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup

/-!
# The James theorem

Let `X` be a path-connected space whose basepoint `x₀` has the homotopy extension property and is
the zero set of a continuous function `u : X → ℝ≥0`. Then the James map
`J X → Ωᴹ(ΣX)` from the James reduced product to the Moore loop space of the reduced suspension
(`TauCeti.JamesReducedProduct.jamesMap`) is a weak homotopy equivalence
(`TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap`). This applies to every connected
Hausdorff CW complex, with any basepoint
(`TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap_of_cwComplex`). If `X` has the
homotopy type of a CW complex, then so do `J X`, `ΣX` and `Ωᴹ(ΣX)`, the last by Milnor's theorem on
loop spaces, and the James map is a homotopy equivalence by Whitehead's theorem
(`TauCeti.JamesReducedProduct.jamesHomotopyEquiv`). In particular `J X ≃ ΩΣX`
(`TauCeti.JamesReducedProduct.homotopyEquivLoopSpace`).

Both sides are abelian spaces, so it is enough to compare integral homology
(`TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap_iff`). Let `j` be the James map and
let `μ` be the map sending a point to its Moore meridian, so that `j (w * x) = j w * μ x`. The two
sides have the same description in terms of lower degrees.

* On `Ωᴹ(ΣX)`, the Bott–Samelson theorem says that `(γ, x) ↦ γ * μ x` induces a bijection from the
  classes of `Hₙ₊₁(Ωᴹ(ΣX) × X)` which vanish on the first factor to `Hₙ₊₁(Ωᴹ(ΣX))`
  (`TauCeti.ReducedSuspension.bijective_singularHomologyMap_fst_prod_mul_meridian`).
* On `J X`, multiplication by a letter maps the classes of `Hₙ₊₁(J X × X)` which vanish on the
  first factor onto `Hₙ₊₁(J X)`
  (`TauCeti.JamesReducedProduct.map_singularHomologyMap_mulLetter_ker_fst_eq_top`).
* Since `X` is path-connected, `j × id_X` is bijective between these two kernels in degree `n + 1`
  as soon as `j` induces isomorphisms in degrees at most `n`
  (`ContinuousMap.bijOn_singularHomologyMap_prodMap_id_ker_fst`).

So `j` is an isomorphism on homology by induction on the degree. The induction does not use the
homology of `J X` as an algebra. It is carried out with coefficients in a principal ideal domain;
for other coefficients the homology isomorphism follows from the theorem by
`ContinuousMap.IsWeakHomotopyEquivalence.isIso_singularHomologyMap`.

## Main definitions

* `TauCeti.JamesReducedProduct.jamesHomotopyEquiv`: the James map as a homotopy equivalence
  `J X ≃ₕ Ωᴹ(ΣX)`, for `X` of CW type.
* `TauCeti.JamesReducedProduct.jamesHomotopyEquivOfCWComplex`: the same for a connected Hausdorff CW
  complex with any basepoint.
* `TauCeti.JamesReducedProduct.homotopyEquivLoopSpace`: the homotopy equivalence `J X ≃ₕ ΩΣX` with
  loops on the unit interval.

## Main results

* `TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap`: **the James theorem**.
* `TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap_of_cwComplex`: the James theorem
  for connected CW complexes.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* R. Bott and H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.J.
* J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. Amer. Math. Soc. 90
  (1959), 272–280, for the CW type of loop spaces.
-/

public section

open CategoryTheory AlgebraicTopology Set Topology
open scoped NNReal

universe u

namespace TauCeti.JamesReducedProduct

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

open ContinuousMap in
/-- The James map carries multiplication by a letter to multiplication by its Moore meridian, on
homology. -/
private theorem singularHomologyMap_jamesMap_mulLetter (k : Type u) [Ring k] (u : C(X, ℝ≥0))
    (hu : ∀ x, u x = 0 ↔ x = x₀) (n : ℕ)
    (d : ((singularChains k).obj (.of (prodLetter X x₀))).homology n) :
    singularHomologyMap k n (jamesMap u hu).toContinuousMap
        (singularHomologyMap k n (mulLetter X x₀) d) =
      singularHomologyMap k n
        ⟨fun z : MooreLoopSpace (ReducedSuspension X x₀) ReducedSuspension.basepoint × X ↦
          z.1 * ReducedSuspension.mooreMeridian u (fun x ↦ (hu x).1) z.2, by fun_prop⟩
        (singularHomologyMap k n ((jamesMap u hu).toContinuousMap.prodMap (.id X))
          (singularHomologyMap k n (WithGeneratedByTopology.counit _ _) d)) := by
  rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, ← singularHomologyMap_comp]
  congr 2
  ext z : 1
  have : WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) (JamesReducedProduct X x₀ × X)
    z = WithGeneratedByTopology.equiv z := WithGeneratedByTopology.counit_apply _ z
  simp [this, ContinuousMap.comp_apply]

variable [PathConnectedSpace X]

open ContinuousMap in
/-- The James map is a homology isomorphism with coefficients in a principal ideal domain, by
induction on the degree. -/
private theorem bijective_singularHomologyMap_jamesMap (k : Type u) [CommRing k] [NoZeroDivisors k]
    [IsPrincipalIdealRing k] (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀)
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (n : ℕ) :
    Function.Bijective (singularHomologyMap k n (jamesMap u hu).toContinuousMap) := by
  have hx₀ : IsClosed ({x₀} : Set X) := by
    convert (isClosed_singleton (x := (0 : ℝ≥0))).preimage u.continuous
    ext x
    exact (hu x).symm
  let j := (jamesMap u hu).toContinuousMap
  let κ := WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) (JamesReducedProduct X x₀ × X)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero =>
    -- both spaces are path-connected; the carrier of `TopCat.of Y` is by definition `Y`
    have := ReducedSuspension.simplyConnectedSpace h hx₀
    have : PathConnectedSpace (TopCat.of (JamesReducedProduct X x₀)) :=
      inferInstanceAs (PathConnectedSpace (JamesReducedProduct X x₀))
    have : PathConnectedSpace (TopCat.of
        (MooreLoopSpace (ReducedSuspension X x₀) ReducedSuspension.basepoint)) :=
      inferInstanceAs (PathConnectedSpace (MooreLoopSpace _ _))
    exact (bijective_singularHomologyMap_iff _).2
      (isIso_singularHomologyMap_zero_of_pathConnectedSpace _ _)
  | succ n =>
    have hΩ := ReducedSuspension.bijective_singularHomologyMap_fst_prod_mul_meridian h hx₀
      (ReducedSuspension.mooreMeridian u fun x ↦ (hu x).1)
      (ReducedSuspension.toPath_mooreMeridian u _) k n
    have hκ : Function.Bijective (singularHomologyMap k (n + 1) κ) :=
      (bijective_singularHomologyMap_iff κ).2
        (isIso_singularHomologyFunctor_map_generatedByCounit (ModuleCat.of k k) _ (.of _) (n + 1))
    have hj := bijOn_singularHomologyMap_prodMap_id_ker_fst k (X := X) (n := n) j fun p hp ↦
      ih p (by omega)
    have hmul := singularHomologyMap_jamesMap_mulLetter k u hu (n + 1)
    constructor
    · -- Write a class in the kernel as a product `μ_* d`. The image of `d` on `Ωᴹ(ΣX) × X` vanishes
      -- by the Bott–Samelson theorem, so `d` vanishes.
      refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
      obtain ⟨d, hd, rfl⟩ := (map_singularHomologyMap_mulLetter_ker_fst_eq_top k hx₀
        h.nonempty_neighborhoodDeformation n).ge (Submodule.mem_top (x := c))
      have hd : singularHomologyMap k (n + 1) .fst (singularHomologyMap k (n + 1) κ d) = 0 :=
        (singularHomologyMap_comp .fst κ d).symm.trans hd
      have h₀ : singularHomologyMap k (n + 1) (j.prodMap (.id X))
          (singularHomologyMap k (n + 1) κ d) = 0 :=
        hΩ.1 <| Prod.ext ((LinearMap.mem_ker.1 (hj.mapsTo hd)).trans (map_zero _).symm)
          (((hmul d).symm.trans hc).trans (map_zero _).symm)
      have h₁ := hj.injOn hd (map_zero _) (h₀.trans (map_zero _).symm)
      rw [hκ.1 (h₁.trans (map_zero _).symm), map_zero]
    · -- A class of `Ωᴹ(ΣX)` is a product `μ_* d` by the Bott–Samelson theorem, and `d` lifts.
      intro c
      obtain ⟨d, hd⟩ := hΩ.2 (0, c)
      obtain ⟨d', -, rfl⟩ := hj.surjOn (LinearMap.mem_ker.2 (congrArg Prod.fst hd))
      obtain ⟨d'', rfl⟩ := hκ.2 d'
      exact ⟨_, (hmul d'').trans (congrArg Prod.snd hd)⟩

/-- **The James theorem**: for a path-connected space `X` whose basepoint has the homotopy extension
property, the James map `J X → Ωᴹ(ΣX)` is a weak homotopy equivalence. Here `u : X → ℝ≥0` is any
continuous function vanishing exactly at the basepoint; the James map sends a letter `x` to the
meridian of `ΣX` through `x`, run in time `u x`. -/
theorem isWeakHomotopyEquivalence_jamesMap (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀)
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) :
    (jamesMap u hu).toContinuousMap.IsWeakHomotopyEquivalence :=
  (isWeakHomotopyEquivalence_jamesMap_iff (k := ULift.{u} ℤ) ULift.ringEquiv u hu).2 fun m ↦
    (ContinuousMap.bijective_singularHomologyMap_iff _).1
      (bijective_singularHomologyMap_jamesMap (ULift.{u} ℤ) u hu h m)

omit [PathConnectedSpace X] in
/-- **The James theorem for CW complexes**: for a connected Hausdorff CW complex `X` with any
basepoint, the James map `J X → Ωᴹ(ΣX)` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_jamesMap_of_cwComplex [T2Space X]
    [Topology.CWComplex (univ : Set X)] [ConnectedSpace X] (u : C(X, ℝ≥0))
    (hu : ∀ x, u x = 0 ↔ x = x₀) :
    (jamesMap u hu).toContinuousMap.IsWeakHomotopyEquivalence :=
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  isWeakHomotopyEquivalence_jamesMap u hu
    (hasHomotopyExtensionProperty_singleton_of_cwComplex x₀)

/-! ### The James equivalence -/

section HomotopyEquiv

open scoped ContinuousMap

variable [CWType X] (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀)
  (h : HasHomotopyExtensionProperty ({x₀} : Set X))

/-- **The James equivalence.** For a path-connected space `X` of CW type whose basepoint has the
homotopy extension property, the James map is a homotopy equivalence from the James reduced product
`J X` to the Moore loop space of `ΣX`. Its underlying map is the continuous monoid
homomorphism `TauCeti.JamesReducedProduct.jamesMap`, by
`TauCeti.JamesReducedProduct.coe_jamesHomotopyEquiv`. For a CW complex with any basepoint see
`TauCeti.JamesReducedProduct.jamesHomotopyEquivOfCWComplex`. -/
noncomputable def jamesHomotopyEquiv :
    JamesReducedProduct X x₀ ≃ₕ
      MooreLoopSpace (ReducedSuspension X x₀) ReducedSuspension.basepoint :=
  have := cwType h
  have := ReducedSuspension.cwType h
  (isWeakHomotopyEquivalence_jamesMap u hu h).homotopyEquiv

/-- The James equivalence is the James map. -/
@[simp]
theorem jamesHomotopyEquiv_toFun :
    (jamesHomotopyEquiv u hu h).toFun = (jamesMap u hu).toContinuousMap :=
  have := cwType h
  have := ReducedSuspension.cwType h
  (isWeakHomotopyEquivalence_jamesMap u hu h).homotopyEquiv_toFun

/-- The James equivalence is the James map, which is a monoid homomorphism. -/
theorem coe_jamesHomotopyEquiv : ⇑(jamesHomotopyEquiv u hu h) = jamesMap u hu :=
  congrArg DFunLike.coe (jamesHomotopyEquiv_toFun u hu h)

/-- **The James reduced product is a model of `ΩΣX`.** For a path-connected space `X` of CW type
whose basepoint has the homotopy extension property, `J X` is homotopy equivalent to the loop space
of `ΣX`, by the James map followed by the normalization of Moore loops to the unit interval. -/
noncomputable def homotopyEquivLoopSpace :
    JamesReducedProduct X x₀ ≃ₕ
      Path (ReducedSuspension.basepoint : ReducedSuspension X x₀) ReducedSuspension.basepoint :=
  (jamesHomotopyEquiv u hu h).trans (MooreLoopSpace.homotopyEquivPath _)

/-- The equivalence `J X ≃ ΩΣX` sends a word to its image under the James map, normalized to the
unit interval. -/
@[simp]
theorem homotopyEquivLoopSpace_apply (w : JamesReducedProduct X x₀) :
    homotopyEquivLoopSpace u hu h w = (jamesMap u hu w).toPath := by
  rw [homotopyEquivLoopSpace, ContinuousMap.HomotopyEquiv.trans_apply, coe_jamesHomotopyEquiv,
    MooreLoopSpace.homotopyEquivPath_apply]

end HomotopyEquiv

section CWComplex

open scoped ContinuousMap

variable [T2Space X] [Topology.CWComplex (univ : Set X)] [ConnectedSpace X] (u : C(X, ℝ≥0))
  (hu : ∀ x, u x = 0 ↔ x = x₀)

omit [PathConnectedSpace X] in
/-- **The James equivalence for CW complexes**: for a connected Hausdorff CW complex `X` with any
basepoint, the James map is a homotopy equivalence from the James reduced product `J X` to the Moore
loop space of `ΣX`. -/
noncomputable def jamesHomotopyEquivOfCWComplex :
    JamesReducedProduct X x₀ ≃ₕ
      MooreLoopSpace (ReducedSuspension X x₀) ReducedSuspension.basepoint :=
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  jamesHomotopyEquiv u hu (hasHomotopyExtensionProperty_singleton_of_cwComplex x₀)

omit [PathConnectedSpace X] in
/-- The James equivalence of a CW complex is the James map. -/
@[simp]
theorem jamesHomotopyEquivOfCWComplex_toFun :
    (jamesHomotopyEquivOfCWComplex u hu).toFun = (jamesMap u hu).toContinuousMap :=
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  jamesHomotopyEquiv_toFun u hu (hasHomotopyExtensionProperty_singleton_of_cwComplex x₀)

end CWComplex

end TauCeti.JamesReducedProduct
