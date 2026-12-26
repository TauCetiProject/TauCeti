/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.BottSamelson
import TauCeti.AlgebraicTopology.JamesReducedProduct.AbelianSpace
import TauCeti.AlgebraicTopology.JamesReducedProduct.LetterMultiplication
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.Constructions.UnreducedSuspension.Reduced
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup

/-!
# The James theorem

Let `X` be a path-connected space whose basepoint `x₀` has the homotopy extension property and is
the zero set of a continuous function `u : X → ℝ≥0`. Then the James map
`J X → Ωᴹ(ΣX)` from the James reduced product to the Moore loop space of the reduced suspension
(`TauCeti.JamesReducedProduct.jamesMap`) is a weak homotopy equivalence
(`TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap`). This applies to every connected
Hausdorff CW complex, with any basepoint
(`TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap_of_cwComplex`).

Both sides are abelian spaces, so it is enough to compare integral homology
(`TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap_iff`). Let `j` be the James map and
let `μ` be the map sending a point to its Moore meridian, so that `j (w * x) = j w * μ x`. The two
sides have the same description in terms of lower degrees.

* On `Ωᴹ(ΣX)`, the Bott–Samelson theorem says that `(γ, x) ↦ γ * μ x` induces a bijection from the
  classes of `Hₙ₊₁(Ωᴹ(ΣX) × X)` which vanish on the first factor to `Hₙ₊₁(Ωᴹ(ΣX))`
  (`TauCeti.ReducedSuspension.bijective_singularHomologyMap_fst_prod_mul_meridian`).
* On `J X`, multiplication by a letter maps the classes of `Hₙ₊₁(J X × X)` which vanish on the
  first factor onto `Hₙ₊₁(J X)` (`TauCeti.JamesReducedProduct.map_mulLetter_ker_fst_eq_top`).
* Since `X` is path-connected, `j × id_X` is bijective between these two kernels in degree `n + 1`
  as soon as `j` induces isomorphisms in degrees at most `n`
  (`ContinuousMap.bijOn_ker_singularHomologyMap_prodMap_id`).

So `j` is an isomorphism on homology by induction on the degree. The induction does not use the
homology of `J X` as an algebra. It is carried out with coefficients in a principal ideal domain;
for other coefficients the homology isomorphism follows from the theorem by
`ContinuousMap.IsWeakHomotopyEquivalence.isIso_singularHomologyMap`.

## Main results

* `TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap`: **the James theorem**.
* `TauCeti.JamesReducedProduct.isWeakHomotopyEquivalence_jamesMap_of_cwComplex`: the James theorem
  for connected CW complexes.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* R. Bott and H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.J.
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

/-- The James map induces an isomorphism on zeroth homology: both spaces are path-connected. -/
private theorem bijective_singularHomologyMap_jamesMap_zero [PathConnectedSpace X] (k : Type u)
    [Ring k] (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀)
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X)) :
    Function.Bijective (ContinuousMap.singularHomologyMap k 0 (jamesMap u hu).toContinuousMap) := by
  cases subsingleton_or_nontrivial k with
  | inl _ =>
    have (Y : TopCat.{u}) : Subsingleton (((singularChains k).obj Y).homology 0) :=
      Module.subsingleton k _
    exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | inr _ =>
  have := ReducedSuspension.simplyConnectedSpace h hx₀
  have hJ := (pathConnectedSpace_iff_isIso_singularHomology₀ε k
    (X := .of (JamesReducedProduct X x₀))).1 (inferInstanceAs (PathConnectedSpace _))
  have hΩ := (pathConnectedSpace_iff_isIso_singularHomology₀ε k (X := .of (MooreLoopSpace
    (ReducedSuspension X x₀) ReducedSuspension.basepoint))).1
      (inferInstanceAs (PathConnectedSpace (MooreLoopSpace _ _)))
  have key := singularHomologyMap_singularHomology₀ε (ModuleCat.of k k)
    (TopCat.ofHom (jamesMap u hu).toContinuousMap)
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (@IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hΩ hJ key)

variable [PathConnectedSpace X]

open ContinuousMap in
/-- The James map is a homology isomorphism with coefficients in a principal ideal domain, by
induction on the degree. -/
private theorem bijective_singularHomologyMap_jamesMap (k : Type u) [CommRing k] [IsDomain k]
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
  | zero => exact bijective_singularHomologyMap_jamesMap_zero k u hu h hx₀
  | succ n =>
    have hΩ := ReducedSuspension.bijective_singularHomologyMap_fst_prod_mul_meridian h hx₀
      (ReducedSuspension.mooreMeridian u fun x ↦ (hu x).1)
      (ReducedSuspension.toPath_mooreMeridian u _) k n
    have hκ : Function.Bijective (singularHomologyMap k (n + 1) κ) := 
      (ConcreteCategory.isIso_iff_bijective _).1
        (isIso_singularHomologyFunctor_map_generatedByCounit (ModuleCat.of k k) _ (.of _) (n + 1))
    have hj := bijOn_ker_singularHomologyMap_prodMap_id k (X := X) (n := n) j fun p hp ↦
      ih p (by omega)
    have hmul := singularHomologyMap_jamesMap_mulLetter k u hu (n + 1)
    constructor
    · -- Write a class in the kernel as a product `μ_* d`. The image of `d` on `Ωᴹ(ΣX) × X` vanishes
      -- by the Bott–Samelson theorem, so `d` vanishes.
      refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
      obtain ⟨d, hd, rfl⟩ := (map_mulLetter_ker_fst_eq_top k hx₀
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
  have : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    .of_surjective ULift.ringEquiv.symm (ULift.ringEquiv (R := ℤ)).symm.surjective
  (isWeakHomotopyEquivalence_jamesMap_iff (k := ULift.{u} ℤ) ULift.ringEquiv u hu).2 fun m ↦
    (ConcreteCategory.isIso_iff_bijective _).2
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

end TauCeti.JamesReducedProduct
