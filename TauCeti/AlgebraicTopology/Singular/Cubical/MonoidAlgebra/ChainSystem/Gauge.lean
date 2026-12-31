/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Gauge
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.RepresentingChainSystem

/-!
# Gauge transformations of twisting chain systems

Let `S` be a twisting chain system on spaces `M x y` with composition maps `ι`
(`TauCeti.TwistingChainSystem`), with coefficients in a commutative ring `R`, and let
`u : P → Rˣ` be units attached to the generators. Rescaling the chain of every pair by
`(u x)⁻¹ * u y` gives again a twisting chain system (`TauCeti.TwistingChainSystem.gauge`): in the
twisting sum of `(x, y)` the coefficients of the two factors through `z` multiply to
`(u x)⁻¹ * u z * (u z)⁻¹ * u y = (u x)⁻¹ * u y`.

A chain system representing classes `μ x y` is carried to one representing the rescaled classes
`((u x)⁻¹ * u y) • μ x y` (`TauCeti.TwistingChainSystem.IsRepresenting.gauge`). For signs
`ε : P → ℤˣ` this is the intended effect of a change of orientations: if the orientation of each
space `M x y` is multiplied by `ε x * ε y`, as is expected when the orientation of the unstable
manifold of each critical point `x` of a Morse function is multiplied by `ε x`, then the relative
fundamental classes are multiplied by `ε x * ε y`. That geometric input is not formalized here.
What is proved concerns represented classes only: if two chain systems extend to cell chain systems
representing fundamental classes of compact cells with collared boundaries and connected manifold
interiors of the expected dimensions, along face maps injective on the interiors of the faces,
which miss one another and the images of the boundaries of the products, then the classes they
represent differ by such a gauge on the pairs with `0 ≤ ind y < ind x`
(`TauCeti.CellChainSystem.IsRepresenting.exists_units_smul_eq`, which lists the hypotheses).
The orientation relation (5.11) of Barraud, Damian, Humilière and Oancea, which compares the
boundary orientation of a face `M x z × M z y` with its product orientation through the sign
`(-1) ^ (ind x - ind z)`, is compatible with such a change, since the factor `ε z` appears twice.

Pushed forward along multiplicative evaluation maps, the gauge transformation of a chain system is
the gauge transformation of its twisting cocycle by the images of the units in the chain algebra
(`TauCeti.TwistingChainSystem.twistingCocycle_gauge`), so the twisted complexes of the two
cocycles are isomorphic by `α ⊗ x ↦ u x • α ⊗ x`
(`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfUnits`).

## Main definitions

* `TauCeti.TwistingChainSystem.gauge`: the chain system with chains `((u x)⁻¹ * u y) • s x y`.

## Main results

* `TauCeti.TwistingChainSystem.gauge_one`, `TauCeti.TwistingChainSystem.gauge_gauge`: the gauge
  action of the group of families of units.
* `TauCeti.TwistingChainSystem.twistingCocycle_gauge`: the twisting cocycle of a gauge
  transformation is the gauge transformation of the twisting cocycle.
* `TauCeti.TwistingChainSystem.IsRepresenting.gauge`: a gauge transformation represents the
  rescaled classes `((u x)⁻¹ * u y) • μ x y`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2, the orientations of the
  trajectory spaces and relation (5.11).
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {R : Type*}
  [CommRing R]

namespace TwistingChainSystem

/-- **The gauge transformation of a twisting chain system** by units `u x` attached to the
generators: the chain of the pair `(x, y)` is multiplied by `(u x)⁻¹ * u y`. -/
def gauge (S : TwistingChainSystem ind ι R) (u : P → Rˣ) : TwistingChainSystem ind ι R where
  chain x y := (((u x)⁻¹ : Rˣ) * u y : R) • S.chain x y
  mem_graded x y := Submodule.smul_mem _ _ (S.mem_graded x y)
  twisting x y := by
    rw [map_smul, S.twisting, twistingChainSum_def, twistingChainSum_def]
    refine (map_sum (LinearMap.lsmul R (normalizedCubicalChainAlgebra (M x y) R) _) _ _).trans
      (Finset.sum_congr rfl fun z _ ↦ ?_)
    -- The coefficients `(u x)⁻¹ * u z` and `(u z)⁻¹ * u y` of the two factors multiply to that of
    -- `(x, y)`.
    have hc : (((u x)⁻¹ : Rˣ) * u y : R) = (((u x)⁻¹ : Rˣ) * u z) * (((u z)⁻¹ : Rˣ) * u y) := by
      simp only [_root_.mul_assoc, Units.mul_inv_cancel_left]
    rw [LinearMap.lsmul_apply, map_smul, LinearMap.map_smul₂, hc, Units.smul_def, Units.smul_def]
    module

/-- The chains of the gauge transformation by `u` are the chains of `S` multiplied by
`(u x)⁻¹ * u y`. -/
@[simp]
theorem gauge_chain (S : TwistingChainSystem ind ι R) (u : P → Rˣ) (x y : P) :
    (S.gauge u).chain x y = (((u x)⁻¹ : Rˣ) * u y : R) • S.chain x y :=
  (rfl)

/-- The gauge transformation by the units `1` is the identity. -/
@[simp]
theorem gauge_one (S : TwistingChainSystem ind ι R) : S.gauge 1 = S :=
  ext fun x y ↦ by
    rw [gauge_chain]
    simp only [Pi.one_apply, inv_one, Units.val_one, _root_.one_mul]
    exact one_smul R (S.chain x y)

/-- **Gauge transformations compose**: the gauge transformation by `u` followed by that by `v` is
the gauge transformation by the pointwise products `u x * v x`. -/
theorem gauge_gauge (S : TwistingChainSystem ind ι R) (u v : P → Rˣ) :
    (S.gauge u).gauge v = S.gauge (u * v) :=
  ext fun x y ↦ by
    simp only [gauge_chain, Pi.mul_apply, mul_inv_rev, Units.val_mul]
    module

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] {q : ∀ x y, C(M x y, G)}

/-- **The twisting cocycle of a gauge transformation** by units `u x` of the ground ring is the
gauge transformation of the twisting cocycle by the images of `u x` in the chain algebra
`C^□_*(G; R)`. -/
theorem twistingCocycle_gauge (S : TwistingChainSystem ind ι R) (u : P → Rˣ)
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v) :
    (S.gauge u).twistingCocycle q hq =
      (S.twistingCocycle q hq).gauge (cubicalChain_isDGAlgebra G R)
        (fun x ↦ Units.map (algebraMap R (normalizedCubicalChainAlgebra G R)).toMonoidHom (u x))
        (fun x ↦ (u x).val_map_algebraMap_mem_graded (A := normalizedCubicalChainAlgebra G R) _)
        (fun x ↦ (cubicalChain_isDGAlgebra G R).map_val_unitsMap_algebraMap (u x)) :=
  TwistingCocycle.ext fun x y ↦ by
    rw [TwistingCocycle.gauge_m, twistingCocycle_m, twistingCocycle_m, gauge_chain, map_smul]
    -- The scalar action of `R` is multiplication by the central image of `R`. `Algebra.smul_def`
    -- is restated for the module scalar action of the direct sum, which `rw` does not identify
    -- with the scalar action of its algebra structure.
    have hs (c : R) (a : normalizedCubicalChainAlgebra G R) : c • a = algebraMap R _ c * a :=
      Algebra.smul_def c a
    rw [hs]
    simp [Algebra.right_comm]

end TwistingChainSystem

/-! ### Representing chain systems -/

section Representing

universe u

variable {M : P → P → TopCat.{u}} {ι : ∀ x y z, C(M x y × M y z, M x z)} {k : Type u}
  [CommRing k] {A : ∀ x y, Set (M x y)}

/-- **A gauge transformation of a representing chain system represents the rescaled classes**: if
`S` represents the classes `μ x y`, then its gauge transformation by `u` represents the classes
`((u x)⁻¹ * u y) • μ x y`. -/
theorem TwistingChainSystem.IsRepresenting.gauge {S : TwistingChainSystem ind ι k}
    {μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
      (ind x - ind y - 1).toNat} (hS : S.IsRepresenting A μ) (u : P → kˣ) :
    (S.gauge u).IsRepresenting A fun x y ↦ (((u x)⁻¹ : kˣ) * u y : k) • μ x y :=
  (isRepresenting_iff _ _).2 fun x y hxy ↦ ((isRepresenting_iff _ _).1 hS x y hxy).smul _

end Representing

end TauCeti
