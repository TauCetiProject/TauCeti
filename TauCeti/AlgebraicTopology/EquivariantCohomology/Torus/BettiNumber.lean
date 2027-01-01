/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EquivariantCohomology.Torus.Borel
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Associated.Map
import TauCeti.AlgebraicTopology.Cohomology.TorusBorel.BettiNumber
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.BettiNumber.Prod

/-!
# The Betti numbers of the Borel construction of a torus space

Let the torus `T = (S¹)^ι` act continuously on a space `A`, and let `k` be a field. The classifying
space `BT` has finite-dimensional homology over `k`, with the Betti numbers of `(CPⁿ)^ι` in degrees
at most `2n`. If the homology of `A` is finite-dimensional in degrees up to `m`, then so is that of
the Borel construction `ET ×_T A`. If moreover `A` is equivariantly formal, that is, restriction
`H_T^*(A; k) → H^*(A; k)` to a fibre is surjective, then by the Leray–Hirsch theorem the Betti
numbers of `ET ×_T A` are those of `BT × A`, namely
`dim H_T^m(A; k) = ∑_{i + q = m} bᵢ(BT; k) b_q(A; k)` by the Künneth formula
(`TauCeti.bettiNumber_prod`). All of this is proved at a finite stage of the Borel construction,
whose base `(CPⁿ)^ι` is compact.

## Main results

All are in the namespace `TauCeti.EquivariantCohomology`.

* `finite_singularHomology_milnorClassifyingSpace_torus`: `BT` has finite-dimensional homology.
* `bettiNumber_milnorClassifyingSpace_torus_eq`: the Betti numbers of `BT` in degrees at most `2n`
  are those of `(CPⁿ)^ι`.
* `finite_singularHomology_borelConstruction`: finite-dimensionality of the homology of
  `ET ×_T A`.
* `bettiNumber_borelConstruction_eq_sum`: the Betti numbers of the Borel construction of an
  equivariantly formal torus space.
* `bettiNumber_borelConstruction_eq_sum_of_bettiNumber_eq_sum`: if the Betti numbers of an
  equivariantly formal `A` are shifted sums of those of some spaces `S j`, then so are those of
  `ET ×_T A`, with `BT × S j` in place of `S j`.

## References

* A. Borel et al., *Seminar on transformation groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Metric Module
open TauCeti.AssociatedBundle TauCeti.ComplexProjectiveSpace

universe u

namespace TauCeti.EquivariantCohomology

section ClassifyingSpace

variable (ι : Type u) [Finite ι] (k : Type u) [Field k]

/-- The classifying space `BT` of the torus `T = (S¹)^ι` has finite-dimensional homology over every
field `k`, in every degree `d`: it agrees with that of the compact stage `(CPᵈ)^ι`. -/
theorem finite_singularHomology_milnorClassifyingSpace_torus (d : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) d).obj (ModuleCat.of k k)).obj
      (TopCat.of (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)))) :=
  finite_singularHomology_of_isIso _ d ((isNConnected_torusModelClassifyingMap ι d
    ).isIso_singularCohomologyMap k k (ModuleCat.of k k) (by omega))
    (finite_singularHomology_of_finiteCWType (ι → ComplexProjectiveSpace d) (ModuleCat.of k k) d)

/-- In degrees `d ≤ 2n`, the Betti numbers over a field `k` of the classifying space `BT` of the
torus `T = (S¹)^ι` are those of the finite stage `(CPⁿ)^ι`. -/
theorem bettiNumber_milnorClassifyingSpace_torus_eq {n d : ℕ} (hd : d ≤ 2 * n) :
    bettiNumber k (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)) d =
      bettiNumber k (ι → ComplexProjectiveSpace n) d :=
  bettiNumber_eq_of_isIso _ d ((isNConnected_torusModelClassifyingMap ι n
    ).isIso_singularCohomologyMap k k (ModuleCat.of k k) (by omega))

end ClassifyingSpace

variable {ι : Type u} [Finite ι]
  {A : Type u} [TopologicalSpace A] [MulAction (ι → sphere (0 : ℂ) 1) A]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) A]
  {k : Type u} [Field k] {m : ℕ}
  (hA : ∀ d ≤ m, Module.Finite k
    (((singularHomologyFunctor (ModuleCat.{u} k) d).obj (ModuleCat.of k k)).obj (TopCat.of A)))
  (p : TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)))

include hA

/-- **The Betti numbers of the Borel construction of an equivariantly formal torus space.** Let `A`
be a torus space whose homology over the field `k` is finite-dimensional in degrees up to `m`, and
suppose that restriction `H_T^d(A; k) → Hᵈ(A; k)` to a fibre is surjective for `d ≤ m`. Then
`dim H_T^m(A; k) = ∑_{i + q = m} bᵢ(BT) b_q(A)`. -/
theorem bettiNumber_borelConstruction_eq_sum
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k)
      (TopCat.ofHom (fiberInclusion (ι → sphere (0 : ℂ) 1) A p)) d)) :
    bettiNumber k (BorelConstruction (ι → sphere (0 : ℂ) 1) A) m =
      ∑ x ∈ Finset.antidiagonal m,
        bettiNumber k (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)) x.1 *
          bettiNumber k A x.2 := by
  -- Compare with the stage `n = m`, whose base is compact.
  obtain ⟨x⟩ : Nonempty (ι → sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :=
    ⟨fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine Eq.trans ?_ (Finset.sum_congr rfl fun y hy ↦ congrArg (· * bettiNumber k A y.2)
    (bettiNumber_milnorClassifyingSpace_torus_eq ι k (n := m)
      (by have := Finset.mem_antidiagonal.1 hy; omega)).symm)
  rw [bettiNumber_eq_of_isIso _ m (isIso_singularCohomologyMap_torusBorelToMilnor ι A k k
    (ModuleCat.of k k) (n := m) (by omega))]
  refine AssociatedBundle.bettiNumber_totalSpace_eq_sum_of_surjective hA
    ((MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι m)).symm x)
    (fun d _ ↦ finite_singularHomology_of_finiteCWType _ (ModuleCat.of k k) d) fun d hd ↦ ?_
  rw [← torusBorelFiberInclusion_eq_fiberInclusion]
  exact (surjective_singularCohomologyMap_fiberInclusion_iff (by omega) p x).1 (h d hd)

/-- The Borel construction of a torus space whose homology over the field `k` is finite-dimensional
in degrees up to `m` has finite-dimensional homology in degree `m`. -/
theorem finite_singularHomology_borelConstruction :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (ModuleCat.of k k)).obj
      (TopCat.of (BorelConstruction (ι → sphere (0 : ℂ) 1) A))) :=
  finite_singularHomology_of_isIso _ m (isIso_singularCohomologyMap_torusBorelToMilnor ι A k k
    (ModuleCat.of k k) (n := m) (m := m) (by omega))
    (finite_singularHomology_torusBorel (ι := ι) k m hA)

/-- **The Betti numbers of the Borel construction of an equivariantly formal torus space, by
pieces.** Let `A` be a torus space whose homology over the field `k` is finite-dimensional in
degrees up to `m`, and suppose that restriction `H_T^d(A; k) → Hᵈ(A; k)` to a fibre is surjective
for `d ≤ m`. If `b_q(A) = ∑_{j ∈ s, r j ≤ q} b_{q - r j}(S j)` for `q ≤ m`, where each `S j` has
finite-dimensional homology in degrees up to `m - r j`, then
`dim H_T^m(A; k) = ∑_{j ∈ s, r j ≤ m} b_{m - r j}(BT × S j)`. -/
theorem bettiNumber_borelConstruction_eq_sum_of_bettiNumber_eq_sum
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k)
      (TopCat.ofHom (fiberInclusion (ι → sphere (0 : ℂ) 1) A p)) d))
    {α : Type*} (s : Finset α) (S : α → Type u) [∀ j, TopologicalSpace (S j)] (r : α → ℕ)
    (hS : ∀ j ∈ s, ∀ d ≤ m - r j, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) d).obj (ModuleCat.of k k)).obj
        (TopCat.of (S j))))
    (hs : ∀ q ≤ m, bettiNumber k A q = ∑ j ∈ s with r j ≤ q, bettiNumber k (S j) (q - r j)) :
    bettiNumber k (BorelConstruction (ι → sphere (0 : ℂ) 1) A) m =
      ∑ j ∈ s with r j ≤ m,
        bettiNumber k (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1) × S j) (m - r j) := by
  rw [bettiNumber_borelConstruction_eq_sum hA p h, Finset.sum_congr rfl fun x hx ↦
    congrArg (_ * ·) (hs x.2 (Finset.HasAntidiagonal.antidiagonal.snd_le hx)),
    Finset.Nat.sum_antidiagonal_mul_sum_filter s r _ fun j ↦ bettiNumber k (S j)]
  exact Finset.sum_congr rfl fun j hj ↦ (bettiNumber_prod
    (fun d _ ↦ finite_singularHomology_milnorClassifyingSpace_torus ι k d)
    (hS j (Finset.mem_filter.1 hj).1)).symm

end TauCeti.EquivariantCohomology
