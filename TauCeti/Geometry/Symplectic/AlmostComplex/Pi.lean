/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Topology.Algebra.Module.Equiv.Pi

/-!
# Almost complex structures on products of families

For a family of real vector spaces `V i` with almost complex structures `J i`, the product
`∀ i, V i` carries the almost complex structure acting coordinatewise,
`(v i)ᵢ ↦ (J i (v i))ᵢ` (`TauCeti.AlmostComplexStructure.pi`). It is the family version of the
direct sum `TauCeti.AlmostComplexStructure.prod` of two structures. A coordinatewise map
`LinearMap.piMap F` of maps `F i` intertwining `J i` and `J' i` intertwines the product structures
(`TauCeti.AlmostComplexStructure.isComplexLinearMap_piMap`). This is how a direct sum of
complex-linear operators, such as the Cauchy–Riemann operators on the powers of a holomorphic line
bundle, is seen to be complex linear.

Splitting off the first coordinate of a family indexed by `Fin (n + 1)` (`Fin.consEquivL`)
carries the product structure to the direct sum of the first structure and the product structure
of the others (`TauCeti.AlmostComplexStructure.consEquivL_symm_pi_apply`), and reindexing the
family along an equivalence (`ContinuousLinearEquiv.piCongrLeft`) carries it to the product
structure of the reindexed family (`TauCeti.AlmostComplexStructure.piCongrLeft_symm_pi_apply`).
These let statements about finite families be proved by induction from the binary case.

## Main definitions

* `TauCeti.AlmostComplexStructure.pi`: the coordinatewise almost complex structure on a product.

## Main results

* `TauCeti.AlmostComplexStructure.isComplexLinearMap_piMap`: coordinatewise maps of
  complex-linear maps are complex linear.
* `TauCeti.AlmostComplexStructure.consEquivL_symm_pi_apply`,
  `TauCeti.AlmostComplexStructure.piCongrLeft_symm_pi_apply`: splitting off the first coordinate
  and reindexing intertwine the product structures.
-/

public section

namespace TauCeti

namespace AlmostComplexStructure

variable {ι : Type*} {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]

/-- The almost complex structure on the product `∀ i, V i` of a family of real vector spaces with
almost complex structures `J i`, acting coordinatewise by `(v i)ᵢ ↦ (J i (v i))ᵢ`. -/
def pi (J : ∀ i, AlmostComplexStructure (V i)) :
    AlmostComplexStructure (∀ i, V i) where
  toLinearMap := LinearMap.piMap fun i ↦ (J i).toLinearMap
  square_neg := by
    ext v i
    exact (J i).apply_apply (v i)

@[simp]
lemma pi_toLinearMap (J : ∀ i, AlmostComplexStructure (V i)) :
    (pi J).toLinearMap = LinearMap.piMap fun i ↦ (J i).toLinearMap :=
  (rfl)

lemma pi_apply (J : ∀ i, AlmostComplexStructure (V i)) (v : ∀ i, V i) (i : ι) :
    pi J v i = J i (v i) :=
  (rfl)

/-- The product structure acts on a vector supported in one coordinate `i` by `J i`. -/
lemma pi_single [DecidableEq ι] (J : ∀ i, AlmostComplexStructure (V i)) (i : ι) (v : V i) :
    pi J (Pi.single i v) = Pi.single i (J i v) :=
  funext fun j ↦ Pi.apply_single (fun j ↦ J j) (fun _ ↦ map_zero _) i v j

/-- **Coordinatewise maps of complex-linear maps are complex linear.** If every `F i` intertwines
`J i` and `J' i`, then `LinearMap.piMap F` intertwines the product structures `pi J` and
`pi J'`. -/
lemma isComplexLinearMap_piMap {J : ∀ i, AlmostComplexStructure (V i)}
    {J' : ∀ i, AlmostComplexStructure (W i)} {F : ∀ i, V i →ₗ[ℝ] W i}
    (hF : ∀ i, IsComplexLinearMap (J i) (J' i) (F i)) :
    IsComplexLinearMap (pi J) (pi J') (LinearMap.piMap F) := by
  rw [isComplexLinearMap_iff_apply]
  intro v
  funext i
  exact (isComplexLinearMap_iff_apply _ _ _).1 (hF i) (v i)

/-- **Splitting off the first coordinate intertwines the structures.** `Fin.consEquivL` carries
the product structure `pi J` on a family indexed by `Fin (n + 1)` to the direct sum of `J 0` and
the product structure of the remaining `J i.succ`. -/
lemma consEquivL_symm_pi_apply {n : ℕ} {V : Fin (n + 1) → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] [∀ i, TopologicalSpace (V i)] (J : ∀ i, AlmostComplexStructure (V i))
    (x : ∀ i, V i) :
    (Fin.consEquivL ℝ V).symm (pi J x) =
      (J 0).prod (pi fun i : Fin n ↦ J i.succ) ((Fin.consEquivL ℝ V).symm x) := by
  ext i
  · simp
  · simp [Fin.tail]

/-- **Reindexing intertwines the structures.** Reindexing a family along `e : ι' ≃ ι`
(`ContinuousLinearEquiv.piCongrLeft`) carries the product structure `pi J` to the product
structure of the reindexed family `J (e i')`. -/
lemma piCongrLeft_symm_pi_apply {ι' : Type*} [∀ i, TopologicalSpace (V i)] (e : ι' ≃ ι)
    (J : ∀ i, AlmostComplexStructure (V i)) (x : ∀ i, V i) :
    (ContinuousLinearEquiv.piCongrLeft ℝ V e).symm (pi J x) =
      pi (fun i' ↦ J (e i')) ((ContinuousLinearEquiv.piCongrLeft ℝ V e).symm x) := by
  ext i'
  simp

end AlmostComplexStructure

end TauCeti
