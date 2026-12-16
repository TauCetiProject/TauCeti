/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.Topology.Algebra.Group.Units

import Mathlib.Topology.Instances.Sign
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.NumberTheory.NumberField.SignApproximation

/-!
# The identity component of the idele group

Let `K` be a number field. This file describes the identity component of the idele group `𝕀_K`
through the components of an idele at the real places.

* Every idele concentrated at a complex place, and every idele concentrated at a real place with
  positive component, lies in the identity component: these ideles form connected sets through
  `1`.
* Conversely, the component at a real place is continuous and never zero on `𝕀_K`, so it is
  positive on the identity component. On the ideles with trivial finite part, membership in the
  identity component is therefore exactly positivity at the real places.
* Dividing an idele by an element of `Kˣ` with the same signs at the real places, which weak
  approximation provides, makes its real components positive. So every idele is a principal
  idele, times an element of the identity component with trivial finite part, times an idele with
  trivial infinite components.

The last decomposition is how statements about the idele class group `C_K` are read on the finite
ideles: the identity component and the principal ideles are invisible to every continuous map from
`C_K` to a totally disconnected group, such as a Galois group.

## Main results

* `TauCeti.GlobalNumberFields.ofCompletion_mem_connectedComponentOfOne`: every idele concentrated
  at a complex place and every positive idele concentrated at a real place lies in the identity
  component of the idele group.
* `extensionEmbeddingOfIsReal_ideleInfiniteCoord_pos_of_mem_connectedComponentOfOne`:
  an element of the identity component of the idele group is positive at every real place.
* `TauCeti.GlobalNumberFields.mem_connectedComponentOfOne_iff_of_toFiniteIdele_eq_one`: an idele
  with trivial finite part lies in the identity component exactly when it is positive at every
  real place.
* `IdeleGroup.exists_mem_connectedComponentOfOne_and_unitEmbedding_mul_mul_ofFiniteIdele_eq`:
  every idele is a principal idele, times an element of the identity component with trivial finite
  part, times an idele with trivial infinite components.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter IX.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

namespace TauCeti.GlobalNumberFields

/-- **The archimedean identity component of the idele group**: every idele concentrated at a
complex place, and every positive idele concentrated at a real place, lies in the identity
component of the idele group. -/
theorem ofCompletion_mem_connectedComponentOfOne (w : InfinitePlace K) (u : w.Completionˣ)
    (hu : ∀ hw : w.IsReal, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw u) :
    IdeleGroup.ofCompletion R K w u ∈ Subgroup.connectedComponentOfOne (IdeleGroup R K) := by
  -- These ideles form the image of a preconnected set of units through `1`: the whole unit
  -- group at a complex place and the positive half-line at a real place.
  have hP : IsPreconnected {u : w.Completionˣ |
      ∀ hw : w.IsReal, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw u} := by
    rcases w.isReal_or_isComplex with hw | hw
    · convert InfinitePlace.Completion.isPreconnected_setOf_extensionEmbeddingOfIsReal_pos hw
        using 1
      ext v
      exact ⟨fun h ↦ h hw, fun h _ ↦ h⟩
    · have := InfinitePlace.Completion.connectedSpace_units_of_isComplex hw
      convert isPreconnected_univ (α := w.Completionˣ) using 1
      ext v
      simpa using fun hw' ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr hw hw').elim
  have himg := hP.image _ (IdeleGroup.continuous_ofCompletion R K w).continuousOn
  exact himg.subset_connectedComponent ⟨1, fun _ ↦ by simp, map_one _⟩ ⟨u, hu, rfl⟩

/-- **The identity component of the idele group is positive at the real places**: at a real place
`w`, the component of an element of the identity component of `𝕀_K` is a positive real number.
The real component is continuous and never zero on the ideles, so it has the sign it has at `1`
on the connected identity component. -/
theorem extensionEmbeddingOfIsReal_ideleInfiniteCoord_pos_of_mem_connectedComponentOfOne
    {x : IdeleGroup R K} (hx : x ∈ Subgroup.connectedComponentOfOne (IdeleGroup R K))
    {w : InfinitePlace K} (hw : w.IsReal) :
    0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord x) := by
  have h := isPreconnected_connectedComponent.sign_eq_of_continuousOn
    (f := fun y : IdeleGroup R K ↦
      Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord y))
    ((Completion.isometry_extensionEmbeddingOfIsReal hw).continuous.comp
      (Units.continuous_val.comp (continuous_ideleInfiniteCoord w))).continuousOn
    (fun y _ ↦ (map_ne_zero _).mpr (w.ideleInfiniteCoord y).ne_zero) hx mem_connectedComponent
  simpa [sign_eq_one_iff] using h

variable [NumberField K]

/-- **The identity component of the idele group on ideles with trivial finite part**: an idele
with trivial finite part lies in the identity component of `𝕀_K` exactly when its components at
the real places are positive. -/
theorem mem_connectedComponentOfOne_iff_of_toFiniteIdele_eq_one {x : IdeleGroup R K}
    (hf : IdeleGroup.toFiniteIdele R K x = 1) :
    x ∈ Subgroup.connectedComponentOfOne (IdeleGroup R K) ↔
      ∀ (w : InfinitePlace K) (hw : w.IsReal),
        0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord x) := by
  refine ⟨fun hx w hw ↦
    extensionEmbeddingOfIsReal_ideleInfiniteCoord_pos_of_mem_connectedComponentOfOne hx hw,
    fun hpos ↦ ?_⟩
  -- With trivial finite part, `x` is the product of its archimedean components.
  rw [← IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x, hf, map_one, mul_one]
  exact Subgroup.prod_mem _ fun w _ ↦ ofCompletion_mem_connectedComponentOfOne w _ (hpos w)

end TauCeti.GlobalNumberFields

namespace NumberField.IdeleGroup

open TauCeti.GlobalNumberFields

variable [NumberField K]

/-- **Every idele is principal times identity component times finite**: every idele `y` of a
number field `K` is `z · d · a` with `z ∈ Kˣ`, `d` in the identity component of `𝕀_K` with trivial
finite part, and `a` an idele with trivial infinite components. The element `z` has the signs of
`y` at the real places (`NumberField.exists_ne_zero_forall_isReal_pos`). -/
theorem exists_mem_connectedComponentOfOne_and_unitEmbedding_mul_mul_ofFiniteIdele_eq
    (y : IdeleGroup R K) :
    ∃ (z : Kˣ) (d : IdeleGroup R K) (a : (FiniteAdeleRing R K)ˣ),
      d ∈ Subgroup.connectedComponentOfOne (IdeleGroup R K) ∧ toFiniteIdele R K d = 1 ∧
        unitEmbedding R K z * d * ofFiniteIdele R K a = y := by
  obtain ⟨z, hz0, hz⟩ := exists_ne_zero_forall_isReal_pos (K := K)
    (fun w ↦ Completion.extensionEmbeddingOfIsReal w.property (w.val.ideleInfiniteCoord y))
    fun w ↦ (map_ne_zero _).mpr (w.val.ideleInfiniteCoord y).ne_zero
  set x := (unitEmbedding R K (Units.mk0 z hz0))⁻¹ * y
  set a := toFiniteIdele R K x
  have hf : toFiniteIdele R K (x * (ofFiniteIdele R K a)⁻¹) = 1 := by
    rw [map_mul, map_inv, toFiniteIdele_ofFiniteIdele, mul_inv_cancel]
  refine ⟨Units.mk0 z hz0, x * (ofFiniteIdele R K a)⁻¹, a,
    (mem_connectedComponentOfOne_iff_of_toFiniteIdele_eq_one hf).mpr fun w hw ↦ ?_, hf, by
      simp only [x, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]⟩
  -- At a real place the component is `y_w / z`, and `z` has the sign of `y_w`.
  simpa [x, div_eq_inv_mul] using div_pos_iff.mpr (mul_pos_iff.mp (hz ⟨w, hw⟩))

end NumberField.IdeleGroup
