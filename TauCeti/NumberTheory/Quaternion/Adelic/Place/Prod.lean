/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Adelic.Place.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
public import TauCeti.Topology.Algebra.Quaternion.ModuleTopology

/-!
# The adelic units of a quaternion algebra as a product of a local group and its complement

Let `D = ℍ[F,a,b]` be a quaternion algebra over a number field `F`, and let `v` be a place of `F`,
finite or infinite. The group `D(𝔸)ˣ` of adelic units is the product, as a topological group, of the
group `D_vˣ` of local units and of the group of adelic units with trivial component at `v`. The
quaternion algebras have the module topologies over the adeles and over the completion at `v`.

This is the decomposition along which an irreducible unitary representation of `D(𝔸)ˣ` is split into
its local component at `v` and its component away from `v`.

## Main definitions

* `TauCeti.QuaternionAlgebra.unitsAwayFinitePlace`,
  `TauCeti.QuaternionAlgebra.unitsAwayInfinitePlace`: the adelic units with trivial component at a
  place.
* `TauCeti.QuaternionAlgebra.finitePlaceProdEquiv`,
  `TauCeti.QuaternionAlgebra.infinitePlaceProdEquiv`: the splitting at a place.

## References

* A. Weil, *Basic Number Theory*, 3rd ed., Springer (1974), Chapter IV.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped Quaternion NumberField.AdeleRing

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F] (a b : Fˣ)

/-- The adelic units of a quaternion algebra with trivial component at a finite place. -/
def unitsAwayFinitePlace (v : HeightOneSpectrum (𝓞 F)) :
    Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ :=
  (Units.map (evalFinitePlace a b v : _ →*
    ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)])).ker

variable {a b} in
/-- An adelic unit lies in the subgroup exactly if its component at `v` is `1`. -/
@[simp]
theorem mem_unitsAwayFinitePlace {v : HeightOneSpectrum (𝓞 F)}
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ} :
    x ∈ unitsAwayFinitePlace a b v ↔ Units.map (evalFinitePlace a b v : _ →*
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) x = 1 :=
  .rfl

/-- The adelic units with trivial component at `v` form a normal subgroup. -/
instance normal_unitsAwayFinitePlace (v : HeightOneSpectrum (𝓞 F)) :
    (unitsAwayFinitePlace a b v).Normal := by
  rw [unitsAwayFinitePlace]
  infer_instance

variable {a b} in
/-- An adelic unit with trivial component at `v` commutes with the local units at `v`. -/
theorem commute_unitsMap_finitePlaceEmbedding {v : HeightOneSpectrum (𝓞 F)}
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hx : x ∈ unitsAwayFinitePlace a b v)
    (d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Commute (Units.map (finitePlaceEmbedding a b v) d) x := by
  have h := mul_unitsMap_finitePlaceEmbedding_mul_inv v x d
  rw [mem_unitsAwayFinitePlace.1 hx, one_mul, inv_one, mul_one] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

/-- The adelic units of a quaternion algebra with trivial component at an infinite place. -/
def unitsAwayInfinitePlace (w : InfinitePlace F) :
    Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ :=
  (Units.map (evalInfinitePlace a b w : _ →*
    ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)])).ker

variable {a b} in
/-- An adelic unit lies in the subgroup exactly if its component at `w` is `1`. -/
@[simp]
theorem mem_unitsAwayInfinitePlace {w : InfinitePlace F}
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ} :
    x ∈ unitsAwayInfinitePlace a b w ↔ Units.map (evalInfinitePlace a b w : _ →*
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) x = 1 :=
  .rfl

/-- The adelic units with trivial component at `w` form a normal subgroup. -/
instance normal_unitsAwayInfinitePlace (w : InfinitePlace F) :
    (unitsAwayInfinitePlace a b w).Normal := by
  rw [unitsAwayInfinitePlace]
  infer_instance

variable {a b} in
/-- An adelic unit with trivial component at `w` commutes with the local units at `w`. -/
theorem commute_unitsMap_infinitePlaceEmbedding {w : InfinitePlace F}
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hx : x ∈ unitsAwayInfinitePlace a b w)
    (d : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Commute (Units.map (infinitePlaceEmbedding a b w) d) x := by
  have h := mul_unitsMap_infinitePlaceEmbedding_mul_inv w x d
  rw [mem_unitsAwayInfinitePlace.1 hx, one_mul, inv_one, mul_one] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

section Finite

variable (v : HeightOneSpectrum (𝓞 F))
  [TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
  [IsModuleTopology (v.adicCompletion F)
    ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]

omit [TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
  [IsModuleTopology (v.adicCompletion F)
    ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]] in
/-- The adelic units with trivial component at `v` form a closed subgroup. -/
instance isClosed_unitsAwayFinitePlace : IsClosed (unitsAwayFinitePlace a b v :
    Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) := by
  let : TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
    moduleTopology (v.adicCompletion F) _
  have : IsModuleTopology (v.adicCompletion F)
    ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] := ⟨rfl⟩
  have : T2Space ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
    _root_.QuaternionAlgebra.t2Space _ _ _
  rw [unitsAwayFinitePlace, MonoidHom.coe_ker]
  exact isClosed_singleton.preimage ((continuous_evalFinitePlace v).units_map _)

/-- **The splitting of the adelic units at a finite place `v`**, for a quaternion algebra `D`:
the group `D(𝔸)ˣ` is the product of the group of units with trivial component at `v` and of `D_vˣ`.
The isomorphism sends `(x, d)` to the product of `x` with the unit that is `d` at `v` and `1` at the
other places. -/
def finitePlaceProdEquiv :
    unitsAwayFinitePlace a b v ×
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ ≃ₜ*
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ :=
  (ContinuousMulEquiv.kerProdOfRightInverseOfCommute
    ⟨Units.map (evalFinitePlace a b v : _ →*
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]),
      (continuous_evalFinitePlace v).units_map _⟩
    ⟨Units.map (finitePlaceEmbedding a b v), (continuous_finitePlaceEmbedding v).units_map _⟩
    -- The coercions of the bundled maps are `Units.map` by definition.
    (by exact unitsMap_evalFinitePlace_finitePlaceEmbedding v)
    (fun x d ↦ commute_unitsMap_finitePlaceEmbedding x.property d)
    fun _ ↦ mem_unitsAwayFinitePlace).symm

variable {a b}

/-- The splitting multiplies an adelic unit with trivial component at `v` by a local unit. -/
@[simp]
theorem finitePlaceProdEquiv_apply
    (p : unitsAwayFinitePlace a b v ×
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    finitePlaceProdEquiv a b v p = p.1 * Units.map (finitePlaceEmbedding a b v) p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverseOfCommute_symm_apply ..

/-- The second component of the inverse splitting is the component at `v`. -/
@[simp]
theorem finitePlaceProdEquiv_symm_apply_snd
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    ((finitePlaceProdEquiv a b v).symm x).2 = Units.map (evalFinitePlace a b v : _ →* _) x :=
  ContinuousMulEquiv.kerProdOfRightInverseOfCommute_apply_snd ..

/-- The first component of the inverse splitting replaces the component at `v` by `1`. -/
@[simp]
theorem coe_finitePlaceProdEquiv_symm_apply_fst
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    (((finitePlaceProdEquiv a b v).symm x).1 :
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) =
      x * (Units.map (finitePlaceEmbedding a b v)
        (Units.map (evalFinitePlace a b v : _ →* _) x))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverseOfCommute_apply_fst ..

end Finite

section Infinite

variable (w : InfinitePlace F)
  [TopologicalSpace ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
  [IsModuleTopology w.Completion
    ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]]

omit [TopologicalSpace ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
  [IsModuleTopology w.Completion
    ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]] in
/-- The adelic units with trivial component at `w` form a closed subgroup. -/
instance isClosed_unitsAwayInfinitePlace : IsClosed (unitsAwayInfinitePlace a b w :
    Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) := by
  let : TopologicalSpace ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
    moduleTopology w.Completion _
  have : IsModuleTopology w.Completion
    ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] := ⟨rfl⟩
  have : T2Space ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
    _root_.QuaternionAlgebra.t2Space _ _ _
  rw [unitsAwayInfinitePlace, MonoidHom.coe_ker]
  exact isClosed_singleton.preimage ((continuous_evalInfinitePlace w).units_map _)

/-- **The splitting of the adelic units at an infinite place `w`**, for a quaternion algebra `D`:
the group `D(𝔸)ˣ` is the product of the group of units with trivial component at `w` and of `D_wˣ`.
The isomorphism sends `(x, d)` to the product of `x` with the unit that is `d` at `w` and `1` at the
other places. -/
def infinitePlaceProdEquiv :
    unitsAwayInfinitePlace a b w ×
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ ≃ₜ*
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ :=
  (ContinuousMulEquiv.kerProdOfRightInverseOfCommute
    ⟨Units.map (evalInfinitePlace a b w : _ →*
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]),
      (continuous_evalInfinitePlace w).units_map _⟩
    ⟨Units.map (infinitePlaceEmbedding a b w), (continuous_infinitePlaceEmbedding w).units_map _⟩
    -- The coercions of the bundled maps are `Units.map` by definition.
    (by exact unitsMap_evalInfinitePlace_infinitePlaceEmbedding w)
    (fun x d ↦ commute_unitsMap_infinitePlaceEmbedding x.property d)
    fun _ ↦ mem_unitsAwayInfinitePlace).symm

variable {a b}

/-- The splitting multiplies an adelic unit with trivial component at `w` by a local unit. -/
@[simp]
theorem infinitePlaceProdEquiv_apply
    (p : unitsAwayInfinitePlace a b w ×
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    infinitePlaceProdEquiv a b w p = p.1 * Units.map (infinitePlaceEmbedding a b w) p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverseOfCommute_symm_apply ..

/-- The second component of the inverse splitting is the component at `w`. -/
@[simp]
theorem infinitePlaceProdEquiv_symm_apply_snd
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    ((infinitePlaceProdEquiv a b w).symm x).2 = Units.map (evalInfinitePlace a b w : _ →* _) x :=
  ContinuousMulEquiv.kerProdOfRightInverseOfCommute_apply_snd ..

/-- The first component of the inverse splitting replaces the component at `w` by `1`. -/
@[simp]
theorem coe_infinitePlaceProdEquiv_symm_apply_fst
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    (((infinitePlaceProdEquiv a b w).symm x).1 :
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) =
      x * (Units.map (infinitePlaceEmbedding a b w)
        (Units.map (evalInfinitePlace a b w : _ →* _) x))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverseOfCommute_apply_fst ..

end Infinite

end TauCeti.QuaternionAlgebra
