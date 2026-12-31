/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
import Mathlib.RingTheory.TotallySplit
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Algebra.Subalgebra.MaximalCommutative
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.AlgebraicGroup.UnitGroup.SplitTorus
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Maximal tori of unit groups

Let `E` be a finite étale commutative algebra over a field `k`. Its unit group `S ↦ (E ⊗[k] S)ˣ` is
a torus: over an algebraic closure `E` becomes a product of copies of the field, and the unit group
becomes a product of copies of the multiplicative group.

Let `A` be a finite-dimensional algebra over `k`, and let `f : E → A` be an injective homomorphism
whose range is its own centralizer. Then the closed subgroup of the units of `E` is a maximal torus
of the unit group of `A`, and it remains maximal after every extension of the base field. For
instance `A` can be a central division algebra and `E` a maximal subfield which is separable over
`k`.

The assumption that `E` is étale cannot be dropped. The unit group of the dual numbers is not a
torus, but the dual numbers are their own centralizer in themselves.

## Main results

* `TauCeti.UnitGroup.torus_coordinateHopfAlgebra`: the unit group of a finite étale commutative
  algebra is a torus.
* `TauCeti.UnitGroup.isMaximalTorus_kerOfSurjective_map`: the maximal torus of the unit group of `A`
  given by `E`.
* `TauCeti.UnitGroup.isMaximalTorus_baseChangeHopfIdeal_kerOfSurjective_map`: it is maximal over
  every extension of the base field.

## References

* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), §2.3.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.UnitGroup

universe u

variable {k A E : Type u} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
  [CommRing E] [Algebra k E] [Module.Finite k E] [Algebra.Etale k E]

variable (k E) in
/-- **The unit group of a finite étale commutative algebra over a field is a torus.** -/
theorem torus_coordinateHopfAlgebra :
    torusCommHopfAlgProperty k (.of k (coordinateHopfAlgebra k E)) := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun (AlgebraicClosure k)
    (AlgebraicClosure k ⊗[k] E)
  refine .of_baseChange k (AlgebraicClosure k) _ ?_
  exact (splitTorusCommHopfAlgProperty _).prop_of_iso
    (ObjectProperty.isoMk _ (coordinateHopfAlgebraBaseChangeIso k (AlgebraicClosure k) E ≪≫
      mapIso e.symm ≪≫ coordinateHopfAlgebraIsoSplitTorus (AlgebraicClosure k) (Fin n)).symm)
    (SplitTorus.splitTorus_coordinateRing (AlgebraicClosure k) (Fin n))

variable {f : E →ₐ[k] A} (hf : Function.Injective f)
  (hc : Subalgebra.centralizer k (Set.range f) = f.range)

include hc in
/-- **The maximal torus of a unit group given by a self-centralizing étale subalgebra.** Let `f` be
an injective homomorphism from a finite étale commutative algebra `E` to `A`, whose range is its own
centralizer. The closed subgroup of the units of `E` is a maximal torus of the unit group of
`A`. -/
theorem isMaximalTorus_kerOfSurjective_map :
    HopfIdeal.IsMaximalTorus k (coordinateHopfAlgebra k A)
      (.kerOfSurjective (map f).hom (map_surjective hf)) := by
  let K := AlgebraicClosure k
  -- The points over `K` are the units of `K ⊗ A`, and those of the torus are the units of `K ⊗ E`.
  let F := Algebra.TensorProduct.map (.id K K) f
  have hcomm (x : WithConv (coordinateHopfAlgebra k E →ₐ[k] K)) :
      Units.mapEquiv (Algebra.TensorProduct.comm k A K).toMulEquiv
          (pointsMulEquiv k A K (BialgHom.mapDomain (map f).hom x)) =
        Units.map (F : K ⊗[k] E →* K ⊗[k] A)
          (Units.mapEquiv (Algebra.TensorProduct.comm k E K).toMulEquiv
            (pointsMulEquiv k E K x)) := by
    rw [BialgHom.mapDomain_apply, pointsMulEquiv_comp_map]
    ext
    -- `F` is linear over `K`. As a map it is the tensor product of homomorphisms over `k`.
    have hF' (t : K ⊗[k] E) : F t = Algebra.TensorProduct.map (.id k K) f t :=
      (Algebra.TensorProduct.map_restrictScalars_left_apply (.id K K) f t).symm
    simpa [hF'] using Algebra.TensorProduct.comm_comp_map_apply f (.id k K) _
  refine HopfIdeal.isMaximalTorus_of_maximal_points (K := K) _
    ((torusCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _
      (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso (map f) (map_surjective hf)).symm)
      (torus_coordinateHopfAlgebra k E))
    (φ := ((pointsMulEquiv k A K).trans
      (Units.mapEquiv (Algebra.TensorProduct.comm k A K).toMulEquiv)).toMonoidHom)
    (MulEquiv.injective _) (S := (Units.map (F : K ⊗[k] E →* K ⊗[k] A)).range) ?_
    fun P _ hP ↦ P.eq_range_unitsMap_of_centralizer_le
      (Subalgebra.centralizer_range_tensorProductMap_of_eq K hc).le hP
  rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range]
  ext u
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (hcomm x).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := ((pointsMulEquiv k E K).trans
      (Units.mapEquiv (Algebra.TensorProduct.comm k E K).toMulEquiv)).surjective x
    exact ⟨_, ⟨x, rfl⟩, hcomm x⟩

include hc in
/-- **The torus of a self-centralizing étale subalgebra is maximal over every extension** `L` of the
base field, for instance over an algebraic closure. -/
theorem isMaximalTorus_baseChangeHopfIdeal_kerOfSurjective_map (L : Type u) [Field L]
    [Algebra k L] :
    HopfIdeal.IsMaximalTorus L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) (.of k (coordinateHopfAlgebra k A))).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := L)
        (.kerOfSurjective (map f).hom (map_surjective hf))) := by
  -- This is the statement for `L ⊗ f`, read through the base change of the unit group.
  have hinj : Function.Injective (Algebra.TensorProduct.map (.id L L) f) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) f.toLinearMap hf
  have h := isMaximalTorus_kerOfSurjective_map hinj
    (Subalgebra.centralizer_range_tensorProductMap_of_eq L hc)
  let e := coordinateHopfAlgebraBaseChangeIso k L A
  rw [← CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective e
    (coordinateHopfAlgebraBaseChangeIso k L E) (map_surjective hf) (map_surjective hinj) (by
      rw [← mapBaseChange_tensorProductMap, mapBaseChange_def]
      simp [e])] at h
  let ε : FiniteTypeCommHopfAlgCat.baseChange (K := L) (.of k (coordinateHopfAlgebra k A)) ≅
    .of L (coordinateHopfAlgebra L (L ⊗[k] A)) := ObjectProperty.isoMk _ e
  convert h.comapOfIso ε
  exact (HopfIdeal.comapOfSurjective_map_of_bijective _ _
    (ConcreteCategory.bijective_of_isIso e.hom)).symm

end TauCeti.UnitGroup
