/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.ComponentGroup.Exact
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Center
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.ComponentGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Map.BaseChange

/-!
# Exactness of centralizer component-group maps

Over an algebraically closed field `k`, for a coordinate Hopf-algebra morphism `f : H ⟶ K`
representing a homomorphism of finite-type affine groups `Spec K → Spec H` and `x ∈ 𝔤_K`, this file
specializes the general closed-subgroup component-group exactness and injectivity criteria in
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.ComponentGroup.Exact` to `centralizerComponentGroupMap`:

* `TauCeti.mulExact_centralizerComponentGroupMap_of_faithfullyFlat`: whenever
  `BialgHom.centralizerMap` is faithfully flat (in particular when `toBialgHom f` is faithfully flat
  with injective differential,
  `TauCeti.mulExact_centralizerComponentGroupMap_of_faithfullyFlat_of_injective_differential`), the
  sequence `π₀(ker f ∩ C_K(x)) → A_K(x) → A_H(df(x))` is exact at `A_K(x)`.
* `TauCeti.mulExact_centralizerComponentGroupMap_of_faithfullyFlat_of_le`: when `ker f ⊆ C_K(x)`
  (in particular when `ker f` is central, see the `_of_injective_differential_of_isCentral`
  specialization), this specializes to `π₀(ker f) → A_K(x) → A_H(df(x))`.
* `TauCeti.injective_centralizerComponentGroupMap_iff_of_faithfullyFlat` and
  `TauCeti.injective_centralizerComponentGroupMap_iff_of_faithfullyFlat_of_le` (plus the
  `_of_injective_differential_of_isCentral` variant): characterizations of injectivity by
  containment of `(ker f ∩ C_K(x))(k)` or `(ker f)(k)` in `C_K(x)°(k)`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  Van Nostrand Reinhold, 1993, §6.1.
* J. C. Jantzen, *Nilpotent Orbits in Representation Theory*, Progress in Mathematics 228,
  Birkhäuser, 2004, §3.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 2.37 and Chapters 5, 10, and 18.
-/

public section

open CategoryTheory Derivation

namespace TauCeti

open FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Whenever the restricted coordinate map `BialgHom.centralizerMap` is faithfully flat, the
sequence `π₀(ker f ∩ C_K(x)) → A_K(x) → A_H(df(x))` is exact at `A_K(x)`, where `ker f ∩ C_K(x)`
is cut out by `CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ centralizerHopfIdeal K x`. -/
theorem mulExact_centralizerComponentGroupMap_of_faithfullyFlat (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hf : ((toBialgHom f).centralizerMap x).toAlgHom.toRingHom.FaithfullyFlat) :
    Function.MulExact
      (mapComponentGroup (quotientMapOfLe K
        (le_sup_right : centralizerHopfIdeal K x ≤
          CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ centralizerHopfIdeal K x)))
      (centralizerComponentGroupMap f x) := by
  rw [centralizerComponentGroupMap_eq_componentGroupMap]
  exact HopfIdeal.mulExact_componentGroupMap_of_faithfullyFlat _ _ f _
    (by rwa [← ofHom_centralizerMap, toBialgHom_ofHom])

/-- For a faithfully flat coordinate morphism `f` with injective differential, the sequence
`π₀(ker f ∩ C_K(x)) → A_K(x) → A_H(df(x))` is exact at `A_K(x)`. -/
theorem mulExact_centralizerComponentGroupMap_of_faithfullyFlat_of_injective_differential
    (f : H ⟶ K) (hf : (toBialgHom f).toAlgHom.toRingHom.FaithfullyFlat)
    (hinj : Function.Injective (dualCotangentMap (toBialgHom f)))
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    Function.MulExact
      (mapComponentGroup (quotientMapOfLe K
        (le_sup_right : centralizerHopfIdeal K x ≤
          CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ centralizerHopfIdeal K x)))
      (centralizerComponentGroupMap f x) :=
  mulExact_centralizerComponentGroupMap_of_faithfullyFlat f x
    ((toBialgHom f).faithfullyFlat_centralizerMap_of_injective_differential hf hinj x)

/-- Whenever `BialgHom.centralizerMap` is faithfully flat and `ker(f) ⊆ C_K(x)`, the sequence
`π₀(ker f) → A_K(x) → A_H(df(x))` is exact at `A_K(x)`. -/
theorem mulExact_centralizerComponentGroupMap_of_faithfullyFlat_of_le (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hf : ((toBialgHom f).centralizerMap x).toAlgHom.toRingHom.FaithfullyFlat)
    (hle : centralizerHopfIdeal K x ≤ CommHopfAlgCat.kernelHopfIdeal f.hom) :
    Function.MulExact
      (mapComponentGroup (quotientMapOfLe K hle))
      (centralizerComponentGroupMap f x) := by
  rw [centralizerComponentGroupMap_eq_componentGroupMap]
  exact HopfIdeal.mulExact_componentGroupMap_of_faithfullyFlat_of_le _ _ f _
    (by rwa [← ofHom_centralizerMap, toBialgHom_ofHom]) hle

/-- **Central-kernel exact sequence on centralizer component groups.** For a faithfully flat
coordinate morphism `f` with injective differential and central kernel, the natural sequence
`π₀(ker f) → A_K(x) → A_H(df(x))` is exact at `A_K(x)`. -/
theorem
    mulExact_centralizerComponentGroupMap_of_faithfullyFlat_of_injective_differential_of_isCentral
    (f : H ⟶ K) (hf : (toBialgHom f).toAlgHom.toRingHom.FaithfullyFlat)
    (hinj : Function.Injective (dualCotangentMap (toBialgHom f)))
    (hcent : (CommHopfAlgCat.kernelHopfIdeal f.hom).IsCentral)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    Function.MulExact
      (mapComponentGroup (quotientMapOfLe K (centralizerHopfIdeal_le_of_isCentral hcent x)))
      (centralizerComponentGroupMap f x) :=
  mulExact_centralizerComponentGroupMap_of_faithfullyFlat_of_le f x
    ((toBialgHom f).faithfullyFlat_centralizerMap_of_injective_differential hf hinj x)
    (centralizerHopfIdeal_le_of_isCentral hcent x)

/-- Whenever `BialgHom.centralizerMap` is faithfully flat, `A_K(x) → A_H(df(x))` is injective
if and only if every rational point of `ker f ∩ C_K(x)` lies in `C_K(x)°(k)`. -/
theorem injective_centralizerComponentGroupMap_iff_of_faithfullyFlat (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hf : ((toBialgHom f).centralizerMap x).toAlgHom.toRingHom.FaithfullyFlat) :
    Function.Injective (centralizerComponentGroupMap f x) ↔
      CommHopfAlgCat.quotientPointsSubgroup K.obj
          (CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ centralizerHopfIdeal K x)
          (CommAlgCat.of k k) ≤
        CommHopfAlgCat.quotientPointsSubgroup K.obj (centralizerHopfIdeal K x).identityComponent
          (CommAlgCat.of k k) := by
  rw [centralizerComponentGroupMap_eq_componentGroupMap]
  exact HopfIdeal.injective_componentGroupMap_iff_of_faithfullyFlat _ _ f _
    (by rwa [← ofHom_centralizerMap, toBialgHom_ofHom])

/-- Whenever `BialgHom.centralizerMap` is faithfully flat and `ker(f) ⊆ C_K(x)`,
`A_K(x) → A_H(df(x))` is injective if and only if every rational point of `ker f` lies in
`C_K(x)°(k)`. -/
theorem injective_centralizerComponentGroupMap_iff_of_faithfullyFlat_of_le (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hf : ((toBialgHom f).centralizerMap x).toAlgHom.toRingHom.FaithfullyFlat)
    (hle : centralizerHopfIdeal K x ≤ CommHopfAlgCat.kernelHopfIdeal f.hom) :
    Function.Injective (centralizerComponentGroupMap f x) ↔
      CommHopfAlgCat.quotientPointsSubgroup K.obj (CommHopfAlgCat.kernelHopfIdeal f.hom)
          (CommAlgCat.of k k) ≤
        CommHopfAlgCat.quotientPointsSubgroup K.obj (centralizerHopfIdeal K x).identityComponent
          (CommAlgCat.of k k) := by
  rw [centralizerComponentGroupMap_eq_componentGroupMap]
  exact HopfIdeal.injective_componentGroupMap_iff_of_faithfullyFlat_of_le _ _ f _
    (by rwa [← ofHom_centralizerMap, toBialgHom_ofHom]) hle

/-- For a faithfully flat coordinate morphism with injective differential and central kernel,
`A_K(x) → A_H(df(x))` is injective if and only if every rational point of `ker f` lies in
`C_K(x)°(k)`. -/
theorem
injective_centralizerComponentGroupMap_iff_of_faithfullyFlat_of_injective_differential_of_isCentral
    (f : H ⟶ K) (hf : (toBialgHom f).toAlgHom.toRingHom.FaithfullyFlat)
    (hinj : Function.Injective (dualCotangentMap (toBialgHom f)))
    (hcent : (CommHopfAlgCat.kernelHopfIdeal f.hom).IsCentral)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    Function.Injective (centralizerComponentGroupMap f x) ↔
      CommHopfAlgCat.quotientPointsSubgroup K.obj (CommHopfAlgCat.kernelHopfIdeal f.hom)
          (CommAlgCat.of k k) ≤
        CommHopfAlgCat.quotientPointsSubgroup K.obj (centralizerHopfIdeal K x).identityComponent
          (CommAlgCat.of k k) :=
  injective_centralizerComponentGroupMap_iff_of_faithfullyFlat_of_le f x
    ((toBialgHom f).faithfullyFlat_centralizerMap_of_injective_differential hf hinj x)
    (centralizerHopfIdeal_le_of_isCentral hcent x)

end TauCeti
