/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Involution
public import TauCeti.RepresentationTheory.Isotypic.Continuous
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Pi
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Isotypic blocks of an equivariant Fredholm operator

Let a finite group `G`, whose order is invertible in the scalar field, act on `X` and `Y` by
continuous linear maps, and let `T : X → Y` be a continuous linear map commuting with the actions.
For every irreducible representation `σ` of `G`, over the scalar field, `T` restricts to a block
`T_σ` between the closed `σ`-isotypic components of `X` and `Y`
(`ContIntertwiningMap.isotypicMap`). If `T` is Fredholm, so is every block
(`ContIntertwiningMap.isFredholm_isotypicMap`). For a finite complete family `σ i` of irreducible
representations, `T` is Fredholm exactly when all its blocks are
(`ContIntertwiningMap.isFredholm_iff_forall_isotypicMap`), and the index of `T` is the sum of the
indices of the blocks (`ContIntertwiningMap.index_eq_sum_isotypicMap`).

An element `g` of order two gives the coarser splitting into the vectors fixed by `g` and those
negated by `g`, in any characteristic other than two; the two restrictions of a Fredholm operator
are Fredholm (`ContIntertwiningMap.isFredholm_restrictEigenspace`), and their indices add up to its
index (`ContIntertwiningMap.index_eq_index_restrictEigenspace_add`).

## Main results

* `ContIntertwiningMap.isFredholm_iff_forall_isotypicMap`,
  `ContIntertwiningMap.isFredholm_isotypicMap`: Fredholmness of the blocks.
* `ContIntertwiningMap.index_eq_sum_isotypicMap`: the index is the sum of the indices of the
  blocks.
* `ContIntertwiningMap.isFredholm_restrictEigenspace`,
  `ContIntertwiningMap.index_eq_index_restrictEigenspace_add`: the splitting by an element of order
  two.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
-/

public section

open scoped MonoidAlgebra

namespace ContIntertwiningMap

variable {𝕜 G X Y : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [IsSemisimpleRing 𝕜[G]]
  [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module 𝕜 X]
  [ContinuousConstSMul 𝕜 X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [Module 𝕜 Y]
  [ContinuousConstSMul 𝕜 Y]
  {π : ContRepresentation 𝕜 G X} {π' : ContRepresentation 𝕜 G Y}

section Family

variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module 𝕜 (W i)]
  {σ : ∀ i, Representation 𝕜 G (W i)} (hσ : Representation.IsCompleteIrreducibleFamily σ)
  (T : ContIntertwiningMap π π')

/-- The isotypic decompositions conjugate an intertwining map to the product of its blocks. -/
theorem isotypicEquivPi_comp :
    (π'.isotypicEquivPi hσ : Y →L[𝕜] _) ∘L T.toContinuousLinearMap =
      ContinuousLinearMap.piMap (fun i ↦ T.isotypicMap (σ i)) ∘L
        (π.isotypicEquivPi hσ : X →L[𝕜] _) :=
  ContinuousLinearMap.ext fun x ↦ T.isotypicEquivPi_apply_eq_piMap hσ x

include hσ

omit [Fintype ι] in
/-- **An equivariant operator is Fredholm exactly when all its isotypic blocks are.** -/
theorem isFredholm_iff_forall_isotypicMap [Finite ι] :
    T.toContinuousLinearMap.IsFredholm ↔ ∀ i, (T.isotypicMap (σ i)).IsFredholm := by
  have := Fintype.ofFinite ι
  rw [ContinuousLinearMap.isFredholm_iff_of_comp_eq _ _ (T.isotypicEquivPi_comp hσ),
    ContinuousLinearMap.isFredholm_piMap_iff]

/-- **The index of an equivariant Fredholm operator is the sum of the indices of its isotypic
blocks**, over a finite complete family of irreducible representations. -/
theorem index_eq_sum_isotypicMap (hT : T.toContinuousLinearMap.IsFredholm) :
    T.toContinuousLinearMap.index = ∑ i, (T.isotypicMap (σ i)).index := by
  have h := (T.isFredholm_iff_forall_isotypicMap hσ).1 hT
  have (i : ι) := (h i).finite_ker
  have (i : ι) := (h i).finite_coker
  rw [← ContinuousLinearMap.index_equiv_comp T.toContinuousLinearMap (π'.isotypicEquivPi hσ),
    T.isotypicEquivPi_comp hσ, ContinuousLinearMap.index_comp_equiv,
    ContinuousLinearMap.index_piMap]

end Family

/-- **Every isotypic block of an equivariant Fredholm operator is Fredholm.** -/
theorem isFredholm_isotypicMap {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {T : ContIntertwiningMap π π'} (hT : T.toContinuousLinearMap.IsFredholm)
    (σ : Representation 𝕜 G W) [σ.IsIrreducible] : (T.isotypicMap σ).IsFredholm := by
  obtain ⟨n, I, hI⟩ := Representation.exists_isCompleteIrreducibleFamily 𝕜 G
  obtain ⟨i, ⟨e⟩⟩ := hI.exists_nonempty_equiv σ
  exact (ContinuousLinearMap.isFredholm_iff_of_comp_eq _ _ (T.ofEq_comp_isotypicMap e)).2
    ((T.isFredholm_iff_forall_isotypicMap hI).1 hT i)

/-! ### Splitting by an element of order two -/

/-- The additive group structure on an eigenspace, given directly. Under the local instances of a
bundle, instance search for it, needed by `ContinuousLinearMap.index`, fails or exceeds the default
budget; `open scoped ContIntertwiningMap` makes it available there. -/
scoped instance instAddCommGroupEigenspace {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (c : R) : AddCommGroup (Module.End.eigenspace f c) :=
  Submodule.addCommGroup _

section Involution

variable {𝕜 G X Y : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)] [Monoid G]
  [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module 𝕜 X]
  [ContinuousConstSMul 𝕜 X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [Module 𝕜 Y]
  [ContinuousConstSMul 𝕜 Y]
  {π : ContRepresentation 𝕜 G X} {π' : ContRepresentation 𝕜 G Y}
  {T : ContIntertwiningMap π π'} (hT : T.toContinuousLinearMap.IsFredholm) {g : G}
  (hg : g * g = 1)

include hT hg

/-- If `g * g = 1`, an equivariant Fredholm operator restricts to Fredholm operators between the
vectors fixed by `g` and between the vectors negated by `g`. -/
theorem isFredholm_restrictEigenspace :
    (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).IsFredholm ∧
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).IsFredholm :=
  (ContinuousLinearMap.isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one _
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (by rw [← map_mul, hg, map_one]))
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (by rw [← map_mul, hg, map_one])) _).1 hT

/-- If `g * g = 1`, the index of an equivariant Fredholm operator is the sum of the indices of its
restrictions to the vectors fixed by `g` and to the vectors negated by `g`. -/
theorem index_eq_index_restrictEigenspace_add :
    T.toContinuousLinearMap.index =
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).index +
        (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).index :=
  hT.index_eq_index_restrictEigenspace_add
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (by rw [← map_mul, hg, map_one]))
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (by rw [← map_mul, hg, map_one])) _

end Involution

end ContIntertwiningMap
