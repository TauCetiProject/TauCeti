/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Irreducible
public import TauCeti.Algebra.Lie.BaseChange.Module
public import TauCeti.Algebra.Lie.BaseChange.Range
public import TauCeti.Algebra.Lie.UniversalEnveloping.Density
public import TauCeti.Algebra.Lie.Weights.Central
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Absolute irreducibility and scalar commutants of Lie modules

Let `M` be a finite-dimensional Lie module over a field `K` and `A` an algebraically closed field
extending `K`. Then `A ⊗[K] M` is irreducible over `A ⊗[K] L` exactly when `M` is irreducible
and every Lie-module endomorphism of `M` is a scalar (`TauCeti.isIrreducible_baseChange_iff`).
In that case `M` stays irreducible after every field extension, so irreducibility over one
algebraically closed extension already gives absolute irreducibility
(`TauCeti.isIrreducible_baseChange_of_isIrreducible_baseChange`).

One implication is
`TauCeti.UniversalEnvelopingAlgebra.isIrreducible_baseChange_of_representation_surjective`
with the density theorem
`TauCeti.UniversalEnvelopingAlgebra.representation_surjective_of_endomorphisms_eq_smul`. For the
other, the scalar extension of an endomorphism `f` of `M` is a scalar `c ∈ A` by Schur's lemma
over `A` (`TauCeti.exists_forall_apply_eq_smul`). Comparing a coordinate of `1 ⊗ f m` and of
`c • (1 ⊗ m)` in a basis of `M` shows that `c` lies in `K`. Irreducibility of `M` follows from
that of `A ⊗[K] M`, because faithfully flat extension of scalars (for instance to the field
`A`) reflects equality of Lie submodules (`LieSubmodule.baseChange_inj`).

For a real Lie module the scalar-commutant condition implies the hypothesis of
`TauCeti.UniversalEnvelopingAlgebra.centralCharacterOfForallExistsSmul`, which then gives a real
central character. The real circle rotation module of
`Examples/Geometry/Lie/EnvelopingAlgebra/RotationModule.lean` is irreducible, but its commutant is
`ℂ`, so it is not absolutely irreducible.

## Main results

* `TauCeti.isIrreducible_of_isIrreducible_baseChange`: a Lie module is irreducible if some
  faithfully flat scalar extension of it is, for instance one to a field extension.
* `TauCeti.exists_eq_smul_of_isIrreducible_baseChange`: if the scalar extension to an
  algebraically closed field is irreducible, every endomorphism is a scalar.
* `TauCeti.isIrreducible_baseChange_of_forall_eq_smul`: an irreducible module with scalar
  commutant stays irreducible after every field extension.
* `TauCeti.isIrreducible_baseChange_iff`: irreducibility over an algebraically closed extension is
  equivalent to irreducibility together with a scalar commutant.
* `TauCeti.isIrreducible_baseChange_of_isIrreducible_baseChange`: irreducibility over one
  algebraically closed extension gives irreducibility over every field extension.

## References

* N. Jacobson, *Basic Algebra II*, Chapter 4 (the density theorem).
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, §1.
-/

public section

namespace TauCeti

open Module
open scoped TensorProduct

section FaithfullyFlat

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (A : Type*) [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A]

/-- **A Lie module is irreducible if some faithfully flat scalar extension of it is.** This
applies in particular to the scalar extension `A ⊗[K] M` along any field extension `A` of a
field `K`. -/
theorem isIrreducible_of_isIrreducible_baseChange
    [LieModule.IsIrreducible A (A ⊗[R] L) (A ⊗[R] M)] : LieModule.IsIrreducible R L M := by
  have hnt : Nontrivial (A ⊗[R] M) :=
    LieModule.nontrivial_of_isIrreducible A (A ⊗[R] L) (A ⊗[R] M)
  have : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact not_subsingleton (A ⊗[R] M) inferInstance
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  have hNA : N.baseChange A ≠ ⊥ := by
    rwa [Ne, ← LieSubmodule.baseChange_bot (A := A), LieSubmodule.baseChange_inj]
  rw [← LieSubmodule.baseChange_inj (A := A), LieSubmodule.baseChange_top]
  exact (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hNA

end FaithfullyFlat

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  (A : Type*) [Field A] [Algebra K A]

/-- **Irreducibility over an algebraically closed extension forces a scalar commutant.** For a
finite-dimensional Lie module `M` over `K` and an algebraically closed field `A` extending `K`, if
`A ⊗[K] M` is irreducible then every Lie-module endomorphism of `M` is `c • id` for some
`c : K`. -/
theorem exists_eq_smul_of_isIrreducible_baseChange [IsAlgClosed A] [FiniteDimensional K M]
    [LieModule.IsIrreducible A (A ⊗[K] L) (A ⊗[K] M)] (f : M →ₗ⁅K,L⁆ M) :
    ∃ c : K, f = c • LieModuleHom.id := by
  classical
  have := isIrreducible_of_isIrreducible_baseChange (R := K) (L := L) (M := M) A
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul A (A ⊗[K] L) (A ⊗[K] M) (f.baseChange A)
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let b := Module.Free.chooseBasis K M
  obtain ⟨j, hj⟩ : ∃ j, b.repr m j ≠ 0 := by
    by_contra! h
    exact hm (b.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  -- Coordinates of `1 ⊗ x` in the extended basis are the images of the coordinates of `x`.
  have hcoord (a : A) (x : M) (i) : (b.baseChange A).repr (a ⊗ₜ[K] x) i =
      a * algebraMap K A (b.repr x i) := by
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_comm]
  -- Each coordinate of `f x` is `c` times the corresponding coordinate of `x`.
  have key (x : M) (i) : algebraMap K A (b.repr (f x) i) = c * algebraMap K A (b.repr x i) := by
    have h := congrArg (fun y => (b.baseChange A).repr y i) (hc ((1 : A) ⊗ₜ[K] x))
    simp only [LieModuleHom.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one] at h
    simpa [hcoord] using h
  set c₀ : K := b.repr (f m) j / b.repr m j
  have hc₀ : c = algebraMap K A c₀ := by
    have hj' : algebraMap K A (b.repr m j) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K A).injective).2 hj
    rw [map_div₀, key, mul_div_assoc, div_self hj', mul_one]
  refine ⟨c₀, LieModuleHom.ext fun x => b.repr.injective (Finsupp.ext fun i => ?_)⟩
  apply (algebraMap K A).injective
  simp [key, hc₀]

/-- **An irreducible Lie module with scalar commutant is absolutely irreducible**: if a
finite-dimensional Lie module `M` over `K` is irreducible and every Lie-module endomorphism of `M`
is `c • id` for some `c : K`, then the scalar extension to every field extension `B` of `K` is
irreducible. -/
theorem isIrreducible_baseChange_of_forall_eq_smul [FiniteDimensional K M]
    [LieModule.IsIrreducible K L M]
    (h : ∀ f : M →ₗ⁅K,L⁆ M, ∃ c : K, f = c • LieModuleHom.id)
    (B : Type*) [Field B] [Algebra K B] : LieModule.IsIrreducible B (B ⊗[K] L) (B ⊗[K] M) := by
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  exact UniversalEnvelopingAlgebra.isIrreducible_baseChange_of_representation_surjective
    (UniversalEnvelopingAlgebra.representation_surjective_of_endomorphisms_eq_smul h) B

/-- **Absolute irreducibility of a Lie module.** For a finite-dimensional Lie module `M` over `K`
and an algebraically closed field `A` extending `K`, the scalar extension `A ⊗[K] M` is
irreducible exactly when `M` is irreducible and its Lie-module endomorphisms are scalars. -/
theorem isIrreducible_baseChange_iff [IsAlgClosed A] [FiniteDimensional K M] :
    LieModule.IsIrreducible A (A ⊗[K] L) (A ⊗[K] M) ↔
      LieModule.IsIrreducible K L M ∧ ∀ f : M →ₗ⁅K,L⁆ M, ∃ c : K, f = c • LieModuleHom.id := by
  refine ⟨fun _ => ⟨isIrreducible_of_isIrreducible_baseChange A,
    exists_eq_smul_of_isIrreducible_baseChange A⟩,
    fun ⟨_, h⟩ => isIrreducible_baseChange_of_forall_eq_smul h A⟩

/-- **Irreducibility over one algebraically closed extension gives absolute irreducibility**:
the scalar extension to every field extension `B` of `K` is then irreducible. -/
theorem isIrreducible_baseChange_of_isIrreducible_baseChange [IsAlgClosed A]
    [FiniteDimensional K M] [LieModule.IsIrreducible A (A ⊗[K] L) (A ⊗[K] M)]
    (B : Type*) [Field B] [Algebra K B] : LieModule.IsIrreducible B (B ⊗[K] L) (B ⊗[K] M) :=
  have := isIrreducible_of_isIrreducible_baseChange (R := K) (L := L) (M := M) A
  isIrreducible_baseChange_of_forall_eq_smul (exists_eq_smul_of_isIrreducible_baseChange A) B

end TauCeti
