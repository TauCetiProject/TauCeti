/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Irreducible
public import TauCeti.Algebra.Lie.BaseChange.Module
public import TauCeti.Algebra.Lie.UniversalEnveloping.Density
public import TauCeti.Algebra.Lie.Weights.Central
import Mathlib.LinearAlgebra.Dual.Lemmas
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
that of `A ⊗[K] M`: a vector `m` outside a Lie submodule `N` is detected by a linear form
vanishing on `N`, whose scalar extension vanishes on `A ⊗[K] N` but not on `1 ⊗ m`.

For a real Lie module the scalar-commutant condition is the hypothesis of
`TauCeti.UniversalEnvelopingAlgebra.centralCharacterOfForallExistsSmul`, which then gives a real
central character (`TauCeti.forall_exists_smul_of_isIrreducible_baseChange`). The real circle
rotation module of `Examples/Geometry/Lie/EnvelopingAlgebra/RotationModule.lean` is irreducible,
but its commutant is `ℂ`, so it is not absolutely irreducible.

## Main results

* `LieSubmodule.one_tmul_mem_baseChange_iff`: over fields, `1 ⊗ m ∈ A ⊗[K] N` exactly when
  `m ∈ N`.
* `TauCeti.isIrreducible_of_isIrreducible_baseChange`: a Lie module is irreducible if some scalar
  extension of it is.
* `TauCeti.exists_eq_smul_of_isIrreducible_baseChange`: if the scalar extension to an
  algebraically closed field is irreducible, every endomorphism is a scalar.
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

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  (A : Type*) [Field A] [Algebra K A]

/-- Over fields, a vector `m` lies in a Lie submodule `N` exactly when `1 ⊗ m` lies in its
scalar extension: a linear form vanishing on `N` but not on `m` extends to a linear form vanishing
on `A ⊗[K] N` but not on `1 ⊗ m`. -/
theorem _root_.LieSubmodule.one_tmul_mem_baseChange_iff (N : LieSubmodule K L M) {m : M} :
    (1 : A) ⊗ₜ[K] m ∈ N.baseChange A ↔ m ∈ N := by
  classical
  refine ⟨fun h => ?_, LieSubmodule.tmul_mem_baseChange_of_mem 1⟩
  by_contra hm
  obtain ⟨φ, hφm, hφN⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := N.toSubmodule) hm inferInstance
  -- The scalar extension of `φ`, valued in `A`.
  let Φ : A ⊗[K] M →ₗ[A] A := (TensorProduct.AlgebraTensorModule.rid K A A).toLinearMap ∘ₗ
    φ.baseChange A
  have hΦ (a : A) (x : M) : Φ (a ⊗ₜ[K] x) = a * algebraMap K A (φ x) := by
    simp [Φ, Algebra.smul_def, mul_comm]
  have hΦN : ∀ y ∈ N.baseChange A, Φ y = 0 := by
    intro y hy
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.coe_baseChange,
      Submodule.baseChange_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      have hx0 : φ x = 0 := by
        have : φ x ∈ N.toSubmodule.map φ := Submodule.mem_map_of_mem hx
        simpa [hφN] using this
      simp [hΦ, hx0]
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul a y _ hy => simp [hy]
  have h1 := hΦN _ h
  rw [hΦ, one_mul, map_eq_zero_iff _ (algebraMap K A).injective] at h1
  exact hφm h1

/-- **A Lie module is irreducible if some scalar extension of it is.** A Lie submodule `N` of `M`
other than `⊥` and `⊤` would extend to a Lie submodule of `A ⊗[K] M` other than `⊥` and `⊤`, by
`LieSubmodule.one_tmul_mem_baseChange_iff`. -/
theorem isIrreducible_of_isIrreducible_baseChange
    [LieModule.IsIrreducible A (A ⊗[K] L) (A ⊗[K] M)] : LieModule.IsIrreducible K L M := by
  have hnt : Nontrivial (A ⊗[K] M) :=
    LieModule.nontrivial_of_isIrreducible A (A ⊗[K] L) (A ⊗[K] M)
  have : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact not_subsingleton (A ⊗[K] M) inferInstance
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  have hNA : N.baseChange A ≠ ⊥ := by
    obtain ⟨n, hnN, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h => hN ((LieSubmodule.toSubmodule_inj _ _).mp h) : N.toSubmodule ≠ ⊥)
    intro hbot
    have h1 := (N.one_tmul_mem_baseChange_iff A).2 hnN
    rw [hbot, ← LieSubmodule.baseChange_bot (R := K) (A := A) (L := L) (M := M),
      LieSubmodule.one_tmul_mem_baseChange_iff, LieSubmodule.mem_bot] at h1
    exact hn0 h1
  have htop : N.baseChange A = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top (N.baseChange A)).resolve_left hNA
  exact eq_top_iff.2 fun m _ =>
    (N.one_tmul_mem_baseChange_iff A).1 (htop ▸ LieSubmodule.mem_top _)

/-- **Irreducibility over an algebraically closed extension forces a scalar commutant.** By
Schur's lemma over `A`, the scalar extension of an endomorphism `f` is a scalar `c ∈ A`, and a
coordinate of `1 ⊗ f m = c • (1 ⊗ m)` at a nonzero coordinate of `m` shows that `c` comes from
`K`. -/
theorem exists_eq_smul_of_isIrreducible_baseChange [IsAlgClosed A] [FiniteDimensional K M]
    [LieModule.IsIrreducible A (A ⊗[K] L) (A ⊗[K] M)] (f : M →ₗ⁅K,L⁆ M) :
    ∃ c : K, f = c • LieModuleHom.id := by
  classical
  have := isIrreducible_of_isIrreducible_baseChange (K := K) (L := L) (M := M) A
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
  have hcm : algebraMap K A (b.repr (f m) j) = c * algebraMap K A (b.repr m j) := by
    have h := congrArg (fun y => (b.baseChange A).repr y j) (hc ((1 : A) ⊗ₜ[K] m))
    simp only [LieModuleHom.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one] at h
    simpa [hcoord] using h
  set c₀ : K := b.repr (f m) j / b.repr m j
  have hc₀ : c = algebraMap K A c₀ := by
    have hj' : algebraMap K A (b.repr m j) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K A).injective).2 hj
    rw [map_div₀, hcm, mul_div_assoc, div_self hj', mul_one]
  refine ⟨c₀, LieModuleHom.ext fun x => b.repr.injective (Finsupp.ext fun i => ?_)⟩
  have h := congrArg (fun y => (b.baseChange A).repr y i) (hc ((1 : A) ⊗ₜ[K] x))
  simp only [LieModuleHom.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, hc₀] at h
  simp only [hcoord, one_mul, ← map_mul] at h
  simpa using (algebraMap K A).injective h

/-- **Irreducibility over an algebraically closed extension forces a scalar commutant**, in the
form of the hypothesis of `TauCeti.UniversalEnvelopingAlgebra.centralCharacterOfForallExistsSmul`:
a finite-dimensional absolutely irreducible module has a central character over `K`. -/
theorem forall_exists_smul_of_isIrreducible_baseChange [IsAlgClosed A] [FiniteDimensional K M]
    [LieModule.IsIrreducible A (A ⊗[K] L) (A ⊗[K] M)] (f : M →ₗ⁅K,L⁆ M) :
    ∃ c : K, ∀ m, f m = c • m := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_isIrreducible_baseChange A f
  exact ⟨c, fun m => rfl⟩

/-- **Absolute irreducibility of a Lie module.** For a finite-dimensional Lie module `M` over `K`
and an algebraically closed field `A` extending `K`, the scalar extension `A ⊗[K] M` is
irreducible exactly when `M` is irreducible and its Lie-module endomorphisms are scalars. -/
theorem isIrreducible_baseChange_iff [IsAlgClosed A] [FiniteDimensional K M] :
    LieModule.IsIrreducible A (A ⊗[K] L) (A ⊗[K] M) ↔
      LieModule.IsIrreducible K L M ∧ ∀ f : M →ₗ⁅K,L⁆ M, ∃ c : K, f = c • LieModuleHom.id := by
  refine ⟨fun _ => ⟨isIrreducible_of_isIrreducible_baseChange A,
    exists_eq_smul_of_isIrreducible_baseChange A⟩, fun ⟨_, h⟩ => ?_⟩
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  exact UniversalEnvelopingAlgebra.isIrreducible_baseChange_of_representation_surjective
    (UniversalEnvelopingAlgebra.representation_surjective_of_endomorphisms_eq_smul h) A

/-- **Irreducibility over one algebraically closed extension gives absolute irreducibility**:
the scalar extension to every field extension `B` of `K` is then irreducible. -/
theorem isIrreducible_baseChange_of_isIrreducible_baseChange [IsAlgClosed A]
    [FiniteDimensional K M] [LieModule.IsIrreducible A (A ⊗[K] L) (A ⊗[K] M)]
    (B : Type*) [Field B] [Algebra K B] : LieModule.IsIrreducible B (B ⊗[K] L) (B ⊗[K] M) := by
  have := isIrreducible_of_isIrreducible_baseChange (K := K) (L := L) (M := M) A
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  exact UniversalEnvelopingAlgebra.isIrreducible_baseChange_of_representation_surjective
    (UniversalEnvelopingAlgebra.representation_surjective_of_endomorphisms_eq_smul
      (exists_eq_smul_of_isIrreducible_baseChange A)) B

end TauCeti
