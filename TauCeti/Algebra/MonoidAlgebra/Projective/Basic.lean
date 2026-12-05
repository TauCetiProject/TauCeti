/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.Projective

/-!
# Freeness of a monoid algebra under a coefficient extension

For a coefficient extension, the monoid algebra over the larger ring is a
module over the monoid algebra over the smaller ring through the
coefficient-extension map `MonoidAlgebra.mapRingHom`. When the larger ring is
free over the smaller one, this module is free: placing a basis of the larger
ring at the identity of the monoid gives a basis of the monoid algebra, and in
particular the monoid algebra is projective over the smaller monoid algebra.

## Main results

* `Module.Basis.mapRingHomMonoidAlgebra`: the basis of the monoid algebra
  over the smaller monoid algebra obtained from a basis of the coefficient
  ring, with `Module.Basis.mapRingHomMonoidAlgebra_apply` for its vectors
  and `Module.Basis.mapRingHomMonoidAlgebra_repr_apply` for its
  coordinates.
* `TauCeti.MonoidAlgebra.moduleFree_mapRingHom_monoidAlgebra`: freeness of
  the monoid algebra under a coefficient extension with free coefficients.
* `TauCeti.MonoidAlgebra.moduleProjective_mapRingHom_monoidAlgebra`: the
  resulting projectivity statement.
-/

public section

open scoped MonoidAlgebra

section Semiring

variable {k K G ι : Type*} [CommSemiring k] [Semiring K] [Algebra k K] [Monoid G]

namespace MonoidAlgebra

/-- The coefficient at `g` of a scalar multiple of `single 1 c` under the
coefficient-extension module structure is the coefficient of the scalar at
`g`, acting on `c` in `K`. -/
theorem coeff_smul_single_one (a : MonoidAlgebra k G) (c : K) (g : G) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    ((a • MonoidAlgebra.single 1 c : MonoidAlgebra K G).coeff g)
      = a.coeff g • c := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  classical
  rw [RingHom.toModule_smul, MonoidAlgebra.coeff_mul_single_one,
    MonoidAlgebra.coeff_mapRingHom, Algebra.smul_def]

end MonoidAlgebra

namespace Module.Basis

/-- The family obtained by placing a basis of `K` over `k` at the identity of
`G` is linearly independent over `k[G]` under the coefficient-extension module
structure on `K[G]`. -/
private theorem linearIndependent_single_one (b : Module.Basis ι k K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    LinearIndependent (MonoidAlgebra k G)
      (fun i ↦ MonoidAlgebra.single 1 (b i) : ι → MonoidAlgebra K G) := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  classical
  rw [linearIndependent_iff'ₛ]
  intro s f g hg i hi
  have hcoeff : ∀ g₀ : G, ∑ j ∈ s, (f j).coeff g₀ • b j
      = ∑ j ∈ s, (g j).coeff g₀ • b j := by
    intro g₀
    calc ∑ j ∈ s, (f j).coeff g₀ • b j
        = ∑ j ∈ s, ((f j • MonoidAlgebra.single 1 (b j)).coeff g₀) :=
          Finset.sum_congr rfl fun j _ ↦
            (MonoidAlgebra.coeff_smul_single_one (f j) (b j) g₀).symm
      _ = ((∑ j ∈ s, f j • MonoidAlgebra.single 1 (b j)).coeff g₀) := by
          simp [MonoidAlgebra.coeff_sum, Finset.sum_apply']
      _ = ((∑ j ∈ s, g j • MonoidAlgebra.single 1 (b j)).coeff g₀) := by
          rw [hg]
      _ = ∑ j ∈ s, (g j).coeff g₀ • b j := by
          simp [MonoidAlgebra.coeff_sum, Finset.sum_apply',
            MonoidAlgebra.coeff_smul_single_one]
  have hzero : ∀ g₀ : G, (f i).coeff g₀ = (g i).coeff g₀ := fun g₀ ↦
    (linearIndependent_iff'ₛ.mp b.linearIndependent) s
      (fun j ↦ (f j).coeff g₀) (fun j ↦ (g j).coeff g₀) (hcoeff g₀) i hi
  ext g₀
  simp [hzero g₀]

/-- Every element of `K` placed at the identity of `G` lies in the
`k[G]`-span of the family obtained from a basis of `K` over `k`. -/
private theorem single_one_mem_span_single_one (b : Module.Basis ι k K) (c : K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    (MonoidAlgebra.single 1 c : MonoidAlgebra K G) ∈ Submodule.span
      (MonoidAlgebra k G)
      (Set.range fun i ↦ MonoidAlgebra.single 1 (b i) : Set (MonoidAlgebra K G)) := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  have hc : c ∈ Submodule.span k (Set.range b) := by
    rw [b.span_eq]; exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨i, rfl⟩ := hc
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [MonoidAlgebra.single_add]
    exact Submodule.add_mem _ hx hy
  | smul r c _ hc =>
    have hstep : (MonoidAlgebra.single 1 (r • c) : MonoidAlgebra K G)
        = (MonoidAlgebra.single 1 r : MonoidAlgebra k G) •
          MonoidAlgebra.single 1 c := by
      simp [RingHom.toModule_smul, Algebra.smul_def]
    rw [hstep]
    exact Submodule.smul_mem _ _ hc

/-- The family obtained by placing a basis of `K` over `k` at the identity of
`G` spans `K[G]` over `k[G]` under the coefficient-extension module structure. -/
private theorem span_single_one (b : Module.Basis ι k K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Submodule.span (MonoidAlgebra k G)
        (Set.range fun i ↦ MonoidAlgebra.single 1 (b i) : Set (MonoidAlgebra K G))
      = ⊤ := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  rw [Submodule.eq_top_iff']
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single g c =>
    have hstep : MonoidAlgebra.single g c
        = (MonoidAlgebra.single g 1 : MonoidAlgebra k G) •
          MonoidAlgebra.single 1 c := by
      simp [RingHom.toModule_smul]
    rw [hstep]
    exact Submodule.smul_mem _ _ (b.single_one_mem_span_single_one c)

/-- **The basis of a monoid algebra under a coefficient extension.** A basis
of `K` over `k`, placed at the identity of `G`, is a basis of `K[G]` over
`k[G]` for the module structure induced by the coefficient-extension map
`MonoidAlgebra.mapRingHom G (algebraMap k K)`. -/
noncomputable def mapRingHomMonoidAlgebra (b : Module.Basis ι k K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Module.Basis ι (MonoidAlgebra k G) (MonoidAlgebra K G) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  Module.Basis.mk b.linearIndependent_single_one b.span_single_one.ge

/-- The basis vectors of `Module.Basis.mapRingHomMonoidAlgebra` are the
elements of the original basis placed at the identity of `G`. -/
@[simp]
theorem mapRingHomMonoidAlgebra_apply (b : Module.Basis ι k K) (i : ι) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    (b.mapRingHomMonoidAlgebra i : MonoidAlgebra K G)
      = MonoidAlgebra.single 1 (b i) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  Module.Basis.mk_apply _ _ _

/-- The coordinates of an element of `K[G]` in
`Module.Basis.mapRingHomMonoidAlgebra` are computed coefficientwise: the
`g`-coefficient of the `i`-th coordinate is the `i`-th coordinate of the
`g`-coefficient in `K`. -/
@[simp]
theorem mapRingHomMonoidAlgebra_repr_apply (b : Module.Basis ι k K)
    (x : MonoidAlgebra K G) (i : ι) (g : G) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    ((b.mapRingHomMonoidAlgebra.repr x) i).coeff g = b.repr (x.coeff g) i := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  classical
  have hx := b.mapRingHomMonoidAlgebra.linearCombination_repr x
  have hcoeff := congrArg (fun y : MonoidAlgebra K G ↦ y.coeff g) hx
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcoeff
  have hsum : x.coeff g
      = ∑ j ∈ (b.mapRingHomMonoidAlgebra.repr x).support,
        ((b.mapRingHomMonoidAlgebra.repr x) j).coeff g • b j := by
    rw [← hcoeff]
    simp [MonoidAlgebra.coeff_sum, Finset.sum_apply',
      MonoidAlgebra.coeff_smul_single_one]
  rw [hsum, ← Module.Basis.coord_apply, map_sum, Finset.sum_apply',
    Module.Basis.coord_apply]
  by_cases hi : i ∈ (b.mapRingHomMonoidAlgebra.repr x).support
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [map_smul, Module.Basis.repr_self]
    · intro j _ hji
      simp [map_smul, Module.Basis.repr_self, hji]
  · have hz : (b.mapRingHomMonoidAlgebra.repr x) i = 0 :=
      Finsupp.notMem_support_iff.mp hi
    rw [Finset.sum_eq_zero]
    · simp only [hz, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [map_smul, Module.Basis.repr_self, hji]

end Module.Basis

namespace TauCeti.MonoidAlgebra

/-- **Freeness of a monoid algebra under a coefficient extension.** If `K` is
free over `k`, then `K[G]` is free over `k[G]` for the module structure
induced by the coefficient-extension map. -/
theorem moduleFree_mapRingHom_monoidAlgebra [Module.Free k K] :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Module.Free (MonoidAlgebra k G) (MonoidAlgebra K G) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  Module.Free.of_basis (Module.Free.chooseBasis k K).mapRingHomMonoidAlgebra

/-- **Projectivity of a monoid algebra under a coefficient extension.** If
`K` is free over `k`, then `K[G]` is projective over `k[G]` for the module
structure induced by the coefficient-extension map
`MonoidAlgebra.mapRingHom G (algebraMap k K)`. -/
theorem moduleProjective_mapRingHom_monoidAlgebra [Module.Free k K] :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Module.Projective (MonoidAlgebra k G) (MonoidAlgebra K G) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  letI := moduleFree_mapRingHom_monoidAlgebra (k := k) (K := K) (G := G)
  Module.Projective.of_free

end TauCeti.MonoidAlgebra

end Semiring

