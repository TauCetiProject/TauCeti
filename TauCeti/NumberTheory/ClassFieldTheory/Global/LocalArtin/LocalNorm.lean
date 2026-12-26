/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units

/-!
# Local norms and the local Artin symbol

Let `L/K` be a finite abelian extension of number fields and let `v` be a place of `K`. The kernel
of the local Artin symbol on `K_vˣ` is the norm group of the local étale algebra `K_v ⊗[K] L`. Here
the norm group is that of all places above `v` together, while
`TauCeti.ClassFieldTheory.localArtinAt_eq_one_iff_mem_normGroup` is about the completion at one
place above `v`. In particular, an element of `Kˣ` is a local norm at `v` exactly when its local
Artin symbol at `v` is trivial.

## Main results

* `TauCeti.ClassFieldTheory.mem_normGroup_iff_localArtinAt_eq_one`,
  `TauCeti.ClassFieldTheory.mem_normGroup_iff_infiniteLocalArtinAt_eq_one`: the kernel of the local
  Artin symbol at a finite and at an infinite place.
* `TauCeti.ClassFieldTheory.isFiniteLocalNorm_iff_localArtinAt_eq_one`,
  `TauCeti.ClassFieldTheory.isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one`: the case of an
  element of `Kˣ`.

## References

* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter I, §1, Theorem 1.1.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension TensorProduct

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative Gal(L/K)]

/-- **The kernel of the local Artin symbol at a finite place.** For an abelian extension `L/K`, a
unit of `K_v` is a norm from `K_v ⊗[K] L` exactly when its local Artin symbol is trivial. -/
theorem mem_normGroup_iff_localArtinAt_eq_one (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    x ∈ normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) ↔ localArtinAt K L v x = 1 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
      Fintype.ofFinite _
    obtain ⟨u, rfl⟩ := (mem_normGroup_adicCompletion_iff K L v x).1 h
    rw [finprod_eq_prod_of_fintype, ← MonoidHom.mem_ker]
    refine Subgroup.prod_mem _ fun w _ ↦ ?_
    have := w.property
    exact normGroup_le_ker_localArtinAt v w.val (normUnits_mem_normGroup _ _ (u w))
  · obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    exact ((w.under (𝓞 K)).adicCompletionSemilocalEquiv K (𝓞 L) L).normGroup_le_normGroup_of_pi
      ⟨w, inferInstance⟩ ((localArtinAt_eq_one_iff_mem_normGroup (w.under (𝓞 K)) w _).1 h)

/-- **The kernel of the local Artin symbol at an infinite place.** For an abelian extension `L/K`, a
unit of `K_v` is a norm from `K_v ⊗[K] L` exactly when its local Artin symbol is trivial. -/
theorem mem_normGroup_iff_infiniteLocalArtinAt_eq_one (v : InfinitePlace K) (x : v.Completionˣ) :
    x ∈ normGroup v.Completion (v.Completion ⊗[K] L) ↔ infiniteLocalArtinAt K L v x = 1 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (mem_normGroup_completion_iff K L v x).1 h
    rw [finprod_eq_prod_of_fintype, ← MonoidHom.mem_ker]
    refine Subgroup.prod_mem _ fun w _ ↦ ?_
    have := w.property
    exact normGroup_le_ker_infiniteLocalArtinAt v w.val (normUnits_mem_normGroup _ _ (u w))
  · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
    have hw : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
    exact (infiniteSemilocalEquiv L (w.comap (algebraMap K L))).normGroup_le_normGroup_of_pi
      ⟨w, hw⟩ ((infiniteLocalArtinAt_eq_one_iff_mem_normGroup (w.comap (algebraMap K L)) w _).1 h)

/-- **Local norms and the local Artin symbol at a finite place.** For an abelian extension `L/K`, an
element of `Kˣ` is a local norm at the finite place `v` exactly when its local Artin symbol at `v`
is trivial. -/
theorem isFiniteLocalNorm_iff_localArtinAt_eq_one (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    IsFiniteLocalNorm K L v a ↔
      localArtinAt K L v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a) = 1 :=
  (isFiniteLocalNorm_def v a).trans (mem_normGroup_iff_localArtinAt_eq_one v _)

/-- **Local norms and the local Artin symbol at an infinite place.** For an abelian extension `L/K`,
an element of `Kˣ` is a local norm at the infinite place `v` exactly when its local Artin symbol at
`v` is trivial. -/
theorem isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one (v : InfinitePlace K) (a : Kˣ) :
    IsInfiniteLocalNorm K L v a ↔
      infiniteLocalArtinAt K L v (Units.map (algebraMap K v.Completion).toMonoidHom a) = 1 :=
  (isInfiniteLocalNorm_def v a).trans (mem_normGroup_iff_infiniteLocalArtinAt_eq_one v _)

end TauCeti.ClassFieldTheory
