/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Unramified
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.RingTheory.LaurentSeries.Etale

/-!
# Loops and étale homomorphisms

A homomorphism of affine groups `G ⟶ G'` over a commutative ring `k` sends a loop `g ∈ G(R⸨t⸩)` to
the trivial loop exactly when `g` is a point over `R⸨t⸩` of its scheme-theoretic kernel.

Suppose now that `G ⟶ G'` is finite étale, for instance an isogeny with étale kernel
(`CommHopfAlgCat.etale_iff_algebraEtale_quotient_kernelHopfIdeal`). For every commutative
`k`-algebra `R`, reduced or not:

* a loop `g ∈ G(R⸨t⸩)` is a positive loop as soon as its image in `G'(R⸨t⸩)` is;
* a loop with trivial image is the constant loop of a point of the kernel over `R`. So, with `Z` the
  kernel, `Z(R⸨t⸩) = Z(R⟦t⟧) = Z(R)`.

The second statement holds for every formally unramified homomorphism, without finiteness, and the
first does not use finite presentation.

Over a reduced `R` the first statement already holds for finite homomorphisms. Over a nonreduced
`R` étaleness is needed: if `p` is a prime with `p = 0` in `R` and `ε ≠ 0` satisfies `ε ^ p = 0`,
the loop `1 + ε t⁻¹` of `𝔾ₘ` is not positive, but the finite homomorphism `x ↦ x ^ p` kills it.

## Main results

* `CommHopfAlgCat.Hom.loopGroupFunctor_map_app_eq_one_iff`: the loops killed by a homomorphism
  are the points of its kernel over the Laurent series.
* `CommHopfAlgCat.Hom.loopGroupFunctor_map_app_mem_range_positiveLoopToLoop_app_iff`: finite étale
  homomorphisms detect positive loops.
* `CommHopfAlgCat.Hom.loopGroupFunctor_map_app_eq_one_iff_exists_eq_C`: loops in the kernel of
  a formally unramified homomorphism are constant.

## References

* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math. 219
  (2008), 118–198, §6.a.
-/

public section

open CategoryTheory WithConv PowerSeries LaurentSeries
open TauCeti TauCeti.HopfAlgebra

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace CommHopfAlgCat.Hom

variable {k : Type u} [CommRing k] {H K : CommHopfAlgCat.{v} k} {φ : H ⟶ K}

/-- **Loops in the kernel.** Let `φ` be a morphism of coordinate Hopf algebras. A loop over `R` has
trivial image under the corresponding homomorphism of affine groups exactly when it is a point over
`R⸨t⸩` of the closed subgroup cut out by the kernel Hopf ideal of `φ`. -/
theorem loopGroupFunctor_map_app_eq_one_iff (φ : H ⟶ K) (R : CommAlgCat.{w} k)
    (g : WithConv (K →ₐ[k] R⸨X⸩)) :
    ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app R g = 1 ↔
      g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup K
        (TauCeti.CommHopfAlgCat.kernelHopfIdeal φ) (.of k R⸨X⸩) := by
  -- `rw` cannot rewrite the left side: the group `(loopGroup k H).obj R` is the group of points
  -- `WithConv (H →ₐ[k] R⸨X⸩)` only after unfolding. The step below gives the type explicitly.
  have h : ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app R g =
      (toConv (g.ofConv.comp (φ.hom : H →ₐ[k] K)) : WithConv (H →ₐ[k] R⸨X⸩)) :=
    (TauCeti.CommHopfAlgCat.loopGroupFunctor_map_app_apply k φ.op R g).trans
      (BialgHom.mapDomain_apply _ _)
  exact (iff_of_eq (congrArg (· = 1) h)).trans
    (TauCeti.CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff φ (.of k R⸨X⸩) g)

/-- **Finite étale homomorphisms detect positive loops.** Let `φ` be a finite, formally étale
morphism of coordinate Hopf algebras. A loop over any commutative algebra is positive exactly when
its image under the corresponding homomorphism of affine groups is. -/
theorem loopGroupFunctor_map_app_mem_range_positiveLoopToLoop_app_iff
    (hfin : φ.hom.toAlgHom.Finite) (het : φ.hom.toAlgHom.toRingHom.FormallyEtale)
    (R : CommAlgCat.{w} k) (g : (loopGroup k K).obj R) :
    ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app R g ∈
        ((positiveLoopToLoop k H).app R).hom.range ↔
      g ∈ ((positiveLoopToLoop k K).app R).hom.range := by
  refine ⟨fun hg ↦ ?_, loopGroupFunctor_map_app_mem_range_positiveLoopToLoop_app φ R g⟩
  let _ := φ.hom.toAlgHom.toRingHom.toAlgebra
  have : Algebra.FormallyEtale H K := het
  have : Module.Finite H K := hfin
  refine mem_range_positiveLoopToLoop_app_iff.2 fun h ↦
    TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.1 ?_
  refine RingHom.map_mem_range_ofPowerSeries_of_formallyEtale (S := H)
    (g.ofConv : K →ₐ[k] R⸨X⸩).toRingHom
    (fun s ↦ TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.2 fun n hn ↦ ?_) h
  exact (congrArg (HahnSeries.coeff · n) (φ.ofConv_loopGroupFunctor_map_app_apply R g s)).symm.trans
    (mem_range_positiveLoopToLoop_app_iff.1 hg s n hn)

/-- **Loops in the kernel of an unramified homomorphism are constant.** Let `φ` be a formally
unramified morphism of coordinate Hopf algebras. A loop `g` over `R` has trivial image exactly
when it is the constant loop of a point `z` of the kernel over `R`. -/
theorem loopGroupFunctor_map_app_eq_one_iff_exists_eq_C
    (hφ : φ.hom.toAlgHom.toRingHom.FormallyUnramified) (R : CommAlgCat.{w} k)
    (g : WithConv (K →ₐ[k] R⸨X⸩)) :
    ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app R g = 1 ↔
      ∃ z : WithConv (K →ₐ[k] R), BialgHom.mapDomain φ.hom z = 1 ∧
        ∀ h, g.ofConv h = HahnSeries.C (z.ofConv h) := by
  have hone : ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app R g = 1 ↔
      ∀ h, g.ofConv (φ.hom h) = HahnSeries.C (algebraMap k R (Coalgebra.counit h)) := by
    refine (WithConv.ofConv_injective (A := H →ₐ[k] R⸨X⸩)).eq_iff.symm.trans
      (AlgHom.ext_iff.trans (forall_congr' fun h ↦ ?_))
    rw [φ.ofConv_loopGroupFunctor_map_app_apply, ← HahnSeries.algebraMap_apply]
    exact Eq.congr_right (AlgHom.convOne_apply h)
  rw [hone]
  constructor
  · intro hg
    let _ := φ.hom.toAlgHom.toRingHom.toAlgebra
    have : Algebra.FormallyUnramified H K := hφ
    let c : R →ₐ[k] R⸨X⸩ :=
      { HahnSeries.C with commutes' := fun _ ↦ HahnSeries.algebraMap_apply.symm }
    have hc : Function.Injective c := HahnSeries.C_injective
    obtain ⟨z, rfl⟩ := (AlgHom.mem_mrange_mapValue_iff hc).2 fun h ↦
      RingHom.map_mem_range_C_of_formallyUnramified (S := H) (g.ofConv : K →ₐ[k] R⸨X⸩).toRingHom
        (fun s ↦ ⟨_, (hg s).symm⟩) h
    refine ⟨z, ?_, fun h ↦ by simp [c]⟩
    refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ hc ?_)
    simpa [c, HahnSeries.algebraMap_apply] using hg h
  · rintro ⟨z, hz, hg⟩ h
    rw [hg, ← AlgHom.convOne_apply, ← hz, BialgHom.mapDomain_apply_apply]

end CommHopfAlgCat.Hom
