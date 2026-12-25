/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
import TauCeti.RingTheory.LaurentSeries.Etale

/-!
# Loops and étale homomorphisms

Let `G ⟶ G'` be a finite étale homomorphism of affine groups over a commutative ring `k`, for
instance an isogeny with étale kernel
(`CommHopfAlgCat.etale_iff_algebraEtale_quotient_kernelHopfIdeal`). For every commutative
`k`-algebra `R`, reduced or not:

* a loop `g ∈ G(R⸨t⸩)` is a positive loop as soon as its image in `G'(R⸨t⸩)` is;
* a loop with trivial image is the constant loop of a point of the kernel over `R`. So, with `Z` the
  kernel, `Z(R⸨t⸩) = Z(R⟦t⟧) = Z(R)`.

The second statement does not need the homomorphism to be finite, and neither uses finite
presentation.

Over a reduced `R` the first statement already holds for finite homomorphisms. Over a nonreduced
`R` étaleness is needed: if `p` is a prime with `p = 0` in `R` and `ε ≠ 0` satisfies `ε ^ p = 0`,
the loop `1 + ε t⁻¹` of `𝔾ₘ` is not positive, but the finite homomorphism `x ↦ x ^ p` kills it.

## Main results

* `CommHopfAlgCat.Hom.loopGroupFunctor_map_app_mem_range_positiveLoopToLoop_app_iff`: finite étale
  homomorphisms detect positive loops.
* `CommHopfAlgCat.Hom.loopGroupFunctor_map_app_eq_one_iff`: loops in the kernel of an étale
  homomorphism are constant.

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

/-- **Loops in the kernel of an étale homomorphism are constant.** Let `φ` be a formally étale
morphism of finite type of coordinate Hopf algebras. A loop `g` over `R` has trivial image exactly
when it is the constant loop of a point `z` of the kernel over `R`. -/
theorem loopGroupFunctor_map_app_eq_one_iff
    (hft : φ.hom.toAlgHom.FiniteType) (het : φ.hom.toAlgHom.toRingHom.FormallyEtale)
    (R : CommAlgCat.{w} k) (g : WithConv (K →ₐ[k] R⸨X⸩)) :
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
    have : Algebra.FormallyEtale H K := het
    have : Algebra.FiniteType H K := hft
    let c : R →ₐ[k] R⸨X⸩ := { HahnSeries.C with commutes' := fun _ ↦ rfl }
    have hc : Function.Injective c := HahnSeries.C_injective
    obtain ⟨z, rfl⟩ := (AlgHom.mem_mrange_mapValue_iff hc).2 fun h ↦
      RingHom.map_mem_range_C_of_formallyEtale (S := H) (g.ofConv : K →ₐ[k] R⸨X⸩).toRingHom
        (fun s ↦ ⟨_, (hg s).symm⟩) h
    refine ⟨z, ?_, fun h ↦ by simp [c]⟩
    refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ hc ?_)
    simpa [c, HahnSeries.algebraMap_apply] using hg h
  · rintro ⟨z, hz, hg⟩ h
    rw [hg, ← AlgHom.convOne_apply, ← hz, BialgHom.mapDomain_apply]
    -- Both sides are the constant series on the value of `z` at `φ h`.
    rfl

end CommHopfAlgCat.Hom
