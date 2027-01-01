/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent

/-!
# Infinitesimal kernels and extensions of infinitesimal groups

Let `A` be a Hopf subalgebra of a commutative Hopf algebra `H` over a commutative ring `R`, with
`H` and `A` flat over `R`, so that `A` is the coordinate ring of a quotient `Spec H → Spec A`. The
kernel of this quotient map has coordinate ring `H ⧸ A⁺H`, where `A⁺` is the augmentation ideal of
`A`.

If every element of the augmentation ideal of `H` has a positive power in `A`, then every element
of the augmentation ideal of `H ⧸ A⁺H` is nilpotent: an element `x` of the augmentation ideal of
`H` has a power `x ^ m` in `A⁺`, so its class in `H ⧸ A⁺H` is nilpotent. When the augmentation
ideal of `H ⧸ A⁺H` is finitely generated, for instance when `H` is Noetherian, it is therefore a
nilpotent ideal, and the kernel is an infinitesimal group
(`TauCeti.CommHopfAlgCat.isNilpotent_augmentation_quotient_kernelHopfIdeal_hopfSubalgebraι`).

This applies to the Hopf subalgebra of `p ^ n`-th powers in characteristic `p`, and supplies the
nilpotence hypothesis of `CommHopfAlgCat.Hom.free_of_injective_of_isNilpotent_augmentation`.

The infinitesimal groups, those whose coordinate algebra has a nilpotent augmentation ideal, are
stable under closed subgroups (`CommHopfAlgCat.Hom.isNilpotent_augmentation_of_surjective`) and
under extensions (`TauCeti.CommHopfAlgCat.IsShortExact.isNilpotent_augmentation`).

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), §14.2 and Exercise 14.5.
-/

public section

open CategoryTheory
open _root_.CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- Let `A` be a Hopf subalgebra of a commutative Hopf algebra `H`, with `H` and `A` flat over the
base ring, such that every element of the augmentation ideal of `H` has a positive power in `A`.
If the augmentation ideal of the coordinate ring `H ⧸ A⁺H` of the kernel of `Spec H → Spec A` is
finitely generated, as it is for Noetherian `H`, then it is nilpotent: the kernel is
infinitesimal. -/
theorem isNilpotent_augmentation_quotient_kernelHopfIdeal_hopfSubalgebraι {A : Subalgebra R H}
    [Module.Flat R H] [Module.Flat R A] (hA : A.IsHopfSubalgebra)
    (hfg : (HopfIdeal.augmentation R
      (quotient H (kernelHopfIdeal (hopfSubalgebraι hA)))).toIdeal.FG)
    (h : ∀ x ∈ HopfIdeal.augmentation R H, ∃ m ≠ 0, x ^ m ∈ A) :
    IsNilpotent (HopfIdeal.augmentation R
      (quotient H (kernelHopfIdeal (hopfSubalgebraι hA)))).toIdeal := by
  rw [hfg.isNilpotent_iff_le_nilradical]
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmk : (mkQuotient H (kernelHopfIdeal (hopfSubalgebraι hA))).hom y =
      Ideal.Quotient.mk _ y := mkQuotient_apply H _ y
  have hy : Coalgebra.counit (R := R) y = 0 := by
    have hx' := (HopfIdeal.mem_augmentation R _).mp (HopfIdeal.mem_toIdeal.mp hx)
    rwa [← hmk, CoalgHomClass.counit_comp_apply] at hx'
  obtain ⟨m, hm, hym⟩ := h y ((HopfIdeal.mem_augmentation R H).mpr hy)
  let : HopfAlgebra R A := hA.hopfAlgebra
  have hz : Coalgebra.counit (R := R) (⟨y ^ m, hym⟩ : A) = 0 := by
    rw [hA.counit_apply, ← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply,
      hy, zero_pow hm]
  refine mem_nilradical.mpr ⟨m, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr
    (mem_kernelHopfIdeal_of_mem_augmentation (hopfSubalgebraι hA) hz))

/-- **A closed subgroup of an infinitesimal group is infinitesimal.** If `f : H ⟶ K` is a surjective
morphism of commutative Hopf algebras and the augmentation ideal of `H` is nilpotent, then so is
that of `K`. -/
theorem _root_.CommHopfAlgCat.Hom.isNilpotent_augmentation_of_surjective
    {K : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) (hf : Function.Surjective f.hom)
    (hH : IsNilpotent (HopfIdeal.augmentation R H).toIdeal) :
    IsNilpotent (HopfIdeal.augmentation R K).toIdeal := by
  have h := hH.map (Ideal.mapHom (f.hom : H →+* K))
  rwa [Ideal.mapHom_apply, ← kernelHopfIdeal_toIdeal,
    kernelHopfIdeal_eq_augmentation_of_surjective f hf] at h

/-- **An extension of an infinitesimal group by an infinitesimal group is infinitesimal.** If
`1 → N → G → Q → 1` is a short exact sequence of affine groups and the augmentation ideals of the
coordinate algebras of `Q` and `N` are nilpotent, then so is that of `G`. -/
theorem IsShortExact.isNilpotent_augmentation {Q G N : _root_.CommHopfAlgCat.{v} R} {p : Q ⟶ G}
    {i : G ⟶ N} (h : IsShortExact p i) (hQ : IsNilpotent (HopfIdeal.augmentation R Q).toIdeal)
    (hN : IsNilpotent (HopfIdeal.augmentation R N).toIdeal) :
    IsNilpotent (HopfIdeal.augmentation R G).toIdeal := by
  obtain ⟨m, hm⟩ := hQ
  obtain ⟨n, hn⟩ := hN
  -- The `n`-th power of the augmentation ideal of `G` vanishes on `N`, so it lies in the kernel
  -- ideal `O(G) · O(Q)⁺`, whose `m`-th power is zero.
  have hker : (kernelHopfIdeal p).toIdeal ^ m = 0 := by
    rw [kernelHopfIdeal_toIdeal, ← Ideal.map_pow, hm, Ideal.zero_eq_bot, Ideal.map_bot,
      Ideal.zero_eq_bot]
  have hle : (HopfIdeal.augmentation R G).toIdeal ^ n ≤ (kernelHopfIdeal p).toIdeal := by
    rw [HopfIdeal.augmentation_toIdeal] at hn ⊢
    rw [← h.ker_eq]
    exact fun x hx ↦ by simpa [hn] using i.hom.apply_mem_augmentationIdeal_pow hx
  exact ⟨n * m, le_bot_iff.mp (by
    rw [pow_mul, ← Ideal.zero_eq_bot, ← hker]; exact Ideal.pow_right_mono hle m)⟩

end TauCeti.CommHopfAlgCat
