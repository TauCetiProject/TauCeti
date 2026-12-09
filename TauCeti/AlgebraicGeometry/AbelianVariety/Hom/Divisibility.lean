/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic

/-!
# Torsion detects divisibility of homomorphisms

Let `A` and `B` be abelian varieties over a field `K`, and let `n` be an integer which is nonzero
in `K`. A homomorphism `f : A ⟶ B` is divisible by `n`, that is `f = n • h` for some homomorphism
`h : A ⟶ B`, if and only if `f` kills the `n`-torsion subgroup scheme `A[n]` of `A`, the
scheme-theoretic kernel of `[n]`; the quotient `h` is then unique. Killing `A[n]` can equally be
tested on points with values in every scheme over `K`: `f` sends every point `x` with
`n • x = 0` to zero. In the multiplicative notation of
`TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup`, `n • h` is `h ≫ [n] = h ^ n` and
`n • x = 0` reads `x ^ n = 1`.

For such `n`, multiplication by `n` is an isogeny (`AbelianVariety.isIsogeny_mulBy_of_ne_zero`),
and a homomorphism factors uniquely through a surjective homomorphism exactly when it vanishes on
its scheme-theoretic kernel (`AbelianVariety.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero`).
Since every homomorphism commutes with multiplication by `n`, factoring `f` through `[n]` on the
source is the same as dividing it by `n`. Over a field of characteristic zero the hypothesis on
`n` only says `n ≠ 0`.

## Main results

* `AbelianVariety.existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one`: `f` is `n` times a
  unique homomorphism if and only if it vanishes on `A[n]`.
* `AbelianVariety.existsUnique_comp_mulBy_eq_iff`: the same criterion, with `A[n]` tested on
  points with values in every scheme over `K`.

## References

* J. S. Milne, *Abelian Varieties* (2022), §8 and Lemma 12.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **Torsion detects divisibility, on points.** Let `n` be nonzero in `K`. A homomorphism
`f : A ⟶ B` is `n` times a unique homomorphism `h`, that is `f = h ≫ [n]`, if and only if for
every scheme `T` over `K`, `f` sends each `T`-valued point `x` of `A` with `x ^ n = 1` to the
unit. -/
theorem existsUnique_comp_mulBy_eq_iff {n : ℤ} (hn : (n : K) ≠ 0) (f : A ⟶ B) :
    (∃! h : A ⟶ B, h ≫ mulBy B n = f) ↔
      ∀ (T : Over (Spec (.of K))) (x : T ⟶ A.toOver), x ^ n = 1 → x ≫ Hom.toOverHom f = 1 := by
  have := (isIsogeny_mulBy_of_ne_zero A hn).surjective
  simp_rw [← mulBy_comp]
  rw [existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero, GroupScheme.kernel_ι_comp_eq_zero_iff]
  refine forall₂_congr fun T x ↦ ?_
  -- The underlying morphism of `[n]` over `Spec K` is the `n`-th power map.
  rw [toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom, ← intCast_asHom_eq_mulBy_hom,
    CommGrp.intCast_hom_hom_hom, GrpObj.comp_zpow, Category.comp_id]

/-- **Torsion detects divisibility.** Let `n` be nonzero in `K`. A homomorphism `f : A ⟶ B` is
`n` times a unique homomorphism `h`, that is `f = h ≫ [n]`, if and only if `f` vanishes on the
`n`-torsion subgroup scheme `A[n]` of `A`. -/
theorem existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one {n : ℤ} (hn : (n : K) ≠ 0)
    (f : A ⟶ B) :
    (∃! h : A ⟶ B, h ≫ mulBy B n = f) ↔
      GroupScheme.torsionι (CommGrp.mk A.toOver) n ≫ Hom.toOverHom f = 1 := by
  rw [existsUnique_comp_mulBy_eq_iff hn]
  refine ⟨fun h ↦ h _ _ (GroupScheme.torsionι_zpow _ n), fun h T x hx ↦ ?_⟩
  rw [← GroupScheme.torsionLift_ι (G := CommGrp.mk A.toOver) x hx, Category.assoc, h,
    MonObj.comp_one]

end TauCeti.AlgebraicGeometry.AbelianVariety
