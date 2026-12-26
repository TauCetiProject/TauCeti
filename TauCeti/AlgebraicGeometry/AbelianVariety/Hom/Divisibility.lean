/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Quotient
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Unramified
import TauCeti.AlgebraicGeometry.Morphisms.Etale.SeparablyClosedPoints

/-!
# Torsion detects divisibility of homomorphisms

Let `A` and `B` be abelian varieties over a field `K`, and let `n` be an integer such that
multiplication by `n` on `A` is surjective, for instance any nonzero `n`. A
homomorphism `f : A ⟶ B` is divisible by `n`, that is `f = n • h` for some homomorphism
`h : A ⟶ B`, if and only if `f` kills the `n`-torsion subgroup scheme `A[n]` of `A`, the
scheme-theoretic kernel of `[n]`; the quotient `h` is then unique. Killing `A[n]` can equally be
tested on points with values in every scheme over `K`: `f` sends every point `x` with
`n • x = 0` to zero. In the multiplicative notation of
`TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup`, `n • h` is `h ≫ [n] = h ^ n` and
`n • x = 0` reads `x ^ n = 1`.

A homomorphism factors uniquely through a surjective homomorphism exactly when it vanishes on its
scheme-theoretic kernel (`AbelianVariety.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero`). Since
every homomorphism commutes with multiplication by `n`, factoring `f` through `[n]` on the source
is the same as dividing it by `n`. When `n ≠ 0`, multiplication by `n` is an isogeny
(`AbelianVariety.isIsogeny_mulBy`), hence surjective, in every characteristic of `K`.

When `[n]` is étale, it is an isogeny (`AbelianVariety.isIsogeny_mulBy_of_etale`), and `A[n]` is
étale over `K`, so a morphism out of it is determined by
its points with values in a separably closed field (`hom_ext_of_etale_of_isSepClosed`). Then
divisibility by `n` is detected on the geometric `n`-torsion points alone. This is the input for
detecting divisibility of homomorphisms on Tate modules.

## Main results

* `AbelianVariety.existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one`: if `[n]` is surjective,
  `f` is `n` times a unique homomorphism if and only if it vanishes on `A[n]`.
* `AbelianVariety.existsUnique_comp_mulBy_eq_iff`: the same criterion, with `A[n]` tested on
  points with values in every scheme over `K`.
* `AbelianVariety.existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one_of_ne_zero` and
  `AbelianVariety.existsUnique_comp_mulBy_eq_iff_of_ne_zero`: both criteria when `n ≠ 0`.
* `AbelianVariety.existsUnique_comp_mulBy_eq_iff_of_etale`: if `[n]` is étale, the
  criterion with `A[n]` tested on points with values in a separably closed field.

## References

* J. S. Milne, *Abelian Varieties*, version 2.0 (2008), Remark 8.12, for the factorization
  through multiplication by `n` of a homomorphism vanishing on the `n`-torsion, as used in the
  proof of Lemma 10.16, and Theorem 7.2, for the étaleness of `[n]` when `n` is nonzero in `K`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **Torsion detects divisibility, on points.** Let multiplication by `n` on `A` be surjective.
A homomorphism `f : A ⟶ B` is `n` times a unique homomorphism `h`, that is `f = h ≫ [n]`, if and
only if for every scheme `T` over `K`, `f` sends each `T`-valued point `x` of `A` with
`x ^ n = 1` to the unit. -/
theorem existsUnique_comp_mulBy_eq_iff {n : ℤ} [Surjective (Hom.toSchemeHom (mulBy A n))]
    (f : A ⟶ B) :
    (∃! h : A ⟶ B, h ≫ mulBy B n = f) ↔
      ∀ (T : Over (Spec (.of K))) (x : T ⟶ A.toOver), x ^ n = 1 → x ≫ Hom.toOverHom f = 1 := by
  simp_rw [← mulBy_comp]
  rw [existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero, GroupScheme.kernel_ι_comp_eq_zero_iff]
  simp only [← comp_toOverHom_mulBy, toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom]

/-- **Torsion detects divisibility.** Let multiplication by `n` on `A` be surjective. A
homomorphism `f : A ⟶ B` is `n` times a unique homomorphism `h`, that is `f = h ≫ [n]`, if and
only if `f` vanishes on the `n`-torsion subgroup scheme `A[n]` of `A`. -/
theorem existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one {n : ℤ}
    [Surjective (Hom.toSchemeHom (mulBy A n))] (f : A ⟶ B) :
    (∃! h : A ⟶ B, h ≫ mulBy B n = f) ↔
      GroupScheme.torsionι (CommGrp.mk A.toOver) n ≫ Hom.toOverHom f = 1 := by
  rw [existsUnique_comp_mulBy_eq_iff]
  refine ⟨fun h ↦ h _ _ (GroupScheme.torsionι_zpow _ n), fun h T x hx ↦ ?_⟩
  rw [← GroupScheme.torsionLift_ι (G := CommGrp.mk A.toOver) x hx, Category.assoc, h,
    MonObj.comp_one]

/-- **Torsion detects divisibility, on points, for `n ≠ 0`.** A homomorphism `f : A ⟶ B` is `n`
times a unique homomorphism `h`, that is `f = h ≫ [n]`, if and only if for every scheme `T` over
`K`, `f` sends each `T`-valued point `x` of `A` with `x ^ n = 1` to the unit. This holds in every
characteristic of `K`. -/
theorem existsUnique_comp_mulBy_eq_iff_of_ne_zero {n : ℤ} (hn : n ≠ 0) (f : A ⟶ B) :
    (∃! h : A ⟶ B, h ≫ mulBy B n = f) ↔
      ∀ (T : Over (Spec (.of K))) (x : T ⟶ A.toOver), x ^ n = 1 → x ≫ Hom.toOverHom f = 1 := by
  have := (isIsogeny_mulBy A hn).surjective
  exact existsUnique_comp_mulBy_eq_iff f

/-- **Torsion detects divisibility, for `n ≠ 0`.** A homomorphism `f : A ⟶ B` is `n` times a
unique homomorphism `h`, that is `f = h ≫ [n]`, if and only if `f` vanishes on the `n`-torsion
subgroup scheme `A[n]` of `A`. This holds in every characteristic of `K`, with `A[n]` the
scheme-theoretic kernel, which need not be reduced. -/
theorem existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one_of_ne_zero {n : ℤ}
    (hn : n ≠ 0) (f : A ⟶ B) :
    (∃! h : A ⟶ B, h ≫ mulBy B n = f) ↔
      GroupScheme.torsionι (CommGrp.mk A.toOver) n ≫ Hom.toOverHom f = 1 := by
  have := (isIsogeny_mulBy A hn).surjective
  exact existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one f

/-- **Torsion detects divisibility, on geometric points.** Let multiplication by `n` on `A` be
étale, as it is when `n` is nonzero in `K` (Milne 2008, Theorem 7.2), and let
`Ω` be a separably closed field containing `K`. A homomorphism `f : A ⟶ B` is `n` times a
unique homomorphism `h`, that is `f = h ≫ [n]`, if and only if `f` sends each `Ω`-valued point
`x` of `A` with `x ^ n = 1` to the unit. Without étaleness this fails: a supersingular elliptic
curve in characteristic `p` has no nonzero geometric `p`-torsion point, yet its identity is not
`p` times an endomorphism. -/
theorem existsUnique_comp_mulBy_eq_iff_of_etale {n : ℤ} (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] [Etale (Hom.toSchemeHom (mulBy A n))] (f : A ⟶ B) :
    (∃! h : A ⟶ B, h ≫ mulBy B n = f) ↔
      ∀ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver,
        x ^ n = 1 → x ≫ Hom.toOverHom f = 1 := by
  have := (isIsogeny_mulBy_of_etale A n).surjective
  refine ⟨fun hf x ↦ (existsUnique_comp_mulBy_eq_iff f).mp hf _ x, fun hf ↦ ?_⟩
  rw [existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one]
  -- The torsion scheme is étale over `K`, so it suffices to test on its `Ω`-valued points.
  have := etale_torsion_hom_of_etale_mulBy A n
  refine hom_ext_of_etale_of_isSepClosed (Ω := Ω) fun y ↦ ?_
  rw [MonObj.comp_one, ← Category.assoc]
  exact hf _ (by rw [← GrpObj.comp_zpow, GroupScheme.torsionι_zpow, MonObj.comp_one])

end TauCeti.AlgebraicGeometry.AbelianVariety
