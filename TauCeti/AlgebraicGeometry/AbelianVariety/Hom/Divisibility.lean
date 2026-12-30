/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Quotient
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Unramified
import TauCeti.AlgebraicGeometry.Morphisms.Etale.SeparablyClosedPoints
import TauCeti.LinearAlgebra.Quotient.Basic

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

When `[n]` is étale, it is surjective (`AbelianVariety.surjective_of_flat`), and `A[n]` is
étale over `K`, so a morphism out of it is determined by
its points with values in a separably closed field (`hom_ext_of_etale_of_isSepClosed`). Then
divisibility by `n` is detected on the geometric `n`-torsion points alone. This is the input for
detecting divisibility of homomorphisms on Tate modules.

Vanishing on torsion points descends along an extension `L / K` of the ground field, so
divisibility does too: for `n ≠ 0`, a homomorphism `A_L ⟶ B_L` is defined over `K` as soon as `n`
times it is. The cokernel of `Hom(A, B) → Hom(A_L, B_L)` is therefore torsion-free, so extension of
the ground field stays injective on homomorphisms with coefficients in every commutative ring.

## Main results

* `AbelianVariety.existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one`: if `[n]` is surjective,
  `f` is `n` times a unique homomorphism if and only if it vanishes on `A[n]`.
* `AbelianVariety.existsUnique_comp_mulBy_eq_iff`: the same criterion, with `A[n]` tested on
  points with values in every scheme over `K`.
* `AbelianVariety.existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one_of_ne_zero` and
  `AbelianVariety.existsUnique_comp_mulBy_eq_iff_of_ne_zero`: both criteria when `n ≠ 0`.
* `AbelianVariety.existsUnique_comp_mulBy_eq_iff_of_etale`: if `[n]` is étale, the
  criterion with `A[n]` tested on points with values in a separably closed field.
* `AbelianVariety.zpow_mem_range_baseChangeMonoidHom_iff`: for `n ≠ 0`, `n • g` is defined over the
  ground field if and only if `g` is.
* `AbelianVariety.CoefficientHom.baseChange_injective`: extension of the ground field is injective
  on homomorphisms with coefficients in every commutative ring, and so on endomorphism algebras
  with coefficients (`AbelianVariety.tensorEndBaseChange_injective`).

## References

* J. S. Milne, *Abelian Varieties*, version 2.0 (2008), Remark 8.12, for the factorization
  through multiplication by `n` of a homomorphism vanishing on the `n`-torsion, as used in the
  proof of Lemma 10.16, and Theorem 7.2, for the étaleness of `[n]` when `n` is nonzero in `K`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u v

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
  have := surjective_of_flat (mulBy A n)
  refine ⟨fun hf x ↦ (existsUnique_comp_mulBy_eq_iff f).mp hf _ x, fun hf ↦ ?_⟩
  rw [existsUnique_comp_mulBy_eq_iff_torsionι_comp_eq_one]
  -- The torsion scheme is étale over `K`, so it suffices to test on its `Ω`-valued points.
  have := etale_torsion_hom_of_etale_mulBy A n
  refine hom_ext_of_etale_of_isSepClosed (Ω := Ω) fun y ↦ ?_
  rw [MonObj.comp_one, ← Category.assoc]
  exact hf _ (by rw [← GrpObj.comp_zpow, GroupScheme.torsionι_zpow, MonObj.comp_one])

open scoped Hom

/-- **Divisibility of homomorphisms descends along extensions of the ground field.** For a nonzero
integer `n`, a homomorphism `g : A_L ⟶ B_L` is defined over `K` exactly when `g ^ n`, that is
`n • g`, is: the image of `Hom(A, B) → Hom(A_L, B_L)` is saturated, in every characteristic. -/
theorem zpow_mem_range_baseChangeMonoidHom_iff (L : Type u) [Field L] [Algebra K L] {n : ℤ}
    (hn : n ≠ 0) {g : A.baseChange L ⟶ B.baseChange L} :
    g ^ n ∈ (Hom.baseChangeMonoidHom A B L).range ↔ g ∈ (Hom.baseChangeMonoidHom A B L).range := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hg ↦ zpow_mem hg n⟩
  rw [Hom.baseChangeMonoidHom_apply] at hf
  -- `f_L = g ^ n` kills the `n`-torsion points of `A_L`.
  have hL (T : Over (Spec (.of L))) (y : T ⟶ (A.baseChange L).toOver) (hy : y ^ n = 1) :
      y ≫ Hom.toOverHom (Hom.baseChange f L) = 1 := by
    rw [hf, toOverHom_zpow, GrpObj.comp_zpow, ← GrpObj.zpow_comp, hy, MonObj.one_comp]
  -- So `f` kills the `n`-torsion points of `A`: pull a point `x` back to `L`, along the counit of
  -- the pullback adjunction, which is an epimorphism since `Spec L ⟶ Spec K` is faithfully flat.
  have hK (T : Over (Spec (.of K))) (x : T ⟶ A.toOver) (hx : x ^ n = 1) :
      x ≫ Hom.toOverHom f = 1 := by
    let ε := (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap K L)))).counit.app T
    have hy : (baseChangePointMulEquiv A L _).symm (ε ≫ x) ^ n = 1 := by
      rw [← map_zpow, ← GrpObj.comp_zpow, hx, MonObj.comp_one, map_one]
    rw [← cancel_epi ε, MonObj.comp_one, ← Category.assoc,
      ← (baseChangePointMulEquiv A L _).apply_symm_apply (ε ≫ x),
      ← baseChangePointMulEquiv_postcomp, hL _ _ hy, map_one]
  obtain ⟨h, hh, -⟩ := (existsUnique_comp_mulBy_eq_iff_of_ne_zero hn f).mpr hK
  -- `h_L ^ n = f_L = g ^ n`, and `Hom(A_L, B_L)` is torsion-free.
  refine ⟨h, zpow_left_injective hn ?_⟩
  dsimp only
  rw [← map_zpow, Hom.baseChangeMonoidHom_apply, ← hf, ← hh, mulBy_eq_zpow, Hom.comp_zpow,
    Category.comp_id]

namespace CoefficientHom

variable {R : Type v} [CommRing R] (L : Type u) [Field L] [Algebra K L]

/-- **Extension of the ground field is injective on coefficient homomorphisms**, for every
coefficient ring `R`. The map `Hom(A, B) → Hom(A_L, B_L)` is injective
(`AbelianVariety.Hom.baseChange_injective`), and its cokernel is torsion-free, that is, flat over
`ℤ`, since divisibility of homomorphisms descends along `L / K`
(`AbelianVariety.zpow_mem_range_baseChangeMonoidHom_iff`). So the map stays injective after
tensoring with any `R`. -/
theorem baseChange_injective :
    Function.Injective (baseChange (R := R) (A := A) (B := B) L) := by
  let φ := (MonoidHom.toAdditive (Hom.baseChangeMonoidHom A B L)).toIntLinearMap
  have hφ : Function.Injective φ := by
    rw [AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive, Equiv.comp_injective,
      Equiv.injective_comp]
    simpa only [Function.Injective, Hom.baseChangeMonoidHom_apply] using
      Hom.baseChange_injective A B L
  -- Membership in the range of `φ`, in the multiplicative notation of the homomorphism groups.
  have hmem (g : Additive (A.baseChange L ⟶ B.baseChange L)) :
      g ∈ φ.range ↔ g.toMul ∈ (Hom.baseChangeMonoidHom A B L).range := by
    rw [← Submodule.mem_toAddSubgroup, AddMonoidHom.coe_toIntLinearMap_range,
      AddSubgroup.toIntSubmodule_toAddSubgroup, MonoidHom.coe_toAdditive_range,
      Additive.mem_toAddSubgroup]
  have : Module.IsTorsionFree ℤ (_ ⧸ φ.range) :=
    Submodule.isTorsionFree_quotient_iff.mpr fun n g hn hg ↦ by
      rw [hmem, toMul_zsmul] at hg
      exact (hmem g).mpr ((zpow_mem_range_baseChangeMonoidHom_iff L hn.ne_zero).mp hg)
  have hbase : baseChange L = φ.baseChange R := by
    ext f
    obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
    simp [φ]
  rw [hbase, LinearMap.baseChange_eq_lTensor]
  exact LinearMap.lTensor_injective_of_exact_of_flat φ.range.mkQ φ.range.mkQ_surjective φ hφ
    φ.exact_map_mkQ_range R

/-- Extension of the ground field cancels from an equation of coefficient homomorphisms
(`AbelianVariety.CoefficientHom.baseChange_injective`). -/
@[simp]
theorem baseChange_inj {f g : CoefficientHom R A B} :
    baseChange L f = baseChange L g ↔ f = g :=
  (baseChange_injective L).eq_iff

end CoefficientHom

section tensorEndBaseChange

variable (R : Type v) [CommRing R] (L : Type u) [Field L] [Algebra K L]

/-- **Extension of the ground field is injective on endomorphism algebras with coefficients** in
every commutative ring `R`; for `R = ℚ` this is the injectivity of `End⁰(A) → End⁰(A_L)`. -/
theorem tensorEndBaseChange_injective : Function.Injective (tensorEndBaseChange R A L) := by
  refine Function.Injective.of_comp_right ?_ (CoefficientHom.endEquiv R A).surjective
  simpa only [Function.comp_def, ← CoefficientHom.endEquiv_baseChange] using
    (CoefficientHom.endEquiv R (A.baseChange L)).injective.comp
      (CoefficientHom.baseChange_injective L)

/-- Extension of the ground field cancels from an equation of endomorphisms with coefficients
(`AbelianVariety.tensorEndBaseChange_injective`). -/
@[simp]
theorem tensorEndBaseChange_inj {x y : R ⊗[ℤ] End A} :
    tensorEndBaseChange R A L x = tensorEndBaseChange R A L y ↔ x = y :=
  (tensorEndBaseChange_injective R L).eq_iff

end tensorEndBaseChange

end TauCeti.AlgebraicGeometry.AbelianVariety
