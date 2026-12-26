/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.GammaFiltration.Picard
public import TauCeti.Algebra.TrivSqZeroExt.Semilinear
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Invertible

/-!
# The rank–determinant quotient of projective `K₀`

Let `R` be a commutative ring and `H(R) = LocallyConstant (Spec R) ℤ` its ring of locally constant
ranks. The additive Picard group of `R` is a module over `H(R)`, by locally constant powers
(`CommRing.Pic.instModuleLocallyConstantAdditive`), so it has the trivial square-zero extension
`H(R) ⋉ Pic R`, in which, written multiplicatively in the Picard coordinate,

```text
(f, L) (g, M) = (f g, L ^ g M ^ f),      1 = (1, R).
```

This file shows that the rank and the determinant together form a surjective ring homomorphism

```text
rankDet : K₀(R) →+* H(R) ⋉ Pic R,      x ↦ (rank x, det x),
```

whose kernel is the second step `F²` of the γ-filtration of `K₀(R)`. So
`K₀(R) / F² ≃+* H(R) ⋉ Pic R`: the rank and the determinant retain exactly the information of
`K₀(R)` in γ-degrees zero and one, nonconstant ranks and torsion Picard classes included.
Multiplicativity is the product formula `det (x y) = rank x • det y + rank y • det x` for the
determinant (`TauCeti.FiniteProjectiveModules.det_mul`), and the kernel is the description of `F²`
as the classes of rank zero and trivial determinant
(`TauCeti.FiniteProjectiveModules.mem_gammaFiltration_two_iff`). The class `rankSection f + [L] - 1`
has coordinates `(f, L)`; in particular `[L] - 1` has coordinates `(0, L)`, so the product of two
such classes has coordinates `(0, 0)`, that is, lies in `F²`. The homomorphism is natural for
extension of scalars along any ring homomorphism.

## Main definitions

* `TauCeti.FiniteProjectiveModules.rankDet`: the ring homomorphism `x ↦ (rank x, det x)` from
  `K₀(R)` to `H(R) ⋉ Pic R`.
* `TauCeti.FiniteProjectiveModules.quotientGammaFiltrationTwoEquiv`: the ring isomorphism
  `K₀(R) / F² ≃+* H(R) ⋉ Pic R` it induces.

## Main results

* `TauCeti.FiniteProjectiveModules.rankDet_surjective`: `rankDet` is surjective.
* `TauCeti.FiniteProjectiveModules.ker_rankDet`: the kernel of `rankDet` is `F²`.
* `TauCeti.FiniteProjectiveModules.rankDet_rankSection_add_of_pic_sub_one`: the class
  `rankSection f + [L] - 1` has coordinates `(f, L)`.
* `TauCeti.FiniteProjectiveModules.rankDet_extend`: `rankDet` is natural for extension of scalars.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, 2.6.2
  (`(rank, det)` is a surjective ring map onto `H(R) ⊕ Pic R`) and §4, 4.7–4.7.1 (its kernel is
  the second step of the γ-filtration).
-/

public section

open CategoryTheory CommRing TrivSqZeroExt

namespace TauCeti.FiniteProjectiveModules

universe u

variable (R : Type u) [CommRing R]

/-- **The rank–determinant homomorphism** `K₀(R) →+* H(R) ⋉ Pic R`, `x ↦ (rank x, det x)`, into
the trivial square-zero extension of the ring `H(R)` of locally constant ranks by the additive
Picard group. It is multiplicative because `det (x y) = rank x • det y + rank y • det x`. -/
noncomputable def rankDet :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+*
      TrivSqZeroExt (LocallyConstant (PrimeSpectrum R) ℤ) (Additive (Pic R)) where
  toFun x := inl (rank R x) + inr (det R x)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp [det_mul, op_smul_eq_smul, add_comm])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

variable {R}

/-- The first coordinate of `rankDet` is the rank. -/
@[simp]
theorem fst_rankDet (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    (rankDet R x).fst = rank R x := by
  simp [rankDet]

/-- The second coordinate of `rankDet` is the determinant. -/
@[simp]
theorem snd_rankDet (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    (rankDet R x).snd = det R x := by
  simp [rankDet]

/-- The classes `rankSection f` of locally constant ranks have coordinates `(f, 1)`. -/
@[simp]
theorem rankDet_rankSection (f : LocallyConstant (PrimeSpectrum R) ℤ) :
    rankDet R (rankSection R f) = inl f :=
  TrivSqZeroExt.ext (by simp) (by simp)

/-- The class of an invertible module `L` has coordinates `(1, L)`. -/
@[simp]
theorem rankDet_of_invertible (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    rankDet R (SplitK0.of.{u} (of R L)) = 1 + inr (.ofMul (Pic.mk R L)) :=
  TrivSqZeroExt.ext (by simp) (by simp)

/-- **The class with given rank and determinant.** For a locally constant rank `f` and a Picard
class `L`, the class `rankSection f + [L] - 1` has coordinates `(f, L)`. -/
theorem rankDet_rankSection_add_of_pic_sub_one (f : LocallyConstant (PrimeSpectrum R) ℤ)
    (L : Pic R) :
    rankDet R (rankSection R f + (SplitK0.of.{u} (of R L) - 1)) = inl f + inr (.ofMul L) := by
  simp [Pic.mk_eq_self]

variable (R)

/-- **The rank–determinant homomorphism is surjective**: `rankSection f + [L] - 1` has coordinates
`(f, L)`. -/
theorem rankDet_surjective : Function.Surjective (rankDet R) := fun x ↦
  ⟨rankSection R x.fst + (SplitK0.of.{u} (of R x.snd.toMul) - 1), by
    rw [rankDet_rankSection_add_of_pic_sub_one, ofMul_toMul, inl_fst_add_inr_snd_eq]⟩

/-- **The kernel of the rank–determinant homomorphism is `F²`**, the second step of the
γ-filtration of `K₀(R)`. -/
theorem ker_rankDet :
    RingHom.ker (rankDet R) = (exteriorLambda R).gammaFiltration (reducedK0 R) 2 := by
  ext x
  rw [RingHom.mem_ker, mem_gammaFiltration_two_iff, TrivSqZeroExt.ext_iff, fst_rankDet,
    snd_rankDet, fst_zero, snd_zero]

/-- **`K₀(R) / F² ≃+* H(R) ⋉ Pic R`.** The rank–determinant homomorphism induces a ring isomorphism
from the quotient of `K₀(R)` by the second step of its γ-filtration onto the trivial square-zero
extension of `H(R)` by the additive Picard group. -/
noncomputable def quotientGammaFiltrationTwoEquiv :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ⧸
        (exteriorLambda R).gammaFiltration (reducedK0 R) 2 ≃+*
      TrivSqZeroExt (LocallyConstant (PrimeSpectrum R) ℤ) (Additive (Pic R)) :=
  (Ideal.quotEquivOfEq (ker_rankDet R).symm).trans
    (RingHom.quotientKerEquivOfSurjective (rankDet_surjective R))

variable {R}

/-- The isomorphism `K₀(R) / F² ≃+* H(R) ⋉ Pic R` sends the class of `x` to `(rank x, det x)`. -/
@[simp]
theorem quotientGammaFiltrationTwoEquiv_mk
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    quotientGammaFiltrationTwoEquiv R (Ideal.Quotient.mk _ x) = rankDet R x :=
  by rw [quotientGammaFiltrationTwoEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- The inverse of `K₀(R) / F² ≃+* H(R) ⋉ Pic R` sends `(f, L)` to the class of
`rankSection f + [L] - 1`. -/
theorem quotientGammaFiltrationTwoEquiv_symm_apply
    (x : TrivSqZeroExt (LocallyConstant (PrimeSpectrum R) ℤ) (Additive (Pic R))) :
    (quotientGammaFiltrationTwoEquiv R).symm x =
      Ideal.Quotient.mk _ (rankSection R x.fst + (SplitK0.of.{u} (of R x.snd.toMul) - 1)) := by
  rw [RingEquiv.symm_apply_eq, quotientGammaFiltrationTwoEquiv_mk,
    rankDet_rankSection_add_of_pic_sub_one, ofMul_toMul, inl_fst_add_inr_snd_eq]

/-- **Naturality of the rank–determinant homomorphism.** Along a ring homomorphism `f : R →+* S`,
extension of scalars on `K₀` corresponds to the map `(g, L) ↦ (g ∘ Spec f, f* L)` of
rank–determinant rings. -/
theorem rankDet_extend {S : Type u} [CommRing S] (f : R →+* S)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    rankDet S (f.finiteProjectiveModulesSplitK0Extend x) =
      (Pic.mapRingHomₛₗ f).trivSqZeroExtMapRingHom (rankDet R x) :=
  TrivSqZeroExt.ext (by simpa using DFunLike.congr_fun (rank_comp_extend f) x) (by simp)

end TauCeti.FiniteProjectiveModules
