/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.LocallyConstantRank
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Invertible
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.Picard
public import TauCeti.RingTheory.PicardGroup.LocallyConstant
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# The determinant on projective `K₀`

Let `R` be a commutative ring. Sending a finitely generated projective module `P` to the class of
its determinant line `TauCeti.projectiveDeterminant R P` is additive on direct sums, so it induces
a homomorphism `det : K₀(R) → Pic R`. This file constructs it and computes it on products.

The product formula involves the ranks, which are locally constant functions on `Spec R`, and the
action of these functions on the Picard group (`CommRing.Pic.instModuleLocallyConstantAdditive`):

```text
det (x y) = rank x • det y + rank y • det x.
```

So the determinant is a derivation along the rank, and it vanishes on products of two elements of
reduced `K₀`. This last fact is checked on the generators `[P] - n`, where `P` has constant rank
`n` (`TauCeti.FiniteProjectiveModules.reducedK0_toAddSubgroup_eq_closure`), from the determinant of
a tensor product.

## Main definitions

* `TauCeti.FiniteProjectiveModules.det`: the determinant `K₀(R) →+ Additive (Pic R)`.

## Main results

* `TauCeti.FiniteProjectiveModules.det_extend`: the determinant commutes with extension of scalars.
* `TauCeti.FiniteProjectiveModules.det_mul`: the determinant of a product.
* `TauCeti.FiniteProjectiveModules.det_clopenProjective_mul`: the determinant of a product with the
  class `[P_U]` of a clopen set `U`.
* `TauCeti.FiniteProjectiveModules.det_rankSection`: the classes `rankSection R f` have trivial
  determinant.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter I, §3 (the determinant
  line bundle) and Chapter II, Proposition 2.6 (`det : K₀(R) → Pic R`).
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Module CommRing
open PrimeSpectrum (isIdempotentElemEquivClopens)

universe u

namespace TauCeti.FiniteProjectiveModules

variable (R : Type u) [CommRing R]

/-- The determinant class of a finite projective module, as an additive invariant. -/
private noncomputable def detInvariant :
    SplitK0.AdditiveInvariant (finiteProjectiveModules R).FullSubcategory (Additive (Pic R)) where
  obj P := .ofMul (Pic.mk R (projectiveDeterminant R P.obj))
  map_iso _ _ e := congrArg Additive.ofMul
    (Pic.mk_projectiveDeterminant_congr ((finiteProjectiveModules R).ι.mapIso e).toLinearEquiv)
  map_biprod P Q := by
    rw [Pic.mk_projectiveDeterminant_congr (biprodLinearEquiv P Q),
      Pic.mk_projectiveDeterminant_prod, ofMul_mul]

/-- **The determinant on projective `K₀`**: the homomorphism `K₀(R) → Pic R` sending the class of a
finite projective module to the class of its determinant line. -/
noncomputable def det :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+ Additive (Pic R) :=
  SplitK0.lift (detInvariant R)

variable {R}

@[simp]
theorem det_of (P : (finiteProjectiveModules R).FullSubcategory) :
    det R (SplitK0.of.{u} P) = .ofMul (Pic.mk R (projectiveDeterminant R P.obj)) := by
  simp [det, detInvariant]

/-- The determinant of the class of an invertible module is its Picard class. This takes
precedence over `det_of`, which would leave the class of a determinant line. -/
@[simp high]
theorem det_of_pic (L : Pic R) : det R (SplitK0.of.{u} (of R L)) = .ofMul L := by
  rw [det_of]
  -- the module underlying `of R L` is `L` by definition
  exact congrArg Additive.ofMul
    ((Pic.mk_projectiveDeterminant_of_invertible L).trans Pic.mk_eq_self)

@[simp]
theorem det_one : det R 1 = 0 := by
  rw [← splitK0_of_self, det_of]
  have : Module.Free R (of R R).obj := inferInstanceAs (Module.Free R R)
  rw [Pic.mk_projectiveDeterminant_of_free, ofMul_one]

/-- The determinant commutes with scalar extension. -/
@[simp]
theorem det_extend {S : Type u} [CommRing S] (f : R →+* S)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    det S (f.finiteProjectiveModulesSplitK0Extend x) =
      (Pic.mapRingHom f).toAdditive (det R x) := by
  have h : (det S).comp f.finiteProjectiveModulesSplitK0Extend.toAddMonoidHom =
      (Pic.mapRingHom f).toAdditive.comp (det R) := SplitK0.hom_ext fun P ↦ by
    algebraize [f]
    simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      RingHom.finiteProjectiveModulesSplitK0Extend_of, det_of]
    rw [← Pic.mk_projectiveDeterminant_congr (f.finiteProjectiveModulesExtendScalarsObjEquiv P),
      Pic.mk_projectiveDeterminant_baseChange, ← Pic.mapRingHom_algebraMap]
    -- `algebraMap R S` is `f`, by the choice of the algebra structure
    rfl
  exact DFunLike.congr_fun h x

/-! ### Products -/

/-- The determinant of `[P_U] x` is that of `x` on `U` and trivial off `U`. -/
@[simp]
theorem det_clopenProjective_mul (U : Clopens (PrimeSpectrum R))
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    det R (SplitK0.of.{u} (clopenProjective R U) * x) =
      LocallyConstant.charFn ℤ U.isClopen • det R x := by
  rw [Pic.charFn_smul]
  apply Additive.toMul.injective
  set e := isIdempotentElemEquivClopens.symm U with he
  have hext {S : Type u} [CommRing S] (ψ : R →+* S)
      (y : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
      Pic.mapRingHom ψ (det R y).toMul =
        (det S (ψ.finiteProjectiveModulesSplitK0Extend y)).toMul := by
    rw [det_extend, MonoidHom.toAdditive_apply_apply, toMul_ofMul]
  refine Pic.ext_of_isIdempotentElem e.property ?_ ?_
  · have h := TauCeti.Ideal.Quotient.mk_span_singleton_one_sub_self e.val
    rw [toMul_ofMul, Pic.mapRingHom_mulIndicator_of_map_eq_one _ h, hext, hext, map_mul,
      extend_clopenProjective_of_map_eq_one _ h, one_mul]
  · have h := Ideal.Quotient.mk_singleton_self e.val
    have h' : Ideal.Quotient.mk (Ideal.span {e.val}) (isIdempotentElemEquivClopens.symm Uᶜ).val =
        1 := by
      rw [PrimeSpectrum.isIdempotentElemEquivClopens_symm_compl, map_sub, map_one, ← he, h,
        sub_zero]
    have h0 := extend_clopenProjective_of_map_eq_one _ h'
    rw [of_clopenProjective_compl, map_sub, map_one, sub_eq_self] at h0
    rw [toMul_ofMul, Pic.mapRingHom_mulIndicator_of_map_eq_zero _ h, hext, map_mul, h0, zero_mul,
      map_zero, toMul_zero]

/-- The class `[P_U]` of a clopen set has trivial determinant. This takes precedence over `det_of`,
which would leave the class of a determinant line. -/
@[simp high]
theorem det_of_clopenProjective (U : Clopens (PrimeSpectrum R)) :
    det R (SplitK0.of.{u} (clopenProjective R U)) = 0 := by
  simpa using det_clopenProjective_mul U 1

/-- Multiplication by `rankSection R f` raises the determinant to the locally constant power `f`. -/
@[simp]
theorem det_rankSection_mul (f : LocallyConstant (PrimeSpectrum R) ℤ)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    det R (rankSection R f * x) = f • det R x := by
  have h : (det R).comp ((AddMonoidHom.mulRight x).comp (rankSection R).toAddMonoidHom) =
      (smulAddHom (LocallyConstant (PrimeSpectrum R) ℤ) (Additive (Pic R))).flip (det R x) :=
    LocallyConstant.addMonoidHom_ext_charFn fun U ↦ by simp
  exact DFunLike.congr_fun h f

/-- The classes `rankSection R f` have trivial determinant. -/
@[simp]
theorem det_rankSection (f : LocallyConstant (PrimeSpectrum R) ℤ) :
    det R (rankSection R f) = 0 := by
  simpa using det_rankSection_mul f 1

@[simp]
theorem det_intCast (n : ℤ) : det R n = 0 := by
  simpa using det_rankSection (R := R) n

@[simp]
theorem det_natCast (n : ℕ) : det R n = 0 := by
  simpa using det_intCast (R := R) n

/-- The determinant vanishes on products of two elements of reduced `K₀`. -/
theorem det_mul_of_mem_reducedK0
    {x y : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory} (hx : x ∈ reducedK0 R)
    (hy : y ∈ reducedK0 R) : det R (x * y) = 0 := by
  rw [← Submodule.mem_toAddSubgroup, reducedK0_toAddSubgroup_eq_closure] at hx hy
  induction hx, hy using AddSubgroup.closure_induction₂ with
  | mem x y hx hy =>
    obtain ⟨p, P, -, hP, rfl⟩ := hx
    obtain ⟨q, Q, -, hQ, rfl⟩ := hy
    have h : det R (SplitK0.of.{u} (P ⊗ Q)) =
        q • det R (SplitK0.of.{u} P) + p • det R (SplitK0.of.{u} Q) := by
      rw [det_of, det_of, det_of, ← ofMul_pow, ← ofMul_pow, ← ofMul_mul]
      -- `(P ⊗ Q).obj` is `P.obj ⊗[R] Q.obj` by definition (`ObjectProperty.tensorObj_obj`); the
      -- instances on the module depend on it, so it cannot be rewritten
      exact congrArg Additive.ofMul (Pic.mk_projectiveDeterminant_tensorProduct
        ((rank_of_eq_natCast_iff P p).1 hP) ((rank_of_eq_natCast_iff Q q).1 hQ))
    have hmul : (SplitK0.of.{u} P - p) * (SplitK0.of.{u} Q - q) = SplitK0.of.{u} (P ⊗ Q)
        - q • SplitK0.of.{u} P - p • SplitK0.of.{u} Q + (p * q : ℕ) := by
      rw [← SplitK0.of_mul_of, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [hmul, map_add, map_sub, map_sub, h, map_nsmul, map_nsmul, det_natCast]
    abel
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
  | neg_left x y _ _ h => rw [neg_mul x y, map_neg, h, neg_zero]
  | neg_right x y _ _ h => rw [mul_neg x y, map_neg, h, neg_zero]

/-- **The determinant of a product**: `det (x y) = rank x • det y + rank y • det x`, where the
locally constant functions `rank x` and `rank y` act on the Picard group as exponents. -/
theorem det_mul (x y : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    det R (x * y) = rank R x • det R y + rank R y • det R x := by
  have h (z : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
      z - rankSection R (rank R z) ∈ reducedK0 R := by simp
  have key : x * y = rankSection R (rank R x) * y + rankSection R (rank R y) * x -
      rankSection R (rank R x * rank R y) +
      (x - rankSection R (rank R x)) * (y - rankSection R (rank R y)) := by
    rw [map_mul]; ring
  rw [key, map_add, map_sub, map_add, det_rankSection_mul, det_rankSection_mul, det_rankSection,
    det_mul_of_mem_reducedK0 (h x) (h y), sub_zero, add_zero]

end TauCeti.FiniteProjectiveModules
