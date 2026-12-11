/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
public import TauCeti.AlgebraicGeometry.AbelianScheme.Frobenius
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Frobenius of abelian varieties over finite fields

The arithmetic Frobenius of an abelian variety over a field with `q` elements is the group
endomorphism given by the `q`-power scheme Frobenius. We transport the abelian-scheme
endomorphism to the endomorphism ring of the abelian variety. It commutes with every
homomorphism, is an isogeny, and over a degree-`r` extension it is the base change of its
`r`-th power.

## References

* J. S. Milne, *Abelian Varieties*, Chapter II, §1.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [Finite K]

local instance (k : Type u) [Field k] [Finite k] : Fact (ringChar k).Prime :=
  ⟨CharP.prime_ringChar k⟩

/-- The `Nat.card K`-power Frobenius in the endomorphism ring of an abelian variety over `K`.
Its underlying scheme map is given by `toSchemeHom_frobenius`. The zero-section and multiplication
squares are `Hom.one_hom` and `Hom.mul_hom` applied to its underlying homomorphism. -/
noncomputable def frobenius (A : AbelianVariety K) : End A :=
  End.ofHom (AbelianScheme.toAbelianVarietyFunctor.map (AbelianScheme.ofAbelianVariety A).frobenius)

/-- The underlying scheme map of the abelian variety Frobenius is the `Nat.card K`-power
scheme Frobenius. -/
@[simp]
theorem toSchemeHom_frobenius (A : AbelianVariety K) :
    Hom.toSchemeHom A.frobenius.toHom =
      Scheme.qPowerFrobenius K A.toOver.hom _ (FiniteField.natCard_eq_ringChar_pow_log K) := by
  let f := (AbelianScheme.ofAbelianVariety A).frobenius
  -- The functor's object map identifies the abelian scheme associated to `A` with `A`.
  -- Applying the projection lemmas as terms lets elaboration unfold that identification.
  exact (congrArg Hom.toSchemeHom (End.toHom_ofHom (A := A)
    (AbelianScheme.toAbelianVarietyFunctor.map f))).trans <|
    (congrArg Over.Hom.left (AbelianScheme.toOverHom_toAbelianVarietyFunctor_map f)).trans <|
    AbelianScheme.frobenius_toOverHom_left (AbelianScheme.ofAbelianVariety A)

/-- Frobenius is natural with respect to homomorphisms of abelian varieties over the same
finite field. -/
@[reassoc]
theorem frobenius_naturality {A B : AbelianVariety K} (f : A ⟶ B) :
    A.frobenius.toHom ≫ f = f ≫ B.frobenius.toHom := by
  apply Hom.ext
  simp only [Hom.toSchemeHom_comp, toSchemeHom_frobenius]
  exact Scheme.qPowerFrobenius_naturality K _ _ _ _ _

/-- Frobenius is central in the endomorphism ring over the finite base field. -/
theorem frobenius_mem_center (A : AbelianVariety K) : A.frobenius ∈ Subring.center (End A) := by
  refine Subring.mem_center_iff.mpr fun f ↦ End.toHom_injective ?_
  simpa only [End.toHom_mul] using frobenius_naturality f.toHom

/-- The Frobenius of a product acts by the Frobenius of each factor. -/
theorem toHom_frobenius_prod (A B : AbelianVariety K) :
    (prod A B).frobenius.toHom =
      prod.lift (prod.fst A B ≫ A.frobenius.toHom) (prod.snd A B ≫ B.frobenius.toHom) := by
  apply prod.hom_ext
  · rw [prod.lift_fst, frobenius_naturality]
  · rw [prod.lift_snd, frobenius_naturality]

/-- Frobenius is an isogeny, with surjectivity and quasi-finiteness coming from its
underlying universal homeomorphism. -/
theorem isIsogeny_frobenius (A : AbelianVariety K) : IsIsogeny A.frobenius.toHom := by
  have : IsUniversalHomeomorphism (Hom.toSchemeHom A.frobenius.toHom) := by
    rw [toSchemeHom_frobenius, Scheme.qPowerFrobenius_eq_iterated]
    infer_instance
  exact (isIsogeny_iff _).mpr ⟨IsFinite.of_isProper_of_locallyQuasiFinite _, inferInstance⟩

/-- The underlying scheme morphism of the `n`-th power of the arithmetic Frobenius is
the `a * n`-fold absolute Frobenius, where the base field has cardinality `p ^ a`. -/
theorem toSchemeHom_frobenius_pow (A : AbelianVariety K) (n : ℕ) {p : ℕ}
    [Fact p.Prime] [CharP K p] (a : ℕ) (ha : Nat.card K = p ^ a) :
    Hom.toSchemeHom (A.frobenius ^ n).toHom =
      A.toScheme.iterateFrobenius p
        (Scheme.natCast_eq_zero_of_hom A.toOver.hom
          (Scheme.natCast_spec_eq_zero (CommRingCat.of K))) (a * n) := by
  have hp := ringChar.eq K p
  subst p
  have hprime := CharP.prime_ringChar K
  obtain rfl : a = Nat.log (ringChar K) (Nat.card K) :=
    pow_right_injective₀ hprime.pos hprime.ne_one
      (ha.symm.trans (FiniteField.natCard_eq_ringChar_pow_log K))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.toHom_mul, Hom.toSchemeHom_comp, ih, toSchemeHom_frobenius,
      Scheme.qPowerFrobenius_eq_iterated, Nat.mul_succ, Scheme.iterateFrobenius_add]

/-- Over a finite extension of degree `r`, arithmetic Frobenius is the base change
of the `r`-th power of the original Frobenius. -/
theorem frobenius_baseChange (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    [Finite L] :
    (A.baseChange L).frobenius = End.baseChange A L (A.frobenius ^ Module.finrank K L) := by
  have : CharP L (ringChar K) := charP_of_injective_algebraMap (algebraMap K L).injective _
  let a := Nat.log (ringChar K) (Nat.card K)
  have ha : Nat.card K = ringChar K ^ a := FiniteField.natCard_eq_ringChar_pow_log K
  have hL : Nat.card L = ringChar K ^ (a * Module.finrank K L) := by
    rw [Module.natCard_eq_pow_finrank (K := K), pow_mul, ← ha]
  apply End.toHom_injective
  rw [End.toHom_baseChange]
  apply Hom.ext
  apply (A.isPullback_baseChangeπ L).hom_ext
  · rw [(isPullback_toSchemeHom_baseChange _ L).w,
      ← pow_one (A.baseChange L).frobenius, toSchemeHom_frobenius_pow _ 1 _ hL,
      Nat.mul_one, toSchemeHom_frobenius_pow _ _ a ha]
    exact Scheme.iterateFrobenius_naturality _ _ _ _
  · rw [Hom.toSchemeHom_comp_hom, Hom.toSchemeHom_comp_hom]

end TauCeti.AlgebraicGeometry.AbelianVariety
