/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.BaseChange
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Completion
public import TauCeti.RingTheory.LambdaRing.Arithmetic.MvPolynomial

import TauCeti.RingTheory.DeltaRing.Completion

/-!
# Checks for étale algebras over `Λ`-rings

* For the toric `Λ`-ring `ℤ[T]`, there is no endomorphism of the pair `(ℤ[T], ℤ[T])` whose second
  component sends `T` to `T + 1`, although `T ↦ T + 1` is a ring automorphism.
* Morphisms `(A, A) ⟶ (A', A')` are the `Λ`-maps `A → A'`.
* The étale `ℤ`-algebra `ℤ[i, 1 / 2]` gives a pair over `ℤ`, and complex conjugation is an
  endomorphism of this pair. On the `3`-adic completion it is the Frobenius, since `3` is inert.
* Along the `Λ`-map `ℤ → ℤ[T]`, the pair `(ℤ, ℤ[i, 1 / 2])` has a base change to the toric ring.
-/

public section

noncomputable section

namespace TauCeti.EtalePairExamples

open ArithmeticLambdaStructure CategoryTheory DeltaRing EtaleLambdaPair

/-! ### The toric ring -/

/-- The toric `Λ`-ring `ℤ[T]`, with `ψ_n(T) = T ^ n`. It is perfectly covered. -/
abbrev toric : PerfectlyCoveredLambdaRingCat.{0} :=
  ⟨.of (int.mvPolynomial Unit), (isPerfectlyCovered_mvPolynomial_iff Unit).2 isPerfectlyCovered_int⟩

/-- No endomorphism of the pair `(ℤ[T], ℤ[T])` sends `T` to `T + 1`: comparing the values at
`T = 1` of `f(ψ_2(T)) = (T + 1) ^ 2` and `ψ_2(f(T)) = T ^ 2 + 1` gives `4 = 2`. -/
example (f : self.obj toric ⟶ self.obj toric) :
    f.alg (MvPolynomial.X () : MvPolynomial Unit ℤ) ≠
      (MvPolynomial.X () + 1 : MvPolynomial Unit ℤ) := fun hf ↦ by
  let g : ArithmeticLambdaHom (int.mvPolynomial Unit) (int.mvPolynomial Unit) := f.base.hom
  -- By definition, the algebra of `self.obj toric` is `ℤ[T]` over itself, so that `algebraMap` is
  -- the identity.
  have hg : g (MvPolynomial.X ()) = MvPolynomial.X () + 1 := (f.alg_algebraMap _).symm.trans hf
  have h := congrArg (MvPolynomial.eval fun _ ↦ 1) (g.map_adams 2 (MvPolynomial.X ()))
  simp [hg] at h

/-- Morphisms `(A, A) ⟶ (A', A')` are the `Λ`-maps `A → A'`. -/
example (A A' : PerfectlyCoveredLambdaRingCat.{0}) :
    (A ⟶ A') ≃ (self.obj A ⟶ self.obj A') :=
  selfFullyFaithful.homEquiv

/-! ### The Gaussian numbers with `2` inverted -/

open Polynomial in
/-- The polynomials `f = X ^ 2 + 1` and `g = 2`, which present `ℤ[i, 1 / 2]`. The derivative `2 X`
is invertible, since `2 X * (-X) + (X ^ 2 + 1) * 2 = 2`. -/
def gaussianPresentation : StandardEtalePair ℤ where
  f := X ^ 2 + 1
  monic_f := by monicity!
  g := 2
  cond := ⟨-X, 2, 1, by simp; ring⟩

/-- The étale `ℤ`-algebra `ℤ[i, 1 / 2]`. -/
def Gaussian : Type := gaussianPresentation.Ring

instance : CommRing Gaussian := inferInstanceAs (CommRing gaussianPresentation.Ring)

/-- The identity, as a ring isomorphism from the presentation to `Gaussian`. The two rings carry
different `ℤ`-algebra structures: the presentation that of a quotient of a polynomial ring over `ℤ`,
and `Gaussian` the canonical one of a ring. The declarations below use this isomorphism, and do not
unfold `Gaussian`. -/
def gaussianEquiv : gaussianPresentation.Ring ≃+* Gaussian :=
  RingEquiv.refl gaussianPresentation.Ring

instance : Algebra.Etale ℤ Gaussian := .of_equiv gaussianEquiv.toIntAlgEquiv

/-- The square root `i` of `-1`. -/
def i : Gaussian := gaussianEquiv gaussianPresentation.X

/-- The condition for `x` to be the image of `i` under a homomorphism out of `ℤ[i, 1 / 2]`: it is a
square root of `-1`, and `2` is invertible. -/
theorem hasMap_iff {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) :
    gaussianPresentation.HasMap x ↔ x ^ 2 = -1 ∧ IsUnit (2 : S) := by
  simp [StandardEtalePair.HasMap, gaussianPresentation, eq_neg_iff_add_eq_zero, map_ofNat]

theorem hasMap_i : gaussianPresentation.HasMap i :=
  -- By definition, `i` is the image of `X` under `gaussianEquiv`.
  gaussianPresentation.hasMap_X.map gaussianEquiv.toIntAlgEquiv.toAlgHom

theorem i_sq : i ^ 2 = -1 :=
  ((hasMap_iff i).1 hasMap_i).1

theorem hasMap_neg_i : gaussianPresentation.HasMap (-i) := by
  simpa [hasMap_iff] using hasMap_i

/-- Ring homomorphisms out of `ℤ[i, 1 / 2]` are determined by the image of `i`. -/
theorem ringHom_ext {S : Type} [CommRing S] {f g : Gaussian →+* S} (h : f i = g i) : f = g := by
  -- By definition, `i` is the image of `X` under `gaussianEquiv`.
  have H : (f.comp gaussianEquiv.toRingHom).toIntAlgHom =
      (g.comp gaussianEquiv.toRingHom).toIntAlgHom :=
    gaussianPresentation.hom_ext h
  ext x
  simpa using DFunLike.congr_fun H (gaussianEquiv.symm x)

/-- Complex conjugation on `ℤ[i, 1 / 2]`. -/
def conj : Gaussian →+* Gaussian :=
  (gaussianPresentation.lift (-i) hasMap_neg_i).toRingHom.comp gaussianEquiv.symm.toRingHom

@[simp]
theorem conj_i : conj i = -i := by
  simp [conj, i]

/-- The pair `(ℤ, ℤ[i, 1 / 2])`. -/
abbrev gaussianPair : EtaleLambdaPair.{0, 0} :=
  .of isPerfectlyCovered_int Gaussian

/-- Complex conjugation as an endomorphism of the pair `(ℤ, ℤ[i, 1 / 2])`. -/
def conjHom : gaussianPair ⟶ gaussianPair :=
  (homEquivOfInt Gaussian gaussianPair).symm conj

theorem conjHom_alg : conjHom.alg = conj :=
  homEquivOfInt_symm_apply_alg Gaussian gaussianPair conj

/-- Complex conjugation commutes with the Frobenius of the `3`-adic completion. This is an instance
of naturality, and is not part of the definition of a morphism. -/
example : (completion 3).map conjHom ≫ (completedFrobenius 3).app gaussianPair =
    (completedFrobenius 3).app gaussianPair ≫ (completion 3).map conjHom :=
  (completedFrobenius 3).naturality conjHom

/-- On `ℤ[i, 1 / 2]`, the Frobenius of the `3`-adic completion is complex conjugation. -/
theorem toCompletion_completedFrobenius :
    (toCompletion 3).app gaussianPair ≫ (completedFrobenius 3).app gaussianPair =
      CommRingCat.ofHom conj ≫ (toCompletion 3).app gaussianPair := by
  rw [toCompletion_app, completedFrobenius_app]
  refine CommRingCat.hom_ext <| ringHom_ext ?_
  -- By definition, the ring of `algFunctor.obj gaussianPair` is `Gaussian`, and a composite in
  -- `CommRingCat` is the composite of the ring homomorphisms.
  change (gaussianPair.isFrobeniusLift_adams_base 3).completedEtaleFrobenius Gaussian
    (algebraMap Gaussian _ i) = algebraMap Gaussian _ (conj i)
  rw [IsFrobeniusLift.completedEtaleFrobenius_algebraMap_of_pow_eq_one _ (n := 4)
    (R := Gaussian) (by decide) (by rw [pow_mul i 2 2, i_sq, neg_one_sq]), conj_i, pow_succ, i_sq,
    neg_one_mul]

/-- The Frobenius of the `3`-adic completion is the completion of complex conjugation. -/
example : (completedFrobenius 3).app gaussianPair = (completion 3).map conjHom := by
  rw [completedFrobenius_app]
  -- The completion of conjugation is a Frobenius lift, because it agrees with one on
  -- `ℤ[i, 1 / 2]`.
  refine CommRingCat.hom_ext (IsFrobeniusLift.eq_completedEtaleFrobenius _
    (Subsingleton.elim _ _) (isFrobeniusLift_adicCompletion_iff.mpr fun x ↦ ?_)).symm
  -- By definition, a composite in `CommRingCat` is the composite of the ring homomorphisms.
  have hx : (gaussianPair.isFrobeniusLift_adams_base 3).completedEtaleFrobenius Gaussian
      (algebraMap Gaussian _ x) = algebraMap Gaussian _ (conj x) := by
    have h := congr(($toCompletion_completedFrobenius).hom x)
    rwa [toCompletion_app, completedFrobenius_app] at h
  have h := ((gaussianPair.isFrobeniusLift_adams_base
    3).isFrobeniusLift_completedEtaleFrobenius Gaussian).dvd_sub_pow (algebraMap Gaussian _ x)
  rw [hx, ← conjHom_alg, ← completion_map_algebraMap 3 conjHom x] at h
  exact h

/-! ### Base change to the toric ring -/

/-- The `Λ`-map `ℤ → ℤ[T]`. -/
def intToToric : baseFunctor.obj gaussianPair ⟶ toric :=
  ⟨ArithmeticLambdaRingCat.ofHom (int.mvPolynomialC Unit)⟩

/-- The morphism from `(ℤ, ℤ[i, 1 / 2])` to its base change over the toric ring `ℤ[T]` is
cocartesian. -/
example : baseFunctor.IsStronglyCocartesian intToToric
    (gaussianPair.toBaseChange toric.property intToToric.hom) :=
  inferInstance

/-- The morphism from the toric pair `(ℤ[T], ℤ[T])` to its Adams twist sends `T` to `T ^ n`. -/
example (n : ℕ+) :
    ((toAdamsTwist n).app (self.obj toric)).base.hom (MvPolynomial.X () : MvPolynomial Unit ℤ) =
      (MvPolynomial.X () ^ (n : ℕ) : MvPolynomial Unit ℤ) := by
  rw [toAdamsTwist_app, toBaseChange_base]
  -- By definition, the base of `self.obj toric` is `ℤ[T]`, and `adams n` is given by `adamsHom n`.
  exact (congrFun ((int.mvPolynomial Unit).coe_adamsHom n) _).trans (int.mvPolynomial_adams_X n ())

end TauCeti.EtalePairExamples
