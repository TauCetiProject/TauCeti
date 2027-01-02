/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.Algebra.Polynomial.Monomial

/-!
# The Čech conerve of a polynomial ring

Let `A` be a commutative ring. The polynomial rings `A[z₀, …, zₙ]` form a cosimplicial ring
`TauCeti.CommRingCat.mvPolynomialCosimplicial A`, on which a monotone map `g` acts by
`zᵢ ↦ z_{g i}`. It is the Čech conerve, or Amitsur complex, of the map `A → A[z]`: its term in
degree `n` is the `(n + 1)`-fold tensor power of `A[z]` over `A`, with the variable of the `i`-th
factor corresponding to `zᵢ`.

## Main definitions

* `TauCeti.CommRingCat.mvPolynomialCosimplicial A`: the cosimplicial ring `[n] ↦ A[z₀, …, zₙ]`.
* `TauCeti.CommRingCat.cechConervePolynomialIso A`: its identification with Mathlib's Čech conerve
  of `A → A[z]`.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.CommRingCat

open _root_.CommRingCat

variable (A : Type u) [CommRing A]

/-- The cosimplicial ring `[n] ↦ A[z₀, …, zₙ]`, on which a monotone map `g` acts by
`zᵢ ↦ z_{g i}`. -/
noncomputable abbrev mvPolynomialCosimplicial : CosimplicialObject CommRingCat.{u} where
  obj n := .of (MvPolynomial (Fin (n.len + 1)) A)
  map g := ofHom (MvPolynomial.rename g.toOrderHom).toRingHom
  map_id n := by
    ext x <;> simp
  map_comp f g := by
    ext x <;> simp

/-- The inclusion `A[z] → A[z₀, …, zₙ]` of the `i`-th variable, compatible with the constants. -/
private lemma C_comp_eval₂RingHom (n : ℕ) (i : Fin (n + 1)) :
    ofHom (Polynomial.C : A →+* Polynomial A) ≫
        ofHom (Polynomial.eval₂RingHom (MvPolynomial.C (σ := Fin (n + 1))) (MvPolynomial.X i)) =
      ofHom MvPolynomial.C := by
  ext a
  simp

/-- In degree `n`, the wide pushout of `n + 1` copies of `A → A[z]` is `A[z₀, …, zₙ]`. -/
private noncomputable def widePushoutPolynomialIso (n : ℕ) :
    widePushout (of A) (fun _ : Fin (n + 1) ↦ of (Polynomial A)) (fun _ ↦ ofHom Polynomial.C) ≅
      of (MvPolynomial (Fin (n + 1)) A) where
  hom := WidePushout.desc (ofHom MvPolynomial.C)
    (fun i ↦ ofHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)))
    (C_comp_eval₂RingHom A n)
  inv := ofHom (MvPolynomial.eval₂Hom
    (WidePushout.head (fun _ : Fin (n + 1) ↦ ofHom (Polynomial.C : A →+* Polynomial A))).hom
    fun i ↦ (WidePushout.ι (fun _ : Fin (n + 1) ↦ ofHom (Polynomial.C : A →+* Polynomial A)) i).hom
      Polynomial.X)
  hom_inv_id := by
    refine WidePushout.hom_ext _ _ _ (fun i ↦ ?_) ?_
    · rw [WidePushout.ι_desc_assoc, Category.comp_id]
      refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) (by simp))
      simpa using congr($(WidePushout.arrow_ι
        (fun _ : Fin (n + 1) ↦ ofHom (Polynomial.C : A →+* Polynomial A)) i).hom a).symm
    · rw [WidePushout.head_desc_assoc, Category.comp_id]
      ext a
      simp
  inv_hom_id := by
    ext x <;> simp

/-- **The Čech conerve of `A → A[z]`** is the cosimplicial ring `[n] ↦ A[z₀, …, zₙ]`: in degree `n`,
the variable of the `i`-th copy of `A[z]` corresponds to `zᵢ`. -/
noncomputable def cechConervePolynomialIso :
    (Arrow.mk (ofHom (Polynomial.C : A →+* Polynomial A))).cechConerve ≅
      mvPolynomialCosimplicial A :=
  NatIso.ofComponents (fun n ↦ widePushoutPolynomialIso A n.len) fun {m n} g ↦ by
    -- Both sides are maps out of a wide pushout. Unfolding `Arrow.cechConerve`, instead of using
    -- `Arrow.cechConerve_map`, also exposes the wide pushouts in the types of the composites.
    dsimp only [Arrow.cechConerve, widePushoutPolynomialIso]
    refine WidePushout.hom_ext _ _ _ (fun i ↦ ?_) ?_
    · rw [WidePushout.ι_desc_assoc, WidePushout.ι_desc_assoc, WidePushout.ι_desc]
      exact CommRingCat.hom_ext (Polynomial.ringHom_ext (by simp) (by simp))
    · rw [WidePushout.head_desc_assoc, WidePushout.head_desc_assoc, WidePushout.head_desc]
      ext a
      simp

/-- The identification of the Čech conerve of `A → A[z]` with `A[z₀, …, zₙ]` sends the `i`-th copy
of `A[z]` into `A[z₀, …, zₙ]` by `z ↦ zᵢ`. -/
@[reassoc, simp]
theorem ι_cechConervePolynomialIso_hom_app (n : SimplexCategory) (i : Fin (n.len + 1)) :
    WidePushout.ι (fun _ ↦ ofHom (Polynomial.C : A →+* Polynomial A)) i ≫
        (cechConervePolynomialIso A).hom.app n =
      ofHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) := by
  simp [cechConervePolynomialIso, Arrow.cechConerve, widePushoutPolynomialIso]

/-- The identification of the Čech conerve of `A → A[z]` with `A[z₀, …, zₙ]` is the identity on
constants. -/
@[reassoc, simp]
theorem head_cechConervePolynomialIso_hom_app (n : SimplexCategory) :
    WidePushout.head (fun _ : Fin (n.len + 1) ↦ ofHom (Polynomial.C : A →+* Polynomial A)) ≫
        (cechConervePolynomialIso A).hom.app n =
      ofHom MvPolynomial.C := by
  simp [cechConervePolynomialIso, Arrow.cechConerve, widePushoutPolynomialIso]

end TauCeti.CommRingCat
