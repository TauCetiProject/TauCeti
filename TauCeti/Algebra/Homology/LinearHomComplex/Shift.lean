/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual

/-!
# Linear Hom complexes of shifted complexes

Let `K` and `L` be cochain complexes in an `R`-linear category. Shifting the source or the
target of the `R`-linear Hom complex `Hom(K, L)` shifts the Hom complex itself:
`Hom(K⟦a⟧, L) ≅ Hom(K, L)⟦-a⟧` and `Hom(K, L⟦a⟧) ≅ Hom(K, L)⟦a⟧`. In degree `n` these are
Mathlib's identifications of cochains `Cochain.leftShift` and `Cochain.rightShift`, which carry
signs: a cochain `γ` of `Hom(K, L)` of degree `n - a` becomes the cochain of `Hom(K⟦a⟧, L)` of
degree `n` whose components are `(-1)^(a n + a (a - 1) / 2)` times those of `γ`, and the
identification for the target involves no sign. These signs make the identifications commute
with the differentials, since the differential of a shift `M⟦a⟧` is `(-1)^a` times that of `M`.

Applied to the dual complex `K∨ = Hom(K, R)` (`CochainComplex.linearDual`) of a complex of
modules, the first identification is the **dual-shift comparison** `(K⟦a⟧)∨ ≅ K∨⟦-a⟧`. On a
linear form `f` on `K^(p + a)`, viewed in degree `n = -p` of `K∨⟦-a⟧`, its inverse is
multiplication by `(-1)^(a n + a (a - 1) / 2)`
(`CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply`). For the shift by
one this is the sign `(-1)^n` in degree `n`
(`CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_one_inv_f_apply`): the dual of
`K[1]` is identified with `K∨[-1]` by `+1` in even and `-1` in odd degrees, and the identity on
forms is not a morphism of complexes, as the two differentials have opposite signs. The
corresponding comparison for mapping cones, which for `Z = R` identifies `(Cone f)∨` with the
mapping cocone `Cone(f∨)⟦-1⟧` of the transpose, is `TauCeti.linearHomComplexMappingConePrecompIso`.

## Main definitions

* `TauCeti.linearHomComplexLeftShiftIso`: `Hom(K⟦a⟧, L) ≅ Hom(K, L)⟦b⟧` for `a + b = 0`.
* `TauCeti.linearHomComplexRightShiftIso`: `Hom(K, L⟦a⟧) ≅ Hom(K, L)⟦a⟧`.
* `CochainComplex.shiftLinearDualShiftIso`: for `n = n' + 2 a`, the comparison
  `(K∨⟦-n⟧)⟦a⟧ ≅ (K⟦a⟧)∨⟦-n'⟧` of the targets of the adjoints of a dimension-`n` pairing on `K`
  and of its shift to `K⟦a⟧`, which multiplies forms of degree `p` by `(-1)^(a p)`
  (`CochainComplex.linearDualXEquiv_shiftLinearDualShiftIso_hom_f_apply`).

## Main results

* `TauCeti.linearHomComplexLeftShiftIso_hom_naturality_source`,
  `TauCeti.linearHomComplexLeftShiftIso_hom_naturality_target`,
  `TauCeti.linearHomComplexRightShiftIso_hom_naturality_source` and
  `TauCeti.linearHomComplexRightShiftIso_hom_naturality_target`: both identifications are natural
  in the source and the target, so that they commute with morphisms and isomorphisms of cochain
  complexes.
* `CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply` and
  `CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_hom_f_apply`: the dual-shift
  comparison and its inverse on linear forms, and
  `CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_one_inv_f_apply`: its sign
  `(-1)^n` in degree `n` for the shift by one.

## References

* A. Abdurrahman, A. Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
  (mod squares)*, arXiv:2303.13436v1, Appendix A.1–A.2, for the sign `(-1)^q` in degree `q` of
  the comparison of `(C[1])∨` with `C∨[-1]`.
* Joël Riou's `CochainComplex.HomComplex.Cochain.leftShift`,
  `CochainComplex.HomComplex.Cochain.rightShift` and their differentials `δ_leftShift` and
  `δ_rightShift` in `Mathlib/Algebra/Homology/HomotopyCategory/HomComplexShift.lean`.
-/

public section

noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace TauCeti

universe v u w

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

section LeftShift

variable (K L : CochainComplex C ℤ) (a : ℤ)

/-- **Shifting the source of a Hom complex.** For `a + b = 0`, the `R`-linear Hom complex out of
the shift `K⟦a⟧` is the shift by `b` of the Hom complex out of `K`. In degree `n` the inverse
sends a cochain `γ` of degree `n + b` from `K` to the cochain `Cochain.leftShift γ a n` from
`K⟦a⟧`, whose components are those of `γ` multiplied by `(-1)^(a n + a (a - 1) / 2)`
(`TauCeti.linearHomComplexLeftShiftIso_inv_f_apply`). The shift `b` is a separate argument so
that for `a = -n` the target can be written `Hom(K, L)⟦n⟧` rather than `Hom(K, L)⟦-(-n)⟧`. -/
def linearHomComplexLeftShiftIso (b : ℤ) (h : a + b = 0) :
    linearHomComplex R (K⟦a⟧) L ≅ (linearHomComplex R K L)⟦b⟧ :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.leftShiftLinearEquiv R K L (n + b) a n (by omega)).toModuleIso)
    (by
      rintro n m rfl
      ext γ
      dsimp only [LinearEquiv.toModuleIso]
      obtain rfl : b = -a := by omega
      simpa [Int.negOnePow_neg] using Cochain.δ_leftShift γ a n (n + 1) _ (n + 1 + -a) _)).symm

variable {K L a} {b : ℤ} {h : a + b = 0}

/-- The inverse of `TauCeti.linearHomComplexLeftShiftIso` in degree `n` is Mathlib's
`Cochain.leftShift`. -/
@[simp]
theorem linearHomComplexLeftShiftIso_inv_f_apply (n : ℤ)
    (γ : ((linearHomComplex R K L)⟦b⟧).X n) :
    dsimp% only [linearHomComplex_X, shiftFunctor_obj_X']
      ((linearHomComplexLeftShiftIso R K L a b h).inv.f n).hom γ =
        Cochain.leftShift (n := n + b) γ a n (by omega) :=
  (rfl)

/-- The forward map of `TauCeti.linearHomComplexLeftShiftIso` in degree `n` is Mathlib's
`Cochain.leftUnshift`. -/
@[simp]
theorem linearHomComplexLeftShiftIso_hom_f_apply (n : ℤ)
    (γ : (linearHomComplex R (K⟦a⟧) L).X n) :
    dsimp% only [linearHomComplex_X, shiftFunctor_obj_X']
      ((linearHomComplexLeftShiftIso R K L a b h).hom.f n).hom γ =
        Cochain.leftUnshift (n' := n) γ (n + b) (by omega) :=
  (rfl)

variable (a b h)

/-- The identification `Hom(K⟦a⟧, L) ≅ Hom(K, L)⟦-a⟧` is natural in the source `K`: it
intertwines precomposition by `φ⟦a⟧'` with the shift of precomposition by `φ`. -/
@[reassoc]
theorem linearHomComplexLeftShiftIso_hom_naturality_source {K₁ K₂ : CochainComplex C ℤ}
    (φ : K₁ ⟶ K₂) (L : CochainComplex C ℤ) :
    linearHomComplexPrecomp R (φ⟦a⟧') L ≫ (linearHomComplexLeftShiftIso R K₁ L a b h).hom =
      (linearHomComplexLeftShiftIso R K₂ L a b h).hom ≫
        (linearHomComplexPrecomp R φ L)⟦b⟧' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n γ : 3
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at γ
  simp only [HomologicalComplex.comp_f, shiftFunctor_obj_X', linearHomComplex_X, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, linearHomComplexLeftShiftIso_inv_f_apply,
    linearHomComplexPrecomp_f_apply, shiftFunctor_map_f']
  ext p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.leftShift_v γ a n (by omega) p q hpq (p + a) (by omega),
    Cochain.leftShift_v _ a n (by omega) p q hpq (p + a) (by omega)]
  simp

/-- The identification `Hom(K⟦a⟧, L) ≅ Hom(K, L)⟦-a⟧` is natural in the target `L`. -/
@[reassoc]
theorem linearHomComplexLeftShiftIso_hom_naturality_target (K : CochainComplex C ℤ)
    {L₁ L₂ : CochainComplex C ℤ} (ψ : L₁ ⟶ L₂) :
    linearHomComplexPostcomp R (K⟦a⟧) ψ ≫ (linearHomComplexLeftShiftIso R K L₂ a b h).hom =
      (linearHomComplexLeftShiftIso R K L₁ a b h).hom ≫
        (linearHomComplexPostcomp R K ψ)⟦b⟧' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n γ : 3
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at γ
  simp only [HomologicalComplex.comp_f, shiftFunctor_obj_X', linearHomComplex_X, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, linearHomComplexLeftShiftIso_inv_f_apply,
    linearHomComplexPostcomp_f_apply, shiftFunctor_map_f',
    Cochain.leftShift_comp_zero_cochain]

end LeftShift

section RightShift

variable (K L : CochainComplex C ℤ) (a : ℤ)

/-- **Shifting the target of a Hom complex.** The `R`-linear Hom complex into the shift `L⟦a⟧`
is the shift by `a` of the Hom complex into `L`. In degree `n` the inverse sends a cochain `γ`
of degree `n + a` into `L` to the cochain `Cochain.rightShift γ a n` into `L⟦a⟧`, which has the
same components as `γ` (`TauCeti.linearHomComplexRightShiftIso_inv_f_apply`). -/
def linearHomComplexRightShiftIso :
    linearHomComplex R K (L⟦a⟧) ≅ (linearHomComplex R K L)⟦a⟧ :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.rightShiftLinearEquiv R K L (n + a) a n rfl).toModuleIso)
    (by
      rintro n m rfl
      ext γ
      dsimp only [LinearEquiv.toModuleIso]
      simpa using Cochain.δ_rightShift γ a n (n + 1) _ (n + 1 + a) _)).symm

variable {K L a}

/-- The inverse of `TauCeti.linearHomComplexRightShiftIso` in degree `n` is Mathlib's
`Cochain.rightShift`. -/
@[simp]
theorem linearHomComplexRightShiftIso_inv_f_apply (n : ℤ)
    (γ : ((linearHomComplex R K L)⟦a⟧).X n) :
    dsimp% only [linearHomComplex_X, shiftFunctor_obj_X']
      ((linearHomComplexRightShiftIso R K L a).inv.f n).hom γ =
        Cochain.rightShift (n := n + a) γ a n rfl :=
  (rfl)

/-- The forward map of `TauCeti.linearHomComplexRightShiftIso` in degree `n` is Mathlib's
`Cochain.rightUnshift`. -/
@[simp]
theorem linearHomComplexRightShiftIso_hom_f_apply (n : ℤ)
    (γ : (linearHomComplex R K (L⟦a⟧)).X n) :
    dsimp% only [linearHomComplex_X, shiftFunctor_obj_X']
      ((linearHomComplexRightShiftIso R K L a).hom.f n).hom γ =
        Cochain.rightUnshift (n' := n) γ (n + a) rfl :=
  (rfl)

variable (a)

/-- The identification `Hom(K, L⟦a⟧) ≅ Hom(K, L)⟦a⟧` is natural in the source `K`. -/
@[reassoc]
theorem linearHomComplexRightShiftIso_hom_naturality_source {K₁ K₂ : CochainComplex C ℤ}
    (φ : K₁ ⟶ K₂) (L : CochainComplex C ℤ) :
    linearHomComplexPrecomp R φ (L⟦a⟧) ≫ (linearHomComplexRightShiftIso R K₁ L a).hom =
      (linearHomComplexRightShiftIso R K₂ L a).hom ≫
        (linearHomComplexPrecomp R φ L)⟦a⟧' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n γ : 3
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at γ
  simp only [HomologicalComplex.comp_f, shiftFunctor_obj_X', linearHomComplex_X, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, linearHomComplexRightShiftIso_inv_f_apply,
    linearHomComplexPrecomp_f_apply, shiftFunctor_map_f']
  ext p q hpq
  simp [Cochain.rightShift_v _ a n _ p q hpq (p + (n + a)) rfl]

/-- The identification `Hom(K, L⟦a⟧) ≅ Hom(K, L)⟦a⟧` is natural in the target `L`: it
intertwines postcomposition by `ψ⟦a⟧'` with the shift of postcomposition by `ψ`. -/
@[reassoc]
theorem linearHomComplexRightShiftIso_hom_naturality_target (K : CochainComplex C ℤ)
    {L₁ L₂ : CochainComplex C ℤ} (ψ : L₁ ⟶ L₂) :
    linearHomComplexPostcomp R K (ψ⟦a⟧') ≫ (linearHomComplexRightShiftIso R K L₂ a).hom =
      (linearHomComplexRightShiftIso R K L₁ a).hom ≫
        (linearHomComplexPostcomp R K ψ)⟦a⟧' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n γ : 3
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at γ
  simp only [HomologicalComplex.comp_f, shiftFunctor_obj_X', linearHomComplex_X, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, linearHomComplexRightShiftIso_inv_f_apply,
    linearHomComplexPostcomp_f_apply, shiftFunctor_map_f']
  ext p q hpq
  simp [Cochain.rightShift_v _ a n _ p q hpq (p + (n + a)) rfl,
    HomologicalComplex.XIsoOfEq_inv_naturality]

end RightShift

end TauCeti

namespace CochainComplex

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℤ}

/-- **The dual-shift comparison on linear forms.** The inverse of the comparison
`(K⟦a⟧)∨ ≅ K∨⟦-a⟧` (`TauCeti.linearHomComplexLeftShiftIso`) sends a form `f` on `K^(p + a)`,
of degree `n` of `K∨⟦-a⟧`, to `(-1)^(a n + a (a - 1) / 2) f`, a form on `(K⟦a⟧)^p`. -/
theorem linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply (a : ℤ) {p n : ℤ}
    (h : p + n = 0) (f : ((linearDual R K)⟦-a⟧).X n) (x : (K⟦a⟧).X p) :
    linearDualXEquiv (K⟦a⟧) h
        (((TauCeti.linearHomComplexLeftShiftIso R K _ a (-a) (add_neg_cancel a)).inv.f n).hom
          f) x =
      (a * n + a * (a - 1) / 2).negOnePow •
        linearDualXEquiv K (p := p + a) (show p + a + (n + -a) = 0 by omega) f x := by
  rw [linearDualXEquiv_apply, linearDualXEquiv_apply,
    TauCeti.linearHomComplexLeftShiftIso_inv_f_apply]
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at f
  simp only [Cochain.toSingleEquiv_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    Cochain.leftShift_v f a n (by omega) p 0 h (p + a) (by omega)]
  simp

/-- The forward map of the comparison `(K⟦a⟧)∨ ≅ K∨⟦-a⟧` (`TauCeti.linearHomComplexLeftShiftIso`)
sends a form `g` on `(K⟦a⟧)^p`, of degree `n`, to `(-1)^(a n + a (a - 1) / 2) g`, a form on
`K^(p + a)`. -/
theorem linearDualXEquiv_linearHomComplexLeftShiftIso_hom_f_apply (a : ℤ) {p n : ℤ}
    (h : p + n = 0) (g : (linearDual R (K⟦a⟧)).X n) (x : K.X (p + a)) :
    linearDualXEquiv K (p := p + a) (show p + a + (n + -a) = 0 by omega)
        (((TauCeti.linearHomComplexLeftShiftIso R K _ a (-a) (add_neg_cancel a)).hom.f n).hom
          g) x =
      (a * n + a * (a - 1) / 2).negOnePow • linearDualXEquiv (K⟦a⟧) h g x := by
  have key := linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply a h
    (((TauCeti.linearHomComplexLeftShiftIso R K _ a (-a) (add_neg_cancel a)).hom.f n).hom g) x
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
    HomologicalComplex.id_f, ModuleCat.id_apply] at key
  rw [key, smul_smul, Int.units_mul_self, one_smul]

/-- **The dual-shift comparison in the shift by one.** The inverse of the comparison
`(K⟦1⟧)∨ ≅ K∨⟦-1⟧` multiplies a linear form of degree `n` by `(-1)^n`. -/
theorem linearDualXEquiv_linearHomComplexLeftShiftIso_one_inv_f_apply {p n : ℤ}
    (h : p + n = 0) (f : ((linearDual R K)⟦-1⟧).X n) (x : (K⟦1⟧).X p) :
    linearDualXEquiv (K⟦1⟧) h
        (((TauCeti.linearHomComplexLeftShiftIso R K _ 1 (-1) (add_neg_cancel 1)).inv.f n).hom
          f) x =
      n.negOnePow •
        linearDualXEquiv K (p := p + 1) (show p + 1 + (n + -1) = 0 by omega) f x := by
  simpa using linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply 1 h f x

variable (K) in
/-- **The dual-shift comparison for shifted duals.** For `n = n' + 2 a`, the identification
`(K∨⟦-n⟧)⟦a⟧ ≅ (K⟦a⟧)∨⟦-n'⟧`. It is assembled from the dual-shift comparison
`TauCeti.linearHomComplexLeftShiftIso` and the additivity of shifts, normalized by the sign
`(-1)^(a n' + a (a - 1) / 2)` so that in degree `p` it multiplies forms by `(-1)^(a p)`
(`CochainComplex.linearDualXEquiv_shiftLinearDualShiftIso_hom_f_apply`). -/
def shiftLinearDualShiftIso {n : ℤ} (a n' : ℤ) (hn : n = n' + 2 * a) :
    ((linearDual R K)⟦-n⟧)⟦a⟧ ≅ (linearDual R (K⟦a⟧))⟦-n'⟧ :=
  (a * n' + a * (a - 1) / 2).negOnePow •
    ((CategoryTheory.shiftFunctorAdd' _ (-n) a (a - n) (by omega)).symm.app (linearDual R K) ≪≫
      (CategoryTheory.shiftFunctorAdd' _ (-a) (-n') (a - n) (by omega)).app (linearDual R K) ≪≫
      (CategoryTheory.shiftFunctor _ (-n')).mapIso
        (TauCeti.linearHomComplexLeftShiftIso R K _ a (-a) (add_neg_cancel a)).symm)

/-- The comparison `(K∨⟦-n⟧)⟦a⟧ ≅ (K⟦a⟧)∨⟦-n'⟧` multiplies a form on `K^(q + a)`, of degree `p`,
by `(-1)^(a p)`. -/
theorem linearDualXEquiv_shiftLinearDualShiftIso_hom_f_apply {n a n' : ℤ} (hn : n = n' + 2 * a)
    {p q : ℤ} (h : q + (p + -n') = 0) (f : (((linearDual R K)⟦-n⟧)⟦a⟧).X p) (x : (K⟦a⟧).X q) :
    linearDualXEquiv (K⟦a⟧) h (((shiftLinearDualShiftIso K a n' hn).hom.f p).hom f) x =
      (a * p).negOnePow • linearDualXEquiv K (p := q + a) (n := p + a + -n) (by omega) f x := by
  simp only [shiftLinearDualShiftIso, Preadditive.smul_iso_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Functor.mapIso_hom, HomologicalComplex.comp_f,
    HomologicalComplex.units_smul_f_apply, ModuleCat.hom_smul, ModuleCat.hom_comp,
    LinearMap.smul_apply, LinearMap.comp_apply, map_zsmul_unit, shiftFunctor_map_f',
    linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply a h, shiftFunctorAdd'_hom_app_f',
    shiftFunctorAdd'_inv_app_f', smul_smul, ← Int.negOnePow_add]
  -- `simp` does not fire on these two `XIsoOfEq` transports, so they are rewritten explicitly.
  rw [linearDualXEquiv_XIsoOfEq_hom_apply, linearDualXEquiv_XIsoOfEq_hom_apply]
  -- The two signs multiply to `(-1)^(a p + a (a - 1))`, and `a (a - 1)` is even.
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨a * (a - 1) / 2, by ring⟩

end CochainComplex
