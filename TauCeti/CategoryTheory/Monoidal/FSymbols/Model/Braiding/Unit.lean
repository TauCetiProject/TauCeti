/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic

/-!
# The braiding of the F-symbol model with the unit

Let `X` be pre-R-symbols for F-symbols `P`. The isomorphism `V ⊗ 𝟙 ≅ 𝟙 ⊗ V` of the model given by
`X` is the canonical one, built from the unitors, exactly when `R^{au}_a = 1` for each grade `a` in
which `V` has a basis vector; the same holds for `𝟙 ⊗ V ≅ V ⊗ 𝟙` and `R^{ua}_a`. For R-symbols the
isomorphism is a braiding, so `R^{au}_a = R^{ua}_a = 1`: the hexagons imply this normalization.

## Main results

* `TauCeti.PreRSymbols.braiding_tensorUnit_right_iff` and
  `TauCeti.PreRSymbols.braiding_tensorUnit_left_iff`.
* `TauCeti.RSymbols.R_unit_right` and `TauCeti.RSymbols.R_unit_left`.
* `TauCeti.RSymbols.R_unit_right_eq` and `TauCeti.RSymbols.R_unit_left_eq`: the R-matrices with a
  unit label are the same for all R-symbols with the same fusion rules.
-/

public section

open CategoryTheory Matrix

open scoped MonoidalCategory

namespace TauCeti

universe u v

open FSymbols

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : FSymbols R N}

namespace PreRSymbols

variable (X : PreRSymbols P) (V : Model P.toPreFSymbols)

private theorem eq_default_of_unit (s : (𝟙_ (Model P.toPreFSymbols)).basis N.unit) :
    s = (default : (Model.simple P.toPreFSymbols N.unit).basis N.unit) :=
  Subsingleton.elim (α := (Model.simple P.toPreFSymbols N.unit).basis N.unit) _ _

/-! The monoidal structure of the model of F-symbols agrees with the one of the underlying
pre-F-symbols only up to unfolding. So the entries of the unitors are computed for pre-F-symbols,
and the proofs below compose equalities instead of rewriting with them. -/

private theorem leftUnitor_hom_comp_rightUnitor_inv_apply {P₀ : PreFSymbols R N} (V : Model P₀)
    {c : ι} (v v' : V.basis c) (s s' : (𝟙_ (Model P₀)).basis N.unit) (j : Fin (N.N N.unit c c))
    (i : Fin (N.N c N.unit c)) :
    ((λ_ V).hom ≫ (ρ_ V).inv) c (⟨N.unit, c, s, v, j⟩ : (𝟙_ (Model P₀) ⊗ V).basis c)
        (⟨c, N.unit, v', s', i⟩ : (V ⊗ 𝟙_ (Model P₀)).basis c) =
      if v = v' then 1 else 0 := by
  rw [Model.comp_apply, Model.leftUnitor_hom_apply, Model.rightUnitor_inv_apply,
    PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, Model.leftUnitorEquiv_apply]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff,
    Equiv.symm_apply_eq, id, Model.rightUnitorEquiv_apply]

private theorem rightUnitor_hom_comp_leftUnitor_inv_apply {P₀ : PreFSymbols R N} (V : Model P₀)
    {c : ι} (v v' : V.basis c) (s s' : (𝟙_ (Model P₀)).basis N.unit) (j : Fin (N.N c N.unit c))
    (i : Fin (N.N N.unit c c)) :
    ((ρ_ V).hom ≫ (λ_ V).inv) c (⟨c, N.unit, v, s, j⟩ : (V ⊗ 𝟙_ (Model P₀)).basis c)
        (⟨N.unit, c, s', v', i⟩ : (𝟙_ (Model P₀) ⊗ V).basis c) =
      if v = v' then 1 else 0 := by
  rw [Model.comp_apply, Model.rightUnitor_hom_apply, Model.leftUnitor_inv_apply,
    PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, Model.rightUnitorEquiv_apply]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff,
    Equiv.symm_apply_eq, id, Model.leftUnitorEquiv_apply]

/-- The isomorphism `V ⊗ 𝟙 ≅ 𝟙 ⊗ V` given by pre-R-symbols is the canonical one exactly when
`R^{au}_a = 1` for every grade `a` in which `V` has a basis vector. -/
theorem braiding_tensorUnit_right_iff :
    (X.braiding V (𝟙_ _)).hom = (ρ_ V).hom ≫ (λ_ V).inv ↔
      ∀ a, Nonempty (V.basis a) → X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1 := by
  have hiso := Iso.inv_eq_inv (X.braiding V (𝟙_ _)) (ρ_ V ≪≫ (λ_ V).symm)
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv] at hiso
  rw [← hiso]
  constructor
  · rintro h a ⟨v⟩
    have he := Model.congr_apply h a
      ⟨N.unit, a, (default : (Model.simple P.toPreFSymbols N.unit).basis N.unit), v, N.unitLeft a⟩
      ⟨a, N.unit, v, (default : (Model.simple P.toPreFSymbols N.unit).basis N.unit),
        N.unitRight a⟩
    have he' := ((X.braiding_inv_entry V (𝟙_ _) v v _ _ _ _).symm.trans he).trans
      (leftUnitor_hom_comp_rightUnitor_inv_apply V v v _ _ _ _)
    simpa using he'
  · intro h
    ext c ⟨u', a, s, v, j⟩ ⟨a', u'', v', s', i⟩
    obtain rfl := Model.eq_of_simple_basis s
    obtain rfl := Model.eq_of_simple_basis s'
    obtain rfl := N.eq_of_unit_left j
    obtain rfl := N.eq_of_unit_right i
    obtain rfl := Subsingleton.elim i (N.unitRight _)
    obtain rfl := Subsingleton.elim j (N.unitLeft _)
    obtain rfl := eq_default_of_unit s
    obtain rfl := eq_default_of_unit s'
    refine (X.braiding_inv_entry V (𝟙_ _) v v' _ _ _ _).trans
      (Eq.trans ?_ (leftUnitor_hom_comp_rightUnitor_inv_apply V v v' _ _ _ _).symm)
    rw [h _ ⟨v⟩]
    by_cases hv : v = v' <;> simp [hv]

/-- The isomorphism `𝟙 ⊗ V ≅ V ⊗ 𝟙` given by pre-R-symbols is the canonical one exactly when
`R^{ua}_a = 1` for every grade `a` in which `V` has a basis vector. -/
theorem braiding_tensorUnit_left_iff :
    (X.braiding (𝟙_ _) V).hom = (λ_ V).hom ≫ (ρ_ V).inv ↔
      ∀ a, Nonempty (V.basis a) → X.R N.unit a a (N.unitLeft a) (N.unitRight a) = 1 := by
  have hiso := Iso.inv_eq_inv (X.braiding (𝟙_ _) V) (λ_ V ≪≫ (ρ_ V).symm)
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv] at hiso
  rw [← hiso]
  constructor
  · rintro h a ⟨v⟩
    have he := Model.congr_apply h a
      ⟨a, N.unit, v, (default : (Model.simple P.toPreFSymbols N.unit).basis N.unit),
        N.unitRight a⟩
      ⟨N.unit, a, (default : (Model.simple P.toPreFSymbols N.unit).basis N.unit), v, N.unitLeft a⟩
    have he' := ((X.braiding_inv_entry (𝟙_ _) V _ _ v v _ _).symm.trans he).trans
      (rightUnitor_hom_comp_leftUnitor_inv_apply V v v _ _ _ _)
    simpa using he'
  · intro h
    ext c ⟨a, u', v, s, j⟩ ⟨u'', a', s', v', i⟩
    obtain rfl := Model.eq_of_simple_basis s
    obtain rfl := Model.eq_of_simple_basis s'
    obtain rfl := N.eq_of_unit_right j
    obtain rfl := N.eq_of_unit_left i
    obtain rfl := Subsingleton.elim j (N.unitRight _)
    obtain rfl := Subsingleton.elim i (N.unitLeft _)
    obtain rfl := eq_default_of_unit s
    obtain rfl := eq_default_of_unit s'
    refine (X.braiding_inv_entry (𝟙_ _) V _ _ v v' _ _).trans
      (Eq.trans ?_ (rightUnitor_hom_comp_leftUnitor_inv_apply V v v' _ _ _ _).symm)
    rw [h _ ⟨v⟩]
    by_cases hv : v = v' <;> simp [hv]

end PreRSymbols

namespace RSymbols

variable (Q : RSymbols P)

/-- R-symbols are normalized at the unit: `R^{au}_a = 1`. -/
@[simp]
theorem R_unit_right (a : ι) : Q.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1 :=
  let := Q.braidedCategory
  (Q.toPreRSymbols.braiding_tensorUnit_right_iff (Model.simple _ a)).mp
    (by rw [← Q.braidedCategory_braiding, braiding_tensorUnit_right]) a ⟨default⟩

/-- R-symbols are normalized at the unit: `R^{ua}_a = 1`. -/
@[simp]
theorem R_unit_left (a : ι) : Q.R N.unit a a (N.unitLeft a) (N.unitRight a) = 1 :=
  let := Q.braidedCategory
  (Q.toPreRSymbols.braiding_tensorUnit_left_iff (Model.simple _ a)).mp
    (by rw [← Q.braidedCategory_braiding, braiding_tensorUnit_left]) a ⟨default⟩

/-- The matrices `R^{au}`, for the unit label `u`, are the same for all R-symbols with the same
fusion rules, also for different F-symbols. -/
theorem R_unit_right_eq {P' : FSymbols R N} (X : RSymbols P) (Y : RSymbols P') (a : ι) :
    X.R a N.unit = Y.R a N.unit := by
  ext d i j
  obtain rfl := N.eq_of_unit_right i
  rw [Subsingleton.elim i (N.unitRight a), Subsingleton.elim j (N.unitLeft a), X.R_unit_right,
    Y.R_unit_right]

/-- The matrices `R^{ua}`, for the unit label `u`, are the same for all R-symbols with the same
fusion rules, also for different F-symbols. -/
theorem R_unit_left_eq {P' : FSymbols R N} (X : RSymbols P) (Y : RSymbols P') (a : ι) :
    X.R N.unit a = Y.R N.unit a := by
  ext d i j
  obtain rfl := N.eq_of_unit_left i
  rw [Subsingleton.elim i (N.unitLeft a), Subsingleton.elim j (N.unitRight a), X.R_unit_left,
    Y.R_unit_left]

end RSymbols

end TauCeti
