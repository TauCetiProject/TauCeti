/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal
public import TauCeti.Combinatorics.Young.Alcove

import TauCeti.LinearAlgebra.ExtendByZero

/-!
# Wenzl's seminormal representations on alcove paths

Let `K` be a field, `q : Kˣ` and `Q = q ^ 2`, and suppose that `Q` has quantum characteristic `l`:
the `Q`-integers `[d]_Q` vanish at `d = l` and not for `0 < d < l`. For `Q ≠ 1` this says that `Q`
is a primitive `l`-th root of unity; at `Q = 1` it says that `K` has characteristic `l`. The
uniform nonvanishing hypothesis of `TauCeti.TypeAHeckeAlgebra.seminormalRep` for a shape `μ`
with `n > l` cells then fails: it requires `[d]_Q ≠ 0` for every `0 < d < n`, whereas `[l]_Q = 0`.
This does not imply that a denominator vanishes for an axial distance occurring in that shape.

Following Wenzl, this file restricts the seminormal form to the standard tableaux whose path stays
in the `(k, l)` Young alcove (`TauCeti.StandardYoungTableau.IsHeckeAdmissible`), for arbitrary
`k` and `3 ≤ l`. It gives a representation `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep`
of `H_n(q)` on the functions on these tableaux. Two facts make this work.

* Along an admissible path, two labels at most two apart have contents less than `l` apart
  (`TauCeti.StandardYoungTableau.IsHeckeAdmissible.abs_labelContent_sub_lt`, for `3 ≤ l`), so
  every `Q`-integer that the relations divide by is nonzero
  (`TauCeti.TypeAHeckeAlgebra.additiveContent_labelContent_sub_ne_zero_of_isHeckeAdmissible`).
* Exchanging the labels `i` and `i + 1`, when the result is standard (`|d| ≠ 1` for axial
  distance `d`), leaves the alcove only at axial distance `l - 1`
  (`TauCeti.StandardYoungTableau.IsHeckeAdmissible.isHeckeAdmissible_swap_iff`). The pull
  coefficient `E(d) = seminormalOffDiag Q d`, multiplying the exchanged coordinate when
  evaluating at the admissible tableau, vanishes there:
  `E(l - 1) = Q [l]_Q [l - 2]_Q / [l - 1]_Q ^ 2 = 0`
  (`TypeAHeckeAlgebra.seminormalOffDiag_axialDistance_eq_zero_of_not_isHeckeAdmissible_swap`).
  Thus restriction to the admissible tableaux intertwines the ambient operators with the
  operators on functions on these tableaux.

The general construction `TauCeti.TypeAHeckeAlgebra.seminormalRepOn` then applies. The tableau
vectors diagonalize the Jucys–Murphy elements, with the same eigenvalues `[content]_Q` and
`Q ^ content` as in the generic seminormal form.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep`: Wenzl's representation of `H_n(q)` on the
  functions on the admissible standard tableaux of shape `μ`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep_T_apply`: the action of a generator.
* `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep_T_single_of_isHeckeAdmissible_swap` and
  `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep_T_single_of_not_isHeckeAdmissible_swap`: the
  action of a generator on a basis vector; the exchanged vector appears only when the exchanged
  path stays in the alcove.
* `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep_additiveJucysMurphy_apply` and
  `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep_jucysMurphy_apply`: the Jucys–Murphy
  eigenvalues.
* `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep_additiveJucysMurphy_single` and
  `TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep_jucysMurphy_single`: the basis vectors are
  Jucys–Murphy eigenvectors.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau

variable {K : Type*} [Field K] {μ : YoungDiagram} {k l : ℕ}

section Coefficients

variable {Q : K}

/-- Along a path in the `(k, l)` alcove, with `3 ≤ l` and `Q ≠ 0`, the `Q`-integers of the
content differences of labels at most two apart are nonzero as soon as `[d]_Q ≠ 0` for
`0 < d < l`. -/
theorem additiveContent_labelContent_sub_ne_zero_of_isHeckeAdmissible (hQ₀ : Q ≠ 0)
    (hQ : ∀ d : ℕ, 0 < d → d < l → additiveContent Q d ≠ 0) (hl : 3 ≤ l)
    {T : StandardYoungTableau μ} (hT : T.IsHeckeAdmissible k l) {a b : Fin μ.card} (hab : a < b)
    (hba : (b : ℕ) ≤ a + 2) :
    additiveContent Q (labelContent T.toTableau b - labelContent T.toTableau a) ≠ 0 := by
  have hne : labelContent T.toTableau b - labelContent T.toTableau a ≠ 0 :=
    sub_ne_zero.mpr (T.labelContent_ne_of_lt_of_le_add_two hab hba).symm
  have hlt : |labelContent T.toTableau b - labelContent T.toTableau a - 0| < l := by
    rw [sub_zero]
    exact hT.abs_labelContent_sub_lt hl hab hba
  rw [ne_eq, ← additiveContent_zero Q, additiveContent_inj hQ₀ hQ hlt]
  exact hne

/-- If `[l]_Q = 0`, exchanging the labels `i` and `i + 1` of an
admissible path can leave the alcove, provided the exchanged tableau is standard (`|d| ≠ 1`),
only where the pull coefficient `E(d) = seminormalOffDiag Q d` vanishes. This is the entry
multiplying the exchanged coordinate when evaluating at the admissible tableau, as required
for restriction of functions. The axial distance is then `l - 1`, and this entry is
`Q [l]_Q [l - 2]_Q / [l - 1]_Q ^ 2 = 0`. -/
theorem seminormalOffDiag_axialDistance_eq_zero_of_not_isHeckeAdmissible_swap
    (hQl : additiveContent Q l = 0)
    {T : StandardYoungTableau μ} (hT : T.IsHeckeAdmissible k l) (i : ℕ)
    (hi : i + 1 < μ.card) (h : |axialDistance T.toTableau i hi| ≠ 1)
    (hs : ¬ (T.swap i hi h).IsHeckeAdmissible k l) :
    seminormalOffDiag Q (axialDistance T.toTableau i hi) = 0 := by
  have hd : axialDistance T.toTableau i hi = l - 1 := by
    by_contra hd
    exact hs ((hT.isHeckeAdmissible_swap_iff i hi h).mpr hd)
  have h₀ := T.axialDistance_ne_zero i hi
  rw [hd] at h h₀
  have hl : 2 < l := by
    rw [ne_eq, abs_eq zero_le_one] at h
    omega
  by_cases hQ₀ : Q = 0
  · rw [hd, seminormalOffDiag_of_one_lt (by omega)]
    simp [hQ₀, seminormalDiag_def, zero_zpow _ (by omega : (l : ℤ) - 1 ≠ 0)]
  have hQ : additiveContent Q ((l : ℤ) - 1) ≠ 0 := by
    intro hz
    have hrec := additiveContent_add_one Q ((l : ℤ) - 1)
    rw [sub_add_cancel, hQl, hz, zero_add] at hrec
    exact zpow_ne_zero _ hQ₀ hrec.symm
  rw [hd, seminormalOffDiag_of_one_lt (by omega), add_seminormalDiag_mul_seminormalDiag_neg hQ,
    sub_add_cancel, hQl, mul_zero, zero_mul, zero_div]

end Coefficients

/-- **Wenzl's representation on alcove paths.** Let `q : Kˣ` and `Q = q ^ 2`, and suppose that
`[d]_Q ≠ 0` for `0 < d < l` and `[l]_Q = 0`, that is, `Q` is a primitive `l`-th root of unity, or
`Q = 1` and `K` has characteristic `l`. For `3 ≤ l`, the seminormal formulas of
`TauCeti.TypeAHeckeAlgebra.seminormalRep` define a representation of `H_n(q)`, `n = μ.card`, on the
functions on the standard tableaux of shape `μ` whose path stays in the `(k, l)` Young alcove
(`TauCeti.TypeAHeckeAlgebra.alcoveSeminormalRep_T_apply`). -/
noncomputable def alcoveSeminormalRep (q : Kˣ) (μ : YoungDiagram) (k l : ℕ) (hl : 3 ≤ l)
    (hQ : ∀ d : ℕ, 0 < d → d < l → additiveContent ((q : K) ^ 2) d ≠ 0)
    (hQl : additiveContent ((q : K) ^ 2) l = 0) :
    TypeAHeckeAlgebra K q μ.card →ₐ[K]
      Module.End K ({T : StandardYoungTableau μ // T.IsHeckeAdmissible k l} → K) :=
  seminormalRepOn q (Function.Embedding.subtype _)
    (fun x _ _ hab hba => by
      simp only [Function.Embedding.coe_subtype]
      exact additiveContent_labelContent_sub_ne_zero_of_isHeckeAdmissible
        (pow_ne_zero 2 q.ne_zero) hQ hl x.property hab hba)
    (fun x i hi h hs => by
      simp only [Function.Embedding.coe_subtype] at h hs ⊢
      exact seminormalOffDiag_axialDistance_eq_zero_of_not_isHeckeAdmissible_swap hQl
        x.property i hi h fun hT => hs ⟨⟨_, hT⟩, rfl⟩)

variable {q : Kˣ} {hl : 3 ≤ l}
  {hQ : ∀ d : ℕ, 0 < d → d < l → additiveContent ((q : K) ^ 2) d ≠ 0}
  {hQl : additiveContent ((q : K) ^ 2) l = 0}

/-- The alcove representation is the family representation for the admissible-tableau
subtype embedding. -/
theorem alcoveSeminormalRep_def :
    alcoveSeminormalRep q μ k l hl hQ hQl =
    seminormalRepOn q (Function.Embedding.subtype _)
      (fun x _ _ hab hba => by
        simp only [Function.Embedding.coe_subtype]
        exact additiveContent_labelContent_sub_ne_zero_of_isHeckeAdmissible
          (pow_ne_zero 2 q.ne_zero) hQ hl x.property hab hba)
      (fun x i hi h hs => by
        simp only [Function.Embedding.coe_subtype] at h hs ⊢
        exact seminormalOffDiag_axialDistance_eq_zero_of_not_isHeckeAdmissible_swap hQl
          x.property i hi h fun hT => hs ⟨⟨_, hT⟩, rfl⟩) :=
  (rfl)

/-- Changing the sign of `q` and precomposing with the sign twist preserves the alcove
representation. -/
theorem alcoveSeminormalRep_neg_negEquiv {hQ' hQl'} (x : TypeAHeckeAlgebra K q μ.card) :
    alcoveSeminormalRep (-q) μ k l hl hQ' hQl' (negEquiv K q μ.card x) =
      alcoveSeminormalRep q μ k l hl hQ hQl x := by
  rw [alcoveSeminormalRep_def, alcoveSeminormalRep_def]
  exact seminormalRepOn_neg_negEquiv (e := Function.Embedding.subtype _) x

open Classical in
/-- **The action of a generator on alcove paths.** With `Q = q ^ 2` and `d` the axial distance of
the labels `i` and `i + 1` in the admissible tableau `U`, the value of `T_i ψ` at `U` combines the
value of `ψ` at `U` and, when `|d| ≠ 1` and exchanging `i` and `i + 1` keeps the path in the
alcove, the value at the exchanged tableau, by the coefficients of the seminormal form. -/
theorem alcoveSeminormalRep_T_apply (i : Fin (μ.card - 1))
    (ψ : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l} → K)
    (U : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l}) :
    alcoveSeminormalRep q μ k l hl hQ hQl (T q i) ψ U = (↑q⁻¹ : K) *
      (seminormalDiag ((q : K) ^ 2) (axialDistance U.val.toTableau i (by omega)) * ψ U +
        if h : |axialDistance U.val.toTableau i (by omega)| = 1 then 0
        else if hs : (U.val.swap i (by omega) h).IsHeckeAdmissible k l then
          seminormalOffDiag ((q : K) ^ 2) (axialDistance U.val.toTableau i (by omega)) *
            ψ ⟨U.val.swap i (by omega) h, hs⟩
        else 0) := by
  rw [alcoveSeminormalRep_def]
  refine (seminormalRepOn_T_apply (e := Function.Embedding.subtype _) i ψ U).trans ?_
  simp only [Function.Embedding.coe_subtype]
  congr 2
  by_cases h : |axialDistance U.val.toTableau i (by omega)| = 1
  · simp only [h, ↓reduceDIte]
  simp only [h, ↓reduceDIte]
  by_cases hs : (U.val.swap i (by omega) h).IsHeckeAdmissible k l
  · simp only [hs, ↓reduceDIte]
    exact congrArg _
      (Function.ExtendByZero.linearMap_apply_of_injective K Subtype.val_injective ψ ⟨_, hs⟩)
  · simp only [hs, ↓reduceDIte]
    rw [Function.ExtendByZero.linearMap_apply_of_notMem_range K ψ, mul_zero]
    rintro ⟨V, hV⟩
    exact hs (hV ▸ V.property)

/-- **The additive Jucys–Murphy eigenvalues on alcove paths.** The additive Jucys–Murphy element
`L_i` multiplies the value of a function at the admissible tableau `U` by `[content i]_Q`, with
`content i` the content of the label `i` in `U`. -/
theorem alcoveSeminormalRep_additiveJucysMurphy_apply (i : Fin μ.card)
    (ψ : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l} → K)
    (U : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l}) :
    alcoveSeminormalRep q μ k l hl hQ hQl (additiveJucysMurphy q i) ψ U =
      additiveContent ((q : K) ^ 2) (labelContent U.val.toTableau i) * ψ U := by
  rw [alcoveSeminormalRep_def]
  refine (seminormalRepOn_additiveJucysMurphy_apply
    (e := Function.Embedding.subtype _) i ψ U).trans ?_
  simp only [Function.Embedding.coe_subtype]

/-- **The Jucys–Murphy eigenvalues on alcove paths.** The normalized Jucys–Murphy element `J_i`
multiplies the value of a function at the admissible tableau `U` by `Q ^ content i`, with
`content i` the content of the label `i` in `U`. -/
theorem alcoveSeminormalRep_jucysMurphy_apply (i : Fin μ.card)
    (ψ : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l} → K)
    (U : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l}) :
    alcoveSeminormalRep q μ k l hl hQ hQl (jucysMurphy q i) ψ U =
      ((q : K) ^ 2) ^ labelContent U.val.toTableau i * ψ U := by
  rw [alcoveSeminormalRep_def]
  refine (seminormalRepOn_jucysMurphy_apply (e := Function.Embedding.subtype _) i ψ U).trans ?_
  simp only [Function.Embedding.coe_subtype]

/-- **A generator on a basis vector of an alcove path**, when exchanging the labels `i` and
`i + 1` of `U` gives an admissible tableau: `T_i` sends the vector of `U` to a combination of the
vectors of `U` and of the exchanged tableau. -/
theorem alcoveSeminormalRep_T_single_of_isHeckeAdmissible_swap (i : Fin (μ.card - 1))
    (U : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l})
    (h : |axialDistance U.val.toTableau i (by omega)| ≠ 1)
    (hs : (U.val.swap i (by omega) h).IsHeckeAdmissible k l) :
    alcoveSeminormalRep q μ k l hl hQ hQl (T q i) (Pi.single U 1) =
      ((↑q⁻¹ : K) *
          seminormalDiag ((q : K) ^ 2) (axialDistance U.val.toTableau i (by omega))) •
          Pi.single U 1 +
        ((↑q⁻¹ : K) *
            seminormalOffDiag ((q : K) ^ 2) (-axialDistance U.val.toTableau i (by omega))) •
          Pi.single ⟨U.val.swap i (by omega) h, hs⟩ 1 := by
  rw [alcoveSeminormalRep_def]
  refine (seminormalRepOn_T_single_of_eq_swap (e := Function.Embedding.subtype _)
    (y := ⟨U.val.swap i (by omega) h, hs⟩) i h
    (by simp only [Function.Embedding.coe_subtype])).trans ?_
  simp only [Function.Embedding.coe_subtype]

/-- **A generator on a basis vector of an alcove path**, when exchanging the labels `i` and
`i + 1` of `U` does not give an admissible tableau. This includes the case where the exchange is
not standard (axial distance `1` or `-1`). Then the vector of `U` is an eigenvector of `T_i`. -/
theorem alcoveSeminormalRep_T_single_of_not_isHeckeAdmissible_swap (i : Fin (μ.card - 1))
    (U : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l})
    (hs : ∀ h : |axialDistance U.val.toTableau i (by omega)| ≠ 1,
      ¬ (U.val.swap i (by omega) h).IsHeckeAdmissible k l) :
    alcoveSeminormalRep q μ k l hl hQ hQl (T q i) (Pi.single U 1) =
      ((↑q⁻¹ : K) *
          seminormalDiag ((q : K) ^ 2) (axialDistance U.val.toTableau i (by omega))) •
          Pi.single U 1 := by
  rw [alcoveSeminormalRep_def]
  apply seminormalRepOn_T_single_of_swap_notMem_range (e := Function.Embedding.subtype _)
  simp only [Function.Embedding.coe_subtype]
  rintro h ⟨V, hV⟩
  exact hs h (hV ▸ V.property)

/-- The vector of an admissible tableau `U` is an eigenvector of the additive Jucys–Murphy element
`L_i`, of eigenvalue `[content i]_Q`. -/
theorem alcoveSeminormalRep_additiveJucysMurphy_single (i : Fin μ.card)
    (U : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l}) :
    alcoveSeminormalRep q μ k l hl hQ hQl (additiveJucysMurphy q i) (Pi.single U 1) =
      additiveContent ((q : K) ^ 2) (labelContent U.val.toTableau i) • Pi.single U 1 := by
  rw [alcoveSeminormalRep_def]
  refine (seminormalRepOn_additiveJucysMurphy_single
    (e := Function.Embedding.subtype _) i U).trans ?_
  simp only [Function.Embedding.coe_subtype]

/-- The vector of an admissible tableau `U` is an eigenvector of the Jucys–Murphy element `J_i`,
of eigenvalue `Q ^ content i`. -/
theorem alcoveSeminormalRep_jucysMurphy_single (i : Fin μ.card)
    (U : {T : StandardYoungTableau μ // T.IsHeckeAdmissible k l}) :
    alcoveSeminormalRep q μ k l hl hQ hQl (jucysMurphy q i) (Pi.single U 1) =
      (((q : K) ^ 2) ^ labelContent U.val.toTableau i) • Pi.single U 1 := by
  rw [alcoveSeminormalRep_def]
  refine (seminormalRepOn_jucysMurphy_single (e := Function.Embedding.subtype _) i U).trans ?_
  simp only [Function.Embedding.coe_subtype]

end TauCeti.TypeAHeckeAlgebra
