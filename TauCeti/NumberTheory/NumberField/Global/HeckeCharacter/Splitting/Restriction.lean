/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Index
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.ConjCompletion
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.IdeleCharacter
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Splitting characters on the maximal real subfield

Let `E` be a CM field with maximal totally real subfield `E⁺` and complex conjugation
`x ↦ conj x`, and let `υ` be a splitting character of `E` for a CM type `Φ`
(`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting`). This file proves that `υ` restricts on
the ideles of `E⁺` to the quadratic character of `E / E⁺`, and computes its local components at
the places of `E` fixed by conjugation.

On an idele `x` of `E⁺`, extended to `E`, the character `υ` takes the values `±1`, as `conj x = x`
and conjugation inverts `υ`. It is `1` on the principal ideles of `E⁺` and on the idele norms
`N_{E/E⁺}(y)`, which extend to `y · conj y`. By the second fundamental inequality the subgroup
`E⁺^× · N_{E/E⁺}(𝔸_E^×)` has index two
(`TauCeti.ClassFieldTheory.index_range_ideleClassNormMap_eq_two`), and `υ` is `-1` at the idele of
`E⁺` that is `-1` at a single real place. Hence `υ(x) = 1` exactly when
`x ∈ E⁺^× · N_{E/E⁺}(𝔸_E^×)`, that is, `υ` restricts to the quadratic character `η_{E/E⁺}`.

Let `w` be a finite place of `E` with `conj w = w`, over the place `v` of `E⁺`. For `δ ∈ E` with
`conj δ = -δ ≠ 0`, the square `δ² ∈ E⁺` is not a square in `E⁺_v`, so some `u ∈ E⁺_v^×` has Hilbert
symbol `(u, δ²)_v = -1`. The idele character `(·, δ²)` kills `E⁺^× · N_{E/E⁺}(𝔸_E^×)`, so the idele
concentrated at `v` with coordinate `u` lies outside it and `υ` is `-1` there. That idele extends
to the idele concentrated at `w`, as `w` is the only place above `v`. Finally the component of `υ`
at `w` is unramified and squares to `1`, so it is `-1` at every uniformizer of `E_w`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_ideleExtension_eq_one_iff`: on the
  ideles of `E⁺`, `υ` is `1` exactly on `E⁺^× · N_{E/E⁺}(𝔸_E^×)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_ideleExtension_eq_neg_one_iff`: on
  the ideles of `E⁺`, `υ` is `-1` exactly off `E⁺^× · N_{E/E⁺}(𝔸_E^×)`.
* `IsSplitting.exists_apply_ideleExtension_ofAdicCompletion_eq_neg_one`: if `conj w = w`, then
  `υ` is `-1` at an idele of `E⁺` concentrated at the place below `w`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finiteComponent_eq_neg_one`: if
  `conj w = w`, the component of `υ` at `w` is `-1` at every uniformizer of `E_w`.

## References

* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996), §1.

## Attribution

The statements follow `upsilon_eq_quadraticIdeleChar`, `exists_quadraticIdeleChar_eq_neg_one` and
`upsilon_atUniformizer_eq_neg_one` in `src/Lib/ClassField/Global/CMSplittingCharacters.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
Apache 2.0) at `bc0e48a9c6`. The proofs here are new: they use the index of the idele-class norm
group in place of the reciprocity map used there.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

section CMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Idele norms of a CM field.** Extended back to `E`, the idele norm `N_{E/E⁺}(y)` of an idele
`y` of the CM field `E` is `y · conj y`. -/
theorem ideleExtension_ideleNormMap_eq_mul_complexConj_smul (y : IdeleGroup (𝓞 E) E) :
    ideleExtension (maximalRealSubfield E) E (ideleNormMap (maximalRealSubfield E) E y) =
      y * complexConj E • y := by
  classical
  have hc := complexConj_ne_one E
  rw [ideleExtension_ideleNormMap,
    Algebra.IsQuadraticExtension.univ_eq_pair (maximalRealSubfield E) E hc,
    Finset.prod_pair hc.symm, ← idele_smul_def, ← idele_smul_def, one_smul]

/-- Complex conjugation fixes the ideles of a CM field `E` extended from its maximal real
subfield. -/
theorem complexConj_smul_ideleExtension (x : IdeleGroup (𝓞 (maximalRealSubfield E))
    (maximalRealSubfield E)) :
    complexConj E • ideleExtension (maximalRealSubfield E) E x =
      ideleExtension (maximalRealSubfield E) E x := by
  rw [idele_smul_def]
  exact Units.ext ((mem_range_ideleExtension_iff (maximalRealSubfield E) E).mp ⟨x, rfl⟩ _)

/-- A CM field `E` has an element `δ ≠ 0` with `conj δ = -δ`. -/
private theorem exists_ne_zero_complexConj_eq_neg : ∃ δ : E, δ ≠ 0 ∧ complexConj E δ = -δ := by
  obtain ⟨x, hx⟩ : ∃ x : E, complexConj E x ≠ x := by
    by_contra! h
    exact complexConj_ne_one E (AlgEquiv.ext h)
  refine ⟨x - complexConj E x, sub_ne_zero.mpr (Ne.symm hx), ?_⟩
  rw [map_sub, complexConj_apply_apply, neg_sub]

open HeightOneSpectrum in
/-- Let `w` be a finite place of the CM field `E` with `conj w = w`, lying over the place `v` of
`E⁺`. If `δ ∈ E` is nonzero with `conj δ = -δ`, then `δ² ∈ E⁺` is not a square in `E⁺_v`: a square
root in `E⁺_v` would be fixed by conjugation on `E_w`, while the square roots `±δ` are not. -/
private theorem not_isSquare_algebraMap_adicCompletion {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) {δ : E} (hδ : δ ≠ 0) (hconj : complexConj E δ = -δ)
    (b : maximalRealSubfield E) (hb : algebraMap (maximalRealSubfield E) E b = δ * δ) :
    ¬IsSquare (algebraMap (maximalRealSubfield E)
      ((w.under (𝓞 (maximalRealSubfield E))).adicCompletion (maximalRealSubfield E)) b) := by
  have hτ := valuation_complexConj_of_conjPlace_eq hw
  have hcoe (y : E) : (y : w.adicCompletion E) = algebraMap E (w.adicCompletion E) y := by
    rw [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply]
  -- conjugation on `E_w` fixes the image of `E⁺_v`, which is the closure of `E⁺`
  have hτι : (adicCompletionCongr w w _ hτ : w.adicCompletion E →+* w.adicCompletion E).comp
      (adicCompletionExtension (maximalRealSubfield E) E (w.under (𝓞 (maximalRealSubfield E))) w) =
      adicCompletionExtension (maximalRealSubfield E) E (w.under (𝓞 (maximalRealSubfield E))) w :=
    eq_adicCompletionExtension_of_continuous _ _ _ _
      ((continuous_adicCompletionCongr _).comp (continuous_adicCompletionExtension _ _ _ _))
      fun x ↦ by
        rw [RingHom.comp_apply, adicCompletionExtension_coe, RingHom.coe_coe, hcoe,
          adicCompletionCongr_algebraMap, AlgEquiv.coe_toRingEquiv,
          AlgEquiv.commutes]
  rintro ⟨s, hs⟩
  have hτs := DFunLike.congr_fun hτι s
  rw [RingHom.comp_apply, RingHom.coe_coe] at hτs
  have hd : adicCompletionExtension (maximalRealSubfield E) E
      (w.under (𝓞 (maximalRealSubfield E))) w s *
      adicCompletionExtension (maximalRealSubfield E) E (w.under (𝓞 (maximalRealSubfield E))) w s =
      algebraMap E (w.adicCompletion E) δ * algebraMap E (w.adicCompletion E) δ := by
    rw [← map_mul, ← hs, ← map_mul, ← hb]
    -- `algebraMap` into an adic completion is the coercion
    exact adicCompletionExtension_coe _ _ (w.under (𝓞 (maximalRealSubfield E))) w b
  have hτd : adicCompletionCongr w w _ hτ (algebraMap E (w.adicCompletion E) δ) =
      -algebraMap E (w.adicCompletion E) δ := by
    rw [adicCompletionCongr_algebraMap, AlgEquiv.coe_toRingEquiv, hconj, map_neg]
  have : CharZero (w.adicCompletion E) :=
    (RingHom.charZero_iff (algebraMap E (w.adicCompletion E)).injective).mp inferInstance
  have hd0 : algebraMap E (w.adicCompletion E) δ ≠ 0 := (map_ne_zero _).mpr hδ
  rcases mul_self_eq_mul_self_iff.mp hd with h | h <;> rw [h] at hτs
  · rw [hτd] at hτs
    exact hd0 (CharZero.eq_neg_self_iff.mp hτs.symm)
  · rw [map_neg, hτd, neg_neg] at hτs
    exact hd0 (CharZero.eq_neg_self_iff.mp hτs)

namespace HeckeCharacter.IsSplitting

variable {Φ : CMType E} {υ : HeckeCharacter E}

/-- A splitting character of a CM field `E` is trivial on the principal ideles of `E⁺` and on the
idele norms from `E`, extended to `E`. -/
theorem apply_ideleExtension_eq_one_of_mem (hυ : υ.IsSplitting Φ)
    {x : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)}
    (hx : x ∈ IdeleGroup.principalSubgroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) ⊔
      (ideleNormMap (maximalRealSubfield E) E).range) :
    υ (ideleExtension (maximalRealSubfield E) E x) = 1 := by
  let ψ : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) →* ℂˣ :=
    (υ : IdeleClassGroup (𝓞 E) E →* ℂˣ).comp
      ((QuotientGroup.mk' _).comp (ideleExtension (maximalRealSubfield E) E))
  -- `ψ x` is `υ` of the class of the extended idele.
  have hψ (x) : ψ x = υ (ideleExtension (maximalRealSubfield E) E x) := rfl
  rw [← hψ, ← MonoidHom.mem_ker]
  refine (sup_le (fun z hz ↦ ?_) (fun z hz ↦ ?_) :
    IdeleGroup.principalSubgroup _ _ ⊔ (ideleNormMap (maximalRealSubfield E) E).range ≤ ψ.ker) hx
  · obtain ⟨a, rfl⟩ := hz
    rw [MonoidHom.mem_ker, hψ, ideleExtension_unitEmbedding,
      (QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 E) E) _).mpr ⟨_, rfl⟩,
      map_one]
  · obtain ⟨y, rfl⟩ := hz
    rw [MonoidHom.mem_ker, hψ, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      ideleExtension_ideleNormMap_eq_mul_complexConj_smul,
      QuotientGroup.mk_mul, ← ideleClass_smul_mk]
    exact hυ.apply_mul_conj _

/-- A splitting character of a CM field `E` takes the values `±1` on the ideles of `E⁺`: these are
fixed by conjugation, which inverts the character. -/
theorem apply_ideleExtension_eq_one_or_eq_neg_one (hυ : υ.IsSplitting Φ)
    (x : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    υ (ideleExtension (maximalRealSubfield E) E x) = 1 ∨
      υ (ideleExtension (maximalRealSubfield E) E x) = -1 := by
  have h := hυ.apply_conj (ideleExtension (maximalRealSubfield E) E x)
  rw [ideleClass_smul_mk, complexConj_smul_ideleExtension, eq_inv_iff_mul_eq_one] at h
  have h' := congrArg ((↑) : ℂˣ → ℂ) h
  rw [Units.val_mul, Units.val_one, mul_self_eq_one_iff] at h'
  exact h'.imp Units.ext (fun h ↦ Units.ext (by rw [h, Units.val_neg, Units.val_one]))

/-- A splitting character of a CM field `E` is `-1` at the idele of `E⁺` that is `-1` at the real
place below the infinite place `w` of `E`, and `1` elsewhere. -/
theorem apply_ideleExtension_ofCompletion_neg_one (hυ : υ.IsSplitting Φ) (w : InfinitePlace E) :
    υ (ideleExtension (maximalRealSubfield E) E
      (IdeleGroup.ofCompletion _ _ (w.comap (algebraMap (maximalRealSubfield E) E)) (-1))) =
      -1 := by
  classical
  set x := IdeleGroup.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
    (w.comap (algebraMap (maximalRealSubfield E) E)) (-1)
  have hx : IdeleGroup.toFiniteIdele (𝓞 E) E (ideleExtension (maximalRealSubfield E) E x) ∈
      FiniteAdeleRing.integralUnits (𝓞 E) E := by
    rw [toFiniteIdele_ideleExtension, IdeleGroup.toFiniteIdele_ofCompletion, map_one]
    exact one_mem _
  refine Units.ext ?_
  rw [hυ.apply_of_mem_integralUnits _ hx, Units.val_neg, Units.val_one]
  have hterm (w' : InfinitePlace E) :
      Φ.completionEmbedding w' (w'.ideleInfiniteCoord (ideleExtension _ E x)) /
        ‖(w'.ideleInfiniteCoord (ideleExtension _ E x) : w'.Completion)‖ =
        if w' = w then -1 else 1 := by
    rw [ideleInfiniteCoord_ideleExtension]
    split_ifs with h
    · subst h
      simp [x]
    · have hne : w'.comap (algebraMap (maximalRealSubfield E) E) ≠
          w.comap (algebraMap (maximalRealSubfield E) E) :=
        fun h' ↦ h ((equivInfinitePlace E).injective h')
      simp [x, ideleInfiniteCoord_ofCompletion_of_ne _ hne]
  rw [Finset.prod_congr rfl fun w' _ ↦ hterm w', Finset.prod_ite_eq' Finset.univ w]
  simp

end HeckeCharacter.IsSplitting

end CMField

section QuadraticCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- At a finite place `w'`, the coordinate of the conjugate of an idele `x` of the CM field `E` has
the valuation of the coordinate of `x` at the conjugate place `conj w'`. -/
private theorem valued_ideleFiniteCoord_complexConj_smul (x : IdeleGroup (𝓞 E) E)
    (w' : HeightOneSpectrum (𝓞 E)) :
    Valued.v (w'.ideleFiniteCoord (complexConj E • x) : w'.adicCompletion E) =
      Valued.v (w'.conjPlace.ideleFiniteCoord x : w'.conjPlace.adicCompletion E) := by
  have h : (IdeleGroup.toFiniteIdele (𝓞 E) E (complexConj E • x) : FiniteAdeleRing (𝓞 E) E) =
      star (IdeleGroup.toFiniteIdele (𝓞 E) E x : FiniteAdeleRing (𝓞 E) E) := by
    simp [toFiniteIdele_smul, finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def]
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord,
    ← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, h,
    FiniteAdeleRing.valued_star_apply]

open HeightOneSpectrum in
/-- At a finite place `w` of the CM field `E` with `conj w = w`, `w` is the only place of `E` above
the place `v` of `E⁺` below it, so extending an idele concentrated at `v` gives an idele
concentrated at `w`. -/
theorem ideleExtension_ofAdicCompletion_under {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) (u : ((w.under (𝓞 (maximalRealSubfield E))).adicCompletion
      (maximalRealSubfield E))ˣ) :
    ideleExtension (maximalRealSubfield E) E
        (IdeleGroup.ofAdicCompletion _ _ (w.under (𝓞 (maximalRealSubfield E))) u) =
      IdeleGroup.ofAdicCompletion (𝓞 E) E w (Units.map (adicCompletionExtension
        (maximalRealSubfield E) E (w.under (𝓞 (maximalRealSubfield E))) w).toMonoidHom u) := by
  let : Unique {w' : HeightOneSpectrum (𝓞 E) //
      w'.asIdeal.LiesOver (w.under (𝓞 (maximalRealSubfield E))).asIdeal} :=
    { default := ⟨w, inferInstance⟩
      uniq := fun ⟨w', hw'⟩ ↦ Subtype.ext <| HeightOneSpectrum.ext <| by
        have : w'.asIdeal.LiesOver (w.asIdeal.under (𝓞 (maximalRealSubfield E))) := hw'
        rcases eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield w (Q := w'.asIdeal) with
          h | h
        · exact h
        · rw [h, hw] }
  rw [ideleExtension_ofAdicCompletion, finprod_unique]
  -- the unique place above `v` is `w` by construction
  rfl

namespace HeckeCharacter.IsSplitting

variable {Φ : CMType E} {υ : HeckeCharacter E}

/-- **A splitting character restricts to the quadratic character of `E / E⁺`.** On the ideles of
the maximal real subfield `E⁺` of a CM field `E`, a splitting character of `E` is `1` exactly on
`E⁺^× · N_{E/E⁺}(𝔸_E^×)`, the subgroup of index two cut out by the quadratic character of
`E / E⁺`. -/
theorem apply_ideleExtension_eq_one_iff (hυ : υ.IsSplitting Φ)
    (x : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    υ (ideleExtension (maximalRealSubfield E) E x) = 1 ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) ⊔
        (ideleNormMap (maximalRealSubfield E) E).range := by
  set H := IdeleGroup.principalSubgroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) ⊔
    (ideleNormMap (maximalRealSubfield E) E).range
  let ψ : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) →* ℂˣ :=
    (υ : IdeleClassGroup (𝓞 E) E →* ℂˣ).comp
      ((QuotientGroup.mk' _).comp (ideleExtension (maximalRealSubfield E) E))
  -- `ψ x` is `υ` of the class of the extended idele.
  have hψ (x) : ψ x = υ (ideleExtension (maximalRealSubfield E) E x) := rfl
  have hHψ : H ≤ ψ.ker := fun x hx ↦ by
    rw [MonoidHom.mem_ker, hψ]
    exact hυ.apply_ideleExtension_eq_one_of_mem hx
  have hindex : H.index = 2 := by
    rw [← index_range_ideleClassNormMap]
    exact TauCeti.ClassFieldTheory.index_range_ideleClassNormMap_eq_two _ _
  have hker : ψ.ker.index ≠ 1 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    rw [Ne, Subgroup.index_eq_one]
    intro htop
    have h := Subgroup.mem_top (IdeleGroup.ofCompletion (𝓞 (maximalRealSubfield E))
      (maximalRealSubfield E) (w.comap (algebraMap (maximalRealSubfield E) E)) (-1))
    rw [← htop, MonoidHom.mem_ker, hψ, hυ.apply_ideleExtension_ofCompletion_neg_one w] at h
    exact absurd (congrArg ((↑) : ℂˣ → ℂ) h) (by norm_num)
  have hkerH : ψ.ker.index = 2 := by
    have hdvd : ψ.ker.index ∣ 2 := by
      rw [← hindex]
      exact Subgroup.index_dvd_of_le hHψ
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact absurd h hker
    · exact h
  have hrel : H.relIndex ψ.ker = 1 := by
    have h := Subgroup.relIndex_mul_index hHψ
    rw [hkerH, hindex] at h
    omega
  have hle : ψ.ker ≤ H := Subgroup.relIndex_eq_one.mp hrel
  rw [← hψ, ← MonoidHom.mem_ker]
  exact ⟨fun h ↦ hle h, fun h ↦ hHψ h⟩

/-- **A splitting character restricts to the quadratic character of `E / E⁺`.** On the ideles of
the maximal real subfield `E⁺` of a CM field `E`, a splitting character of `E` is `-1` exactly off
`E⁺^× · N_{E/E⁺}(𝔸_E^×)`. -/
theorem apply_ideleExtension_eq_neg_one_iff (hυ : υ.IsSplitting Φ)
    (x : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    υ (ideleExtension (maximalRealSubfield E) E x) = -1 ↔
      x ∉ IdeleGroup.principalSubgroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) ⊔
        (ideleNormMap (maximalRealSubfield E) E).range := by
  rw [← hυ.apply_ideleExtension_eq_one_iff]
  rcases hυ.apply_ideleExtension_eq_one_or_eq_neg_one x with h | h <;> rw [h]
  · exact iff_of_false (fun h ↦ absurd (congrArg ((↑) : ℂˣ → ℂ) h) (by norm_num)) (by simp)
  · exact iff_of_true rfl fun h ↦ absurd (congrArg ((↑) : ℂˣ → ℂ) h) (by norm_num)

open TauCeti.NumberField.QuadraticForm HeightOneSpectrum in
/-- **A splitting character is nontrivial at a finite place fixed by conjugation.** Let `w` be a
finite place of the CM field `E` with `conj w = w`, lying over the place `v` of `E⁺`. Then some
`u ∈ E⁺_v^×`, viewed as an idele of `E⁺` concentrated at `v` and extended to `E`, has
`υ(u) = -1`: it is off `E⁺^× · N_{E/E⁺}(𝔸_E^×)`, which the Hilbert character `(·, δ²)` of a
`δ ∈ E` with `conj δ = -δ` kills, while `(u, δ²)_v = -1` for a suitable `u` as `δ²` is not a
square in `E⁺_v`. -/
theorem exists_apply_ideleExtension_ofAdicCompletion_eq_neg_one (hυ : υ.IsSplitting Φ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace = w) :
    ∃ u : ((w.under (𝓞 (maximalRealSubfield E))).adicCompletion (maximalRealSubfield E))ˣ,
      υ (ideleExtension (maximalRealSubfield E) E (IdeleGroup.ofAdicCompletion _ _
        (w.under (𝓞 (maximalRealSubfield E))) u)) = -1 := by
  obtain ⟨δ, hδ, hconj⟩ := exists_ne_zero_complexConj_eq_neg (E := E)
  have hfix : complexConj E (δ * δ) = δ * δ := by rw [map_mul, hconj, neg_mul_neg]
  set b : (maximalRealSubfield E)ˣ := Units.mk0 ⟨δ * δ, (complexConj_eq_self_iff E _).mp hfix⟩
    fun h ↦ hδ (mul_self_eq_zero.mp (congrArg Subtype.val h))
  -- `b` is `δ * δ`, read in `E⁺`
  have hb : algebraMap (maximalRealSubfield E) E b = δ * δ := rfl
  set v := w.under (𝓞 (maximalRealSubfield E))
  have hns : ¬IsSquare (v.unitAtFinitePlace b) := fun ⟨r, hr⟩ ↦
    not_isSquare_algebraMap_adicCompletion hw hδ hconj b hb
      ⟨r, by rw [← unitAtFinitePlace_apply, hr, Units.val_mul]⟩
  have h2 : (2 : v.adicCompletion (maximalRealSubfield E)) ≠ 0 := by
    have : CharZero (v.adicCompletion (maximalRealSubfield E)) :=
      (RingHom.charZero_iff (algebraMap (maximalRealSubfield E) _).injective).mp inferInstance
    exact two_ne_zero
  obtain ⟨c, hc⟩ := TauCeti.exists_hilbertSymbol_eq_neg_one h2 hns
  refine ⟨c, (hυ.apply_ideleExtension_eq_neg_one_iff _).mpr fun hmem ↦ ?_⟩
  -- the Hilbert character `(·, δ²)` kills `E⁺^× · N_{E/E⁺}(𝔸_E^×)` but not the idele at `v`
  have hker : IdeleGroup.principalSubgroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) ⊔
      (ideleNormMap (maximalRealSubfield E) E).range ≤ (ideleHilbertCharacter b).ker := by
    refine sup_le (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨a, rfl⟩ := hz
      rw [MonoidHom.mem_ker, ideleHilbertCharacter_unitEmbedding, hilbertSymbol_productFormula]
    · obtain ⟨y, rfl⟩ := hz
      rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]
      exact ideleHilbertCharacter_ideleNormMap ⟨δ, hb⟩ y
  have h := hker hmem
  rw [MonoidHom.mem_ker, ideleHilbertCharacter_ofAdicCompletion, TauCeti.hilbertSymbol_comm,
    hc] at h
  exact absurd h (by decide)

/-- **A splitting character is quadratic at a place fixed by conjugation.** If `conj w = w`, the
component of a splitting character at `w` squares to `1`: the idele `x` concentrated at `w` and its
conjugate have coordinates of the same valuation, so `υ(conj x) = υ(x)` as `υ` is unramified, while
`υ(conj x) = υ(x)⁻¹`. -/
theorem finiteComponent_sq_eq_one (hυ : υ.IsSplitting Φ) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) (t : (w.adicCompletion E)ˣ) : υ.finiteComponent w t ^ 2 = 1 := by
  set x := IdeleGroup.ofAdicCompletion (𝓞 E) E w t
  have hint : IdeleGroup.toFiniteIdele (𝓞 E) E (complexConj E • x / x) ∈
      FiniteAdeleRing.integralUnits (𝓞 E) E := by
    refine FiniteAdeleRing.mem_integralUnits_iff.mpr fun w' ↦ ?_
    rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord, map_div,
      Units.val_div_eq_div_val, map_div₀, valued_ideleFiniteCoord_complexConj_smul,
      div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (Units.ne_zero _))]
    by_cases h : w' = w
    · subst h
      rw [hw]
    · have h' : w'.conjPlace ≠ w := fun h' ↦
        h (by rw [← HeightOneSpectrum.conjPlace_conjPlace w', h', hw])
      rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ h,
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ h', Units.val_one,
        Units.val_one, map_one, map_one]
  have hinf (w'' : InfinitePlace E) : w''.ideleInfiniteCoord (complexConj E • x / x) = 1 := by
    have hx : w''.ideleInfiniteCoord x = 1 := InfinitePlace.ideleInfiniteCoord_ofAdicCompletion ..
    have hcx : w''.ideleInfiniteCoord (complexConj E • x) = 1 := Units.ext <|
      (InfinitePlace.Completion.extensionEmbedding w'').injective (by
        rw [w''.extensionEmbedding_ideleInfiniteCoord_complexConj_smul, hx, Units.val_one,
          map_one, map_one])
    rw [map_div, hx, hcx, div_one]
  have hone : υ ((complexConj E • x / x : IdeleGroup (𝓞 E) E) : IdeleClassGroup (𝓞 E) E) = 1 := by
    refine Units.ext ?_
    rw [hυ.apply_of_mem_integralUnits _ hint]
    simp [hinf]
  rw [QuotientGroup.mk_div, map_div, div_eq_one, ← ideleClass_smul_mk, hυ.apply_conj] at hone
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, sq]
  nth_rewrite 1 [← hone]
  exact inv_mul_cancel _

/-- **A splitting character is `-1` at a uniformizer of a place fixed by conjugation.** If
`conj w = w` and `ϖ ∈ E_w` has valuation `exp (-1)`, the component of a splitting character at `w`
takes the value `-1` at `ϖ`. The component is unramified and squares to `1`, so it is `±1` at `ϖ`
and determines the value at every unit of `E_w`; it is not identically `1`, as it is `-1` at the
image of a suitable `u ∈ E⁺_v^×`. -/
theorem finiteComponent_eq_neg_one (hυ : υ.IsSplitting Φ) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) {ϖ : (w.adicCompletion E)ˣ}
    (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) :
    υ.finiteComponent w ϖ = -1 := by
  obtain ⟨u, hu⟩ := hυ.exists_apply_ideleExtension_ofAdicCompletion_eq_neg_one hw
  rw [ideleExtension_ofAdicCompletion_under hw, ← IdeleClassGroup.ofAdicCompletion_apply,
    ← finiteComponent_apply] at hu
  set t : (w.adicCompletion E)ˣ := Units.map (HeightOneSpectrum.adicCompletionExtension
    (maximalRealSubfield E) E
      (w.under (𝓞 (maximalRealSubfield E))) w).toMonoidHom u
  have hv0 (z : (w.adicCompletion E)ˣ) : Valued.v (z : w.adicCompletion E) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr z.ne_zero
  -- `t` has the valuation of `ϖ ^ (-m)`
  set m := WithZero.log (Valued.v (t : w.adicCompletion E))
  have hval : Valued.v ((t / ϖ ^ (-m) : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := by
    rw [Units.val_div_eq_div_val, map_div₀, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ,
      ← WithZero.exp_zsmul, smul_neg, zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_id, neg_neg,
      WithZero.exp_log (hv0 t), div_self (hv0 t)]
  have ht : υ.finiteComponent w t = υ.finiteComponent w ϖ ^ (-m) := by
    have h := hυ.finiteComponent_apply_eq_one w hval
    rw [map_div, div_eq_one, map_zpow] at h
    exact h
  rw [hu] at ht
  have hsq := congrArg ((↑) : ℂˣ → ℂ) (hυ.finiteComponent_sq_eq_one hw ϖ)
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq, mul_self_eq_one_iff] at hsq
  rcases hsq with h | h
  · have h1 : υ.finiteComponent w ϖ = 1 := Units.ext h
    rw [h1, one_zpow] at ht
    exact absurd (congrArg ((↑) : ℂˣ → ℂ) ht) (by norm_num)
  · exact Units.ext (by rw [h, Units.val_neg, Units.val_one])

end HeckeCharacter.IsSplitting

end QuadraticCharacter

end TauCeti.GlobalNumberFields
