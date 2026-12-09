/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import Mathlib.GroupTheory.IndexNormal
import TauCeti.Algebra.Ring.Units
import TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Index
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.Unramified.Character
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription

/-!
# Splitting characters on the maximal real subfield

Let `E` be a CM field with maximal totally real subfield `E⁺` and complex conjugation
`x ↦ conj x`, and let `υ` be a splitting character of `E` for a CM type `Φ`
(`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting`). This file proves that `υ` restricts on
the ideles of `E⁺` to the quadratic character of `E / E⁺`, and computes its local components at
the places of `E` fixed by conjugation.

On an idele `x` of `E⁺`, extended to `E`, the character `υ` takes the values `±1`, as `conj x = x`
(`TauCeti.GlobalNumberFields.smul_ideleExtension`) and conjugation inverts `υ`. It is `1` on the
principal ideles of `E⁺` and on the idele norms `N_{E/E⁺}(y)`, which extend to `y · conj y`
(`TauCeti.GlobalNumberFields.ideleExtension_ideleNormMap_eq_mul_complexConj_smul`). These two
facts hold for every Hecke character of `E` inverted by conjugation. By the norm
index theorem for the quadratic extension `E / E⁺`, which combines the first and second
fundamental inequalities, the subgroup `E⁺^× · N_{E/E⁺}(𝔸_E^×)` has index two
(`TauCeti.ClassFieldTheory.index_range_ideleClassNormMap_eq_two`), and `υ` is `-1` at the idele of
`E⁺` that is `-1` at a single real place. Hence `υ(x) = 1` exactly when
`x ∈ E⁺^× · N_{E/E⁺}(𝔸_E^×)`, that is, `υ` restricts to the quadratic character `η_{E/E⁺}`.

Let `w` be a finite place of `E` with `conj w = w`, over the place `v` of `E⁺`. For `δ ∈ E` with
`conj δ = -δ ≠ 0`, the square `δ² ∈ E⁺` is not a square in `E⁺_v`
(`IsDedekindDomain.HeightOneSpectrum.not_isSquare_algebraMap_adicCompletion`), so some
`u ∈ E⁺_v^×` has Hilbert symbol `(u, δ²)_v = -1`. The idele character `(·, δ²)` kills
`E⁺^× · N_{E/E⁺}(𝔸_E^×)`, so the idele concentrated at `v` with coordinate `u` lies outside it and
`υ` is `-1` there. That idele extends to the idele concentrated at `w`, as `w` is the only place
above `v` (`TauCeti.GlobalNumberFields.ideleExtension_ofAdicCompletion_under`). For an idele `x`
concentrated at `w`, the quotient `conj x / x` is concentrated at `w` with a coordinate of valuation
`1` (`IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord_complexConj_smul`), so
`υ(conj x) = υ(x)` as `υ` is unramified at `w`, while `υ(conj x) = υ(x)⁻¹`; hence the component of
`υ` at `w` squares to `1`. Being unramified, it is determined by its value at a uniformizer of
`E_w`, and it is `-1` at the image of `u`, so its value at every uniformizer is `-1`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_ideleExtension_eq_one_iff`: on the
  ideles of `E⁺`, `υ` is `1` exactly on `E⁺^× · N_{E/E⁺}(𝔸_E^×)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_ideleExtension_eq_neg_one_iff`: on
  the ideles of `E⁺`, `υ` is `-1` exactly off `E⁺^× · N_{E/E⁺}(𝔸_E^×)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent_apply_sq_eq_one`: if `conj w = w`,
  the component at `w` of a Hecke character inverted by conjugation and unramified at `w` squares
  to `1`.
* `HeckeCharacter.IsSplitting.exists_apply_ideleExtension_ofAdicCompletion_eq_neg_one`: if
  `conj w = w`, then `υ` is `-1` at an idele of `E⁺` concentrated at the place below `w`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finiteComponent_apply_eq_neg_one`: if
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

namespace HeckeCharacter

/-- The character `x ↦ υ(x)` of the ideles of `E⁺`, extended to `E`. -/
private def restrictMaximalRealSubfield (υ : HeckeCharacter E) :
    IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) →* ℂˣ :=
  (υ : IdeleClassGroup (𝓞 E) E →* ℂˣ).comp
    ((ideleClassExtension (maximalRealSubfield E) E).comp (QuotientGroup.mk' _))

omit [IsCMField E] in
private theorem restrictMaximalRealSubfield_apply (υ : HeckeCharacter E)
    (x : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    υ.restrictMaximalRealSubfield x = υ (ideleExtension (maximalRealSubfield E) E x) :=
  congrArg υ (ideleClassExtension_mk _ _ x)

variable {υ : HeckeCharacter E}

/-- A Hecke character of a CM field `E` inverted by complex conjugation is trivial on the
principal ideles of `E⁺` and on the idele norms from `E`, extended to `E`. -/
theorem apply_ideleExtension_eq_one_of_mem
    (hconj : ∀ c : IdeleClassGroup (𝓞 E) E, υ (complexConj E • c) = (υ c)⁻¹)
    {x : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)}
    (hx : x ∈ IdeleGroup.principalSubgroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) ⊔
      (ideleNormMap (maximalRealSubfield E) E).range) :
    υ (ideleExtension (maximalRealSubfield E) E x) = 1 := by
  rw [← restrictMaximalRealSubfield_apply, ← MonoidHom.mem_ker]
  refine (sup_le (fun z hz ↦ ?_) (fun z hz ↦ ?_) :
    IdeleGroup.principalSubgroup _ _ ⊔ (ideleNormMap (maximalRealSubfield E) E).range ≤
      υ.restrictMaximalRealSubfield.ker) hx
  · rw [← QuotientGroup.ker_mk' (IdeleGroup.principalSubgroup _ _), MonoidHom.mem_ker] at hz
    rw [MonoidHom.mem_ker, restrictMaximalRealSubfield, MonoidHom.comp_apply,
      MonoidHom.comp_apply, hz, map_one, map_one]
  · obtain ⟨y, rfl⟩ := hz
    rw [MonoidHom.mem_ker, restrictMaximalRealSubfield_apply, ContinuousMonoidHom.coe_toMonoidHom,
      MonoidHom.coe_ofClass, ideleExtension_ideleNormMap_eq_mul_complexConj_smul,
      QuotientGroup.mk_mul, ← ideleClass_smul_mk, map_mul, hconj, mul_inv_cancel]

/-- A Hecke character of a CM field `E` inverted by complex conjugation takes the values `±1` on
the ideles of `E⁺`: these are fixed by conjugation. -/
theorem apply_ideleExtension_eq_one_or_eq_neg_one
    (hconj : ∀ c : IdeleClassGroup (𝓞 E) E, υ (complexConj E • c) = (υ c)⁻¹)
    (x : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    υ (ideleExtension (maximalRealSubfield E) E x) = 1 ∨
      υ (ideleExtension (maximalRealSubfield E) E x) = -1 := by
  have h := hconj (ideleExtension (maximalRealSubfield E) E x)
  rw [ideleClass_smul_mk, smul_ideleExtension] at h
  exact (Units.inv_eq_self_iff _).mp h.symm

/-- **A Hecke character is quadratic at a place fixed by conjugation.** Let `υ` be a Hecke
character of a CM field `E` inverted by complex conjugation and unramified at a finite place `w`
with `conj w = w`. Then its component `υ_w` at `w` satisfies `υ_w(t)² = 1` for every
`t ∈ E_w^×`. -/
theorem finiteComponent_apply_sq_eq_one
    (hconj : ∀ c : IdeleClassGroup (𝓞 E) E, υ (complexConj E • c) = (υ c)⁻¹)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace = w) (hυw : υ.conductorExponent w = 0)
    (t : (w.adicCompletion E)ˣ) : υ.finiteComponent w t ^ 2 = 1 := by
  -- The idele `x` concentrated at `w` and its conjugate differ by an idele concentrated at `w`
  -- with a coordinate of valuation `1`, so `υ(conj x) = υ(x)` as `υ` is unramified at `w`, while
  -- `υ(conj x) = υ(x)⁻¹`.
  set x := IdeleGroup.ofAdicCompletion (𝓞 E) E w t
  have hfin (w' : HeightOneSpectrum (𝓞 E)) (h : w' ≠ w) :
      w'.ideleFiniteCoord (complexConj E • x) = 1 := by
    have h' : w'.conjPlace ≠ w := fun h' ↦
      h (by rw [← HeightOneSpectrum.conjPlace_conjPlace w', h', hw])
    refine Units.ext ?_
    rw [HeightOneSpectrum.coe_ideleFiniteCoord_complexConj_smul,
      HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ h', Units.val_one, map_one,
      Units.val_one]
  have hinf (w' : InfinitePlace E) : w'.ideleInfiniteCoord (complexConj E • x / x) = 1 := by
    have hx : w'.ideleInfiniteCoord x = 1 := InfinitePlace.ideleInfiniteCoord_ofAdicCompletion ..
    have hcx : w'.ideleInfiniteCoord (complexConj E • x) = 1 := Units.ext <|
      (InfinitePlace.Completion.extensionEmbedding w').injective (by
        rw [w'.extensionEmbedding_ideleInfiniteCoord_complexConj_smul, hx, Units.val_one,
          map_one, map_one])
    rw [map_div, hx, hcx, div_one]
  have hy : complexConj E • x / x =
      IdeleGroup.ofAdicCompletion (𝓞 E) E w (w.ideleFiniteCoord (complexConj E • x / x)) := by
    refine IdeleGroup.ext (fun w' ↦ ?_) (fun w' ↦ ?_)
    · rw [hinf, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion]
    · by_cases h : w' = w
      · subst h
        rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
      · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ h, map_div, hfin w' h,
          HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ h, div_one]
  have hone : υ ((complexConj E • x / x : IdeleGroup (𝓞 E) E) : IdeleClassGroup (𝓞 E) E) = 1 := by
    rw [hy, ← IdeleClassGroup.ofAdicCompletion_apply, ← finiteComponent_apply]
    refine (conductorExponent_eq_zero_iff υ w).mp hυw _ <|
      w.mem_unitFiltration_zero_adicCompletion_iff.mpr ?_
    rw [map_div, Units.val_div_eq_div_val, map_div₀,
      HeightOneSpectrum.valued_ideleFiniteCoord_complexConj_smul,
      div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (Units.ne_zero _)), hw]
  rw [QuotientGroup.mk_div, map_div, div_eq_one, ← ideleClass_smul_mk, hconj] at hone
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, sq]
  nth_rewrite 1 [← hone]
  exact inv_mul_cancel _

end HeckeCharacter

namespace HeckeCharacter.IsSplitting

variable {Φ : CMType E} {υ : HeckeCharacter E}

/-- A splitting character of a CM field `E` is `-1` at the idele of `E⁺` that is `-1` at the real
place below the infinite place `w` of `E`, and `1` elsewhere. -/
theorem apply_ideleExtension_ofCompletion_neg_one_eq_neg_one (hυ : υ.IsSplitting Φ)
    (w : InfinitePlace E) :
    υ (ideleExtension (maximalRealSubfield E) E
      (IdeleGroup.ofCompletion _ _ (w.comap (algebraMap (maximalRealSubfield E) E)) (-1))) =
      -1 := by
  -- `υ` is `-1` at the idele class concentrated at an infinite place with coordinate `-1`
  have hneg (w' : InfinitePlace E) (u : w'.Completionˣ) (hu : (u : w'.Completion) = -1) :
      υ (IdeleClassGroup.ofCompletion (𝓞 E) E w' u) = -1 := by
    refine Units.ext ?_
    rw [← HeckeCharacter.infiniteComponent_apply, hυ.infiniteComponent_apply, hu]
    simp
  -- `w` is the only place of `E` above the real place below it
  let : Unique {w' : InfinitePlace E //
      w'.LiesOver (w.comap (algebraMap (maximalRealSubfield E) E))} :=
    { default := ⟨w, InfinitePlace.liesOver_comap w⟩
      uniq := fun ⟨w', hw'⟩ ↦ Subtype.ext <| (equivInfinitePlace E).injective <|
        InfinitePlace.liesOver_iff_comap_eq.mp hw' }
  rw [ideleExtension_ofCompletion, finprod_unique, ← IdeleClassGroup.ofCompletion_apply]
  exact hneg _ _ (by simp)

/-- **A splitting character is quadratic at a place fixed by conjugation.** If `conj w = w`, the
component `υ_w` of a splitting character at `w` satisfies `υ_w(t)² = 1` for every `t ∈ E_w^×`. -/
theorem finiteComponent_apply_sq_eq_one (hυ : υ.IsSplitting Φ) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) (t : (w.adicCompletion E)ˣ) : υ.finiteComponent w t ^ 2 = 1 :=
  HeckeCharacter.finiteComponent_apply_sq_eq_one hυ.apply_conj hw (hυ.conductorExponent_eq_zero w) t

end HeckeCharacter.IsSplitting

end CMField

section QuadraticCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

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
  set ψ := υ.restrictMaximalRealSubfield
  have hHψ : H ≤ ψ.ker := fun x hx ↦ by
    rw [MonoidHom.mem_ker, restrictMaximalRealSubfield_apply]
    exact apply_ideleExtension_eq_one_of_mem hυ.apply_conj hx
  have hindex : H.index = 2 := by
    rw [← index_range_ideleClassNormMap]
    exact TauCeti.ClassFieldTheory.index_range_ideleClassNormMap_eq_two _ _
  have hker : ψ.ker ≠ ⊤ := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    intro htop
    have h := Subgroup.mem_top (IdeleGroup.ofCompletion (𝓞 (maximalRealSubfield E))
      (maximalRealSubfield E) (w.comap (algebraMap (maximalRealSubfield E) E)) (-1))
    rw [← htop, MonoidHom.mem_ker, restrictMaximalRealSubfield_apply,
      hυ.apply_ideleExtension_ofCompletion_neg_one_eq_neg_one w] at h
    exact Units.ne_neg_self_of_two_ne_zero (R := ℂ) two_ne_zero 1 h.symm
  -- `H` has prime index, so it is maximal, and the proper subgroup `ker ψ` containing it is `H`
  have hcoatom : IsCoatom H := Subgroup.isCoatom_of_index_prime (hindex ▸ Nat.prime_two)
  rw [← restrictMaximalRealSubfield_apply, ← MonoidHom.mem_ker, (hcoatom.le_iff_eq hker).mp hHψ]

/-- **A splitting character restricts to the quadratic character of `E / E⁺`.** On the ideles of
the maximal real subfield `E⁺` of a CM field `E`, a splitting character of `E` is `-1` exactly off
`E⁺^× · N_{E/E⁺}(𝔸_E^×)`. -/
theorem apply_ideleExtension_eq_neg_one_iff (hυ : υ.IsSplitting Φ)
    (x : IdeleGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    υ (ideleExtension (maximalRealSubfield E) E x) = -1 ↔
      x ∉ IdeleGroup.principalSubgroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) ⊔
        (ideleNormMap (maximalRealSubfield E) E).range := by
  rw [← hυ.apply_ideleExtension_eq_one_iff]
  have hne := Units.ne_neg_self_of_two_ne_zero (R := ℂ) two_ne_zero 1
  rcases apply_ideleExtension_eq_one_or_eq_neg_one hυ.apply_conj x with h | h <;> rw [h]
  · exact iff_of_false hne (by simp)
  · exact iff_of_true rfl fun h ↦ hne h.symm

open TauCeti.NumberField.QuadraticForm HeightOneSpectrum in
/-- **A splitting character is nontrivial at a finite place fixed by conjugation.** Let `w` be a
finite place of the CM field `E` with `conj w = w`, lying over the place `v` of `E⁺`. Then some
`u ∈ E⁺_v^×`, viewed as an idele of `E⁺` concentrated at `v` and extended to `E`, has
`υ(u) = -1`. -/
theorem exists_apply_ideleExtension_ofAdicCompletion_eq_neg_one (hυ : υ.IsSplitting Φ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace = w) :
    ∃ u : ((w.under (𝓞 (maximalRealSubfield E))).adicCompletion (maximalRealSubfield E))ˣ,
      υ (ideleExtension (maximalRealSubfield E) E (IdeleGroup.ofAdicCompletion _ _
        (w.under (𝓞 (maximalRealSubfield E))) u)) = -1 := by
  -- `δ² ∈ E⁺` is not a square in `E⁺_v`, so `(u, δ²)_v = -1` for some `u ∈ E⁺_v^×`. The Hilbert
  -- character `(·, δ²)` kills `E⁺^× · N_{E/E⁺}(𝔸_E^×)`, so the idele at `v` with coordinate `u` is
  -- off that subgroup, where `υ` is `-1`.
  obtain ⟨δ, hδ, hconj⟩ := TauCeti.NumberField.IsCMField.exists_ne_zero_complexConj_eq_neg (K := E)
  obtain ⟨b, hb⟩ :=
    TauCeti.NumberField.IsCMField.exists_unit_algebraMap_eq_mul_self (K := E) hδ hconj
  set v := w.under (𝓞 (maximalRealSubfield E))
  have hns : ¬IsSquare (v.unitAtFinitePlace b) := fun ⟨r, hr⟩ ↦
    not_isSquare_algebraMap_adicCompletion hw hδ hconj b hb
      ⟨r, by rw [← unitAtFinitePlace_apply, hr, Units.val_mul]⟩
  obtain ⟨c, hc⟩ := TauCeti.exists_hilbertSymbol_eq_neg_one two_ne_zero hns
  refine ⟨c, (hυ.apply_ideleExtension_eq_neg_one_iff _).mpr fun hmem ↦ ?_⟩
  -- the Hilbert character `(·, δ²)` kills `E⁺^× · N_{E/E⁺}(𝔸_E^×)` but not the idele at `v`
  have h := (sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter ⟨δ, hb⟩
    (by rw [TauCeti.ClassFieldTheory.index_range_ideleClassNormMap_eq_two]) (Or.inl ⟨v, hns⟩)).le
    hmem
  rw [MonoidHom.mem_ker, ideleHilbertCharacter_ofAdicCompletion, TauCeti.hilbertSymbol_comm,
    hc] at h
  exact absurd h (by decide)

/-- **A splitting character is `-1` at a uniformizer of a place fixed by conjugation.** If
`conj w = w` and `ϖ ∈ E_w` has valuation `exp (-1)`, the component of a splitting character at `w`
takes the value `-1` at `ϖ`. -/
theorem finiteComponent_apply_eq_neg_one (hυ : υ.IsSplitting Φ) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) {ϖ : (w.adicCompletion E)ˣ}
    (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) :
    υ.finiteComponent w ϖ = -1 := by
  -- The component is unramified and squares to `1`, so it is `±1` at `ϖ` and its value at `ϖ`
  -- determines its value everywhere; it is `-1` at the image of a suitable `u ∈ E⁺_v^×`.
  obtain ⟨u, hu⟩ := hυ.exists_apply_ideleExtension_ofAdicCompletion_eq_neg_one hw
  rw [ideleExtension_ofAdicCompletion_under hw, ← IdeleClassGroup.ofAdicCompletion_apply,
    ← finiteComponent_apply] at hu
  have hunr := TauCeti.apply_eq_unramifiedCharacter_of_isUniformizer
    (δ := (υ.finiteComponent w : (w.adicCompletion E)ˣ →* ℂˣ))
    (fun z hz ↦ hυ.finiteComponent_apply_eq_one w <|
      w.mem_unitFiltration_zero_adicCompletion_iff.mp <| (TauCeti.mem_unitFiltration_zero z).mpr hz)
    (w.isUniformizer_iff_valued_eq_exp_neg_one.mpr hϖ)
  simp only [MonoidHom.coe_ofClass] at hunr
  rw [hunr, TauCeti.unramifiedCharacter_apply] at hu
  rcases (Units.inv_eq_self_iff (υ.finiteComponent w ϖ)).mp
    (inv_eq_of_mul_eq_one_right (by rw [← sq, hυ.finiteComponent_apply_sq_eq_one hw])) with h | h
  · rw [h, one_zpow] at hu
    exact (Units.ne_neg_self_of_two_ne_zero (R := ℂ) two_ne_zero 1 hu).elim
  · exact h

end HeckeCharacter.IsSplitting

end QuadraticCharacter

end TauCeti.GlobalNumberFields
