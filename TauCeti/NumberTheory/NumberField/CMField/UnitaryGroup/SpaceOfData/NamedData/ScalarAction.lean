/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue.Scaling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Residue
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.PointMass
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus

/-!
# A scalar above a modulus on named point masses, and the data of characters

Let `E` be a CM field with Weil data `W`, `𝔪` a conjugation-free modulus with support `S`, and `t`
a finite idele with `t Ô = 𝔪_f Ô`. Let `g ∈ G_f` be a scalar `z`, supported
on `S ∪ conj S`, with `z⁻¹ = t` above `S`. Then `ω(g)` carries the datum named by the lift of the
point mass at the residue of `w ∈ Ôⁱ` to `conj χ_𝔸(det g_S)` times the translate
`ϱ(finVec(-e_S (t⁻¹ w))) P^S f` (`TauCeti.WeilData.dataWeilRep_ofFinite_schrodingerOp_single`),
where `g_S` is the cut of `g` along `S`.

In the other direction, the datum modulo `𝔪` of the character `x ↦ ψ_𝔪(x · (u mod 𝔪))` of
`u ∈ Ôⁱ` and of a Fock vector `v` is `v ⊗ ϱ(finVec(y^*)) vac`, where `y` is the part above `S` of
`t⁻¹ u` (`TauCeti.WeilData.modDatum_completedIdealAddChar_dotProduct`).

## Main results

* `TauCeti.WeilData.dataWeilRep_ofFinite_schrodingerOp_single`: a scalar above `𝔪` on the datum
  named by a point mass.
* `TauCeti.WeilData.modDatum_completedIdealAddChar_dotProduct`: the datum modulo `𝔪` of a
  character.
* `TauCeti.WeilData.norm_sq_adelicChar_finitePart_det_cutGL_mul_card`: the constant of a scalar
  above `𝔪` has `|χ_𝔸(det g_S)|² · #(R_𝔪^ι) = 1`.

## Attribution

Adapted from `New.Modulus.exists_pairWeil_vacTranslate` and from the proof of
`New.Modulus.flipCoords_map_vacTranslate` in `src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField Matrix Matrix.GeneralLinearGroup TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexConjugate nonZeroDivisors

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree) {t : (𝔸ᶠ[E])ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
    ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)

include h𝔪 ht in
/-- Let `t` generate the finite part of a conjugation-free modulus `𝔪` with support `S`, and let
`g ∈ G_f` be the scalar `z` with `z⁻¹ = t` at the places of `S`. The lift of the point mass at the
residue of `w ∈ Ôⁱ`, moved by `g`, is the Schrödinger translate by `-e_S (t⁻¹ w)` of the indicator
of the box `B_S`. -/
theorem integralBoxResidueLift_single_inv_smul_eq_schrodingerAct
    {g : finiteAdelicUnitaryGroup E ι} {z : (𝔸ᶠ[E])ˣ}
    (hgz : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z)
    (hzt : indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
        ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (t : 𝔸ᶠ[E]))
    [DecidableEq (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (w : ι → integralAdeles (𝓞 E) E) :
    (fun x ↦ integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart
      (Pi.single (Ideal.Quotient.mk _ ∘ w) 1) (g⁻¹ • x)) =
      W.schrodingerAct (indicatorOne (𝔪.support : Set (HeightOneSpectrum (𝓞 E))))
        (-projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
          fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w i : 𝔸ᶠ[E]))
        ((integralBox (K := E) (ι := ι) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) :
          Set (ι → 𝔸ᶠ[E])).indicator fun _ ↦ 1) := by
  set S := (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  -- `g⁻¹` multiplies by `t` at the places of `S`
  have hsmul (x : ι → 𝔸ᶠ[E]) : projectPlaces S (g⁻¹ • x) = projectPlaces S ((t : 𝔸ᶠ[E]) • x) := by
    have h : g⁻¹ • x = ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) • x := by
      rw [Subgroup.smul_def, Subgroup.coe_inv, hgz, ← map_inv, Units.smul_def,
        GeneralLinearGroup.coe_scalar, smul_eq_mulVec, scalar_apply]
      funext i
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rw [h, projectPlaces_eq_smul, projectPlaces_eq_smul, smul_smul, smul_smul, hzt]
  -- the translation vector lies above `S`, so the Schrödinger action is a plain translation
  have hy : indicatorOne (K := E) S •
      (-projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w i : 𝔸ᶠ[E])) =
        -projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w i : 𝔸ᶠ[E]) := by
    rw [← projectPlaces_eq_smul, projectPlaces_neg, projectPlaces_projectPlaces]
  rw [← hy, W.schrodingerAct_smul (S := S)
    (Ψ := (integralBox (K := E) (ι := ι) S : Set (ι → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
    h𝔪.indicatorOne_support_mul_star_eq_zero (isSchwartzBruhatAbove_integralBox S).project_eq]
  funext x
  rw [integralBoxResidueLift_single_eq_indicator 𝔪.finitePart_ne_bot ht
    (fun v hv ↦ Finset.mem_coe.2 ((𝔪.mem_support_iff v).2 hv)) w (hsmul x), sub_eq_add_neg]

include ht in
/-- **The datum modulo `𝔪` of a character.** For `u ∈ Ôⁱ`, the datum modulo `𝔪` of
`x ↦ ψ_𝔪(x · (u mod 𝔪))` and `v` is `v ⊗ ϱ(finVec(y^*)) vac`, where `y` is the part above the
support of `𝔪` of `t⁻¹ u`. -/
theorem modDatum_completedIdealAddChar_dotProduct [DecidableEq (InfinitePlace E)]
    (u : ι → integralAdeles (𝓞 E) E)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
        (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ)) v =
      W.realIntegrated ε v (W.dataHeisenbergRep ε
        (W.finVec (star (projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
          fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (u i : 𝔸ᶠ[E])))) (W.dataVacuum ε)) := by
  rw [modDatum_eq_realIntegrated,
    W.schrodingerOp_integralBoxResidueLift_completedIdealAddChar_dotProduct
      h𝔪.indicatorOne_support_mul_star_eq_zero 𝔪.finitePart_ne_bot ht u, projOn_dataVacuum]

end TauCeti.WeilData

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree) {t : (𝔸ᶠ[E])ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
    ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)

include ht in
/-- **A scalar above `𝔪` on the named point mass.** Let `t` generate the finite part of a
conjugation-free modulus `𝔪` with support `S`, and let `g ∈ G_f` be the scalar `z`, supported on
`S ∪ conj S`, with `z⁻¹ = t` at the places of `S`. For `w ∈ Ôⁱ`,
`ω(g)` carries the datum named by the lift of the point mass at the residue of `w` to
`conj χ_𝔸(det g_S)` times the translate `ϱ(finVec(-e_S (t⁻¹ w))) P^S f`. -/
theorem dataWeilRep_ofFinite_schrodingerOp_single
    {g : finiteAdelicUnitaryGroup E ι} {z : (𝔸ᶠ[E])ˣ}
    (hgz : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z)
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E ι
      ((𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))))
    (hzt : indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
        ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (t : 𝔸ᶠ[E]))
    [DecidableEq (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (w : ι → integralAdeles (𝓞 E) E) (f : W.spaceOfData ε) :
    W.dataWeilRep ε h₄ h₇ (adelicUnitaryGroup.ofFinite E ε g)
        (W.schrodingerOp ε h𝔪.indicatorOne_support_mul_star_eq_zero
          (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
            𝔪.finitePart_ne_bot (Pi.single (Ideal.Quotient.mk _ ∘ w) 1)) f) =
      conj (W.adelicChar.finitePart (det ((isIdempotentElem_indicatorOne
          (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).cutGL (g : GL ι 𝔸ᶠ[E]))) : ℂ) •
        W.dataHeisenbergRep ε (W.finVec (-projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
          fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w i : 𝔸ᶠ[E])))
          (W.projOn ε (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) f) := by
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  set S := (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  have hΨ := isSchwartzBruhatAbove_integralBoxResidueLift (K := E) (ι := ι) S
    𝔪.finitePart_ne_bot (Pi.single (Ideal.Quotient.mk _ ∘ w) 1)
  -- the moved lift is the Schrödinger translate of the box by `y = -e_S (t⁻¹ w)`
  have hfun := W.integralBoxResidueLift_single_inv_smul_eq_schrodingerAct h𝔪 ht hgz hzt w
  have hc' := W.mem_range_schrodingerCombination hc hΨ
  -- the lift, with the membership proof `hc'`
  rw [show W.integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot
      (Pi.single (Ideal.Quotient.mk _ ∘ w) 1) = ⟨_, hc'⟩ from
      Subtype.ext (W.coe_integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot _),
    W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hΨ hg]
  congr 1
  have hmem : (fun x ↦ integralBoxResidueLift S 𝔪.finitePart
      (Pi.single (Ideal.Quotient.mk _ ∘ w) 1) (g⁻¹ • x)) ∈
        LinearMap.range (W.schrodingerCombination (n := ι) S) :=
    W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)
  have key (h₁ : (fun x ↦ integralBoxResidueLift S 𝔪.finitePart
      (Pi.single (Ideal.Quotient.mk _ ∘ w) 1) (g⁻¹ • x)) ∈
        LinearMap.range (W.schrodingerCombination (n := ι) S)) :
      W.schrodingerOp ε hc ⟨_, h₁⟩ = W.schrodingerOp ε hc ⟨_, hfun ▸ hmem⟩ :=
    congrArg _ (Subtype.ext hfun)
  -- `y` lies above `S`, so the projection to `S ∪ conj S` keeps it
  rw [key, schrodingerOp_schrodingerAct_indicator, projectPlaces_neg,
    projectPlaces_projectPlaces_of_subset Set.subset_union_left]

end TauCeti.WeilData

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {𝔪 : Modulus E} {t : (𝔸ᶠ[E])ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
    ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)

include ht in
/-- **The size of the constant of a scalar above `𝔪`.** For the scalar `z⁻¹` on `ι`, with `z = t`
above the support `S` of `𝔪`, `|χ_𝔸(det g_S)|² · #(R_𝔪^ι) = 1`, where `R_𝔪 = Ô / 𝔪 Ô`. -/
theorem norm_sq_adelicChar_finitePart_det_cutGL_mul_card {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : GL ι 𝔸ᶠ[E]} {z : (𝔸ᶠ[E])ˣ}
    (hgz : g = GeneralLinearGroup.scalar ι z⁻¹)
    (hzt : indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (z : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) * (t : 𝔸ᶠ[E]))
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] :
    ‖(W.adelicChar.finitePart (det ((isIdempotentElem_indicatorOne
      (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).cutGL g)) : ℂ)‖ ^ 2 *
        Fintype.card (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) = 1 := by
  set e := indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  set u : 𝔸ᶠ[E] := e * ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) + (1 - e)
  -- `m = u t = e_S + (1 - e_S) t` is a local unit everywhere: it is `1` above `S`, and `t_v` at the
  -- places `v ∉ S`, which do not divide `𝔪`
  set m : 𝔸ᶠ[E] := e + (1 - e) * (t : 𝔸ᶠ[E])
  have hum : u * (t : 𝔸ᶠ[E]) = m := by
    have hz : (z : 𝔸ᶠ[E]) * ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) = 1 := z.mul_inv
    linear_combination (-((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) * hzt + e * hz
  have hm (v : HeightOneSpectrum (𝓞 E)) : Valued.v (m v) = 1 := by
    by_cases hv : v ∈ (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
    · rw [FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply,
        FiniteAdeleRing.one_apply, indicatorOne_apply_of_mem hv, sub_self, zero_mul, add_zero,
        map_one]
    · rw [FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply,
        FiniteAdeleRing.one_apply, indicatorOne_apply_of_notMem hv, sub_zero, one_mul, zero_add]
      exact valued_coe_units_apply_eq_one_of_toFractionalIdeal_eq 𝔪.finitePart_ne_bot ht
        fun h ↦ hv (Finset.mem_coe.2 ((𝔪.mem_support_iff v).2 h))
  have hmu : IsUnit m := FiniteAdeleRing.isUnit_iff.2
    ⟨fun v h ↦ one_ne_zero (by rw [← hm v, h, map_zero]), Filter.Eventually.of_forall hm⟩
  have hm1 : NumberField.FiniteAdeleRing.genIndex E m = 1 := by
    have h1 : toFractionalIdeal hmu.unit = 1 := toFractionalIdeal_eq_one_iff.2 fun v ↦
      adicOrd_eq_zero_iff.2 (by rw [IsUnit.unit_spec]; exact hm v)
    rw [← hmu.unit_spec, NumberField.FiniteAdeleRing.genIndex_units, h1, Units.val_one, map_one]
  have hdet : ((det ((isIdempotentElem_indicatorOne
      (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).cutGL g) : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) =
        u ^ Fintype.card ι := by
    have hdiag : e • (diagonal fun _ : ι ↦ ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) +
        (1 - e) • (1 : Matrix ι ι _) = diagonal fun _ ↦ u := by
      rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add]
      congr 1
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_one]
    rw [val_det_apply, IsIdempotentElem.val_cutGL, hgz, GeneralLinearGroup.coe_scalar,
      scalar_apply, hdiag, det_diagonal, Finset.prod_const, Finset.card_univ]
  have hgen : NumberField.FiniteAdeleRing.genIndex E u * (Ideal.absNorm 𝔪.finitePart : ℚ) = 1 := by
    have h := NumberField.FiniteAdeleRing.genIndex_units t
    rw [ht, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm] at h
    rw [← h, ← map_mul, hum, hm1]
  have hgenR := congrArg (Rat.cast : ℚ → ℝ) hgen
  push_cast at hgenR
  rw [W.norm_finitePart_adelicChar_sq, hdet, map_pow,
    Fintype.card_fun, ← Nat.card_eq_fintype_card
      (α := integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
    natCard_quotient_completedIdeal E 𝔪.finitePart_ne_bot]
  push_cast
  rw [← mul_pow, hgenR, one_pow]

end TauCeti.WeilData
