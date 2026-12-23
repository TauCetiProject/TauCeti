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
a finite idele with `t Ô = 𝔪_f Ô` and `t_v = 1` off `S`. Let `g ∈ G_f` be a scalar `z`, supported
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

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree) {t : (𝔸ᶠ[E])ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
    ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)
  (ht1 : ∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E))), (t : 𝔸ᶠ[E]) v = 1)

include h𝔪 ht ht1 in
/-- Let `t` generate the finite part of a conjugation-free modulus `𝔪`, with `t_v = 1` off the
support `S` of `𝔪`, and let `g ∈ G_f` be the scalar `z` with `z⁻¹ = t` at the places of `S`. The
lift of the point mass at the residue of `w ∈ Ôⁱ`, moved by `g`, is the Schrödinger translate by
`-e_S (t⁻¹ w)` of the indicator of the box `B_S`. -/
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
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  set S := (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  set y : ι → 𝔸ᶠ[E] := -projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w i : 𝔸ᶠ[E])
  -- `g⁻¹` multiplies by `t` at the places of `S`
  have hsmul (x : ι → 𝔸ᶠ[E]) : projectPlaces S (g⁻¹ • x) = projectPlaces S ((t : 𝔸ᶠ[E]) • x) := by
    have h : g⁻¹ • x = ((z⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) • x := by
      rw [Subgroup.smul_def, Subgroup.coe_inv, hgz, ← map_inv, Units.smul_def,
        GeneralLinearGroup.coe_scalar, smul_eq_mulVec, scalar_apply]
      funext i
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rw [h, projectPlaces_eq_smul, projectPlaces_eq_smul, smul_smul, smul_smul, hzt]
  funext x
  rw [integralBoxResidueLift_single_eq_indicator 𝔪.finitePart_ne_bot ht ht1 w (hsmul x),
    schrodingerAct_apply]
  -- the phase is trivial: `y` lies above `S`, and `e_S conj e_S = 0`
  have hphase : algebraMap E 𝔸ᶠ[E] 2⁻¹ * indicatorOne S * (star y ⬝ᵥ (2 • x + y)) = 0 := by
    have hy : star y = -(star (indicatorOne (K := E) S) •
        star fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w i : 𝔸ᶠ[E])) := by
      rw [star_neg, projectPlaces_eq_smul, star_smul]
    rw [hy, neg_dotProduct, smul_dotProduct, smul_eq_mul, mul_neg, ← mul_assoc,
      mul_assoc _ (indicatorOne S), hc, mul_zero, zero_mul, neg_zero]
  rw [hphase, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, sub_eq_add_neg]

include ht ht1 in
/-- **A scalar above `𝔪` on the named point mass.** Let `t` generate the finite part of a
conjugation-free modulus `𝔪`, with `t_v = 1` off the support `S` of `𝔪`, and let `g ∈ G_f` be the
scalar `z`, supported on `S ∪ conj S`, with `z⁻¹ = t` at the places of `S`. For `w ∈ Ôⁱ`,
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
  set y : ι → 𝔸ᶠ[E] := -projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (w i : 𝔸ᶠ[E])
  -- the moved lift is the Schrödinger translate of the box by `y`
  have hfun := W.integralBoxResidueLift_single_inv_smul_eq_schrodingerAct h𝔪 ht ht1 hgz hzt w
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
  rw [key, schrodingerOp_schrodingerAct_indicator,
    projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc]
  -- `y` lies above `S`, so the projection to `S ∪ conj S` keeps it
  have hy : indicatorOne (K := E) S • y = y := by
    simp only [y, projectPlaces_eq_smul, smul_neg, smul_smul, (isIdempotentElem_indicatorOne S).eq]
  have hy' : star (indicatorOne (K := E) S) • y = 0 := by
    rw [← hy, smul_smul, mul_comm, hc, zero_smul]
  rw [add_smul, hy, hy', add_zero]

variable [DecidableEq (InfinitePlace E)]

include ht in
/-- **The datum modulo `𝔪` of a character.** For `u ∈ Ôⁱ`, the datum modulo `𝔪` of
`x ↦ ψ_𝔪(x · (u mod 𝔪))` and `v` is `v ⊗ ϱ(finVec(y^*)) vac`, where `y` is the part above the
support of `𝔪` of `t⁻¹ u`. -/
theorem modDatum_completedIdealAddChar_dotProduct (u : ι → integralAdeles (𝓞 E) E)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
        (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ)) v =
      W.realIntegrated ε v (W.dataHeisenbergRep ε
        (W.finVec (star (projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
          fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (u i : 𝔸ᶠ[E])))) (W.dataVacuum ε)) := by
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  set Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ :=
    fun x ↦ (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
      𝔪.finitePart_ne_bot ht (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ)
  have hmem : integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ ∈
      LinearMap.range (W.schrodingerCombination (n := ι)
        (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))) :=
    W.coe_integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot Ψ ▸
      (W.integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot Ψ).property
  -- the lift, with the membership proof `hmem`
  rw [modDatum_def, show W.integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot Ψ = ⟨_, hmem⟩ from
      Subtype.ext (W.coe_integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot Ψ),
    W.schrodingerOp_integralBoxResidueLift_completedIdealAddChar_dotProduct hc
      𝔪.finitePart_ne_bot ht u hmem, projOn_dataVacuum]


end TauCeti.WeilData
