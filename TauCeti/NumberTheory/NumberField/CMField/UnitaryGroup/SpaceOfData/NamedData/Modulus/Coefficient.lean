/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteRestriction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.PointMass
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection

/-!
# Coefficients of data modulo an ideal

Let `E` be a CM field with Weil data `W`, `𝔪` a conjugation-free modulus, `R_𝔪 = Ô / 𝔪 Ô` its
residues, and `ε` signs on a finite type `ι`. For a function `Ψ` on `R_𝔪^ι` and a Fock vector `v`
of the real coordinates, `v ⊗ (lift Ψ · vac)` is the datum modulo `𝔪`
(`TauCeti.WeilData.modDatum`); for `v` the Fock vacuum it is `F_Ψ = lift Ψ · vac`, a vector of the
finite part. Coefficients of data modulo `𝔪` split into a real and a finite factor:
`⟨v ⊗ F_Ψ, ϱ(z) (w ⊗ F_Ψ′)⟩ = ⟨v, ϱ(κ⁻¹ z_∞) w⟩ · ⟨F_Ψ, ϱ(0, z_f) F_Ψ′⟩`.

For the characters `x ↦ ψ_𝔪(x·b)` of `R_𝔪^ι`, with `ψ_𝔪` the primitive character of `R_𝔪`
(`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`), `F_b` is a translate `ϱ(finVec Y_b) vac`
of the vacuum. Its coefficient against `ϱ_f(y)` is the phase `ψ₀(Y_b^* y)` if `y ∈ Ôⁱ` and `0`
otherwise (`TauCeti.WeilData.innerSL_dataHeisenbergRep_finVec_dataVacuum_finHeisenbergOp`). The
phases are the characters `b ↦ ψ_𝔪(b·(y mod 𝔪 Ô))`, so by orthogonality the sum over all `b` is
`#R_𝔪^ι` if `y ∈ (𝔪 Ô)ⁱ` and `0` otherwise: summing over the characters keeps only the
translations divisible by `𝔪`.

## Main results

* `TauCeti.WeilData.innerSL_modDatum_dataHeisenbergRep_modDatum`: coefficients of data modulo `𝔪`
  split into a Fock coefficient and a coefficient of the finite parts.
* `TauCeti.WeilData.modDatum_completedIdealAddChar_dotProduct_vacuum`: the datum of a character
  modulo `𝔪` is a translate of the vacuum.
* `TauCeti.WeilData.modDatum_completedIdealAddChar_dotProduct`: for any Fock vector `v`, the
  datum modulo `𝔪` of a character and `v` is `v` tensored with that translate.
* `TauCeti.WeilData.innerSL_modDatum_completedIdealAddChar_finHeisenbergOp_coe`,
  `TauCeti.WeilData.innerSL_modDatum_completedIdealAddChar_finHeisenbergOp_of_notMem`: its
  coefficients are character values at integral translations and vanish at the others.
* `TauCeti.WeilData.sum_innerSL_modDatum_completedIdealAddChar_finHeisenbergOp`,
  `TauCeti.WeilData.sum_innerSL_modDatum_completedIdealAddChar_dataHeisenbergRep`: the sums over
  the characters modulo `𝔪`.
* `TauCeti.WeilData.matrixTraceChar`: the additive character `y ↦ ψ_𝔪(tr(y Λ))` of matrices of
  residues modulo `𝔪 Ô`.

## Attribution

Adapted from `New.Rows.dataInner_traceChar` and `New.Rows.sum_dataInner_traceChar_div_card` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the characters are the
trace characters of matrices modulo `𝔪`, the residues are taken in `𝒪_E / 𝔪`, and the
coefficients are taken after the Weil action of a point. Here the characters are the dot-product
characters of `R_𝔪^ι`, and the Weil action is left to `TauCeti.WeilData.innerSL_pairWeilRep` and
`TauCeti.WeilData.pairWeilRep_dataHeisenbergRep`. The character `matrixTraceChar` is the datum
`ψ_Λ` written inline in `New.Data.choiceFn` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of the same repository and commit.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- The datum modulo `𝔪` of the Fock vacuum is the lift of `Ψ` applied to the vacuum of the space of
data: `vac ⊗ (lift Ψ · vac) = lift Ψ · vac`. -/
theorem modDatum_vacuum
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    W.modDatum (ε := ε) h𝔪 Ψ ReproducingModel.vacuum =
      W.schrodingerOp ε h𝔪.indicatorOne_support_mul_star_eq_zero
        (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
          𝔪.finitePart_ne_bot Ψ) (W.dataVacuum ε) := by
  rw [modDatum_def, ← projReal_apply, W.projReal_eq_self_of_mem_finitePart ε
    (W.schrodingerOp_mem_finitePart _ _ (W.dataVacuum_mem_finitePart ε))]

/-- The datum modulo `𝔪` of the Fock vacuum lies in the finite part of the space of data. -/
theorem modDatum_vacuum_mem_finitePart
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    W.modDatum (ε := ε) h𝔪 Ψ ReproducingModel.vacuum ∈ W.finitePart ε := by
  rw [modDatum_vacuum]
  exact W.schrodingerOp_mem_finitePart _ _ (W.dataVacuum_mem_finitePart ε)

/-- **Coefficients of data modulo `𝔪` split into a real and a finite factor**:
`⟨v ⊗ (lift Ψ · vac), ϱ(z) (w ⊗ (lift Ψ′ · vac))⟩` is the Fock coefficient
`⟨v, ϱ(κ⁻¹ z_∞) w⟩` times the coefficient `⟨lift Ψ · vac, ϱ(0, z_f) (lift Ψ′ · vac)⟩` of the
finite parts, the data modulo `𝔪` of the Fock vacuum. -/
theorem innerSL_modDatum_dataHeisenbergRep_modDatum
    (Ψ Ψ' : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v w : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε))
    (z : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    ReproducingModel.innerSL (W.modDatum h𝔪 Ψ v)
        (W.dataHeisenbergRep ε z (W.modDatum h𝔪 Ψ' w)) =
      ReproducingModel.innerSL v (ReproducingModel.heisenbergRep (W.realCoord.symm z.1) w) *
        ReproducingModel.innerSL (W.modDatum (ε := ε) h𝔪 Ψ ReproducingModel.vacuum)
          (W.dataHeisenbergRep ε (0, z.2)
            (W.modDatum (ε := ε) h𝔪 Ψ' ReproducingModel.vacuum)) := by
  have hF := W.modDatum_vacuum_mem_finitePart (ε := ε) h𝔪
  -- `(0, z_f)` is the finite vector of `α⁻¹ z_f`, so it preserves the finite part.
  have hz : W.dataHeisenbergRep ε (0, z.2)
      (W.modDatum (ε := ε) h𝔪 Ψ' ReproducingModel.vacuum) ∈ W.finitePart ε := by
    have h0 : ((0, z.2) : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) =
        W.finVec (W.α⁻¹ • z.2) := by
      rw [finVec_apply, smul_inv_smul]
    rw [h0]
    exact W.dataHeisenbergRep_finVec_mem_finitePart ε _ (hF Ψ')
  have hΨ := hF Ψ
  rw [modDatum_vacuum] at hΨ hz
  rw [W.modDatum_def h𝔪 Ψ v, W.modDatum_def h𝔪 Ψ' w, dataHeisenbergRep_realIntegrated,
    innerSL_realIntegrated, modDatum_vacuum, modDatum_vacuum,
    W.projReal_eq_self_of_mem_finitePart ε hΨ,
    W.projReal_eq_self_of_mem_finitePart ε hz]

variable {t : (𝔸ᶠ[E])ˣ} (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
  ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)

/-- **The datum of a character modulo `𝔪`**: for `u ∈ Ôⁱ`, the datum modulo `𝔪` of the Fock
vacuum and the character `x ↦ ψ_𝔪(x·(u mod 𝔪 Ô))` is the translate `ϱ(finVec(y^*)) vac`, where
`y` is the part above the support of `𝔪` of `t⁻¹ u`. -/
theorem modDatum_completedIdealAddChar_dotProduct_vacuum (u : ι → integralAdeles (𝓞 E) E) :
    W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
        (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ)) ReproducingModel.vacuum =
      W.dataHeisenbergRep ε (W.finVec (star (projectPlaces (𝔪.support : Set _)
        fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * u i))) (W.dataVacuum ε) := by
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  rw [modDatum_vacuum, (Subtype.ext (W.coe_integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot _) :
      W.integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot _ =
        ⟨_, W.integralBoxResidueLift_mem_range_schrodingerCombination hc 𝔪.finitePart_ne_bot _⟩),
    W.schrodingerOp_integralBoxResidueLift_completedIdealAddChar_dotProduct, projOn_dataVacuum]

/-- **The datum modulo `𝔪` of a character.** For `u ∈ Ôⁱ`, the datum modulo `𝔪` of
`x ↦ ψ_𝔪(x · (u mod 𝔪))` and `v` is `v ⊗ ϱ(finVec(y^*)) vac`, where `y` is the part above the
support of `𝔪` of `t⁻¹ u`. -/
theorem modDatum_completedIdealAddChar_dotProduct (u : ι → integralAdeles (𝓞 E) E)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
        (x ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ)) v =
      W.realIntegrated ε v (W.dataHeisenbergRep ε
        (W.finVec (star (projectPlaces (𝔪.support : Set _)
          fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * u i))) (W.dataVacuum ε)) := by
  rw [modDatum_eq_realIntegrated,
    W.schrodingerOp_integralBoxResidueLift_completedIdealAddChar_dotProduct
      h𝔪.indicatorOne_support_mul_star_eq_zero 𝔪.finitePart_ne_bot ht u, projOn_dataVacuum]

/-- **Coefficients of the datum of a character at integral translations**: for
`z ∈ Ôⁱ`, the coefficient `⟨F_b, ϱ_f(z) F_b⟩` of the datum `F_b` modulo `𝔪` of the Fock vacuum and
the character `x ↦ ψ_𝔪(x·b)` is the character value `ψ_𝔪((z mod 𝔪 Ô)·b)`. -/
theorem innerSL_modDatum_completedIdealAddChar_finHeisenbergOp_coe
    (b : ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)
    (z : ι → integralAdeles (𝓞 E) E) :
    ReproducingModel.innerSL
        (W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
          W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ b) : ℂ))
          ReproducingModel.vacuum)
        (W.finHeisenbergOp ε (fun i ↦ (z i : 𝔸ᶠ[E]))
          (W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ b) : ℂ))
            ReproducingModel.vacuum)) =
      completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
        𝔪.finitePart_ne_bot ht ((fun i ↦ Ideal.Quotient.mk _ (z i)) ⬝ᵥ b) := by
  set S : Set (HeightOneSpectrum (𝓞 E)) := ↑𝔪.support
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left b
  have hS : ∀ v : HeightOneSpectrum (𝓞 E), 𝔪.finitePart ≤ v.asIdeal → v ∈ S := fun v h ↦
    Finset.mem_coe.2 ((Modulus.mem_support_iff 𝔪 v).2 (Ideal.dvd_iff_le.2 h))
  -- The datum is a translate of the vacuum, whose coefficient is a phase; the place
  -- projection does not change residues modulo `𝔪 Ô`.
  have hz : (fun i ↦ (z i : 𝔸ᶠ[E])) ∈ piIntegralAdeles (𝓞 E) E ι :=
    mem_piIntegralAdeles.2 fun i ↦ (z i).prop
  rw [W.modDatum_completedIdealAddChar_dotProduct_vacuum h𝔪 ht,
    innerSL_dataHeisenbergRep_finVec_dataVacuum_finHeisenbergOp,
    ← integralBoxResidue_coe_eq_mk hS z]
  simp only [hz, ite_true]
  simp only [dotProduct, Function.comp_apply, integralBoxResidue_apply, ← map_mul, ← map_sum,
    completedIdealAddChar_mk, star_star]
  congr 2
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
  ring

open scoped Classical in
/-- Off the integral vectors the coefficient `⟨F_b, ϱ_f(y) F_b⟩` of the datum `F_b` modulo `𝔪` of
the Fock vacuum and a character `x ↦ ψ_𝔪(x·b)` vanishes. -/
theorem innerSL_modDatum_completedIdealAddChar_finHeisenbergOp_of_notMem
    (b : ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) {y : ι → 𝔸ᶠ[E]}
    (hy : y ∉ piIntegralAdeles (𝓞 E) E ι) :
    ReproducingModel.innerSL
        (W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
          W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ b) : ℂ))
          ReproducingModel.vacuum)
        (W.finHeisenbergOp ε y
          (W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ b) : ℂ))
            ReproducingModel.vacuum)) = 0 := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left b
  rw [W.modDatum_completedIdealAddChar_dotProduct_vacuum h𝔪 ht,
    innerSL_dataHeisenbergRep_finVec_dataVacuum_finHeisenbergOp]
  simp only [hy, ite_false]

open scoped Classical in
/-- **The sum over the characters modulo `𝔪`**: summing the coefficients
`⟨F_b, ϱ_f(y) F_b⟩` of the data `F_b` modulo `𝔪` of the Fock vacuum and the characters
`x ↦ ψ_𝔪(x·b)`, over all `b ∈ (Ô / 𝔪 Ô)ⁱ`, gives `#(Ô / 𝔪 Ô)ⁱ` if `y ∈ (𝔪 Ô)ⁱ` and `0`
otherwise. -/
theorem sum_innerSL_modDatum_completedIdealAddChar_finHeisenbergOp
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] (y : ι → 𝔸ᶠ[E]) :
    ∑ b : ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart,
        ReproducingModel.innerSL
          (W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ b) : ℂ))
            ReproducingModel.vacuum)
          (W.finHeisenbergOp ε y
            (W.modDatum (ε := ε) h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ b) : ℂ))
              ReproducingModel.vacuum)) =
      if ∃ z : ι → integralAdeles (𝓞 E) E, (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧
          (fun i ↦ (z i : 𝔸ᶠ[E])) = y then
        (Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ) ^
          Fintype.card ι
      else 0 := by
  by_cases hy : y ∈ piIntegralAdeles (𝓞 E) E ι
  · -- Sum the characters `b ↦ ψ_𝔪((z mod 𝔪 Ô)·b)` of the integral vector `z = y`.
    set z : ι → integralAdeles (𝓞 E) E := fun i ↦ ⟨y i, mem_piIntegralAdeles.1 hy i⟩
    have hyz : y = fun i ↦ (z i : 𝔸ᶠ[E]) := rfl
    have hprim := isPrimitive_completedIdealAddChar W.selfDualAddChar
      W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht
    have hsum := AddChar.sum_apply_dotProduct
      (hprim.compMulHom_of_isPrimitive (f := Circle.coeHom) Circle.coe_injective)
      (fun i ↦ Ideal.Quotient.mk _ (z i))
    simp only [MonoidHom.coe_compAddChar, Function.comp_apply] at hsum
    simp only [hyz, innerSL_modDatum_completedIdealAddChar_finHeisenbergOp_coe]
    refine hsum.trans (if_congr ⟨fun h ↦ ⟨z, fun i ↦ ?_, rfl⟩, ?_⟩ rfl rfl)
    · exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using congrFun h i)
    · rintro ⟨z', hz', hzy⟩
      funext i
      rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
        show z i = z' i from Subtype.ext (congrFun hzy i).symm]
      exact hz' i
  · have hne : ¬ ∃ z : ι → integralAdeles (𝓞 E) E, (∀ i, z i ∈ completedIdeal E 𝔪.finitePart) ∧
        (fun i ↦ (z i : 𝔸ᶠ[E])) = y := by
      rintro ⟨z, -, rfl⟩
      exact hy (mem_piIntegralAdeles.2 fun i ↦ (z i).prop)
    simp only [W.innerSL_modDatum_completedIdealAddChar_finHeisenbergOp_of_notMem h𝔪 ht _ hy,
      Finset.sum_const_zero, hne, ite_false]

open scoped Classical in
/-- **The sum over the characters modulo `𝔪` of coefficients of data**: summing
`⟨v ⊗ F_b, ϱ(z) (w ⊗ F_b)⟩` over all `b ∈ (Ô / 𝔪 Ô)ⁱ`, with `F_b` the datum of the character
`x ↦ ψ_𝔪(x·b)`, gives the Fock coefficient `⟨v, ϱ(κ⁻¹ z_∞) w⟩` times `#(Ô / 𝔪 Ô)ⁱ · semi(y)⁻¹`
if `y = α⁻¹ z_f` lies in `(𝔪 Ô)ⁱ`, and `0` otherwise. -/
theorem sum_innerSL_modDatum_completedIdealAddChar_dataHeisenbergRep
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (v w : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε))
    (z : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    ∑ b : ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart,
        ReproducingModel.innerSL
          (W.modDatum h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ b) : ℂ)) v)
          (W.dataHeisenbergRep ε z
            (W.modDatum h𝔪 (fun x ↦ (completedIdealAddChar W.selfDualAddChar
              W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (x ⬝ᵥ b) : ℂ)) w)) =
      ReproducingModel.innerSL v (ReproducingModel.heisenbergRep (W.realCoord.symm z.1) w) *
        if ∃ y : ι → integralAdeles (𝓞 E) E, (∀ i, y i ∈ completedIdeal E 𝔪.finitePart) ∧
            (fun i ↦ (y i : 𝔸ᶠ[E])) = W.α⁻¹ • z.2 then
          (((W.semichar (W.α⁻¹ • z.2))⁻¹ : Circle) : ℂ) *
            (Fintype.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ) ^
              Fintype.card ι
        else 0 := by
  -- Split off the Fock coefficient, and write `ϱ(0, z_f)` as a multiple of `ϱ_f(α⁻¹ z_f)`.
  have h0 : ((0, z.2) : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) =
      W.finVec (W.α⁻¹ • z.2) := by
    rw [finVec_apply, smul_inv_smul]
  simp only [innerSL_modDatum_dataHeisenbergRep_modDatum, h0,
    dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, map_smul, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    W.sum_innerSL_modDatum_completedIdealAddChar_finHeisenbergOp h𝔪 ht, mul_ite, mul_zero]

/-- The additive character `y ↦ ψ_𝔪(tr(y Λ))` of the residues modulo `𝔪 Ô` of the maps
`n′ × n`, attached to a matrix `Λ` of residues, with `ψ_𝔪` the primitive character
`completedIdealAddChar` of `Ô / 𝔪 Ô` for the idele `t` representing `𝔪`. -/
def matrixTraceChar {n n' : Type*} [Fintype n] [Fintype n']
    (Λ : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
    (y : n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) : ℂ :=
  completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
    𝔪.finitePart_ne_bot ht (y ⬝ᵥ fun p ↦ Λ p.2 p.1)

omit [DecidableEq (InfinitePlace E)] in
/-- The value of `matrixTraceChar` at `y` is `ψ_𝔪(tr(y Λ))`. -/
theorem matrixTraceChar_apply {n n' : Type*} [Fintype n] [Fintype n']
    (Λ : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
    (y : n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) :
    W.matrixTraceChar ht Λ y = completedIdealAddChar W.selfDualAddChar
      W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot ht (y ⬝ᵥ fun p ↦ Λ p.2 p.1) :=
  (rfl)

end TauCeti.WeilData
