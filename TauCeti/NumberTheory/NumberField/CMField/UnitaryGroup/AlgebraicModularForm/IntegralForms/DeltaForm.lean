/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.DeltaForm.Norm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.DeltaForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.CMField

/-!
# The gauge and the size of class forms

On the standard definite hermitian space of rank `n` of a CM field `E` with a CM type `Φ`, with the
weight representation of weight `(μ, e)`, let `K` be an open level and `χ` a character of `K` with
open kernel and values of finite order. The class form `δ_x(v)` of level `(K, χ)`
(`TauCeti.FramedHermitianSpace.levelDeltaForm`) is controlled by `v`:

* if `K` is integral at the primes that the embeddings `j ∘ conj ∘ Φ_τ` induce, then at every point
  the value of `δ_x(v)` has gauge at most the gauge of `v` at `x`;
* for an endomorphism `σ` of `ℂ`, the `σ`-conjugate of every value of `δ_x(v)` has norm at most
  `#Aut(x)` times that of `σ ∘ v`, where `Aut(x) = Γ_f ∩ x K x⁻¹` is the stabiliser of `x K` among
  the rational points.

The first is the ultrametric bound `TauCeti.seminorm_deltaForm_le_of_isNonarchimedean`, since
each term of the sum defining `δ_x(v)` has gauge at `g` equal to the gauge of `v` at `x`; the
second is the bound `TauCeti.seminorm_deltaForm_le_natCard_mul` for the norm of the Gram inner
product, which rational points keep.

## Main results

* `TauCeti.CMType.weylGauge_levelDeltaForm_le`: the gauge of a class form.
* `TauCeti.CMType.norm_ofCoords_comp_coefficientRep_schurWeightRep_standard`: rational points keep
  the norm of `σ`-conjugates.
* `TauCeti.CMType.norm_ofCoords_comp_levelDeltaForm_le`: the size of the `σ`-conjugates of a class
  form.

## Provenance

This follows `New.Rows.weylGauge_deltaForm_le` and `New.Rows.weylNormSq_deltaForm_le` of
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` in the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descending from grh-lean, Copyright 2026 Anthropic, PBC).
-/
public section

open Matrix NumberField Representation TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

variable {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))
-- The primes of `E` induced by the embeddings `σ τ`.
local notation "𝔓" => Set.range fun τ : InfinitePlace E ↦
  RingHom.padicPrime (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ))) p

/-- **The gauge of a class form** (AdelicUnitaryGroupsAndAlgebraicModularForms 6.6 (c)). For an
open level `K` integral at the primes that the embeddings induce and a character `χ` of `K` with
open kernel and values of finite order, the value at `g` of the class form `δ_x(v)` has gauge at
`g` at most the gauge of `v` at `x`. -/
theorem weylGauge_levelDeltaForm_le {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (hKp : K ≤ integralOn E (Fin n) 𝔓) {χ : K →* ℂ} (hχ : IsOpen (χ.ker : Set K))
    (hχf : ∀ k, IsOfFinOrder (χ k)) (x : finiteAdelicUnitaryGroup E (Fin n))
    (v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) (g : finiteAdelicUnitaryGroup E (Fin n)) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g
        (((X).levelDeltaForm ρ hK hχ x v).val.val g).coords ≤
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) x v.coords := by
  -- The gauge at each point, as a seminorm on `WeylCoord`.
  let q : finiteAdelicUnitaryGroup E (Fin n) →
      AddGroupSeminorm (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) := fun y ↦
    (weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) y).comp
      (WeylCoord.toCoords _ μ).toLinearMap.toAddMonoidHom
  have hq (y w) : q y w = weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) y w.coords := by
    rw [AddGroupSeminorm.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
      WeylCoord.toCoords_apply]
  let φ := (X).finiteRationalEmbedding
  have hφ : Function.Injective φ := (X).finiteRationalEmbedding_injective
  let _ := rangeDistribMulAction ((X).coefficientRep ρ) hφ
  have h := seminorm_deltaForm_le_of_isNonarchimedean (Γ := φ.range) χ q x v ?_ g
    fun a b ↦ by simpa only [hq, WeylCoord.coords_add] using isNonarchimedean_weylGauge g _ _
  · rw [hq, hq] at h
    rw [FramedHermitianSpace.levelDeltaForm_apply_val_val,
      coindDeltaForm_eq_deltaForm _ _ χ hφ (rangeDistribMulAction_smul _ hφ)]
    exact h
  · -- Each term has gauge at `γ x k` equal to the gauge of `v` at `x`.
    rintro ⟨_, γ, rfl⟩ k
    have hχ1 : ‖j (χ k)‖ = 1 := (j.toMonoidHom.isOfFinOrder (hχf k)).norm_eq_one
    have he : (⟨φ γ, γ, rfl⟩ : φ.range) = φ.rangeRestrict γ := rfl
    rw [hq, hq, he, rangeDistribMulAction_smul _ hφ, WeylCoord.coords_smul, weylGauge_smul, hχ1,
      one_mul, coords_coefficientRep_schurWeightRep_standard, MonoidHom.coe_rangeRestrict,
      mul_assoc, weylGauge_padicComponents_finiteRationalEmbedding_mul p
        (fun τ ↦ ComplexEmbedding.conjugate (Φ.embedding τ)),
      weylGauge_padicComponents_mul p σ x (hKp k.property)]

omit [DecidableEq (InfinitePlace E)] in
/-- A rational point of the standard space keeps the norm of the `σ`-conjugate of a vector of the
weight representation, for every endomorphism `σ` of `ℂ`. -/
theorem norm_ofCoords_comp_coefficientRep_schurWeightRep_standard [DecidableEq (InfinitePlace E)]
    (σ' : ℂ →+* ℂ) (γ : unitaryGroupOf (X).gram) (v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    ‖WeylCoord.ofCoords (σ' ∘ ((X).coefficientRep ρ γ v).coords)‖ =
      ‖WeylCoord.ofCoords (N := fun _ : InfinitePlace E ↦ n) (σ' ∘ v.coords)‖ := by
  have hγ : ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᴴ * (γ : GL (Fin n) E) = 1 := by
    have h : star ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) * (X).gram *
        (γ : GL (Fin n) E) = (X).gram := Matrix.mem_unitaryGroupOf_iff.1 γ.property
    simpa [FramedHermitianSpace.gram_standard, Matrix.star_eq_conjTranspose] using h
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, WeylCoord.inner_eq, WeylCoord.inner_eq,
    WeylCoord.toCoords_apply, WeylCoord.toCoords_apply]
  dsimp only
  rw [coords_coefficientRep_schurWeightRep_standard,
    coe_prodSchurRep_eq_kroneckerPi,
    star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField e
      (fun τ ↦ ComplexEmbedding.conjugate (Φ.embedding τ)) hγ σ']

/-- **The size of a class form** (AdelicUnitaryGroupsAndAlgebraicModularForms 6.6 (c)). For an
open level `K`, a character `χ` of `K` with open kernel and values of finite order, a point `x`
with finite stabiliser `Aut(x) = Γ_f ∩ x K x⁻¹` and an endomorphism `σ` of `ℂ`, the
`σ`-conjugate of the value at `g` of the class form `δ_x(v)` has norm at most `#Aut(x)` times
that of `σ ∘ v`. -/
theorem norm_ofCoords_comp_levelDeltaForm_le (σ' : ℂ →+* ℂ)
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) {χ : K →* ℂ}
    (hχ : IsOpen (χ.ker : Set K)) (hχf : ∀ k, IsOfFinOrder (χ k))
    (x : finiteAdelicUnitaryGroup E (Fin n))
    [Finite (mackeySubgroup x K (X).finiteRationalPoints)]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) (g : finiteAdelicUnitaryGroup E (Fin n)) :
    ‖WeylCoord.ofCoords (σ' ∘ (((X).levelDeltaForm ρ hK hχ x v).val.val g).coords)‖ ≤
      Nat.card (mackeySubgroup x K (X).finiteRationalPoints) *
        ‖WeylCoord.ofCoords (N := fun _ : InfinitePlace E ↦ n) (σ' ∘ v.coords)‖ := by
  -- The norm of the `σ`-conjugate, as a seminorm.
  let c : WeylCoord (fun _ : InfinitePlace E ↦ n) μ →+ WeylCoord (fun _ : InfinitePlace E ↦ n) μ :=
    { toFun := fun w ↦ WeylCoord.ofCoords (σ' ∘ w.coords)
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  let q : AddGroupSeminorm (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
    (normAddGroupSeminorm _).comp c
  have hq (w) : q w = ‖WeylCoord.ofCoords (σ' ∘ w.coords)‖ := (rfl)
  let φ := (X).finiteRationalEmbedding
  have hφ : Function.Injective φ := (X).finiteRationalEmbedding_injective
  let _ := rangeDistribMulAction ((X).coefficientRep ρ) hφ
  have hfin : Finite (mackeySubgroup x K φ.range) := by
    rw [← FramedHermitianSpace.finiteRationalPoints_def]; infer_instance
  have h := seminorm_deltaForm_le_natCard_mul (Γ := φ.range) χ (fun _ ↦ q) x v ?_ g
  · rw [hq, hq] at h
    rw [FramedHermitianSpace.levelDeltaForm_apply_val_val,
      coindDeltaForm_eq_deltaForm _ _ χ hφ (rangeDistribMulAction_smul _ hφ),
      FramedHermitianSpace.finiteRationalPoints_def]
    exact h
  · rintro ⟨_, γ, rfl⟩ k
    have hσ : ‖σ' (χ k)‖ = 1 := (σ'.toMonoidHom.isOfFinOrder (hχf k)).norm_eq_one
    have he : (⟨φ γ, γ, rfl⟩ : φ.range) = φ.rangeRestrict γ := rfl
    rw [hq, hq, he, rangeDistribMulAction_smul _ hφ, WeylCoord.coords_smul]
    have hc : σ' ∘ (χ k • ((X).coefficientRep ρ γ v).coords) =
        σ' (χ k) • (σ' ∘ ((X).coefficientRep ρ γ v).coords) := by
      funext; simp
    rw [hc, show WeylCoord.ofCoords (σ' (χ k) • (σ' ∘ ((X).coefficientRep ρ γ v).coords)) =
      σ' (χ k) • WeylCoord.ofCoords (σ' ∘ ((X).coefficientRep ρ γ v).coords) from by ext; simp,
      norm_smul, hσ, one_mul, norm_ofCoords_comp_coefficientRep_schurWeightRep_standard]

end TauCeti.CMType
