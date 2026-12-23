/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.StandardMap
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
import TauCeti.LinearAlgebra.Matrix.Kronecker.TwistedTrace
import TauCeti.NumberTheory.NumberField.CMType.InducedCyclic

/-!
# Twisted characters of base changed weights

Let `L / K` be a cyclic extension of CM fields and `σ` a generator of its Galois group. A weight of
`U(n)` over `K` consists of a CM type `Φ` on `K` and a Young diagram `μ v` and a power `e v` of the
determinant at each infinite place `v`. Its base change to `L` consists of the induced CM type and,
at an infinite place `u` of `L`, the diagram and the power at the place of `K` below `u`.

Let `ρ` and `ρ_L` be the representations of the rational points of the standard definite spaces over
`K` and `L` on the coefficients of these weights. There is an endomorphism `s` with
`s ∘ ρ_L δ = ρ_L (σ δ) ∘ s`, and the twisted character `tr (s ∘ ρ_L δ)` is the character of `ρ` at
`γ` when the twisted norm `δ * σ δ * ⋯ * σ^([L : K] - 1) δ` is the image of a rational `γ` over `K`.
The reason is that the infinite places of `L` are the pairs of a `t < [L : K]` and an infinite place
of `K`, so that `ρ_L` is the tensor product of the twists by `σ ^ t` of one representation, and `s`
is the cyclic shift of the factors.

## Main results

* `TauCeti.CMType.coefficientRep_schurWeightRep_standard`: the matrix of a rational point in the
  coefficients of a weight.
* `TauCeti.CMType.exists_trace_mul_coefficientRep_schurWeightRep_eq`: the twisted character.

## References

* J. Arthur, L. Clozel, *Simple algebras, base change and the advanced theory of the trace
  formula*, Annals of Math. Studies 120 (1989).

## Provenance

Adapted from `New.Weight.baseChange` and `New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), generalized from
extensions of prime degree to cyclic extensions.
-/

public section

open Matrix Module NumberField TauCeti.DualWeylModule TauCeti.FramedHermitianSpace

namespace TauCeti.CMType

/-- **The matrix of a rational point in a weight.** On coordinates, a rational point `γ` of the
standard definite space acts in the coefficients of the weight `(Φ, μ, e)` by the Kronecker product
over the infinite places `v` of the Schur matrices of `conj (Φ_v γ)`. -/
theorem coefficientRep_schurWeightRep_standard {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [DecidableEq (InfinitePlace E)] (Φ : CMType E) (n : ℕ) (μ : InfinitePlace E → YoungDiagram)
    (e : InfinitePlace E → ℤ) [∀ v, DecidableEq (BoundedSSYT n (μ v))]
    (γ : unitaryGroupOf (standard E (Fin n)).gram) :
    (standard E (Fin n)).coefficientRep (Φ.schurWeightRep n μ e) γ =
      (WeylCoord.toCoords (fun _ : InfinitePlace E ↦ n) μ).symm.conj
        (kroneckerPi fun v ↦ (schurRep (μ v) (e v)
          (GeneralLinearGroup.map ((starRingEnd ℂ).comp (Φ.embedding v)) (γ : GL (Fin n) E)) :
            Matrix _ _ ℂ)).mulVecLin := by
  -- The component of `γ` at `v`, read through the embedding `Φ_v`, is `Φ_v γ`.
  have hcomp (v : InfinitePlace E) : GeneralLinearGroup.map (starRingEnd ℂ)
      (Φ.unitaryAt v 1 ((standard E (Fin n)).infiniteRationalEmbedding γ) : GL (Fin n) ℂ) =
        GeneralLinearGroup.map ((starRingEnd ℂ).comp (Φ.embedding v)) (γ : GL (Fin n) E) := by
    ext i j
    simp
  refine LinearMap.ext fun ξ ↦ WeylCoord.ext ?_
  rw [coefficientRep_apply, coords_schurWeightRep_apply, coe_prodSchurRep_eq_kroneckerPi]
  simp only [hcomp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, mulVecLin_apply,
    WeylCoord.toCoords_apply, WeylCoord.toCoords_symm_apply]

variable {K L : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] [Algebra K L] {n : ℕ}

omit [NumberField K] [IsCMField K] in
/-- The matrix of the `t`-th iterate of the Galois action of `σ` on a rational point `δ` is `δ` with
`σ ^ t` applied to the entries. -/
private theorem coe_iterate_standardGaloisAction (σ : Gal(L/K)) (t : ℕ)
    (δ : unitaryGroupOf (standard L (Fin n)).gram) :
    (((standardGaloisAction K (Fin n) σ)^[t] δ :
      unitaryGroupOf (standard L (Fin n)).gram) : GL (Fin n) L) =
      GeneralLinearGroup.map ((σ ^ t : Gal(L/K)) : L →+* L) (δ : GL (Fin n) L) := by
  have h : (standardGaloisAction K (Fin n) σ)^[t] δ = standardGaloisAction K (Fin n) (σ ^ t) δ := by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, MulAut.mul_apply]
  rw [h, standardGaloisAction_apply, coe_standardMap]

/-- **Twisted characters of a base changed weight.** Let `L / K` be a cyclic extension of CM fields,
`σ` a generator of `Gal(L/K)`, and `(Φ, μ, e)` a weight over `K`. Let `ρ_L` be the representation of
the rational points over `L` on the coefficients of the base changed weight. Some `s` satisfies
`s ∘ ρ_L δ = ρ_L (σ δ) ∘ s`, and the trace of `s ∘ ρ_L δ` is the character of `(Φ, μ, e)` at `γ`
whenever the twisted norm `δ * σ δ * ⋯ * σ^([L : K] - 1) δ` is the image of `γ`. -/
theorem exists_trace_mul_coefficientRep_schurWeightRep_eq [IsGalois K L]
    [DecidableEq (InfinitePlace K)] [DecidableEq (InfinitePlace L)] (Φ : CMType K)
    (μ : InfinitePlace K → YoungDiagram) (e : InfinitePlace K → ℤ)
    [∀ v, DecidableEq (BoundedSSYT n (μ v))] {σ : Gal(L/K)} (hσ : Subgroup.zpowers σ = ⊤) :
    let ρ_L := (standard L (Fin n)).coefficientRep ((Φ.induced (algebraMap K L)).schurWeightRep n
      (fun u ↦ μ (u.comap (algebraMap K L))) fun u ↦ e (u.comap (algebraMap K L)))
    ∃ s : End ℂ (WeylCoord (fun _ : InfinitePlace L ↦ n) fun u ↦ μ (u.comap (algebraMap K L))),
      (∀ δ, s ∘ₗ ρ_L δ = ρ_L (standardGaloisAction K (Fin n) σ δ) ∘ₗ s) ∧
      ∀ δ γ, (standardGaloisAction K (Fin n) σ).toMonoidHom.twistedNorm (finrank K L) δ =
          standardMap (Fin n) (algebraMap K L) γ →
        LinearMap.trace ℂ _ (s ∘ₗ ρ_L δ) =
          LinearMap.trace ℂ _ ((standard K (Fin n)).coefficientRep (Φ.schurWeightRep n μ e) γ) := by
  intro ρ_L
  have : NeZero (finrank K L) := ⟨finrank_pos.ne'⟩
  -- The embeddings of the induced CM type are the `φ v ∘ σ ^ t`, for extensions `φ v` of `Φ_v`.
  let φ (v : InfinitePlace K) : L →+* ℂ := ComplexEmbedding.lift L (Φ.embedding v)
  have hφ (v : InfinitePlace K) : (φ v).comp (algebraMap K L) = Φ.embedding v :=
    ComplexEmbedding.lift_comp_algebraMap L _
  obtain ⟨i, hbij, hi⟩ := Φ.exists_bijective_embedding_induced hσ hφ
  let ω := (standardGaloisAction K (Fin n) σ).toMonoidHom
  -- `G v` is the representation of the weight at `v`, read through `φ v`.
  let G (v : InfinitePlace K) : unitaryGroupOf (standard L (Fin n)).gram →*
      Matrix (BoundedSSYT n (μ v)) (BoundedSSYT n (μ v)) ℂ :=
    (Units.coeHom _).comp ((schurRep (μ v) (e v)).comp
      ((GeneralLinearGroup.map ((starRingEnd ℂ).comp (φ v))).comp (Subgroup.subtype _)))
  have hG (v : InfinitePlace K) (δ : unitaryGroupOf (standard L (Fin n)).gram) :
      G v δ = (schurRep (μ v) (e v) (GeneralLinearGroup.map ((starRingEnd ℂ).comp (φ v))
        (δ : GL (Fin n) L)) : Matrix _ _ ℂ) := rfl
  obtain ⟨S, hS, hS_trace⟩ := exists_mul_kroneckerPi_iterate _ i hbij G ω
  have hω_coe (t : ℕ) (δ : unitaryGroupOf (standard L (Fin n)).gram) :
      ((ω^[t] δ : unitaryGroupOf (standard L (Fin n)).gram) : GL (Fin n) L) =
        GeneralLinearGroup.map ((σ ^ t : Gal(L/K)) : L →+* L) (δ : GL (Fin n) L) :=
    coe_iterate_standardGaloisAction σ t δ
  let c := (WeylCoord.toCoords (fun _ : InfinitePlace L ↦ n)
    fun u ↦ μ (u.comap (algebraMap K L))).symm
  have hρ (δ : unitaryGroupOf (standard L (Fin n)).gram) : ρ_L δ =
      c.conj (kroneckerPi fun u ↦ G (u.comap (algebraMap K L)) (ω^[i u] δ)).mulVecLin := by
    refine (coefficientRep_schurWeightRep_standard _ n _ _ δ).trans ?_
    refine congrArg (fun A ↦ c.conj (kroneckerPi A).mulVecLin) (funext fun u ↦ ?_)
    rw [hG, hi u, hω_coe, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      RingHom.comp_assoc]
  have hω (δ : unitaryGroupOf (standard L (Fin n)).gram) : ω^[finrank K L] δ = δ := by
    refine Subtype.ext ((hω_coe _ δ).trans ?_)
    rw [← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
    ext a b
    simp
  refine ⟨c.conj S.mulVecLin, fun δ ↦ ?_, fun δ γ h ↦ ?_⟩
  · rw [hρ, hρ, ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp, ← mulVecLin_mul, ← mulVecLin_mul,
      hS δ (hω δ)]
    -- `ω` is the Galois action, as a homomorphism.
    rfl
  · rw [hρ, ← LinearEquiv.conj_comp, ← mulVecLin_mul, LinearMap.trace_conj', trace_mulVecLin_eq,
      hS_trace, coefficientRep_schurWeightRep_standard, LinearMap.trace_conj', trace_mulVecLin_eq]
    refine congrArg (fun A ↦ (kroneckerPi A).trace) (funext fun v ↦ ?_)
    rw [hG, show ω.twistedNorm (finrank K L) δ = _ from h, coe_standardMap,
      ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, RingHom.comp_assoc, hφ]

end TauCeti.CMType
