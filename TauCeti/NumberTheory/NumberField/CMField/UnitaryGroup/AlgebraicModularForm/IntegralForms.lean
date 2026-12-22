/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PadicComponents
public import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Integral algebraic modular forms

Let `j : ℂ → F` be an embedding into an ultrametric normed field over `ℚ_[p]`, for instance
`ℂ → ℂ_[p]`, and let `𝒪 ⊆ ℂ` be the valuation ring `{z | ‖j z‖ ≤ 1}`
(`RingHom.integralScalarSubring`). On the standard definite hermitian space of a CM field `E` with a
CM type `Φ`, a form of the weight `(μ, e)` is integral at a base point `d` if for every finite
adelic point `g` its value `φ(g)` has Weyl gauge at most `1` at `g * d`. The gauge reads finite
adelic points through the embeddings `j ∘ conj ∘ Φ_τ`, because the weight representation acts
through the conjugates of the components `Φ_τ`.

At a level that is integral at the primes induced by these embeddings, a form is integral at `1`
exactly when the coordinates of its values at integral representatives of the classes lie in `𝒪`.
Such representatives always exist (`TauCeti.FramedHermitianSpace.exists_rep_mem_integralOn`).

`Representation.coindIntegralAt` is the same condition for a coefficient space with an action of the
finite adelic group itself. The gauge needs no such action, so `j` need not be surjective here.

## Main definitions

* `TauCeti.CMType.integralFormsAt`: the `𝒪`-module of coinduced functions of gauge at most `1` at a
  base point.
* `TauCeti.CMType.integralFormsOfLevel`: the `𝒪`-module of forms of a level of gauge at most `1` at
  the base point `1`.

## Main results

* `TauCeti.CMType.coords_coefficientRep_schurWeightRep_standard`: rational points act on coordinates
  through the conjugates of the embeddings of the CM type.
* `TauCeti.CMType.mem_integralFormsAt_of_apply_eq_nsmul`: integrality at `d` is kept by
  pointwise multiplication by natural numbers.
* `TauCeti.CMType.coind_apply_mem_integralFormsAt`,
  `TauCeti.CMType.integralFormsAt_eq_integralFormsAt_one_of_mem_integralOn`,
  `TauCeti.CMType.coind_apply_mem_integralFormsAt_one`: right translation by `k` carries
  integrality at `d` to integrality at `k * d`, and integrality at a base point integral at the
  induced primes is integrality at `1`.
* `TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_rep`: integrality is tested on the coordinates
  of the values at integral representatives.

## Provenance

This follows `New.GaugeLe` and `New.integralFormsAt` of
`grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` and `New.Data.integralSourceForms` of
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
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

/-- A rational point of the standard space acts on the coordinates of the weight `(μ, e)` by the
matrix of `TauCeti.DualWeylModule.prodSchurRep` at its images under the conjugates of the embeddings
of the CM type. -/
theorem coords_coefficientRep_schurWeightRep_standard (γ : unitaryGroupOf (X).gram)
    (ξ : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    ((X).coefficientRep ρ γ ξ).coords =
      (prodSchurRep (N := fun _ ↦ n) μ e fun τ ↦
        GeneralLinearGroup.map (ComplexEmbedding.conjugate (Φ.embedding τ))
          (γ : GL (Fin n) E)).val *ᵥ ξ.coords := by
  rw [FramedHermitianSpace.coefficientRep_apply, coords_schurWeightRep_apply]
  congr 3
  funext τ
  ext a b
  simp [GeneralLinearGroup.map_apply, FramedHermitianSpace.coe_infiniteRationalEmbedding,
    ComplexEmbedding.conjugate_coe_eq]

variable {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j
local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))
-- The primes of `E` induced by the embeddings `σ τ`.
local notation "𝔓" => Set.range fun τ : InfinitePlace E ↦
  RingHom.padicPrime (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ))) p

/-- The `𝒪`-module of the coinduced functions `φ` of the weight `(μ, e)` that are integral at the
base point `d`: for every finite adelic point `g`, the value `φ(g)` has gauge at most `1` at
`g * d`. -/
noncomputable def integralFormsAt (d : finiteAdelicUnitaryGroup E (Fin n)) :
    Submodule 𝒪 (coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)) where
  carrier := {φ | ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * d)
    (φ.val g).coords ≤ 1}
  zero_mem' g := by simp
  add_mem' hφ hψ g := by
    simpa using (isNonarchimedean_weylGauge _ _ _).trans (max_le (hφ g) (hψ g))
  smul_mem' a φ hφ g := by
    rw [← algebraMap_smul ℂ a φ, Submodule.coe_smul, Pi.smul_apply, WeylCoord.coords_smul,
      weylGauge_smul, Algebra.algebraMap_ofSubsemiring_apply]
    exact (mul_le_of_le_one_left (apply_nonneg _ _)
      (RingHom.mem_integralScalarSubring.1 a.property)).trans (hφ g)

/-- A coinduced function is integral at `d` exactly when its value at every `g` has gauge at most
`1` at `g * d`. -/
@[simp]
theorem mem_integralFormsAt {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    φ ∈ Φ.integralFormsAt μ e p j d ↔
      ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * d) (φ.val g).coords ≤ 1 :=
  Iff.rfl

/-- Multiplying the values of a coinduced function integral at `d` by natural numbers, pointwise,
gives a function integral at `d`. -/
theorem mem_integralFormsAt_of_apply_eq_nsmul {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ ψ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)}
    (u : finiteAdelicUnitaryGroup E (Fin n) → ℕ) (hψ : ∀ g, ψ.val g = u g • φ.val g)
    (hφ : φ ∈ Φ.integralFormsAt μ e p j d) : ψ ∈ Φ.integralFormsAt μ e p j d := by
  refine (mem_integralFormsAt ..).2 fun g ↦ ?_
  have hφ := (mem_integralFormsAt ..).1 hφ
  rw [hψ g, ← Nat.cast_smul_eq_nsmul ℂ, WeylCoord.coords_smul, weylGauge_smul, map_natCast]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) (IsUltrametricDist.norm_natCast_le_one F _)).trans
    (hφ g)

/-- Right translation by `k` carries the coinduced functions integral at `d` to the functions
integral at `k * d`. -/
theorem coind_apply_mem_integralFormsAt {k d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)}
    (hφ : φ ∈ Φ.integralFormsAt μ e p j d) :
    coind (X).finiteRationalEmbedding ((X).coefficientRep ρ) k φ ∈
      Φ.integralFormsAt μ e p j (k * d) :=
  (mem_integralFormsAt ..).2 fun g ↦ by
    rw [coe_coind_apply, ← mul_assoc]
    exact (mem_integralFormsAt ..).1 hφ (g * k)

/-- At a base point integral at the primes induced by the embeddings, integrality is integrality
at `1`. -/
theorem integralFormsAt_eq_integralFormsAt_one_of_mem_integralOn
    {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) 𝔓) :
    Φ.integralFormsAt μ e p j k = Φ.integralFormsAt μ e p j 1 := by
  ext φ
  rw [mem_integralFormsAt, mem_integralFormsAt]
  exact forall_congr' fun g ↦ by rw [weylGauge_padicComponents_mul p σ _ hk, mul_one]

/-- Right translation by an element integral at the primes induced by the embeddings keeps the
coinduced functions integral at `1`. -/
theorem coind_apply_mem_integralFormsAt_one {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) 𝔓)
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)}
    (hφ : φ ∈ Φ.integralFormsAt μ e p j 1) :
    coind (X).finiteRationalEmbedding ((X).coefficientRep ρ) k φ ∈ Φ.integralFormsAt μ e p j 1 := by
  have h := Φ.coind_apply_mem_integralFormsAt μ e p j (k := k) hφ
  rwa [mul_one, Φ.integralFormsAt_eq_integralFormsAt_one_of_mem_integralOn μ e p j hk] at h

variable (K : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))

/-- The `𝒪`-module of the **integral forms** of weight `(μ, e)`, level `K` and trivial character:
those of gauge at most `1` at the base point `1`. -/
noncomputable def integralFormsOfLevel :
    Submodule 𝒪 ((X).algebraicModularFormsOfLevel ρ K 1) :=
  (Φ.integralFormsAt μ e p j 1).comap
    (((X).algebraicModularFormsOfLevel ρ K 1).subtype.restrictScalars 𝒪)

variable {K}

/-- A form is integral exactly when its value at every finite adelic point `g` has gauge at most `1`
at `g`. -/
@[simp]
theorem mem_integralFormsOfLevel {φ : (X).algebraicModularFormsOfLevel ρ K 1} :
    φ ∈ Φ.integralFormsOfLevel μ e p j K ↔
      ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val.val g).coords ≤ 1 := by
  simp [integralFormsOfLevel]

local notation "Classes" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n))) K

/-- Let the level `K` be integral at the primes that the embeddings induce. Then a form is integral
exactly when its values at representatives integral at these primes have coordinates in `𝒪`. -/
theorem mem_integralFormsOfLevel_iff_forall_rep {c : Classes → finiteAdelicUnitaryGroup E (Fin n)}
    (hKp : K ≤ integralOn E (Fin n) 𝔓)
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints K (c q) = q)
    (hcp : ∀ q, c q ∈ integralOn E (Fin n) 𝔓)
    {φ : (X).algebraicModularFormsOfLevel ρ K 1} :
    φ ∈ Φ.integralFormsOfLevel μ e p j K ↔ ∀ q A, (φ.val.val (c q)).coords A ∈ 𝒪 := by
  simp only [RingHom.mem_integralScalarSubring]
  have hrep (q : Classes) := weylGauge_padicComponents_le_one_iff p σ (j := j) (μ := μ) (e := e)
    (hcp q) (φ.val.val (c q)).coords
  rw [mem_integralFormsOfLevel]
  refine ⟨fun h q ↦ (hrep q).1 (h (c q)), fun h g ↦ ?_⟩
  -- The gauge of the value is constant on the class `Γ c(q) K` of `g`.
  rw [← (X).finiteRationalEmbedding_classRationalPart_mul_rep_mul K hc g,
    (((X).mem_algebraicModularFormsOfLevel_iff ρ).1 φ.property).2, one_apply, one_smul,
    mem_coindV.1 φ.val.property, coords_coefficientRep_schurWeightRep_standard,
    weylGauge_padicComponents_mul p σ _ (hKp (Subtype.property _)),
    weylGauge_padicComponents_finiteRationalEmbedding_mul]
  exact (hrep _).2 (h _)

end TauCeti.CMType
