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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# Integral algebraic modular forms

Let `j : ℂ → F` be an embedding into an ultrametric normed field over `ℚ_[p]`, for instance
`ℂ → ℂ_[p]`, and let `𝒪 ⊆ ℂ` be the valuation ring `{z | ‖j z‖ ≤ 1}`
(`RingHom.integralScalarSubring`). On the standard definite hermitian space of a CM field `E` with a
CM type `Φ`, a form of the weight `(μ, e)` is integral at a base point `d` if for every finite
adelic point `g` its value `φ(g)` has Weyl gauge at most `1` at `g * d`. The gauge reads finite
adelic points through the embeddings `j ∘ conj ∘ Φ_τ`, because the weight representation acts
through the conjugates of the components `Φ_τ`.

Let the level `K` be integral at the primes induced by these embeddings, and let `χ` be a character
of `K`. A form of level `(K, χ)` is integral at `1` exactly when the coordinates of its values at
integral representatives of the classes lie in `𝒪`. Such representatives always exist
(`TauCeti.FramedHermitianSpace.exists_rep_mem_integralOn`). No condition on `χ` is needed: the gauge
of a form is bounded, because there are finitely many classes at an integral open level, so `χ` has
absolute value `1` under `j` as soon as there is a nonzero form of level `(K, χ)`.

`Representation.coindIntegralAt` is the same condition for a coefficient space with an action of the
finite adelic group itself. The gauge needs no such action, so `j` need not be surjective here.

## Main definitions

* `TauCeti.CMType.GaugeLe`: the predicate that the values of a coinduced function have gauge at most
  `c` relative to a base point.
* `TauCeti.CMType.integralFormsAt`: the `𝒪`-module of coinduced functions of gauge at most `1` at a
  base point.
* `TauCeti.CMType.integralFormsOfLevel`: the `𝒪`-module of forms of a level with a character, of
  gauge at most `1` at the base point `1`.

## Main results

* `TauCeti.CMType.coords_coefficientRep_schurWeightRep_standard`: rational points act on coordinates
  through the conjugates of the embeddings of the CM type.
* `TauCeti.CMType.GaugeLe.add`, `TauCeti.CMType.GaugeLe.smul`, `TauCeti.CMType.GaugeLe.sum`: gauge
  bounds are kept by sums, and scale by `‖j a‖` under multiplication by `a`.
* `TauCeti.CMType.GaugeLe.smul_mem_integralFormsOfLevel`: scaling a form of gauge at most `c` by
  `a` with `‖j a‖ * c ≤ 1` yields a gauge-integral form.
* `TauCeti.CMType.gaugeLe_coind`, `TauCeti.CMType.gaugeLe_mul_of_mem_integralOn`: right translation
  by `k` carries a gauge bound at `d` to the same bound at `k * d`, and a gauge bound at `d * k` is
  the same bound at `d` for `k` integral at the induced primes.
* `TauCeti.CMType.mem_integralFormsAt_iff_gaugeLe`: integrality at `d` is the gauge bound with
  `c = 1`.
* `TauCeti.CMType.mem_integralFormsAt_of_apply_eq_nsmul`: integrality at `d` is kept by
  pointwise multiplication by natural numbers.
* `TauCeti.CMType.coind_apply_mem_integralFormsAt`,
  `TauCeti.CMType.integralFormsAt_mul_of_mem_integralOn`,
  `TauCeti.CMType.coind_apply_mem_integralFormsAt_one`: right translation by `k` carries
  integrality at `d` to integrality at `k * d`, and integrality at `d * k` is integrality at `d`
  for `k` integral at the induced primes.
* `TauCeti.CMType.weylGauge_apply_finiteRationalEmbedding_mul`: the gauge of a coinduced function is
  invariant under rational points.
* `TauCeti.CMType.exists_forall_weylGauge_le`: the gauge of an algebraic modular form is bounded.
* `TauCeti.CMType.weylGauge_apply_mul_of_mem_integralOn`: the gauge of a form of level `(K, χ)` is
  invariant under the elements of `K` integral at the induced primes.
* `TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_rep`: integrality is tested on the coordinates
  of the values at integral representatives.

## Provenance

This follows `New.GaugeLe`, `New.integralFormsAt` and `New.LevelPlaces.LevelForm.integralForms` of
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

/-- A coinduced function `φ` of the weight `(μ, e)` is *bounded by `c` at the base point `d`*
if for every finite adelic point `g`, the value `φ(g)` has gauge at most `c` at `g * d`. Integrality
at `d` is the case `c = 1` (`TauCeti.CMType.mem_integralFormsAt_iff_gaugeLe`), and a bound with
`c = p ^ (-m)` expresses divisibility of the values by `p ^ m`, measured by the gauge. -/
def GaugeLe (d : finiteAdelicUnitaryGroup E (Fin n)) (c : ℝ)
    (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)) : Prop :=
  ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * d) (φ.val g).coords ≤ c

section GaugeLe

variable {Φ μ e p j} {d : finiteAdelicUnitaryGroup E (Fin n)} {c c' : ℝ}

omit [IsUltrametricDist F] in
/-- A coinduced function `φ` has gauge at most `c` at `d` exactly when for every finite adelic
point `g`, the value `φ(g)` has gauge at most `c` at `g * d`. -/
theorem gaugeLe_iff {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    Φ.GaugeLe μ e p j d c φ ↔
      ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * d) (φ.val g).coords ≤ c :=
  Iff.rfl

omit [IsUltrametricDist F] in
/-- A gauge bound can be weakened to a larger constant. -/
theorem GaugeLe.mono (hφ : Φ.GaugeLe μ e p j d c φ) (hc : c ≤ c') : Φ.GaugeLe μ e p j d c' φ :=
  fun g ↦ (hφ g).trans hc

omit [IsUltrametricDist F] in
/-- The zero form has gauge at most `c` at `d` if and only if `0 ≤ c`. -/
@[simp]
theorem gaugeLe_zero : Φ.GaugeLe μ e p j d c 0 ↔ 0 ≤ c :=
  ⟨fun h ↦ by simpa using h 1, fun hc g ↦ by simpa using hc⟩

omit [IsUltrametricDist F] in
/-- The zero form is bounded by every nonnegative constant. -/
theorem GaugeLe.zero (hc : 0 ≤ c) : Φ.GaugeLe μ e p j d c 0 := gaugeLe_zero.2 hc

omit [IsUltrametricDist F] in
/-- Negating a form preserves its gauge bound. -/
@[simp]
theorem gaugeLe_neg {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    Φ.GaugeLe μ e p j d c (-φ) ↔ Φ.GaugeLe μ e p j d c φ := by
  simp [gaugeLe_iff, WeylCoord.coords_neg]

omit [IsUltrametricDist F] in
/-- The gauge is ultrametric: if two forms have gauge at most `c` at `d`, so does their sum. -/
theorem GaugeLe.add (hφ : Φ.GaugeLe μ e p j d c φ) (hψ : Φ.GaugeLe μ e p j d c ψ) :
    Φ.GaugeLe μ e p j d c (φ + ψ) := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  exact fun g ↦ by simpa using (isNonarchimedean_weylGauge _ _ _).trans (max_le (hφ g) (hψ g))

omit [IsUltrametricDist F] in
/-- The gauge is ultrametric: if two forms have gauge at most `c` at `d`, so does their
difference. -/
theorem GaugeLe.sub (hφ : Φ.GaugeLe μ e p j d c φ) (hψ : Φ.GaugeLe μ e p j d c ψ) :
    Φ.GaugeLe μ e p j d c (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact hφ.add (gaugeLe_neg.2 hψ)

omit [IsUltrametricDist F] in
/-- If `φ` has gauge at most `c` at `d`, then `a • φ` has gauge at most `‖j a‖ * c` at `d`. -/
theorem GaugeLe.smul (hφ : Φ.GaugeLe μ e p j d c φ) (a : ℂ) :
    Φ.GaugeLe μ e p j d (‖j a‖ * c) (a • φ) := fun g ↦ by
  rw [Submodule.coe_smul, Pi.smul_apply, WeylCoord.coords_smul, weylGauge_smul]
  exact mul_le_mul_of_nonneg_left (hφ g) (norm_nonneg _)

omit [IsUltrametricDist F] in
/-- A finite sum of forms each of gauge at most `c ≥ 0` at `d` has gauge at most `c` at `d`. -/
theorem GaugeLe.sum {ι : Type*} {s : Finset ι}
    {f : ι → coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} (hc : 0 ≤ c)
    (hf : ∀ i ∈ s, Φ.GaugeLe μ e p j d c (f i)) : Φ.GaugeLe μ e p j d c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Φ.GaugeLe μ e p j d c) (fun _ _ ↦ GaugeLe.add) (GaugeLe.zero hc) hf

omit [IsUltrametricDist F] in
/-- Right translation by `k` carries a gauge bound at `d` to the same gauge bound at `k * d`. -/
@[simp]
theorem gaugeLe_coind {k : finiteAdelicUnitaryGroup E (Fin n)}
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    Φ.GaugeLe μ e p j (k * d) c (coind (X).finiteRationalEmbedding ((X).coefficientRep ρ) k φ) ↔
      Φ.GaugeLe μ e p j d c φ := by
  simp only [gaugeLe_iff, coe_coind_apply, ← mul_assoc]
  exact ⟨fun h g ↦ by simpa using h (g * k⁻¹), fun h g ↦ h (g * k)⟩

omit [IsUltrametricDist F] in
/-- A gauge bound at `d * k` is equivalent to the same gauge bound at `d`, for `k` integral at
the primes induced by the embeddings. -/
theorem gaugeLe_mul_of_mem_integralOn {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) 𝔓)
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    Φ.GaugeLe μ e p j (d * k) c φ ↔ Φ.GaugeLe μ e p j d c φ := by
  simp_rw [gaugeLe_iff, ← mul_assoc, weylGauge_padicComponents_mul p σ _ hk]

end GaugeLe

/-- The `𝒪`-module of the coinduced functions `φ` of the weight `(μ, e)` that are integral at the
base point `d`: for every finite adelic point `g`, the value `φ(g)` has gauge at most `1` at
`g * d`, i.e. `TauCeti.CMType.GaugeLe` with constant `1`. -/
noncomputable def integralFormsAt (d : finiteAdelicUnitaryGroup E (Fin n)) :
    Submodule 𝒪 (coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)) where
  carrier := {φ | Φ.GaugeLe μ e p j d 1 φ}
  zero_mem' := GaugeLe.zero zero_le_one
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' a φ hφ := by
    rw [← algebraMap_smul ℂ a φ]
    exact (hφ.smul _).mono <| by
      simpa only [Algebra.algebraMap_ofSubsemiring_apply, mul_one] using
        RingHom.mem_integralScalarSubring.1 a.property

/-- A coinduced function is integral at `d` exactly when its value at every `g` has gauge at most
`1` at `g * d`. -/
@[simp]
theorem mem_integralFormsAt {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    φ ∈ Φ.integralFormsAt μ e p j d ↔
      ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * d) (φ.val g).coords ≤ 1 :=
  Iff.rfl

/-- Integrality at `d` is the gauge bound `TauCeti.CMType.GaugeLe` with constant `1`. -/
theorem mem_integralFormsAt_iff_gaugeLe {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    φ ∈ Φ.integralFormsAt μ e p j d ↔ Φ.GaugeLe μ e p j d 1 φ :=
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
  (Φ.mem_integralFormsAt_iff_gaugeLe μ e p j).2 <|
    gaugeLe_coind.2 ((Φ.mem_integralFormsAt_iff_gaugeLe μ e p j).1 hφ)

/-- Integrality at a base point `d` is integrality at `d * k`, for `k` integral at the primes
induced by the embeddings. -/
theorem integralFormsAt_mul_of_mem_integralOn {d k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) 𝔓) :
    Φ.integralFormsAt μ e p j (d * k) = Φ.integralFormsAt μ e p j d := by
  ext φ
  rw [mem_integralFormsAt_iff_gaugeLe, mem_integralFormsAt_iff_gaugeLe,
    gaugeLe_mul_of_mem_integralOn hk]

/-- Right translation by an element integral at the primes induced by the embeddings keeps the
coinduced functions integral at `1`. -/
theorem coind_apply_mem_integralFormsAt_one {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) 𝔓)
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)}
    (hφ : φ ∈ Φ.integralFormsAt μ e p j 1) :
    coind (X).finiteRationalEmbedding ((X).coefficientRep ρ) k φ ∈ Φ.integralFormsAt μ e p j 1 := by
  have h := Φ.coind_apply_mem_integralFormsAt μ e p j (k := k) hφ
  rw [mul_one] at h
  rwa [← Φ.integralFormsAt_mul_of_mem_integralOn μ e p j (d := 1) hk, one_mul]

omit [IsUltrametricDist F] in
variable {μ e} in
/-- The gauge of the values of a coinduced function is invariant under rational points. -/
theorem weylGauge_apply_finiteRationalEmbedding_mul
    (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ))
    (γ : unitaryGroupOf (X).gram) (g : finiteAdelicUnitaryGroup E (Fin n)) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) ((X).finiteRationalEmbedding γ * g)
        (φ.val ((X).finiteRationalEmbedding γ * g)).coords =
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val g).coords := by
  rw [mem_coindV.1 φ.property, coords_coefficientRep_schurWeightRep_standard,
    weylGauge_padicComponents_finiteRationalEmbedding_mul]

omit [IsUltrametricDist F] in
variable {μ e} in
/-- **The gauge of an algebraic modular form is bounded**: it is a function on the finitely many
classes of an integral open level that fixes the form. -/
theorem exists_forall_weylGauge_le
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)}
    (hφ : φ ∈ (X).algebraicModularForms ρ) :
    ∃ C, ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val g).coords ≤ C := by
  -- An integral open level `L` that fixes `φ`.
  obtain ⟨L, hL, hφL⟩ := ((X).mem_algebraicModularForms_iff_exists_isUnitaryLevel ρ).1 hφ
  have := (hL.hasFiniteType_finiteRationalPoints X).finite_doubleCoset
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : DoubleCoset.Quotient
    ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n))) L ↦
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) q.out (φ.val q.out).coords).bddAbove
  refine ⟨C, fun g ↦ ?_⟩
  rw [← (X).finiteRationalEmbedding_classRationalPart_mul_rep_mul L (c := Quotient.out)
      (fun q ↦ q.out_eq') g, (((X).mem_algebraicModularFormsOfLevel_iff ρ).1 hφL).2,
    one_apply, one_smul,
    weylGauge_padicComponents_mul p σ _ (integralAdelicUnitaryGroup_le_integralOn _
      (hL.le_integralAdelicUnitaryGroup (Subtype.property _))),
    weylGauge_apply_finiteRationalEmbedding_mul]
  exact hC ⟨_, rfl⟩

variable (K : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))

/-- The `𝒪`-module of the **integral forms** of weight `(μ, e)`, level `K` and character `χ`:
those of gauge at most `1` at the base point `1`. -/
noncomputable def integralFormsOfLevel (χ : K →* ℂ) :
    Submodule 𝒪 ((X).algebraicModularFormsOfLevel ρ K χ) :=
  (Φ.integralFormsAt μ e p j 1).comap
    (((X).algebraicModularFormsOfLevel ρ K χ).subtype.restrictScalars 𝒪)

variable {K} {χ : K →* ℂ}

/-- A form is integral exactly when its value at every finite adelic point `g` has gauge at most `1`
at `g`. -/
@[simp]
theorem mem_integralFormsOfLevel {φ : (X).algebraicModularFormsOfLevel ρ K χ} :
    φ ∈ Φ.integralFormsOfLevel μ e p j K χ ↔
      ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val.val g).coords ≤ 1 := by
  simp [integralFormsOfLevel]

variable {Φ μ e p j} in
/-- Scaling a form of gauge at most `c` by a complex scalar `a` with `‖j a‖ * c ≤ 1` yields a
gauge-integral form. -/
theorem GaugeLe.smul_mem_integralFormsOfLevel {c : ℝ}
    {φ : (X).algebraicModularFormsOfLevel ρ K χ} (hφ : Φ.GaugeLe μ e p j 1 c φ.val)
    {a : ℂ} (ha : ‖j a‖ * c ≤ 1) :
    a • φ ∈ Φ.integralFormsOfLevel μ e p j K χ := by
  rw [mem_integralFormsOfLevel]
  intro g
  simpa only [mul_one, Submodule.coe_smul] using (gaugeLe_iff.mp ((hφ.smul a).mono ha)) g

omit [IsUltrametricDist F] in
variable {μ e} in
/-- The gauge of the values of a form of level `(K, χ)` is invariant under right translation by an
element `k` of `K` integral at the primes induced by the embeddings. Translation by `k` multiplies
the gauge by the absolute value of `χ k` under `j`, which is `1` where the gauge is nonzero, because
the gauge is bounded. -/
theorem weylGauge_apply_mul_of_mem_integralOn (φ : (X).algebraicModularFormsOfLevel ρ K χ) (k : K)
    (hk : (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ integralOn E (Fin n) 𝔓)
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * k) (φ.val.val (g * k)).coords =
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val.val g).coords := by
  obtain ⟨hφ, hχ⟩ := ((X).mem_algebraicModularFormsOfLevel_iff ρ).1 φ.property
  obtain ⟨C, hC⟩ := Φ.exists_forall_weylGauge_le p j hφ
  have hmul (k : K) (hk : (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ integralOn E (Fin n) 𝔓) (g) :
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * k) (φ.val.val (g * k)).coords =
        ‖j (χ k)‖ *
          weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val.val g).coords := by
    rw [hχ, WeylCoord.coords_smul, weylGauge_smul, weylGauge_padicComponents_mul p σ _ hk]
  -- Translation does not increase the gauge: otherwise the powers of `k` make it unbounded.
  have hle (k : K) (hk : (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ integralOn E (Fin n) 𝔓) (g) :
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * k) (φ.val.val (g * k)).coords ≤
        weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val.val g).coords := by
    rw [hmul k hk]
    by_contra! h
    have hpos := (apply_nonneg (weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g)
      (φ.val.val g).coords).lt_of_ne' fun h0 ↦ by simp [h0] at h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
      (C / weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val.val g).coords)
      ((lt_mul_iff_one_lt_left hpos).1 h)
    have hm' := hC (g * (k ^ m : K))
    rw [hmul (k ^ m) (pow_mem hk m), map_pow, map_pow, norm_pow] at hm'
    exact hm'.not_gt ((div_lt_iff₀ hpos).1 hm)
  refine (hle k hk g).antisymm ?_
  simpa using hle k⁻¹ (inv_mem hk) (g * k)

local notation "Classes" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n))) K

/-- Let the level `K` be integral at the primes that the embeddings induce. Then a form of level
`(K, χ)` is integral exactly when its values at representatives integral at these primes have
coordinates in `𝒪`. -/
theorem mem_integralFormsOfLevel_iff_forall_rep {c : Classes → finiteAdelicUnitaryGroup E (Fin n)}
    (hKp : K ≤ integralOn E (Fin n) 𝔓)
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints K (c q) = q)
    (hcp : ∀ q, c q ∈ integralOn E (Fin n) 𝔓)
    {φ : (X).algebraicModularFormsOfLevel ρ K χ} :
    φ ∈ Φ.integralFormsOfLevel μ e p j K χ ↔ ∀ q A, (φ.val.val (c q)).coords A ∈ 𝒪 := by
  simp only [RingHom.mem_integralScalarSubring]
  have hrep (q : Classes) := weylGauge_padicComponents_le_one_iff p σ (j := j) (μ := μ) (e := e)
    (hcp q) (φ.val.val (c q)).coords
  rw [mem_integralFormsOfLevel]
  refine ⟨fun h q ↦ (hrep q).1 (h (c q)), fun h g ↦ ?_⟩
  -- The gauge of the value is constant on the class `Γ c(q) K` of `g`.
  rw [← (X).finiteRationalEmbedding_classRationalPart_mul_rep_mul K hc g,
    Φ.weylGauge_apply_mul_of_mem_integralOn p j φ _ (hKp (Subtype.property _)),
    weylGauge_apply_finiteRationalEmbedding_mul]
  exact (hrep _).2 (h _)

end TauCeti.CMType
