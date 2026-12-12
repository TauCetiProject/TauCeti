/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ConjOperator
public import TauCeti.NoncommutativeGeometry.SpectralTriple.Iso

/-!
# Real structures on spectral triples

A *real structure of KO-dimension `n ∈ ℤ/8`* on a spectral triple `(A, H, D)` is an antiunitary
`J : H ≃ₗᵢ⋆[ℂ] H` preserving the domain of `D` with

`J² = ε(n),  JD = ε′(n) DJ,  Jγ = ε′′(n) γJ`,

the last equation only in even KO-dimension, where the triple carries a grading `γ`. The signs
are the rows of the *KO sign table*:

| `n mod 8` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `ε` | +1 | +1 | −1 | −1 | −1 | −1 | +1 | +1 |
| `ε′` | +1 | −1 | +1 | +1 | +1 | −1 | +1 | +1 |
| `ε′′` | +1 | | −1 | | +1 | | −1 | |

so the signs are determined by `n` and are not chosen separately. In odd KO-dimension the real
structure involves no grading, even when the triple happens to carry one; in even KO-dimension
`n = 2k` its data contain the grading, and `ε′′(2k) = (−1)^k`. The KO-dimension is independent
of the metric dimension of the triple.

For even `n`, the composite `Jγ` is again an antiunitary compatible with `D`, the *alternative
real structure*; it satisfies the same three equations with the signs `(εε′′, −ε′, ε′′)`. Since
`ε′(n) = +1` in even KO-dimension, `Jγ` always anticommutes with `D`.

Real structures are the input to the opposite action `b ↦ J π(b*) J⁻¹`, the order-zero and
first-order conditions and the real products of spectral triples.

## Main definitions & results

* `TauCeti.koSignSq`, `TauCeti.koSignOperator`, `TauCeti.koSignGrading`: the rows `ε`, `ε′`
  and `ε′′` of the KO sign table, with their values (`koSignSq_two`, `koSignOperator_one`,
  `koSignGrading_two`, …),
  `koSignOperator_of_even` and `koSignGrading_two_mul`.
* `TauCeti.SpectralTriple.RealStructure`: an antiunitary `J` preserving `Dom D` with `J² = ε(n)`
  and `JD = ε′(n) DJ`; for odd `n` this is a real structure of KO-dimension `n`.
* `TauCeti.EvenSpectralTriple.RealStructure`: a real structure of even KO-dimension `n` on an
  even triple, adding `Jγ = ε′′(n) γJ`.
* `SpectralTriple.RealStructure.antiunitary_mem_domain_iff`: `J (Dom D) = Dom D`;
  `SpectralTriple.RealStructure.antiunitary_symm_apply`: `J⁻¹ = ε(n) J`;
  `SpectralTriple.RealStructure.operator_antiunitary_symm`: `D J⁻¹ = ε′(n) J⁻¹ D`;
  `SpectralTriple.RealStructure.conjOperator_conjOperator`: `J (J T J⁻¹) J⁻¹ = T`.
* `EvenSpectralTriple.RealStructure.alternative`: the alternative real structure `Jγ`, with
  `alternative_alternative`, `alternative_operator` and `alternative_grading`.
* `RealStructure.map`, `RealStructure.comap`, `RealStructure.ofFiniteDimensional`: transport
  along isomorphisms of (even) spectral triples, pullback along algebra maps and
  finite-dimensional real structures, for both parities; `SpectralTriple.RealStructure.ofOperatorEq`
  records that a real structure depends on the triple only through its Dirac operator.

## References

* A. Connes, *Noncommutative geometry and reality*, J. Math. Phys. 36 (1995), 6194–6231.
* L. Dąbrowski, G. Dossena, *Product of real spectral triples*, Int. J. Geom. Methods Mod. Phys.
  8 (2011), 1833–1848, §§2–5.
* B. Cacic, *Real structures on almost-commutative spectral triples*, Lett. Math. Phys. 103
  (2013), 793–816, Definition 2.5.
-/

public section

noncomputable section

namespace TauCeti

/-! ### The KO sign table -/

/-- The sign `ε(n)` of the KO sign table: a real structure `J` of KO-dimension `n` satisfies
`J² = ε(n)`. Its values at `n = 0, …, 7` are `+1, +1, −1, −1, −1, −1, +1, +1`. -/
def koSignSq (n : ZMod 8) : ℤˣ :=
  ![1, 1, -1, -1, -1, -1, 1, 1] ⟨n.val, n.val_lt⟩

/-- The sign `ε′(n)` of the KO sign table: a real structure `J` of KO-dimension `n` satisfies
`JD = ε′(n) DJ`. Its values at `n = 0, …, 7` are `+1, −1, +1, +1, +1, −1, +1, +1`. -/
def koSignOperator (n : ZMod 8) : ℤˣ :=
  ![1, -1, 1, 1, 1, -1, 1, 1] ⟨n.val, n.val_lt⟩

/-- The sign `ε′′(n)` of the KO sign table, used in even KO-dimension `n = 2k`: a real structure
`J` of KO-dimension `n` satisfies `Jγ = ε′′(n) γJ`. Its values at `n = 0, 2, 4, 6` are
`+1, −1, +1, −1`, so `ε′′(2k) = (−1)^k` (`koSignGrading_two_mul`); its values at odd `n` are not
used. -/
def koSignGrading (n : ZMod 8) : ℤˣ :=
  (-1) ^ (n.val / 2)

/-! The values of `ε` and `ε′` at `n = 0, …, 7`, one row of the KO sign table each. -/

@[simp] theorem koSignSq_zero : koSignSq 0 = 1 := by decide
@[simp] theorem koSignSq_one : koSignSq 1 = 1 := by decide
@[simp] theorem koSignSq_two : koSignSq 2 = -1 := by decide
@[simp] theorem koSignSq_three : koSignSq 3 = -1 := by decide
@[simp] theorem koSignSq_four : koSignSq 4 = -1 := by decide
@[simp] theorem koSignSq_five : koSignSq 5 = -1 := by decide
@[simp] theorem koSignSq_six : koSignSq 6 = 1 := by decide
@[simp] theorem koSignSq_seven : koSignSq 7 = 1 := by decide

@[simp] theorem koSignOperator_zero : koSignOperator 0 = 1 := by decide
@[simp] theorem koSignOperator_one : koSignOperator 1 = -1 := by decide
@[simp] theorem koSignOperator_two : koSignOperator 2 = 1 := by decide
@[simp] theorem koSignOperator_three : koSignOperator 3 = 1 := by decide
@[simp] theorem koSignOperator_four : koSignOperator 4 = 1 := by decide
@[simp] theorem koSignOperator_five : koSignOperator 5 = -1 := by decide
@[simp] theorem koSignOperator_six : koSignOperator 6 = 1 := by decide
@[simp] theorem koSignOperator_seven : koSignOperator 7 = 1 := by decide

/-! The values of `ε′′` at the even KO-dimensions `n = 0, 2, 4, 6`. -/

@[simp] theorem koSignGrading_zero : koSignGrading 0 = 1 := by decide
@[simp] theorem koSignGrading_two : koSignGrading 2 = -1 := by decide
@[simp] theorem koSignGrading_four : koSignGrading 4 = 1 := by decide
@[simp] theorem koSignGrading_six : koSignGrading 6 = -1 := by decide

/-- In even KO-dimension `J` commutes with `D`: `ε′(n) = +1` for even `n`. -/
theorem koSignOperator_of_even {n : ZMod 8} (hn : Even n) : koSignOperator n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  revert k
  decide

/-- The sign `ε′′(2k)` is `(−1)^k`. -/
theorem koSignGrading_two_mul (k : ZMod 8) : koSignGrading (2 * k) = (-1) ^ k.val := by
  revert k
  decide

variable {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Real structures -/

namespace SpectralTriple

/-- The relations `J² = ε(n)` and `JD = ε′(n) DJ` of a **real structure of KO-dimension `n`** on a
spectral triple `S`: an antiunitary `J : H ≃ₗᵢ⋆[ℂ] H` that preserves the domain of `D`, with
`J (J x) = ε(n) x` for every `x` and `J (D x) = ε′(n) D (J x)` on the domain of `D`.

For odd `n` this is a real structure of KO-dimension `n` on `S`: a grading that `S` may carry is
not part of it. For even `n` a real structure of KO-dimension `n` also involves a grading of `S`;
it is `EvenSpectralTriple.RealStructure`, which extends this structure. -/
@[ext]
structure RealStructure (S : SpectralTriple A H) (n : ZMod 8) where
  /-- The antiunitary `J` of a real structure. -/
  antiunitary : H ≃ₗᵢ⋆[ℂ] H
  /-- The antiunitary `J` preserves the domain of `D`. -/
  antiunitary_mem_domain {x : H} (hx : x ∈ S.operator.domain) :
    antiunitary x ∈ S.operator.domain
  /-- `J² = ε(n)`. -/
  antiunitary_antiunitary (x : H) : antiunitary (antiunitary x) = koSignSq n • x
  /-- `JD = ε′(n) DJ` on the domain of `D`. -/
  antiunitary_operator (x : S.operator.domain) :
    antiunitary (S.operator x) =
      koSignOperator n • S.operator ⟨antiunitary x, antiunitary_mem_domain x.property⟩

namespace RealStructure

variable {S : SpectralTriple A H} {n : ZMod 8} (R : S.RealStructure n)

attribute [simp] antiunitary_antiunitary

/-- `J⁻¹ = ε(n) J`. -/
@[simp]
theorem antiunitary_symm_apply (x : H) :
    R.antiunitary.symm x = koSignSq n • R.antiunitary x := by
  apply R.antiunitary.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_zsmul_unit, antiunitary_antiunitary,
    smul_smul, Int.units_mul_self, one_smul]

/-- The antiunitary of a real structure maps the domain of `D` onto itself: `J (Dom D) = Dom D`.
-/
@[simp]
theorem antiunitary_mem_domain_iff {x : H} :
    R.antiunitary x ∈ S.operator.domain ↔ x ∈ S.operator.domain := by
  refine ⟨fun hx ↦ ?_, R.antiunitary_mem_domain⟩
  have h := R.antiunitary_mem_domain hx
  rw [R.antiunitary_antiunitary, Units.smul_def] at h
  simpa [Units.smul_def, smul_smul] using zsmul_mem h (koSignSq n : ℤ)

/-- `DJ = ε′(n) JD` on the domain of `D`. -/
theorem operator_antiunitary (x : S.operator.domain) :
    S.operator ⟨R.antiunitary x, R.antiunitary_mem_domain x.property⟩ =
      koSignOperator n • R.antiunitary (S.operator x) := by
  rw [R.antiunitary_operator, smul_smul, Int.units_mul_self, one_smul]

/-- Conjugating an operator twice by the antiunitary of a real structure gives it back:
`J (J T J⁻¹) J⁻¹ = T`, because `J² = ε(n)` is a sign. -/
@[simp]
theorem conjOperator_conjOperator (T : H →L[ℂ] H) :
    R.antiunitary.conjOperator (R.antiunitary.conjOperator T) = T := by
  ext x
  simp [map_zsmul_unit, smul_smul]

/-- The inverse `J⁻¹` of the antiunitary of a real structure preserves the domain of `D`. -/
theorem antiunitary_symm_mem_domain {x : H} (hx : x ∈ S.operator.domain) :
    R.antiunitary.symm x ∈ S.operator.domain :=
  R.antiunitary_mem_domain_iff.1 <| by rwa [LinearIsometryEquiv.apply_symm_apply]

/-- `D J⁻¹ = ε′(n) J⁻¹ D` on the domain of `D`. -/
theorem operator_antiunitary_symm (x : S.operator.domain) :
    S.operator ⟨R.antiunitary.symm x, R.antiunitary_symm_mem_domain x.property⟩ =
      koSignOperator n • R.antiunitary.symm (S.operator x) := by
  apply R.antiunitary.injective
  rw [R.antiunitary_operator ⟨_, R.antiunitary_symm_mem_domain x.property⟩, map_zsmul_unit]
  simp only [LinearIsometryEquiv.apply_symm_apply]

/-! #### Pullback, transport along isomorphisms and finite-dimensional real structures -/

section Comap

variable {B : Type*} [Semiring B] [Algebra ℂ B] [Star B]

/-- A real structure depends on the spectral triple only through its Dirac operator: a real
structure on `S` is one, with the same antiunitary, on every triple `S'` with the same Dirac
operator, whatever its algebra and representation. -/
def ofOperatorEq {S' : SpectralTriple B H} (h : S'.operator = S.operator) :
    S'.RealStructure n where
  antiunitary := R.antiunitary
  antiunitary_mem_domain hx := by
    rw [h] at hx ⊢
    exact R.antiunitary_mem_domain hx
  antiunitary_antiunitary := R.antiunitary_antiunitary
  antiunitary_operator x := by
    have hx : (x : H) ∈ S.operator.domain := h ▸ x.property
    rw [(LinearPMap.ext_iff.1 h).2 (hg := hx), R.antiunitary_operator ⟨x, hx⟩,
      (LinearPMap.ext_iff.1 h).2 (hg := R.antiunitary_mem_domain hx)]

@[simp]
theorem ofOperatorEq_antiunitary {S' : SpectralTriple B H} (h : S'.operator = S.operator) :
    (R.ofOperatorEq h).antiunitary = R.antiunitary := by
  rfl

/-- A real structure on `S` is a real structure on its pullback along `φ : B →⋆ₐ[ℂ] A`, with the
same antiunitary. -/
def comap (φ : B →⋆ₐ[ℂ] A) : (S.comap φ).RealStructure n :=
  R.ofOperatorEq (S.comap_operator φ)

@[simp]
theorem comap_antiunitary (φ : B →⋆ₐ[ℂ] A) : (R.comap φ).antiunitary = R.antiunitary := by
  rfl

end Comap

section Map

variable {A₂ : Type*} [Semiring A₂] [Algebra ℂ A₂] [Star A₂]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {S₂ : SpectralTriple A₂ H₂}

/-- **Transport along an isomorphism.** The unitary `U` of an isomorphism `e : S ≅ S₂` carries a
real structure `J` on `S` to the real structure `U J U*` on `S₂`, of the same KO-dimension. -/
def map (e : S.Iso S₂) : S₂.RealStructure n where
  antiunitary := (e.unitary.symm.trans R.antiunitary).trans e.unitary
  antiunitary_mem_domain {x} hx := by
    obtain ⟨y, rfl⟩ := e.unitary.surjective x
    simpa using R.antiunitary_mem_domain (e.mem_domain_iff.1 hx)
  antiunitary_antiunitary x := by
    simp [R.antiunitary_antiunitary]
  antiunitary_operator x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := e.unitary.surjective x
    have hy := e.mem_domain_iff.1 hx
    have hJy := R.antiunitary_mem_domain hy
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [e.operator_apply_unitary ⟨y, hy⟩, LinearIsometryEquiv.symm_apply_apply,
      R.antiunitary_operator ⟨y, hy⟩, e.operator_apply_unitary ⟨_, hJy⟩, map_zsmul_unit]

@[simp]
theorem map_antiunitary_apply (e : S.Iso S₂) (x : H₂) :
    (R.map e).antiunitary x = e.unitary (R.antiunitary (e.unitary.symm x)) := by
  rfl

/-- Transport along the identity isomorphism does nothing. -/
@[simp]
theorem map_refl : R.map (Iso.refl S) = R := by
  ext x
  simp [LinearIsometryEquiv.symm_apply_eq]

/-- Transport along a composite isomorphism is the composite of the transports. -/
theorem map_trans {A₃ : Type*} [Semiring A₃] [Algebra ℂ A₃] [Star A₃]
    {H₃ : Type*} [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {S₃ : SpectralTriple A₃ H₃} (e : S.Iso S₂) (f : S₂.Iso S₃) :
    (R.map e).map f = R.map (e.trans f) := by
  ext x
  simp

end Map

/-- On a finite-dimensional Hilbert space, an antiunitary `J` with `J² = ε(n)` and
`JD = ε′(n) DJ` is a real structure on the finite-dimensional triple with Dirac operator `D`. -/
def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (D : H →L[ℂ] H)
    (hD : IsSelfAdjoint D) (J : H ≃ₗᵢ⋆[ℂ] H) (hJJ : ∀ x, J (J x) = koSignSq n • x)
    (hJD : ∀ x, J (D x) = koSignOperator n • D (J x)) :
    (SpectralTriple.ofFiniteDimensional π D hD).RealStructure n where
  antiunitary := J
  antiunitary_mem_domain _ := by
    rw [ofFiniteDimensional_operator]
    exact Submodule.mem_top
  antiunitary_antiunitary := hJJ
  antiunitary_operator x := by
    rw [ofFiniteDimensional_operator_apply, ofFiniteDimensional_operator_apply]
    exact hJD x

@[simp]
theorem ofFiniteDimensional_antiunitary [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H)
    (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) (J : H ≃ₗᵢ⋆[ℂ] H) (hJJ hJD) :
    (ofFiniteDimensional (n := n) π D hD J hJJ hJD).antiunitary = J := by
  rfl

end RealStructure

end SpectralTriple

/-! ### Real structures of even KO-dimension -/

namespace EvenSpectralTriple

/-- A **real structure of even KO-dimension `n`** on an even spectral triple `S` with grading
`γ`: an antiunitary `J` preserving the domain of `D` with `J² = ε(n)`, `JD = ε′(n) DJ` and
`Jγ = ε′′(n) γJ`. Since `ε′(n) = +1` for even `n`, `J` commutes with `D`
(`antiunitary_operator_eq`). -/
@[ext]
structure RealStructure (S : EvenSpectralTriple A H) (n : ZMod 8) extends
    S.toSpectralTriple.RealStructure n where
  /-- The KO-dimension of a real structure on an even triple is even. -/
  even : Even n
  /-- `Jγ = ε′′(n) γJ`. -/
  antiunitary_grading (x : H) :
    antiunitary (S.grading x) = koSignGrading n • S.grading (antiunitary x)

namespace RealStructure

variable {S : EvenSpectralTriple A H} {n : ZMod 8} (R : S.RealStructure n)

/-- In even KO-dimension `J` commutes with `D`: `JD = DJ` on the domain of `D`. -/
theorem antiunitary_operator_eq (x : S.operator.domain) :
    R.antiunitary (S.operator x) =
      S.operator ⟨R.antiunitary x, R.antiunitary_mem_domain x.property⟩ := by
  rw [R.antiunitary_operator, koSignOperator_of_even R.even, one_smul]

/-- `γJ = ε′′(n) Jγ`. -/
theorem grading_antiunitary (x : H) :
    S.grading (R.antiunitary x) = koSignGrading n • R.antiunitary (S.grading x) := by
  rw [R.antiunitary_grading, smul_smul, Int.units_mul_self, one_smul]

/-! #### The alternative real structure `Jγ` -/

/-- The **alternative real structure** `Jγ` of a real structure `J` of even KO-dimension `n`: the
antiunitary `x ↦ J (γ x)`. It satisfies the relations of a real structure with the signs
`(ε(n) ε′′(n), −ε′(n), ε′′(n)) = (ε(n) ε′′(n), −1, ε′′(n))` (`alternative_alternative`,
`alternative_operator`, `alternative_grading`); in particular it anticommutes with `D`. -/
def alternative : H ≃ₗᵢ⋆[ℂ] H :=
  S.gradingUnitary.trans R.antiunitary

@[simp]
theorem alternative_apply (x : H) : R.alternative x = R.antiunitary (S.grading x) := by
  rw [alternative, LinearIsometryEquiv.trans_apply, gradingUnitary_apply]

/-- The alternative real structure `Jγ` preserves the domain of `D`. -/
theorem alternative_mem_domain {x : H} (hx : x ∈ S.operator.domain) :
    R.alternative x ∈ S.operator.domain := by
  rw [alternative_apply]
  exact R.antiunitary_mem_domain (S.grading_mem_domain hx)

/-- The alternative real structure maps the domain of `D` onto itself: `Jγ (Dom D) = Dom D`. -/
theorem alternative_mem_domain_iff {x : H} :
    R.alternative x ∈ S.operator.domain ↔ x ∈ S.operator.domain := by
  rw [alternative_apply, R.antiunitary_mem_domain_iff, S.grading_mem_domain_iff]

/-- `(Jγ)² = ε(n) ε′′(n)`. -/
theorem alternative_alternative (x : H) :
    R.alternative (R.alternative x) = (koSignSq n * koSignGrading n) • x := by
  rw [alternative_apply, alternative_apply, R.grading_antiunitary, map_zsmul_unit,
    S.grading_grading, R.antiunitary_antiunitary, smul_smul, mul_comm]

/-- `(Jγ)⁻¹ = ε(n) ε′′(n) Jγ`. -/
@[simp]
theorem alternative_symm_apply (x : H) :
    R.alternative.symm x = (koSignSq n * koSignGrading n) • R.alternative x := by
  apply R.alternative.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_zsmul_unit, alternative_alternative,
    smul_smul, Int.units_mul_self, one_smul]

/-- `(Jγ) D = −D (Jγ)` on the domain of `D`. -/
theorem alternative_operator (x : S.operator.domain) :
    R.alternative (S.operator x) =
      -S.operator ⟨R.alternative x, R.alternative_mem_domain x.property⟩ := by
  rw [alternative_apply, S.grading_apply_operator, map_neg,
    R.antiunitary_operator_eq ⟨_, S.grading_mem_domain x.property⟩]
  exact congrArg (fun y ↦ -S.operator y) (Subtype.ext (R.alternative_apply x).symm)

/-- `(Jγ) γ = ε′′(n) γ (Jγ)`. -/
theorem alternative_grading (x : H) :
    R.alternative (S.grading x) = koSignGrading n • S.grading (R.alternative x) := by
  rw [alternative_apply, alternative_apply, S.grading_grading, R.grading_antiunitary,
    S.grading_grading, smul_smul, Int.units_mul_self, one_smul]

/-! #### Pullback, transport along isomorphisms and finite-dimensional real structures -/

section Comap

variable {B : Type*} [Semiring B] [Algebra ℂ B] [Star B]

/-- A real structure on the even triple `S` is a real structure on its pullback along
`φ : B →⋆ₐ[ℂ] A`, with the same antiunitary. -/
def comap (φ : B →⋆ₐ[ℂ] A) : (S.comap φ).RealStructure n where
  toRealStructure := R.toRealStructure.ofOperatorEq <| by
    rw [comap_toSpectralTriple, SpectralTriple.comap_operator]
  even := R.even
  antiunitary_grading x := by
    rw [comap_grading]
    exact R.antiunitary_grading x

@[simp]
theorem comap_antiunitary (φ : B →⋆ₐ[ℂ] A) : (R.comap φ).antiunitary = R.antiunitary := by
  rfl

end Comap

section Map

variable {A₂ : Type*} [Semiring A₂] [Algebra ℂ A₂] [Star A₂]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {S₂ : EvenSpectralTriple A₂ H₂}

/-- **Transport along an isomorphism.** The unitary `U` of an isomorphism `e : S ≅ S₂` of even
spectral triples carries a real structure `J` on `S` to the real structure `U J U*` on `S₂`. -/
def map (e : S.Iso S₂) : S₂.RealStructure n where
  toRealStructure := R.toRealStructure.map e.toIso
  even := R.even
  antiunitary_grading x := by
    obtain ⟨y, rfl⟩ := e.unitary.surjective x
    simp only [SpectralTriple.RealStructure.map_antiunitary_apply,
      ← e.unitary_grading_apply,
      LinearIsometryEquiv.symm_apply_apply, R.antiunitary_grading, map_zsmul_unit]

@[simp]
theorem map_antiunitary_apply (e : S.Iso S₂) (x : H₂) :
    (R.map e).antiunitary x = e.unitary (R.antiunitary (e.unitary.symm x)) := by
  rfl

/-- Transport along the identity isomorphism does nothing. -/
@[simp]
theorem map_refl : R.map (Iso.refl S) = R := by
  ext x
  simp [LinearIsometryEquiv.symm_apply_eq]

/-- Transport along a composite isomorphism is the composite of the transports. -/
theorem map_trans {A₃ : Type*} [Semiring A₃] [Algebra ℂ A₃] [Star A₃]
    {H₃ : Type*} [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {S₃ : EvenSpectralTriple A₃ H₃} (e : S.Iso S₂) (f : S₂.Iso S₃) :
    (R.map e).map f = R.map (e.trans f) := by
  ext x
  simp

end Map

/-- On a finite-dimensional Hilbert space, an antiunitary `J` with `J² = ε(n)`, `JD = ε′(n) DJ`
and `Jγ = ε′′(n) γJ` for even `n` is a real structure on the finite-dimensional even triple with
Dirac operator `D` and grading `γ`. -/
def ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (D : H →L[ℂ] H)
    (hD : IsSelfAdjoint D) (γ : H →L[ℂ] H) (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1)
    (hγπ : ∀ a, Commute γ (π a)) (hγD : γ * D = -(D * γ)) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hn : Even n) (hJJ : ∀ x, J (J x) = koSignSq n • x)
    (hJD : ∀ x, J (D x) = koSignOperator n • D (J x))
    (hJγ : ∀ x, J (γ x) = koSignGrading n • γ (J x)) :
    (EvenSpectralTriple.ofFiniteDimensional π D hD γ hγ hγγ hγπ hγD).RealStructure n where
  toRealStructure :=
    (SpectralTriple.RealStructure.ofFiniteDimensional π D hD J hJJ hJD).ofOperatorEq
      (by rw [ofFiniteDimensional_toSpectralTriple])
  even := hn
  antiunitary_grading x := by
    rw [ofFiniteDimensional_grading]
    exact hJγ x

@[simp]
theorem ofFiniteDimensional_antiunitary [FiniteDimensional ℂ H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H)
    (D : H →L[ℂ] H) (hD) (γ : H →L[ℂ] H) (hγ hγγ hγπ hγD) (J : H ≃ₗᵢ⋆[ℂ] H) (hn hJJ hJD hJγ) :
    (ofFiniteDimensional (n := n) π D hD γ hγ hγγ hγπ hγD J hn hJJ hJD hJγ).antiunitary = J := by
  rfl

end RealStructure

end EvenSpectralTriple

end TauCeti
