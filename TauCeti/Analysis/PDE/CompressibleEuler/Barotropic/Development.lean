/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.Development.Entropy

/-!
# Developments of initial data for the barotropic Euler equations

Initial data for the barotropic Euler equations with pressure law `p(ρ)` are a density and a
velocity `Ū = (ρ̄, v̄)` on an open set `S ⊆ ℝⁿ` at a time `t₀`. As for the full system
(`TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic`), a *development* of these data is a pair
`(D, U)` of a relatively open subset `D` of `[t₀, ∞) × ℝⁿ` with initial slice `{t₀} × S` and a
classical solution `U = (ρ, v)` on `D` attaining the data, such that `D` is the domain of dependence
of `{t₀} × S` in `D` for the acoustical cone field `(c(ρ), v)`. Data, domain and solution are
required to be invariant under a group `Λ` of translations of `ℝⁿ`.

The developments of barotropic data are exactly the developments of the same data with a constant
entropy `s₀`, for the pressure law `P(ρ, s) = p(ρ)` of the full system. One half of this holds
because the two acoustical cone fields agree. The other half uses that every full development of
data of constant entropy has constant entropy: the material curve through each of its points starts
from the data. Similarly, the full developments of data with constant entropy `s₀` for a general
equation of state `P(ρ, s)`, with densities in an interval `J`, are the barotropic developments for
the slice `ρ ↦ P(ρ, s₀)` on `J`.

## Main declarations

* `TauCeti.CompressibleEuler.BarotropicEquationOfState.acousticalCone`: the acoustical cone field of
  a barotropic field.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.IsInitialData`,
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.IsDevelopment`: barotropic initial data and
  their developments.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.isDevelopment_toEquationOfState_iff`: the
  comparison of a barotropic field `(ρ, v)` with the full field `(ρ, v, s₀)`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.isDevelopment_toEquationOfState_iff_and`: the
  full developments of data of constant entropy are the barotropic developments, with constant
  entropy.
* `TauCeti.CompressibleEuler.EquationOfState.isDevelopment_entropySlice_iff`: the comparison for the
  slice of an equation of state at a constant entropy.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.Development`: the partially ordered type of
  developments of barotropic data.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.Development.orderIsoFull`: the isomorphism of
  partially ordered sets between the developments of barotropic data and the full developments of
  the same data with constant entropy.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: isentropic flow and developments of initial data.
-/

public section

open Set

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

namespace BarotropicEquationOfState

/-! ### The acoustical cone field -/

/-- The acoustical cone field of a barotropic field `U = (ρ, v)`: at each point the sound speed
`c(ρ)` and the velocity `v`. -/
noncomputable def acousticalCone (e : BarotropicEquationOfState)
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (e.soundSpeed (U q).1, (U q).2)

/-- The acoustical cone field at a point is the pair of the sound speed and the velocity. -/
@[simp]
theorem acousticalCone_apply (e : BarotropicEquationOfState)
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.acousticalCone U q = (e.soundSpeed (U q).1, (U q).2) := (rfl)

/-- For a pressure law which does not depend on the entropy, the acoustical cone field of a full
field `(ρ, v, s)` is that of the barotropic field `(ρ, v)`. -/
theorem acousticalCone_toEquationOfState (e : BarotropicEquationOfState)
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.toEquationOfState.acousticalCone U = e.acousticalCone fun q ↦ ((U q).1, (U q).2.1) := by
  ext1 q
  simp

/-- The acoustical cone field of the pullback of a barotropic field is the pullback of its
acoustical cone field. -/
theorem acousticalCone_comp (e : BarotropicEquationOfState)
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n))
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)) :
    e.acousticalCone (fun q ↦ U (f q)) = fun q ↦ e.acousticalCone U (f q) := (rfl)

/-- The acoustical cone field of a constant barotropic state is constant. -/
theorem acousticalCone_const (e : BarotropicEquationOfState)
    (U₀ : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.acousticalCone (fun _ ↦ U₀) = fun _ ↦ (e.soundSpeed U₀.1, U₀.2) := (rfl)

/-! ### Initial data -/

/-- Initial data for the barotropic Euler system on `S ⊆ ℝⁿ`, periodic for the group `Λ` of
translations: `S` is open and `Λ`-invariant, and `Ū = (ρ, v)` is `C¹` and `Λ`-periodic on `S`, with
admissible densities. Only the values of `Ū` on `S` matter. -/
structure IsInitialData (e : BarotropicEquationOfState)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The data are given on an open set. -/
  isOpen : IsOpen S
  /-- The set carrying the data is invariant under the periods. -/
  add_mem : ∀ l ∈ Λ, ∀ x ∈ S, x + l ∈ S
  /-- The data are continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 1 Ubar S
  /-- The densities of the data are admissible. -/
  mem_domain : ∀ x ∈ S, (Ubar x).1 ∈ e.domain
  /-- The data are periodic. -/
  apply_add : ∀ l ∈ Λ, ∀ x ∈ S, Ubar (x + l) = Ubar x

/-- `e.IsDevelopment t₀ Λ S Ū D U`: the pair `(D, U)` is a development of the barotropic data `Ū` on
the set `S` at the time `t₀`, for the pressure law `e` and the group `Λ` of periods. The set `D` is
a `Λ`-invariant, relatively open subset of the half-space `[t₀, ∞) × ℝⁿ` with initial slice
`{t₀} × S`; the field `U = (ρ, v)` is a `Λ`-periodic classical solution of the barotropic system on
`D` equal to `Ū` at the time `t₀`; and `D` is its own domain of dependence on `{t₀} × S`, for the
acoustical cone field of `U`. -/
structure IsDevelopment (e : BarotropicEquationOfState) (t₀ : ℝ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n))
    (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The domain is relatively open in the half-space `[t₀, ∞) × ℝⁿ`. -/
  isHalfSpaceDomain : IsHalfSpaceDomain t₀ D
  /-- The domain is invariant under the periods. -/
  add_mem : ∀ l ∈ Λ, ∀ q ∈ D, (q.1, q.2 + l) ∈ D
  /-- The initial slice of the domain is the set carrying the data. -/
  inter_initialSlice : D ∩ {t₀} ×ˢ univ = {t₀} ×ˢ S
  /-- The field is a classical solution on the domain. -/
  isSolution : e.IsSolution D U
  /-- The field is periodic. -/
  apply_add : ∀ l ∈ Λ, ∀ q ∈ D, U (q.1, q.2 + l) = U q
  /-- The field attains the data. -/
  apply_initial : ∀ x ∈ S, U (t₀, x) = Ubar x
  /-- Every past-inextendible acoustical causal curve in the domain meets the data. -/
  futureDomainOfDependence_eq :
    futureDomainOfDependence (e.acousticalCone U) D ({t₀} ×ˢ S) = D

variable {e : BarotropicEquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}

/-- **Barotropic data are full data of constant entropy.** For a barotropic law `p` and a constant
`s₀`, the data `(ρ̄, v̄, s₀)` are initial data of the full system for the law `P(ρ, s) = p(ρ)`
exactly when `(ρ̄, v̄)` are initial data of the barotropic system. -/
theorem isInitialData_toEquationOfState_iff (s₀ : ℝ) :
    e.toEquationOfState.IsInitialData Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2, s₀)) ↔
      e.IsInitialData Λ S Ubar := by
  refine ⟨fun h ↦ ⟨h.isOpen, h.add_mem, h.contDiffOn.fst.prodMk h.contDiffOn.snd.fst,
      fun x hx ↦ by simpa using h.mem_domain x hx, fun l hl x hx ↦ ?_⟩,
    fun h ↦ ⟨h.isOpen, h.add_mem, h.contDiffOn.fst.prodMk
      (h.contDiffOn.snd.prodMk contDiffOn_const),
      fun x hx ↦ by simpa using h.mem_domain x hx, fun l hl x hx ↦ by rw [h.apply_add l hl x hx]⟩⟩
  have := h.apply_add l hl x hx
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.1 this.2.1

/-- **Barotropic developments are full developments of constant entropy.** For a barotropic law `p`
and a constant `s₀`, the pair `(D, (ρ, v, s₀))` is a development of the data `(ρ̄, v̄, s₀)` for the
law `P(ρ, s) = p(ρ)` of the full system exactly when `(D, (ρ, v))` is a development of the
barotropic data `(ρ̄, v̄)`. -/
theorem isDevelopment_toEquationOfState_iff (s₀ : ℝ) :
    e.toEquationOfState.IsDevelopment t₀ Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2, s₀)) D
      (fun q ↦ ((U q).1, (U q).2, s₀)) ↔ e.IsDevelopment t₀ Λ S Ubar D U := by
  have hκ : e.toEquationOfState.acousticalCone (fun q ↦ ((U q).1, (U q).2, s₀)) =
      e.acousticalCone U := e.acousticalCone_toEquationOfState _
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    simp only [Prod.mk.injEq, and_true] at h₅ h₆
    exact ⟨h₁, h₂, h₃, (isSolution_toEquationOfState_iff s₀).1 h₄,
      fun l hl q hq ↦ Prod.ext_iff.2 (h₅ l hl q hq), fun x hx ↦ Prod.ext_iff.2 (h₆ x hx), hκ ▸ h₇⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, (isSolution_toEquationOfState_iff s₀).2 h₄,
      fun l hl q hq ↦ by rw [h₅ l hl q hq], fun x hx ↦ by rw [h₆ x hx], hκ.symm ▸ h₇⟩

/-- **The full developments of data with constant entropy are the barotropic developments.** For the
law `P(ρ, s) = p(ρ)`, let the data `(ρ̄, v̄, s̄)` have the constant entropy `s₀` on `S`. Then
`(D, (ρ, v, s))` is a development of them exactly when `(D, (ρ, v))` is a development of the
barotropic data `(ρ̄, v̄)` and `s = s₀` on `D`. -/
theorem isDevelopment_toEquationOfState_iff_and {s₀ : ℝ}
    {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hs : ∀ x ∈ S, (Ubar x).2.2 = s₀) :
    e.toEquationOfState.IsDevelopment t₀ Λ S Ubar D U ↔
      e.IsDevelopment t₀ Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2.1)) D
        (fun q ↦ ((U q).1, (U q).2.1)) ∧ ∀ q ∈ D, (U q).2.2 = s₀ := by
  have hU (h : ∀ q ∈ D, (U q).2.2 = s₀) : EqOn (fun q ↦ ((U q).1, (U q).2.1, s₀)) U D :=
    fun q hq ↦ by simp only [← h q hq]
  have hUbar : EqOn (fun x ↦ ((Ubar x).1, (Ubar x).2.1, s₀)) Ubar S :=
    fun x hx ↦ by simp only [← hs x hx]
  refine ⟨fun h ↦ ?_, fun ⟨h, hsD⟩ ↦ ?_⟩
  · have hsD : ∀ q ∈ D, (U q).2.2 = s₀ := fun q hq ↦ h.entropy_eq_of_initial hs hq
    exact ⟨(isDevelopment_toEquationOfState_iff s₀).1 ((h.congr (hU hsD)).congr_data hUbar), hsD⟩
  · exact (((isDevelopment_toEquationOfState_iff s₀).2 h).congr (hU hsD).symm).congr_data
      hUbar.symm

/-- Forgetting the entropy of a full development of the data `(ρ̄, v̄, s₀)`, for the law
`P(ρ, s) = p(ρ)`, gives a development of the barotropic data `(ρ̄, v̄)`. -/
theorem IsDevelopment.of_toEquationOfState {s₀ : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.toEquationOfState.IsDevelopment t₀ Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2, s₀)) D U) :
    e.IsDevelopment t₀ Λ S Ubar D (fun q ↦ ((U q).1, (U q).2.1)) :=
  ((isDevelopment_toEquationOfState_iff_and (Ubar := fun x ↦ ((Ubar x).1, (Ubar x).2, s₀))
    fun _ _ ↦ rfl).1 h).1

/-! ### Congruence, translates and the empty data -/

/-- Being barotropic initial data on `S` only depends on the values of the data on `S`. -/
theorem IsInitialData.congr {Ubar' : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    (h : e.IsInitialData Λ S Ubar) (hU : EqOn Ubar' Ubar S) : e.IsInitialData Λ S Ubar' :=
  (isInitialData_toEquationOfState_iff 0).1 <|
    ((isInitialData_toEquationOfState_iff 0).2 h).congr fun x hx ↦ by simp only [hU hx]

/-- **Translates of barotropic initial data.** The pullback of initial data on `S` under
`x ↦ x + b` is initial data on the preimage of `S`. -/
theorem IsInitialData.comp_add (h : e.IsInitialData Λ S Ubar) (b : EuclideanSpace ℝ (Fin n)) :
    e.IsInitialData Λ ((· + b) ⁻¹' S) (fun x ↦ Ubar (x + b)) :=
  (isInitialData_toEquationOfState_iff 0).1
    (((isInitialData_toEquationOfState_iff 0).2 h).comp_add b)

namespace IsDevelopment

/-- The initial points of a development are those carrying the data. -/
theorem mem_initial_iff (h : e.IsDevelopment t₀ Λ S Ubar D U) {x : EuclideanSpace ℝ (Fin n)} :
    (t₀, x) ∈ D ↔ x ∈ S :=
  ((isDevelopment_toEquationOfState_iff 0).2 h).mem_initial_iff

/-- A development only depends on the values of its field on its domain. -/
theorem congr {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hU : EqOn U' U D) : e.IsDevelopment t₀ Λ S Ubar D U' :=
  (isDevelopment_toEquationOfState_iff 0).1 <|
    ((isDevelopment_toEquationOfState_iff 0).2 h).congr fun q hq ↦ by simp only [hU hq]

/-- A development only depends on the values of the data on the set carrying them. -/
theorem congr_data {Ubar' : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hU : EqOn Ubar' Ubar S) :
    e.IsDevelopment t₀ Λ S Ubar' D U where
  __ := h
  apply_initial x hx := (h.apply_initial x hx).trans (hU hx).symm

/-- **The conditions on the data follow from the existence of a development.** The set carrying the
data is open and invariant, and the data are `C¹`, periodic and admissible. -/
theorem isInitialData (h : e.IsDevelopment t₀ Λ S Ubar D U) : e.IsInitialData Λ S Ubar :=
  (isInitialData_toEquationOfState_iff 0).1
    ((isDevelopment_toEquationOfState_iff 0).2 h).isInitialData

/-- **Spacetime translates of barotropic developments.** If `(D, U)` is a development of `Ū` on `S`
at the time `t₀`, then the pullbacks of `D` and `U` under `q ↦ q + b` are a development, at the time
`t₀ - b.1`, of the pullback of `Ū` under `x ↦ x + b.2`. -/
theorem comp_add (h : e.IsDevelopment t₀ Λ S Ubar D U) (b : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsDevelopment (t₀ - b.1) Λ ((· + b.2) ⁻¹' S) (fun x ↦ Ubar (x + b.2)) ((· + b) ⁻¹' D)
      (fun q ↦ U (q + b)) :=
  (isDevelopment_toEquationOfState_iff 0).1
    (((isDevelopment_toEquationOfState_iff 0).2 h).comp_add b)

end IsDevelopment

/-- **The empty barotropic data have only the empty development.** -/
@[simp]
theorem isDevelopment_empty_iff : e.IsDevelopment t₀ Λ ∅ Ubar D U ↔ D = ∅ := by
  rw [← isDevelopment_toEquationOfState_iff 0, EquationOfState.isDevelopment_empty_iff]

/-- The domain of a barotropic development is empty exactly when its set of data is. -/
theorem IsDevelopment.eq_empty_iff (h : e.IsDevelopment t₀ Λ S Ubar D U) : D = ∅ ↔ S = ∅ :=
  ((isDevelopment_toEquationOfState_iff 0).2 h).eq_empty_iff

/-! ### The partially ordered set of developments -/

/-- The developments of the barotropic data `Ū` on `S` at the time `t₀`, for the pressure law `e`
and the group `Λ` of periods. The field is a function on the whole spacetime; it is normalised to
vanish off the domain, so that a development is determined by its domain and the values of its field
there (`Development.ext`). Every pair satisfying `IsDevelopment` gives a term of this type
(`IsDevelopment.toDevelopment`). -/
structure Development (e : BarotropicEquationOfState) (t₀ : ℝ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)) where
  /-- The domain `D` of the development. -/
  domain : Set (ℝ × EuclideanSpace ℝ (Fin n))
  /-- The solution `U` of the development. -/
  field : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)
  /-- The pair `(D, U)` is a development. -/
  isDevelopment : e.IsDevelopment t₀ Λ S Ubar domain field
  /-- The field vanishes off the domain. -/
  field_eq_zero_of_notMem : ∀ q ∉ domain, field q = 0

/-- The development given by a pair `(D, U)`; the field is `U` on `D` and vanishes off `D`. -/
noncomputable def IsDevelopment.toDevelopment (h : e.IsDevelopment t₀ Λ S Ubar D U) :
    e.Development t₀ Λ S Ubar where
  domain := D
  field := D.indicator U
  isDevelopment := h.congr eqOn_indicator
  field_eq_zero_of_notMem _ hq := indicator_of_notMem hq U

/-- The domain of the development given by `(D, U)` is `D`. -/
@[simp]
theorem IsDevelopment.domain_toDevelopment (h : e.IsDevelopment t₀ Λ S Ubar D U) :
    h.toDevelopment.domain = D := (rfl)

/-- The field of the development given by `(D, U)` is `U`, extended by zero from `D`. -/
@[simp]
theorem IsDevelopment.field_toDevelopment (h : e.IsDevelopment t₀ Λ S Ubar D U) :
    h.toDevelopment.field = D.indicator U := (rfl)

namespace Development

variable {d d₁ d₂ : e.Development t₀ Λ S Ubar}

/-- Two developments of the same data are equal if they have the same domain and their fields agree
on it. -/
@[ext (iff := false)]
theorem ext (hD : d₁.domain = d₂.domain) (hU : EqOn d₁.field d₂.field d₁.domain) : d₁ = d₂ := by
  have h : d₁.field = d₂.field := funext fun q ↦ by
    by_cases hq : q ∈ d₁.domain
    · exact hU hq
    · rw [d₁.field_eq_zero_of_notMem q hq, d₂.field_eq_zero_of_notMem q (hD ▸ hq)]
  cases d₁
  cases d₂
  subst hD h
  rfl

/-- Two developments of the same data are equal exactly when they have the same domain and their
fields agree on it. -/
theorem ext_iff :
    d₁ = d₂ ↔ d₁.domain = d₂.domain ∧ EqOn d₁.field d₂.field d₁.domain :=
  ⟨fun h ↦ h ▸ ⟨rfl, eqOn_refl _ _⟩, fun h ↦ ext h.1 h.2⟩

/-- A development is the one given by its domain and its field. -/
@[simp]
theorem toDevelopment_isDevelopment (d : e.Development t₀ Λ S Ubar) :
    d.isDevelopment.toDevelopment = d :=
  ext rfl eqOn_indicator

/-- Equality of barotropic developments in terms of pairs `(D, U)` which need not be normalised. -/
@[simp]
theorem toDevelopment_inj {D₁ D₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁) (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    h₁.toDevelopment = h₂.toDevelopment ↔ D₁ = D₂ ∧ EqOn U₁ U₂ D₁ := by
  simp only [ext_iff, IsDevelopment.domain_toDevelopment, IsDevelopment.field_toDevelopment]
  refine and_congr_right fun hD ↦ forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq, indicator_of_mem (hD ▸ hq)]

/-- **Barotropic developments are partially ordered by extension**: `(D₁, U₁) ≤ (D₂, U₂)` when
`D₁ ⊆ D₂` and `U₂ = U₁` on `D₁`. -/
instance instPartialOrder : PartialOrder (e.Development t₀ Λ S Ubar) where
  le d₁ d₂ := d₁.domain ⊆ d₂.domain ∧ EqOn d₂.field d₁.field d₁.domain
  le_refl _ := ⟨Subset.rfl, eqOn_refl _ _⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, (h₂₃.2.mono h₁₂.1).trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := ext (h₁₂.1.antisymm h₂₁.1) h₁₂.2.symm

/-- The order of developments: the domain grows and the fields agree on the smaller domain. -/
theorem le_iff :
    d₁ ≤ d₂ ↔ d₁.domain ⊆ d₂.domain ∧ EqOn d₂.field d₁.field d₁.domain := Iff.rfl

/-- The order of barotropic developments in terms of pairs `(D, U)` which need not be
normalised. -/
@[simp]
theorem toDevelopment_le_toDevelopment_iff {D₁ D₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁) (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    h₁.toDevelopment ≤ h₂.toDevelopment ↔ D₁ ⊆ D₂ ∧ EqOn U₂ U₁ D₁ := by
  simp only [le_iff, IsDevelopment.domain_toDevelopment, IsDevelopment.field_toDevelopment]
  refine and_congr_right fun hsub ↦ forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq, indicator_of_mem (hsub hq)]

/-- Two developments of the same data are compatible when their fields agree on the intersection of
their domains. -/
def Compatible (d₁ d₂ : e.Development t₀ Λ S Ubar) : Prop :=
  EqOn d₁.field d₂.field (d₁.domain ∩ d₂.domain)

/-- The definition of compatibility. -/
theorem compatible_def :
    d₁.Compatible d₂ ↔ EqOn d₁.field d₂.field (d₁.domain ∩ d₂.domain) := Iff.rfl

/-- Compatibility of barotropic developments in terms of pairs `(D, U)` which need not be
normalised. -/
@[simp]
theorem compatible_toDevelopment_iff {D₁ D₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁) (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    h₁.toDevelopment.Compatible h₂.toDevelopment ↔ EqOn U₁ U₂ (D₁ ∩ D₂) := by
  simp only [compatible_def, IsDevelopment.domain_toDevelopment, IsDevelopment.field_toDevelopment]
  refine forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq.1, indicator_of_mem hq.2]

/-! ### Comparison with the full system -/

/-- **The developments of barotropic data are the full developments with constant entropy.** For
every constant `s₀`, sending `(D, (ρ, v))` to `(D, (ρ, v, s₀))` is an isomorphism of partially
ordered sets from the developments of the barotropic data `(ρ̄, v̄)` for the law `p` onto the
developments of the full data `(ρ̄, v̄, s₀)` for the law `P(ρ, s) = p(ρ)`. The inverse forgets the
entropy, which is constant on every development of these data. -/
noncomputable def orderIsoFull (s₀ : ℝ) :
    e.Development t₀ Λ S Ubar ≃o
      e.toEquationOfState.Development t₀ Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2, s₀)) where
  toFun d := ((isDevelopment_toEquationOfState_iff s₀).2 d.isDevelopment).toDevelopment
  invFun d := (IsDevelopment.of_toEquationOfState d.isDevelopment).toDevelopment
  left_inv d := by
    refine ext (by simp) fun q hq ↦ ?_
    replace hq : q ∈ d.domain := by simpa using hq
    simp [hq]
  right_inv d := by
    refine EquationOfState.Development.ext (by simp) fun q hq ↦ ?_
    replace hq : q ∈ d.domain := by simpa using hq
    have := d.isDevelopment.entropy_eq_of_initial (fun _ _ ↦ rfl) hq
    ext1
    · simp [hq]
    · ext1 <;> simp [hq, this]
  map_rel_iff' {d₁ d₂} := by
    simp only [Equiv.coe_fn_mk, EquationOfState.Development.toDevelopment_le_toDevelopment_iff,
      le_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ ?_
    simp [Prod.ext_iff]

/-- The comparison with the full system keeps the domain. -/
@[simp]
theorem domain_orderIsoFull (s₀ : ℝ) (d : e.Development t₀ Λ S Ubar) :
    (orderIsoFull s₀ d).domain = d.domain :=
  EquationOfState.IsDevelopment.domain_toDevelopment _

/-- On its domain, the full development of a barotropic development has the same density and
velocity, and the entropy `s₀`. -/
theorem field_orderIsoFull (s₀ : ℝ) (d : e.Development t₀ Λ S Ubar)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ d.domain) :
    (orderIsoFull s₀ d).field q = ((d.field q).1, (d.field q).2, s₀) :=
  (congrFun (EquationOfState.IsDevelopment.field_toDevelopment _) q).trans (indicator_of_mem hq _)

/-- The inverse of the comparison with the full system keeps the domain. -/
@[simp]
theorem domain_orderIsoFull_symm (s₀ : ℝ)
    (d : e.toEquationOfState.Development t₀ Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2, s₀))) :
    ((orderIsoFull s₀).symm d).domain = d.domain :=
  IsDevelopment.domain_toDevelopment (IsDevelopment.of_toEquationOfState d.isDevelopment)

/-- The barotropic development of a full development of constant entropy forgets the entropy. -/
theorem field_orderIsoFull_symm (s₀ : ℝ)
    (d : e.toEquationOfState.Development t₀ Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2, s₀)))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    ((orderIsoFull s₀).symm d).field q = ((d.field q).1, (d.field q).2.1) := by
  have h : ((orderIsoFull s₀).symm d).field =
      d.domain.indicator fun q ↦ ((d.field q).1, (d.field q).2.1) :=
    (IsDevelopment.of_toEquationOfState d.isDevelopment).field_toDevelopment
  by_cases hq : q ∈ d.domain
  · rw [h, indicator_of_mem hq]
  · rw [h, indicator_of_notMem hq, d.field_eq_zero_of_notMem q hq]
    rfl

/-- Barotropic developments are compatible exactly when the corresponding full developments are. -/
@[simp]
theorem compatible_orderIsoFull_iff (s₀ : ℝ) :
    (orderIsoFull s₀ d₁).Compatible (orderIsoFull s₀ d₂) ↔ d₁.Compatible d₂ := by
  rw [EquationOfState.Development.compatible_def, compatible_def, domain_orderIsoFull,
    domain_orderIsoFull]
  refine forall₂_congr fun q hq ↦ ?_
  rw [field_orderIsoFull s₀ d₁ hq.1, field_orderIsoFull s₀ d₂ hq.2]
  simp [Prod.ext_iff]

/-- A barotropic development is compatible with itself. -/
@[refl, simp]
theorem Compatible.refl (d : e.Development t₀ Λ S Ubar) : d.Compatible d := eqOn_refl _ _

instance instReflCompatible : Std.Refl (Compatible (e := e) (t₀ := t₀) (Λ := Λ) (S := S)
    (Ubar := Ubar)) := ⟨Compatible.refl⟩

/-- Compatibility of barotropic developments is symmetric. -/
@[symm]
theorem Compatible.symm (h : d₁.Compatible d₂) : d₂.Compatible d₁ :=
  (compatible_orderIsoFull_iff 0).1 ((compatible_orderIsoFull_iff 0).2 h).symm

instance instSymmCompatible : Std.Symm (Compatible (e := e) (t₀ := t₀) (Λ := Λ) (S := S)
    (Ubar := Ubar)) := ⟨fun _ _ ↦ Compatible.symm⟩

/-- Compatibility of barotropic developments passes to smaller developments. -/
theorem Compatible.mono {d₁' d₂' : e.Development t₀ Λ S Ubar} (h : d₁.Compatible d₂)
    (h₁ : d₁' ≤ d₁) (h₂ : d₂' ≤ d₂) : d₁'.Compatible d₂' :=
  (compatible_orderIsoFull_iff 0).1 <| ((compatible_orderIsoFull_iff 0).2 h).mono
    ((orderIsoFull 0).monotone h₁) ((orderIsoFull 0).monotone h₂)

/-- Two barotropic developments with a common extension are compatible. -/
theorem compatible_of_le_of_le (h₁ : d₁ ≤ d) (h₂ : d₂ ≤ d) : d₁.Compatible d₂ :=
  (Compatible.refl d).mono h₁ h₂

/-- Among compatible barotropic developments, one extends another exactly when its domain is
larger. -/
theorem Compatible.le_iff_domain_subset (h : d₁.Compatible d₂) :
    d₁ ≤ d₂ ↔ d₁.domain ⊆ d₂.domain :=
  ⟨fun hle ↦ hle.1, fun hsub ↦ ⟨hsub, fun _ hq ↦ (h ⟨hq, hsub hq⟩).symm⟩⟩

end Development

end BarotropicEquationOfState

/-! ### The entropy slices of an equation of state -/

/-- **Developments of constant entropy for a general equation of state.** Let `J` be an open
interval such that every `(ρ, s₀)`, `ρ ∈ J`, is admissible for the equation of state `P`. Let the
data `(ρ̄, v̄, s̄)` have the constant entropy `s₀` on `S`, and let `(ρ, v, s)` have densities in `J`
on `D`. Then `(D, (ρ, v, s))` is a development of the data for `P` exactly when `(D, (ρ, v))` is a
development of the barotropic data `(ρ̄, v̄)` for the law `ρ ↦ P(ρ, s₀)` on `J` and `s = s₀`
on `D`. -/
theorem EquationOfState.isDevelopment_entropySlice_iff {e : EquationOfState} {t₀ : ℝ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {s₀ : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hord : J.OrdConnected) (hsub : J ×ˢ {s₀} ⊆ e.domain)
    (hs : ∀ x ∈ S, (Ubar x).2.2 = s₀) (hρ : ∀ q ∈ D, (U q).1 ∈ J) :
    ((e.entropySlice s₀ J hJ hord hsub).IsDevelopment t₀ Λ S (fun x ↦ ((Ubar x).1, (Ubar x).2.1)) D
        (fun q ↦ ((U q).1, (U q).2.1)) ∧ ∀ q ∈ D, (U q).2.2 = s₀) ↔
      e.IsDevelopment t₀ Λ S Ubar D U := by
  have hκ (hsD : ∀ q ∈ D, (U q).2.2 = s₀) : EqOn (e.acousticalCone U)
      ((e.entropySlice s₀ J hJ hord hsub).acousticalCone fun q ↦ ((U q).1, (U q).2.1)) D :=
    fun q hq ↦ by simp [hsD q hq, hρ q hq]
  constructor
  · rintro ⟨h, hsD⟩
    refine ⟨h.isHalfSpaceDomain, h.add_mem, h.inter_initialSlice,
      (isSolution_entropySlice_iff hJ hord hsub hsD hρ).1 h.isSolution, fun l hl q hq ↦ ?_,
      fun x hx ↦ ?_, (futureDomainOfDependence_congr (hκ hsD)).trans h.futureDomainOfDependence_eq⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (h.apply_add l hl q hq)
      exact Prod.ext h₁ (Prod.ext h₂ ((hsD _ (h.add_mem l hl q hq)).trans (hsD q hq).symm))
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (h.apply_initial x hx)
      exact Prod.ext h₁ (Prod.ext h₂ ((hsD _ (h.mem_initial_iff.2 hx)).trans (hs x hx).symm))
  · intro h
    have hsD : ∀ q ∈ D, (U q).2.2 = s₀ := fun q hq ↦ h.entropy_eq_of_initial hs hq
    exact ⟨⟨h.isHalfSpaceDomain, h.add_mem, h.inter_initialSlice,
      (isSolution_entropySlice_iff hJ hord hsub hsD hρ).2 h.isSolution,
      fun l hl q hq ↦ by simp only [h.apply_add l hl q hq],
      fun x hx ↦ by simp only [h.apply_initial x hx],
      (futureDomainOfDependence_congr (hκ hsD)).symm.trans h.futureDomainOfDependence_eq⟩, hsD⟩

end TauCeti.CompressibleEuler
