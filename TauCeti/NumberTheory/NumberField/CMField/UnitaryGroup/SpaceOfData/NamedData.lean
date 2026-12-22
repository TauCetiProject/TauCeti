/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SchrodingerModel.LocalInner
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces

/-!
# Data named by Schwartz–Bruhat functions

Let `E` be a CM field with Weil data `W`, let `s` be signs on a finite set `n`, and let `𝒮(V)` be
the space of data `W.spaceOfData s`, with its Heisenberg operators `ϱ`, its inner product
`⟨·, ·⟩` and the vacuum projections `P^S`. Let `S` be a set of finite places disjoint from its
conjugate, `e_{S ∪ conj S} y` the part of `y ∈ 𝔸_fⁿ` above `S ∪ conj S`, `B_S` the box of the
vectors integral at every place of `S`, and `ρ(y)` the Schrödinger operators above `S`
(`TauCeti.WeilData.schrodingerAct`). The Schwartz–Bruhat functions above `S` are the finite
combinations `Ψ = Σ_y c_y ρ(y) 1_{B_S}` (`TauCeti.WeilData.mem_range_schrodingerCombination`).
For such a `Ψ` and `f ∈ 𝒮(V)` put

`Ψ·f = Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S f`.

This does not depend on the choice of the coefficients `c`, and the inner product of two named
vectors is given by the local inner product `⟨Ψ, Ψ'⟩_S` of the functions naming them:

`⟨Ψ·f, Ψ'·f'⟩ = ⟨Ψ, Ψ'⟩_S · ⟨P^S f, P^S f'⟩`.

The operator `Ψ ↦ Ψ·` is linear, and is defined without choice on the range of the coefficient
map `c ↦ Σ_y c_y ρ(y) 1_{B_S}`, which consists exactly of the Schwartz–Bruhat functions above `S`.

## Main definitions

* `TauCeti.WeilData.heisenbergCombination`: the operator `Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S`
  of finitely supported coefficients `c`.
* `TauCeti.WeilData.schrodingerOp`: the operator `Ψ·` on `𝒮(V)` named by a Schwartz–Bruhat
  function `Ψ` above `S`.

## Main results

* `TauCeti.WeilData.innerSL_heisenbergCombination`: the inner product of two combinations is the
  local inner product of the functions they name times `⟨P^S f, P^S f'⟩`, and
  `TauCeti.WeilData.heisenbergCombination_projOn`: a combination ignores `P^S`.
* `TauCeti.WeilData.schrodingerOp_schrodingerCombination`: `Ψ·` does not depend on the
  representation of `Ψ` as a combination of translates of the box, and
  `TauCeti.WeilData.eq_schrodingerOp_iff`: this law determines the operator.
* `TauCeti.WeilData.schrodingerOp_indicator`: the box names `P^S`, naming ignores `P^S`
  (`TauCeti.WeilData.schrodingerOp_projOn`), and
  `TauCeti.WeilData.schrodingerOp_schrodingerAct_indicator`: its translate `ρ(y) 1_{B_S}` names
  `ϱ(finVec(e_{S ∪ conj S} y)) P^S`.
* `TauCeti.WeilData.schrodingerOp_of_isEmpty`: on the zero space `Ψ·f = Ψ(0) f`.
* `TauCeti.WeilData.dataHeisenbergRep_schrodingerOp`:
  `ϱ(finVec(e_{S ∪ conj S} y)) (Ψ·f) = (ρ(y) Ψ)·f`.
* `TauCeti.WeilData.innerSL_schrodingerOp`: `⟨Ψ·f, Ψ'·f'⟩ = ⟨Ψ, Ψ'⟩_S · ⟨P^S f, P^S f'⟩`, and
  `TauCeti.WeilData.projOn_schrodingerOp`: `P^S(Ψ·f) = ⟨1_{B_S}, Ψ⟩_S · P^S f`.
* `TauCeti.WeilData.projOn_schrodingerOp_of_disjoint`: `P^{S'}(Ψ·f) = Ψ·(P^{S'} f)` for `S'`
  disjoint from `S ∪ conj S`.
* `TauCeti.WeilData.schrodingerOp_mem_finitePart`: `Ψ·f ∈ 𝒮_f(V)` for `f ∈ 𝒮_f(V)`.
* `TauCeti.WeilData.realIntegrated_schrodingerOp`: the real insertion commutes with naming,
  `v ⊗ (Ψ·f) = Ψ·(v ⊗ f)`.
* `TauCeti.WeilData.schrodingerOp_mul`: for disjoint `S`, `T` with `S ∪ T` disjoint from its
  conjugate, `Ψ` above `S` and `Ψ'` above `T`, `(ΨΨ')·f = Ψ·(Ψ'·f)`; its two cases for translates
  of boxes are `TauCeti.WeilData.schrodingerAct_indicator_mul_schrodingerAct_indicator` (on the
  function side) and `TauCeti.WeilData.dataHeisenbergRep_projOn_dataHeisenbergRep_projOn` (on the
  data side).

## Attribution

Ported from `New.Space.heisenbergCombination`, `New.Space.schrodingerOp`,
`New.Space.dataInner_heisenbergCombination`, `New.Space.schrodingerOp_schrodingerCombination`,
`New.Space.schrodingerOp_schrodingerAct_boxIndicator`, `New.Space.schrodingerOp_boxIndicator`,
`New.Space.rho_schrodingerOp`, `New.Space.dataInner_schrodingerOp`,
`New.Space.schrodingerOp_mem_finitePart`, `New.Space.schrodingerOp_projOn`,
`New.Space.projOn_schrodingerOp_vacElem` (stated there for the vacuum) and
`New.Space.schrodingerOp_union` (with its private
single-translate case) in `src/Lib/Weil/MixedModel/NamedData.lean` of the community Riemann
Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean). `TauCeti.WeilData.projOn_schrodingerOp`
generalizes the step `h_proj_v` of `New.Space.omega_schrodingerOp_of_mem_supportedOn` in the same
file from the transported box to every Schwartz–Bruhat function.
`TauCeti.WeilData.schrodingerOp_of_isEmpty` is adapted from
`New.Exchange.schrodingerOp_vacElem_of_isEmpty` in
`src/New/Determinant/Exchange/VanishingDescends.lean` of the same repository and revision, which
treats the vacuum and the places of a tame character.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField MeasureTheory Matrix TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ) {S : Set (HeightOneSpectrum (𝓞 E))}

/-! ### Combinations of Heisenberg translates of the vacuum projection -/

/-- The operator `Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S` on the space of data, for finitely
supported coefficients `c` on `𝔸_fⁿ`. -/
def heisenbergCombination (S : Set (HeightOneSpectrum (𝓞 E))) :
    ((n → 𝔸ᶠ[E]) →₀ ℂ) →ₗ[ℂ] W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  Finsupp.lift (W.spaceOfData s →L[ℂ] W.spaceOfData s) ℂ (n → 𝔸ᶠ[E]) fun y ↦
    (W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y)) :
      W.spaceOfData s →L[ℂ] W.spaceOfData s) ∘L W.projOn s S

variable {s}

/-- The combination `Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S` applied to `f`, as a finite sum. -/
theorem heisenbergCombination_apply (c : (n → 𝔸ᶠ[E]) →₀ ℂ) (f : W.spaceOfData s) :
    W.heisenbergCombination s S c f =
      c.sum fun y a ↦ a • W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.projOn s S f) := by
  simp [heisenbergCombination, Finsupp.lift_apply, Finsupp.sum]

/-- A single coefficient `a` at `y` gives `a · ϱ(finVec(e_{S ∪ conj S} y)) P^S`. -/
@[simp]
theorem heisenbergCombination_single_apply (y : n → 𝔸ᶠ[E]) (a : ℂ) (f : W.spaceOfData s) :
    W.heisenbergCombination s S (Finsupp.single y a) f =
      a • W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.projOn s S f) := by
  simp [heisenbergCombination]

/-- A combination ignores the vacuum projection:
`Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S (P^S f) = Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S f`. -/
@[simp]
theorem heisenbergCombination_projOn (c : (n → 𝔸ᶠ[E]) →₀ ℂ) (f : W.spaceOfData s) :
    W.heisenbergCombination s S c (W.projOn s S f) = W.heisenbergCombination s S c f := by
  rw [heisenbergCombination_apply, heisenbergCombination_apply, projOn_projOn_apply]

/-- **The Heisenberg law of the translates.** Let `S` be disjoint from its conjugate and
`e' = e_S + conj e_S`. Then
`ϱ(finVec(e' y)) ϱ(finVec(e' z)) = ψ₀(½ (e' z)* (e' y)) ϱ(finVec(e' (y + z)))`, with the factor of
the law `TauCeti.WeilData.schrodingerAct_mul_schrodingerAct` of the
Schrödinger operators above `S`. -/
theorem dataHeisenbergRep_finVec_projectPlaces_apply
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (y z : n → 𝔸ᶠ[E])
    (v : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) z)) v) =
      (W.selfDualAddChar (algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ *
          (star ((indicatorOne (K := E) S + star (indicatorOne (K := E) S)) • z) ⬝ᵥ
            ((indicatorOne (K := E) S + star (indicatorOne (K := E) S)) • y))) : ℂ) •
        W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) (y + z))) v := by
  rw [HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_finVec_finVec,
    finiteDatum_apply, ← finVec_add, ← projectPlaces_add,
    projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc y,
    projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc z]

/-- On the image of `P^S`, the inner product with a Heisenberg translate is the pairing of the box
with the Schrödinger translate: `⟨P^S f, ϱ(finVec(e_{S ∪ conj S} z)) P^S f'⟩ =
⟨1_{B_S}, ρ(z) 1_{B_S}⟩_S · ⟨P^S f, P^S f'⟩`. -/
theorem innerSL_projOn_dataHeisenbergRep_projOn
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (z : n → 𝔸ᶠ[E])
    (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL (W.projOn s S f)
        (W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) z))
          (W.projOn s S f')) =
      localInner S (finiteVectorMeasure (𝓞 E) E n)
          (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
            fun _ ↦ 1)
          (W.schrodingerAct (indicatorOne S) z
            (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
              fun _ ↦ 1)) *
        ReproducingModel.innerSL (W.projOn s S f) (W.projOn s S f') := by
  classical
  set T := S ∪ conjPlace ⁻¹' S
  -- Move `P^S` across, where it keeps the translate exactly when `e_T z` is integral.
  rw [W.localInner_indicator_schrodingerAct_indicator hc z,
    dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, map_smul, ← W.projOn_projOn_apply f,
    innerSL_projOn, W.projOn_projOn_apply f,
    W.projOn_finHeisenbergOp_of_projOn_eq (W.projOn_projOn_apply f'),
    projectPlaces_mem_integralBox]
  split_ifs with hz
  · have hmem := (mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles T z).1 hz
    have h := W.finHeisenbergOp_projOn (S := S) hmem f'
    rw [projectPlaces_projectPlaces] at h
    rw [h, smul_eq_mul]
  · simp

/-- **The pairing of two translates.** Let `S` be disjoint from its conjugate. Then
`⟨ϱ(finVec(e_{S ∪ conj S} y)) P^S f, ϱ(finVec(e_{S ∪ conj S} y')) P^S f'⟩` is the local inner
product `⟨ρ(y) 1_{B_S}, ρ(y') 1_{B_S}⟩_S` times `⟨P^S f, P^S f'⟩`. -/
theorem innerSL_dataHeisenbergRep_projOn
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (y y' : n → 𝔸ᶠ[E])
    (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL
        (W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
          (W.projOn s S f))
        (W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y'))
          (W.projOn s S f')) =
      localInner S (finiteVectorMeasure (𝓞 E) E n)
          (W.schrodingerAct (indicatorOne S) y
            (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
              fun _ ↦ 1))
          (W.schrodingerAct (indicatorOne S) y'
            (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
              fun _ ↦ 1)) *
        ReproducingModel.innerSL (W.projOn s S f) (W.projOn s S f') := by
  set e := indicatorOne (K := E) S
  set T := S ∪ conjPlace ⁻¹' S
  set B := ((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
    fun _ ↦ (1 : ℂ)
  obtain ⟨z, rfl⟩ : ∃ z, y' = y + z := ⟨y' - y, by abel⟩
  -- Both sides compose translates by the same Heisenberg factor `c`.
  set c : Circle := W.selfDualAddChar (algebraMap E _ 2⁻¹ *
      (star ((e + star e) • z) ⬝ᵥ ((e + star e) • y)))
  have hϱ (v : W.spaceOfData s) : W.dataHeisenbergRep s (W.finVec (projectPlaces T (y + z))) v =
      ((c⁻¹ : Circle) : ℂ) • W.dataHeisenbergRep s (W.finVec (projectPlaces T y))
        (W.dataHeisenbergRep s (W.finVec (projectPlaces T z)) v) := by
    rw [W.dataHeisenbergRep_finVec_projectPlaces_apply hc, ← Circle.smul_def, ← Circle.smul_def,
      inv_smul_smul]
  have hρ : W.schrodingerAct e (y + z) B =
      ((c⁻¹ : Circle) : ℂ) • W.schrodingerAct e y (W.schrodingerAct e z B) := by
    rw [W.schrodingerAct_schrodingerAct_apply (isIdempotentElem_indicatorOne S) hc,
      ← Circle.smul_def, ← Circle.smul_def, inv_smul_smul]
  have hBS : IsSchwartzBruhatAbove S B := isSchwartzBruhatAbove_integralBox S
  rw [hϱ, map_smul, dataHeisenbergRep_eq, ReproducingModel.innerSL_heisenbergRep,
    ← dataHeisenbergRep_eq, hρ, localInner_smul_right,
    W.localInner_schrodingerAct_schrodingerAct hBS.project_eq
      (W.isSchwartzBruhatAbove_schrodingerAct hBS z).project_eq,
    W.innerSL_projOn_dataHeisenbergRep_projOn hc, smul_eq_mul, mul_assoc]

/-- **The inner product of two combinations.** Let `S` be disjoint from its conjugate. For
finitely supported coefficients `c`, `c'`, the inner product of the vectors
`Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S f` and `Σ_y c'_y ϱ(finVec(e_{S ∪ conj S} y)) P^S f'` is the
local inner product of the functions `Σ_y c_y ρ(y) 1_{B_S}` and `Σ_y c'_y ρ(y) 1_{B_S}` times
`⟨P^S f, P^S f'⟩`. -/
theorem innerSL_heisenbergCombination
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (c c' : (n → 𝔸ᶠ[E]) →₀ ℂ) (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL (W.heisenbergCombination s S c f)
        (W.heisenbergCombination s S c' f') =
      localInner S (finiteVectorMeasure (𝓞 E) E n) (W.schrodingerCombination S c)
          (W.schrodingerCombination S c') *
        ReproducingModel.innerSL (W.projOn s S f) (W.projOn s S f') := by
  have hint (d d' : (n → 𝔸ᶠ[E]) →₀ ℂ) := (W.isSchwartzBruhatAbove_schrodingerCombination S d)
    |>.integrableOn_integralBox_compl_conj_mul_of_isSchwartzBruhatAbove
      (W.isSchwartzBruhatAbove_schrodingerCombination S d') (finiteVectorMeasure (𝓞 E) E n)
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add d d' hd hd' =>
    rw [map_add, _root_.add_apply, map_add, _root_.add_apply, hd, hd',
      map_add, localInner_add_left S _ (hint d c') (hint d' c'), add_mul]
  | single y a =>
    induction c' using Finsupp.induction_linear with
    | zero => simp
    | add d d' hd hd' =>
      rw [map_add, _root_.add_apply, map_add, hd, hd', map_add,
        localInner_add_right S _ (hint _ d) (hint _ d'), add_mul]
    | single y' a' =>
      simp only [heisenbergCombination_single_apply, schrodingerCombination_single, map_smulₛₗ,
        smul_apply, localInner_smul_left, localInner_smul_right, smul_eq_mul,
        RingHom.id_apply, W.innerSL_dataHeisenbergRep_projOn hc]
      ring

/-! ### The operators named by functions -/

/-- Let `S` be disjoint from its conjugate. Coefficients whose combination of translates of the box
vanishes give the zero operator. -/
theorem heisenbergCombination_eq_zero
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {c : (n → 𝔸ᶠ[E]) →₀ ℂ} (h : W.schrodingerCombination S c = 0) :
    W.heisenbergCombination s S c = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ReproducingModel.eq_zero_of_innerSL_self ?_
  rw [W.innerSL_heisenbergCombination hc, h, localInner_zero_left, zero_mul]

variable (s) in
/-- The operator `Ψ·` on the space of data named by a function `Ψ = Σ_y c_y ρ(y) 1_{B_S}` in the
range of the coefficient map, for `S` disjoint from its conjugate: the combination
`Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S`. This range consists exactly of the Schwartz–Bruhat
functions above `S` (`TauCeti.WeilData.mem_range_schrodingerCombination_iff`), and the operator
does not depend on the coefficients `c` (`TauCeti.WeilData.schrodingerOp_schrodingerCombination`).
-/
def schrodingerOp (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    LinearMap.range (W.schrodingerCombination (n := n) S) →ₗ[ℂ]
      W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  (LinearMap.ker (W.schrodingerCombination S)).liftQ (W.heisenbergCombination s S)
      (fun _ h ↦ LinearMap.mem_ker.2 (W.heisenbergCombination_eq_zero hc h)) ∘ₗ
    (W.schrodingerCombination S).quotKerEquivRange.symm.toLinearMap

/-- **Naming does not depend on the coefficients.** Let `S` be disjoint from its conjugate. The
function `Σ_y c_y ρ(y) 1_{B_S}` names the operator `Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S`. -/
@[simp]
theorem schrodingerOp_schrodingerCombination
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (c : (n → 𝔸ᶠ[E]) →₀ ℂ) :
    W.schrodingerOp s hc ⟨W.schrodingerCombination S c, LinearMap.mem_range_self _ c⟩ =
      W.heisenbergCombination s S c := by
  rw [schrodingerOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- **The operator `Ψ·` is determined by its values on combinations.** Let `S` be disjoint from its
conjugate. A linear map on the range of the coefficient map is `Ψ ↦ Ψ·` exactly when it sends each
`Σ_y c_y ρ(y) 1_{B_S}` to `Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S`. -/
theorem eq_schrodingerOp_iff
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {L : LinearMap.range (W.schrodingerCombination (n := n) S) →ₗ[ℂ]
      W.spaceOfData s →L[ℂ] W.spaceOfData s} :
    L = W.schrodingerOp s hc ↔
      ∀ c, L ⟨W.schrodingerCombination S c, LinearMap.mem_range_self _ c⟩ =
        W.heisenbergCombination s S c := by
  refine ⟨fun h c ↦ h ▸ W.schrodingerOp_schrodingerCombination hc c, fun h ↦ ?_⟩
  ext ⟨_, c, rfl⟩ : 1
  rw [h, schrodingerOp_schrodingerCombination]

/-- Let `S` be disjoint from its conjugate. The Schrödinger translate `ρ(y) 1_{B_S}` of the box
names `ϱ(finVec(e_{S ∪ conj S} y)) P^S`. -/
@[simp]
theorem schrodingerOp_schrodingerAct_indicator
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (y : n → 𝔸ᶠ[E])
    (h : W.schrodingerAct (indicatorOne S) y
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) ∈
        LinearMap.range (W.schrodingerCombination S))
    (f : W.spaceOfData s) :
    W.schrodingerOp s hc ⟨_, h⟩ f =
      W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.projOn s S f) := by
  have h' := W.schrodingerOp_schrodingerCombination (s := s) hc (Finsupp.single y 1)
  simp only [schrodingerCombination_single, one_smul, OpenAddSubgroup.coe_toAddSubgroup] at h'
  rw [h', heisenbergCombination_single_apply, one_smul]

/-- Let `S` be disjoint from its conjugate. The box indicator `1_{B_S}` names the vacuum
projection `P^S`. -/
@[simp]
theorem schrodingerOp_indicator
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (h : (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1) ∈
      LinearMap.range (W.schrodingerCombination S)) :
    W.schrodingerOp s hc ⟨_, h⟩ = W.projOn s S := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h' := W.schrodingerOp_schrodingerAct_indicator (s := s) hc 0
    (by rwa [schrodingerAct_zero, one_apply_eq_self]) f
  simp only [schrodingerAct_zero, one_apply_eq_self, projectPlaces_zero, finVec_zero,
    HeisenbergDatum.Representation.zero_apply] at h'
  exact h'

/-- On the zero space the operator `Ψ·` named by a Schwartz–Bruhat function `Ψ` above `S` is
multiplication by `Ψ 0`. -/
@[simp]
theorem schrodingerOp_of_isEmpty [IsEmpty n]
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n) S)) (f : W.spaceOfData s) :
    W.schrodingerOp s hc Ψ f = Ψ.val 0 • f := by
  -- `Ψ` is a constant function, so it is `Ψ 0` times the indicator of the box, which is `1`.
  have h_box : (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ)) ∈
      LinearMap.range (W.schrodingerCombination S) :=
    W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBox S)
  have hΨ : Ψ = Ψ.val 0 • ⟨_, h_box⟩ := by
    ext x
    simp [Subsingleton.elim x 0]
  conv_lhs => rw [hΨ, map_smul, _root_.smul_apply, schrodingerOp_indicator, projOn_of_isEmpty]

/-- Naming ignores the vacuum projection: `Ψ·(P^S f) = Ψ·f`. -/
@[simp]
theorem schrodingerOp_projOn (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n) S)) (f : W.spaceOfData s) :
    W.schrodingerOp s hc Ψ (W.projOn s S f) = W.schrodingerOp s hc Ψ f := by
  obtain ⟨_, c, rfl⟩ := Ψ
  rw [schrodingerOp_schrodingerCombination, heisenbergCombination_projOn]

/-- **Heisenberg translates of named vectors.** Let `S` be disjoint from its conjugate and `Ψ`
Schwartz–Bruhat above `S`. Then `ϱ(finVec(e_{S ∪ conj S} y)) (Ψ·f) = (ρ(y) Ψ)·f`. -/
theorem dataHeisenbergRep_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (y : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      W.schrodingerOp s hc ⟨_, W.mem_range_schrodingerCombination hc
        (W.isSchwartzBruhatAbove_schrodingerAct hΨ y)⟩ f := by
  obtain ⟨c, rfl⟩ := W.mem_range_schrodingerCombination hc hΨ
  set e := indicatorOne (K := E) S
  -- `ρ(y)` and `ϱ(finVec(e_{S ∪ conj S} y))` move the coefficients of a combination alike.
  have key (c : (n → 𝔸ᶠ[E]) →₀ ℂ) : ∃ c', W.schrodingerCombination S c' =
      W.schrodingerAct e y (W.schrodingerCombination S c) ∧ ∀ f, W.heisenbergCombination s S c' f =
        W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
          (W.heisenbergCombination s S c f) := by
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add d d' hd hd' =>
      obtain ⟨c, h, h'⟩ := hd
      obtain ⟨c', g, g'⟩ := hd'
      exact ⟨c + c', by simp only [map_add, h, g], fun f ↦ by simp only [map_add,
        _root_.add_apply, h', g']⟩
    | single y' a =>
      refine ⟨Finsupp.single (y + y') (a * W.selfDualAddChar (algebraMap E _ 2⁻¹ *
        (star ((e + star e) • y') ⬝ᵥ ((e + star e) • y)))), ?_, fun f ↦ ?_⟩
      · rw [schrodingerCombination_single, schrodingerCombination_single, map_smul,
          W.schrodingerAct_schrodingerAct_apply (isIdempotentElem_indicatorOne S) hc, smul_smul]
      · rw [heisenbergCombination_single_apply, heisenbergCombination_single_apply, map_smul,
          W.dataHeisenbergRep_finVec_projectPlaces_apply hc, smul_smul]
  obtain ⟨c', hc', hf⟩ := key c
  rw [schrodingerOp_schrodingerCombination, ← hf, ← W.schrodingerOp_schrodingerCombination hc c']
  congr 2
  exact Subtype.ext hc'

/-- **The inner product of named vectors.** Let `S` be disjoint from its conjugate and `Ψ`, `Ψ'`
Schwartz–Bruhat above `S`. Then `⟨Ψ·f, Ψ'·f'⟩ = ⟨Ψ, Ψ'⟩_S · ⟨P^S f, P^S f'⟩`, for the local inner
product `⟨Ψ, Ψ'⟩_S` of `IsDedekindDomain.FiniteAdeleRing.localInner` with the Haar measure giving
`Ôⁿ` mass one. -/
theorem innerSL_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ Ψ' : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (hΨ' : IsSchwartzBruhatAbove S Ψ')
    (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f)
        (W.schrodingerOp s hc ⟨Ψ', W.mem_range_schrodingerCombination hc hΨ'⟩ f') =
      localInner S (finiteVectorMeasure (𝓞 E) E n) Ψ Ψ' *
        ReproducingModel.innerSL (W.projOn s S f) (W.projOn s S f') := by
  obtain ⟨c, rfl⟩ := W.mem_range_schrodingerCombination hc hΨ
  obtain ⟨c', rfl⟩ := W.mem_range_schrodingerCombination hc hΨ'
  rw [W.schrodingerOp_schrodingerCombination hc, W.schrodingerOp_schrodingerCombination hc,
    W.innerSL_heisenbergCombination hc]

/-- **The vacuum projection of a named vector.** Let `S` be disjoint from its conjugate and `Ψ`
Schwartz–Bruhat above `S`. Then `P^S(Ψ·f) = ⟨1_{B_S}, Ψ⟩_S · P^S f`. -/
theorem projOn_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (f : W.spaceOfData s) :
    W.projOn s S (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      localInner S (finiteVectorMeasure (𝓞 E) E n)
          ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) Ψ •
        W.projOn s S f := by
  have hB : IsSchwartzBruhatAbove S
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S
  set v := W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f with hv
  set c := localInner S (finiteVectorMeasure (𝓞 E) E n)
    ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) Ψ
  -- `v - c · P^S f` is orthogonal to the image of `P^S`, which is named by the box.
  have hpair (w : W.spaceOfData s) :
      ReproducingModel.innerSL (W.projOn s S w) (v - c • W.projOn s S f) = 0 := by
    have h := W.innerSL_schrodingerOp hc hB hΨ w f
    rw [W.schrodingerOp_indicator] at h
    rw [map_sub, map_smul, hv, h, smul_eq_mul, sub_self]
  have hx : W.projOn s S v - c • W.projOn s S f = W.projOn s S (v - c • W.projOn s S f) := by
    rw [map_sub, map_smul, W.projOn_projOn_apply]
  refine sub_eq_zero.1 (ReproducingModel.eq_zero_of_innerSL_self ?_)
  rw [hx, ← innerSL_projOn, W.projOn_projOn_apply, hpair]

/-- **Vacuum projections at other places commute with naming.** Let `S` be disjoint from its
conjugate, `Ψ` in the range of the coefficient map and `S'` a set of finite places with
`S' ∪ conj S'` disjoint from `S ∪ conj S`. Then `P^{S'}(Ψ·f) = Ψ·(P^{S'} f)`. -/
theorem projOn_schrodingerOp_of_disjoint
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {S' : Set (HeightOneSpectrum (𝓞 E))}
    (hS' : Disjoint (S' ∪ conjPlace ⁻¹' S') (S ∪ conjPlace ⁻¹' S))
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n) S)) (f : W.spaceOfData s) :
    W.projOn s S' (W.schrodingerOp s hc Ψ f) = W.schrodingerOp s hc Ψ (W.projOn s S' f) := by
  obtain ⟨_, c, rfl⟩ := Ψ
  simp only [schrodingerOp_schrodingerCombination, heisenbergCombination_apply, Finsupp.sum,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [W.projOn_dataHeisenbergRep_finVec (projectPlaces_projectPlaces_of_disjoint hS' y),
    ← projOn_union, ← projOn_union, Set.union_comm S' S]

/-! ### The finite part -/

/-- **Named vectors of the finite part.** Let `S` be disjoint from its conjugate and `Ψ` in the
range of the coefficient map (a Schwartz–Bruhat function above `S`). Then `Ψ·f ∈ 𝒮_f(V)` for every
`f ∈ 𝒮_f(V)`. -/
theorem schrodingerOp_mem_finitePart
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n) S)) {f : W.spaceOfData s}
    (hf : f ∈ W.finitePart s) : W.schrodingerOp s hc Ψ f ∈ W.finitePart s := by
  obtain ⟨_, c, rfl⟩ := Ψ
  rw [schrodingerOp_schrodingerCombination, heisenbergCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun y _ ↦ Submodule.smul_mem _ _ ?_
  rw [dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp]
  exact Submodule.smul_mem _ _
    (W.finHeisenbergOp_mem_finitePart s _ (W.projOn_mem_finitePart hf))

/-- **The real insertion commutes with naming**: `v ⊗ (Ψ·f) = Ψ·(v ⊗ f)` for `S` disjoint from its
conjugate, `Ψ` in the range of the coefficient map, `v` a Fock vector and `f ∈ 𝒮(V)`. -/
theorem realIntegrated_schrodingerOp [DecidableEq (InfinitePlace E)]
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n) S))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.realIntegrated s v (W.schrodingerOp s hc Ψ f) =
      W.schrodingerOp s hc Ψ (W.realIntegrated s v f) := by
  -- `Ψ·` is a combination of finite Heisenberg operators after `P^S`, and the real insertion
  -- commutes with both.
  obtain ⟨_, c, rfl⟩ := Ψ
  simp only [schrodingerOp_schrodingerCombination, heisenbergCombination_apply, Finsupp.sum,
    map_sum, map_smul, ← projOn_realIntegrated,
    dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, realIntegrated_finHeisenbergOp]

/-! ### Names over disjoint sets of places -/

/-- **The phase of a product of translates, coordinatewise.** Let `a`, `b` be orthogonal
idempotents of a commutative `*`-ring that are also orthogonal to `star a` and `star b`, and let
`w = (a + star a) z + (b + star b) y`. Then
`h a (z* (2x + z)) + h b (y* (2x + y)) = h (a + b) (w* (2x + w))`: the idempotent `a + b` sees
`a + star a` as `a` and `b + star b` as `b`, while `a` sees only the part `z` of `w` and `b` only
the part `y`. -/
private theorem mul_star_mul_add_mul_star_mul_eq {A : Type*} [CommRing A] [StarRing A]
    {a b : A} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) (hab : a * b = 0)
    (haa : a * star a = 0) (hbb : b * star b = 0) (hab' : a * star b = 0) (h x z y : A) {w : A}
    (hw : w = (a + star a) * z + (b + star b) * y) :
    h * a * (star z * (x + x + z)) + h * b * (star y * (x + x + y)) =
      h * (a + b) * (star w * (x + x + w)) := by
  have hba' : b * star a = 0 := by simpa [mul_comm] using congrArg star hab'
  have hstar : star w = (a + star a) * star z + (b + star b) * star y := by
    subst hw
    simp only [star_add, star_mul', star_star]
    ring
  have hA : (a + b) * (a + star a) = a := by linear_combination ha.eq + haa + hab + hba'
  have hB : (a + b) * (b + star b) = b := by linear_combination hb.eq + hbb + hab + hab'
  have hwa : a * w = a * z := by
    rw [hw]
    linear_combination z * (ha.eq + haa) + y * (hab + hab')
  have hwb : b * w = b * y := by
    rw [hw]
    linear_combination y * (hb.eq + hbb) + z * (hab + hba')
  rw [hstar]
  linear_combination (-h) * ((x + x + w) * (star z * hA + star y * hB) + star z * hwa +
    star y * hwb)

omit [DecidableEq n] in
/-- **Products of translates of boxes.** Let `S`, `T` be disjoint sets of finite places with
`S ∪ T` disjoint from its conjugate. Then the product of `ρ_S(z) 1_{B_S}` and `ρ_T(y) 1_{B_T}` is
the translate `ρ_{S ∪ T}(e_{S ∪ conj S} z + e_{T ∪ conj T} y) 1_{B_{S ∪ T}}`. -/
theorem schrodingerAct_indicator_mul_schrodingerAct_indicator {T : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) (S ∪ T) * star (indicatorOne (K := E) (S ∪ T)) = 0)
    (hST : Disjoint S T) (z y : n → 𝔸ᶠ[E]) :
    W.schrodingerAct (indicatorOne S) z
        ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) *
      W.schrodingerAct (indicatorOne T) y
        ((integralBox (K := E) (ι := n) T : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) =
      W.schrodingerAct (indicatorOne (S ∪ T))
        (projectPlaces (S ∪ conjPlace ⁻¹' S) z + projectPlaces (T ∪ conjPlace ⁻¹' T) y)
        ((integralBox (K := E) (ι := n) (S ∪ T) : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) := by
  have hS := indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_left
  have hT := indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_right
  have hAB := disjoint_union_preimage_conjPlace hc hST
  set w := projectPlaces (S ∪ conjPlace ⁻¹' S) z + projectPlaces (T ∪ conjPlace ⁻¹' T) y with hw
  funext x
  -- The phases: `e_{S ∪ T} = e_S + e_T`, and the four idempotents `e_S`, `conj e_S`, `e_T`,
  -- `conj e_T` are pairwise orthogonal.
  have hphase : algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ * indicatorOne S *
        (star z ⬝ᵥ (2 • x + z)) +
      algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ * indicatorOne T * (star y ⬝ᵥ (2 • x + y)) =
      algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ * indicatorOne (S ∪ T) *
        (star w ⬝ᵥ (2 • x + w)) := by
    have hST₀ := indicatorOne_mul_indicatorOne_of_disjoint (K := E) hST
    have hSTc : indicatorOne (K := E) S * star (indicatorOne T) = 0 := by
      rw [star_indicatorOne, indicatorOne_mul_indicatorOne_of_disjoint
        (hAB.mono Set.subset_union_left Set.subset_union_right)]
    rw [hw, projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hS,
      projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hT,
      indicatorOne_union_of_disjoint hST]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, two_nsmul, Pi.add_apply,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_star_mul_add_mul_star_mul_eq
      (isIdempotentElem_indicatorOne S) (isIdempotentElem_indicatorOne T) hST₀ hS hT hSTc _ _ _ _
      rfl
  -- The boxes: at the places of `S` the translate is by `z`, at those of `T` by `y`.
  have hmem : x + w ∈ integralBox (S ∪ T) ↔ x + z ∈ integralBox S ∧ x + y ∈ integralBox T := by
    simp only [mem_integralBox_iff_forall_mem, Set.mem_union, or_imp, forall_and]
    refine and_congr (forall_congr' fun i ↦ forall₂_congr fun v hv ↦ ?_)
      (forall_congr' fun i ↦ forall₂_congr fun v hv ↦ ?_)
    · have hvB := Set.disjoint_left.1 hAB (Or.inl hv)
      rw [Set.mem_union, Set.mem_preimage, not_or] at hvB
      simp [w, hv, hvB.1, hvB.2]
    · have hvA := Set.disjoint_left.1 hAB.symm (Or.inl hv)
      rw [Set.mem_union, Set.mem_preimage, not_or] at hvA
      simp [w, hv, hvA.1, hvA.2]
  rw [Pi.mul_apply, schrodingerAct_apply, schrodingerAct_apply, schrodingerAct_apply,
    mul_mul_mul_comm, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, hphase]
  congr 1
  by_cases h₁ : x + z ∈ integralBox S <;> by_cases h₂ : x + y ∈ integralBox T <;>
    simp [hmem, h₁, h₂]

/-- **Composing named translates over disjoint sets of places.** Let `S`, `T` be disjoint sets of
finite places with `S ∪ T` disjoint from its conjugate. Then
`ϱ(finVec(e_{S ∪ conj S} z)) P^S ϱ(finVec(e_{T ∪ conj T} y)) P^T f` is
`ϱ(finVec(e_{S ∪ conj S} z + e_{T ∪ conj T} y)) P^{S ∪ T} f`. -/
theorem dataHeisenbergRep_projOn_dataHeisenbergRep_projOn {T : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) (S ∪ T) * star (indicatorOne (K := E) (S ∪ T)) = 0)
    (hST : Disjoint S T) (z y : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) z))
        (W.projOn s S (W.dataHeisenbergRep s (W.finVec (projectPlaces (T ∪ conjPlace ⁻¹' T) y))
          (W.projOn s T f))) =
      W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) z +
        projectPlaces (T ∪ conjPlace ⁻¹' T) y)) (W.projOn s (S ∪ T) f) := by
  have hAB := disjoint_union_preimage_conjPlace hc hST
  -- The translate by the part of `y` vanishes above `S ∪ conj S`, so it commutes with `P^S`, and
  -- the two translates commute exactly.
  rw [W.projOn_dataHeisenbergRep_finVec (projectPlaces_projectPlaces_of_disjoint hAB y),
    ← projOn_union, HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_finVec_finVec,
    finiteDatum_apply, ← finVec_add, ← star_dotProduct_projectPlaces,
    projectPlaces_projectPlaces_of_disjoint hAB.symm]
  simp

/-- **Names over disjoint sets of places.** Let `S`, `T` be disjoint sets of finite places with
`S ∪ T` disjoint from its conjugate, `Ψ` Schwartz–Bruhat above `S` and `Ψ'` Schwartz–Bruhat above
`T`. Then the product `ΨΨ'`, which is Schwartz–Bruhat above `S ∪ T`, names the composite of the
operators named by `Ψ` and `Ψ'`: `(ΨΨ')·f = Ψ·(Ψ'·f)`. -/
theorem schrodingerOp_mul {T : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) (S ∪ T) * star (indicatorOne (K := E) (S ∪ T)) = 0)
    (hST : Disjoint S T) {Ψ Ψ' : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ)
    (hΨ' : IsSchwartzBruhatAbove T Ψ') (f : W.spaceOfData s) :
    W.schrodingerOp s hc ⟨Ψ * Ψ', W.mem_range_schrodingerCombination hc (hΨ.mul hΨ')⟩ f =
      W.schrodingerOp s (indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_left)
        ⟨Ψ, W.mem_range_schrodingerCombination
          (indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_left) hΨ⟩
        (W.schrodingerOp s (indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_right)
          ⟨Ψ', W.mem_range_schrodingerCombination
            (indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_right) hΨ'⟩ f) := by
  classical
  have hS := indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_left
  have hT := indicatorOne_mul_star_eq_zero_of_subset hc Set.subset_union_right
  obtain ⟨c, rfl⟩ := W.mem_range_schrodingerCombination hS hΨ
  obtain ⟨c', rfl⟩ := W.mem_range_schrodingerCombination hT hΨ'
  -- The product is the combination above `S ∪ T` of the translates by
  -- `w(z, y) = e_{S ∪ conj S} z + e_{T ∪ conj T} y`, with coefficients `c_z c'_y`.
  let w (z y : n → 𝔸ᶠ[E]) : n → 𝔸ᶠ[E] :=
    projectPlaces (S ∪ conjPlace ⁻¹' S) z + projectPlaces (T ∪ conjPlace ⁻¹' T) y
  let d : (n → 𝔸ᶠ[E]) →₀ ℂ := c.sum fun z a ↦ c'.sum fun y b ↦ Finsupp.single (w z y) (a * b)
  have hprod : W.schrodingerCombination S c * W.schrodingerCombination T c' =
      W.schrodingerCombination (S ∪ T) d := by
    simp only [d, map_finsuppSum, schrodingerCombination_single]
    funext x
    simp only [schrodingerCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.mul_apply, Finset.sum_mul_sum, OpenAddSubgroup.coe_toAddSubgroup]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← congrFun (W.schrodingerAct_indicator_mul_schrodingerAct_indicator hc hST z y) x,
      Pi.mul_apply]
    ring
  -- `e_{S ∪ T ∪ conj (S ∪ T)}` fixes `w(z, y)`.
  have hw (z y : n → 𝔸ᶠ[E]) :
      projectPlaces (S ∪ T ∪ conjPlace ⁻¹' (S ∪ T)) (w z y) = w z y := by
    simp only [w, projectPlaces_add]
    rw [projectPlaces_projectPlaces_of_subset (Set.union_subset_union Set.subset_union_left
        (Set.preimage_mono Set.subset_union_left)),
      projectPlaces_projectPlaces_of_subset (Set.union_subset_union Set.subset_union_right
        (Set.preimage_mono Set.subset_union_right))]
  -- The product, as an element of the range, is the named combination `d`.
  have hprod' : (⟨_, W.mem_range_schrodingerCombination hc
      ((W.isSchwartzBruhatAbove_schrodingerCombination S c).mul
        (W.isSchwartzBruhatAbove_schrodingerCombination T c'))⟩ :
        LinearMap.range (W.schrodingerCombination (n := n) (S ∪ T))) =
      ⟨_, LinearMap.mem_range_self _ d⟩ := Subtype.ext hprod
  rw [hprod', schrodingerOp_schrodingerCombination, schrodingerOp_schrodingerCombination,
    schrodingerOp_schrodingerCombination]
  simp only [d, Finsupp.sum, map_sum, _root_.sum_apply,
    heisenbergCombination_single_apply, hw]
  simp only [heisenbergCombination_apply, Finsupp.sum, map_sum, map_smul, Finset.smul_sum,
    smul_smul, W.dataHeisenbergRep_projOn_dataHeisenbergRep_projOn hc hST]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm])

end TauCeti.WeilData
