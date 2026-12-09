/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SchrodingerModel.LocalInner
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.VacuumProjection
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces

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
  local inner product of the functions they name times `⟨P^S f, P^S f'⟩`.
* `TauCeti.WeilData.schrodingerOp_schrodingerCombination`: `Ψ·` does not depend on the
  representation of `Ψ` as a combination of translates of the box, and
  `TauCeti.WeilData.eq_schrodingerOp_iff`: this law determines the operator.
* `TauCeti.WeilData.schrodingerOp_indicator`: the box names `P^S`, and
  `TauCeti.WeilData.schrodingerOp_schrodingerAct_indicator`: its translate `ρ(y) 1_{B_S}` names
  `ϱ(finVec(e_{S ∪ conj S} y)) P^S`.
* `TauCeti.WeilData.dataHeisenbergRep_schrodingerOp`:
  `ϱ(finVec(e_{S ∪ conj S} y)) (Ψ·f) = (ρ(y) Ψ)·f`.
* `TauCeti.WeilData.innerSL_schrodingerOp`: `⟨Ψ·f, Ψ'·f'⟩ = ⟨Ψ, Ψ'⟩_S · ⟨P^S f, P^S f'⟩`.

## Attribution

Ported from `New.Space.heisenbergCombination`, `New.Space.schrodingerOp`,
`New.Space.dataInner_heisenbergCombination`, `New.Space.schrodingerOp_schrodingerCombination`,
`New.Space.schrodingerOp_schrodingerAct_boxIndicator`, `New.Space.schrodingerOp_boxIndicator`,
`New.Space.rho_schrodingerOp` and `New.Space.dataInner_schrodingerOp` in
`src/Lib/Weil/MixedModel/NamedData.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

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
  have hP (v : W.spaceOfData s) : W.projOn s S (W.projOn s S v) = W.projOn s S v := by
    rw [← mul_apply_eq_comp, W.isIdempotentElem_projOn.eq]
  -- Move `P^S` across, where it keeps the translate exactly when `e_T z` is integral.
  rw [W.localInner_indicator_schrodingerAct_indicator hc z,
    dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, map_smul, ← hP f,
    innerSL_projOn, hP f, W.projOn_finHeisenbergOp_of_projOn_eq (hP f'),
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
    have h := LinearMap.congr_fun (W.schrodingerAct_mul_schrodingerAct
      (isIdempotentElem_indicatorOne S) hc y z) B
    rw [mul_apply_eq_comp, LinearMap.smul_apply] at h
    rw [h, ← Circle.smul_def, ← Circle.smul_def, inv_smul_smul]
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
theorem schrodingerOp_schrodingerAct_indicator
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (y : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.schrodingerOp s hc ⟨_, W.mem_range_schrodingerCombination hc
        (W.isSchwartzBruhatAbove_schrodingerAct (isSchwartzBruhatAbove_integralBox S) y)⟩ f =
      W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.projOn s S f) := by
  have h := W.schrodingerOp_schrodingerCombination (s := s) hc (Finsupp.single y 1)
  simp only [schrodingerCombination_single, one_smul] at h
  rw [h, heisenbergCombination_single_apply, one_smul]

/-- Let `S` be disjoint from its conjugate. The box indicator `1_{B_S}` names the vacuum
projection `P^S`. -/
theorem schrodingerOp_indicator
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    W.schrodingerOp s hc ⟨_, W.mem_range_schrodingerCombination (n := n) hc
        (isSchwartzBruhatAbove_integralBox S)⟩ =
      W.projOn s S := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h := W.schrodingerOp_schrodingerAct_indicator (s := s) hc 0 f
  simp only [schrodingerAct_zero, one_apply_eq_self, projectPlaces_zero, finVec_zero,
    HeisenbergDatum.Representation.zero_apply] at h
  exact h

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
  set B := ((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
    fun _ ↦ (1 : ℂ)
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
      have hρ := LinearMap.congr_fun (W.schrodingerAct_mul_schrodingerAct
        (isIdempotentElem_indicatorOne S) hc y y') B
      rw [mul_apply_eq_comp, LinearMap.smul_apply] at hρ
      refine ⟨Finsupp.single (y + y') (a * W.selfDualAddChar (algebraMap E _ 2⁻¹ *
        (star ((e + star e) • y') ⬝ᵥ ((e + star e) • y)))), ?_, fun f ↦ ?_⟩
      · rw [schrodingerCombination_single, schrodingerCombination_single, map_smul, hρ, smul_smul]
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

end TauCeti.WeilData
