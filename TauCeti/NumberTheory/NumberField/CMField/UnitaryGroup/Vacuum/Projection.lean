/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place.PiIntegralAdeles

/-!
# Vacuum projections on the space of data

Let `E` be a CM field with Weil data `W`, let `s` be signs on a finite set `n`, and let `𝒮(V)` be
the space of data `W.spaceOfData s`, with its Heisenberg operators `ϱ`, its vacuum `vac`, its
inner product `⟨·, ·⟩` and its finite Heisenberg operators `ϱ_f(z) = semi(z) · ϱ(finVec z)`,
`z ∈ 𝔸_fⁿ`. Write `Ô` for the integral finite adeles, `λ` for the Haar measure on `𝔸_fⁿ` giving
`Ôⁿ` mass one, and `ψ₀` for the self-dual character of `𝔸_f`.

For a set `S` of finite places of `E`, let `e_{S ∪ conj S} y` be the vector equal to `y` at the
places of `S ∪ conj S` and to `0` elsewhere (`projectPlaces`). The **vacuum projection** above `S`
is the mean

`P^S f = ∫_{Ôⁿ} ϱ_f(e_{S ∪ conj S} y) f dλ(y)`.

On `Ôⁿ` the operators `ϱ_f` form a representation of the compact group `Ôⁿ`
(`TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp_of_mem`), by unitary operators, so their mean
`P^S` is a bounded self-adjoint idempotent. As a function on `𝔸ⁿ`, `P^S f` is `f` times the
indicator of the vectors `x` whose finite coordinate `α⁻¹ x_f` is integral at every place of
`S ∪ conj S`.

## Main definitions

* `TauCeti.WeilData.projOn`: the vacuum projection `P^S`.

## Main results

* `TauCeti.WeilData.innerSL_projOn`: `P^S` is self-adjoint.
* `TauCeti.WeilData.projOn_apply_apply`: `(P^S f)(x) = f(x)` if `α⁻¹ x_f` is integral at every
  place of `S ∪ conj S`, and `0` otherwise.
* `TauCeti.WeilData.isIdempotentElem_projOn`, `TauCeti.WeilData.projOn_projOn_apply`,
  `TauCeti.WeilData.projOn_union`, `TauCeti.WeilData.projOn_empty`: `P^S` is idempotent,
  `P^S (P^S f) = P^S f`, `P^{S ∪ S'} = P^S P^{S'}`, and `P^∅ = 1`.
* `TauCeti.WeilData.projOn_finHeisenbergOp_of_projOn_eq`: if `P^S f = f`, then `P^S ϱ_f(z) f` is
  `ϱ_f(z) f` when `z` is integral at every place of `S ∪ conj S`, and `0` otherwise.
* `TauCeti.WeilData.innerSL_dataVacuum_smul_dataVacuum`: `⟨vac, f⟩ · vac = pr_∞ (P^{all} f)`,
  for the real projection `pr_∞` and the set `all` of all finite places.
* `TauCeti.WeilData.setIntegral_selfDualAddChar_mul_ite_add_mem_integralBox`: the partial
  Fourier transform `∫ ψ₀(e_S z* b) 1_{B_S}(b + c) db = ψ₀(−e_S z* c) 1_{B_{conj S}}(z)` of a
  translated box, over the `b` integral outside `S`.
* `TauCeti.WeilData.projOn_mem_finitePart`: the finite part `𝒮_f(V)` is stable under `P^S`.
* `TauCeti.WeilData.projOn_dataHeisenbergRep_finVec`,
  `TauCeti.WeilData.projOn_finHeisenbergOp_of_projectPlaces_eq_zero`: `P^S` commutes with
  `ϱ(finVec v)` and with `ϱ_f(v)` for `v` zero above `S ∪ conj S`.
* `TauCeti.WeilData.projOn_dataHeisenbergRep_of_projectPlaces_eq_zero`: `P^S` commutes with `ϱ(y)`
  for every adelic vector `y` whose finite part is zero above `S ∪ conj S`.
* `TauCeti.WeilData.projOn_congr`: `P^S` depends only on `S ∪ conj S`.
* `TauCeti.WeilData.projOn_realIntegrated`, `TauCeti.WeilData.projReal_projOn`: `P^S` commutes
  with the real insertion `v ⊗ ·` and with the real projection `pr_∞`.
* `TauCeti.WeilData.map_eq_zero_of_map_realIntegrated_polyVector_eq_zero`: a bounded linear map
  vanishing on the vectors `v_P ⊗ ϱ_f(y) vac`, for polynomial vectors `v_P` and `y` zero above
  `S ∪ conj S`, vanishes on the image of `P^S`.

## Attribution

The projections and their laws are ported from `New.Space.projOn` in
`src/Lib/Weil/Construction/AdelicRepresentation.lean` and from `New.Space.dataInner_projOn`,
`New.Space.projOn_val`, `New.Space.projOn_projOn`, `New.Space.projOn_union`,
`New.Space.dataInner_vacElem_smul_vacElem`, `New.Space.map_eq_zero_of_map_integrated_eq_zero`,
`New.Space.projOn_mem_finitePart`, `New.Space.projOn_integrated` and their neighbours
in `src/Lib/Weil/Construction/VacuumProjections.lean`, and `New.fourier_boxIndicator` in
`src/Lib/Weil/MixedModel/NamedData.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the elements of the space of data are
read as functions through the theta functional; here they are functions on `𝔸ⁿ`, and the value
formula is a statement about those functions.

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
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

/-! ### The vacuum projection above a set of places -/

/-- The finite Heisenberg translates `y ↦ ϱ_f(e_T y) f` are integrable on `Ôⁿ`. -/
theorem integrableOn_finHeisenbergOp_projectPlaces (T : Set (HeightOneSpectrum (𝓞 E)))
    (f : W.spaceOfData s) :
    IntegrableOn (fun y ↦ W.finHeisenbergOp s (projectPlaces T y) f)
      (piIntegralAdeles (𝓞 E) E n) (finiteVectorMeasure (𝓞 E) E n) :=
  Measure.integrableOn_of_bounded (M := ‖f‖)
    ((finiteVectorMeasure_piIntegralAdeles _ _ _).trans_ne ENNReal.one_ne_top)
    ((W.continuous_finHeisenbergOp_apply s f).comp
      (continuous_projectPlaces T)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ (W.norm_finHeisenbergOp_apply s _ f).le)

/-- The **vacuum projection** `P^S` above a set `S` of finite places: the mean
`P^S f = ∫_{Ôⁿ} ϱ_f(e_{S ∪ conj S} y) f dλ(y)` of the finite Heisenberg operators at the parts above
`S ∪ conj S` of the integral vectors. -/
def projOn (S : Set (HeightOneSpectrum (𝓞 E))) : W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  LinearMap.mkContinuous
    { toFun f := ∫ y in (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])),
        W.finHeisenbergOp s (projectPlaces (S ∪ conjPlace ⁻¹' S) y) f
          ∂finiteVectorMeasure (𝓞 E) E n
      map_add' f f' := by
        simp only [map_add]
        exact integral_add (W.integrableOn_finHeisenbergOp_projectPlaces s _ f)
          (W.integrableOn_finHeisenbergOp_projectPlaces s _ f')
      map_smul' c f := by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
    1 fun f ↦ by
      refine (norm_setIntegral_le_of_norm_le_const (C := ‖f‖)
        ((finiteVectorMeasure_piIntegralAdeles _ _ _).trans_lt ENNReal.one_lt_top) fun y _ ↦
          (W.norm_finHeisenbergOp_apply s _ f).le).trans_eq ?_
      rw [measureReal_piIntegralAdeles, mul_one, one_mul]

variable {s} {S : Set (HeightOneSpectrum (𝓞 E))}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The vacuum projection is the mean of the finite Heisenberg operators above `S ∪ conj S`. -/
theorem projOn_apply (f : W.spaceOfData s) :
    W.projOn s S f = ∫ y in (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])),
      W.finHeisenbergOp s (projectPlaces (S ∪ conjPlace ⁻¹' S) y) f
        ∂finiteVectorMeasure (𝓞 E) E n :=
  LinearMap.mkContinuous_apply ..

/-- A bounded linear map passes inside the mean defining the vacuum projection. -/
theorem map_projOn [CompleteSpace Y] (L : W.spaceOfData s →L[ℂ] Y) (f : W.spaceOfData s) :
    L (W.projOn s S f) = ∫ y in (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])),
      L (W.finHeisenbergOp s (projectPlaces (S ∪ conjPlace ⁻¹' S) y) f)
        ∂finiteVectorMeasure (𝓞 E) E n := by
  rw [projOn_apply, L.integral_comp_comm (W.integrableOn_finHeisenbergOp_projectPlaces s _ f)]

/-- If a bounded linear map `L` takes a constant value `c` on the vectors `ϱ_f(e_{S ∪ conj S} y) f`,
`y ∈ Ôⁿ`, then `L (P^S f) = c`. -/
theorem map_projOn_eq_const (L : W.spaceOfData s →L[ℂ] Y) {f : W.spaceOfData s} {c : Y}
    (hc : ∀ y ∈ piIntegralAdeles (𝓞 E) E n,
      L (W.finHeisenbergOp s (projectPlaces (S ∪ conjPlace ⁻¹' S) y) f) = c) :
    L (W.projOn s S f) = c := by
  -- pass to the completion of `Y`, where the mean of the constant `c` is `c`
  have h : (UniformSpace.Completion.toComplL.comp L) (W.projOn s S f) =
      (c : UniformSpace.Completion Y) := by
    rw [W.map_projOn]
    exact setIntegral_piIntegralAdeles_of_forall_eq fun y hy ↦ by
      simp only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL, hc y hy]
  simpa using h

/-- The image of `P^S` is fixed by the finite Heisenberg operators of the integral vectors above
`S ∪ conj S`. -/
theorem finHeisenbergOp_projOn {y : n → 𝔸ᶠ[E]} (hy : y ∈ piIntegralAdeles (𝓞 E) E n)
    (f : W.spaceOfData s) :
    W.finHeisenbergOp s (projectPlaces (S ∪ conjPlace ⁻¹' S) y) (W.projOn s S f) =
      W.projOn s S f := by
  set T := S ∪ conjPlace ⁻¹' S
  rw [W.map_projOn, projOn_apply]
  calc ∫ x in (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])),
          W.finHeisenbergOp s (projectPlaces T y)
            (W.finHeisenbergOp s (projectPlaces T x) f) ∂finiteVectorMeasure (𝓞 E) E n
      = ∫ x in (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])),
          W.finHeisenbergOp s (projectPlaces T (y + x)) f ∂finiteVectorMeasure (𝓞 E) E n :=
        setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun x hx ↦ by
          rw [W.finHeisenbergOp_finHeisenbergOp_of_mem s (projectPlaces_mem_piIntegralAdeles T hy)
            (projectPlaces_mem_piIntegralAdeles T hx), projectPlaces_add]
    _ = _ := setIntegral_add_left_eq_self_of_mem
          (fun x ↦ W.finHeisenbergOp s (projectPlaces T x) f) hy

/-- **The vacuum projection is self-adjoint**: `⟨P^S f, f'⟩ = ⟨f, P^S f'⟩`. -/
theorem innerSL_projOn (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL (W.projOn s S f) f' =
      ReproducingModel.innerSL f (W.projOn s S f') := by
  -- `⟨P^S u, P^S u'⟩ = ⟨P^S u, u'⟩`, since `P^S u` is fixed by the unitary operators averaged.
  have h (u u' : W.spaceOfData s) :
      ReproducingModel.innerSL (W.projOn s S u) (W.projOn s S u') =
        ReproducingModel.innerSL (W.projOn s S u) u' :=
    W.map_projOn_eq_const (ReproducingModel.innerSL (W.projOn s S u)) fun y hy ↦ by
      rw [← W.innerSL_finHeisenbergOp s (projectPlaces (S ∪ conjPlace ⁻¹' S) y) _ u',
        W.finHeisenbergOp_projOn hy]
  rw [← h, ← ReproducingModel.conj_innerSL, h, ReproducingModel.conj_innerSL]

/-- The vacuum projection fixes the vacuum. -/
@[simp]
theorem projOn_dataVacuum : W.projOn s S (W.dataVacuum s) = W.dataVacuum s :=
  W.map_projOn_eq_const (.id ℂ _) fun _ hy ↦
    W.finHeisenbergOp_dataVacuum s (projectPlaces_mem_piIntegralAdeles _ hy)

/-- On the zero space the vacuum projections are the identity. -/
@[simp]
theorem projOn_of_isEmpty [IsEmpty n] (f : W.spaceOfData s) : W.projOn s S f = f := by
  rw [ReproducingModel.eq_apply_zero_smul_vacuum f, map_smul, ← dataVacuum_eq, projOn_dataVacuum]

/-- The vacuum projection commutes with the Heisenberg operators of the real vectors. -/
theorem projOn_dataHeisenbergRep_realVec (y : InfinitePlace E × n → ℂ) (f : W.spaceOfData s) :
    W.projOn s S (W.dataHeisenbergRep s (W.realVec y) f) =
      W.dataHeisenbergRep s (W.realVec y) (W.projOn s S f) := by
  rw [W.map_projOn (W.dataHeisenbergRep s (W.realVec y)), projOn_apply]
  refine setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun x _ ↦ ?_
  simp only [finHeisenbergOp_apply, map_smul, W.dataHeisenbergRep_realVec_finVec_comm]

/-- The vacuum projection `P^S` commutes with the Heisenberg operator of a finite vector `v` that
vanishes at every place of `S ∪ conj S`. -/
theorem projOn_dataHeisenbergRep_finVec {v : n → 𝔸ᶠ[E]}
    (hv : projectPlaces (S ∪ conjPlace ⁻¹' S) v = 0) (f : W.spaceOfData s) :
    W.projOn s S (W.dataHeisenbergRep s (W.finVec v) f) =
      W.dataHeisenbergRep s (W.finVec v) (W.projOn s S f) := by
  rw [W.map_projOn (W.dataHeisenbergRep s (W.finVec v)), projOn_apply]
  refine setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun x _ ↦ ?_
  -- `ϱ_f(v)` commutes with `ϱ_f(e_{S ∪ conj S} x)`, up to `ψ₀((e_{S ∪ conj S} v)* x) = 1`.
  rw [dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp,
    dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, map_smul,
    finHeisenbergOp_finHeisenbergOp_eq_smul_swap, star_dotProduct_projectPlaces, hv]
  simp

/-- The vacuum projection `P^S` commutes with the finite Heisenberg operator of a vector `y` that
vanishes at every place of `S ∪ conj S`. -/
theorem projOn_finHeisenbergOp_of_projectPlaces_eq_zero {y : n → 𝔸ᶠ[E]}
    (hy : projectPlaces (S ∪ conjPlace ⁻¹' S) y = 0) (f : W.spaceOfData s) :
    W.projOn s S (W.finHeisenbergOp s y f) = W.finHeisenbergOp s y (W.projOn s S f) := by
  rw [finHeisenbergOp_apply, finHeisenbergOp_apply, map_smul,
    W.projOn_dataHeisenbergRep_finVec hy]

/-- The vacuum projection `P^S` commutes with the Heisenberg operator of an adelic vector `y` that
vanishes at every finite place of `S ∪ conj S`. -/
theorem projOn_dataHeisenbergRep_of_projectPlaces_eq_zero
    {y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])}
    (hy : projectPlaces (S ∪ conjPlace ⁻¹' S) y.2 = 0) (f : W.spaceOfData s) :
    W.projOn s S (W.dataHeisenbergRep s y f) = W.dataHeisenbergRep s y (W.projOn s S f) := by
  obtain ⟨⟨a, z⟩, rfl⟩ := W.coordEquiv.surjective y
  have hz : projectPlaces (S ∪ conjPlace ⁻¹' S) z = 0 := by
    rw [← W.inv_smul_coordEquiv_snd a z, projectPlaces_smul, hy, smul_zero]
  rw [W.dataHeisenbergRep_coordEquiv, W.dataHeisenbergRep_coordEquiv, map_smul,
    projOn_dataHeisenbergRep_realVec, W.projOn_finHeisenbergOp_of_projectPlaces_eq_zero hz]

omit [DecidableEq n] in
open scoped Classical in
/-- **The mean of a character of `Ôⁿ`**: the mean over `Ôⁿ` of `x ↦ ψ₀(z* e_{S ∪ conj S} x)` is `1`
if `z` is integral at every place of `S ∪ conj S`, and `0` otherwise. -/
theorem setIntegral_selfDualAddChar_star_dotProduct_projectPlaces
    (z : n → 𝔸ᶠ[E]) :
    ∫ x in (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])),
        (W.selfDualAddChar (star z ⬝ᵥ projectPlaces (S ∪ conjPlace ⁻¹' S) x) : ℂ)
          ∂finiteVectorMeasure (𝓞 E) E n =
      if z ∈ integralBox (S ∪ conjPlace ⁻¹' S) then 1 else 0 := by
  set T := S ∪ conjPlace ⁻¹' S
  -- the character `x ↦ ψ₀((e_T z)* x)` of `𝔸_fⁿ`
  let χ : AddChar (n → 𝔸ᶠ[E]) Circle := W.selfDualAddChar.compAddMonoidHom
    { toFun x := star (projectPlaces T z) ⬝ᵥ x
      map_zero' := dotProduct_zero _
      map_add' := dotProduct_add _ }
  have hχ' (x : n → 𝔸ᶠ[E]) : χ x = W.selfDualAddChar (star (projectPlaces T z) ⬝ᵥ x) := by
    simp [χ]
  have hχ (x : n → 𝔸ᶠ[E]) :
      W.selfDualAddChar (star z ⬝ᵥ projectPlaces T x) = χ x := by
    rw [star_dotProduct_projectPlaces, hχ']
  simp_rw [hχ]
  rw [mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles,
    ← W.forall_selfDualAddChar_star_dotProduct_eq_one_iff]
  simp_rw [← hχ']
  split_ifs with h
  · exact setIntegral_piIntegralAdeles_of_forall_eq fun x hx ↦ by
      rw [h x hx, Circle.coe_one]
  · push Not at h
    obtain ⟨v, hv, hχv⟩ := h
    simpa using χ.setIntegral_vadd_addSubgroup_eq_zero (finiteVectorMeasure (𝓞 E) E n)
      (piIntegralAdeles (𝓞 E) E n) 0 hv hχv

omit [DecidableEq n] in
open scoped Classical in
/-- **The partial Fourier transform of a translated box.** For `z, c ∈ 𝔸_fⁿ`,
`∫ ψ₀(e_S z* b) 1_{B_S}(b + c) db = ψ₀(−e_S z* c) 1_{B_{conj S}}(z)`, the integral running over
the `b` integral at every place outside `S`, for the Haar measure giving `Ôⁿ` mass one. -/
theorem setIntegral_selfDualAddChar_mul_ite_add_mem_integralBox (z c : n → 𝔸ᶠ[E]) :
    ∫ b in (integralBox (K := E) (ι := n) Sᶜ : Set (n → 𝔸ᶠ[E])),
        (W.selfDualAddChar (indicatorOne S * (star z ⬝ᵥ b)) : ℂ) *
          (if b + c ∈ integralBox (K := E) S then 1 else 0) ∂finiteVectorMeasure (𝓞 E) E n =
      W.selfDualAddChar (-(indicatorOne S * (star z ⬝ᵥ c))) *
        (if z ∈ integralBox (K := E) (conjPlace ⁻¹' S) then 1 else 0) := by
  set e : 𝔸ᶠ[E] := indicatorOne S
  have he : e * e = e := isIdempotentElem_indicatorOne S
  -- Translating `b` by `-e_S c` moves the box to `B_S` and splits off the phase `ψ₀(-e_S z* c)`.
  have h_shift : -projectPlaces S c ∈ integralBox (K := E) (ι := n) Sᶜ :=
    neg_mem (projectPlaces_mem_integralBox_compl S c)
  have h_off := sub_projectPlaces_mem_integralBox (K := E) S c
  rw [← setIntegral_add_left_eq_self_of_mem _ h_shift]
  have h_term (b : n → 𝔸ᶠ[E]) :
      (W.selfDualAddChar (e * (star z ⬝ᵥ (-projectPlaces S c + b))) : ℂ) *
          (if -projectPlaces S c + b + c ∈ integralBox (K := E) S then 1 else 0) =
        W.selfDualAddChar (-(e * (star z ⬝ᵥ c))) *
          (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator
            (fun b ↦ (W.selfDualAddChar (e * (star z ⬝ᵥ b)) : ℂ)) b := by
    have h_mem : -projectPlaces S c + b + c ∈ integralBox (K := E) S ↔
        b ∈ integralBox (K := E) S := by
      rw [neg_add_eq_sub, sub_add_eq_add_sub, add_sub_assoc, add_mem_cancel_right h_off]
    have h_phase : e * (star z ⬝ᵥ (-projectPlaces S c + b)) =
        -(e * (star z ⬝ᵥ c)) + e * (star z ⬝ᵥ b) := by
      rw [dotProduct_add, dotProduct_neg, projectPlaces_eq_smul, dotProduct_smul, smul_eq_mul]
      linear_combination (-(star z ⬝ᵥ c)) * he
    rw [h_phase, AddChar.map_add_eq_mul, Circle.coe_mul, Set.indicator_apply]
    simp only [h_mem, SetLike.mem_coe]
    split_ifs <;> ring
  simp_rw [h_term]
  rw [integral_const_mul, setIntegral_indicator (integralBox S).isOpen.measurableSet,
    Set.inter_comm, coe_integralBox_inter_coe_integralBox_compl]
  -- On `Ôⁿ` the phase is `ψ₀(z'* e_{S ∪ conj S} b)` with `z'` the part of `z` above `conj S`.
  have h_conj : conjPlace ⁻¹' (conjPlace ⁻¹' S) = S := by
    ext v
    simp [conjPlace_conjPlace]
  have h_char (b : n → 𝔸ᶠ[E]) : e * (star z ⬝ᵥ b) =
      star (projectPlaces (conjPlace ⁻¹' S) z) ⬝ᵥ projectPlaces (S ∪ conjPlace ⁻¹' S) b := by
    rw [star_dotProduct_projectPlaces, projectPlaces_projectPlaces_of_subset
      Set.subset_union_right, projectPlaces_eq_smul, star_smul, smul_dotProduct, smul_eq_mul,
      star_indicatorOne, h_conj]
  simp_rw [h_char]
  rw [W.setIntegral_selfDualAddChar_star_dotProduct_projectPlaces,
    projectPlaces_mem_integralBox_iff_mem_integralBox_inter,
    Set.inter_eq_left.2 Set.subset_union_right]


open scoped Classical in
/-- On the image of `P^S`, `P^S ϱ_f(z)` is `ϱ_f(z)` if `z` is integral at every place of
`S ∪ conj S`, and `0` otherwise. -/
theorem projOn_finHeisenbergOp_of_projOn_eq {f : W.spaceOfData s} (hf : W.projOn s S f = f)
    (z : n → 𝔸ᶠ[E]) :
    W.projOn s S (W.finHeisenbergOp s z f) =
      if z ∈ integralBox (S ∪ conjPlace ⁻¹' S) then W.finHeisenbergOp s z f else 0 := by
  -- `ϱ_f(e y)` moves past `ϱ_f(z)` at the cost of the character `ψ₀(z* e y)` and fixes `f`.
  have h := W.map_projOn (S := S) (.id ℂ _) (W.finHeisenbergOp s z f)
  have hc : (if z ∈ integralBox (S ∪ conjPlace ⁻¹' S) then W.finHeisenbergOp s z f else 0) =
      (∫ x in (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])),
        (W.selfDualAddChar (star z ⬝ᵥ projectPlaces (S ∪ conjPlace ⁻¹' S) x) : ℂ)
          ∂finiteVectorMeasure (𝓞 E) E n) • W.finHeisenbergOp s z f := by
    rw [W.setIntegral_selfDualAddChar_star_dotProduct_projectPlaces]
    split_ifs <;> simp
  rw [ContinuousLinearMap.id_apply] at h
  rw [h, hc, ← integral_smul_const]
  refine setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun y hy ↦ ?_
  simp only [ContinuousLinearMap.id_apply]
  rw [finHeisenbergOp_finHeisenbergOp_eq_smul_swap, ← hf, W.finHeisenbergOp_projOn hy]

open scoped Classical in
/-- The vacuum projection fixes `ϱ_f(z) vac` if `z` is integral at every place of `S ∪ conj S`,
and kills it otherwise. -/
theorem projOn_finHeisenbergOp_dataVacuum (z : n → 𝔸ᶠ[E]) :
    W.projOn s S (W.finHeisenbergOp s z (W.dataVacuum s)) =
      if z ∈ integralBox (S ∪ conjPlace ⁻¹' S) then W.finHeisenbergOp s z (W.dataVacuum s)
        else 0 :=
  W.projOn_finHeisenbergOp_of_projOn_eq W.projOn_dataVacuum z

open scoped Classical in
/-- **The values of the vacuum projection**: `(P^S f)(x) = f(x)` if the finite coordinate
`α⁻¹ x_f` is integral at every place of `S ∪ conj S`, and `0` otherwise. -/
theorem projOn_apply_apply (f : W.spaceOfData s) (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.projOn s S f x =
      if W.α⁻¹ • x.2 ∈ integralBox (S ∪ conjPlace ⁻¹' S) then f x else 0 := by
  -- Write `x = realVec y + finVec z`, so that `ϱ(x) vac = ϱ(realVec y) (semi(z)⁻¹ ϱ_f(z) vac)`,
  -- and move `P^S` to this vector, where it acts by the indicator of `z`.
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  have hx := W.dataHeisenbergRep_coordEquiv s y z (W.dataVacuum s)
  rw [← innerSL_dataHeisenbergRep_dataVacuum, ← innerSL_projOn, hx, map_smul,
    projOn_dataHeisenbergRep_realVec, projOn_finHeisenbergOp_dataVacuum, inv_smul_coordEquiv_snd]
  split_ifs
  · rw [← hx, innerSL_dataHeisenbergRep_dataVacuum]
  · simp

/-- **The vacuum projections compose**: `P^{S ∪ S'} = P^S P^{S'}`. -/
theorem projOn_union (S' : Set (HeightOneSpectrum (𝓞 E))) (f : W.spaceOfData s) :
    W.projOn s (S ∪ S') f = W.projOn s S (W.projOn s S' f) := by
  classical
  refine ReproducingModel.ext fun x ↦ ?_
  simp only [projOn_apply_apply, mem_integralBox_iff_forall_mem, Set.preimage_union,
    Set.mem_union, Set.mem_preimage]
  split_ifs <;> grind

/-- The vacuum projection fixes its values: `P^S (P^S f) = P^S f`. -/
@[simp]
theorem projOn_projOn_apply (f : W.spaceOfData s) :
    W.projOn s S (W.projOn s S f) = W.projOn s S f := by
  rw [← projOn_union, Set.union_self]

/-- **The vacuum projection is idempotent**: `P^S P^S = P^S`. -/
theorem isIdempotentElem_projOn : IsIdempotentElem (W.projOn s S) :=
  ContinuousLinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, projOn_projOn_apply]

/-- The vacuum projection above the empty set of places is the identity. -/
@[simp]
theorem projOn_empty : W.projOn s ∅ = 1 :=
  ContinuousLinearMap.ext fun f ↦ ReproducingModel.ext fun x ↦ by
    classical
    simp [projOn_apply_apply]

/-- The vacuum projection depends only on `S ∪ conj S`. -/
theorem projOn_congr {S' : Set (HeightOneSpectrum (𝓞 E))}
    (h : S ∪ conjPlace ⁻¹' S = S' ∪ conjPlace ⁻¹' S') : W.projOn s S = W.projOn s S' :=
  ContinuousLinearMap.ext fun f ↦ by rw [projOn_apply, projOn_apply, h]

/-- The vacuum projection commutes with the real insertion: `P^S (v ⊗ f) = v ⊗ P^S f`. -/
theorem projOn_realIntegrated [DecidableEq (InfinitePlace E)]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.projOn s S (W.realIntegrated s v f) = W.realIntegrated s v (W.projOn s S f) := by
  rw [W.map_projOn (W.realIntegrated s v), projOn_apply]
  exact setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun y _ ↦
    (W.realIntegrated_finHeisenbergOp s v _ f).symm

/-- The vacuum projection commutes with the real projection: `pr_∞ (P^S f) = P^S (pr_∞ f)`. -/
theorem projReal_projOn (f : W.spaceOfData s) :
    W.projReal s (W.projOn s S f) = W.projOn s S (W.projReal s f) := by
  classical
  rw [projReal_apply, projReal_apply, projOn_realIntegrated]

/-! ### The finite part -/

/-- **The finite part is stable under the vacuum projections**: `P^S f ∈ 𝒮_f(V)` for
`f ∈ 𝒮_f(V)`. -/
theorem projOn_mem_finitePart {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    W.projOn s S f ∈ W.finitePart s := by
  classical
  rw [finitePart_def] at hf
  refine Submodule.span_le (p := (W.finitePart s).comap (W.projOn s S).toLinearMap)
    |>.2 (Set.range_subset_iff.2 fun z ↦ ?_) hf
  -- `P^S ϱ_f(z) vac` is `ϱ_f(z) vac` or `0`
  simp only [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    projOn_finHeisenbergOp_dataVacuum]
  split_ifs
  · exact W.finHeisenbergOp_vacuum_mem_finitePart s z
  · exact zero_mem _

/-- **The vacuum coefficient through the projections**: `⟨vac, f⟩ · vac = pr_∞ (P^{all} f)`,
where `all` is the set of all finite places. -/
theorem innerSL_dataVacuum_smul_dataVacuum (f : W.spaceOfData s) :
    ReproducingModel.innerSL (W.dataVacuum s) f • W.dataVacuum s =
      W.projReal s (W.projOn s Set.univ f) := by
  -- on the real translates of the vacuum both sides are `e_∞(-y) · vac`
  have hreal (y : InfinitePlace E × n → ℂ) :
      ReproducingModel.innerSL (W.dataVacuum s)
          (W.dataHeisenbergRep s (W.realVec y) (W.dataVacuum s)) • W.dataVacuum s =
        W.projReal s (W.dataHeisenbergRep s (W.realVec y) (W.dataVacuum s)) := by
    refine ReproducingModel.ext fun x ↦ ?_
    obtain ⟨⟨y', z'⟩, rfl⟩ := W.coordEquiv.surjective x
    have h0 : 0 - W.realVec y = W.coordEquiv (-y, 0) := by
      rw [realVec_eq_coordEquiv, zero_sub, ← map_neg, Prod.neg_mk, neg_zero]
    have h1 : W.finVec z' - W.realVec y = W.coordEquiv (-y, z') := by
      rw [finVec_eq_coordEquiv, realVec_eq_coordEquiv, ← map_sub, Prod.mk_sub_mk, zero_sub,
        sub_zero]
    simp only [innerSL_dataVacuum, ReproducingModel.smul_apply, projReal_apply_coordEquiv,
      dataHeisenbergRep_apply, HeisenbergDatum.apply_zero, adelicHeisenbergDatum_realVec_finVec, h0,
      h1, dataVacuum_apply, adelicVacuum_coordEquiv, W.finiteVacuum_of_mem (zero_mem _),
      semichar_zero, Circle.coe_one]
    ring
  -- `⟨vac, f⟩ = ⟨vac, P^{all} f⟩`, so both sides are bounded linear maps of `P^{all} f`, and it
  -- suffices to compare them on the translates of the vacuum
  have hproj : ReproducingModel.innerSL (W.dataVacuum s) f =
      ReproducingModel.innerSL (W.dataVacuum s) (W.projOn s Set.univ f) := by
    rw [← innerSL_projOn, projOn_dataVacuum]
  suffices h : ((ReproducingModel.innerSL (W.dataVacuum s)).comp (W.projOn s Set.univ)).smulRight
      (W.dataVacuum s) = (W.projReal s).comp (W.projOn s Set.univ) by
    simpa [hproj] using DFunLike.congr_fun h f
  refine ReproducingModel.hom_ext fun x ↦ ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [← dataVacuum_eq, ← dataHeisenbergRep_eq, dataHeisenbergRep_coordEquiv, map_smul,
    map_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, projOn_dataHeisenbergRep_realVec,
    projOn_finHeisenbergOp_dataVacuum]
  have hbox : z ∈ integralBox (Set.univ ∪ conjPlace ⁻¹' Set.univ) ↔
      z ∈ piIntegralAdeles (𝓞 E) E n := by
    simp
  split_ifs with hz
  · rw [W.finHeisenbergOp_dataVacuum s (hbox.1 hz), hreal]
  · rw [map_zero, map_zero, map_zero, zero_smul]

/-- **A bounded map vanishing on the polynomial translates vanishes on the image of `P^S`**: let
`f = P^S f`, and let `L` be a bounded linear map that vanishes on every `v_P ⊗ ϱ_f(y) vac`, where
`v_P` is the polynomial vector of a polynomial `P` in the real coordinates, `⊗` is the real
insertion and `y ∈ 𝔸_fⁿ` is zero at the places of `S ∪ conj S`. Then `L f = 0`. -/
theorem map_eq_zero_of_map_realIntegrated_polyVector_eq_zero [DecidableEq (InfinitePlace E)]
    {f : W.spaceOfData s} (hf : W.projOn s S f = f) {L : W.spaceOfData s →L[ℂ] Y}
    (hL : ∀ (P : MvPolynomial (InfinitePlace E × n) ℂ) (y : n → 𝔸ᶠ[E]),
      projectPlaces (S ∪ conjPlace ⁻¹' S) y = 0 →
        L (W.realIntegrated s (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) P)
          (W.finHeisenbergOp s y (W.dataVacuum s))) = 0) :
    L f = 0 := by
  set T := S ∪ conjPlace ⁻¹' S
  -- pass to the completion of `Y`, and show that `L ∘ P^S` vanishes on the translates of the vacuum
  set L' := UniformSpace.Completion.toComplL.comp L
  suffices h : L'.comp (W.projOn s S) = 0 by
    have := DFunLike.congr_fun h f
    simpa [L', hf] using this
  -- for `y` zero above `T`, the real translates of `ϱ_f(y) vac` are real insertions of Fock
  -- vectors, and `L'` vanishes on those by density of the polynomial vectors
  have hzero (y : n → 𝔸ᶠ[E]) (hy : projectPlaces T y = 0) (a : InfinitePlace E × n → ℂ) :
      L' (W.dataHeisenbergRep s (W.realVec a) (W.finHeisenbergOp s y (W.dataVacuum s))) = 0 := by
    rw [← W.projReal_eq_self_of_mem_finitePart s (W.finHeisenbergOp_vacuum_mem_finitePart s y),
      projReal_apply, ← realIntegrated_heisenbergRep]
    refine (Fock.denseRange_polyVector (ε := Fock.blockSign (InfinitePlace E) s)).induction_on
      (p := fun v ↦ L' (W.realIntegrated s v (W.finHeisenbergOp s y (W.dataVacuum s))) = 0)
      (ReproducingModel.heisenbergRep a ReproducingModel.vacuum)
      (isClosed_eq (by fun_prop) continuous_const) fun P ↦ ?_
    simp only [L', ContinuousLinearMap.comp_apply, hL P y hy, map_zero]
  refine ReproducingModel.hom_ext fun x ↦ ?_
  obtain ⟨⟨a, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [← dataVacuum_eq, ← dataHeisenbergRep_eq, dataHeisenbergRep_coordEquiv, map_smul,
    map_smul, ContinuousLinearMap.comp_apply, projOn_dataHeisenbergRep_realVec,
    projOn_finHeisenbergOp_dataVacuum, _root_.zero_apply]
  split_ifs with hz
  · -- `ϱ_f(z) vac` is a multiple of `ϱ_f(z - e_T z) vac`, as `e_T z ∈ Ôⁿ` fixes the vacuum
    have hT : -projectPlaces T z ∈ piIntegralAdeles (𝓞 E) E n :=
      neg_mem ((mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles T z).1 hz)
    rw [W.finHeisenbergOp_dataVacuum_eq_smul_add s z hT, map_smul, map_smul, ← sub_eq_add_neg,
      hzero _ (by simp) a, smul_zero, smul_zero]
  · rw [map_zero, map_zero, smul_zero]

end TauCeti.WeilData
