/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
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

## Attribution

The projections and their laws are ported from `New.Space.projOn` in
`src/Lib/Weil/Construction/AdelicRepresentation.lean` and from `New.Space.dataInner_projOn`,
`New.Space.projOn_val`, `New.Space.projOn_projOn`, `New.Space.projOn_union` and their neighbours
in `src/Lib/Weil/Construction/VacuumProjections.lean` of the community Riemann Hypothesis repository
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

/-- The vacuum projection commutes with the Heisenberg operators of the real vectors. -/
theorem projOn_dataHeisenbergRep_realVec (y : InfinitePlace E × n → ℂ) (f : W.spaceOfData s) :
    W.projOn s S (W.dataHeisenbergRep s (W.realVec y) f) =
      W.dataHeisenbergRep s (W.realVec y) (W.projOn s S f) := by
  rw [W.map_projOn (W.dataHeisenbergRep s (W.realVec y)), projOn_apply]
  refine setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun x _ ↦ ?_
  simp only [finHeisenbergOp_apply, map_smul, W.dataHeisenbergRep_realVec_finVec_comm]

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
  have hx : W.dataHeisenbergRep s (W.coordEquiv (y, z)) (W.dataVacuum s) =
      (((W.semichar z)⁻¹ : Circle) : ℂ) • W.dataHeisenbergRep s (W.realVec y)
        (W.finHeisenbergOp s z (W.dataVacuum s)) := by
    rw [← map_smul, ← dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp,
      HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_realVec_finVec,
      realVec_add_finVec, one_smul]
  have hz : W.α⁻¹ • (W.coordEquiv (y, z)).2 = z := by
    rw [coordEquiv_apply, finCoord_apply, inv_smul_smul]
  rw [← innerSL_dataHeisenbergRep_dataVacuum, ← innerSL_projOn, hx, map_smul,
    projOn_dataHeisenbergRep_realVec, projOn_finHeisenbergOp_dataVacuum, hz]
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

end TauCeti.WeilData
