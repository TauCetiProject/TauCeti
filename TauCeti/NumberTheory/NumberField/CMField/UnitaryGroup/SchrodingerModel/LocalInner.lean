/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SchrodingerModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.LocalInner
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.GeneralLinearGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Local inner products in the Schrödinger model

Let `E` be a CM field with Weil data `W`, let `S` be a set of finite places disjoint from its
conjugate, `e_{S ∪ conj S} z` the part of `z ∈ 𝔸_fⁿ` above `S ∪ conj S`, `B_S` the box of the
vectors integral at every place of `S`, and `ρ(y)` the Schrödinger operators above `S`
(`TauCeti.WeilData.schrodingerAct`). This file computes the local inner products
`⟨Ψ, Ψ'⟩_S` (`IsDedekindDomain.FiniteAdeleRing.localInner`, for the Haar measure giving `Ôⁿ`
mass one) of Schrödinger translates of the box indicator `1_{B_S}`.

## Main results

* `TauCeti.WeilData.localInner_schrodingerAct_schrodingerAct`: the operators `ρ(y)` preserve the
  local inner product of functions depending only on their part above `S`.
* `TauCeti.WeilData.localInner_indicator_schrodingerAct_indicator`: `⟨1_{B_S}, ρ(z) 1_{B_S}⟩_S`
  is `conj semi(e_{S ∪ conj S} z)` if `z` is integral at every place of `S ∪ conj S`, and `0`
  otherwise.
* `TauCeti.WeilData.localInner_indicator_integralBox_comp_smul`: for `g ∈ GL_n(𝔸_f)`,
  `⟨1_{B_S}, 1_{B_S} ∘ g⟩_S = |Δ_f(g_S)|⁻²`, with `g_S` equal to `g` at the places of `S` and to
  `1` elsewhere and `Δ_f` the finite multiplier (`TauCeti.WeilData.finMultiplier`).

## Attribution

These local inner products enter the inner product formula of `New.Space.dataInner_schrodingerOp`
in `src/Lib/Weil/MixedModel/NamedData.lean`, and
`TauCeti.WeilData.localInner_indicator_integralBox_comp_smul` is ported from
`New.Space.localInner_boxIndicator_mulVec` in the same file, of the community Riemann Hypothesis
repository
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
  {n : Type*} [Fintype n] {S : Set (HeightOneSpectrum (𝓞 E))}

/-- The Schrödinger operators above `S` preserve the local inner product of two functions that
depend only on their part above `S`. -/
theorem localInner_schrodingerAct_schrodingerAct {Ψ Ψ' : (n → 𝔸ᶠ[E]) → ℂ}
    (hΨ : ∀ x, Ψ (projectPlaces S x) = Ψ x) (hΨ' : ∀ x, Ψ' (projectPlaces S x) = Ψ' x)
    (y : n → 𝔸ᶠ[E]) :
    localInner S (finiteVectorMeasure (𝓞 E) E n) (W.schrodingerAct (indicatorOne S) y Ψ)
        (W.schrodingerAct (indicatorOne S) y Ψ') =
      localInner S (finiteVectorMeasure (𝓞 E) E n) Ψ Ψ' := by
  -- The phases cancel, and `x + y` may be replaced by `x + e_S y`, a translate within the box of
  -- the vectors integral outside `S`.
  have hshift {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : ∀ x, Ψ (projectPlaces S x) = Ψ x) (x : n → 𝔸ᶠ[E]) :
      Ψ (x + y) = Ψ (projectPlaces S y + x) := by
    rw [← hΨ, ← hΨ (projectPlaces S y + x), projectPlaces_add, projectPlaces_add,
      projectPlaces_projectPlaces, add_comm]
  have h (x : n → 𝔸ᶠ[E]) : conj (W.schrodingerAct (indicatorOne S) y Ψ x) *
      W.schrodingerAct (indicatorOne S) y Ψ' x =
        conj (Ψ (projectPlaces S y + x)) * Ψ' (projectPlaces S y + x) := by
    rw [schrodingerAct_apply, schrodingerAct_apply, map_mul, hshift hΨ, hshift hΨ']
    linear_combination (conj (Ψ (projectPlaces S y + x)) * Ψ' (projectPlaces S y + x)) *
      Circle.conj_coe_mul_self (W.selfDualAddChar _)
  simp only [localInner_def, h]
  exact setIntegral_add_left_eq_self_of_mem (fun x ↦ conj (Ψ x) * Ψ' x)
    (projectPlaces_mem_integralBox_compl S y)

open scoped Classical in
/-- Let `S` be disjoint from its conjugate and `z` integral at every place of `S`. On the vectors
`x` integral outside `S`, the product `conj 1_{B_S}(x) · (ρ(z) 1_{B_S})(x)` is
`ψ₀(½ e_S z* z) ψ₀((conj e_S z)* e_{S ∪ conj S} x)` if `x ∈ Ôⁿ`, and `0` otherwise. -/
private theorem conj_indicator_mul_schrodingerAct_indicator_of_mem
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) {z x : n → 𝔸ᶠ[E]}
    (hz : z ∈ integralBox S) (hx : x ∈ integralBox Sᶜ) :
    conj ((((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
          fun _ ↦ 1) x) *
        W.schrodingerAct (indicatorOne S) z
          (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
            fun _ ↦ 1) x =
      (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])).indicator (fun x ↦
        (W.selfDualAddChar (algebraMap E _ 2⁻¹ * indicatorOne S * (star z ⬝ᵥ z)) : ℂ) *
          W.selfDualAddChar (star (star (indicatorOne (K := E) S) • z) ⬝ᵥ
            projectPlaces (S ∪ conjPlace ⁻¹' S) x)) x := by
  set e := indicatorOne (K := E) S
  have he : IsIdempotentElem e := isIdempotentElem_indicatorOne S
  have h2 : (2 : FiniteAdeleRing (𝓞 E) E) * algebraMap E _ 2⁻¹ = 1 :=
    ofNat_mul_algebraMap_inv two_ne_zero
  have hphase : algebraMap E _ 2⁻¹ * e * (star z ⬝ᵥ (2 • x + z)) =
      algebraMap E _ 2⁻¹ * e * (star z ⬝ᵥ z) +
        star (star e • z) ⬝ᵥ projectPlaces (S ∪ conjPlace ⁻¹' S) x := by
    rw [projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc]
    simp only [star_smul, star_star, smul_dotProduct, dotProduct_smul, dotProduct_add,
      two_nsmul, smul_eq_mul]
    linear_combination (e * (star z ⬝ᵥ x)) * h2 - (star z ⬝ᵥ x) * he.eq - (star z ⬝ᵥ x) * hc
  rw [← coe_integralBox_inter_coe_integralBox_compl (ι := n) S]
  simp only [schrodingerAct_apply, Set.indicator_apply, SetLike.mem_coe,
    OpenAddSubgroup.mem_toAddSubgroup, add_mem_cancel_right hz, Set.mem_inter_iff,
    hx, and_true, hphase, AddChar.map_add_eq_mul, Circle.coe_mul]
  split_ifs <;> simp

/-- Let `S` be disjoint from its conjugate. If `z` is not integral at every place of
`S ∪ conj S`, the box indicator `1_{B_S}` and its Schrödinger translate `ρ(z) 1_{B_S}` are
orthogonal for the local inner product. -/
theorem localInner_indicator_schrodingerAct_indicator_of_notMem
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) {z : n → 𝔸ᶠ[E]}
    (hz : z ∉ integralBox (S ∪ conjPlace ⁻¹' S)) :
    localInner S (finiteVectorMeasure (𝓞 E) E n)
        (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
          fun _ ↦ 1)
        (W.schrodingerAct (indicatorOne S) z
          (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
            fun _ ↦ 1)) = 0 := by
  classical
  set e := indicatorOne (K := E) S
  set T := S ∪ conjPlace ⁻¹' S
  set B := ((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
    fun _ ↦ (1 : ℂ)
  have hmemT := mem_integralBox_union_preimage_conjPlace_iff_of_mul_star_eq_zero (n := n) hc
  rw [localInner_def]
  by_cases hzS : z ∈ integralBox S
  · -- On the box the integrand is a character of `Ôⁿ` that is nontrivial, since `conj e_S z`
    -- is not integral.
    have he : IsIdempotentElem e := isIdempotentElem_indicatorOne S
    -- `conj e_S z` is not integral at `S ∪ conj S`.
    have hnot : star e • z ∉ integralBox T := by
      intro h
      refine hz ((hmemT z).2 fun i ↦ ?_)
      have h1 := (hmemT _).1 h i
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, add_mul, hc, zero_add, he.star.eq] at h1
      rw [add_mul]
      refine add_mem ?_ h1
      simpa [projectPlaces_eq_smul] using (mem_integralBox_iff S z).1 hzS i
    have hsub : (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])) ⊆
        (integralBox (K := E) (ι := n) Sᶜ : Set (n → 𝔸ᶠ[E])) := by
      rw [← coe_integralBox_inter_coe_integralBox_compl (ι := n) S]
      exact Set.inter_subset_right
    rw [setIntegral_congr_fun (integralBox Sᶜ).isOpen.measurableSet
        fun x hx ↦ W.conj_indicator_mul_schrodingerAct_indicator_of_mem hc hzS hx,
      setIntegral_indicator (isOpen_piIntegralAdeles _ _ _).measurableSet,
      Set.inter_eq_right.2 hsub, integral_const_mul,
      W.setIntegral_selfDualAddChar_star_dotProduct_projectPlaces, ite_eq_right hnot,
      mul_zero]
  · -- The box and its translate by `z` are disjoint.
    refine (setIntegral_congr_fun (integralBox Sᶜ).isOpen.measurableSet fun x _ ↦ ?_).trans
      (integral_zero _ _)
    simp only [B, schrodingerAct_apply, Set.indicator_apply, SetLike.mem_coe,
      OpenAddSubgroup.mem_toAddSubgroup]
    split_ifs with hx hxz
    · exact absurd (by simpa using sub_mem hxz hx) hzS
    all_goals simp

open scoped Classical in
/-- **The pairing of the box with a translate.** Let `S` be disjoint from its conjugate. The local
inner product of the box indicator `1_{B_S}` with its Schrödinger translate `ρ(z) 1_{B_S}` is
`conj semi(e_{S ∪ conj S} z)` if `z` is integral at every place of `S ∪ conj S`, and `0`
otherwise. -/
theorem localInner_indicator_schrodingerAct_indicator
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (z : n → 𝔸ᶠ[E]) :
    localInner S (finiteVectorMeasure (𝓞 E) E n)
        (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
          fun _ ↦ 1)
        (W.schrodingerAct (indicatorOne S) z
          (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
            fun _ ↦ 1)) =
      if z ∈ integralBox (S ∪ conjPlace ⁻¹' S) then
        (((W.semichar (projectPlaces (S ∪ conjPlace ⁻¹' S) z))⁻¹ : Circle) : ℂ) else 0 := by
  set e := indicatorOne (K := E) S
  set T := S ∪ conjPlace ⁻¹' S
  set B := ((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
    fun _ ↦ (1 : ℂ)
  split_ifs with hz
  swap
  · exact W.localInner_indicator_schrodingerAct_indicator_of_notMem hc hz
  · -- The corrected translate of the box is the box.
    have h := W.semichar_smul_schrodingerAct_indicator_integralBox hc
      ((mem_integralBox_union_preimage_conjPlace_iff_of_mul_star_eq_zero hc z).1 hz)
    have hρ : W.schrodingerAct e z B = (((W.semichar ((e + star e) • z))⁻¹ : Circle) : ℂ) • B := by
      calc _ = (((W.semichar ((e + star e) • z))⁻¹ : Circle) : ℂ) •
            ((W.semichar ((e + star e) • z) : ℂ) • W.schrodingerAct e z B) := by
            rw [← Circle.smul_def, ← Circle.smul_def, inv_smul_smul]
        -- `h` is stated with `indicatorOne S`, which `e` abbreviates
        _ = _ := congrArg _ h
    rw [hρ, localInner_smul_right, projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc]
    simp [e, B, measureReal_piIntegralAdeles]

/-- **The box against its transform.** For `g ∈ GL_n(𝔸_f)`, the local inner product above `S` of
the indicator of the box `B_S` with `x ↦ 1_{B_S}(g x)` is `|Δ_f(g_S)|⁻²`, where `g_S` is `g` at
the places of `S` and `1` elsewhere. -/
theorem localInner_indicator_integralBox_comp_smul [DecidableEq n] (g : GL n 𝔸ᶠ[E]) :
    localInner S (finiteVectorMeasure (𝓞 E) E n)
        ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
        (fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (g • x)) =
      ((‖W.finMultiplier ((isIdempotentElem_indicatorOne S).cutGL g)‖ ^ 2)⁻¹ : ℝ) := by
  have hBopen : IsOpen (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])) :=
    (integralBox S).isOpen
  -- On the vectors integral outside `S`, `g x ∈ B_S` exactly when `g_S x` is integral.
  have hset : (integralBox (K := E) (ι := n) Sᶜ : Set (n → 𝔸ᶠ[E])) ∩
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])) ∩
        (g • ·) ⁻¹' (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E]))) =
      {x | x ∈ piIntegralAdeles (𝓞 E) E n ∧
        (isIdempotentElem_indicatorOne S).cutGL g • x ∈ piIntegralAdeles (𝓞 E) E n} := by
    rw [← Set.inter_assoc, Set.inter_comm (integralBox (K := E) (ι := n) Sᶜ : Set (n → 𝔸ᶠ[E])),
      coe_integralBox_inter_coe_integralBox_compl]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe, Set.mem_ofPred_eq]
    refine and_congr_right fun hx ↦ g.smul_mem_integralBox_iff_cutGL_smul_mem ?_
    have hx' : x ∈ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])) ∩
        integralBox (K := E) (ι := n) Sᶜ := by
      rwa [coe_integralBox_inter_coe_integralBox_compl]
    exact hx'.2
  have hcomp : (fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator
      (fun _ ↦ (1 : ℂ)) (g • x)) =
        ((g • ·) ⁻¹' (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E]))).indicator fun _ ↦ 1 :=
    funext fun x ↦ (Set.indicator_comp_right (g • ·) (g := fun _ ↦ (1 : ℂ))).symm
  rw [hcomp, localInner_indicator_indicator S _
    (hBopen.measurableSet.inter (hBopen.preimage (continuous_const_smul g)).measurableSet
      |>.nullMeasurableSet), hset, W.measureReal_setOf_mem_piIntegralAdeles_and_smul_mem]

end TauCeti.WeilData
