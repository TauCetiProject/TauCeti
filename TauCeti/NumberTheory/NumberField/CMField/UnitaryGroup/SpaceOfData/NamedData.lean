/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SchrodingerModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.VacuumProjection
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.LocalInner
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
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

This does not depend on the choice of the coefficients `c`, because the inner product of two such
combinations is computed by the local inner product of the functions they name:

`⟨Ψ·f, Ψ'·f'⟩ = ⟨Ψ, Ψ'⟩_S · ⟨P^S f, P^S f'⟩`.

On a pair of translates both sides compose by the same Heisenberg law, so this reduces to the
pairing of the box with one translate, which on both sides is `conj semi(e_{S ∪ conj S} z)` when
`e_{S ∪ conj S} z` is integral and `0` otherwise.

The operator `Ψ ↦ Ψ·` is defined on all functions, linearly, through a chosen pseudo-inverse
of the coefficient map `c ↦ Σ_y c_y ρ(y) 1_{B_S}`; its values off the Schwartz–Bruhat functions
carry no meaning.

## Main definitions

* `TauCeti.WeilData.heisenbergCombination`: the operator `Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S`
  of finitely supported coefficients `c`.
* `TauCeti.WeilData.schrodingerOp`: the operator `Ψ·` on `𝒮(V)` named by a function `Ψ`.

## Main results

* `TauCeti.WeilData.innerSL_heisenbergCombination`: the inner product of two combinations is the
  local inner product of the functions they name times `⟨P^S f, P^S f'⟩`.
* `TauCeti.WeilData.schrodingerOp_schrodingerCombination`: `Ψ·` does not depend on the
  representation of `Ψ` as a combination of translates of the box.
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
descended from https://github.com/lsernau/grh-lean). There the inner product formula is proved by
integrating the product of two translates of the box against a character; here both sides are
reduced, by the Heisenberg laws of `ϱ` and of `ρ`, to the pairing of the box with one translate.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField MeasureTheory Matrix TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace IsDedekindDomain.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {S : Set (HeightOneSpectrum (𝓞 E))}

/-- If `S` is disjoint from its conjugate, written `e_S · conj e_S = 0`, the indicator of
`S ∪ conj S` is `e_S + conj e_S`. -/
theorem indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    indicatorOne (K := E) (S ∪ conjPlace ⁻¹' S) =
      indicatorOne (K := E) S + star (indicatorOne (K := E) S) := by
  classical
  rw [star_indicatorOne, indicatorOne_mul_indicatorOne] at hc
  rw [star_indicatorOne]
  refine ext E fun v ↦ ?_
  have hv := congrArg (fun a : FiniteAdeleRing (𝓞 E) E ↦ a v) hc
  simp only [indicatorOne_apply, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage,
    add_apply] at hv ⊢
  split_ifs at hv ⊢ <;> simp_all

/-- If `S` is disjoint from its conjugate, the part `e_{S ∪ conj S} w` of a vector above
`S ∪ conj S` is `(e_S + conj e_S) w`. -/
theorem projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero {n : Type*}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (w : n → 𝔸ᶠ[E]) :
    projectPlaces (S ∪ conjPlace ⁻¹' S) w =
      (indicatorOne (K := E) S + star (indicatorOne (K := E) S)) • w := by
  rw [projectPlaces_eq_smul, indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero hc]

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] {S : Set (HeightOneSpectrum (𝓞 E))}

/-! ### Local inner products of Schrödinger translates of the box -/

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
theorem conj_indicator_mul_schrodingerAct_indicator_of_mem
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
    show x ∈ integralBox Sᶜ from hx, and_true, hphase, AddChar.map_add_eq_mul, Circle.coe_mul]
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
  have hT : projectPlaces T = fun w : n → 𝔸ᶠ[E] ↦ (e + star e) • w :=
    funext (projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc)
  have hmemT (w : n → 𝔸ᶠ[E]) : w ∈ integralBox T ↔ ∀ i, (e + star e) * w i ∈ integralAdeles _ E :=
    by simp only [mem_integralBox_iff, hT, Pi.smul_apply, smul_eq_mul]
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
  have hT : projectPlaces T = fun w : n → 𝔸ᶠ[E] ↦ (e + star e) • w :=
    funext (projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc)
  have hmemT (w : n → 𝔸ᶠ[E]) : w ∈ integralBox T ↔ ∀ i, (e + star e) * w i ∈ integralAdeles _ E :=
    by simp only [mem_integralBox_iff, hT, Pi.smul_apply, smul_eq_mul]
  split_ifs with hz
  swap
  · exact W.localInner_indicator_schrodingerAct_indicator_of_notMem hc hz
  · -- The corrected translate of the box is the box.
    have h := W.semichar_smul_schrodingerAct_indicator_integralBox hc ((hmemT z).1 hz)
    have hρ : W.schrodingerAct e z B = (((W.semichar ((e + star e) • z))⁻¹ : Circle) : ℂ) • B := by
      calc _ = (((W.semichar ((e + star e) • z))⁻¹ : Circle) : ℂ) •
            ((W.semichar ((e + star e) • z) : ℂ) • W.schrodingerAct e z B) := by
            rw [smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
        -- `h` is stated with `indicatorOne S`, which `e` abbreviates
        _ = _ := congrArg _ h
    rw [hρ, localInner_smul_right, hT]
    simp [B, measureReal_piIntegralAdeles]

variable [DecidableEq n] (s : n → ℤˣ)

/-! ### Combinations of Heisenberg translates of the vacuum projection -/

/-- The operator `Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S` on the space of data, for finitely
supported coefficients `c` on `𝔸_fⁿ`. -/
def heisenbergCombination (S : Set (HeightOneSpectrum (𝓞 E))) :
    ((n → 𝔸ᶠ[E]) →₀ ℂ) →ₗ[ℂ] W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  Finsupp.lift (W.spaceOfData s →L[ℂ] W.spaceOfData s) ℂ (n → 𝔸ᶠ[E]) fun y ↦
    (W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y)) :
      W.spaceOfData s →L[ℂ] W.spaceOfData s) ∘L W.projOn s S

variable {s}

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
    rw [← projOn_union, Set.union_self]
  -- Move `P^S` across, where it keeps the translate exactly when `e_T z` is integral.
  have hϱ (v : W.spaceOfData s) : W.dataHeisenbergRep s (W.finVec (projectPlaces T z)) v =
      (((W.semichar (projectPlaces T z))⁻¹ : Circle) : ℂ) •
        W.finHeisenbergOp s (projectPlaces T z) v := by
    rw [finHeisenbergOp_apply, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
      one_smul]
  rw [W.localInner_indicator_schrodingerAct_indicator hc z, hϱ, map_smul, ← hP f,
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
    rw [W.dataHeisenbergRep_finVec_projectPlaces_apply hc, smul_smul, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, one_smul]
  have hρ : W.schrodingerAct e (y + z) B =
      ((c⁻¹ : Circle) : ℂ) • W.schrodingerAct e y (W.schrodingerAct e z B) := by
    have h := LinearMap.congr_fun (W.schrodingerAct_mul_schrodingerAct
      (isIdempotentElem_indicatorOne S) hc y z) B
    rw [mul_apply_eq_comp, LinearMap.smul_apply] at h
    rw [h, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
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

variable (s) in
/-- The operator `Ψ·` on the space of data named by a function `Ψ` above `S`: the combination
`Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S` for coefficients `c`, chosen linearly in `Ψ`, with
`Σ_y c_y ρ(y) 1_{B_S} = Ψ` whenever such coefficients exist. If `S` is disjoint from its conjugate,
they exist exactly for the Schwartz–Bruhat functions above `S`, and the operator does not depend
on the choice (`TauCeti.WeilData.schrodingerOp_schrodingerCombination`). -/
def schrodingerOp (S : Set (HeightOneSpectrum (𝓞 E))) :
    ((n → 𝔸ᶠ[E]) → ℂ) →ₗ[ℂ] W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  W.heisenbergCombination s S ∘ₗ
    (W.schrodingerCombination (n := n) S).exists_comp_comp_eq_self.choose

/-- Let `S` be disjoint from its conjugate. Coefficients whose combination of translates of the box
vanishes give the zero operator. -/
theorem heisenbergCombination_eq_zero
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {c : (n → 𝔸ᶠ[E]) →₀ ℂ} (h : W.schrodingerCombination S c = 0) :
    W.heisenbergCombination s S c = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ReproducingModel.eq_zero_of_innerSL_self ?_
  rw [W.innerSL_heisenbergCombination hc, h, localInner_zero_left, zero_mul]

/-- **Naming does not depend on the coefficients.** Let `S` be disjoint from its conjugate. The
function `Σ_y c_y ρ(y) 1_{B_S}` names the operator `Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S`. -/
theorem schrodingerOp_schrodingerCombination
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (c : (n → 𝔸ᶠ[E]) →₀ ℂ) :
    W.schrodingerOp s S (W.schrodingerCombination S c) = W.heisenbergCombination s S c := by
  have hg := LinearMap.congr_fun
    (W.schrodingerCombination (n := n) S).exists_comp_comp_eq_self.choose_spec c
  rw [schrodingerOp, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  refine W.heisenbergCombination_eq_zero hc ?_
  rw [map_sub, sub_eq_zero]
  exact hg

/-- Let `S` be disjoint from its conjugate. The Schrödinger translate `ρ(y) 1_{B_S}` of the box
names `ϱ(finVec(e_{S ∪ conj S} y)) P^S`. -/
theorem schrodingerOp_schrodingerAct_indicator
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (y : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.schrodingerOp s S (W.schrodingerAct (indicatorOne S) y
        (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
          fun _ ↦ 1)) f =
      W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.projOn s S f) := by
  have h := W.schrodingerOp_schrodingerCombination (s := s) hc (Finsupp.single y 1)
  rw [schrodingerCombination_single, one_smul] at h
  rw [h, heisenbergCombination_single_apply, one_smul]

/-- Let `S` be disjoint from its conjugate. The box indicator `1_{B_S}` names the vacuum
projection `P^S`. -/
theorem schrodingerOp_indicator
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    W.schrodingerOp s S
        (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator
          fun _ ↦ 1) =
      W.projOn s S := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h := W.schrodingerOp_schrodingerAct_indicator (s := s) hc 0 f
  rwa [schrodingerAct_zero, one_apply_eq_self, projectPlaces_zero, finVec_zero,
    HeisenbergDatum.Representation.zero_apply] at h

/-- **Heisenberg translates of named vectors.** Let `S` be disjoint from its conjugate and `Ψ`
Schwartz–Bruhat above `S`. Then `ϱ(finVec(e_{S ∪ conj S} y)) (Ψ·f) = (ρ(y) Ψ)·f`. -/
theorem dataHeisenbergRep_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (y : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.schrodingerOp s S Ψ f) =
      W.schrodingerOp s S (W.schrodingerAct (indicatorOne S) y Ψ) f := by
  obtain ⟨c, rfl⟩ := W.mem_range_schrodingerCombination hc hΨ
  clear hΨ
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add d d' hd hd' => simp only [map_add, _root_.add_apply, hd, hd']
  | single y' a =>
    have hρ := LinearMap.congr_fun (W.schrodingerAct_mul_schrodingerAct
      (isIdempotentElem_indicatorOne S) hc y y')
      (((integralBox (K := E) (ι := n) S).toAddSubgroup : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
    rw [mul_apply_eq_comp, LinearMap.smul_apply] at hρ
    simp only [schrodingerCombination_single, map_smul, smul_apply, hρ,
      W.schrodingerOp_schrodingerAct_indicator hc,
      W.dataHeisenbergRep_finVec_projectPlaces_apply hc]

/-- **The inner product of named vectors.** Let `S` be disjoint from its conjugate and `Ψ`, `Ψ'`
Schwartz–Bruhat above `S`. Then `⟨Ψ·f, Ψ'·f'⟩ = ⟨Ψ, Ψ'⟩_S · ⟨P^S f, P^S f'⟩`, for the local inner
product `⟨Ψ, Ψ'⟩_S` of `IsDedekindDomain.FiniteAdeleRing.localInner` with the Haar measure giving
`Ôⁿ` mass one. -/
theorem innerSL_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ Ψ' : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (hΨ' : IsSchwartzBruhatAbove S Ψ')
    (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL (W.schrodingerOp s S Ψ f) (W.schrodingerOp s S Ψ' f') =
      localInner S (finiteVectorMeasure (𝓞 E) E n) Ψ Ψ' *
        ReproducingModel.innerSL (W.projOn s S f) (W.projOn s S f') := by
  obtain ⟨c, rfl⟩ := W.mem_range_schrodingerCombination hc hΨ
  obtain ⟨c', rfl⟩ := W.mem_range_schrodingerCombination hc hΨ'
  rw [W.schrodingerOp_schrodingerCombination hc, W.schrodingerOp_schrodingerCombination hc,
    W.innerSL_heisenbergCombination hc]

end TauCeti.WeilData
