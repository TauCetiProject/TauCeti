/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace
public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic

/-!
# The Weil representation on the Bargmann space

Let `ℬ` be the Bargmann space of entire functions on `ι → ℂ` (`TauCeti.Fock.bargmannSpace`) and
`𝔟 : 𝓕(ε) → ℬ` the Bargmann map (`TauCeti.Fock.bargmannL2`). The map `𝔟` carries the inner product
`⟨·, ·⟩` of the Fock space to that of `ℬ` and has dense range. So every operator `T` of `𝓕(ε)`
that preserves `⟨·, ·⟩` gives a bounded operator of `ℬ`, the unique one sending `𝔟 v` to `𝔟 (T v)`.

* The Heisenberg operators `ϱ(y)` give operators `ϱ_ℬ(y)` of `ℬ`, which act on entire functions by
  `(ϱ_ℬ(y) F)(z) = exp (∑ i, conj (ζ(y) i) z i - |y|² / 2) F(z - ζ(y))`, where `ζ` is the
  holomorphic coordinate map.
* The Weil operators `ω_ε(u)`, `u ∈ U(ε)`, give a homomorphism `ω_ℬ` from `U(ε)` to the unitary
  operators of `ℬ`: `ω_ℬ(u⁻¹)` is the adjoint of `ω_ℬ(u)` because `ω_ε(u⁻¹)` is the adjoint of
  `ω_ε(u)` for `⟨·, ·⟩`. It is continuous into the unitary group with the strong operator
  topology, since `u ↦ 𝔟 (ω_ε(u) v)` is continuous and the range of `𝔟` is dense.
* `ω_ℬ(u) ϱ_ℬ(y) = ϱ_ℬ(u • y) ω_ℬ(u)`, and the coefficient of `ω_ℬ` at the vacuum `𝔟 e = 1` is
  `⟨1, ω_ℬ(u) 1⟩ = det(u₋₋)⁻¹`, the inverse determinant of the block of `u` on the coordinates of
  sign `-1`.

## Main definitions

* `TauCeti.Fock.bargmannHeisenbergRep`: the Heisenberg operators `ϱ_ℬ(y)` on `ℬ`.
* `TauCeti.Fock.bargmannWeilRep`: the unitary representation `ω_ℬ` of `U(ε)` on `ℬ`.
* `TauCeti.Fock.bargmannWeilStrongUnitary`: `ω_ℬ` with values in `TauCeti.StrongUnitary ℂ ℬ`.

## Main results

* `TauCeti.Fock.bargmannHeisenbergRep_bargmannL2`, `TauCeti.Fock.bargmannWeilRep_bargmannL2`:
  `ϱ_ℬ(y) (𝔟 v) = 𝔟 (ϱ(y) v)` and `ω_ℬ(u) (𝔟 v) = 𝔟 (ω_ε(u) v)`.
* `TauCeti.Fock.representative_bargmannHeisenbergRep`: the action of `ϱ_ℬ(y)` on entire functions.
* `TauCeti.Fock.bargmannWeilRep_bargmannHeisenbergRep`: `ω_ℬ(u) ϱ_ℬ(y) = ϱ_ℬ(u • y) ω_ℬ(u)`.
* `TauCeti.Fock.continuous_bargmannWeilStrongUnitary`,
  `TauCeti.Fock.continuous_bargmannWeilRep_apply`: `ω_ℬ` is strongly continuous; `u ↦ ω_ℬ(u) F`
  is continuous for every `F`.
* `TauCeti.Fock.inner_bargmannL2_vacuum_bargmannWeilRep`: `⟨𝔟 e, ω_ℬ(u) (𝔟 e)⟩ = det(u₋₋)⁻¹`.

## References

* The Bargmann space `ℬ` and the map `𝔟` are those of the module
  `TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace`, whose References give the source of
  the construction; the Weil representation `ω_ε` is that of
  `TauCeti.Analysis.HeisenbergModel.WeilOperators`.
-/

public noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.Fock

open ReproducingModel (innerSL heisenbergRep vacuum innerSL_heisenbergRep innerSL_vacuum)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### Operators of `ℬ` from operators of the Fock space -/

/-- Two bounded operators of the Bargmann space that agree on the range of `𝔟` are equal. -/
private theorem continuousLinearMap_ext_bargmannL2 (ε : ι → ℤˣ)
    {A B : bargmannSpace ι →L[ℂ] bargmannSpace ι}
    (h : ∀ v : FockSpace ε, A (bargmannL2 ε v) = B (bargmannL2 ε v)) : A = B :=
  DFunLike.coe_injective <| denseRange_bargmannL2.equalizer A.continuous B.continuous (funext h)

/-- An operator of the Fock space that preserves `⟨·, ·⟩` preserves the norm of `𝔟 v`. -/
private theorem norm_bargmannL2_eq {T : FockSpace ε →L[ℂ] FockSpace ε}
    (hT : ∀ v, innerSL (T v) (T v) = innerSL v v) (v : FockSpace ε) :
    ‖bargmannL2 ε (T v)‖ = ‖bargmannL2 ε v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_bargmannL2,
    inner_bargmannL2, hT]

variable (ε) in
/-- The continuous extension to `ℬ` of `𝔟 v ↦ 𝔟 (T v)`. When `T` preserves `⟨·, ·⟩` it sends
`𝔟 v` to `𝔟 (T v)` (`extendOp_bargmannL2`). -/
private def extendOp (T : FockSpace ε →L[ℂ] FockSpace ε) :
    bargmannSpace ι →L[ℂ] bargmannSpace ι :=
  ((bargmannL2 ε).comp T.toLinearMap).extendOfNorm (bargmannL2 ε)

/-- The extension of an operator `T` that preserves `⟨·, ·⟩` sends `𝔟 v` to `𝔟 (T v)`. -/
private theorem extendOp_bargmannL2 {T : FockSpace ε →L[ℂ] FockSpace ε}
    (hT : ∀ v, innerSL (T v) (T v) = innerSL v v) (v : FockSpace ε) :
    extendOp ε T (bargmannL2 ε v) = bargmannL2 ε (T v) :=
  LinearMap.extendOfNorm_eq denseRange_bargmannL2
    ⟨1, fun w ↦ by simpa using (norm_bargmannL2_eq hT w).le⟩ v

/-- If `S` is the adjoint of `T` for `⟨·, ·⟩`, the extension of `S` is the adjoint of that of
`T`. -/
private theorem inner_extendOp {T S : FockSpace ε →L[ℂ] FockSpace ε}
    (hT : ∀ v, innerSL (T v) (T v) = innerSL v v) (hS : ∀ v, innerSL (S v) (S v) = innerSL v v)
    (hTS : ∀ v w, innerSL (T v) w = innerSL v (S w)) (f g : bargmannSpace ι) :
    ⟪extendOp ε T f, g⟫_ℂ = ⟪f, extendOp ε S g⟫_ℂ := by
  refine denseRange_bargmannL2 (ε := ε).induction_on
    (p := fun f ↦ ∀ g, ⟪extendOp ε T f, g⟫_ℂ = ⟪f, extendOp ε S g⟫_ℂ) f ?_ (fun v g ↦ ?_) g
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g ↦ isClosed_eq (by fun_prop) (by fun_prop)
  refine denseRange_bargmannL2 (ε := ε).induction_on
    (p := fun g ↦ ⟪extendOp ε T (bargmannL2 ε v), g⟫_ℂ = ⟪bargmannL2 ε v, extendOp ε S g⟫_ℂ) g
    (isClosed_eq (by fun_prop) (by fun_prop)) fun w ↦ ?_
  rw [extendOp_bargmannL2 hT, extendOp_bargmannL2 hS, inner_bargmannL2, inner_bargmannL2, hTS]

/-! ### The Heisenberg operators -/

variable (ε) in
/-- The *Heisenberg operator* `ϱ_ℬ(y)` of the Bargmann space: the bounded operator with
`ϱ_ℬ(y) (𝔟 v) = 𝔟 (ϱ(y) v)` (`TauCeti.Fock.bargmannHeisenbergRep_bargmannL2`). -/
def bargmannHeisenbergRep (y : ι → ℂ) : bargmannSpace ι →L[ℂ] bargmannSpace ι :=
  extendOp ε (heisenbergRep (β := heisenbergDatum ε) (μ := measure ι) (e := gaussian ι) y)

/-- `ϱ_ℬ(y)` extends the Heisenberg operator `ϱ(y)` of the Fock space:
`ϱ_ℬ(y) (𝔟 v) = 𝔟 (ϱ(y) v)`. -/
@[simp]
theorem bargmannHeisenbergRep_bargmannL2 (y : ι → ℂ) (v : FockSpace ε) :
    bargmannHeisenbergRep ε y (bargmannL2 ε v) = bargmannL2 ε (heisenbergRep y v) :=
  extendOp_bargmannL2 (fun w ↦ innerSL_heisenbergRep w w y) v

/-- **The Heisenberg operators on entire functions**: the entire representative of `ϱ_ℬ(y) F` is
`z ↦ exp (∑ i, conj (ζ(y) i) z i - |y|² / 2) F(z - ζ(y))`. -/
theorem representative_bargmannHeisenbergRep (y : ι → ℂ) (f : bargmannSpace ι) (z : ι → ℂ) :
    BargmannSpace.representative (bargmannHeisenbergRep ε y f) z =
      cexp (∑ i, conj (holomorphicCoord ε y i) * z i - (∑ i, (‖y i‖ : ℂ) ^ 2) / 2) *
        BargmannSpace.representative f (z - holomorphicCoord ε y) := by
  simp only [← BargmannSpace.evalCLM_apply]
  refine denseRange_bargmannL2 (ε := ε).induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  rw [bargmannHeisenbergRep_bargmannL2]
  simp only [BargmannSpace.evalCLM_apply, representative_bargmannL2, bargmann_heisenbergRep]

/-! ### The Weil representation -/

/-- The extension of `ω_ε(u)` sends `𝔟 v` to `𝔟 (ω_ε(u) v)`. -/
private theorem extendOp_weilRep_bargmannL2 (u : unitaryGroup ε) (v : FockSpace ε) :
    extendOp ε (weilRep ε u) (bargmannL2 ε v) = bargmannL2 ε (weilRep ε u v) :=
  extendOp_bargmannL2 (fun w ↦ ReproducingModel.innerSL_weilRep _ _ w w _) v

variable (ε) in
/-- The extensions of the Weil operators, as a homomorphism to the bounded operators of `ℬ`. -/
private def bargmannWeilRepCLM : unitaryGroup ε →* bargmannSpace ι →L[ℂ] bargmannSpace ι where
  toFun u := extendOp ε (weilRep ε u)
  map_one' := continuousLinearMap_ext_bargmannL2 ε fun v ↦ by
    rw [extendOp_weilRep_bargmannL2]
    simp
  map_mul' u u' := continuousLinearMap_ext_bargmannL2 ε fun v ↦ by
    rw [extendOp_weilRep_bargmannL2, map_mul]
    simp [ContinuousLinearMap.mul_def, extendOp_weilRep_bargmannL2]

/-- `ω_ℬ(u)` is the extension of `ω_ε(u)`. -/
private theorem bargmannWeilRepCLM_apply (u : unitaryGroup ε) :
    bargmannWeilRepCLM ε u = extendOp ε (weilRep ε u) := (rfl)

/-- The adjoint of `ω_ℬ(u)` is `ω_ℬ(u⁻¹)`. -/
private theorem star_bargmannWeilRepCLM (u : unitaryGroup ε) :
    star (bargmannWeilRepCLM ε u) = bargmannWeilRepCLM ε u⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff,
    bargmannWeilRepCLM_apply, bargmannWeilRepCLM_apply]
  exact inner_extendOp (fun v ↦ ReproducingModel.innerSL_weilRep _ _ v v _)
    (fun v ↦ ReproducingModel.innerSL_weilRep _ _ v v _)
    (fun v w ↦ ReproducingModel.innerSL_weilRep_inv _ u v w _)

variable (ε) in
/-- The *Weil representation* `ω_ℬ` of `U(ε)` on the Bargmann space: the homomorphism to the
unitary operators of `ℬ` with `ω_ℬ(u) (𝔟 v) = 𝔟 (ω_ε(u) v)`
(`TauCeti.Fock.bargmannWeilRep_bargmannL2`). -/
def bargmannWeilRep : unitaryGroup ε →* unitary (bargmannSpace ι →L[ℂ] bargmannSpace ι) :=
  (bargmannWeilRepCLM ε).codRestrict _ fun u ↦ by
    simp [Unitary.mem_iff, star_bargmannWeilRepCLM, ← map_mul]

/-- `ω_ℬ(u)` extends the Weil operator `ω_ε(u)` of the Fock space:
`ω_ℬ(u) (𝔟 v) = 𝔟 (ω_ε(u) v)`. -/
@[simp]
theorem bargmannWeilRep_bargmannL2 (u : unitaryGroup ε) (v : FockSpace ε) :
    (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) (bargmannL2 ε v) =
      bargmannL2 ε (weilRep ε u v) :=
  extendOp_weilRep_bargmannL2 u v

/-- **The Weil operators move the Heisenberg operators**: `ω_ℬ(u) ϱ_ℬ(y) = ϱ_ℬ(u • y) ω_ℬ(u)`. -/
theorem bargmannWeilRep_bargmannHeisenbergRep (u : unitaryGroup ε) (y : ι → ℂ)
    (f : bargmannSpace ι) :
    (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι)
        (bargmannHeisenbergRep ε y f) =
      bargmannHeisenbergRep ε (u • y)
        ((bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) f) := by
  have h := continuousLinearMap_ext_bargmannL2 ε
    (A := (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) ∘L
      bargmannHeisenbergRep ε y)
    (B := bargmannHeisenbergRep ε (u • y) ∘L bargmannWeilRep ε u) fun v ↦ by
      simp [ReproducingModel.weilRep_heisenbergRep]
  exact DFunLike.congr_fun h f

/-! ### Strong continuity -/

variable (ε) in
/-- The Weil representation `ω_ℬ` as a homomorphism to the unitary group of `ℬ` with the strong
operator topology. -/
def bargmannWeilStrongUnitary : unitaryGroup ε →* StrongUnitary ℂ (bargmannSpace ι) :=
  StrongUnitary.mulEquivUnitary.symm.toMonoidHom.comp (bargmannWeilRep ε)

/-- `bargmannWeilStrongUnitary ε u` acts as `ω_ℬ(u)`. -/
@[simp]
theorem bargmannWeilStrongUnitary_apply (u : unitaryGroup ε) (f : bargmannSpace ι) :
    bargmannWeilStrongUnitary ε u f =
      (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) f := by
  simp [bargmannWeilStrongUnitary]

/-- **The Weil representation of `ℬ` is strongly continuous**: `ω_ℬ` is continuous into the
unitary group of `ℬ` with the strong operator topology. -/
theorem continuous_bargmannWeilStrongUnitary : Continuous (bargmannWeilStrongUnitary ε) := by
  -- Orbits of unitaries are tested on the dense range of `𝔟`, where `‖𝔟 w‖ ≤ ‖w‖`.
  have hb : Continuous (bargmannL2 ε) :=
    AddMonoidHomClass.continuous_of_bound (bargmannL2 ε) 1 fun v ↦ by
      simpa using norm_bargmannL2_le v
  refine (StrongUnitary.continuous_iff_forall_continuous_of_dense
    (denseRange_bargmannL2 (ε := ε))).2 fun v ↦ ?_
  simp only [bargmannWeilStrongUnitary_apply, bargmannWeilRep_bargmannL2]
  exact hb.comp (continuous_weilRep.comp (continuous_id.prodMk continuous_const))

/-- Every orbit `u ↦ ω_ℬ(u) F` of the Weil representation of `ℬ` is continuous. -/
theorem continuous_bargmannWeilRep_apply (f : bargmannSpace ι) :
    Continuous fun u : unitaryGroup ε ↦
      (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) f := by
  simpa using StrongUnitary.continuous_iff_forall_continuous.1
    (continuous_bargmannWeilStrongUnitary (ε := ε)) f

/-! ### The vacuum coefficient -/

/-- **The vacuum coefficient of `ω_ℬ`**: `⟨𝔟 e, ω_ℬ(u) (𝔟 e)⟩ = det(u₋₋)⁻¹`, where `u₋₋` is the
block of `u` on the coordinates of sign `-1`. The vector `𝔟 e` is the constant function `1`
(`TauCeti.Fock.representative_bargmannL2`, `TauCeti.Fock.bargmann_vacuum`). -/
theorem inner_bargmannL2_vacuum_bargmannWeilRep (u : unitaryGroup ε) :
    ⟪bargmannL2 ε (vacuum : FockSpace ε),
        (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι)
          (bargmannL2 ε vacuum)⟫_ℂ =
      (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ := by
  rw [bargmannWeilRep_bargmannL2, inner_bargmannL2, innerSL_vacuum, weilRep_vacuum_apply_zero]

end TauCeti.Fock
