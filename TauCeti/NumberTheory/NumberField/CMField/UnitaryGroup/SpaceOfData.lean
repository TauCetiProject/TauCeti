/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Model
public import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The Banach space of data of a hermitian space

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, let `n` be a finite set and
let `s` be signs on `n`. The *space of data* `𝒮(V)` of a hermitian space `V` of signature `s` is
the reproducing model of the adelic Heisenberg datum `β_s` for the adelic vacuum and the measure
`μ` of the real and finite coordinates: the Banach space of integrable functions on
`𝔸^n = E_∞^n × 𝔸_f^n` reproduced by `β_s(y, x) · vac(x − y)`, with the `L¹` norm. It depends on
the space `V` only through its signature `s`.

The adelic vacuum is a vacuum for `β_s` and `μ`: in the real and finite coordinates
`(y, z) ↦ (κ y, α z)` the datum, the vacuum and the measure all split as products of their Fock
and finite parts, so the adelic datum is the orthogonal sum of the Fock datum of the signs
`(w, i) ↦ s_i` and the finite datum `β_f`, and the vacuum is the product of the Gaussian and the
finite vacuum.

## Main definitions

* `TauCeti.WeilData.adelicVacuum`: the adelic vacuum, read on `E_∞^n × 𝔸_f^n`.
* `TauCeti.WeilData.adelicOrthogonalSum`: the adelic datum as the orthogonal sum of the Fock
  datum and the finite datum along the real and finite coordinates.
* `TauCeti.WeilData.adelicVacuum_ne_zero_iff`: the adelic vacuum is supported on the vectors whose
  finite part lies in `α Ô^n`.
* `TauCeti.WeilData.norm_adelicVacuum_of_mem`: there it has the absolute value of the Gaussian
  `exp(−π Σ_{i,w} Im Φ_w(j) |x_{i,w}|²)`.
* `TauCeti.WeilData.isVacuum_adelicVacuum`: the adelic vacuum is a vacuum for `β_s` and `μ`.
* `TauCeti.WeilData.spaceOfData`: the space of data `𝒮(V)`.
* `TauCeti.WeilData.dataVacuum`, `TauCeti.WeilData.dataHeisenbergRep`: the vacuum vector and the
  Heisenberg representation of the space of data.
* `TauCeti.WeilData.finHeisenbergOp`, `TauCeti.WeilData.finitePart`: the finite Heisenberg
  operators `ϱ_f(z) = semi(z) · ϱ(finVec z)` and the finite part `𝒮_f(V)`, the span of the
  vectors `ϱ_f(z) vac`.
* `TauCeti.WeilData.realIntegrated`, `TauCeti.WeilData.projReal`: the real insertion
  `v ⊗ f = ∫ v(y) · ϱ(realVec y) f dμ_∞(y)` and the real projection `pr_∞ f = e_∞ ⊗ f`.

## Main results

* `TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp_of_mem`: `ϱ_f(x) ϱ_f(y) = ϱ_f(x + y)` for
  `x, y ∈ Ôⁿ`, and `TauCeti.WeilData.innerSL_finHeisenbergOp`: the operators `ϱ_f(z)` are
  unitary.
* `TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp_of_star_dotProduct_mem`:
  the operators at `x` and `y` compose to the operator at `x + y` when `y* x` is integral.
* `TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp_eq_smul_swap`:
  `ϱ_f(x) ϱ_f(y) = ψ₀(y* x) · ϱ_f(y) ϱ_f(x)`, for the self-dual character `ψ₀` of `𝔸_f`.
* `TauCeti.WeilData.selfDualAddChar_eq_one_of_innerSL_ne_zero`: if `ϱ_f(y)` fixes `f` and `u` and
  `⟨ϱ_f(e) f, u⟩ ≠ 0`, then `ψ₀(e* y) = 1`.
* `TauCeti.WeilData.innerSL_finHeisenbergOp_dataVacuum`: `⟨ϱ_f(y) vac, vac⟩` is the indicator of
  `Ôⁿ` at `y`, and `ϱ_f(y) vac = vac` for `y ∈ Ôⁿ` (`TauCeti.WeilData.finHeisenbergOp_dataVacuum`).
* `TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp`: `ϱ_f(x) ϱ_f(y)` is a scalar multiple of
  `ϱ_f(x + y)`, so `ϱ_f(z) vac` is a scalar multiple of `ϱ_f(z + w) vac` for `w ∈ Ôⁿ`
  (`TauCeti.WeilData.finHeisenbergOp_dataVacuum_eq_smul_add`).
* `TauCeti.WeilData.innerSL_finHeisenbergOp_rep_dataVacuum`,
  `TauCeti.WeilData.span_finHeisenbergOp_rep_dataVacuum`: for representatives `r(q)` of
  `𝔸_fⁿ / Ôⁿ`, the vectors `ϱ_f(r(q)) vac` are orthonormal and span the finite part `𝒮_f(V)`.
* `TauCeti.WeilData.dataHeisenbergRep_finVec_dataHeisenbergRep_finVec`:
  `ϱ(finVec x) ϱ(finVec y) = β_f(x, y) ϱ(finVec (x + y))`.
* `TauCeti.WeilData.finHeisenbergOp_mem_span`: the span of the finite translates `ϱ_f(x) f` of a
  datum `f` is stable under every `ϱ_f(z)`; `TauCeti.WeilData.span_dataHeisenbergRep_finVec`: it
  is also the span of the translates `ϱ(finVec x) f`.
* `TauCeti.WeilData.finitePart_le_span_dataHeisenbergRep_finVec`: if the vacuum lies in the span
  of the finite translates of a datum `f`, then so does all of `𝒮_f(V)`.
* `TauCeti.WeilData.finHeisenbergOp_mem_finitePart`,
  `TauCeti.WeilData.dataHeisenbergRep_finVec_mem_finitePart`,
  `TauCeti.WeilData.projReal_eq_self_of_mem_finitePart`: `𝒮_f(V)` is stable under every `ϱ_f(z)`
  and every `ϱ(finVec z)`, and `pr_∞ f = f` for `f ∈ 𝒮_f(V)`.
* `TauCeti.WeilData.projReal_apply_coordEquiv`: `(pr_∞ f)(κ y, α z) = e_∞(y) · f(0, α z)`.
* `TauCeti.WeilData.map_projReal_eq_integral_realVec`, `TauCeti.WeilData.projReal_projReal`:
  `T (pr_∞ f) = ∫ e(y) T(ϱ(realVec y) f) dμ_∞(y)` for bounded `T`, and `pr_∞` is idempotent.
* `TauCeti.WeilData.dataHeisenbergRep_realIntegrated`:
  `ϱ(x) (v ⊗ f) = ϱ(κ⁻¹ x_∞) v ⊗ ϱ(0, x_f) f`.
* `TauCeti.WeilData.dataVacuum_apply_zero`: the vacuum vector takes the value `1` at `0`.

## Attribution

The space of data and its operators correspond to `New.𝒮`, `New.Space.ϱ`, `New.Space.vacElem`,
`New.Space.integrated`, `New.Space.finHeisenbergOp` and `New.Space.projReal` in
`grh/src/Lib/Weil/Construction/AdelicRepresentation.lean` and to `New.Space.finitePart` in
`grh/src/Lib/Weil/Construction/VacuumProjections.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). The statements and proofs here, through the
identification of the adelic datum with the product of its infinite and finite parts, were
written independently. The laws of the finite Heisenberg operators are ported from
`New.Space.finHeisenbergOp_vacElem` and its neighbours, and the laws of the finite part from
`New.Space.finHeisenbergOp_mem_finitePart`, `New.Space.integrated_finHeisenbergOp` and
`New.Space.projReal_eq_self_of_mem_finitePart`, in
`src/Lib/Weil/Construction/VacuumProjections.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from grh-lean). The action of `ϱ(x)` on `v ⊗ f` for `f` fixed by `ϱ(0, x_f)` is adapted
from a step of `New.Space.exists_rho_eq_realHeisenbergOp` in
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` of the same repository. The orthonormality and
span of the translates of the vacuum by representatives are ported from
`New.Space.dataInner_finHeisenbergOp_rep_vacElem` and
`New.Space.span_finHeisenbergOp_rep_vacElem` in
`grh/src/Lib/Weil/Construction/VacuumProjections.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision 72fead102f663d5c7a407964a13dc0cf9d977207).
`projReal_projReal` and `map_projReal_eq_integral_realVec` are steps of
`New.Space.Splitting.IsAdapted.omega_projReal_of_isMixedLaw` and
`New.Space.Splitting.IsAdapted.map_apply_omega_projReal_eq_integral` in
`src/Lib/Weil/MixedModel/RealTheta.lean` of the community repository at `bc0e48a9c6`.
`selfDualAddChar_eq_one_of_innerSL_ne_zero` is adapted from
`New.SiegelWeil.selfDualAddChar_eq_one_of_dataInner_ne_zero` in
`src/Lib/SiegelWeil/RallisInner/DualDatum.lean` of the community repository at `bc0e48a9c6`.
`finitePart_le_span_dataHeisenbergRep_finVec` is adapted from
`New.Parameters.finitePart_le_span_translates` in `src/New/Derivatives/Vacuum/IntegralVacuum.lean`
of the community repository at `bc0e48a9c6`.
`dataVacuum_apply_zero` is a step of the Gaussian datum in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of the community repository at `bc0e48a9c6`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open NumberField.InfinitePlace.Completion MeasureTheory Measure Matrix
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*}

namespace TauCeti

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The adelic vacuum on `E_∞^n × 𝔸_f^n` -/

variable (n) in
/-- The **adelic vacuum** on `𝔸^n = E_∞^n × 𝔸_f^n`: the vacuum function
`exp(−π Σ_{i,w} Im Φ_w(j) |x_{i,w}|²) · ψ_f(−¼ x_f* x_f)` on `α Ô^n`, and `0` off it, read on the
product of the infinite and finite adeles through `TauCeti.adelicVectorEquiv`. -/
def adelicVacuum (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) : ℂ :=
  W.vacuum (adelicVectorEquiv (𝓞 E) E n x)

omit [DecidableEq n] in
open scoped Classical in
/-- **The adelic vacuum in coordinates**: at `(κ y, α z)` the adelic vacuum is the Gaussian
`exp(−|y|²/2)` of the Fock model times the finite vacuum of `z`. -/
theorem adelicVacuum_coordEquiv (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.adelicVacuum n (W.coordEquiv (y, z)) =
      Fock.gaussian (InfinitePlace E × n) y * W.finiteVacuum n z := by
  rw [adelicVacuum, W.vacuum_adelicVectorEquiv_coordEquiv]
  split_ifs with h
  · rw [W.finiteVacuum_of_mem (mem_piIntegralAdeles.2 h)]
  · rw [W.finiteVacuum_of_notMem (fun hz ↦ h (mem_piIntegralAdeles.1 hz)), mul_zero]

omit [DecidableEq n] in
/-- The adelic vacuum is not zero at `x` exactly when the finite part of `x` lies in `α Ô^n`. -/
theorem adelicVacuum_ne_zero_iff (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.adelicVacuum n x ≠ 0 ↔ W.α⁻¹ • x.2 ∈ piIntegralAdeles (𝓞 E) E n := by
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [W.adelicVacuum_coordEquiv, W.inv_smul_coordEquiv_snd, mul_ne_zero_iff,
    W.finiteVacuum_ne_zero_iff]
  exact and_iff_right (Fock.gaussian_ne_zero _)

omit [DecidableEq n] in
/-- On the vectors whose finite part lies in `α Ô^n` the adelic vacuum has the absolute value of
the Gaussian `exp(−π Σ_{i,w} Im Φ_w(j) |x_{i,w}|²)`. -/
theorem norm_adelicVacuum_of_mem {x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])}
    (hx : W.α⁻¹ • x.2 ∈ piIntegralAdeles (𝓞 E) E n) :
    ‖W.adelicVacuum n x‖ =
      Real.exp (-(π * ∑ i, ∑ w : InfinitePlace E, w W.j * ‖x.1 i w‖ ^ 2)) := by
  rw [adelicVacuum, W.norm_vacuum_of_forall_mem (by simpa [mem_piIntegralAdeles] using hx)]
  simp only [adelicVectorEquiv_apply]

omit [DecidableEq n] in
/-- Off the vectors whose finite part lies in `α Ô^n` the adelic vacuum vanishes. -/
theorem adelicVacuum_eq_zero_of_notMem {x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])}
    (hx : W.α⁻¹ • x.2 ∉ piIntegralAdeles (𝓞 E) E n) : W.adelicVacuum n x = 0 :=
  not_not.1 (mt (W.adelicVacuum_ne_zero_iff x).1 hx)

/-! ### The adelic datum as an orthogonal sum -/

/-- **The adelic Heisenberg datum as an orthogonal sum**: along the real and finite coordinates
`(y, z) ↦ (κ y, α z)`, the adelic datum `β_s` is the orthogonal sum of the Fock datum of the
signs `(w, i) ↦ s_i` and the finite datum `β_f`, and the adelic vacuum is the product of the
Gaussian and the finite vacuum. -/
def adelicOrthogonalSum (s : n → ℤˣ) [DecidableEq (InfinitePlace E)] :
    (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).OrthogonalSum
      (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s)) (W.finiteDatum n)
      (W.adelicVacuum n) (Fock.gaussian (InfinitePlace E × n)) (W.finiteVacuum n) where
  equiv := W.coordEquiv
  apply_equiv_equiv x y := by
    rw [W.adelicHeisenbergDatum_coordEquiv, ← W.finiteDatum_apply]
  vacuum_equiv x := W.adelicVacuum_coordEquiv x.1 x.2

/-- The identification underlying the orthogonal sum of the adelic datum is the real and finite
coordinate equivalence `(y, z) ↦ (κ y, α z)`. -/
@[simp]
theorem adelicOrthogonalSum_equiv (s : n → ℤˣ) [DecidableEq (InfinitePlace E)] :
    (W.adelicOrthogonalSum s).equiv = W.coordEquiv :=
  (rfl)

/-- **The adelic vacuum is a vacuum** for the adelic Heisenberg datum `β_s` and the measure `μ`
of the real and finite coordinates: it is the product of the Gaussian vacuum of the Fock datum
and the finite vacuum of the finite datum, along the orthogonal sum of the two data. -/
instance isVacuum_adelicVacuum (s : n → ℤˣ) :
    (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).IsVacuum
      (W.vacuumMeasure n) (W.adelicVacuum n) :=
  by
  classical
  rw [W.vacuumMeasure_def]
  exact (W.adelicOrthogonalSum s).isVacuum Fock.isVacuum_gaussian
    W.isVacuum_finiteVectorMeasure

/-! ### The space of data -/

/-- The **space of data** `𝒮(V)` of a hermitian space `V` of signature `s`: the reproducing
model of the adelic Heisenberg datum `β_s` for the adelic vacuum and the measure `μ`, that is,
the Banach space of integrable functions on `𝔸^n` reproduced by `β_s(y, x) · vac(x − y)` with
the `L¹` norm. It depends on `V` only through the signs `s`. -/
abbrev spaceOfData (s : n → ℤˣ) : Type _ :=
  ReproducingModel (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s)
    (W.vacuumMeasure n) (W.adelicVacuum n)

/-- The **vacuum vector** of the space of data: the adelic vacuum, as a vector of `𝒮(V)`. -/
def dataVacuum (s : n → ℤˣ) : W.spaceOfData s :=
  ReproducingModel.vacuum

/-- The vacuum vector of the space of data is the adelic vacuum function. -/
@[simp]
theorem dataVacuum_apply (s : n → ℤˣ) (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.dataVacuum s x = W.adelicVacuum n x :=
  ReproducingModel.vacuum_apply x

/-- The vacuum vector of the space of data is the reproducing model's vacuum vector:
`dataVacuum` is defined to be it. -/
theorem dataVacuum_eq (s : n → ℤˣ) :
    W.dataVacuum s = ReproducingModel.vacuum
      (β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s)
      (μ := W.vacuumMeasure n) (e := W.adelicVacuum n) :=
  (rfl)

/-- **The reproducing property at the vacuum**: `⟨vac, u⟩ = u 0`. -/
@[simp]
theorem innerSL_dataVacuum (s : n → ℤˣ) (u : W.spaceOfData s) :
    ReproducingModel.innerSL (W.dataVacuum s) u = u 0 := by
  rw [dataVacuum_eq, ReproducingModel.innerSL_vacuum]

/-- The **vacuum vector of the space of data is nonzero**: it takes the value `1` at `0`. -/
theorem dataVacuum_ne_zero (s : n → ℤˣ) : W.dataVacuum s ≠ 0 :=
  ReproducingModel.vacuum_ne_zero

-- High priority, so that it fires before `dataVacuum_apply` rewrites to `W.adelicVacuum n 0`.
/-- The vacuum vector of the space of data takes the value `1` at `0`. -/
@[simp high]
theorem dataVacuum_apply_zero (s : n → ℤˣ) : W.dataVacuum s 0 = 1 := by
  rw [dataVacuum_eq]
  exact ReproducingModel.vacuum_apply_zero

/-- The **Heisenberg representation** of the adelic Heisenberg datum on the space of data:
`y ↦ ϱ(y)`. -/
def dataHeisenbergRep (s : n → ℤˣ) :
    (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).Representation
      (W.spaceOfData s) :=
  ReproducingModel.heisenbergRep

/-- The Heisenberg representation on the space of data acts by the kernel times the translate:
`(ϱ(y) f)(x) = β_s(y, x) · f(x − y)`. -/
@[simp]
theorem dataHeisenbergRep_apply (s : n → ℤˣ) (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.dataHeisenbergRep s y f x =
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s y x * f (x - y) :=
  ReproducingModel.heisenbergRep_apply ..

/-- The Heisenberg representation of the space of data is the reproducing model's
Heisenberg representation: `dataHeisenbergRep` is defined to be it. -/
theorem dataHeisenbergRep_eq (s : n → ℤˣ) :
    W.dataHeisenbergRep s = ReproducingModel.heisenbergRep
      (β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s)
      (μ := W.vacuumMeasure n) (e := W.adelicVacuum n) := by
  rfl

/-- **The reproducing property** of the space of data: `⟨ϱ(a) vac, u⟩ = u a`. -/
@[simp]
theorem innerSL_dataHeisenbergRep_dataVacuum (s : n → ℤˣ)
    (a : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) (u : W.spaceOfData s) :
    ReproducingModel.innerSL (W.dataHeisenbergRep s a (W.dataVacuum s)) u = u a := by
  rw [dataVacuum_eq, dataHeisenbergRep_eq, ReproducingModel.innerSL_heisenbergRep_vacuum]

/-- The adelic Heisenberg datum on two finite vectors is the finite datum:
`β_s(finVec x, finVec y) = β_f(x, y) = ψ₀(½ y* x)`. -/
theorem adelicHeisenbergDatum_finVec_finVec (s : n → ℤˣ) (x y : n → 𝔸ᶠ[E]) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.finVec x) (W.finVec y) =
      W.finiteDatum n x y := by
  classical
  have h := (W.adelicOrthogonalSum s).apply_equiv_equiv (0, x) (0, y)
  rw [adelicOrthogonalSum_equiv, HeisenbergDatum.zero_apply, one_mul] at h
  rwa [W.finVec_eq_coordEquiv, W.finVec_eq_coordEquiv]

/-- **The finite Heisenberg relation**: `ϱ(finVec x) ϱ(finVec y) = β_f(x, y) ϱ(finVec (x + y))`. -/
theorem dataHeisenbergRep_finVec_dataHeisenbergRep_finVec (s : n → ℤˣ) (x y : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.finVec x) (W.dataHeisenbergRep s (W.finVec y) f) =
      (W.finiteDatum n x y : ℂ) • W.dataHeisenbergRep s (W.finVec (x + y)) f := by
  rw [HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_finVec_finVec,
    finVec_add]

/-- The datum `β_s(2y, finVec z)` only sees the finite part of `y`:
`β_s(y + y, finVec z) = ψ₀(z* α⁻¹ y_f)`. -/
theorem adelicHeisenbergDatum_add_self_finVec (s : n → ℤˣ)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) (z : n → 𝔸ᶠ[E]) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (y + y) (W.finVec z) =
      W.selfDualAddChar (star z ⬝ᵥ (W.α⁻¹ • y.2)) := by
  -- Split `y` into its infinite part, which pairs trivially with `finVec z`, and `finVec(α⁻¹ y_f)`.
  set x := W.α⁻¹ • y.2
  have hy : y = (y.1, 0) + W.finVec x := by
    ext1
    · simp [finVec_apply]
    · simp [finVec_apply, x]
  have h_two : algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star z ⬝ᵥ (x + x)) = star z ⬝ᵥ x := by
    rw [dotProduct_add, ← two_mul, ← mul_assoc, ← map_ofNat (algebraMap E 𝔸ᶠ[E]) 2,
      ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
  have h_real : adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
      ((y.1, 0) + (y.1, 0)) (W.finVec z) = 1 := by
    simp [finVec_apply]
  rw [hy, add_add_add_comm, ← finVec_add, HeisenbergDatum.map_add_left, h_real, one_mul,
    adelicHeisenbergDatum_finVec_finVec, finiteDatum_apply, h_two]

/-- The adelic Heisenberg datum is trivial between a real vector and a finite vector. -/
theorem adelicHeisenbergDatum_realVec_finVec (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ)
    (z : n → 𝔸ᶠ[E]) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.realVec y) (W.finVec z) =
      1 := by
  classical
  have h := (W.adelicOrthogonalSum s).apply_equiv_equiv (y, 0) (0, z)
  rw [adelicOrthogonalSum_equiv, HeisenbergDatum.apply_zero, HeisenbergDatum.zero_apply,
    one_mul] at h
  rwa [W.realVec_eq_coordEquiv, W.finVec_eq_coordEquiv]

/-- The Heisenberg operators of a real vector and of a finite vector commute. -/
theorem dataHeisenbergRep_realVec_finVec_comm (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ)
    (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.realVec y) (W.dataHeisenbergRep s (W.finVec z) f) =
      W.dataHeisenbergRep s (W.finVec z) (W.dataHeisenbergRep s (W.realVec y) f) := by
  have h := (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).apply_mul_apply_swap
    (W.realVec y) (W.finVec z)
  rw [adelicHeisenbergDatum_realVec_finVec, one_mul] at h
  rw [HeisenbergDatum.Representation.apply_apply, HeisenbergDatum.Representation.apply_apply,
    adelicHeisenbergDatum_realVec_finVec, h, add_comm]

/-! ### The finite operators and the finite part -/

/-- The **finite Heisenberg operator** `ϱ_f(z) = semi(z) · ϱ(finVec z)` of a finite adelic
vector `z` on the space of data. -/
def finHeisenbergOp (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) :
    W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  (W.semichar z : ℂ) • W.dataHeisenbergRep s (W.finVec z)

/-- The **finite part** `𝒮_f(V)` of the space of data: the linear span (not its closure) of the
vectors `ϱ_f(z) vac`, for `z ∈ 𝔸_f^n`. -/
def finitePart (s : n → ℤˣ) : Submodule ℂ (W.spaceOfData s) :=
  Submodule.span ℂ (Set.range fun z : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s z (W.dataVacuum s))

/-- The finite Heisenberg operator is the semicharacter times the Heisenberg operator of the
finite vector. -/
@[simp]
theorem finHeisenbergOp_apply (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.finHeisenbergOp s z f = (W.semichar z : ℂ) • W.dataHeisenbergRep s (W.finVec z) f := by
  simp [finHeisenbergOp]

/-- The finite Heisenberg operator of the zero vector is the identity. -/
@[simp]
theorem finHeisenbergOp_zero (s : n → ℤˣ) :
    W.finHeisenbergOp s (0 : n → 𝔸ᶠ[E]) = ContinuousLinearMap.id ℂ _ := by
  ext f
  simp [semichar_zero]

/-- The Heisenberg operator of a finite vector is the inverse semicharacter times the finite
Heisenberg operator: `ϱ(finVec z) f = semi(z)⁻¹ · ϱ_f(z) f`. -/
theorem dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp (s : n → ℤˣ) (z : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.finVec z) f =
      (((W.semichar z)⁻¹ : Circle) : ℂ) • W.finHeisenbergOp s z f := by
  rw [finHeisenbergOp_apply, ← Circle.smul_def, ← Circle.smul_def, inv_smul_smul]

/-- A finite Heisenberg operator preserves norms: `‖ϱ_f(z) f‖ = ‖f‖`. -/
theorem norm_finHeisenbergOp_apply (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    ‖W.finHeisenbergOp s z f‖ = ‖f‖ := by
  rw [finHeisenbergOp_apply, norm_smul, Circle.norm_coe, one_mul,
    HeisenbergDatum.Representation.norm_apply]

/-- The finite Heisenberg translates `z ↦ ϱ_f(z) f` of a vector depend continuously on `z`. -/
@[fun_prop]
theorem continuous_finHeisenbergOp_apply (s : n → ℤˣ) (f : W.spaceOfData s) :
    Continuous fun z : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s z f := by
  simp only [finHeisenbergOp_apply]
  exact (continuous_subtypeVal.comp W.continuous_semichar).smul
    ((W.dataHeisenbergRep s).continuous_apply_apply W.continuous_finVec continuous_const)

/-- The finite Heisenberg operators preserve the inner product:
`⟨ϱ_f(z) f, ϱ_f(z) f'⟩ = ⟨f, f'⟩`. -/
theorem innerSL_finHeisenbergOp (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL (W.finHeisenbergOp s z f) (W.finHeisenbergOp s z f') =
      ReproducingModel.innerSL f f' := by
  simp only [finHeisenbergOp_apply, map_smulₛₗ, smul_apply, smul_eq_mul, dataHeisenbergRep_eq,
    ReproducingModel.innerSL_heisenbergRep, ← mul_assoc, RingHom.id_apply,
    Circle.coe_mul_conj, one_mul]

/-- **The composition law of the finite Heisenberg operators**: `ϱ_f(x) ϱ_f(y)` is
`ϱ_f(x + y)` times the scalar `semi(x) semi(y) β_f(x, y) / semi(x + y)`. -/
theorem finHeisenbergOp_finHeisenbergOp (s : n → ℤˣ) (x y : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) =
      ((W.semichar x * W.semichar y / W.semichar (x + y) : Circle) * W.finiteDatum n x y : ℂ) •
        W.finHeisenbergOp s (x + y) f := by
  simp only [finHeisenbergOp_apply, map_smul, dataHeisenbergRep_finVec_dataHeisenbergRep_finVec,
    smul_smul]
  congr 1
  have h := Circle.coe_ne_zero (W.semichar (x + y))
  rw [Circle.coe_div, Circle.coe_mul]
  field_simp

/-- If the finite Hermitian pairing `y* x` is integral, composing the finite Heisenberg
operators at `x` and `y` gives the operator at `x + y`. -/
theorem finHeisenbergOp_finHeisenbergOp_of_star_dotProduct_mem (s : n → ℤˣ)
    {x y : n → 𝔸ᶠ[E]} (hxy : star y ⬝ᵥ x ∈ integralAdeles (𝓞 E) E)
    (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) = W.finHeisenbergOp s (x + y) f := by
  have htrace : algebraMap E 𝔸ᶠ[E] (star W.traceOne) ∈ integralAdeles (𝓞 E) E := by
    rw [algebraMap_star_comm, star_mem_integralAdeles_iff]
    exact W.algebraMap_traceOne_mem_integralAdeles
  have hchar := W.selfDualAddChar_eq_one_of_mem (mul_mem htrace hxy)
  have h := W.semichar_mul_semichar_mul_finiteDatum_mul_semichar x y
  rw [hchar, Circle.coe_one, mul_one, pow_two] at h
  have hscalar := mul_right_cancel₀ (Circle.coe_ne_zero (W.semichar (x + y))) h
  rw [finHeisenbergOp_finHeisenbergOp, Circle.coe_div, Circle.coe_mul, div_mul_eq_mul_div,
    hscalar, div_self (Circle.coe_ne_zero _), one_smul]

/-- The finite Heisenberg operators of two integral vectors compose to the operator of their
sum. -/
theorem finHeisenbergOp_finHeisenbergOp_of_mem (s : n → ℤˣ) {x y : n → 𝔸ᶠ[E]}
    (hx : x ∈ piIntegralAdeles (𝓞 E) E n) (hy : y ∈ piIntegralAdeles (𝓞 E) E n)
    (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) = W.finHeisenbergOp s (x + y) f :=
  W.finHeisenbergOp_finHeisenbergOp_of_star_dotProduct_mem s
    (TauCeti.dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 (mem_piIntegralAdeles.1 hy))
      (mem_piIntegralAdeles.1 hx)) f

/-- **Twisted commutation of the finite Heisenberg operators**:
`ϱ_f(x) ϱ_f(y) = ψ₀(y* x) · ϱ_f(y) ϱ_f(x)`, where `y* x = Σ_i conj y_i x_i`. -/
theorem finHeisenbergOp_finHeisenbergOp_eq_smul_swap (s : n → ℤˣ) (x y : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) =
      (W.selfDualAddChar (star y ⬝ᵥ x) : ℂ) • W.finHeisenbergOp s y (W.finHeisenbergOp s x f) := by
  have hswap := (W.finiteDatum n).apply_mul_apply_swap x y
  simp only [finHeisenbergOp_apply, map_smul, dataHeisenbergRep_finVec_dataHeisenbergRep_finVec,
    smul_smul, ← W.finiteDatum_sq]
  rw [add_comm y x]
  congr 1
  -- `ψ₀(y* x) = β_f(x, y)²`, and one copy of `β_f(x, y)` cancels `β_f(y, x)` by `hswap`
  calc _ = (W.semichar x * W.semichar y * W.finiteDatum n x y : ℂ) *
        (W.finiteDatum n x y * W.finiteDatum n y x) := by rw [hswap, mul_one]; ring
    _ = _ := by ring

/-- **Heisenberg characters at a nonzero inner product**: if `ϱ_f(y)` fixes `f` and `u`, and
`⟨ϱ_f(e) f, u⟩ ≠ 0`, then `ψ₀(e* y) = 1`. -/
theorem selfDualAddChar_eq_one_of_innerSL_ne_zero {s : n → ℤˣ} {e y : n → 𝔸ᶠ[E]}
    {f u : W.spaceOfData s} (hf : W.finHeisenbergOp s y f = f)
    (hu : W.finHeisenbergOp s y u = u)
    (h_ne : ReproducingModel.innerSL (W.finHeisenbergOp s e f) u ≠ 0) :
    W.selfDualAddChar (star e ⬝ᵥ y) = 1 := by
  -- `ϱ_f(y)` multiplies `ϱ_f(e) f` by `ψ₀(e* y)` and preserves the inner product
  have h := W.innerSL_finHeisenbergOp s y (W.finHeisenbergOp s e f) u
  rw [finHeisenbergOp_finHeisenbergOp_eq_smul_swap, hf, hu, map_smulₛₗ,
    smul_apply, smul_eq_mul] at h
  have h_conj := (mul_eq_right₀ h_ne).1 h
  ext
  simpa using congrArg (starRingEnd ℂ) h_conj

open scoped Classical in
/-- **The vacuum coefficient**: `⟨ϱ_f(y) vac, vac⟩` is `1` if `y ∈ Ôⁿ` and `0` otherwise. -/
theorem innerSL_finHeisenbergOp_dataVacuum (s : n → ℤˣ) (y : n → 𝔸ᶠ[E]) :
    ReproducingModel.innerSL (W.finHeisenbergOp s y (W.dataVacuum s)) (W.dataVacuum s) =
      if y ∈ piIntegralAdeles (𝓞 E) E n then 1 else 0 := by
  classical
  -- `⟨ϱ(finVec y) vac, vac⟩` is the value of the vacuum at `finVec y`, which is `semi(y)` on
  -- `Ôⁿ` and `0` off it.
  have hval : W.dataVacuum s (W.finVec y) = W.finiteVacuum n y := by
    rw [dataVacuum_apply, finVec_eq_coordEquiv, W.adelicVacuum_coordEquiv, Fock.gaussian_zero,
      one_mul]
  rw [finHeisenbergOp_apply, map_smulₛₗ, smul_apply, smul_eq_mul,
    innerSL_dataHeisenbergRep_dataVacuum, hval]
  split_ifs with hy
  · rw [W.finiteVacuum_of_mem hy, Circle.conj_coe_mul_self]
  · rw [W.finiteVacuum_of_notMem hy, mul_zero]

/-- The vacuum is fixed by the finite Heisenberg operators of integral vectors:
`ϱ_f(y) vac = vac` for `y ∈ Ôⁿ`. -/
theorem finHeisenbergOp_dataVacuum (s : n → ℤˣ) {y : n → 𝔸ᶠ[E]}
    (hy : y ∈ piIntegralAdeles (𝓞 E) E n) :
    W.finHeisenbergOp s y (W.dataVacuum s) = W.dataVacuum s := by
  -- `ϱ_f(y) vac` and `vac` are unit vectors with `⟨ϱ_f(y) vac, vac⟩ = 1`.
  have hvac : ReproducingModel.innerSL (W.dataVacuum s) (W.dataVacuum s) = 1 := by
    rw [dataVacuum_eq, ReproducingModel.innerSL_vacuum, ReproducingModel.vacuum_apply_zero]
  refine ReproducingModel.eq_of_innerSL_eq_one ?_ hvac ?_
  · rw [W.innerSL_finHeisenbergOp, hvac]
  · simpa [hy] using W.innerSL_finHeisenbergOp_dataVacuum s y

/-- Translating by an integral vector moves a translate of the vacuum only by a scalar:
`ϱ_f(z) vac = (semi(z) semi(w) β_f(z, w) / semi(z + w)) · ϱ_f(z + w) vac` for `w ∈ Ôⁿ`. -/
theorem finHeisenbergOp_dataVacuum_eq_smul_add (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) {w : n → 𝔸ᶠ[E]}
    (hw : w ∈ piIntegralAdeles (𝓞 E) E n) :
    W.finHeisenbergOp s z (W.dataVacuum s) =
      ((W.semichar z * W.semichar w / W.semichar (z + w) : Circle) * W.finiteDatum n z w : ℂ) •
        W.finHeisenbergOp s (z + w) (W.dataVacuum s) := by
  rw [← finHeisenbergOp_finHeisenbergOp, W.finHeisenbergOp_dataVacuum s hw]

/-- The finite part is the span of the finite Heisenberg translates of the vacuum. -/
theorem finitePart_def (s : n → ℤˣ) :
    W.finitePart s = Submodule.span ℂ
      (Set.range fun z : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s z (W.dataVacuum s)) :=
  (rfl)

/-- The finite Heisenberg translates of the vacuum lie in the finite part. -/
theorem finHeisenbergOp_vacuum_mem_finitePart (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) :
    W.finHeisenbergOp s z (W.dataVacuum s) ∈ W.finitePart s :=
  Submodule.subset_span ⟨z, rfl⟩

/-- The vacuum lies in the finite part. -/
theorem dataVacuum_mem_finitePart (s : n → ℤˣ) : W.dataVacuum s ∈ W.finitePart s := by
  simpa [finHeisenbergOp_apply] using W.finHeisenbergOp_vacuum_mem_finitePart s 0

/-- **Spans of finite translates are stable under the finite Heisenberg operators**: if `g` lies
in the span of the finite translates `ϱ_f(x) f`, `x ∈ 𝔸_fⁿ`, of a datum `f`, so does `ϱ_f(z) g`. -/
theorem finHeisenbergOp_mem_span (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) {f g : W.spaceOfData s}
    (hg : g ∈ Submodule.span ℂ (Set.range fun x ↦ W.finHeisenbergOp s x f)) :
    W.finHeisenbergOp s z g ∈ Submodule.span ℂ (Set.range fun x ↦ W.finHeisenbergOp s x f) := by
  refine Submodule.span_le
    (p := (Submodule.span ℂ (Set.range fun x ↦ W.finHeisenbergOp s x f)).comap
      (W.finHeisenbergOp s z).toLinearMap) |>.2 (Set.range_subset_iff.2 fun y ↦ ?_) hg
  -- `ϱ_f(z) ϱ_f(y) f` is a multiple of `ϱ_f(z + y) f`
  simpa only [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    finHeisenbergOp_finHeisenbergOp] using
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (z + y)))

/-- **The finite part is stable under the finite Heisenberg operators**: `ϱ_f(z) f ∈ 𝒮_f(V)` for
`f ∈ 𝒮_f(V)`. This is `TauCeti.WeilData.finHeisenbergOp_mem_span` for the vacuum. -/
theorem finHeisenbergOp_mem_finitePart (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) {f : W.spaceOfData s}
    (hf : f ∈ W.finitePart s) : W.finHeisenbergOp s z f ∈ W.finitePart s := by
  rw [finitePart_def] at hf ⊢
  exact W.finHeisenbergOp_mem_span s z hf

/-- The finite part is stable under the Heisenberg operators of finite vectors:
`ϱ(finVec z) f ∈ 𝒮_f(V)` for `f ∈ 𝒮_f(V)`. -/
theorem dataHeisenbergRep_finVec_mem_finitePart (s : n → ℤˣ) (z : n → 𝔸ᶠ[E])
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    W.dataHeisenbergRep s (W.finVec z) f ∈ W.finitePart s := by
  rw [dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp]
  exact Submodule.smul_mem _ _ (W.finHeisenbergOp_mem_finitePart s z hf)

/-- The finite Heisenberg translates `ϱ_f(y) vac` and `ϱ_f(y') vac` of the vacuum are orthogonal
if `y - y' ∉ Ôⁿ`. -/
theorem innerSL_finHeisenbergOp_dataVacuum_eq_zero (s : n → ℤˣ) {y y' : n → 𝔸ᶠ[E]}
    (h : y - y' ∉ piIntegralAdeles (𝓞 E) E n) :
    ReproducingModel.innerSL (W.finHeisenbergOp s y (W.dataVacuum s))
      (W.finHeisenbergOp s y' (W.dataVacuum s)) = 0 := by
  -- apply the unitary `ϱ_f(-y')`: up to scalars the vectors become `ϱ_f(y - y') vac` and `vac`
  rw [← W.innerSL_finHeisenbergOp s (-y'), finHeisenbergOp_finHeisenbergOp,
    finHeisenbergOp_finHeisenbergOp, neg_add_cancel, neg_add_eq_sub,
    W.finHeisenbergOp_dataVacuum s (zero_mem _)]
  have h0 := W.innerSL_finHeisenbergOp_dataVacuum s (y - y')
  rw [ite_eq_right h] at h0
  simp only [map_smulₛₗ, FunLike.coe_smul, Pi.smul_apply, h0, smul_zero]

open scoped Classical in
/-- **Coefficients of translates of the vacuum**: for finite vectors `Y`, `y`,
`⟨ϱ(finVec Y) vac, ϱ_f(y) ϱ(finVec Y) vac⟩` is `ψ₀(Y* y)` if `y ∈ Ôⁿ` and `0` otherwise. -/
theorem innerSL_dataHeisenbergRep_finVec_dataVacuum_finHeisenbergOp (s : n → ℤˣ) (Y y : n → 𝔸ᶠ[E]) :
    ReproducingModel.innerSL (W.dataHeisenbergRep s (W.finVec Y) (W.dataVacuum s))
        (W.finHeisenbergOp s y (W.dataHeisenbergRep s (W.finVec Y) (W.dataVacuum s))) =
      if y ∈ piIntegralAdeles (𝓞 E) E n then (W.selfDualAddChar (star Y ⬝ᵥ y) : ℂ) else 0 := by
  -- Move `ϱ_f(y)` past `ϱ_f(Y)`, cancel `ϱ_f(Y)` and read off the vacuum coefficient.
  have key : ReproducingModel.innerSL (W.finHeisenbergOp s Y (W.dataVacuum s))
      (W.finHeisenbergOp s y (W.finHeisenbergOp s Y (W.dataVacuum s))) =
        (W.selfDualAddChar (star Y ⬝ᵥ y) : ℂ) *
          if y ∈ piIntegralAdeles (𝓞 E) E n then 1 else 0 := by
    rw [finHeisenbergOp_finHeisenbergOp_eq_smul_swap, map_smul, innerSL_finHeisenbergOp,
      ← ReproducingModel.conj_innerSL, innerSL_finHeisenbergOp_dataVacuum]
    split_ifs <;> simp
  rw [dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp]
  simp only [map_smulₛₗ, _root_.smul_apply, smul_eq_mul, RingHom.id_apply, key, ← mul_assoc]
  split_ifs <;> simp

open scoped Classical in
/-- **The translates of the vacuum by representatives are orthonormal**: if `r` picks a
representative of each class of `𝔸_fⁿ / Ôⁿ`, then `⟨ϱ_f(r q) vac, ϱ_f(r q') vac⟩` is `1` if
`q = q'` and `0` otherwise. -/
theorem innerSL_finHeisenbergOp_rep_dataVacuum (s : n → ℤˣ)
    {r : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n → n → 𝔸ᶠ[E]}
    (hr : ∀ q, (r q : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n) = q)
    (q q' : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n) :
    ReproducingModel.innerSL (W.finHeisenbergOp s (r q) (W.dataVacuum s))
      (W.finHeisenbergOp s (r q') (W.dataVacuum s)) = if q = q' then 1 else 0 := by
  split_ifs with h
  · rw [h, W.innerSL_finHeisenbergOp, dataVacuum_eq, ReproducingModel.innerSL_vacuum,
      ReproducingModel.vacuum_apply_zero]
  · refine W.innerSL_finHeisenbergOp_dataVacuum_eq_zero s fun hmem ↦ h ?_
    rw [← hr q, ← hr q']
    exact QuotientAddGroup.eq_iff_sub_mem.2 hmem

/-- **The translates of the vacuum by representatives span the finite part**: if `r` picks a
representative of each class of `𝔸_fⁿ / Ôⁿ`, the vectors `ϱ_f(r q) vac` span `𝒮_f(V)`. -/
theorem span_finHeisenbergOp_rep_dataVacuum (s : n → ℤˣ)
    {r : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n → n → 𝔸ᶠ[E]}
    (hr : ∀ q, (r q : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n) = q) :
    Submodule.span ℂ (Set.range fun q ↦ W.finHeisenbergOp s (r q) (W.dataVacuum s)) =
      W.finitePart s := by
  rw [finitePart_def]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun q ↦
    Submodule.subset_span ⟨r q, rfl⟩)) (Submodule.span_le.2 ?_)
  -- `ϱ_f(z) vac` is a multiple of `ϱ_f(r z) vac`, since `r z - z ∈ Ôⁿ` fixes the vacuum
  rintro _ ⟨z, rfl⟩
  have hmem : r z - z ∈ piIntegralAdeles (𝓞 E) E n := QuotientAddGroup.eq_iff_sub_mem.1 (hr z)
  have h := W.finHeisenbergOp_dataVacuum_eq_smul_add s z hmem
  rw [add_sub_cancel] at h
  rw [SetLike.mem_coe]
  beta_reduce
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(z : _ ⧸ _), rfl⟩)

/-- The finite translates `ϱ(finVec x) f` and `ϱ_f(x) f`, `x ∈ 𝔸_fⁿ`, of a datum `f` span the
same subspace: they differ by the unit scalars `semi(x)`. -/
theorem span_dataHeisenbergRep_finVec (s : n → ℤˣ) (f : W.spaceOfData s) :
    Submodule.span ℂ (Set.range fun x ↦ W.dataHeisenbergRep s (W.finVec x) f) =
      Submodule.span ℂ (Set.range fun x ↦ W.finHeisenbergOp s x f) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun x ↦ ?_))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun x ↦ ?_))
  · rw [SetLike.mem_coe, dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
  · rw [SetLike.mem_coe, finHeisenbergOp_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))

/-- **The finite part lies in the span of the translates of a datum.** If the vacuum lies in
the span of the finite translates `ϱ(finVec x) f`, `x ∈ 𝔸_fⁿ`, of a datum `f`, then so does the
whole finite part `𝒮_f(V)`, since that span is stable under every `ϱ_f(z)`
(`TauCeti.WeilData.finHeisenbergOp_mem_span`). -/
theorem finitePart_le_span_dataHeisenbergRep_finVec {s : n → ℤˣ} {f : W.spaceOfData s}
    (h : W.dataVacuum s ∈
      Submodule.span ℂ (Set.range fun x ↦ W.dataHeisenbergRep s (W.finVec x) f)) :
    W.finitePart s ≤
      Submodule.span ℂ (Set.range fun x ↦ W.dataHeisenbergRep s (W.finVec x) f) := by
  rw [span_dataHeisenbergRep_finVec] at h ⊢
  rw [finitePart_def, Submodule.span_le, Set.range_subset_iff]
  exact fun z ↦ W.finHeisenbergOp_mem_span s z h

/-- A Heisenberg translate split along the real and finite coordinates:
`ϱ(κ y, α z) f = semi(z)⁻¹ · ϱ(realVec y) ϱ_f(z) f`. -/
theorem dataHeisenbergRep_coordEquiv (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ)
    (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.coordEquiv (y, z)) f =
      (((W.semichar z)⁻¹ : Circle) : ℂ) • W.dataHeisenbergRep s (W.realVec y)
        (W.finHeisenbergOp s z f) := by
  rw [← map_smul, ← dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp,
    HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_realVec_finVec,
    realVec_add_finVec, one_smul]

/-! ### Real insertion -/

/-- The **real insertion**: for `v` in the Fock space of the real coordinates and `f ∈ 𝒮(V)`,
the vector `v ⊗ f = ∫ v(y) · ϱ(realVec y) f dμ_∞(y)`, as a bounded bilinear map. It is the
integrated action of the Fock model along the restriction of the Heisenberg representation of
the space of data to the real summand of the orthogonal sum. -/
def realIntegrated (s : n → ℤˣ) [DecidableEq (InfinitePlace E)] :
    ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
        (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)) →L[ℂ]
      W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  by
  classical
  exact ((W.dataHeisenbergRep s).restrictLeft (W.adelicOrthogonalSum s)).integrated _ _

/-- The **real projection** `pr_∞ f = e_∞ ⊗ f`: the real insertion of the Gaussian `e_∞`, the
vacuum vector of the Fock space of the real coordinates. -/
def projReal (s : n → ℤˣ) : W.spaceOfData s →L[ℂ] W.spaceOfData s := by
  classical
  exact (W.realIntegrated s) ReproducingModel.vacuum

/-- Restricting the Heisenberg representation of the reproducing model of the space of
data to the real summand of the orthogonal-sum splitting acts along the real vectors:
the restriction at a real coordinate `y` is the Heisenberg operator at `realVec y`.
The representation of the space of data `TauCeti.WeilData.dataHeisenbergRep` is defined
to be this reproducing model's representation, so this one statement serves both. It
carries no global `@[simp]` tag: the more general
`HeisenbergDatum.Representation.restrictLeft_apply` already rewrites the left-hand side
in a full `simp`, so the lemma is used through targeted `simp only` at its consumers
instead. -/
theorem heisenbergRep_restrictLeft_adelicOrthogonalSum_apply (s : n → ℤˣ)
    [DecidableEq (InfinitePlace E)] (y : InfinitePlace E × n → ℂ) (f : W.spaceOfData s) :
    (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)) y f =
      W.dataHeisenbergRep s (W.realVec y) f := by
  ext x
  rw [HeisenbergDatum.Representation.restrictLeft_apply, ReproducingModel.heisenbergRep_apply,
    ← W.dataHeisenbergRep_apply, adelicOrthogonalSum_equiv, coordEquiv_apply, finCoord_apply,
    smul_zero, ← realVec_apply]

/-- The real insertion is the integrated action, along the real summand of the
orthogonal-sum splitting, of the reproducing model's Heisenberg representation:
`v ⊗ f = ∫ v(y) · ϱ (φ (y, 0)) f dμ_∞(y)`. This is the definition of `realIntegrated`
once the decidability instance it is built under is the classical one, as in
`projReal_apply`. -/
theorem realIntegrated_eq_restrictLeft_integrated (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.realIntegrated s v f =
      (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)).integrated
        (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)) v f := by
  obtain rfl : ‹DecidableEq (InfinitePlace E)› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The real insertion is the integral of the Heisenberg translates along the real vectors:
`(v ⊗ f) = ∫ y, v(y) · ϱ(realVec y) f dμ_∞(y)`. -/
theorem realIntegrated_apply (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.realIntegrated s v f =
      ∫ y, v y • W.dataHeisenbergRep s (W.realVec y) f ∂(Fock.measure (InfinitePlace E × n)) := by
  rw [W.realIntegrated_eq_restrictLeft_integrated,
    HeisenbergDatum.Representation.integrated_apply]
  congr 1
  ext y
  simp only [W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply]

/-- Applying a bounded operator `T` to the real insertion `v ⊗ f` gives the integral
along the real vectors of the operator applied to the Heisenberg translates of `f`:
`T (v ⊗ f) = ∫ y, v y • T (ϱ (realVec y) f) dμ_∞(y)`, where `ϱ` is the Heisenberg
representation of the space of data. -/
theorem map_realIntegrated_eq_integral_realVec (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s)
    (T : W.spaceOfData s →L[ℂ] X) :
    T (W.realIntegrated s v f) =
      ∫ y, v y • T (W.dataHeisenbergRep s (W.realVec y) f)
        ∂(Fock.measure (InfinitePlace E × n)) := by
  have h := (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)).map_integrated
    (μ := Fock.measure (InfinitePlace E × n)) (e := Fock.gaussian (InfinitePlace E × n)) T v f
  simp only [W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply] at h
  rw [W.realIntegrated_eq_restrictLeft_integrated]
  exact h

/-- The real projection is the real insertion of the Gaussian vacuum of the Fock space of the
real coordinates: `pr_∞ f = e_∞ ⊗ f`. -/
@[simp]
theorem projReal_apply (s : n → ℤˣ) [DecidableEq (InfinitePlace E)] (f : W.spaceOfData s) :
    W.projReal s f = W.realIntegrated s ReproducingModel.vacuum f := by
  obtain rfl : ‹DecidableEq (InfinitePlace E)› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- Applying a bounded operator `T` to the real projection gives the Gaussian integral along the
real vectors of `T` applied to the Heisenberg translates of `f`:
`T (pr_∞ f) = ∫ y, e(y) • T (ϱ (realVec y) f) dμ_∞(y)`, for `T` with values in a Banach space. -/
theorem map_projReal_eq_integral_realVec (s : n → ℤˣ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : W.spaceOfData s →L[ℂ] X) (f : W.spaceOfData s) :
    T (W.projReal s f) =
      ∫ y, Fock.gaussian (InfinitePlace E × n) y • T (W.dataHeisenbergRep s (W.realVec y) f)
        ∂(Fock.measure (InfinitePlace E × n)) := by
  classical
  rw [projReal_apply, map_realIntegrated_eq_integral_realVec]
  simp_rw [ReproducingModel.vacuum_apply]

/-- The real insertion commutes with the finite Heisenberg operators:
`v ⊗ ϱ_f(z) f = ϱ_f(z) (v ⊗ f)`. -/
theorem realIntegrated_finHeisenbergOp (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.realIntegrated s v (W.finHeisenbergOp s z f) =
      W.finHeisenbergOp s z (W.realIntegrated s v f) := by
  rw [realIntegrated_eq_restrictLeft_integrated, realIntegrated_eq_restrictLeft_integrated]
  refine (HeisenbergDatum.Representation.map_integrated_of_intertwines _ _ v f
    fun y f ↦ ?_).symm
  simp only [W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply, finHeisenbergOp_apply,
    map_smul, W.dataHeisenbergRep_realVec_finVec_comm]

/-- The real insertion of a Fock translate `ϱ(y) v` is the real Heisenberg operator of `y`
applied to the real insertion of `v`: `ϱ(y) v ⊗ f = ϱ(realVec y) (v ⊗ f)`. -/
theorem realIntegrated_heisenbergRep (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (y : InfinitePlace E × n → ℂ)
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.realIntegrated s (ReproducingModel.heisenbergRep y v) f =
      W.dataHeisenbergRep s (W.realVec y) (W.realIntegrated s v f) := by
  rw [realIntegrated_eq_restrictLeft_integrated, realIntegrated_eq_restrictLeft_integrated,
    HeisenbergDatum.Representation.integrated_heisenbergRep,
    W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply]

/-- `ϱ(x)` acts on `v ⊗ f` as the Fock translation of `v` by the real coordinates `κ⁻¹ x_∞` of
`x`, tensored with the finite translation of `f` by `x_f`:
`ϱ(x) (v ⊗ f) = ϱ(κ⁻¹ x_∞) v ⊗ ϱ(0, x_f) f`. -/
theorem dataHeisenbergRep_realIntegrated (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.dataHeisenbergRep s x (W.realIntegrated s v f) =
      W.realIntegrated s (ReproducingModel.heisenbergRep (W.realCoord.symm x.1) v)
        (W.dataHeisenbergRep s (0, x.2) f) := by
  conv_lhs => rw [← W.coordEquiv.apply_symm_apply x, coordEquiv_symm_apply]
  rw [dataHeisenbergRep_coordEquiv, ← realIntegrated_finHeisenbergOp, ← map_smul, ← map_smul,
    ← dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, finVec_apply, finCoord_symm_apply,
    smul_inv_smul, realIntegrated_heisenbergRep]

/-- **The values of the real projection**: `(pr_∞ f)(κ y, α z) = e_∞(y) · f(0, α z)`, for the
Gaussian `e_∞` of the Fock model of the real coordinates. -/
theorem projReal_apply_coordEquiv (s : n → ℤˣ) (f : W.spaceOfData s)
    (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.projReal s f (W.coordEquiv (y, z)) =
      Fock.gaussian (InfinitePlace E × n) y * f (W.finVec z) := by
  classical
  rw [projReal_apply, realIntegrated_eq_restrictLeft_integrated,
    (W.adelicOrthogonalSum s).integrated_eq_tmul_restriction
      (μ₂ := finiteVectorMeasure (𝓞 E) E n),
    ← W.adelicOrthogonalSum_equiv s,
    HeisenbergDatum.OrthogonalSum.tmul_apply]
  simp [finVec_eq_coordEquiv]

/-- The real projection fixes the vacuum: `pr_∞ vac = vac`. -/
@[simp]
theorem projReal_dataVacuum (s : n → ℤˣ) : W.projReal s (W.dataVacuum s) = W.dataVacuum s := by
  classical
  refine ReproducingModel.ext fun x ↦ ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [projReal_apply_coordEquiv, dataVacuum_apply, dataVacuum_apply, finVec_eq_coordEquiv,
    adelicVacuum_coordEquiv, adelicVacuum_coordEquiv, Fock.gaussian_zero, one_mul]

/-- On the zero space the real insertion `v ⊗ ·` of a Fock vector `v` is multiplication by
`v 0`. -/
@[simp]
theorem realIntegrated_of_isEmpty [IsEmpty n] [DecidableEq (InfinitePlace E)] {s : n → ℤˣ}
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    W.realIntegrated s v f = v 0 • f := by
  have hf : W.realIntegrated s ReproducingModel.vacuum f = f := by
    rw [← projReal_apply, ReproducingModel.eq_apply_zero_smul_vacuum f, map_smul, ← dataVacuum_eq,
      projReal_dataVacuum]
  conv_lhs => rw [ReproducingModel.eq_apply_zero_smul_vacuum v, map_smul, _root_.smul_apply, hf]

/-- The real projection is idempotent: `pr_∞ (pr_∞ f) = pr_∞ f`. -/
@[simp]
theorem projReal_projReal (s : n → ℤˣ) (f : W.spaceOfData s) :
    W.projReal s (W.projReal s f) = W.projReal s f := by
  refine ReproducingModel.ext fun x ↦ ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [projReal_apply_coordEquiv, projReal_apply_coordEquiv, finVec_eq_coordEquiv,
    projReal_apply_coordEquiv, Fock.gaussian_zero, one_mul, finVec_eq_coordEquiv]

/-- **The real projection fixes the finite part**: `pr_∞ f = f` for `f ∈ 𝒮_f(V)`. -/
theorem projReal_eq_self_of_mem_finitePart (s : n → ℤˣ) {f : W.spaceOfData s}
    (hf : f ∈ W.finitePart s) : W.projReal s f = f := by
  classical
  rw [finitePart_def] at hf
  refine LinearMap.eqOn_span (f := (W.projReal s).toLinearMap) (g := LinearMap.id) ?_ hf
  -- `pr_∞` commutes with `ϱ_f(z)` and fixes the vacuum
  rintro _ ⟨z, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, LinearMap.id_apply]
  rw [projReal_apply, realIntegrated_finHeisenbergOp, ← projReal_apply, projReal_dataVacuum]

end WeilData

end TauCeti
