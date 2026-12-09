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
* `TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp_eq_smul_swap`:
  `ϱ_f(x) ϱ_f(y) = ψ₀(y* x) · ϱ_f(y) ϱ_f(x)`, for the self-dual character `ψ₀` of `𝔸_f`.
* `TauCeti.WeilData.innerSL_finHeisenbergOp_dataVacuum`: `⟨ϱ_f(y) vac, vac⟩` is the indicator of
  `Ôⁿ` at `y`, and `ϱ_f(y) vac = vac` for `y ∈ Ôⁿ` (`TauCeti.WeilData.finHeisenbergOp_dataVacuum`).

## Attribution

The space of data and its operators correspond to `New.𝒮`, `New.Space.ϱ`, `New.Space.vacElem`,
`New.Space.integrated`, `New.Space.finHeisenbergOp` and `New.Space.projReal` in
`src/Lib/Weil/Construction/AdelicRepresentation.lean` and to `New.Space.finitePart` in
`src/Lib/Weil/Construction/VacuumProjections.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). The statements and proofs here, through the
identification of the adelic datum with the product of its infinite and finite parts, were
written independently. The laws of the finite Heisenberg operators are ported from
`New.Space.finHeisenbergOp_vacElem` and its neighbours in
`src/Lib/Weil/Construction/VacuumProjections.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from grh-lean).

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
    Circle.coe_mul_conj_self, one_mul]

/-- **The finite Heisenberg operators represent `Ôⁿ`**: `ϱ_f(x) ϱ_f(y) = ϱ_f(x + y)` for integral
vectors `x` and `y`. -/
theorem finHeisenbergOp_finHeisenbergOp_of_mem (s : n → ℤˣ) {x y : n → 𝔸ᶠ[E]}
    (hx : x ∈ piIntegralAdeles (𝓞 E) E n) (hy : y ∈ piIntegralAdeles (𝓞 E) E n)
    (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) = W.finHeisenbergOp s (x + y) f := by
  rw [mem_piIntegralAdeles] at hx hy
  -- the semicharacter is additive on `Ôⁿ`
  simp only [finHeisenbergOp_apply, map_smul, HeisenbergDatum.Representation.apply_apply,
    adelicHeisenbergDatum_finVec_finVec, finiteDatum_apply, smul_smul, finVec_add,
    W.semichar_add_of_forall_mem hx hy, Circle.coe_mul]
  ring_nf

/-- **Twisted commutation of the finite Heisenberg operators**:
`ϱ_f(x) ϱ_f(y) = ψ₀(y* x) · ϱ_f(y) ϱ_f(x)`, where `y* x = Σ_i conj y_i x_i`. -/
theorem finHeisenbergOp_finHeisenbergOp_eq_smul_swap (s : n → ℤˣ) (x y : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) =
      (W.selfDualAddChar (star y ⬝ᵥ x) : ℂ) • W.finHeisenbergOp s y (W.finHeisenbergOp s x f) := by
  have hswap := (W.finiteDatum n).apply_mul_apply_swap x y
  simp only [finHeisenbergOp_apply, map_smul, HeisenbergDatum.Representation.apply_apply,
    adelicHeisenbergDatum_finVec_finVec, smul_smul, ← W.finiteDatum_sq]
  rw [add_comm (W.finVec y) (W.finVec x)]
  congr 1
  -- `ψ₀(y* x) = β_f(x, y)²`, and one copy of `β_f(x, y)` cancels `β_f(y, x)` by `hswap`
  calc _ = (W.semichar x * W.semichar y * W.finiteDatum n x y : ℂ) *
        (W.finiteDatum n x y * W.finiteDatum n y x) := by rw [hswap, mul_one]; ring
    _ = _ := by ring

open scoped Classical in
/-- **The vacuum coefficient**: `⟨ϱ_f(y) vac, vac⟩` is `1` if `y ∈ Ôⁿ` and `0` otherwise. -/
theorem innerSL_finHeisenbergOp_dataVacuum (s : n → ℤˣ) (y : n → 𝔸ᶠ[E]) :
    ReproducingModel.innerSL (W.finHeisenbergOp s y (W.dataVacuum s)) (W.dataVacuum s) =
      if y ∈ piIntegralAdeles (𝓞 E) E n then 1 else 0 := by
  classical
  -- `⟨ϱ(finVec y) vac, vac⟩` is the value of the vacuum at `finVec y`, which is `semi(y)` on
  -- `Ôⁿ` and `0` off it.
  have hval : W.dataVacuum s (W.finVec y) = W.finiteVacuum n y := by
    rw [dataVacuum_apply, finVec_eq_coordEquiv, W.adelicVacuum_coordEquiv,
      (Fock.isVacuum_gaussian (ε := Fock.blockSign (InfinitePlace E) s)).apply_zero, one_mul]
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

/-- The finite part is the span of the finite Heisenberg translates of the vacuum. -/
theorem finitePart_def (s : n → ℤˣ) :
    W.finitePart s = Submodule.span ℂ
      (Set.range fun z : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s z (W.dataVacuum s)) :=
  (rfl)

/-- The finite Heisenberg translates of the vacuum lie in the finite part. -/
theorem finHeisenbergOp_vacuum_mem_finitePart (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) :
    W.finHeisenbergOp s z (W.dataVacuum s) ∈ W.finitePart s :=
  Submodule.subset_span ⟨z, rfl⟩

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

end WeilData

end TauCeti
