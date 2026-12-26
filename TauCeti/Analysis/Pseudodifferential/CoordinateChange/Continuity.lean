/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Chart
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Topology
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Extension
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Pseudodifferential.Quantization.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.ClosedGraph
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Complete
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Evaluation

/-!
# The change of coordinates of symbols as a continuous linear map

Let `κ` be a diffeomorphism from an open set of `ℝⁿ` onto another, for instance the transition map
between two charts of a manifold, and let `φ`, `ψ` be cutoffs with compact supports in the source of
`κ`. For a symbol `a` of order `m` the transported operator

`u ↦ φ · Op(a) ((ψ u) ∘ κ⁻¹) ∘ κ`,

with `(ψ u) ∘ κ⁻¹` extended by `0` off the target of `κ`, is `Op(b)` for a symbol `b` of order `m`
(`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq`).
This symbol is unique, since a symbol is determined by its quantization. This file studies `b` as a
function of `a`, the **change of coordinates** `TauCeti.Symbol.coordinateChangeCLM`, and proves that
the whole transformation law is continuous in the seminorm topologies of the symbols:

* `a ↦ b` is a continuous linear map from the symbols of order `m` to themselves;
* so is each term `a ↦ φ Tₖ(a)` of the expansion `b ∼ ∑ₖ φ Tₖ(a)`, from the symbols of order `m` to
  those of order `m - k` (`TauCeti.Symbol.coordinateChangeTermCLM`), where `Tₖ(a)` is
  `TauCeti.kuranishiTerm κ ψ a k`;
* so is **every remainder** `a ↦ b - ∑_{k < N} φ Tₖ(a)`, from the symbols of order `m` to those of
  order `m - N` (`TauCeti.Symbol.coordinateChangeRemainderCLM`). The continuity of `a ↦ b` in the
  class of order `m` says nothing about the remainders in the smaller class of order `m - N`.

Explicitly, the constants in the estimates of the remainder after `N` terms are finite sums of
seminorms of `a` (`TauCeti.Symbol.exists_norm_mixedDeriv_coordinateChangeCLM_sub_le`):

`|∂_x^α ∂_ξ^β (b - ∑_{k < N} φ Tₖ(a))(x, ξ)| ≤ C (∑ᵢ pᵢ(a)) ⟨ξ⟩^(m - N - |β|)`

for `x` in a compact set, with `C` and the finitely many seminorms `pᵢ` independent of `a`. So a
continuous family of symbols, such as a homotopy of symbols or a parameter-dependent symbol, stays
continuous under changes of coordinates together with its complete expansion.

For classical symbols, `TauCeti.ClassicalSymbol.coordinateChangeCLM` is continuous in the finer
topology of the classical symbols, which controls the homogeneous terms and the remainders of the
classical expansion.

As operations on symbols, changes of coordinates commute with the inclusions of orders, preserve
smoothing symbols and asymptotic sums, and compose: changing coordinates by `κ₂` and then by `κ₁` is
the change of coordinates by `κ₂ ∘ κ₁`, with the products of the cutoffs, as an exact identity of
symbols (`TauCeti.Symbol.coordinateChangeCLM_coordinateChangeCLM`). For the transition
maps of three charts of a manifold this is their cocycle property.

## The argument

The continuity comes from the closed graph theorem, in the form of the automatic continuity theorems
of `TauCeti.Analysis.Pseudodifferential.Symbol.Topology.ClosedGraph`: a linear map between the
Fréchet spaces of symbols is continuous as soon as the values of the coefficients, or of the
quantized operators, are.

* For `b`, the value at `x` of the transported operator is `φ(x) (Op(a) v)(κ x)`, which is
  continuous in `a` for a fixed `v`.
* The value of `Tₖ(a)` at `(x, ξ)` is a combination of derivatives of the Kuranishi amplitude of `a`
  at `(x, x, ξ)`. Near `x`, `κ` agrees with a diffeomorphism of the whole space, for which the
  Kuranishi amplitude is `c · (a ∘ θ)` with `c` and `θ` smooth and independent of `a`
  (`TauCeti.exists_contDiff_forall_kuranishiCoefficient_eq`), so these derivatives are continuous
  in `a` (`TauCeti.Symbol.continuous_iteratedFDerivAlong_smul_comp`).
* The values of the remainders are then continuous in `a`, and the remainders are symbols of order
  `m - N` by the complete expansion.

## Main definitions

* `TauCeti.Symbol.coordinateChangeCLM`, `TauCeti.ClassicalSymbol.coordinateChangeCLM`: the change of
  coordinates of symbols and of classical symbols.
* `TauCeti.Symbol.coordinateChangeTermCLM`, `TauCeti.Symbol.coordinateChangeRemainderCLM`: the terms
  and the remainders of its expansion.

## Main results

* `TauCeti.Symbol.quantizeSchwartzValue_coordinateChangeCLM`,
  `TauCeti.Symbol.coefficient_eq_coefficient_coordinateChangeCLM`: the change of coordinates of `a`
  is the only symbol whose quantization is the transported operator.
* `TauCeti.Symbol.isAsymptoticSum_coordinateChangeCLM`: its complete expansion.
* `TauCeti.Symbol.exists_norm_mixedDeriv_coordinateChangeCLM_sub_le`: the estimates of the
  remainders, uniform in the symbol.
* `TauCeti.Symbol.coordinateChangeCLM_coordinateChangeCLM`: changes of coordinates compose.
* `TauCeti.Symbol.IsAsymptoticSum.coordinateChangeCLM`,
  `TauCeti.Symbol.IsSmoothing.coordinateChangeCLM`: asymptotic sums and smoothing symbols are
  preserved.
* `TauCeti.ClassicalSymbol.coefficient_principal_coordinateChangeCLM`: the principal symbol
  transforms by the cotangent map.
* `TauCeti.Symbol.continuous_kuranishiTerm`, `TauCeti.kuranishiTerm_add_right`,
  `TauCeti.kuranishiTerm_smul_right`: the terms `Tₖ(a)` at a point are linear and continuous in `a`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.17 and Definition 18.1.20.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.15.
-/

public section

noncomputable section

open Filter Set Topology
open TopologicalSpace (Compacts)
open scoped ContDiff SchwartzMap Distributions

namespace TauCeti

variable {n : ℕ} {m m' : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)}

/-! ### The terms of the expansion as functions of the symbol -/

section Terms

/-- At a point `x` of the source of `κ`, the `k`-th term of the change of coordinates is a sum of
iterated derivatives of `q ↦ c(q) f(θ(q))`, with a smooth weight `c` and a smooth substitution `θ`
that do not depend on the coefficient `f`. -/
private theorem exists_contDiff_forall_kuranishiTerm_eq (hκ : ContDiffOn ℝ ∞ κ κ.source)
    (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {x : CoordinateSpace n} (hx : x ∈ κ.source) (ξ : CoordinateSpace n) (k : ℕ) :
    ∃ (c : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n → ℝ)
      (θ : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n →
        CoordinateSpace n × CoordinateSpace n), ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ θ ∧
      ∀ f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W,
        kuranishiTerm κ ψ f k (x, ξ) = ((-Complex.I) ^ k / k.factorial) • ∑ w : Fin k → Fin n,
          iteratedFDerivAlong ℝ (amplitudeDirections [] (List.ofFn w) (List.ofFn w))
            (fun q ↦ c q • f (θ q)) (x, x, ξ) := by
  -- Near `x`, `κ` agrees with a global diffeomorphism `κ'`, whose Kuranishi amplitudes are smooth.
  obtain ⟨N, hN, hxN, -, κ', hκ'c, -, hκ'Φ, hNκ⟩ :=
    κ.exists_eqOn_homeomorph_isUnit_hadamardFactor hκ hκ' le_top hx
  obtain ⟨c, θ, hc, hθ, h⟩ :=
    exists_contDiff_forall_kuranishiCoefficient_eq (V := V) (W := W) hκ'c hκ'Φ hψ
  refine ⟨c, θ, hc, hθ, fun f ↦ ?_⟩
  have hev : (κ : CoordinateSpace n → CoordinateSpace n) =ᶠ[𝓝 x] κ' :=
    eventually_of_mem (hN.mem_nhds hxN) fun y hy ↦ (hNκ hy).symm
  rw [(hev.kuranishiCoefficient ψ f ξ).kuranishiTerm_eq k, kuranishiTerm_apply, h f]

/-- The terms `Tₖ(f)` of the change of coordinates by a diffeomorphism `κ` between open sets are
additive in the smooth coefficient `f`, at the points of the source of `κ`. -/
theorem kuranishiTerm_add_right (hκ : ContDiffOn ℝ ∞ κ κ.source)
    (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f g : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) {x : CoordinateSpace n} (hx : x ∈ κ.source)
    (ξ : CoordinateSpace n) :
    kuranishiTerm κ ψ (f + g) k (x, ξ) =
      kuranishiTerm κ ψ f k (x, ξ) + kuranishiTerm κ ψ g k (x, ξ) := by
  obtain ⟨c, θ, hc, hθ, h⟩ :=
    exists_contDiff_forall_kuranishiTerm_eq (V := V) (W := W) hκ hκ' hψ hx ξ k
  have hfg : (fun q ↦ c q • (f + g) (θ q)) =
      (fun q ↦ c q • f (θ q)) + fun q ↦ c q • g (θ q) := funext fun q ↦ by simp
  rw [h, h, h, hfg, ← smul_add, ← Finset.sum_add_distrib]
  exact congrArg _ <| Finset.sum_congr rfl fun w _ ↦ congrFun
    (iteratedFDerivAlong_add (hc.smul (hf.comp hθ)) (hc.smul (hg.comp hθ)) _ (by simp)) _

/-- The terms `Tₖ(f)` of the change of coordinates by a diffeomorphism `κ` between open sets are
homogeneous in the smooth coefficient `f`, at the points of the source of `κ`. -/
theorem kuranishiTerm_smul_right (hκ : ContDiffOn ℝ ∞ κ κ.source)
    (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : ℂ)
    {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    {x : CoordinateSpace n} (hx : x ∈ κ.source) (ξ : CoordinateSpace n) :
    kuranishiTerm κ ψ (z • f) k (x, ξ) = z • kuranishiTerm κ ψ f k (x, ξ) := by
  obtain ⟨c, θ, hc, hθ, h⟩ :=
    exists_contDiff_forall_kuranishiTerm_eq (V := V) (W := W) hκ hκ' hψ hx ξ k
  have hzf : (fun q ↦ c q • (z • f) (θ q)) = z • fun q ↦ c q • f (θ q) :=
    funext fun q ↦ by simp [smul_comm z]
  rw [h, h, hzf, smul_comm z, Finset.smul_sum (r := z)]
  exact congrArg _ <| Finset.sum_congr rfl fun w _ ↦ congrFun
    (iteratedFDerivAlong_const_smul (hc.smul (hf.comp hθ)) z _ (by simp)) _

/-- The terms `Tₖ(a)` of the change of coordinates by a diffeomorphism `κ` between open sets depend
continuously on the symbol `a`, at each point of the source of `κ`. -/
theorem Symbol.continuous_kuranishiTerm (hκ : ContDiffOn ℝ ∞ κ κ.source)
    (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : ℕ)
    {x : CoordinateSpace n} (hx : x ∈ κ.source) (ξ : CoordinateSpace n) :
    Continuous fun a : Symbol n V W m ↦ kuranishiTerm κ ψ a.coefficient k (x, ξ) := by
  obtain ⟨c, θ, hc, hθ, h⟩ :=
    exists_contDiff_forall_kuranishiTerm_eq (V := V) (W := W) hκ hκ' hψ hx ξ k
  simp only [h]
  exact (continuous_finsetSum _ fun w _ ↦
    Symbol.continuous_iteratedFDerivAlong_smul_comp hc hθ _ _).const_smul
      ((-Complex.I) ^ k / k.factorial : ℂ)

end Terms

variable [CompleteSpace V] [CompleteSpace W] (hκ : ContDiffOn ℝ ∞ κ κ.source)
  (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target) (φ ψ : 𝓓(⟨κ.source, κ.open_source⟩, ℝ))

namespace Symbol

/-! ### The change of coordinates -/

include hκ' in
/-- Two symbols, possibly of different orders, are equal if they both quantize to the operator
`u ↦ F v`, for a function `F` of the transported input `v = (ψ u) ∘ κ⁻¹`. -/
private theorem coefficient_eq_of_forall_transport {b : Symbol n V W m} {b' : Symbol n V W m'}
    {F : 𝓢(CoordinateSpace n, V) → CoordinateSpace n → W}
    (hb : ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y ∈ κ.source, v (κ y) = ψ y • u y) →
      (∀ z ∉ κ.target, v z = 0) → ∀ x, F v x = quantizeSchwartzValue b.coefficient u x)
    (hb' : ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y ∈ κ.source, v (κ y) = ψ y • u y) →
      (∀ z ∉ κ.target, v z = 0) → ∀ x, F v x = quantizeSchwartzValue b'.coefficient u x) :
    b.coefficient = b'.coefficient :=
  coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦
    let ⟨v, hv, hv0⟩ := exists_schwartzMap_apply_eq_smul hκ' ψ.contDiff ψ.hasCompactSupport
      ψ.tsupport_subset u
    (hb u v hv hv0 x).symm.trans (hb' u v hv hv0 x)

include hκ hκ' in
/-- The transported operators `u ↦ φ · Op(a) ((ψ u) ∘ κ⁻¹) ∘ κ` have symbols depending linearly and
continuously on `a`. The symbol exists by the change of coordinates between open sets and is unique,
hence linear in `a`; the values of the transported operator depend continuously on `a`, so the
closed graph theorem applies. -/
private theorem exists_coordinateChangeCLM : ∃ L : Symbol n V W m →L[ℂ] Symbol n V W m,
    ∀ (a : Symbol n V W m) (u v : 𝓢(CoordinateSpace n, V)),
      (∀ y ∈ κ.source, v (κ y) = ψ y • u y) → (∀ z ∉ κ.target, v z = 0) → ∀ x,
        φ x • quantizeSchwartzValue a.coefficient v (κ x) =
          quantizeSchwartzValue (L a).coefficient u x := by
  choose b _ _ _ hb using fun a : Symbol n V W m ↦
    a.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq κ hκ hκ'
      φ.contDiff φ.hasCompactSupport φ.tsupport_subset ψ.contDiff ψ.hasCompactSupport
      ψ.tsupport_subset
  let L : Symbol n V W m →ₗ[ℂ] Symbol n V W m :=
    { toFun := b
      map_add' a a' := Symbol.ext <| coefficient_eq_of_forall_transport hκ' ψ (hb (a + a'))
        fun u v hv hv0 x ↦ by
          simp only [coefficient_add, quantizeSchwartzValue_coefficient_add, smul_add,
            hb a u v hv hv0, hb a' u v hv hv0]
      map_smul' c a := Symbol.ext <| coefficient_eq_of_forall_transport hκ' ψ (hb (c • a))
        fun u v hv hv0 x ↦ by
          simp only [coefficient_smul, quantizeSchwartzValue_smul_left, RingHom.id_apply,
            ← hb a u v hv hv0]
          exact smul_comm _ _ _ }
  refine ⟨⟨L, continuous_of_forall_continuous_quantizeSchwartzValue L fun u _ x ↦ ?_⟩, hb⟩
  obtain ⟨v, hv, hv0⟩ := exists_schwartzMap_apply_eq_smul hκ' ψ.contDiff ψ.hasCompactSupport
    ψ.tsupport_subset u
  exact ((continuous_quantizeSchwartzValue_apply v (κ x)).const_smul (φ x)).congr
    fun a ↦ hb a u v hv hv0 x

/-- **The change of coordinates of symbols**, as a continuous linear map. For a diffeomorphism `κ`
from an open set of `ℝⁿ` onto another and cutoffs `φ`, `ψ` with compact supports in the source of
`κ`, it sends a symbol `a` of order `m` to the symbol of order `m` of the transported operator
`u ↦ φ · Op(a) ((ψ u) ∘ κ⁻¹) ∘ κ`
(`TauCeti.Symbol.quantizeSchwartzValue_coordinateChangeCLM`). -/
def coordinateChangeCLM : Symbol n V W m →L[ℂ] Symbol n V W m :=
  (exists_coordinateChangeCLM hκ hκ' φ ψ).choose

/-- **The quantization of a change of coordinates** is the transported operator:
`Op(b) u = φ · Op(a) v ∘ κ` for the change of coordinates `b` of `a`, where `v` is `(ψ u) ∘ κ⁻¹` on
the target of `κ` and `0` off it. Such a Schwartz function `v` exists for every `u`
(`TauCeti.exists_schwartzMap_apply_eq_smul`). -/
theorem quantizeSchwartzValue_coordinateChangeCLM (a : Symbol n V W m)
    {u v : 𝓢(CoordinateSpace n, V)} (hv : ∀ y ∈ κ.source, v (κ y) = ψ y • u y)
    (hv0 : ∀ z ∉ κ.target, v z = 0) (x : CoordinateSpace n) :
    quantizeSchwartzValue (coordinateChangeCLM hκ hκ' φ ψ a).coefficient u x =
      φ x • quantizeSchwartzValue a.coefficient v (κ x) :=
  ((exists_coordinateChangeCLM hκ hκ' φ ψ).choose_spec a u v hv hv0 x).symm

/-- **Uniqueness of the change of coordinates.** A symbol `b`, of any order, whose quantization is
the transported operator `u ↦ φ · Op(a) ((ψ u) ∘ κ⁻¹) ∘ κ` has the coefficient of the change of
coordinates of `a`. -/
theorem coefficient_eq_coefficient_coordinateChangeCLM {a : Symbol n V W m} {b : Symbol n V W m'}
    (hb : ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y ∈ κ.source, v (κ y) = ψ y • u y) →
      (∀ z ∉ κ.target, v z = 0) → ∀ x,
        φ x • quantizeSchwartzValue a.coefficient v (κ x) =
          quantizeSchwartzValue b.coefficient u x) :
    b.coefficient = (coordinateChangeCLM hκ hκ' φ ψ a).coefficient :=
  coefficient_eq_of_forall_transport hκ' ψ hb fun _ _ hv hv0 x ↦
    (quantizeSchwartzValue_coordinateChangeCLM hκ hκ' φ ψ a hv hv0 x).symm

/-- The change of coordinates only depends on the coefficient of a symbol, and not on its order. -/
theorem coefficient_coordinateChangeCLM_congr {a : Symbol n V W m} {a' : Symbol n V W m'}
    (h : a.coefficient = a'.coefficient) :
    (coordinateChangeCLM hκ hκ' φ ψ a).coefficient =
      (coordinateChangeCLM hκ hκ' φ ψ a').coefficient :=
  coefficient_eq_coefficient_coordinateChangeCLM hκ hκ' φ ψ fun _ _ hv hv0 x ↦ by
    rw [quantizeSchwartzValue_coordinateChangeCLM hκ hκ' φ ψ a hv hv0, h]

/-- The change of coordinates commutes with the inclusions of orders. -/
theorem coordinateChangeCLM_inclusion (h : m ≤ m') (a : Symbol n V W m) :
    coordinateChangeCLM hκ hκ' φ ψ (inclusion h a) =
      inclusion h (coordinateChangeCLM hκ hκ' φ ψ a) :=
  Symbol.ext <| (coefficient_coordinateChangeCLM_congr hκ hκ' φ ψ (coefficient_inclusion h a)).trans
    (coefficient_inclusion h _).symm

/-- The change of coordinates of a smoothing symbol is smoothing. -/
theorem IsSmoothing.coordinateChangeCLM {a : Symbol n V W m} (ha : a.IsSmoothing) :
    (Symbol.coordinateChangeCLM hκ hκ' φ ψ a).IsSmoothing :=
  isSmoothing_iff.2 fun m' ↦
    let ⟨_, ha'⟩ := isSmoothing_iff.1 ha m'
    ⟨_, coefficient_coordinateChangeCLM_congr hκ hκ' φ ψ ha'⟩

/-- The change of coordinates of a symbol vanishes at the positions where the output cutoff `φ`
does. -/
theorem coefficient_coordinateChangeCLM_of_eq_zero (a : Symbol n V W m) {x : CoordinateSpace n}
    (hx : φ x = 0) (ξ : CoordinateSpace n) :
    (coordinateChangeCLM hκ hκ' φ ψ a).coefficient (x, ξ) = 0 := by
  obtain ⟨C, hC⟩ :=
    (coordinateChangeCLM hκ hκ' φ ψ a).exists_norm_coefficient_le {x} isCompact_singleton
  refine eq_zero_of_forall_quantizeSchwartzValue_eq_zero (continuous_coefficient_slice _ x)
    (hC x rfl) (fun u _ ↦ ?_) ξ
  obtain ⟨v, hv, hv0⟩ := exists_schwartzMap_apply_eq_smul hκ' ψ.contDiff ψ.hasCompactSupport
    ψ.tsupport_subset u
  rw [quantizeSchwartzValue_coordinateChangeCLM hκ hκ' φ ψ a hv hv0, hx, zero_smul]

/-- The change of coordinates of a symbol has compact spatial support, in the support of the output
cutoff `φ`. -/
theorem hasCompactSpatialSupport_coordinateChangeCLM (a : Symbol n V W m) :
    (coordinateChangeCLM hκ hκ' φ ψ a).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_iff.2 ⟨tsupport φ, φ.hasCompactSupport.isCompact, fun _ hx ξ ↦
    coefficient_coordinateChangeCLM_of_eq_zero hκ hκ' φ ψ a (image_eq_zero_of_notMem_tsupport hx) ξ⟩

/-- **The change of coordinates of an asymptotic sum** is the asymptotic sum of the changes of
coordinates. -/
theorem IsAsymptoticSum.coordinateChangeCLM {m : ℕ → ℝ} {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} (h : b.IsAsymptoticSum a) :
    (coordinateChangeCLM hκ hκ' φ ψ b).IsAsymptoticSum
      fun j ↦ coordinateChangeCLM hκ hκ' φ ψ (a j) :=
  h.map_of_inclusion (fun _ ↦ (Symbol.coordinateChangeCLM hκ hκ' φ ψ).toLinearMap)
    fun hμ c ↦ coordinateChangeCLM_inclusion hκ hκ' φ ψ hμ c

/-- **Changes of coordinates compose.** Changing coordinates by `κ₂` with the cutoffs `φ₂`, `ψ₂` and
then by `κ₁` with the cutoffs `φ₁`, `ψ₁` is the change of coordinates by `κ₂ ∘ κ₁` with the cutoffs
`φ₁ · (φ₂ ∘ κ₁)` and `ψ₁ · (ψ₂ ∘ κ₁)`. This is an identity of symbols, with no smoothing error. -/
theorem coordinateChangeCLM_coordinateChangeCLM
    {κ₁ κ₂ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)}
    (hκ₁ : ContDiffOn ℝ ∞ κ₁ κ₁.source) (hκ₁' : ContDiffOn ℝ ∞ κ₁.symm κ₁.target)
    (hκ₂ : ContDiffOn ℝ ∞ κ₂ κ₂.source) (hκ₂' : ContDiffOn ℝ ∞ κ₂.symm κ₂.target)
    (hκ : ContDiffOn ℝ ∞ (κ₁.trans κ₂) (κ₁.trans κ₂).source)
    (hκ' : ContDiffOn ℝ ∞ (κ₁.trans κ₂).symm (κ₁.trans κ₂).target)
    (φ₁ ψ₁ : 𝓓(⟨κ₁.source, κ₁.open_source⟩, ℝ)) (φ₂ ψ₂ : 𝓓(⟨κ₂.source, κ₂.open_source⟩, ℝ))
    (φ ψ : 𝓓(⟨(κ₁.trans κ₂).source, (κ₁.trans κ₂).open_source⟩, ℝ))
    (hφ : ∀ x, φ x = φ₁ x * φ₂ (κ₁ x)) (hψ : ∀ x, ψ x = ψ₁ x * ψ₂ (κ₁ x)) (a : Symbol n V W m) :
    coordinateChangeCLM hκ₁ hκ₁' φ₁ ψ₁ (coordinateChangeCLM hκ₂ hκ₂' φ₂ ψ₂ a) =
      coordinateChangeCLM hκ hκ' φ ψ a := by
  refine Symbol.ext <| coefficient_eq_coefficient_coordinateChangeCLM hκ hκ' φ ψ
    fun u v hv hv0 x ↦ ?_
  -- The input `w = (ψ₁ u) ∘ κ₁⁻¹` of the intermediate operator, for which `v = (ψ₂ w) ∘ κ₂⁻¹`.
  obtain ⟨w, hw, hw0⟩ := exists_schwartzMap_apply_eq_smul hκ₁' ψ₁.contDiff ψ₁.hasCompactSupport
    ψ₁.tsupport_subset u
  have hvw : ∀ z ∈ κ₂.source, v (κ₂ z) = ψ₂ z • w z := fun z hz ↦ by
    by_cases hzt : z ∈ κ₁.target
    · have hy : κ₁.symm z ∈ (κ₁.trans κ₂).source := by
        simpa [κ₁.right_inv hzt] using ⟨κ₁.map_target hzt, hz⟩
      have hvz := hv _ hy
      have hwz := hw _ (κ₁.map_target hzt)
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, κ₁.right_inv hzt, hψ,
        κ₁.right_inv hzt] at hvz
      rw [κ₁.right_inv hzt] at hwz
      rw [hvz, hwz, smul_smul, mul_comm]
    · rw [hw0 z hzt, smul_zero]
      exact hv0 _ fun h ↦ hzt (by simpa [κ₂.left_inv hz] using h.2)
  have hvw0 : ∀ z ∉ κ₂.target, v z = 0 := fun z hz ↦ hv0 z fun h ↦ hz h.1
  rw [quantizeSchwartzValue_coordinateChangeCLM hκ₁ hκ₁' φ₁ ψ₁ _ hw hw0,
    quantizeSchwartzValue_coordinateChangeCLM hκ₂ hκ₂' φ₂ ψ₂ a hvw hvw0, smul_smul, ← hφ]
  rfl

/-! ### The expansion and its remainders -/

/-- **The terms of the change of coordinates**, as continuous linear maps: the symbol
`φ(x) Tₖ(a)(x, ξ)` of order `m - k`, for the `k`-th term `Tₖ(a)` of the expansion
(`TauCeti.kuranishiTerm`). -/
def coordinateChangeTermCLM (k : ℕ) : Symbol n V W m →L[ℂ] Symbol n V W (m - k) :=
  clmOfCoefficient
    { toFun a := fun p ↦ φ p.1 • kuranishiTerm κ ψ a.coefficient k p
      map_add' a b := funext fun ⟨x, ξ⟩ ↦ by
        by_cases hx : φ x = 0
        · simp [hx]
        · simp only [coefficient_add, Pi.add_apply, ← smul_add]
          rw [kuranishiTerm_add_right hκ hκ' ψ.contDiff a.contDiff_coefficient
            b.contDiff_coefficient k (φ.tsupport_subset (subset_tsupport _ hx)) ξ]
      map_smul' c a := funext fun ⟨x, ξ⟩ ↦ by
        by_cases hx : φ x = 0
        · simp [hx]
        · simp only [coefficient_smul, Pi.smul_apply, RingHom.id_apply]
          rw [kuranishiTerm_smul_right hκ hκ' ψ.contDiff c a.contDiff_coefficient k
            (φ.tsupport_subset (subset_tsupport _ hx)) ξ, smul_comm] }
    (fun a ↦
      let ⟨_, t, ht, _⟩ :=
        a.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq κ hκ hκ'
          φ.contDiff φ.hasCompactSupport φ.tsupport_subset ψ.contDiff ψ.hasCompactSupport
          ψ.tsupport_subset
      ⟨t k, funext fun p ↦ ht k p.1 p.2⟩)
    fun ⟨x, ξ⟩ ↦ by
      by_cases hx : φ x = 0
      · simpa [hx] using continuous_const
      · exact (continuous_kuranishiTerm hκ hκ' ψ.contDiff k
          (φ.tsupport_subset (subset_tsupport _ hx)) ξ).const_smul (φ x)

@[simp]
theorem coefficient_coordinateChangeTermCLM (k : ℕ) (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (coordinateChangeTermCLM hκ hκ' φ ψ k a).coefficient p =
      φ p.1 • kuranishiTerm κ ψ a.coefficient k p := by
  simp [coordinateChangeTermCLM]

/-- **The complete expansion of the change of coordinates**: the change of coordinates of `a` is an
asymptotic sum of the terms `φ Tₖ(a)` of orders `m - k`. -/
theorem isAsymptoticSum_coordinateChangeCLM (a : Symbol n V W m) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m - k)
      (inclusion (by simp) (coordinateChangeCLM hκ hκ' φ ψ a))
      fun k ↦ coordinateChangeTermCLM hκ hκ' φ ψ k a := by
  obtain ⟨b, t, ht, hbt, hb⟩ :=
    a.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq κ hκ hκ'
      φ.contDiff φ.hasCompactSupport φ.tsupport_subset ψ.contDiff ψ.hasCompactSupport
      ψ.tsupport_subset
  rw [← Symbol.ext (coefficient_eq_coefficient_coordinateChangeCLM hκ hκ' φ ψ hb)]
  convert hbt using 2 with k
  exact Symbol.ext <| funext fun p ↦ by simp [← ht]

/-- **The remainders of the change of coordinates**, as continuous linear maps: for every `N`, the
remainder `b - ∑_{k < N} φ Tₖ(a)` after `N` terms of the expansion of the change of coordinates `b`
of `a` is a symbol of order `m - N` depending continuously on the symbol `a` of order `m`. -/
def coordinateChangeRemainderCLM (N : ℕ) : Symbol n V W m →L[ℂ] Symbol n V W (m - N) :=
  clmOfCoefficient
    { toFun a := (coordinateChangeCLM hκ hκ' φ ψ a).coefficient -
        ∑ k ∈ Finset.range N, (coordinateChangeTermCLM hκ hκ' φ ψ k a).coefficient
      map_add' a b := by
        simp only [map_add, coefficient_add, Finset.sum_add_distrib]
        abel
      map_smul' c a := by
        simp only [map_smul, coefficient_smul, ← Finset.smul_sum, ← smul_sub, RingHom.id_apply] }
    (fun a ↦
      let ⟨r, hr⟩ := isAsymptoticSum_iff.1 (isAsymptoticSum_coordinateChangeCLM hκ hκ' φ ψ a) N
      ⟨r, by simpa using hr.symm⟩)
    fun p ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_apply]
      exact ((continuous_coefficient_apply p).comp (coordinateChangeCLM hκ hκ' φ ψ).continuous).sub
        (continuous_finsetSum _ fun k _ ↦ (continuous_coefficient_apply p).comp
          (coordinateChangeTermCLM hκ hκ' φ ψ k).continuous)

/-- The coefficient of the remainder after `N` terms of the change of coordinates. -/
theorem coefficient_coordinateChangeRemainderCLM (N : ℕ) (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (coordinateChangeRemainderCLM hκ hκ' φ ψ N a).coefficient p =
      (coordinateChangeCLM hκ hκ' φ ψ a).coefficient p -
        ∑ k ∈ Finset.range N, φ p.1 • kuranishiTerm κ ψ a.coefficient k p := by
  simp [coordinateChangeRemainderCLM]

/-- **Estimates for the remainders of the change of coordinates.** For every `N`, every compact set
`K` and all words `α`, `β`, there are finitely many seminorms of symbols of order `m` and a constant
`C` such that, for every symbol `a` of order `m` with change of coordinates `b`,

`|∂_x^α ∂_ξ^β (b - ∑_{k < N} φ Tₖ(a))(x, ξ)| ≤ C (∑ᵢ pᵢ(a)) ⟨ξ⟩^(m - N - |β|)`

for `x ∈ K` and all `ξ`. The case `N = 0` is the estimate of the change of coordinates itself. -/
theorem exists_norm_mixedDeriv_coordinateChangeCLM_sub_le (N : ℕ) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) :
    ∃ (s : Finset (Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m), ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β (fun p ↦ (coordinateChangeCLM hκ hκ' φ ψ a).coefficient p -
            ∑ k ∈ Finset.range N, φ p.1 • kuranishiTerm κ ψ a.coefficient k p) x ξ‖ ≤
          C * (∑ i ∈ s, Symbol.seminorm i.1 i.2.1 i.2.2 a) *
            (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨s, C, hC, h⟩ :=
    exists_seminorm_apply_le_sum (coordinateChangeRemainderCLM (V := V) (W := W) (m := m)
      hκ hκ' φ ψ N) K α β
  refine ⟨s, C, hC, fun a x hx ξ ↦ ?_⟩
  simp only [← coefficient_coordinateChangeRemainderCLM]
  exact (le_seminorm K α β _ hx ξ).trans (mul_le_mul_of_nonneg_right (h a) (by positivity))

end Symbol

/-! ### Classical symbols -/

namespace ClassicalSymbol

include hκ hκ' in
/-- The change of coordinates of a classical symbol is classical. -/
private theorem exists_toSymbol_eq_coordinateChangeCLM (a : ClassicalSymbol n V W m) :
    ∃ b : ClassicalSymbol n V W m,
      b.toSymbol = Symbol.coordinateChangeCLM hκ hκ' φ ψ a.toSymbol ∧
        ∀ x ξ, b.principal.coefficient (x, ξ) = (φ x * ψ x) • a.principal.coefficient
          (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ) :=
  let ⟨b, hb, hop⟩ := a.exists_smul_quantizeSchwartzValue_comp_eq κ hκ hκ' φ.contDiff
    φ.hasCompactSupport φ.tsupport_subset ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
  ⟨b, Symbol.ext (Symbol.coefficient_eq_coefficient_coordinateChangeCLM hκ hκ' φ ψ hop), hb⟩

/-- **The change of coordinates of classical symbols**, as a continuous linear map for the topology
of the classical symbols: every homogeneous term and every remainder of the classical expansion of
the transformed symbol depends continuously on the homogeneous terms and the remainders of the
symbol. Its full symbol is the change of coordinates `TauCeti.Symbol.coordinateChangeCLM`. -/
def coordinateChangeCLM : ClassicalSymbol n V W m →L[ℂ] ClassicalSymbol n V W m :=
  let L : ClassicalSymbol n V W m →ₗ[ℂ] ClassicalSymbol n V W m :=
    { toFun a := (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ a).choose
      map_add' a b := ClassicalSymbol.ext <|
        (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ (a + b)).choose_spec.1.trans <| by
          rw [toSymbol_add, toSymbol_add, map_add,
            (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ a).choose_spec.1,
            (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ b).choose_spec.1]
      map_smul' c a := ClassicalSymbol.ext <|
        (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ (c • a)).choose_spec.1.trans <| by
          rw [RingHom.id_apply, toSymbol_smul, toSymbol_smul, map_smul,
            (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ a).choose_spec.1] }
  { L with
    cont := continuous_of_forall_continuous_coefficient L fun p ↦
      ((Symbol.continuous_coefficient_apply p).comp
        ((Symbol.coordinateChangeCLM hκ hκ' φ ψ).continuous.comp continuous_toSymbol)).congr
        fun a ↦ by
          rw [Function.comp_apply, Function.comp_apply,
            ← (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ a).choose_spec.1]
          rfl }

/-- The full symbol of the change of coordinates of a classical symbol is the change of coordinates
of its full symbol. -/
@[simp]
theorem toSymbol_coordinateChangeCLM (a : ClassicalSymbol n V W m) :
    (coordinateChangeCLM hκ hκ' φ ψ a).toSymbol =
      Symbol.coordinateChangeCLM hκ hκ' φ ψ a.toSymbol :=
  (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ a).choose_spec.1

/-- **The principal symbol transforms by the cotangent map**:
`σ(b)(x, ξ) = φ(x) ψ(x) σ(a)(κ x, (Dκ(x)*)⁻¹ ξ)` for the change of coordinates `b` of `a`. -/
@[simp]
theorem coefficient_principal_coordinateChangeCLM (a : ClassicalSymbol n V W m)
    (x ξ : CoordinateSpace n) :
    (coordinateChangeCLM hκ hκ' φ ψ a).principal.coefficient (x, ξ) =
      (φ x * ψ x) • a.principal.coefficient
        (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ) :=
  (exists_toSymbol_eq_coordinateChangeCLM hκ hκ' φ ψ a).choose_spec.2 x ξ

end ClassicalSymbol

end TauCeti
