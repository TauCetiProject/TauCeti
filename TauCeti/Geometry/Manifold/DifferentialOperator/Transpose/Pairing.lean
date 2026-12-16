/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Complex.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing.Integral
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiffMap.FundamentalLemma
import TauCeti.Geometry.Manifold.ContMDiffMap.Integrable
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Transposes of differential operators between vector bundles

Let `M` be a σ-compact Hausdorff manifold without boundary, modelled on a finite-dimensional real
normed space, and let `μ` be a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`) that is finite on compact sets. Let `E`, `F`, `E'` and `F'`
be complex vector bundles over `M`, with `E` and `E'` smooth of finite rank. Consider
fibrewise complex-bilinear pairings
`βE x : E x × E' x → ℂ` and `βF x : F x × F' x → ℂ`, smooth on smooth sections, `βE` being a
perfect pairing at every point (`LinearMap.IsPerfPair`). For the evaluation pairings of `E` and
`F` with their dual bundles, an operator `Q : Γ(F') → Γ(E')` with

`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ`

for all smooth sections `u` of `E` and `v` of `F'` one of which has compact support
(`LinearMap.IsPairingTranspose`) is the usual transpose `Γ(F*) → Γ(E*)` of `P : Γ(E) → Γ(F)`,
through which `P` acts on distributional sections of `E`.

This file shows that every complex differential operator `P : Γ(E) → Γ(F)` of order at most `m`,
in Grothendieck's sense for commutators with multiplication by complex-valued smooth functions,
has such a transpose, which is again a complex differential operator of order at most `m`
(`LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`), and that the transpose is
unique (`LinearMap.IsPairingTranspose.unique`). No compactness of `M` and no metric is assumed.
The transpose is named `LinearMap.pairingTranspose βE βF P μ` (a chosen transpose if there is one,
and `0` otherwise, like `LinearMap.formalTranspose` and `LinearMap.formalAdjoint`); for such `P`
it is a transpose of `P`
(`LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity`) and a complex
differential operator of order at most `m`
(`LinearMap.pairingTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity`), characterised
as the transpose (`LinearMap.pairingTranspose_eq_iff_of_hasSmoothPositiveDensity`), satisfies
integration by parts
(`LinearMap.integral_pairing_eq_integral_pairing_pairingTranspose_of_hasSmoothPositiveDensity`),
does not enlarge supports
(`LinearMap.tsupport_pairingTranspose_apply_subset_of_hasSmoothPositiveDensity`) and is additive
(`LinearMap.pairingTranspose_add_of_hasSmoothPositiveDensity`).

For general measures the transpose relation is compatible with zero, negation and scalar
multiplication (`LinearMap.IsPairingTranspose.zero`, `.neg`, `.smul`). If the operators and their
transposes preserve compact support and both pairings are integrable whenever one input has
compact support, transposes also add and satisfy the commutator identity
(`LinearMap.IsPairingTranspose.add`, `.smulCommutator`).

For locality, uniqueness and the order bound, `M` may have boundary and `μ` may be any locally
finite Borel measure positive on every nonempty open set. If `βE` is continuous on smooth sections
and nondegenerate in its second argument, transposes are unique and inherit locality
(`LinearMap.IsPairingTranspose.tsupport_apply_subset`). The named transpose then respects zero,
negation and scalar multiplication (`LinearMap.pairingTranspose_zero`,
`LinearMap.pairingTranspose_neg`, `LinearMap.pairingTranspose_smul`). If also `βF` is integrable on
smooth sections whenever one has compact support, transposes of differential operators of order
at most `m` have order at most `m` (`LinearMap.IsPairingTranspose.mem_differentialOperators`).

On a compact manifold, transposes of classical pseudodifferential operators between bundles were
constructed in
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_eq`. Here `M` may be
noncompact and the transpose of a differential operator is a differential operator.

## The argument

The coefficients of the transpose come from scalar formal transposes and the fundamental lemma of
the calculus of variations; local frames enter only through the dual frames of
`IsCompact.exists_sum_pairing_smul_eq`. For smooth sections `s` of `E` and `t` of `F'`, the scalar
operator `g ↦ βF (P (g s)) t` on the complex-valued smooth functions is a complex differential
operator of order at most `m`, so there is a smooth function `T t s` with

`∫ βF (P (g s)) t dμ = ∫ g · T t s dμ`

for every compactly supported `g`
(`LinearMap.exists_forall_integral_apply_eq_integral_mul_of_hasSmoothPositiveDensity`). By the
fundamental lemma (`TauCeti.eq_of_forall_integral_contMDiffMap_mul_eq`), `T t s` is linear over the
smooth functions in `s`, so its value at `x` depends only on `s x`: it is a smooth field of
functionals on `E`, which the perfect pairing `βE` represents by a smooth section `Q t` of `E'`,
`βE (s x) (Q t x) = T t s x`. When either section has compact support, take `g` compactly
supported and equal to one near the intersection of the two supports. Locality of `P` and the
support bound for `Q` then give the transpose identity. The fundamental lemma for pairings
(`TauCeti.eq_of_forall_integral_pairing_eq`) proves uniqueness by testing against `g s`. Full
support of `μ` turns almost everywhere equality of the continuous pairings into pointwise
equality. The order of `Q` follows by adapting the
argument for formal adjoints (`LinearMap.IsFormalAdjoint.smulCommutator` and
`LinearMap.IsFormalAdjoint.mem_differentialOperators`) to bilinear pairings: the transpose of a
commutator `[P, a]` is `-[Q, a]` (`LinearMap.IsPairingTranspose.smulCommutator`), and transposes are
unique.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.1 (transposes of differential operators) and §6.3 (distributions on
  manifolds).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 after
  Definition 18.1.20 (operators between sections of vector bundles and their transposes).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Transposes for pairings -/

section General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [MeasurableSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']

/-- An operator `Q : Γ(F') → Γ(E')` is a *transpose* of `P : Γ(E) → Γ(F)` for the fibrewise
complex-bilinear pairings `βE` of `E` with `E'` and `βF` of `F` with `F'` and the measure `μ` if
`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ` for all smooth sections `u` of `E` and `v` of `F'` one of which
has compact support. -/
def _root_.LinearMap.IsPairingTranspose (βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    (βF : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ) (P : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯)
    (Q : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯) (μ : Measure M) : Prop :=
  ∀ u v, IsCompact u.tsupport ∨ IsCompact v.tsupport →
    ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ

open Classical in
/-- The transpose of an operator `P : Γ(E) → Γ(F)` for the fibrewise complex-bilinear pairings `βE`
of `E` with `E'` and `βF` of `F` with `F'` and the measure `μ`: an operator `Q : Γ(F') → Γ(E')` with
`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ` whenever `u` or `v` has compact support
(`LinearMap.IsPairingTranspose`), if there is one, and `0` otherwise. It is unique under the
hypotheses of `LinearMap.IsPairingTranspose.unique`, and every complex differential operator has
one for a measure with a smooth positive density
(`LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity`). The model fibres
`V'` of `E'` and `W'` of `F'` are not determined by the arguments; when the expected type does not
fix them, supply them as named arguments `(V' := V') (W' := W')`. -/
def _root_.LinearMap.pairingTranspose (βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    (βF : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ) (P : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯) (μ : Measure M) :
    Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯ :=
  if h : ∃ Q, LinearMap.IsPairingTranspose βE βF P Q μ then h.choose else 0

variable {βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ} {βF : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ}
  {P P₁ P₂ : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯}
  {Q Q₁ Q₂ : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯} {μ : Measure M}

/-- Unfolding `LinearMap.IsPairingTranspose`: `Q` is a transpose of `P` if and only if
`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ` whenever `u` or `v` has compact support. -/
theorem _root_.LinearMap.isPairingTranspose_iff :
    LinearMap.IsPairingTranspose βE βF P Q μ ↔
      ∀ u v, IsCompact u.tsupport ∨ IsCompact v.tsupport →
        ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ :=
  Iff.rfl

/-- Integration by parts against a transpose: if `Q` is a transpose of `P`, then
`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ` whenever `u` or `v` has compact support. -/
theorem _root_.LinearMap.IsPairingTranspose.integral_pairing_eq
    (h : LinearMap.IsPairingTranspose βE βF P Q μ) {u : Cₛ^∞⟮I; V, E⟯} {v : Cₛ^∞⟮I; W', F'⟯}
    (huv : IsCompact u.tsupport ∨ IsCompact v.tsupport) :
    ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ :=
  h u v huv

/-- An operator without a transpose has transpose `0` by convention. -/
theorem _root_.LinearMap.pairingTranspose_eq_zero_of_not_exists
    (h : ¬∃ Q : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯,
      LinearMap.IsPairingTranspose βE βF P Q μ) :
    P.pairingTranspose (V' := V') (W' := W') βE βF μ = 0 := by
  simp [LinearMap.pairingTranspose, h]

/-- If `P` has a transpose, then `LinearMap.pairingTranspose βE βF P μ` is one. -/
theorem _root_.LinearMap.IsPairingTranspose.isPairingTranspose_pairingTranspose
    (h : LinearMap.IsPairingTranspose βE βF P Q μ) :
    LinearMap.IsPairingTranspose βE βF P (P.pairingTranspose (V' := V') (W' := W') βE βF μ) μ := by
  have hex : ∃ Q, LinearMap.IsPairingTranspose βE βF P Q μ := ⟨Q, h⟩
  simp only [LinearMap.pairingTranspose, hex, ↓reduceDIte]
  exact hex.choose_spec

/-! #### The algebra of transposes -/

/-- The zero operator is a transpose of the zero operator, for all pairings and measures. -/
protected theorem _root_.LinearMap.IsPairingTranspose.zero :
    LinearMap.IsPairingTranspose βE βF (0 : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯)
      (0 : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯) μ :=
  fun _ _ _ ↦ by simp

/-- Transposes are compatible with negation. -/
theorem _root_.LinearMap.IsPairingTranspose.neg (h : LinearMap.IsPairingTranspose βE βF P Q μ) :
    LinearMap.IsPairingTranspose βE βF (-P) (-Q) μ := fun u v huv ↦ by
  simp [integral_neg, h u v huv]

/-- Transposes are compatible with scalar multiplication. -/
theorem _root_.LinearMap.IsPairingTranspose.smul (h : LinearMap.IsPairingTranspose βE βF P Q μ)
    (c : ℂ) : LinearMap.IsPairingTranspose βE βF (c • P) (c • Q) μ := fun u v huv ↦ by
  simp [integral_const_mul, h u v huv]

section Integrable

variable (hβE : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
    IsCompact s.tsupport ∨ IsCompact s'.tsupport → Integrable (fun x ↦ βE x (s x) (s' x)) μ)
  (hβF : ∀ (s : Cₛ^∞⟮I; W, F⟯) (s' : Cₛ^∞⟮I; W', F'⟯),
    IsCompact s.tsupport ∨ IsCompact s'.tsupport → Integrable (fun x ↦ βF x (s x) (s' x)) μ)

include hβE hβF

/-- Transposes add when the operators and their transposes preserve compact support
and each pairing is integrable whenever one input has compact support. -/
theorem _root_.LinearMap.IsPairingTranspose.add (h₁ : LinearMap.IsPairingTranspose βE βF P₁ Q₁ μ)
    (h₂ : LinearMap.IsPairingTranspose βE βF P₂ Q₂ μ)
    (hP₁ : ∀ u, IsCompact u.tsupport → IsCompact (P₁ u).tsupport)
    (hP₂ : ∀ u, IsCompact u.tsupport → IsCompact (P₂ u).tsupport)
    (hQ₁ : ∀ v, IsCompact v.tsupport → IsCompact (Q₁ v).tsupport)
    (hQ₂ : ∀ v, IsCompact v.tsupport → IsCompact (Q₂ v).tsupport) :
    LinearMap.IsPairingTranspose βE βF (P₁ + P₂) (Q₁ + Q₂) μ := by
  refine LinearMap.isPairingTranspose_iff.2 fun u v huv ↦ ?_
  simp only [LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply, map_add]
  rw [integral_add (hβF _ _ (huv.imp (hP₁ u) id)) (hβF _ _ (huv.imp (hP₂ u) id)),
    integral_add (hβE _ _ (huv.imp id (hQ₁ v))) (hβE _ _ (huv.imp id (hQ₂ v))),
    h₁.integral_pairing_eq huv, h₂.integral_pairing_eq huv]

/-- **The transpose of a commutator.** Suppose each pairing is integrable whenever one input
has compact support. If `Q` is a transpose of `P` and both preserve compact support, then
`-[Q, a]` is a transpose of the commutator `[P, a]` with multiplication by `a`. -/
theorem _root_.LinearMap.IsPairingTranspose.smulCommutator
    (hPQ : LinearMap.IsPairingTranspose βE βF P Q μ)
    (hP : ∀ u, IsCompact u.tsupport → IsCompact (P u).tsupport)
    (hQ : ∀ v, IsCompact v.tsupport → IsCompact (Q v).tsupport)
    (a : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.IsPairingTranspose βE βF (TauCeti.smulCommutator ℂ a P)
      (-TauCeti.smulCommutator ℂ a Q) μ := by
  refine LinearMap.isPairingTranspose_iff.2 fun u v huv ↦ ?_
  have hauv := huv.imp (ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra a) id
  have huav := huv.imp id (ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra a)
  have h₁ (x : M) : βF x (TauCeti.smulCommutator ℂ a P u x) (v x) =
      βF x (P (a • u) x) (v x) - βF x (P u x) ((a • v) x) := by
    simp [ContMDiffSection.smul_apply_of_normedAlgebra]
  have h₂ (x : M) : βE x (u x) ((-TauCeti.smulCommutator ℂ a Q) v x) =
      βE x ((a • u) x) (Q v x) - βE x (u x) (Q (a • v) x) := by
    simp [ContMDiffSection.smul_apply_of_normedAlgebra]
  simp only [h₁, h₂]
  rw [integral_sub (hβF _ _ (hauv.imp (hP _) id)) (hβF _ _ (huav.imp (hP _) id)),
    integral_sub (hβE _ _ (hauv.imp id (hQ _))) (hβE _ _ (huav.imp id (hQ _))),
    hPQ.integral_pairing_eq hauv, hPQ.integral_pairing_eq huav]

end Integrable

/-! #### Locality, uniqueness and the order of a transpose

Throughout this section, `μ` is a locally finite Borel measure with full support, meaning that
every nonempty open set has positive measure. This lets us detect a continuous coefficient at
each point by integrating against smooth functions supported near that point.
-/

section Unique

variable [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BorelSpace M] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [∀ x, Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- A coefficient representing the transpose against `v` vanishes off the support of `v`
if it is continuous there and `P` does not enlarge supports. -/
private theorem transposeCoeff_eq_zero_of_integral_pairing_eq
    (hP : ∀ u, (P u).tsupport ⊆ u.tsupport)
    (s : Cₛ^∞⟮I; V, E⟯) {n : ℕ∞ω} (v : Cₛ^n⟮I; W', F'⟯)
    {φ : M → ℂ} (hφ : ContinuousOn φ v.tsupportᶜ)
    (h : ∀ g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g →
      ∫ x, βF x (P (g • s) x) (v x) ∂μ = ∫ x, g x * φ x ∂μ)
    {x : M} (hx : x ∉ v.tsupport) : φ x = 0 := by
  refine apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero (I := I) (μ := μ)
    hφ v.isClosed_tsupport.isOpen_compl (fun g hg hgv ↦ ?_) hx
  rw [← h g hg]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ v.tsupport
  · have h0 : P (g • s) y = 0 := (P (g • s)).eq_zero_of_notMem_tsupport fun hmem ↦
      hgv ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra g s
        (hP _ hmem)).1) hy
    simp [h0]
  · simp [v.eq_zero_of_notMem_tsupport hy]

variable [ContMDiffVectorBundle ∞ V E I]
  (hβE : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
    Continuous fun x ↦ βE x (s x) (s' x))

include hβE

/-- Let `μ` be a locally finite Borel measure with full support. If `βE` is continuous on smooth
sections and nondegenerate in its second argument, then whenever `P` does not enlarge supports,
neither does its transpose `Q`. -/
theorem _root_.LinearMap.IsPairingTranspose.tsupport_apply_subset
    (hβE' : ∀ x, Function.Injective (βE x).flip)
    (hPQ : LinearMap.IsPairingTranspose βE βF P Q μ)
    (hP : ∀ u, (P u).tsupport ⊆ u.tsupport) (v : Cₛ^∞⟮I; W', F'⟯) :
    (Q v).tsupport ⊆ v.tsupport := by
  refine (ContMDiffSection.tsupport_subset_iff v.isClosed_tsupport).2 fun x hx ↦
    hβE' x <| LinearMap.ext fun y ↦ ?_
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := V) ∞ x y
  simp only [ContMDiffSection.evalLinearMap_apply, LinearMap.flip_apply, map_zero]
  refine transposeCoeff_eq_zero_of_integral_pairing_eq (μ := μ) (βF := βF) hP s v
    (hβE s (Q v)).continuousOn (fun g hg ↦ ?_) hx
  rw [hPQ.integral_pairing_eq (.inl
    (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hg s))]
  simp [ContMDiffSection.smul_apply_of_normedAlgebra]

/-- **Transposes are unique.** Let `μ` be a locally finite Borel measure with full support.
If `βE` is continuous on smooth sections and nondegenerate in its second argument, an operator
`P : Γ(E) → Γ(F)` has at most one transpose. -/
theorem _root_.LinearMap.IsPairingTranspose.unique (hβE' : ∀ x, Function.Injective (βE x).flip)
    (h₁ : LinearMap.IsPairingTranspose βE βF P Q₁ μ)
    (h₂ : LinearMap.IsPairingTranspose βE βF P Q₂ μ) : Q₁ = Q₂ :=
  LinearMap.ext fun v ↦ eq_of_forall_integral_pairing_eq (μ := μ) βE
    (fun s ↦ hβE s (Q₁ v)) (fun s ↦ hβE s (Q₂ v)) hβE' fun _ hu ↦
      (h₁.integral_pairing_eq (.inl hu)).symm.trans (h₂.integral_pairing_eq (.inl hu))

/-- Under the hypotheses of `LinearMap.IsPairingTranspose.unique`, any transpose of `P` equals
`LinearMap.pairingTranspose βE βF P μ`. -/
theorem _root_.LinearMap.IsPairingTranspose.pairingTranspose_eq
    (hβE' : ∀ x, Function.Injective (βE x).flip) (h : LinearMap.IsPairingTranspose βE βF P Q μ) :
    P.pairingTranspose βE βF μ = Q :=
  h.isPairingTranspose_pairingTranspose.unique hβE hβE' h

/-- Under the hypotheses of `LinearMap.IsPairingTranspose.unique`, if `P` has a transpose,
`LinearMap.pairingTranspose βE βF P μ` is characterised as the transpose of `P`. -/
theorem _root_.LinearMap.IsPairingTranspose.pairingTranspose_eq_iff
    (hβE' : ∀ x, Function.Injective (βE x).flip) (h : LinearMap.IsPairingTranspose βE βF P Q μ) :
    P.pairingTranspose βE βF μ = Q₁ ↔ LinearMap.IsPairingTranspose βE βF P Q₁ μ := by
  rw [h.pairingTranspose_eq hβE hβE']
  exact ⟨fun h' ↦ h' ▸ h, h.unique hβE hβE'⟩

/-- Under the hypotheses of `LinearMap.IsPairingTranspose.unique`,
the transpose of the zero operator is zero. -/
@[simp]
theorem _root_.LinearMap.pairingTranspose_zero (hβE' : ∀ x, Function.Injective (βE x).flip) :
    (0 : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯).pairingTranspose (V' := V') (W' := W') βE βF μ = 0 :=
  LinearMap.IsPairingTranspose.zero.pairingTranspose_eq hβE hβE'

/-- Under the hypotheses of `LinearMap.IsPairingTranspose.unique`,
transposition commutes with scalar multiplication. -/
@[simp]
theorem _root_.LinearMap.pairingTranspose_smul (hβE' : ∀ x, Function.Injective (βE x).flip)
    (c : ℂ) :
    (c • P).pairingTranspose (V' := V') (W' := W') βE βF μ = c • P.pairingTranspose βE βF μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hβE, hβE']
  by_cases h : ∃ Q : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯,
      LinearMap.IsPairingTranspose βE βF P Q μ
  · obtain ⟨Q, h⟩ := h
    rw [h.pairingTranspose_eq hβE hβE', (h.smul c).pairingTranspose_eq hβE hβE']
  · have h' : ¬∃ Q : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯,
        LinearMap.IsPairingTranspose βE βF (c • P) Q μ := fun ⟨Q, hQ⟩ ↦
      h ⟨c⁻¹ • Q, by simpa [smul_smul, hc] using hQ.smul c⁻¹⟩
    rw [LinearMap.pairingTranspose_eq_zero_of_not_exists h,
      LinearMap.pairingTranspose_eq_zero_of_not_exists h', smul_zero]

/-- Under the hypotheses of `LinearMap.IsPairingTranspose.unique`,
transposition commutes with negation. -/
@[simp]
theorem _root_.LinearMap.pairingTranspose_neg (hβE' : ∀ x, Function.Injective (βE x).flip) :
    (-P).pairingTranspose (V' := V') (W' := W') βE βF μ = -P.pairingTranspose βE βF μ := by
  simpa only [neg_one_smul] using
    LinearMap.pairingTranspose_smul (P := P) (βF := βF) hβE hβE' (-1)

variable (hβF : ∀ (s : Cₛ^∞⟮I; W, F⟯) (s' : Cₛ^∞⟮I; W', F'⟯),
  IsCompact s.tsupport ∨ IsCompact s'.tsupport → Integrable (fun x ↦ βF x (s x) (s' x)) μ)
  {m : ℕ}

include hβF in
/-- **The order of a transpose.** Let `μ` be a locally finite Borel measure with full support.
Suppose `βE` is continuous on smooth sections and nondegenerate in its second argument, and `βF` is
integrable on smooth sections whenever one has compact support.
If `P : Γ(E) → Γ(F)` is a complex differential operator of order at most `m` and `Q : Γ(F') → Γ(E')`
is a transpose of `P`, then `Q` is a complex differential operator of order at most `m`. -/
theorem _root_.LinearMap.IsPairingTranspose.mem_differentialOperators
    (hβE' : ∀ x, Function.Injective (βE x).flip)
    (hPQ : LinearMap.IsPairingTranspose βE βF P Q μ)
    (hP : P ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯ Cₛ^∞⟮I; W, F⟯ m) :
    Q ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; W', F'⟯ Cₛ^∞⟮I; V', E'⟯ m := by
  induction m generalizing P Q
  all_goals
    have hPs := tsupport_complexDifferentialOperators_section_apply_subset hP
    have hQs := hPQ.tsupport_apply_subset hβE hβE' hPs
    have hcomm := hPQ.smulCommutator
      (fun s t h ↦ (hβE s t).integrable_of_hasCompactSupport (hasCompactSupport_pairing h)) hβF
      (fun u hu ↦ hu.of_isClosed_subset (P u).isClosed_tsupport (hPs u))
      (fun v hv ↦ hv.of_isClosed_subset (Q v).isClosed_tsupport (hQs v))
  case zero =>
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun a ↦ neg_eq_zero.1 ?_
    have h := hcomm a
    rw [smulCommutator_eq_zero_of_mem_differentialOperators_zero hP a] at h
    exact h.unique hβE hβE' .zero
  case succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun a ↦ ?_
    simpa using neg_mem <| ih (hcomm a) (smulCommutator_mem_differentialOperators hP a)

end Unique

end General

/-! ### Transposes between bundles -/

/-! #### The scalar operators `g ↦ βF (P (g s)) t` -/

section Construct

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)] [FiberBundle W' F']
  {βF : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ}
  {hβF : ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯),
    ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ fun x ↦ βF x (s x) (s' x)}
  {P : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯} {m : ℕ}

/-- Reading `P` along a section `s` of `E` and pairing with a section `t` of `F'`:
the operator `g ↦ βF (P (g s)) t` on the complex-valued smooth functions. -/
private def pairingCoeff (βF : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ)
    (hβF : ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯),
      ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ fun x ↦ βF x (s x) (s' x))
    (P : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  sectionPairing βF hβF t ∘ₗ P ∘ₗ
    (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ s).restrictScalars
      ℂ

private theorem pairingCoeff_apply (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    pairingCoeff βF hβF P s t g x = βF x (P (g • s) x) (t x) := by
  simp [pairingCoeff]

/-- The operators `g ↦ βF (P (g s)) t` have order at most `m`. -/
private theorem pairingCoeff_mem
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    pairingCoeff βF hβF P s t ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ m := by
  have h₁ : sectionPairing βF hβF t ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ 0 :=
    mem_differentialOperators_zero_iff.2 fun f r ↦ by
      rw [sectionPairing_smul_function, smul_eq_mul]
  simpa [pairingCoeff] using comp_mem_differentialOperators h₁
    (comp_mem_differentialOperators hP (LinearMap.restrictScalars_mem_differentialOperators_zero
      (R := ℂ) (LinearMap.toSpanSingleton _ _ s)))

variable [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]

variable [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

variable [OpensMeasurableSpace M] in
/-- The operators `g ↦ βF (P (g s)) t` are integrable on compactly supported `g`. -/
private theorem integrable_pairingCoeff
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    Integrable (fun x ↦ pairingCoeff βF hβF P s t g x) μ := by
  have hgs :=
    ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hg s
  simp only [pairingCoeff_apply]
  exact (hβF _ t).continuous.integrable_of_hasCompactSupport (hasCompactSupport_pairing
    (.inl (hgs.of_isClosed_subset (P (g • s)).isClosed_tsupport
      (tsupport_complexDifferentialOperators_section_apply_subset hP _))))

/-! #### The transposed coefficients -/

variable [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure]
  [SigmaCompactSpace M] [BorelSpace M] (hμ : HasSmoothPositiveDensity EM μ)
variable (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
  Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)

/-- The smooth function `T` with `∫ βF (P (g s)) t dμ = ∫ g T dμ` for all compactly supported
`g`. -/
private def transposeCoeffFun (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (LinearMap.exists_forall_integral_apply_eq_integral_mul_of_hasSmoothPositiveDensity hμ
    (pairingCoeff_mem (βF := βF) (hβF := hβF) hP s t)).choose

private theorem integral_pairingCoeff (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, pairingCoeff βF hβF P s t g x ∂μ =
      ∫ x, g x * transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t s x ∂μ :=
  (LinearMap.exists_forall_integral_apply_eq_integral_mul_of_hasSmoothPositiveDensity hμ
    (pairingCoeff_mem (βF := βF) (hβF := hβF) hP s t)).choose_spec g hg

/-- `T` is determined by the integrals `∫ βF (P (g s)) t dμ`. -/
private theorem eq_transposeCoeffFun {t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯} {s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯}
    {h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (H : ∀ g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g →
      ∫ x, pairingCoeff βF hβF P s t g x ∂μ = ∫ x, g x * h x ∂μ) :
    transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t s = h :=
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  ContMDiffMap.coe_injective <| eq_of_forall_integral_contMDiffMap_mul_eq (μ := μ)
    (map_continuous _) (map_continuous h) fun g hg ↦
      (integral_pairingCoeff hμ hP t s hg).symm.trans (H g hg)

/-- `T` is additive along operators `g ↦ βF (P (g s)) t` that are pointwise sums. -/
private theorem transposeCoeffFun_eq_add {t t₁ t₂ : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯}
    {s s₁ s₂ : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯}
    (hpt : ∀ g x, pairingCoeff βF hβF P s t g x =
      pairingCoeff βF hβF P s₁ t₁ g x + pairingCoeff βF hβF P s₂ t₂ g x) :
    transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t s =
      transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t₁ s₁ +
        transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t₂ s₂ :=
  eq_transposeCoeffFun hμ hP fun g hg ↦ by
    simp only [hpt, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    rw [integral_add (integrable_pairingCoeff hP s₁ t₁ hg) (integrable_pairingCoeff hP s₂ t₂ hg),
      integral_add (ContMDiffMap.integrable_mul_of_hasCompactSupport (.inl hg))
        (ContMDiffMap.integrable_mul_of_hasCompactSupport (.inl hg)),
      integral_pairingCoeff hμ hP t₁ s₁ hg, integral_pairingCoeff hμ hP t₂ s₂ hg]

/-- `T` is homogeneous along operators `g ↦ βF (P (g s)) t` that are pointwise scalar multiples. -/
private theorem transposeCoeffFun_eq_smul {t t₀ : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯}
    {s s₀ : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} (c : ℂ)
    (hpt : ∀ g x, pairingCoeff βF hβF P s t g x = c * pairingCoeff βF hβF P s₀ t₀ g x) :
    transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t s =
      c • transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t₀ s₀ :=
  eq_transposeCoeffFun hμ hP fun g hg ↦ by
    simp only [hpt, ContMDiffMap.complex_smul_apply, mul_left_comm (g _) c]
    rw [integral_const_mul, integral_const_mul, integral_pairingCoeff hμ hP t₀ s₀ hg]

/-- `T` as a complex-linear map in the section `s` of `E`. -/
private def transposeCoeff (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t
  map_add' s₁ s₂ := transposeCoeffFun_eq_add hμ hP fun g x ↦ by
    simp [pairingCoeff_apply, smul_add]
  map_smul' c s := transposeCoeffFun_eq_smul hμ hP c fun g x ↦ by
    simp [pairingCoeff_apply, smul_comm g c s]

private theorem integral_pairingCoeff_eq (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, pairingCoeff βF hβF P s t g x ∂μ =
      ∫ x, g x * transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x ∂μ :=
  integral_pairingCoeff hμ hP t s hg

/-- `T` is linear over the smooth functions in `s`: `T (f s) = f T s`. -/
private theorem transposeCoeff_smul_function (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (f : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (f • s) =
      f * transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s :=
  eq_transposeCoeffFun hμ hP fun g hg ↦ by
    have hpt (x : M) : pairingCoeff βF hβF P (f • s) t g x =
        pairingCoeff βF hβF P s t (g * f) x := by
      simp [pairingCoeff_apply, smul_smul]
    have hgf : HasCompactSupport ⇑(g * f) := by
      rw [ContMDiffMap.coe_mul]
      exact hg.mul_right
    simp only [hpt, ContMDiffMap.coe_mul, Pi.mul_apply, ← mul_assoc]
    simpa using integral_pairingCoeff_eq hμ hP t s hgf

/-- `T t s` vanishes off the closed support of `t`. -/
private theorem transposeCoeff_apply_eq_zero_of_notMem_tsupport {t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯}
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) {x : M} (hx : x ∉ t.tsupport) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x = 0 := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine transposeCoeff_eq_zero_of_integral_pairing_eq (μ := μ) (βF := βF)
    (tsupport_complexDifferentialOperators_section_apply_subset hP) s t
    (map_continuous _).continuousOn (fun g hg ↦ ?_) hx
  simpa only [pairingCoeff_apply] using
    integral_pairingCoeff_eq (βF := βF) (hβF := hβF) hμ hP t s hg

/-- `T t s` vanishes at every point near which `s` vanishes. -/
private theorem transposeCoeff_apply_eq_zero_of_eventuallyEq (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} {x : M} (hs : ∀ᶠ y in 𝓝 x, s y = 0) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x = 0 := by
  -- A bump function `ρ` at `x` supported where `s = 0` has `ρ s = 0` and `ρ(x) = 1`.
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, EM)) hs).mem_iff.mp hs
  set g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.ofReal ⟨ρ, ρ.contMDiff⟩
  have hg (y : M) : g y = ρ y := ContMDiffMap.ofReal_apply _ y
  have hgs : g • s = 0 := by
    ext y
    by_cases hy : ρ y = 0
    · simp [hg, hy]
    · simp [show s y = 0 from hρ hy]
  have h0 := congrArg (· x) (transposeCoeff_smul_function (βF := βF) (hβF := hβF) hμ hP t g s)
  simpa [hgs, hg, ρ.eq_one] using h0.symm

section Linearity

variable [∀ x, Module ℝ (F' x)] [VectorBundle ℝ W' F']

/-- `T` is additive in the section `t` of `F'`. -/
private theorem transposeCoeff_add_left (t₁ t₂ : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP (t₁ + t₂) s =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t₁ s +
        transposeCoeff (βF := βF) (hβF := hβF) hμ hP t₂ s :=
  transposeCoeffFun_eq_add hμ hP fun g x ↦ by simp [pairingCoeff_apply]

variable [VectorBundle ℂ W' F']

/-- `T` is complex-homogeneous in the section `t` of `F'`. -/
private theorem transposeCoeff_smul_left (c : ℂ) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP (c • t) s =
      c • transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s :=
  transposeCoeffFun_eq_smul hμ hP c fun g x ↦ by simp [pairingCoeff_apply]

end Linearity

/-! #### Representing the transposed coefficients by sections -/

variable [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, EM)]
  {βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
  {hβE : ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (s' : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯),
    ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ fun x ↦ βE x (s x) (s' x)}
  (hβEp : ∀ x, (βE x).IsPerfPair)

section Representation

include hβE hβEp

/-- Over a compact neighbourhood of `x`, expand `s` in dual frames of `βE`. By linearity over the
smooth functions, `T t s x` is a linear functional of `s x`. -/
private theorem exists_transposeFunctional (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (x : M) :
    ∃ l : E x →ₗ[ℂ] ℂ, ∀ s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯,
      l (s x) = transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace EM M
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨N, r, e, -, hre⟩ :=
    hK.exists_sum_pairing_smul_eq hβE fun x ↦ (hβEp x).bijective_left
  refine ⟨∑ k, transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (r k) x •
    (βE x).flip (e k x), fun s ↦ ?_⟩
  set c : Fin N → C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun k ↦ sectionPairing βE hβE (e k) s
  have hloc : ∀ᶠ y in 𝓝 x, (s - ∑ k, c k • r k) y = 0 := by
    filter_upwards [hKx] with y hy
    simp [c, ContMDiffSection.coe_sum, hre y hy (s y)]
  have h0 := transposeCoeff_apply_eq_zero_of_eventuallyEq (βF := βF) (hβF := hβF) hμ hP t hloc
  simp only [map_sub, map_sum, transposeCoeff_smul_function, ContMDiffMap.coe_sub,
    Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    sub_eq_zero] at h0
  simp [h0, c, LinearMap.sum_apply, mul_comm]

/-- The perfect pairing `βE` represents the transposed coefficients by a smooth section of `E'`. -/
private theorem exists_transposeSection (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    ∃ q : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯, ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (x : M),
      βE x (s x) (q x) = transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x := by
  choose l hl using exists_transposeFunctional (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t
  obtain ⟨q, hq⟩ := exists_section_forall_pairing_eq (β := fun x ↦ (βE x).flip)
    (fun s' s ↦ hβE s s') (fun x ↦ (hβEp x).bijective_right) l fun s ↦
      (transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s).contMDiff.congr fun x ↦ hl x s
  exact ⟨q, fun s x ↦ (congrArg (· (s x)) (hq x)).trans (hl x s)⟩

/-- Choose the smooth section representing the transposed coefficients against `t`. -/
private def transposeSection (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ :=
  (exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).choose

private theorem pairing_transposeSection (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (x : M) :
    βE x (s x) (transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x) =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x :=
  (exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).choose_spec s x

end Representation

/-! #### Construction of the transpose -/

variable [∀ x, Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']

/-- The transpose of `P`. -/
private def transposeOp : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ where
  toFun := transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp
  map_add' t₁ t₂ := by
    refine ContMDiffSection.ext fun x ↦
      (hβEp x).bijective_right.injective <| LinearMap.ext fun y ↦ ?_
    obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := 𝓘(ℝ, EM)) (F := V) ∞ x y
    simp [pairing_transposeSection, transposeCoeff_add_left]
  map_smul' c t := by
    refine ContMDiffSection.ext fun x ↦
      (hβEp x).bijective_right.injective <| LinearMap.ext fun y ↦ ?_
    obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := 𝓘(ℝ, EM)) (F := V) ∞ x y
    simp [pairing_transposeSection, transposeCoeff_smul_left]

/-- The constructed operator `Q` satisfies `∫ βF (P u) v dμ = ∫ βE u (Q v) dμ` whenever
either `u` or `v` has compact support. -/
private theorem isPairingTranspose_transposeOp :
    LinearMap.IsPairingTranspose βE βF P
      (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp) μ := by
  refine LinearMap.isPairingTranspose_iff.2 fun u v huv ↦ ?_
  -- Cut off `u` near the intersection of the supports. Locality of `P` and the support bound
  -- for the transposed coefficient leave the two integrals unchanged.
  have hK : IsCompact (u.tsupport ∩ v.tsupport) :=
    huv.elim (·.inter_right v.isClosed_tsupport) (·.inter_left u.isClosed_tsupport)
  obtain ⟨χ, hχ, hχ1, hχc, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset (I := 𝓘(ℝ, EM)) hK isOpen_univ
      (subset_univ _)
  set g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.ofReal ⟨χ, hχ⟩
  have hg (y : M) : g y = χ y := ContMDiffMap.ofReal_apply _ y
  have hgc : HasCompactSupport g := ContMDiffMap.hasCompactSupport_ofReal.2 hχc
  calc ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, pairingCoeff βF hβF P u v g x ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        rw [pairingCoeff_apply]
        by_cases hx : x ∈ v.tsupport
        · have h0 : P (u - g • u) x = 0 := by
            apply complexDifferentialOperators_section_apply_eq_zero_of_eventuallyEq hP
            by_cases hu : x ∈ u.tsupport
            · have hxK : x ∈ u.tsupport ∩ v.tsupport := ⟨hu, hx⟩
              filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hxK)] with y hy
              simp [ContMDiffSection.smul_apply_of_normedAlgebra, hg, hy]
            · filter_upwards [u.isClosed_tsupport.isOpen_compl.mem_nhds hu] with y hy
              simp [u.eq_zero_of_notMem_tsupport hy]
          rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
          simp only [h0]
        · simp [v.eq_zero_of_notMem_tsupport hx]
    _ = ∫ x, g x * transposeCoeff (βF := βF) (hβF := hβF) hμ hP v u x ∂μ :=
        integral_pairingCoeff_eq hμ hP v u hgc
    _ = _ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [transposeOp, LinearMap.coe_mk, AddHom.coe_mk, pairing_transposeSection]
        by_cases hx : x ∈ v.tsupport
        · by_cases hu : x ∈ u.tsupport
          · simp [hg, hχ1.self_of_nhdsSet x ⟨hu, hx⟩]
          · rw [← pairing_transposeSection (hβE := hβE) hμ hP hβEp v u x]
            simp [u.eq_zero_of_notMem_tsupport hu]
        · simp [transposeCoeff_apply_eq_zero_of_notMem_tsupport hμ hP u hx]

end Construct

/-! ### Existence of transposes -/

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity EM μ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, EM)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  {βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
  {hβE : ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (s' : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯),
    ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ fun x ↦ βE x (s x) (s' x)}
  {βF : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ}
  {hβF : ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯),
    ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ fun x ↦ βF x (s x) (s' x)}
  {P : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯} {m : ℕ}

variable (hβE hβF) (hβEp : ∀ x, (βE x).IsPerfPair)
include hμ hβE hβF hβEp

section SingleOperator

variable (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
  Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)
include hP

/-- **Transposes of differential operators between vector bundles.** Let `E`, `F`, `E'` and `F'`
be complex vector bundles over a σ-compact manifold `M` without boundary, with `E` and `E'` smooth
of finite rank. Suppose the fibrewise complex-bilinear pairings `βE` of `E` with `E'` and `βF` of
`F` with `F'` are smooth on smooth sections and `βE` is perfect at every point. Let `μ` be a measure
on `M` with a smooth positive density and finite mass on compact sets. Then every complex
differential operator `P : Γ(E) → Γ(F)` of order at most `m` has a transpose `Q : Γ(F') → Γ(E')`
which is a complex differential operator of order at most `m`:

`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ`

for all smooth sections `u` of `E` and `v` of `F'` one of which has compact support. -/
theorem _root_.LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity :
    ∃ Q ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯
        Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ m,
      LinearMap.IsPairingTranspose βE βF P Q μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hPQ := isPairingTranspose_transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp
  exact ⟨_, hPQ.mem_differentialOperators (fun s t ↦ (hβE s t).continuous)
    (fun s t h ↦ (hβF s t).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pairing h))
    (fun x ↦ (hβEp x).bijective_right.injective) hP, hPQ⟩

/-- **The transpose of a differential operator between vector bundles.** Under the hypotheses of
`LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`,
`LinearMap.pairingTranspose βE βF P μ` is a transpose of `P`. -/
theorem _root_.LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity :
    LinearMap.IsPairingTranspose βE βF P (P.pairingTranspose (V' := V') (W' := W') βE βF μ) μ := by
  obtain ⟨Q, -, hPQ⟩ :=
    LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp hP
  exact hPQ.isPairingTranspose_pairingTranspose

/-- Under the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`, the
transpose `LinearMap.pairingTranspose βE βF P μ` of a complex differential operator of order at
most `m` is a complex differential operator of order at most `m`. -/
theorem _root_.LinearMap.pairingTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity :
    P.pairingTranspose (V' := V') (W' := W') βE βF μ ∈
      differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯
        Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ m := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨Q, hQ, hPQ⟩ :=
    LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp hP
  rwa [hPQ.pairingTranspose_eq (fun s t ↦ (hβE s t).continuous)
    fun x ↦ (hβEp x).bijective_right.injective]

/-- Under the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`,
`LinearMap.pairingTranspose βE βF P μ` is characterised as the transpose of `P`. -/
theorem _root_.LinearMap.pairingTranspose_eq_iff_of_hasSmoothPositiveDensity
    {Q : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯} :
    P.pairingTranspose βE βF μ = Q ↔ LinearMap.IsPairingTranspose βE βF P Q μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact (LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp
    hP).pairingTranspose_eq_iff (fun s t ↦ (hβE s t).continuous)
      fun x ↦ (hβEp x).bijective_right.injective

/-- **Integration by parts** for a complex differential operator `P` between vector bundles, under
the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`:
`∫ βF (P u) v dμ = ∫ βE u (Pᵗ v) dμ` whenever `u` or `v` has compact support. -/
theorem
  _root_.LinearMap.integral_pairing_eq_integral_pairing_pairingTranspose_of_hasSmoothPositiveDensity
    {u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} {v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯}
    (huv : IsCompact u.tsupport ∨ IsCompact v.tsupport) :
    ∫ x, βF x (P u x) (v x) ∂μ =
      ∫ x, βE x (u x) (P.pairingTranspose (V' := V') βE βF μ v x) ∂μ :=
  (LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp
    hP).integral_pairing_eq huv

/-- Under the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`, the
transpose `LinearMap.pairingTranspose βE βF P μ` does not enlarge supports. -/
theorem _root_.LinearMap.tsupport_pairingTranspose_apply_subset_of_hasSmoothPositiveDensity
    (v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    (P.pairingTranspose (V' := V') βE βF μ v).tsupport ⊆ v.tsupport :=
  tsupport_complexDifferentialOperators_section_apply_subset
    (LinearMap.pairingTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity hμ hβE hβF
      hβEp hP) v

end SingleOperator

/-- Under the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`, the
transpose of a sum of complex differential operators is the sum of their transposes. -/
theorem _root_.LinearMap.pairingTranspose_add_of_hasSmoothPositiveDensity {k : ℕ}
    {P₁ P₂ : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯}
    (hP₁ : P₁ ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)
    (hP₂ : P₂ ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ k) :
    (P₁ + P₂).pairingTranspose (V' := V') (W' := W') βE βF μ =
      P₁.pairingTranspose βE βF μ + P₂.pairingTranspose βE βF μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine LinearMap.IsPairingTranspose.pairingTranspose_eq (fun s t ↦ (hβE s t).continuous)
    (fun x ↦ (hβEp x).bijective_right.injective) ?_
  refine LinearMap.IsPairingTranspose.add
    (fun s t h ↦ (hβE s t).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pairing h))
    (fun s t h ↦ (hβF s t).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pairing h))
    (LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp hP₁)
    (LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp hP₂)
    ?_ ?_ ?_ ?_
  all_goals
    intro s hs
    refine hs.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) ?_
  · exact tsupport_complexDifferentialOperators_section_apply_subset hP₁ s
  · exact tsupport_complexDifferentialOperators_section_apply_subset hP₂ s
  · exact LinearMap.tsupport_pairingTranspose_apply_subset_of_hasSmoothPositiveDensity hμ hβE hβF
      hβEp hP₁ s
  · exact LinearMap.tsupport_pairingTranspose_apply_subset_of_hasSmoothPositiveDensity hμ hβE hβF
      hβEp hP₂ s

end TauCeti
