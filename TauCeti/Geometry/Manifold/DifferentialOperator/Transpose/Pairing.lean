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
be smooth complex vector bundles of finite rank over `M`, with fibrewise complex-bilinear pairings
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
(`LinearMap.pairingTranspose_add_of_hasSmoothPositiveDensity`). Transposes
are compatible with zero, negation, scalar multiplication and, for operators that do not enlarge
supports, addition (`LinearMap.IsPairingTranspose.zero`, `.neg`, `.smul`, `.add`); for `βE`
nondegenerate in its second argument, so is the named transpose (`LinearMap.pairingTranspose_zero`,
`LinearMap.pairingTranspose_neg`, `LinearMap.pairingTranspose_smul`). Uniqueness,
the transpose of a commutator and the order of a transpose hold over manifolds with any model,
possibly with boundary; only the existence uses a smooth positive density, hence no boundary.
On a compact manifold, transposes of classical pseudodifferential operators between bundles were
constructed in
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_eq`; here `M` may be
noncompact and the transpose of a differential operator is a differential operator. More generally,
for a pairing `βE` nondegenerate in its second argument, an operator that transposes a differential
operator of order at most `m` and does not enlarge supports is a differential operator of order at
most `m` (`LinearMap.IsPairingTranspose.mem_differentialOperators`).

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
`βE (s x) (Q t x) = T t s x`. Dual frames of `βE` over compact sets
(`IsCompact.exists_sum_pairing_smul_eq`) expand a compactly supported `u` as `∑ₖ cₖ rₖ`, which
gives the transpose identity. Uniqueness is the fundamental lemma for pairings
(`TauCeti.eq_of_forall_integral_pairing_eq`). The order of `Q` follows by adapting the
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

variable [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]
  {hβE : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ βE x (s x) (s' x)}
  {hβF : ∀ (s : Cₛ^∞⟮I; W, F⟯) (s' : Cₛ^∞⟮I; W', F'⟯),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ βF x (s x) (s' x)}

variable (hβE hβF) in
include hβE hβF in
/-- Transposes of operators that do not enlarge supports add. -/
theorem _root_.LinearMap.IsPairingTranspose.add (h₁ : LinearMap.IsPairingTranspose βE βF P₁ Q₁ μ)
    (h₂ : LinearMap.IsPairingTranspose βE βF P₂ Q₂ μ)
    (hP₁ : ∀ u, (P₁ u).tsupport ⊆ u.tsupport) (hP₂ : ∀ u, (P₂ u).tsupport ⊆ u.tsupport)
    (hQ₁ : ∀ v, (Q₁ v).tsupport ⊆ v.tsupport) (hQ₂ : ∀ v, (Q₂ v).tsupport ⊆ v.tsupport) :
    LinearMap.IsPairingTranspose βE βF (P₁ + P₂) (Q₁ + Q₂) μ := by
  refine LinearMap.isPairingTranspose_iff.2 fun u v huv ↦ ?_
  have hP {P' : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯} (hP' : ∀ u, (P' u).tsupport ⊆ u.tsupport) :
      IsCompact (P' u).tsupport ∨ IsCompact v.tsupport :=
    huv.imp (·.of_isClosed_subset (P' u).isClosed_tsupport (hP' u)) id
  have hQ {Q' : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯} (hQ' : ∀ v, (Q' v).tsupport ⊆ v.tsupport) :
      IsCompact u.tsupport ∨ IsCompact (Q' v).tsupport :=
    huv.imp id (·.of_isClosed_subset (Q' v).isClosed_tsupport (hQ' v))
  simp only [LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply, map_add]
  rw [integral_add (integrable_pairing_of_isCompact_tsupport hβF (hP hP₁))
      (integrable_pairing_of_isCompact_tsupport hβF (hP hP₂)),
    integral_add (integrable_pairing_of_isCompact_tsupport hβE (hQ hQ₁))
      (integrable_pairing_of_isCompact_tsupport hβE (hQ hQ₂)),
    h₁.integral_pairing_eq huv, h₂.integral_pairing_eq huv]

variable (hβE hβF) in
include hβE hβF in
/-- **The transpose of a commutator.** If `Q` is a transpose of `P` and neither enlarges supports,
then `-[Q, a]` is a transpose of the commutator `[P, a]` with multiplication by `a`. -/
theorem _root_.LinearMap.IsPairingTranspose.smulCommutator
    (hPQ : LinearMap.IsPairingTranspose βE βF P Q μ)
    (hPs : ∀ u, (P u).tsupport ⊆ u.tsupport) (hQs : ∀ v, (Q v).tsupport ⊆ v.tsupport)
    (a : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.IsPairingTranspose βE βF (TauCeti.smulCommutator ℂ a P)
      (-TauCeti.smulCommutator ℂ a Q) μ := by
  refine LinearMap.isPairingTranspose_iff.2 fun u v huv ↦ ?_
  have hcPu {r : Cₛ^∞⟮I; V, E⟯} : IsCompact r.tsupport → IsCompact (P r).tsupport :=
    fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) (hPs r)
  have hcQv {r : Cₛ^∞⟮I; W', F'⟯} : IsCompact r.tsupport → IsCompact (Q r).tsupport :=
    fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) (hQs r)
  have h₁ (x : M) : βF x (TauCeti.smulCommutator ℂ a P u x) (v x) =
      βF x (P (a • u) x) (v x) - βF x (P u x) ((a • v) x) := by
    simp [ContMDiffSection.smul_apply_of_normedAlgebra]
  have h₂ (x : M) : βE x (u x) ((-TauCeti.smulCommutator ℂ a Q) v x) =
      βE x ((a • u) x) (Q v x) - βE x (u x) (Q (a • v) x) := by
    simp [ContMDiffSection.smul_apply_of_normedAlgebra]
  simp only [h₁, h₂]
  rw [integral_sub (integrable_pairing_of_isCompact_tsupport hβF
        (huv.imp (hcPu ∘ ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra a) id))
      (integrable_pairing_of_isCompact_tsupport hβF
        (huv.imp hcPu (ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra a))),
    integral_sub (integrable_pairing_of_isCompact_tsupport hβE
        (huv.imp (ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra a) hcQv))
      (integrable_pairing_of_isCompact_tsupport hβE
        (huv.imp id (hcQv ∘ ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra a))),
    hPQ.integral_pairing_eq
      (huv.imp (ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra a) id),
    hPQ.integral_pairing_eq
      (huv.imp id (ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra a))]

end Integrable

/-! #### Uniqueness and the order of a transpose -/

section Unique

variable [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BorelSpace M] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [ContMDiffVectorBundle ∞ V E I]
  {hβE : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ βE x (s x) (s' x)}
  {hβF : ∀ (s : Cₛ^∞⟮I; W, F⟯) (s' : Cₛ^∞⟮I; W', F'⟯),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ βF x (s x) (s' x)}

variable (hβE) in
include hβE in
/-- **Transposes are unique.** If the pairing `βE` is nondegenerate in its second argument, an
operator `P : Γ(E) → Γ(F)` has at most one transpose. -/
theorem _root_.LinearMap.IsPairingTranspose.unique (hβE' : ∀ x, Function.Injective (βE x).flip)
    (h₁ : LinearMap.IsPairingTranspose βE βF P Q₁ μ)
    (h₂ : LinearMap.IsPairingTranspose βE βF P Q₂ μ) : Q₁ = Q₂ :=
  LinearMap.ext fun _ ↦ eq_of_forall_integral_pairing_eq (μ := μ) βE hβE hβE' fun _ hu ↦
    (h₁.integral_pairing_eq (.inl hu)).symm.trans (h₂.integral_pairing_eq (.inl hu))

variable (hβE) in
include hβE in
/-- If the pairing `βE` is nondegenerate in its second argument, a transpose of `P` is
`LinearMap.pairingTranspose βE βF P μ`. -/
theorem _root_.LinearMap.IsPairingTranspose.pairingTranspose_eq
    (hβE' : ∀ x, Function.Injective (βE x).flip) (h : LinearMap.IsPairingTranspose βE βF P Q μ) :
    P.pairingTranspose βE βF μ = Q :=
  h.isPairingTranspose_pairingTranspose.unique hβE hβE' h

variable (hβE) in
include hβE in
/-- If the pairing `βE` is nondegenerate in its second argument and `P` has a transpose, then
`LinearMap.pairingTranspose βE βF P μ` is characterised as the transpose of `P`. -/
theorem _root_.LinearMap.IsPairingTranspose.pairingTranspose_eq_iff
    (hβE' : ∀ x, Function.Injective (βE x).flip) (h : LinearMap.IsPairingTranspose βE βF P Q μ) :
    P.pairingTranspose βE βF μ = Q₁ ↔ LinearMap.IsPairingTranspose βE βF P Q₁ μ := by
  rw [h.pairingTranspose_eq hβE hβE']
  exact ⟨fun h' ↦ h' ▸ h, h.unique hβE hβE'⟩

variable (hβE) in
include hβE in
/-- If the pairing `βE` is nondegenerate in its second argument, the transpose of the zero operator
is zero. -/
@[simp]
theorem _root_.LinearMap.pairingTranspose_zero (hβE' : ∀ x, Function.Injective (βE x).flip) :
    (0 : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯).pairingTranspose (V' := V') (W' := W') βE βF μ = 0 :=
  LinearMap.IsPairingTranspose.zero.pairingTranspose_eq hβE hβE'

variable (hβE) in
include hβE in
/-- If the pairing `βE` is nondegenerate in its second argument, transposition commutes with
negation. -/
@[simp]
theorem _root_.LinearMap.pairingTranspose_neg (hβE' : ∀ x, Function.Injective (βE x).flip) :
    (-P).pairingTranspose (V' := V') (W' := W') βE βF μ = -P.pairingTranspose βE βF μ := by
  by_cases h : ∃ Q : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯,
      LinearMap.IsPairingTranspose βE βF P Q μ
  · obtain ⟨Q, h⟩ := h
    rw [h.pairingTranspose_eq hβE hβE', h.neg.pairingTranspose_eq hβE hβE']
  · have h' : ¬∃ Q : Cₛ^∞⟮I; W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮I; V', E'⟯,
        LinearMap.IsPairingTranspose βE βF (-P) Q μ := fun ⟨Q, hQ⟩ ↦
      h ⟨-Q, by simpa using hQ.neg⟩
    rw [LinearMap.pairingTranspose_eq_zero_of_not_exists h,
      LinearMap.pairingTranspose_eq_zero_of_not_exists h', neg_zero]

variable (hβE) in
include hβE in
/-- If the pairing `βE` is nondegenerate in its second argument, transposition commutes with
scalar multiplication. -/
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

variable {m : ℕ}

variable (hβE hβF) in
include hβE hβF in
/-- **The order of a transpose.** If the pairing `βE` is nondegenerate in its second argument,
`P : Γ(E) → Γ(F)` is a complex differential operator of order at most `m` and `Q : Γ(F') → Γ(E')`
is a transpose of `P` that does not enlarge supports, then `Q` is a complex differential operator
of order at most `m`. -/
theorem _root_.LinearMap.IsPairingTranspose.mem_differentialOperators
    (hβE' : ∀ x, Function.Injective (βE x).flip)
    (hPQ : LinearMap.IsPairingTranspose βE βF P Q μ)
    (hP : P ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯ Cₛ^∞⟮I; W, F⟯ m)
    (hQs : ∀ v, (Q v).tsupport ⊆ v.tsupport) :
    Q ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; W', F'⟯ Cₛ^∞⟮I; V', E'⟯ m := by
  induction m generalizing P Q with
  | zero =>
    -- The commutators `[P, a]` vanish, so the commutators `-[Q, a]`, their transposes, vanish.
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun a ↦ neg_eq_zero.1 ?_
    have h := hPQ.smulCommutator hβE hβF
      (tsupport_complexDifferentialOperators_section_apply_subset hP) hQs a
    rw [smulCommutator_eq_zero_of_mem_differentialOperators_zero hP a] at h
    exact h.unique hβE hβE' .zero
  | succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun a ↦ ?_
    have hQa : ∀ v, ((-smulCommutator ℂ a Q) v).tsupport ⊆ v.tsupport := fun v ↦
      (ContMDiffSection.tsupport_subset_iff (ContMDiffSection.isClosed_tsupport v)).2
        fun x hx ↦ by
          have h₁ : Q (a • v) x = 0 := (Q (a • v)).eq_zero_of_notMem_tsupport fun h ↦
            hx (((hQs _).trans (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra
              a v)) h).2
          have h₂ : Q v x = 0 := (Q v).eq_zero_of_notMem_tsupport fun h ↦ hx (hQs v h)
          simp [h₁, h₂, ContMDiffSection.smul_apply_of_normedAlgebra]
    simpa using neg_mem <| ih (hPQ.smulCommutator hβE hβF
      (tsupport_complexDifferentialOperators_section_apply_subset hP) hQs a)
      (smulCommutator_mem_differentialOperators hP a) hQa

end Unique

end General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity EM μ)

/-! ### Transposes between bundles -/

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

/-! #### The scalar operators `g ↦ βF (P (g s)) t` -/

section Coeff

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

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F']
  [VectorBundle ℂ W' F'] in
private theorem pairingCoeff_apply (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    pairingCoeff βF hβF P s t g x = βF x (P (g • s) x) (t x) := by
  simp [pairingCoeff]

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F']
  [VectorBundle ℂ W' F'] in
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

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `βF (P (g s)) t` vanishes off the closed support of `g`. -/
private theorem pairingCoeff_apply_eq_zero_of_notMem_tsupport
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} {x : M} (hx : x ∉ tsupport g) :
    pairingCoeff βF hβF P s t g x = 0 := by
  rw [pairingCoeff_apply, complexDifferentialOperators_section_apply_eq_zero_of_notMem_tsupport hP
    fun h ↦ hx ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra g s h).1),
    map_zero, LinearMap.zero_apply]

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F']
  [VectorBundle ℂ W' F'] in
/-- The operators `g ↦ βF (P (g s)) t` are integrable on compactly supported `g`. -/
private theorem integrable_pairingCoeff
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    Integrable (fun x ↦ pairingCoeff βF hβF P s t g x) μ :=
  (pairingCoeff βF hβF P s t g).contMDiff.continuous.integrable_of_hasCompactSupport
    (hg.mono' fun _ hx ↦ by_contra fun h ↦
      hx (pairingCoeff_apply_eq_zero_of_notMem_tsupport hP s t h))

end Coeff

/-! #### The transposed coefficients -/

section TransposeCoeff

/-- The smooth function `T` with `∫ βF (P (g s)) t dμ = ∫ g T dμ` for all compactly supported
`g`. -/
private def transposeCoeffFun
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (LinearMap.exists_forall_integral_apply_eq_integral_mul_of_hasSmoothPositiveDensity hμ
    (pairingCoeff_mem (βF := βF) (hβF := hβF) hP s t)).choose

variable (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
  Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem integral_pairingCoeff (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, pairingCoeff βF hβF P s t g x ∂μ =
      ∫ x, g x * transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t s x ∂μ :=
  (LinearMap.exists_forall_integral_apply_eq_integral_mul_of_hasSmoothPositiveDensity hμ
    (pairingCoeff_mem (βF := βF) (hβF := hβF) hP s t)).choose_spec g hg

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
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

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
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

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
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

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem integral_pairingCoeff_eq (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, pairingCoeff βF hβF P s t g x ∂μ =
      ∫ x, g x * transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x ∂μ :=
  integral_pairingCoeff hμ hP t s hg

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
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

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [VectorBundle ℂ W' F'] in
/-- `T` is additive in the section `t` of `F'`. -/
private theorem transposeCoeff_add_left (t₁ t₂ : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP (t₁ + t₂) s =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t₁ s +
        transposeCoeff (βF := βF) (hβF := hβF) hμ hP t₂ s :=
  transposeCoeffFun_eq_add hμ hP fun g x ↦ by simp [pairingCoeff_apply]

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] in
/-- `T` is complex-homogeneous in the section `t` of `F'`. -/
private theorem transposeCoeff_smul_left (c : ℂ) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP (c • t) s =
      c • transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s :=
  transposeCoeffFun_eq_smul hμ hP c fun g x ↦ by simp [pairingCoeff_apply]

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `T t s` vanishes off the closed support of `t`. -/
private theorem transposeCoeff_apply_eq_zero_of_notMem_tsupport {t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯}
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) {x : M} (hx : x ∉ t.tsupport) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x = 0 := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero (I := 𝓘(ℝ, EM)) (μ := μ)
    (map_continuous _).continuousOn (ContMDiffSection.isClosed_tsupport t).isOpen_compl
    (fun g hg hgt ↦ ?_) hx
  rw [← integral_pairingCoeff_eq hμ hP t s hg]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ t.tsupport
  · exact pairingCoeff_apply_eq_zero_of_notMem_tsupport hP s t fun h ↦ hgt h hy
  · simp [pairingCoeff_apply, t.eq_zero_of_notMem_tsupport hy]

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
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

variable (hβE) in
include hβE in
omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `T t s x` depends only on `s x`: it vanishes when `s x = 0`. Over a compact neighbourhood of
`x`, dual frames of `βE` write `s` as `∑ₖ βE s (e k) • r k`. -/
private theorem transposeCoeff_apply_eq_zero (hβEp : ∀ x, (βE x).IsPerfPair)
    (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) {s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} {x : M} (hsx : s x = 0) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace EM M
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨N, r, e, -, hre⟩ :=
    hK.exists_sum_pairing_smul_eq hβE fun x ↦ (hβEp x).bijective_left
  set c : Fin N → C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun k ↦ sectionPairing βE hβE (e k) s
  have hloc : ∀ᶠ y in 𝓝 x, (s - ∑ k, c k • r k) y = 0 := by
    filter_upwards [hKx] with y hy
    simp [c, ContMDiffSection.coe_sum, hre y hy (s y)]
  have h0 := transposeCoeff_apply_eq_zero_of_eventuallyEq (βF := βF) (hβF := hβF) hμ hP t hloc
  simp only [map_sub, map_sum, transposeCoeff_smul_function, ContMDiffMap.coe_sub,
    Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    sub_eq_zero] at h0
  simp [h0, c, hsx]

end TransposeCoeff

/-! #### Construction of the transpose -/

section Construct

variable (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
  Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (hβEp : ∀ x, (βE x).IsPerfPair)

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- A smooth section of `E` through a given vector `y ∈ E x`. -/
private def sectionThrough (x : M) (y : E x) : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ :=
  (ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset (I := 𝓘(ℝ, EM)) (n := ∞) (F := V)
    (V := E) x y univ_mem).choose

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [(x : M) → Module ℂ (E x)] [VectorBundle ℂ V E] in
private theorem sectionThrough_apply (x : M) (y : E x) :
    sectionThrough (EM := EM) (V := V) x y x = y :=
  (ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset (I := 𝓘(ℝ, EM)) (n := ∞) (F := V)
    (V := E) x y univ_mem).choose_spec.1

/-- The functional `y ↦ T t s x` on `E x`, for any smooth section `s` through `y`. -/
private def transposeFunctional (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (x : M) : E x →ₗ[ℂ] ℂ where
  toFun y := transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (sectionThrough x y) x
  map_add' y₁ y₂ := by
    have h := transposeCoeff_apply_eq_zero (hβE := hβE) (hβF := hβF) (hμ := hμ) (hP := hP) hβEp t
      (s := sectionThrough x (y₁ + y₂) - (sectionThrough x y₁ + sectionThrough x y₂)) (x := x)
      (by simp [sectionThrough_apply])
    simpa [sub_eq_zero] using h
  map_smul' c y := by
    have h := transposeCoeff_apply_eq_zero (hβE := hβE) (hβF := hβF) (hμ := hμ) (hP := hP) hβEp t
      (s := sectionThrough x (c • y) - c • sectionThrough x y) (x := x)
      (by simp [sectionThrough_apply])
    simpa [sub_eq_zero] using h

omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem transposeFunctional_def (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (x : M) (y : E x) :
    transposeFunctional (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x y =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (sectionThrough x y) x :=
  (rfl)

omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem transposeFunctional_apply (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (x : M) :
    transposeFunctional (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x (s x) =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x := by
  have h := transposeCoeff_apply_eq_zero (hβE := hβE) (hβF := hβF) (hμ := hμ) (hP := hP) hβEp t
    (s := sectionThrough x (s x) - s) (x := x) (by simp [sectionThrough_apply])
  simpa [sub_eq_zero, transposeFunctional_def] using h

omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- The perfect pairing `βE` represents the field `transposeFunctional t` by a smooth section of
`E'`. -/
private theorem exists_transposeSection (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    ∃ q : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯, ∀ x, (βE x).flip (q x) =
      transposeFunctional (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x :=
  exists_section_forall_pairing_eq (β := fun x ↦ (βE x).flip)
    (fun (s' : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) ↦ by
      simpa only [LinearMap.flip_apply] using hβE s s')
    (fun x ↦ (hβEp x).bijective_right) _ fun s ↦
      (transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s).contMDiff.congr fun x ↦
        transposeFunctional_apply hμ hP hβEp t s x

omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem pairing_choose_exists_transposeSection (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (x : M)
    (y : E x) :
    βE x y ((exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).choose x) =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (sectionThrough x y) x := by
  simpa [transposeFunctional_def] using congrArg (· y)
    ((exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).choose_spec x)

/-- The transpose of `P`. -/
private def transposeOp : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ where
  toFun t := (exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).choose
  map_add' t₁ t₂ := ContMDiffSection.ext fun x ↦
    (hβEp x).bijective_right.injective <| LinearMap.ext fun y ↦ by
      simp [pairing_choose_exists_transposeSection, transposeCoeff_add_left]
  map_smul' c t := ContMDiffSection.ext fun x ↦
    (hβEp x).bijective_right.injective <| LinearMap.ext fun y ↦ by
      simp [pairing_choose_exists_transposeSection, transposeCoeff_smul_left]

/-- `βE (s x) (Q t x) = T t s x`. -/
private theorem pairing_transposeOp (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    (x : M) :
    βE x (s x) (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x) =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x := by
  rw [← transposeFunctional_apply (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t s x]
  exact pairing_choose_exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x
    (s x)

/-- The transpose does not enlarge supports. -/
private theorem tsupport_transposeOp_subset (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).tsupport ⊆ t.tsupport :=
  (ContMDiffSection.tsupport_subset_iff (ContMDiffSection.isClosed_tsupport t)).2 fun x hx ↦
    (hβEp x).bijective_right.injective <| LinearMap.ext fun y ↦ by
      simp [transposeOp, pairing_choose_exists_transposeSection,
        transposeCoeff_apply_eq_zero_of_notMem_tsupport hμ hP _ hx]

/-- The transpose identity when `u` has compact support: dual frames of `βE` over the support of
`u` write `u = ∑ₖ cₖ rₖ`, and `∫ βF (P (cₖ rₖ)) t dμ = ∫ cₖ T t rₖ dμ`. -/
private theorem integral_pairing_transposeOp_of_isCompact (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} (hu : IsCompact u.tsupport) :
    ∫ x, βF x (P u x) (t x) ∂μ =
      ∫ x, βE x (u x) (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x) ∂μ := by
  obtain ⟨N, r, e, -, hre⟩ := hu.exists_sum_pairing_smul_eq hβE fun x ↦ (hβEp x).bijective_left
  set c : Fin N → C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun k ↦ sectionPairing βE hβE (e k) u
  have hc (k : Fin N) : HasCompactSupport (c k) := by
    rw [show ⇑(c k) = fun x ↦ βE x (u x) (e k x) from funext (sectionPairing_apply _ _)]
    exact hasCompactSupport_pairing_of_isCompact_tsupport βE (.inl hu)
  have hu_eq : u = ∑ k, c k • r k := ContMDiffSection.ext fun x ↦ by
    by_cases hx : x ∈ u.tsupport
    · simpa [c, ContMDiffSection.coe_sum, ContMDiffSection.smul_apply_of_normedAlgebra] using
        (hre x hx (u x)).symm
    · simp [c, ContMDiffSection.coe_sum, u.eq_zero_of_notMem_tsupport hx]
  have hl (x : M) : βF x (P u x) (t x) = ∑ k, pairingCoeff βF hβF P (r k) t (c k) x := by
    conv_lhs => rw [hu_eq]
    simp [pairingCoeff_apply, ContMDiffSection.coe_sum]
  have hr (x : M) :
      βE x (u x) (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x) =
        ∑ k, c k x * transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (r k) x := by
    conv_lhs => rw [hu_eq]
    simp [ContMDiffSection.coe_sum, ContMDiffSection.smul_apply_of_normedAlgebra,
      pairing_transposeOp]
  simp only [hl, hr]
  rw [integral_finsetSum _ fun k _ ↦ integrable_pairingCoeff hP (r k) t (hc k),
    integral_finsetSum _ fun k _ ↦ ContMDiffMap.integrable_mul_of_hasCompactSupport (.inl (hc k))]
  exact Finset.sum_congr rfl fun k _ ↦ integral_pairingCoeff_eq hμ hP t (r k) (hc k)

/-- **The transpose identity.** `∫ βF (P u) v dμ = ∫ βE u (Q v) dμ` whenever `u` or `v` has compact
support. When `v` has compact support, cut `u` off by a compactly supported function equal to `1`
near the support of `v`. -/
private theorem isPairingTranspose_transposeOp :
    LinearMap.IsPairingTranspose βE βF P
      (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp) μ := by
  refine LinearMap.isPairingTranspose_iff.2 fun u v huv ↦ ?_
  rcases huv with hu | hv
  · exact integral_pairing_transposeOp_of_isCompact hμ hP hβEp v hu
  obtain ⟨χ, hχ, hχ1, hχc, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset (I := 𝓘(ℝ, EM)) hv isOpen_univ
      (subset_univ _)
  set g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.ofReal ⟨χ, hχ⟩
  have hg (y : M) : g y = χ y := ContMDiffMap.ofReal_apply _ y
  have hgc : HasCompactSupport g := ContMDiffMap.hasCompactSupport_ofReal.2 hχc
  have hgu : IsCompact (g • u).tsupport :=
    ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hgc u
  calc ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, βF x (P (g • u) x) (v x) ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ v.tsupport
        · -- `u - g u` vanishes near `x`, where `g = 1`.
          have h0 : P (u - g • u) x = 0 :=
            complexDifferentialOperators_section_apply_eq_zero_of_eventuallyEq hP
              ((hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy ↦ by
                simp [ContMDiffSection.smul_apply_of_normedAlgebra, hg, hy])
          rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
          simp only [h0]
        · simp [v.eq_zero_of_notMem_tsupport hx]
    _ = ∫ x, βE x ((g • u) x)
          (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp v x) ∂μ :=
        integral_pairing_transposeOp_of_isCompact hμ hP hβEp v hgu
    _ = _ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ v.tsupport
        · simp [ContMDiffSection.smul_apply_of_normedAlgebra, hg, hχ1.self_of_nhdsSet x hx]
        · have hQ := ContMDiffSection.eq_zero_of_notMem_tsupport _ fun h ↦ hx
            (tsupport_transposeOp_subset (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp v h)
          simp [hQ]

end Construct

/-! ### Existence of transposes -/

variable (hβE hβF) in
include hμ hβE hβF in
/-- **Transposes of differential operators between vector bundles.** Let `E`, `F`, `E'` and `F'`
be smooth complex vector bundles of finite rank over a σ-compact manifold `M` without boundary,
with fibrewise complex-bilinear pairings `βE` of `E` with `E'` and `βF` of `F` with `F'`, smooth on
smooth sections, `βE` being a perfect pairing at every point. Let `μ` be a measure on `M` with a
smooth positive density. Then every complex differential operator `P : Γ(E) → Γ(F)` of order at
most `m` has a transpose `Q : Γ(F') → Γ(E')` which is a complex differential operator of order at
most `m`:

`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ`

for all smooth sections `u` of `E` and `v` of `F'` one of which has compact support. -/
theorem _root_.LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity
    (hβEp : ∀ x, (βE x).IsPerfPair)
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) :
    ∃ Q ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯
        Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ m,
      LinearMap.IsPairingTranspose βE βF P Q μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hPQ := isPairingTranspose_transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp
  exact ⟨_, hPQ.mem_differentialOperators hβE hβF (fun x ↦ (hβEp x).bijective_right.injective) hP
    (tsupport_transposeOp_subset (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp), hPQ⟩

variable (hβE hβF) in
include hμ hβE hβF in
/-- **The transpose of a differential operator between vector bundles.** Under the hypotheses of
`LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`,
`LinearMap.pairingTranspose βE βF P μ` is a transpose of `P`. -/
theorem _root_.LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity
    (hβEp : ∀ x, (βE x).IsPerfPair)
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) :
    LinearMap.IsPairingTranspose βE βF P (P.pairingTranspose (V' := V') (W' := W') βE βF μ) μ := by
  obtain ⟨Q, -, hPQ⟩ :=
    LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp hP
  exact hPQ.isPairingTranspose_pairingTranspose

variable (hβE hβF) in
include hμ hβE hβF in
/-- Under the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`, the
transpose `LinearMap.pairingTranspose βE βF P μ` of a complex differential operator of order at
most `m` is a complex differential operator of order at most `m`. -/
theorem _root_.LinearMap.pairingTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity
    (hβEp : ∀ x, (βE x).IsPerfPair)
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) :
    P.pairingTranspose (V' := V') (W' := W') βE βF μ ∈
      differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯
        Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ m := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨Q, hQ, hPQ⟩ :=
    LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp hP
  rwa [hPQ.pairingTranspose_eq hβE fun x ↦ (hβEp x).bijective_right.injective]

variable (hβE hβF) in
include hμ hβE hβF in
/-- Under the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`,
`LinearMap.pairingTranspose βE βF P μ` is characterised as the transpose of `P`. -/
theorem _root_.LinearMap.pairingTranspose_eq_iff_of_hasSmoothPositiveDensity
    (hβEp : ∀ x, (βE x).IsPerfPair)
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)
    {Q : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯} :
    P.pairingTranspose βE βF μ = Q ↔ LinearMap.IsPairingTranspose βE βF P Q μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact (LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp
    hP).pairingTranspose_eq_iff hβE fun x ↦ (hβEp x).bijective_right.injective

variable (hβE hβF) in
include hμ hβE hβF in
/-- **Integration by parts** for a complex differential operator `P` between vector bundles, under
the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`:
`∫ βF (P u) v dμ = ∫ βE u (Pᵗ v) dμ` whenever `u` or `v` has compact support. -/
theorem
  _root_.LinearMap.integral_pairing_eq_integral_pairing_pairingTranspose_of_hasSmoothPositiveDensity
    (hβEp : ∀ x, (βE x).IsPerfPair)
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)
    {u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} {v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯}
    (huv : IsCompact u.tsupport ∨ IsCompact v.tsupport) :
    ∫ x, βF x (P u x) (v x) ∂μ =
      ∫ x, βE x (u x) (P.pairingTranspose (V' := V') βE βF μ v x) ∂μ :=
  (LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp
    hP).integral_pairing_eq huv

variable (hβE hβF) in
include hμ hβE hβF in
/-- Under the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`, the
transpose `LinearMap.pairingTranspose βE βF P μ` does not enlarge supports. -/
theorem _root_.LinearMap.tsupport_pairingTranspose_apply_subset_of_hasSmoothPositiveDensity
    (hβEp : ∀ x, (βE x).IsPerfPair)
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)
    (v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    (P.pairingTranspose (V' := V') βE βF μ v).tsupport ⊆ v.tsupport :=
  tsupport_complexDifferentialOperators_section_apply_subset
    (LinearMap.pairingTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity hμ hβE hβF
      hβEp hP) v

variable (hβE hβF) in
include hμ hβE hβF in
/-- Under the hypotheses of `LinearMap.exists_isPairingTranspose_of_hasSmoothPositiveDensity`, the
transpose of a sum of complex differential operators is the sum of their transposes. -/
theorem _root_.LinearMap.pairingTranspose_add_of_hasSmoothPositiveDensity
    (hβEp : ∀ x, (βE x).IsPerfPair) {k : ℕ}
    {P₁ P₂ : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯}
    (hP₁ : P₁ ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)
    (hP₂ : P₂ ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ k) :
    (P₁ + P₂).pairingTranspose (V' := V') (W' := W') βE βF μ =
      P₁.pairingTranspose βE βF μ + P₂.pairingTranspose βE βF μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact ((LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp
      hP₁).add hβE hβF
    (LinearMap.isPairingTranspose_pairingTranspose_of_hasSmoothPositiveDensity hμ hβE hβF hβEp hP₂)
    (tsupport_complexDifferentialOperators_section_apply_subset hP₁)
    (tsupport_complexDifferentialOperators_section_apply_subset hP₂)
    (LinearMap.tsupport_pairingTranspose_apply_subset_of_hasSmoothPositiveDensity hμ hβE hβF hβEp
      hP₁)
    (LinearMap.tsupport_pairingTranspose_apply_subset_of_hasSmoothPositiveDensity hμ hβE hβF hβEp
      hP₂)).pairingTranspose_eq hβE fun x ↦ (hβEp x).bijective_right.injective

end TauCeti
