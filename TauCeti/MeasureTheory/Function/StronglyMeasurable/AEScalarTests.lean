/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.ScalarTests
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Operator.Norming
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Completion
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Almost everywhere Pettis measurability

Scalar a.e. measurability and an essentially separable range characterize a.e. strong
measurability. On a complete separable supporting subspace, any separating family of
continuous linear functionals suffices. Each scalar test may have its own exceptional null
set. The full-dual criterion requires no completeness of the target or supporting subspace.

Scalar tests also detect a.e. equality: two functions agree a.e. if a separating family of
functionals does not distinguish them a.e. (`TauCeti.ae_eq_of_separating_tests`). In a separable
inner product space, the inner products with constant vectors are such a family
(`TauCeti.ae_eq_of_forall_inner`); for an a.e. strongly measurable function, the inner products
with the vectors of a set with trivial orthogonal complement suffice, in any inner product space
(`TauCeti.ae_eq_zero_of_forall_mem_inner`). Two fields of continuous linear maps into an
inner product space agree a.e. if their entries in countable bases do
(`TauCeti.ae_eq_of_forall_inner_apply_ae_eq`). They also detect a.e. norm bounds: over `ℝ` or
`ℂ`, an a.e. strongly measurable function is bounded a.e. by `b` once the real parts of all its
scalar tests of norm at most one are
(`MeasureTheory.AEStronglyMeasurable.ae_norm_le_of_forall_ae_abs_re_le`). This holds uniformly over
an arbitrary, possibly uncountable, family of functions with values in one separable set
(`TopologicalSpace.IsSeparable.ae_forall_norm_le_of_forall_ae_abs_re_le`). In particular, bounds on
the fixed finite combinations of scalar coefficients bound the norms of all finite sums over a
countable orthonormal family (`Orthonormal.ae_forall_norm_sum_smul_le`).

The proofs apply the pointwise Pettis criteria to the null-measurable σ-algebra and then
use Mathlib's `aestronglyMeasurable_iff_nullMeasurable_separable` to return to the original
measure space.

The criteria persist for a σ-algebra `m` other than the ambient σ-algebra of the measure, for
instance a sub-σ-algebra: `AEStronglyMeasurable[m]` asks for an `m`-strongly measurable version,
while the exceptional null sets are ambient null sets
(`TauCeti.aestronglyMeasurable_iff_aestronglyMeasurable_separating_tests` and
`TauCeti.aestronglyMeasurable_iff_aestronglyMeasurable_scalar_tests`). The null-measurable route
is unavailable there, since ambient null sets need not belong to `m`. Instead, countably many
tests embed the complete separable supporting subspace into a countable power of the scalar
field, and Mathlib's Lusin–Souslin theorem `Continuous.measurableEmbedding` inverts this embedding
measurably. Completeness of the supporting subspace is used here, also in the full-dual form.

The same tests characterize a.e. finite strong measurability, which asks for approximation by
simple functions supported on sets of finite measure, for arbitrary measures: essential
separability and a.e. finite strong measurability of the scalar evaluations suffice. The
support condition is detected by countably many tests. If every test from a family separating a
separable supporting subspace vanishes a.e. off a measurable set on which the measure is
σ-finite, so does the function (`TauCeti.exists_set_sigmaFinite_of_separating_tests`). No
measurability is needed for this support statement.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, §1.1.b, Theorem 1.1.20 and Corollaries 1.1.21–1.1.25.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

section CountableTests

variable {𝕜 X S : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace S] {μ : Measure S}

/-- Scalar a.e. equality against a separating family implies vector a.e. equality on a
common separable supporting subspace. Neither strong measurability nor completeness is
needed: essential separability permits a common exceptional set for countably many tests. -/
theorem ae_eq_of_separating_tests {E : Submodule 𝕜 X} [SeparableSpace E]
    {Y : Set (StrongDual 𝕜 X)} (hsep : ∀ x ∈ E, (∀ x' ∈ Y, x' x = 0) → x = 0)
    {f g : S → X} (hf : ∀ᵐ s ∂μ, f s ∈ E) (hg : ∀ᵐ s ∂μ, g s ∈ E)
    (htest : ∀ x' ∈ Y, (fun s ↦ x' (f s)) =ᵐ[μ] fun s ↦ x' (g s)) :
    f =ᵐ[μ] g := by
  obtain ⟨Y₀, hY₀, hY₀c, hsep₀⟩ := E.exists_countable_separating_subset hsep
  have : Countable Y₀ := hY₀c.to_subtype
  filter_upwards [hf, hg, ae_all_iff.2
    (fun y : Y₀ ↦ htest y (hY₀ y.property))] with s hs ht heq
  refine sub_eq_zero.1 (hsep₀ _ (E.sub_mem hs ht) fun x' hx' ↦ ?_)
  rw [map_sub, sub_eq_zero]
  exact heq ⟨x', hx'⟩

/-- **Common σ-finite support from separating tests.** Suppose `f` is essentially valued in a
separable linear subspace `E`, and every scalar evaluation from a family separating the points
of `E` vanishes a.e. off some measurable set on which `μ` is σ-finite. Then `f` itself vanishes
a.e. off a single measurable set on which `μ` is σ-finite. No measurability of `f` or of its
scalar evaluations is assumed, and `μ` is arbitrary. -/
theorem exists_set_sigmaFinite_of_separating_tests {E : Submodule 𝕜 X} [SeparableSpace E]
    {Y : Set (StrongDual 𝕜 X)} (hsep : ∀ x ∈ E, (∀ x' ∈ Y, x' x = 0) → x = 0)
    {f : S → X} (hf : ∀ᵐ s ∂μ, f s ∈ E)
    (htest : ∀ x' ∈ Y, ∃ t, MeasurableSet t ∧ (fun s ↦ x' (f s)) =ᵐ[μ.restrict tᶜ] 0 ∧
      SigmaFinite (μ.restrict t)) :
    ∃ t, MeasurableSet t ∧ f =ᵐ[μ.restrict tᶜ] 0 ∧ SigmaFinite (μ.restrict t) := by
  obtain ⟨Y₀, hY₀, hY₀c, hsep₀⟩ := E.exists_countable_separating_subset hsep
  have : Countable Y₀ := hY₀c.to_subtype
  choose t ht hft htσ using fun y : Y₀ ↦ htest y (hY₀ y.property)
  refine ⟨⋃ y, t y, .iUnion ht, ?_, inferInstance⟩
  have hft' (y : Y₀) : (fun s ↦ (y : StrongDual 𝕜 X) (f s)) =ᵐ[μ.restrict (⋃ y, t y)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.2 (subset_iUnion t y)) (hft y)
  filter_upwards [ae_restrict_of_ae hf, ae_all_iff.2 hft'] with s hs h0
  exact hsep₀ _ hs fun x' hx' ↦ h0 ⟨x', hx'⟩

end CountableTests

/-- Two functions with values in a separable inner product space agree a.e. if their inner
products with every constant vector agree a.e. This is the form of Mathlib's
`MeasureTheory.ae_eq_zero_of_forall_inner` for two functions. -/
theorem ae_eq_of_forall_inner {𝕜 H S : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [SecondCountableTopology H] [MeasurableSpace S] {μ : Measure S}
    {f g : S → H} (h : ∀ v : H, (fun s ↦ inner 𝕜 v (f s)) =ᵐ[μ] fun s ↦ inner 𝕜 v (g s)) :
    f =ᵐ[μ] g := by
  refine (sub_ae_eq_zero _ _).1 (ae_eq_zero_of_forall_inner (𝕜 := 𝕜) fun v ↦ ?_)
  filter_upwards [h v] with x hx
  simp [inner_sub_right, hx]

/-- An a.e. strongly measurable function `U` with values in an inner product space vanishes a.e. if
`⟪v, U s⟫` vanishes a.e. for every `v` in a set `S` whose span has trivial orthogonal complement;
in a Hilbert space, this says that the span of `S` is dense
(`Submodule.topologicalClosure_eq_top_iff`). The exceptional null set may depend on `v`, `S` may be
uncountable, and the space need not be separable. -/
theorem ae_eq_zero_of_forall_mem_inner {𝕜 H α : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace α] {μ : Measure α} {S : Set H}
    (hS : (Submodule.span 𝕜 S)ᗮ = ⊥) {U : α → H} (hU : AEStronglyMeasurable U μ)
    (h : ∀ v ∈ S, (fun s ↦ inner 𝕜 v (U s)) =ᵐ[μ] 0) : U =ᵐ[μ] 0 := by
  -- The values of `U` lie almost everywhere in a separable subspace, whose points are separated by
  -- the inner products with the vectors of `S`.
  obtain ⟨t, ht, hUt⟩ := hU.isSeparable_ae_range
  have : SeparableSpace (Submodule.span 𝕜 t) := (ht.span (R := 𝕜)).separableSpace
  refine ae_eq_of_separating_tests (E := Submodule.span 𝕜 t) (Y := innerSL 𝕜 '' S)
    (fun x _ hx ↦ ?_) (hUt.mono fun _ hs ↦ Submodule.subset_span hs)
    (.of_forall fun _ ↦ Submodule.zero_mem _) ?_
  · rw [← Submodule.mem_bot 𝕜, ← hS, Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => simpa using hx _ (mem_image_of_mem _ hv)
    | zero => exact inner_zero_left _
    | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
    | smul c v _ hv => rw [inner_smul_left, hv, mul_zero]
  · rintro _ ⟨v, hv, rfl⟩
    filter_upwards [h v hv] with s hs
    simpa using hs

/-- Two fields of continuous linear maps `E →L[𝕜] F` agree a.e. if all their entries
`⟪A s (b i), b' j⟫` in bases `b` of `E` and `b'` of `F`, indexed by countable types, agree a.e.:
the entries determine an operator, and countably many null sets have a null union. -/
theorem ae_eq_of_forall_inner_apply_ae_eq {𝕜 E F S ι κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [Countable ι] [Countable κ] [MeasurableSpace S] {μ : Measure S} {A B : S → E →L[𝕜] F}
    (b : Module.Basis ι 𝕜 E) (b' : Module.Basis κ 𝕜 F)
    (h : ∀ i j, (fun s ↦ inner 𝕜 (A s (b i)) (b' j)) =ᵐ[μ] fun s ↦ inner 𝕜 (B s (b i)) (b' j)) :
    A =ᵐ[μ] B := by
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ h i j] with s hs
  exact ContinuousLinearMap.coe_injective
    (b.ext fun i ↦ InnerProductSpace.ext_inner_right_basis b' fun j ↦ hs i j)

section Separating

variable {𝕜 X S : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace S] {μ : Measure S}

/-- **A.e. Pettis measurability with separating tests.** A function essentially valued in a
complete separable subspace is a.e. strongly measurable exactly when each scalar evaluation
from a family separating that subspace is a.e. measurable. No separability of the scalar field
is assumed. -/
theorem aestronglyMeasurable_iff_separating_tests
    {E : Submodule 𝕜 X} [CompleteSpace E] [SeparableSpace E]
    {Y : Set (StrongDual 𝕜 X)} (hsep : ∀ x ∈ E, (∀ x' ∈ Y, x' x = 0) → x = 0)
    {f : S → X} (hf : ∀ᵐ s ∂μ, f s ∈ E) :
    AEStronglyMeasurable f μ ↔ ∀ x' ∈ Y, AEMeasurable (fun s ↦ x' (f s)) μ := by
  classical
  refine ⟨fun h x' _ ↦ (x'.continuous.comp_aestronglyMeasurable h).aemeasurable, ?_⟩
  intro htest
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine aestronglyMeasurable_zero.congr ?_
    filter_upwards [hf] with s hs
    exact congrArg Subtype.val (Subsingleton.elim (0 : E) ⟨f s, hs⟩)
  -- A nonzero vector of the separable space `E` spans a copy of `𝕜`, so `𝕜` is second countable.
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have : SecondCountableTopology 𝕜 :=
    (ContinuousLinearEquiv.toSpanNonzeroSingleton 𝕜 e he).toHomeomorph.isEmbedding
      |>.secondCountableTopology
  let g : S → X := fun s ↦ if f s ∈ E then f s else 0
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hf] with s hs using (ite_eq_left hs).symm
  have hgE : ∀ s, g s ∈ E := fun s ↦ by
    dsimp only [g]
    split_ifs with hs
    · exact hs
    · exact E.zero_mem
  have hg : StronglyMeasurable[inferInstanceAs (MeasurableSpace
      (NullMeasurableSpace S μ))] g := by
    apply (stronglyMeasurable_iff_separating_tests E hsep hgE).2
    intro x' hx'
    exact ((htest x' hx').congr (hfg.fun_comp x')).nullMeasurable
  exact ((MeasureTheory.stronglyMeasurable_nullMeasurableSpace_iff hg.isSeparable_range).1
    hg).congr hfg.symm

end Separating

section FiniteSeparating

variable {𝕜 X S : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [MeasurableSpace S] {μ : Measure S}

/-- **A.e. finite Pettis measurability with separating tests.** A function essentially valued
in a complete separable subspace is a.e. finitely strongly measurable exactly when each scalar
evaluation from a family separating that subspace is. The measure is arbitrary, and no
measurable structure on the scalar field is involved. -/
theorem aefinStronglyMeasurable_iff_separating_tests
    {E : Submodule 𝕜 X} [CompleteSpace E] [SeparableSpace E]
    {Y : Set (StrongDual 𝕜 X)} (hsep : ∀ x ∈ E, (∀ x' ∈ Y, x' x = 0) → x = 0)
    {f : S → X} (hf : ∀ᵐ s ∂μ, f s ∈ E) :
    AEFinStronglyMeasurable f μ ↔ ∀ x' ∈ Y, AEFinStronglyMeasurable (fun s ↦ x' (f s)) μ := by
  refine ⟨fun h x' _ ↦ x'.continuous.comp_aefinStronglyMeasurable h x'.map_zero,
    fun htest ↦ ?_⟩
  rw [aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite]
  refine ⟨?_, exists_set_sigmaFinite_of_separating_tests hsep hf fun x' hx' ↦
    (htest x' hx').exists_set_sigmaFinite⟩
  borelize 𝕜
  exact (aestronglyMeasurable_iff_separating_tests hsep hf).2 fun x' hx' ↦
    (htest x' hx').aemeasurable

end FiniteSeparating

section RCLike

variable {𝕜 X S : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [MeasurableSpace S] {μ : Measure S}

/-- **A.e. Pettis measurability.** A function is a.e. strongly measurable exactly when it
is essentially valued in a closed separable linear subspace and all continuous linear
scalar evaluations are a.e. measurable. The exceptional null set may depend on the test. -/
theorem aestronglyMeasurable_iff_scalar_tests {f : S → X} :
    AEStronglyMeasurable f μ ↔
      (∃ E : Submodule 𝕜 X, IsClosed (E : Set X) ∧ IsSeparable (E : Set X) ∧
        ∀ᵐ s ∂μ, f s ∈ E) ∧
      ∀ x' : StrongDual 𝕜 X, AEMeasurable (fun s ↦ x' (f s)) μ := by
  classical
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨⟨E, hEc, hEs, hE⟩, -⟩ :=
      (stronglyMeasurable_iff_scalar_tests (𝕜 := 𝕜) _).1 hf.stronglyMeasurable_mk
    refine ⟨⟨E, hEc, hEs, ?_⟩,
      fun x' ↦ (x'.continuous.comp_aestronglyMeasurable hf).aemeasurable⟩
    filter_upwards [hf.ae_eq_mk] with s hs
    rw [hs]
    exact hE s
  rintro ⟨⟨E, hEc, hEs, hfE⟩, htest⟩
  let g : S → X := fun s ↦ if f s ∈ E then f s else 0
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hfE] with s hs using (ite_eq_left hs).symm
  have hgE : ∀ s, g s ∈ E := fun s ↦ by
    dsimp only [g]
    split_ifs with hs
    · exact hs
    · exact E.zero_mem
  have hg : StronglyMeasurable[inferInstanceAs (MeasurableSpace
      (NullMeasurableSpace S μ))] g := by
    let : MeasurableSpace S := inferInstanceAs (MeasurableSpace (NullMeasurableSpace S μ))
    apply (stronglyMeasurable_iff_scalar_tests (𝕜 := 𝕜) _).2
    exact ⟨⟨E, hEc, hEs, hgE⟩,
      fun x' ↦ ((htest x').congr (hfg.fun_comp x')).nullMeasurable⟩
  exact ((MeasureTheory.stronglyMeasurable_nullMeasurableSpace_iff hg.isSeparable_range).1
    hg).congr hfg.symm

/-- **A.e. finite Pettis measurability.** For an arbitrary measure, a function is a.e. finitely
strongly measurable exactly when it is essentially valued in a closed separable linear subspace
and all continuous linear scalar evaluations are a.e. finitely strongly measurable. -/
theorem aefinStronglyMeasurable_iff_scalar_tests {f : S → X} :
    AEFinStronglyMeasurable f μ ↔
      (∃ E : Submodule 𝕜 X, IsClosed (E : Set X) ∧ IsSeparable (E : Set X) ∧
        ∀ᵐ s ∂μ, f s ∈ E) ∧
      ∀ x' : StrongDual 𝕜 X, AEFinStronglyMeasurable (fun s ↦ x' (f s)) μ := by
  refine ⟨fun h ↦ ⟨(aestronglyMeasurable_iff_scalar_tests.1
    (aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite.1 h).1).1,
    fun x' ↦ x'.continuous.comp_aefinStronglyMeasurable h x'.map_zero⟩, ?_⟩
  rintro ⟨⟨E, hEc, hEs, hfE⟩, htest⟩
  have : SeparableSpace E := hEs.separableSpace
  rw [aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite]
  exact ⟨aestronglyMeasurable_iff_scalar_tests.2
      ⟨⟨E, hEc, hEs, hfE⟩, fun x' ↦ (htest x').aemeasurable⟩,
    exists_set_sigmaFinite_of_separating_tests (Y := univ)
      (fun x _ hx ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero fun x' ↦ hx x' trivial) hfE
      fun x' _ ↦ (htest x').exists_set_sigmaFinite⟩

end RCLike

section SubSigmaAlgebra

/-! ### Strong measurability for a σ-algebra other than the ambient one -/

section Separating

variable {𝕜 X S : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {m m₀ : MeasurableSpace S} {μ : Measure[m₀] S}

/-- **A.e. Pettis measurability for an arbitrary σ-algebra, with separating tests.** Let `f` be
essentially valued in a complete separable subspace `E`, and let `Y` separate the points of `E`.
Then `f` agrees a.e. with an `m`-strongly measurable function exactly when each scalar evaluation
from `Y` does. The σ-algebra `m` need not be related to the ambient σ-algebra of `μ`, and the
exceptional null set may depend on the test. -/
theorem aestronglyMeasurable_iff_aestronglyMeasurable_separating_tests
    {E : Submodule 𝕜 X} [CompleteSpace E] [SeparableSpace E]
    {Y : Set (StrongDual 𝕜 X)} (hsep : ∀ x ∈ E, (∀ x' ∈ Y, x' x = 0) → x = 0)
    {f : S → X} (hf : ∀ᵐ s ∂μ, f s ∈ E) :
    AEStronglyMeasurable[m] f μ ↔ ∀ x' ∈ Y, AEStronglyMeasurable[m] (fun s ↦ x' (f s)) μ := by
  classical
  refine ⟨fun h x' _ ↦ x'.continuous.comp_aestronglyMeasurable h, fun htest ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine (aestronglyMeasurable_const (b := (0 : X))).congr ?_
    filter_upwards [hf] with s hs
    exact congrArg Subtype.val (Subsingleton.elim (0 : E) ⟨f s, hs⟩)
  -- A nonzero vector of the separable space `E` spans a copy of `𝕜`, so `𝕜` is second countable.
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have : SecondCountableTopology 𝕜 :=
    (ContinuousLinearEquiv.toSpanNonzeroSingleton 𝕜 e he).toHomeomorph.isEmbedding
      |>.secondCountableTopology
  obtain ⟨Y₀, hY₀, hY₀c, hsep₀⟩ := E.exists_countable_separating_subset hsep
  have : Countable Y₀ := hY₀c.to_subtype
  choose φ hφ hfφ using fun y : Y₀ ↦ htest y (hY₀ y.property)
  borelize 𝕜
  borelize (↥E)
  -- The countably many tests in `Y₀` embed the Polish space `E` into `Y₀ → 𝕜`.
  let T : E → Y₀ → 𝕜 := fun x y ↦ (y : StrongDual 𝕜 X) x
  have hT : Continuous T :=
    continuous_pi fun y ↦ (y : StrongDual 𝕜 X).continuous.comp continuous_subtypeVal
  have hTinj : Function.Injective T := by
    intro x z hxz
    refine Subtype.ext (sub_eq_zero.1 (hsep₀ _ (E.sub_mem x.property z.property)
      fun x' hx' ↦ ?_))
    rw [map_sub, sub_eq_zero]
    exact congrFun hxz ⟨x', hx'⟩
  -- A measurable left inverse of `T`, applied to the vector of test versions, is the version.
  let ψ : (Y₀ → 𝕜) → E := Function.extend T id fun _ ↦ 0
  have hψ : Measurable ψ :=
    (hT.measurableEmbedding hTinj).measurable_extend measurable_id measurable_const
  have hΦ : Measurable[m] fun s (y : Y₀) ↦ φ y s :=
    @Measurable.of_eval _ _ _ m _ _ fun y ↦ (hφ y).measurable
  refine ⟨_, continuous_subtypeVal.comp_stronglyMeasurable (hψ.comp hΦ).stronglyMeasurable, ?_⟩
  filter_upwards [hf, ae_all_iff.2 hfφ] with s hs hφs
  have : (fun y : Y₀ ↦ φ y s) = T ⟨f s, hs⟩ := funext fun y ↦ (hφs y).symm
  rw [Function.comp_apply, this]
  exact (congrArg Subtype.val (hTinj.extend_apply id _ ⟨f s, hs⟩)).symm

end Separating

section RCLike

variable {𝕜 X S : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {m m₀ : MeasurableSpace S} {μ : Measure[m₀] S}

/-- **A.e. Pettis measurability for an arbitrary σ-algebra.** A function into a Banach space
agrees a.e. with an `m`-strongly measurable function exactly when it is essentially valued in a
closed separable linear subspace and every continuous linear scalar evaluation agrees a.e. with
an `m`-strongly measurable function. The σ-algebra `m` need not be related to the ambient
σ-algebra of `μ`, and the exceptional null set may depend on the test. -/
theorem aestronglyMeasurable_iff_aestronglyMeasurable_scalar_tests {f : S → X} :
    AEStronglyMeasurable[m] f μ ↔
      (∃ E : Submodule 𝕜 X, IsClosed (E : Set X) ∧ IsSeparable (E : Set X) ∧
        ∀ᵐ s ∂μ, f s ∈ E) ∧
      ∀ x' : StrongDual 𝕜 X, AEStronglyMeasurable[m] (fun s ↦ x' (f s)) μ := by
  refine ⟨fun hf ↦ ⟨?_, fun x' ↦ x'.continuous.comp_aestronglyMeasurable hf⟩, ?_⟩
  · obtain ⟨⟨E, hEc, hEs, hE⟩, -⟩ :=
      (@stronglyMeasurable_iff_scalar_tests _ 𝕜 _ m _ _ _ _).1 hf.stronglyMeasurable_mk
    refine ⟨E, hEc, hEs, ?_⟩
    filter_upwards [hf.ae_eq_mk] with s hs
    rw [hs]
    exact hE s
  rintro ⟨⟨E, hEc, hEs, hfE⟩, htest⟩
  have : SeparableSpace E := hEs.separableSpace
  have : CompleteSpace E := hEc.completeSpace_coe
  exact (aestronglyMeasurable_iff_aestronglyMeasurable_separating_tests (Y := univ)
    (fun x _ hx ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero fun x' ↦ hx x' trivial) hfE).2
    fun x' _ ↦ htest x'

end RCLike

end SubSigmaAlgebra

end TauCeti

/-- **Scalar tests detect uniform a.e. norm bounds.** Let `g t`, for `t` in an arbitrary index type,
be functions which almost everywhere all take values in one separable set. If for every scalar test
`l` with `‖l‖ ≤ 1`, almost everywhere, the absolute value of the real part of `l ∘ g t` is bounded
by `b t` for all `t` simultaneously, then almost everywhere `‖g t‖` is bounded by `b t` for all `t`
simultaneously. The exceptional null set may depend on the test, and no measurability is needed. -/
theorem TopologicalSpace.IsSeparable.ae_forall_norm_le_of_forall_ae_abs_re_le {𝕜 X S T : Type*}
    [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace S] {μ : Measure S}
    {K : Set X}
    (hK : IsSeparable K) {g : T → S → X} {b : T → S → ℝ} (hgK : ∀ᵐ s ∂μ, ∀ t, g t s ∈ K)
    (h : ∀ l : StrongDual 𝕜 X, ‖l‖ ≤ 1 → ∀ᵐ s ∂μ, ∀ t, |RCLike.re (l (g t s))| ≤ b t s) :
    ∀ᵐ s ∂μ, ∀ t, ‖g t s‖ ≤ b t s := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have := IsScalarTower.restrictScalars ℝ 𝕜 X
  -- Countably many real functionals recover the norm on the separable set `K`.
  -- A real functional `ψ` is the real part of its `𝕜`-linear extension, of the same norm.
  obtain ⟨C, hCc, hC₁, hCn⟩ := hK.exists_countable_dual_norming (𝕜 := ℝ)
  have hC : ∀ ψ ∈ C, ∀ᵐ s ∂μ, ∀ t, ‖ψ (g t s)‖ ≤ b t s := fun ψ hψ ↦ by
    filter_upwards [h ψ.extendRCLike ((StrongDual.norm_extendRCLike ψ).trans_le (hC₁ ψ hψ))]
      with s hs t
    simpa only [StrongDual.re_extendRCLike_apply, ← Real.norm_eq_abs] using hs t
  filter_upwards [hgK, (ae_ball_iff hCc).2 hC] with s hs hs' t
  exact (hCn _ (hs t)).2 fun _ ⟨ψ, hψ, hψt⟩ ↦ hψt ▸ hs' ψ hψ t

/-- **From combinations of coordinates to the norm.** Let `b` be a countable orthonormal family and
`x i t`, for `t` in an arbitrary index type, random coefficients. If every fixed finite combination
`∑ i ∈ J, a i * x i t` with `∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1` is almost surely bounded by `R t` for all `t`,
then almost surely all the partial sums `∑ i ∈ J, x i t • b i` have norm at most `R t`. -/
theorem Orthonormal.ae_forall_norm_sum_smul_le {κ Ω 𝕜 H T : Type*} [Countable κ] [RCLike 𝕜]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {b : κ → H} (hb : Orthonormal 𝕜 b) {x : κ → T → Ω → 𝕜} {R : T → Ω → ℝ}
    (h : ∀ (J : Finset κ) (a : κ → 𝕜), ∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1 →
      ∀ᵐ ω ∂P, ∀ t, ‖∑ i ∈ J, a i * x i t ω‖ ≤ R t ω) :
    ∀ᵐ ω ∂P, ∀ (J : Finset κ) (t : T), ‖∑ i ∈ J, x i t ω • b i‖ ≤ R t ω := by
  refine ae_all_iff.2 fun J ↦ ?_
  -- the partial sums over `J` lie in the span of the countable family `b`
  refine (countable_range b).isSeparable.span.ae_forall_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜)
    (.of_forall fun ω t ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))) fun l hl ↦ ?_
  have ha : ∑ i ∈ J, ‖l (b i)‖ ^ 2 ≤ 1 :=
    (hb.sum_norm_apply_sq_le l J).trans (pow_le_one₀ (norm_nonneg l) hl)
  filter_upwards [h J (fun i ↦ l (b i)) ha] with ω hω t
  refine (RCLike.abs_re_le_norm _).trans (le_of_eq_of_le ?_ (hω t))
  simp [map_sum, mul_comm]

namespace MeasureTheory.AEStronglyMeasurable

variable {𝕜 X S : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [MeasurableSpace S] {μ : Measure S}

/-- **Scalar tests detect a.e. norm bounds.** If `g` is a.e. strongly measurable and the real
part of every scalar test `l ∘ g` with `‖l‖ ≤ 1` is bounded by `b` almost everywhere, then so is
`‖g‖`. The exceptional null set may depend on the test. -/
theorem ae_norm_le_of_forall_ae_abs_re_le {g : S → X} {b : S → ℝ}
    (hg : AEStronglyMeasurable g μ)
    (h : ∀ l : StrongDual 𝕜 X, ‖l‖ ≤ 1 → ∀ᵐ t ∂μ, |RCLike.re (l (g t))| ≤ b t) :
    ∀ᵐ t ∂μ, ‖g t‖ ≤ b t := by
  obtain ⟨K, hK, hgK⟩ := hg.isSeparable_ae_range
  simpa using hK.ae_forall_norm_le_of_forall_ae_abs_re_le (T := Unit)
    (hgK.mono fun _ ht _ ↦ ht) fun l hl ↦ (h l hl).mono fun _ ht _ ↦ ht

end MeasureTheory.AEStronglyMeasurable
