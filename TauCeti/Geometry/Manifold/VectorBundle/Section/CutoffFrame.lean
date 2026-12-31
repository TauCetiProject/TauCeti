/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Schwartz
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
public import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.Algebra.Support.EqOne

/-!
# Cut-off frames of a vector bundle

A trivialization `t` of a smooth vector bundle `V → M` gives a frame of `V` only over its base set.
Multiplying by a smooth function `ψ` supported in the base set turns it into global data:

* the **cut-off frame section** `x ↦ ψ(x) t⁻¹ₓ v` of `V`, for a vector `v` of the model fibre
  (`Bundle.Trivialization.cutoffFrameSection`), is a smooth section of `V` on all of `M`;
* for a complex bundle over a real manifold, the **cut-off frame coefficient**
  `x ↦ χ(x) ℓ(tₓ (h x))` of a smooth section `h`, for a complex-linear functional `ℓ` on the model
  fibre (`Bundle.Trivialization.cutoffFrameCoeff`), is a smooth complex-valued function on `M`,
  complex-linear in `h`;
* for a real bundle, the **cut-off dual frame** `x ↦ ψ(x) ℓ ∘ tₓ`, for a linear functional `ℓ` on
  the model fibre (`Bundle.Trivialization.cutoffDualFrame`), is a smooth section of the dual
  bundle `V* = Hom(V, ℝ)` (`Bundle.Trivialization.contMDiff_cutoffDualFrame`). With the cut-off
  frame sections of a basis `(bⱼ)` it reproduces vectors up to the factor `ψ²`:
  `∑ⱼ ψ bⱼ*(t v) · ψ t⁻¹ bⱼ = ψ² v`
  (`Bundle.Trivialization.sum_cutoffDualFrame_smul_cutoffFrameSection`).

For a basis `(bᵢ)` of the model fibre and `ψ = 1` on the support of `ρ`, the cut-off frame sections
`ψ t⁻¹ bᵢ` with the coefficients `ρ bᵢ*(t h)` add up to `ρ h`
(`Bundle.Trivialization.sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply`). Over a compact set
`K` finitely many trivializations and a partition of unity then write every section as a finite
sum of cut-off frame sections with cut-off frame coefficients
(`IsCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply`). This is how an
operator out of the sections of a bundle is split into its matrix entries near `K`. In particular
every compactly supported section is a finite combination of cut-off frame sections
(`ContMDiffSection.exists_eq_sum_sum_smul_cutoffFrameSection`), and every compactly supported
smooth field of functionals a finite combination of cut-off frame coefficients
(`IsCompact.exists_eq_sum_sum_mulLeft_comp_cutoffFrameCoeff`).

These read operators between sections of bundles as matrices of operators on functions, without
restricting to the base set of a trivialization: the entries of an operator `P` are the operators
`f ↦ χ ℓ(t' (P (f ψ t⁻¹ v)))` on functions on `M`.

Conversely, cut-off frames recover sections: if `tᵢ` are finitely many trivializations, `gᵢ`
functions supported in their base sets with `∑ᵢ gᵢ² = 1` wherever a section `h` does not vanish,
and `(bⱼ)` a basis of the model fibre, then `h = ∑ᵢ ∑ⱼ gᵢ bⱼ*(tᵢ h) · gᵢ tᵢ⁻¹ bⱼ`
(`ContMDiffSection.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`). This is what composes the
matrices of two operators. A single vector `v` of the fibre over `x` has the same expansion
(`Bundle.Trivialization.eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply`); in one
trivialization alone it gives `gᵢ(x)² v`
(`Bundle.Trivialization.sum_smul_coord_smul_cutoffFrameSection_apply`).

Cut-off frames also change frames. Where a cutoff `ρ` equals `1` inside the base set of a second
trivialization `t₀`, a cut-off frame coefficient is a combination of the coefficients in `t₀`
(`Bundle.Trivialization.cutoffFrameCoeff_apply_eq_sum`). For a cutoff `θ` supported where `ρ = 1`,
every section `s` is `∑ᵢ θ ρ bᵢ*(t₀ s) ρ t₀⁻¹ bᵢ + (1 - θ) s`
(`Bundle.Trivialization.smul_eq_sum_smul_cutoffFrameSection_add`). Applied with `θ = 1` near a
point `x`, this shows that an operator between sections of complex bundles which is linear over the
complex-valued smooth functions, from a bundle of finite rank, is pointwise: `(P s)(x)` only depends
on `s(x)` (`TauCeti.apply_eq_apply_of_map_smul`). Read in a second trivialization
`t'`, a frame vector `t_b⁻¹ w` is smooth in `b` on the overlap of the base sets, as the coordinate
change from `t` to `t'` applied to `w`
(`Bundle.Trivialization.contMDiffOn_continuousLinearMapAt_symmL`), and a complex-linear functional
`φ` on a fibre takes the value `g(x) φ(tₓ⁻¹ w)` on the cut-off frame section `g t⁻¹ w`
(`Bundle.Trivialization.apply_cutoffFrameSection`). The cut-off frame section `g t⁻¹ w` is the
combination `∑ⱼ bⱼ*(w) · g t⁻¹ bⱼ` of those of a basis
(`Bundle.Trivialization.cutoffFrameSection_eq_sum_coord_smul`).

In a chart `e` whose source lies in the base set of `t`, a Schwartz function `u` on the model space
and a cutoff `ψ` with compact support in the chart target give the **chart cut-off section**
`x ↦ t⁻¹ₓ (ψ(e x) u(e x))` (`Bundle.Trivialization.chartCutoffSection`), on which chart
compressions of operators between bundles are evaluated. It is complex-linear in `u`
(`Bundle.Trivialization.chartCutoffSection_add`, `Bundle.Trivialization.chartCutoffSection_smul`
and the companion lemmas for `0`, `-u` and `u - v`). In terms of cut-off frames, it is the sum
of the cut-off frame sections `ρ t⁻¹ bᵢ` with the pulled back coefficients `(ψ bᵢ*(u)) ∘ e`
(`Bundle.Trivialization.chartCutoffSection_eq_sum`). A cutoff `τ` read on `M` absorbs the chart
cut-off section by a cutoff equal to `1` on the support of `τ`
(`Bundle.Trivialization.complexCutoffPullback_smul_chartCutoffSection`). The extension of a real
test function `φ` times a vector `v` is the chart cut-off section, by a cutoff equal to `1` on
the support of `φ`, of any Schwartz function agreeing with `φ v` on the chart target
(`Bundle.Trivialization.chartCutoffSection_eq_val_chartTestSection`), and it is the complex
pullback of `φ` times the cut-off frame section `ρ t⁻¹ v`
(`Bundle.Trivialization.chartTestSection_postcompCLM_toSpanSingleton`). Likewise, a section `u`
multiplied by a function `Ψ` is the sum of the cut-off frame sections `ρ t⁻¹ bᵢ` with the
coefficients `Ψ · ρ bᵢ*(t u)`, when `ρ = 1` wherever `Ψ ≠ 0`
(`Bundle.Trivialization.smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`). Summed over chart
cutoffs `Φⱼ = φⱼ ∘ eⱼ` adding up to `1`, with `χⱼ = 1` on `eⱼ⁻¹(supp φⱼ)`, this expands every
smooth section `u` as `∑ⱼₗ Φⱼ χⱼ bₗ*(tⱼ u) · χⱼ tⱼ⁻¹ bₗ`
(`ContMDiffSection.eq_sum_mulLeft_cutoffFrameCoeff_smul_cutoffFrameSection`).

On a compact manifold, finitely many chart cutoffs `ψᵢ` whose pullbacks add up to `1` can be
chosen with each `(chartAt cᵢ)⁻¹(supp ψᵢ)` inside the base set of the trivialization at `cᵢ`,
together with smooth functions `ρᵢ` supported in these base sets and equal to `1` on
`(chartAt cᵢ)⁻¹(supp ψᵢ)` (`TauCeti.exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff`), or with
each `(chartAt cᵢ)⁻¹(supp ψᵢ)` inside the base sets of the trivializations of two bundles at `cᵢ`
(`TauCeti.exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter`). Likewise, finitely
many charts `eⱼ` of the maximal atlas with sources inside the base sets of trivializations of `V`
carry cutoffs `θⱼ` whose pullbacks add up to `1` and cutoffs `θ'ⱼ` equal to
`1` on their supports
(`TauCeti.exists_sum_cutoffPullback_eq_one_and_source_subset_baseSet`). These
are the data through which sections of a bundle are read in charts and frames, as in Sobolev
norms of sections on a compact manifold. A smooth section all of whose readings
`ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ e'ᵢ⁻¹)` vanish, for cutoffs whose pullbacks add up to `1` and a basis
`(b_k)` of the model fibre, is zero
(`TauCeti.eq_zero_of_forall_cutoffPushforwardSchwartz_cutoffFrameCoeff_eq_zero`), as for the
readings of functions (`OpenPartialHomeomorph.eq_zero_of_forall_cutoffPushforwardSchwartz_eq_zero`).

When the fibres carry norms varying continuously (`TauCeti.ContinuousFiberNorm`), cut-off frame
coefficients and fibre norms are comparable. Over the compact support of `ρ`, the coefficient
`ρ ℓ(t u)` is bounded by a constant times the fibre norm of `u`, pointwise
(`Bundle.Trivialization.exists_norm_cutoffFrameCoeff_apply_le`, from the same bound for cut-off
coordinates over any `RCLike` field in `TauCeti.Topology.VectorBundle.Riemannian.Hermitian`) and
in `Lᵖ(μ)`
(`Bundle.Trivialization.exists_eLpNorm_cutoffFrameCoeff_le`). Conversely, on a compact manifold
the `Lᵖ(μ)` norm of the fibre norm of a section is bounded by those of finitely many of its cut-off
frame coefficients (`TauCeti.exists_eLpNorm_le_sum_eLpNorm_cutoffFrameCoeff`).

Constructions made with one cut-off frame near each point are glued along frame cutoffs. A frame
cutoff (`TauCeti.FrameCutoff`) packages a point with a smooth cutoff supported in the base set of
the preferred trivialization of `V` there, and the sets where these cutoffs equal `1` cover `M`
(`TauCeti.FrameCutoff.exists_mem_interior`). Each frame cutoff has its cut-off frame
(`TauCeti.FrameCutoff.frame`) and dual frame (`TauCeti.FrameCutoff.dualFrame`), which reproduce
vectors up to the square of the cutoff (`TauCeti.FrameCutoff.sum_dualFrame_smul_frame`).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Distributions Manifold SchwartzMap Topology

universe u

namespace Bundle.Trivialization

section Section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {EM : Type*} [NormedAddCommGroup EM]
  [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V I]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]

/-- The **cut-off frame section** `x ↦ ψ(x) t⁻¹ₓ v` of `V`, for a trivialization `t` of `V` in its
atlas, a `C^n` function `ψ` whose support lies in the base set of `t` and a vector `v` of the model
fibre. It is a `C^n` section of `V` on all of `M`, vanishing outside the support of `ψ`. -/
def cutoffFrameSection (ψ : C^n⟮I, M; 𝕜⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : F) :
    Cₛ^n⟮I; F, V⟯ where
  toFun x := ψ x • t.symm x v
  contMDiff_toFun := by
    refine ContMDiffOn.smul_section_of_tsupport ψ.contMDiff.contMDiffOn t.open_baseSet hψ ?_
    refine (contMDiffOn_section_iff t t.open_baseSet subset_rfl).2 ?_
    exact contMDiffOn_const.congr fun x hx ↦ by rw [t.apply_mk_symm hx]

@[simp]
theorem cutoffFrameSection_apply (ψ : C^n⟮I, M; 𝕜⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : F)
    (x : M) : t.cutoffFrameSection ψ hψ v x = ψ x • t.symm x v :=
  (rfl)

end Section

section DualFrame

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]

/-- The **cut-off dual frame** `x ↦ ψ(x) ℓ ∘ tₓ` of the dual bundle `V* = Hom(V, ℝ)`, for a
trivialization `t` of `V`, a function `ψ` and a continuous linear functional `ℓ` on the model fibre.
It is a smooth section of `V*` when `ψ` is smooth and supported in the base set of `t`
(`Bundle.Trivialization.contMDiff_cutoffDualFrame`). -/
def cutoffDualFrame (ψ : C^∞⟮I, M; ℝ⟯) (ℓ : F →L[ℝ] ℝ) (x : M) : V x →L[ℝ] Trivial M ℝ x :=
  ψ x • ℓ.comp (t.continuousLinearMapAt ℝ x)

@[simp]
theorem cutoffDualFrame_apply (ψ : C^∞⟮I, M; ℝ⟯) (ℓ : F →L[ℝ] ℝ) (x : M) (v : V x) :
    t.cutoffDualFrame ψ ℓ x v = ψ x * ℓ (t.continuousLinearMapAt ℝ x v) :=
  (rfl)

/-- The cut-off dual frame of a smooth cutoff supported in the base set of the trivialization is a
smooth section of the dual bundle. -/
theorem contMDiff_cutoffDualFrame [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M]
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] {ψ : C^∞⟮I, M; ℝ⟯}
    (hψ : tsupport ψ ⊆ t.baseSet) (ℓ : F →L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x
        (t.cutoffDualFrame ψ ℓ x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (W := Trivial M ℝ) _).2 fun s hs ↦
    Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  have hs' := (contMDiffOn_section_iff t t.open_baseSet subset_rfl).1 hs.contMDiffOn
  have h : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ ψ x • ℓ (t.continuousLinearMapAt ℝ x (s x)) :=
    ContMDiffOn.contMDiff_smul_of_tsupport_subset ((ℓ.contMDiff.comp_contMDiffOn hs').congr
      fun x hx ↦ by simp [continuousLinearMapAt_apply_of_mem ℝ t hx]) t.open_baseSet
      ψ.contMDiff.contMDiffOn hψ
  exact h.congr fun x ↦ by simp

/-- Over the support of a cutoff `ψ`, the cut-off frame sections and the cut-off dual frame of a
basis `(bⱼ)` of the model fibre reproduce a vector up to the factor `ψ²`:
`∑ⱼ ψ bⱼ*(t v) · ψ t⁻¹ bⱼ = ψ² v`. -/
theorem sum_cutoffDualFrame_smul_cutoffFrameSection [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)
    {ψ : C^∞⟮I, M; ℝ⟯} (hψ : tsupport ψ ⊆ t.baseSet) (x : M) (v : V x) :
    ∑ j, t.cutoffDualFrame ψ (LinearMap.toContinuousLinearMap (b.coord j)) x v •
        t.cutoffFrameSection ψ hψ (b j) x = ψ x ^ 2 • v := by
  by_cases hx : x ∈ t.baseSet
  · simp only [cutoffDualFrame_apply, cutoffFrameSection_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_smul]
    simp_rw [show ∀ a : ℝ, ψ x * a * ψ x = ψ x ^ 2 * a from fun a ↦ by ring, ← smul_smul,
      ← Finset.smul_sum]
    congr 1
    rw [continuousLinearMapAt_apply_of_mem ℝ t hx]
    conv_rhs => rw [← t.symm_apply_apply_mk hx v, ← b.sum_repr (t ⟨x, v⟩).2]
    simp_rw [← t.symmL_apply (R := ℝ) hx, map_sum, map_smul]
  · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ h)
    simp [hψx]

end DualFrame

section Coeff

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle n W F I]
  (t : Trivialization W (π W F)) [MemTrivializationAtlas t]

/-- The cut-off frame coefficients `χ(x) ℓ(tₓ (h x))` of a `C^n` section `h` are `C^n`. -/
private theorem contMDiff_cutoffFrameCoeffFun (χ : C^n⟮I, M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet)
    (ℓ : W →L[ℂ] ℂ) (h : Cₛ^n⟮I; W, F⟯) :
    ContMDiff I 𝓘(ℝ, ℂ) n fun x ↦ χ x • ℓ (t.continuousLinearMapAt ℂ x (h x)) := by
  refine ContMDiffOn.contMDiff_smul_of_tsupport_subset ?_ t.open_baseSet
    χ.contMDiff.contMDiffOn hχ
  have hs := (contMDiffOn_section_iff t t.open_baseSet subset_rfl).1 h.contMDiff.contMDiffOn
  refine ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn hs).congr fun x hx ↦ ?_
  simp [continuousLinearMapAt_apply_of_mem ℂ t hx]

/-- The cut-off frame coefficients `χ(x) ℓ(tₓ (h x))` of a `C^n` section `h`, as a `C^n`
function. -/
private def cutoffFrameCoeffFun (χ : C^n⟮I, M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ)
    (h : Cₛ^n⟮I; W, F⟯) : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨_, contMDiff_cutoffFrameCoeffFun t χ hχ ℓ h⟩

private theorem cutoffFrameCoeffFun_apply (χ : C^n⟮I, M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet)
    (ℓ : W →L[ℂ] ℂ) (h : Cₛ^n⟮I; W, F⟯) (x : M) :
    cutoffFrameCoeffFun t χ hχ ℓ h x = χ x • ℓ (t.continuousLinearMapAt ℂ x (h x)) :=
  (rfl)

/-- The **cut-off frame coefficient** `x ↦ χ(x) ℓ(tₓ (h x))` of a section `h` of a complex vector
bundle `F` over a real manifold, for a trivialization `t` of `F` in its atlas, a real `C^n`
function `χ` whose support lies in the base set of `t` and a complex-linear functional `ℓ` on the
model fibre, as a complex-linear map from the `C^n` sections of `F` to the complex-valued `C^n`
functions. -/
def cutoffFrameCoeff (χ : C^n⟮I, M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ) :
    Cₛ^n⟮I; W, F⟯ →ₗ[ℂ] C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := cutoffFrameCoeffFun t χ hχ ℓ
  map_add' g h := by
    ext x
    simp [cutoffFrameCoeffFun_apply, smul_add]
  map_smul' c h := by
    ext x
    simp only [cutoffFrameCoeffFun_apply, ContMDiffMap.complex_smul_apply,
      ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, map_smul, Complex.real_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem cutoffFrameCoeff_apply (χ : C^n⟮I, M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ)
    (h : Cₛ^n⟮I; W, F⟯) (x : M) :
    t.cutoffFrameCoeff χ hχ ℓ h x = χ x • ℓ (t.continuousLinearMapAt ℂ x (h x)) :=
  (rfl)

/-- Cut-off frame coefficients are linear over the complex-valued `C^n` functions: the coefficient
of `g h` is `g` times the coefficient of `h`. -/
@[simp]
theorem cutoffFrameCoeff_smul_of_normedAlgebra (χ : C^n⟮I, M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet)
    (ℓ : W →L[ℂ] ℂ) (g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (h : Cₛ^n⟮I; W, F⟯) :
    t.cutoffFrameCoeff χ hχ ℓ (g • h) = g * t.cutoffFrameCoeff χ hχ ℓ h := by
  ext x
  simp only [cutoffFrameCoeff_apply, ContMDiffSection.smul_apply_of_normedAlgebra, map_smul,
    smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
  rw [Complex.real_smul, Complex.real_smul]
  ring

/-- **Changing the cutoff of a cut-off frame coefficient.** If `ψ = 1` on the support of `Ψ`, then
`Ψ` times the cut-off frame coefficient `ψ ℓ(t h)` is the cut-off frame coefficient `Ψ ℓ(t h)`. -/
theorem ofReal_mul_cutoffFrameCoeff_of_eq_one (Ψ : C^n⟮I, M; ℝ⟯) (hΨ : tsupport Ψ ⊆ t.baseSet)
    (ψ : C^n⟮I, M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (hψΨ : ∀ x ∈ tsupport Ψ, ψ x = 1)
    (ℓ : W →L[ℂ] ℂ) (h : Cₛ^n⟮I; W, F⟯) :
    ContMDiffMap.ofReal Ψ * t.cutoffFrameCoeff ψ hψ ℓ h = t.cutoffFrameCoeff Ψ hΨ ℓ h := by
  ext x
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply, cutoffFrameCoeff_apply,
    Complex.real_smul]
  by_cases hx : Ψ x = 0
  · simp [hx]
  · rw [hψΨ x (subset_tsupport _ hx), Complex.ofReal_one, one_mul]

/-- On the base set of `t`, a real cut-off frame section `g t⁻¹ v` is the complex-linear inverse
`t⁻¹ₓ` applied to `(g x : ℂ) • v`. -/
theorem cutoffFrameSection_apply_eq_symmL (g : C^n⟮I, M; ℝ⟯) (hg : tsupport g ⊆ t.baseSet) (v : W)
    {x : M} (hx : x ∈ t.baseSet) :
    t.cutoffFrameSection g hg v x = t.symmL ℂ x ((g x : ℂ) • v) := by
  rw [cutoffFrameSection_apply, Complex.coe_smul, t.symmL_apply_smul hx, t.symmL_apply (R := ℂ) hx]

/-- A complex-linear functional `φ` on a fibre takes the value `g(x) φ(tₓ⁻¹ v)` on the real cut-off
frame section `g t⁻¹ v`, also off the base set of `t`, where both sides vanish. -/
theorem apply_cutoffFrameSection (g : C^n⟮I, M; ℝ⟯) (hg : tsupport g ⊆ t.baseSet) (v : W) {x : M}
    (φ : F x →L[ℂ] ℂ) : φ (t.cutoffFrameSection g hg v x) = (g x : ℂ) * φ (t.symmL ℂ x v) := by
  by_cases hx : x ∈ t.baseSet
  · rw [t.cutoffFrameSection_apply_eq_symmL g hg v hx, map_smul, map_smul, smul_eq_mul]
  · have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg h)
    simp [h0]

/-- **A cut-off frame section in a basis.** For a basis `(bⱼ)` of the model fibre `W`, the real
cut-off frame section `g t⁻¹ v` is the combination of the sections `g t⁻¹ bⱼ` with the coordinates
`bⱼ*(v)` of `v`. -/
theorem cutoffFrameSection_eq_sum_coord_smul (g : C^n⟮I, M; ℝ⟯) (hg : tsupport g ⊆ t.baseSet)
    {κ : Type*} [Fintype κ] (b : Module.Basis κ ℂ W) (v : W) :
    t.cutoffFrameSection g hg v = ∑ j, b.coord j v • t.cutoffFrameSection g hg (b j) := by
  ext x
  by_cases hx : x ∈ t.baseSet
  · simp [t.cutoffFrameSection_apply_eq_symmL g hg _ hx, ← map_smul, smul_comm _ (g x), ← map_sum,
      ← Finset.smul_sum]
  · have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg h)
    simp [h0]

/-- **Frame vectors in another trivialization.** Read in a second trivialization `t'` of the atlas,
the frame vector `t_b⁻¹ w` is `C^n` in `b` on the overlap of the base sets: it is the coordinate
change from `t` to `t'` applied to `w`. -/
theorem contMDiffOn_continuousLinearMapAt_symmL (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (w : W) :
    ContMDiffOn I 𝓘(ℝ, W) n (fun b ↦ t'.continuousLinearMapAt ℂ b (t.symmL ℂ b w))
      (t.baseSet ∩ t'.baseSet) := by
  refine ((contMDiffOn_coordChangeL (IB := I) t t').clm_apply
    (contMDiffOn_const (c := w))).congr fun b hb ↦ ?_
  rw [t'.continuousLinearMapAt_apply_of_mem ℂ hb.2, t.symmL_apply (R := ℂ) hb.1,
    ContinuousLinearEquiv.coe_coe, t.coordChangeL_apply (R := ℝ) t' hb w]

/-- **A vector in a cut-off frame.** In one trivialization `t`, with the same function `g` cutting
off the frame and the coefficients, the cut-off frame vectors `g(x) tₓ⁻¹ bⱼ` multiplied by the
coefficients `g(x) bⱼ*(tₓ v)` of a vector `v` of the fibre over `x` add up to `g(x)² v`. -/
theorem sum_smul_coord_smul_cutoffFrameSection_apply [FiniteDimensional ℂ W]
    (g : C^n⟮I, M; ℝ⟯) (hg : tsupport g ⊆ t.baseSet) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℂ W) {x : M} (v : F x) :
    ∑ j, (g x • (b.coord j).toContinuousLinearMap (t.continuousLinearMapAt ℂ x v)) •
      t.cutoffFrameSection g hg (b j) x = ((g x ^ 2 : ℝ) : ℂ) • v := by
  by_cases hx : x ∈ t.baseSet
  · -- On the base set, `t⁻¹ₓ` is linear over `ℝ` and over `ℂ`, and the real and complex actions
    -- of `g x` on the model fibre agree, so each term is `t⁻¹ₓ (g x ^ 2 • bⱼ*(tₓ v) • bⱼ)`.
    have hterm (j : κ) : (g x • (b.coord j).toContinuousLinearMap (t.continuousLinearMapAt ℂ x v))
        • t.cutoffFrameSection g hg (b j) x = t.symmL ℂ x (((g x ^ 2 : ℝ) : ℂ) •
          (b.coord j).toContinuousLinearMap (t.continuousLinearMapAt ℂ x v) • b j) := by
      rw [t.cutoffFrameSection_apply_eq_symmL g hg _ hx, ← map_smul]
      congr 1
      simp only [smul_smul, Complex.real_smul, Complex.ofReal_pow]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← map_sum, ← Finset.smul_sum]
    simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, b.sum_repr,
      map_smul, t.symmL_continuousLinearMapAt hx]
  · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg h)
    simp [hgx]


/-- **A section in a cut-off frame.** Let `ρ` be a real `C^n` function supported in the base set of
`t`, `ψ` one supported there and equal to `1` on the support of `ρ`, and `(bᵢ)` a basis of the
model fibre `W` with coordinate functionals `bᵢ*`. For every `C^n` section `h` of `F`, the cut-off
frame sections `ψ t⁻¹ bᵢ` multiplied by the cut-off frame coefficients `ρ bᵢ*(t h)` add up to
`ρ h`. -/
theorem sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply [FiniteDimensional ℂ W]
    (ρ : C^n⟮I, M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet) (ψ : C^n⟮I, M; ℝ⟯)
    (hψ : tsupport ψ ⊆ t.baseSet) (hψρ : ∀ x ∈ tsupport ρ, ψ x = 1) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ W) (h : Cₛ^n⟮I; W, F⟯) (x : M) :
    (∑ i, t.cutoffFrameCoeff ρ hρ (b.coord i).toContinuousLinearMap h •
      t.cutoffFrameSection ψ hψ (b i)) x = (ρ x : ℂ) • h x := by
  rw [ContMDiffSection.coe_sum, Finset.sum_apply]
  by_cases hx : ρ x = 0
  · simp [hx]
  have hxt : x ∈ t.baseSet := hρ (subset_tsupport _ hx)
  conv_rhs => rw [← t.symmL_continuousLinearMapAt (R := ℂ) hxt (h x),
    ← b.sum_repr (t.continuousLinearMapAt ℂ x (h x)), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hψρ x (subset_tsupport _ hx), ← t.symmL_apply (R := ℂ) hxt, mul_smul, Complex.real_smul]

/-- **A cut-off frame coefficient in another frame.** Let `(bⱼ)` be a basis of the model fibre
with coordinate functionals `bⱼ*`, and `ρ` a cutoff supported in the base set of a trivialization
`t₀`. At a point `y` of the base set of `t₀` where `ρ y = 1`, the cut-off frame coefficient
`χ ℓ(t h)` of a section `h` is the combination of its coefficients `ρ bⱼ*(t₀ h)` in `t₀` with the
coefficients `χ ℓ(t ρ t₀⁻¹ bⱼ)` of the cut-off frame sections of `t₀`. -/
theorem cutoffFrameCoeff_apply_eq_sum [FiniteDimensional ℂ W] (χ : C^n⟮I, M; ℝ⟯)
    (hχ : tsupport χ ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ) (t₀ : Trivialization W (π W F))
    [MemTrivializationAtlas t₀] (ρ : C^n⟮I, M; ℝ⟯) (hρ : tsupport ρ ⊆ t₀.baseSet) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι ℂ W) {y : M} (hy : y ∈ t₀.baseSet) (hρy : ρ y = 1)
    (h : Cₛ^n⟮I; W, F⟯) :
    t.cutoffFrameCoeff χ hχ ℓ h y = ∑ j, t.cutoffFrameCoeff χ hχ ℓ
      (t₀.cutoffFrameSection ρ hρ (b j)) y *
        t₀.cutoffFrameCoeff ρ hρ (b.coord j).toContinuousLinearMap h y := by
  simp only [cutoffFrameCoeff_apply, cutoffFrameSection_apply, hρy, one_smul]
  conv_lhs => rw [← t₀.sum_repr_smul_symmL b hy (h y)]
  simp only [map_sum, map_smul, Finset.smul_sum, t₀.symmL_apply hy,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul, Complex.real_smul, Module.Basis.coord_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **A section split along a cut-off frame.** Let `(bᵢ)` be a basis of the model fibre with
coordinate functionals `bᵢ*`, `ρ` a cutoff supported in the base set of `t`, and `θ` a cutoff
supported where `ρ = 1` inside that base set. Every section `s` splits as
`∑ᵢ θ kᵢ ρ t⁻¹ bᵢ + (1 - θ) s` with the coefficients `kᵢ = ρ bᵢ*(t s)`, also after multiplication
by any complex function `f`. -/
theorem smul_eq_sum_smul_cutoffFrameSection_add [FiniteDimensional ℂ W] (ρ : C^n⟮I, M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W)
    (θ : C^n⟮I, M; ℝ⟯) (hθ : tsupport θ ⊆ {y | ρ y = 1} ∩ t.baseSet) (s : Cₛ^n⟮I; W, F⟯)
    (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    f • s = ∑ i, (ContMDiffMap.ofReal θ *
        t.cutoffFrameCoeff ρ hρ (b.coord i).toContinuousLinearMap s * f) •
          t.cutoffFrameSection ρ hρ (b i) +
      ((1 - ContMDiffMap.ofReal θ) * f) • s := by
  ext y
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_sum, Pi.add_apply, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hθy : θ y = 0
  · simp [hθy]
  obtain ⟨hρy, hy⟩ := hθ (subset_tsupport _ hθy)
  have hρy' : ρ y = 1 := hρy
  -- Each term is `θ(y) f(y) bᵢ*(t s(y)) t⁻¹ bᵢ`, and these add up to `θ(y) f(y) s(y)`.
  have hterm (i : ι) :
      (ContMDiffMap.ofReal θ *
          t.cutoffFrameCoeff ρ hρ (b.coord i).toContinuousLinearMap s * f) y •
        t.cutoffFrameSection ρ hρ (b i) y =
      ((θ y : ℂ) * f y) • (b.repr (t.continuousLinearMapAt ℂ y (s y)) i •
        t.symmL ℂ y (b i)) := by
    rw [cutoffFrameSection_apply, hρy', one_smul, t.symmL_apply (R := ℂ) hy, smul_smul]
    congr 1
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply,
      cutoffFrameCoeff_apply, hρy', one_smul, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.smul_sum, t.sum_repr_smul_symmL b hy,
    ← add_smul]
  congr 1
  simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_one, Pi.mul_apply,
    Pi.sub_apply, Pi.one_apply, ContMDiffMap.ofReal_apply]
  ring

end Coeff

/-- **Expansion of a vector in cut-off frames.** Let `tᵢ` be finitely many trivializations of a
complex vector bundle `F` in its atlas and `gᵢ` real `C^n` functions supported in their base sets,
and let `(bⱼ)` be a basis of the model fibre with coordinate functionals `bⱼ*`. If `∑ᵢ gᵢ(x)² = 1`
unless the vector `v` of the fibre over `x` vanishes, then `v` is the sum of the cut-off frame
vectors `gᵢ(x) tᵢ,ₓ⁻¹ bⱼ` multiplied by the coefficients `gᵢ(x) bⱼ*(tᵢ,ₓ v)`. -/
theorem eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
    [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
    [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle n W F I]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
    (g : ι → C^n⟮I, M; ℝ⟯) (hg : ∀ i, tsupport (g i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ W)
    {x : M} (v : F x) (hv : v ≠ 0 → ∑ i, g i x ^ 2 = 1) :
    v = ∑ i, ∑ j, (g i x • (b.coord j).toContinuousLinearMap ((t i).continuousLinearMapAt ℂ x v)) •
      (t i).cutoffFrameSection (g i) (hg i) (b j) x := by
  simp only [sum_smul_coord_smul_cutoffFrameSection_apply, ← Finset.sum_smul]
  by_cases hx : v = 0
  · simp [hx]
  rw [← Complex.ofReal_sum, hv hx, Complex.ofReal_one, one_smul]

/-- **Expansion of a section in cut-off frames.** Let `tᵢ` be finitely many trivializations of a
complex vector bundle `F` in its atlas and `gᵢ` real `C^n` functions supported in their base sets,
and let `(bⱼ)` be a basis of the model fibre with coordinate functionals `bⱼ*`. If `∑ᵢ gᵢ² = 1` at
every point where the section `h` does not vanish, then `h` is the sum of the cut-off frame
sections `gᵢ tᵢ⁻¹ bⱼ` multiplied by the cut-off frame coefficients `gᵢ bⱼ*(tᵢ h)`. -/
theorem _root_.ContMDiffSection.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
    [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
    [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle n W F I]
    (h : Cₛ^n⟮I; W, F⟯) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
    (g : ι → C^n⟮I, M; ℝ⟯) (hg : ∀ i, tsupport (g i) ⊆ (t i).baseSet)
    (hh : ∀ x, h x ≠ 0 → ∑ i, g i x ^ 2 = 1) (b : Module.Basis κ ℂ W) :
    h = ∑ i, ∑ j, (t i).cutoffFrameCoeff (g i) (hg i) (b.coord j).toContinuousLinearMap h •
      (t i).cutoffFrameSection (g i) (hg i) (b j) := by
  ext x
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, cutoffFrameCoeff_apply]
  exact eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply t g hg b (h x) (hh x)

section Compact

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type u}
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F I]

/-- **Cut-off frames over a compact set.** Let `K` be a compact subset of `M` and `(bⱼ)` a basis of
the model fibre `W` with coordinate functionals `bⱼ*`. There are finitely many points `cᵢ` and
smooth real functions `ρᵢ`, `ψᵢ` supported in the base sets of the trivializations `tᵢ` of `F` at
`cᵢ`, such that every smooth section `h` of `F` agrees on `K` with the finite sum of the cut-off
frame sections `ψᵢ tᵢ⁻¹ bⱼ` multiplied by the cut-off frame coefficients `ρᵢ bⱼ*(tᵢ h)`. -/
theorem _root_.IsCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
    {K : Set M} (hK : IsCompact K) {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ W) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (ρ ψ : ι → C^∞⟮I, M; ℝ⟯)
      (hρ : ∀ i, tsupport (ρ i) ⊆ (trivializationAt W F (c i)).baseSet)
      (hψ : ∀ i, tsupport (ψ i) ⊆ (trivializationAt W F (c i)).baseSet),
      ∀ (h : Cₛ^∞⟮I; W, F⟯), ∀ x ∈ K,
        (∑ i, ∑ j, (trivializationAt W F (c i)).cutoffFrameCoeff (ρ i) (hρ i)
          (b.coord j).toContinuousLinearMap h •
            (trivializationAt W F (c i)).cutoffFrameSection (ψ i) (hψ i) (b j)) x = h x := by
  -- A finite partition of unity `ρᵢ` on `K` subordinate to the base sets of trivializations, and
  -- cutoffs `ψᵢ` equal to `1` near the compact supports of the `ρᵢ`.
  obtain ⟨ι, _, f, hf⟩ := hK.exists_smoothBumpCovering_isSubordinate I
    (U := fun x ↦ (trivializationAt W F x).baseSet) fun x _ ↦
      (trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x)
  set ρ := f.toSmoothPartitionOfUnity
  have hρ (i : ι) : tsupport (ρ i) ⊆ (trivializationAt W F (f.c i)).baseSet :=
    hf.toSmoothPartitionOfUnity i
  have hρc (i : ι) : IsCompact (tsupport (ρ i)) :=
    (f i).hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (f.support_toSmoothPartitionOfUnity_subset i))
  choose ψ hψ hψ1 _ hψt _ using fun i ↦ (hρc i).exists_contMDiff_one_nhds_tsupport_subset I
    (trivializationAt W F (f.c i)).open_baseSet (hρ i)
  set ψ' : ι → C^∞⟮I, M; ℝ⟯ := fun i ↦ ⟨ψ i, hψ i⟩
  refine ⟨ι, inferInstance, f.c, fun i ↦ ρ i, ψ', hρ, hψt, fun h x hx ↦ ?_⟩
  have hsum (i : ι) :=
    (trivializationAt W F (f.c i)).sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (ρ i) (hρ i) (ψ' i) (hψt i) (fun y hy ↦ (hψ1 i).self_of_nhdsSet y hy) b h x
  rw [ContMDiffSection.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hsum i,
    ← Finset.sum_smul, ← Complex.ofReal_sum, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx,
    Complex.ofReal_one, one_smul]

/-- **Compactly supported sections in cut-off frames.** For a basis `(bⱼ)` of the model fibre, a
compactly supported smooth section `h` of `F` is a finite sum `∑ᵢ ∑ⱼ aᵢⱼ ψᵢ tᵢ⁻¹ bⱼ` of cut-off
frame sections, for the trivializations `tᵢ` of `F` at finitely many points `cᵢ`, with smooth
complex-valued coefficients `aᵢⱼ`. -/
theorem _root_.ContMDiffSection.exists_eq_sum_sum_smul_cutoffFrameSection
    {h : Cₛ^∞⟮I; W, F⟯} (hh : IsCompact h.tsupport) {ι' : Type*} [Fintype ι']
    (b : Module.Basis ι' ℂ W) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (ψ : ι → C^∞⟮I, M; ℝ⟯)
      (hψ : ∀ i, tsupport (ψ i) ⊆ (trivializationAt W F (c i)).baseSet)
      (a : ι → ι' → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯),
      h = ∑ i, ∑ j, a i j •
        (trivializationAt W F (c i)).cutoffFrameSection (ψ i) (hψ i) (b j) := by
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hsum⟩ :=
    hh.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply (I := I) (F := F) b
  refine ⟨ι, inferInstance, c, ψ, hψ, fun i j ↦ (trivializationAt W F (c i)).cutoffFrameCoeff
    (ρ i) (hρ i) (b.coord j).toContinuousLinearMap h, ?_⟩
  ext x
  by_cases hx : x ∈ h.tsupport
  · exact (hsum h x hx).symm
  · simp [h.eq_zero_of_notMem_tsupport hx]

/-- **Cut-off frames over the support of a function.** Let `h` be a compactly supported smooth
complex function and `(bⱼ)` a basis of the model fibre `W` with coordinate functionals `bⱼ*`. There
are finitely many points `cᵢ` and smooth real functions `ρᵢ`, `ψᵢ` supported in the base sets of the
trivializations `tᵢ` of `F` at `cᵢ`, such that `h σ` is the finite sum of the cut-off frame
sections `ψᵢ tᵢ⁻¹ bⱼ` multiplied by `h ρᵢ bⱼ*(tᵢ σ)`, for every smooth section `σ` of `F`. -/
theorem _root_.HasCompactSupport.exists_smul_eq_sum_sum_mul_cutoffFrameCoeff_smul_cutoffFrameSection
    {h : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (hh : HasCompactSupport h) {ι' : Type*} [Fintype ι']
    (b : Module.Basis ι' ℂ W) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (ρ ψ : ι → C^∞⟮I, M; ℝ⟯)
      (hρ : ∀ i, tsupport (ρ i) ⊆ (trivializationAt W F (c i)).baseSet)
      (hψ : ∀ i, tsupport (ψ i) ⊆ (trivializationAt W F (c i)).baseSet),
      ∀ σ : Cₛ^∞⟮I; W, F⟯, h • σ = ∑ i, ∑ j, (h * (trivializationAt W F (c i)).cutoffFrameCoeff
        (ρ i) (hρ i) (b.coord j).toContinuousLinearMap σ) •
          (trivializationAt W F (c i)).cutoffFrameSection (ψ i) (hψ i) (b j) := by
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hsum⟩ :=
    hh.isCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply (I := I) (F := F) b
  refine ⟨ι, inferInstance, c, ρ, ψ, hρ, hψ, fun σ ↦ ?_⟩
  simp only [mul_smul, ← Finset.smul_sum]
  refine ContMDiffSection.ext fun x ↦ ?_
  simp only [ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ tsupport h
  · rw [hsum σ x hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Compactly supported fields of functionals in cut-off frames.** Let `L` send a smooth section
`h` of `F` to the function `x ↦ φ x (h x)`, for a field `φ` of complex-linear functionals on the
fibres of `F` vanishing outside a compact set. For a basis `(bⱼ)` of the model fibre, `L` is a
finite sum `∑ᵢ ∑ⱼ gᵢⱼ ρᵢ bⱼ*(tᵢ ·)` of cut-off frame coefficients, for the trivializations `tᵢ` of
`F` at finitely many points `cᵢ`, with smooth complex-valued factors `gᵢⱼ`. -/
theorem _root_.IsCompact.exists_eq_sum_sum_mulLeft_comp_cutoffFrameCoeff
    {K : Set M} (hK : IsCompact K) {L : Cₛ^∞⟮I; W, F⟯ →ₗ[ℂ] C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    {φ : ∀ x, F x →ₗ[ℂ] ℂ} (hL : ∀ h x, L h x = φ x (h x)) (hφK : ∀ x ∉ K, φ x = 0)
    {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ W) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (ρ : ι → C^∞⟮I, M; ℝ⟯)
      (hρ : ∀ i, tsupport (ρ i) ⊆ (trivializationAt W F (c i)).baseSet)
      (g : ι → ι' → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯),
      L = ∑ i, ∑ j, LinearMap.mulLeft ℂ (g i j) ∘ₗ (trivializationAt W F (c i)).cutoffFrameCoeff
        (ρ i) (hρ i) (b.coord j).toContinuousLinearMap := by
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hsum⟩ :=
    hK.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply (I := I) (F := F) b
  refine ⟨ι, inferInstance, c, ρ, hρ,
    fun i j ↦ L ((trivializationAt W F (c i)).cutoffFrameSection (ψ i) (hψ i) (b j)),
    LinearMap.ext fun h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
    LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hL]
  by_cases hx : x ∈ K
  · -- Over `K`, `h` is the sum of its cut-off frame expansion.
    rw [← hsum h x hx, ContMDiffSection.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContMDiffSection.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContMDiffSection.smul_apply_of_normedAlgebra, map_smul, smul_eq_mul, mul_comm]
  · simp [hφK x hx]

end Compact

section ChartCutoff

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {M : Type*} [TopologicalSpace M]
  [ChartedSpace EM M] [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EM)]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] {e : OpenPartialHomeomorph M EM}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EM) ∞ M) (hE : e.source ⊆ t.baseSet)

/-- The **chart cut-off section** of a Schwartz function `u : EM → F`: for a chart `e` whose
source lies in the base set of the trivialization `t` and a cutoff `ψ` with compact support in the
chart target, the smooth section `x ↦ t⁻¹ₓ (ψ(e x) u(e x))` of `V` on the chart source, extended
by zero. Its frame coefficients in `t`, read in the chart, are `ψ u`. -/
def chartCutoffSection (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : 𝓢(EM, F)) :
    Cₛ^∞⟮𝓘(ℝ, EM); F, V⟯ :=
  (t.chartTestSection (n := ⊤) e (contMDiffOn_of_mem_maximalAtlas he) hE
    (ψ.smulSchwartzMap u)).val

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
theorem chartCutoffSection_apply_of_mem (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : 𝓢(EM, F))
    {x : M} (hx : x ∈ e.source) :
    t.chartCutoffSection he hE ψ u x = t.symm x (ψ (e x) • u (e x)) := by
  rw [chartCutoffSection, t.chartTestSection_apply_of_mem (n := ⊤) e _ hE _ hx,
    t.symmL_apply (hE hx), TestFunction.smulSchwartzMap_apply]

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
theorem chartCutoffSection_apply_of_notMem (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (u : 𝓢(EM, F)) {x : M} (hx : x ∉ e.source) :
    t.chartCutoffSection he hE ψ u x = 0 :=
  t.chartTestSection_apply_of_notMem (n := ⊤) e _ hE _ hx

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- The chart cut-off section of `0` is `0`. -/
@[simp]
theorem chartCutoffSection_zero (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    t.chartCutoffSection he hE ψ 0 = 0 := by
  ext x
  by_cases hx : x ∈ e.source
  · simp [t.chartCutoffSection_apply_of_mem he hE _ _ hx, ← t.symmL_apply (R := ℝ) (hE hx)]
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hx]

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- The chart cut-off section of a sum is the sum of the chart cut-off sections. -/
@[simp]
theorem chartCutoffSection_add (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u v : 𝓢(EM, F)) :
    t.chartCutoffSection he hE ψ (u + v) =
      t.chartCutoffSection he hE ψ u + t.chartCutoffSection he hE ψ v := by
  ext x
  by_cases hx : x ∈ e.source
  · simp [t.chartCutoffSection_apply_of_mem he hE _ _ hx, ← t.symmL_apply (R := ℝ) (hE hx),
      smul_add]
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hx]

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- The chart cut-off section of a negation is the negation of the chart cut-off section. -/
@[simp]
theorem chartCutoffSection_neg (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : 𝓢(EM, F)) :
    t.chartCutoffSection he hE ψ (-u) = -t.chartCutoffSection he hE ψ u := by
  ext x
  by_cases hx : x ∈ e.source
  · simp [t.chartCutoffSection_apply_of_mem he hE _ _ hx, ← t.symmL_apply (R := ℝ) (hE hx)]
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hx]

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- The chart cut-off section of a difference is the difference of the chart cut-off sections. -/
@[simp]
theorem chartCutoffSection_sub (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u v : 𝓢(EM, F)) :
    t.chartCutoffSection he hE ψ (u - v) =
      t.chartCutoffSection he hE ψ u - t.chartCutoffSection he hE ψ v := by
  ext x
  by_cases hx : x ∈ e.source
  · simp [t.chartCutoffSection_apply_of_mem he hE _ _ hx, ← t.symmL_apply (R := ℝ) (hE hx),
      smul_sub]
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hx]

/-- The chart cut-off section commutes with complex scalars on the Schwartz function. -/
@[simp]
theorem chartCutoffSection_smul (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (c : ℂ) (u : 𝓢(EM, F)) :
    t.chartCutoffSection he hE ψ (c • u) = c • t.chartCutoffSection he hE ψ u := by
  ext x
  by_cases hx : x ∈ e.source
  · simp [t.chartCutoffSection_apply_of_mem he hE _ _ hx, ← t.symmL_apply (R := ℂ) (hE hx),
      smul_comm (ψ (e x)) c]
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hx]

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- **A chart test along a vector as a chart cut-off section.** The chart cut-off section by `χ`
of a Schwartz function `u` agreeing with `φ v` on the chart target is the extension of the test
function `φ v` through `e` and `t`, for a cutoff `χ` equal to `1` on the support of `φ`. -/
theorem chartCutoffSection_eq_val_chartTestSection {χ φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχφ : ∀ y ∈ tsupport φ, χ y = 1) (v : F) {u : 𝓢(EM, F)}
    (hu : ∀ y ∈ e.target, u y = φ y • v) :
    t.chartCutoffSection he hE χ u = (t.chartTestSection (n := ⊤) e
      (contMDiffOn_of_mem_maximalAtlas he) hE
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)).val := by
  ext x
  by_cases hx : x ∈ e.source
  · rw [t.chartCutoffSection_apply_of_mem he hE _ _ hx,
      t.chartTestSection_apply_of_mem (n := ⊤) e _ hE _ hx, hu _ (e.map_source hx),
      TestFunction.postcompCLM_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, t.symmL_apply (hE hx)]
    by_cases hφ : φ (e x) = 0
    · simp [hφ]
    · rw [hχφ _ (subset_tsupport _ hφ), one_smul]
  · rw [t.chartCutoffSection_apply_of_notMem he hE _ _ hx,
      t.chartTestSection_apply_of_notMem (n := ⊤) e _ hE _ hx]

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- **Changing the cutoff of a chart cut-off section.** If `χ = 1` on the support of `φ`, the chart
cut-off section by `χ` of `φ u` is the chart cut-off section by `φ` of `u`. -/
theorem chartCutoffSection_smulLeftCLM {χ φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχφ : ∀ y ∈ tsupport φ, χ y = 1) (u : 𝓢(EM, F)) :
    t.chartCutoffSection he hE χ (SchwartzMap.smulLeftCLM F ⇑φ u) =
      t.chartCutoffSection he hE φ u := by
  have hφt : (⇑φ : EM → ℝ).HasTemperateGrowth := φ.hasCompactSupport.hasTemperateGrowth φ.contDiff
  ext x
  by_cases hx : x ∈ e.source
  · rw [t.chartCutoffSection_apply_of_mem he hE _ _ hx,
      t.chartCutoffSection_apply_of_mem he hE _ _ hx, SchwartzMap.smulLeftCLM_apply_apply hφt]
    by_cases hφ : φ (e x) = 0
    · simp [hφ]
    · rw [hχφ _ (subset_tsupport _ hφ), one_smul]
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hx]

/-- **Absorbing a cutoff into a chart cut-off section.** A cutoff `τ₀` equal to `1` on the support
of `τ` is absorbed by `τ`: `τ · t⁻¹ ((τ₀ u) ∘ e) = t⁻¹ ((τ u) ∘ e)`, with `τ` read on `M` through
the chart. -/
theorem complexCutoffPullback_smul_chartCutoffSection
    {τ τ₀ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hτ₀ : ∀ y ∈ tsupport τ, τ₀ y = 1)
    (u : 𝓢(EM, F)) :
    e.complexCutoffPullback he τ 1 • t.chartCutoffSection he hE τ₀ u =
      t.chartCutoffSection he hE τ u := by
  ext p
  rw [ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hp : p ∈ e.source
  · rw [t.chartCutoffSection_apply_of_mem he hE _ _ hp,
      t.chartCutoffSection_apply_of_mem he hE _ _ hp,
      e.complexCutoffPullback_apply_of_mem he _ _ hp, ← t.symmL_apply (R := ℂ) (hE hp),
      ← t.symmL_apply (R := ℂ) (hE hp)]
    rcases TauCeti.eq_zero_or_eq_one_of_forall_eq_one hτ₀ (e p) with hτ | hτ
    · simp [hτ]
    rw [hτ, one_smul, ← Complex.coe_smul (τ (e p)) (u (e p)), map_smul]
    simp
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hp]

/-- **A chart cut-off section in a frame.** Let `ρ` be a real smooth function on `M`, supported in
the base set of `t`, which equals `1` on `e⁻¹(supp ψ)`, and `(bᵢ)` a basis of the model fibre `F`
with coordinate functionals `bᵢ*`. Then the chart cut-off section of `u` is the sum over `i` of the
cut-off frame sections `ρ t⁻¹ bᵢ` multiplied by the complex pullbacks `(ψ bᵢ*(u)) ∘ e`. -/
theorem chartCutoffSection_eq_sum [FiniteDimensional ℂ F]
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : 𝓢(EM, F))
    (ρ : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ F) :
    t.chartCutoffSection he hE ψ u = ∑ i, e.complexCutoffPullback he ψ
      (ContMDiffMap.ofContDiff (u.postcompCLM (b.coord i).toContinuousLinearMap)
        ((u.postcompCLM (b.coord i).toContinuousLinearMap).smooth ⊤)) •
          t.cutoffFrameSection ρ hρ (b i) := by
  ext x
  rw [ContMDiffSection.coe_sum, Finset.sum_apply]
  by_cases hx : x ∈ e.source
  · simp only [t.chartCutoffSection_apply_of_mem he hE _ _ hx,
      ContMDiffSection.smul_apply_of_normedAlgebra,
      e.complexCutoffPullback_apply_of_mem he _ _ hx, t.cutoffFrameSection_apply,
      ContMDiffMap.coe_ofContDiff, SchwartzMap.postcompCLM_apply]
    by_cases hψx : ψ (e x) = 0
    · simp [hψx, ← t.symmL_apply (R := ℂ) (hE hx)]
    have hρx : ρ x = 1 := by
      simpa [e.left_inv hx] using hρψ (e x) (subset_tsupport _ hψx)
    simp only [hρx, one_smul, ← t.symmL_apply (R := ℂ) (hE hx), ← map_smul, ← map_sum]
    congr 1
    conv_lhs => rw [← b.sum_repr (u (e x)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [← smul_assoc, Complex.real_smul]
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hx,
      e.complexCutoffPullback_apply_of_notMem he _ _ hx]

/-- **A chart cut-off section along a vector.** Let `ρ` be a real smooth function on `M`,
supported in the base set of `t`, which equals `1` on `e⁻¹(supp ψ)`. Then the chart cut-off
section of `u v`, for a scalar Schwartz function `u` and a vector `v` of the model fibre, is the
complex pullback `(ψ u) ∘ e` times the cut-off frame section `ρ t⁻¹ v`. -/
theorem chartCutoffSection_postcompCLM_toSpanSingleton (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (u : 𝓢(EM, ℂ)) (v : F) (ρ : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1) :
    t.chartCutoffSection he hE ψ (u.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v)) =
      e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) •
        t.cutoffFrameSection ρ hρ v := by
  ext x
  by_cases hx : x ∈ e.source
  · simp only [t.chartCutoffSection_apply_of_mem he hE _ _ hx,
      ContMDiffSection.smul_apply_of_normedAlgebra,
      e.complexCutoffPullback_apply_of_mem he _ _ hx, t.cutoffFrameSection_apply,
      ContMDiffMap.coe_ofContDiff, SchwartzMap.postcompCLM_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    by_cases hψx : ψ (e x) = 0
    · simp [hψx, ← t.symmL_apply (R := ℂ) (hE hx)]
    have hρx : ρ x = 1 := by
      simpa [e.left_inv hx] using hρψ (e x) (subset_tsupport _ hψx)
    simp only [hρx, one_smul, ← t.symmL_apply (R := ℂ) (hE hx), ← map_smul]
    congr 1
    simp [← smul_assoc, Complex.real_smul]
  · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hx,
      e.complexCutoffPullback_apply_of_notMem he _ _ hx]

/-- **A chart test along a vector as a section with a complex coefficient.** Let `χ` be a cutoff
on the chart target equal to `1` on the support of a real test function `φ`, `u` a Schwartz
function equal to `φ` on the chart target, and `ρ` a real smooth function on `M`, supported in the
base set of `t`, which equals `1` on `e⁻¹(supp χ)`. Then the extension of `φ v` through `e` and `t`
is the complex pullback `(χ u) ∘ e` times the cut-off frame section `ρ t⁻¹ v`. -/
theorem chartTestSection_postcompCLM_toSpanSingleton (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχφ : ∀ y ∈ tsupport φ, χ y = 1) {u : 𝓢(EM, ℂ)}
    (hu : ∀ z ∈ e.target, u z = φ z) (v : F) (ρ : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) (hρχ : ∀ y ∈ tsupport χ, ρ (e.symm y) = 1) :
    (t.chartTestSection (n := ⊤) e (contMDiffOn_of_mem_maximalAtlas he) hE
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)).val =
      e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) •
        t.cutoffFrameSection ρ hρ v := by
  -- The extension of `φ v` is the chart cut-off section of `u v` by `χ`.
  rw [← t.chartCutoffSection_eq_val_chartTestSection he hE hχφ v
    (u := u.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v)) fun y hy ↦ by
      simp [hu y hy, Complex.coe_smul]]
  exact t.chartCutoffSection_postcompCLM_toSpanSingleton he hE χ u v ρ hρ hρχ

end ChartCutoff

section Decomposition

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle n W F I]
  (t : Trivialization W (π W F)) [MemTrivializationAtlas t]

/-- **A cut-off section in a frame.** Let `ρ` be a real `C^n` function on `M`, supported in the
base set of `t`, and `Ψ` a real `C^n` function with `ρ = 1` wherever `Ψ ≠ 0`. For a basis `(b_k)`
of the model fibre with coordinate functionals `b_k*`, the section `Ψ u` is the sum over `k` of the
cut-off frame sections `ρ t⁻¹ b_k` multiplied by the coefficients `Ψ · ρ b_k*(t u)`. -/
theorem smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection (ρ : C^n⟮I, M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) (Ψ : C^n⟮I, M; ℝ⟯) (hΨρ : ∀ x, Ψ x ≠ 0 → ρ x = 1)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (u : Cₛ^n⟮I; W, F⟯) :
    ContMDiffMap.ofReal Ψ • u = ∑ k, LinearMap.mulLeft ℂ (ContMDiffMap.ofReal Ψ)
      (t.cutoffFrameCoeff ρ hρ (b.coord k).toContinuousLinearMap u) •
        t.cutoffFrameSection ρ hρ (b k) := by
  ext x
  rw [ContMDiffSection.coe_sum, Finset.sum_apply]
  by_cases hx : Ψ x = 0
  · simp [hx]
  have hρx := hΨρ x hx
  have hxt : x ∈ t.baseSet := hρ (subset_tsupport _ (by simp [Function.mem_support, hρx]))
  conv_lhs => rw [ContMDiffSection.smul_apply_of_normedAlgebra,
    ← t.symmL_continuousLinearMapAt (R := ℂ) hxt (u x),
    ← b.sum_repr (t.continuousLinearMapAt ℂ x (u x)), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [hρx, ← t.symmL_apply (R := ℂ) hxt, mul_smul]

end Decomposition

section ChartPartition

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {M : Type*} [TopologicalSpace M]
  [ChartedSpace EM M] [T2Space M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, EM)]

/-- **A section in the cut-off frames of a chart partition.** Let `eⱼ` be finitely many charts of
the maximal atlas with cutoffs `φⱼ` whose pullbacks `Φⱼ = φⱼ ∘ eⱼ`, extended by `0`, add up to `1`,
and let `χⱼ` be real smooth functions supported in the base sets of trivializations `tⱼ` of `F` and
equal to `1` on `eⱼ⁻¹(supp φⱼ)`. For a basis `(bₗ)` of the model fibre with coordinate functionals
`bₗ*`, a smooth section `u` is the sum of the cut-off frame sections `χⱼ tⱼ⁻¹ bₗ` multiplied by the
coefficients `Φⱼ χⱼ bₗ*(tⱼ u)`. -/
theorem _root_.ContMDiffSection.eq_sum_mulLeft_cutoffFrameCoeff_smul_cutoffFrameSection
    (u : Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯) {ν μ : Type*} [Fintype ν] [Fintype μ]
    {e : ν → OpenPartialHomeomorph M EM} {he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, EM) ∞ M}
    {φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (φ j) 1 x = 1)
    (t : ν → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t j)]
    {χ : ν → C^∞⟮𝓘(ℝ, EM), M; ℝ⟯} (hχ : ∀ j, tsupport (χ j) ⊆ (t j).baseSet)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e j).symm y) = 1) (b : Module.Basis μ ℂ W) :
    u = ∑ j, ∑ l, LinearMap.mulLeft ℂ (ContMDiffMap.ofReal ((e j).cutoffPullback (he j) (φ j) 1))
      ((t j).cutoffFrameCoeff (χ j) (hχ j) (b.coord l).toContinuousLinearMap u) •
        (t j).cutoffFrameSection (χ j) (hχ j) (b l) := by
  -- `χⱼ = 1` wherever `Φⱼ = φⱼ ∘ eⱼ` does not vanish.
  have hΦχ (j : ν) (x : M) (hx : (e j).cutoffPullback (he j) (φ j) 1 x ≠ 0) : χ j x = 1 := by
    obtain ⟨y, hy, rfl⟩ :=
      (e j).tsupport_cutoffPullback_subset (he j) (φ j) 1 (subset_tsupport _ hx)
    exact hχφ j y hy
  calc u = ∑ j, ContMDiffMap.ofReal ((e j).cutoffPullback (he j) (φ j) 1) • u := by
        rw [← Finset.sum_smul]
        ext y
        rw [ContMDiffSection.smul_apply_of_normedAlgebra]
        simp [← Complex.ofReal_sum, hφ y]
    _ = _ := Finset.sum_congr rfl fun j _ ↦
        (t j).smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection (χ j) (hχ j) _ (hΦχ j) b u

end ChartPartition

end Bundle.Trivialization

namespace TauCeti

section Partition

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, EM) ∞ M] {F : Type*} [TopologicalSpace F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- **Chart cutoffs adapted to a vector bundle.** On a compact Hausdorff manifold, a fibre bundle
`V` has finitely many points `cᵢ` and cutoffs `ψᵢ` with compact supports in the targets of the
preferred charts at the `cᵢ`, whose pullbacks `ψᵢ ∘ chartAt cᵢ`, extended by `0`, add up to `1`,
together with smooth functions `ρᵢ` supported in the base set of the trivialization of `V` at `cᵢ`
and equal to `1` on `(chartAt cᵢ)⁻¹(supp ψᵢ)`. So `ρᵢ` cuts off frame sections and frame
coefficients of `V` in that trivialization (`Bundle.Trivialization.cutoffFrameSection`,
`Bundle.Trivialization.cutoffFrameCoeff`) without changing them over the support of the `i`-th
cutoff. -/
theorem exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff :
    ∃ (N : ℕ) (c : Fin N → M)
      (ψ : ∀ i, 𝓓(⟨(chartAt EM (c i)).target, (chartAt EM (c i)).open_target⟩, ℝ))
      (ρ : Fin N → C^∞⟮𝓘(ℝ, EM), M; ℝ⟯),
      (∀ x, ∑ i, (chartAt EM (c i)).cutoffPullback (IsManifold.chart_mem_maximalAtlas (c i))
        (ψ i) 1 x = 1) ∧ (∀ i, tsupport (ρ i) ⊆ (trivializationAt F V (c i)).baseSet) ∧
        ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((chartAt EM (c i)).symm y) = 1 := by
  obtain ⟨N, c, ψ, hψU, hψ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := EM) (M := M) (U := fun x ↦ (trivializationAt F V x).baseSet)
    fun x _ ↦ (trivializationAt F V x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)
  -- For each `i`, a smooth `ρᵢ` equal to `1` near the compact set `Kᵢ = (chartAt cᵢ)⁻¹(supp ψᵢ)`
  -- and supported in the base set.
  have hK (i : Fin N) : IsCompact ((chartAt EM (c i)).symm '' tsupport (ψ i)) :=
    (ψ i).hasCompactSupport.isCompact.image_of_continuousOn
      ((chartAt EM (c i)).continuousOn_symm.mono (ψ i).tsupport_subset)
  choose σ hσ hσ1 _ hσt _ using fun i ↦ (hK i).exists_contMDiff_one_nhds_tsupport_subset
    𝓘(ℝ, EM) (trivializationAt F V (c i)).open_baseSet (hψU i).2
  exact ⟨N, c, ψ, fun i ↦ ⟨σ i, hσ i⟩, fun x ↦ hψ x (mem_univ x), hσt, fun i y hy ↦
    (hσ1 i).self_of_nhdsSet _ (mem_image_of_mem _ hy)⟩

variable (F V) in
/-- **Chart cutoffs over the trivializations of two bundles.** On a compact Hausdorff manifold,
fibre bundles `V` and `V'` have finitely many points `cᵢ` and cutoffs `θᵢ` with compact supports in
the targets of the preferred charts at the `cᵢ`, whose pullbacks `θᵢ ∘ chartAt cᵢ`, extended by
`0`, add up to `1`, and whose supports lie, through the charts, over the base sets of the
trivializations of both `V` and `V'` at `cᵢ`. -/
theorem exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter (F' : Type*)
    [TopologicalSpace F'] (V' : M → Type*) [TopologicalSpace (TotalSpace F' V')]
    [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] :
    ∃ (N : ℕ) (c : Fin N → M)
      (θ : ∀ i, 𝓓(⟨(chartAt EM (c i)).target, (chartAt EM (c i)).open_target⟩, ℝ)),
      (∀ x, ∑ i, (chartAt EM (c i)).cutoffPullback (IsManifold.chart_mem_maximalAtlas (c i))
        (θ i) 1 x = 1) ∧
        ∀ i, (chartAt EM (c i)).symm '' tsupport (θ i) ⊆
          (trivializationAt F V (c i)).baseSet ∩ (trivializationAt F' V' (c i)).baseSet := by
  obtain ⟨N, c, θ, hθU, hθ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := EM) (M := M)
    (U := fun x ↦ (trivializationAt F V x).baseSet ∩ (trivializationAt F' V' x).baseSet)
    fun x _ ↦ Filter.inter_mem
      ((trivializationAt F V x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x))
      ((trivializationAt F' V' x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' V' x))
  exact ⟨N, c, θ, fun x ↦ hθ x (mem_univ x), fun i ↦ (hθU i).2⟩

variable (F V) in
/-- **Trivializing charts with a partition of unity.** A fibre bundle `V` over a compact manifold
`M` has finitely many charts `eⱼ` of the maximal atlas and points `cⱼ`, the source of `eⱼ` lying
in the base set of the trivialization of `V` at `cⱼ`, with cutoffs `θⱼ` in the charts whose
pullbacks add up to `1` and cutoffs `θ'ⱼ` equal to `1` on the supports of the `θⱼ`. -/
theorem exists_sum_cutoffPullback_eq_one_and_source_subset_baseSet :
    ∃ (N : ℕ) (e : Fin N → OpenPartialHomeomorph M EM)
      (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, EM) ∞ M) (c : Fin N → M)
      (θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)),
      (∀ j, (e j).source ⊆ (trivializationAt F V (c j)).baseSet) ∧
        (∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1) ∧
        ∀ j, EqOn (θ' j) 1 (Function.support (θ j)) := by
  choose e he hx hE _ using fun x : M ↦
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, EM) ∞ F V F V x
  obtain ⟨N, c, θ, -, hθ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_source e he
    (fun x _ ↦ hx x) (U := fun _ ↦ univ) fun _ _ ↦ Filter.univ_mem
  obtain ⟨θ', hθ'⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) θ
  exact ⟨N, fun j ↦ e (c j), fun j ↦ he (c j), c, θ, θ', fun j ↦ hE (c j),
    fun x ↦ hθ x (mem_univ x), fun j _ hz ↦ hθ' j _ (subset_tsupport _ hz)⟩

end Partition

section Pointwise

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E I]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]

/-- **Operators linear over functions are pointwise.** Let `P : Γ(E) → Γ(F)` be an operator between
the smooth sections of complex vector bundles which is linear over the complex-valued smooth
functions, with `E` of finite rank. Then `(P s)(x)` only depends on `s(x)`. -/
theorem apply_eq_apply_of_map_smul {P : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯}
    (hP : ∀ (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) s, P (f • s) = f • P s) {s s' : Cₛ^∞⟮I; V, E⟯} {x : M}
    (h : s x = s' x) : P s x = P s' x := by
  suffices hz : ∀ u : Cₛ^∞⟮I; V, E⟯, u x = 0 → P u x = 0 by
    rw [← sub_eq_zero, ← Pi.sub_apply, ← ContMDiffSection.coe_sub, ← map_sub]
    exact hz _ (by simp [h])
  intro u hu
  -- Cutoffs `ρ` and `θ` with `ρ = 1` on the support of `θ`, both supported in the base set of the
  -- trivialization `t` at `x`, and `θ = 1` near `x`.
  set t := trivializationAt V E x
  have ht : t.baseSet ∈ 𝓝 x :=
    t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt V E x)
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 ht
  obtain ⟨θ, -, hθ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (Filter.inter_mem ρ.eventuallyEq_one ht)
  let ρ' : C^∞⟮I, M; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  let θ' : C^∞⟮I, M; ℝ⟯ := ⟨θ, θ.contMDiff⟩
  have hρ' : ⇑ρ' = ρ := ContMDiffMap.coeFn_mk _ _
  have hθ' : ⇑θ' = θ := ContMDiffMap.coeFn_mk _ _
  -- Near `x`, `u` is a combination of cut-off frame sections whose coefficients vanish at `x`.
  have hexp := t.smul_eq_sum_smul_cutoffFrameSection_add ρ' (hρ' ▸ hρ) (Module.finBasis ℂ V) θ'
    (hθ' ▸ hρ' ▸ hθ) u 1
  rw [one_smul] at hexp
  rw [hexp, map_add, map_sum]
  simp only [hP, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_sum,
    Finset.sum_apply, ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.coe_mul,
    Pi.mul_apply, Bundle.Trivialization.cutoffFrameCoeff_apply, hu]
  simp [hθ']

end Pointwise

section Readings

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} {κ : Type*} [Fintype κ]

open OpenPartialHomeomorph

/-- **A section is determined by its frame readings.** Let `ψᵢ` be finitely many cutoffs in charts
`e'ᵢ` whose readings `ψᵢ ∘ e'ᵢ` on `M` add up to `1`, with trivializations `tᵢ` of `E` and smooth
functions `ρᵢ` supported in their base sets and equal to `1` on `e'ᵢ⁻¹(supp ψᵢ)`, and let `(b_k)`
be a basis of `V`. A smooth section `u` of `E` all of whose readings
`ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ e'ᵢ⁻¹)` vanish is zero. -/
theorem eq_zero_of_forall_cutoffPushforwardSchwartz_cutoffFrameCoeff_eq_zero
    {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) (b : Module.Basis ι ℂ V)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ∀ i k, (e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
      ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u) = 0) :
    u = 0 := by
  ext x
  -- Some cutoff `ψᵢ ∘ e'ᵢ` does not vanish at `x`.
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun i ↦ (e' i).cutoffPullback (he' i) (ψ i) 1 x) (by rw [hψ x]; exact one_ne_zero)
  have hx : x ∈ (e' i).source := by
    by_contra hx
    exact hi (cutoffPullback_apply_of_notMem (he' i) _ _ hx)
  rw [cutoffPullback_one_apply_of_mem (he' i) _ hx] at hi
  -- So `ρᵢ x = 1` and `x` lies in the base set of `tᵢ`.
  have hρx : ρ i x = 1 := by
    simpa [(e' i).left_inv hx] using hρψ i _ (subset_tsupport _ hi)
  have hxt : x ∈ (t i).baseSet :=
    hρ i (subset_tsupport _ (by simp [Function.mem_support, hρx]))
  -- The readings at `e'ᵢ x` are `ψᵢ(e'ᵢ x)` times the coordinates of `tᵢ (u x)`.
  have hcoord : (t i).continuousLinearMapAt ℂ x (u x) = 0 := by
    refine b.forall_coord_eq_zero_iff.1 fun k ↦ ?_
    have h := DFunLike.congr_fun (hu i k) (e' i x)
    simpa [(e' i).left_inv hx, Trivialization.cutoffFrameCoeff_apply, hρx, hi] using h
  rw [ContMDiffSection.coe_zero, Pi.zero_apply,
    ← (t i).symmL_continuousLinearMapAt (R := ℂ) hxt (u x), hcoord, map_zero]

end Readings

section FiberNorm

/-! ### Cut-off frame coefficients and fibre norms -/

open MeasureTheory
open scoped ENNReal NNReal

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]

/-- Over the support of `ρ`, assumed compact, the cut-off frame coefficient `ρ ℓ(t u)` of a
section `u` is bounded by a constant times the fibre norm of `u`, uniformly in `u`. -/
theorem _root_.Bundle.Trivialization.exists_norm_cutoffFrameCoeff_apply_le
    (t : Trivialization V (π V E))
    [MemTrivializationAtlas t] (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) (hρc : HasCompactSupport ρ) (ℓ : V →L[ℂ] ℂ) :
    ∃ D : ℝ≥0, ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M),
      ‖t.cutoffFrameCoeff ρ hρ ℓ u x‖ ≤ D * ‖u x‖ := by
  obtain ⟨D, hD⟩ :=
    t.exists_norm_mul_norm_continuousLinearMapAt_le ρ.contMDiff.continuous hρc hρ ℓ
  refine ⟨D, fun u x ↦ ?_⟩
  rw [Trivialization.cutoffFrameCoeff_apply, norm_smul]
  exact hD x (u x)

/-- Over the support of `ρ`, assumed compact, the `Lᵖ(μ)` norm of the cut-off frame coefficient
`ρ ℓ(t u)` of a section `u` is bounded by a constant times the `Lᵖ(μ)` norm of the fibre norm of
`u`, uniformly in `u`. -/
theorem _root_.Bundle.Trivialization.exists_eLpNorm_cutoffFrameCoeff_le [MeasurableSpace M]
    [OpensMeasurableSpace M] (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet)
    (hρc : HasCompactSupport ρ) (ℓ : V →L[ℂ] ℂ) (p : ℝ≥0∞) (μ : Measure M) :
    ∃ D : ℝ≥0, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      eLpNorm (t.cutoffFrameCoeff ρ hρ ℓ u) p μ ≤ D * eLpNorm (fun x ↦ ‖u x‖) p μ := by
  obtain ⟨D, hD⟩ := t.exists_norm_cutoffFrameCoeff_apply_le ρ hρ hρc ℓ
  refine ⟨D, fun u ↦ (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x ↦ ‖u x‖)
    (t.cutoffFrameCoeff ρ hρ ℓ u).contMDiff.continuous.aestronglyMeasurable
    (.of_forall fun x ↦ (hD u x).trans_eq (by rw [norm_norm])) p).trans_eq ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]

/-- On a compact manifold, the `Lᵖ(μ)` norm of the fibre norm of every smooth section `h` of `E` is
controlled by the `Lᵖ(μ)` norms of finitely many cut-off frame coefficients `ρᵢ b_l*(tᵢ h)`, for
the basis `(b_l)` of the model fibre given by `Module.finBasis ℂ V`, since `h` is a finite sum of
these coefficients times cut-off frame sections of bounded fibre norm. This is a converse of
`Bundle.Trivialization.exists_eLpNorm_cutoffFrameCoeff_le`. -/
theorem exists_eLpNorm_le_sum_eLpNorm_cutoffFrameCoeff [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure M) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hρ : ∀ i, tsupport (ρ i) ⊆ (trivializationAt V E (c i)).baseSet)
      (B : ι → Fin (Module.finrank ℂ V) → ℝ≥0),
      ∀ h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, eLpNorm (fun x ↦ ‖h x‖) p μ ≤
        ∑ i, ∑ l, B i l * eLpNorm ((trivializationAt V E (c i)).cutoffFrameCoeff (ρ i) (hρ i)
          ((Module.finBasis ℂ V).coord l).toContinuousLinearMap h) p μ := by
  set b := Module.finBasis ℂ V
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hF⟩ :=
    isCompact_univ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := E) b
  -- The frame sections `ψᵢ tᵢ⁻¹ b_l` have bounded fibre norm on the compact manifold.
  have hB (i : ι) (l : Fin (Module.finrank ℂ V)) : ∃ B : ℝ≥0, ∀ x,
      ‖(trivializationAt V E (c i)).cutoffFrameSection (ψ i) (hψ i) (b l) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((trivializationAt V E (c i)).cutoffFrameSection (ψ i) (hψ i)
        (b l)).contMDiff.continuous.norm_bundle_of_continuousFiberNorm.continuousOn
    refine ⟨B.toNNReal, fun x ↦ ?_⟩
    have hx : ‖(trivializationAt V E (c i)).cutoffFrameSection (ψ i) (hψ i) (b l) x‖ ≤ B := by
      simpa using hB x (mem_univ x)
    exact hx.trans (Real.le_coe_toNNReal B)
  choose B hB using hB
  refine ⟨ι, inferInstance, c, ρ, hρ, B, fun h ↦ ?_⟩
  set g : ι → Fin (Module.finrank ℂ V) → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun i l ↦ (trivializationAt V E (c i)).cutoffFrameCoeff (ρ i) (hρ i)
      (b.coord l).toContinuousLinearMap h
  have hpt (x : M) : ‖h x‖ ≤ ∑ i, ∑ l, (B i l : ℝ) * ‖g i l x‖ := by
    rw [← hF h x (mem_univ x)]
    simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [norm_smul, mul_comm]
    gcongr
    exact hB i l x
  calc eLpNorm (fun x ↦ ‖h x‖) p μ
      ≤ eLpNorm (∑ i, ∑ l, (B i l : ℝ) • fun x ↦ ‖g i l x‖) p μ :=
        eLpNorm_mono_real
          h.contMDiff.continuous.norm_bundle_of_continuousFiberNorm.aestronglyMeasurable
          fun x ↦ by simpa [Finset.sum_apply] using hpt x
    _ ≤ ∑ i, ∑ l, eLpNorm ((B i l : ℝ) • fun x ↦ ‖g i l x‖) p μ :=
        (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ ↦ eLpNorm_sum_le hp)
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [eLpNorm_const_smul, eLpNorm_norm _ (g i l).contMDiff.continuous.aestronglyMeasurable,
          Real.eNorm_of_nonneg (B i l).coe_nonneg, ENNReal.ofReal_coe_nnreal]

end FiberNorm

section FrameCutoff

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

variable (F V I) in
/-- A **frame cutoff** of a vector bundle `V`: a smooth cutoff `ψ` supported in the base set of the
preferred trivialization `t` of `V` at a point. For a basis `(bᵢ)` of the model fibre it gives the
cut-off frame sections `ψ t⁻¹ bᵢ` (`Bundle.Trivialization.cutoffFrameSection`) and the cut-off
dual frame `ψ bᵢ* ∘ t` (`Bundle.Trivialization.cutoffDualFrame`) on all of `M`, which reproduce
the vectors of `V` up to the factor `ψ²`
(`Bundle.Trivialization.sum_cutoffDualFrame_smul_cutoffFrameSection`). The sets where these
cutoffs are `1` cover `M` (`TauCeti.FrameCutoff.exists_mem_interior`), so constructions made with
one frame near each point can be glued. -/
structure FrameCutoff where
  /-- The point at whose preferred trivialization the frame is taken. -/
  base : M
  /-- The cutoff. -/
  cutoff : C^∞⟮I, M; ℝ⟯
  /-- The cutoff is supported in the base set of the trivialization. -/
  tsupport_subset : tsupport cutoff ⊆ (trivializationAt F V base).baseSet

variable (F V) in
/-- Every point lies in the interior of the set where the cutoff of some frame cutoff is `1`. -/
theorem FrameCutoff.exists_mem_interior [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M]
    (x : M) : ∃ d : FrameCutoff I F V, x ∈ interior {y | d.cutoff y = 1} := by
  have ht : (trivializationAt F V x).baseSet ∈ 𝓝 x :=
    (trivializationAt F V x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F V x)
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 ht
  let ψ : C^∞⟮I, M; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  have hψ : ⇑ψ = ρ := ContMDiffMap.coeFn_mk _ _
  refine ⟨⟨x, ψ, hψ ▸ hρ⟩, mem_interior_iff_mem_nhds.2 (ρ.eventuallyEq_one.mono fun y hy ↦ ?_)⟩
  simpa [hψ] using hy

namespace FrameCutoff

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The cut-off frame `eᵢ = ψ t⁻¹ bᵢ` of a frame cutoff, for the basis `(bᵢ)` of the model fibre
given by `Module.finBasis`. -/
def frame (d : FrameCutoff I F V) (i : Fin (Module.finrank ℝ F)) : Cₛ^∞⟮I; F, V⟯ :=
  (trivializationAt F V d.base).cutoffFrameSection d.cutoff d.tsupport_subset
    (Module.finBasis ℝ F i)

/-- The cut-off frame of a frame cutoff is the cut-off frame section of its trivialization. -/
theorem frame_def (d : FrameCutoff I F V) (i : Fin (Module.finrank ℝ F)) :
    d.frame i = (trivializationAt F V d.base).cutoffFrameSection d.cutoff d.tsupport_subset
      (Module.finBasis ℝ F i) :=
  (rfl)

/-- The cut-off dual frame `εⁱ = ψ bᵢ* ∘ t` of a frame cutoff, for the basis `(bᵢ)` of the model
fibre given by `Module.finBasis`. -/
def dualFrame (d : FrameCutoff I F V) (i : Fin (Module.finrank ℝ F)) (x : M) :
    V x →L[ℝ] Trivial M ℝ x :=
  (trivializationAt F V d.base).cutoffDualFrame d.cutoff
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord i)) x

omit [ContMDiffVectorBundle ∞ F V I] in
/-- The cut-off dual frame of a frame cutoff is the cut-off dual frame of its trivialization. -/
theorem dualFrame_def (d : FrameCutoff I F V) (i : Fin (Module.finrank ℝ F)) :
    d.dualFrame i = (trivializationAt F V d.base).cutoffDualFrame d.cutoff
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord i)) :=
  (rfl)

/-- The cut-off dual frame of a frame cutoff is a smooth section of the dual bundle. -/
theorem contMDiff_dualFrame [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M]
    (d : FrameCutoff I F V) (i : Fin (Module.finrank ℝ F)) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x
        (d.dualFrame i x)) :=
  (trivializationAt F V d.base).contMDiff_cutoffDualFrame d.tsupport_subset _

/-- The cut-off frame and dual frame of a frame cutoff `ψ` reproduce a vector up to the factor
`ψ²`: `∑ᵢ εⁱ(v) eᵢ = ψ² v`. -/
theorem sum_dualFrame_smul_frame (d : FrameCutoff I F V) (x : M) (v : V x) :
    ∑ i, d.dualFrame i x v • d.frame i x = d.cutoff x ^ 2 • v :=
  (trivializationAt F V d.base).sum_cutoffDualFrame_smul_cutoffFrameSection
    (Module.finBasis ℝ F) d.tsupport_subset x v

end FrameCutoff

end FrameCutoff

end TauCeti
