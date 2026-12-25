/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Support

/-!
# Test functions on the product of a Lie group and a locally profinite group

Let `G` be a real Lie group and `Gf` a locally profinite group, for instance the archimedean points
and the finite adelic points of a reductive group over a number field. The space of adelic test
functions is the tensor product `C_c^∞(G) ⊗ C_c^∞(Gf)` of the smooth functions with compact support
on `G` and the locally constant functions with compact support on `Gf`, both complex valued.

An adelic test function `F` is determined by the function
`TauCeti.AdelicTestFunction.toFunction I G Gf F` on `G × Gf`, which sends `a ⊗ f` to
`(g, h) ↦ a g * f h`. The functions that arise are exactly the functions `Φ` with compact support
that are smooth in the archimedean variable and invariant under right translation of the finite
variable by an open subgroup of `Gf`
(`TauCeti.AdelicTestFunction.mem_range_toFunction_iff`).

## Main definitions

* `TauCeti.AdelicTestFunction I G Gf`: the tensor product `C_c^∞(G) ⊗ C_c^∞(Gf)`.
* `TauCeti.AdelicTestFunction.toFunction`: the realization as functions on `G × Gf`.
* `TauCeti.AdelicTestFunction.finiteSlice I Gf g`: the slice `F ↦ F (g, ·)`.
* `TauCeti.AdelicTestFunction.archimedeanSlice I G h`: the slice `F ↦ F (·, h)`.

## Main results

* `TauCeti.AdelicTestFunction.toFunction_tmul`: `(a ⊗ f) (g, h) = a g * f h`.
* `TauCeti.AdelicTestFunction.toFunction_injective`, `TauCeti.AdelicTestFunction.ext`.
* `TauCeti.AdelicTestFunction.exists_isCompact_openSubgroup_forall_toFunction_eq`: a common
  two-sided compact open level.
* `TauCeti.AdelicTestFunction.exists_openSubgroup_forall_toFunction_eq`: a common right level, for
  every topological group `Gf`.
* `TauCeti.AdelicTestFunction.mem_range_toFunction_iff`: the characterization of the functions
  that are adelic test functions.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §§2.3–2.5.
-/

public section

noncomputable section

open Function LocallyConstant Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G]
  (Gf : Type*) [TopologicalSpace Gf]

/-- The **adelic test functions** `C_c^∞(G) ⊗ C_c^∞(Gf)`: the tensor product of the test functions
on a real Lie group `G` and the locally constant functions with compact support on a locally
profinite group `Gf`. -/
abbrev AdelicTestFunction : Type _ :=
  LieTestFunction I G ⊗[ℂ] compactlySupported ℂ Gf ℂ

namespace AdelicTestFunction

/-! ### Slices and the underlying function -/

variable {G} in
/-- The slice `F (g, ·)` of an adelic test function at `g : G`, a locally constant function with
compact support on `Gf`. -/
def finiteSlice (g : G) : AdelicTestFunction I G Gf →ₗ[ℂ] compactlySupported ℂ Gf ℂ :=
  TensorProduct.lift
    (LinearMap.lsmul ℂ (compactlySupported ℂ Gf ℂ) ∘ₗ
      (LinearMap.proj g : (G → ℂ) →ₗ[ℂ] ℂ) ∘ₗ LieTestFunction.toFunction I G)

variable {Gf} in
/-- The slice `F (·, h)` of an adelic test function at `h : Gf`, a test function on `G`. -/
def archimedeanSlice (h : Gf) : AdelicTestFunction I G Gf →ₗ[ℂ] LieTestFunction I G :=
  TensorProduct.lift
    (LinearMap.lsmul ℂ (LieTestFunction I G) ∘ₗ compactlySupported.evalₗ ℂ ℂ h).flip

/-- The function on `G × Gf` underlying an adelic test function. -/
def toFunction : AdelicTestFunction I G Gf →ₗ[ℂ] G × Gf → ℂ :=
  LinearMap.pi fun p ↦ compactlySupported.evalₗ ℂ ℂ p.2 ∘ₗ finiteSlice I Gf p.1

variable {I G Gf}

@[simp]
theorem finiteSlice_tmul (g : G) (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    finiteSlice I Gf g (a ⊗ₜ[ℂ] f) = a g • f := by
  simp [finiteSlice]

@[simp]
theorem archimedeanSlice_tmul (h : Gf) (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    archimedeanSlice I G h (a ⊗ₜ[ℂ] f) = (f : LocallyConstant Gf ℂ) h • a := by
  simp [archimedeanSlice]

@[simp]
theorem finiteSlice_apply (g : G) (F : AdelicTestFunction I G Gf) (h : Gf) :
    (finiteSlice I Gf g F : LocallyConstant Gf ℂ) h = toFunction I G Gf F (g, h) := by
  simp [toFunction]

/-- **Evaluation of a pure tensor**: `(a ⊗ f) (g, h) = a g * f h`. -/
@[simp]
theorem toFunction_tmul (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) (p : G × Gf) :
    toFunction I G Gf (a ⊗ₜ[ℂ] f) p = a p.1 * (f : LocallyConstant Gf ℂ) p.2 := by
  simp [toFunction]

@[simp]
theorem archimedeanSlice_apply (h : Gf) (F : AdelicTestFunction I G Gf) (g : G) :
    archimedeanSlice I G h F g = toFunction I G Gf F (g, h) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp [mul_comm]
  | add F F' h₁ h₂ => simp [h₁, h₂]

/-- An adelic test function is determined by its underlying function on `G × Gf`. -/
theorem toFunction_injective : Injective (toFunction I G Gf) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro F hF
  -- Write `F = ∑ cᵢ ⊗ bᵢ` for a basis `b` of `C_c^∞(Gf)`; the slices of `F` give `cᵢ g = 0`.
  let b := Module.Basis.ofVectorSpace ℂ (compactlySupported ℂ Gf ℂ)
  obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight
    (M := LieTestFunction I G) b).symm.surjective F
  suffices c = 0 by rw [this, map_zero]
  ext i g
  by_cases hi : i ∈ c.support
  · have hslice : ∑ j ∈ c.support, c j g • b j = 0 := by
      rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum] at hF
      have : finiteSlice I Gf g (∑ j ∈ c.support, c j ⊗ₜ[ℂ] b j) = 0 :=
        compactlySupported.ext fun h ↦ by rw [finiteSlice_apply, hF]; rfl
      simpa only [map_sum, finiteSlice_tmul] using this
    simpa using linearIndependent_iff'.1 b.linearIndependent c.support (fun j ↦ c j g) hslice i hi
  · simp [Finsupp.notMem_support_iff.1 hi]

/-- Two adelic test functions with the same values on `G × Gf` are equal. -/
theorem ext {F F' : AdelicTestFunction I G Gf}
    (h : ∀ p, toFunction I G Gf F p = toFunction I G Gf F' p) : F = F' :=
  toFunction_injective (funext h)

/-- An adelic test function is determined by its slices `F (g, ·)`. -/
theorem ext_finiteSlice {F F' : AdelicTestFunction I G Gf}
    (h : ∀ g, finiteSlice I Gf g F = finiteSlice I Gf g F') : F = F' :=
  ext fun p ↦ by rw [← finiteSlice_apply, h, finiteSlice_apply]

/-! ### Smoothness, support and level -/

/-- An adelic test function is smooth in the archimedean variable. -/
theorem contMDiff_toFunction (F : AdelicTestFunction I G Gf) (h : Gf) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ toFunction I G Gf F (g, h) := by
  simpa only [← archimedeanSlice_apply] using (archimedeanSlice I G h F).contMDiff

/-- An adelic test function has compact support on `G × Gf`. -/
theorem hasCompactSupport_toFunction (F : AdelicTestFunction I G Gf) :
    HasCompactSupport (toFunction I G Gf F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    refine HasCompactSupport.intro' (a.hasCompactSupport.isCompact.prod
      (mem_compactlySupported.1 f.property).isCompact)
      ((isClosed_tsupport _).prod (isClosed_tsupport _)) fun p hp ↦ ?_
    rw [toFunction_tmul]
    by_cases h : p.1 ∈ tsupport a
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hp ⟨h, h'⟩, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  | add F F' h₁ h₂ =>
    rw [map_add]
    exact h₁.add h₂

section Level

variable [Group Gf]

/-- **Common level.** An adelic test function is invariant under left and right translation of the
finite variable by some compact open subgroup of `Gf`. -/
theorem exists_isCompact_openSubgroup_forall_toFunction_eq [NonarchimedeanGroup Gf]
    [WeaklyLocallyCompactSpace Gf] (F : AdelicTestFunction I G Gf) :
    ∃ J : OpenSubgroup Gf, IsCompact (J : Set Gf) ∧ ∀ u ∈ J, ∀ g h,
      toFunction I G Gf F (g, u * h) = toFunction I G Gf F (g, h) ∧
        toFunction I G Gf F (g, h * u) = toFunction I G Gf F (g, h) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    obtain ⟨J, hJ, h⟩ :=
      exists_isCompact_openSubgroup_forall_mul_eq (mem_compactlySupported.1 f.property)
    exact ⟨J, hJ, fun u hu g x ↦ by simp [(h u hu x).1, (h u hu x).2]⟩
  | add F F' h₁ h₂ =>
    obtain ⟨J, hJ, h⟩ := h₁
    obtain ⟨J', -, h'⟩ := h₂
    refine ⟨J ⊓ J', hJ.of_isClosed_subset (J ⊓ J').isClosed (by simp), fun u hu g x ↦ ?_⟩
    have hu' := OpenSubgroup.mem_inf.1 hu
    simp [(h u hu'.1 g x).1, (h u hu'.1 g x).2, (h' u hu'.2 g x).1, (h' u hu'.2 g x).2]

variable [IsTopologicalGroup Gf]

/-- An adelic test function is invariant under right translation of the finite variable by some open
subgroup of `Gf`. -/
theorem exists_openSubgroup_forall_toFunction_eq (F : AdelicTestFunction I G Gf) :
    ∃ J : OpenSubgroup Gf, ∀ u ∈ J, ∀ g h,
      toFunction I G Gf F (g, h * u) = toFunction I G Gf F (g, h) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    exact ⟨⟨_, isOpen_rightTranslationStabilizer_of_hasCompactSupport
      (f : LocallyConstant Gf ℂ).isLocallyConstant (mem_compactlySupported.1 f.property)⟩,
      fun u hu g h ↦ by
        simpa only [toFunction_tmul, LocallyConstant.toFun_eq_coe] using
          congrArg (a g * ·) (mem_rightTranslationStabilizer.1 hu h)⟩
  | add F F' h₁ h₂ =>
    obtain ⟨J, h⟩ := h₁
    obtain ⟨J', h'⟩ := h₂
    refine ⟨J ⊓ J', fun u hu g x ↦ ?_⟩
    have hu' := OpenSubgroup.mem_inf.1 hu
    simp [h u hu'.1 g x, h' u hu'.2 g x]

/-- A function on `G × Gf` with compact support that is smooth in the archimedean variable and
right invariant in the finite variable under an open subgroup is an adelic test function. -/
theorem exists_toFunction_eq {Φ : G × Gf → ℂ} (hc : HasCompactSupport Φ)
    (hs : ∀ h, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ Φ (g, h)) {J : OpenSubgroup Gf}
    (hJ : ∀ u ∈ J, ∀ g h, Φ (g, h * u) = Φ (g, h)) :
    ∃ F : AdelicTestFunction I G Gf, toFunction I G Gf F = Φ := by
  classical
  obtain rfl | hΦ := eq_or_ne Φ 0
  · exact ⟨0, map_zero _⟩
  -- The support of `Φ` contains `{g} × h J` for some `g` and `h`, so `J` is compact.
  have hJc : IsCompact (J : Set Gf) := by
    obtain ⟨⟨g, h⟩, hgh⟩ := Function.ne_iff.1 hΦ
    have hgc := (hc.comp_prodMk_right g).comp_homeomorph (Homeomorph.mulLeft h)
    refine hgc.isCompact.of_isClosed_subset J.isClosed fun u hu ↦ subset_tsupport _ ?_
    simpa [hJ u hu] using hgh
  -- The support of `Φ` lies over finitely many cosets `q` of `J`, and
  -- `Φ = ∑ q, Φ (·, q.out) ⊗ 1_q`.
  have hfin := (hc.isCompact.image continuous_snd).finite_image_mk J
  let a (q : Gf ⧸ (J : Subgroup Gf)) : LieTestFunction I G :=
    ⟨fun g ↦ Φ (g, q.out), hs _, hc.comp_prodMk_left _⟩
  let f (q : Gf ⧸ (J : Subgroup Gf)) : compactlySupported ℂ Gf ℂ :=
    Submodule.inclusion (compactlySupportedRightInvariant_le_compactlySupported _)
      ((compactlySupportedRightInvariantEquiv J hJc).symm (Finsupp.single q 1))
  have ha (q) (g : G) : a q g = Φ (g, q.out) := rfl
  have hf (q) (h : Gf) : (f q : LocallyConstant Gf ℂ) h =
      if q = (h : Gf ⧸ (J : Subgroup Gf)) then 1 else 0 := by
    simp [f, Finsupp.single_apply, eq_comm]
  refine ⟨∑ q ∈ hfin.toFinset, a q ⊗ₜ[ℂ] f q, funext fun ⟨g, h⟩ ↦ ?_⟩
  have hout : Φ (g, (h : Gf ⧸ (J : Subgroup Gf)).out) = Φ (g, h) := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (J : Subgroup Gf) h
    rw [hu, hJ u u.property]
  rw [map_sum, Finset.sum_apply]
  simp only [toFunction_tmul, ha, hf, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hh
  · exact hout
  · exact (image_eq_zero_of_notMem_tsupport fun hmem ↦
      hh (hfin.mem_toFinset.2 ⟨h, ⟨(g, h), hmem, rfl⟩, rfl⟩)).symm

/-- **Adelic test functions as functions.** A function on `G × Gf` is an adelic test function
exactly when it has compact support, is smooth in the archimedean variable, and is invariant under
right translation of the finite variable by an open subgroup of `Gf`. -/
theorem mem_range_toFunction_iff {Φ : G × Gf → ℂ} :
    Φ ∈ LinearMap.range (toFunction I G Gf) ↔
      HasCompactSupport Φ ∧ (∀ h, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ Φ (g, h)) ∧
        ∃ J : OpenSubgroup Gf, ∀ u ∈ J, ∀ g h, Φ (g, h * u) = Φ (g, h) := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨hasCompactSupport_toFunction F, contMDiff_toFunction F,
      exists_openSubgroup_forall_toFunction_eq F⟩
  · rintro ⟨hc, hs, J, hJ⟩
    exact exists_toFunction_eq hc hs hJ

end Level

end AdelicTestFunction

end TauCeti
