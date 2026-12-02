/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Basic facts about test functions

A test function on `Ω` supported in an open set `Ω' ≤ Ω` is the extension by zero
(`TestFunction.monoCLM`) of a test function on `Ω'`. A test function on `Ω` times a function that
is `C^n` on `Ω`, with no condition off `Ω`, is again a test function on `Ω`.

Let `F` be a space with a finite basis `(bᵢ)` over a complete normed field `𝕜` that is a normed
`ℝ`-algebra acting compatibly on `F`, such as `ℝ` or `ℂ`. An `F`-valued test function `φ` has the
`𝕜`-valued components `bᵢ* ∘ φ`, obtained by postcomposition with the coordinate functionals of
the basis, and is recovered from them as
`φ = ∑ᵢ (bᵢ* ∘ φ) • bᵢ`. Conversely, for a `𝕜`-valued test function `ψ` and a vector `v : F`, any
continuous `𝕜`-linear functional `f` on `F` sends the test function `ψ • v` to the multiple
`f v • ψ`; in particular the components of `ψ • v` are the multiples `b.repr v i • ψ`. These
identities reduce statements about `F`-valued test functions to statements about scalar-valued
ones. Pointwise complex conjugation,
postcomposition with `Complex.conjCLE`, is an involution on complex test functions. On an
infinite-dimensional space every test function is zero (Riesz).

For an open partial homeomorphism `e : M → E`, such as a chart of a manifold, a test function `φ`
on the target of `e` has a compact support `e⁻¹(supp φ)` in `M`, which bounds the support of every
function on `M` vanishing off the source of `e` and wherever `φ ∘ e` vanishes.

## Main declarations

* `TestFunction.monoCLM_eq_id`: extension by zero from `Ω` to itself is the identity.
* `TestFunction.coe_monoCLM_of_le`: the inclusion `monoCLM` to a lower regularity and a larger
  open set does not change the underlying function.
* `TestFunction.exists_monoCLM_eq_of_tsupport_subset`: a test function supported in a smaller
  open set is the extension by zero of a test function on that set.
* `TestFunction.exists_coe_eq_of_tsupport_subset`: a function `C^n` on `Ω` and supported in the
  support of a test function on `Ω` is a `C^n` test function on `Ω`.
* `TestFunction.bilinOfContDiffOn`, `TestFunction.smulOfContDiffOn`: pairing a `C^n` test
  function with a function `C^n` near its support via a continuous bilinear map or scalar
  multiplication.
* `TestFunction.exists_coe_eq_smul_of_contDiffOn`: the product of a `C^n` test function on `Ω`
  with a function `C^n` on `Ω` is a `C^n` test function on `Ω`.
* `TestFunction.tsupport_subset_inter_of_apply_eq_smul`: a test function with values `g x • φ x`
  is supported in the supports of `g` and of `φ`.
* `TestFunction.sdiff_tsupport_nonempty_of_not_isCompact`: on a noncompact domain `Ω`, a test
  function vanishes on the nonempty set `Ω ∖ tsupport φ`.
* `TestFunction.eq_zero_of_not_finiteDimensional`: on an infinite-dimensional space every test
  function is zero.
* `TestFunction.postcompCLM_postcompCLM`: postcomposing with `L₁` and then with `L₂` is
  postcomposing with `L₂ ∘L L₁`.
* `TestFunction.postcompCLM_conj_postcompCLM_conj`: conjugating a complex test function twice
  gives it back.
* `TestFunction.sum_postcompCLM_toSpanSingleton_coord`: an `F`-valued test function is the sum
  of its components in a basis, times the basis vectors.
* `TestFunction.postcompCLM_postcompCLM_toSpanSingleton`: a continuous linear functional applied
  to `ψ • v`.
* `OpenPartialHomeomorph.isCompact_symm_image_tsupport`: the image `e⁻¹(supp φ)` of the support of
  a test function on the target of `e` is compact.
* `OpenPartialHomeomorph.symm_image_tsupport_subset_source`: the image `e⁻¹(supp φ)` lies in the
  source of `e`.
* `OpenPartialHomeomorph.hasCompactSupport_and_tsupport_subset_source_of_subset`: a function on
  `M` supported in `e⁻¹(supp φ)` has compact support inside the source of `e`.
* `OpenPartialHomeomorph.tsupport_subset_symm_image_tsupport`: a function on `M` vanishing off the
  source of `e` and wherever `φ ∘ e` vanishes is supported in `e⁻¹(supp φ)`.
* `TestFunction.compOfIsProperMap`: the composite of a `C^n` test function on `Ω` with a proper
  map that is `C^n` on the preimage of `Ω`, with its values, support bound, behaviour under
  identity and composition, and linearity.
* `TestFunction.compOfIsClosedEmbedding`: the pullback of a `C^n` test function on `Ω` along a
  closed embedding `f` that is `C^n` on `f ⁻¹' Ω`, the case of `TestFunction.compOfIsProperMap`
  with target `f ⁻¹' Ω`, with its support bound and linearity, and
  `TestFunction.lineTestFunction`: its restriction `t ↦ ψ (y + t • e)` to an affine line, the
  pullback along the closed embedding `TauCeti.isClosedEmbedding_add_smul_left`.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousLinearMap Topology
open scoped Distributions BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- A test function is zero as a bounded continuous function exactly when it is zero. -/
@[simp]
theorem toBoundedContinuousFunction_eq_zero (φ : 𝓓^{n}(Ω, F)) :
    (φ : E →ᵇ F) = 0 ↔ φ = 0 := by
  simpa only [map_zero, toBoundedContinuousFunctionCLM_apply] using
    ((injective_toBoundedContinuousFunctionCLM ℝ).eq_iff (a := φ) (b := 0))

/-- Extension by zero from `Ω` to itself is the identity, for any nontrivially normed field `𝕜`
over `ℝ` acting compatibly on `F`. -/
@[simp]
theorem monoCLM_eq_id {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [Algebra ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 F] :
    (monoCLM 𝕜 : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, F)) = ContinuousLinearMap.id 𝕜 _ :=
  ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun x ↦ by simp

/-- For `n₂ ≤ n₁` and `Ω₁ ≤ Ω₂`, the inclusion `monoCLM` of test functions of class `C^{n₁}` on
`Ω₁` into those of class `C^{n₂}` on `Ω₂` does not change the underlying function, for any
nontrivially normed field `𝕜` over `ℝ` acting compatibly on `F`. -/
theorem coe_monoCLM_of_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {n₁ n₂ : ℕ∞} {Ω₁ Ω₂ : Opens E} (hn : n₂ ≤ n₁)
    (hΩ : Ω₁ ≤ Ω₂) (f : 𝓓^{n₁}(Ω₁, F)) : ⇑(monoCLM 𝕜 f : 𝓓^{n₂}(Ω₂, F)) = f := by
  simp [monoCLM_apply, hn, hΩ]

/-- A test function on `Ω` supported in an open set `Ω' ≤ Ω` is the extension by zero of a test
function on `Ω'`, as `monoCLM 𝕜` for any nontrivially normed field `𝕜` over `ℝ` acting compatibly
on `F`. -/
theorem exists_monoCLM_eq_of_tsupport_subset (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {Ω' : Opens E} (h : Ω' ≤ Ω)
    {φ : 𝓓^{n}(Ω, F)} (hφ : tsupport φ ⊆ Ω') : ∃ ψ : 𝓓^{n}(Ω', F), monoCLM 𝕜 ψ = φ :=
  ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩, TestFunction.ext fun x ↦ by simp [h]⟩

/-- A function that is `C^n` on `Ω` and supported in the support of a test function on `Ω` is a
`C^n` test function on `Ω`. No condition off `Ω` is needed, since the function vanishes near every
point outside its support. -/
theorem exists_coe_eq_of_tsupport_subset {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ∞} {f : E → F} (hf : ContDiffOn ℝ n f Ω) {φ : 𝓓^{m}(Ω, G)}
    (h : tsupport f ⊆ tsupport φ) : ∃ ψ : 𝓓^{n}(Ω, F), ⇑ψ = f :=
  ⟨⟨f, hf.contDiff_of_tsupport_subset Ω.isOpen (h.trans φ.tsupport_subset),
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) h,
    h.trans φ.tsupport_subset⟩, rfl⟩

private theorem support_bilin_subset_tsupport {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] (φ : 𝓓^{n}(Ω, F₁)) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (g : E → F₂) :
    Function.support (fun x ↦ B (φ x) (g x)) ⊆ tsupport (φ : E → F₁) :=
  fun _ hx ↦ subset_tsupport _ fun h0 ↦ Function.mem_support.1 hx (by simp [h0])

/-- **Pairing a test function with a function `Cⁿ` near its support.** Given a test function
`φ ∈ 𝓓^{n}(Ω, F₁)`, a continuous bilinear map `B : F₁ →L[ℝ] F₂ →L[ℝ] F₃`, and a function
`g : E → F₂` that is `Cⁿ` on an open neighbourhood `W` of `tsupport φ` (with no regularity
requirement outside `W`), the pointwise product `x ↦ B (φ x) (g x)` is a test function in
`𝓓^{n}(Ω, F₃)` supported in `tsupport φ`. -/
def bilinOfContDiffOn {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (φ : 𝓓^{n}(Ω, F₁)) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {W : Set E} (hW : IsOpen W)
    (hφW : tsupport (φ : E → F₁) ⊆ W) {g : E → F₂} (hg : ContDiffOn ℝ n g W) :
    𝓓^{n}(Ω, F₃) where
  toFun x := B (φ x) (g x)
  contDiff' := B.flip.contDiff_of_tsupport_subset_right hg φ.contDiff.contDiffOn hW hφW
  hasCompactSupport' :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
      (support_bilin_subset_tsupport φ B g)
  tsupport_subset' :=
    (closure_minimal (support_bilin_subset_tsupport φ B g)
      (isClosed_tsupport (φ : E → F₁))).trans φ.tsupport_subset

@[simp]
theorem bilinOfContDiffOn_apply {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (φ : 𝓓^{n}(Ω, F₁)) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {W : Set E} (hW : IsOpen W)
    (hφW : tsupport (φ : E → F₁) ⊆ W) {g : E → F₂} (hg : ContDiffOn ℝ n g W) (x : E) :
    φ.bilinOfContDiffOn B hW hφW hg x = B (φ x) (g x) := by rfl

/-- The support of `φ.bilinOfContDiffOn B hW hφW hg` is contained in `tsupport φ`. -/
theorem tsupport_bilinOfContDiffOn_subset {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] (φ : 𝓓^{n}(Ω, F₁)) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {W : Set E}
    (hW : IsOpen W) (hφW : tsupport (φ : E → F₁) ⊆ W) {g : E → F₂} (hg : ContDiffOn ℝ n g W) :
    tsupport (φ.bilinOfContDiffOn B hW hφW hg : E → F₃) ⊆ tsupport (φ : E → F₁) :=
  closure_minimal (support_bilin_subset_tsupport φ B g) (isClosed_tsupport (φ : E → F₁))

/-- **Multiplying a scalar cutoff by a function `Cⁿ` near its support.** Given a scalar test
function `χ ∈ 𝓓^{n}(Ω, ℝ)` and a function `g : E → F` that is `Cⁿ` on an open neighbourhood `W` of
`tsupport χ`, the pointwise product `x ↦ χ x • g x` is a test function in `𝓓^{n}(Ω, F)`. -/
noncomputable def smulOfContDiffOn (χ : 𝓓^{n}(Ω, ℝ)) {W : Set E} (hW : IsOpen W)
    (hχW : tsupport (χ : E → ℝ) ⊆ W) {g : E → F} (hg : ContDiffOn ℝ n g W) : 𝓓^{n}(Ω, F) :=
  χ.bilinOfContDiffOn (lsmul ℝ ℝ) hW hχW hg

@[simp]
theorem smulOfContDiffOn_apply (χ : 𝓓^{n}(Ω, ℝ)) {W : Set E} (hW : IsOpen W)
    (hχW : tsupport (χ : E → ℝ) ⊆ W) {g : E → F} (hg : ContDiffOn ℝ n g W) (x : E) :
    χ.smulOfContDiffOn hW hχW hg x = χ x • g x := by rfl

/-- The support of `χ.smulOfContDiffOn hW hχW hg` is contained in `tsupport χ`. -/
theorem tsupport_smulOfContDiffOn_subset (χ : 𝓓^{n}(Ω, ℝ)) {W : Set E} (hW : IsOpen W)
    (hχW : tsupport (χ : E → ℝ) ⊆ W) {g : E → F} (hg : ContDiffOn ℝ n g W) :
    tsupport (χ.smulOfContDiffOn hW hχW hg : E → F) ⊆ tsupport (χ : E → ℝ) :=
  χ.tsupport_bilinOfContDiffOn_subset (lsmul ℝ ℝ) hW hχW hg

@[simp]
theorem smulOfContDiffOn_zero (χ : 𝓓^{n}(Ω, ℝ)) {W : Set E} (hW : IsOpen W)
    (hχW : tsupport (χ : E → ℝ) ⊆ W) (hg : ContDiffOn ℝ n (0 : E → F) W) :
    χ.smulOfContDiffOn hW hχW hg = 0 := by ext x; simp

@[simp]
theorem smulOfContDiffOn_add (χ : 𝓓^{n}(Ω, ℝ)) {W : Set E} (hW : IsOpen W)
    (hχW : tsupport (χ : E → ℝ) ⊆ W) {g₁ g₂ : E → F} (hg₁ : ContDiffOn ℝ n g₁ W)
    (hg₂ : ContDiffOn ℝ n g₂ W) :
    χ.smulOfContDiffOn hW hχW (hg₁.add hg₂) =
      χ.smulOfContDiffOn hW hχW hg₁ + χ.smulOfContDiffOn hW hχW hg₂ := by ext x; simp [smul_add]

@[simp]
theorem smulOfContDiffOn_neg (χ : 𝓓^{n}(Ω, ℝ)) {W : Set E} (hW : IsOpen W)
    (hχW : tsupport (χ : E → ℝ) ⊆ W) {g : E → F} (hg : ContDiffOn ℝ n g W) :
    χ.smulOfContDiffOn hW hχW hg.neg = -χ.smulOfContDiffOn hW hχW hg := by ext x; simp

@[simp]
theorem smulOfContDiffOn_sub (χ : 𝓓^{n}(Ω, ℝ)) {W : Set E} (hW : IsOpen W)
    (hχW : tsupport (χ : E → ℝ) ⊆ W) {g₁ g₂ : E → F} (hg₁ : ContDiffOn ℝ n g₁ W)
    (hg₂ : ContDiffOn ℝ n g₂ W) :
    χ.smulOfContDiffOn hW hχW (hg₁.sub hg₂) =
      χ.smulOfContDiffOn hW hχW hg₁ - χ.smulOfContDiffOn hW hχW hg₂ := by ext x; simp [smul_sub]

@[simp]
theorem smulOfContDiffOn_smul (χ : 𝓓^{n}(Ω, ℝ)) {W : Set E} (hW : IsOpen W)
    (hχW : tsupport (χ : E → ℝ) ⊆ W) (c : ℝ) {g : E → F} (hg : ContDiffOn ℝ n g W) :
    χ.smulOfContDiffOn hW hχW (hg.const_smul c : ContDiffOn ℝ n (c • g) W) =
      c • χ.smulOfContDiffOn hW hχW hg := by
  ext x; rw [smulOfContDiffOn_apply, smul_apply, smulOfContDiffOn_apply, smul_comm]

/-- **A test function times a function `C^n` on `Ω` is a test function.** If `g` is `C^n` on
`Ω`, with no condition off `Ω`, and `φ ∈ 𝓓^{n}(Ω, F)`, then `x ↦ g x • φ x` is again a `C^n` test
function on `Ω`: it is `C^n` on `Ω`, which contains the support of `φ`. The multiplier may take
values in any normed ring `R` that is a real normed space and acts continuously on `F`, such as
`ℂ` acting on a complex test function. No compatibility between the real structures and the
action, and no bound on its norm, is assumed. -/
theorem exists_coe_eq_smul_of_contDiffOn {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    [Module R F] [ContinuousSMul R F] {g : E → R}
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) : ∃ ψ : 𝓓^{n}(Ω, F), ⇑ψ = fun x => g x • φ x :=
  ⟨⟨fun x => g x • φ x, by
      simpa only [lsmulReal_apply] using (lsmulReal R F).contDiff_of_tsupport_subset_right hg
        φ.contDiff.contDiffOn Ω.isOpen φ.tsupport_subset, φ.hasCompactSupport.smul_left,
    (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩, rfl⟩

/-- A test function with values `g x • φ x` is supported both in the support of `g` and in the
support of `φ`. This bounds the support of every multiple of a test function, whatever operator
produces it. -/
theorem tsupport_subset_inter_of_apply_eq_smul {R : Type*} [Zero R] [SMulWithZero R F]
    {Ω' : Opens E} {m : ℕ∞} {g : E → R}
    {φ : 𝓓^{m}(Ω', F)} {ψ : 𝓓^{n}(Ω, F)} (h : ∀ x, ψ x = g x • φ x) :
    tsupport ψ ⊆ tsupport g ∩ tsupport φ := by
  rw [funext h]
  exact Set.subset_inter (tsupport_smul_subset_left g φ) (tsupport_smul_subset_right g φ)

/-- **A test function vanishes somewhere in a noncompact domain.** If `Ω` is not compact, then the
part `Ω ∖ tsupport φ` of `Ω` outside the support of a test function `φ` on `Ω` is nonempty, since
otherwise `Ω` would be the compact support of `φ`. -/
theorem sdiff_tsupport_nonempty_of_not_isCompact (φ : 𝓓^{n}(Ω, F))
    (hΩ : ¬IsCompact (Ω : Set E)) : ((Ω : Set E) \ tsupport φ).Nonempty :=
  Set.sdiff_nonempty.2 fun h ↦
    hΩ (Set.Subset.antisymm h φ.tsupport_subset ▸ φ.hasCompactSupport.isCompact)

/-- On an infinite-dimensional space every test function is zero: a nonzero continuous function
with compact support forces finite dimension (Riesz,
`HasCompactSupport.eq_zero_or_finiteDimensional`). -/
theorem eq_zero_of_not_finiteDimensional (φ : 𝓓^{n}(Ω, F)) (hE : ¬FiniteDimensional ℝ E) :
    φ = 0 :=
  DFunLike.coe_injective <|
    (φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hE

/-- Postcomposing a test function with `L₁` and then with `L₂` is postcomposing it with
`L₂ ∘L L₁`. Unlike `SchwartzMap.postcompCLM_postcompCLM`, this is not a simp lemma: it would merge
the factors of the basis expansion in `sum_postcompCLM_toSpanSingleton_coord` into composites such
as `toSpanSingleton ℝ (b i) ∘L b.coord i`, which simp cannot evaluate further. -/
theorem postcompCLM_postcompCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H] (L₁ : F →L[𝕜] G) (L₂ : G →L[𝕜] H)
    (φ : 𝓓^{n}(Ω, F)) :
    postcompCLM L₂ (postcompCLM L₁ φ) = postcompCLM (L₂ ∘L L₁) φ :=
  rfl

/-- Conjugating a complex test function twice gives it back. -/
@[simp]
theorem postcompCLM_conj_postcompCLM_conj (φ : 𝓓^{n}(Ω, ℂ)) :
    postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
      (postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap φ) = φ := by
  ext y
  simp

/-- An `F`-valued test function `φ` is the sum of its components `bᵢ* ∘ φ` in a finite basis `b`
of `F` over a complete normed field `𝕜` that is a normed `ℝ`-algebra acting compatibly on `F`, each
multiplied by the corresponding basis vector `bᵢ`. The basis makes `F` finite-dimensional, so the
coordinate functionals `bᵢ*` are continuous. -/
theorem sum_postcompCLM_toSpanSingleton_coord {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 F) (φ : 𝓓^{n}(Ω, F)) :
    letI : FiniteDimensional 𝕜 F := b.finiteDimensional_of_finite
    ∑ i, postcompCLM (toSpanSingleton 𝕜 (b i))
      (postcompCLM (b.coord i).toContinuousLinearMap φ) = φ := by
  ext x
  simp only [sum_apply, postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  exact b.sum_repr (φ x)

/-- A continuous `𝕜`-linear functional `f` on `F` sends the test function `ψ • v` to `f v • ψ`. -/
@[simp]
theorem postcompCLM_postcompCLM_toSpanSingleton {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (f : F →L[𝕜] 𝕜)
    (ψ : 𝓓^{n}(Ω, 𝕜)) (v : F) :
    postcompCLM f (postcompCLM (toSpanSingleton 𝕜 v) ψ) = f v • ψ := by
  ext x
  rw [postcompCLM_postcompCLM, postcompCLM_apply]
  simp [mul_comm]

/-- The composite `ψ ∘ f` of a test function on `Ω` with a proper map `f : D → E` that is `C^n` on
`f ⁻¹' Ω`, as a test function on any open set `Ω'` containing `f ⁻¹' Ω`. Off `f ⁻¹' Ω` the
composite vanishes near every point, so `f` need not be differentiable there; it is still
continuous everywhere, since it is proper. -/
noncomputable def compOfIsProperMap {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') : 𝓓^{n}(Ω', F) :=
  have hs := tsupport_comp_subset_preimage (ψ : E → F) hfp.continuous
  ⟨ψ ∘ f, (ψ.contDiff.comp_contDiffOn hf).contDiff_of_tsupport_subset
      (Ω.isOpen.preimage hfp.continuous) (hs.trans (Set.preimage_mono ψ.tsupport_subset)),
    (hfp.isCompact_preimage ψ.hasCompactSupport.isCompact).of_isClosed_subset isClosed_closure hs,
    hs.trans ((Set.preimage_mono ψ.tsupport_subset).trans hΩ)⟩

/-- The composite of a test function `ψ` with a proper map `f` is the function `ψ ∘ f`. -/
@[simp]
theorem compOfIsProperMap_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    ⇑(ψ.compOfIsProperMap hf hfp hΩ) = ψ ∘ f :=
  (rfl)

/-- The support of the composite of `ψ` with a proper map `f` lies in the preimage of the support
of `ψ`. -/
theorem tsupport_compOfIsProperMap_subset {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    tsupport (ψ.compOfIsProperMap hf hfp hΩ) ⊆ f ⁻¹' tsupport ψ := by
  rw [compOfIsProperMap_apply]
  exact tsupport_comp_subset_preimage (ψ : E → F) hfp.continuous

/-- The composite with the identity is the test function itself. -/
@[simp]
theorem compOfIsProperMap_id (ψ : 𝓓^{n}(Ω, F)) :
    ψ.compOfIsProperMap contDiffOn_id isProperMap_id subset_rfl = ψ :=
  DFunLike.coe_injective (ψ.compOfIsProperMap_apply contDiffOn_id isProperMap_id subset_rfl)

/-- Composing with `f` and then with `g` is composing with `f ∘ g`. -/
theorem compOfIsProperMap_compOfIsProperMap {D D' : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D'] {Ω' : Opens D} {Ω'' : Opens D'}
    (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') {g : D' → D} (hg : ContDiffOn ℝ n g (g ⁻¹' Ω'))
    (hgp : IsProperMap g) (hΩ' : g ⁻¹' Ω' ⊆ Ω'') :
    (ψ.compOfIsProperMap hf hfp hΩ).compOfIsProperMap hg hgp hΩ' =
      ψ.compOfIsProperMap (hf.comp (hg.mono (Set.preimage_mono hΩ)) fun _ hx => hx)
        (hfp.comp hgp) ((Set.preimage_mono hΩ).trans hΩ') :=
  TestFunction.ext fun x => by simp only [compOfIsProperMap_apply, Function.comp_apply]

/-- The composite of the zero test function with a proper map is zero. -/
@[simp]
theorem compOfIsProperMap_zero {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    (0 : 𝓓^{n}(Ω, F)).compOfIsProperMap hf hfp hΩ = 0 := by
  ext x
  simp

/-- The composite with a proper map is additive. -/
@[simp]
theorem compOfIsProperMap_add {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} (ψ ψ' : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    (ψ + ψ').compOfIsProperMap hf hfp hΩ =
      ψ.compOfIsProperMap hf hfp hΩ + ψ'.compOfIsProperMap hf hfp hΩ := by
  ext x
  simp

/-- The composite with a proper map commutes with scalar multiplication. -/
@[simp]
theorem compOfIsProperMap_smul {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (ψ : 𝓓^{n}(Ω, F)) {f : D → E}
    (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    (c • ψ).compOfIsProperMap hf hfp hΩ = c • ψ.compOfIsProperMap hf hfp hΩ := by
  ext x
  simp

/-- The pullback `ψ ∘ f` of a test function on `Ω` along a closed embedding `f : D → E` that is
`C^n` on `f ⁻¹' Ω`, as a test function on the open set `f ⁻¹' Ω`: the composite
`TestFunction.compOfIsProperMap` with the proper map `f`. -/
noncomputable def compOfIsClosedEmbedding {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) :
    𝓓^{n}(Opens.comap ⟨f, hfe.continuous⟩ Ω, F) :=
  ψ.compOfIsProperMap hf hfe.isProperMap fun _ hx => hx

/-- The pullback of a test function `ψ` along a closed embedding `f` is the function `ψ ∘ f`. -/
@[simp]
theorem compOfIsClosedEmbedding_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) :
    ⇑(ψ.compOfIsClosedEmbedding hf hfe) = ψ ∘ f :=
  ψ.compOfIsProperMap_apply hf hfe.isProperMap _

/-- The support of the pullback of `ψ` along `f` lies in the preimage of the support of `ψ`. -/
theorem tsupport_compOfIsClosedEmbedding_subset {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfe : IsClosedEmbedding f) :
    tsupport (ψ.compOfIsClosedEmbedding hf hfe) ⊆ f ⁻¹' tsupport ψ := by
  rw [compOfIsClosedEmbedding_apply,
    ← ψ.compOfIsProperMap_apply hf hfe.isProperMap (Ω' := ⊤) fun _ _ => trivial]
  exact ψ.tsupport_compOfIsProperMap_subset hf hfe.isProperMap _

/-- The pullback along the identity is the test function itself; the open sets agree
definitionally (`Opens.comap_id`). -/
@[simp]
theorem compOfIsClosedEmbedding_id (ψ : 𝓓^{n}(Ω, F)) :
    ψ.compOfIsClosedEmbedding contDiffOn_id IsClosedEmbedding.id = ψ :=
  ψ.compOfIsProperMap_id

/-- Pulling back along `f` and then along `g` is pulling back along `f ∘ g`; the open sets agree
definitionally (`Opens.comap_comp`). -/
theorem compOfIsClosedEmbedding_compOfIsClosedEmbedding {D D' : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D'] (ψ : 𝓓^{n}(Ω, F)) {f : D → E}
    (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) {g : D' → D}
    (hg : ContDiffOn ℝ n g (g ⁻¹' (f ⁻¹' Ω))) (hge : IsClosedEmbedding g) :
    (ψ.compOfIsClosedEmbedding hf hfe).compOfIsClosedEmbedding hg hge =
      ψ.compOfIsClosedEmbedding (hf.comp hg fun _ hx => hx) (hfe.comp hge) :=
  ψ.compOfIsProperMap_compOfIsProperMap hf hfe.isProperMap _ hg hge.isProperMap _

/-- The pullback of the zero test function is zero. -/
@[simp]
theorem compOfIsClosedEmbedding_zero {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) :
    (0 : 𝓓^{n}(Ω, F)).compOfIsClosedEmbedding hf hfe = 0 :=
  compOfIsProperMap_zero _ _ _

/-- The pullback along a closed embedding is additive. -/
@[simp]
theorem compOfIsClosedEmbedding_add {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (ψ ψ' : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) :
    (ψ + ψ').compOfIsClosedEmbedding hf hfe =
      ψ.compOfIsClosedEmbedding hf hfe + ψ'.compOfIsClosedEmbedding hf hfe :=
  compOfIsProperMap_add _ _ _ _ _

/-- The pullback along a closed embedding commutes with scalar multiplication. -/
@[simp]
theorem compOfIsClosedEmbedding_smul {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F] [ContinuousConstSMul R F]
    (c : R) (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfe : IsClosedEmbedding f) :
    (c • ψ).compOfIsClosedEmbedding hf hfe = c • ψ.compOfIsClosedEmbedding hf hfe :=
  compOfIsProperMap_smul _ _ _ _ _

/-- The restriction `t ↦ ψ (y + t • e)` of a test function on `Ω` to the line through `y` in a
nonzero direction `e`, as a test function on the open set of parameters of the line lying in
`Ω`: the pullback along the closed embedding `t ↦ y + t • e`. -/
noncomputable def lineTestFunction (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    𝓓^{n}(Opens.comap ⟨fun t : ℝ => y + t • e,
      (TauCeti.isClosedEmbedding_add_smul_left y he).continuous⟩ Ω, F) :=
  ψ.compOfIsClosedEmbedding (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    (TauCeti.isClosedEmbedding_add_smul_left y he)

/-- The restriction of a test function `ψ` to the line through `y` in direction `e` is the function
`t ↦ ψ (y + t • e)`. -/
@[simp]
theorem lineTestFunction_apply (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    ⇑(ψ.lineTestFunction y e he) = fun t => ψ (y + t • e) :=
  ψ.compOfIsClosedEmbedding_apply _ _

/-- The support of the restriction of `ψ` to a line lies in the parameters `t` with
`y + t • e ∈ tsupport ψ`. -/
theorem tsupport_lineTestFunction_subset (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    tsupport (ψ.lineTestFunction y e he) ⊆ (fun t : ℝ => y + t • e) ⁻¹' tsupport ψ := by
  rw [lineTestFunction_apply, ← Function.comp_def,
    ← ψ.compOfIsClosedEmbedding_apply (f := fun t : ℝ => y + t • e)
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
      (TauCeti.isClosedEmbedding_add_smul_left y he)]
  exact ψ.tsupport_compOfIsClosedEmbedding_subset _ _

/-- Restricting the zero test function to a line gives zero. -/
@[simp]
theorem lineTestFunction_zero (y e : E) (he : e ≠ 0) :
    (0 : 𝓓^{n}(Ω, F)).lineTestFunction y e he = 0 :=
  compOfIsClosedEmbedding_zero _ _

/-- Restriction to a line is additive. -/
@[simp]
theorem lineTestFunction_add (ψ ψ' : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    (ψ + ψ').lineTestFunction y e he = ψ.lineTestFunction y e he + ψ'.lineTestFunction y e he :=
  compOfIsClosedEmbedding_add _ _ _ _

/-- Restriction to a line commutes with scalar multiplication. -/
@[simp]
theorem lineTestFunction_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    (c • ψ).lineTestFunction y e he = c • ψ.lineTestFunction y e he :=
  compOfIsClosedEmbedding_smul _ _ _ _

end TestFunction

namespace OpenPartialHomeomorph

open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}
  {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M E)

/-- The image of the support of a test function on the target of `e` under the inverse of `e` is
compact. -/
theorem isCompact_symm_image_tsupport (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) :
    IsCompact (e.symm '' tsupport φ) :=
  φ.hasCompactSupport.isCompact.image_of_continuousOn (e.continuousOn_symm.mono φ.tsupport_subset)

/-- The image of the support of a test function on the target of `e` under the inverse of `e` lies
in the source of `e`. -/
theorem symm_image_tsupport_subset_source (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) :
    e.symm '' tsupport φ ⊆ e.source :=
  (e.mapsTo_symm.mono_left φ.tsupport_subset).image_subset

/-- A function on `M` supported in the image `e⁻¹(supp φ)` of the support of a test function `φ`
on the target of `e` has compact support inside the source of `e`. -/
theorem hasCompactSupport_and_tsupport_subset_source_of_subset {G : Type*} [Zero G] {g : M → G}
    (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) (hg : tsupport g ⊆ e.symm '' tsupport φ) :
    HasCompactSupport g ∧ tsupport g ⊆ e.source :=
  ⟨(e.isCompact_symm_image_tsupport φ).of_isClosed_subset (isClosed_tsupport g) hg,
    hg.trans (e.symm_image_tsupport_subset_source φ)⟩

/-- A function on `M` vanishing off the source of `e` and at the points `x` with `φ (e x) = 0` is
supported in the image of the support of `φ` under the inverse of `e`. -/
theorem tsupport_subset_symm_image_tsupport [T2Space M] {G : Type*} [Zero G] {g : M → G}
    (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) (hg : ∀ x ∈ e.source, φ (e x) = 0 → g x = 0)
    (hg0 : ∀ x ∉ e.source, g x = 0) : tsupport g ⊆ e.symm '' tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (e.isCompact_symm_image_tsupport φ).isClosed
  have hxs : x ∈ e.source := by_contra fun h ↦ hx (hg0 x h)
  exact ⟨e x, subset_tsupport _ fun h ↦ hx (hg x hxs h), e.left_inv hxs⟩

end OpenPartialHomeomorph
