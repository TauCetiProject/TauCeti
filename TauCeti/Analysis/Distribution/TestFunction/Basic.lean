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
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Instances.RealVectorSpace
import TauCeti.Topology.OpenPartialHomeomorph.Support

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
* `TestFunction.monoCLM_comp_monoCLM`: two successive inclusions `monoCLM` compose to the direct
  one.
* `TestFunction.congrCLE`: test functions on equal open sets, identified by `monoCLM` in both
  directions.
* `TestFunction.exists_monoCLM_eq_of_tsupport_subset`: a test function supported in a smaller
  open set is the extension by zero of a test function on that set.
* `TestFunction.exists_coe_eq_of_tsupport_subset`: a function `C^n` on `Ω` and supported in the
  support of a test function on `Ω` is a test function on `Ω`.
* `TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset`: the pairing `x ↦ A x (φ x)`
  of a test function on `Ω'` with an operator field `C^n` on `Ω'` is a test function on any open
  `Ω` containing `tsupport A ∩ Ω'`.
* `TestFunction.exists_coe_eq_bilin_of_contDiffOn`: the product `x ↦ B (φ x) (g x)` of a `C^n` test
  function on `Ω` with a function `C^n` on `Ω`, along a continuous bilinear map `B`, is a `C^n` test
  function on `Ω`.
* `TestFunction.exists_coe_eq_smul_of_contDiffOn`: the product of a `C^n` test function on `Ω`
  with a function `C^n` on `Ω` is a `C^n` test function on `Ω`.
* `TestFunction.tsupport_subset_inter_of_apply_eq_smul`: a test function with values `g x • φ x`
  is supported in the supports of `g` and of `φ`.
* `TestFunction.sdiff_tsupport_nonempty_of_not_isCompact`: on a noncompact domain `Ω`, a test
  function vanishes on the nonempty set `Ω ∖ tsupport φ`.
* `TestFunction.eq_zero_of_not_finiteDimensional`: on an infinite-dimensional space every test
  function is zero; equivalently, a test function that does not vanish at some point forces finite
  dimension (`TestFunction.finiteDimensional_of_apply_ne_zero`), and either `E` is
  finite-dimensional or the space of test functions is trivial
  (`TestFunction.finiteDimensional_or_subsingleton`).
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

/-- Scalar multiplication by a constant `c : R` is continuous on test functions whenever it is
continuous on `F` and commutes with real scalar multiplication. -/
instance {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] : ContinuousConstSMul R 𝓓^{n}(Ω, F) where
  continuous_const_smul c :=
    (postcompCLM (𝕜 := ℝ) (c • ContinuousLinearMap.id ℝ F)).continuous

/-- A test function is zero as a bounded continuous function exactly when it is zero. -/
@[simp]
theorem toBoundedContinuousFunction_eq_zero (φ : 𝓓^{n}(Ω, F)) :
    φ.toBoundedContinuousFunction = 0 ↔ φ = 0 := by
  simpa only [map_zero, toBoundedContinuousFunctionCLM_apply] using
    ((toBoundedContinuousFunctionCLM_injective ℝ).eq_iff (a := φ) (b := 0))

/-- Repackaging a test function with support in `K` and including it back recovers the original
function. -/
@[simp]
theorem ofSupportedInCLM_of_support_subset (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {K : Compacts E} (hK : (K : Set E) ⊆ Ω)
    (φ : 𝓓^{n}(Ω, F)) (hφ : Function.support φ ⊆ (K : Set E)) :
    ofSupportedInCLM 𝕜 hK (ContDiffMapSupportedIn.of_support_subset φ.contDiff hφ) = φ := by
  ext x
  simp [ContDiffMapSupportedIn.coe_of_support_subset]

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

/-- For `n₃ ≤ n₂ ≤ n₁` and `Ω₁ ≤ Ω₂ ≤ Ω₃`, the inclusion `monoCLM` of test functions of class
`C^{n₁}` on `Ω₁` into those of class `C^{n₂}` on `Ω₂`, followed by the inclusion into those of class
`C^{n₃}` on `Ω₃`, is the direct inclusion. -/
theorem monoCLM_comp_monoCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {n₁ n₂ n₃ : ℕ∞} {Ω₁ Ω₂ Ω₃ : Opens E} (hn₁₂ : n₂ ≤ n₁)
    (hn₂₃ : n₃ ≤ n₂) (hΩ₁₂ : Ω₁ ≤ Ω₂) (hΩ₂₃ : Ω₂ ≤ Ω₃) :
    (monoCLM 𝕜 : 𝓓^{n₂}(Ω₂, F) →L[𝕜] 𝓓^{n₃}(Ω₃, F)) ∘L
      (monoCLM 𝕜 : 𝓓^{n₁}(Ω₁, F) →L[𝕜] 𝓓^{n₂}(Ω₂, F)) = monoCLM 𝕜 :=
  ContinuousLinearMap.ext fun φ ↦ DFunLike.coe_injective <| by
    rw [ContinuousLinearMap.comp_apply, coe_monoCLM_of_le hn₂₃ hΩ₂₃, coe_monoCLM_of_le hn₁₂ hΩ₁₂,
      coe_monoCLM_of_le (hn₂₃.trans hn₁₂) (hΩ₁₂.trans hΩ₂₃)]

/-- Test functions on equal open sets are the same: for `Ω₁ = Ω₂`, the inclusions `monoCLM` in
both directions form an isomorphism of topological vector spaces over any nontrivially normed
field `𝕜` over `ℝ` acting compatibly on `F`. It transports test functions along an equality of
open sets that holds only up to a proof, such as the target of a chart. -/
noncomputable def congrCLE (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {Ω₁ Ω₂ : Opens E} (h : Ω₁ = Ω₂) :
    𝓓^{n}(Ω₁, F) ≃L[𝕜] 𝓓^{n}(Ω₂, F) :=
  .ofContinuousLinearMap (monoCLM 𝕜) (monoCLM 𝕜)
    (ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun x ↦ by simp [h])
    (ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun x ↦ by simp [h])

/-- Transporting a test function along an equality of open sets keeps the function. -/
@[simp]
theorem coe_congrCLE {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {Ω₁ Ω₂ : Opens E} (h : Ω₁ = Ω₂) (φ : 𝓓^{n}(Ω₁, F)) :
    ⇑(congrCLE 𝕜 h φ) = φ :=
  coe_monoCLM_of_le le_rfl h.le φ

/-- The inverse of the transport along `Ω₁ = Ω₂` is the transport along `Ω₂ = Ω₁`. -/
@[simp]
theorem congrCLE_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {Ω₁ Ω₂ : Opens E} (h : Ω₁ = Ω₂) :
    (congrCLE 𝕜 h : 𝓓^{n}(Ω₁, F) ≃L[𝕜] 𝓓^{n}(Ω₂, F)).symm = congrCLE 𝕜 h.symm :=
  (rfl)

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

/-- **Pairing a test function with a `C^n` operator field from a smaller open set.** If
`A : E → F →L[𝕜] G` is `C^n` on `Ω'` with `tsupport A ∩ Ω' ⊆ Ω` and `φ` is a `C^n` test function on
`Ω'`, then `x ↦ A x (φ x)` is a `C^n` test function on `Ω`, whether or not `Ω' ≤ Ω`. This covers a
scalar multiple `f φ` (take `A x = f x • id`) and the pairing `Df φ` with a derivative. -/
theorem exists_coe_eq_clm_apply_of_tsupport_inter_subset {𝕜 G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] {Ω' : Opens E} {A : E → F →L[𝕜] G}
    (hA : ContDiffOn ℝ n A Ω') (h : tsupport A ∩ Ω' ⊆ Ω) (φ : 𝓓^{n}(Ω', F)) :
    ∃ ψ : 𝓓^{n}(Ω, G), ⇑ψ = fun x => A x (φ x) := by
  have hsupp : Function.support (fun x => A x (φ x)) ⊆ Function.support A ∩ Function.support φ :=
    fun x hx => ⟨fun h0 => hx (by simp [h0]), fun h0 => hx (by simp [h0])⟩
  have hcd : ContDiff ℝ n (fun x => A x (φ x)) :=
    ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] G)).bilinearRestrictScalars ℝ
      ℝ).contDiff_of_tsupport_subset_right hA φ.contDiff.contDiffOn Ω'.isOpen φ.tsupport_subset
  exact ⟨⟨fun x => A x (φ x), hcd,
    φ.hasCompactSupport.mono fun x hx => (hsupp hx).2,
    (closure_mono hsupp |>.trans (closure_inter_subset_inter_closure _ _)).trans
      ((Set.inter_subset_inter_right _ φ.tsupport_subset).trans h)⟩, rfl⟩

/-- **A bilinear product of a test function with a function `C^n` on `Ω` is a test function.** If
`g` is `C^n` on `Ω`, with no condition off `Ω`, and `φ ∈ 𝓓^{n}(Ω, F)`, then `x ↦ B (φ x) (g x)` is
a `C^n` test function on `Ω`, for every continuous bilinear map `B`. -/
theorem exists_coe_eq_bilin_of_contDiffOn {𝕜 F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedSpace 𝕜 F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace 𝕜 F₃]
    (B : F →L[𝕜] F₂ →L[𝕜] F₃) {g : E → F₂} (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) :
    ∃ ψ : 𝓓^{n}(Ω, F₃), ⇑ψ = fun x ↦ B (φ x) (g x) := by
  simpa using exists_coe_eq_clm_apply_of_tsupport_inter_subset (𝕜 := ℝ)
    (hg.continuousLinearMap_comp (B.bilinearRestrictScalars ℝ ℝ).flip) Set.inter_subset_right φ

/-- **A test function times a function `C^n` on `Ω` is a test function.** If `g` is `C^n` on
`Ω`, with no condition off `Ω`, and `φ ∈ 𝓓^{n}(Ω, F)`, then `x ↦ g x • φ x` is again a `C^n` test
function on `Ω`: it is `C^n` on `Ω`, which contains the support of `φ`. The multiplier may take
values in any normed ring `R` that is a real normed space and acts continuously on `F`, such as
`ℂ` acting on a complex test function. No compatibility between the real structures and the
action, and no bound on its norm, is assumed. -/
theorem exists_coe_eq_smul_of_contDiffOn {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    [Module R F] [ContinuousSMul R F] {g : E → R}
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) : ∃ ψ : 𝓓^{n}(Ω, F), ⇑ψ = fun x => g x • φ x := by
  simpa using exists_coe_eq_bilin_of_contDiffOn (lsmulReal R F).flip hg φ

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

/-- A test function that does not vanish at some point forces finite dimension; for instance, a
test function equal to one near a point. -/
theorem finiteDimensional_of_apply_ne_zero {φ : 𝓓^{n}(Ω, F)} {x : E} (hx : φ x ≠ 0) :
    FiniteDimensional ℝ E := by
  by_contra hE
  exact hx (by simp [eq_zero_of_not_finiteDimensional φ hE])

/-- Either `E` is finite-dimensional, or there is only the zero test function. -/
theorem finiteDimensional_or_subsingleton (Ω : Opens E) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ∞) : FiniteDimensional ℝ E ∨ Subsingleton 𝓓^{n}(Ω, F) := by
  by_cases hE : FiniteDimensional ℝ E
  · exact .inl hE
  · exact .inr ⟨fun φ ψ ↦
      (eq_zero_of_not_finiteDimensional φ hE).trans (eq_zero_of_not_finiteDimensional ψ hE).symm⟩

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
    ψ.hasCompactSupport.comp_isProperMap hfp,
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
  e.isCompact_symm_image_tsupport_of_hasCompactSupport φ.hasCompactSupport φ.tsupport_subset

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
