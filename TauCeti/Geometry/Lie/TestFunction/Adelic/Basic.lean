/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
public import TauCeti.Topology.LocallyConstant.CompactSupport.ScalarRight
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Topology.Algebra.Group.CompactOpens
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.Support.Prod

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
(`TauCeti.AdelicTestFunction.mem_range_toFunction_iff`). Both statements are obtained from the
equivalence `LocallyConstant.compactlySupported.scalarRight` of the tensor product with the locally
constant functions with compact support from `Gf` to `C_c^∞(G)`.

## Main definitions

* `TauCeti.AdelicTestFunction I G Gf`: the tensor product `C_c^∞(G) ⊗ C_c^∞(Gf)`.
* `TauCeti.AdelicTestFunction.toFunction`: the realization as functions on `G × Gf`.
* `TauCeti.AdelicTestFunction.toCompactlySupportedContinuousMap`: the same function, as a continuous
  function with compact support.
* `TauCeti.AdelicTestFunction.finiteSlice I Gf g`: the slice `F ↦ F (g, ·)`.
* `TauCeti.AdelicTestFunction.archimedeanSlice I G h`: the slice `F ↦ F (·, h)`.

## Main results

* `TauCeti.AdelicTestFunction.toFunction_tmul`: `(a ⊗ f) (g, h) = a g * f h`.
* `TauCeti.AdelicTestFunction.toFunction_injective`, `TauCeti.AdelicTestFunction.ext`.
* `TauCeti.AdelicTestFunction.continuous_toFunction`,
  `TauCeti.AdelicTestFunction.hasCompactSupport_toFunction`: adelic test functions are continuous
  with compact support on `G × Gf`.
* `TauCeti.AdelicTestFunction.exists_openSubgroup_forall_toFunction_eq`: a common two-sided open
  level, for every topological group `Gf`.
* `TauCeti.AdelicTestFunction.exists_isCompact_openSubgroup_forall_toFunction_eq`: a common
  two-sided compact open level, for `Gf` weakly locally compact and nonarchimedean.
* `TauCeti.AdelicTestFunction.exists_toFunction_eq_ofReal_support_subset`: nonnegative adelic test
  functions of arbitrarily small support around a given point.
* `TauCeti.AdelicTestFunction.mem_range_toFunction_iff`: the characterization of the functions
  that are adelic test functions.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §§2.3–2.5.
-/

public section

noncomputable section

open Function LocallyConstant Set
open scoped ContDiff Manifold Pointwise TensorProduct Topology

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
  compactlySupported.evalₗ ℂ (LieTestFunction I G) h ∘ₗ
    compactlySupported.scalarRightHom ℂ ℂ (LieTestFunction I G) Gf

/-- The function on `G × Gf` underlying an adelic test function. -/
def toFunction : AdelicTestFunction I G Gf →ₗ[ℂ] G × Gf → ℂ :=
  LinearMap.pi fun p ↦ compactlySupported.evalₗ ℂ ℂ p.2 ∘ₗ finiteSlice I Gf p.1

variable {I G Gf}

@[simp]
theorem finiteSlice_tmul (g : G) (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    finiteSlice I Gf g (a ⊗ₜ[ℂ] f) = a g • f := by
  simp [finiteSlice]

/-- The archimedean slice of a pure tensor. This is not a `simp` lemma: `archimedeanSlice_apply`
rewrites the values of a slice to those of `toFunction`. -/
theorem archimedeanSlice_tmul (h : Gf) (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    archimedeanSlice I G h (a ⊗ₜ[ℂ] f) = (f : LocallyConstant Gf ℂ) h • a := by
  simp [archimedeanSlice]

/-- The archimedean slices are the values of the function `Gf → C_c^∞(G)` corresponding to an adelic
test function under `LocallyConstant.compactlySupported.scalarRight`. -/
theorem scalarRightHom_apply (F : AdelicTestFunction I G Gf) (h : Gf) :
    (compactlySupported.scalarRightHom ℂ ℂ (LieTestFunction I G) Gf F :
      LocallyConstant Gf (LieTestFunction I G)) h = archimedeanSlice I G h F := by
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
  | tmul a f => simp [archimedeanSlice_tmul, mul_comm]
  | add F F' h₁ h₂ => simp [h₁, h₂]

/-- An adelic test function is determined by its underlying function on `G × Gf`. -/
theorem toFunction_injective [T2Space Gf] : Injective (toFunction I G Gf) := by
  intro F F' h
  refine (compactlySupported.scalarRightHom_bijective ℂ ℂ (LieTestFunction I G) Gf).1
    (compactlySupported.ext fun y ↦ LieTestFunction.ext fun g ↦ ?_)
  simp only [scalarRightHom_apply, archimedeanSlice_apply, h]

/-- Two adelic test functions with the same values on `G × Gf` are equal. -/
@[ext]
theorem ext [T2Space Gf] {F F' : AdelicTestFunction I G Gf}
    (h : ∀ p, toFunction I G Gf F p = toFunction I G Gf F' p) : F = F' :=
  toFunction_injective (funext h)

/-- An adelic test function is determined by its slices `F (g, ·)`. -/
theorem ext_finiteSlice [T2Space Gf] {F F' : AdelicTestFunction I G Gf}
    (h : ∀ g, finiteSlice I Gf g F = finiteSlice I Gf g F') : F = F' :=
  ext fun p ↦ by rw [← finiteSlice_apply, h, finiteSlice_apply]

/-! ### Smoothness, support and level -/

/-- An adelic test function is smooth in the archimedean variable. -/
theorem contMDiff_toFunction (F : AdelicTestFunction I G Gf) (h : Gf) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ toFunction I G Gf F (g, h) := by
  simpa only [← archimedeanSlice_apply] using (archimedeanSlice I G h F).contMDiff

/-- An adelic test function is continuous on `G × Gf`. -/
@[fun_prop]
theorem continuous_toFunction (F : AdelicTestFunction I G Gf) :
    Continuous (toFunction I G Gf F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    exact ((a.continuous.comp continuous_fst).mul
      ((f : LocallyConstant Gf ℂ).continuous.comp continuous_snd)).congr
        fun p ↦ (toFunction_tmul a f p).symm
  | add F F' h₁ h₂ =>
    rw [map_add]
    exact h₁.add h₂

/-- An adelic test function has compact support on `G × Gf`. -/
theorem hasCompactSupport_toFunction (F : AdelicTestFunction I G Gf) :
    HasCompactSupport (toFunction I G Gf F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    simpa only [funext (toFunction_tmul a f)] using
      hasCompactSupport_fst_mul_snd a.hasCompactSupport (mem_compactlySupported.1 f.property)
  | add F F' h₁ h₂ =>
    rw [map_add]
    exact h₁.add h₂

section CompactlySupportedContinuousMap

open scoped CompactlySupported

variable (I G Gf) in
/-- An adelic test function as a continuous function with compact support on `G × Gf`, as a
complex-linear map. -/
def toCompactlySupportedContinuousMap : AdelicTestFunction I G Gf →ₗ[ℂ] C_c(G × Gf, ℂ) where
  toFun F := ⟨⟨toFunction I G Gf F, continuous_toFunction F⟩, hasCompactSupport_toFunction F⟩
  map_add' F F' := CompactlySupportedContinuousMap.ext fun p ↦
    congrFun (map_add (toFunction I G Gf) F F') p
  map_smul' c F := CompactlySupportedContinuousMap.ext fun p ↦
    congrFun (map_smul (toFunction I G Gf) c F) p

@[simp]
theorem coe_toCompactlySupportedContinuousMap (F : AdelicTestFunction I G Gf) :
    ⇑(toCompactlySupportedContinuousMap I G Gf F) = toFunction I G Gf F :=
  (rfl)

/-- An adelic test function is determined by the compactly supported continuous function it
defines. -/
theorem toCompactlySupportedContinuousMap_injective [T2Space Gf] :
    Injective (toCompactlySupportedContinuousMap I G Gf) :=
  fun _ _ h ↦ ext fun p ↦ by simpa using congr($h p)

end CompactlySupportedContinuousMap

section Level

variable [Group Gf]

/-- **Common level.** An adelic test function is invariant under left and right translation of the
finite variable by some open subgroup of `Gf`. -/
theorem exists_openSubgroup_forall_toFunction_eq [IsTopologicalGroup Gf]
    (F : AdelicTestFunction I G Gf) :
    ∃ J : OpenSubgroup Gf, ∀ u ∈ J, ∀ g h,
      toFunction I G Gf F (g, u * h) = toFunction I G Gf F (g, h) ∧
        toFunction I G Gf F (g, h * u) = toFunction I G Gf F (g, h) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    obtain ⟨J, h⟩ := exists_openSubgroup_forall_mul_eq (mem_compactlySupported.1 f.property)
    exact ⟨J, fun u hu g x ↦ by simp [(h u hu x).1, (h u hu x).2]⟩
  | add F F' h₁ h₂ =>
    obtain ⟨J, h⟩ := h₁
    obtain ⟨J', h'⟩ := h₂
    refine ⟨J ⊓ J', fun u hu g x ↦ ?_⟩
    have hu' := OpenSubgroup.mem_inf.1 hu
    simp [(h u hu'.1 g x).1, (h u hu'.1 g x).2, (h' u hu'.2 g x).1, (h' u hu'.2 g x).2]

/-- **Common compact level.** On a weakly locally compact nonarchimedean group `Gf`, the open
subgroup in `exists_openSubgroup_forall_toFunction_eq` can be taken compact. -/
theorem exists_isCompact_openSubgroup_forall_toFunction_eq [NonarchimedeanGroup Gf]
    [WeaklyLocallyCompactSpace Gf] (F : AdelicTestFunction I G Gf) :
    ∃ J : OpenSubgroup Gf, IsCompact (J : Set Gf) ∧ ∀ u ∈ J, ∀ g h,
      toFunction I G Gf F (g, u * h) = toFunction I G Gf F (g, h) ∧
        toFunction I G Gf F (g, h * u) = toFunction I G Gf F (g, h) := by
  obtain ⟨J', h⟩ := exists_openSubgroup_forall_toFunction_eq F
  obtain ⟨J, hJ, hJJ'⟩ := NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup J'
  exact ⟨J, hJ, fun u hu ↦ h u (hJJ' hu)⟩

variable [IsTopologicalGroup Gf] [T2Space Gf]

/-- A function on `G × Gf` with compact support that is smooth in the archimedean variable and
right invariant in the finite variable under an open subgroup is an adelic test function. -/
theorem exists_toFunction_eq {Φ : G × Gf → ℂ} (hc : HasCompactSupport Φ)
    (hs : ∀ h, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ Φ (g, h)) {J : OpenSubgroup Gf}
    (hJ : ∀ u ∈ J, ∀ g h, Φ (g, h * u) = Φ (g, h)) :
    ∃ F : AdelicTestFunction I G Gf, toFunction I G Gf F = Φ := by
  -- `h ↦ Φ (·, h)` is a locally constant function with compact support from `Gf` to `C_c^∞(G)`.
  let φ (h : Gf) : LieTestFunction I G := ⟨fun g ↦ Φ (g, h), hs h, hc.comp_prodMk_left h⟩
  have hφ (h : Gf) (g : G) : φ h g = Φ (g, h) := rfl
  have hlc : IsLocallyConstant φ := isLocallyConstant_of_isOpen_rightTranslationStabilizer <|
    Subgroup.isOpen_mono (fun u hu ↦ mem_rightTranslationStabilizer.2 fun h ↦
      LieTestFunction.ext fun g ↦ hJ u hu g h) J.isOpen
  have hcs : HasCompactSupport φ := hlc.hasCompactSupport_of_support_subset
    (hc.isCompact.image continuous_snd) fun h hh ↦ by
      by_contra hmem
      refine hh (LieTestFunction.ext fun g ↦ (hφ h g).trans ?_)
      exact image_eq_zero_of_notMem_tsupport fun hg ↦ hmem ⟨(g, h), hg, rfl⟩
  obtain ⟨F, hF⟩ := (compactlySupported.scalarRightHom_bijective ℂ ℂ (LieTestFunction I G) Gf).2
    ⟨⟨φ, hlc⟩, mem_compactlySupported.2 hcs⟩
  refine ⟨F, funext fun ⟨g, h⟩ ↦ ?_⟩
  rw [← archimedeanSlice_apply, ← scalarRightHom_apply, hF, LocallyConstant.coe_mk, hφ]

omit [IsTopologicalGroup Gf] in
/-- **Nonnegative test functions of small support.** Every neighbourhood of a point `x` of `G × Gf`,
for a weakly locally compact nonarchimedean group `Gf`, contains the support of an adelic test
function with values in `[0, ∞)` that does not vanish at `x`. -/
theorem exists_toFunction_eq_ofReal_support_subset [FiniteDimensional ℝ E] [T2Space G]
    [IsManifold I ∞ G] [NonarchimedeanGroup Gf] [WeaklyLocallyCompactSpace Gf] {x : G × Gf}
    {U : Set (G × Gf)} (hU : U ∈ 𝓝 x) :
    ∃ (F : AdelicTestFunction I G Gf) (f : G × Gf → ℝ), (∀ p, toFunction I G Gf F p = f p) ∧
      0 ≤ f ∧ f x ≠ 0 ∧ support f ⊆ U := by
  classical
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x.1).mem_iff.1 hV
  have hW' : (x.2 * ·) ⁻¹' W ∈ 𝓝 1 := (continuous_const_mul x.2).continuousAt (by simpa using hW)
  obtain ⟨J', hJ'⟩ := NonarchimedeanGroup.is_nonarchimedean _ hW'
  obtain ⟨J, hJ, hJJ'⟩ := NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup J'
  let K : TopologicalSpace.CompactOpens Gf := x.2 • J.toCompactOpens hJ
  have hK {h : Gf} : h ∈ K ↔ x.2⁻¹ * h ∈ J := by
    rw [TopologicalSpace.CompactOpens.mem_smul_iff_inv_smul_mem, OpenSubgroup.mem_toCompactOpens,
      smul_eq_mul]
  let a : LieTestFunction I G := ⟨fun g ↦ (b g : ℂ),
    Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  refine ⟨a ⊗ₜ[ℂ] ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported _ 1⟩,
    fun p ↦ b p.1 * Set.indicator (K : Set Gf) 1 p.2, fun p ↦ ?_,
    fun p ↦ mul_nonneg b.nonneg (Set.indicator_nonneg (by simp) _), ?_, fun p hp ↦ hVW ⟨?_, ?_⟩⟩
  · rw [toFunction_tmul, coe_compactOpenIndicator]
    have ha : a p.1 = b p.1 := congrFun LieTestFunction.coe_mk p.1
    by_cases hp : p.2 ∈ (K : Set Gf) <;> simp [ha, hp]
  · simp [hK]
  · exact hb (subset_tsupport _ (left_ne_zero_of_mul hp))
  · simpa using hJ' (SetLike.coe_subset_coe.2 hJJ'
      (hK.1 (mem_of_indicator_ne_zero (s := (K : Set Gf)) (right_ne_zero_of_mul hp))))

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
      (exists_openSubgroup_forall_toFunction_eq F).imp fun _ h u hu g x ↦ (h u hu g x).2⟩
  · rintro ⟨hc, hs, J, hJ⟩
    exact exists_toFunction_eq hc hs hJ

end Level

end AdelicTestFunction

end TauCeti
