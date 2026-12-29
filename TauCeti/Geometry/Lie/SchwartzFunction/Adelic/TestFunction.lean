/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Operations
public import TauCeti.Geometry.Lie.SchwartzFunction.TestFunction
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Involution
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Pure tensors and test functions as adelic Schwartz functions

Let `G` be a real Lie group with a height `H` and `Gf` a Hausdorff topological group. As a vector
space, the space of adelic Schwartz functions is the algebraic tensor product of the Schwartz
functions on `G` and the locally constant functions with compact support on `Gf`
(`TauCeti.AdelicSchwartzFunction.tensorEquiv`), with `a ⊗ f` corresponding to
`(g, h) ↦ a g * f h`. This is an isomorphism of vector spaces only; no topology on the tensor
product is considered here.

Hence every adelic test function `C_c^∞(G) ⊗ C_c^∞(Gf)` is an adelic Schwartz function
(`TauCeti.AdelicSchwartzFunction.ofTestFunction`). The adelic Schwartz functions obtained in this
way are those with compact support on `G × Gf`. If `G` is compact, they are all adelic Schwartz
functions (`TauCeti.AdelicSchwartzFunction.testFunctionEquiv`).

## Main definitions

* `TauCeti.AdelicSchwartzFunction.compactlySupportedEquiv`: the adelic Schwartz functions as the
  locally constant functions with compact support from `Gf` to the Schwartz functions on `G`.
* `TauCeti.AdelicSchwartzFunction.tensorEquiv`: the linear equivalence with the tensor product.
* `TauCeti.AdelicSchwartzFunction.ofTestFunction`: the inclusion of the adelic test functions.
* `TauCeti.AdelicSchwartzFunction.testFunctionEquiv`: on a compact group `G` the inclusion is a
  linear equivalence.

## Main results

* `TauCeti.AdelicSchwartzFunction.mem_range_ofTestFunction_iff`: the adelic test functions are the
  adelic Schwartz functions with compact support.
* `TauCeti.AdelicSchwartzFunction.eq_zero_of_coe_eq_const`: if the height is unbounded, the only
  constant adelic Schwartz function is zero.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

noncomputable section

open Function LocallyConstant Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G} {Gf : Type*} [Group Gf] [TopologicalSpace Gf]

/-! ### Constants -/

/-- **Constants are not adelic Schwartz functions** relative to an unbounded height, except zero. -/
theorem eq_zero_of_coe_eq_const (hH : ¬ BddAbove (range H)) {Φ : AdelicSchwartzFunction I H Gf}
    {c : ℂ} (hΦ : ∀ p, Φ p = c) : c = 0 := by
  refine (LieSchwartzFunction.const_mem_schwartzSubmodule_iff (I := I) hH c).1 ?_
  have h : LieSchwartzFunction.toContMDiffMap I H (slice I H 1 Φ) = ContMDiffMap.const c :=
    ContMDiffMap.ext fun g ↦ by simp [hΦ]
  exact h ▸ LieSchwartzFunction.toContMDiffMap_mem (slice I H 1 Φ)

/-! ### Locally constant functions and tensor products -/

variable [IsTopologicalGroup Gf]

variable (I H Gf) in
/-- **The adelic Schwartz functions are the locally constant functions with compact support** from
`Gf` to the Schwartz functions on `G`, as a vector space. -/
def compactlySupportedEquiv :
    AdelicSchwartzFunction I H Gf ≃ₗ[ℂ] compactlySupported ℂ Gf (LieSchwartzFunction I H) where
  toFun Φ :=
    have h :=
      mem_adelicSchwartzSubmodule_iff_isLocallyConstant_and_hasCompactSupport.1 (slices_mem Φ)
    ⟨⟨slices I H Gf Φ, h.1⟩, mem_compactlySupported.2 h.2⟩
  invFun f := ofSlices f.val <|
    mem_adelicSchwartzSubmodule_iff_isLocallyConstant_and_hasCompactSupport.2
      ⟨f.val.isLocallyConstant, mem_compactlySupported.1 f.property⟩
  map_add' Φ Ψ := compactlySupported.ext fun h ↦ congrFun (map_add (slices I H Gf) Φ Ψ) h
  map_smul' c Φ := compactlySupported.ext fun h ↦ congrFun (map_smul (slices I H Gf) c Φ) h
  left_inv Φ := ofSlices_slices Φ
  right_inv _ := compactlySupported.ext fun h ↦ congrFun (slices_ofSlices _ _) h

@[simp]
theorem compactlySupportedEquiv_apply (Φ : AdelicSchwartzFunction I H Gf) (h : Gf) :
    (compactlySupportedEquiv I H Gf Φ : LocallyConstant Gf (LieSchwartzFunction I H)) h =
      slice I H h Φ :=
  (slice_eq_slices h Φ).symm

@[simp]
theorem slice_compactlySupportedEquiv_symm
    (f : compactlySupported ℂ Gf (LieSchwartzFunction I H)) (h : Gf) :
    slice I H h ((compactlySupportedEquiv I H Gf).symm f) =
      (f : LocallyConstant Gf (LieSchwartzFunction I H)) h :=
  (slice_eq_slices h _).trans (congrFun (slices_ofSlices _ _) h)

@[simp]
theorem compactlySupportedEquiv_symm_apply
    (f : compactlySupported ℂ Gf (LieSchwartzFunction I H)) (p : G × Gf) :
    (compactlySupportedEquiv I H Gf).symm f p =
      (f : LocallyConstant Gf (LieSchwartzFunction I H)) p.2 p.1 := by
  rw [← slice_apply, slice_compactlySupportedEquiv_symm]

variable [T2Space Gf]

variable (I H Gf) in
/-- **The adelic Schwartz functions as an algebraic tensor product** of the Schwartz functions on
`G` and the locally constant functions with compact support on `Gf`; `a ⊗ f` corresponds to
`(g, h) ↦ a g * f h`. This is a linear equivalence, without a statement on topologies. -/
def tensorEquiv :
    LieSchwartzFunction I H ⊗[ℂ] compactlySupported ℂ Gf ℂ ≃ₗ[ℂ] AdelicSchwartzFunction I H Gf :=
  (compactlySupported.scalarRight ℂ ℂ (LieSchwartzFunction I H) Gf).trans
    (compactlySupportedEquiv I H Gf).symm

/-- The slices of a pure tensor. This is not a `simp` lemma: the simp normal form of its values is
that of `tensorEquiv_tmul_apply`. -/
theorem slice_tensorEquiv_tmul (a : LieSchwartzFunction I H) (f : compactlySupported ℂ Gf ℂ)
    (h : Gf) :
    slice I H h (tensorEquiv I H Gf (a ⊗ₜ[ℂ] f)) = (f : LocallyConstant Gf ℂ) h • a := by
  rw [tensorEquiv, LinearEquiv.trans_apply, slice_compactlySupportedEquiv_symm,
    compactlySupported.scalarRight_apply, compactlySupported.scalarRightHom_tmul_apply]

/-- **Evaluation of a pure tensor**: `(a ⊗ f) (g, h) = a g * f h`. -/
@[simp]
theorem tensorEquiv_tmul_apply (a : LieSchwartzFunction I H) (f : compactlySupported ℂ Gf ℂ)
    (p : G × Gf) :
    tensorEquiv I H Gf (a ⊗ₜ[ℂ] f) p = a p.1 * (f : LocallyConstant Gf ℂ) p.2 := by
  rw [← slice_apply, slice_tensorEquiv_tmul, smul_apply, smul_eq_mul, mul_comm]

/-! ### Test functions -/

variable [FiniteDimensional ℝ E]

variable (I H Gf) in
/-- **Adelic test functions are adelic Schwartz functions**: the inclusion of
`C_c^∞(G) ⊗ C_c^∞(Gf)`, a linear map. -/
def ofTestFunction : AdelicTestFunction I G Gf →ₗ[ℂ] AdelicSchwartzFunction I H Gf :=
  (tensorEquiv I H Gf).toLinearMap ∘ₗ
    (LieSchwartzFunction.ofTestFunction I H).toLinearMap.rTensor (compactlySupported ℂ Gf ℂ)

theorem ofTestFunction_tmul (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    ofTestFunction I H Gf (a ⊗ₜ[ℂ] f) =
      tensorEquiv I H Gf (LieSchwartzFunction.ofTestFunction I H a ⊗ₜ[ℂ] f) :=
  (rfl)

/-- The inclusion of the adelic test functions preserves the underlying functions. -/
@[simp]
theorem ofTestFunction_apply (F : AdelicTestFunction I G Gf) (p : G × Gf) :
    ofTestFunction I H Gf F p = AdelicTestFunction.toFunction I G Gf F p := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp [ofTestFunction_tmul]
  | add F F' h h' => simp only [map_add, add_apply, Pi.add_apply, h, h']

theorem slice_ofTestFunction (h : Gf) (F : AdelicTestFunction I G Gf) :
    slice I H h (ofTestFunction I H Gf F) =
      LieSchwartzFunction.ofTestFunction I H (AdelicTestFunction.archimedeanSlice I G h F) :=
  LieSchwartzFunction.ext fun g ↦ by simp

theorem ofTestFunction_injective : Injective (ofTestFunction I H Gf) := fun F F' h ↦
  AdelicTestFunction.ext fun p ↦ by rw [← ofTestFunction_apply (H := H), h, ofTestFunction_apply]

/-- **The adelic test functions are the adelic Schwartz functions with compact support.** -/
theorem mem_range_ofTestFunction_iff {Φ : AdelicSchwartzFunction I H Gf} :
    Φ ∈ LinearMap.range (ofTestFunction I H Gf) ↔ HasCompactSupport Φ := by
  constructor
  · rintro ⟨F, rfl⟩
    rw [funext (ofTestFunction_apply F)]
    exact AdelicTestFunction.hasCompactSupport_toFunction F
  · intro hc
    obtain ⟨J, hJ⟩ := Φ.exists_openSubgroup_forall_eq
    obtain ⟨F, hF⟩ := AdelicTestFunction.exists_toFunction_eq hc Φ.contMDiff_slice (J := J)
      fun u hu g h ↦ (hJ u hu g h).2
    exact ⟨F, ext fun p ↦ by rw [ofTestFunction_apply, hF]⟩

/-- The inclusion of the adelic test functions commutes with the involution. -/
theorem involution_ofTestFunction (F : AdelicTestFunction I G Gf) :
    involution (ofTestFunction I H Gf F) =
      ofTestFunction I H Gf (AdelicTestFunction.involution I G Gf F) :=
  ext fun p ↦ by simp

/-! ### Compact groups -/

variable [CompactSpace G]

variable (I H Gf) in
/-- **If `G` is compact, adelic test functions and adelic Schwartz functions agree**, for every
height: smooth functions on `G × Gf` with a compact finite support and an open level are adelic
Schwartz functions. -/
def testFunctionEquiv : AdelicTestFunction I G Gf ≃ₗ[ℂ] AdelicSchwartzFunction I H Gf :=
  ((LieSchwartzFunction.testFunctionEquiv I H).toLinearEquiv.rTensor
    (compactlySupported ℂ Gf ℂ)).trans (tensorEquiv I H Gf)

@[simp]
theorem testFunctionEquiv_apply (F : AdelicTestFunction I G Gf) (p : G × Gf) :
    testFunctionEquiv I H Gf F p = AdelicTestFunction.toFunction I G Gf F p := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp [testFunctionEquiv]
  | add F F' h h' => simp only [map_add, add_apply, Pi.add_apply, h, h']

@[simp]
theorem toFunction_testFunctionEquiv_symm (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    AdelicTestFunction.toFunction I G Gf ((testFunctionEquiv I H Gf).symm Φ) p = Φ p := by
  rw [← testFunctionEquiv_apply (H := H), LinearEquiv.apply_symm_apply]

end TauCeti.AdelicSchwartzFunction
