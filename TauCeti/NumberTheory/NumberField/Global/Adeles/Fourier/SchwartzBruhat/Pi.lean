/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Pi
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Matrix.GeneralLinearGroup.ContinuousLinearEquiv
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.LocallyConstant.Algebra

/-!
# Schwartz–Bruhat functions on `𝔸_K^ι` and their Fourier transform

Let `K` be a number field with adeles `𝔸_K = K_∞ × 𝔸_f` and let `ι` be a finite type. This file
defines the Schwartz–Bruhat space `S(𝔸_K^ι)` (`adelePiSchwartzBruhat`) as the `ℂ`-span of the
pure tensors `x ↦ φ (x_∞) g (x_f)` (`adelePiTensor`), with `φ` a Schwartz function on
`(ℝ^{r₁} × ℂ^{r₂})^ι`, read on `K_∞^ι` through `InfiniteAdeleRing.continuousAddEquivMixedSpace`,
and `g` locally constant with compact support on `𝔸_f^ι`. As a set of functions this is the
inductive limit, over pairs `L₂ ⊆ L₁` of compact open subgroups of `𝔸_f^ι`, of `𝓢(K_∞^ι)` tensored
with the functions on `L₁ / L₂`, as `adeleSchwartzBruhat` is for one coordinate
(`adeleSchwartzBruhat_eq_span`).

The space is stable under pullback along every `𝔸_K`-linear map `T : 𝔸_K^ι → 𝔸_K^κ` with an
`𝔸_K`-linear left inverse (`comp_linearMap_mem_adelePiSchwartzBruhat`): since `T` commutes with the
idempotents `(1, 0)` and `(0, 1)` of `𝔸_K`, it is a product of an injective `ℝ`-linear map of the
infinite parts and a closed embedding of the finite parts. In particular it is stable under every
`𝔸_K`-linear automorphism of `𝔸_K^ι` (`comp_linearEquiv_mem_adelePiSchwartzBruhat`), hence under
`GL_ι(K)`.

The Fourier transform is `𝓕 f (y) = ∫ ψ (-∑ᵢ xᵢ yᵢ) f (x) dx` (`adelePiFourier`), for the standard
character `ψ` and the product `dx` of the self-dual measures `adeleSelfDualHaar K`. A test function
on `𝔸_f^ι` is a finite sum of products `∏ᵢ gᵢ (xᵢ)` of test functions on `𝔸_f`
(`IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_prod_indicator_finiteAdelicIdeal`), so
`S(𝔸_K^ι)` is spanned by the tensors `φ ⊗ ∏ᵢ gᵢ` (`adelePiSchwartzBruhat_induction`). On such a
tensor the transform is `mixedPiFourier φ ⊗ ∏ᵢ |d_K|^(-1/2) 𝓕_f gᵢ`
(`adelePiFourier_adelePiTensor_prod`): the finite part factors over the coordinates
(`integral_fintype_prod_eq_prod`), and the infinite part is the
transform `mixedPiFourier` of `(ℝ^{r₁} × ℂ^{r₂})^ι` for the trace pairing, from
`Fourier.Infinite.Pi` (`integral_pi_infiniteAdeleHaar_eq_mixedPiFourier`). Hence:

* `𝓕` maps `S(𝔸_K^ι)` to itself (`adelePiFourier_mem_adelePiSchwartzBruhat`);
* `𝓕 (𝓕 f) (x) = f (-x)` for `f ∈ S(𝔸_K^ι)` (`adelePiFourier_adelePiFourier`).

## Main definitions

* `TauCeti.GlobalNumberFields.adelePiTensor`: the pure tensor `φ ⊗ g` on `𝔸_K^ι`.
* `TauCeti.GlobalNumberFields.adelePiSchwartzBruhat`: the Schwartz–Bruhat space `S(𝔸_K^ι)`.
* `TauCeti.GlobalNumberFields.adelePiFourier`: the self-dual Fourier transform on `𝔸_K^ι`.

## Main results

* `TauCeti.GlobalNumberFields.mem_adelePiSchwartzBruhat_iff`: the functions in `S(𝔸_K^ι)` are the
  finite sums of tensors `φ ⊗ ∏ᵢ gᵢ`.
* `TauCeti.GlobalNumberFields.prod_mem_adelePiSchwartzBruhat`: for `gᵢ ∈ S(𝔸_K)`, the coordinate
  product `x ↦ ∏ᵢ gᵢ (xᵢ)` lies in `S(𝔸_K^ι)`.
* `TauCeti.GlobalNumberFields.continuous_of_mem_adelePiSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.integrable_of_mem_adelePiSchwartzBruhat`: functions in `S(𝔸_K^ι)`
  are continuous and integrable for the product of the self-dual measures.
* `TauCeti.GlobalNumberFields.comp_linearMap_mem_adelePiSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.comp_linearEquiv_mem_adelePiSchwartzBruhat`: `S(𝔸_K^κ)` pulls back
  into `S(𝔸_K^ι)` along `𝔸_K`-linear maps `𝔸_K^ι → 𝔸_K^κ` with a linear left inverse, in particular
  along `𝔸_K`-linear isomorphisms.
* `TauCeti.GlobalNumberFields.comp_vecMul_mem_adelePiSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.comp_smul_mem_adelePiSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.comp_smul_row_mem_adeleSchwartzBruhat`: right multiplication by
  `g ∈ GL_ι(𝔸_K)` and scaling by an idele preserve `S(𝔸_K^ι)`, and restriction to the line through
  a row of `g` lands in `S(𝔸_K)`.
* `TauCeti.GlobalNumberFields.comp_equiv_mem_adelePiSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.adelePiFourier_comp_equiv`: relabelling the coordinates preserves
  Schwartz–Bruhat functions and commutes with the transform.
* `TauCeti.GlobalNumberFields.comp_eval_mem_adelePiSchwartzBruhat_iff`,
  `TauCeti.GlobalNumberFields.adelePiFourier_comp_eval`: for a single coordinate, `S(𝔸_K^ι)` and
  its transform are `S(𝔸_K)` and `adeleSelfDualFourier` read at that coordinate.
* `TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor`,
  `TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor_prod`: the transform acts factorwise.
* `TauCeti.GlobalNumberFields.adelePiFourier_comp_vecMul`,
  `TauCeti.GlobalNumberFields.adelePiFourier_comp_vecMul_eq_inverseTranspose`,
  `TauCeti.GlobalNumberFields.adelePiFourier_comp_smul`: the transforms of `x ↦ f (x g)` for
  `g ∈ GL_ι(𝔸_K)` and of `x ↦ f (a x)` for an idele `a`.
* `TauCeti.GlobalNumberFields.adelePiFourier_mem_adelePiSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.adelePiFourier_adelePiFourier`: the transform preserves `S(𝔸_K^ι)`
  and `𝓕 (𝓕 f) (x) = f (-x)` there.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §§4.1–4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.mixedEmbedding SchwartzMap Set Function TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal Matrix NNReal Topology

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-! ### The space `S(𝔸_K^ι)` -/

open scoped Classical in
variable (K) in
/-- The pure tensor `φ ⊗ g` of a Schwartz function `φ` on `(ℝ^{r₁} × ℂ^{r₂})^ι` and a function `g`
on `𝔸_f^ι`: `x ↦ φ (x_∞) g (x_f)`, with `x_∞` read in the mixed space through
`InfiniteAdeleRing.continuousAddEquivMixedSpace` in each coordinate. -/
def adelePiTensor (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : (ι → 𝔸f) → ℂ) : (ι → 𝔸[K]) → ℂ :=
  fun x ↦ φ (fun i ↦ eMixed (x i).1) * g fun i ↦ (x i).2

open scoped Classical in
@[simp]
theorem adelePiTensor_apply (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : (ι → 𝔸f) → ℂ) (x : ι → 𝔸[K]) :
    adelePiTensor K φ g x = φ (fun i ↦ eMixed (x i).1) * g fun i ↦ (x i).2 :=
  (rfl)

open scoped Classical in
/-- Scalars on the Schwartz factor of a pure tensor pull out. -/
@[simp]
theorem adelePiTensor_smul (c : ℂ) (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : (ι → 𝔸f) → ℂ) :
    adelePiTensor K (c • φ) g = c • adelePiTensor K φ g := by
  ext x
  simp only [adelePiTensor_apply, smul_apply, smul_eq_mul, Pi.smul_apply, mul_assoc]

open scoped Classical in
/-- A pure tensor is additive in its Schwartz factor. -/
@[simp]
theorem adelePiTensor_add (φ ψ : 𝓢(ι → mixedSpace K, ℂ)) (g : (ι → 𝔸f) → ℂ) :
    adelePiTensor K (φ + ψ) g = adelePiTensor K φ g + adelePiTensor K ψ g := by
  ext x
  simp only [adelePiTensor_apply, _root_.add_apply, Pi.add_apply, add_mul]

open scoped Classical in
variable (K ι) in
/-- **The Schwartz–Bruhat space `S(𝔸_K^ι)`**: the `ℂ`-span of the pure tensors `φ ⊗ g`, with `φ`
Schwartz on `(ℝ^{r₁} × ℂ^{r₂})^ι` and `g` locally constant with compact support on `𝔸_f^ι`. It is
also spanned by the tensors with `g = ∏ᵢ gᵢ` a product in the coordinates
(`adelePiSchwartzBruhat_induction`). -/
def adelePiSchwartzBruhat : Submodule ℂ ((ι → 𝔸[K]) → ℂ) :=
  Submodule.span ℂ {f | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : (ι → 𝔸f) → ℂ),
    IsLocallyConstant g ∧ HasCompactSupport g ∧ f = adelePiTensor K φ g}

open scoped Classical in
/-- A pure tensor with a test function on `𝔸_f^ι` is Schwartz–Bruhat. -/
theorem adelePiTensor_mem_adelePiSchwartzBruhat (φ : 𝓢(ι → mixedSpace K, ℂ))
    {g : (ι → 𝔸f) → ℂ} (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    adelePiTensor K φ g ∈ adelePiSchwartzBruhat K ι := by
  rw [adelePiSchwartzBruhat]
  exact Submodule.subset_span ⟨φ, g, hg, hgc, rfl⟩

open scoped Classical in
/-- A pure tensor with a product of test functions on `𝔸_f` is Schwartz–Bruhat. -/
theorem adelePiTensor_prod_mem_adelePiSchwartzBruhat (φ : 𝓢(ι → mixedSpace K, ℂ))
    {g : ι → 𝔸f → ℂ} (hg : ∀ i, IsLocallyConstant (g i)) (hgc : ∀ i, HasCompactSupport (g i)) :
    adelePiTensor K φ (fun b ↦ ∏ i, g i (b i)) ∈ adelePiSchwartzBruhat K ι :=
  adelePiTensor_mem_adelePiSchwartzBruhat φ
    (.finsetProd _ fun i _ ↦ (hg i).comp_continuous (continuous_apply i))
    (.fintype_prod hgc)

open scoped Classical in
/-- **Induction on `S(𝔸_K^ι)` over products.** A property of Schwartz–Bruhat functions holds for
all of them if it holds for the tensors `φ ⊗ ∏ᵢ gᵢ` with test functions `gᵢ` on `𝔸_f`, and is
stable under `0`, sums and scalar multiples. -/
@[elab_as_elim]
theorem adelePiSchwartzBruhat_induction
    {motive : (f : (ι → 𝔸[K]) → ℂ) → f ∈ adelePiSchwartzBruhat K ι → Prop}
    (tensor : ∀ (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : ι → 𝔸f → ℂ)
      (hg : ∀ i, IsLocallyConstant (g i)) (hgc : ∀ i, HasCompactSupport (g i)),
      motive (adelePiTensor K φ fun b ↦ ∏ i, g i (b i))
        (adelePiTensor_prod_mem_adelePiSchwartzBruhat φ hg hgc))
    (zero : motive 0 (zero_mem _))
    (add : ∀ f g (hf : f ∈ adelePiSchwartzBruhat K ι) (hg : g ∈ adelePiSchwartzBruhat K ι),
      motive f hf → motive g hg → motive (f + g) (add_mem hf hg))
    (smul : ∀ (c : ℂ) f (hf : f ∈ adelePiSchwartzBruhat K ι),
      motive f hf → motive (c • f) (Submodule.smul_mem _ c hf))
    {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) : motive f hf := by
  suffices h : ∃ hf' : f ∈ adelePiSchwartzBruhat K ι, motive f hf' from h.elim fun _ h ↦ h
  rw [adelePiSchwartzBruhat] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨φ, g, hg, hgc, rfl⟩ := hf
    obtain ⟨t, s, hs⟩ := exists_eq_sum_prod_indicator_finiteAdelicIdeal hg hgc
    let e (y : ι → 𝔸f) (i : ι) : 𝔸f → ℂ :=
      fun z ↦ (finiteAdelicIdeal (toFractionalIdeal (t i)) : Set 𝔸f).indicator 1 (z - y i)
    have he (y : ι → 𝔸f) (i : ι) : IsLocallyConstant (e y i) :=
      OpenAddSubgroup.isLocallyConstant_indicator_sub
        ⟨(finiteAdelicIdeal (toFractionalIdeal (t i))).toAddSubgroup,
          isOpen_finiteAdelicIdeal _⟩ (y i)
    have hec (y : ι → 𝔸f) (i : ι) : HasCompactSupport (e y i) :=
      IsCompact.hasCompactSupport_indicator_sub
        (Units.isCompact_finiteAdelicIdeal (toFractionalIdeal (t i))) 1 (y i)
    have heq : adelePiTensor K φ g =
        ∑ y ∈ s, g y • adelePiTensor K φ fun b ↦ ∏ i, e y i (b i) := by
      ext x
      rw [adelePiTensor_apply, hs, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Pi.smul_apply, adelePiTensor_apply, smul_eq_mul, e]
      ring
    rw [heq]
    refine Finset.sum_induction _ (fun f ↦ ∃ hf : f ∈ adelePiSchwartzBruhat K ι, motive f hf)
      (fun f g ⟨hf, hFf⟩ ⟨hg, hFg⟩ ↦ ⟨_, add f g hf hg hFf hFg⟩) ⟨_, zero⟩ fun y _ ↦ ⟨_,
        smul _ _ _ (tensor φ (e y) (he y) (hec y))⟩
  | zero => exact ⟨_, zero⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, hFf⟩ := hf
    obtain ⟨hg, hFg⟩ := hg
    exact ⟨_, add f g hf hg hFf hFg⟩
  | smul c f _ hf =>
    obtain ⟨hf, hFf⟩ := hf
    exact ⟨_, smul c f hf hFf⟩

open scoped Classical in
/-- **Membership in `S(𝔸_K^ι)` by finite tensor expansions**: `f ∈ S(𝔸_K^ι)` exactly when `f` is
a finite sum `∑ⱼ φⱼ ⊗ ∏ᵢ gⱼᵢ` of tensors with test functions `gⱼᵢ` on `𝔸_f`. Scalar coefficients
are absorbed into the Schwartz factors `φⱼ`. -/
theorem mem_adelePiSchwartzBruhat_iff {f : (ι → 𝔸[K]) → ℂ} :
    f ∈ adelePiSchwartzBruhat K ι ↔ ∃ (n : ℕ) (φ : Fin n → 𝓢(ι → mixedSpace K, ℂ))
      (g : Fin n → ι → 𝔸f → ℂ), (∀ j i, IsLocallyConstant (g j i)) ∧
        (∀ j i, HasCompactSupport (g j i)) ∧
        f = ∑ j, adelePiTensor K (φ j) fun b ↦ ∏ i, g j i (b i) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · induction hf using adelePiSchwartzBruhat_induction with
    | tensor φ g hg hgc => exact ⟨1, fun _ ↦ φ, fun _ ↦ g, fun _ ↦ hg, fun _ ↦ hgc, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
    | add f f' _ _ hf hf' =>
      obtain ⟨n, φ, g, hg, hgc, rfl⟩ := hf
      obtain ⟨m, φ', g', hg', hgc', rfl⟩ := hf'
      refine ⟨n + m, Fin.append φ φ', Fin.append g g', fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · exact Fin.addCases (motive := fun j ↦ ∀ i, IsLocallyConstant (Fin.append g g' j i))
          (fun j ↦ by simpa using hg j) (fun j ↦ by simpa using hg' j) j
      · exact Fin.addCases (motive := fun j ↦ ∀ i, HasCompactSupport (Fin.append g g' j i))
          (fun j ↦ by simpa using hgc j) (fun j ↦ by simpa using hgc' j) j
      · simp [Fin.sum_univ_add]
    | smul c f _ hf =>
      obtain ⟨n, φ, g, hg, hgc, rfl⟩ := hf
      exact ⟨n, c • φ, g, hg, hgc, by simp [Finset.smul_sum]⟩
  · rintro ⟨n, φ, g, hg, hgc, rfl⟩
    exact sum_mem fun j _ ↦ adelePiTensor_prod_mem_adelePiSchwartzBruhat (φ j) (hg j) (hgc j)

open scoped Classical in
/-- **Coordinate products of Schwartz–Bruhat functions**: for `gᵢ ∈ S(𝔸_K)`, the function
`x ↦ ∏ᵢ gᵢ (xᵢ)` lies in `S(𝔸_K^ι)`. -/
theorem prod_mem_adelePiSchwartzBruhat {g : ι → 𝔸[K] → ℂ}
    (hg : ∀ i, g i ∈ adeleSchwartzBruhat K) :
    (fun x : ι → 𝔸[K] ↦ ∏ i, g i (x i)) ∈ adelePiSchwartzBruhat K ι := by
  -- Expand each `gᵢ = ∑ⱼ φᵢⱼ ⊗ hᵢⱼ`; the product is a finite sum of tensors
  -- `(∏ᵢ φᵢ,σ(i)) ⊗ ∏ᵢ hᵢ,σ(i)`, whose Schwartz factor is `SchwartzMap.piProd`.
  choose n φ h hh hhc hg using fun i ↦ mem_adeleSchwartzBruhat_iff.1 (hg i)
  have heq : (fun x : ι → 𝔸[K] ↦ ∏ i, g i (x i)) = ∑ σ : (i : ι) → Fin (n i),
      adelePiTensor K (piProd fun i ↦ φ i (σ i)) fun b ↦ ∏ i, h i (σ i) (b i) := by
    funext x
    simp only [hg, Finset.sum_apply, adeleTensor_apply, Fintype.prod_sum, adelePiTensor_apply,
      piProd_apply, Finset.prod_mul_distrib]
  rw [heq]
  exact sum_mem fun σ _ ↦ adelePiTensor_prod_mem_adelePiSchwartzBruhat _ (fun i ↦ hh i (σ i))
    fun i ↦ hhc i (σ i)

open scoped Classical in
/-- Schwartz–Bruhat functions on `𝔸_K^ι` are continuous. -/
theorem continuous_of_mem_adelePiSchwartzBruhat {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) : Continuous f := by
  rw [adelePiSchwartzBruhat] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨φ, g, hg, -, rfl⟩ := hf
    rw [funext (adelePiTensor_apply φ g)]
    exact (φ.continuous.comp (continuous_pi fun i ↦
      (eMixed).continuous.comp (continuous_fst.comp (continuous_apply i)))).mul
      (hg.continuous.comp (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)))
  | zero => exact continuous_zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

/-! ### Pullback along `𝔸_K`-linear split injections -/

/-- The point of `𝔸_K^ι` with infinite components `u`, read through the mixed space, and finite
components `0`. -/
private def infLift (u : ι → mixedSpace K) : ι → 𝔸[K] :=
  fun i ↦ ((((eMixed).symm (u i) : InfiniteAdeleRing K), (0 : 𝔸f)) : InfiniteAdeleRing K × 𝔸f)

/-- The point of `𝔸_K^ι` with infinite components `0` and finite components `v`. -/
private def finLift (v : ι → 𝔸f) : ι → 𝔸[K] :=
  fun i ↦ (((0 : InfiniteAdeleRing K), v i) : InfiniteAdeleRing K × 𝔸f)

omit [Fintype ι] in
private theorem infLift_zero : (infLift 0 : ι → 𝔸[K]) = 0 :=
  funext fun _ ↦ Prod.ext (map_zero (eMixed).symm) rfl

omit [Fintype ι] in
private theorem infLift_add (u v : ι → mixedSpace K) : infLift (u + v) = infLift u + infLift v := by
  funext i
  refine Prod.ext ?_ ?_ <;>
    simp only [infLift, Pi.add_apply, AdeleRing.fst_add, AdeleRing.snd_add, map_add, add_zero]

omit [Fintype ι] in
/-- `infLift` is continuous; `𝔸[K]` carries the product topology of `K_∞ × 𝔸_f`. -/
private theorem continuous_infLift : Continuous (infLift (K := K) (ι := ι)) := by
  unfold infLift
  exact continuous_pi fun i ↦
    ((eMixed).symm.continuous.comp (continuous_apply i)).prodMk continuous_const

omit [Fintype ι] in
/-- `finLift` is continuous; `𝔸[K]` carries the product topology of `K_∞ × 𝔸_f`. -/
private theorem continuous_finLift : Continuous (finLift (K := K) (ι := ι)) := by
  unfold finLift
  exact continuous_pi fun i ↦ continuous_const.prodMk (continuous_apply i)

omit [Fintype ι] in
private theorem infLift_add_finLift (x : ι → 𝔸[K]) :
    infLift (fun i ↦ eMixed (x i).1) + finLift (fun i ↦ (x i).2) = x := by
  funext i
  refine Prod.ext ((AdeleRing.fst_add _ _).trans ?_) ((AdeleRing.snd_add _ _).trans (zero_add _))
  exact (add_zero _).trans ((eMixed).symm_apply_apply _)

omit [Fintype ι] [Fintype κ] in
/-- An `𝔸_K`-linear map does not mix the infinite and the finite components: the infinite
components of `T x` only depend on those of `x`. -/
private theorem fst_apply_eq (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (x : ι → 𝔸[K]) (k : κ) :
    (T x k).1 = (T (infLift fun i ↦ eMixed (x i).1) k).1 := by
  let e : 𝔸[K] := (((0 : InfiniteAdeleRing K), (1 : 𝔸f)) : InfiniteAdeleRing K × 𝔸f)
  have he : e • finLift (fun i ↦ (x i).2) = finLift (fun i ↦ (x i).2) := by
    funext i
    exact Prod.ext (zero_mul _) (one_mul _)
  have h0 : (T (finLift fun i ↦ (x i).2) k).1 = 0 := by
    rw [← he, map_smul]
    exact zero_mul _
  conv_lhs => rw [← infLift_add_finLift x]
  rw [map_add, Pi.add_apply, AdeleRing.fst_add, h0, add_zero]

omit [Fintype ι] [Fintype κ] in
/-- An `𝔸_K`-linear map does not mix the infinite and the finite components: the finite
components of `T x` only depend on those of `x`. -/
private theorem snd_apply_eq (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (x : ι → 𝔸[K]) (k : κ) :
    (T x k).2 = (T (finLift fun i ↦ (x i).2) k).2 := by
  let e : 𝔸[K] := (((1 : InfiniteAdeleRing K), (0 : 𝔸f)) : InfiniteAdeleRing K × 𝔸f)
  have he : e • infLift (fun i ↦ eMixed (x i).1) = infLift (fun i ↦ eMixed (x i).1) := by
    funext i
    exact Prod.ext (one_mul _) (zero_mul _)
  have h0 : (T (infLift fun i ↦ eMixed (x i).1) k).2 = 0 := by
    rw [← he, map_smul]
    exact zero_mul _
  conv_lhs => rw [← infLift_add_finLift x]
  rw [map_add, Pi.add_apply, AdeleRing.snd_add, h0, zero_add]

/-- The infinite part of an `𝔸_K`-linear map `𝔸_K^ι → 𝔸_K^κ`, read in the mixed space. -/
private def infPart (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) :
    (ι → mixedSpace K) →+ (κ → mixedSpace K) where
  toFun u k := eMixed (T (infLift u) k).1
  map_zero' := by
    funext k
    simp only [infLift_zero, map_zero, Pi.zero_apply]
    exact map_zero eMixed
  map_add' u v := by
    funext k
    simp only [infLift_add, map_add, Pi.add_apply, AdeleRing.fst_add]

omit [Fintype ι] [Fintype κ] in
private theorem infPart_apply (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (x : ι → 𝔸[K]) :
    infPart T (fun i ↦ eMixed (x i).1) = fun k ↦ eMixed (T x k).1 := by
  funext k
  rw [fst_apply_eq T x k]
  -- The left side is `infPart T` at `k`, which is `eMixed (T (infLift _) k).1` by definition.
  rfl

omit [Fintype ι] [Fintype κ] in
private theorem continuous_infPart [Finite ι] (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) :
    Continuous (infPart T) := by
  exact continuous_pi fun k ↦ (eMixed).continuous.comp (continuous_fst.comp
    ((continuous_apply k).comp ((IsModuleTopology.continuous_of_linearMap T).comp
      continuous_infLift)))

omit [Fintype ι] [Fintype κ] in
private theorem infPart_infPart {L : (κ → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K])}
    {T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])} (hLT : LeftInverse L T) (u : ι → mixedSpace K) :
    infPart L (infPart T u) = u := by
  have hu : (fun i ↦ eMixed (infLift (K := K) u i).1) = u :=
    funext fun i ↦ (eMixed).apply_symm_apply (u i)
  conv_lhs => rw [← hu, infPart_apply, infPart_apply]
  simpa [hLT _] using hu

/-- The infinite part of an `𝔸_K`-linear map `𝔸_K^ι → 𝔸_K^κ`, as a continuous real linear map of
the mixed spaces. -/
private def infCLM (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) :
    (ι → mixedSpace K) →L[ℝ] (κ → mixedSpace K) :=
  (infPart T).toRealLinearMap (continuous_infPart _)

omit [Fintype κ] in
private theorem infCLM_apply (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (x : ι → 𝔸[K]) :
    infCLM T (fun i ↦ eMixed (x i).1) = fun k ↦ eMixed (T x k).1 :=
  infPart_apply T x

/-- The finite part of an `𝔸_K`-linear map `𝔸_K^ι → 𝔸_K^κ`. -/
private def finPart (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (v : ι → 𝔸f) : κ → 𝔸f :=
  fun k ↦ (T (finLift v) k).2

omit [Fintype ι] [Fintype κ] in
private theorem finPart_apply (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (x : ι → 𝔸[K]) :
    finPart T (fun i ↦ (x i).2) = fun k ↦ (T x k).2 := by
  funext k
  rw [snd_apply_eq T x k]
  -- The left side is `finPart T` at `k`, which is `(T (finLift _) k).2` by definition.
  rfl

omit [Fintype ι] [Fintype κ] in
private theorem continuous_finPart [Finite ι] (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) :
    Continuous (finPart T) := by
  exact continuous_pi fun k ↦ continuous_snd.comp ((continuous_apply k).comp
    ((IsModuleTopology.continuous_of_linearMap T).comp continuous_finLift))

omit [Fintype ι] [Fintype κ] in
private theorem finPart_finPart {L : (κ → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K])}
    {T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])} (hLT : LeftInverse L T) (v : ι → 𝔸f) :
    finPart L (finPart T v) = v := by
  have hv : (fun i ↦ (finLift (K := K) v i).2) = v := rfl
  conv_lhs => rw [← hv, finPart_apply, finPart_apply]
  simp [hLT _, finLift]

open scoped Classical in
/-- **`S(𝔸_K^ι)` is stable under pullback along split injections**: for `𝔸_K`-linear maps
`T : 𝔸_K^ι → 𝔸_K^κ` and `L : 𝔸_K^κ → 𝔸_K^ι` with `L ∘ T = id` and `f ∈ S(𝔸_K^κ)`,
`f ∘ T ∈ S(𝔸_K^ι)`. The left inverse cannot be dropped: multiplication by the adele with
component `p` at every finite place above the rational prime `p` and `1` at the infinite places is
injective, but its finite part pulls the indicator of the integral finite adeles back to a function
without compact support. -/
theorem comp_linearMap_mem_adelePiSchwartzBruhat (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K]))
    (L : (κ → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K])) (hLT : LeftInverse L T)
    {f : (κ → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K κ) :
    f ∘ T ∈ adelePiSchwartzBruhat K ι := by
  have hinf : LeftInverse (infCLM L) (infCLM T) := infPart_infPart hLT
  have hfin : Topology.IsClosedEmbedding (finPart T) :=
    LeftInverse.isClosedEmbedding (finPart_finPart hLT) (continuous_finPart L)
      (continuous_finPart T)
  rw [adelePiSchwartzBruhat] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨φ, g, hg, hgc, rfl⟩ := hf
    convert adelePiTensor_mem_adelePiSchwartzBruhat (compCLMOfAntilipschitz ℂ
      (infCLM T).hasTemperateGrowth ((infCLM L).lipschitzWith.to_rightInverse hinf) φ)
      (hg.comp_continuous hfin.continuous) (hgc.comp_isClosedEmbedding hfin) using 1
    funext x
    simp only [comp_apply, adelePiTensor_apply, compCLMOfAntilipschitz_apply, infCLM_apply]
    exact congrArg _ (congrArg g (finPart_apply T x).symm)
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

/-- **`S(𝔸_K^ι)` is stable under `𝔸_K`-linear isomorphisms**: for `T : 𝔸_K^ι ≃ 𝔸_K^κ` and
`f ∈ S(𝔸_K^κ)`, `f ∘ T ∈ S(𝔸_K^ι)`. This is `comp_linearMap_mem_adelePiSchwartzBruhat` with the
left inverse `T⁻¹`. In particular `S(𝔸_K^ι)` is stable under `GL_ι(K)`. -/
theorem comp_linearEquiv_mem_adelePiSchwartzBruhat (T : (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (κ → 𝔸[K]))
    {f : (κ → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K κ) :
    f ∘ T ∈ adelePiSchwartzBruhat K ι :=
  comp_linearMap_mem_adelePiSchwartzBruhat T.toLinearMap T.symm.toLinearMap T.symm_apply_apply hf

/-- Relabelling the coordinates along `e : ι ≃ κ` maps `S(𝔸_K^ι)` into `S(𝔸_K^κ)`. -/
theorem comp_equiv_mem_adelePiSchwartzBruhat (e : ι ≃ κ)
    {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) :
    (fun x : κ → 𝔸[K] ↦ f (x ∘ e)) ∈ adelePiSchwartzBruhat K κ :=
  comp_linearEquiv_mem_adelePiSchwartzBruhat (LinearEquiv.funCongrLeft 𝔸[K] 𝔸[K] e) hf

/-- `S(𝔸_K^ι)` is stable under right multiplication of row vectors by `GL_ι(𝔸_K)`. -/
theorem comp_vecMul_mem_adelePiSchwartzBruhat [DecidableEq ι] (g : GL ι 𝔸[K])
    {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) :
    (fun x ↦ f (x ᵥ* (g : Matrix ι ι 𝔸[K]))) ∈ adelePiSchwartzBruhat K ι := by
  convert comp_linearEquiv_mem_adelePiSchwartzBruhat
    (Matrix.toLinearEquivRight'OfInv (Units.inv_mul g) (Units.mul_inv g)) hf using 1
  ext x
  refine congrArg f (funext fun j ↦ ?_)
  rw [Matrix.toLinearEquivRight'OfInv_apply, Matrix.toLinearMapRight'_apply]

/-- `S(𝔸_K^ι)` is stable under scaling by an idele. -/
theorem comp_smul_mem_adelePiSchwartzBruhat (a : IdeleGroup (𝓞 K) K) {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) : (fun x ↦ f (a • x)) ∈ adelePiSchwartzBruhat K ι := by
  simpa only [Function.comp_def, LinearEquiv.smulOfUnit_apply, Units.smul_def] using
    comp_linearEquiv_mem_adelePiSchwartzBruhat (LinearEquiv.smulOfUnit a) hf

/-! ### The transform on `𝔸_K^ι` -/

variable (K ι) in
/-- **The self-dual Fourier transform on `𝔸_K^ι`**: `𝓕 f (y) = ∫ ψ (-∑ᵢ xᵢ yᵢ) f (x) dx`, for the
standard character `ψ` and the product `dx` of the self-dual measures `adeleSelfDualHaar K` of the
coordinates. It is `VectorFourier.fourierIntegral` for the dot product. -/
def adelePiFourier (f : (ι → 𝔸[K]) → ℂ) : (ι → 𝔸[K]) → ℂ :=
  VectorFourier.fourierIntegral (adeleAddChar K) (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K)
    (dotProductBilin 𝔸[K] 𝔸[K]) f

theorem adelePiFourier_apply (f : (ι → 𝔸[K]) → ℂ) (y : ι → 𝔸[K]) :
    adelePiFourier K ι f y =
      ∫ x, adeleAddChar K (-∑ i, x i * y i) • f x ∂Measure.pi fun _ : ι ↦ adeleSelfDualHaar K := by
  simp only [adelePiFourier, VectorFourier.fourierIntegral, dotProductBilin_apply_apply, dotProduct]

/-- **The integrand of `adelePiFourier` is integrable**: for integrable `F` on `𝔸_K^ι` and
`w : 𝔸_K^ι`, the function `x ↦ ψ (-∑ᵢ xᵢ wᵢ) F x` is integrable. -/
theorem integrable_adeleAddChar_smul_of_integrable {F : (ι → 𝔸[K]) → ℂ}
    (hF : Integrable F (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K)) (w : ι → 𝔸[K]) :
    Integrable (fun x ↦ adeleAddChar K (-∑ i, x i * w i) • F x)
      (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K) := by
  have h := (VectorFourier.fourierIntegral_convergent_iff (μ := Measure.pi fun _ : ι ↦
    adeleSelfDualHaar K) continuous_adeleAddChar (L := dotProductBilin 𝔸[K] 𝔸[K]) ?_ w).2 hF
  · simpa only [dotProductBilin_apply_apply, dotProduct] using h
  · simp only [dotProductBilin_apply_apply, dotProduct]
    fun_prop

/-- The transform on `𝔸_K^ι` is additive on integrable functions. -/
theorem adelePiFourier_add {f g : (ι → 𝔸[K]) → ℂ}
    (hf : Integrable f (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K))
    (hg : Integrable g (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K)) :
    adelePiFourier K ι (f + g) = adelePiFourier K ι f + adelePiFourier K ι g := by
  refine VectorFourier.fourierIntegral_add continuous_adeleAddChar ?_ hf hg
  simp only [dotProductBilin_apply_apply, dotProduct]
  fun_prop

/-- The transform on `𝔸_K^ι` is `ℂ`-homogeneous. -/
theorem adelePiFourier_smul (c : ℂ) (f : (ι → 𝔸[K]) → ℂ) :
    adelePiFourier K ι (c • f) = c • adelePiFourier K ι f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ c

/-- The transform on `𝔸_K^ι` of zero is zero. -/
@[simp]
theorem adelePiFourier_zero : adelePiFourier K ι 0 = 0 := by
  simpa using adelePiFourier_smul (K := K) (ι := ι) 0 0

/-- For empty `ι` the transform is the identity: `𝔸_K^ι` is a point of mass one. -/
@[simp]
theorem adelePiFourier_of_isEmpty [IsEmpty ι] (f : (ι → 𝔸[K]) → ℂ) : adelePiFourier K ι f = f := by
  ext y
  rw [adelePiFourier_apply, Measure.pi_of_empty _ y, integral_dirac]
  simp

/-- **The Fourier transform of `x ↦ f (x g)`**, for `g ∈ GL_ι(𝔸_K)`: it is
`y ↦ |det g|⁻¹ • 𝓕 f (g⁻¹ y)`, where `|·|` is the idele norm and `g⁻¹` acts on column vectors. No
integrability hypothesis is needed. -/
theorem adelePiFourier_comp_vecMul [DecidableEq ι] (g : GL ι 𝔸[K]) (f : (ι → 𝔸[K]) → ℂ)
    (y : ι → 𝔸[K]) :
    adelePiFourier K ι (fun x ↦ f (x ᵥ* (g : Matrix ι ι 𝔸[K]))) y =
      ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ)⁻¹ •
        adelePiFourier K ι f ((↑g⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ y) := by
  -- right multiplication by `g` is left multiplication of column vectors by `gᵀ`
  have hμ := Measure.map_mulVec_addHaar_adeleRing (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K)
    (Matrix.GeneralLinearGroup.inverseTranspose g)⁻¹
  have hg (x : ι → 𝔸[K]) : Matrix.GeneralLinearGroup.toContinuousLinearEquiv
      (Matrix.GeneralLinearGroup.inverseTranspose g)⁻¹ x = x ᵥ* (g : Matrix ι ι 𝔸[K]) := by
    rw [Matrix.GeneralLinearGroup.toContinuousLinearEquiv_apply,
      Matrix.GeneralLinearGroup.coe_inv_inverseTranspose, Matrix.mulVec_transpose]
  have he := (Matrix.GeneralLinearGroup.toContinuousLinearEquiv
    (Matrix.GeneralLinearGroup.inverseTranspose g)⁻¹).toHomeomorph.measurableEmbedding
  rw [ContinuousLinearEquiv.coe_toHomeomorph, funext hg] at he
  simp only [Matrix.GeneralLinearGroup.coe_inv_inverseTranspose, Matrix.mulVec_transpose, map_inv,
    Matrix.GeneralLinearGroup.det_inverseTranspose, inv_inv] at hμ
  rw [ENNReal.smul_def] at hμ
  have h := VectorFourier.fourierIntegral_comp_of_map_eq_smul (adeleAddChar K) _
    (dotProductBilin 𝔸[K] 𝔸[K]) f he hμ (y := y)
    (z := (↑g⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ y) fun x ↦ by
      simp only [dotProductBilin_apply_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Units.mul_inv, Matrix.vecMul_one]
  rw [ENNReal.coe_toReal, NNReal.coe_inv] at h
  simpa only [adelePiFourier, Function.comp_def] using h

/-- The Fourier transform of `x ↦ f (x g)`, for `g ∈ GL_ι(𝔸_K)`, in terms of row vectors: it is
`y ↦ |det g|⁻¹ • 𝓕 f (y ᵗg⁻¹)`. -/
theorem adelePiFourier_comp_vecMul_eq_inverseTranspose [DecidableEq ι] (g : GL ι 𝔸[K])
    (f : (ι → 𝔸[K]) → ℂ) (y : ι → 𝔸[K]) :
    adelePiFourier K ι (fun x ↦ f (x ᵥ* (g : Matrix ι ι 𝔸[K]))) y =
      ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ)⁻¹ • adelePiFourier K ι f
        (y ᵥ* (Matrix.GeneralLinearGroup.inverseTranspose g : Matrix ι ι 𝔸[K])) := by
  rw [adelePiFourier_comp_vecMul, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    Matrix.vecMul_transpose]

/-- The transform commutes with relabelling the coordinates along `e : ι ≃ κ`. No integrability
hypothesis is needed. -/
theorem adelePiFourier_comp_equiv (e : ι ≃ κ) (f : (ι → 𝔸[K]) → ℂ)
    (y : κ → 𝔸[K]) :
    adelePiFourier K κ (fun x ↦ f (x ∘ e)) y = adelePiFourier K ι f (y ∘ e) := by
  rw [adelePiFourier_apply, adelePiFourier_apply]
  have h := (measurePreserving_piCongrLeft (fun _ : κ ↦ adeleSelfDualHaar K) e).symm
  rw [← h.integral_comp' (fun x : ι → 𝔸[K] ↦ _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hx : (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ 𝔸[K]) e).symm x = x ∘ e := rfl
  simp only [hx, Function.comp_apply, e.sum_comp fun i ↦ x i * y i]

/-- **The Fourier transform of a dilation by an idele** on `𝔸_K^ι`:
`𝓕 (f (a ·)) (y) = |a| ^ (-#ι) • 𝓕 f (a⁻¹ y)`, where `|a|` is the idele norm. No integrability
hypothesis is needed. -/
theorem adelePiFourier_comp_smul (a : IdeleGroup (𝓞 K) K) (f : (ι → 𝔸[K]) → ℂ)
    (y : ι → 𝔸[K]) :
    adelePiFourier K ι (fun x ↦ f (a • x)) y =
      (((ideleNorm a : ℝ≥0) : ℝ) ^ Fintype.card ι)⁻¹ • adelePiFourier K ι f (a⁻¹ • y) := by
  classical
  have h := adelePiFourier_comp_vecMul (Matrix.GeneralLinearGroup.scalar ι a) f y
  have hs (x : ι → 𝔸[K]) :
      x ᵥ* (Matrix.GeneralLinearGroup.scalar ι a : Matrix ι ι 𝔸[K]) = a • x := by
    ext i
    simp [Units.smul_def, mul_comm]
  have hs' : (↑(Matrix.GeneralLinearGroup.scalar ι a)⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ y = a⁻¹ • y := by
    rw [← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
    ext i
    simp [Units.smul_def]
  simpa only [hs, hs', Matrix.GeneralLinearGroup.det_scalar, map_pow, Units.val_pow_eq_pow_val,
    NNReal.coe_pow] using h

/-- The transform of `x ↦ f (-x)` is `y ↦ 𝓕 f (-y)`. No integrability hypothesis is needed. -/
@[simp]
theorem adelePiFourier_comp_neg (f : (ι → 𝔸[K]) → ℂ) (y : ι → 𝔸[K]) :
    adelePiFourier K ι (fun x ↦ f (-x)) y = adelePiFourier K ι f (-y) := by
  -- `-1` is a principal idele, so its norm is `1`
  have hu : IdeleGroup.unitEmbedding (𝓞 K) K (-1) = -1 := Units.ext (by simp)
  have h := adelePiFourier_comp_smul (IdeleGroup.unitEmbedding (𝓞 K) K (-1)) f y
  rw [ideleNorm_unitEmbedding] at h
  simpa [hu] using h

/-- Splitting `𝔸_K^ι` into `K_∞^ι × 𝔸_f^ι` carries the product of the self-dual measures to the
product of the measures `μ_∞` times the product of the finite self-dual measures. -/
private theorem measurePreserving_arrowProdEquivProdArrow_adele :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeleRing K) 𝔸f ι)
      (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K)
      ((Measure.pi fun _ : ι ↦ infiniteAdeleHaar K).prod
        (Measure.pi fun _ : ι ↦ finiteAdeleSelfDualHaar K)) := by
  simp_rw [adeleSelfDualHaar_def]
  exact measurePreserving_arrowProdEquivProdArrow _ _ _ _ _

/-- The infinite and finite parts of the character `ψ (-∑ᵢ xᵢ yᵢ)` of `𝔸_K^ι`. -/
private theorem adeleAddChar_neg_sum_mul (x y : ι → 𝔸[K]) :
    adeleAddChar K (-∑ i, x i * y i) =
      (∏ i, infiniteAdeleAddChar K (-((x i).1 * (y i).1))) *
        ∏ i, finiteAdeleAddChar K (-((x i).2 * (y i).2)) := by
  rw [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [adeleAddChar_apply, AdeleRing.fst_neg, AdeleRing.snd_neg, AdeleRing.fst_mul,
    AdeleRing.snd_mul]

open scoped Classical in
/-- **The transform of a pure tensor on `𝔸_K^ι`**: the transform of `φ ⊗ g` is
`mixedPiFourier K ι φ ⊗ 𝓕_f g`, where `𝓕_f g (z) = ∫ ψ_f (-∑ᵢ bᵢ zᵢ) g (b) db` is the transform on
`𝔸_f^ι` for the standard character `ψ_f`, the dot product and the product `db` of the finite
self-dual measures. No hypothesis on `g` is needed. -/
theorem adelePiFourier_adelePiTensor (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : (ι → 𝔸f) → ℂ) :
    adelePiFourier K ι (adelePiTensor K φ g) =
      adelePiTensor K (mixedPiFourier K ι φ)
        (VectorFourier.fourierIntegral (finiteAdeleAddChar K)
          (Measure.pi fun _ : ι ↦ finiteAdeleSelfDualHaar K) (dotProductBilin 𝔸f 𝔸f) g) := by
  funext y
  let F (a : ι → InfiniteAdeleRing K) : ℂ :=
    (∏ i, infiniteAdeleAddChar K (-(a i * (y i).1))) • φ fun i ↦ eMixed (a i)
  let G (b : ι → 𝔸f) : ℂ := (∏ i, finiteAdeleAddChar K (-(b i * (y i).2))) • g b
  have he := measurePreserving_arrowProdEquivProdArrow_adele (K := K) (ι := ι)
  have hint (x : ι → 𝔸[K]) : adeleAddChar K (-∑ i, x i * y i) • adelePiTensor K φ g x =
      F (fun i ↦ (x i).1) * G fun i ↦ (x i).2 := by
    simp only [adeleAddChar_neg_sum_mul, adelePiTensor_apply, F, G, Circle.smul_def,
      smul_eq_mul, Circle.coe_mul]
    ring
  calc adelePiFourier K ι (adelePiTensor K φ g) y
      = ∫ x : ι → InfiniteAdeleRing K × 𝔸f, F (fun i ↦ (x i).1) * G (fun i ↦ (x i).2)
          ∂Measure.pi fun _ ↦ adeleSelfDualHaar K := by
        rw [adelePiFourier_apply]
        exact integral_congr_ae (ae_of_all _ hint)
    _ = ∫ p, F p.1 * G p.2 ∂(Measure.pi fun _ : ι ↦ infiniteAdeleHaar K).prod
          (Measure.pi fun _ : ι ↦ finiteAdeleSelfDualHaar K) := by
        rw [← he.integral_comp' fun p ↦ F p.1 * G p.2]
        simp only [MeasurableEquiv.arrowProdEquivProdArrow_apply]
    _ = _ := by
        rw [integral_prod_mul, integral_pi_infiniteAdeleHaar_eq_mixedPiFourier, adelePiTensor_apply]
        refine congrArg _ (integral_congr_ae (ae_of_all _ fun b ↦ ?_))
        simp only [G, dotProductBilin_apply_apply, dotProduct, ← Finset.sum_neg_distrib,
          AddChar.map_sum_eq_prod]

open scoped Classical in
/-- **The transform on `𝔸_K^ι` acts factorwise**: the transform of `φ ⊗ ∏ᵢ gᵢ` is
`mixedPiFourier K ι φ ⊗ ∏ᵢ |d_K|^(-1/2) 𝓕_f gᵢ`. No hypothesis on the `gᵢ` is needed. -/
theorem adelePiFourier_adelePiTensor_prod (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : ι → 𝔸f → ℂ) :
    adelePiFourier K ι (adelePiTensor K φ fun b ↦ ∏ i, g i (b i)) =
      adelePiTensor K (mixedPiFourier K ι φ) fun b ↦
        ∏ i, (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K (g i) (b i) := by
  rw [adelePiFourier_adelePiTensor]
  refine congrArg _ (funext fun z ↦ ?_)
  simp only [VectorFourier.fourierIntegral, dotProductBilin_apply_apply, dotProduct,
    ← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, Circle.smul_def, Circle.coe_prod,
    smul_eq_mul, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod fun i b ↦ (finiteAdeleAddChar K (-(b * z i)) : ℂ) * g i b]
  simp only [← smul_eq_mul (a := ((_ : Circle) : ℂ)), ← Circle.smul_def,
    integral_finiteAdeleSelfDualHaar_eq_mul_finiteAdeleFourier]

/-- Schwartz–Bruhat functions on `𝔸_K^ι` are integrable for the product of the self-dual
measures. -/
theorem integrable_of_mem_adelePiSchwartzBruhat {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) :
    Integrable f (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K) := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    have he := measurePreserving_arrowProdEquivProdArrow_adele (K := K) (ι := ι)
    have hG : Integrable (fun b : ι → 𝔸f ↦ ∏ i, g i (b i))
        (Measure.pi fun _ : ι ↦ finiteAdeleSelfDualHaar K) :=
      Integrable.fintype_prod fun i ↦ (hg i).continuous.integrable_of_hasCompactSupport (hgc i)
    refine ((he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      ((integrable_comp_pi_continuousAddEquivMixedSpace φ).mul_prod hG)).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.arrowProdEquivProdArrow_apply,
      adelePiTensor_apply]
  | zero => exact integrable_zero _ _ _
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.smul c

/-- The coefficient `|d_K|^(-1/2) 𝓕_f g` of the transform of a tensor is a test function. -/
private theorem isLocallyConstant_smul_finiteAdeleFourier {g : 𝔸f → ℂ}
    (hgc : HasCompactSupport g) :
    IsLocallyConstant fun z ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K g z :=
  (IsLocallyConstant.const _).mul (isLocallyConstant_finiteAdeleFourier hgc)

open scoped Classical in
/-- **The transform preserves `S(𝔸_K^ι)`.** -/
theorem adelePiFourier_mem_adelePiSchwartzBruhat {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) : adelePiFourier K ι f ∈ adelePiSchwartzBruhat K ι := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    rw [adelePiFourier_adelePiTensor_prod]
    exact adelePiTensor_prod_mem_adelePiSchwartzBruhat _
      (fun i ↦ isLocallyConstant_smul_finiteAdeleFourier (hgc i))
      fun i ↦ (hasCompactSupport_finiteAdeleFourier (hg i) (hgc i)).mul_left
  | zero => simp
  | add f g hf hg hFf hFg =>
    rw [adelePiFourier_add (integrable_of_mem_adelePiSchwartzBruhat hf)
      (integrable_of_mem_adelePiSchwartzBruhat hg)]
    exact add_mem hFf hFg
  | smul c f _ hFf =>
    rw [adelePiFourier_smul]
    exact Submodule.smul_mem _ c hFf

open scoped Classical in
/-- **Fourier inversion on `S(𝔸_K^ι)`**: `𝓕 (𝓕 f) (x) = f (-x)` for the self-dual transform. -/
theorem adelePiFourier_adelePiFourier {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (x : ι → 𝔸[K]) : adelePiFourier K ι (adelePiFourier K ι f) x = f (-x) := by
  induction hf using adelePiSchwartzBruhat_induction generalizing x with
  | tensor φ g hg hgc =>
    rw [adelePiFourier_adelePiTensor_prod, adelePiFourier_adelePiTensor_prod _
      fun i z ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K (g i) z,
      adelePiTensor_apply, adelePiTensor_apply, mixedPiFourier_mixedPiFourier]
    simp only [mul_finiteAdeleFourier_mul_finiteAdeleFourier (hg _) (hgc _), Pi.neg_apply,
      AdeleRing.fst_neg, AdeleRing.snd_neg, map_neg, Pi.neg_def]
  | zero => simp
  | add f g hf hg hFf hFg =>
    have hFf' :=
      integrable_of_mem_adelePiSchwartzBruhat (adelePiFourier_mem_adelePiSchwartzBruhat hf)
    have hFg' :=
      integrable_of_mem_adelePiSchwartzBruhat (adelePiFourier_mem_adelePiSchwartzBruhat hg)
    rw [adelePiFourier_add (integrable_of_mem_adelePiSchwartzBruhat hf)
        (integrable_of_mem_adelePiSchwartzBruhat hg), adelePiFourier_add hFf' hFg',
      Pi.add_apply, hFf, hFg, Pi.add_apply]
  | smul c f _ hFf =>
    rw [adelePiFourier_smul, adelePiFourier_smul, Pi.smul_apply, hFf, Pi.smul_apply]

/-! ### A single coordinate -/

open scoped Classical in
/-- **`S(𝔸_K^ι)` for a single coordinate**: for `ι` with one element, `f` read at that coordinate
lies in `S(𝔸_K^ι)` exactly when `f ∈ S(𝔸_K)`. -/
theorem comp_eval_mem_adelePiSchwartzBruhat_iff [Unique ι] {f : 𝔸[K] → ℂ} :
    (fun x : ι → 𝔸[K] ↦ f (x default)) ∈ adelePiSchwartzBruhat K ι ↔
      f ∈ adeleSchwartzBruhat K := by
  let eM := ContinuousLinearEquiv.funUnique ι ℝ (mixedSpace K)
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · suffices h : ∀ F ∈ adelePiSchwartzBruhat K ι, (fun a ↦ F fun _ ↦ a) ∈ adeleSchwartzBruhat K from
      h _ hf
    intro F hF
    rw [adelePiSchwartzBruhat] at hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨φ, g, hg, hgc, rfl⟩ := hF
      convert adeleTensor_mem_adeleSchwartzBruhat (compCLMOfContinuousLinearEquiv ℂ eM.symm φ)
        (hg.comp_continuous (Homeomorph.funUnique ι 𝔸f).symm.continuous)
        (hgc.comp_homeomorph (Homeomorph.funUnique ι 𝔸f).symm) using 1
      ext a
      rw [adelePiTensor_apply, adeleTensor_apply, compCLMOfContinuousLinearEquiv_apply,
        comp_apply, comp_apply]
      exact congr_arg₂ (· * ·) (congrArg φ (funext fun i ↦ by simp [eM]))
        (congrArg g (funext fun i ↦ by simp))
    | zero => exact zero_mem _
    | add F G _ _ hF hG => exact add_mem hF hG
    | smul c F _ hF => exact Submodule.smul_mem _ c hF
  · induction hf using adeleSchwartzBruhat_induction with
    | tensor φ L a hL =>
      convert adelePiTensor_mem_adelePiSchwartzBruhat (compCLMOfContinuousLinearEquiv ℂ eM φ)
        ((L.isLocallyConstant_indicator_sub a).comp_continuous (continuous_apply default))
        ((hL.hasCompactSupport_indicator_sub 1 a).comp_homeomorph (Homeomorph.funUnique ι 𝔸f))
        using 1
      ext x
      simp [eM]
    | zero => exact zero_mem _
    | add f g _ _ hf hg => exact add_mem hf hg
    | smul c f _ hf => exact Submodule.smul_mem _ c hf

/-- For `f ∈ S(𝔸_K^ι)` and a row `v` of an invertible adelic matrix, the function `x ↦ f (x v)` lies
in `S(𝔸_K)`. -/
theorem comp_smul_row_mem_adeleSchwartzBruhat [DecidableEq ι] (g : GL ι 𝔸[K]) (i : ι)
    {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) :
    (fun x : 𝔸[K] ↦ f (x • (g : Matrix ι ι 𝔸[K]).row i)) ∈ adeleSchwartzBruhat K := by
  let T : (Unit → 𝔸[K]) →ₗ[𝔸[K]] (ι → 𝔸[K]) :=
    (LinearMap.toSpanSingleton 𝔸[K] _ ((g : Matrix ι ι 𝔸[K]).row i)).comp (LinearMap.proj ())
  let L : (ι → 𝔸[K]) →ₗ[𝔸[K]] (Unit → 𝔸[K]) :=
    LinearMap.pi fun _ ↦ (LinearMap.proj i).comp (Matrix.toLinearMapRight' (↑g⁻¹ : Matrix ι ι 𝔸[K]))
  have hg : ((g : Matrix ι ι 𝔸[K]).row i ᵥ* (↑g⁻¹ : Matrix ι ι 𝔸[K])) i = 1 := by
    rw [← Matrix.row_mul_eq_vecMul_row, Units.mul_inv, Matrix.row_apply, Matrix.one_apply_eq]
  refine comp_eval_mem_adelePiSchwartzBruhat_iff.1
    (comp_linearMap_mem_adelePiSchwartzBruhat T L (fun x ↦ funext fun u ↦ ?_) hf)
  simp only [T, L, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.toSpanSingleton_apply, Matrix.toLinearMapRight'_apply, Matrix.smul_vecMul,
    Pi.smul_apply, hg, smul_eq_mul, mul_one]

/-- **The transform on `𝔸_K^ι` for a single coordinate**: for `ι` with one element, the transform
of `f` read at that coordinate is the self-dual transform `adeleSelfDualFourier` of `f` read at
that coordinate. No hypothesis on `f` is needed. -/
theorem adelePiFourier_comp_eval [Unique ι] (f : 𝔸[K] → ℂ) (y : ι → 𝔸[K]) :
    adelePiFourier K ι (fun x ↦ f (x default)) y = adeleSelfDualFourier K f (y default) := by
  rw [adelePiFourier_apply, adeleSelfDualFourier_apply,
    ← (measurePreserving_funUnique (adeleSelfDualHaar K) ι).integral_comp']
  simp only [MeasurableEquiv.funUnique_apply, Fintype.sum_unique]
  congr!

end TauCeti.GlobalNumberFields
