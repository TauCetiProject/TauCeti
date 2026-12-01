/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Fourier.Pairing.SelfDual
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.CosetDecomposition
import TauCeti.Topology.Algebra.Support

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

The space is stable under every `𝔸_K`-linear automorphism `T` of `𝔸_K^ι`
(`comp_linearEquiv_mem_adelePiSchwartzBruhat`): since `T` commutes with the idempotents
`(1, 0)` and `(0, 1)` of `𝔸_K`, it is a product of an `ℝ`-linear automorphism of `K_∞^ι` and a
homeomorphism of `𝔸_f^ι`. In particular it is stable under `GL_ι(K)`.

The Fourier transform is `𝓕 f (y) = ∫ ψ (-∑ᵢ xᵢ yᵢ) f (x) dx` (`adelePiFourier`), for the standard
character `ψ` and the product `dx` of the self-dual measures `adeleSelfDualHaar K`. A test function
on `𝔸_f^ι` is a finite sum of products `∏ᵢ gᵢ (xᵢ)` of test functions on `𝔸_f`
(`exists_eq_sum_prod_indicator_finiteAdelicIdeal`), so `S(𝔸_K^ι)` is spanned by the tensors
`φ ⊗ ∏ᵢ gᵢ` (`adelePiSchwartzBruhat_induction`). On such a tensor the transform is
`𝓕_∞ φ ⊗ ∏ᵢ 𝓕_f gᵢ` (`adelePiFourier_adelePiTensor_prod`): the finite part factors over the
coordinates (`integral_fintype_prod_eq_prod`), and the infinite part is the transform
`mixedPiFourier` for the pairing `-∑ᵢ ⟪uᵢ, T vᵢ⟫` (`mixedPiTraceForm`) of
`(ℝ^{r₁} × ℂ^{r₂})^ι`. The product of the measures `μ_∞` there is the self-dual measure
`LinearMap.BilinForm.selfDualMeasure` of that pairing, by its uniqueness
(`LinearMap.BilinForm.eq_selfDualMeasure`) and inversion `mixedSchwartzFourier_mixedSchwartzFourier`
for products in the coordinates. Hence:

* `𝓕` maps `S(𝔸_K^ι)` to itself (`adelePiFourier_mem_adelePiSchwartzBruhat`);
* `𝓕 (𝓕 f) (x) = f (-x)` for `f ∈ S(𝔸_K^ι)` (`adelePiFourier_adelePiFourier`).

## Main definitions

* `TauCeti.GlobalNumberFields.adelePiTensor`: the pure tensor `φ ⊗ g` on `𝔸_K^ι`.
* `TauCeti.GlobalNumberFields.adelePiSchwartzBruhat`: the Schwartz–Bruhat space `S(𝔸_K^ι)`.
* `TauCeti.GlobalNumberFields.mixedPiTraceForm`: the trace pairing on `(ℝ^{r₁} × ℂ^{r₂})^ι`.
* `TauCeti.GlobalNumberFields.mixedPiFourier`: its self-dual transform on Schwartz space.
* `TauCeti.GlobalNumberFields.adelePiFourier`: the self-dual Fourier transform on `𝔸_K^ι`.

## Main results

* `TauCeti.GlobalNumberFields.exists_eq_sum_prod_indicator_finiteAdelicIdeal`: coset expansion of
  a test function on `𝔸_f^ι` in products of coset indicators.
* `TauCeti.GlobalNumberFields.comp_linearEquiv_mem_adelePiSchwartzBruhat`: `S(𝔸_K^ι)` is stable
  under `𝔸_K`-linear isomorphisms `𝔸_K^ι ≃ 𝔸_K^κ`.
* `TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor_prod`: the transform acts factorwise.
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
open scoped NumberField.AdeleRing ENNReal NNReal Topology

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-! ### Test functions on `𝔸_f^ι` -/

/-- **Coset expansion of a test function on `𝔸_f^ι`.** A locally constant compactly supported
function on `𝔸_f^ι` is a finite sum of products `∏ᵢ 1_{yᵢ + tᵢ Ô} (xᵢ)` of indicators of cosets of
adelic ideals, with coefficients its values. -/
theorem exists_eq_sum_prod_indicator_finiteAdelicIdeal {g : (ι → 𝔸f) → ℂ}
    (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ (t : ι → 𝔸fˣ) (s : Finset (ι → 𝔸f)), ∀ x, g x = ∑ y ∈ s,
      g y * ∏ i,
        (finiteAdelicIdeal (toFractionalIdeal (t i)) : Set 𝔸f).indicator 1 (x i - y i) := by
  have hmem : (TauCeti.addRightTranslationStabilizer g : Set (ι → 𝔸f)) ∈ 𝓝 0 :=
    (TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport hg hgc).mem_nhds
      (zero_mem _)
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, -, U, hU, hIU⟩ := hmem
  choose t ht using fun i ↦ exists_finiteAdelicIdeal_subset_of_mem_nhds_zero (hU i)
  let S (i : ι) : AddSubgroup 𝔸f := (finiteAdelicIdeal (toFractionalIdeal (t i))).toAddSubgroup
  let H : OpenAddSubgroup (ι → 𝔸f) :=
    ⟨AddSubgroup.pi univ S, by
      convert isOpen_set_pi finite_univ fun i _ ↦
        isOpen_finiteAdelicIdeal (toFractionalIdeal (t i)) using 1
      ext z
      simp [AddSubgroup.mem_pi, S]⟩
  have hH (z : ι → 𝔸f) : z ∈ H ↔ ∀ i, z i ∈ S i := by
    change z ∈ AddSubgroup.pi univ S ↔ _
    simp [AddSubgroup.mem_pi]
  have hper (x : ι → 𝔸f) (u : ι → 𝔸f) (hu : u ∈ H) : g (x + u) = g x :=
    TauCeti.mem_addRightTranslationStabilizer.mp
      (hIU fun i _ ↦ ht i ((hH u).1 hu i)) x
  have hsupp : IsCompact (support g) :=
    (LocallyConstant.hasCompactSupport_iff_isCompact_support (f := ⟨g, hg⟩)).mp hgc
  obtain ⟨s, -, -, hs⟩ := H.exists_eq_sum_indicator_sub_mem (fun x _ u hu ↦ hper x u hu)
    (ContinuousMap.id _) (fun x ↦ by simp) (by simpa using hsupp)
  refine ⟨t, s, fun x ↦ (hs x).trans (Finset.sum_congr rfl fun y _ ↦ ?_)⟩
  split_ifs with hxy
  · rw [Finset.prod_eq_one fun i _ ↦ indicator_of_mem ((hH _).1 hxy i) _, mul_one]
  · obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hxy ((hH _).2 h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), mul_zero]

/-- A product `∏ᵢ gᵢ (xᵢ)` of locally constant functions on `𝔸_f` is locally constant. -/
private theorem isLocallyConstant_prod {g : ι → 𝔸f → ℂ} (hg : ∀ i, IsLocallyConstant (g i)) :
    IsLocallyConstant fun b : ι → 𝔸f ↦ ∏ i, g i (b i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact IsLocallyConstant.const 1
  | insert i s _ h =>
    simp only [Finset.prod_insert ‹_›]
    exact ((hg i).comp_continuous (continuous_apply i)).mul h

/-- A product `∏ᵢ gᵢ (xᵢ)` of compactly supported functions on `𝔸_f` has compact support. -/
private theorem hasCompactSupport_prod {g : ι → 𝔸f → ℂ} (hgc : ∀ i, HasCompactSupport (g i)) :
    HasCompactSupport fun b : ι → 𝔸f ↦ ∏ i, g i (b i) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun i ↦ hgc i) fun b hb ↦ ?_
  simp only [mem_pi, mem_univ, true_implies, not_forall] at hb
  obtain ⟨i, hi⟩ := hb
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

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
    adelePiTensor K φ g ∈ adelePiSchwartzBruhat K ι :=
  Submodule.subset_span ⟨φ, g, hg, hgc, rfl⟩

open scoped Classical in
/-- A pure tensor with a product of test functions on `𝔸_f` is Schwartz–Bruhat. -/
theorem adelePiTensor_prod_mem_adelePiSchwartzBruhat (φ : 𝓢(ι → mixedSpace K, ℂ))
    {g : ι → 𝔸f → ℂ} (hg : ∀ i, IsLocallyConstant (g i)) (hgc : ∀ i, HasCompactSupport (g i)) :
    adelePiTensor K φ (fun b ↦ ∏ i, g i (b i)) ∈ adelePiSchwartzBruhat K ι :=
  adelePiTensor_mem_adelePiSchwartzBruhat φ (isLocallyConstant_prod hg) (hasCompactSupport_prod hgc)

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

/-! ### Invariance under `𝔸_K`-linear isomorphisms -/

/-- The point of `𝔸_K^ι` with infinite components `u`, read through the mixed space, and finite
components `0`. -/
private def infLift (u : ι → mixedSpace K) : ι → 𝔸[K] :=
  fun i ↦ ((((eMixed).symm (u i) : InfiniteAdeleRing K), (0 : 𝔸f)) : InfiniteAdeleRing K × 𝔸f)

/-- The point of `𝔸_K^ι` with infinite components `0` and finite components `v`. -/
private def finLift (v : ι → 𝔸f) : ι → 𝔸[K] :=
  fun i ↦ (((0 : InfiniteAdeleRing K), v i) : InfiniteAdeleRing K × 𝔸f)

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
    rw [show (infLift 0 : ι → 𝔸[K]) = 0 from funext fun i ↦
      Prod.ext (map_zero (eMixed).symm) rfl, map_zero]
    exact map_zero eMixed
  map_add' u v := by
    have h (i : ι) : infLift (u + v) i = infLift u i + infLift v i :=
      Prod.ext
        ((map_add (eMixed).symm _ _).trans (AdeleRing.fst_add (infLift u i) (infLift v i)).symm)
        ((add_zero 0).symm.trans (AdeleRing.snd_add (infLift u i) (infLift v i)).symm)
    funext k
    rw [show infLift (u + v) = infLift u + infLift v from funext h, map_add]
    exact (congrArg eMixed (AdeleRing.fst_add (T (infLift u) k) (T (infLift v) k))).trans
      (map_add eMixed _ _)

omit [Fintype ι] [Fintype κ] in
private theorem infPart_apply (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (x : ι → 𝔸[K]) :
    infPart T (fun i ↦ eMixed (x i).1) = fun k ↦ eMixed (T x k).1 := by
  funext k
  rw [fst_apply_eq T x k]
  rfl

omit [Fintype ι] [Fintype κ] in
private theorem continuous_infPart [Finite ι] (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) :
    Continuous (infPart T) := by
  have hlift : Continuous (infLift (K := K) (ι := ι)) := continuous_pi fun i ↦
    (Continuous.prodMk ((eMixed).symm.continuous.comp (continuous_apply i)) continuous_const :
      Continuous fun u : ι → mixedSpace K ↦
        ((((eMixed).symm (u i) : InfiniteAdeleRing K), (0 : 𝔸f)) : InfiniteAdeleRing K × 𝔸f))
  exact continuous_pi fun k ↦ (eMixed).continuous.comp (continuous_fst.comp
    ((continuous_apply k).comp ((IsModuleTopology.continuous_of_linearMap T).comp hlift)))

omit [Fintype ι] [Fintype κ] in
private theorem infPart_symm_infPart (T : (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (κ → 𝔸[K]))
    (u : ι → mixedSpace K) : infPart T.symm.toLinearMap (infPart T.toLinearMap u) = u := by
  have hu : (fun i ↦ eMixed (infLift (K := K) u i).1) = u :=
    funext fun i ↦ (eMixed).apply_symm_apply (u i)
  conv_lhs => rw [← hu, infPart_apply, infPart_apply]
  simpa using hu

/-- The infinite part of an `𝔸_K`-linear isomorphism `𝔸_K^ι ≃ 𝔸_K^κ`, as a real linear
isomorphism of the mixed spaces. -/
private def infEquiv (T : (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (κ → 𝔸[K])) :
    (ι → mixedSpace K) ≃L[ℝ] (κ → mixedSpace K) :=
  .ofContinuousLinearMap ((infPart T.toLinearMap).toRealLinearMap (continuous_infPart _))
    ((infPart T.symm.toLinearMap).toRealLinearMap (continuous_infPart _))
    (ContinuousLinearMap.ext fun u ↦ by simpa using infPart_symm_infPart T.symm u)
    (ContinuousLinearMap.ext fun u ↦ infPart_symm_infPart T u)

private theorem infEquiv_apply (T : (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (κ → 𝔸[K])) (x : ι → 𝔸[K]) :
    infEquiv T (fun i ↦ eMixed (x i).1) = fun k ↦ eMixed (T x k).1 :=
  infPart_apply T.toLinearMap x

/-- The finite part of an `𝔸_K`-linear map `𝔸_K^ι → 𝔸_K^κ`. -/
private def finPart (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (v : ι → 𝔸f) : κ → 𝔸f :=
  fun k ↦ (T (finLift v) k).2

omit [Fintype ι] [Fintype κ] in
private theorem finPart_apply (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) (x : ι → 𝔸[K]) :
    finPart T (fun i ↦ (x i).2) = fun k ↦ (T x k).2 := by
  funext k
  rw [snd_apply_eq T x k]
  rfl

omit [Fintype ι] [Fintype κ] in
private theorem continuous_finPart [Finite ι] (T : (ι → 𝔸[K]) →ₗ[𝔸[K]] (κ → 𝔸[K])) :
    Continuous (finPart T) := by
  have hlift : Continuous (finLift (K := K) (ι := ι)) := continuous_pi fun i ↦
    (Continuous.prodMk continuous_const (continuous_apply i) :
      Continuous fun v : ι → 𝔸f ↦
        (((0 : InfiniteAdeleRing K), v i) : InfiniteAdeleRing K × 𝔸f))
  exact continuous_pi fun k ↦ continuous_snd.comp ((continuous_apply k).comp
    ((IsModuleTopology.continuous_of_linearMap T).comp hlift))

omit [Fintype ι] [Fintype κ] in
private theorem finPart_symm_finPart (T : (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (κ → 𝔸[K]))
    (v : ι → 𝔸f) : finPart T.symm.toLinearMap (finPart T.toLinearMap v) = v := by
  have hv : (fun i ↦ (finLift (K := K) v i).2) = v := rfl
  conv_lhs => rw [← hv, finPart_apply, finPart_apply]
  simp [finLift]

/-- The finite part of an `𝔸_K`-linear isomorphism `𝔸_K^ι ≃ 𝔸_K^κ`, as a homeomorphism. -/
private def finHomeomorph (T : (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (κ → 𝔸[K])) : (ι → 𝔸f) ≃ₜ (κ → 𝔸f) where
  toFun := finPart T.toLinearMap
  invFun := finPart T.symm.toLinearMap
  left_inv := finPart_symm_finPart T
  right_inv v := by simpa using finPart_symm_finPart T.symm v
  continuous_toFun := continuous_finPart _
  continuous_invFun := continuous_finPart _

private theorem finHomeomorph_apply (T : (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (κ → 𝔸[K])) (v : ι → 𝔸f) :
    finHomeomorph T v = finPart T.toLinearMap v :=
  rfl

open scoped Classical in
/-- **`S(𝔸_K^ι)` is stable under `𝔸_K`-linear isomorphisms**: for `T : 𝔸_K^ι ≃ 𝔸_K^κ` and
`f ∈ S(𝔸_K^κ)`, `f ∘ T ∈ S(𝔸_K^ι)`. The map `T` is the product of a real linear isomorphism of
the infinite parts and a homeomorphism of the finite parts, so it carries `φ ⊗ g` to
`(φ ∘ T_∞) ⊗ (g ∘ T_f)`. In particular `S(𝔸_K^ι)` is stable under `GL_ι(K)`. -/
theorem comp_linearEquiv_mem_adelePiSchwartzBruhat (T : (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (κ → 𝔸[K]))
    {f : (κ → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K κ) :
    f ∘ T ∈ adelePiSchwartzBruhat K ι := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨φ, g, hg, hgc, rfl⟩ := hf
    convert adelePiTensor_mem_adelePiSchwartzBruhat (compCLMOfContinuousLinearEquiv ℂ
      (infEquiv T) φ) (hg.comp_continuous (finHomeomorph T).continuous)
      (hgc.comp_homeomorph (finHomeomorph T)) using 1
    funext x
    simp only [comp_apply, adelePiTensor_apply, compCLMOfContinuousLinearEquiv_apply,
      infEquiv_apply, finHomeomorph_apply]
    exact congrArg _ (congrArg g (finPart_apply T.toLinearMap x).symm)
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

/-! ### The archimedean transform in the coordinates -/

omit [Fintype ι] in
/-- `(ℝ^{r₁} × ℂ^{r₂})^ι` is a Borel space. Instance search does not find this through the norm
topology of `(ℝ^{r₁} × ℂ^{r₂})^ι` within its default size limit. -/
private theorem borelSpace_pi_mixedSpace [Countable ι] : BorelSpace (ι → mixedSpace K) :=
  Pi.borelSpace

attribute [local instance] borelSpace_pi_mixedSpace

open scoped Classical in
variable (K ι) in
/-- **The trace pairing on `(ℝ^{r₁} × ℂ^{r₂})^ι`**, with the sign of the standard character:
`(u, v) ↦ -∑ᵢ ⟪uᵢ, T vᵢ⟫`, where `T = traceToEuclidean K`, so that `⟪u, T v⟫` is the trace of the
product `u v` (`infiniteAdeleTrace_mul`). With it `ψ_∞ (-∑ᵢ xᵢ yᵢ) = 𝐞 (-B (x, y))`. -/
def mixedPiTraceForm : LinearMap.BilinForm ℝ (ι → mixedSpace K) :=
  -∑ i, ((mixedInnerBilin K).compl₂ (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K)).compl₁₂
    (LinearMap.proj i) (LinearMap.proj i)

open scoped Classical in
theorem mixedPiTraceForm_apply (u v : ι → mixedSpace K) :
    mixedPiTraceForm K ι u v = -∑ i, mixedInner K (u i) (traceToEuclidean K (v i)) := by
  simp [mixedPiTraceForm, mixedInnerBilin_apply]

open scoped Classical in
/-- The trace pairing is symmetric. -/
theorem mixedPiTraceForm_isSymm : (mixedPiTraceForm K ι).IsSymm :=
  ⟨fun u v ↦ by simp only [mixedPiTraceForm_apply, mixedInner_traceToEuclidean_comm (u _)]⟩

open scoped Classical in
/-- The trace pairing is nondegenerate: `B (u, T⁻¹ u) = -∑ᵢ ⟪uᵢ, uᵢ⟫`. -/
theorem mixedPiTraceForm_nondegenerate : (mixedPiTraceForm K ι).Nondegenerate := by
  refine (mixedPiTraceForm_isSymm (K := K) (ι := ι)).isRefl.nondegenerate_iff_separatingLeft.2
    fun u hu ↦ funext fun i ↦ ?_
  have h := hu fun i ↦ (traceToEuclidean K).symm (u i)
  simp only [mixedPiTraceForm_apply, ContinuousLinearEquiv.apply_symm_apply, neg_eq_zero] at h
  by_contra hi
  exact (Finset.sum_pos' (fun j _ ↦ mixedInner_self_nonneg K (u j))
    ⟨i, Finset.mem_univ i, mixedInner_self_pos K hi⟩).ne' h

open scoped Classical in
variable (K ι) in
/-- **The archimedean transform in the coordinates**: the transform
`φ ↦ (v ↦ ∫ 𝐞 (-B (u, v)) φ u du)` of Schwartz functions on `(ℝ^{r₁} × ℂ^{r₂})^ι` for the trace
pairing `B = mixedPiTraceForm K ι` and its self-dual measure. That measure is the product of the
measures `μ_∞` of the coordinates (`integral_pi_infiniteAdeleHaar`). -/
def mixedPiFourier : 𝓢(ι → mixedSpace K, ℂ) →L[ℂ] 𝓢(ι → mixedSpace K, ℂ) :=
  LinearMap.BilinForm.fourierTransformCLM (mixedPiTraceForm_nondegenerate (K := K) (ι := ι))

open scoped Classical in
/-- **Fourier inversion for `mixedPiFourier`**: `𝓕 (𝓕 φ) (u) = φ (-u)`, since the trace pairing
is symmetric. -/
theorem mixedPiFourier_mixedPiFourier (φ : 𝓢(ι → mixedSpace K, ℂ)) (u : ι → mixedSpace K) :
    mixedPiFourier K ι (mixedPiFourier K ι φ) u = φ (-u) :=
  LinearMap.BilinForm.fourierTransformCLM_fourierTransformCLM mixedPiTraceForm_nondegenerate
    (τ := id)
    (mixedPiTraceForm_isSymm (K := K) (ι := ι)).eq φ u

open scoped Classical in
variable (K) in
/-- The measure `μ_∞` of the infinite adeles, read on the mixed space. -/
private def mixedHaar : Measure (mixedSpace K) :=
  (infiniteAdeleHaar K).map eMixed

open scoped Classical in
private instance : (mixedHaar K).IsAddHaarMeasure :=
  ContinuousAddEquiv.isAddHaarMeasure_map _ _

open scoped Classical in
private theorem measurePreserving_mixedHaar :
    MeasurePreserving eMixed (infiniteAdeleHaar K) (mixedHaar K) :=
  ⟨(eMixed).continuous.measurable, rfl⟩

open scoped Classical in
/-- `mixedSchwartzFourier` is the transform for `ψ_∞` and `μ_∞`, read on the mixed space. -/
private theorem mixedSchwartzFourier_eq_integral (φ : 𝓢(mixedSpace K, ℂ)) (v : mixedSpace K) :
    mixedSchwartzFourier K φ v =
      ∫ u, Real.fourierChar (mixedInner K u (traceToEuclidean K v)) • φ u ∂mixedHaar K := by
  have h := infiniteAdeleFourier_comp_continuousAddEquivMixedSpace φ ((eMixed).symm v)
  rw [ContinuousAddEquiv.apply_symm_apply, infiniteAdeleFourier_apply] at h
  rw [← h, ← measurePreserving_mixedHaar.integral_comp (eMixed).toHomeomorph.measurableEmbedding]
  simp only [infiniteAdeleAddChar_neg_mul, ContinuousAddEquiv.apply_symm_apply]

open scoped Classical in
/-- The transform for the trace pairing and the product measure of a product of Schwartz functions
in the coordinates is the product of the transforms `mixedSchwartzFourier`. -/
private theorem fourierIntegral_pi_mixedHaar_prod (φ : ι → 𝓢(mixedSpace K, ℂ))
    (v : ι → mixedSpace K) :
    VectorFourier.fourierIntegral Real.fourierChar (Measure.pi fun _ : ι ↦ mixedHaar K)
        (mixedPiTraceForm K ι) (fun u ↦ ∏ i, φ i (u i)) v =
      ∏ i, mixedSchwartzFourier K (φ i) (v i) := by
  simp only [VectorFourier.fourierIntegral, mixedPiTraceForm_apply, neg_neg,
    AddChar.map_sum_eq_prod, mixedSchwartzFourier_eq_integral]
  rw [← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [Finset.prod_mul_distrib]
  exact congrArg (· * _) (map_prod Circle.coeHom _ _)

open scoped Classical in
/-- A Schwartz function on the mixed space not vanishing at `0`. -/
private theorem exists_schwartzMap_ne_zero : ∃ φ : 𝓢(mixedSpace K, ℂ), φ 0 ≠ 0 := by
  obtain ⟨u, -, hu, hsm, -, hu0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Filter.univ_mem (f := 𝓝 (0 : mixedSpace K)))
  refine ⟨(hu.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hsm), ?_⟩
  simp [hu0]

open scoped Classical in
/-- **The product of the measures `μ_∞` is self-dual for the trace pairing**, by uniqueness of the
self-dual measure and inversion for a product in the coordinates. -/
private theorem pi_mixedHaar_eq_selfDualMeasure :
    Measure.pi (fun _ : ι ↦ mixedHaar K) = (mixedPiTraceForm K ι).selfDualMeasure := by
  have : MeasurableAdd (mixedSpace K) := inferInstance
  have : (Measure.pi fun _ : ι ↦ mixedHaar K).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨φ, hφ⟩ := exists_schwartzMap_ne_zero (K := K)
  have hflip : (mixedPiTraceForm K ι).flip = mixedPiTraceForm K ι :=
    LinearMap.ext₂ fun u v ↦ ((mixedPiTraceForm_isSymm (K := K) (ι := ι)).eq v u)
  have hF := funext (fourierIntegral_pi_mixedHaar_prod (K := K) (ι := ι) fun _ ↦ φ)
  refine LinearMap.BilinForm.eq_selfDualMeasure (mixedPiTraceForm_nondegenerate (K := K) (ι := ι))
    _ (f := fun u ↦ ∏ i, φ (u i)) (x := 0) (Integrable.fintype_prod fun _ ↦ φ.integrable) ?_
    (continuous_finsetProd _ fun i _ ↦ φ.continuous.comp (continuous_apply i)).continuousAt ?_ ?_
  · rw [hF]
    exact Integrable.fintype_prod fun _ ↦ (mixedSchwartzFourier K φ).integrable
  · simp only [neg_zero, Pi.zero_apply]
    exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ hφ
  · rw [hF, hflip, fourierIntegral_pi_mixedHaar_prod]
    simp [mixedSchwartzFourier_mixedSchwartzFourier]

open scoped Classical in
/-- **The archimedean part of the transform on `𝔸_K^ι`**: for `φ` Schwartz on
`(ℝ^{r₁} × ℂ^{r₂})^ι`, the integral over `K_∞^ι` of `ψ_∞ (-∑ᵢ xᵢ yᵢ) φ (x)` for the product of the
measures `μ_∞` is `mixedPiFourier K ι φ (y)`. -/
theorem integral_pi_infiniteAdeleHaar (φ : 𝓢(ι → mixedSpace K, ℂ)) (y : ι → InfiniteAdeleRing K) :
    ∫ x, (∏ i, infiniteAdeleAddChar K (-(x i * y i))) • φ (fun i ↦ eMixed (x i))
        ∂Measure.pi (fun _ : ι ↦ infiniteAdeleHaar K) =
      mixedPiFourier K ι φ (fun i ↦ eMixed (y i)) := by
  have he := measurePreserving_pi _ _ fun _ : ι ↦ measurePreserving_mixedHaar (K := K)
  have hemb : MeasurableEmbedding fun (x : ι → InfiniteAdeleRing K) i ↦ eMixed (x i) :=
    (Homeomorph.piCongrRight fun _ : ι ↦ (eMixed).toHomeomorph).measurableEmbedding
  rw [mixedPiFourier,
    LinearMap.BilinForm.coe_fourierTransformCLM (mixedPiTraceForm_nondegenerate (K := K) (ι := ι)),
    ← pi_mixedHaar_eq_selfDualMeasure, VectorFourier.fourierIntegral, ← he.integral_comp hemb]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [infiniteAdeleAddChar_neg_mul, mixedPiTraceForm_apply, neg_neg,
    AddChar.map_sum_eq_prod]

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
      ∫ x, adeleAddChar K (-∑ i, x i * y i) • f x ∂Measure.pi fun _ : ι ↦ adeleSelfDualHaar K :=
  (rfl)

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

/-- The finite part of the self-dual measure gives `|d_K|^(-1/2)` times `finiteAdeleFourier`. -/
private theorem integral_finiteAdeleSelfDualHaar (g : 𝔸f → ℂ) (y : 𝔸f) :
    ∫ x, finiteAdeleAddChar K (-(x * y)) • g x ∂finiteAdeleSelfDualHaar K =
      (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K g y := by
  have h : (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℝ) = (√|(discr K : ℝ)|)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  rw [finiteAdeleSelfDualHaar_eq_smul, integral_smul_nnreal_measure, finiteAdeleFourier_apply,
    NNReal.smul_def, h, Complex.real_smul]

/-- Splitting `𝔸_K^ι` into `K_∞^ι × 𝔸_f^ι` carries the product of the self-dual measures to the
product of the measures `μ_∞` times the product of the finite self-dual measures. -/
private theorem measurePreserving_arrowProdEquivProdArrow_adele :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeleRing K) 𝔸f ι)
      (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K)
      ((Measure.pi fun _ : ι ↦ infiniteAdeleHaar K).prod
        (Measure.pi fun _ : ι ↦ finiteAdeleSelfDualHaar K)) := by
  simp_rw [adeleSelfDualHaar_def]
  exact measurePreserving_arrowProdEquivProdArrow _ _ _ _ _

/-- The coercion of a finite product of points of the circle. -/
private theorem coe_prod_circle (s : ι → Circle) : ((∏ i, s i : Circle) : ℂ) = ∏ i, (s i : ℂ) :=
  map_prod Circle.coeHom s Finset.univ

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
/-- **The transform on `𝔸_K^ι` acts factorwise**: the transform of `φ ⊗ ∏ᵢ gᵢ` is
`mixedPiFourier K ι φ ⊗ ∏ᵢ |d_K|^(-1/2) 𝓕_f gᵢ`. No hypothesis on the `gᵢ` is needed. -/
theorem adelePiFourier_adelePiTensor_prod (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : ι → 𝔸f → ℂ) :
    adelePiFourier K ι (adelePiTensor K φ fun b ↦ ∏ i, g i (b i)) =
      adelePiTensor K (mixedPiFourier K ι φ) fun b ↦
        ∏ i, (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K (g i) (b i) := by
  funext y
  let F (a : ι → InfiniteAdeleRing K) : ℂ :=
    (∏ i, infiniteAdeleAddChar K (-(a i * (y i).1))) • φ fun i ↦ eMixed (a i)
  let G (b : ι → 𝔸f) : ℂ := ∏ i, finiteAdeleAddChar K (-(b i * (y i).2)) • g i (b i)
  have he := measurePreserving_arrowProdEquivProdArrow_adele (K := K) (ι := ι)
  have hint (x : ι → 𝔸[K]) : adeleAddChar K (-∑ i, x i * y i) •
      adelePiTensor K φ (fun b ↦ ∏ i, g i (b i)) x = F (fun i ↦ (x i).1) * G fun i ↦ (x i).2 := by
    simp only [adeleAddChar_neg_sum_mul, adelePiTensor_apply, F, G, Circle.smul_def,
      smul_eq_mul, Circle.coe_mul, Finset.prod_mul_distrib, coe_prod_circle]
    ring
  calc adelePiFourier K ι (adelePiTensor K φ fun b ↦ ∏ i, g i (b i)) y
      = ∫ x : ι → InfiniteAdeleRing K × 𝔸f, F (fun i ↦ (x i).1) * G (fun i ↦ (x i).2)
          ∂Measure.pi fun _ ↦ adeleSelfDualHaar K := by
        rw [adelePiFourier_apply]
        exact integral_congr_ae (ae_of_all _ hint)
    _ = ∫ p, F p.1 * G p.2 ∂(Measure.pi fun _ : ι ↦ infiniteAdeleHaar K).prod
          (Measure.pi fun _ : ι ↦ finiteAdeleSelfDualHaar K) :=
        he.integral_comp' fun p ↦ F p.1 * G p.2
    _ = _ := by
        rw [integral_prod_mul, integral_pi_infiniteAdeleHaar, integral_fintype_prod_eq_prod
          (fun i z ↦ finiteAdeleAddChar K (-(z * (y i).2)) • g i z)]
        simp only [integral_finiteAdeleSelfDualHaar, adelePiTensor_apply]

open scoped Classical in
/-- A Schwartz function on `(ℝ^{r₁} × ℂ^{r₂})^ι`, read on `K_∞^ι`, is integrable for the product of
the measures `μ_∞`. -/
private theorem integrable_pi_infiniteAdeleHaar (φ : 𝓢(ι → mixedSpace K, ℂ)) :
    Integrable (fun a : ι → InfiniteAdeleRing K ↦ φ fun i ↦ eMixed (a i))
      (Measure.pi fun _ : ι ↦ infiniteAdeleHaar K) := by
  have : MeasurableAdd (mixedSpace K) := inferInstance
  have : (Measure.pi fun _ : ι ↦ mixedHaar K).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have he := measurePreserving_pi _ _ fun _ : ι ↦ measurePreserving_mixedHaar (K := K)
  have hemb : MeasurableEmbedding fun (x : ι → InfiniteAdeleRing K) i ↦ eMixed (x i) :=
    (Homeomorph.piCongrRight fun _ : ι ↦ (eMixed).toHomeomorph).measurableEmbedding
  exact (he.integrable_comp_emb hemb).2 φ.integrable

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
    exact (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      ((integrable_pi_infiniteAdeleHaar φ).mul_prod hG)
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
/-- Fourier inversion for the finite self-dual transform, in the form produced by
`adelePiFourier_adelePiTensor_prod`. -/
private theorem finiteAdeleFourier_selfDual {g : 𝔸f → ℂ} (hg : IsLocallyConstant g)
    (hgc : HasCompactSupport g) (z : 𝔸f) :
    (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K
      (fun w ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K g w) z = g (-z) := by
  have hs := (sqrt_abs_cast_discr_pos K).ne'
  have hsq : (√|(discr K : ℝ)|)⁻¹ * (√|(discr K : ℝ)|)⁻¹ * |(discr K : ℝ)| = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _), inv_mul_cancel₀ (by simpa using hs)]
  rw [show (fun w ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K g w) =
      (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) • finiteAdeleFourier K g from rfl, finiteAdeleFourier_smul,
    Pi.smul_apply, finiteAdeleFourier_finiteAdeleFourier hg hgc, smul_eq_mul, Complex.real_smul,
    ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hsq, Complex.ofReal_one,
    one_mul]

open scoped Classical in
/-- **Fourier inversion on `S(𝔸_K^ι)`**: `𝓕 (𝓕 f) (x) = f (-x)` for the self-dual transform. -/
theorem adelePiFourier_adelePiFourier {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (x : ι → 𝔸[K]) : adelePiFourier K ι (adelePiFourier K ι f) x = f (-x) := by
  induction hf using adelePiSchwartzBruhat_induction generalizing x with
  | tensor φ g hg hgc =>
    rw [adelePiFourier_adelePiTensor_prod, adelePiFourier_adelePiTensor_prod _
      fun i z ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K (g i) z,
      adelePiTensor_apply, adelePiTensor_apply, mixedPiFourier_mixedPiFourier]
    simp only [finiteAdeleFourier_selfDual (hg _) (hgc _), Pi.neg_apply, AdeleRing.fst_neg,
      AdeleRing.snd_neg, map_neg]
    rfl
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

end TauCeti.GlobalNumberFields
