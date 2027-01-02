/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Sets.Compacts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Families of maps that are `C^n` in a parameter, uniformly on compact sets

Let `f : P → X → V` be a family of maps from a topological space `X` to a normed space `V`,
depending on a parameter `p` in a normed space `P`. It is **`C^n` in the parameter, uniformly on
compact subsets** of `Ω ⊆ X`, for `p ∈ S`, if for every compact `K ⊆ Ω` the restrictions `f p|_K`
form a `C^n` map from `S` to the Banach space `C(K, V)` (`TauCeti.ContDiffOnCompacts`). Families
obtained from the implicit function theorem in a space of functions have this property. In contrast
with joint `C^n` regularity on `S × Ω`, no regularity in the variable of `X` is involved beyond
continuity.

At each point of `Ω` such a family is a `C^n` function of the parameter
(`TauCeti.ContDiffOnCompacts.contDiffOn_apply`). The converse descriptions need compact
neighbourhoods inside `Ω`, so for the rest of this paragraph let `Ω` be open in a locally compact
Hausdorff space `X`; weakly locally compact and R1 is enough. For `n = 0` the property is then joint
continuity on `S × Ω` (`TauCeti.contDiffOnCompacts_zero_iff`). For `S` open in a finite-dimensional
space of parameters over `ℝ` or `ℂ`, the family is `C^(n+1)` if and only if each `f p`, `p ∈ S`, is
continuous on `Ω`, the family is differentiable in the parameter at each point of `S × Ω`, and its
derivatives form a `C^n` family (`TauCeti.contDiffOnCompacts_succ_iff`). So the property then says
that the parameter derivatives of orders at most `n` exist and are jointly continuous, but the
formulation in `C(K, V)` makes the calculus of `C^n` maps between normed spaces available.

## Main definitions and results

* `TauCeti.ContDiffOnCompacts`: a family is `C^n` in the parameter, uniformly on compact sets.
* `TauCeti.ContDiffOnCompacts.contDiffOn_apply`: the values of a `C^n` family at a point of `Ω` are
  a `C^n` function of the parameter.
* `TauCeti.contDiffOnCompacts_zero_iff`: for `Ω` open in a locally compact Hausdorff space, the case
  `n = 0` is joint continuity.
* `TauCeti.contDiffOnCompacts_clm_apply`: over a complete field, a family of linear maps on a
  finite-dimensional space is `C^n` if and only if all its evaluations are.
* `TauCeti.contDiffOnCompacts_succ_iff`: over `ℝ` or `ℂ`, for `S` and `Ω` open, the recursive
  description by derivatives in the parameter.
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {P P' X E V V' : Type*}
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup P'] [NormedSpace 𝕜 P']
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup V'] [NormedSpace 𝕜 V']
  {f g : P → X → V} {S : Set P} {Ω : Set X} {n m : ℕ∞ω}

variable (𝕜) in
/-- A family of maps `f p : X → V` is **`C^n` in the parameter `p ∈ S`, uniformly on compact
subsets of `Ω`**, if for every compact `K ⊆ Ω` the restrictions of the `f p` to `K` form a `C^n` map
from `S` to `C(K, V)` with the uniform norm. -/
def ContDiffOnCompacts (n : ℕ∞ω) (f : P → X → V) (S : Set P) (Ω : Set X) : Prop :=
  ∀ K : Compacts X, (K : Set X) ⊆ Ω → ∃ U : P → C(K, V), ContDiffOn 𝕜 n U S ∧
    ∀ p ∈ S, ∀ z : K, U p z = f p z

/-- The definition of `TauCeti.ContDiffOnCompacts`. -/
theorem contDiffOnCompacts_iff : ContDiffOnCompacts 𝕜 n f S Ω ↔ ∀ K : Compacts X, (K : Set X) ⊆ Ω →
    ∃ U : P → C(K, V), ContDiffOn 𝕜 n U S ∧ ∀ p ∈ S, ∀ z : K, U p z = f p z :=
  .rfl

namespace ContDiffOnCompacts

theorem of_le (h : ContDiffOnCompacts 𝕜 n f S Ω) (hmn : m ≤ n) : ContDiffOnCompacts 𝕜 m f S Ω :=
  fun K hK ↦ (h K hK).imp fun _ hU ↦ ⟨hU.1.of_le hmn, hU.2⟩

theorem mono (h : ContDiffOnCompacts 𝕜 n f S Ω) {S' : Set P} {Ω' : Set X} (hS : S' ⊆ S)
    (hΩ : Ω' ⊆ Ω) : ContDiffOnCompacts 𝕜 n f S' Ω' :=
  fun K hK ↦ (h K (hK.trans hΩ)).imp fun _ hU ↦ ⟨hU.1.mono hS, fun p hp ↦ hU.2 p (hS hp)⟩

theorem congr (h : ContDiffOnCompacts 𝕜 n f S Ω) (hfg : ∀ p ∈ S, ∀ z ∈ Ω, g p z = f p z) :
    ContDiffOnCompacts 𝕜 n g S Ω :=
  fun K hK ↦ (h K hK).imp fun _ hU ↦
    ⟨hU.1, fun p hp z ↦ (hU.2 p hp z).trans (hfg p hp z (hK z.property)).symm⟩

/-- At each point of `Ω`, a `C^n` family is a `C^n` function of the parameter. -/
theorem contDiffOn_apply (h : ContDiffOnCompacts 𝕜 n f S Ω) {z : X} (hz : z ∈ Ω) :
    ContDiffOn 𝕜 n (f · z) S := by
  obtain ⟨U, hU, hUf⟩ := h ⟨{z}, isCompact_singleton⟩ (singleton_subset_iff.2 hz)
  let z' : (⟨{z}, isCompact_singleton⟩ : Compacts X) := ⟨z, mem_singleton z⟩
  exact (hU.continuousLinearMap_comp (ContinuousMap.evalCLM 𝕜 z' : _ →L[𝕜] V)).congr
    fun p hp ↦ (hUf p hp z').symm

/-- Reparametrizing a family by a `C^n` map of the parameters. -/
theorem comp (h : ContDiffOnCompacts 𝕜 n f S Ω) {φ : P' → P} {S' : Set P'}
    (hφ : ContDiffOn 𝕜 n φ S') (hS : MapsTo φ S' S) :
    ContDiffOnCompacts 𝕜 n (fun p ↦ f (φ p)) S' Ω := fun K hK ↦ by
  obtain ⟨U, hU, hUf⟩ := h K hK
  exact ⟨U ∘ φ, hU.comp hφ hS, fun p hp ↦ hUf _ (hS hp)⟩

/-- Reparametrizing the maps of a family by a fixed continuous map `φ`. -/
theorem comp_right {Y : Type*} [TopologicalSpace Y] (h : ContDiffOnCompacts 𝕜 n f S Ω) {φ : Y → X}
    {Ω' : Set Y} (hφ : ContinuousOn φ Ω') (hΩ : MapsTo φ Ω' Ω) :
    ContDiffOnCompacts 𝕜 n (fun p y ↦ f p (φ y)) S Ω' := fun K hK ↦ by
  obtain ⟨U, hU, hUf⟩ := h ⟨φ '' K, K.isCompact.image_of_continuousOn (hφ.mono hK)⟩
    ((image_mono hK).trans hΩ.image_subset)
  let φK : C(K, (⟨φ '' K, K.isCompact.image_of_continuousOn (hφ.mono hK)⟩ : Compacts X)) :=
    ⟨fun y ↦ ⟨φ y, mem_image_of_mem φ y.property⟩, (hφ.mono hK).domRestrict.subtype_mk _⟩
  exact ⟨fun p ↦ ContinuousMap.compCLM 𝕜 V φK (U p),
    (ContinuousMap.compCLM 𝕜 V φK).contDiff.comp_contDiffOn hU, fun p hp y ↦ hUf p hp (φK y)⟩

/-- A family that does not depend on the point is `C^n` if it is a `C^n` function of the
parameter. -/
theorem const_right_of_contDiffOn {c : P → V} (hc : ContDiffOn 𝕜 n c S) :
    ContDiffOnCompacts 𝕜 n (fun p (_ : X) ↦ c p) S Ω := fun K _ ↦
  ⟨fun p ↦ ContinuousLinearMap.const 𝕜 K (c p),
    (ContinuousLinearMap.const 𝕜 K : V →L[𝕜] C(K, V)).contDiff.comp_contDiffOn hc,
    fun _ _ _ ↦ rfl⟩

/-- Applying a continuous linear map to the values of a family. -/
theorem continuousLinearMap_comp (h : ContDiffOnCompacts 𝕜 n f S Ω) (L : V →L[𝕜] V') :
    ContDiffOnCompacts 𝕜 n (fun p z ↦ L (f p z)) S Ω := fun K hK ↦ by
  obtain ⟨U, hU, hUf⟩ := h K hK
  exact ⟨fun p ↦ L.compLeftContinuous 𝕜 K (U p),
    (L.compLeftContinuous 𝕜 K).contDiff.comp_contDiffOn hU,
    fun p hp z ↦ congrArg L (hUf p hp z)⟩

theorem add (hf : ContDiffOnCompacts 𝕜 n f S Ω) (hg : ContDiffOnCompacts 𝕜 n g S Ω) :
    ContDiffOnCompacts 𝕜 n (fun p z ↦ f p z + g p z) S Ω := fun K hK ↦ by
  obtain ⟨U, hU, hUf⟩ := hf K hK
  obtain ⟨U', hU', hUg⟩ := hg K hK
  exact ⟨fun p ↦ U p + U' p, hU.add hU', fun p hp z ↦ congrArg₂ _ (hUf p hp z) (hUg p hp z)⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → P → X → V}
    (hf : ∀ i ∈ s, ContDiffOnCompacts 𝕜 n (f i) S Ω) :
    ContDiffOnCompacts 𝕜 n (fun p z ↦ ∑ i ∈ s, f i p z) S Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_right_of_contDiffOn (c := fun _ ↦ (0 : V)) contDiffOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (s.mem_insert_self i)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem prodMk {g : P → X → V'} (hf : ContDiffOnCompacts 𝕜 n f S Ω)
    (hg : ContDiffOnCompacts 𝕜 n g S Ω) :
    ContDiffOnCompacts 𝕜 n (fun p z ↦ (f p z, g p z)) S Ω :=
  ((hf.continuousLinearMap_comp (.inl 𝕜 V V')).add
    (hg.continuousLinearMap_comp (.inr 𝕜 V V'))).congr fun p _ z _ ↦ by simp

/-- Applying a `C^n` family of linear maps to a `C^n` family of vectors. -/
theorem clm_apply {A : P → X → E →L[𝕜] V} {v : P → X → E} (hA : ContDiffOnCompacts 𝕜 n A S Ω)
    (hv : ContDiffOnCompacts 𝕜 n v S Ω) :
    ContDiffOnCompacts 𝕜 n (fun p z ↦ A p z (v p z)) S Ω := fun K hK ↦ by
  obtain ⟨U, hU, hUA⟩ := hA K hK
  obtain ⟨U', hU', hUv⟩ := hv K hK
  refine ⟨fun p ↦ ContinuousMap.applyContinuousLinearMap (𝕜 := 𝕜) (U p) (U' p), ?_,
    fun p hp z ↦ ?_⟩
  · exact ((ContinuousMap.applyContinuousLinearMap (𝕜 := 𝕜)).contDiff.comp_contDiffOn
      hU).clm_apply hU'
  · simp [hUA p hp z, hUv p hp z]

/-- The values `A p z q` of a `C^n` family of linear maps are a `C^n` family with parameters
`(p, q)`. -/
theorem clm_apply_snd {A : P → X → E →L[𝕜] V} (h : ContDiffOnCompacts 𝕜 n A S Ω) :
    ContDiffOnCompacts 𝕜 n (fun (q : P × E) z ↦ A q.1 z q.2) (S ×ˢ univ) Ω :=
  (h.comp contDiffOn_fst fun _ (hq : _ ∈ S ×ˢ univ) ↦ hq.1).clm_apply
    (const_right_of_contDiffOn contDiffOn_snd)

/-- For `Ω` open in a locally compact Hausdorff (more generally, weakly locally compact R1) space, a
`C^n` family is jointly continuous on `S × Ω`. -/
theorem continuousOn_uncurry [WeaklyLocallyCompactSpace X] (h : ContDiffOnCompacts 𝕜 n f S Ω)
    (hΩ : IsOpen Ω) [R1Space X] : ContinuousOn (uncurry f) (S ×ˢ Ω) := by
  rintro ⟨p, z⟩ ⟨hp, hz⟩
  obtain ⟨K, hKz, hKΩ, hK⟩ := local_compact_nhds (hΩ.mem_nhds hz)
  obtain ⟨U, hU, hUf⟩ := h ⟨K, hK⟩ hKΩ
  have hc : ContinuousOn (uncurry f) (S ×ˢ K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hU' : Continuous fun x : (S ×ˢ K : Set (P × X)) ↦
        (U x.val.1 : C((⟨K, hK⟩ : Compacts X), V)) ⟨x.val.2, x.property.2⟩ :=
      ContinuousEval.continuous_eval.comp ((hU.continuousOn.comp_continuous
        (continuous_fst.comp continuous_subtypeVal) fun x ↦ x.property.1).prodMk
          ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))
    exact hU'.congr fun x ↦ hUf _ x.property.1 ⟨x.val.2, x.property.2⟩
  refine (hc (p, z) ⟨hp, mem_of_mem_nhds hKz⟩).mono_of_mem_nhdsWithin ?_
  rw [nhdsWithin_prod_eq]
  exact Filter.prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hKz)

end ContDiffOnCompacts

/-- A jointly continuous family is a `C^0` family, uniformly on compact sets. -/
theorem contDiffOnCompacts_zero_of_continuousOn (h : ContinuousOn (uncurry f) (S ×ˢ Ω)) :
    ContDiffOnCompacts 𝕜 0 f S Ω := fun K hK ↦
  ⟨fun p ↦ ContinuousMap.mkD (fun z : K ↦ f p z) 0,
    contDiffOn_zero.2 (ContinuousMap.continuousOn_mkD_of_uncurry (fun p (z : K) ↦ f p z) 0
      (h.comp (f := fun x : P × K ↦ (x.1, (x.2 : X))) (by fun_prop)
        fun x (hx : x ∈ S ×ˢ univ) ↦ ⟨hx.1, hK x.2.property⟩)),
    fun p hp z ↦ ContinuousMap.mkD_apply_of_continuous (h.comp_continuous
      (f := fun z : K ↦ (p, (z : X))) (by fun_prop) fun z ↦ ⟨hp, hK z.property⟩)⟩

/-- **For `Ω` open in a locally compact Hausdorff space, a `C^0` family is a jointly continuous
family.** More generally, for `Ω` open in a weakly locally compact R1 space, a family is `C^0`,
uniformly on compact subsets of `Ω`, if and only if it is jointly continuous on `S × Ω`. -/
theorem contDiffOnCompacts_zero_iff [WeaklyLocallyCompactSpace X] [R1Space X] (hΩ : IsOpen Ω) :
    ContDiffOnCompacts 𝕜 0 f S Ω ↔ ContinuousOn (uncurry f) (S ×ˢ Ω) :=
  ⟨fun h ↦ h.continuousOn_uncurry hΩ, contDiffOnCompacts_zero_of_continuousOn⟩

/-- Over a complete field, a family of linear maps on a finite-dimensional space is `C^n` if and
only if its values at each vector are. -/
theorem contDiffOnCompacts_clm_apply [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    {A : P → X → E →L[𝕜] V} :
    ContDiffOnCompacts 𝕜 n A S Ω ↔ ∀ v, ContDiffOnCompacts 𝕜 n (fun p z ↦ A p z v) S Ω := by
  refine ⟨fun h v ↦ h.continuousLinearMap_comp (.apply 𝕜 V v), fun h ↦ ?_⟩
  -- `A p z` is the sum of `e i ↦ A p z (e i)` over a basis `e`.
  let e := Module.finBasis 𝕜 E
  refine (ContDiffOnCompacts.sum Finset.univ fun i _ ↦ (h (e i)).continuousLinearMap_comp
    (StrongDual.smulRightL 𝕜 E V (LinearMap.toContinuousLinearMap (e.coord i)))).congr
      fun p _ z _ ↦ ?_
  ext v
  conv_lhs => rw [← e.sum_repr v]
  simp [-Module.Basis.sum_repr]

/-- **Derivatives in the parameter.** Let `S` be open in a finite-dimensional space of parameters
over `ℝ` or `ℂ` and `Ω` open in a locally compact Hausdorff (more generally, weakly locally compact
R1) space. A family `f` is `C^(n+1)` for `p ∈ S`, uniformly on compact subsets of `Ω`, if and only
if each `f p`, `p ∈ S`, is continuous on `Ω`, the family is differentiable in the parameter at each
point of `S × Ω`, and its derivatives form a `C^n` family. -/
theorem contDiffOnCompacts_succ_iff [WeaklyLocallyCompactSpace X] [R1Space X]
    [IsRCLikeNormedField 𝕜] [FiniteDimensional 𝕜 P] {n : ℕ∞} (hS : IsOpen S) (hΩ : IsOpen Ω) :
    ContDiffOnCompacts 𝕜 (n + 1) f S Ω ↔ (∀ p ∈ S, ContinuousOn (f p) Ω) ∧
      (∀ p ∈ S, ∀ z ∈ Ω, DifferentiableAt 𝕜 (f · z) p) ∧
      ContDiffOnCompacts 𝕜 n (fun p z ↦ fderiv 𝕜 (f · z) p) S Ω := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hn : (n : ℕ∞ω) + 1 ≠ 0 := by simp
  constructor
  · intro h
    -- On a compact set the derivatives of the family are the values of those of `U`.
    have hd {K : Compacts X} {U : P → C(K, V)} (hU : ContDiffOn 𝕜 (n + 1) U S)
        (hUf : ∀ p ∈ S, ∀ z : K, U p z = f p z) {p : P} (hp : p ∈ S) (z : K) :
        HasFDerivAt (f · z) ((ContinuousMap.evalCLM 𝕜 z).comp (fderiv 𝕜 U p)) p :=
      ((ContinuousMap.evalCLM 𝕜 z : C(K, V) →L[𝕜] V).hasFDerivAt.comp p
        ((hU.contDiffAt (hS.mem_nhds hp)).differentiableAt hn).hasFDerivAt).congr_of_eventuallyEq
          ((hS.eventually_mem hp).mono fun q hq ↦ (hUf q hq z).symm)
    refine ⟨fun p hp ↦ (h.continuousOn_uncurry hΩ).comp (f := fun z ↦ (p, z)) (by fun_prop)
      fun z hz ↦ ⟨hp, hz⟩, fun p hp z hz ↦ ?_, contDiffOnCompacts_clm_apply.2 fun v K hK ↦ ?_⟩
    · obtain ⟨U, hU, hUf⟩ := h ⟨{z}, isCompact_singleton⟩ (by simpa using hz)
      exact (hd hU hUf hp ⟨z, rfl⟩).differentiableAt
    · obtain ⟨U, hU, hUf⟩ := h K hK
      refine ⟨fun p ↦ fderiv 𝕜 U p v, (hU.fderiv_of_isOpen hS le_rfl).clm_apply contDiffOn_const,
        fun p hp z ↦ ?_⟩
      exact (congrArg (fun L : P →L[𝕜] V ↦ L v) (hd hU hUf hp z).fderiv).symm
  · rintro ⟨hc, hd, h⟩ K hK
    obtain ⟨G, hG, hGf⟩ := h K hK
    let U (p : P) : C(K, V) := ContinuousMap.mkD (fun z : K ↦ f p z) 0
    have hUf : ∀ p ∈ S, ∀ z : K, U p z = f p z := fun p hp z ↦
      ContinuousMap.mkD_apply_of_continuous
        ((hc p hp).comp_continuous continuous_subtypeVal fun z ↦ hK z.property)
    have hU (p : P) (hp : p ∈ S) : HasFDerivAt U ((ContinuousMap.applyContinuousLinearMap
        (𝕜 := 𝕜) (G p)).comp (ContinuousLinearMap.const 𝕜 K)) p := by
      refine ContinuousMap.hasFDerivAt_of_apply ?_ (hG.continuousOn.continuousAt (hS.mem_nhds hp))
      filter_upwards [hS.eventually_mem hp] with q hq z
      rw [hGf q hq z]
      exact (hd q hq z (hK z.property)).hasFDerivAt.congr_of_eventuallyEq
        ((hS.eventually_mem hq).mono fun r hr ↦ hUf r hr z)
    refine ⟨U, (contDiffOn_succ_iff_fderiv_of_isOpen hS).2
      ⟨fun p hp ↦ (hU p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩, hUf⟩
    have hG' := hG.continuousLinearMap_comp (ContinuousMap.applyContinuousLinearMap (𝕜 := 𝕜)
      (K := K) (E := P) (F := V))
    exact (hG'.clm_comp contDiffOn_const).congr fun p hp ↦ (hU p hp).fderiv

end TauCeti
