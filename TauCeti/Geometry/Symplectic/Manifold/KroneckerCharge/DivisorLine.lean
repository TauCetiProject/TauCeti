/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine.NormalBundle
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.Tube
public import TauCeti.Geometry.Symplectic.Manifold.SectionZeroCharge
public import TauCeti.Topology.VectorBundle.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FirstChernClass
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Zero charges and the first Chern class of `𝒪(Σ mᵢ Cᵢ)`

Let `Φ i` be tubes on complex line bundles `N i` with closed, pairwise disjoint, locally finite
cores `Cᵢ`, and let `m i` be natural numbers. The canonical section of the line bundle
`𝒪(Σ mᵢ Cᵢ)` of the local equations `TauCeti.tubeLocalEquations` winds `mᵢ` times around `Cᵢ`: its
zero charge on a normal disc of `Φ i` in a complex-linear frame which misses the other cores is
`mᵢ` (`TauCeti.sectionZeroCharge_tubeLocalEquations_tubeNormalDisc`). Every point of a core has
such normal discs in each of its neighbourhoods
(`TauCeti.exists_forall_eq_smul_and_range_tubeNormalDisc_subset`).

**The first Chern class.** A tube `Φ` on a real plane bundle `N` with a continuous complex
structure `K` is read as a tube on the complex line bundle `K.Fiber` by
`TauCeti.Bundle.ContinuousComplexStructure.complexTube`; its normal discs are those of `Φ`
(`TauCeti.Bundle.ContinuousComplexStructure.tubeNormalDisc_complexTube`). For finitely many such
tubes `Φ i`, with closed, pairwise disjoint, path-connected cores `Cᵢ`, the first Chern class of
`𝒪(Σ mᵢ Cᵢ)` is the sum over `i` of `mᵢ` times the extension through the tube of the Thom class of
`N i`, oriented by `K i` (`TauCeti.firstChernClass_tubeLocalEquations_complexTube`). The zero
charges above identify the coefficients, by the classification of classes on the cores through
their charges on positively oriented normal discs.

## Main results

* `TauCeti.sectionZeroCharge_tubeLocalEquations_tubeNormalDisc`: the canonical section of
  `𝒪(Σ mᵢ Cᵢ)` has zero charge `mᵢ` on complex-linear normal discs of `Cᵢ`.
* `TauCeti.firstChernClass_tubeLocalEquations_complexTube`: `c₁(𝒪(Σ mᵢ Cᵢ))` is the weighted sum
  of the extended Thom classes.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
-/

public section

noncomputable section

open Bundle Function Module Set Topology
open scoped Complex.UnitDisc

namespace TauCeti

variable {ι : Type*} {S : ι → Type} [∀ i, TopologicalSpace (S i)] {N : ∀ i, S i → Type}
  [∀ i x, AddCommGroup (N i x)] [∀ i x, Module ℂ (N i x)] [∀ i x, TopologicalSpace (N i x)]
  [∀ i, TopologicalSpace (TotalSpace ℂ (N i))] [∀ i, FiberBundle ℂ (N i)]
  [∀ i, VectorBundle ℂ ℂ (N i)] {Y : Type} [TopologicalSpace Y] {f : ∀ i, C(S i, Y)}
  {Φ : ∀ i, C(TotalSpace ℂ (N i), Y)}

/-- **The canonical section of `𝒪(Σ mᵢ Cᵢ)` winds `mᵢ` times around `Cᵢ`.** On a normal disc of the
tube `Φ i` in a complex-linear frame which misses the other cores, the zero charge of the canonical
section is `mᵢ`. -/
theorem sectionZeroCharge_tubeLocalEquations_tubeNormalDisc (hΦ : ∀ i, IsOpenEmbedding (Φ i))
    (hΦf : ∀ i x, Φ i (zeroSection ℂ (N i) x) = f i x) (hf : ∀ i, IsClosed (range (f i)))
    (hl : LocallyFinite fun i ↦ range (f i)) (hd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (m : ι → ℕ) {i : ι} (x : S i) {φ : ℂ ≃L[ℝ] N i x} (hφ : ∀ z, φ z = z • φ 1)
    (hφd : ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc x φ)) (range (f j))) :
    (⟨_, (tubeLocalEquations hΦ hΦf hf hl hd m).continuous_canonicalSection⟩ :
      C(Y, TotalSpace ℂ (tubeLocalEquations hΦ hΦf hf hl hd m).core.Fiber)).sectionZeroCharge
        ((Φ i).tubeNormalDisc x φ) = m i := by
  set d := tubeLocalEquations hΦ hΦf hf hl hd m
  set e := trivializationAt ℂ (N i) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt ℂ _ x
  have hσ (z : 𝔻) : (Φ i).tubeNormalDisc x φ z ∈ d.baseSet (some ⟨i, x⟩) := by
    rw [tubeLocalEquations_baseSet_some]
    refine ⟨⟨TotalSpace.mk' ℂ x (φ z), e.mem_source.2 hx,
      (ContinuousMap.tubeNormalDisc_apply x φ z).symm⟩, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun j hj ↦ (hφd j j.property).ne_of_mem (mem_range_self z) hj rfl
  -- The coordinate of the section on the disc is `z ↦ (z a) ^ mᵢ`, for the nonzero coordinate `a`
  -- of the frame.
  let a : ℂ := e.continuousLinearEquivAt ℂ x hx (φ 1)
  have ha : a ≠ 0 := (EmbeddingLike.map_ne_zero_iff).2
    ((EmbeddingLike.map_ne_zero_iff).2 one_ne_zero)
  let u : C(𝔻, ℂ) := .const 𝔻 (a ^ m i)
  let c : C(𝔻, ℂ) := ⟨fun z ↦ z, Complex.UnitDisc.continuous_coe⟩
  rw [ContinuousMap.sectionZeroCharge_eq_zeroCharge_of_mem_baseSet _
    (d.core.localTriv (some ⟨i, x⟩)) (c := u * c ^ m i)
    (fun z ↦ (d.core_localTriv_baseSet _).symm ▸ hσ z) fun z ↦ ?_,
    ContinuousMap.id_zeroCharge_mul_left _ fun _ ↦ pow_ne_zero _ ha]
  · rw [← (c ^ m i).comp_id, ContinuousMap.id_zeroCharge_comp, ContinuousMap.zeroCharge_pow,
      ContinuousMap.zeroCharge_eq_ite_norm_sub_lt (c := 0) (a := 0) one_pos fun z ↦ by simp [c]]
    simp
  · refine (d.localTriv_canonicalSection (hσ z)).trans ?_
    have hz : e.continuousLinearEquivAt ℂ x hx (φ z) = z * a := by
      rw [hφ z, map_smul, smul_eq_mul]
    rw [tubeLocalEquations_eqn_some _ _ _ _ _ _ (hσ z), ContinuousMap.tubeNormalDisc_apply,
      tubeFiberCoord_apply (hΦ i).injective]
    exact (congrArg (· ^ m i) hz).trans (by simp [u, c, mul_pow, mul_comm])

/-! ### Tubes on plane bundles with a complex structure -/

section ComplexStructure

local instance instFactFinrankComplexChargeDivisorLine : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

variable {ι : Type*} [Fintype ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, PathConnectedSpace (S i)] {N : ∀ i, S i → Type} [∀ i x, AddCommGroup (N i x)]
  [∀ i x, Module ℝ (N i x)] [∀ i x, TopologicalSpace (N i x)]
  [∀ i x, IsTopologicalAddGroup (N i x)] [∀ i x, ContinuousSMul ℝ (N i x)]
  [∀ i, TopologicalSpace (TotalSpace ℂ (N i))] [∀ i, FiberBundle ℂ (N i)]
  [∀ i, VectorBundle ℝ ℂ (N i)] (K : ∀ i, Bundle.ContinuousComplexStructure ℂ (N i))
  {Y : Type} [TopologicalSpace Y] {f : ∀ i, C(S i, Y)} {Φ : ∀ i, C(TotalSpace ℂ (N i), Y)}

/-- **The first Chern class of `𝒪(Σ mᵢ Cᵢ)`.** Let `Φ i` be finitely many tubes on plane bundles
`N i` with complex structures `K i`, with closed, pairwise disjoint, path-connected cores `Cᵢ`; the
images of the tubes may overlap. The first Chern class of `𝒪(Σ mᵢ Cᵢ)` is the sum over `i` of `mᵢ`
times the tubular extension of the Thom class of `N i`, for the orientation of `K i`. -/
theorem firstChernClass_tubeLocalEquations_complexTube (hΦ : ∀ i, IsOpenEmbedding (Φ i))
    (hΦf : ∀ i x, Φ i (zeroSection ℂ (N i) x) = f i x) (hf : ∀ i, IsClosed (range (f i)))
    (hd : Pairwise (Disjoint on fun i ↦ range (f i))) (m : ι → ℕ) :
    firstChernClass ℂ (tubeLocalEquations (Φ := fun i ↦ (K i).complexTube ℂ (Φ i))
        (fun i ↦ (K i).isOpenEmbedding_complexTube ℂ (hΦ i))
        (fun i x ↦ ((K i).complexTube_zeroSection ℂ (Φ i) x).trans (hΦf i x)) hf
        (locallyFinite_of_finite _) hd m).core.Fiber =
      ∑ i, m i • tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
        (N i) (hΦ i) (hΦf i) (hf i) 2
          (((K i).orientation Complex.finrank_real_complex).thomClass
            Complex.finrank_real_complex) := by
  set d := tubeLocalEquations (Φ := fun i ↦ (K i).complexTube ℂ (Φ i)) _ _ hf
    (locallyFinite_of_finite _) hd m
  obtain ⟨c, hc, hcharge⟩ := exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq
    d.continuous_canonicalSection (Z := ⋃ i, range (f i)) fun y hy h ↦ by
      obtain ⟨i, -, hi⟩ := (tubeLocalEquations_canonicalSection_eq_zero_iff ..).1 h
      exact hy (mem_iUnion.2 ⟨i, hi⟩)
  -- Complex-linear normal discs missing the other cores.
  let x (i : ι) : S i := Classical.arbitrary _
  have hφ (i : ι) : ∃ φ : ℂ ≃L[ℝ] (K i).Fiber (x i), (∀ z, φ z = z • φ 1) ∧ ∀ j ≠ i,
      Disjoint (range (((K i).complexTube ℂ (Φ i)).tubeNormalDisc (x i) φ)) (range (f j)) := by
    obtain ⟨W, hW, hxW, hWd⟩ := (locallyFinite_of_finite _).exists_isOpen_mem_forall_ne_disjoint hf
      hd (mem_range_self (x i))
    obtain ⟨φ, hφ, hφW⟩ := exists_forall_eq_smul_and_range_tubeNormalDisc_subset (f := f i)
      (fun y ↦ ((K i).complexTube_zeroSection ℂ (Φ i) y).trans (hΦf i y)) (x i) hW hxW
    exact ⟨φ, hφ, fun j hj ↦ (hWd j hj).mono_left hφW⟩
  choose φ hφ hφd using hφ
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), ← hc,
    singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul_of_disjoint
      (fun i ↦ (K i).orientation Complex.finrank_real_complex) hΦ hΦf hf hd c x
      (fun i ↦ (φ i).trans ((K i).fiberEquiv (x i)))
      (fun i ↦ (K i).map_orientation_eq_orientation Complex.finrank_real_complex (hφ i))
      fun i j hj ↦ (K i).tubeNormalDisc_complexTube (Φ i) (x i) (φ i) ▸ hφd i j hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hcharge, ← (K i).tubeNormalDisc_complexTube, ← natCast_zsmul]
  exact congrArg (· • _) (sectionZeroCharge_tubeLocalEquations_tubeNormalDisc
    (Φ := fun i ↦ (K i).complexTube ℂ (Φ i)) _ _ hf _ hd m (x i) (hφ i) (hφd i))

end ComplexStructure

end TauCeti
