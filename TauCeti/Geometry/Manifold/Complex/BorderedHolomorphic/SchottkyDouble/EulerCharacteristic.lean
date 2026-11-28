/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.SchottkyDouble.DefiningFunction
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.Geometry.Manifold.Morse.Deformation.Band
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# Euler characteristic of the Schottky double

An open cover by thickened sheets exhibits the Euler characteristic of the Schottky double
as twice that of the original surface. Its overlap is a product of the seam with an open
interval, obtained by flowing along the odd defining function of the seam. The seam is a
compact boundaryless one-dimensional manifold and has Euler characteristic zero.
-/

public section

noncomputable section

open ContinuousMap Module Set Topology Function
open scoped ContDiff Manifold

namespace TauCeti.SchottkyDouble

private def sublevelHomotopyEquiv {X : Type*} [TopologicalSpace X] {f : X → ℝ} {ε : ℝ}
    (hε : 0 < ε) (Φ : C(unitInterval × X, X)) (hzero : ∀ x, Φ (0, x) = x)
    (hmono : ∀ t x, f (Φ (t, x)) ≤ f x)
    (hend : ∀ x, f x ≤ ε → f (Φ (1, x)) < 0) :
    {x : X // f x < ε} ≃ₕ {x : X // f x ≤ 0} where
  toFun := ⟨fun x ↦ ⟨Φ (1, x), (hend x x.property.le).le⟩,
    (Φ.continuous.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  invFun := ⟨fun x ↦ ⟨x, x.property.trans_lt hε⟩, continuous_subtypeVal.subtype_mk _⟩
  left_inv := by
    apply ContinuousMap.Homotopic.symm
    exact ⟨{ toFun := fun p ↦ ⟨Φ (p.1, p.2), (hmono p.1 p.2).trans_lt p.2.property⟩
             continuous_toFun := (Φ.continuous.comp (continuous_fst.prodMk
               (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
             map_zero_left := fun x ↦ Subtype.ext (hzero x)
             map_one_left := fun _ ↦ rfl }⟩
  right_inv := by
    apply ContinuousMap.Homotopic.symm
    exact ⟨{ toFun := fun p ↦ ⟨Φ (p.1, p.2), (hmono p.1 p.2).trans p.2.property⟩
             continuous_toFun := (Φ.continuous.comp (continuous_fst.prodMk
               (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
             map_zero_left := fun x ↦ Subtype.ext (hzero x)
             map_one_left := fun _ ↦ rfl }⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [HasGroupoid M borderedHolomorphicGroupoid] [T2Space M] [CompactSpace M]

local notation "A" => (borderedInterior M : Set M)ᶜ
local notation "D" => SchottkyDouble M

omit [T2Space M] [CompactSpace M] in
private theorem isRegularValue_zero_of_mvfderiv_pos {f : D → ℝ}
    (hpos : ∀ z, f z = 0 → 0 < mvfderiv 𝓘(ℝ, ℂ) f z Complex.I) :
    IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) f 0 :=
  isRegularValue_iff.2 fun z hz ↦
    isRegularPoint_iff_mvfderiv_ne_zero.2 (fun h ↦ (hpos z hz).ne' (by rw [h]; rfl))

omit [T2Space M] in
private theorem exists_regularBand {f : D → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f)
    (hzero : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) f 0) :
    ∃ ε > 0, ∀ s ∈ Icc (-ε) ε, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) f s := by
  have ho := isOpen_setOf_isRegularValue_of_isClosedMap hf (by simp) hf.continuous.isClosedMap
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 ho 0 hzero
  refine ⟨δ / 2, by positivity, fun s hs ↦ hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem finiteCWType_zeroLevel_eulerChar {f : D → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f) (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) f 0) :
    ∃ h : FiniteCWType {z : D // f z = 0}, @eulerChar _ _ h = 0 := by
  have hn : finrank ℝ ℂ - finrank ℝ ℝ = 1 := by simp [Complex.finrank_real_complex]
  let := regularLevelChartedSpace (fun z _ ↦ hf.contMDiffAt.of_le (by simp)) hreg hn
  have := isManifold_regularLevel (by simp) (fun z _ ↦ hf.contMDiffAt) hreg hn
  have hclosed : IsClosed {z : D | f z = 0} := isClosed_eq hf.continuous continuous_const
  have : CompactSpace {z : D // f z = 0} := isCompact_iff_compactSpace.1 hclosed.isCompact
  have := FiniteCWType.of_isManifold {z : D // f z = 0} 𝓘(ℝ, Fin 1 → ℝ)
  exact ⟨inferInstance, eulerChar_eq_zero_of_odd_finrank
    {z : D // f z = 0} 𝓘(ℝ, Fin 1 → ℝ) (by simp)⟩

omit [T2Space M] [CompactSpace M] in
private theorem range_inl_eq_nonneg {f : D → ℝ}
    (hodd : ∀ z, f (DoubleAlong.swap A z) = -f z)
    (hzero : ∀ z, f z = 0 ↔ z ∈ DoubleAlong.inl A '' A)
    (hpos : ∀ x ∈ borderedInterior M, 0 < f (DoubleAlong.inl A x)) :
    range (DoubleAlong.inl A) = {z | 0 ≤ f z} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ borderedInterior M
    · exact (hpos x hx).le
    · change 0 ≤ f (DoubleAlong.inl A x)
      rw [(hzero _).2 ⟨x, hx, rfl⟩]
  · intro hz
    induction z using DoubleAlong.induction_on with
    | hl x => exact mem_range_self x
    | hr x =>
      by_cases hx : x ∈ borderedInterior M
      · change 0 ≤ f (DoubleAlong.inr A x) at hz
        rw [← DoubleAlong.swap_inl, hodd] at hz
        exact False.elim (by linarith [hpos x hx])
      · exact ⟨x, (DoubleAlong.inl_eq_inr_iff A).2 ⟨rfl, hx⟩⟩

private def firstSheetHomeomorph {f : D → ℝ}
    (hodd : ∀ z, f (DoubleAlong.swap A z) = -f z)
    (hzero : ∀ z, f z = 0 ↔ z ∈ DoubleAlong.inl A '' A)
    (hpos : ∀ x ∈ borderedInterior M, 0 < f (DoubleAlong.inl A x)) :
    M ≃ₜ {z : D // -f z ≤ 0} :=
  ((DoubleAlong.isEmbedding_inl A).toHomeomorph).trans
    (Homeomorph.setCongr (show range (DoubleAlong.inl A) = {z : D | -f z ≤ 0} by
      rw [range_inl_eq_nonneg hodd hzero hpos]
      simp only [neg_nonpos]))

private theorem exists_openCover {f : D → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f)
    (hodd : ∀ z, f (DoubleAlong.swap A z) = -f z)
    (hzero : ∀ z, f z = 0 ↔ z ∈ DoubleAlong.inl A '' A)
    (hpos : ∀ x ∈ borderedInterior M, 0 < f (DoubleAlong.inl A x))
    (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) f 0) :
    ∃ U V : Set D, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (U ≃ₕ M) ∧ Nonempty (V ≃ₕ M) ∧
      Nonempty (↥(U ∩ V) ≃ₕ {z : D // f z = 0}) := by
  obtain ⟨ε, hε, hband⟩ := exists_regularBand hf hreg
  let U : Set D := {z | -f z < ε}
  let V : Set D := {z | f z < ε}
  have hD (z : D) (h₁ : -ε ≤ f z) (h₂ : f z ≤ ε) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) f z ≠ 0 :=
    mvfderiv_eq_zero_iff.not.1
      (isRegularPoint_iff_mvfderiv_ne_zero.1 ((hband _ ⟨h₁, h₂⟩).isRegularPoint rfl))
  have hn : finrank ℝ ℂ - finrank ℝ ℝ = 1 := by simp [Complex.finrank_real_complex]
  have hε' : -ε ≤ ε := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  let := regularLevelChartedSpace (fun z _ ↦ hf.contMDiffAt.of_le (by simp))
    (hband (-ε) ⟨le_rfl, hε'⟩) hn
  let := regularLevelChartedSpace (fun z _ ↦ hf.contMDiffAt.of_le (by simp))
    (hband 0 h0) hn
  obtain ⟨_eClosed, -, -, ⟨eBand, -⟩, hLevels⟩ :=
    exists_bandHomeomorph_diffeomorph hf hε'
      (isClosed_Icc.preimage hf.continuous).isCompact hband hn
  obtain ⟨eSeam, -⟩ := hLevels 0 h0
  obtain ⟨Φ, hΦ0, hΦmono, hΦend⟩ := exists_ambientSublevelDeformation (a := 0) (b := ε) hf.neg
    (isClosed_Icc.preimage hf.continuous.neg).isCompact fun z hz₁ hz₂ ↦ by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (-f) z ≠ 0
      rw [mfderiv_neg]
      change 0 ≤ -f z at hz₁
      change -f z ≤ ε at hz₂
      exact neg_ne_zero.2 (hD z (by linarith) (by linarith))
  let eU : U ≃ₕ M := (sublevelHomotopyEquiv hε Φ hΦ0 hΦmono hΦend).trans
    (firstSheetHomeomorph hodd hzero hpos).symm.toHomotopyEquiv
  have hUV : U = (swapDiffeomorph ∞).toHomeomorph ⁻¹' V := by
    ext z
    rw [mem_preimage, Diffeomorph.coe_toHomeomorph, coe_swapDiffeomorph]
    change -f z < ε ↔ f (DoubleAlong.swap A z) < ε
    rw [hodd]
  let eV := (((swapDiffeomorph ∞).toHomeomorph).sets hUV).symm.toHomotopyEquiv.trans eU
  have hInt : U ∩ V = f ⁻¹' Ioo (-ε) ε := by
    ext z
    change (-f z < ε ∧ f z < ε) ↔ (-ε < f z ∧ f z < ε)
    rw [neg_lt]
  have : ContractibleSpace (Ioo (-ε) ε) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by linarith))
  let eInt := (Homeomorph.setCongr hInt).trans eBand.toHomeomorph
  refine ⟨U, V, isOpen_lt hf.continuous.neg continuous_const,
    isOpen_lt hf.continuous continuous_const, ?_, ⟨eU⟩, ⟨eV⟩,
    ⟨(eInt.toHomotopyEquiv.trans (HomotopyEquiv.prodContractible _ _)).trans
      eSeam.symm.toHomeomorph.toHomotopyEquiv⟩⟩
  exact eq_univ_of_forall fun z ↦ show -f z < ε ∨ f z < ε from by
    rcases le_or_gt 0 (f z) with h | h
    · exact .inl (by linarith)
    · exact .inr (h.trans hε)

/-- **Euler characteristic of the Schottky double.** Doubling a compact bordered Riemann surface
of finite CW type along its boundary doubles its Euler characteristic. This includes the case of
empty boundary, when the double has two disjoint sheets. -/
theorem eulerChar_eq_two_mul [FiniteCWType M] :
    eulerChar D = 2 * eulerChar M := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact ClosedUpperHalfPlane M
  obtain ⟨f, hf, hodd, hzero, hpos, hderiv⟩ := exists_odd_definingFunction (M := M)
  have hr : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) f 0 :=
    isRegularValue_zero_of_mvfderiv_pos fun z hz ↦ hderiv z ((hzero z).1 hz)
  obtain ⟨hS, hχS⟩ := finiteCWType_zeroLevel_eulerChar hf hr
  obtain ⟨U, V, hU, hV, hUV, ⟨eU⟩, ⟨eV⟩, ⟨eS⟩⟩ := exists_openCover hf hodd hzero hpos hr
  have := hS
  have := eU.finiteCWType
  have := eV.finiteCWType
  have := eS.finiteCWType
  have hχ := eulerChar_add_eulerChar_inter_of_union_eq_univ hU hV hUV
  rw [eU.eulerChar_eq, eV.eulerChar_eq, eS.eulerChar_eq, hχS, add_zero, ← two_mul] at hχ
  exact hχ

end TauCeti.SchottkyDouble
