/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.LocallyConstant.CompactSupport

/-!
# The seminorms of adelic Schwartz functions

Let `G` be a real Lie group with a height `H` and `Gf` a topological group. Fix a compact subset `C`
and an open subgroup `J` of `Gf`. A function `Φ` in the stage `TauCeti.adelicSchwartzStage I H C J`
is constant on the left cosets of `J`, finitely many of which cover `C`, so it has finitely many
different slices. Hence

`sup_{g, h} H g ^ r * ‖L_w R_v Φ(·, h) g‖`

is finite for every `r` and all words `w`, `v` in the Lie algebra, and these seminorms define the
topology of the stage.

The weight may also be a height `K` on the product `G × Gf`, such as the height of a representation
of a reductive group on its adelic points. For `h` in a compact set `K (g, h)` and `K (g, 1)` differ
by bounded factors, so the seminorms with the weight `K (g, h) ^ r` are finite and are equivalent to
those of the height `g ↦ K (g, 1)` on `G`
(`TauCeti.adelicSchwartzStage.exists_forall_height_prod`).

## Main definitions

* `TauCeti.adelicSchwartzStage.seminorm r w v`: the seminorm
  `Φ ↦ sup_{g, h} H g ^ r * ‖L_w R_v Φ(·, h) g‖` on the stage of a compact support and an open
  level. In general it has the junk value `0` if the seminorms of the slices are not bounded.

## Main results

* `TauCeti.adelicSchwartzStage.withSeminorms`: these seminorms define the topology of the stage of a
  compact support and an open level.
* `TauCeti.AdelicSchwartzFunction.exists_coe_eq_iff`: the functions on `G × Gf` that are adelic
  Schwartz functions, by smoothness, support, level and decay.
* `TauCeti.AdelicSchwartzFunction.exists_coe_eq_iff_height_prod`: the same with the decay measured
  by a height on `G × Gf`.
* `TauCeti.AdelicSchwartzFunction.exists_forall_pow_mul_norm_le`: an adelic Schwartz function decays
  faster than every power of a height on `G × Gf`.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G} {Gf : Type*} [Group Gf]

namespace adelicSchwartzStage

variable {C : Set Gf} {J : Subgroup Gf}

/-- The Schwartz seminorm of the slice at `h`. -/
private def sliceSeminorm (r : ℕ) (w v : List (GroupLieAlgebra I G)) (h : Gf) :
    Seminorm ℂ (adelicSchwartzStage I H C J) :=
  (LieSchwartzFunction.seminorm r w v).comp
    (LinearMap.proj h ∘ₗ (adelicSchwartzStage I H C J).subtype)

private theorem sliceSeminorm_apply (r : ℕ) (w v : List (GroupLieAlgebra I G)) (h : Gf)
    (φ : adelicSchwartzStage I H C J) :
    sliceSeminorm r w v h φ = LieSchwartzFunction.seminorm r w v (φ.val h) :=
  rfl

/-- The supremum over `h` of the Schwartz seminorms of the slices at `h`, on the stage of a support
`C` and a level `J`. If `C` is compact and `J` is open, this is the seminorm
`Φ ↦ sup_{g, h} H g ^ r * ‖L_w R_v Φ(·, h) g‖` (`seminorm_apply`, `seminorm_le_iff`). If the
seminorms of the slices are not bounded above as functions on the stage, it has the junk value
`0`. -/
def seminorm (r : ℕ) (w v : List (GroupLieAlgebra I G)) :
    Seminorm ℂ (adelicSchwartzStage I H C J) :=
  ⨆ h : Gf, sliceSeminorm r w v h

variable (I H C J) in
/-- The seminorms of a stage, indexed by an exponent and two words in the Lie algebra. -/
def seminormFamily : SeminormFamily ℂ (adelicSchwartzStage I H C J)
    (ℕ × List (GroupLieAlgebra I G) × List (GroupLieAlgebra I G)) :=
  fun i ↦ seminorm i.1 i.2.1 i.2.2

@[simp]
theorem seminormFamily_apply (i : ℕ × List (GroupLieAlgebra I G) × List (GroupLieAlgebra I G)) :
    seminormFamily I H C J i = seminorm i.1 i.2.1 i.2.2 :=
  (rfl)

variable [TopologicalSpace Gf] [IsTopologicalGroup Gf]

/-- The functions in the stage of a compact support and an open level take their nonzero values on
one finite set. -/
theorem exists_finset_forall_apply_eq (hC : IsCompact C) (hJ : IsOpen (J : Set Gf)) :
    ∃ t : Finset Gf, ∀ φ ∈ adelicSchwartzStage I H C J, ∀ h, φ h = 0 ∨ ∃ s ∈ t, φ h = φ s := by
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun s ↦ (s⁻¹ * ·) ⁻¹' (J : Set Gf)) fun s _ ↦
    (hJ.preimage (continuous_const_mul s⁻¹)).mem_nhds (by simp)
  refine ⟨t, fun φ hφ h ↦ or_iff_not_imp_left.2 fun h0 ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := mem_adelicSchwartzStage.1 hφ
  obtain ⟨s, hs, hsh⟩ := mem_iUnion₂.1 (ht (not_imp_comm.1 (h₁ h) h0))
  exact ⟨s, hs, by simpa using (h₂ _ hsh s).2⟩

/-- On the stage of a compact support and an open level, the seminorms of all slices are bounded by
those of finitely many slices, which do not depend on the exponent and the words. -/
private theorem exists_finset_forall_sliceSeminorm_le (hC : IsCompact C)
    (hJ : IsOpen (J : Set Gf)) :
    ∃ t : Finset Gf, ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)) (h : Gf),
      sliceSeminorm (H := H) (C := C) (J := J) r w v h ≤ t.sup (sliceSeminorm r w v) := by
  obtain ⟨t, ht⟩ := exists_finset_forall_apply_eq (I := I) (H := H) hC hJ
  refine ⟨t, fun r w v h ↦ Seminorm.le_def.2 fun φ ↦ ?_⟩
  obtain h0 | ⟨s, hs, hsh⟩ := ht φ.val φ.property h
  · rw [sliceSeminorm_apply, h0, map_zero]
    exact apply_nonneg _ _
  · rw [sliceSeminorm_apply, hsh, ← sliceSeminorm_apply]
    exact Seminorm.le_finset_sup_apply hs

private theorem bddAbove_range_sliceSeminorm (hC : IsCompact C) (hJ : IsOpen (J : Set Gf)) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) :
    BddAbove (range (sliceSeminorm (H := H) (C := C) (J := J) r w v)) :=
  have ⟨_, ht⟩ := exists_finset_forall_sliceSeminorm_le hC hJ
  ⟨_, forall_mem_range.2 (ht r w v)⟩

/-- The seminorm of a function in the stage is the supremum of the seminorms of its slices. -/
theorem seminorm_apply (hC : IsCompact C) (hJ : IsOpen (J : Set Gf)) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (φ : adelicSchwartzStage I H C J) :
    seminorm r w v φ = ⨆ h, LieSchwartzFunction.seminorm r w v (φ.val h) := by
  rw [seminorm, Seminorm.iSup_apply (bddAbove_range_sliceSeminorm hC hJ r w v)]
  simp only [sliceSeminorm_apply]

theorem seminorm_slice_le (hC : IsCompact C) (hJ : IsOpen (J : Set Gf)) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (φ : adelicSchwartzStage I H C J) (h : Gf) :
    LieSchwartzFunction.seminorm r w v (φ.val h) ≤ seminorm r w v φ := by
  rw [← sliceSeminorm_apply]
  exact Seminorm.le_def.1 (le_ciSup (bddAbove_range_sliceSeminorm hC hJ r w v) h) φ

theorem seminorm_le_iff (hC : IsCompact C) (hJ : IsOpen (J : Set Gf)) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (φ : adelicSchwartzStage I H C J) {c : ℝ} :
    seminorm r w v φ ≤ c ↔ ∀ g h, H g ^ r * ‖invariantDeriv w v (φ.val h) g‖ ≤ c := by
  refine ⟨fun hc g h ↦ (LieSchwartzFunction.le_seminorm r w v _ g).trans
    ((seminorm_slice_le hC hJ r w v φ h).trans hc), fun hc ↦ ?_⟩
  rw [seminorm_apply hC hJ]
  exact ciSup_le fun h ↦ (LieSchwartzFunction.seminorm_le_iff r w v _).2 fun g ↦ hc g h

theorem le_seminorm (hC : IsCompact C) (hJ : IsOpen (J : Set Gf)) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (φ : adelicSchwartzStage I H C J) (g : G) (h : Gf) :
    H g ^ r * ‖invariantDeriv w v (φ.val h) g‖ ≤ seminorm r w v φ :=
  (seminorm_le_iff hC hJ r w v φ).1 le_rfl g h

/-- **The topology of a stage is that of the seminorms** `sup_{g, h} H g ^ r * ‖L_w R_v Φ(·, h) g‖`,
if its support is compact and its level is open. -/
theorem withSeminorms (hC : IsCompact C) (hJ : IsOpen (J : Set Gf)) :
    WithSeminorms (seminormFamily I H C J) := by
  let p := SeminormFamily.comp (SeminormFamily.sigma fun h : Gf ↦
    (LieSchwartzFunction.seminormFamily I H).comp (LinearMap.proj h))
      (adelicSchwartzStage I H C J).subtype
  have hp : WithSeminorms p := Topology.IsInducing.withSeminorms
    (withSeminorms_pi fun _ : Gf ↦ LieSchwartzFunction.withSeminorms I H) .subtypeVal
  have hpa (k) : p k = sliceSeminorm k.2.1 k.2.2.1 k.2.2.2 k.1 := by
    ext φ
    simp only [p, SeminormFamily.comp_apply, SeminormFamily.sigma, Seminorm.comp_apply,
      LinearMap.proj_apply, LieSchwartzFunction.seminormFamily_apply, Submodule.subtype_apply,
      sliceSeminorm_apply]
  refine hp.congr (.of_real fun i ↦ ?_) (.of_real fun k ↦ ⟨{k.2}, 1, fun φ ↦ ?_⟩)
  · obtain ⟨t, ht⟩ := exists_finset_forall_sliceSeminorm_le (I := I) (H := H) hC hJ
    refine ⟨t.map ⟨fun s ↦ ⟨s, i⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩, 1, fun φ ↦ ?_⟩
    rw [LinearMap.id_apply, one_mul, seminormFamily_apply, Finset.sup_map]
    simp only [Function.comp_def, hpa]
    exact Seminorm.le_def.1 (ciSup_le (ht i.1 i.2.1 i.2.2)) φ
  · rw [LinearMap.id_apply, Finset.sup_singleton, one_mul, hpa, seminormFamily_apply,
      sliceSeminorm_apply]
    exact seminorm_slice_le hC hJ _ _ _ φ k.1

theorem continuous_seminorm (hC : IsCompact C) (hJ : IsOpen (J : Set Gf)) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) :
    Continuous (seminorm r w v : Seminorm ℂ (adelicSchwartzStage I H C J)) :=
  (withSeminorms hC hJ).continuous_seminorm (r, w, v)

end adelicSchwartzStage

variable [TopologicalSpace Gf]

/-! ### Heights on the product -/

omit [LieGroup I ∞ G] in
/-- For functions on `G × Gf` that vanish for the finite variable outside a compact set `C`, bounds
with the weights `K (g, 1) ^ r` and `K (g, h) ^ r` imply each other, up to a factor `c ^ r`. -/
private theorem exists_forall_height_prod_le (K : GroupHeight (G × Gf)) {C : Set Gf}
    (hC : IsCompact C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)) (φ : Gf → G → ℂ),
      (∀ h ∉ C, φ h = 0) → ∀ B,
        ((∀ g h, K.restrictFst g ^ r * ‖invariantDeriv w v (φ h) g‖ ≤ B) →
          ∀ g h, K (g, h) ^ r * ‖invariantDeriv w v (φ h) g‖ ≤ c ^ r * B) ∧
        ((∀ g h, K (g, h) ^ r * ‖invariantDeriv w v (φ h) g‖ ≤ B) →
          ∀ g h, K.restrictFst g ^ r * ‖invariantDeriv w v (φ h) g‖ ≤ c ^ r * B) := by
  obtain ⟨c, hc, h⟩ := K.exists_forall_mem_le_restrictFst hC
  refine ⟨c, hc, fun r w v φ hφ B ↦ ?_⟩
  have key {P Q : G → Gf → ℝ} (hP : ∀ g y, 0 ≤ P g y) (hQ : ∀ g y, 0 ≤ Q g y)
      (hPQ : ∀ g, ∀ y ∈ C, P g y ≤ c * Q g y)
      (hB : ∀ g y, Q g y ^ r * ‖invariantDeriv w v (φ y) g‖ ≤ B) (g : G) (y : Gf) :
      P g y ^ r * ‖invariantDeriv w v (φ y) g‖ ≤ c ^ r * B := by
    by_cases hy : y ∈ C
    · calc
        _ ≤ (c * Q g y) ^ r * ‖invariantDeriv w v (φ y) g‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hP g y) (hPQ g y hy) r) (norm_nonneg _)
        _ = c ^ r * (Q g y ^ r * ‖invariantDeriv w v (φ y) g‖) := by rw [mul_pow, mul_assoc]
        _ ≤ c ^ r * B := mul_le_mul_of_nonneg_left (hB g y) (by positivity)
    · have hB0 : 0 ≤ B := (mul_nonneg (pow_nonneg (hQ 1 1) r) (norm_nonneg _)).trans (hB 1 1)
      rw [hφ y hy, invariantDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity
  exact ⟨key (fun _ _ ↦ K.nonneg _) (fun _ _ ↦ GroupHeight.nonneg _ _) fun g y hy ↦ (h g y hy).1,
    key (fun _ _ ↦ GroupHeight.nonneg _ _) (fun _ _ ↦ K.nonneg _) fun g y hy ↦ (h g y hy).2⟩

/-- **The seminorms of a stage with a height on the product.** Let `K` be a height on `G × Gf`. On
the stage of a compact support for the restriction of `K` to `G`, replacing the weight
`K (g, 1) ^ r` of the seminorms by `K (g, h) ^ r` changes them by at most the factor `c ^ r`. -/
theorem adelicSchwartzStage.exists_forall_height_prod [IsTopologicalGroup Gf]
    (K : GroupHeight (G × Gf)) {C : Set Gf} {J : Subgroup Gf} (hC : IsCompact C)
    (hJ : IsOpen (J : Set Gf)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G))
      (φ : adelicSchwartzStage I K.restrictFst C J),
      (∀ g h, K (g, h) ^ r * ‖invariantDeriv w v (φ.val h) g‖ ≤ c ^ r * seminorm r w v φ) ∧
        ∀ B, (∀ g h, K (g, h) ^ r * ‖invariantDeriv w v (φ.val h) g‖ ≤ B) →
          seminorm r w v φ ≤ c ^ r * B := by
  obtain ⟨c, hc, h⟩ := exists_forall_height_prod_le (I := I) K hC
  refine ⟨c, hc, fun r w v φ ↦ ?_⟩
  have hφ (y : Gf) (hy : y ∉ C) : ⇑(φ.val y) = 0 := by
    rw [(mem_adelicSchwartzStage.1 φ.property).1 y hy, FunLike.coe_zero]
  exact ⟨(h r w v (fun y ↦ φ.val y) hφ _).1 (le_seminorm hC hJ r w v φ), fun B hB ↦
    (seminorm_le_iff hC hJ r w v φ).2 ((h r w v (fun y ↦ φ.val y) hφ B).2 hB)⟩

namespace AdelicSchwartzFunction

variable [IsTopologicalGroup Gf]

/-- **Uniform decay.** The functions `H g ^ r * ‖L_w R_v Φ(·, h) g‖` of an adelic Schwartz function
are bounded on `G × Gf`. -/
theorem exists_forall_le (Φ : AdelicSchwartzFunction I H Gf) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) :
    ∃ B : ℝ, ∀ g h, H g ^ r * ‖invariantDeriv w v (fun x ↦ Φ (x, h)) g‖ ≤ B := by
  obtain ⟨C, J, φ, rfl⟩ := exists_ofStage_eq Φ
  exact ⟨adelicSchwartzStage.seminorm r w v φ, fun g h ↦ by
    simpa only [ofStage_apply] using
      adelicSchwartzStage.le_seminorm C.isCompact J.isOpen r w v φ g h⟩

/-- **Adelic Schwartz functions as functions on `G × Gf`.** A function `Φ` on `G × Gf` is an adelic
Schwartz function exactly when it vanishes for the finite variable outside a compact set, is right
invariant in the finite variable under an open subgroup, is smooth in the archimedean variable, and
all functions `H g ^ r * ‖L_w R_v Φ(·, h) g‖` are bounded. -/
theorem exists_coe_eq_iff {Φ : G × Gf → ℂ} :
    (∃ F : AdelicSchwartzFunction I H Gf, ⇑F = Φ) ↔
      (∃ C : Compacts Gf, ∀ g, ∀ h ∉ C, Φ (g, h) = 0) ∧
      (∃ J : OpenSubgroup Gf, ∀ u ∈ J, ∀ g h, Φ (g, h * u) = Φ (g, h)) ∧
      (∀ h, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ Φ (g, h)) ∧
      ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)), ∃ B : ℝ, ∀ g h,
        H g ^ r * ‖invariantDeriv w v (fun x ↦ Φ (x, h)) g‖ ≤ B := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.exists_compacts_forall_eq_zero,
      F.exists_openSubgroup_forall_eq.imp fun _ h u hu g y ↦ (h u hu g y).2, F.contMDiff_slice,
      F.exists_forall_le⟩
  · rintro ⟨⟨C, hC⟩, ⟨J, hJ⟩, hs, hb⟩
    let φ (h : Gf) : LieSchwartzFunction I H :=
      .ofContMDiffMap ⟨fun g ↦ Φ (g, h), hs h⟩ <| mem_schwartzSubmodule.2 fun r w v ↦
        (hb r w v).imp fun _ hB g ↦ hB g h
    have hφ (h : Gf) (g : G) : φ h g = Φ (g, h) :=
      congrFun (LieSchwartzFunction.coe_ofContMDiffMap _ _) g
    have hlc : IsLocallyConstant φ := isLocallyConstant_of_le_rightTranslationStabilizer J.isOpen
      fun u hu ↦ mem_rightTranslationStabilizer.2 fun h ↦ LieSchwartzFunction.ext fun g ↦ by
        rw [hφ, hφ, hJ u hu]
    have hc : HasCompactSupport φ := hlc.hasCompactSupport_of_support_subset C.isCompact
      fun h hh ↦ by_contra fun hmem ↦ hh <| LieSchwartzFunction.ext fun g ↦ by
        rw [hφ, hC g h hmem, zero_apply]
    have hmem : φ ∈ adelicSchwartzSubmodule I H Gf :=
      mem_adelicSchwartzSubmodule_iff_isLocallyConstant_and_hasCompactSupport.2 ⟨hlc, hc⟩
    exact ⟨ofSlices φ hmem,
      funext fun p ↦ (ofSlices_apply _ _ p).trans (hφ p.2 p.1)⟩

/-- **Adelic Schwartz functions with a height on the product.** For a height `K` on `G × Gf` the
adelic Schwartz functions relative to the restriction of `K` to `G` are the functions of
`exists_coe_eq_iff` for which all functions `K (g, h) ^ r * ‖L_w R_v Φ(·, h) g‖` are bounded. -/
theorem exists_coe_eq_iff_height_prod (K : GroupHeight (G × Gf)) {Φ : G × Gf → ℂ} :
    (∃ F : AdelicSchwartzFunction I K.restrictFst Gf, ⇑F = Φ) ↔
      (∃ C : Compacts Gf, ∀ g, ∀ h ∉ C, Φ (g, h) = 0) ∧
      (∃ J : OpenSubgroup Gf, ∀ u ∈ J, ∀ g h, Φ (g, h * u) = Φ (g, h)) ∧
      (∀ h, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ Φ (g, h)) ∧
      ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)), ∃ B : ℝ, ∀ g h,
        K (g, h) ^ r * ‖invariantDeriv w v (fun x ↦ Φ (x, h)) g‖ ≤ B := by
  constructor
  · rintro ⟨F, rfl⟩
    obtain ⟨hC, hJ, hs, -⟩ := exists_coe_eq_iff.1 ⟨F, rfl⟩
    refine ⟨hC, hJ, hs, fun r w v ↦ ?_⟩
    obtain ⟨C, J, φ, rfl⟩ := exists_ofStage_eq F
    obtain ⟨c, -, h⟩ := adelicSchwartzStage.exists_forall_height_prod (I := I) K C.isCompact
      J.isOpen
    exact ⟨c ^ r * adelicSchwartzStage.seminorm r w v φ, fun g y ↦ by
      simpa only [ofStage_apply] using (h r w v φ).1 g y⟩
  · rintro ⟨⟨C, hC⟩, hJ, hs, hb⟩
    refine exists_coe_eq_iff.2 ⟨⟨C, hC⟩, hJ, hs, fun r w v ↦ ?_⟩
    obtain ⟨c, -, h⟩ := exists_forall_height_prod_le (I := I) K C.isCompact
    obtain ⟨B, hB⟩ := hb r w v
    exact ⟨c ^ r * B, (h r w v (fun y x ↦ Φ (x, y)) (fun y hy ↦ funext fun x ↦ hC x y hy) B).2 hB⟩

/-- **Decay on the product.** An adelic Schwartz function decays faster than every power of the
height `K` on `G × Gf`, not only of its restriction to `G`. -/
theorem exists_forall_pow_mul_norm_le {K : GroupHeight (G × Gf)}
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, K p ^ r * ‖Φ p‖ ≤ B := by
  obtain ⟨-, -, -, h⟩ := (exists_coe_eq_iff_height_prod K).1 ⟨Φ, rfl⟩
  obtain ⟨B, hB⟩ := h r [] []
  simp only [invariantDeriv_nil_nil] at hB
  exact ⟨B, (mul_nonneg (pow_nonneg (K.nonneg _) r) (norm_nonneg _)).trans (hB 1 1),
    fun p ↦ hB p.1 p.2⟩

end AdelicSchwartzFunction

end TauCeti
