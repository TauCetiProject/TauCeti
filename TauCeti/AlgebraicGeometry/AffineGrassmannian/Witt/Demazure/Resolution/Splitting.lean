/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.Colimits
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Truncation
public import TauCeti.RingTheory.WittVector.Teichmuller.Splitting
import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# The first two steps of the Demazure resolution

Let `S` be a perfect ring of characteristic `p`. A point of the Demazure resolution `D_μ` over `S`
is a chain `W(S)ⁿ = L 0 ⊇ L 1 ⊇ L 2 ⊇ ⋯` of lattices with `p L i ⊆ L (i + 1)`. This file describes
`L 1` and `L 2` by linear algebra over `S`.

The lattice `L 1` is determined by its image `K` in `Sⁿ = L 0 ⧸ p L 0`, whose quotient `Sⁿ ⧸ K` is
finite projective of rank `#{j | 0 < μ j}` (`TauCeti.AffineGrassmannian.wittFirstStep`). If all
parts of `μ` are at most one, then every such `K` comes from exactly one chain
(`TauCeti.AffineGrassmannian.wittFirstStep_bijective`), and `K` is compatible with base change
(`TauCeti.AffineGrassmannian.toSubmodule_wittFirstStep_awayNatCastBaseChange`).

Suppose that `K` is an invertible `S`-module, as happens when exactly `n - 1` parts of `μ` are
nonzero. Then the Teichmüller expansion splits the reduction of `L 1`: writing
`v ≡ [v₀] + p [v₁]` modulo `p²`, the map `v ↦ (v₀, v₁ mod K)` induces an isomorphism
`L 1 ⧸ p L 1 ≃ K × Sⁿ ⧸ K` (`TauCeti.AffineGrassmannian.wittFirstStepSplitting`). So `L 2` is given
by a quotient of `K × Sⁿ ⧸ K` of rank `#{j | 1 < μ j}`
(`TauCeti.AffineGrassmannian.wittSecondStep`), and if all parts of `μ` are at most two, the fibres
of `D_μ → D_{min(μ, 1)}` are the Grassmannians of `K × Sⁿ ⧸ K`
(`isFiber_wittDemazureResolutionReductionFiberMap_wittLatticeSplitting`).

## Main definitions

* `TauCeti.AffineGrassmannian.wittFirstStep x`: the submodule `K` of `S^ι` attached to `L 1`, as a
  point of a Grassmannian.
* `TauCeti.AffineGrassmannian.wittFirstStepSplitting x`: the map `L 1 → K × S^ι ⧸ K`.
* `TauCeti.AffineGrassmannian.wittSecondStep x`: the image of `L 2` in `K × S^ι ⧸ K`, as a point of
  a Grassmannian.
* `TauCeti.AffineGrassmannian.wittLatticeSplitting y`: the splitting on the lattice of a point with
  parts at most one.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittFirstStep_iff`,
  `TauCeti.AffineGrassmannian.coeff_zero_mem_wittFirstStep_iff`,
  `TauCeti.AffineGrassmannian.wittFirstStepSplitting_mem_wittSecondStep_iff`: membership in `L 1`
  and in `L 2` in terms of the first and the second step.
* `TauCeti.AffineGrassmannian.wittFirstStep_bijective`: points with parts at most one.
* `TauCeti.AffineGrassmannian.ker_wittFirstStepSplitting`: the kernel of the splitting is `p L 1`.
* `TauCeti.AffineGrassmannian.step_two_eq_smul_step_zero_iff`: `L 2 = p L 0` exactly when the second
  step is the summand `S^ι ⧸ K`.
* `isFiber_wittDemazureResolutionReductionFiberMap_wittLatticeSplitting`: the fibres
  of `D_μ → D_{min(μ, 1)}`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), Appendix B, for the case of rank two.
-/

public section

open CategoryTheory Finset Module TensorProduct CommAlgCat TauCeti.CommAlgCat WittVector
open scoped Module.Grassmannian

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Ring

variable {S ι : Type*} [CommRing S] [Fintype ι]
  [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))] {μ : ι → ℕ}
  (x : DemazureSublattice (Ideal.span {(p : WittVector p S)}) μ
    (standard (WittVector p S) (Localization.Away (p : WittVector p S)) ι))

/-- Every member of the chain consists of vectors with coordinates in `W(S)`. -/
private theorem exists_eq_algebraMap {i : ℕ} (v : x.step i) :
    ∃ (w : ι → 𝕎 S)
      (h : (fun j ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w j)) ∈ x.step i),
      v = ⟨_, h⟩ := by
  obtain ⟨v, hv⟩ := v
  choose w hw using mem_standard.mp (x.step_le i hv)
  obtain rfl : (fun j ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w j)) = v := funext hw
  exact ⟨w, hv, rfl⟩

/-- Reduction modulo `p` of the standard lattice. -/
private noncomputable def stepZeroReduction :
    x.step 0 →ₛₗ[(constantCoeff : 𝕎 S →+* S)] (ι → S) :=
  (constantCoeff.toSemilinearMap.compLeftSemilinear ι).comp
    ((LinearEquiv.ofEq _ _ x.step_zero).trans
      (standardEquiv (𝕎 S) (Localization.Away (p : 𝕎 S)) ι).symm).toLinearMap

private theorem stepZeroReduction_mk {w : ι → 𝕎 S}
    (hw : (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w i)) ∈ x.step 0) :
    stepZeroReduction x ⟨_, hw⟩ = fun i ↦ (w i).coeff 0 := by
  have : (standardEquiv (𝕎 S) (Localization.Away (p : 𝕎 S)) ι).symm
      ((LinearEquiv.ofEq _ _ x.step_zero) ⟨_, hw⟩) = w :=
    (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (by simp))
  rw [stepZeroReduction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    this]
  ext i
  simp

private theorem stepZeroReduction_surjective : Function.Surjective (stepZeroReduction x) :=
  fun u ↦ ⟨⟨fun i ↦ algebraMap _ _ (teichmuller p (u i)), by simp⟩, by
    simp [stepZeroReduction_mk x]⟩

variable [CharP S p] [PerfectRing S p]

/-- A vector `w` of `W(S)^ι` lies in `p W(S)^ι` exactly when its zeroth coordinates vanish. -/
theorem mem_smul_step_zero_iff {w : ι → 𝕎 S} :
    (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w i)) ∈
      Ideal.span {(p : 𝕎 S)} • x.step 0 ↔ (fun i ↦ (w i).coeff 0) = 0 := by
  simp only [funext_iff, Pi.zero_apply, ← mem_span_p_iff_coeff_zero_eq_zero,
    Ideal.mem_span_singleton]
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨v, hv, h⟩ i
    obtain ⟨u, hu, hu'⟩ := exists_eq_algebraMap x ⟨v, hv⟩
    obtain rfl := congrArg Subtype.val hu'
    refine ⟨u i, FaithfulSMul.algebraMap_injective (𝕎 S) (Localization.Away (p : 𝕎 S)) ?_⟩
    rw [← congrFun h i]
    simp [Algebra.smul_def]
  · intro h
    choose u hu using h
    exact ⟨fun i ↦ algebraMap _ _ (u i), by simp, funext fun i ↦ by simp [hu, Algebra.smul_def]⟩

private theorem ker_stepZeroReduction :
    LinearMap.ker (stepZeroReduction x) = Ideal.span {(p : 𝕎 S)} • ⊤ := by
  ext v
  obtain ⟨w, hw, rfl⟩ := exists_eq_algebraMap x v
  rw [LinearMap.mem_ker, stepZeroReduction_mk, Submodule.mem_smul_top_iff, mem_smul_step_zero_iff]

/-- **The first step of a chain modulo `p`.** The image `K` of `L 1` in `S^ι`, the reduction modulo
`p` of `L 0 = W(S)^ι`. The quotient `S^ι ⧸ K` is finite projective of rank `#{j | 0 < μ j}`. -/
noncomputable def wittFirstStep : G(#{j | 0 < μ j}, ι → S; S) :=
  x.stepGrassmannian (constantCoeff_surjective p) ker_constantCoeff.ge
    (stepZeroReduction_surjective x)
      ((ker_stepZeroReduction x).trans_le (x.smul_top_le_comap_step 0))

variable {x}

/-- A vector `w` of `W(S)^ι` lies in `L 1` exactly when its vector of zeroth coordinates lies in the
first step. -/
theorem coeff_zero_mem_wittFirstStep_iff {w : ι → 𝕎 S} :
    (fun i ↦ (w i).coeff 0) ∈ (wittFirstStep x).toSubmodule ↔
      (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w i)) ∈ x.step 1 := by
  have hw : (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w i)) ∈ x.step 0 := by simp
  rw [← stepZeroReduction_mk x hw, wittFirstStep, DemazureSublattice.apply_mem_stepGrassmannian_iff]

/-- A vector `u` of `S^ι` lies in the first step exactly when its vector of Teichmüller
representatives lies in `L 1`. -/
theorem mem_wittFirstStep_iff {u : ι → S} : u ∈ (wittFirstStep x).toSubmodule ↔
    (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (teichmuller p (u i))) ∈ x.step 1 := by
  simp [← coeff_zero_mem_wittFirstStep_iff]

/-- **Points with parts at most one.** If all parts of `μ` are at most one, a point of type `μ` is
the same as a submodule of `S^ι` whose quotient is finite projective of rank `#{j | 0 < μ j}`. -/
theorem wittFirstStep_bijective (hμ : ∀ j, μ j ≤ 1) :
    Function.Bijective fun x : DemazureSublattice (Ideal.span {(p : 𝕎 S)}) μ
      (standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι) ↦ wittFirstStep x := by
  obtain ⟨_⟩ := DemazureSublattice.nonempty_unique_of_forall_eq_zero
    (I := Ideal.span {(p : 𝕎 S)}) (μ := fun j ↦ min (μ j) 0)
    (Λ₀ := standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι) fun j ↦ Nat.min_zero _
  let y : DemazureSublattice (Ideal.span {(p : 𝕎 S)}) (fun j ↦ min (μ j) 0)
    (standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι) := default
  let e := LinearEquiv.ofEq _ _ (y.step_eq_of_forall_le fun j ↦ (Nat.min_zero _).le).symm
  refine (Function.bijective_iff_existsUnique _).mpr fun N ↦ ?_
  refine (existsUnique_congr fun x ↦ ?_).mp <|
    DemazureSublattice.existsUnique_truncate_eq_and_mem_step_iff p_mem_nonZeroDivisors
      (IsLocalization.Away.algebraMap_isUnit _) hμ (constantCoeff_surjective p) ker_constantCoeff
      (ψ := (stepZeroReduction y).comp e.toLinearMap)
      ((stepZeroReduction_surjective y).comp e.surjective) N
  refine (and_iff_right (Subsingleton.elim _ _)).trans ⟨fun h ↦ ?_, ?_⟩
  · ext u
    have hw : (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (teichmuller p (u i))) ∈
        y.step 0 := by simp
    have := h (e.symm ⟨_, hw⟩)
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply,
      stepZeroReduction_mk] at this
    simp only [teichmuller_coeff_zero] at this
    exact mem_wittFirstStep_iff.trans this
  · rintro rfl v
    obtain ⟨w, hw, hv⟩ := exists_eq_algebraMap y (e v)
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hv, stepZeroReduction_mk,
      coeff_zero_mem_wittFirstStep_iff]
    exact iff_of_eq (congrArg (· ∈ x.step 1) (congrArg Subtype.val hv))

/-- The first step only depends on the truncation at a positive index. -/
@[simp]
theorem toSubmodule_wittFirstStep_truncate {m : ℕ} (hm : 1 ≤ m)
    (hp : (p : 𝕎 S) ∈ nonZeroDivisors (𝕎 S)) :
    (wittFirstStep (x.truncate m hp)).toSubmodule = (wittFirstStep x).toSubmodule := by
  ext u
  rw [mem_wittFirstStep_iff, mem_wittFirstStep_iff, DemazureSublattice.step_truncate,
    min_eq_left hm]

/-- **Base change of the first step.** For a map `f : S → T` of perfect rings, the first step of the
base change of `x` is the `T`-span of the image of the first step of `x`. -/
theorem toSubmodule_wittFirstStep_awayNatCastBaseChange {T : Type*} [CommRing T] [CharP T p]
    [PerfectRing T p] [FaithfulSMul (𝕎 T) (Localization.Away (p : 𝕎 T))] (f : S →+* T) :
    (wittFirstStep (x.awayNatCastBaseChange (WittVector.map f)
      (awayNatCastBaseChange_standard _))).toSubmodule =
        Submodule.span T ((f ∘ ·) '' (wittFirstStep x).toSubmodule) := by
  apply le_antisymm
  · intro u hu
    rw [mem_wittFirstStep_iff, DemazureSublattice.step_awayNatCastBaseChange] at hu
    -- The vectors with zeroth coordinates in the span on the right form a `W(T)`-submodule.
    have h : Submodule.span (𝕎 T) ((Localization.awayNatCastMap p (WittVector.map f)).compLeft ι ''
        (x.step 1)) ≤ (coeffZeroPreimage p (Submodule.span T
          ((f ∘ ·) '' ((wittFirstStep x).toSubmodule : Set (ι → S))))).map
            ((Algebra.linearMap (𝕎 T) (Localization.Away (p : 𝕎 T))).compLeft ι) := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, hv'⟩ := exists_eq_algebraMap x ⟨v, hv⟩
      obtain rfl := congrArg Subtype.val hv'
      exact ⟨fun i ↦ WittVector.map f (w i), mem_coeffZeroPreimage.mpr <| Submodule.subset_span
        ⟨_, coeff_zero_mem_wittFirstStep_iff.mpr hw, by ext; simp⟩, by ext; simp⟩
    obtain ⟨w, hw, hwu⟩ := h hu
    obtain rfl : w = fun i ↦ teichmuller p (u i) := funext fun i ↦
      FaithfulSMul.algebraMap_injective (𝕎 T) (Localization.Away (p : 𝕎 T)) (congrFun hwu i)
    simpa using mem_coeffZeroPreimage.mp hw
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine mem_wittFirstStep_iff.mpr ?_
    rw [DemazureSublattice.step_awayNatCastBaseChange]
    exact Submodule.subset_span ⟨_, mem_wittFirstStep_iff.mp hu, by ext; simp⟩

/-- If all but one of the parts of `μ` are nonzero, the first step `K` is an invertible
`S`-module. -/
theorem invertible_wittFirstStep (hμ : #{j | 0 < μ j} + 1 = Fintype.card ι) :
    Module.Invertible S (wittFirstStep x).toSubmodule := by
  refine .of_rankAtStalk_eq_one fun 𝔭 ↦ ?_
  have := 𝔭.nontrivial
  exact (wittFirstStep x).rankAtStalk_toSubmodule (l := 1)
    (fun 𝔮 ↦ (congrFun (rankAtStalk_eq_finrank_of_free (R := S)) 𝔮).trans (by simp [hμ])) 𝔭

variable (x)

/-- If exactly one part of `μ` is nonzero, the quotient of `S^ι` by the first step is an invertible
`S`-module. -/
theorem invertible_quotient_wittFirstStep (hμ : #{j | 0 < μ j} = 1) :
    Module.Invertible S ((ι → S) ⧸ (wittFirstStep x).toSubmodule) :=
  .of_rankAtStalk_eq_one fun 𝔭 ↦ ((wittFirstStep x).rankAtStalk_eq 𝔭).trans hμ

/-- The vectors of `W(S)^ι` whose zeroth coordinates lie in the first step form the lattice
`L 1`. -/
private noncomputable def coeffZeroPreimageEquiv :
    coeffZeroPreimage p (wittFirstStep x).toSubmodule ≃ₗ[𝕎 S] x.step 1 :=
  have hinj : Function.Injective
      ((Algebra.linearMap (𝕎 S) (Localization.Away (p : 𝕎 S))).compLeft ι) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_compLeft,
      LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective _ _), Submodule.pi_univ_bot]
  (Submodule.equivMapOfInjective _ hinj _).trans <| .ofEq _ _ <| by
      ext v
      refine ⟨?_, fun hv ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact coeff_zero_mem_wittFirstStep_iff.mp (mem_coeffZeroPreimage.mp hw)
      · obtain ⟨w, hw, h⟩ := exists_eq_algebraMap x ⟨v, hv⟩
        exact ⟨w, mem_coeffZeroPreimage.mpr (coeff_zero_mem_wittFirstStep_iff.mpr hw),
          (congrArg Subtype.val h).symm⟩

/-- `coeffZeroPreimageEquiv` is the inclusion of `W(S)^ι` in `W(S)[1/p]^ι`. -/
private theorem coe_coeffZeroPreimageEquiv_apply
    (w : coeffZeroPreimage p (wittFirstStep x).toSubmodule) :
    (coeffZeroPreimageEquiv x w : ι → Localization.Away (p : 𝕎 S)) =
      fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w.val i) := by
  rw [coeffZeroPreimageEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply]
  ext i
  simp

variable [Module.Invertible S (wittFirstStep x).toSubmodule]

/-- **The splitting of the reduction of `L 1`.** If the first step `K` is invertible, the map
`L 1 → K × S^ι ⧸ K` sends `v ≡ [v₀] + p [v₁]` modulo `p²` to `(v₀, v₁ mod K)`. It is surjective with
kernel `p L 1`. -/
noncomputable def wittFirstStepSplitting : x.step 1 →ₛₗ[(constantCoeff : 𝕎 S →+* S)]
    (wittFirstStep x).toSubmodule × ((ι → S) ⧸ (wittFirstStep x).toSubmodule) :=
  (teichmullerSplitting p (wittFirstStep x).toSubmodule).comp
    (coeffZeroPreimageEquiv x).symm.toLinearMap

variable {x} in
/-- The splitting in terms of coordinates in `W(S)`. -/
@[simp]
theorem wittFirstStepSplitting_mk {w : ι → 𝕎 S}
    (hw : (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w i)) ∈ x.step 1) :
    wittFirstStepSplitting x ⟨_, hw⟩ =
      (⟨fun i ↦ (w i).coeff 0, coeff_zero_mem_wittFirstStep_iff.mpr hw⟩,
        Submodule.Quotient.mk fun i ↦ (w i).teichmullerCoeff 1) := by
  have : (coeffZeroPreimageEquiv x).symm ⟨_, hw⟩ =
      ⟨w, mem_coeffZeroPreimage.mpr (coeff_zero_mem_wittFirstStep_iff.mpr hw)⟩ :=
    (LinearEquiv.symm_apply_eq _).mpr 
      (Subtype.ext (coe_coeffZeroPreimageEquiv_apply x ⟨w, _⟩).symm)
  rw [wittFirstStepSplitting, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this,
    teichmullerSplitting_apply]

/-- The splitting `L 1 → K × S^ι ⧸ K` is surjective. -/
theorem wittFirstStepSplitting_surjective : Function.Surjective (wittFirstStepSplitting x) :=
  teichmullerSplitting_surjective.comp (coeffZeroPreimageEquiv x).symm.surjective

/-- The kernel of the splitting `L 1 → K × S^ι ⧸ K` is `p L 1`. -/
theorem ker_wittFirstStepSplitting :
    LinearMap.ker (wittFirstStepSplitting x) = Ideal.span {(p : 𝕎 S)} • ⊤ := by
  rw [wittFirstStepSplitting, LinearMap.ker_comp, ker_teichmullerSplitting,
    ← Submodule.map_equiv_eq_comap_symm]
  simp [Submodule.map_smul'']

/-- **The second step of a chain modulo `p`.** If the first step `K` is invertible, this is the
image of `L 2` in `K × S^ι ⧸ K`. The quotient by it is finite projective of rank
`#{j | 1 < μ j}`. -/
noncomputable def wittSecondStep : G(#{j | 1 < μ j},
    (wittFirstStep x).toSubmodule × ((ι → S) ⧸ (wittFirstStep x).toSubmodule); S) :=
  x.stepGrassmannian (constantCoeff_surjective p) ker_constantCoeff.ge
    (wittFirstStepSplitting_surjective x)
      ((ker_wittFirstStepSplitting x).trans_le (x.smul_top_le_comap_step 1))

variable {x}

/-- A vector of `L 1` lies in `L 2` exactly when its image in `K × S^ι ⧸ K` lies in the second
step. -/
@[simp]
theorem wittFirstStepSplitting_mem_wittSecondStep_iff {v : x.step 1} :
    wittFirstStepSplitting x v ∈ (wittSecondStep x).toSubmodule ↔
      (v : ι → Localization.Away (p : 𝕎 S)) ∈ x.step 2 :=
  x.apply_mem_stepGrassmannian_iff ..

/-- The member `L 2` of the chain is `p L 0` exactly when the second step is the summand `S^ι ⧸ K`
of `K × S^ι ⧸ K`. -/
theorem step_two_eq_smul_step_zero_iff :
    x.step 2 = Ideal.span {(p : 𝕎 S)} • x.step 0 ↔
      (wittSecondStep x).toSubmodule = Submodule.snd S _ _ := by
  have hv (v : x.step 1) : wittFirstStepSplitting x v ∈ Submodule.snd S _ _ ↔
      (v : ι → Localization.Away (p : 𝕎 S)) ∈ Ideal.span {(p : 𝕎 S)} • x.step 0 := by
    obtain ⟨w, hw, rfl⟩ := exists_eq_algebraMap x v
    rw [mem_smul_step_zero_iff, wittFirstStepSplitting_mk, Submodule.mem_snd,
      ← Submodule.coe_eq_zero]
  constructor
  · intro h
    ext u
    obtain ⟨v, rfl⟩ := wittFirstStepSplitting_surjective x u
    rw [wittFirstStepSplitting_mem_wittSecondStep_iff, hv, h]
  · intro h
    ext v
    by_cases hv₁ : v ∈ x.step 1
    · rw [← hv ⟨v, hv₁⟩, ← h, wittFirstStepSplitting_mem_wittSecondStep_iff]
    · exact iff_of_false (fun h ↦ hv₁ (x.step_antitone one_le_two h))
        fun h ↦ hv₁ (x.smul_step_le 0 h)

section Lattice

variable (y : DemazureSublattice (Ideal.span {(p : WittVector p S)}) (fun j ↦ min (μ j) 1)
    (standard (WittVector p S) (Localization.Away (p : WittVector p S)) ι))
  [Module.Invertible S (wittFirstStep y).toSubmodule]

/-- **The splitting of the reduction of the lattice of `y`**, for a point `y` with parts at most one
whose first step `K` is invertible: the map `v ↦ (v₀, v₁ mod K)`. The lattice of `y` is `L 1`, and
this is `TauCeti.AffineGrassmannian.wittFirstStepSplitting`. -/
noncomputable def wittLatticeSplitting :
    y.lattice.toSubmodule →ₛₗ[(constantCoeff : 𝕎 S →+* S)]
      (wittFirstStep y).toSubmodule × ((ι → S) ⧸ (wittFirstStep y).toSubmodule) :=
  (wittFirstStepSplitting y).comp (LinearEquiv.ofEq _ _
    (y.step_eq_of_forall_le fun _ ↦ min_le_right _ _).symm).toLinearMap

variable {y} in
/-- The splitting in terms of coordinates in `W(S)`. -/
@[simp]
theorem wittLatticeSplitting_mk {w : ι → 𝕎 S}
    (hw : (fun i ↦ algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (w i)) ∈
      y.lattice.toSubmodule) :
    wittLatticeSplitting y ⟨_, hw⟩ = (⟨fun i ↦ (w i).coeff 0, coeff_zero_mem_wittFirstStep_iff.mpr
        ((y.step_eq_of_forall_le fun _ ↦ min_le_right _ _).ge hw)⟩,
      Submodule.Quotient.mk fun i ↦ (w i).teichmullerCoeff 1) := by
  have h := y.step_eq_of_forall_le fun _ ↦ min_le_right _ _
  have : LinearEquiv.ofEq _ _ h.symm ⟨_, hw⟩ = ⟨_, h.ge hw⟩ :=
    Subtype.ext (LinearEquiv.coe_ofEq_apply _ _)
  rw [wittLatticeSplitting, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this,
    wittFirstStepSplitting_mk]

/-- The splitting on the lattice `Λ` of `y` is surjective. -/
theorem wittLatticeSplitting_surjective : Function.Surjective (wittLatticeSplitting y) :=
  (wittFirstStepSplitting_surjective y).comp (LinearEquiv.surjective _)

/-- The kernel of the splitting on the lattice `Λ` of `y` is `p Λ`. -/
theorem ker_wittLatticeSplitting :
    LinearMap.ker (wittLatticeSplitting y) = Ideal.span {(p : 𝕎 S)} • ⊤ := by
  rw [wittLatticeSplitting, LinearMap.ker_comp, ker_wittFirstStepSplitting,
    ← LinearEquiv.symm_symm (LinearEquiv.ofEq _ _ _), ← Submodule.map_equiv_eq_comap_symm]
  simp [Submodule.map_smul'']

end Lattice

end Ring

section Fiber

universe u

variable {n : ℕ} {μ : Fin n → ℕ} {k : Type u} [CommRing k] {S : PerfectFpAlgCat.{u} p k}
  [CharP S.obj p]

/-- **The fibres of the second step.** Let all parts of `μ` be at most two, and let `y` be a point
of `D_{min(μ, 1)}` over `S` whose first step `K` is invertible. The fibre over `y` of
`D_μ → D_{min(μ, 1)}` is the functor on perfect `S`-algebras `T` of the quotients of
`T ⊗ (K × Sⁿ ⧸ K)` which are finite projective of rank `#{j | 1 < μ j}` over `T`. The chain attached
to a quotient is described by
`TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionReductionFiberMap_iff`. -/
theorem isFiber_wittDemazureResolutionReductionFiberMap_wittLatticeSplitting (hμ : ∀ j, μ j ≤ 2)
    (y : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) (fun j ↦ min (μ j) 1)
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n)))
    [Module.Invertible S.obj (wittFirstStep y).toSubmodule] :
    FunctorOfPoints.Perfect.IsFiber (perfectAlgebraWittDemazureResolutionTruncation p n μ 1 k) y
      (wittDemazureResolutionReductionFiberMap hμ y (wittLatticeSplitting_surjective y)
        (ker_wittLatticeSplitting y)) :=
  isFiber_wittDemazureResolutionReductionFiberMap ..

end Fiber

end TauCeti.AffineGrassmannian
