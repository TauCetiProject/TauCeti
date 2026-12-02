/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Every Čech cocycle of closed one-forms is a primitive cocycle

Let `B` be a Hausdorff σ-compact manifold modelled on a finite-dimensional space, and let `Z¹` be
the sheaf of closed one-forms on `B` (`TauCeti.closedFormModPresheaf` with the zero subgroups).
A closed two-form `η` with local primitives `α i`, `dα i = η` on the members `U i` of an open cover,
has the **primitive cocycle** `[α j - α i]` in `Z¹` (`TauCeti.primitiveCocycle`), whose class in
`H¹(U; Z¹)` only depends on the de Rham class of `η` and vanishes only when `η` is exact
(`TauCeti.toHomology_primitiveCocycle_bot_eq_zero_iff`). This file proves that every class of
`H¹(U; Z¹)` becomes, after shrinking the cover, the class of a closed two-form: every Čech
one-cocycle `c i j` of closed one-forms on an open cover `U` of `B` is, on a shrinking of the
cover, exactly the primitive cocycle of a closed two-form
(`TauCeti.exists_primitiveCochain_eq_cochainsMap₁`). This is the step towards the surjectivity of
the Čech–de Rham map `H²_dR(B) → H¹(B; Z¹)` that needs partitions of unity; surjectivity itself
also needs the compatibility of the comparison with refinement of covers, which is not treated
here.

The construction is the partition of unity formula of Bott and Tu. Choose a smooth partition of
unity `ρ` subordinate to `U` and put

`α i = ∑ₖ ρ k • c k i` on `U i`.

On `U i ∩ U j` the cocycle identity `c k j = c k i + c i j` and `∑ₖ ρ k = 1` give
`α j - α i = c i j`, which is closed, so the two-forms `dα i` agree on the overlaps and glue to a
closed two-form `η` with `dα i = η` on `U i`. The primitives of a primitive cocycle are global
one-forms, and `α i` is only smooth on `U i`. So `α i` is multiplied by a cutoff function equal to
`1` on the support of `ρ i` and supported in `U i`, and the cover is shrunk to the supports
`V i = {ρ i ≠ 0} ⊆ U i`, which still cover `B`. On this refinement the primitive cocycle of `η`
is the restriction of `c`, and the class of `c`, restricted to `V`, is the class of `η`
(`TauCeti.exists_toHomology_primitiveCocycle_eq_homologyMap`).

Some shrinking is needed. Cover the sphere `S²` by the complements `U₁` and `U₂` of the two
poles. If a global one-form `α` has `dα = η` on the dense set `U₁`, then `dα = η` on all of `S²` by
continuity, so `η` is exact. On this cover only exact two-forms have primitive cocycles, while
`H¹(U; Z¹)` contains the nonzero class of the angular form `dθ` on `U₁ ∩ U₂`.

## Main results

* `TauCeti.exists_primitiveCochain_eq_cochainsMap₁`: every one-cocycle of closed one-forms on an
  open cover is, on a shrinking of the cover, the primitive cocycle of a closed two-form.
* `TauCeti.exists_toHomology_primitiveCocycle_eq_homologyMap`: the same statement for classes in
  degree one Čech cohomology.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Proposition 8.5 and Theorem 8.9 (the Čech–de Rham isomorphism).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Set
open scoped ContDiff Manifold Topology

universe u v w

namespace TauCeti

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B]

namespace CechDeRham

variable {ι : Type w} {U : ι → Opens (TopCat.of B)}

/-- A section of `Z¹` over `W` is near every point of `W` the section of a smooth one-form which
is closed near that point. -/
private theorem exists_eventually_quotientBot_val_eq {W : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {b : B} (hb : b ∈ W) :
    ∃ φ : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 b, (mextDerivₗ J 1 φ).val y = 0) ∧
      ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ W, QuotientAddGroup.quotientBot
        (closedFormModPresheaf.val τ ⟨y, hy⟩) = SmoothForm.degreeOneEquiv φ y := by
  obtain ⟨φ, hφ, hτφ⟩ := closedFormModPresheaf.exists_eventually_val_eq τ ⟨b, hb⟩
  rw [nhds_subtype, eventually_comap] at hτφ
  refine ⟨φ, hφ, hτφ.mono fun y hy hyW ↦ ?_⟩
  rw [hy ⟨y, hyW⟩ rfl, QuotientAddGroup.quotientBot_mk]

variable (z : ∀ i j,
  (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
    (op (U i ⊓ U j)))

open Classical in
/-- The covector field of the cochain `z` on `U k ∩ U i`, extended by zero. -/
private def covector (k i : ι) (y : B) : TangentSpace J y →L[ℝ] ℝ :=
  if h : y ∈ U k ⊓ U i then QuotientAddGroup.quotientBot (closedFormModPresheaf.val (z k i) ⟨y, h⟩)
  else 0

private theorem covector_of_mem {k i : ι} {y : B} (h : y ∈ U k ⊓ U i) :
    covector z k i y =
      QuotientAddGroup.quotientBot (closedFormModPresheaf.val (z k i) ⟨y, h⟩) := by
  simp only [covector, h, ↓reduceDIte]

/-- The covector field of `z` is smooth on `U k ∩ U i`, and near every point of `U k ∩ U i` it is
the section of a one-form closed near that point. -/
private theorem exists_eventually_covector_eq {k i : ι} {b : B} (hb : b ∈ U k ⊓ U i) :
    ∃ φ : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 b, (mextDerivₗ J 1 φ).val y = 0) ∧
      ∀ᶠ y in 𝓝 b, covector z k i y = SmoothForm.degreeOneEquiv φ y := by
  obtain ⟨φ, hφ, hzφ⟩ := exists_eventually_quotientBot_val_eq (z k i) hb
  refine ⟨φ, hφ, (hzφ.and ((U k ⊓ U i).isOpen.mem_nhds hb)).mono fun y hy ↦ ?_⟩
  rw [covector_of_mem z hy.2, hy.1 hy.2]

private theorem contMDiffAt_covector {k i : ι} {b : B} (hb : b ∈ U k ⊓ U i) :
    ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) y (covector z k i y)) b := by
  obtain ⟨φ, -, hφ⟩ := exists_eventually_covector_eq z hb
  exact ((SmoothForm.degreeOneEquiv φ).contMDiff b).congr_of_eventuallyEq
    (hφ.mono fun y hy ↦ congrArg (Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) y) hy)

/-- **The cocycle identity for the covector fields**: on `U k ∩ U i ∩ U j`,
`c k j = c k i + c i j`. -/
private theorem covector_eq_add
    (hz : z ∈ Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U)
    {k i j : ι} {y : B} (hk : y ∈ U k) (hi : y ∈ U i) (hj : y ∈ U j) :
    covector z k j y = covector z k i y + covector z i j y := by
  have h := congrArg (fun τ ↦ QuotientAddGroup.quotientBot (closedFormModPresheaf.val τ
    (⟨y, ⟨hk, hi⟩, hj⟩ : ((U k ⊓ U i ⊓ U j : Opens (TopCat.of B)) : Set B))))
    ((Topology.CechOne.mem_cocycles₁_iff _ U).1 hz k i j)
  simp only [closedFormModPresheaf_add_apply, closedFormModPresheaf_sub_apply,
    closedFormModPresheaf_map_apply, closedFormModPresheaf_zero_apply, map_add, map_sub,
    map_zero] at h
  rw [covector_of_mem z ⟨hk, hj⟩, covector_of_mem z ⟨hk, hi⟩, covector_of_mem z ⟨hi, hj⟩]
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-! ### The partition of unity combination -/

variable (ρ : SmoothPartitionOfUnity ι J B univ)

/-- The combination `∑ₖ ρ k • c k i` of the covector fields of `z` with the weights of `ρ`. -/
private def weightedCovector (i : ι) (y : B) : TangentSpace J y →L[ℝ] ℝ :=
  ∑ᶠ k, ρ k y • covector z k i y

variable {z ρ}

/-- For `ρ` subordinate to `U`, the combination `∑ₖ ρ k • c k i` is smooth on `U i`. -/
private theorem contMDiffOn_weightedCovector (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B))
    (i : ι) :
    ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) y (weightedCovector z ρ i y)) (U i) := by
  refine ContMDiffOn.finsum_section_of_locallyFinite
    (ρ.locallyFinite.subset fun k y hy ↦ left_ne_zero_of_smul hy) fun k b hb ↦ ?_
  by_cases hbk : b ∈ tsupport (ρ k)
  · exact (((ρ k).contMDiff b).smul_section
      (contMDiffAt_covector z ⟨hρ k hbk, hb⟩)).contMDiffWithinAt
  · -- Off the support of `ρ k` the term vanishes near `b`.
    refine (Bundle.contMDiffAt_zeroSection ℝ
      (fun y : B ↦ TangentSpace J y →L[ℝ] ℝ)).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 hbk).mono fun y hy ↦ ?_) |>.contMDiffWithinAt
    simp only [hy, Pi.zero_apply, zero_smul, Bundle.zeroSection]

/-- **The combinations differ by the cocycle**: where both `ρ i` and `ρ j` are nonzero,
`∑ₖ ρ k • c k j - ∑ₖ ρ k • c k i = c i j`, by the cocycle identity `c k j = c k i + c i j` and
`∑ₖ ρ k = 1`. -/
private theorem weightedCovector_sub_weightedCovector
    (hz : z ∈ Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B)) {i j : ι} {y : B} (hi : y ∈ U i)
    (hj : y ∈ U j) :
    weightedCovector z ρ j y - weightedCovector z ρ i y = covector z i j y := by
  have hfin : (Function.support fun k ↦ ρ k y).Finite := ρ.locallyFinite.point_finite y
  rw [weightedCovector, weightedCovector,
    ← finsum_sub_distrib (f := fun k ↦ ρ k y • covector z k j y)
      (g := fun k ↦ ρ k y • covector z k i y) (hfin.subset fun k hk ↦ left_ne_zero_of_smul hk)
      (hfin.subset fun k hk ↦ left_ne_zero_of_smul hk)]
  calc ∑ᶠ k, (ρ k y • covector z k j y - ρ k y • covector z k i y)
      = ∑ᶠ k, ρ k y • covector z i j y := finsum_congr fun k ↦ by
        by_cases hk : ρ k y = 0
        · simp [hk]
        · rw [covector_eq_add z hz (hρ k (subset_tsupport _ hk)) hi hj, smul_add,
            add_sub_cancel_left]
    _ = (∑ᶠ k, ρ k y) • covector z i j y := (finsum_smul' hfin _).symm
    _ = covector z i j y := by rw [ρ.sum_eq_one (mem_univ y), one_smul]

/-! ### Global primitives and the glued two-form -/

variable {f : ι → C^∞⟮J, B; 𝓘(ℝ), ℝ⟯}

variable (z) in
/-- The global one-form `f i • ∑ₖ ρ k • c k i`, for a cutoff `f i` supported in `U i`. -/
private def primitive (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B))
    (hfU : ∀ i, tsupport (f i) ⊆ U i) (i : ι) : SmoothForm J B ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨⇑(f i) • weightedCovector z ρ i, ContMDiffOn.smul_section_of_tsupport
      (f i).contMDiff.contMDiffOn (U i).isOpen (hfU i) (contMDiffOn_weightedCovector hρ i)⟩

private theorem degreeOneEquiv_primitive (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B))
    (hfU : ∀ i, tsupport (f i) ⊆ U i) (i : ι) (y : B) :
    SmoothForm.degreeOneEquiv (primitive z hρ hfU i) y = f i y • weightedCovector z ρ i y := by
  rw [primitive, LinearEquiv.apply_symm_apply, ContMDiffSection.coeFn_mk, Pi.smul_apply']

/-- Where `ρ i` and `ρ j` are nonzero, the primitives differ by the cocycle: `α j - α i = c i j`. -/
private theorem degreeOneEquiv_primitive_sub
    (hz : z ∈ Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B)) (hfU : ∀ i, tsupport (f i) ⊆ U i)
    (hf1 : ∀ i, ∀ y ∈ tsupport (ρ i), f i y = 1) {i j : ι} {y : B} (hi : ρ i y ≠ 0)
    (hj : ρ j y ≠ 0) :
    SmoothForm.degreeOneEquiv (primitive z hρ hfU j - primitive z hρ hfU i) y =
      covector z i j y := by
  rw [SmoothForm.degreeOneEquiv_sub_apply, degreeOneEquiv_primitive, degreeOneEquiv_primitive,
    hf1 i y (subset_tsupport _ hi), hf1 j y (subset_tsupport _ hj), one_smul, one_smul,
    weightedCovector_sub_weightedCovector hz hρ (hρ i (subset_tsupport _ hi))
      (hρ j (subset_tsupport _ hj))]

/-- **The primitives have the same exterior derivative on the overlaps**: where `ρ i` and `ρ j`
are nonzero, `α j - α i` is near every point the closed one-form representing the cocycle. -/
private theorem mextDerivₗ_primitive_eq
    (hz : z ∈ Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B)) (hfU : ∀ i, tsupport (f i) ⊆ U i)
    (hf1 : ∀ i, ∀ y ∈ tsupport (ρ i), f i y = 1) {i j : ι} {y : B} (hi : ρ i y ≠ 0)
    (hj : ρ j y ≠ 0) :
    (mextDerivₗ J 1 (primitive z hρ hfU j)).val y =
      (mextDerivₗ J 1 (primitive z hρ hfU i)).val y := by
  obtain ⟨φ, hφ, hcφ⟩ := exists_eventually_covector_eq z
    ⟨hρ i (subset_tsupport _ hi), hρ j (subset_tsupport _ hj)⟩
  have hij : ∀ᶠ y' in 𝓝 y, (primitive z hρ hfU j - primitive z hρ hfU i).val y' = φ.val y' :=
    (hcφ.and (((ρ i).contMDiff.continuous.isOpen_support.inter
      (ρ j).contMDiff.continuous.isOpen_support).mem_nhds ⟨hi, hj⟩)).mono
      fun y' hy' ↦ SmoothForm.degreeOneEquiv_apply_inj.1
        ((degreeOneEquiv_primitive_sub hz hρ hfU hf1 hy'.2.1 hy'.2.2).trans hy'.1)
  rw [← sub_eq_zero, ← SmoothForm.mextDerivₗ_sub_apply, mextDerivₗ_apply,
    mextDeriv_congr_of_eventuallyEq hij, ← mextDerivₗ_apply]
  exact hφ.self_of_nhds

/-- **The glued two-form.** The exterior derivatives of the primitives glue to a closed two-form
`η` with `dα i = η` wherever `ρ i` is nonzero. -/
private theorem exists_isClosed_mextDerivₗ_primitive_eq
    (hz : z ∈ Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U)
    (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B)) (hfU : ∀ i, tsupport (f i) ⊆ U i)
    (hf1 : ∀ i, ∀ y ∈ tsupport (ρ i), f i y = 1) :
    ∃ η : SmoothForm J B ℝ 2, η.IsClosed ∧
      ∀ i, ∀ y, ρ i y ≠ 0 → (mextDerivₗ J 1 (primitive z hρ hfU i)).val y = η.val y := by
  choose idx hidx using fun b : B ↦ ρ.toPartitionOfUnity.exists_pos (mem_univ b)
  -- At each point, the derivative of the primitive of a chosen index with `ρ` nonzero there.
  let g : RoughForm J B ℝ 2 := fun y ↦ (mextDerivₗ J 1 (primitive z hρ hfU (idx y))).val y
  have hg (b : B) : ∀ᶠ y in 𝓝 b, g y = (mextDerivₗ J 1 (primitive z hρ hfU (idx b))).val y :=
    eventually_of_mem ((ρ (idx b)).contMDiff.continuous.isOpen_support.mem_nhds (hidx b).ne')
      fun y hy ↦ mextDerivₗ_primitive_eq hz hρ hfU hf1 hy (hidx y).ne'
  have hgs : IsSmoothForm J ∞ g := (isSmoothForm_def _ _).2 fun b ↦
    (SmoothForm.contMDiff_mextDeriv (primitive z hρ hfU (idx b)) b).congr_of_eventuallyEq
      ((hg b).mono fun y hy ↦ congrArg (Bundle.TotalSpace.mk' _ y)
        (hy.trans (congrFun (mextDerivₗ_apply J 1 _) y)))
  refine ⟨⟨g, hgs.mem_smoothBundleForms⟩,
    (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).2 fun b ↦ ?_,
    fun i y hy ↦ (mextDerivₗ_primitive_eq hz hρ hfU hf1 hy (hidx y).ne').symm⟩
  rw [mextDeriv_congr_of_eventuallyEq (hg b), mextDerivₗ_apply]
  exact congrFun (SmoothForm.mextDeriv_mextDeriv _) b

end CechDeRham

open CechDeRham

/-- **Every Čech cocycle of closed one-forms is a primitive cocycle after shrinking.** Let `B`
be a Hausdorff σ-compact manifold modelled on a finite-dimensional space, `U` an open cover of `B`
and `c` a Čech one-cocycle on `U` with values in the sheaf `Z¹` of closed one-forms. There are a
shrinking `V i ⊆ U i` of the cover, still covering `B`, a closed two-form `η` and one-forms `α i`
with `dα i = η` on `V i`, whose primitive cocycle `[α j - α i]` on `V` is the restriction of `c` to
`V`. -/
theorem exists_primitiveCochain_eq_cochainsMap₁ [FiniteDimensional ℝ F] [T2Space B]
    [SigmaCompactSpace B] {ι : Type w} {U : ι → Opens (TopCat.of B)} (hU : ∀ b, ∃ i, b ∈ U i)
    (c : Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U) :
    ∃ (V : ι → Opens (TopCat.of B)) (hVU : ∀ i, V i ≤ U i) (η : SmoothForm J B ℝ 2)
      (α : ι → SmoothForm J B ℝ 1) (hα : ∀ i, ∀ y ∈ V i, (mextDerivₗ J 1 (α i)).val y = η.val y),
      (∀ b, ∃ i, b ∈ V i) ∧ η.IsClosed ∧
        primitiveCochain (fun _ ↦ ⊥) V α η hα =
          Topology.CechOne.cochainsMap₁
            (⟨id, fun i ↦ homOfLE (hVU i)⟩ :
              Limits.FormalCoproduct.mk _ V ⟶ Limits.FormalCoproduct.mk _ U)
            c.val := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate J isClosed_univ
    (fun i ↦ (U i : Set B)) (fun i ↦ (U i).isOpen) fun b _ ↦ mem_iUnion.2 (hU b)
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H B
  -- Cutoffs equal to `1` on the support of `ρ i` and to `0` near the complement of `U i`.
  choose f hf0 hf1 _ using fun i ↦ exists_contMDiffMap_zero_one_nhds_of_isClosed J (n := ⊤)
    (U i).isOpen.isClosed_compl (isClosed_tsupport (ρ i))
    (disjoint_compl_left_iff_subset.mpr (hρ i))
  have hfU (i : ι) : tsupport (f i) ⊆ U i := fun y hy ↦ by
    by_contra hyU
    exact notMem_tsupport_iff_eventuallyEq.2 ((hf0 i).filter_mono (nhds_le_nhdsSet hyU)) hy
  obtain ⟨η, hηc, hη⟩ := exists_isClosed_mextDerivₗ_primitive_eq c.property hρ hfU
    fun i y hy ↦ (hf1 i).self_of_nhdsSet y hy
  -- The shrinking: the supports of the partition of unity.
  let V : ι → Opens (TopCat.of B) :=
    fun i ↦ ⟨Function.support (ρ i), (ρ i).contMDiff.continuous.isOpen_support⟩
  refine ⟨V, fun i y hy ↦ hρ i (subset_tsupport _ hy), η, primitive c.val hρ hfU,
    fun i y hy ↦ hη i y hy, fun b ↦ ?_, hηc, ?_⟩
  · obtain ⟨i, hi⟩ := ρ.toPartitionOfUnity.exists_pos (mem_univ b)
    exact ⟨i, hi.ne'⟩
  · funext i j
    refine closedFormModPresheaf.ext fun y ↦ QuotientAddGroup.quotientBot.injective ?_
    rw [primitiveCochain_apply, Topology.CechOne.cochainsMap₁_apply,
      closedFormModPresheaf_map_apply, QuotientAddGroup.quotientBot_mk]
    exact (degreeOneEquiv_primitive_sub c.property hρ hfU
      (fun i y hy ↦ (hf1 i).self_of_nhdsSet y hy) y.property.1 y.property.2).trans
        (covector_of_mem _ _)

/-- **Every Čech cocycle of closed one-forms is a primitive cocycle after shrinking, on
classes.** For every class in the degree one Čech cohomology `H¹(U; Z¹)` of an open cover `U` of
`B` with values in the sheaf of closed one-forms, there are a shrinking `V i ⊆ U i` of the cover,
still covering `B`, and a closed two-form `η` with local primitives `α i` on the `V i`, such that
the class of the primitive cocycle of `η` on `V` is the image of the given class under refinement
to `V`. -/
theorem exists_toHomology_primitiveCocycle_eq_homologyMap [FiniteDimensional ℝ F] [T2Space B]
    [SigmaCompactSpace B] {ι : Type u} {U : ι → Opens (TopCat.of B)} (hU : ∀ b, ∃ i, b ∈ U i)
    (c : Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U) :
    ∃ (V : ι → Opens (TopCat.of B)) (hVU : ∀ i, V i ≤ U i) (η : SmoothForm J B ℝ 2)
      (α : ι → SmoothForm J B ℝ 1) (hα : ∀ i, ∀ y ∈ V i, (mextDerivₗ J 1 (α i)).val y = η.val y),
      (∀ b, ∃ i, b ∈ V i) ∧ η.IsClosed ∧
        Topology.CechOne.toHomology (closedFormModPresheaf J fun _ ↦ ⊥) V
            (primitiveCocycle (fun _ ↦ ⊥) hα) =
          HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap
            (closedFormModPresheaf J fun _ ↦ ⊥)
            (⟨id, fun i ↦ homOfLE (hVU i)⟩ :
              Limits.FormalCoproduct.mk _ V ⟶ Limits.FormalCoproduct.mk _ U)) 1
            (Topology.CechOne.toHomology (closedFormModPresheaf J fun _ ↦ ⊥) U c) := by
  obtain ⟨V, hVU, η, α, hα, hV, hη, hc⟩ := exists_primitiveCochain_eq_cochainsMap₁ hU c
  refine ⟨V, hVU, η, α, hα, hV, hη, ?_⟩
  rw [← Topology.CechOne.toHomology_cocyclesMap₁]
  exact congrArg _ (Subtype.ext (by
    rw [coe_primitiveCocycle, Topology.CechOne.cocyclesMap₁_apply_coe]
    exact hc))

end TauCeti
