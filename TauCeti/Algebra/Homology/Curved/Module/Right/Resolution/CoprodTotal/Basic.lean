/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
public import TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.Right

/-!
# Coproduct totalizations of right resolutions of curved right modules

Given a right resolution `r` of a curved differential graded right module `M` — a chain of short
exact sequences `0 ⟶ K_n ⟶ I_n ⟶ K_{n+1} ⟶ 0` with `M ≅ K_0` — its **coproduct totalization**
`Tot^∐(r)` is carried by the degreewise direct sum `⨁ₙ I_n[-n]` with total differential

`(D y)_0 = d_{I_0}(y_0),`
`(D y)_{n+1} = (-1)^{n+1} d_{I_{n+1}}(y_{n+1}) + ι_{n+1}(π_n(y_n)),`

equipped with the closed augmentation `M ⟶ Tot^∐(r)` given by `cosyzygyZeroIso.hom ≫ ι_0` into
the `0`-th summand.

Coacyclicity of the mapping cone of `M ⟶ Tot^∐(r)` is proved in
`TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.CoprodTotal.Coacyclic`.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.RightResolution.coprodTotal`: the coproduct totalization
  `Tot^∐(r)` of a right resolution `r`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.coprodTotalIncl`: the `n`-th summand
  inclusion `I_n →ₗ[Aᵐᵒᵖ] Tot^∐(r)`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.coprodTotalProj`: the `n`-th coordinate
  projection `Tot^∐(r) →ₗ[Aᵐᵒᵖ] I_n`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.coprodTotalToGradedIso`: the graded isomorphism
  identifying `toGradedModuleCat r.coprodTotal` with `GradedModuleCat.directSumObj` of the shifted
  terms `I_n[-n]`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.coprodTotalToCoprodIso`: the categorical
  coproduct isomorphism `toGradedModuleCat r.coprodTotal ≅ ∐ (fun n ↦ toGradedModuleCat (I_n[-n]))`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.coprodTotalAug`: the closed augmentation morphism
  `M ⟶ Tot^∐(r)`.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Section 3.6.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.6 and Theorem 7.9(a).
* The Tau Ceti contributors, `TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.ProdTotal`,
  for the dual product-totalization construction.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DirectSum MulOpposite

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment EnrichedFunctor.ofDGMap
  dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w}

local instance : SetLike.GradedMonoid (InternalGrading.ofDecomposition 𝒜).piece := by
  rw [InternalGrading.ofDecomposition_piece]
  infer_instance

/-- Every element of a `ULift ℕ`-indexed direct sum has vanishing coordinates from some index
onward. -/
theorem exists_directSum_apply_eq_zero_of_le {β : ULift.{u} ℕ → Type*}
    [∀ i, AddCommMonoid (β i)] (x : DirectSum (ULift.{u} ℕ) β) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x ⟨n⟩ = 0 := by
  classical
  refine ⟨x.support.sup ULift.down + 1, fun n hn ↦ ?_⟩
  by_contra hne
  have hmem : (⟨n⟩ : ULift.{u} ℕ) ∈ x.support := DFinsupp.mem_support_iff.2 hne
  have hle : n ≤ x.support.sup ULift.down := Finset.le_sup (f := ULift.down) hmem
  omega

namespace RightResolution

variable {M : CurvedDGRightModuleCat.{u, u, u} h} (r : RightResolution M)

/-! ### Coproduct totalization and augmentation -/

private theorem closedHom_mem_sub_nat_succ {X Y : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) X ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Y)
    {p : ℤ} {k : ℕ} {x : X} (hx : x ∈ X.grading (p + -(k : ℤ))) :
    closedHom f x ∈ Y.grading (p + 1 + -((k + 1 : ℕ) : ℤ)) := by
  have heq : p + -(k : ℤ) = p + 1 + -((k + 1 : ℕ) : ℤ) := by push_cast; omega
  exact heq ▸ closedHom_mem f hx

/-- The horizontal component `(H y)_{n+1} = δ_n(y_n)` of the total differential on the degreewise
direct sum `⨁ₙ I_n[-n]`. -/
private noncomputable def coprodTotalHorizontalDiff :
    (directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))) →ₗ[Aᵐᵒᵖ]
      (directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))) :=
  DirectSum.toModule Aᵐᵒᵖ (ULift.{u} ℕ) _ fun n ↦
    (DirectSum.lof Aᵐᵒᵖ (ULift.{u} ℕ)
      (fun k ↦ ((r.term k.down).shift (-(k.down : ℤ))).carrier) ⟨n.down + 1⟩).comp
      (closedHom (r.diff n.down) :
        (r.term n.down).carrier →ₗ[Aᵐᵒᵖ] (r.term (n.down + 1)).carrier)

private theorem coprodTotalHorizontalDiff_of (n : ℕ) (x : r.term n) :
    r.coprodTotalHorizontalDiff
        (DirectSum.of (fun k : ULift.{u} ℕ ↦ ((r.term k.down).shift (-(k.down : ℤ))).carrier)
          ⟨n⟩ x) =
      DirectSum.of (fun k : ULift.{u} ℕ ↦ ((r.term k.down).shift (-(k.down : ℤ))).carrier)
        ⟨n + 1⟩ (closedHom (r.diff n) x) := by
  dsimp only [coprodTotalHorizontalDiff]
  rw [← DirectSum.lof_eq_of Aᵐᵒᵖ, DirectSum.toModule_lof, LinearMap.comp_apply,
    DirectSum.lof_eq_of Aᵐᵒᵖ]

private theorem coprodTotalHorizontalDiff_isHomogeneous :
    LinearMap.IsHomogeneous (r.coprodTotalHorizontalDiff.restrictScalars R)
      (directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))).grading
      (directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))).grading 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro p y hy
  rw [directSum_grading] at hy ⊢
  refine InternalGrading.toModule_mem_of_mem_directSumPiece
    (fun n ↦ InternalGrading.ofDecomposition ((r.term n.down).shift (-(n.down : ℤ))).grading)
    _ _ (fun n x hx ↦ ?_) hy
  rw [InternalGrading.ofDecomposition_piece, shift_grading] at hx
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of Aᵐᵒᵖ]
  exact InternalGrading.lof_mem_directSumPiece
    (fun k : ULift.{u} ℕ ↦
      InternalGrading.ofDecomposition ((r.term k.down).shift (-(k.down : ℤ))).grading)
    (p + 1) ⟨n.down + 1⟩
    ⟨closedHom (r.diff n.down) x, by
      rw [InternalGrading.ofDecomposition_piece, shift_grading]
      exact closedHom_mem_sub_nat_succ (r.diff n.down) hx⟩

private theorem coprodTotal_sq_eq_of (n : ℕ) (x : r.term n) :
    let B := directSum fun k : ULift.{u} ℕ ↦ (r.term k.down).shift (-(k.down : ℤ))
    (B.differential + r.coprodTotalHorizontalDiff.restrictScalars R)
      ((B.differential + r.coprodTotalHorizontalDiff.restrictScalars R)
        (DirectSum.of (fun k : ULift.{u} ℕ ↦ ((r.term k.down).shift (-(k.down : ℤ))).carrier)
          ⟨n⟩ x)) =
      op w •
        DirectSum.of (fun k : ULift.{u} ℕ ↦ ((r.term k.down).shift (-(k.down : ℤ))).carrier)
          ⟨n⟩ x := by
  intro B
  let mkOf (k : ℕ) (z : r.term k) : B :=
    DirectSum.of (fun j : ULift.{u} ℕ ↦ ((r.term j.down).shift (-(j.down : ℤ))).carrier) ⟨k⟩ z
  -- Expand `B.differential` on summands `n` and `n + 1`; the cross-terms cancel and `δ ∘ δ = 0`.
  have hsq := B.isCurvedDGRightModule.sq_eq (mkOf n x)
  have hbd : B.differential (mkOf n x) =
      mkOf n ((-(n : ℤ)).negOnePow • (r.term n).differential x) := by
    simpa only [B, mkOf, shift_differential_apply] using directSum_differential_of
      (fun k : ULift.{u} ℕ ↦ (r.term k.down).shift (-(k.down : ℤ))) ⟨n⟩ x
  have hbd1 : B.differential (mkOf (n + 1) (closedHom (r.diff n) x)) =
      mkOf (n + 1) ((-((n + 1 : ℕ) : ℤ)).negOnePow •
        (r.term (n + 1)).differential (closedHom (r.diff n) x)) := by
    simpa only [B, mkOf, shift_differential_apply] using directSum_differential_of
      (fun k : ULift.{u} ℕ ↦ (r.term k.down).shift (-(k.down : ℤ))) ⟨n + 1⟩
      (closedHom (r.diff n) x)
  have hcancel :
      (-(n + 1 : ℕ) : ℤ).negOnePow • (r.term (n + 1)).differential (closedHom (r.diff n) x) +
        closedHom (r.diff n) ((-(n : ℤ)).negOnePow • (r.term n).differential x) = 0 := by
    simp only [Units.smul_def, Nat.cast_add, Nat.cast_one, neg_add_rev, Int.negOnePow_add,
      Int.negOnePow_neg, Int.negOnePow_one, neg_one_mul, Units.val_neg,
      neg_zsmul, map_zsmul, differential_closedHom, neg_add_cancel]
  have hcancel_of :
      mkOf (n + 1) ((-(n + 1 : ℕ) : ℤ).negOnePow •
          (r.term (n + 1)).differential (closedHom (r.diff n) x)) +
        mkOf (n + 1) (closedHom (r.diff n) ((-(n : ℤ)).negOnePow • (r.term n).differential x)) =
        0 := by
    dsimp only [mkOf]
    rw [← map_add, hcancel, map_zero]
  have hdd :
      (mkOf (n + 1 + 1) (closedHom (r.diff (n + 1)) (closedHom (r.diff n) x)) :
        DirectSum (ULift.{u} ℕ) fun k ↦ ((r.term k.down).shift (-(k.down : ℤ))).carrier) = 0 := by
    dsimp only [mkOf]
    rw [r.closedHom_diff_diff_apply, map_zero]
  dsimp only [mkOf] at hsq hbd hbd1 hcancel_of hdd ⊢
  simp only [LinearMap.add_apply, LinearMap.restrictScalars_apply, map_add, hsq,
    r.coprodTotalHorizontalDiff_of]
  rw [hbd, r.coprodTotalHorizontalDiff_of, hbd1, hdd, add_zero, add_assoc]
  conv_lhs =>
    rhs
    rw [add_comm, hcancel_of]
  exact add_zero _

private theorem coprodTotal_sq_eq
    (y : directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))) :
    let B := directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))
    (B.differential + r.coprodTotalHorizontalDiff.restrictScalars R)
      ((B.differential + r.coprodTotalHorizontalDiff.restrictScalars R) y) = op w • y := by
  intro B
  induction y using DirectSum.induction_on with
  | zero => simp
  | @of n x => exact r.coprodTotal_sq_eq_of n.down x
  | @add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]

/-- The **coproduct totalization** `Tot^∐(r)` of a right resolution `r`: carried by the degreewise
direct sum `⨁ₙ I_n[-n]` with differential
`(D y)_0 = d_{I_0}(y_0)`, `(D y)_{n+1} = (-1)^{n+1} d_{I_{n+1}}(y_{n+1}) + δ_n(y_n)`. -/
noncomputable def coprodTotal : CurvedDGRightModuleCat.{u, u, u} h := by
  let B := directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))
  letI : DirectSum.Decomposition B.grading := B.decomposition
  letI : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece B.grading :=
    B.gradedSMul
  refine
    { carrier := B
      grading := B.grading
      differential := B.differential + r.coprodTotalHorizontalDiff.restrictScalars R
      isCurvedDGRightModule := ⟨?_, ?_, ?_⟩ }
  · rw [LinearMap.isHomogeneous_def]
    intro p y hy
    rw [LinearMap.add_apply]
    exact (B.grading (p + 1)).add_mem
      (B.isCurvedDGRightModule.isHomogeneous.map_mem hy)
      (r.coprodTotalHorizontalDiff_isHomogeneous.map_mem hy)
  · intro p y hy a
    rw [LinearMap.add_apply, LinearMap.add_apply, B.isCurvedDGRightModule.leibniz hy a,
      LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      r.coprodTotalHorizontalDiff.map_smul, smul_add]
    abel
  · exact r.coprodTotal_sq_eq

private noncomputable def coprodTotalEquiv :
    r.coprodTotal ≃ₗ[Aᵐᵒᵖ]
      DirectSum (ULift.{u} ℕ) fun n ↦ ((r.term n.down).shift (-(n.down : ℤ))).carrier :=
  LinearEquiv.refl Aᵐᵒᵖ _

private theorem coprodTotalEquiv_mem_iff (p : ℤ) (y : r.coprodTotal) :
    y ∈ r.coprodTotal.grading p ↔
      (r.coprodTotalEquiv y :
        directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))) ∈
      (directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))).grading p :=
  Iff.rfl

private theorem coprodTotalEquiv_differential (y : r.coprodTotal) :
    r.coprodTotalEquiv (r.coprodTotal.differential y) =
      (directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))).differential
          (r.coprodTotalEquiv y) +
        r.coprodTotalHorizontalDiff (r.coprodTotalEquiv y) :=
  rfl

/-- The `n`-th summand inclusion `I_n →ₗ[Aᵐᵒᵖ] Tot^∐(r)` into the coproduct totalization. -/
noncomputable def coprodTotalIncl (n : ℕ) : r.term n →ₗ[Aᵐᵒᵖ] r.coprodTotal :=
  r.coprodTotalEquiv.symm.toLinearMap.comp
    (DirectSum.lof Aᵐᵒᵖ (ULift.{u} ℕ)
      (fun k ↦ ((r.term k.down).shift (-(k.down : ℤ))).carrier) ⟨n⟩)

/-- The `n`-th coordinate projection `Tot^∐(r) →ₗ[Aᵐᵒᵖ] I_n` out of the coproduct
totalization. -/
noncomputable def coprodTotalProj (n : ℕ) : r.coprodTotal →ₗ[Aᵐᵒᵖ] r.term n :=
  (DirectSum.component Aᵐᵒᵖ (ULift.{u} ℕ)
    (fun k ↦ ((r.term k.down).shift (-(k.down : ℤ))).carrier) ⟨n⟩).comp
    r.coprodTotalEquiv.toLinearMap

private theorem coprodTotalProj_eq_apply (n : ℕ) (y : r.coprodTotal) :
    r.coprodTotalProj n y = (r.coprodTotalEquiv y) ⟨n⟩ := rfl

@[simp]
theorem coprodTotalProj_coprodTotalIncl_same (n : ℕ) (x : r.term n) :
    r.coprodTotalProj n (r.coprodTotalIncl n x) = x := by
  dsimp only [coprodTotalProj, coprodTotalIncl]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    r.coprodTotalEquiv.apply_symm_apply, DirectSum.component.lof_self]

@[simp]
theorem coprodTotalProj_coprodTotalIncl_ne {n m : ℕ} (hnm : n ≠ m) (x : r.term m) :
    r.coprodTotalProj n (r.coprodTotalIncl m x) = 0 := by
  dsimp only [coprodTotalProj, coprodTotalIncl]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    r.coprodTotalEquiv.apply_symm_apply, DirectSum.component.of,
    dite_eq_right fun h ↦ hnm (congrArg ULift.down h.symm)]

/-- Elements of `r.coprodTotal` are determined by their coordinate projections. -/
theorem coprodTotal_ext {x y : r.coprodTotal}
    (hxy : ∀ n : ℕ, r.coprodTotalProj n x = r.coprodTotalProj n y) : x = y := by
  apply r.coprodTotalEquiv.injective
  exact DirectSum.ext fun ⟨n⟩ ↦ hxy n

/-- Every element of `r.coprodTotal` has vanishing coordinates from some index onward. -/
theorem exists_coprodTotalProj_eq_zero_of_le (y : r.coprodTotal) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → r.coprodTotalProj n y = 0 := by
  obtain ⟨N, hN⟩ := exists_directSum_apply_eq_zero_of_le (r.coprodTotalEquiv y)
  exact ⟨N, fun n hn ↦ (r.coprodTotalProj_eq_apply n y).trans (hN n hn)⟩

/-- Homogeneity in `r.coprodTotal` is checked componentwise in each shifted term `(r.term n)[-n]`.
-/
@[simp]
theorem mem_coprodTotal_grading_iff (p : ℤ) (y : r.coprodTotal) :
    y ∈ r.coprodTotal.grading p ↔
      ∀ n : ℕ, r.coprodTotalProj n y ∈ (r.term n).grading (p + -(n : ℤ)) := by
  rw [coprodTotalEquiv_mem_iff, mem_directSum_grading_iff]
  exact ⟨fun hy n ↦ by simpa only [shift_grading, coprodTotalProj_eq_apply] using hy ⟨n⟩,
    fun hy ⟨n⟩ ↦ by simpa only [shift_grading, coprodTotalProj_eq_apply] using hy n⟩

/-- Homogeneity of a summand inclusion `coprodTotalIncl n x`. -/
theorem coprodTotalIncl_mem {p : ℤ} {n : ℕ} {x : r.term n}
    (hx : x ∈ (r.term n).grading (p + -(n : ℤ))) :
    r.coprodTotalIncl n x ∈ r.coprodTotal.grading p := by
  rw [r.mem_coprodTotal_grading_iff]
  intro k
  by_cases hkn : k = n
  · subst hkn; simpa only [coprodTotalProj_coprodTotalIncl_same] using hx
  · simp only [r.coprodTotalProj_coprodTotalIncl_ne hkn, Submodule.zero_mem]

/-- Differential of a summand element in `r.coprodTotal`. -/
@[simp]
theorem coprodTotal_differential_coprodTotalIncl (n : ℕ) (x : r.term n) :
    r.coprodTotal.differential (r.coprodTotalIncl n x) =
      r.coprodTotalIncl n ((-(n : ℤ)).negOnePow • (r.term n).differential x) +
        r.coprodTotalIncl (n + 1) (closedHom (r.diff n) x) := by
  have hbd :
      (directSum fun k : ULift.{u} ℕ ↦ (r.term k.down).shift (-(k.down : ℤ))).differential
          (r.coprodTotalEquiv (r.coprodTotalIncl n x)) =
        r.coprodTotalEquiv
          (r.coprodTotalIncl n ((-(n : ℤ)).negOnePow • (r.term n).differential x)) := by
    dsimp only [coprodTotalIncl]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      DirectSum.lof_eq_of Aᵐᵒᵖ, directSum_differential_of, shift_differential_apply]
  have hhd :
      r.coprodTotalHorizontalDiff (r.coprodTotalEquiv (r.coprodTotalIncl n x)) =
        r.coprodTotalEquiv (r.coprodTotalIncl (n + 1) (closedHom (r.diff n) x)) := by
    dsimp only [coprodTotalIncl]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      DirectSum.lof_eq_of Aᵐᵒᵖ, r.coprodTotalHorizontalDiff_of]
  apply r.coprodTotalEquiv.injective
  rw [coprodTotalEquiv_differential, hbd, hhd, map_add]

private noncomputable def coprodTotalToDirectSumGradedIso :
    toGradedModuleCat r.coprodTotal ≅
      GradedModuleCat.directSumObj fun n : ULift.{u} ℕ ↦
        toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ))) :=
  GradedModuleCat.isoMk r.coprodTotalEquiv fun p y ↦ by
    rw [toGradedModuleCat_piece, r.coprodTotalEquiv_mem_iff, mem_directSum_grading_iff,
      GradedModuleCat.mem_coproductCofan_pt_piece_iff]
    simp only [toGradedModuleCat_piece, shift_grading]

/-- Forgetting the differential of `r.coprodTotal` recovers the degreewise graded direct sum
`⨁ₙ toGradedModuleCat ((r.term n)[-n])`. -/
noncomputable def coprodTotalToGradedIso :
    toGradedModuleCat r.coprodTotal ≅
      GradedModuleCat.directSumObj fun n : ULift.{u} ℕ ↦
        toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ))) :=
  r.coprodTotalToDirectSumGradedIso

/-- The underlying graded right module of `r.coprodTotal` is isomorphic to the categorical
coproduct `∐ (fun n : ULift ℕ ↦ toGradedModuleCat ((r.term n.down)[-n.down]))`. -/
noncomputable def coprodTotalToCoprodIso :
    toGradedModuleCat r.coprodTotal ≅
      ∐ fun n : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ))) :=
  r.coprodTotalToGradedIso ≪≫
    (colimit.isoColimitCocone
      ⟨GradedModuleCat.coproductCofan _,
        GradedModuleCat.coproductCofanIsColimit _⟩).symm

/-- The closed augmentation `r.cosyzygy 0 ⟶ r.coprodTotal`, sending `x` into the `0`-th summand
as `ι_0 x`. -/
noncomputable def coprodTotalAugZero :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.cosyzygy 0) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.coprodTotal :=
  closedHomOf ((r.coprodTotalIncl 0).comp (closedHom (r.ι 0)))
    (fun p x hx ↦ r.coprodTotalIncl_mem (by
      simpa only [Nat.cast_zero, neg_zero, add_zero] using closedHom_mem (r.ι 0) hx))
    (fun x ↦ by
      simp only [LinearMap.comp_apply, r.coprodTotal_differential_coprodTotalIncl,
        Nat.cast_zero, neg_zero, Int.negOnePow_zero, one_smul, r.closedHom_diff_ι_apply,
        map_zero, add_zero, differential_closedHom])

/-- On elements, `coprodTotalAugZero` embeds `x : r.cosyzygy 0` into the `0`-th summand via
`ι_0`. -/
@[simp]
theorem closedHom_coprodTotalAugZero_apply (x : r.cosyzygy 0) :
    closedHom r.coprodTotalAugZero x = r.coprodTotalIncl 0 (closedHom (r.ι 0) x) := by
  dsimp only [coprodTotalAugZero]
  rw [closedHom_closedHomOf, LinearMap.comp_apply]

/-- The closed augmentation `M ⟶ r.coprodTotal` of a right resolution. -/
noncomputable def coprodTotalAug :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.coprodTotal :=
  r.cosyzygyZeroIso.hom ≫ r.coprodTotalAugZero

/-- The augmentation `coprodTotalAug` factors as `cosyzygyZeroIso.hom ≫ coprodTotalAugZero`. -/
theorem coprodTotalAug_eq :
    r.coprodTotalAug = r.cosyzygyZeroIso.hom ≫ r.coprodTotalAugZero :=
  (rfl)

/-- On elements, `coprodTotalAug` maps `x` into the `0`-th summand via `cosyzygyZeroIso.hom` and
`ι_0`. -/
@[simp]
theorem closedHom_coprodTotalAug_apply (x : M) :
    closedHom r.coprodTotalAug x =
      r.coprodTotalIncl 0 (closedHom (r.ι 0) (closedHom r.cosyzygyZeroIso.hom x)) := by
  simp only [coprodTotalAug, closedHom_comp, LinearMap.comp_apply,
    r.closedHom_coprodTotalAugZero_apply]

/-- The closed augmentation `M ⟶ r.coprodTotal` is injective on elements. -/
theorem closedHom_coprodTotalAug_injective : Function.Injective (closedHom r.coprodTotalAug) := by
  intro x y hxy
  have h0 := congrArg (r.coprodTotalProj 0) hxy
  simp only [r.closedHom_coprodTotalAug_apply, coprodTotalProj_coprodTotalIncl_same] at h0
  have h1 := congrArg (closedHom r.cosyzygyZeroIso.inv) (r.closedHom_ι_injective 0 h0)
  simpa only [← LinearMap.comp_apply, ← closedHom_comp, Iso.hom_inv_id, closedHom_id,
    LinearMap.id_apply] using h1

/-- The closed augmentation `M ⟶ r.coprodTotal` of a right resolution is a monomorphism. -/
instance mono_coprodTotalAug : Mono r.coprodTotalAug :=
  (forgetDifferential (h := h)).mono_of_mono_map
    ((GradedModuleCat.mono_iff_injective _).2 r.closedHom_coprodTotalAug_injective)

end RightResolution

end TauCeti.CurvedDGRightModuleCat
