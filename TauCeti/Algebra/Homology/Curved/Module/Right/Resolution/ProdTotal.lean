/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.Basic

import TauCeti.Algebra.Homology.Curved.Module.Right.Sequential

/-!
# Product totalizations of left resolutions of curved right modules

Given a left resolution `r` of a curved differential graded right module `M` — a chain of short
exact sequences `0 ⟶ K_{n+1} ⟶ P_n ⟶ K_n ⟶ 0` with `K_0 ≅ M` — its **product totalization**
`Tot^Π(r)` is carried by the degreewise graded product `∏ₙ P_n[n]` with total differential

`(D y)_n = (-1)^n d_{P_n}(y_n) + ι_n(π_{n+1}(y_{n+1}))`,

equipped with the closed augmentation `Tot^Π(r) ⟶ M` given by `π_0` on the `0`-th coordinate
composed with `K_0 ≅ M`.

The main theorem is that the mapping cone of `Tot^Π(r) ⟶ M` is contraacyclic. Following
Positselski's Milnor-tower argument, we build inductively a sequence of partial totalizations
`G_k` with closed maps `β_k : K_k[k] ⟶ G_k` and finite truncations `F_k = cone(β_k)` linked by
degreewise-surjective transitions `t_k : F_{k+1} ⟶ F_k`. Each transition has contractible kernel
`cone(𝟙 (K_{k+1}[k+1]))`, so every `F_k` is contraacyclic by induction on `k`. So the limit
`cone(aug)` of the tower is contraacyclic, by the Milnor sequence argument of
`TauCeti.CurvedDGRightModuleCat.prop_of_sequentialLimit`.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.LeftResolution.prodTotal`: the product totalization `Tot^Π(r)`
  of a left resolution `r`.
* `TauCeti.CurvedDGRightModuleCat.LeftResolution.prodTotalProj`: the `n`-th coordinate
  projection `Tot^Π(r) →ₗ[Aᵐᵒᵖ] P_n`.
* `TauCeti.CurvedDGRightModuleCat.LeftResolution.prodTotalToGradedIso`: the graded isomorphism
  identifying `toGradedModuleCat r.prodTotal` with the degreewise graded product `∏ₙ P_n[n]`.
* `TauCeti.CurvedDGRightModuleCat.LeftResolution.prodTotalGradedProj`: the `n`-th graded
  coordinate projection `toGradedModuleCat r.prodTotal ⟶ toGradedModuleCat ((r.term n)[n])`.
* `TauCeti.CurvedDGRightModuleCat.LeftResolution.prodTotalGradedLift`: the universal lift of a
  family of graded maps into the shifted resolution terms `P_n[n]` to
  `toGradedModuleCat r.prodTotal`.
* `TauCeti.CurvedDGRightModuleCat.LeftResolution.prodTotalToPiIso`: the categorical product
  isomorphism `toGradedModuleCat r.prodTotal ≅ ∏ᶜ (fun n ↦ toGradedModuleCat ((r.term n)[n]))`.
* `TauCeti.CurvedDGRightModuleCat.LeftResolution.prodTotalAug`: the closed augmentation morphism
  `Tot^Π(r) ⟶ M`.

## Main results

* `TauCeti.CurvedDGRightModuleCat.LeftResolution.contraacyclic_cone_prodTotalAug`: the mapping
  cone of the augmentation `Tot^Π(r) ⟶ M` of any left resolution is contraacyclic.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Section 3.6.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.9, Theorem 7.9(b).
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

namespace LeftResolution

variable {M : CurvedDGRightModuleCat.{u, u, u} h} (r : LeftResolution M)

/-! ### Product totalization and augmentation -/

private theorem closedHom_mem_add_nat_succ {X Y : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) X ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Y)
    {p : ℤ} {k : ℕ} {x : X} (hx : x ∈ X.grading (p + ((k + 1 : ℕ) : ℤ))) :
    closedHom f x ∈ Y.grading (p + 1 + (k : ℤ)) := by
  have heq : p + ((k + 1 : ℕ) : ℤ) = p + 1 + (k : ℤ) := by push_cast; omega
  exact heq ▸ closedHom_mem f hx

/-- The horizontal component `(H y)_n = δ_n(y_{n+1})` of the total differential on the degreewise
graded product `∏ₙ P_n[n]`. -/
private noncomputable def prodTotalHorizontalDiff :
    product (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)) →ₗ[R]
      product (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)) :=
  InternalGrading.productLiftLinear
    (fun n : ULift.{u} ℕ ↦ (toGradedModuleCat ((r.term n.down).shift (n.down : ℤ))).grading)
    (GradedModuleCat.product fun n : ULift.{u} ℕ ↦
      toGradedModuleCat ((r.term n.down).shift (n.down : ℤ))).grading 1
    (fun n ↦
      ((closedHom (r.diff n.down)).restrictScalars R).comp
        (InternalGrading.productEval _ (ULift.up (n.down + 1))))
    (fun n ↦ by
      rw [LinearMap.isHomogeneous_def]
      intro p y hy
      have hy1 : y.val (ULift.up (n.down + 1)) ∈
          (r.term (n.down + 1)).grading (p + ((n.down + 1 : ℕ) : ℤ)) := by
        simpa only [toGradedModuleCat_piece, shift_grading] using
          (GradedModuleCat.mem_product_piece_iff _ p y).mp hy (ULift.up (n.down + 1))
      simp only [toGradedModuleCat_piece, shift_grading, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply]
      rw [InternalGrading.productEval_apply]
      exact closedHom_mem_add_nat_succ (r.diff n.down) hy1)

private theorem prodTotalHorizontalDiff_apply
    (y : product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)) (n : ℕ) :
    (r.prodTotalHorizontalDiff y).val ⟨n⟩ =
      closedHom (r.diff n) (y.val ⟨n + 1⟩) := by
  dsimp only [prodTotalHorizontalDiff]
  rw [InternalGrading.productLiftLinear_apply, LinearMap.comp_apply,
    InternalGrading.productEval_apply, LinearMap.restrictScalars_apply]

private theorem prodTotalHorizontalDiff_isHomogeneous :
    LinearMap.IsHomogeneous r.prodTotalHorizontalDiff
      (product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)).grading
      (product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)).grading 1 := by
  dsimp only [prodTotalHorizontalDiff]
  exact InternalGrading.productLiftLinear_isHomogeneous _ _ 1 _ _

private theorem prodTotalHorizontalDiff_smul (a : A)
    (y : product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)) :
    r.prodTotalHorizontalDiff (op a • y) = op a • r.prodTotalHorizontalDiff y := by
  apply Subtype.ext; funext ⟨n⟩
  rw [Submodule.coe_smul, Pi.smul_apply, prodTotalHorizontalDiff_apply,
    prodTotalHorizontalDiff_apply]
  exact map_smul (closedHom (r.diff n)) (op a) (y.val ⟨n + 1⟩)

private theorem prodTotal_sq_eq
    (y : product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)) :
    let B := product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)
    (B.differential + r.prodTotalHorizontalDiff)
      ((B.differential + r.prodTotalHorizontalDiff) y) = op w • y := by
  intro B
  apply Subtype.ext; funext ⟨n⟩
  have hsq := congrArg (fun z ↦ z.val ⟨n⟩) (B.isCurvedDGRightModule.sq_eq y)
  have hcancel :
      closedHom (r.diff n)
          (((n + 1 : ℕ) : ℤ).negOnePow • (r.term (n + 1)).differential (y.val ⟨n + 1⟩)) +
        (n : ℤ).negOnePow •
          (r.term n).differential (closedHom (r.diff n) (y.val ⟨n + 1⟩)) = 0 := by
    simp only [Units.smul_def, Nat.cast_add, Nat.cast_one, Int.negOnePow_add,
      Int.negOnePow_one, mul_neg_one, Units.val_neg, neg_zsmul, map_neg, map_zsmul,
      differential_closedHom, neg_add_cancel]
  have hcoe (u v : B) : (u + v).val ⟨n⟩ = u.val ⟨n⟩ + v.val ⟨n⟩ := rfl
  simp only [LinearMap.add_apply, map_add, hcoe]
  simp only [hsq, B, product_differential_apply, shift_differential_apply,
    prodTotalHorizontalDiff_apply, r.closedHom_diff_diff_apply, add_zero, add_assoc, hcancel]

/-- The **product totalization** `Tot^Π(r)` of a left resolution `r`: carried by the degreewise
graded product `∏ₙ P_n[n]` with differential `(D y)_n = (-1)^n d_{P_n}(y_n) + δ_n(y_{n+1})`. -/
noncomputable def prodTotal : CurvedDGRightModuleCat.{u, u, u} h := by
  let B := product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)
  letI : DirectSum.Decomposition B.grading := B.decomposition
  letI : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece B.grading :=
    B.gradedSMul
  refine
    { carrier := B
      grading := B.grading
      differential := B.differential + r.prodTotalHorizontalDiff
      isCurvedDGRightModule := ⟨?_, ?_, ?_⟩ }
  · rw [LinearMap.isHomogeneous_def]
    intro p y hy
    rw [LinearMap.add_apply]
    exact (B.grading (p + 1)).add_mem
      (B.isCurvedDGRightModule.isHomogeneous.map_mem hy)
      (r.prodTotalHorizontalDiff_isHomogeneous.map_mem hy)
  · intro p y hy a
    rw [LinearMap.add_apply, LinearMap.add_apply, B.isCurvedDGRightModule.leibniz hy a,
      r.prodTotalHorizontalDiff_smul a y, smul_add]
    abel
  · exact r.prodTotal_sq_eq

private noncomputable def prodTotalEquiv :
    r.prodTotal ≃ₗ[Aᵐᵒᵖ] product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ) :=
  LinearEquiv.refl Aᵐᵒᵖ _

private theorem prodTotalEquiv_mem_iff (p : ℤ) (y : r.prodTotal) :
    y ∈ r.prodTotal.grading p ↔ r.prodTotalEquiv y ∈
      (product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)).grading p := Iff.rfl

private theorem prodTotalEquiv_differential (y : r.prodTotal) :
    r.prodTotalEquiv (r.prodTotal.differential y) =
      (product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)).differential
          (r.prodTotalEquiv y) +
        r.prodTotalHorizontalDiff (r.prodTotalEquiv y) :=
  rfl

/-- The `n`-th coordinate projection `Tot^Π(r) →ₗ[Aᵐᵒᵖ] P_n` out of the product totalization. -/
noncomputable def prodTotalProj (n : ℕ) : r.prodTotal →ₗ[Aᵐᵒᵖ] r.term n :=
  (GradedModuleCat.productπ
    (fun k : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term k.down).shift (k.down : ℤ))) ⟨n⟩).hom.comp
    r.prodTotalEquiv.toLinearMap

private theorem prodTotalProj_eq_val (n : ℕ) (y : r.prodTotal) :
    r.prodTotalProj n y = (r.prodTotalEquiv y).val ⟨n⟩ := by
  dsimp only [prodTotalProj]; rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact GradedModuleCat.productπ_apply
    (fun k : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term k.down).shift (k.down : ℤ)))
    ⟨n⟩ (r.prodTotalEquiv y)

/-- Elements of `r.prodTotal` are determined by their coordinate projections. -/
theorem prodTotal_ext {x y : r.prodTotal}
    (hxy : ∀ n : ℕ, r.prodTotalProj n x = r.prodTotalProj n y) : x = y := by
  apply r.prodTotalEquiv.injective; apply Subtype.ext; funext ⟨n⟩
  simpa only [prodTotalProj_eq_val] using hxy n

/-- Homogeneity in `r.prodTotal` is checked componentwise in each shifted term `(r.term n)[n]`. -/
@[simp]
theorem mem_prodTotal_grading_iff (p : ℤ) (y : r.prodTotal) :
    y ∈ r.prodTotal.grading p ↔ ∀ n : ℕ, r.prodTotalProj n y ∈ (r.term n).grading (p + n) := by
  rw [prodTotalEquiv_mem_iff, mem_product_grading_iff]
  exact ⟨fun hy n ↦ by simpa only [shift_grading, prodTotalProj_eq_val] using hy ⟨n⟩,
    fun hy ⟨n⟩ ↦ by simpa only [shift_grading, prodTotalProj_eq_val] using hy n⟩

/-- The `n`-th component of the differential on `r.prodTotal`. -/
@[simp]
theorem prodTotal_differential_apply (y : r.prodTotal) (n : ℕ) :
    r.prodTotalProj n (r.prodTotal.differential y) =
      (n : ℤ).negOnePow • (r.term n).differential (r.prodTotalProj n y) +
        closedHom (r.diff n) (r.prodTotalProj (n + 1) y) := by
  rw [prodTotalProj_eq_val, prodTotalEquiv_differential, Submodule.coe_add, Pi.add_apply,
    product_differential_apply, shift_differential_apply, prodTotalHorizontalDiff_apply,
    prodTotalProj_eq_val, prodTotalProj_eq_val]

private noncomputable def prodTotalToProductGradedIso :
    toGradedModuleCat r.prodTotal ≅
      toGradedModuleCat (product fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)) :=
  GradedModuleCat.isoMk r.prodTotalEquiv fun p y ↦ by
    simpa only [toGradedModuleCat_piece] using r.prodTotalEquiv_mem_iff p y

/-- Forgetting the differential of `r.prodTotal` recovers the degreewise graded product
`∏ₙ toGradedModuleCat ((r.term n)[n])`. -/
noncomputable def prodTotalToGradedIso :
    toGradedModuleCat r.prodTotal ≅
      GradedModuleCat.product fun n : ULift.{u} ℕ ↦
        toGradedModuleCat ((r.term n.down).shift (n.down : ℤ)) :=
  r.prodTotalToProductGradedIso ≪≫
    forgetDifferentialProductIso fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (n.down : ℤ)

/-- On elements, each coordinate of `prodTotalToGradedIso.hom` is `prodTotalProj`. -/
@[simp]
theorem prodTotalToGradedIso_hom_apply_val (y : toGradedModuleCat r.prodTotal) (n : ULift.{u} ℕ) :
    (r.prodTotalToGradedIso.hom.hom y).val n = r.prodTotalProj n.down y := by
  simp [prodTotalToGradedIso, prodTotalToProductGradedIso, GradedModuleCat.isoMk_hom_hom,
    prodTotalProj_eq_val]

/-- On elements, `prodTotalToGradedIso.inv` has the given coordinate projections. -/
@[simp]
theorem prodTotalToGradedIso_inv_apply (n : ℕ)
    (y : GradedModuleCat.product fun k : ULift.{u} ℕ ↦
      toGradedModuleCat ((r.term k.down).shift (k.down : ℤ))) :
    r.prodTotalProj n (r.prodTotalToGradedIso.inv.hom y) = y.val ⟨n⟩ := by
  simp [prodTotalToGradedIso, prodTotalToProductGradedIso, GradedModuleCat.isoMk_inv_hom,
    prodTotalProj_eq_val]

/-- The `n`-th graded coordinate projection `toGradedModuleCat r.prodTotal ⟶ toGradedModuleCat
((r.term n)[n])`. -/
noncomputable def prodTotalGradedProj (n : ℕ) :
    toGradedModuleCat r.prodTotal ⟶ toGradedModuleCat ((r.term n).shift (n : ℤ)) :=
  r.prodTotalToGradedIso.hom ≫
    GradedModuleCat.productπ
      (fun k : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term k.down).shift (k.down : ℤ))) ⟨n⟩

/-- On elements, `prodTotalGradedProj n` is `prodTotalProj n`. -/
@[simp]
theorem prodTotalGradedProj_apply (n : ℕ) (y : toGradedModuleCat r.prodTotal) :
    (r.prodTotalGradedProj n).hom y = r.prodTotalProj n y := by
  rw [prodTotalGradedProj, GradedModuleCat.hom_comp, LinearMap.comp_apply,
    GradedModuleCat.productπ_apply, prodTotalToGradedIso_hom_apply_val]

/-- Lift a family of graded right-linear maps into the shifted resolution terms `(r.term n)[n]`
to a graded right-linear map into `toGradedModuleCat r.prodTotal`. -/
noncomputable def prodTotalGradedLift
    {N : GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece}
    (f : ∀ n : ℕ, N ⟶ toGradedModuleCat ((r.term n).shift (n : ℤ))) :
    N ⟶ toGradedModuleCat r.prodTotal :=
  GradedModuleCat.productLift
      (fun n : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term n.down).shift (n.down : ℤ)))
      (fun n ↦ f n.down) ≫
    r.prodTotalToGradedIso.inv

/-- On elements, the `n`-th coordinate of `prodTotalGradedLift f` is given by `f n`. -/
@[simp]
theorem prodTotalProj_prodTotalGradedLift_apply
    {N : GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece}
    (f : ∀ n : ℕ, N ⟶ toGradedModuleCat ((r.term n).shift (n : ℤ)))
    (n : ℕ) (x : N) :
    r.prodTotalProj n ((r.prodTotalGradedLift f).hom x) = (f n).hom x := by
  rw [prodTotalGradedLift, GradedModuleCat.hom_comp, LinearMap.comp_apply,
    prodTotalToGradedIso_inv_apply, GradedModuleCat.productLift_apply]

/-- Composing `prodTotalGradedLift f` with `prodTotalToGradedIso.hom` recovers
`GradedModuleCat.productLift`. -/
@[reassoc (attr := simp)]
theorem prodTotalGradedLift_comp_prodTotalToGradedIso_hom
    {N : GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece}
    (f : ∀ n : ℕ, N ⟶ toGradedModuleCat ((r.term n).shift (n : ℤ))) :
    r.prodTotalGradedLift f ≫ r.prodTotalToGradedIso.hom =
      GradedModuleCat.productLift
        (fun n : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term n.down).shift (n.down : ℤ)))
        (fun n ↦ f n.down) := by
  rw [prodTotalGradedLift, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Composing `prodTotalGradedLift f` with `prodTotalGradedProj n` recovers `f n`. -/
@[reassoc (attr := simp)]
theorem prodTotalGradedLift_comp_prodTotalGradedProj
    {N : GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece}
    (f : ∀ n : ℕ, N ⟶ toGradedModuleCat ((r.term n).shift (n : ℤ))) (n : ℕ) :
    r.prodTotalGradedLift f ≫ r.prodTotalGradedProj n = f n := by
  rw [prodTotalGradedProj, ← Category.assoc, prodTotalGradedLift_comp_prodTotalToGradedIso_hom,
    GradedModuleCat.productLift_π]

/-- Graded morphisms into `toGradedModuleCat r.prodTotal` are determined by their compositions
with `prodTotalGradedProj`. -/
theorem prodTotalGraded_hom_ext
    {N : GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece}
    {f g : N ⟶ toGradedModuleCat r.prodTotal}
    (hfg : ∀ n : ℕ, f ≫ r.prodTotalGradedProj n = g ≫ r.prodTotalGradedProj n) : f = g := by
  rw [← cancel_mono r.prodTotalToGradedIso.hom]; apply GradedModuleCat.product_hom_ext
  intro ⟨n⟩; simpa only [prodTotalGradedProj, Category.assoc] using hfg n

/-- The underlying graded right module of `r.prodTotal` is isomorphic to the categorical product
`∏ᶜ (fun n : ULift ℕ ↦ toGradedModuleCat ((r.term n.down)[n.down]))`. -/
noncomputable def prodTotalToPiIso :
    toGradedModuleCat r.prodTotal ≅
      ∏ᶜ fun n : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term n.down).shift (n.down : ℤ)) :=
  r.prodTotalToGradedIso ≪≫
    (limit.isoLimitCone
      ⟨GradedModuleCat.degreewiseProductFan _,
        GradedModuleCat.degreewiseProductFanIsLimit _⟩).symm

/-- Composing `prodTotalToPiIso.hom` with the `n`-th categorical product projection gives the
`n`-th degreewise product projection composed with `prodTotalToGradedIso.hom`. -/
@[reassoc (attr := simp)]
theorem prodTotalToPiIso_hom_comp_π (n : ULift.{u} ℕ) :
    r.prodTotalToPiIso.hom ≫
        Pi.π (fun k : ULift.{u} ℕ ↦
          toGradedModuleCat ((r.term k.down).shift (k.down : ℤ))) n =
      r.prodTotalToGradedIso.hom ≫ GradedModuleCat.productπ _ n := by
  simp only [prodTotalToPiIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    limit.isoLimitCone_inv_π, Fan.mk_π_app]

/-- On elements, composing `prodTotalToPiIso.hom` with the `n`-th categorical product projection
reads off the `n`-th coordinate of `y` via `prodTotalProj`. -/
@[simp]
theorem prodTotalToPiIso_hom_apply_π (n : ULift.{u} ℕ) (y : toGradedModuleCat r.prodTotal) :
    (Pi.π (fun k : ULift.{u} ℕ ↦
        toGradedModuleCat ((r.term k.down).shift (k.down : ℤ))) n).hom
      (r.prodTotalToPiIso.hom.hom y) = r.prodTotalProj n.down y := by
  have h := congrArg (fun f ↦ f.hom y) (r.prodTotalToPiIso_hom_comp_π n)
  simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, GradedModuleCat.productπ_apply,
    prodTotalToGradedIso_hom_apply_val] using h

/-- The closed augmentation `r.prodTotal ⟶ r.syzygy 0`, given by `π_0` on the `0`-th factor. -/
private noncomputable def prodTotalAugZero :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.prodTotal ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.syzygy 0) :=
  closedHomOf ((closedHom (r.π 0)).comp (r.prodTotalProj 0))
    (fun p y hy ↦ by
      rw [LinearMap.comp_apply]
      have h0 : r.prodTotalProj 0 y ∈ (r.term 0).grading p := by
        simpa only [Nat.cast_zero, add_zero] using (r.mem_prodTotal_grading_iff p y).mp hy 0
      exact closedHom_mem (r.π 0) h0)
    (fun y ↦ by
      simp [differential_closedHom])

/-- On elements, `prodTotalAugZero` applies `π_0` to the `0`-th coordinate. -/
private theorem closedHom_prodTotalAugZero_apply (y : r.prodTotal) :
    closedHom r.prodTotalAugZero y = closedHom (r.π 0) (r.prodTotalProj 0 y) := by
  dsimp only [prodTotalAugZero]; rw [closedHom_closedHomOf, LinearMap.comp_apply]

/-- The closed augmentation `r.prodTotal ⟶ M` of a left resolution. -/
noncomputable def prodTotalAug :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.prodTotal ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M :=
  r.prodTotalAugZero ≫ r.syzygyZeroIso.hom

/-- On elements, `prodTotalAug` applies `π_0` to the `0`-th coordinate followed by
`syzygyZeroIso.hom`. -/
@[simp]
theorem closedHom_prodTotalAug_apply (y : r.prodTotal) :
    closedHom r.prodTotalAug y =
      closedHom r.syzygyZeroIso.hom (closedHom (r.π 0) (r.prodTotalProj 0 y)) := by
  simp [prodTotalAug, closedHom_prodTotalAugZero_apply]

/-- The closed augmentation `r.prodTotal ⟶ M` is surjective on elements. -/
theorem closedHom_prodTotalAug_surjective : Function.Surjective (closedHom r.prodTotalAug) := by
  intro m
  obtain ⟨x, hx⟩ := r.closedHom_aug_surjective m
  let incl₀ : toGradedModuleCat (r.term 0) ⟶ toGradedModuleCat r.prodTotal :=
    r.prodTotalGradedLift fun n ↦
      match n with
      | 0 => (forgetDifferential (h := h)).map (closedShiftZeroIso (r.term 0)).inv
      | _ + 1 => 0
  refine ⟨incl₀.hom x, ?_⟩
  rw [closedHom_prodTotalAug_apply, prodTotalProj_prodTotalGradedLift_apply]
  simpa [closedHom_closedShiftZeroIso_inv] using hx

/-- The closed augmentation `r.prodTotal ⟶ M` of a left resolution is an epimorphism. -/
instance epi_prodTotalAug : Epi r.prodTotalAug :=
  (forgetDifferential (h := h)).epi_of_epi_map
    ((GradedModuleCat.epi_iff_surjective _).2 r.closedHom_prodTotalAug_surjective)

/-! ### Truncation tower and contraacyclicity of `cone prodTotalAug` -/

section MilnorTower

/-- The shifted projection `π_k[k] : P_k[k] ⟶ K_k[k]` in the closed category. -/
private noncomputable abbrev shiftedπ (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.term k).shift (k : ℤ)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.syzygy k).shift (k : ℤ)) :=
  (closedShiftFunctor (h := h) (k : ℤ)).map (r.π k)

private noncomputable def partialMapSuccLin (k : ℕ) (G : CurvedDGRightModuleCat.{u, u, u} h) :
    ((r.syzygy (k + 1)).shift ((k + 1 : ℕ) : ℤ)).carrier →ₗ[Aᵐᵒᵖ]
      ((r.term k).shift (k : ℤ)).carrier × G.carrier :=
  -(LinearMap.inl Aᵐᵒᵖ ((r.term k).shift (k : ℤ)) G).comp
    (closedHom (r.ι k) : (r.syzygy (k + 1)).carrier →ₗ[Aᵐᵒᵖ] (r.term k).carrier)

private theorem partialMapSuccLin_mem (k : ℕ)
    {G : CurvedDGRightModuleCat.{u, u, u} h}
    (β : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.syzygy k).shift (k : ℤ)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) G)
    {p : ℤ} {x : (r.syzygy (k + 1)).shift ((k + 1 : ℕ) : ℤ)}
    (hx : x ∈ ((r.syzygy (k + 1)).shift ((k + 1 : ℕ) : ℤ)).grading p) :
    r.partialMapSuccLin k G x ∈ (cone (r.shiftedπ k ≫ β)).grading p := by
  simp only [shift_grading, partialMapSuccLin, cone_grading,
    LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.inl_apply, Prod.neg_mk, neg_zero]
    at hx ⊢
  refine ⟨((r.term k).grading (p + 1 + (k : ℤ))).neg_mem ?_, (G.grading p).zero_mem⟩
  exact closedHom_mem_add_nat_succ (r.ι k) hx

private theorem partialMapSuccLin_differential (k : ℕ)
    {G : CurvedDGRightModuleCat.{u, u, u} h}
    (β : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.syzygy k).shift (k : ℤ)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) G)
    (x : (r.syzygy (k + 1)).shift ((k + 1 : ℕ) : ℤ)) :
    r.partialMapSuccLin k G (((r.syzygy (k + 1)).shift ((k + 1 : ℕ) : ℤ)).differential x) =
      (cone (r.shiftedπ k ≫ β)).differential (r.partialMapSuccLin k G x) := by
  simp [partialMapSuccLin, cone_differential_apply, shift_differential_apply,
    r.closedHom_π_ι_apply, Int.negOnePow_add, Units.smul_def, differential_closedHom]

private noncomputable def partialMapSucc (k : ℕ)
    {G : CurvedDGRightModuleCat.{u, u, u} h}
    (β : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.syzygy k).shift (k : ℤ)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) G) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        ((r.syzygy (k + 1)).shift ((k + 1 : ℕ) : ℤ)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone (r.shiftedπ k ≫ β)) :=
  closedHomOf (r.partialMapSuccLin k G)
    (fun _ _ hx ↦ r.partialMapSuccLin_mem k β hx)
    (fun x ↦ (r.partialMapSuccLin_differential k β x).symm)

/-- Recursive construction of the partial totalization `G_k` together with the connecting closed
morphism `β_k : K_k[k] ⟶ G_k`:
* `G_0 = K_0` with `β_0 = closedShiftZeroIso K_0`;
* `G_{k+1} = cone(π_k[k] ≫ β_k)` with `β_{k+1}(x) = (-ι_k(x), 0)`. -/
private noncomputable def partialData :
    (k : ℕ) →
      Σ G : CurvedDGRightModuleCat.{u, u, u} h,
        ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.syzygy k).shift (k : ℤ)) ⟶
          ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) G
  | 0 => ⟨r.syzygy 0, (closedShiftZeroIso (r.syzygy 0)).hom⟩
  | k + 1 =>
      let prev := partialData k
      ⟨cone (r.shiftedπ k ≫ prev.2), r.partialMapSucc k prev.2⟩

/-- The `k`-th partial totalization object `G_k`. -/
private noncomputable abbrev partialObj (k : ℕ) : CurvedDGRightModuleCat.{u, u, u} h :=
  (r.partialData k).fst

/-- The `k`-th connecting closed morphism `β_k : K_k[k] ⟶ G_k`. -/
private noncomputable abbrev partialMap (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.syzygy k).shift (k : ℤ)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.partialObj k) :=
  (r.partialData k).snd

/-- The connecting closed morphism `π_k[k] ≫ β_k : P_k[k] ⟶ G_k`. -/
private noncomputable abbrev partialStep (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.term k).shift (k : ℤ)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.partialObj k) :=
  r.shiftedπ k ≫ r.partialMap k

private theorem partialMap_zero : r.partialMap 0 = (closedShiftZeroIso (r.syzygy 0)).hom := rfl

/-- First coordinate projection `G_{k+1} →ₗ[Aᵐᵒᵖ] P_k[k]`. -/
private noncomputable def partialFst (k : ℕ) :
    r.partialObj (k + 1) →ₗ[Aᵐᵒᵖ] (r.term k).shift (k : ℤ) :=
  LinearMap.fst Aᵐᵒᵖ ((r.term k).shift (k : ℤ)) (r.partialObj k)

/-- Second coordinate projection `G_{k+1} →ₗ[Aᵐᵒᵖ] G_k`. -/
private noncomputable def partialSnd (k : ℕ) :
    r.partialObj (k + 1) →ₗ[Aᵐᵒᵖ] r.partialObj k :=
  LinearMap.snd Aᵐᵒᵖ ((r.term k).shift (k : ℤ)) (r.partialObj k)

private theorem partialFst_eq (k : ℕ) (g : r.partialObj (k + 1)) : r.partialFst k g = g.1 := rfl

private theorem partialSnd_eq (k : ℕ) (g : r.partialObj (k + 1)) : r.partialSnd k g = g.2 := rfl

/-- Pairing `(y, g) ∈ P_k[k] × G_k` as an element of `G_{k+1}`. -/
private noncomputable def partialMk (k : ℕ) (y : (r.term k).shift (k : ℤ)) (g : r.partialObj k) :
    r.partialObj (k + 1) :=
  (y, g)

private theorem partialFst_partialMk (k : ℕ) (y : (r.term k).shift (k : ℤ)) (g : r.partialObj k) :
    r.partialFst k (r.partialMk k y g) = y := rfl

private theorem partialSnd_partialMk (k : ℕ) (y : (r.term k).shift (k : ℤ)) (g : r.partialObj k) :
    r.partialSnd k (r.partialMk k y g) = g := rfl

private theorem partial_ext (k : ℕ) {a b : r.partialObj (k + 1)}
    (h1 : r.partialFst k a = r.partialFst k b) (h2 : r.partialSnd k a = r.partialSnd k b) :
    a = b :=
  Prod.ext h1 h2

private theorem partialFst_differential (k : ℕ) (g : r.partialObj (k + 1)) :
    r.partialFst k ((r.partialObj (k + 1)).differential g) =
      -((k : ℤ).negOnePow • (r.term k).differential (r.partialFst k g)) := by
  have h1 := congrArg Prod.fst (cone_differential_apply (f := r.partialStep k) g)
  rwa [shift_differential_apply] at h1

private theorem partialSnd_differential (k : ℕ) (g : r.partialObj (k + 1)) :
    r.partialSnd k ((r.partialObj (k + 1)).differential g) =
      closedHom (r.partialMap k) (closedHom (r.π k) (r.partialFst k g)) +
        (r.partialObj k).differential (r.partialSnd k g) := by
  have h2 := congrArg Prod.snd (cone_differential_apply (f := r.partialStep k) g)
  dsimp only [partialStep] at h2
  rwa [closedHom_comp, LinearMap.comp_apply, closedHom_closedShiftFunctor_map] at h2

private theorem mem_partialObj_succ_grading_iff (k : ℕ) (p : ℤ) (g : r.partialObj (k + 1)) :
    g ∈ (r.partialObj (k + 1)).grading p ↔
      r.partialFst k g ∈ (r.term k).grading (p + 1 + (k : ℤ)) ∧
        r.partialSnd k g ∈ (r.partialObj k).grading p := by
  let g' : cone (r.partialStep k) := g
  have h : g' ∈ (cone (r.partialStep k)).grading p ↔
      g'.1 ∈ (r.term k).grading (p + 1 + (k : ℤ)) ∧ g'.2 ∈ (r.partialObj k).grading p := by
    rw [cone_grading, Submodule.mem_prod, shift_grading]
  dsimp only [g'] at h
  rwa [← r.partialFst_eq, ← r.partialSnd_eq] at h

private theorem closedHom_partialMap_zero (x : r.syzygy 0) :
    closedHom (r.partialMap 0) x = x := by
  rw [r.partialMap_zero]
  exact LinearMap.congr_fun (closedHom_closedShiftZeroIso_hom (r.syzygy 0)) x

private theorem closedHom_partialMap_succ (k : ℕ) (x : r.syzygy (k + 1)) :
    closedHom (r.partialMap (k + 1)) x = r.partialMk k (-closedHom (r.ι k) x) 0 := by
  have h : closedHom (r.partialData (k + 1)).snd = r.partialMapSuccLin k (r.partialObj k) := by
    dsimp only [partialData, partialMapSucc]; exact closedHom_closedHomOf _ _ _
  exact (LinearMap.congr_fun h x).trans (r.partial_ext k rfl neg_zero)

/-- The `k`-th truncation `F_k = cone(β_k)` in the Milnor tower of `cone(prodTotalAugZero)`. -/
private noncomputable abbrev truncObj (k : ℕ) : CurvedDGRightModuleCat.{u, u, u} h :=
  cone (r.partialMap k)

/-- The closed morphism `G_{k+1} ⟶ F_k` sending `(y_k, g_k)` to `(π_k(y_k), g_k)`. -/
private noncomputable def partialStepToTrunc (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.partialObj (k + 1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj k) :=
  coneMap (r.partialStep k) (r.partialMap k) (r.shiftedπ k) (𝟙 _) 0 (by intro x; simp)

private theorem closedHom_partialStepToTrunc_apply (k : ℕ) (g : r.partialObj (k + 1)) :
    closedHom (r.partialStepToTrunc k) g =
      (closedHom (r.π k) (r.partialFst k g), r.partialSnd k g) := by
  have hmap := closedHom_coneMap_apply (f := r.partialStep k) (g := r.partialMap k)
    (a := r.shiftedπ k) (b := 𝟙 _) (k := 0) (hsq := by intro x; simp) g
  simp only [closedHom_closedShiftFunctor_map, closedHom_id, LinearMap.id_apply,
    Submodule.coe_zero, LinearMap.zero_apply, add_zero, ← r.partialFst_eq,
    ← r.partialSnd_eq] at hmap
  exact hmap

private theorem partialMap_comp_partialStepToTrunc (k : ℕ) :
    r.partialMap (k + 1) ≫ r.partialStepToTrunc k = 0 := by
  apply closedHom_ext; intro x
  simp [closedHom_comp, r.closedHom_partialMap_succ, r.closedHom_partialStepToTrunc_apply,
    r.partialFst_partialMk, r.partialSnd_partialMk, r.closedHom_π_ι_apply]
  rfl

/-- The transition morphism `t_k : F_{k+1} ⟶ F_k`, sending `(x_{k+1}, (y_k, g_k))` to
`(π_k(y_k), g_k)`. -/
private noncomputable def truncTransition (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj (k + 1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj k) :=
  coneDesc (r.partialMap (k + 1)) (r.partialStepToTrunc k)
    (r.partialMap_comp_partialStepToTrunc k)

private theorem closedHom_truncTransition_apply (k : ℕ) (z : r.truncObj (k + 1)) :
    closedHom (r.truncTransition k) z =
      (closedHom (r.π k) (r.partialFst k z.2), r.partialSnd k z.2) := by
  simp [truncTransition, closedHom_coneDesc, r.closedHom_partialStepToTrunc_apply]
  rfl

/-- The closed inclusion `cone(𝟙 (K_{k+1}[k+1])) ⟶ F_{k+1}` identifying the kernel of
`truncTransition k`. -/
private noncomputable def truncKernelMap (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        (cone (𝟙 (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
          ((r.syzygy (k + 1)).shift ((k + 1 : ℕ) : ℤ))))) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj (k + 1)) :=
  coneMap (𝟙 _) (r.partialMap (k + 1)) (𝟙 _) (r.partialMap (k + 1)) 0 (by intro x; simp)

private theorem truncKernelMap_comp_truncTransition (k : ℕ) :
    r.truncKernelMap k ≫ r.truncTransition k = 0 := by
  apply closedHom_ext; rintro ⟨x₁, x₂⟩
  simp only [closedHom_comp, LinearMap.comp_apply, closedHom_zero, LinearMap.zero_apply,
    truncKernelMap, truncTransition, closedHom_coneMap_apply, closedHom_coneDesc,
    Submodule.coe_zero, add_zero]
  exact closedHom_apply_eq_zero_of_comp_eq_zero (r.partialMap_comp_partialStepToTrunc k) x₂

/-- Each transition `t_k : F_{k+1} ⟶ F_k` has contractible kernel `cone(𝟙 (K_{k+1}[k+1]))`. -/
private theorem truncTransition_shortExact (k : ℕ) :
    (ShortComplex.mk (r.truncKernelMap k) (r.truncTransition k)
      (r.truncKernelMap_comp_truncTransition k)).ShortExact := by
  refine shortExact_iff.2 ⟨?_, ?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hz; dsimp only [ShortComplex.mk, truncKernelMap] at hz
    rw [closedHom_coneMap_apply, closedHom_coneMap_apply] at hz
    simp only [closedHom_id, LinearMap.id_apply, Submodule.coe_zero, LinearMap.zero_apply,
      add_zero] at hz
    have h1 : a₁ = a₂ := congrArg Prod.fst hz
    have h2 : closedHom (r.partialMap (k + 1)) b₁ = closedHom (r.partialMap (k + 1)) b₂ :=
      congrArg Prod.snd hz
    rw [r.closedHom_partialMap_succ, r.closedHom_partialMap_succ] at h2
    have h2' : -closedHom (r.ι k) b₁ = -closedHom (r.ι k) b₂ := by
      simpa only [r.partialFst_partialMk] using congrArg (r.partialFst k) h2
    exact Prod.ext h1 (r.closedHom_ι_injective k (neg_inj.mp h2'))
  · intro w; dsimp only [ShortComplex.mk]; obtain ⟨y, hy⟩ := r.closedHom_π_surjective k w.1
    refine ⟨(0, r.partialMk k y w.2), ?_⟩
    rw [r.closedHom_truncTransition_apply, r.partialFst_partialMk, r.partialSnd_partialMk, hy]
    exact Prod.mk.eta
  · rintro ⟨x, g⟩; dsimp only [ShortComplex.mk]; rw [r.closedHom_truncTransition_apply]
    constructor
    · intro hz
      have hπ : closedHom (r.π k) (r.partialFst k g) = 0 := congrArg Prod.fst hz
      have hg : r.partialSnd k g = 0 := congrArg Prod.snd hz
      obtain ⟨b, hb⟩ := (r.exact_ι_π k (r.partialFst k g)).1 hπ
      refine ⟨(x, -b), ?_⟩
      dsimp only [truncKernelMap]; rw [closedHom_coneMap_apply]
      simp only [closedHom_id, LinearMap.id_apply, Submodule.coe_zero, LinearMap.zero_apply,
        add_zero]
      congr 1; rw [r.closedHom_partialMap_succ, map_neg, neg_neg, hb]
      exact r.partial_ext k rfl hg.symm
    · rintro ⟨u, hu⟩
      have h0 := closedHom_apply_eq_zero_of_comp_eq_zero (r.truncKernelMap_comp_truncTransition k) u
      rwa [hu, r.closedHom_truncTransition_apply] at h0

/-- Every truncation `F_k` in the Milnor tower is contraacyclic. -/
private theorem contraacyclic_truncObj (k : ℕ) :
    contraacyclic R h (DGHomotopyCategory.of R (r.truncObj k)) := by
  induction k with
  | zero =>
    have : IsIso (r.partialMap 0) :=
      r.partialMap_zero ▸ (inferInstance : IsIso (closedShiftZeroIso (r.syzygy 0)).hom)
    exact (contraacyclic R h).prop_of_isZero (isZero_homotopy_cone_isIso (r.partialMap 0))
  | succ k ih =>
    exact prop_X₂_of_shortExact (contraacyclic R h) (totalizations_le_contraacyclic R h)
      (r.truncTransition_shortExact k)
      ((contraacyclic R h).prop_of_isZero (isZero_homotopy_cone_isIso _)) ih

/-- The recursive right-linear projection `cone(prodTotalAugZero) →ₗ[Aᵐᵒᵖ] G_k`. -/
private noncomputable def coneToPartial :
    (k : ℕ) → cone r.prodTotalAugZero →ₗ[Aᵐᵒᵖ] r.partialObj k
  | 0 => LinearMap.snd Aᵐᵒᵖ r.prodTotal (r.syzygy 0)
  | k + 1 =>
      ((r.prodTotalProj k).comp
        (LinearMap.fst Aᵐᵒᵖ r.prodTotal (r.syzygy 0))).prod (coneToPartial k)

private theorem coneToPartial_zero_apply (u : cone r.prodTotalAugZero) :
    r.coneToPartial 0 u = u.2 := rfl

private theorem partialObj_zero_differential (x : r.syzygy 0) :
    (r.partialObj 0).differential x = (r.syzygy 0).differential x := rfl

private theorem partialFst_coneToPartial_succ (k : ℕ) (u : cone r.prodTotalAugZero) :
    r.partialFst k (r.coneToPartial (k + 1) u) = r.prodTotalProj k u.1 := rfl

private theorem partialSnd_coneToPartial_succ (k : ℕ) (u : cone r.prodTotalAugZero) :
    r.partialSnd k (r.coneToPartial (k + 1) u) = r.coneToPartial k u := rfl

private theorem coneToPartial_mem {p : ℤ} {u : cone r.prodTotalAugZero}
    (hu : u ∈ (cone r.prodTotalAugZero).grading p) (k : ℕ) :
    r.coneToPartial k u ∈ (r.partialObj k).grading p := by
  induction k with
  | zero => rw [cone_grading] at hu; exact hu.2
  | succ k ih =>
    rw [cone_grading] at hu
    rw [r.mem_partialObj_succ_grading_iff, r.partialFst_coneToPartial_succ,
      r.partialSnd_coneToPartial_succ]
    exact ⟨(r.mem_prodTotal_grading_iff (p + 1) u.1).mp hu.1 k, ih⟩

private theorem coneToPartial_differential (u : cone r.prodTotalAugZero) (k : ℕ) :
    r.coneToPartial k ((cone r.prodTotalAugZero).differential u) =
      (r.partialObj k).differential (r.coneToPartial k u) +
        closedHom (r.partialMap k) (closedHom (r.π k) (r.prodTotalProj k u.1)) := by
  induction k with
  | zero =>
    simp only [r.coneToPartial_zero_apply, r.partialObj_zero_differential,
      r.closedHom_partialMap_zero, cone_differential_apply, closedHom_prodTotalAugZero_apply]
    exact add_comm _ _
  | succ k ih =>
    apply r.partial_ext k
    · simp [r.partialFst_coneToPartial_succ, cone_differential_apply, r.closedHom_partialMap_succ,
        r.partialFst_partialMk, r.partialFst_differential, closedHom_diff_apply, add_comm]
    · rw [r.partialSnd_coneToPartial_succ, ih]
      simp [r.closedHom_partialMap_succ, r.partialSnd_partialMk, r.partialSnd_differential,
        r.partialFst_coneToPartial_succ, r.partialSnd_coneToPartial_succ, add_comm]

private noncomputable def coneToTruncLin (k : ℕ) :
    cone r.prodTotalAugZero →ₗ[Aᵐᵒᵖ] r.truncObj k :=
  ((closedHom (r.π k)).comp
      ((r.prodTotalProj k).comp (LinearMap.fst Aᵐᵒᵖ r.prodTotal (r.syzygy 0)))).prod
    (r.coneToPartial k)

private theorem coneToTruncLin_apply (k : ℕ) (u : cone r.prodTotalAugZero) :
    r.coneToTruncLin k u = (closedHom (r.π k) (r.prodTotalProj k u.1), r.coneToPartial k u) :=
  rfl

/-- The closed projection `q_k : cone(prodTotalAugZero) ⟶ F_k`, sending `(y, z_0)` to
`(π_k(y_k), coneToPartial k (y, z_0))`. -/
private noncomputable def coneToTrunc (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone r.prodTotalAugZero) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj k) :=
  closedHomOf (r.coneToTruncLin k)
    (fun p u hu ↦ by
      have hu' := hu
      rw [cone_grading, Submodule.mem_prod] at hu'
      rw [r.coneToTruncLin_apply, cone_grading, Submodule.mem_prod, shift_grading]
      exact ⟨closedHom_mem (r.π k) ((r.mem_prodTotal_grading_iff (p + 1) u.1).mp hu'.1 k),
        r.coneToPartial_mem hu k⟩)
    (fun u ↦ by
      rw [r.coneToTruncLin_apply, r.coneToTruncLin_apply, r.coneToPartial_differential u k]
      simp [cone_differential_apply, prodTotal_differential_apply, shift_differential_apply,
        Units.smul_def, add_comm])

private theorem closedHom_coneToTrunc_apply (k : ℕ) (u : cone r.prodTotalAugZero) :
    closedHom (r.coneToTrunc k) u =
      (closedHom (r.π k) (r.prodTotalProj k u.1), r.coneToPartial k u) := by
  simp [coneToTrunc, r.coneToTruncLin_apply]

private theorem coneToTrunc_succ_comp_transition (k : ℕ) :
    r.coneToTrunc (k + 1) ≫ r.truncTransition k = r.coneToTrunc k := by
  apply closedHom_ext; intro u
  simp [closedHom_comp, r.closedHom_coneToTrunc_apply, r.closedHom_truncTransition_apply,
    r.partialFst_coneToPartial_succ, r.partialSnd_coneToPartial_succ]

/-- An element of the cone is determined by its images in all truncations. -/
private theorem eq_zero_of_forall_coneToTrunc_eq_zero (u : cone r.prodTotalAugZero)
    (hu : ∀ k, closedHom (r.coneToTrunc k) u = 0) : u = 0 := by
  have h2 (k : ℕ) : r.coneToPartial k u = 0 := by
    have hk := congrArg Prod.snd (hu k)
    rwa [r.closedHom_coneToTrunc_apply] at hk
  refine Prod.ext (r.prodTotal_ext fun n ↦ ?_) ((r.coneToPartial_zero_apply u).symm.trans (h2 0))
  rw [← r.partialFst_coneToPartial_succ, h2]
  exact (map_zero _).trans (map_zero _).symm

/-- A compatible family of homogeneous elements of the truncations comes from the cone. -/
private theorem exists_forall_coneToTrunc_eq (p : ℤ) (x : ∀ k, r.truncObj k)
    (hx : ∀ k, x k ∈ (r.truncObj k).grading p)
    (hxt : ∀ k, closedHom (r.truncTransition k) (x (k + 1)) = x k) :
    ∃ u : cone r.prodTotalAugZero, ∀ k, closedHom (r.coneToTrunc k) u = x k := by
  have hmem (n : ℕ) : r.partialFst n (x (n + 1)).2 ∈
      ((r.term n).shift (n : ℤ)).grading (p + 1) := by
    have hx' := hx (n + 1)
    rw [cone_grading, Submodule.mem_prod, r.mem_partialObj_succ_grading_iff] at hx'
    simpa only [shift_grading] using hx'.2.1
  let y : r.prodTotal := r.prodTotalEquiv.symm
    ⟨fun n ↦ r.partialFst n.down (x (n.down + 1)).2,
      InternalGrading.productPiece_le_productCarrier _ (p + 1)
        ((InternalGrading.mem_productPiece_iff _ (p + 1) _).mpr fun n ↦ by
          simpa only [toGradedModuleCat_piece] using hmem n.down)⟩
  have hy (n : ℕ) : r.prodTotalProj n y = r.partialFst n (x (n + 1)).2 := by
    simp only [prodTotalProj_eq_val, y, LinearEquiv.apply_symm_apply]
  have hpartial (k : ℕ) : r.coneToPartial k (y, (x 0).2) = (x k).2 := by
    induction k with
    | zero => exact r.coneToPartial_zero_apply _
    | succ k ih =>
      have hk := congrArg Prod.snd (hxt k)
      rw [r.closedHom_truncTransition_apply] at hk
      apply r.partial_ext k
      · rw [r.partialFst_coneToPartial_succ, hy]
      · rw [r.partialSnd_coneToPartial_succ, ih, ← hk]
  refine ⟨(y, (x 0).2), fun k ↦ ?_⟩
  have hk := congrArg Prod.fst (hxt k)
  rw [r.closedHom_truncTransition_apply] at hk
  rw [r.closedHom_coneToTrunc_apply, hpartial k]
  exact Prod.ext ((congrArg _ (hy k)).trans hk) rfl

/-- The mapping cone of `prodTotalAugZero : r.prodTotal ⟶ r.syzygy 0` is contraacyclic. -/
private theorem contraacyclic_cone_prodTotalAugZero :
    contraacyclic R h (DGHomotopyCategory.of R (cone r.prodTotalAugZero)) :=
  prop_of_sequentialLimit (contraacyclic R h) (totalizations_le_contraacyclic R h)
    r.coneToTrunc_succ_comp_transition
    (fun k ↦ (shortExact_iff.1 (r.truncTransition_shortExact k)).2.1)
    r.eq_zero_of_forall_coneToTrunc_eq_zero r.exists_forall_coneToTrunc_eq
    r.contraacyclic_truncObj

end MilnorTower

/-- **Contraacyclicity of the product totalization.** For any left resolution `r` of a curved
right module `M`, the mapping cone of the closed augmentation `r.prodTotalAug : Tot^Π(r) ⟶ M`
is contraacyclic. -/
theorem contraacyclic_cone_prodTotalAug :
    contraacyclic R h (DGHomotopyCategory.of R (cone r.prodTotalAug)) :=
  cone_comp_mem_of_isTriangulated (contraacyclic R h) r.prodTotalAugZero r.syzygyZeroIso.hom
    r.contraacyclic_cone_prodTotalAugZero
    ((contraacyclic R h).prop_of_isZero (isZero_homotopy_cone_isIso _))

end LeftResolution

end TauCeti.CurvedDGRightModuleCat
