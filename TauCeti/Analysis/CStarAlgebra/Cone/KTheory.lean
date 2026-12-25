/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Homotopy
public import TauCeti.Analysis.CStarAlgebra.Homotopy.KTheory
import TauCeti.Algebra.Algebra.Unitization.Matrix

/-!
# `K`-theory of cones

The cone `CStarCone A = C₀((0, 1], A)` of a C⋆-algebra `A` is contractible, so its nonunital
`K`-groups vanish: `K₀(CA) = 0` and `K₁(CA) = 0`. Consequently the maps of the extension
`0 → SA → CA → A → 0` on `K`-theory are zero: the inclusion `SA → CA` of the suspension is
null-homotopic, and the cone quotient `CA → A` factors through the contractible cone.

For the suspension, the classes of `K₁(SA)` are represented by loops `[0, 1] → GLₙ(A⁺)` based at `1`
with identity scalar part. A continuous family of such loops comes from a continuous family of
invertible matrices over `(SA)⁺`, so homotopic loops have the same class.

## Main declarations

* `TauCeti.CStarCone.subsingleton_unitizationKZero`, `subsingleton_unitizationKOne`:
  `K₀(CA) = 0` and `K₁(CA) = 0`.
* `TauCeti.CStarSuspension.unitizationKZero_map_toCone`, `unitizationKOne_map_toCone`,
  `TauCeti.CStarCone.unitizationKZero_map_evalOne`, `unitizationKOne_map_evalOne`: the maps of the
  cone extension on `K`-theory.
* `TauCeti.CStarSuspension.exists_continuous_units_map_eval_eq`: a continuous family of loops of
  invertible matrices over `A⁺` is a continuous family of invertible matrices over `(SA)⁺`.
* `TauCeti.CStarSuspension.stableComponentGroup_mk_eq_mk_of_homotopy`: homotopic loops have the same
  class in `π₀GL_∞((SA)⁺)`.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.11.
-/

public section

open Matrix Set unitInterval

namespace TauCeti

namespace CStarCone

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- **`K₀` of a cone vanishes.** -/
instance subsingleton_unitizationKZero : Subsingleton (UnitizationKZero ℂ (CStarCone A)) :=
  (isContractibleCStarAlgebra A).subsingleton_unitizationKZero

/-- **`K₁` of a cone vanishes.** -/
instance subsingleton_unitizationKOne : Subsingleton (UnitizationKOne ℂ (CStarCone A)) :=
  (isContractibleCStarAlgebra A).subsingleton_unitizationKOne

/-- The cone quotient `CStarCone A → A` induces zero on `K₀`. -/
@[simp]
theorem unitizationKZero_map_evalOne : UnitizationKZero.map (evalOne (A := A)) = 0 := by
  simpa using (isContractibleCStarAlgebra A).unitizationKZero_map_comp_eq_zero (.id ℂ _) evalOne

/-- The cone quotient `CStarCone A → A` induces the trivial map on `K₁`. -/
@[simp]
theorem unitizationKOne_map_evalOne : UnitizationKOne.map (evalOne (A := A)) = 1 := by
  simpa using (isContractibleCStarAlgebra A).unitizationKOne_map_comp_eq_one (.id ℂ _) evalOne

end CStarCone

namespace CStarSuspension

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The inclusion `SA → CA` of the suspension into the cone induces zero on `K₀`. -/
@[simp]
theorem unitizationKZero_map_toCone : UnitizationKZero.map (toCone (A := A)) = 0 :=
  toCone_homotopic_zero.unitizationKZero_map_eq_zero

/-- The inclusion `SA → CA` of the suspension into the cone induces the trivial map on `K₁`. -/
@[simp]
theorem unitizationKOne_map_toCone : UnitizationKOne.map (toCone (A := A)) = 1 :=
  toCone_homotopic_zero.unitizationKOne_map_eq_one

section Loops

variable {A} {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- The version of `exists_continuous_units_map_eval_eq` for matrices that need not be
invertible. -/
private theorem exists_continuous_map_eval_eq {X : Type*} [TopologicalSpace X]
    {H : X × I → Matrix n n (Unitization ℂ A)} (hH : Continuous H) (h0 : ∀ x, H (x, 0) = 1)
    (h1 : ∀ x, H (x, 1) = 1) (hs : ∀ p, (H p).map (fun a ↦ a.fst) = 1) :
    ∃ W : X → Matrix n n (Unitization ℂ (CStarSuspension A)), Continuous W ∧
      ∀ (x : X) (t : Ioo (0 : ℝ) 1),
        (W x).map (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
          H (x, Set.inclusion Ioo_subset_Icc_self t) := by
  have hc (i j : n) : Continuous fun p ↦ (H p i j).snd :=
    Unitization.continuous_snd.comp (hH.matrix_elem i j)
  have hz {p : X × I} (hp : H p = 1) (i j : n) : (H p i j).snd = 0 := by
    rw [hp]; exact congr_fun₂ Matrix.map_snd_one i j
  let F (i j : n) (x : X) : C(I, A) := ⟨fun t ↦ (H (x, t) i j).snd, by fun_prop⟩
  let f (x : X) : Matrix n n (CStarSuspension A) := .of fun i j ↦
    ofUnitIntervalMap (F i j x) (hz (h0 x) i j) (hz (h1 x) i j)
  refine ⟨fun x ↦ 1 + (f x).map (↑), continuous_const.add <| continuous_matrix fun i j ↦
    Unitization.continuous_inr.comp <| continuous_ofUnitIntervalMap
      (ContinuousMap.continuous_of_continuous_uncurry _ (hc i j)) _ _, fun x t ↦ ?_⟩
  rw [Matrix.map_starMap_one_add_map_inr, ← Matrix.one_add_map_inr_map_snd (hs (x, _))]
  congr 2
  ext i j
  simp [f, F]

/-- **Families of loops of invertible matrices.** Let `H (x, ·)` be a continuous family of loops
`[0, 1] → GLₙ(A⁺)` based at `1`, with identity scalar part. Then there is a continuous family `W` of
invertible matrices over the unitization `(SA)⁺` of the suspension such that `W x` has value
`H (x, t)` at every `t ∈ (0, 1)`. -/
theorem exists_continuous_units_map_eval_eq {X : Type*} [TopologicalSpace X]
    {H : X × I → GL n (Unitization ℂ A)} (hH : Continuous H) (h0 : ∀ x, H (x, 0) = 1)
    (h1 : ∀ x, H (x, 1) = 1) (hs : ∀ p, H p ∈ unitizationGLFstOne ℂ A n) :
    ∃ W : X → GL n (Unitization ℂ (CStarSuspension A)), Continuous W ∧
      ∀ (x : X) (t : Ioo (0 : ℝ) 1),
        (W x : Matrix n n (Unitization ℂ (CStarSuspension A))).map
            (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
          H (x, Set.inclusion Ioo_subset_Icc_self t) := by
  have hfst {g : GL n (Unitization ℂ A)} (hg : g ∈ unitizationGLFstOne ℂ A n) :
      (g : Matrix n n (Unitization ℂ A)).map (fun a ↦ a.fst) = 1 := by
    rw [← coe_unitizationGLFst, mem_unitizationGLFstOne_iff_unitizationGLFst.1 hg, Units.val_one]
  obtain ⟨W, hWc, hW⟩ := exists_continuous_map_eval_eq (Units.continuous_val.comp hH)
    (fun x ↦ by simp [h0]) (fun x ↦ by simp [h1]) fun p ↦ hfst (hs p)
  obtain ⟨V, hVc, hV⟩ := exists_continuous_map_eval_eq (Units.continuous_val.comp hH.inv)
    (fun x ↦ by simp [h0]) (fun x ↦ by simp [h1]) fun p ↦ hfst (inv_mem (hs p))
  have : Nonempty (Ioo (0 : ℝ) 1) := nonempty_Ioo_subtype zero_lt_one
  have hWV (x : X) : W x * V x = 1 := ZeroAtInftyContinuousMap.matrix_unitization_ext fun t ↦ by
    rw [Matrix.map_mul, hW, hV]; simp
  have hVW (x : X) : V x * W x = 1 := ZeroAtInftyContinuousMap.matrix_unitization_ext fun t ↦ by
    rw [Matrix.map_mul, hW, hV]; simp
  exact ⟨fun x ↦ ⟨W x, V x, hWV x, hVW x⟩, Units.continuous_iff.2 ⟨hWc, hVc⟩, hW⟩

/-- If a loop `[0, 1] → GLₙ(A⁺)` based at `1` has the values of a matrix over `(SA)⁺` on `(0, 1)`,
then its scalar part is the identity: it is constant on `(0, 1)`, hence on `[0, 1]`. -/
private theorem mem_unitizationGLFstOne_of_map_eval_eq {h : I → GL n (Unitization ℂ A)}
    (hh : Continuous h) (h0 : h 0 = 1) {u : GL n (Unitization ℂ (CStarSuspension A))}
    (hu : ∀ t : Ioo (0 : ℝ) 1, (u : Matrix n n (Unitization ℂ (CStarSuspension A))).map
      (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
        h (Set.inclusion Ioo_subset_Icc_self t)) (t : I) :
    h t ∈ unitizationGLFstOne ℂ A n := by
  have hc : IsClosed {t | unitizationGLFst ℂ A n (h t) = unitizationGLFst ℂ _ n u} :=
    isClosed_eq ((continuous_unitizationGLFst ℂ A n).comp hh) continuous_const
  have hsub : Ioo (0 : I) 1 ⊆ {t | unitizationGLFst ℂ A n (h t) = unitizationGLFst ℂ _ n u} := by
    intro t ht
    ext i j
    simpa [unitizationGLFst_def] using
      congrArg (fun a ↦ a.fst) (congr_fun₂ (hu ⟨t, ht.1, ht.2⟩) i j).symm
  have hall (t : I) : unitizationGLFst ℂ A n (h t) = unitizationGLFst ℂ _ n u :=
    hc.closure_subset_iff.2 hsub (by rw [closure_Ioo zero_ne_one]; exact ⟨nonneg', le_one'⟩)
  rw [mem_unitizationGLFstOne_iff_unitizationGLFst, hall, ← hall 0, h0, map_one]

/-- **Homotopic loops have the same class.** Let `H (r, ·)`, for `r ∈ [0, 1]`, be a homotopy of
loops `[0, 1] → GLₖ(A⁺)` based at `1`. If the invertible matrices `u` and `v` over the unitization
`(SA)⁺` of the suspension have the values of the loops `H (0, ·)` and `H (1, ·)`, then they have the
same class in `π₀GL_∞((SA)⁺)`. The scalar parts of the loops in between need not be constant. -/
theorem stableComponentGroup_mk_eq_mk_of_homotopy {k : ℕ}
    {H : I × I → GL (Fin k) (Unitization ℂ A)} (hH : Continuous H) (h0 : ∀ r, H (r, 0) = 1)
    (h1 : ∀ r, H (r, 1) = 1) {u v : GL (Fin k) (Unitization ℂ (CStarSuspension A))}
    (hu : ∀ t : Ioo (0 : ℝ) 1, (u : Matrix _ _ (Unitization ℂ (CStarSuspension A))).map
      (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
        (H (0, Set.inclusion Ioo_subset_Icc_self t)).val)
    (hv : ∀ t : Ioo (0 : ℝ) 1, (v : Matrix _ _ (Unitization ℂ (CStarSuspension A))).map
      (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
        (H (1, Set.inclusion Ioo_subset_Icc_self t)).val) :
    StableComponentGroup.mk _ k u = StableComponentGroup.mk _ k v := by
  -- dividing `H` by its scalar part does not change the loops at the two ends
  obtain ⟨W, hWc, hW⟩ := exists_continuous_units_map_eval_eq
    (H := fun p ↦ unitizationGLRetract ℂ A (Fin k) (H p))
    ((continuous_unitizationGLRetract ℂ A (Fin k)).comp hH)
    (fun r ↦ by rw [h0, unitizationGLRetract_of_mem (one_mem _)])
    (fun r ↦ by rw [h1, unitizationGLRetract_of_mem (one_mem _)])
    fun p ↦ unitizationGLRetract_mem_unitizationGLFstOne (H p)
  have hret {r : I} {w : GL (Fin k) (Unitization ℂ (CStarSuspension A))}
      (hw : ∀ t : Ioo (0 : ℝ) 1, (w : Matrix _ _ (Unitization ℂ (CStarSuspension A))).map
        (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
          (H (r, Set.inclusion Ioo_subset_Icc_self t)).val) : W r = w := by
    have : Nonempty (Ioo (0 : ℝ) 1) := nonempty_Ioo_subtype zero_lt_one
    refine Units.ext (ZeroAtInftyContinuousMap.matrix_unitization_ext fun t ↦ ?_)
    rw [hW, hw, unitizationGLRetract_of_mem (mem_unitizationGLFstOne_of_map_eval_eq
      (h := fun t ↦ H (r, t)) (hH.comp (by fun_prop)) (h0 r) hw _)]
  exact StableComponentGroup.mk_eq_mk_of_joined ⟨⟨⟨W, hWc⟩, hret hu, hret hv⟩⟩

end Loops

end CStarSuspension

end TauCeti
