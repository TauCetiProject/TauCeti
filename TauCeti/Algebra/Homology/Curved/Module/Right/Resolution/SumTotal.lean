/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
public import TauCeti.Algebra.Homology.Curved.Module.Right.Coproduct
public import TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.Right

/-!
# Direct-sum totalizations of right resolutions of curved right modules

Given a right resolution `r` of a curved differential graded right module `M`, a chain of short
exact sequences `0 ⟶ K_n ⟶ J_n ⟶ K_{n+1} ⟶ 0` with `K_0 ≅ M`, its **direct-sum totalization**
`Tot^⊕(r)` is carried by the direct sum `⨁ₙ J_n[-n]` with total differential

`(D x)_n = (-1)^n d_{J_n}(x_n) + δ_{n-1}(x_{n-1})`,

where `δ_n = π_n ≫ ι_{n+1} : J_n ⟶ J_{n+1}`. It comes with the closed coaugmentation
`M ⟶ Tot^⊕(r)` given by `ι_0` into the `0`-th summand.

The main theorem is that the mapping cone of `M ⟶ Tot^⊕(r)` is coacyclic. Writing `C` for the
cone of `K_0 ⟶ Tot^⊕(r)`, the argument is dual to the Milnor-tower argument for product
totalizations of left resolutions: `C` is the increasing union of its *smart truncations*
`F_k ⊆ C`, the elements `(x, y)` with `π_k(y_k) = 0` and `y_n = 0` for `n > k`. Each `F_k` is a
closed curved submodule, the kernel of a closed map out of `C`. The truncation `F_0` is
isomorphic to `cone(K_0 ⟶ ker π_0)`, and `F_{k+1} / F_k` to `cone(K_{k+1} ⟶ ker π_{k+1})` up to
shift; both maps are isomorphisms by exactness, so these cones are contractible and every `F_k` is
coacyclic by induction on `k`. The telescope sequence
`0 ⟶ ⨁ₖ F_k ⟶ ⨁ₖ F_k ⟶ C ⟶ 0`, whose first map sends `x ∈ F_k` to `x` minus its image in
`F_{k+1}`, is short exact in the closed abelian category, so `C` is coacyclic by closure of
`coacyclic` under coproducts and cokernels of monomorphisms.

Combined with a graded-injective right resolution (`RightResolution.ofGradedInjective`), this
replaces an arbitrary curved module, up to a coacyclic cone, by a direct sum of shifted
graded-injective curved modules: the first step of Positselski's graded-injective model of the
coderived category.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.RightResolution.sumTotal`: the direct-sum totalization
  `Tot^⊕(r)` of a right resolution `r`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.sumTotalLof` and
  `TauCeti.CurvedDGRightModuleCat.RightResolution.sumTotalComponent`: the inclusion of the
  `n`-th summand `J_n` and the `n`-th component `Tot^⊕(r) →ₗ[Aᵐᵒᵖ] J_n`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.sumTotalToGradedIso` and
  `TauCeti.CurvedDGRightModuleCat.RightResolution.sumTotalToSigmaIso`: the identifications of
  `toGradedModuleCat r.sumTotal` with the degreewise graded direct sum `⨁ₙ J_n[-n]` and with the
  categorical coproduct `∐ (fun n ↦ toGradedModuleCat (J_n[-n]))`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.sumTotalCoaug`: the closed coaugmentation
  `M ⟶ Tot^⊕(r)`.

## Main results

* `TauCeti.CurvedDGRightModuleCat.RightResolution.mem_sumTotal_grading_iff` and
  `TauCeti.CurvedDGRightModuleCat.RightResolution.sumTotal_differential_sumTotalLof`: the grading
  and the differential of `Tot^⊕(r)`.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.coacyclic_cone_sumTotalCoaug`: the mapping
  cone of the coaugmentation `M ⟶ Tot^⊕(r)` of any right resolution is coacyclic.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Chapter 3.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.9, Theorem 7.9(a).
* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. **12** (1962), 337–341, for the
  telescope sequence; `ModuleCat.shortExact_telescopeShortComplex` is its version for sequential
  colimits of modules.
* The Tau Ceti contributors, `TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.ProdTotal`:
  the product totalization of left resolutions, dual to this file.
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

namespace RightResolution

variable {M : CurvedDGRightModuleCat.{u, u, u} h} (r : RightResolution M)

/-! ### Direct-sum totalization and coaugmentation -/

private theorem negOnePow_neg_succ (k : ℕ) :
    (-((k + 1 : ℕ) : ℤ)).negOnePow = -(k : ℤ).negOnePow := by
  rw [Int.negOnePow_neg, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ]

private theorem add_one_add_neg_succ (p : ℤ) (k : ℕ) : p + 1 + -((k + 1 : ℕ) : ℤ) = p - k := by
  push_cast; ring

/-- The direct sum `⨁ₙ J_n[-n]` with the summandwise differential, the underlying object of the
direct-sum totalization before adding the horizontal differential. -/
private noncomputable abbrev sumTotalSum : CurvedDGRightModuleCat.{u, u, u} h :=
  directSum fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))

/-- The horizontal component `H (x_n) = δ_n(x_n) ∈ J_{n+1}` of the total differential on the
direct sum `⨁ₙ J_n[-n]`. -/
private noncomputable def sumTotalHorizontal : r.sumTotalSum →ₗ[Aᵐᵒᵖ] r.sumTotalSum :=
  toModule Aᵐᵒᵖ (ULift.{u} ℕ) _ fun n ↦
    (lof Aᵐᵒᵖ (ULift.{u} ℕ) (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ)))
      (ULift.up (n.down + 1))).comp
      (closedHom (r.diff n.down) : r.term n.down →ₗ[Aᵐᵒᵖ] r.term (n.down + 1))

private theorem sumTotalHorizontal_lof (n : ℕ) (x : r.term n) :
    r.sumTotalHorizontal
        (lof Aᵐᵒᵖ (ULift.{u} ℕ) (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ)))
          ⟨n⟩ x) =
      lof Aᵐᵒᵖ (ULift.{u} ℕ) (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ)))
        ⟨n + 1⟩ (closedHom (r.diff n) x) := by
  rw [sumTotalHorizontal, toModule_lof, LinearMap.comp_apply]

private theorem sumTotalHorizontal_mem {p : ℤ}
    {y : r.sumTotalSum}
    (hy : y ∈ r.sumTotalSum.grading p) :
    r.sumTotalHorizontal y ∈
      r.sumTotalSum.grading (p + 1) := by
  let G := fun j : ULift.{u} ℕ ↦
    InternalGrading.ofDecomposition ((r.term j.down).shift (-(j.down : ℤ))).grading
  rw [directSum_grading] at hy ⊢
  refine InternalGrading.toModule_mem_of_mem_directSumPiece G _ _ (fun n x hx ↦ ?_) hy
  rw [InternalGrading.ofDecomposition_piece, shift_grading] at hx
  have heq : p + 1 + -((n.down + 1 : ℕ) : ℤ) = p + -(n.down : ℤ) :=
    (add_one_add_neg_succ p n.down).trans (sub_eq_add_neg _ _)
  have hδ : closedHom (r.diff n.down) x ∈ (G (ULift.up (n.down + 1))).piece (p + 1) := by
    rw [InternalGrading.ofDecomposition_piece, shift_grading]
    exact heq ▸ closedHom_mem (r.diff n.down) hx
  exact InternalGrading.lof_mem_directSumPiece G (p + 1) (ULift.up (n.down + 1)) ⟨_, hδ⟩


private theorem sumTotalHorizontal_sumTotalHorizontal
    (y : r.sumTotalSum) :
    r.sumTotalHorizontal (r.sumTotalHorizontal y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n x =>
    rw [← lof_eq_of Aᵐᵒᵖ, r.sumTotalHorizontal_lof n.down x, r.sumTotalHorizontal_lof,
      r.closedHom_diff_diff_apply, map_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]

private theorem directSum_differential_sumTotalHorizontal_add
    (y : r.sumTotalSum) :
    r.sumTotalSum.differential
        (r.sumTotalHorizontal y) +
      r.sumTotalHorizontal
        (r.sumTotalSum.differential
          y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, add_zero]
  | of n x =>
    rw [directSum_differential_of, ← lof_eq_of Aᵐᵒᵖ, ← lof_eq_of Aᵐᵒᵖ,
      r.sumTotalHorizontal_lof n.down x, r.sumTotalHorizontal_lof n.down, lof_eq_of Aᵐᵒᵖ,
      directSum_differential_of, ← lof_eq_of Aᵐᵒᵖ, ← map_add]
    simp only [shift_differential_apply, map_zsmul_unit, differential_closedHom]
    rw [negOnePow_neg_succ, ← Int.negOnePow_neg, Units.neg_smul, neg_add_cancel, map_zero]
  | add y z hy hz =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hy, hz, add_zero]

private theorem sumTotal_sq_eq (y : r.sumTotalSum) :
    let B := r.sumTotalSum
    (B.differential + r.sumTotalHorizontal.restrictScalars R)
      ((B.differential + r.sumTotalHorizontal.restrictScalars R) y) = op w • y := by
  intro B
  have hsq := B.isCurvedDGRightModule.sq_eq y
  have hcross := r.directSum_differential_sumTotalHorizontal_add y
  simp only [LinearMap.add_apply, LinearMap.restrictScalars_apply, map_add,
    r.sumTotalHorizontal_sumTotalHorizontal, add_zero]
  rw [add_assoc, add_comm (r.sumTotalHorizontal (B.differential y)), hcross, add_zero]
  exact hsq

/-- The **direct-sum totalization** `Tot^⊕(r)` of a right resolution `r`: carried by the direct
sum `⨁ₙ J_n[-n]`, with differential `(D x)_n = (-1)^n d_{J_n}(x_n) + δ_{n-1}(x_{n-1})`. -/
noncomputable def sumTotal : CurvedDGRightModuleCat.{u, u, u} h := by
  let B := r.sumTotalSum
  letI : DirectSum.Decomposition B.grading := B.decomposition
  letI : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece B.grading :=
    B.gradedSMul
  refine
    { carrier := B
      grading := B.grading
      differential := B.differential + r.sumTotalHorizontal.restrictScalars R
      isCurvedDGRightModule := ⟨?_, ?_, ?_⟩ }
  · rw [LinearMap.isHomogeneous_def]
    intro p y hy
    rw [LinearMap.add_apply]
    exact (B.grading (p + 1)).add_mem
      (B.isCurvedDGRightModule.isHomogeneous.map_mem hy) (r.sumTotalHorizontal_mem hy)
  · intro p y hy a
    rw [LinearMap.add_apply, LinearMap.add_apply, B.isCurvedDGRightModule.leibniz hy a,
      LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_smul, smul_add]
    abel
  · exact r.sumTotal_sq_eq

private noncomputable def sumTotalEquiv :
    r.sumTotal ≃ₗ[Aᵐᵒᵖ] r.sumTotalSum :=
  LinearEquiv.refl Aᵐᵒᵖ _

private theorem sumTotalEquiv_mem_iff (p : ℤ) (y : r.sumTotal) :
    y ∈ r.sumTotal.grading p ↔ r.sumTotalEquiv y ∈
      r.sumTotalSum.grading p :=
  Iff.rfl

private theorem sumTotalEquiv_differential (y : r.sumTotal) :
    r.sumTotalEquiv (r.sumTotal.differential y) =
      r.sumTotalSum.differential
          (r.sumTotalEquiv y) +
        r.sumTotalHorizontal (r.sumTotalEquiv y) :=
  rfl

/-- The inclusion `J_n →ₗ[Aᵐᵒᵖ] Tot^⊕(r)` of the `n`-th summand of the direct-sum totalization. -/
noncomputable def sumTotalLof (n : ℕ) : r.term n →ₗ[Aᵐᵒᵖ] r.sumTotal :=
  r.sumTotalEquiv.symm.toLinearMap.comp
    (lof Aᵐᵒᵖ (ULift.{u} ℕ) (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))) ⟨n⟩)

/-- The `n`-th component `Tot^⊕(r) →ₗ[Aᵐᵒᵖ] J_n` of the direct-sum totalization. -/
noncomputable def sumTotalComponent (n : ℕ) : r.sumTotal →ₗ[Aᵐᵒᵖ] r.term n :=
  (component Aᵐᵒᵖ (ULift.{u} ℕ) (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ)))
    ⟨n⟩).comp r.sumTotalEquiv.toLinearMap

private theorem sumTotalLof_eq (n : ℕ) (x : r.term n) :
    r.sumTotalEquiv (r.sumTotalLof n x) =
      lof Aᵐᵒᵖ (ULift.{u} ℕ) (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))) ⟨n⟩ x :=
  rfl

private theorem sumTotalComponent_eq (n : ℕ) (y : r.sumTotal) :
    r.sumTotalComponent n y =
      component Aᵐᵒᵖ (ULift.{u} ℕ) (fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ)))
        ⟨n⟩ (r.sumTotalEquiv y) :=
  rfl

/-- The `n`-th component of the `n`-th summand inclusion is the identity. -/
@[simp]
theorem sumTotalComponent_sumTotalLof_self (n : ℕ) (x : r.term n) :
    r.sumTotalComponent n (r.sumTotalLof n x) = x := by
  rw [sumTotalComponent_eq, sumTotalLof_eq, component.lof_self]

/-- The `m`-th component of the `n`-th summand inclusion vanishes for `m ≠ n`. -/
theorem sumTotalComponent_sumTotalLof_of_ne {m n : ℕ} (hmn : m ≠ n) (x : r.term n) :
    r.sumTotalComponent m (r.sumTotalLof n x) = 0 := by
  have hnm : (⟨n⟩ : ULift.{u} ℕ) ≠ ⟨m⟩ := by simpa [ULift.ext_iff] using hmn.symm
  rw [sumTotalComponent_eq, sumTotalLof_eq, component.of]
  simp only [hnm, ↓reduceDIte]

/-- Elements of `r.sumTotal` are determined by their components. -/
theorem sumTotal_ext {x y : r.sumTotal}
    (hxy : ∀ n : ℕ, r.sumTotalComponent n x = r.sumTotalComponent n y) : x = y := by
  apply r.sumTotalEquiv.injective
  exact ext_component Aᵐᵒᵖ fun ⟨n⟩ ↦ hxy n

/-- Induction principle for the direct-sum totalization: a property of its elements that holds
for `0`, for each element of each summand and is closed under addition holds everywhere. -/
@[elab_as_elim]
theorem sumTotal_induction {motive : r.sumTotal → Prop} (zero : motive 0)
    (lof : ∀ (n : ℕ) (x : r.term n), motive (r.sumTotalLof n x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : r.sumTotal) : motive y := by
  obtain ⟨z, rfl⟩ := r.sumTotalEquiv.symm.surjective y
  induction z using DirectSum.induction_on with
  | zero => simpa only [map_zero] using zero
  | of n x => exact lof n.down x
  | add a b ha hb => simpa only [map_add] using add _ _ ha hb

/-- Every element of the direct-sum totalization has only finitely many nonzero components:
they all vanish from some index on. -/
theorem exists_sumTotalComponent_eq_zero (y : r.sumTotal) :
    ∃ k, ∀ n, k ≤ n → r.sumTotalComponent n y = 0 := by
  induction y using r.sumTotal_induction with
  | zero => exact ⟨0, fun n _ ↦ map_zero _⟩
  | lof m x => exact ⟨m + 1, fun n hn ↦ r.sumTotalComponent_sumTotalLof_of_ne (by omega) x⟩
  | add x y hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact ⟨max k l, fun n hn ↦ by
      rw [map_add, hk n (le_of_max_le_left hn), hl n (le_of_max_le_right hn), add_zero]⟩

/-- Homogeneity in `r.sumTotal` is checked componentwise: the `n`-th component of an element of
degree `p` has degree `p - n` in `J_n`. -/
@[simp]
theorem mem_sumTotal_grading_iff (p : ℤ) (y : r.sumTotal) :
    y ∈ r.sumTotal.grading p ↔ ∀ n : ℕ, r.sumTotalComponent n y ∈ (r.term n).grading (p - n) := by
  rw [sumTotalEquiv_mem_iff, mem_directSum_grading_iff]
  refine ⟨fun hy n ↦ ?_, fun hy ⟨n⟩ ↦ ?_⟩
  · have hn := hy ⟨n⟩
    rw [shift_grading, ← sub_eq_add_neg] at hn
    exact hn
  · rw [shift_grading, ← sub_eq_add_neg]
    exact hy n

/-- An element of degree `p - n` in `J_n` has degree `p` in the direct-sum totalization. -/
theorem sumTotalLof_mem {p : ℤ} {n : ℕ} {x : r.term n} (hx : x ∈ (r.term n).grading (p - n)) :
    r.sumTotalLof n x ∈ r.sumTotal.grading p := by
  rw [mem_sumTotal_grading_iff]
  intro m
  by_cases hmn : m = n
  · subst hmn
    rwa [sumTotalComponent_sumTotalLof_self]
  · rw [r.sumTotalComponent_sumTotalLof_of_ne hmn]
    exact Submodule.zero_mem _

/-- The differential of `r.sumTotal` on the `n`-th summand: `D x = (-1)^n d x + δ_n x`. -/
@[simp]
theorem sumTotal_differential_sumTotalLof (n : ℕ) (x : r.term n) :
    r.sumTotal.differential (r.sumTotalLof n x) =
      r.sumTotalLof n ((n : ℤ).negOnePow • (r.term n).differential x) +
        r.sumTotalLof (n + 1) (closedHom (r.diff n) x) := by
  apply r.sumTotalEquiv.injective
  rw [sumTotalEquiv_differential, sumTotalLof_eq, map_add, sumTotalLof_eq, sumTotalLof_eq,
    r.sumTotalHorizontal_lof, lof_eq_of Aᵐᵒᵖ, directSum_differential_of, shift_differential_apply,
    Int.negOnePow_neg, ← lof_eq_of Aᵐᵒᵖ]

/-- The `0`-th component of the differential of `r.sumTotal`. -/
@[simp]
theorem sumTotalComponent_differential_zero (y : r.sumTotal) :
    r.sumTotalComponent 0 (r.sumTotal.differential y) =
      (r.term 0).differential (r.sumTotalComponent 0 y) := by
  induction y using r.sumTotal_induction with
  | zero => simp only [map_zero]
  | lof n x =>
    rw [sumTotal_differential_sumTotalLof, map_add,
      r.sumTotalComponent_sumTotalLof_of_ne (Nat.succ_ne_zero n).symm, add_zero]
    by_cases hn : n = 0
    · subst hn
      simp only [sumTotalComponent_sumTotalLof_self, Nat.cast_zero, Int.negOnePow_zero, one_smul]
    · rw [r.sumTotalComponent_sumTotalLof_of_ne (Ne.symm hn),
        r.sumTotalComponent_sumTotalLof_of_ne (Ne.symm hn), map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The `(n + 1)`-st component of the differential of `r.sumTotal`. -/
@[simp]
theorem sumTotalComponent_differential_succ (n : ℕ) (y : r.sumTotal) :
    r.sumTotalComponent (n + 1) (r.sumTotal.differential y) =
      ((n + 1 : ℕ) : ℤ).negOnePow • (r.term (n + 1)).differential
          (r.sumTotalComponent (n + 1) y) +
        closedHom (r.diff n) (r.sumTotalComponent n y) := by
  induction y using r.sumTotal_induction with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | lof m x =>
    rw [sumTotal_differential_sumTotalLof, map_add]
    by_cases hm : m = n
    · subst hm
      have h1 : m + 1 ≠ m := Nat.succ_ne_self m
      simp only [sumTotalComponent_sumTotalLof_self, r.sumTotalComponent_sumTotalLof_of_ne h1,
        map_zero, smul_zero, zero_add]
    · have h2 : n + 1 ≠ m + 1 := fun h ↦ hm (Nat.succ_injective h).symm
      have h3 : n ≠ m := Ne.symm hm
      simp only [r.sumTotalComponent_sumTotalLof_of_ne h2, r.sumTotalComponent_sumTotalLof_of_ne h3,
        map_zero, add_zero]
      by_cases hm1 : m = n + 1
      · subst hm1
        rw [sumTotalComponent_sumTotalLof_self, sumTotalComponent_sumTotalLof_self]
      · rw [r.sumTotalComponent_sumTotalLof_of_ne (Ne.symm hm1),
          r.sumTotalComponent_sumTotalLof_of_ne (Ne.symm hm1), map_zero, smul_zero]
  | add x y hx hy =>
    simp only [map_add, smul_add, hx, hy]
    abel

/-! ### The underlying graded module -/

/-- Forgetting the differential of `r.sumTotal` recovers the degreewise graded direct sum
`⨁ₙ toGradedModuleCat ((r.term n)[-n])`. -/
noncomputable def sumTotalToGradedIso :
    toGradedModuleCat r.sumTotal ≅
      GradedModuleCat.directSumObj fun n : ULift.{u} ℕ ↦
        toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ))) :=
  GradedModuleCat.isoMk r.sumTotalEquiv fun p y ↦ by
    -- `isoMk` states the grading condition on the forgetful objects. Its object equalities cannot
    -- rewrite this dependent predicate without a transport; reduce only those forgetful grading
    -- views to their `piece` form, which `toGradedModuleCat_piece` then rewrites.
    change y ∈ (toGradedModuleCat r.sumTotal).grading.piece p ↔
      r.sumTotalEquiv y ∈ (GradedModuleCat.directSumObj fun n : ULift.{u} ℕ ↦
        toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ)))).grading.piece p
    rw [toGradedModuleCat_piece, sumTotalEquiv_mem_iff, mem_directSum_grading_iff,
      InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
    simp only [toGradedModuleCat_piece]

/-- On elements, each component of `sumTotalToGradedIso.hom` is `sumTotalComponent`. -/
@[simp]
theorem sumTotalToGradedIso_hom_apply (y : toGradedModuleCat r.sumTotal) (n : ULift.{u} ℕ) :
    r.sumTotalToGradedIso.hom.hom y n = r.sumTotalComponent n.down y := by
  rw [sumTotalToGradedIso, GradedModuleCat.isoMk_hom_hom, sumTotalComponent_eq]
  -- The graded direct sum is indexed by the `toGradedModuleCat` views of the same carriers.
  exact apply_eq_component (R := Aᵐᵒᵖ)
    (M := fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))) _ _

/-- On elements, `sumTotalToGradedIso.inv` has the given components. -/
@[simp]
theorem sumTotalToGradedIso_inv_apply (n : ℕ)
    (y : GradedModuleCat.directSumObj fun k : ULift.{u} ℕ ↦
      toGradedModuleCat ((r.term k.down).shift (-(k.down : ℤ)))) :
    r.sumTotalComponent n (r.sumTotalToGradedIso.inv.hom y) = y ⟨n⟩ := by
  rw [sumTotalToGradedIso, GradedModuleCat.isoMk_inv_hom, sumTotalComponent_eq]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  -- The graded direct sum is indexed by the `toGradedModuleCat` views of the same carriers.
  exact (apply_eq_component (R := Aᵐᵒᵖ)
    (M := fun n : ULift.{u} ℕ ↦ (r.term n.down).shift (-(n.down : ℤ))) _ _).symm

/-- The underlying graded right module of `r.sumTotal` is isomorphic to the categorical coproduct
`∐ (fun n : ULift ℕ ↦ toGradedModuleCat ((r.term n.down)[-n.down]))`. -/
noncomputable def sumTotalToSigmaIso :
    toGradedModuleCat r.sumTotal ≅
      ∐ fun n : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ))) :=
  r.sumTotalToGradedIso ≪≫
    (colimit.isoColimitCocone
      ⟨GradedModuleCat.coproductCofan _, GradedModuleCat.coproductCofanIsColimit _⟩).symm

/-- Composing the `n`-th categorical coproduct injection with `sumTotalToSigmaIso.inv` gives the
`n`-th degreewise direct-sum injection composed with `sumTotalToGradedIso.inv`. -/
@[reassoc (attr := simp)]
theorem ι_sumTotalToSigmaIso_inv (n : ULift.{u} ℕ) :
    Sigma.ι (fun k : ULift.{u} ℕ ↦
        toGradedModuleCat ((r.term k.down).shift (-(k.down : ℤ)))) n ≫
        r.sumTotalToSigmaIso.inv =
      (GradedModuleCat.coproductCofan _).inj n ≫ r.sumTotalToGradedIso.inv := by
  rw [sumTotalToSigmaIso, Iso.trans_inv, Iso.symm_inv, colimit.isoColimitCocone_ι_hom_assoc]
  simp only [Cofan.inj]

/-- On elements, `sumTotalToSigmaIso.inv` sends the `n`-th categorical coproduct injection to the
`n`-th summand inclusion `sumTotalLof`. -/
@[simp]
theorem sumTotalToSigmaIso_inv_ι_apply (n : ULift.{u} ℕ)
    (x : toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ)))) :
    r.sumTotalToSigmaIso.inv.hom ((Sigma.ι (fun k : ULift.{u} ℕ ↦
        toGradedModuleCat ((r.term k.down).shift (-(k.down : ℤ)))) n).hom x) =
      r.sumTotalLof n.down x := by
  rw [← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, ι_sumTotalToSigmaIso_inv,
    GradedModuleCat.hom_comp, LinearMap.comp_apply, GradedModuleCat.hom_coproductCofan_inj]
  apply r.sumTotalEquiv.injective
  rw [sumTotalLof_eq, sumTotalToGradedIso, GradedModuleCat.isoMk_inv_hom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  -- Both sides are the same summand inclusion: the graded coproduct injection is indexed by the
  -- `toGradedModuleCat` views of the carriers of the summands of `sumTotalSum`.
  rfl

/-- The closed coaugmentation `K_0 ⟶ Tot^⊕(r)`, given by `ι_0` into the `0`-th summand. -/
private noncomputable def sumTotalCoaugZero :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.cosyzygy 0) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.sumTotal :=
  closedHomOf ((r.sumTotalLof 0).comp (closedHom (r.ι 0)))
    (fun p x hx ↦ r.sumTotalLof_mem (by
      simpa only [Nat.cast_zero, sub_zero] using closedHom_mem (r.ι 0) hx))
    (fun x ↦ by
      rw [LinearMap.comp_apply, sumTotal_differential_sumTotalLof, r.closedHom_diff_ι_apply,
        map_zero, add_zero, Nat.cast_zero, Int.negOnePow_zero, one_smul, differential_closedHom,
        LinearMap.comp_apply])

private theorem closedHom_sumTotalCoaugZero_apply (x : r.cosyzygy 0) :
    closedHom r.sumTotalCoaugZero x = r.sumTotalLof 0 (closedHom (r.ι 0) x) := by
  rw [sumTotalCoaugZero, closedHom_closedHomOf, LinearMap.comp_apply]

/-- The closed coaugmentation `M ⟶ Tot^⊕(r)` of a right resolution. -/
noncomputable def sumTotalCoaug :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.sumTotal :=
  r.cosyzygyZeroIso.inv ≫ r.sumTotalCoaugZero

/-- On elements, `sumTotalCoaug` applies the coaugmentation `M ⟶ J_0` followed by the inclusion of
the `0`-th summand. -/
@[simp]
theorem closedHom_sumTotalCoaug_apply (x : M) :
    closedHom r.sumTotalCoaug x = r.sumTotalLof 0 (closedHom r.coaug x) := by
  rw [sumTotalCoaug, closedHom_comp, LinearMap.comp_apply, closedHom_sumTotalCoaugZero_apply,
    closedHom_coaug_apply]

/-- The closed coaugmentation `M ⟶ Tot^⊕(r)` is injective on elements. -/
theorem closedHom_sumTotalCoaug_injective : Function.Injective (closedHom r.sumTotalCoaug) := by
  intro x y hxy
  apply r.closedHom_coaug_injective
  simpa only [closedHom_sumTotalCoaug_apply, sumTotalComponent_sumTotalLof_self] using
    congrArg (r.sumTotalComponent 0) hxy

/-- The closed coaugmentation `M ⟶ Tot^⊕(r)` of a right resolution is a monomorphism. -/
instance mono_sumTotalCoaug : Mono r.sumTotalCoaug :=
  (forgetDifferential (h := h)).mono_of_mono_map ((GradedModuleCat.mono_iff_injective _).2
    (by rw [forgetDifferential_map_hom]; exact r.closedHom_sumTotalCoaug_injective))


/-! ### Smart truncations and coacyclicity of `cone sumTotalCoaug` -/

section Telescope

private theorem sumTotalComponent_coaugZero_zero (x : r.cosyzygy 0) :
    r.sumTotalComponent 0 (closedHom r.sumTotalCoaugZero x) = closedHom (r.ι 0) x := by
  rw [closedHom_sumTotalCoaugZero_apply, sumTotalComponent_sumTotalLof_self]

private theorem sumTotalComponent_coaugZero_succ (n : ℕ) (x : r.cosyzygy 0) :
    r.sumTotalComponent (n + 1) (closedHom r.sumTotalCoaugZero x) = 0 := by
  rw [closedHom_sumTotalCoaugZero_apply,
    r.sumTotalComponent_sumTotalLof_of_ne (Nat.succ_ne_zero n)]

private theorem closedHom_π_sumTotalComponent_coaugZero (k : ℕ) (x : r.cosyzygy 0) :
    closedHom (r.π k) (r.sumTotalComponent k (closedHom r.sumTotalCoaugZero x)) = 0 := by
  cases k with
  | zero => rw [sumTotalComponent_coaugZero_zero, closedHom_π_ι_apply]
  | succ k => rw [sumTotalComponent_coaugZero_succ, map_zero]

private theorem closedHom_π_sumTotalComponent_differential (k : ℕ) (y : r.sumTotal) :
    closedHom (r.π k) (r.sumTotalComponent k (r.sumTotal.differential y)) =
      (k : ℤ).negOnePow • (r.cosyzygy (k + 1)).differential
        (closedHom (r.π k) (r.sumTotalComponent k y)) := by
  cases k with
  | zero =>
    rw [sumTotalComponent_differential_zero, ← differential_closedHom, Nat.cast_zero,
      Int.negOnePow_zero, one_smul]
  | succ k =>
    rw [sumTotalComponent_differential_succ, map_add, closedHom_diff_apply, closedHom_π_ι_apply,
      add_zero, map_zsmul_unit, ← differential_closedHom]

/-- The direct sum `⨁ₙ K_{n+1}[-(n+1)]` of the shifted cosyzygies. -/
private noncomputable abbrev cosyzygySum : CurvedDGRightModuleCat.{u, u, u} h :=
  directSum fun n : ULift.{u} ℕ ↦ (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ))

/-- The closed map `K_{n+1}[-(n+1)] ⟶ Tot^⊕(r)` given by `ι_{n+1}` into the `(n+1)`-st
summand. -/
private noncomputable def cosyzygyToSumTotal (n : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        ((r.cosyzygy (n + 1)).shift (-((n + 1 : ℕ) : ℤ))) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.sumTotal :=
  closedHomOf ((r.sumTotalLof (n + 1)).comp
      (closedHom (r.ι (n + 1)) : r.cosyzygy (n + 1) →ₗ[Aᵐᵒᵖ] r.term (n + 1)))
    (fun p x hx ↦ r.sumTotalLof_mem (by
      rw [shift_grading, ← sub_eq_add_neg] at hx
      exact closedHom_mem (r.ι (n + 1)) hx))
    (fun x ↦ by
      simp only [LinearMap.comp_apply, sumTotal_differential_sumTotalLof,
        r.closedHom_diff_ι_apply, map_zero, add_zero, shift_differential_apply,
        Int.negOnePow_neg, map_zsmul_unit, differential_closedHom])

/-- The closed map `⨁ₙ K_{n+1}[-(n+1)] ⟶ Tot^⊕(r)` assembling the maps `ι_{n+1}`. -/
private noncomputable def cosyzygySumToSumTotal :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.cosyzygySum ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.sumTotal :=
  closedDirectSumDesc fun n : ULift.{u} ℕ ↦ r.cosyzygyToSumTotal n.down

private theorem closedHom_cosyzygySumToSumTotal_lof (k : ℕ) (a : r.cosyzygy (k + 1)) :
    closedHom r.cosyzygySumToSumTotal
        (lof Aᵐᵒᵖ (ULift.{u} ℕ)
          (fun n : ULift.{u} ℕ ↦ (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ)))
          ⟨k⟩ a) =
      r.sumTotalLof (k + 1) (closedHom (r.ι (k + 1)) a) := by
  rw [cosyzygySumToSumTotal, closedHom_closedDirectSumDesc, toModule_lof, cosyzygyToSumTotal,
    closedHom_closedHomOf, LinearMap.comp_apply]

private theorem cosyzygySum_lof_mem {p : ℤ} {k : ℕ} {a : r.cosyzygy (k + 1)}
    (ha : a ∈ (r.cosyzygy (k + 1)).grading (p - k)) :
    lof Aᵐᵒᵖ (ULift.{u} ℕ)
        (fun n : ULift.{u} ℕ ↦ (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ))) ⟨k⟩ a ∈
      r.cosyzygySum.grading (p + 1) := by
  have ha' : a ∈ ((r.cosyzygy (k + 1)).shift (-((k + 1 : ℕ) : ℤ))).grading (p + 1) := by
    rwa [shift_grading, add_one_add_neg_succ]
  have hmem := closedHom_mem (closedDirectSumι
    (fun n : ULift.{u} ℕ ↦ (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ))) ⟨k⟩) ha'
  rwa [closedHom_closedDirectSumι] at hmem

/-- The projection `π_k(x_k)` of the `k`-th component, placed in the `k`-th summand of
`⨁ₙ K_{n+1}[-(n+1)]`. -/
private noncomputable def piLin (k : ℕ) : r.sumTotal →ₗ[Aᵐᵒᵖ] r.cosyzygySum :=
  (lof Aᵐᵒᵖ (ULift.{u} ℕ)
      (fun n : ULift.{u} ℕ ↦ (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ))) ⟨k⟩).comp
    ((closedHom (r.π k) : r.term k →ₗ[Aᵐᵒᵖ] r.cosyzygy (k + 1)).comp (r.sumTotalComponent k))

private theorem piLin_apply (k : ℕ) (y : r.sumTotal) :
    r.piLin k y = lof Aᵐᵒᵖ (ULift.{u} ℕ)
      (fun n : ULift.{u} ℕ ↦ (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ))) ⟨k⟩
        (closedHom (r.π k) (r.sumTotalComponent k y)) :=
  rfl

private theorem piLin_eq_zero_iff (k : ℕ) (y : r.sumTotal) :
    r.piLin k y = 0 ↔ closedHom (r.π k) (r.sumTotalComponent k y) = 0 := by
  rw [piLin_apply, lof_eq_of Aᵐᵒᵖ]
  exact ⟨fun hy ↦ DirectSum.of_injective (β := fun n : ULift.{u} ℕ ↦
    (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ))) ⟨k⟩ (hy.trans (map_zero _).symm),
    fun hy ↦ by rw [hy, map_zero]⟩

/-- The truncation `x ↦ ∑_{n > k} x_n` of an element of the direct-sum totalization. -/
private noncomputable def truncLin (k : ℕ) : r.sumTotal →ₗ[Aᵐᵒᵖ] r.sumTotal :=
  r.sumTotalEquiv.symm.toLinearMap.comp
    ((lmap fun n : ULift.{u} ℕ ↦ if k < n.down then LinearMap.id else 0).comp
      r.sumTotalEquiv.toLinearMap)

private theorem sumTotalComponent_truncLin (k n : ℕ) (y : r.sumTotal) :
    r.sumTotalComponent n (r.truncLin k y) =
      if k < n then r.sumTotalComponent n y else 0 := by
  rw [sumTotalComponent_eq, sumTotalComponent_eq]
  simp only [truncLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, ← apply_eq_component, lmap_apply]
  split_ifs <;> rfl

private theorem truncLin_eq_zero_iff (k : ℕ) (y : r.sumTotal) :
    r.truncLin k y = 0 ↔ ∀ n, k < n → r.sumTotalComponent n y = 0 := by
  refine ⟨fun hy n hn ↦ ?_, fun hy ↦ r.sumTotal_ext fun n ↦ ?_⟩
  · simpa only [sumTotalComponent_truncLin, hn, ↓reduceIte, map_zero] using
      congrArg (r.sumTotalComponent n) hy
  · rw [sumTotalComponent_truncLin, map_zero]
    split_ifs with hn
    · exact hy n hn
    · rfl

private theorem truncLin_mem {p : ℤ} (k : ℕ) {y : r.sumTotal} (hy : y ∈ r.sumTotal.grading p) :
    r.truncLin k y ∈ r.sumTotal.grading p := by
  rw [mem_sumTotal_grading_iff] at hy ⊢
  intro n
  rw [sumTotalComponent_truncLin]
  split_ifs
  · exact hy n
  · exact Submodule.zero_mem _


private theorem cosyzygySum_differential_lof (k : ℕ) (a : r.cosyzygy (k + 1)) :
    r.cosyzygySum.differential (lof Aᵐᵒᵖ (ULift.{u} ℕ)
        (fun n : ULift.{u} ℕ ↦ (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ))) ⟨k⟩ a) =
      -lof Aᵐᵒᵖ (ULift.{u} ℕ)
        (fun n : ULift.{u} ℕ ↦ (r.cosyzygy (n.down + 1)).shift (-((n.down + 1 : ℕ) : ℤ))) ⟨k⟩
        ((k : ℤ).negOnePow • (r.cosyzygy (k + 1)).differential a) := by
  rw [lof_eq_of Aᵐᵒᵖ, directSum_differential_of, ← lof_eq_of Aᵐᵒᵖ, ← map_neg,
    shift_differential_apply, negOnePow_neg_succ, Units.neg_smul]

private theorem truncMap_differential_snd (k : ℕ) (x : r.cosyzygy 0) (y : r.sumTotal) :
    closedHom r.cosyzygySumToSumTotal (r.piLin k y) + r.sumTotal.differential (r.truncLin k y) =
      r.truncLin k (closedHom r.sumTotalCoaugZero x + r.sumTotal.differential y) := by
  apply r.sumTotal_ext
  intro n
  rw [piLin_apply, closedHom_cosyzygySumToSumTotal_lof]
  cases n with
  | zero =>
    have h0 : (0 : ℕ) ≠ k + 1 := (Nat.succ_ne_zero k).symm
    simp only [map_add, sumTotalComponent_differential_zero, sumTotalComponent_truncLin,
      r.sumTotalComponent_sumTotalLof_of_ne h0, Nat.not_lt_zero, ↓reduceIte, map_zero, zero_add]
  | succ n =>
    simp only [map_add, sumTotalComponent_differential_succ, sumTotalComponent_truncLin,
      sumTotalComponent_coaugZero_succ]
    rcases lt_trichotomy n k with hnk | rfl | hkn
    · have h1 : n + 1 ≠ k + 1 := by omega
      have h2 : ¬k < n + 1 := by omega
      have h3 : ¬k < n := by omega
      simp only [r.sumTotalComponent_sumTotalLof_of_ne h1, h2, h3, ↓reduceIte, map_zero,
        smul_zero, add_zero]
    · have h1 : n < n + 1 := by omega
      have h2 : ¬n < n := by omega
      simp only [sumTotalComponent_sumTotalLof_self, h1, h2, ↓reduceIte, map_zero, add_zero,
        closedHom_diff_apply]
      abel
    · have h1 : n + 1 ≠ k + 1 := by omega
      have h2 : k < n + 1 := by omega
      simp only [r.sumTotalComponent_sumTotalLof_of_ne h1, h2, hkn, ↓reduceIte, zero_add]

private noncomputable def truncMapLin (k : ℕ) :
    cone r.sumTotalCoaugZero →ₗ[Aᵐᵒᵖ] cone r.cosyzygySumToSumTotal :=
  ((r.piLin k).comp (LinearMap.snd Aᵐᵒᵖ (r.cosyzygy 0) r.sumTotal)).prod
    ((r.truncLin k).comp (LinearMap.snd Aᵐᵒᵖ (r.cosyzygy 0) r.sumTotal))

private theorem truncMapLin_apply (k : ℕ) (u : cone r.sumTotalCoaugZero) :
    r.truncMapLin k u = (r.piLin k u.2, r.truncLin k u.2) :=
  rfl

/-- The closed map `cone(K_0 ⟶ Tot^⊕(r)) ⟶ cone(⨁ₙ K_{n+1}[-(n+1)] ⟶ Tot^⊕(r))` sending `(x, y)`
to `(π_k(y_k), ∑_{n > k} y_n)`. Its kernel is the `k`-th smart truncation of
`cone(K_0 ⟶ Tot^⊕(r))`. -/
private noncomputable def truncMap (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone r.sumTotalCoaugZero) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone r.cosyzygySumToSumTotal) :=
  closedHomOf (r.truncMapLin k)
    (fun p u hu ↦ by
      rw [cone_grading, Submodule.mem_prod] at hu ⊢
      rw [truncMapLin_apply]
      refine ⟨?_, r.truncLin_mem k hu.2⟩
      exact r.cosyzygySum_lof_mem
        (closedHom_mem (r.π k) ((r.mem_sumTotal_grading_iff p u.2).1 hu.2 k)))
    (fun u ↦ by
      rw [truncMapLin_apply, truncMapLin_apply, cone_differential_apply, cone_differential_apply]
      refine Prod.ext ?_ (r.truncMap_differential_snd k u.1 u.2)
      simp only [piLin_apply, map_add, closedHom_π_sumTotalComponent_coaugZero,
        closedHom_π_sumTotalComponent_differential, cosyzygySum_differential_lof, neg_neg,
        map_zero, zero_add])

private theorem closedHom_truncMap_apply (k : ℕ) (u : cone r.sumTotalCoaugZero) :
    closedHom (r.truncMap k) u = (r.piLin k u.2, r.truncLin k u.2) := by
  rw [truncMap, closedHom_closedHomOf, truncMapLin_apply]

private theorem truncMap_eq_zero_iff (k : ℕ) (u : cone r.sumTotalCoaugZero) :
    closedHom (r.truncMap k) u = 0 ↔
      closedHom (r.π k) (r.sumTotalComponent k u.2) = 0 ∧
        ∀ n, k < n → r.sumTotalComponent n u.2 = 0 := by
  rw [closedHom_truncMap_apply, Prod.mk_eq_zero, piLin_eq_zero_iff, truncLin_eq_zero_iff]


private theorem truncMap_succ_eq_zero {k : ℕ} {u : cone r.sumTotalCoaugZero}
    (hu : closedHom (r.truncMap k) u = 0) : closedHom (r.truncMap (k + 1)) u = 0 := by
  rw [truncMap_eq_zero_iff] at hu ⊢
  refine ⟨?_, fun n hn ↦ hu.2 n (by omega)⟩
  rw [hu.2 (k + 1) (Nat.lt_succ_self k), map_zero]

private theorem exists_truncMap_eq_zero (u : cone r.sumTotalCoaugZero) :
    ∃ k, closedHom (r.truncMap k) u = 0 := by
  obtain ⟨k, hk⟩ := r.exists_sumTotalComponent_eq_zero u.2
  refine ⟨k, (r.truncMap_eq_zero_iff k u).2 ⟨?_, fun n hn ↦ hk n hn.le⟩⟩
  rw [hk k le_rfl, map_zero]

/-- The `k`-th smart truncation `F_k ⊆ cone(K_0 ⟶ Tot^⊕(r))`: the elements `(x, y)` with
`π_k(y_k) = 0` and `y_n = 0` for `n > k`. -/
private noncomputable abbrev truncObj (k : ℕ) : CurvedDGRightModuleCat.{u, u, u} h :=
  kernelObj (r.truncMap k)

/-- An element of the cone lying in the `k`-th smart truncation, as an element of `F_k`. -/
private noncomputable def truncMk (k : ℕ) (u : cone r.sumTotalCoaugZero)
    (hu : closedHom (r.truncMap k) u = 0) : r.truncObj k :=
  (kernelEquiv (r.truncMap k)).symm ⟨u, hu⟩

private theorem closedHom_kernelι_truncMk (k : ℕ) (u : cone r.sumTotalCoaugZero)
    (hu : closedHom (r.truncMap k) u = 0) :
    closedHom (kernelι (r.truncMap k)) (r.truncMk k u hu) = u := by
  rw [truncMk, closedHom_kernelι_kernelEquiv_symm]

private theorem truncMap_kernelι_apply (k : ℕ) (c : r.truncObj k) :
    closedHom (r.truncMap k) (closedHom (kernelι (r.truncMap k)) c) = 0 :=
  closedHom_apply_eq_zero_of_comp_eq_zero (kernelι_comp _) c

private theorem closedHom_π_sumTotalComponent_kernelι (k : ℕ) (c : r.truncObj k) :
    closedHom (r.π k) (r.sumTotalComponent k (closedHom (kernelι (r.truncMap k)) c).2) = 0 :=
  ((r.truncMap_eq_zero_iff k _).1 (r.truncMap_kernelι_apply k c)).1

private theorem sumTotalComponent_kernelι_eq_zero_of_lt {k n : ℕ} (hn : k < n)
    (c : r.truncObj k) :
    r.sumTotalComponent n (closedHom (kernelι (r.truncMap k)) c).2 = 0 :=
  ((r.truncMap_eq_zero_iff k _).1 (r.truncMap_kernelι_apply k c)).2 n hn

private theorem kernelι_comp_truncMap_succ (k : ℕ) :
    kernelι (r.truncMap k) ≫ r.truncMap (k + 1) = 0 := by
  apply closedHom_ext
  intro c
  rw [closedHom_comp, LinearMap.comp_apply, closedHom_zero, LinearMap.zero_apply]
  exact r.truncMap_succ_eq_zero (r.truncMap_kernelι_apply k c)

/-- The inclusion `F_k ⟶ F_{k+1}` of smart truncations. -/
private noncomputable def truncIncl (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj k) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj (k + 1)) :=
  kernelLift (r.truncMap (k + 1)) (kernelι (r.truncMap k)) (r.kernelι_comp_truncMap_succ k)

private theorem truncIncl_comp_kernelι (k : ℕ) :
    r.truncIncl k ≫ kernelι (r.truncMap (k + 1)) = kernelι (r.truncMap k) :=
  kernelLift_kernelι _ _ _

private theorem closedHom_kernelι_truncIncl_apply (k : ℕ) (c : r.truncObj k) :
    closedHom (kernelι (r.truncMap (k + 1))) (closedHom (r.truncIncl k) c) =
      closedHom (kernelι (r.truncMap k)) c :=
  closedHom_kernelι_kernelLift_apply _ _ _ c

/-- The direct sum `⨁ₖ F_k` of all smart truncations, the middle and first term of the telescope
sequence. -/
private noncomputable abbrev telescope : CurvedDGRightModuleCat.{u, u, u} h :=
  directSum fun k : ULift.{u} ℕ ↦ r.truncObj k.down

/-- The `k`-th component `⨁ₖ F_k →ₗ[Aᵐᵒᵖ] F_k`. -/
private noncomputable abbrev telComp (k : ℕ) : r.telescope →ₗ[Aᵐᵒᵖ] r.truncObj k :=
  component Aᵐᵒᵖ (ULift.{u} ℕ) (fun k : ULift.{u} ℕ ↦ r.truncObj k.down) ⟨k⟩

/-- The `k`-th summand inclusion `F_k →ₗ[Aᵐᵒᵖ] ⨁ₖ F_k`. -/
private noncomputable abbrev telLof (k : ℕ) : r.truncObj k →ₗ[Aᵐᵒᵖ] r.telescope :=
  lof Aᵐᵒᵖ (ULift.{u} ℕ) (fun k : ULift.{u} ℕ ↦ r.truncObj k.down) ⟨k⟩

private theorem telComp_telLof_of_ne {j k : ℕ} (hjk : j ≠ k) (c : r.truncObj k) :
    r.telComp j (r.telLof k c) = 0 := by
  have hkj : (⟨k⟩ : ULift.{u} ℕ) ≠ ⟨j⟩ := by simpa [ULift.ext_iff] using hjk.symm
  dsimp only [telComp, telLof]
  rw [component.of]
  simp only [hkj, ↓reduceDIte]

/-- The difference map `x_k ↦ x_k - ι_k(x_k)` of the telescope `⨁ₖ F_k ⟶ ⨁ₖ F_k`. -/
private noncomputable def telDiff :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.telescope ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.telescope :=
  closedDirectSumDesc fun k : ULift.{u} ℕ ↦
    closedDirectSumι (fun k : ULift.{u} ℕ ↦ r.truncObj k.down) k -
      r.truncIncl k.down ≫ closedDirectSumι (fun k : ULift.{u} ℕ ↦ r.truncObj k.down) ⟨k.down + 1⟩

/-- The sum map `⨁ₖ F_k ⟶ cone(K_0 ⟶ Tot^⊕(r))` of the inclusions of the smart truncations. -/
private noncomputable def telSum :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.telescope ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone r.sumTotalCoaugZero) :=
  closedDirectSumDesc fun k : ULift.{u} ℕ ↦ kernelι (r.truncMap k.down)

private theorem closedHom_telDiff_telLof (k : ℕ) (c : r.truncObj k) :
    closedHom r.telDiff (r.telLof k c) =
      r.telLof k c - r.telLof (k + 1) (closedHom (r.truncIncl k) c) := by
  rw [telDiff, closedHom_closedDirectSumDesc, toModule_lof, closedHom_sub, LinearMap.sub_apply,
    closedHom_comp, LinearMap.comp_apply, closedHom_closedDirectSumι,
    closedHom_closedDirectSumι]

private theorem closedHom_telSum_telLof (k : ℕ) (c : r.truncObj k) :
    closedHom r.telSum (r.telLof k c) = closedHom (kernelι (r.truncMap k)) c := by
  rw [telSum, closedHom_closedDirectSumDesc, toModule_lof]

private theorem telDiff_comp_telSum : r.telDiff ≫ r.telSum = 0 := by
  refine closedDirectSum_hom_ext _ fun k ↦ ?_
  rw [telDiff, closedDirectSumι_desc_assoc, Preadditive.sub_comp, Category.assoc, telSum,
    closedDirectSumι_desc, closedDirectSumι_desc, truncIncl_comp_kernelι, sub_self,
    Limits.comp_zero]

private theorem telescope_induction {motive : r.telescope → Prop} (zero : motive 0)
    (lof : ∀ (k : ℕ) (c : r.truncObj k), motive (r.telLof k c))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : r.telescope) : motive x := by
  induction x using DirectSum.induction_on with
  | zero => exact zero
  | of k c =>
    obtain ⟨k⟩ := k
    rw [← lof_eq_of Aᵐᵒᵖ]
    exact lof k c
  | add x y hx hy => exact add x y hx hy

private theorem telComp_telDiff_zero (x : r.telescope) :
    r.telComp 0 (closedHom r.telDiff x) = r.telComp 0 x := by
  induction x using r.telescope_induction with
  | zero => simp only [map_zero]
  | lof k c =>
    rw [closedHom_telDiff_telLof, map_sub, r.telComp_telLof_of_ne (Nat.succ_ne_zero k).symm,
      sub_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem telComp_telDiff_succ (j : ℕ) (x : r.telescope) :
    r.telComp (j + 1) (closedHom r.telDiff x) =
      r.telComp (j + 1) x - closedHom (r.truncIncl j) (r.telComp j x) := by
  induction x using r.telescope_induction with
  | zero => simp only [map_zero, sub_zero]
  | lof k c =>
    rw [closedHom_telDiff_telLof, map_sub]
    by_cases hjk : j = k
    · subst hjk
      rw [r.telComp_telLof_of_ne (Nat.succ_ne_self j), telComp, telComp, telLof, telLof,
        component.lof_self, component.lof_self]
    · rw [r.telComp_telLof_of_ne hjk, map_zero, sub_zero]
      by_cases hjk' : j + 1 = k
      · subst hjk'
        rw [r.telComp_telLof_of_ne (Nat.succ_ne_self (j + 1)).symm, sub_zero]
      · rw [r.telComp_telLof_of_ne hjk', r.telComp_telLof_of_ne (by omega), sub_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]; abel

private theorem closedHom_telDiff_injective : Function.Injective (closedHom r.telDiff) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hcomp : ∀ k, r.telComp k x = 0 := by
    intro k
    induction k with
    | zero => rw [← telComp_telDiff_zero, hx, map_zero]
    | succ k ih =>
      have h := r.telComp_telDiff_succ k x
      rw [hx, map_zero, ih, map_zero, sub_zero] at h
      exact h.symm
  exact ext_component Aᵐᵒᵖ fun ⟨k⟩ ↦ (hcomp k).trans (map_zero _).symm

private theorem closedHom_telSum_surjective : Function.Surjective (closedHom r.telSum) := by
  intro u
  obtain ⟨k, hk⟩ := r.exists_truncMap_eq_zero u
  exact ⟨r.telLof k (r.truncMk k u hk), by
    rw [closedHom_telSum_telLof, closedHom_kernelι_truncMk]⟩

/-- An element of a smart truncation `F_j` is congruent, modulo the image of the telescope
difference map, to its image in any later truncation `F_k`. -/
private theorem exists_telLof_sub_mem_range {j : ℕ} (c : r.truncObj j) {k : ℕ} (hjk : j ≤ k) :
    ∃ c' : r.truncObj k, closedHom (kernelι (r.truncMap k)) c' =
        closedHom (kernelι (r.truncMap j)) c ∧
      r.telLof j c - r.telLof k c' ∈ LinearMap.range (closedHom r.telDiff) := by
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨c, rfl, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | succ k _ ih =>
    obtain ⟨c', hc', hmem⟩ := ih
    refine ⟨closedHom (r.truncIncl k) c', by rw [closedHom_kernelι_truncIncl_apply, hc'], ?_⟩
    have hsplit : r.telLof j c - r.telLof (k + 1) (closedHom (r.truncIncl k) c') =
        (r.telLof j c - r.telLof k c') +
          (r.telLof k c' - r.telLof (k + 1) (closedHom (r.truncIncl k) c')) := by
      abel
    rw [hsplit, ← r.closedHom_telDiff_telLof k c']
    exact Submodule.add_mem _ hmem (LinearMap.mem_range_self _ _)

/-- Every element of the telescope is congruent, modulo the image of the difference map, to an
element of a single smart truncation with the same image in the cone. -/
private theorem exists_telLof_eq (x : r.telescope) :
    ∃ (k : ℕ) (c : r.truncObj k), closedHom (kernelι (r.truncMap k)) c = closedHom r.telSum x ∧
      x - r.telLof k c ∈ LinearMap.range (closedHom r.telDiff) := by
  induction x using r.telescope_induction with
  | zero => exact ⟨0, 0, by simp only [map_zero], by
      rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩
  | lof k c =>
    exact ⟨k, c, (r.closedHom_telSum_telLof k c).symm, by
      rw [sub_self]; exact Submodule.zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨k, c, hc, hxc⟩ := hx
    obtain ⟨l, e, he, hye⟩ := hy
    obtain ⟨c', hc', hcc'⟩ := r.exists_telLof_sub_mem_range c (le_max_left k l)
    obtain ⟨e', he', hee'⟩ := r.exists_telLof_sub_mem_range e (le_max_right k l)
    refine ⟨max k l, c' + e', by rw [map_add, map_add, hc', he', hc, he], ?_⟩
    convert Submodule.add_mem _ (Submodule.add_mem _ hxc hcc') (Submodule.add_mem _ hye hee')
      using 1
    rw [map_add]
    abel

private theorem exact_telDiff_telSum :
    Function.Exact (closedHom r.telDiff) (closedHom r.telSum) := by
  intro x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨k, c, hc, hxc⟩ := r.exists_telLof_eq x
    rw [hx] at hc
    have hc0 : c = 0 := closedHom_kernelι_injective _ (hc.trans (map_zero _).symm)
    rwa [hc0, map_zero, sub_zero] at hxc
  · rintro ⟨y, rfl⟩
    exact closedHom_apply_eq_zero_of_comp_eq_zero r.telDiff_comp_telSum y

/-- The telescope sequence `0 ⟶ ⨁ₖ F_k ⟶ ⨁ₖ F_k ⟶ cone(K_0 ⟶ Tot^⊕(r)) ⟶ 0` is short exact in
the closed abelian category of curved right modules. -/
private theorem telescope_shortExact :
    (ShortComplex.mk r.telDiff r.telSum r.telDiff_comp_telSum).ShortExact :=
  shortExact_iff.2 ⟨r.closedHom_telDiff_injective, r.closedHom_telSum_surjective,
    r.exact_telDiff_telSum⟩


/-- The corestriction `K_k ⟶ ker π_k` of `ι_k`, an isomorphism by exactness. -/
private noncomputable def cosyzygyToKernel (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.cosyzygy k) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (kernelObj (r.π k)) :=
  kernelLift (r.π k) (r.ι k) (r.ι_comp_π k)

private theorem closedHom_kernelι_cosyzygyToKernel_apply (k : ℕ) (a : r.cosyzygy k) :
    closedHom (kernelι (r.π k)) (closedHom (r.cosyzygyToKernel k) a) = closedHom (r.ι k) a :=
  closedHom_kernelι_kernelLift_apply _ _ _ a

private instance isIso_cosyzygyToKernel (k : ℕ) : IsIso (r.cosyzygyToKernel k) := by
  refine isIso_of_bijective _ ⟨fun a b hab ↦ r.closedHom_ι_injective k ?_, fun b ↦ ?_⟩
  · rw [← closedHom_kernelι_cosyzygyToKernel_apply, hab, closedHom_kernelι_cosyzygyToKernel_apply]
  · obtain ⟨a, ha⟩ := (r.exact_ι_π k (closedHom (kernelι (r.π k)) b)).1
      (closedHom_apply_eq_zero_of_comp_eq_zero (kernelι_comp _) b)
    exact ⟨a, closedHom_kernelι_injective _ (by rw [closedHom_kernelι_cosyzygyToKernel_apply, ha])⟩

/-- The shifted isomorphism `K_k[-k] ⟶ (ker π_k)[-k]`. -/
private noncomputable abbrev cosyzygyToKernelShift (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ))) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        ((kernelObj (r.π k)).shift (-(k : ℤ))) :=
  (closedShiftFunctor (-(k : ℤ))).map (r.cosyzygyToKernel k)

/-- The contractible curved module `cone(K_k[-k] ⟶ (ker π_k)[-k])`, isomorphic to the quotient of
consecutive smart truncations. -/
private noncomputable abbrev truncGap (k : ℕ) : CurvedDGRightModuleCat.{u, u, u} h :=
  cone (r.cosyzygyToKernelShift k)

private theorem isZero_homotopy_truncGap (k : ℕ) :
    IsZero (DGHomotopyCategory.of R (r.truncGap k)) :=
  isZero_homotopy_cone_isIso _


/-- The top component `F_k →ₗ[Aᵐᵒᵖ] ker π_k` of the `k`-th smart truncation, sending `(x, y)` to
`y_k`. -/
private noncomputable def truncTopLin (k : ℕ) : r.truncObj k →ₗ[Aᵐᵒᵖ] kernelObj (r.π k) :=
  (kernelEquiv (r.π k)).symm.toLinearMap.comp
    (LinearMap.codRestrict (LinearMap.ker (closedHom (r.π k)))
      ((r.sumTotalComponent k).comp ((LinearMap.snd Aᵐᵒᵖ (r.cosyzygy 0) r.sumTotal).comp
        (closedHom (kernelι (r.truncMap k)))))
      (r.closedHom_π_sumTotalComponent_kernelι k))

private theorem closedHom_kernelι_truncTopLin (k : ℕ) (c : r.truncObj k) :
    closedHom (kernelι (r.π k)) (r.truncTopLin k c) =
      r.sumTotalComponent k (closedHom (kernelι (r.truncMap k)) c).2 :=
  closedHom_kernelι_kernelEquiv_symm _ _

private theorem closedHom_kernelι_truncTopLin_truncMk (k : ℕ) (u : cone r.sumTotalCoaugZero)
    (hu : closedHom (r.truncMap k) u = 0) :
    closedHom (kernelι (r.π k)) (r.truncTopLin k (r.truncMk k u hu)) =
      r.sumTotalComponent k u.2 := by
  rw [closedHom_kernelι_truncTopLin, closedHom_kernelι_truncMk]

/-- The top component of an element of degree `p` of `F_k` has degree `p` in `(ker π_k)[-k]`. -/
private theorem truncTopLin_mem {p : ℤ} (k : ℕ) {c : r.truncObj k}
    (hc : c ∈ (r.truncObj k).grading p) :
    r.truncTopLin k c ∈ ((kernelObj (r.π k)).shift (-(k : ℤ))).grading p := by
  have hu := closedHom_mem (kernelι (r.truncMap k)) hc
  rw [cone_grading, Submodule.mem_prod, mem_sumTotal_grading_iff] at hu
  have hmem := hu.2 k
  rw [← closedHom_kernelι_truncTopLin, sub_eq_add_neg, hom_kernelι] at hmem
  rwa [shift_grading, mem_kernelObj_grading_iff]

/-- The top component of the differential of an element of `F_k`, computed in the cone. -/
private theorem closedHom_kernelι_truncTopLin_differential (k : ℕ) (c : r.truncObj k) :
    closedHom (kernelι (r.π k)) (r.truncTopLin k ((r.truncObj k).differential c)) =
      r.sumTotalComponent k
          (closedHom r.sumTotalCoaugZero (closedHom (kernelι (r.truncMap k)) c).1) +
        r.sumTotalComponent k
          (r.sumTotal.differential (closedHom (kernelι (r.truncMap k)) c).2) := by
  rw [closedHom_kernelι_truncTopLin, ← differential_closedHom, cone_differential_apply, map_add]

private theorem truncGap_differential_fst (k : ℕ) (v : r.truncGap k) :
    ((r.truncGap k).differential v).1 =
      -((-(k : ℤ)).negOnePow • (r.cosyzygy k).differential v.1) := by
  rw [cone_differential_apply, shift_differential_apply]

private theorem closedHom_kernelι_truncGap_differential_snd (k : ℕ) (v : r.truncGap k) :
    closedHom (kernelι (r.π k)) ((r.truncGap k).differential v).2 =
      closedHom (r.ι k) v.1 +
        (-(k : ℤ)).negOnePow • (r.term k).differential (closedHom (kernelι (r.π k)) v.2) := by
  rw [cone_differential_apply, map_add, closedHom_closedShiftFunctor_map,
    closedHom_kernelι_cosyzygyToKernel_apply, shift_differential_apply, map_zsmul_unit,
    ← differential_closedHom]

/-- The underlying map of the quotient `F_{k+1} ⟶ F_{k+1} / F_k`, sending `(x, y)` to
`(π_k(y_k), y_{k+1})`. -/
private noncomputable def truncQuotLin (k : ℕ) :
    r.truncObj (k + 1) →ₗ[Aᵐᵒᵖ] r.truncGap (k + 1) :=
  ((closedHom (r.π k) : r.term k →ₗ[Aᵐᵒᵖ] r.cosyzygy (k + 1)).comp
      ((r.sumTotalComponent k).comp ((LinearMap.snd Aᵐᵒᵖ (r.cosyzygy 0) r.sumTotal).comp
        (closedHom (kernelι (r.truncMap (k + 1))))))).prod
    (r.truncTopLin (k + 1))

private theorem truncQuotLin_fst (k : ℕ) (c : r.truncObj (k + 1)) :
    (r.truncQuotLin k c).1 = closedHom (r.π k)
      (r.sumTotalComponent k (closedHom (kernelι (r.truncMap (k + 1))) c).2) :=
  rfl

private theorem truncQuotLin_snd (k : ℕ) (c : r.truncObj (k + 1)) :
    (r.truncQuotLin k c).2 = r.truncTopLin (k + 1) c :=
  rfl

/-- The closed quotient map `F_{k+1} ⟶ cone(K_{k+1}[-(k+1)] ⟶ (ker π_{k+1})[-(k+1)])` with kernel
`F_k`. -/
private noncomputable def truncQuot (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj (k + 1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncGap (k + 1)) :=
  closedHomOf (r.truncQuotLin k)
    (fun p c hc ↦ by
      rw [cone_grading, Submodule.mem_prod]
      refine ⟨?_, r.truncTopLin_mem (k + 1) hc⟩
      have hu := closedHom_mem (kernelι (r.truncMap (k + 1))) hc
      rw [cone_grading, Submodule.mem_prod, mem_sumTotal_grading_iff] at hu
      rw [truncQuotLin_fst, shift_grading, add_one_add_neg_succ]
      exact closedHom_mem (r.π k) (hu.2 k))
    (fun c ↦ by
      apply Prod.ext
      · rw [truncGap_differential_fst, truncQuotLin_fst, truncQuotLin_fst,
          ← differential_closedHom]
        simp only [cone_differential_apply, map_add, closedHom_π_sumTotalComponent_coaugZero,
          closedHom_π_sumTotalComponent_differential, zero_add, negOnePow_neg_succ,
          Units.neg_smul, neg_neg]
      · apply closedHom_kernelι_injective
        rw [closedHom_kernelι_truncGap_differential_snd, truncQuotLin_snd, truncQuotLin_snd,
          closedHom_kernelι_truncTopLin_differential]
        simp only [closedHom_kernelι_truncTopLin, sumTotalComponent_coaugZero_succ, zero_add,
          sumTotalComponent_differential_succ, closedHom_diff_apply, truncQuotLin_fst,
          Int.negOnePow_neg]
        abel)

private theorem closedHom_truncQuot_apply (k : ℕ) (c : r.truncObj (k + 1)) :
    closedHom (r.truncQuot k) c = r.truncQuotLin k c := by
  rw [truncQuot, closedHom_closedHomOf]

private theorem truncIncl_comp_truncQuot (k : ℕ) : r.truncIncl k ≫ r.truncQuot k = 0 := by
  apply closedHom_ext
  intro c
  rw [closedHom_comp, LinearMap.comp_apply, closedHom_truncQuot_apply, closedHom_zero,
    LinearMap.zero_apply]
  apply Prod.ext
  · rw [truncQuotLin_fst, closedHom_kernelι_truncIncl_apply]
    exact r.closedHom_π_sumTotalComponent_kernelι k c
  · apply closedHom_kernelι_injective
    rw [truncQuotLin_snd, closedHom_kernelι_truncTopLin, closedHom_kernelι_truncIncl_apply,
      r.sumTotalComponent_kernelι_eq_zero_of_lt (Nat.lt_succ_self k), Prod.snd_zero, map_zero]

/-- Consecutive smart truncations fit into a short exact sequence
`0 ⟶ F_k ⟶ F_{k+1} ⟶ cone(K_{k+1}[-(k+1)] ⟶ (ker π_{k+1})[-(k+1)]) ⟶ 0`. -/
private theorem truncQuot_shortExact (k : ℕ) :
    (ShortComplex.mk (r.truncIncl k) (r.truncQuot k)
      (r.truncIncl_comp_truncQuot k)).ShortExact := by
  refine shortExact_iff.2 ⟨fun c₁ c₂ hc ↦ ?_, fun ab ↦ ?_, fun c ↦ ⟨fun hc ↦ ?_, ?_⟩⟩
  · dsimp only at hc
    apply closedHom_kernelι_injective
    have h := congrArg (closedHom (kernelι (r.truncMap (k + 1)))) hc
    rwa [closedHom_kernelι_truncIncl_apply, closedHom_kernelι_truncIncl_apply] at h
  · obtain ⟨a, b⟩ := ab
    obtain ⟨y, hy⟩ := r.closedHom_π_surjective k a
    let u : cone r.sumTotalCoaugZero :=
      (0, r.sumTotalLof k y + r.sumTotalLof (k + 1) (closedHom (kernelι (r.π (k + 1))) b))
    have hk1 : k ≠ k + 1 := (Nat.succ_ne_self k).symm
    have hu : closedHom (r.truncMap (k + 1)) u = 0 := by
      refine (r.truncMap_eq_zero_iff (k + 1) u).2 ⟨?_, fun n hn ↦ ?_⟩
      · rw [map_add, r.sumTotalComponent_sumTotalLof_of_ne hk1.symm,
          sumTotalComponent_sumTotalLof_self, zero_add]
        exact closedHom_apply_eq_zero_of_comp_eq_zero (kernelι_comp _) b
      · rw [map_add, r.sumTotalComponent_sumTotalLof_of_ne (by omega),
          r.sumTotalComponent_sumTotalLof_of_ne (by omega), add_zero]
    refine ⟨r.truncMk (k + 1) u hu, ?_⟩
    rw [closedHom_truncQuot_apply]
    apply Prod.ext
    · rw [truncQuotLin_fst, closedHom_kernelι_truncMk, map_add,
        sumTotalComponent_sumTotalLof_self, r.sumTotalComponent_sumTotalLof_of_ne hk1, add_zero,
        hy]
    · apply closedHom_kernelι_injective
      rw [truncQuotLin_snd, closedHom_kernelι_truncTopLin_truncMk, map_add,
        r.sumTotalComponent_sumTotalLof_of_ne hk1.symm, sumTotalComponent_sumTotalLof_self,
        zero_add]
  · rw [closedHom_truncQuot_apply] at hc
    set v := closedHom (kernelι (r.truncMap (k + 1))) c with hv
    have h1 : closedHom (r.π k) (r.sumTotalComponent k v.2) = 0 := by
      rw [hv, ← truncQuotLin_fst, hc, Prod.fst_zero]
    have h2 : r.sumTotalComponent (k + 1) v.2 = 0 := by
      rw [hv, ← closedHom_kernelι_truncTopLin, ← truncQuotLin_snd, hc, Prod.snd_zero, map_zero]
    have hvk : closedHom (r.truncMap k) v = 0 := by
      refine (r.truncMap_eq_zero_iff k v).2 ⟨h1, fun n hn ↦ ?_⟩
      rcases Nat.lt_or_ge (k + 1) n with hn' | hn'
      · exact r.sumTotalComponent_kernelι_eq_zero_of_lt hn' c
      · obtain rfl : n = k + 1 := by omega
        exact h2
    refine ⟨r.truncMk k v hvk, closedHom_kernelι_injective _ ?_⟩
    rw [closedHom_kernelι_truncIncl_apply, closedHom_kernelι_truncMk]
  · rintro ⟨c₀, rfl⟩
    exact closedHom_apply_eq_zero_of_comp_eq_zero (r.truncIncl_comp_truncQuot k) c₀

/-- The underlying map of the identification of the `0`-th smart truncation with
`cone(K_0 ⟶ ker π_0)`, sending `(x, y)` to `(x, y_0)`. -/
private noncomputable def truncQuotZeroLin : r.truncObj 0 →ₗ[Aᵐᵒᵖ] r.truncGap 0 :=
  ((LinearMap.fst Aᵐᵒᵖ (r.cosyzygy 0) r.sumTotal).comp
      (closedHom (kernelι (r.truncMap 0)))).prod
    (r.truncTopLin 0)

private theorem truncQuotZeroLin_fst (c : r.truncObj 0) :
    (r.truncQuotZeroLin c).1 = (closedHom (kernelι (r.truncMap 0)) c).1 :=
  rfl

private theorem truncQuotZeroLin_snd (c : r.truncObj 0) :
    (r.truncQuotZeroLin c).2 = r.truncTopLin 0 c :=
  rfl

/-- The closed identification of the `0`-th smart truncation with `cone(K_0 ⟶ ker π_0)`. -/
private noncomputable def truncQuotZero :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj 0) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncGap 0) :=
  closedHomOf r.truncQuotZeroLin
    (fun p c hc ↦ by
      rw [cone_grading, Submodule.mem_prod]
      refine ⟨?_, r.truncTopLin_mem 0 hc⟩
      have hu := closedHom_mem (kernelι (r.truncMap 0)) hc
      rw [cone_grading, Submodule.mem_prod] at hu
      rw [truncQuotZeroLin_fst, shift_grading, Nat.cast_zero, neg_zero, add_zero]
      exact hu.1)
    (fun c ↦ by
      apply Prod.ext
      · rw [truncGap_differential_fst, truncQuotZeroLin_fst, truncQuotZeroLin_fst,
          ← differential_closedHom, cone_differential_apply]
        simp only [Nat.cast_zero, neg_zero, Int.negOnePow_zero, one_smul]
      · apply closedHom_kernelι_injective
        rw [closedHom_kernelι_truncGap_differential_snd, truncQuotZeroLin_snd,
          truncQuotZeroLin_snd, closedHom_kernelι_truncTopLin_differential]
        simp only [closedHom_kernelι_truncTopLin, sumTotalComponent_coaugZero_zero,
          sumTotalComponent_differential_zero, truncQuotZeroLin_fst, Nat.cast_zero, neg_zero,
          Int.negOnePow_zero, one_smul])

private theorem closedHom_truncQuotZero_apply (c : r.truncObj 0) :
    closedHom r.truncQuotZero c = r.truncQuotZeroLin c := by
  rw [truncQuotZero, closedHom_closedHomOf]

private instance isIso_truncQuotZero : IsIso r.truncQuotZero := by
  refine isIso_of_bijective _ ⟨fun c₁ c₂ hc ↦ ?_, fun ab ↦ ?_⟩
  · rw [closedHom_truncQuotZero_apply, closedHom_truncQuotZero_apply] at hc
    apply closedHom_kernelι_injective
    refine Prod.ext ?_ (r.sumTotal_ext fun n ↦ ?_)
    · rw [← truncQuotZeroLin_fst, ← truncQuotZeroLin_fst, hc]
    · cases n with
      | zero =>
        rw [← closedHom_kernelι_truncTopLin, ← closedHom_kernelι_truncTopLin,
          ← truncQuotZeroLin_snd, ← truncQuotZeroLin_snd, hc]
      | succ n =>
        rw [r.sumTotalComponent_kernelι_eq_zero_of_lt n.succ_pos c₁,
          r.sumTotalComponent_kernelι_eq_zero_of_lt n.succ_pos c₂]
  · obtain ⟨a, b⟩ := ab
    let u : cone r.sumTotalCoaugZero := (a, r.sumTotalLof 0 (closedHom (kernelι (r.π 0)) b))
    have hu : closedHom (r.truncMap 0) u = 0 := by
      refine (r.truncMap_eq_zero_iff 0 u).2 ⟨?_, fun n hn ↦ ?_⟩
      · rw [sumTotalComponent_sumTotalLof_self]
        exact closedHom_apply_eq_zero_of_comp_eq_zero (kernelι_comp _) b
      · exact r.sumTotalComponent_sumTotalLof_of_ne (by omega) _
    refine ⟨r.truncMk 0 u hu, ?_⟩
    rw [closedHom_truncQuotZero_apply]
    apply Prod.ext
    · rw [truncQuotZeroLin_fst, closedHom_kernelι_truncMk]
    · apply closedHom_kernelι_injective
      rw [truncQuotZeroLin_snd, closedHom_kernelι_truncTopLin_truncMk,
        sumTotalComponent_sumTotalLof_self]

/-- Every smart truncation `F_k` is coacyclic: `F_0` is contractible, and `F_{k+1}` is an
extension of the contractible quotient `F_{k+1} / F_k` by `F_k`. -/
private theorem coacyclic_truncObj (k : ℕ) :
    coacyclic R h (DGHomotopyCategory.of R (r.truncObj k)) := by
  induction k with
  | zero =>
    exact (coacyclic R h).prop_of_isZero ((r.isZero_homotopy_truncGap 0).of_iso
      (asIso ((dgClosedToHomotopy R).map r.truncQuotZero)))
  | succ k ih =>
    exact prop_X₂_of_shortExact (coacyclic R h) (totalizations_le_coacyclic R h)
      (r.truncQuot_shortExact k) ih ((coacyclic R h).prop_of_isZero (r.isZero_homotopy_truncGap _))

/-- The mapping cone of `sumTotalCoaugZero : K_0 ⟶ r.sumTotal` is coacyclic. -/
private theorem coacyclic_cone_sumTotalCoaugZero :
    coacyclic R h (DGHomotopyCategory.of R (cone r.sumTotalCoaugZero)) := by
  have hT : coacyclic R h (DGHomotopyCategory.of R r.telescope) :=
    (coacyclic R h).prop_of_isColimit
      (homotopyDirectSumCofanIsColimit (fun k : ULift.{u} ℕ ↦ r.truncObj k.down))
      (fun ⟨k⟩ ↦ r.coacyclic_truncObj k.down)
  exact prop_X₃_of_shortExact (coacyclic R h) (totalizations_le_coacyclic R h)
    r.telescope_shortExact hT hT

end Telescope

/-- **Coacyclicity of the direct-sum totalization.** For any right resolution `r` of a curved
right module `M`, the mapping cone of the closed coaugmentation `r.sumTotalCoaug : M ⟶ Tot^⊕(r)`
is coacyclic. -/
theorem coacyclic_cone_sumTotalCoaug :
    coacyclic R h (DGHomotopyCategory.of R (cone r.sumTotalCoaug)) :=
  cone_comp_mem_of_isTriangulated (coacyclic R h) r.cosyzygyZeroIso.inv r.sumTotalCoaugZero
    ((coacyclic R h).prop_of_isZero (isZero_homotopy_cone_isIso _))
    r.coacyclic_cone_sumTotalCoaugZero

end RightResolution

end TauCeti.CurvedDGRightModuleCat
