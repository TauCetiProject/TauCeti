/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.CoprodTotal.Basic

/-!
# Coacyclicity of the coproduct totalization augmentation

This file proves Positselski's coacyclicity theorem for the mapping cone of the closed augmentation
`M ⟶ Tot^∐(r)` of a right resolution `r` of a curved DG right module `M`.

Dual to Positselski's Milnor-tower argument for product totalizations, we build inductively a
sequence of partial totalizations `G_k` with closed maps `q_k : G_k[-1] ⟶ K_k[-k]` and finite
truncations `F_k = cone(q_k)` linked by closed inclusions `t_k : F_k ⟶ F_{k+1}`. Each transition
has contractible cokernel `cone(𝟙 (K_{k+1}[-(k+1)]))`, so every `F_k` is coacyclic by induction on
`k`. Assembling the truncations into the direct-sum telescope short exact sequence
`0 ⟶ ⨁ₖ F_k ⟶ ⨁ₖ F_k ⟶ cone(aug) ⟶ 0` in the closed abelian category yields coacyclicity of
`cone(aug)` from closure of `coacyclic` under countable coproducts and cokernels of monomorphisms.

## Main results

* `TauCeti.CurvedDGRightModuleCat.RightResolution.coacyclic_cone_coprodTotalAug`: the mapping cone
  of the augmentation `M ⟶ Tot^∐(r)` of any right resolution is coacyclic.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Section 3.6.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.6 and Theorem 7.9(a).
* The Tau Ceti contributors, `TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.ProdTotal`,
  for the dualized partial-totalization and truncation construction.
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

namespace RightResolution

variable {M : CurvedDGRightModuleCat.{u, u, u} h} (r : RightResolution M)

/-! ### Direct-sum telescope and coacyclicity of `cone coprodTotalAug` -/

section Telescope

private theorem shift_zero_differential_apply (N : CurvedDGRightModuleCat.{u, u, u} h)
    (x : N) : (N.shift 0).differential x = N.differential x := by
  rw [shift_differential_apply, Int.negOnePow_zero, one_smul]

private theorem shift_one_differential_apply (N : CurvedDGRightModuleCat.{u, u, u} h)
    (x : N) : (N.shift 1).differential x = -N.differential x := by
  rw [shift_differential_apply, Int.negOnePow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_zsmul]

private theorem shift_neg_one_differential_apply (N : CurvedDGRightModuleCat.{u, u, u} h)
    (x : N) : (N.shift (-1)).differential x = -N.differential x := by
  rw [shift_differential_apply, Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def,
    Units.val_neg, Units.val_one, neg_one_zsmul]

private noncomputable def partialMapZero :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (((r.cosyzygy 0).shift 1).shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        ((r.cosyzygy 0).shift (-(0 : ℕ) : ℤ)) :=
  (closedIsoOf (M := ((r.cosyzygy 0).shift 1).shift (-1))
    (N := (r.cosyzygy 0).shift (-(0 : ℕ) : ℤ)) (LinearEquiv.refl Aᵐᵒᵖ (r.cosyzygy 0))
    (fun p x ↦ by
      simp only [shift_grading, Nat.cast_zero, neg_zero, add_zero, neg_add_cancel_right]
      -- `shift` preserves the underlying carrier and `LinearEquiv.refl` is the identity.
      rfl)
    (fun x ↦ by
      rw [Nat.cast_zero, neg_zero, shift_zero_differential_apply,
        shift_neg_one_differential_apply, shift_one_differential_apply, neg_neg]
      -- `LinearEquiv.refl` is the identity on the shared carrier of `shift`.
      rfl)).hom

private theorem partialMapZero_isIso : IsIso r.partialMapZero := by
  dsimp only [partialMapZero]
  infer_instance

private theorem closedHom_partialMapZero_apply (x : r.cosyzygy 0) :
    closedHom r.partialMapZero x = x := by
  dsimp only [partialMapZero]
  rw [closedHom_closedIsoOf_hom, LinearEquiv.refl_toLinearMap, LinearMap.id_apply]

/-- The shifted inclusion `ι_k[-k] : K_k[-k] ⟶ I_k[-k]` in the closed category. -/
private noncomputable abbrev shiftedι (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ))) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.term k).shift (-(k : ℤ))) :=
  (closedShiftFunctor (h := h) (-(k : ℤ))).map (r.ι k)

private noncomputable def partialMapSuccLin (k : ℕ) (G : CurvedDGRightModuleCat.{u, u, u} h)
    (q : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (G.shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ)))) :
    (cone (q ≫ r.shiftedι k)).shift (-1) →ₗ[Aᵐᵒᵖ]
      (r.cosyzygy (k + 1)).shift (-((k + 1 : ℕ) : ℤ)) :=
  (closedHom (r.π k) : (r.term k).carrier →ₗ[Aᵐᵒᵖ] (r.cosyzygy (k + 1)).carrier).comp
    (LinearMap.snd Aᵐᵒᵖ (G.shift (-1)) ((r.term k).shift (-(k : ℤ))))

private theorem partialMapSuccLin_apply (k : ℕ) (G : CurvedDGRightModuleCat.{u, u, u} h)
    (q : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (G.shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ))))
    (x : (cone (q ≫ r.shiftedι k)).shift (-1)) :
    r.partialMapSuccLin k G q x = closedHom (r.π k) x.2 :=
  rfl

private theorem partialMapSuccLin_mem (k : ℕ) (G : CurvedDGRightModuleCat.{u, u, u} h)
    (q : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (G.shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ))))
    {p : ℤ} {x : (cone (q ≫ r.shiftedι k)).shift (-1)}
    (hx : x ∈ ((cone (q ≫ r.shiftedι k)).shift (-1)).grading p) :
    r.partialMapSuccLin k G q x ∈
      ((r.cosyzygy (k + 1)).shift (-((k + 1 : ℕ) : ℤ))).grading p := by
  rw [shift_grading, cone_grading, Submodule.mem_prod, shift_grading, shift_grading] at hx
  rw [shift_grading, partialMapSuccLin, LinearMap.comp_apply, LinearMap.snd_apply]
  have heq : p + -1 + -(k : ℤ) = p + -((k + 1 : ℕ) : ℤ) := by push_cast; omega
  exact heq ▸ closedHom_mem (r.π k) hx.2

private theorem partialMapSuccLin_differential (k : ℕ) (G : CurvedDGRightModuleCat.{u, u, u} h)
    (q : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (G.shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ))))
    (x : (cone (q ≫ r.shiftedι k)).shift (-1)) :
    ((r.cosyzygy (k + 1)).shift (-((k + 1 : ℕ) : ℤ))).differential
        (r.partialMapSuccLin k G q x) =
      r.partialMapSuccLin k G q
        (((cone (q ≫ r.shiftedι k)).shift (-1)).differential x) := by
  simp only [r.partialMapSuccLin_apply]
  rw [shift_differential_apply, shift_neg_one_differential_apply, cone_differential_apply]
  -- Negation on `cone` acts componentwise by `rfl`, unlike `Prod.instNeg`.
  have hsnd_neg (u : cone (q ≫ r.shiftedι k)) :
      ((-u : cone (q ≫ r.shiftedι k)).2 : ((r.term k).shift (-(k : ℤ)))) = -u.2 := rfl
  simp only [hsnd_neg, map_neg, map_add, shift_differential_apply, closedHom_comp,
    LinearMap.comp_apply, closedHom_closedShiftFunctor_map, r.closedHom_π_ι_apply,
    Nat.cast_add, Nat.cast_one, neg_add_rev, Int.negOnePow_add, Int.negOnePow_neg,
    Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_mul,
    neg_zsmul, one_smul, map_zsmul, differential_closedHom, neg_zero, add_zero]

private noncomputable def partialMapSucc (k : ℕ) (G : CurvedDGRightModuleCat.{u, u, u} h)
    (q : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (G.shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ)))) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((cone (q ≫ r.shiftedι k)).shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        ((r.cosyzygy (k + 1)).shift (-((k + 1 : ℕ) : ℤ))) :=
  closedHomOf (r.partialMapSuccLin k G q)
    (fun _ _ hx ↦ r.partialMapSuccLin_mem k G q hx)
    (fun x ↦ r.partialMapSuccLin_differential k G q x)

/-- Recursive construction of the partial totalization `G_k` together with the connecting closed
morphism `q_k : G_k[-1] ⟶ K_k[-k]`:
* `G_0 = K_0[1]` with `q_0 : K_0[1][-1] ≅ K_0`;
* `G_{k+1} = cone(q_k ≫ ι_k[-k])` with `q_{k+1}(g, y_k) = π_k(y_k)`. -/
private noncomputable def partialData :
    (k : ℕ) →
      Σ G : CurvedDGRightModuleCat.{u, u, u} h,
        ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (G.shift (-1)) ⟶
          ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ)))
  | 0 => ⟨(r.cosyzygy 0).shift 1, r.partialMapZero⟩
  | k + 1 =>
      let prev := partialData k
      ⟨cone (prev.2 ≫ r.shiftedι k), r.partialMapSucc k prev.1 prev.2⟩

private noncomputable abbrev partialObj (k : ℕ) : CurvedDGRightModuleCat.{u, u, u} h :=
  (r.partialData k).fst

private noncomputable abbrev partialMap (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.partialObj k).shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.cosyzygy k).shift (-(k : ℤ))) :=
  (r.partialData k).snd

private noncomputable abbrev partialStep (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.partialObj k).shift (-1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((r.term k).shift (-(k : ℤ))) :=
  r.partialMap k ≫ r.shiftedι k

private theorem partialObj_zero_eq : r.partialObj 0 = (r.cosyzygy 0).shift 1 := rfl

private theorem partialMap_zero : r.partialMap 0 = r.partialMapZero := rfl

private theorem partialObj_succ_eq (k : ℕ) : r.partialObj (k + 1) = cone (r.partialStep k) := rfl

private noncomputable def partialFst (k : ℕ) :
    r.partialObj (k + 1) →ₗ[Aᵐᵒᵖ] (r.partialObj k).shift (-1) :=
  LinearMap.fst Aᵐᵒᵖ ((r.partialObj k).shift (-1)) ((r.term k).shift (-(k : ℤ)))

private noncomputable def partialSnd (k : ℕ) :
    r.partialObj (k + 1) →ₗ[Aᵐᵒᵖ] (r.term k).shift (-(k : ℤ)) :=
  LinearMap.snd Aᵐᵒᵖ ((r.partialObj k).shift (-1)) ((r.term k).shift (-(k : ℤ)))

private noncomputable def partialInl (k : ℕ) :
    (r.partialObj k).shift (-1) →ₗ[Aᵐᵒᵖ] r.partialObj (k + 1) :=
  LinearMap.inl Aᵐᵒᵖ ((r.partialObj k).shift (-1)) ((r.term k).shift (-(k : ℤ)))

private noncomputable def partialInr (k : ℕ) :
    (r.term k).shift (-(k : ℤ)) →ₗ[Aᵐᵒᵖ] r.partialObj (k + 1) :=
  LinearMap.inr Aᵐᵒᵖ ((r.partialObj k).shift (-1)) ((r.term k).shift (-(k : ℤ)))

private noncomputable def partialMk (k : ℕ) (g : r.partialObj k) (y : r.term k) :
    r.partialObj (k + 1) :=
  (g, y)

private theorem partialFst_partialMk (k : ℕ) (g : r.partialObj k) (y : r.term k) :
    r.partialFst k (r.partialMk k g y) = g := rfl

private theorem partialSnd_partialMk (k : ℕ) (g : r.partialObj k) (y : r.term k) :
    r.partialSnd k (r.partialMk k g y) = y := rfl

private theorem partialInl_apply (k : ℕ) (g : r.partialObj k) :
    r.partialInl k g = r.partialMk k g 0 := rfl

private theorem partialInr_apply (k : ℕ) (y : r.term k) :
    r.partialInr k y = r.partialMk k 0 y := rfl

private theorem partial_ext (k : ℕ) {a b : r.partialObj (k + 1)}
    (h1 : r.partialFst k a = r.partialFst k b) (h2 : r.partialSnd k a = r.partialSnd k b) :
    a = b :=
  Prod.ext h1 h2

private theorem partialMk_eq_add (k : ℕ) (g : r.partialObj k) (y : r.term k) :
    r.partialMk k g y = r.partialInl k g + r.partialInr k y := by
  rw [partialInl_apply, partialInr_apply]
  exact r.partial_ext k (add_zero g).symm (zero_add y).symm

private theorem partialMk_eta (k : ℕ) (a : r.partialObj (k + 1)) :
    r.partialMk k (r.partialFst k a) (r.partialSnd k a) = a :=
  r.partial_ext k rfl rfl

private theorem mem_partialObj_succ_grading_iff (k : ℕ) (p : ℤ) (a : r.partialObj (k + 1)) :
    a ∈ (r.partialObj (k + 1)).grading p ↔
      r.partialFst k a ∈ (r.partialObj k).grading p ∧
        r.partialSnd k a ∈ (r.term k).grading (p + -(k : ℤ)) := by
  -- Unfold `partialObj (k + 1)` to `cone (r.partialStep k)` while preserving `a`.
  let a' : cone (r.partialStep k) := a
  change a' ∈ (cone (r.partialStep k)).grading p ↔ _
  rw [cone_grading, Submodule.mem_prod, shift_grading, shift_grading]
  simp only [add_neg_cancel_right]
  -- `partialFst k` and `partialSnd k` are `Prod.fst` and `Prod.snd` on the `cone` carrier.
  rfl

private theorem partialFst_differential (k : ℕ) (a : r.partialObj (k + 1)) :
    r.partialFst k ((r.partialObj (k + 1)).differential a) =
      (r.partialObj k).differential (r.partialFst k a) := by
  let a' : cone (r.partialStep k) := a
  have h1 := congrArg Prod.fst (cone_differential_apply (f := r.partialStep k) a')
  rw [shift_neg_one_differential_apply, neg_neg] at h1
  exact h1

private theorem partialSnd_differential (k : ℕ) (a : r.partialObj (k + 1)) :
    r.partialSnd k ((r.partialObj (k + 1)).differential a) =
      closedHom (r.ι k) (closedHom (r.partialMap k) (r.partialFst k a)) +
        (-(k : ℤ)).negOnePow • (r.term k).differential (r.partialSnd k a) := by
  let a' : cone (r.partialStep k) := a
  have h2 := congrArg Prod.snd (cone_differential_apply (f := r.partialStep k) a')
  dsimp only [partialStep] at h2
  rw [closedHom_comp, LinearMap.comp_apply, closedHom_closedShiftFunctor_map,
    shift_differential_apply] at h2
  exact h2

private theorem closedHom_partialMap_succ (k : ℕ) (a : r.partialObj (k + 1)) :
    closedHom (r.partialMap (k + 1)) a = closedHom (r.π k) (r.partialSnd k a) := by
  -- Unfold `partialData (k + 1)` to `partialMapSucc` on `(cone _).shift (-1)`.
  let a' : (cone (r.partialStep k)).shift (-1) := a
  change closedHom (r.partialMapSucc k (r.partialObj k) (r.partialMap k)) a' =
    closedHom (r.π k) (r.partialSnd k a)
  dsimp only [partialMapSucc]
  rw [closedHom_closedHomOf, r.partialMapSuccLin_apply]
  -- `partialSnd k a` is `a'.2` on the `cone` product carrier.
  rfl

/-- The `k`-th finite truncation `F_k = cone(q_k)` in the direct-sum telescope of
`cone(coprodTotalAugZero)`. -/
private noncomputable abbrev truncObj (k : ℕ) : CurvedDGRightModuleCat.{u, u, u} h :=
  cone (r.partialMap k)

private noncomputable def truncTransitionLin (k : ℕ) :
    r.truncObj k →ₗ[Aᵐᵒᵖ] r.truncObj (k + 1) :=
  (LinearMap.inl Aᵐᵒᵖ ((r.partialObj (k + 1)).shift (-1))
      ((r.cosyzygy (k + 1)).shift (-((k + 1 : ℕ) : ℤ)))).comp
    ((r.partialInl k).comp
        (LinearMap.fst Aᵐᵒᵖ ((r.partialObj k).shift (-1)) ((r.cosyzygy k).shift (-(k : ℤ)))) +
      ((r.partialInr k).comp
          (closedHom (r.ι k) : (r.cosyzygy k).carrier →ₗ[Aᵐᵒᵖ] (r.term k).carrier)).comp
        (LinearMap.snd Aᵐᵒᵖ ((r.partialObj k).shift (-1)) ((r.cosyzygy k).shift (-(k : ℤ)))))

private theorem truncTransitionLin_apply (k : ℕ) (x : r.truncObj k) :
    r.truncTransitionLin k x =
      (r.partialMk k x.1 (closedHom (r.ι k) x.2), (0 : r.cosyzygy (k + 1))) := by
  dsimp only [truncTransitionLin]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inl_apply, ← r.partialMk_eq_add]
  -- `LinearMap.fst`/`snd` on `truncObj k = cone (r.partialMap k)` reduce to `x.1`/`x.2`.
  rfl

/-- The closed transition morphism `t_k : F_k ⟶ F_{k+1}`, sending `(g, w_k)` to
`((g, ι_k(w_k)), 0)`. -/
private noncomputable def truncTransition (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj k) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj (k + 1)) :=
  closedHomOf (r.truncTransitionLin k)
    (fun p ⟨g, w⟩ hx ↦ by
      rw [cone_grading, Submodule.mem_prod, shift_grading, shift_grading,
        add_neg_cancel_right] at hx
      rw [r.truncTransitionLin_apply, cone_grading, Submodule.mem_prod, shift_grading,
        add_neg_cancel_right, r.mem_partialObj_succ_grading_iff, r.partialFst_partialMk,
        r.partialSnd_partialMk]
      exact ⟨⟨hx.1, closedHom_mem (r.ι k) hx.2⟩, Submodule.zero_mem _⟩)
    (fun x ↦ by
      rw [r.truncTransitionLin_apply, r.truncTransitionLin_apply, cone_differential_apply,
        cone_differential_apply]
      simp only [shift_neg_one_differential_apply, neg_neg]
      simp only [shift_differential_apply, r.closedHom_partialMap_succ, r.partialSnd_partialMk,
        r.closedHom_π_ι_apply, map_zero, add_zero, map_add]
      refine Prod.ext (r.partial_ext k ?_ ?_) rfl
      · rw [r.partialFst_differential, r.partialFst_partialMk, r.partialFst_partialMk]
      · rw [r.partialSnd_differential, r.partialFst_partialMk, r.partialSnd_partialMk,
          r.partialSnd_partialMk, differential_closedHom, Units.smul_def, Int.negOnePow_neg,
          Units.smul_def, map_zsmul])

private theorem closedHom_truncTransition_apply (k : ℕ) (g : r.partialObj k)
    (w : r.cosyzygy k) :
    closedHom (r.truncTransition k) ((g, w) : r.truncObj k) =
      (r.partialMk k g (closedHom (r.ι k) w), (0 : r.cosyzygy (k + 1))) := by
  dsimp only [truncTransition]
  rw [closedHom_closedHomOf, r.truncTransitionLin_apply]

/-- The closed projection `F_{k+1} ⟶ cone(𝟙 (K_{k+1}[-(k+1)]))` identifying the cokernel of
`truncTransition k`. -/
private noncomputable def truncCokernelMap (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj (k + 1)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        (cone (𝟙 (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
          ((r.cosyzygy (k + 1)).shift (-((k + 1 : ℕ) : ℤ)))))) :=
  coneMap (r.partialMap (k + 1)) (𝟙 _) (r.partialMap (k + 1)) (𝟙 _) 0 (by intro x; simp)

private theorem closedHom_truncCokernelMap_apply (k : ℕ)
    (p : r.partialObj (k + 1)) (b : r.cosyzygy (k + 1)) :
    closedHom (r.truncCokernelMap k) ((p, b) : r.truncObj (k + 1)) =
      (closedHom (r.π k) (r.partialSnd k p), b) := by
  have hmap := closedHom_coneMap_apply (f := r.partialMap (k + 1)) (g := 𝟙 _)
    (a := r.partialMap (k + 1)) (b := 𝟙 _) (k := 0) (hsq := by intro x; simp) (p, b)
  dsimp only [truncCokernelMap]
  rw [hmap]
  simp only [r.closedHom_partialMap_succ, closedHom_id, LinearMap.id_apply,
    Submodule.coe_zero, LinearMap.zero_apply, add_zero]

private theorem truncTransition_comp_truncCokernelMap (k : ℕ) :
    r.truncTransition k ≫ r.truncCokernelMap k = 0 := by
  apply closedHom_ext; rintro ⟨g, w⟩
  rw [closedHom_comp, LinearMap.comp_apply, closedHom_zero, LinearMap.zero_apply,
    r.closedHom_truncTransition_apply, r.closedHom_truncCokernelMap_apply,
    r.partialSnd_partialMk, r.closedHom_π_ι_apply]
  -- Zero in `cone (𝟙 _)` is `(0, 0)` on the `Prod` carrier.
  rfl

/-- Each transition `t_k : F_k ⟶ F_{k+1}` has contractible cokernel
`cone(𝟙 (K_{k+1}[-(k+1)]))`. -/
private theorem truncTransition_shortExact (k : ℕ) :
    (ShortComplex.mk (r.truncTransition k) (r.truncCokernelMap k)
      (r.truncTransition_comp_truncCokernelMap k)).ShortExact := by
  refine shortExact_iff.2 ⟨?_, ?_, ?_⟩
  · rintro ⟨g₁, w₁⟩ ⟨g₂, w₂⟩ hz
    dsimp only [ShortComplex.mk] at hz
    rw [r.closedHom_truncTransition_apply, r.closedHom_truncTransition_apply] at hz
    have hfst := congrArg Prod.fst hz
    have hg : g₁ = g₂ := by
      simpa only [r.partialFst_partialMk] using congrArg (r.partialFst k) hfst
    have hw : w₁ = w₂ := by
      apply r.closedHom_ι_injective k
      simpa only [r.partialSnd_partialMk] using congrArg (r.partialSnd k) hfst
    exact Prod.ext hg hw
  · rintro ⟨a, b⟩
    obtain ⟨y, hy⟩ := r.closedHom_π_surjective k a
    refine ⟨(r.partialMk k 0 y, b), ?_⟩
    dsimp only [ShortComplex.mk]
    rw [r.closedHom_truncCokernelMap_apply, r.partialSnd_partialMk, hy]
  · rintro ⟨p, b⟩
    dsimp only [ShortComplex.mk]
    rw [r.closedHom_truncCokernelMap_apply]
    constructor
    · intro hz
      have hπ : closedHom (r.π k) (r.partialSnd k p) = 0 := congrArg Prod.fst hz
      have hb : b = 0 := congrArg Prod.snd hz
      obtain ⟨w, hw⟩ := (r.exact_ι_π k (r.partialSnd k p)).1 hπ
      refine ⟨(r.partialFst k p, w), ?_⟩
      rw [r.closedHom_truncTransition_apply, hw, r.partialMk_eta, hb]
    · rintro ⟨⟨g', w'⟩, hw⟩
      have h0 := closedHom_apply_eq_zero_of_comp_eq_zero
        (r.truncTransition_comp_truncCokernelMap k) (g', w')
      rw [hw] at h0
      simpa only [r.closedHom_truncCokernelMap_apply] using h0

/-- Every truncation `F_k` in the direct-sum telescope is coacyclic. -/
private theorem coacyclic_truncObj (k : ℕ) :
    coacyclic R h (DGHomotopyCategory.of R (r.truncObj k)) := by
  induction k with
  | zero =>
    have : IsIso (r.partialMap 0) := r.partialMap_zero ▸ r.partialMapZero_isIso
    exact (coacyclic R h).prop_of_isZero (isZero_homotopy_cone_isIso (r.partialMap 0))
  | succ k ih =>
    exact prop_X₂_of_shortExact (coacyclic R h) (totalizations_le_coacyclic R h)
      (r.truncTransition_shortExact k) ih
      ((coacyclic R h).prop_of_isZero (isZero_homotopy_cone_isIso _))

private noncomputable def coneCoprodMk (z : r.cosyzygy 0) (y : r.coprodTotal) :
    cone r.coprodTotalAugZero :=
  (z, y)

private noncomputable def coneCoprodInr :
    r.coprodTotal →ₗ[Aᵐᵒᵖ] cone r.coprodTotalAugZero :=
  LinearMap.inr Aᵐᵒᵖ (r.cosyzygy 0) r.coprodTotal

/-- The recursive right-linear inclusion `G_k →ₗ[Aᵐᵒᵖ] cone(coprodTotalAugZero)`. -/
private noncomputable def partialIncl :
    (k : ℕ) → r.partialObj k →ₗ[Aᵐᵒᵖ] cone r.coprodTotalAugZero
  | 0 => LinearMap.inl Aᵐᵒᵖ (r.cosyzygy 0) r.coprodTotal
  | k + 1 =>
      (partialIncl k).comp (r.partialFst k) +
        (r.coneCoprodInr.comp (r.coprodTotalIncl k)).comp (r.partialSnd k)

private theorem partialIncl_zero_apply (z : r.partialObj 0) :
    r.partialIncl 0 z = r.coneCoprodMk z 0 := rfl

private theorem partialIncl_succ_apply (k : ℕ) (a : r.partialObj (k + 1)) :
    r.partialIncl (k + 1) a =
      r.partialIncl k (r.partialFst k a) +
        r.coneCoprodMk 0 (r.coprodTotalIncl k (r.partialSnd k a)) := rfl

private theorem partialIncl_partialMk (k : ℕ) (g : r.partialObj k) (y : r.term k) :
    r.partialIncl (k + 1) (r.partialMk k g y) =
      r.partialIncl k g + r.coneCoprodMk 0 (r.coprodTotalIncl k y) := rfl

private theorem partialIncl_mem {p : ℤ} :
    ∀ (k : ℕ) (g : r.partialObj k), g ∈ (r.partialObj k).grading p →
      r.partialIncl k g ∈ (cone r.coprodTotalAugZero).grading p
  | 0, z, hz => by
    -- Unfold `partialObj 0` to `(r.cosyzygy 0).shift 1` via `z'`.
    let z' : r.cosyzygy 0 := z
    have hz' : z' ∈ (r.cosyzygy 0).grading (p + 1) := by
      change z' ∈ ((r.cosyzygy 0).shift 1).grading p at hz
      rwa [shift_grading] at hz
    rw [partialIncl_zero_apply, cone_grading, Submodule.mem_prod]
    exact ⟨hz', Submodule.zero_mem _⟩
  | k + 1, a, ha => by
    rw [r.mem_partialObj_succ_grading_iff] at ha
    rw [partialIncl_succ_apply]
    refine Submodule.add_mem _ (partialIncl_mem k (r.partialFst k a) ha.1) ?_
    rw [cone_grading, Submodule.mem_prod]
    exact ⟨Submodule.zero_mem _, r.coprodTotalIncl_mem ha.2⟩

private theorem coneCoprodMk_add (z₁ z₂ : r.cosyzygy 0) (y₁ y₂ : r.coprodTotal) :
    r.coneCoprodMk z₁ y₁ + r.coneCoprodMk z₂ y₂ = r.coneCoprodMk (z₁ + z₂) (y₁ + y₂) :=
  rfl

private noncomputable def coneCoprodSnd :
    cone r.coprodTotalAugZero →ₗ[Aᵐᵒᵖ] r.coprodTotal :=
  LinearMap.snd Aᵐᵒᵖ (r.cosyzygy 0) r.coprodTotal

private theorem coneCoprodSnd_coneCoprodMk (z : r.cosyzygy 0) (y : r.coprodTotal) :
    r.coneCoprodSnd (r.coneCoprodMk z y) = y :=
  rfl

private theorem cone_differential_coneCoprodMk_zero (y : r.coprodTotal) :
    (cone r.coprodTotalAugZero).differential (r.coneCoprodMk 0 y) =
      r.coneCoprodMk 0 (r.coprodTotal.differential y) :=
  Prod.ext
    (by dsimp only [coneCoprodMk]; rw [cone_differential_apply]; simp)
    (by dsimp only [coneCoprodMk]; rw [cone_differential_apply]; simp)

private theorem partialObj_zero_differential (z : r.partialObj 0) :
    (r.partialObj 0).differential z = -((r.cosyzygy 0).differential z) := by
  -- Unfold `partialObj 0` to `(r.cosyzygy 0).shift 1` via `z'`.
  let z' : r.cosyzygy 0 := z
  change ((r.cosyzygy 0).shift 1).differential z' = -(r.cosyzygy 0).differential z'
  exact shift_one_differential_apply (r.cosyzygy 0) z'

private theorem partialIncl_differential :
    ∀ (k : ℕ) (g : r.partialObj k),
      r.partialIncl k ((r.partialObj k).differential g) +
          r.coneCoprodMk 0
            (r.coprodTotalIncl k (closedHom (r.ι k) (closedHom (r.partialMap k) g))) =
        (cone r.coprodTotalAugZero).differential (r.partialIncl k g)
  | 0, z => by
    let z' : r.cosyzygy 0 := z
    have hpm : closedHom (r.partialMap 0) z = z' := r.closedHom_partialMapZero_apply z'
    rw [hpm, partialIncl_zero_apply, partialIncl_zero_apply, cone_differential_apply,
      r.closedHom_coprodTotalAugZero_apply, r.partialObj_zero_differential z]
    dsimp only [coneCoprodMk]
    rw [map_zero, add_zero]
    exact Prod.ext (add_zero _) (zero_add _)
  | k + 1, a => by
    have ih := partialIncl_differential k (r.partialFst k a)
    rw [partialIncl_succ_apply, partialIncl_succ_apply, r.partialFst_differential,
      r.partialSnd_differential, map_add, Units.smul_def, map_zsmul, map_add]
    conv_rhs =>
      rw [← ih, r.cone_differential_coneCoprodMk_zero, r.coprodTotal_differential_coprodTotalIncl]
    rw [add_assoc (r.partialIncl k _), add_assoc (r.partialIncl k _),
      r.coneCoprodMk_add, r.coneCoprodMk_add, add_zero,
      r.closedHom_partialMap_succ, ← r.closedHom_diff_apply, Units.smul_def]
    simp only [map_zsmul, add_assoc]

private theorem partialIncl_proj_ge :
    ∀ (k : ℕ) (g : r.partialObj k) {j : ℕ}, k ≤ j →
      r.coprodTotalProj j (r.coneCoprodSnd (r.partialIncl k g)) = 0
  | 0, z, j, _ => by
    rw [partialIncl_zero_apply]
    exact map_zero _
  | k + 1, a, j, hkj => by
    rw [partialIncl_succ_apply, map_add]
    have h1 : r.coprodTotalProj j (r.coneCoprodSnd (r.partialIncl k (r.partialFst k a))) = 0 :=
      partialIncl_proj_ge k (r.partialFst k a) (Nat.le_of_succ_le hkj)
    have h2 : r.coprodTotalProj j
        (r.coneCoprodSnd (r.coneCoprodMk 0 (r.coprodTotalIncl k (r.partialSnd k a)))) = 0 :=
      r.coprodTotalProj_coprodTotalIncl_ne (n := j) (m := k) (by omega) (r.partialSnd k a)
    rw [map_add, h1, h2, add_zero]

private theorem coprodTotalProj_coneCoprodSnd_partialIncl_add (k : ℕ) (g : r.partialObj k)
    (y : r.term k) :
    r.coprodTotalProj k
        (r.coneCoprodSnd (r.partialIncl k g + r.coneCoprodMk 0 (r.coprodTotalIncl k y))) =
      y := by
  rw [map_add, map_add, r.partialIncl_proj_ge k _ le_rfl, zero_add,
    r.coneCoprodSnd_coneCoprodMk, coprodTotalProj_coprodTotalIncl_same]

private theorem partialIncl_injective : ∀ k : ℕ, Function.Injective (r.partialIncl k)
  | 0, z₁, z₂, hz => by
    rw [partialIncl_zero_apply, partialIncl_zero_apply] at hz
    exact congrArg Prod.fst hz
  | k + 1, a₁, a₂, hz => by
    have hproj :=
      congrArg (fun u : cone r.coprodTotalAugZero ↦ r.coprodTotalProj k (r.coneCoprodSnd u)) hz
    rw [partialIncl_succ_apply, partialIncl_succ_apply,
      r.coprodTotalProj_coneCoprodSnd_partialIncl_add,
      r.coprodTotalProj_coneCoprodSnd_partialIncl_add] at hproj
    rw [partialIncl_succ_apply, partialIncl_succ_apply, hproj] at hz
    exact r.partial_ext k (partialIncl_injective k (add_right_cancel hz)) hproj

private theorem exists_partialIncl_eq :
    ∀ (k : ℕ) (u : cone r.coprodTotalAugZero),
      (∀ j : ℕ, k ≤ j → r.coprodTotalProj j (r.coneCoprodSnd u) = 0) →
      ∃ g : r.partialObj k, r.partialIncl k g = u
  | 0, (z, y), hy => by
    have hy0 : y = 0 :=
      r.coprodTotal_ext fun j ↦ (hy j (Nat.zero_le j)).trans (map_zero _).symm
    let z0 : r.partialObj 0 := z
    refine ⟨z0, ?_⟩
    rw [partialIncl_zero_apply, hy0]
    -- `coneCoprodMk z0 0` is `(z, 0)` on the `cone` product carrier.
    rfl
  | k + 1, (z, y), hy => by
    let y' : r.coprodTotal := y - r.coprodTotalIncl k (r.coprodTotalProj k y)
    have hy' : ∀ j : ℕ, k ≤ j → r.coprodTotalProj j (r.coneCoprodSnd (z, y')) = 0 := by
      intro j hkj
      have hsnd : r.coneCoprodSnd (z, y') = y' := rfl
      rw [hsnd]
      simp only [y', map_sub]
      by_cases hjk : j = k
      · subst hjk; simp [coprodTotalProj_coprodTotalIncl_same]
      · have hyj : r.coprodTotalProj j y = 0 := hy j (by omega)
        simp [hyj, r.coprodTotalProj_coprodTotalIncl_ne hjk]
    obtain ⟨g, hg⟩ := exists_partialIncl_eq k (z, y') hy'
    refine ⟨r.partialMk k g (r.coprodTotalProj k y), ?_⟩
    rw [partialIncl_partialMk, hg]
    dsimp only [coneCoprodMk]
    exact Prod.ext (add_zero z) (sub_add_cancel y _)

/-- The closed inclusion `j_k : F_k ⟶ cone(coprodTotalAugZero)`. -/
private noncomputable def truncIncl (k : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.truncObj k) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone r.coprodTotalAugZero) :=
  closedHomOf
    ((r.partialIncl k).comp
        (LinearMap.fst Aᵐᵒᵖ ((r.partialObj k).shift (-1)) ((r.cosyzygy k).shift (-(k : ℤ)))) +
      (r.coneCoprodInr.comp ((r.coprodTotalIncl k).comp (closedHom (r.ι k)))).comp
        (LinearMap.snd Aᵐᵒᵖ ((r.partialObj k).shift (-1)) ((r.cosyzygy k).shift (-(k : ℤ)))))
    (fun p ⟨g, w⟩ hgw ↦ by
      rw [cone_grading, Submodule.mem_prod, shift_grading, shift_grading,
        add_neg_cancel_right] at hgw
      simp only [LinearMap.add_apply, LinearMap.comp_apply]
      refine Submodule.add_mem _ (r.partialIncl_mem k g hgw.1) ?_
      rw [cone_grading, Submodule.mem_prod]
      exact ⟨Submodule.zero_mem _, r.coprodTotalIncl_mem (closedHom_mem (r.ι k) hgw.2)⟩)
    (fun x ↦ by
      have happ (u : r.truncObj k) :
          ((r.partialIncl k).comp
              (LinearMap.fst Aᵐᵒᵖ ((r.partialObj k).shift (-1))
                ((r.cosyzygy k).shift (-(k : ℤ)))) +
            (r.coneCoprodInr.comp ((r.coprodTotalIncl k).comp (closedHom (r.ι k)))).comp
              (LinearMap.snd Aᵐᵒᵖ ((r.partialObj k).shift (-1))
                ((r.cosyzygy k).shift (-(k : ℤ))))) u =
            r.partialIncl k u.1 +
              r.coneCoprodMk 0 (r.coprodTotalIncl k (closedHom (r.ι k) u.2)) :=
        -- `LinearMap.fst`/`snd` and `coneCoprodInr` evaluate componentwise on `truncObj k`.
        rfl
      rw [happ x, happ ((r.truncObj k).differential x), map_add]
      conv_lhs =>
        lhs
        rw [← r.partialIncl_differential k x.1]
      rw [r.cone_differential_coneCoprodMk_zero, cone_differential_apply,
        add_assoc, r.coneCoprodMk_add, add_zero, r.coprodTotal_differential_coprodTotalIncl]
      dsimp only
      simp only [shift_neg_one_differential_apply, neg_neg]
      simp only [shift_differential_apply, r.closedHom_diff_ι_apply, map_zero, add_zero, map_add,
        Units.smul_def, map_zsmul, differential_closedHom])

private theorem closedHom_truncIncl_apply (k : ℕ) (g : r.partialObj k) (w : r.cosyzygy k) :
    closedHom (r.truncIncl k) ((g, w) : r.truncObj k) =
      r.partialIncl k g + r.coneCoprodMk 0 (r.coprodTotalIncl k (closedHom (r.ι k) w)) := by
  dsimp only [truncIncl]
  rw [closedHom_closedHomOf]
  -- `LinearMap.fst`/`snd` and `coneCoprodInr` evaluate componentwise on `cone (r.partialMap k)`.
  rfl

private theorem closedHom_truncIncl_injective (k : ℕ) :
    Function.Injective (closedHom (r.truncIncl k)) := by
  rintro ⟨g₁, w₁⟩ ⟨g₂, w₂⟩ hz
  have hproj :=
    congrArg (fun u : cone r.coprodTotalAugZero ↦ r.coprodTotalProj k (r.coneCoprodSnd u)) hz
  rw [r.closedHom_truncIncl_apply, r.closedHom_truncIncl_apply,
    r.coprodTotalProj_coneCoprodSnd_partialIncl_add,
    r.coprodTotalProj_coneCoprodSnd_partialIncl_add] at hproj
  have hw := r.closedHom_ι_injective k hproj
  rw [r.closedHom_truncIncl_apply, r.closedHom_truncIncl_apply, hw] at hz
  exact Prod.ext (r.partialIncl_injective k (add_right_cancel hz)) hw

private theorem truncTransition_comp_truncIncl (k : ℕ) :
    r.truncTransition k ≫ r.truncIncl (k + 1) = r.truncIncl k := by
  apply closedHom_ext; rintro ⟨g, w⟩
  rw [closedHom_comp, LinearMap.comp_apply, r.closedHom_truncTransition_apply,
    r.closedHom_truncIncl_apply, r.closedHom_truncIncl_apply, r.partialIncl_partialMk,
    map_zero, map_zero]
  exact Prod.ext (add_zero _) (add_zero _)

/-- The telescope direct sum `⨁ₖ F_k` of all finite truncations. -/
private noncomputable abbrev truncSum : CurvedDGRightModuleCat.{u, u, u} h :=
  directSum fun k : ULift.{u} ℕ ↦ r.truncObj k.down

/-- Coordinate evaluation `⨁ₖ F_k →ₗ[Aᵐᵒᵖ] F_k` onto the `k`-th finite truncation. -/
private noncomputable def truncSumEval (k : ℕ) : r.truncSum →ₗ[Aᵐᵒᵖ] r.truncObj k :=
  DirectSum.component Aᵐᵒᵖ (ULift.{u} ℕ) (fun j ↦ (r.truncObj j.down).carrier) ⟨k⟩

private theorem truncSum_ext {a b : r.truncSum}
    (h : ∀ k : ℕ, r.truncSumEval k a = r.truncSumEval k b) : a = b :=
  DirectSum.ext_component Aᵐᵒᵖ fun ⟨k⟩ ↦ h k

private theorem truncSumEval_of_same (k : ℕ) (x : r.truncObj k) :
    r.truncSumEval k (DirectSum.of (fun j : ULift.{u} ℕ ↦ (r.truncObj j.down).carrier) ⟨k⟩ x) =
      x := by
  dsimp only [truncSumEval]
  rw [← DirectSum.lof_eq_of Aᵐᵒᵖ, DirectSum.component.lof_self]

private theorem truncSumEval_of_ne {k j : ℕ} (hkj : k ≠ j) (x : r.truncObj j) :
    r.truncSumEval k (DirectSum.of (fun i : ULift.{u} ℕ ↦ (r.truncObj i.down).carrier) ⟨j⟩ x) =
      0 := by
  dsimp only [truncSumEval]
  rw [← DirectSum.lof_eq_of Aᵐᵒᵖ, DirectSum.component.of,
    dite_eq_right fun h ↦ hkj (congrArg ULift.down h.symm)]

/-- The closed telescope endomorphism `1 - shift : ⨁ₖ F_k ⟶ ⨁ₖ F_k`. -/
private noncomputable def telescopeDiff :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.truncSum ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.truncSum :=
  𝟙 _ -
    closedDirectSumDesc fun k : ULift.{u} ℕ ↦
      r.truncTransition k.down ≫
        closedDirectSumι (fun j : ULift.{u} ℕ ↦ r.truncObj j.down) ⟨k.down + 1⟩

/-- The closed telescope augmentation `⨁ₖ F_k ⟶ cone(coprodTotalAugZero)`. -/
private noncomputable def telescopeProj :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) r.truncSum ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cone r.coprodTotalAugZero) :=
  closedDirectSumDesc fun k : ULift.{u} ℕ ↦ r.truncIncl k.down

private theorem telescopeDiff_comp_telescopeProj : r.telescopeDiff ≫ r.telescopeProj = 0 := by
  apply closedDirectSum_hom_ext; intro ⟨k⟩
  simp only [telescopeDiff, telescopeProj, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp]
  rw [closedDirectSumι_desc, closedDirectSumι_desc_assoc, Category.assoc, closedDirectSumι_desc,
    r.truncTransition_comp_truncIncl, sub_self, comp_zero]

private theorem truncSumEval_telescopeDiff_zero (a : r.truncSum) :
    r.truncSumEval 0 (closedHom r.telescopeDiff a) = r.truncSumEval 0 a := by
  have hlin : r.truncSumEval 0 ∘ₗ closedHom r.telescopeDiff = r.truncSumEval 0 := by
    refine DirectSum.linearMap_ext Aᵐᵒᵖ fun ⟨k⟩ ↦ LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, telescopeDiff, closedHom_sub, closedHom_id,
      LinearMap.sub_apply, LinearMap.id_apply, closedHom_closedDirectSumDesc,
      DirectSum.toModule_lof, closedHom_comp, closedHom_closedDirectSumι, map_sub]
    simp only [DirectSum.lof_eq_of Aᵐᵒᵖ]
    rw [r.truncSumEval_of_ne (k := 0) (j := k + 1) (Nat.zero_ne_add_one k), sub_zero]
  exact LinearMap.congr_fun hlin a

private theorem truncSumEval_telescopeDiff_succ (a : r.truncSum) (k : ℕ) :
    r.truncSumEval (k + 1) (closedHom r.telescopeDiff a) =
      r.truncSumEval (k + 1) a - closedHom (r.truncTransition k) (r.truncSumEval k a) := by
  have hlin :
      r.truncSumEval (k + 1) ∘ₗ closedHom r.telescopeDiff =
        r.truncSumEval (k + 1) - closedHom (r.truncTransition k) ∘ₗ r.truncSumEval k := by
    refine DirectSum.linearMap_ext Aᵐᵒᵖ fun ⟨j⟩ ↦ LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, telescopeDiff, closedHom_sub,
      closedHom_id, LinearMap.id_apply, closedHom_closedDirectSumDesc, DirectSum.toModule_lof,
      closedHom_comp, closedHom_closedDirectSumι, map_sub]
    simp only [DirectSum.lof_eq_of Aᵐᵒᵖ]
    refine congrArg (_ - ·) ?_
    by_cases hjk : j = k
    · subst hjk
      rw [r.truncSumEval_of_same, r.truncSumEval_of_same]
    · rw [r.truncSumEval_of_ne (by omega), r.truncSumEval_of_ne (by omega), map_zero]
  exact LinearMap.congr_fun hlin a

private theorem closedHom_telescopeDiff_injective :
    Function.Injective (closedHom r.telescopeDiff) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hcomp (k : ℕ) : r.truncSumEval k a = 0 := by
    induction k with
    | zero =>
      have h0 := r.truncSumEval_telescopeDiff_zero a
      rw [ha, map_zero] at h0
      exact h0.symm
    | succ k ih =>
      have hk := r.truncSumEval_telescopeDiff_succ a k
      rw [ha, ih, map_zero, map_zero, sub_zero] at hk
      exact hk.symm
  exact r.truncSum_ext fun k ↦ (hcomp k).trans (map_zero _).symm

private theorem closedHom_telescopeProj_surjective :
    Function.Surjective (closedHom r.telescopeProj) := by
  rintro ⟨z, y⟩
  obtain ⟨N, hN⟩ := r.exists_coprodTotalProj_eq_zero_of_le y
  have hyN : ∀ j : ℕ, N ≤ j → r.coprodTotalProj j (r.coneCoprodSnd (z, y)) = 0 :=
    fun j hj ↦ hN j hj
  obtain ⟨g, hg⟩ := r.exists_partialIncl_eq N (z, y) hyN
  refine ⟨DirectSum.of (fun k : ULift.{u} ℕ ↦ (r.truncObj k.down).carrier) ⟨N⟩ (g, 0), ?_⟩
  dsimp only [telescopeProj]
  rw [closedHom_closedDirectSumDesc, ← DirectSum.lof_eq_of Aᵐᵒᵖ, DirectSum.toModule_lof,
    r.closedHom_truncIncl_apply, hg, map_zero, map_zero]
  exact add_zero (r.coneCoprodMk z y)

private theorem closedHom_telescopeProj_of (k : ℕ) (x : r.truncObj k) :
    closedHom r.telescopeProj
        (DirectSum.of (fun j : ULift.{u} ℕ ↦ (r.truncObj j.down).carrier) ⟨k⟩ x) =
      closedHom (r.truncIncl k) x := by
  dsimp only [telescopeProj]
  rw [closedHom_closedDirectSumDesc, ← DirectSum.lof_eq_of Aᵐᵒᵖ, DirectSum.toModule_lof]

private noncomputable def telescopePreimage (b : r.truncSum) : (k : ℕ) → r.truncObj k
  | 0 => r.truncSumEval 0 b
  | k + 1 => r.truncSumEval (k + 1) b + closedHom (r.truncTransition k) (telescopePreimage b k)

private theorem truncSumEval_sum_range (N : ℕ) (f : ∀ j : ℕ, r.truncObj j)
    (hf : ∀ j : ℕ, N < j → f j = 0) (k : ℕ) :
    r.truncSumEval k
        (∑ j ∈ Finset.range (N + 1),
          DirectSum.of (fun i : ULift.{u} ℕ ↦ (r.truncObj i.down).carrier) ⟨j⟩ (f j)) =
      f k := by
  rw [map_sum]
  by_cases hk : k < N + 1
  · rw [Finset.sum_eq_single k]
    · exact r.truncSumEval_of_same k _
    · intro i _ hik
      exact r.truncSumEval_of_ne (Ne.symm hik) _
    · intro hmem; exact absurd (Finset.mem_range.2 hk) hmem
  · rw [Finset.sum_eq_zero]
    · exact (hf k (by omega)).symm
    · intro i hi
      exact r.truncSumEval_of_ne (by rw [Finset.mem_range] at hi; omega) _

private theorem closedHom_truncIncl_telescopePreimage (b : r.truncSum) (k : ℕ) :
    closedHom (r.truncIncl k) (r.telescopePreimage b k) =
      ∑ j ∈ Finset.range (k + 1), closedHom (r.truncIncl j) (r.truncSumEval j b) := by
  induction k with
  | zero => simp [telescopePreimage]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, telescopePreimage, map_add]
    conv_lhs =>
      rhs
      rw [← LinearMap.comp_apply, ← closedHom_comp, r.truncTransition_comp_truncIncl]
    rw [add_comm]

private theorem telescopeProj_eq_sum_range (b : r.truncSum) (N : ℕ)
    (hbN : ∀ j : ℕ, N ≤ j → r.truncSumEval j b = 0) :
    ∑ j ∈ Finset.range (N + 1), closedHom (r.truncIncl j) (r.truncSumEval j b) =
      closedHom r.telescopeProj b := by
  have hb_sum :
      b = ∑ j ∈ Finset.range (N + 1),
        DirectSum.of (fun i : ULift.{u} ℕ ↦ (r.truncObj i.down).carrier)
          ⟨j⟩ (r.truncSumEval j b) :=
    r.truncSum_ext fun j ↦
      (r.truncSumEval_sum_range N (fun j ↦ r.truncSumEval j b)
        (fun k hk ↦ hbN k (Nat.le_of_lt hk)) j).symm
  conv_rhs => rw [hb_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (r.closedHom_telescopeProj_of j _).symm

private theorem telescopePreimage_eq_zero_of_le (b : r.truncSum) (N : ℕ)
    (hb : closedHom r.telescopeProj b = 0)
    (hbN : ∀ j : ℕ, N ≤ j → r.truncSumEval j b = 0) :
    ∀ k : ℕ, N ≤ k → r.telescopePreimage b k = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    apply r.closedHom_truncIncl_injective N
    rw [r.closedHom_truncIncl_telescopePreimage b N, r.telescopeProj_eq_sum_range b N hbN,
      hb, map_zero]
  | succ k hk ih =>
    rw [telescopePreimage, hbN (k + 1) (by omega), ih, map_zero, add_zero]

private theorem exact_telescopeDiff_telescopeProj :
    Function.Exact (closedHom r.telescopeDiff) (closedHom r.telescopeProj) := by
  intro b
  constructor
  · intro hb
    -- Since `b` has finite support, its coordinates and telescope preimage vanish past `N`.
    obtain ⟨N, hbN⟩ := exists_directSum_apply_eq_zero_of_le (b : r.truncSum)
    have haSeq_zero := r.telescopePreimage_eq_zero_of_le b N hb hbN
    let a : r.truncSum :=
      ∑ k ∈ Finset.range (N + 1),
        DirectSum.of (fun j : ULift.{u} ℕ ↦ (r.truncObj j.down).carrier)
          ⟨k⟩ (r.telescopePreimage b k)
    have ha_eval (k : ℕ) : r.truncSumEval k a = r.telescopePreimage b k :=
      r.truncSumEval_sum_range N (r.telescopePreimage b)
        (fun j hj ↦ haSeq_zero j (Nat.le_of_lt hj)) k
    -- Verify `(1 - shift) a = b` coordinatewise.
    refine ⟨a, r.truncSum_ext fun k ↦ ?_⟩
    cases k with
    | zero =>
      rw [r.truncSumEval_telescopeDiff_zero, ha_eval 0, telescopePreimage]
    | succ k =>
      rw [r.truncSumEval_telescopeDiff_succ, ha_eval (k + 1), ha_eval k, telescopePreimage]
      exact add_sub_cancel_right _ _
  · rintro ⟨a, rfl⟩
    exact closedHom_apply_eq_zero_of_comp_eq_zero r.telescopeDiff_comp_telescopeProj a

/-- The direct-sum telescope sequence
`0 ⟶ ⨁ₖ F_k ⟶ ⨁ₖ F_k ⟶ cone(coprodTotalAugZero) ⟶ 0` is short exact in the closed abelian
category of curved right modules. -/
private theorem telescope_shortExact :
    (ShortComplex.mk r.telescopeDiff r.telescopeProj
        r.telescopeDiff_comp_telescopeProj).ShortExact :=
  shortExact_iff.2 ⟨r.closedHom_telescopeDiff_injective, r.closedHom_telescopeProj_surjective,
    r.exact_telescopeDiff_telescopeProj⟩

/-- The mapping cone of `coprodTotalAugZero : r.cosyzygy 0 ⟶ r.coprodTotal` is coacyclic. -/
private theorem coacyclic_cone_coprodTotalAugZero :
    coacyclic R h (DGHomotopyCategory.of R (cone r.coprodTotalAugZero)) := by
  have hSum : coacyclic R h (DGHomotopyCategory.of R r.truncSum) :=
    (coacyclic R h).prop_of_isColimit
      (homotopyDirectSumCofanIsColimit (fun k : ULift.{u} ℕ ↦ r.truncObj k.down))
      (fun ⟨k⟩ ↦ r.coacyclic_truncObj k.down)
  exact prop_X₃_of_shortExact (coacyclic R h) (totalizations_le_coacyclic R h)
    r.telescope_shortExact hSum hSum

end Telescope

/-- **Coacyclicity of the coproduct totalization.** For any right resolution `r` of a curved right
module `M`, the mapping cone of the closed augmentation `r.coprodTotalAug : M ⟶ Tot^∐(r)` is
coacyclic. -/
theorem coacyclic_cone_coprodTotalAug :
    coacyclic R h (DGHomotopyCategory.of R (cone r.coprodTotalAug)) := by
  rw [r.coprodTotalAug_eq]
  exact cone_comp_mem_of_isTriangulated (coacyclic R h) r.cosyzygyZeroIso.hom r.coprodTotalAugZero
    ((coacyclic R h).prop_of_isZero (isZero_homotopy_cone_isIso _))
    r.coacyclic_cone_coprodTotalAugZero

end RightResolution

end TauCeti.CurvedDGRightModuleCat
