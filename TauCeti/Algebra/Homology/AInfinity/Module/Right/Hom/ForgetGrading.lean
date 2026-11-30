/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.ForgetGrading
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Equation
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
import TauCeti.LinearAlgebra.Multilinear.CompSplit

/-!
# Forgetting the grading of a morphism of `A∞` modules in characteristic two

Over a ring of characteristic two, a `ℤ`-graded right `A∞` module over a nonunital DG algebra
`(A, d)` is an ungraded `A∞` module with the same operations
(`TauCeti.AInfinityRightModule.toUngradedAInfinityRightModule`), the type `A` modules of bordered
Heegaard Floer homology. This file does the same for morphisms: a morphism `f : M → N` of graded
right `A∞` modules (`TauCeti.AInfinityRightModuleHom`) is a morphism of the ungraded modules
(`TauCeti.UngradedAInfinityRightModuleHom`) whose component `f_{n+1}(x, a₁, …, aₙ)` is the
unsuspended component `f.component n x a`
(`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom`).

The relations of the ungraded morphism are the unsuspended module-morphism equations
`TauCeti.AInfinityRightModuleHom.componentEquation`. In characteristic two their signs are `1`, and
over a DG algebra the terms in which the algebra collapses a block of inputs are the differential
and product terms (`TauCeti.IsNonUnitalDGAlgebra.sum_range_sum_Icc_evalNat_replaceBlock_m`). The
graded equations hold on homogeneous inputs; the ungraded relations are multilinear, so they
hold on all inputs (`TauCeti.eq_zero_of_forall_evalNat_apply_eq_zero`).

Forgetting the grading is a functor: it sends the identity morphism to the identity morphism
(`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_id`) and composites to
composites (`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_comp`). So the
maps of box tensor products induced by morphisms of type `A` modules
(`TauCeti.LowDimTopology.Bordered.TypeA.Basic`) apply to the morphisms of the graded theory.

## Main definitions

* `TauCeti.AInfinityRightModuleHom.ungradedMap`: the unsuspended components of a morphism as
  multilinear maps in the algebra inputs with values in linear maps.
* `TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom`: in characteristic two, a
  morphism of right `A∞` modules over a nonunital DG algebra as a morphism of the ungraded modules.

## Main results

* `TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_id` and
  `TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_comp`: forgetting the grading
  preserves identities and composition.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Section 2.1 (morphisms of `A∞` modules over `𝔽₂`).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (morphisms of `A∞` modules and their sign conventions).
-/

public section

open Finset
open _root_.MultilinearMap (evalNat evalNat_def)

namespace TauCeti

variable {R A M N P : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

namespace AInfinityRightModuleHom

/-! ### The components as multilinear maps in the algebra inputs -/

section UngradedMap

variable {AA : AInfinityAlgebra R A} {MM : AInfinityRightModule AA M}
  {NN : AInfinityRightModule AA N} (f : AInfinityRightModuleHom MM NN)

/-- The unsuspended component `f_{n+1}` of a morphism of right `A∞` modules, with its `n` algebra
inputs first: a multilinear map in the algebra inputs with values in the linear maps between the
modules. This is the form of the components of a morphism of ungraded `A∞` modules
(`TauCeti.UngradedAInfinityRightModuleHom`). -/
noncomputable def ungradedMap (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N) where
  toFun a :=
    { toFun x := f.component n x a
      map_add' x y := by simp
      map_smul' c x := by simp }
  map_update_add' a i u v := LinearMap.ext fun x => (f.component n x).map_update_add a i u v
  map_update_smul' a i c u := LinearMap.ext fun x => (f.component n x).map_update_smul a i c u

@[simp]
theorem ungradedMap_apply (n : ℕ) (a : Fin n → A) (x : M) :
    f.ungradedMap n a x = f.component n x a :=
  (rfl)

end UngradedMap

/-! ### The ungraded morphism -/

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A} {h : IsNonUnitalDGAlgebra 𝒜 d} {MM : AInfinityRightModule h.toAInfinityAlgebra M}
  {NN : AInfinityRightModule h.toAInfinityAlgebra N}
  {PP : AInfinityRightModule h.toAInfinityAlgebra P}

/-- Homogeneous elements of the graded pieces `𝒜 p` are homogeneous for the grading of the `A∞`
algebra of the DG algebra. -/
private theorem mem_toAInfinityAlgebra_grading_piece {n : ℕ} {deg : ℕ → ℤ} {b : ℕ → A}
    (hb : ∀ i < n, b i ∈ 𝒜 (deg i)) :
    ∀ i < n, b i ∈ h.toAInfinityAlgebra.grading.piece (deg i) := fun i hi => by
  simpa [IsNonUnitalDGAlgebra.toAInfinityAlgebra_grading,
    InternalGrading.ofDecomposition_piece] using hb i hi

/-- **The relations of a morphism over a DG algebra in characteristic two**, on homogeneous inputs:
the unsuspended module-morphism equation of length `n` is the relation of length `n` of a morphism
of ungraded `A∞` modules. -/
private theorem ungradedRelation_of_mem [CharP R 2] (f : AInfinityRightModuleHom MM NN) (n : ℕ)
    {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e) (deg : ℕ → ℤ) (b : ℕ → A)
    (hb : ∀ i < n, b i ∈ 𝒜 (deg i)) :
    ∑ k : Fin (n + 1), f.ungradedMap (n - k) (fun l => b (k + l))
        (MM.toUngradedAInfinityRightModule.act k (fun l => b l) x) +
      ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k) (fun l => b (k + l))
        (f.ungradedMap k (fun l => b l) x) +
      ungradedStasheffDiff f.ungradedMap d n (fun i : Fin n => b i) x +
      ungradedStasheffMul f.ungradedMap n (fun i : Fin n => b i) x = 0 := by
  have hE := f.componentEquation n hx deg b (mem_toAInfinityAlgebra_grading_piece hb)
  -- In characteristic two every sign `(-1) ^ k` acts trivially.
  simp only [← negOnePow_smul_eq_negOnePowCast_smul,
    negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)] at hE
  rw [h.sum_range_sum_Icc_evalNat_replaceBlock_m (fun k => f.component k x) n b] at hE
  -- The composite terms are those of the ungraded relation.
  have hsrc : ∑ k : Fin (n + 1), f.ungradedMap (n - k) (fun l => b (k + l))
      (MM.toUngradedAInfinityRightModule.act k (fun l => b l) x) = ∑ k ∈ range (n + 1),
        evalNat (f.component (n - k) (evalNat (MM.m (k + 1) x) b)) fun j => b (k + j) := by
    simp only [evalNat_def, ungradedMap_apply,
      AInfinityRightModule.toUngradedAInfinityRightModule_act]
    exact Fin.sum_univ_eq_sum_range (fun k => f.component (n - k) (MM.m (k + 1) x fun l => b l)
      fun l => b (k + l)) (n + 1)
  have htgt : ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k)
      (fun l => b (k + l)) (f.ungradedMap k (fun l => b l) x) = ∑ k ∈ range (n + 1),
        evalNat (NN.m (n - k + 1) (evalNat (f.component k x) b)) fun j => b (k + j) := by
    simp only [evalNat_def, ungradedMap_apply,
      AInfinityRightModule.toUngradedAInfinityRightModule_act]
    exact Fin.sum_univ_eq_sum_range (fun k => NN.m (n - k + 1) (f.component k x fun l => b l)
      fun l => b (k + l)) (n + 1)
  -- The terms collapsing a block are the differential terms and the product terms.
  have hdiff : ungradedStasheffDiff f.ungradedMap d n (fun i : Fin n => b i) x =
      ungradedStasheffDiff (fun k => f.component k x) d n fun i : Fin n => b i := by
    rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_def]
    rfl
  have hmul : ungradedStasheffMul f.ungradedMap n (fun i : Fin n => b i) x =
      ungradedStasheffMul (fun k => f.component k x) n fun i : Fin n => b i := by
    cases n with
    | zero => simp
    | succ n =>
      rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ]
      rfl
  rw [hsrc, htgt, hdiff, hmul, hE]
  -- Each remaining term appears twice.
  set S := ∑ k ∈ range (n + 1),
    evalNat (f.component (n - k) (evalNat (MM.m (k + 1) x) b)) fun j => b (k + j)
  set D := ungradedStasheffDiff (fun k => f.component k x) d n fun i : Fin n => b i
  set Mu := ungradedStasheffMul (fun k => f.component k x) n fun i : Fin n => b i
  calc S + (S + (D + Mu)) + D + Mu = (S + S) + ((D + D) + (Mu + Mu)) := by abel
    _ = 0 := by simp only [add_self_eq_zero_of_charTwo R]

/-- **Forgetting the grading of a morphism of right `A∞` modules in characteristic two.** Over a
ring of characteristic two, a morphism `f` of `ℤ`-graded right `A∞` modules over a nonunital DG
algebra `(A, d)` is a morphism of the ungraded `A∞` modules
(`TauCeti.AInfinityRightModule.toUngradedAInfinityRightModule`) with the same components:
`f_{n+1}(x, a₁, …, aₙ)` is `f.component n x a`
(`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_map`). Its relations are the
unsuspended module-morphism equations, whose signs disappear in characteristic two; they hold on
homogeneous inputs, hence on all inputs by multilinearity. -/
noncomputable def toUngradedAInfinityRightModuleHom [CharP R 2]
    (f : AInfinityRightModuleHom MM NN) :
    UngradedAInfinityRightModuleHom MM.toUngradedAInfinityRightModule
      NN.toUngradedAInfinityRightModule where
  map := f.ungradedMap
  stasheff n a x := by
    -- The relation, as a multilinear map in the algebra inputs.
    set Φ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N) :=
      ∑ k : Fin (n + 1), (f.ungradedMap (n - k)).compSplit
          (MM.toUngradedAInfinityRightModule.act k) (by omega) +
        ∑ k : Fin (n + 1), (NN.toUngradedAInfinityRightModule.act (n - k)).compSplit
          (f.ungradedMap k) (by omega) +
        ungradedStasheffDiffMultilinear f.ungradedMap d n +
        ungradedStasheffMulMultilinear f.ungradedMap n with hΦ
    have hΦa (a : Fin n → A) (x : M) : Φ a x =
        ∑ k : Fin (n + 1), f.ungradedMap (n - k) (fun l => a ⟨k + l, by omega⟩)
            (MM.toUngradedAInfinityRightModule.act k (fun l => a ⟨l, by omega⟩) x) +
          ∑ k : Fin (n + 1), NN.toUngradedAInfinityRightModule.act (n - k)
            (fun l => a ⟨k + l, by omega⟩)
            (f.ungradedMap k (fun l => a ⟨l, by omega⟩) x) +
          ungradedStasheffDiff f.ungradedMap d n a x + ungradedStasheffMul f.ungradedMap n a x := by
      simp only [hΦ, _root_.add_apply, LinearMap.add_apply, _root_.sum_apply,
        LinearMap.sum_apply, MultilinearMap.compSplit_apply,
        ungradedStasheffDiffMultilinear_apply, ungradedStasheffMulMultilinear_apply]
    rw [← hΦa, eq_zero_of_forall_evalNat_apply_eq_zero (𝒜 := 𝒜) (Φ := Φ) MM.grading
      fun {x e} hx deg b hb => ?_, _root_.zero_apply, LinearMap.zero_apply]
    rw [evalNat_def, hΦa]
    exact f.ungradedRelation_of_mem n hx deg b hb

/-- The component `f_{n+1}` of the ungraded morphism is the unsuspended component of `f` with `n`
algebra inputs. -/
@[simp]
theorem toUngradedAInfinityRightModuleHom_map [CharP R 2] (f : AInfinityRightModuleHom MM NN)
    (n : ℕ) (a : Fin n → A) (x : M) :
    f.toUngradedAInfinityRightModuleHom.map n a x = f.component n x a :=
  (rfl)

/-- The first component of the ungraded morphism is the linear part of `f`. -/
theorem toUngradedAInfinityRightModuleHom_map_zero [CharP R 2] (f : AInfinityRightModuleHom MM NN)
    (a : Fin 0 → A) (x : M) :
    f.toUngradedAInfinityRightModuleHom.map 0 a x = f.linearPart x := by
  rw [toUngradedAInfinityRightModuleHom_map, component_zero_apply]

/-! ### Functoriality -/

/-- **Forgetting the grading preserves identities.** -/
@[simp]
theorem toUngradedAInfinityRightModuleHom_id [CharP R 2] :
    (AInfinityRightModuleHom.id MM).toUngradedAInfinityRightModuleHom =
      UngradedAInfinityRightModuleHom.id MM.toUngradedAInfinityRightModule := by
  ext n a x
  cases n with
  | zero =>
    rw [toUngradedAInfinityRightModuleHom_map_zero, linearPart_id,
      UngradedAInfinityRightModuleHom.id_map_zero, LinearMap.id_apply]
  | succ n =>
    rw [toUngradedAInfinityRightModuleHom_map, component_id_of_pos MM n.succ_pos,
      UngradedAInfinityRightModuleHom.id_map_add_one]
    rfl

/-- On homogeneous inputs in characteristic two, the component of a composite with `n` algebra
inputs is `∑_{i + j = n} g_{j+1}(f_{i+1}(x, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`. -/
private theorem evalNat_component_comp_of_mem [CharP R 2] (g : AInfinityRightModuleHom NN PP)
    (f : AInfinityRightModuleHom MM NN) (n : ℕ) {x : M} {e : ℤ} (hx : x ∈ MM.grading.piece e)
    (deg : ℕ → ℤ) (b : ℕ → A) (hb : ∀ i < n, b i ∈ 𝒜 (deg i)) :
    evalNat ((g.comp f).component n x) b = ∑ k ∈ range (n + 1),
      evalNat (g.component (n - k) (evalNat (f.component k x) b)) fun j => b (k + j) := by
  have hb' := mem_toAInfinityAlgebra_grading_piece (h := h) hb
  have hc := (g.comp f).taylor_tmul_of_tprod_of_mem n hx deg b hb'
  rw [taylor_comp, LinearMap.comp_apply, barMap_tmul_of_tprod, map_sum,
    Finset.sum_congr rfl fun k hk ↦
      AInfinityRightModule.apply_comp_subword_of_mem
        (f := fun r ↦ f.component r) (h := fun r ↦ g.component r)
        f.taylor_tmul_of_tprod
        (fun r y p hy b db hb ↦ by
          simpa only [zero_sub, sub_eq_add_neg, zero_add] using
            f.component_mem_piece r hy b db hb)
        g.taylor_tmul_of_tprod (q := 0)
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hx deg b hb'] at hc
  -- In characteristic two every sign `(-1) ^ k` acts trivially.
  simpa only [← negOnePow_smul_eq_negOnePowCast_smul,
    negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)] using hc.symm

/-- **Forgetting the grading preserves composition.** -/
@[simp]
theorem toUngradedAInfinityRightModuleHom_comp [CharP R 2] (g : AInfinityRightModuleHom NN PP)
    (f : AInfinityRightModuleHom MM NN) :
    (g.comp f).toUngradedAInfinityRightModuleHom =
      g.toUngradedAInfinityRightModuleHom.comp f.toUngradedAInfinityRightModuleHom := by
  refine UngradedAInfinityRightModuleHom.ext (funext fun n => ?_)
  -- Both sides are multilinear in the algebra inputs; compare them on homogeneous inputs.
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_evalNat_apply_eq_zero (𝒜 := 𝒜) MM.grading fun {x e} hx deg b hb => ?_
  rw [evalNat_def, _root_.sub_apply, LinearMap.sub_apply, sub_eq_zero,
    toUngradedAInfinityRightModuleHom_map, UngradedAInfinityRightModuleHom.comp_map_apply,
    ← evalNat_def, evalNat_component_comp_of_mem g f n hx deg b hb]
  simp only [evalNat_def, toUngradedAInfinityRightModuleHom_map]
  exact (Fin.sum_univ_eq_sum_range (fun k => g.component (n - k) (f.component k x fun l => b l)
    fun l => b (k + l)) (n + 1)).symm

end AInfinityRightModuleHom

end TauCeti
