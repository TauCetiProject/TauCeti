/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.FunLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.End.Fitting
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The number of nilpotent matrices over a finite field

Over a field with `q` elements there are exactly `q ^ (n * (n - 1))` nilpotent `n × n` matrices
(Fine–Herstein). This is `TauCeti.nilpotent_matrix_count`; its basis-free form
`TauCeti.natCard_isNilpotent_end` counts the nilpotent endomorphisms of an `n`-dimensional space.

The proof follows Crabb. Every endomorphism `f` of an `n`-dimensional space `V` has a Fitting
decomposition `V = U ⊕ W` into its generalized kernel `U = ⨆ i, ker (f ^ i)`, on which it is
nilpotent, and its stable range `W = ⨅ i, range (f ^ i)`, on which it is invertible. Write
`A = K ^ k` and `B = K ^ (n - k)`. A frame `e : A × B ≃ V` together with a nilpotent `a` on `A`
and an automorphism `b` of `B` determines the endomorphism `e.conj (a.prodMap b)`, and the
triples giving `f` correspond to the pairs of isomorphisms `A ≃ U` and `B ≃ W`. Counting the
triples in two ways gives `TauCeti.natCard_finrank_iSup_ker_pow_mul_natCard_GL`:
the number of endomorphisms whose generalized kernel has dimension `k`, multiplied by `|GLₖ|`,
is `|GLₙ| · |Nilₖ|`. Summing over `k`,
`∑_{k ≤ n} |Nilₖ| / |GLₖ| = q ^ (n ^ 2) / |GLₙ|`, and the same identity holds with `|Nilₖ|`
replaced by `q ^ (k * (k - 1))`; comparing the two identities at `n` and `n - 1` gives the count.

## Main results

* `TauCeti.natCard_finrank_iSup_ker_pow_mul_natCard_GL`: the endomorphisms of `V` with a
  `k`-dimensional generalized kernel number `|GLₙ| · |Nilₖ| / |GLₖ|`.
* `TauCeti.nilpotent_matrix_count`: there are `q ^ (n * (n - 1))` nilpotent `n × n` matrices
  over a field with `q` elements.
* `TauCeti.natCard_isNilpotent_end`: an `n`-dimensional space over a field with `q` elements
  has `q ^ (n * (n - 1))` nilpotent endomorphisms.

## References

* N. J. Fine and I. N. Herstein, *The probability that a matrix be nilpotent*, Illinois J. Math.
  **2** (1958), 499–504, Theorem 1.
* M. C. Crabb, *Counting nilpotent endomorphisms*, Finite Fields Appl. **12** (2006), 151–154.
* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, Corollary 2.5.
-/

public section

open Module LinearMap

namespace TauCeti

section Transport

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The nilpotent endomorphisms of an `n`-dimensional space are counted by the nilpotent
`n × n` matrices. -/
private theorem natCard_isNilpotent_end_eq_matrix [FiniteDimensional K M] :
    Nat.card {a : Module.End K M // IsNilpotent a} =
      Nat.card {a : Matrix (Fin (finrank K M)) (Fin (finrank K M)) K // IsNilpotent a} := by
  let e₀ : M ≃ₗ[K] (Fin (finrank K M) → K) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let σ : Module.End K M ≃+* Matrix (Fin (finrank K M)) (Fin (finrank K M)) K :=
    e₀.conjRingEquiv.trans Matrix.toLinAlgEquiv'.symm.toRingEquiv
  exact Nat.card_congr (σ.toEquiv.subtypeEquiv fun a ↦ (IsNilpotent.map_iff σ.injective).symm)

end Transport

section Fibre

variable {K V A B : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]

/-- The isomorphism from `A` onto a submodule `p` induced by `e : A × B ≃ V` when `e` maps
exactly the vectors with vanishing second coordinate into `p`. -/
private noncomputable def equivFstOfApplyMemIff (e : (A × B) ≃ₗ[K] V) (p : Submodule K V)
    (hp : ∀ x, e x ∈ p ↔ x.2 = 0) : A ≃ₗ[K] p where
  toFun a := ⟨e (a, 0), (hp (a, 0)).2 rfl⟩
  invFun v := (e.symm v).1
  map_add' a a' := Subtype.ext <| by
    rw [Submodule.coe_add, ← map_add, Prod.mk_add_mk, add_zero]
  map_smul' c a := Subtype.ext <| by
    rw [Submodule.coe_smul, ← map_smul, Prod.smul_mk, smul_zero, RingHom.id_apply]
  left_inv a := by simp
  right_inv v := Subtype.ext <| by
    have h2 : (e.symm v).2 = 0 := (hp _).1 (by simp)
    have hx : ((e.symm v).1, (0 : B)) = e.symm v := Prod.ext rfl h2.symm
    exact (congrArg e hx).trans (e.apply_symm_apply v)

@[simp]
private theorem coe_equivFstOfApplyMemIff_apply (e : (A × B) ≃ₗ[K] V) (p : Submodule K V)
    (hp : ∀ x, e x ∈ p ↔ x.2 = 0) (a : A) : (equivFstOfApplyMemIff e p hp a : V) = e (a, 0) :=
  rfl

/-- The isomorphism from `B` onto a submodule `p` induced by `e : A × B ≃ V` when `e` maps
exactly the vectors with vanishing first coordinate into `p`. -/
private noncomputable def equivSndOfApplyMemIff (e : (A × B) ≃ₗ[K] V) (p : Submodule K V)
    (hp : ∀ x, e x ∈ p ↔ x.1 = 0) : B ≃ₗ[K] p :=
  equivFstOfApplyMemIff ((LinearEquiv.prodComm K B A).trans e) p fun y ↦ hp (y.2, y.1)

@[simp]
private theorem coe_equivSndOfApplyMemIff_apply (e : (A × B) ≃ₗ[K] V) (p : Submodule K V)
    (hp : ∀ x, e x ∈ p ↔ x.1 = 0) (b : B) : (equivSndOfApplyMemIff e p hp b : V) = e (0, b) :=
  rfl

/-- The data of a frame `A × B ≃ V`, a nilpotent endomorphism of `A` and an automorphism
of `B`. -/
@[ext]
private structure BlockData (K V A B : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] where
  /-- The frame. -/
  frame : (A × B) ≃ₗ[K] V
  /-- The nilpotent block. -/
  nil : Module.End K A
  isNilpotent_nil : IsNilpotent nil
  /-- The invertible block. -/
  aut : B ≃ₗ[K] B

/-- Block data are triples of a frame, a nilpotent endomorphism and an automorphism. -/
private def BlockData.equivProd :
    BlockData K V A B ≃
      ((A × B) ≃ₗ[K] V) × {a : Module.End K A // IsNilpotent a} × (B ≃ₗ[K] B) where
  toFun t := (t.frame, ⟨t.nil, t.isNilpotent_nil⟩, t.aut)
  invFun p := ⟨p.1, p.2.1.val, p.2.1.property, p.2.2⟩

/-- The endomorphism `e.conj (a.prodMap b)` of `V` determined by block data `(e, a, b)`. -/
private noncomputable def BlockData.toEnd (t : BlockData K V A B) : Module.End K V :=
  t.frame.conj (t.nil.prodMap t.aut.toLinearMap)

private theorem BlockData.toEnd_apply (t : BlockData K V A B) (x : A × B) :
    t.toEnd (t.frame x) = t.frame (t.nil x.1, t.aut x.2) := by
  simp [BlockData.toEnd, LinearEquiv.conj_apply_apply]

private theorem BlockData.apply_mem_iSup_ker_pow_iff {t : BlockData K V A B}
    {f : Module.End K V} (h : t.toEnd = f) (x : A × B) :
    t.frame x ∈ ⨆ i, ker (f ^ i) ↔ x.2 = 0 := by
  subst h
  exact t.frame.apply_mem_iSup_ker_pow_conj_prodMap_iff t.isNilpotent_nil t.aut.injective x

private theorem BlockData.apply_mem_iInf_range_pow_iff {t : BlockData K V A B}
    {f : Module.End K V} (h : t.toEnd = f) (x : A × B) :
    t.frame x ∈ ⨅ i, range (f ^ i) ↔ x.1 = 0 := by
  subst h
  exact t.frame.apply_mem_iInf_range_pow_conj_prodMap_iff t.isNilpotent_nil t.aut.surjective x

variable [FiniteDimensional K V]

/-- The block data assembled from isomorphisms `φ`, `ψ` onto the two Fitting summands of `f`:
the frame `A × B ≃ U ⊕ W = V` and the two restrictions of `f`, transported along `φ` and `ψ`. -/
private noncomputable def fittingBlockData (f : Module.End K V)
    (φ : A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) (ψ : B ≃ₗ[K] ↥(⨅ i, range (f ^ i))) :
    BlockData K V A B where
  frame := (φ.prodCongr ψ).trans
    (Submodule.prodEquivOfIsCompl _ _ (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow f))
  nil := φ.symm.conjRingEquiv (f.restrict (LinearMap.mapsTo_iSup_ker_pow f))
  isNilpotent_nil := (LinearMap.isNilpotent_restrict_iSup_ker_pow f).map _
  aut := ψ.trans ((LinearEquiv.ofBijective (f.restrict (LinearMap.mapsTo_iInf_range_pow f))
    (LinearMap.bijective_restrict_iInf_range_pow f)).trans ψ.symm)

@[simp]
private theorem fittingBlockData_frame_apply (f : Module.End K V)
    (φ : A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) (ψ : B ≃ₗ[K] ↥(⨅ i, range (f ^ i))) (x : A × B) :
    (fittingBlockData f φ ψ).frame x = (φ x.1 : V) + ψ x.2 :=
  rfl

private theorem apply_fittingBlockData_nil (f : Module.End K V)
    (φ : A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) (ψ : B ≃ₗ[K] ↥(⨅ i, range (f ^ i))) (a : A) :
    (φ ((fittingBlockData f φ ψ).nil a) : V) = f (φ a) := by
  simp only [fittingBlockData, LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply]
  exact LinearMap.coe_restrict_apply _ _

private theorem apply_fittingBlockData_aut (f : Module.End K V)
    (φ : A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) (ψ : B ≃ₗ[K] ↥(⨅ i, range (f ^ i))) (b : B) :
    (ψ ((fittingBlockData f φ ψ).aut b) : V) = f (ψ b) := by
  simp only [fittingBlockData, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.ofBijective_apply]
  exact LinearMap.coe_restrict_apply _ _

private theorem toEnd_fittingBlockData (f : Module.End K V)
    (φ : A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) (ψ : B ≃ₗ[K] ↥(⨅ i, range (f ^ i))) :
    (fittingBlockData f φ ψ).toEnd = f := by
  ext v
  obtain ⟨x, rfl⟩ := (fittingBlockData f φ ψ).frame.surjective v
  rw [BlockData.toEnd_apply, fittingBlockData_frame_apply, fittingBlockData_frame_apply,
    apply_fittingBlockData_nil, apply_fittingBlockData_aut, map_add]

/-- **The fibres of block data.** The block data `(e, a, b)` with `e.conj (a.prodMap b) = f`
correspond to the pairs of isomorphisms from `A` and `B` onto the generalized kernel and the
stable range of `f`. -/
private noncomputable def blockDataFiberEquiv (f : Module.End K V) :
    {t : BlockData K V A B // t.toEnd = f} ≃
      (A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) × (B ≃ₗ[K] ↥(⨅ i, range (f ^ i))) where
  toFun t :=
    (equivFstOfApplyMemIff t.val.frame _ (BlockData.apply_mem_iSup_ker_pow_iff t.property),
      equivSndOfApplyMemIff t.val.frame _ (BlockData.apply_mem_iInf_range_pow_iff t.property))
  invFun p := ⟨fittingBlockData f p.1 p.2, toEnd_fittingBlockData f p.1 p.2⟩
  left_inv := by
    rintro ⟨t, h⟩
    have hU (x : A) : f (t.frame (x, 0)) = t.frame (t.nil x, 0) := by
      rw [← h, BlockData.toEnd_apply, map_zero]
    have hW (y : B) : f (t.frame (0, y)) = t.frame (0, t.aut y) := by
      rw [← h, BlockData.toEnd_apply, map_zero]
    refine Subtype.ext (BlockData.ext ?_ ?_ ?_)
    · ext x
      simp [← map_add]
    · ext x
      exact (equivFstOfApplyMemIff t.frame _ (BlockData.apply_mem_iSup_ker_pow_iff h)).injective
        (Subtype.ext ((apply_fittingBlockData_nil f _ _ x).trans (hU x)))
    · ext y
      exact (equivSndOfApplyMemIff t.frame _ (BlockData.apply_mem_iInf_range_pow_iff h)).injective
        (Subtype.ext ((apply_fittingBlockData_aut f _ _ y).trans (hW y)))
  right_inv := by
    rintro ⟨φ, ψ⟩
    refine Prod.ext ?_ ?_ <;> ext <;> simp

variable [FiniteDimensional K A] [FiniteDimensional K B]

/-- If `dim V = dim A + dim B`, the pairs of isomorphisms from `A` and `B` onto the two Fitting
summands of `f` number `|GLₐ| · |GL_b|` when the generalized kernel of `f` has the dimension `a`
of `A`, and there are none otherwise. -/
private theorem natCard_prod_linearEquiv_fitting (hV : finrank K V = finrank K A + finrank K B)
    (f : Module.End K V) :
    Nat.card ((A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) × (B ≃ₗ[K] ↥(⨅ i, range (f ^ i)))) =
      if finrank K ↥(⨆ i, ker (f ^ i)) = finrank K A then
        Nat.card (GL (Fin (finrank K A)) K) * Nat.card (GL (Fin (finrank K B)) K) else 0 := by
  rw [Nat.card_prod]
  split_ifs with hf
  · have hW : finrank K ↥(⨅ i, range (f ^ i)) = finrank K B := by
      have := Submodule.finrank_add_eq_of_isCompl
        (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow f)
      omega
    rw [natCard_linearEquiv_eq_natCard_GL K rfl hf, natCard_linearEquiv_eq_natCard_GL K rfl hW]
  · have : IsEmpty (A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) := ⟨fun e ↦ hf e.finrank_eq.symm⟩
    rw [Nat.card_of_isEmpty, zero_mul]

variable [Finite K]

/-- **Counting block data in two ways.** If `dim V = dim A + dim B`, the endomorphisms of `V`
whose generalized kernel has the dimension `a` of `A`, weighted by `|GLₐ| · |GL_b|`, are counted
by the triples of a frame `A × B ≃ V`, a nilpotent endomorphism of `A` and an automorphism
of `B`. -/
private theorem natCard_finrank_iSup_ker_pow_mul_aux
    (hV : finrank K V = finrank K A + finrank K B) :
    Nat.card {f : Module.End K V // finrank K ↥(⨆ i, ker (f ^ i)) = finrank K A} *
        (Nat.card (GL (Fin (finrank K A)) K) * Nat.card (GL (Fin (finrank K B)) K)) =
      Nat.card (GL (Fin (finrank K V)) K) * Nat.card {a : Module.End K A // IsNilpotent a} *
        Nat.card (GL (Fin (finrank K B)) K) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have : Finite A := Module.finite_of_finite K
  have : Finite B := Module.finite_of_finite K
  have : Finite (Module.End K V) := FunLike.finite _
  have : Finite (Module.End K A) := FunLike.finite _
  have : Finite ((A × B) ≃ₗ[K] V) := FunLike.finite _
  have : Finite (B ≃ₗ[K] B) := FunLike.finite _
  have : Finite (BlockData K V A B) := Finite.of_equiv _ BlockData.equivProd.symm
  let := Fintype.ofFinite (Module.End K V)
  calc
    _ = ∑ f : Module.End K V, Nat.card
          ((A ≃ₗ[K] ↥(⨆ i, ker (f ^ i))) × (B ≃ₗ[K] ↥(⨅ i, range (f ^ i)))) := by
      simp only [natCard_prod_linearEquiv_fitting hV, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card (BlockData K V A B) := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (BlockData.toEnd (K := K) (V := V)
        (A := A) (B := B))), Nat.card_sigma]
      exact Finset.sum_congr rfl fun f _ ↦ (Nat.card_congr (blockDataFiberEquiv f)).symm
    _ = _ := by
      rw [Nat.card_congr BlockData.equivProd, Nat.card_prod, Nat.card_prod, ← mul_assoc,
        natCard_linearEquiv_eq_natCard_GL K (by simp [hV]) rfl,
        natCard_linearEquiv_eq_natCard_GL K rfl rfl]

end Fibre

variable {K : Type*} [Field K] [Finite K]

/-- **Endomorphisms with a generalized kernel of given dimension.** Over a finite field, the
endomorphisms of an `n`-dimensional space whose generalized kernel `⨆ i, ker (f ^ i)` has
dimension `k ≤ n`, multiplied by `|GLₖ|`, number `|GLₙ| · |Nilₖ|`, where `Nilₖ` is the set of
nilpotent `k × k` matrices. -/
theorem natCard_finrank_iSup_ker_pow_mul_natCard_GL (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} (hk : k ≤ finrank K V) :
    Nat.card {f : Module.End K V // finrank K ↥(⨆ i, ker (f ^ i)) = k} *
        Nat.card (GL (Fin k) K) =
      Nat.card (GL (Fin (finrank K V)) K) *
        Nat.card {a : Matrix (Fin k) (Fin k) K // IsNilpotent a} := by
  have hA : finrank K (Fin k → K) = k := by simp
  have hB : finrank K (Fin (finrank K V - k) → K) = finrank K V - k := by simp
  have h := natCard_finrank_iSup_ker_pow_mul_aux (K := K) (V := V) (A := Fin k → K)
    (B := Fin (finrank K V - k) → K) (by omega)
  rw [← mul_assoc, natCard_isNilpotent_end_eq_matrix, hA] at h
  have hpos : 0 < Nat.card (GL (Fin (finrank K (Fin (finrank K V - k) → K))) K) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos h

/-- The order of `GLₖ` over a finite field is nonzero. -/
private theorem natCast_natCard_GL_ne_zero (k : ℕ) : (Nat.card (GL (Fin k) K) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- The order of `GLₙ₊₁` over a field with `q` elements is `|GLₙ| · q ^ n · (q ^ (n + 1) - 1)`. -/
private theorem natCast_card_GL_succ (n : ℕ) :
    (Nat.card (GL (Fin (n + 1)) K) : ℚ) =
      Nat.card (GL (Fin n) K) * (Nat.card K : ℚ) ^ n * ((Nat.card K : ℚ) ^ (n + 1) - 1) := by
  have hq : 1 ≤ Nat.card K := Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  rw [natCard_GL_fin, natCard_GL_fin, Finset.prod_range_succ, Nat.choose_succ_succ',
    Nat.choose_one_right]
  push_cast [Nat.one_le_pow _ _ hq]
  ring

/-- **The Crabb identity for the expected count.** Over a field with `q` elements,
`∑_{k ≤ n} q ^ (k (k - 1)) / |GLₖ| = q ^ (n ^ 2) / |GLₙ|`. -/
private theorem sum_pow_div_natCard_GL (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.card K : ℚ) ^ (k * (k - 1)) / Nat.card (GL (Fin k) K) =
      (Nat.card K : ℚ) ^ (n * n) / Nat.card (GL (Fin n) K) := by
  have hq : (Nat.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, natCast_card_GL_succ, Nat.add_sub_cancel]
    have hq1 : (Nat.card K : ℚ) ^ (n + 1) - 1 ≠ 0 := by
      have := natCast_natCard_GL_ne_zero (K := K) (n + 1)
      rw [natCast_card_GL_succ] at this
      exact right_ne_zero_of_mul this
    field_simp
    ring

/-- **The Crabb identity for nilpotent matrices.** Over a finite field,
`∑_{k ≤ n} |Nilₖ| / |GLₖ| = q ^ (n ^ 2) / |GLₙ|`, where `Nilₖ` is the set of nilpotent `k × k`
matrices. -/
private theorem sum_natCard_isNilpotent_div_natCard_GL (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.card {a : Matrix (Fin k) (Fin k) K // IsNilpotent a} : ℚ) /
          Nat.card (GL (Fin k) K) =
      (Nat.card K : ℚ) ^ (n * n) / Nat.card (GL (Fin n) K) := by
  classical
  have hn : finrank K (Fin n → K) = n := by simp
  -- Partition the endomorphisms of `Kⁿ` by the dimension of their generalized kernel.
  have hsum : ∑ k ∈ Finset.range (n + 1),
      Nat.card {f : Module.End K (Fin n → K) // finrank K ↥(⨆ i, ker (f ^ i)) = k} =
        Nat.card K ^ (n * n) := by
    have : Finite (Module.End K (Fin n → K)) := FunLike.finite _
    let := Fintype.ofFinite (Module.End K (Fin n → K))
    have hle (f : Module.End K (Fin n → K)) :
        finrank K ↥(⨆ i, ker (f ^ i)) ∈ Finset.range (n + 1) :=
      Finset.mem_range_succ_iff.2 ((Submodule.finrank_le _).trans hn.le)
    have hcard : Nat.card (Module.End K (Fin n → K)) = Nat.card K ^ (n * n) := by
      rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap, hn]
    rw [← hcard, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise fun f _ ↦ hle f]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum' : ∑ k ∈ Finset.range (n + 1),
      (Nat.card {f : Module.End K (Fin n → K) // finrank K ↥(⨆ i, ker (f ^ i)) = k} : ℚ) =
        (Nat.card K : ℚ) ^ (n * n) := by
    exact_mod_cast hsum
  rw [← hsum', Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ finrank K (Fin n → K) := (Finset.mem_range_succ_iff.1 hk).trans hn.ge
  have h := natCard_finrank_iSup_ker_pow_mul_natCard_GL (K := K) (Fin n → K) hk'
  rw [hn] at h
  rw [div_eq_div_iff (natCast_natCard_GL_ne_zero k) (natCast_natCard_GL_ne_zero n)]
  exact_mod_cast (h.trans (mul_comm _ _)).symm

/-- **Fine–Herstein.** Over a field with `q` elements there are exactly `q ^ (n * (n - 1))`
nilpotent `n × n` matrices; for `n = 0` the empty matrix is the unique one. -/
theorem nilpotent_matrix_count (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // IsNilpotent A} = Nat.card K ^ (n * (n - 1)) := by
  -- The difference of the two Crabb identities at `n` and at `n - 1` isolates the `n`-th term.
  have key : ((Nat.card {A : Matrix (Fin n) (Fin n) K // IsNilpotent A} : ℚ) -
      (Nat.card K : ℚ) ^ (n * (n - 1))) / Nat.card (GL (Fin n) K) = 0 := by
    have hdiff (m : ℕ) : ∑ k ∈ Finset.range (m + 1),
        ((Nat.card {A : Matrix (Fin k) (Fin k) K // IsNilpotent A} : ℚ) -
          (Nat.card K : ℚ) ^ (k * (k - 1))) / Nat.card (GL (Fin k) K) = 0 := by
      simp only [sub_div, Finset.sum_sub_distrib, sum_natCard_isNilpotent_div_natCard_GL,
        sum_pow_div_natCard_GL, sub_self]
    rcases n with _ | n
    · have h0 := hdiff 0
      rwa [Finset.sum_range_one] at h0
    · have h1 := hdiff (n + 1)
      rwa [Finset.sum_range_succ, hdiff n, zero_add] at h1
  rw [div_eq_zero_iff, sub_eq_zero] at key
  exact_mod_cast key.resolve_right (natCast_natCard_GL_ne_zero n)

/-- **Fine–Herstein, basis-free.** An `n`-dimensional space over a field with `q` elements has
exactly `q ^ (n * (n - 1))` nilpotent endomorphisms. -/
theorem natCard_isNilpotent_end (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    Nat.card {f : Module.End K V // IsNilpotent f} =
      Nat.card K ^ (finrank K V * (finrank K V - 1)) := by
  rw [natCard_isNilpotent_end_eq_matrix, nilpotent_matrix_count]

end TauCeti
