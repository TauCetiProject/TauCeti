/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Pi
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.RingTheory.RootsOfUnity.SumOfRootsOfUnity
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# Symmetrizing finite theta-path data

Changing bases at the nodes sends an edge matrix `S` from `p` to `q` to `g_q⁻¹ S g_p`.
This operation commutes with restricting the edge set (`changeEdgeBases_restrict`).
The pullback on functions, weighted by the edge characters at `det g_q / det g_p`, is a
representation. If the seed's level fixes the seed under weighted pullback, summing over its
cosets gives a datum invariant under the full basis-change group. This preserves left-invertible
support on the required edges.
When the basis-change group is finite, each coefficient for an indicator seed is a sum of at most
as many roots of unity as there are cosets. The same bound holds for a finite-index seed level
whose weighted action fixes the indicator (`isSumOfRootsOfUnity_relNorm_indicator_of_fixed`).
More generally, it suffices that the character weights of all group elements whose translates
land in the indicator set have finite order
(`isSumOfRootsOfUnity_relNorm_indicator_of_isOfFinOrder`).
In the period pairing each coset contributes the same value, rather than a new period.

This is the finite symmetrization used by `New.Data.firstPathDatum` and
`New.Data.sum_firstPathDatum_mul` in [grh-lean, GridFirstColumns.lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean
-/

public section

open Matrix

namespace TauCeti.ThetaLift

variable {R C V E G : Type*} [CommRing R] [CommSemiring C] [Group G]
  {r : V → ℕ} (p q : E → V)

/-- The type of tuples of rectangular matrices on the edges of a theta path. -/
abbrev EdgeTuple (R : Type*) {V E : Type*} (r : V → ℕ) (p q : E → V) :=
  (e : E) → Matrix (Fin (r (q e))) (Fin (r (p e))) R

/-- The basis change of a tuple of edge matrices, acting on the right. -/
def changeEdgeBases (g : ∀ v, GL (Fin (r v)) R)
    (S : EdgeTuple R r p q) : EdgeTuple R r p q :=
  fun e ↦ (g (q e))⁻¹.val * S e * (g (p e)).val

/-- On an edge the new matrix is obtained using the inverse target basis change and the source
basis change. -/
@[simp] theorem changeEdgeBases_apply (g : ∀ v, GL (Fin (r v)) R)
    (S : EdgeTuple R r p q) (e : E) :
    changeEdgeBases p q g S e = (g (q e))⁻¹.val * S e * (g (p e)).val := (rfl)

/-- Restricting to a finite set of edges commutes with changing the node bases. -/
theorem changeEdgeBases_restrict (w : Finset E) (g : ∀ v, GL (Fin (r v)) R)
    (S : EdgeTuple R r p q) :
    changeEdgeBases (fun e : w ↦ p e.val) (fun e : w ↦ q e.val) g (w.restrict S) =
      w.restrict (changeEdgeBases p q g S) := by
  funext e
  simp only [Finset.restrict_def, changeEdgeBases_apply]

/-- The identity family leaves all edge matrices unchanged. -/
@[simp] theorem changeEdgeBases_one (S : EdgeTuple R r p q) :
    changeEdgeBases p q 1 S = S := by
  funext e
  simp

/-- Successive basis changes act by the ordered product of the two families. -/
@[simp] theorem changeEdgeBases_mul (g h : ∀ v, GL (Fin (r v)) R)
    (S : EdgeTuple R r p q) :
    changeEdgeBases p q h (changeEdgeBases p q g S) = changeEdgeBases p q (g * h) S := by
  funext e
  simp [_root_.mul_inv_rev, Matrix.mul_assoc]

-- Convert the right change of bases into a left action for `Representation.funLeft`.
@[instance_reducible] private def edgeBasisMulAction (g : G →* ∀ v, GL (Fin (r v)) R) :
    MulAction G (EdgeTuple R r p q) where
  smul k := changeEdgeBases p q (g k⁻¹)
  one_smul S := (by simp : changeEdgeBases p q (g (1 : G)⁻¹) S = S)
  mul_smul k l S := (by simp [_root_.mul_inv_rev] :
    changeEdgeBases p q (g (k * l)⁻¹) S =
      changeEdgeBases p q (g k⁻¹) (changeEdgeBases p q (g l⁻¹) S))

private theorem edgeBasisMulAction_inv_smul (g : G →* ∀ v, GL (Fin (r v)) R) (k : G)
    (S : EdgeTuple R r p q) :
    letI := edgeBasisMulAction p q g
    k⁻¹ • S = changeEdgeBases p q (g k) S :=
  congrArg (fun l : G ↦ changeEdgeBases p q (g l) S) (inv_inv k)

variable [Fintype E] (g : G →* ∀ v, GL (Fin (r v)) R) (χ : E → Rˣ →* C)

/-- The product of edge characters at the ratios of target to source determinants. -/
def edgeDetCharacter : G →* C where
  toFun k := ∏ e, χ e ((g k (q e)).det * (g k (p e)).det⁻¹)
  map_one' := by simp
  map_mul' k l := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp only [map_mul, Pi.mul_apply, _root_.mul_inv_rev]
    ac_rfl

/-- The edge determinant character evaluated on a basis change. -/
theorem edgeDetCharacter_apply (k : G) :
    edgeDetCharacter p q g χ k = ∏ e, χ e ((g k (q e)).det * (g k (p e)).det⁻¹) := (rfl)

/-- The representation on edge data by pullback and the determinant character. -/
def edgeDatumRepresentation : Representation C G (EdgeTuple R r p q → C) :=
  letI := edgeBasisMulAction p q g
  (Representation.ofLinearCharacter (edgeDetCharacter p q g χ).toHomUnits).funLeft
    (EdgeTuple R r p q)

/-- Evaluation of the weighted pullback at a tuple of edge matrices. -/
@[simp] theorem edgeDatumRepresentation_apply (k : G)
    (f : EdgeTuple R r p q → C) (S : EdgeTuple R r p q) :
    edgeDatumRepresentation p q g χ k f S =
      edgeDetCharacter p q g χ k * f (changeEdgeBases p q (g k) S) := by
  simp only [edgeDatumRepresentation, Representation.funLeft_apply,
    Representation.ofLinearCharacter_apply, MonoidHom.coe_toHomUnits, edgeBasisMulAction_inv_smul]

variable {p q g χ} {J : Subgroup G} [Fintype (G ⧸ J)]


/-- The coset sum of a level-invariant datum is invariant under the full basis-change group
for the weighted action. Here `J` is the subgroup fixing the seed with its character weight. -/
theorem edgeDetCharacter_mul_relNorm_changeEdgeBases {f : EdgeTuple R r p q → C}
    (hf : ∀ j : J, edgeDatumRepresentation p q g χ j f = f) (k : G) (S : EdgeTuple R r p q) :
    edgeDetCharacter p q g χ k *
        (edgeDatumRepresentation p q g χ).relNorm J f (changeEdgeBases p q (g k) S) =
      (edgeDatumRepresentation p q g χ).relNorm J f S := by
  rw [← edgeDatumRepresentation_apply, Representation.relNorm_apply_eq_self _ hf k]

/-- Symmetrization preserves any left-invertibility requirement on a specified edge. -/
theorem exists_mul_eq_one_of_relNorm_ne_zero {f : EdgeTuple R r p q → C}
    {S : EdgeTuple R r p q} {e : E}
    (hf : ∀ T, f T ≠ 0 → ∃ L : Matrix (Fin (r (p e))) (Fin (r (q e))) R, L * T e = 1)
    (hS : (edgeDatumRepresentation p q g χ).relNorm J f S ≠ 0) :
    ∃ L : Matrix (Fin (r (p e))) (Fin (r (q e))) R, L * S e = 1 := by
  simp only [Representation.relNorm_apply, Finset.sum_apply, edgeDatumRepresentation_apply] at hS
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  apply (S e).exists_mul_eq_one_units_mul_units_iff (g x.out (q e))⁻¹ (g x.out (p e)) |>.mp
  simpa only [changeEdgeBases_apply] using hf _ (right_ne_zero_of_mul hx)

/-- If every group element sending `S` into `A` has a finite-order weight, the coefficient at `S`
of the symmetrized indicator is a sum of at most `[G : J]` roots of unity. -/
theorem isSumOfRootsOfUnity_relNorm_indicator_of_isOfFinOrder (A : Set (EdgeTuple R r p q))
    (S : EdgeTuple R r p q)
    (hχ : ∀ k : G, changeEdgeBases p q (g k) S ∈ A →
      IsOfFinOrder (edgeDetCharacter p q g χ k)) :
    IsSumOfRootsOfUnity (Fintype.card (G ⧸ J))
      ((edgeDatumRepresentation p q g χ).relNorm J (A.indicator 1) S) := by
  classical
  have hsum : (edgeDatumRepresentation p q g χ).relNorm J (A.indicator 1) S =
      ∑ x ∈ Finset.univ.filter (fun x : G ⧸ J ↦ changeEdgeBases p q (g x.out) S ∈ A),
        edgeDetCharacter p q g χ x.out := by
    rw [Finset.sum_filter, Representation.relNorm_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : changeEdgeBases p q (g x.out) S ∈ A <;> simp [h, Set.indicator]
  rw [hsum]
  refine (IsSumOfRootsOfUnity.sum fun x hx ↦ .of_isOfFinOrder ?_).mono ?_
  · exact hχ x.out (Finset.mem_filter.mp hx).2
  · simpa using Finset.card_le_univ _

/-- For a finite basis-change group, a coefficient of the symmetrized indicator is a sum of at
most `[G : J]` roots of unity. -/
theorem isSumOfRootsOfUnity_relNorm_indicator [Finite G] (A : Set (EdgeTuple R r p q))
    (S : EdgeTuple R r p q) :
    IsSumOfRootsOfUnity (Fintype.card (G ⧸ J))
      ((edgeDatumRepresentation p q g χ).relNorm J (A.indicator 1) S) :=
  isSumOfRootsOfUnity_relNorm_indicator_of_isOfFinOrder A S fun k _ ↦
    (edgeDetCharacter p q g χ).isOfFinOrder (isOfFinOrder_of_finite k)

/-- If the weighted action of the finite-index seed level fixes the indicator, every coefficient
of its symmetrization is a sum of at most `[G : J]` roots of unity. -/
theorem isSumOfRootsOfUnity_relNorm_indicator_of_fixed (A : Set (EdgeTuple R r p q))
    (hf : ∀ j : J, edgeDatumRepresentation p q g χ j (A.indicator 1) = A.indicator 1)
    (S : EdgeTuple R r p q) :
    IsSumOfRootsOfUnity (Fintype.card (G ⧸ J))
      ((edgeDatumRepresentation p q g χ).relNorm J (A.indicator 1) S) := by
  refine isSumOfRootsOfUnity_relNorm_indicator_of_isOfFinOrder A S fun k hT ↦ ?_
  obtain ⟨n, hn, _, hkn⟩ := J.exists_pow_mem_of_index_ne_zero J.index_ne_zero_of_finite k
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  let T := changeEdgeBases p q (g k) S
  have hfixed := congrFun (hf ⟨k ^ n, hkn⟩) T
  rw [edgeDatumRepresentation_apply, Set.indicator_of_mem hT, Pi.one_apply] at hfixed
  by_cases hmem : changeEdgeBases p q (g (k ^ n)) T ∈ A
  · rwa [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, map_pow] at hfixed
  · rw [Set.indicator_of_notMem hmem, mul_zero] at hfixed
    exact eq_of_zero_eq_one hfixed _ _

/-- Pairing the coset sum with a period that transforms by the edge character multiplies the
original pairing by the number of cosets. -/
theorem sum_relNorm_mul_period [Fintype (EdgeTuple R r p q)] (f P : EdgeTuple R r p q → C)
    (hP : ∀ k : G, ∀ S : EdgeTuple R r p q,
      P (changeEdgeBases p q (g k) S) = edgeDetCharacter p q g χ k * P S) :
    ∑ S, (edgeDatumRepresentation p q g χ).relNorm J f S * P S =
      (Fintype.card (G ⧸ J) : C) * ∑ S, f S * P S := by
  have htranslate (k : G) :
      ∑ S, edgeDatumRepresentation p q g χ k f S * P S = ∑ S, f S * P S := by
    let _ := edgeBasisMulAction p q g
    refine Fintype.sum_equiv (MulAction.toPerm k⁻¹) _ _ fun S ↦ ?_
    have he (T : EdgeTuple R r p q) : (MulAction.toPerm k⁻¹ : Equiv.Perm (EdgeTuple R r p q)) T =
        changeEdgeBases p q (g k) T := edgeBasisMulAction_inv_smul p q g k T
    rw [he, edgeDatumRepresentation_apply, hP, mul_left_comm, mul_assoc]
  simp only [Representation.relNorm_apply, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [htranslate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype (G ⧸ J)] in
/-- The indicator of a prescribed reduction on each edge is fixed by the seed level if both
endpoint basis changes reduce to the identity and the edge character product is trivial there.
The reduction may differ on the two halves of the path. -/
theorem edgeDatumRepresentation_indicator_reduction_eq {A : E → Type*} [∀ e, CommRing (A e)]
    (red : ∀ e, R →+* A e) (I : ∀ e, Matrix (Fin (r (q e))) (Fin (r (p e))) (A e))
    (k : G) (hp : ∀ e, (g k (p e)).map (red e) = 1) (hq : ∀ e, (g k (q e)).map (red e) = 1)
    (hχ : edgeDetCharacter p q g χ k = 1) :
    let A₀ : Set (EdgeTuple R r p q) := {S | ∀ e, (S e).map (red e) = I e}
    edgeDatumRepresentation p q g χ k (A₀.indicator 1) = A₀.indicator 1 := by
  intro A₀
  funext S
  have hmap (e : E) : (changeEdgeBases p q (g k) S e).map (red e) = (S e).map (red e) := by
    simp only [changeEdgeBases_apply, Matrix.map_mul, ← GeneralLinearGroup.val_map_apply]
    rw [map_inv (GeneralLinearGroup.map (red e)), hp e, hq e, inv_one]
    simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one]
  rw [edgeDatumRepresentation_apply, hχ, one_mul]
  have hmem : changeEdgeBases p q (g k) S ∈ A₀ ↔ S ∈ A₀ := by
    simp only [A₀, Set.mem_ofPred_eq, hmap]
  by_cases h : S ∈ A₀
  · simp only [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h, Pi.one_apply]
  · rw [Set.indicator_of_notMem (hmem.not.mpr h), Set.indicator_of_notMem h]

end TauCeti.ThetaLift
