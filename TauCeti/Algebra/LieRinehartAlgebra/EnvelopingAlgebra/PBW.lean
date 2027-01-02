/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.AssociatedGraded
import TauCeti.Algebra.LieRinehartAlgebra.PolynomialRep
import TauCeti.Algebra.LieRinehartAlgebra.SemiDirectSum
import TauCeti.Algebra.Module.Projective.FreeComplement
import TauCeti.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# The Poincaré--Birkhoff--Witt theorem for Lie–Rinehart algebras

Let `(A, L)` be a Lie–Rinehart algebra over `R` whose `A`-module `L` is projective. This file proves
that the canonical map of `A`-algebras

`Sym_A(L) → gr V(A, L)`

from the symmetric algebra to the associated graded algebra of the enveloping algebra is an
isomorphism. For `A = R` with zero anchor, `V(A, L)` is the universal enveloping algebra of a Lie
algebra (`TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.universalEnvelopingAlgebraEquiv`); the
theorem applies to it through the zero action `LieRingModule.trivial` and the instance
`LieModule.IsTrivial.lieRinehartAlgebra` of `TauCeti.Algebra.LieRinehartAlgebra.Trivial`. It applies
to `L = Derivation R A A` when that module is projective over `A`.

## The argument

The map is surjective for every `L`, so only injectivity is at stake.

Suppose first that `L` has a basis `b` over `A`, indexed by a linearly ordered type. The enveloping
algebra acts on the polynomial algebra over `A` in the same variables through
`Module.Basis.lieRinehartPolynomialRep`. Evaluation at `1` sends the step of index `p` of the
filtration to polynomials of total degree at most `p`, and sends `a bᵢ₁ ⋯ bᵢₙ` with
`i₁ ≤ ⋯ ≤ iₙ` to the monomial `a zᵢ₁ ⋯ zᵢₙ`. Hence a homogeneous polynomial `P` of degree `n` is the
value of an element `v` of the step of index `n` whose symbol is the image of `P` in `gr V(A, L)`.
If that symbol vanishes, then `v` lies in the step of index `n - 1`, so `P` has degree at most
`n - 1` and vanishes.

For projective `L`, let `M` be the free `A`-module on `ℕ × L` with `L` acting on coefficients.
The semidirect sum `M ⋊ L` is a Lie–Rinehart algebra, which is free over `A` by the Eilenberg
swindle, and `L` is a retract of it as an `A`-module. So `Sym_A(L)` embeds in `Sym_A(M ⋊ L)`, and
naturality reduces the theorem to the free case. Rinehart's own reduction localizes `A` instead.

## Main results

* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.pbwAssociatedGradedMap_injective`: the canonical map
  is injective when `L` is projective.
* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.pbwAssociatedGradedEquiv`: **the
  Poincaré--Birkhoff--Witt theorem**, the isomorphism `Sym_A(L) ≃ₐ[A] gr V(A, L)`. It matches forms
  of degree `n` with homogeneous elements of degree `n` by
  `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.pbwAssociatedGradedMap_mem_gradedPiece_iff`.
* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.ιLie_injective`: a projective `L` embeds in
  `V(A, L)`; by `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.eq_zero_of_ιLie_mem_range_ιAlg` its
  image meets that of `A` only in zero.

## References

* G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc. 108
  (1963), 195–222, Theorem 3.1.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.LieRinehartAlgebra.EnvelopingAlgebra

open IsAlmostCommutative

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-! ### Free modules -/

section Basis

variable {R A L} {ι : Type*} [LinearOrder ι] (b : Module.Basis ι A L)

variable (R) in
/-- The representation of a Lie–Rinehart algebra with a basis on polynomials. -/
private def polynomialRep : Representation R A L (MvPolynomial ι A) where
  toLieHom := b.lieRinehartPolynomialRep R
  toLieHom_smul := b.lieRinehartPolynomialRep_smul
  toLieHom_apply_smul := b.lieRinehartPolynomialRep_apply_smul

variable (R) in
/-- The value at `1` of the action of `V(A, L)` on polynomials. -/
private def eval : EnvelopingAlgebra R A L →ₗ[R] MvPolynomial ι A :=
  LinearMap.applyₗ (1 : MvPolynomial ι A) ∘ₗ (polynomialRep R b).toAlgHom.toLinearMap

private theorem eval_ιAlg_mul (a : A) (v : EnvelopingAlgebra R A L) :
    eval R b (ιAlg R A L a * v) = a • eval R b v := by
  simp [eval]

private theorem eval_ιLie_mul (x : L) (v : EnvelopingAlgebra R A L) :
    eval R b (ιLie R A L x * v) = b.lieRinehartPolynomialRep R x (eval R b v) := by
  simp [eval, polynomialRep]

private theorem eval_one : eval R b (1 : EnvelopingAlgebra R A L) = 1 := by
  simp [eval]

private theorem eval_prod_mem (l : List L) :
    eval R b (l.map (ιLie R A L)).prod ∈ restrictTotalDegree ι A l.length := by
  induction l with
  | nil => simp [eval_one, mem_restrictTotalDegree]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, eval_ιLie_mul]
    exact b.lieRinehartPolynomialRep_mem_restrictTotalDegree x ih

/-- The evaluation sends the step of index `p` to polynomials of total degree at most `p`. -/
private theorem eval_mem {p : ℤ} {v : EnvelopingAlgebra R A L} (hv : v ∈ filtration R A L p) :
    eval R b v ∈ totalDegreeLE A p := by
  induction hv using filtration_induction with
  | zero => simp
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
  | mul_prod a l hl =>
    rw [eval_ιAlg_mul]
    refine Submodule.smul_mem _ a (totalDegreeLE_mono hl ?_)
    rw [totalDegreeLE_natCast]
    exact eval_prod_mem b l

/-- The evaluation of an ordered word in the basis is the corresponding monomial. -/
private theorem eval_word {w : List ι} (hw : w.Pairwise (· ≤ ·)) :
    eval R b ((w.map b).map (ιLie R A L)).prod =
      monomial (Multiset.toFinsupp (w : Multiset ι)) 1 := by
  induction w with
  | nil => simp [eval_one]
  | cons i w ih =>
    obtain ⟨hle, hw⟩ := List.pairwise_cons.1 hw
    rw [List.map_cons, List.map_cons, List.prod_cons, eval_ιLie_mul, ih hw,
      b.lieRinehartPolynomialRep_basis_monomial_of_le 1 fun j hj ↦ hle j (by simpa using hj),
      ← LieRinehartAlgebra.anchor_apply (R := R), Derivation.map_one_eq_zero, map_zero, add_zero]
    simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]

/-- A homogeneous polynomial of degree `n` is the evaluation of an element of the step of index `n`
of the filtration whose symbol is the image of the polynomial in `gr V(A, L)`. -/
private theorem exists_symbol_eq {n : ℕ} {P : MvPolynomial ι A} (hP : P.IsHomogeneous n) :
    ∃ v : filtration R A L n, eval R b v = P ∧ symbol R A L n v =
      pbwAssociatedGradedMap R A L ((SymmetricAlgebra.equivMvPolynomial b).symm P) := by
  classical
  rw [P.as_sum]
  refine Finset.sum_induction _ (fun P ↦ ∃ v : filtration R A L n, eval R b v = P ∧
    symbol R A L n v = pbwAssociatedGradedMap R A L
      ((SymmetricAlgebra.equivMvPolynomial b).symm P)) ?_ ⟨0, by simp⟩ fun σ hσ ↦ ?_
  · rintro P Q ⟨v, rfl, hv⟩ ⟨w, rfl, hw⟩
    exact ⟨v + w, by simp [hv, hw]⟩
  -- The monomial `a z^σ` is the evaluation of `a bᵢ₁ ⋯ bᵢₙ`, with the variables of `σ` in order.
  set w := (Finsupp.toMultiset σ).sort (· ≤ ·) with hw
  have hσw : Multiset.toFinsupp (w : Multiset ι) = σ := by simp [hw]
  have hlen : ((w.map b).length : ℤ) = n := by
    rw [List.length_map, hw, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree,
      not_imp_comm.1 hP.coeff_eq_zero (mem_support_iff.1 hσ)]
  refine ⟨⟨_, ιAlg_mul_prod_map_ιLie_mem_filtration (P.coeff σ) hlen.le⟩, ?_, ?_⟩
  · rw [eval_ιAlg_mul, eval_word b (Multiset.pairwise_sort _ _), hσw, smul_monomial, smul_eq_mul,
      mul_one]
  · have hword : ((w.map b).map (SymmetricAlgebra.ι A L)).prod = b.symmetricAlgebra σ := by
      rw [List.map_map, hw, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq,
        Finsupp.prod_map_toMultiset, Module.Basis.symmetricAlgebra_eq_prod]
      simp only [Function.comp_apply]
    have hmon : (monomial σ (P.coeff σ) : MvPolynomial ι A) = P.coeff σ •
        SymmetricAlgebra.equivMvPolynomial b ((w.map b).map (SymmetricAlgebra.ι A L)).prod := by
      rw [hword, Module.Basis.equivMvPolynomial_symmetricAlgebra_apply, smul_monomial,
        smul_eq_mul, mul_one]
    rw [hmon, map_smul, AlgEquiv.symm_apply_apply, map_smul, pbwAssociatedGradedMap_prod_map_ι,
      smul_symbol]
    exact symbol_congr hlen.symm rfl

include b in
/-- The canonical map `Sym_A(L) → gr V(A, L)` is injective when `L` has a basis over `A`. -/
private theorem pbwAssociatedGradedMap_injective_of_basis :
    Function.Injective (pbwAssociatedGradedMap R A L) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  set P := SymmetricAlgebra.equivMvPolynomial b s with hP
  choose v hv hv' using fun n ↦ exists_symbol_eq (R := R) b (homogeneousComponent_isHomogeneous n P)
  have hsum : ∑ n ∈ Finset.range (P.totalDegree + 1), symbol R A L n (v n) = 0 := by
    simp only [hv', ← map_sum, sum_homogeneousComponent]
    simpa [hP] using hs
  -- Symbols of distinct degrees are independent.
  have hsymbol : ∀ n ∈ Finset.range (P.totalDegree + 1), symbol R A L n (v n) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      ((isInternal_gradedPiece (isAlmostCommutative_filtration R A L)).submodule_iSupIndep.comp
        (Nat.cast_injective (R := ℤ))) _ _
      (fun n _ ↦ symbol_mem_gradedPiece n (v n)) hsum
  have hzero (n : ℕ) (hn : n ∈ Finset.range (P.totalDegree + 1)) :
      homogeneousComponent n P = 0 := by
    have h := eval_mem b ((symbol_eq_zero_iff _).1 (hsymbol n hn))
    rw [hv] at h
    obtain _ | n := n
    · rwa [totalDegreeLE_eq_bot (by simp), Submodule.mem_bot] at h
    · rw [Nat.cast_succ, add_sub_cancel_right, mem_totalDegreeLE_natCast] at h
      by_contra h0
      have := (homogeneousComponent_isHomogeneous (n + 1) P).totalDegree h0
      omega
  have : P = 0 := by rw [← sum_homogeneousComponent P, Finset.sum_eq_zero hzero]
  simpa [hP] using this

end Basis

/-! ### Projective modules -/

section Projective

variable [Module.Projective A L]

/-- The canonical map `Sym_A(L) → gr V(A, L)` is injective when `L` is projective over `A`. -/
theorem pbwAssociatedGradedMap_injective : Function.Injective (pbwAssociatedGradedMap R A L) := by
  -- Embed `L` in its semidirect sum with a free `A`-module of large rank, which is free over `A`.
  let ρ := (Representation.self R A L).finsupp (ℕ × L)
  have : Module.Free A (L × (ℕ × L →₀ A)) := Module.Projective.free_prod_finsupp A L
  have : Module.Free A ρ.SemiDirectSum :=
    .of_equiv (LinearEquiv.prodComm A _ _ ≪≫ₗ ρ.semiDirectSumEquivProd.symm)
  let : LinearOrder (Module.Free.ChooseBasisIndex A ρ.SemiDirectSum) :=
    IsWellOrder.linearOrder WellOrderingRel
  have hfree := pbwAssociatedGradedMap_injective_of_basis (R := R)
    (b := Module.Free.chooseBasis A ρ.SemiDirectSum)
  -- The projection to `L` retracts the map of symmetric algebras.
  have hretract : Function.LeftInverse (SymmetricAlgebra.mapₛₗ ρ.projr.toLinearMap')
      (SymmetricAlgebra.mapₛₗ ρ.inr.toLinearMap') := fun s ↦ by
    have hinr (x : L) : ρ.projr.toLinearMap' (ρ.inr.toLinearMap' x) = x := by
      rw [LieRinehartAlgebra.Hom.toLinearMap'_apply, LieRinehartAlgebra.Hom.toLinearMap'_apply]
      simp
    rw [← RingHom.comp_apply, SymmetricAlgebra.mapₛₗ_comp_mapₛₗ _ _ (LinearMap.id (R := A))
      (fun _ ↦ rfl) hinr, SymmetricAlgebra.mapₛₗ_eq_id (fun _ ↦ rfl) LinearMap.id_apply,
      RingHom.id_apply]
  have hnat : AssociatedGraded.map ρ.inr ∘ pbwAssociatedGradedMap R A L =
      pbwAssociatedGradedMap R A ρ.SemiDirectSum ∘ SymmetricAlgebra.mapₛₗ ρ.inr.toLinearMap' :=
    funext (AssociatedGraded.map_pbwAssociatedGradedMap ρ.inr)
  exact .of_comp (f := AssociatedGraded.map ρ.inr) (hnat ▸ hfree.comp hretract.injective)

/-- **The Poincaré--Birkhoff--Witt theorem of Rinehart.** For a Lie–Rinehart algebra `(A, L)` whose
module `L` is projective over `A`, the canonical map from the symmetric algebra of `L` to the
associated graded algebra of the enveloping algebra `V(A, L)` is an isomorphism of `A`-algebras. -/
def pbwAssociatedGradedEquiv : SymmetricAlgebra A L ≃ₐ[A] AssociatedGraded R A L :=
  AlgEquiv.ofBijective (pbwAssociatedGradedMap R A L)
    ⟨pbwAssociatedGradedMap_injective R A L, pbwAssociatedGradedMap_surjective R A L⟩

@[simp]
theorem pbwAssociatedGradedEquiv_apply (s : SymmetricAlgebra A L) :
    pbwAssociatedGradedEquiv R A L s = pbwAssociatedGradedMap R A L s :=
  (rfl)

@[simp]
theorem pbwAssociatedGradedEquiv_symm_pbwAssociatedGradedMap (s : SymmetricAlgebra A L) :
    (pbwAssociatedGradedEquiv R A L).symm (pbwAssociatedGradedMap R A L s) = s := by
  rw [← pbwAssociatedGradedEquiv_apply, AlgEquiv.symm_apply_apply]

@[simp]
theorem pbwAssociatedGradedMap_pbwAssociatedGradedEquiv_symm (u : AssociatedGraded R A L) :
    pbwAssociatedGradedMap R A L ((pbwAssociatedGradedEquiv R A L).symm u) = u := by
  rw [← pbwAssociatedGradedEquiv_apply, AlgEquiv.apply_symm_apply]

@[simp]
theorem pbwAssociatedGradedEquiv_symm_symbol_ιLie (x : L) :
    (pbwAssociatedGradedEquiv R A L).symm
      (symbol R A L 1 ⟨ιLie R A L x, ιLie_mem_filtration_one x⟩) = SymmetricAlgebra.ι A L x := by
  rw [← pbwAssociatedGradedMap_ι, pbwAssociatedGradedEquiv_symm_pbwAssociatedGradedMap]

variable {R A L} in
/-- An element of the symmetric algebra is a form of degree `n` exactly when its image in
`gr V(A, L)` is homogeneous of degree `n`, when `L` is projective over `A`. -/
@[simp]
theorem pbwAssociatedGradedMap_mem_gradedPiece_iff {n : ℕ} {s : SymmetricAlgebra A L} :
    pbwAssociatedGradedMap R A L s ∈ gradedPiece R A L n ↔
      s ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n := by
  refine ⟨fun hs ↦ ?_, pbwAssociatedGradedMap_mem_gradedPiece⟩
  rw [← map_homogeneousSubmodule_pbwAssociatedGradedMap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  exact pbwAssociatedGradedMap_injective R A L hts ▸ ht

variable {R A L} in
/-- The inverse of the Poincaré--Birkhoff--Witt isomorphism preserves and reflects degrees. -/
@[simp]
theorem pbwAssociatedGradedEquiv_symm_mem_homogeneousSubmodule_iff {n : ℕ}
    {u : AssociatedGraded R A L} :
    (pbwAssociatedGradedEquiv R A L).symm u ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n ↔ u ∈ gradedPiece R A L n := by
  rw [← pbwAssociatedGradedMap_mem_gradedPiece_iff (R := R),
    pbwAssociatedGradedMap_pbwAssociatedGradedEquiv_symm]

/-- An element of `L` whose image in `V(A, L)` lies in the image of `A` is zero, when `L` is
projective over `A`. -/
theorem eq_zero_of_ιLie_mem_range_ιAlg {x : L} (hx : ιLie R A L x ∈ (ιAlg R A L).range) :
    x = 0 := by
  have h : pbwAssociatedGradedMap R A L (SymmetricAlgebra.ι A L x) = 0 := by
    rw [pbwAssociatedGradedMap_ι, symbol_eq_zero_iff, sub_self, filtration_zero]
    simpa using hx
  rwa [map_eq_zero_iff _ (pbwAssociatedGradedMap_injective R A L),
    map_eq_zero_iff _ (SymmetricAlgebra.ι_injective A L)] at h

/-- A Lie–Rinehart algebra that is projective over `A` embeds in its enveloping algebra. -/
theorem ιLie_injective : Function.Injective (ιLie R A L) :=
  (injective_iff_map_eq_zero _).2 fun _ hx ↦
    eq_zero_of_ιLie_mem_range_ιAlg R A L (hx ▸ zero_mem _)

end Projective

end TauCeti.LieRinehartAlgebra.EnvelopingAlgebra
