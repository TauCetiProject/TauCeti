/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.Even
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Homology.Contractible
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Truncation
import TauCeti.Algebra.Homology.ModuleCat.Biprod

/-!
# Surgery below the middle dimension

Let `(C, q)` be a symmetric Poincaré complex of dimension `n`, and let `m` be an integer with
`2m < n`. Suppose that the cokernels of the differentials into the degrees `m` and `n - m - 1` are
projective. Then `C` is homotopy equivalent to a biproduct `(A ⊞ B) ⊞ H`, where `A` is concentrated
in degrees `≤ m`, `B` in degrees `≥ n - m`, and `H` in the degrees `i` with `m < i < n - m`. This
file shows that `q` induces a Poincaré structure on `H`, and that `(C, q)` and `H` are cobordant
(`TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.exists_cobordant_isZero_X`).

The proof only uses degrees. A pairing of degree `n` on the dual of `C` has components on
`D(C_i) × D(C_j)` with `i + j = n`. So `A` pairs only with `B`, and `H` only with itself. Hence
Poincaré duality for `C` consists of a duality between `A` and `B` and a duality of `H` with itself.
Moreover the symmetric structure which `q` induces on `A ⊞ H` comes from `H`, because the higher
coefficients of a symmetric structure pair degrees with an even larger sum. So the chain map
`C ⊞ H ⟶ A ⊞ H`, given by the projection on `C` and the inclusion on `H`, is the chain map of a
Poincaré pair with boundary `(C, q) ⊕ (H, -q_H)`.

For `n = 2k + 1` and `m = k` no degree is left for `H`. So a Poincaré complex of dimension `2k + 1`
is a boundary if the cokernel of its differential into degree `k` is projective
(`SymmetricPoincareComplex.exists_boundary_eq_of_projective_opcycles`).

**Semisimple rings.** Over a semisimple ring all modules are projective. So the short symmetric
L-group `L^short_n(R; M)` and the short even L-group `L^{short,ev}_n(R; M)` vanish for odd `n`
(`TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.subsingleton_of_odd`,
`TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.subsingleton_of_odd`). If `n = 2k`, every
class is represented by a complex concentrated in degree `k`. Semisimplicity cannot be dropped:
`L^short_1(ℤ; ℤ)` is `ℤ/2`, detected by the de Rham invariant.

## Main results

* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.exists_cobordant_isZero_X`: surgery below
  the middle dimension.
* `SymmetricPoincareComplex.exists_boundary_eq_of_projective_opcycles`: a criterion for
  odd-dimensional Poincaré complexes to be boundaries.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.subsingleton_of_odd` and
  `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.subsingleton_of_odd`: the short L-groups of
  a semisimple ring vanish in odd degrees.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.exists_mk_eq_of_isSemisimpleRing` and
  `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.exists_mk_eq_of_isSemisimpleRing`: in
  degree `2k` they consist of classes of complexes concentrated in degree `k`.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §3, pp. 133–139.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Proposition 1.3.1, Corollary 1.3.4 and Remark 1.3.5 (symmetric surgery
  and odd vanishing for Poincaré structures on perfect complexes; the argument here is a chain-level
  version for complexes which split).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {n : ℕ} {m : ℤ} {A B C H : ChainComplex (ModuleCat.{v} R) ℤ}

/-! ### Pairings and degrees -/

/-- There are no nonzero pairings of degree `N` of `DC₁` with `DC₂` if one of `(C₁)_i` and `(C₂)_j`
vanishes whenever `i + j = N`. -/
private lemma isZero_pairingComplex_formDualComplex_X {C₁ C₂ : ChainComplex (ModuleCat.{v} R) ℤ}
    {N : ℤ} (h : ∀ i j : ℤ, i + j = N → IsZero (C₁.X i) ∨ IsZero (C₂.X j)) :
    IsZero ((J.pairingComplex (J.formDualComplex C₁) (J.formDualComplex C₂)).X N) :=
  isZero_pairingComplex_X fun p q hpq ↦ (h (-p) (-q) (by lia)).imp
    (isZero_formDualComplex_X _) (isZero_formDualComplex_X _)

/-- The version of `isZero_pairingComplex_formDualComplex_X` for homology classes. -/
private lemma pairingComplex_formDualComplex_homology_eq_zero
    {C₁ C₂ : ChainComplex (ModuleCat.{v} R) ℤ} {N : ℤ}
    (h : ∀ i j : ℤ, i + j = N → IsZero (C₁.X i) ∨ IsZero (C₂.X j))
    (c : (J.pairingComplex (J.formDualComplex C₁) (J.formDualComplex C₂)).homology N) : c = 0 :=
  have := AddCommGrpCat.isZero_iff_subsingleton.1
    (ExactAt.of_isZero (isZero_pairingComplex_formDualComplex_X (J := J) h)).isZero_homology
  Subsingleton.elim _ _

/-- Let `2m < n`, let `A` vanish above `m`, and let `H` vanish outside the degrees `i` with
`m < i < n - m`. Then every symmetric structure of degree `n` on `A ⊞ H` comes from `H`. -/
private lemma homologyMap_formDualComplexMap_snd_inr (hm : 2 * m < n)
    (hA : ∀ i, m < i → IsZero (A.X i)) (hH : ∀ i, i ≤ m ∨ n - m ≤ i → IsZero (H.X i))
    (q : (J.symmetricPairingComplex (J.formDualComplex (A ⊞ H))).homology n) :
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap
      ((biprod.snd : A ⊞ H ⟶ H) ≫ biprod.inr))) n).hom q = q := by
  have key : homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap
      ((biprod.snd : A ⊞ H ⟶ H) ≫ biprod.inr))) n =
        homologyMap (J.symmetricPairingComplexMap (𝟙 _)) n := by
    refine homologyMap_eq_of_iCycles_comp (congrArg _ <|
      symmetricPairingComplexMap_f_eq_of_le fun N hN ↦ ?_)
    -- In degrees `N ≥ n` only the component of a pairing on `H` and `H` can be nonzero.
    have hAA : IsZero ((J.pairingComplex (J.formDualComplex A) (J.formDualComplex A)).X N) :=
      isZero_pairingComplex_formDualComplex_X fun i j hij ↦ by
        by_cases hi : m < i
        exacts [.inl (hA i hi), .inr (hA j (by lia))]
    have hAH : IsZero ((J.pairingComplex (J.formDualComplex A) (J.formDualComplex H)).X N) :=
      isZero_pairingComplex_formDualComplex_X fun i j hij ↦ by
        by_cases hi : m < i
        exacts [.inl (hA i hi), .inr (hH j (by lia))]
    have hHA : IsZero ((J.pairingComplex (J.formDualComplex H) (J.formDualComplex A)).X N) :=
      isZero_pairingComplex_formDualComplex_X fun i j hij ↦ by
        by_cases hj : m < j
        exacts [.inr (hA j hj), .inl (hH i (by lia))]
    rw [← formDualComplexMap_id, ← biprod.total]
    simp only [formDualComplexMap_add, formDualComplexMap_comp, pairingComplexMap_add_left,
      pairingComplexMap_add_right, pairingComplexMap_comp, add_f_apply, comp_f,
      hAA.eq_zero_of_tgt, hAH.eq_zero_of_tgt, hHA.eq_zero_of_tgt, zero_comp, zero_add]
  rw [key]
  simp

/-! ### The comparison of complexes -/

/-- The isomorphism `((a, b), h, h') ↦ ((a, h + h'), (b, h))`. -/
private def shearIso (A B H : ChainComplex (ModuleCat.{v} R) ℤ) :
    ((A ⊞ B) ⊞ H) ⊞ H ≅ (A ⊞ H) ⊞ (B ⊞ H) where
  hom := biprod.lift
    (biprod.lift (biprod.fst ≫ biprod.fst ≫ biprod.fst) (biprod.fst ≫ biprod.snd + biprod.snd))
    (biprod.lift (biprod.fst ≫ biprod.fst ≫ biprod.snd) (biprod.fst ≫ biprod.snd))
  inv := biprod.lift
    (biprod.lift (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ biprod.fst))
      (biprod.snd ≫ biprod.snd))
    (biprod.fst ≫ biprod.snd - biprod.snd ≫ biprod.snd)
  hom_inv_id := by
    apply biprod.hom_ext <;> [apply biprod.hom_ext <;> [apply biprod.hom_ext; skip]; skip] <;> simp
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext <;> simp

/-- A homotopy equivalence `C ≃ (A ⊞ B) ⊞ H`, with components `a`, `b` and `h`, gives the homotopy
equivalence `C ⊞ H ≃ (A ⊞ H) ⊞ (B ⊞ H)`, `(x, y) ↦ ((a x, h x + y), (b x, h x))`. -/
private def shearEquiv (e : HomotopyEquiv C ((A ⊞ B) ⊞ H)) :
    HomotopyEquiv (C ⊞ H) ((A ⊞ H) ⊞ (B ⊞ H)) :=
  (e.biprodMap (.refl H)).trans (.ofIso (shearIso A B H))

private lemma inl_shearEquiv_hom_fst (e : HomotopyEquiv C ((A ⊞ B) ⊞ H)) :
    biprod.inl ≫ (shearEquiv e).hom ≫ biprod.fst = e.hom ≫ biprod.map biprod.fst (𝟙 H) := by
  apply biprod.hom_ext <;> simp [shearEquiv, shearIso, HomotopyEquiv.ofIso]

private lemma inr_shearEquiv_hom_fst (e : HomotopyEquiv C ((A ⊞ B) ⊞ H)) :
    biprod.inr ≫ (shearEquiv e).hom ≫ biprod.fst = biprod.inr := by
  apply biprod.hom_ext <;> simp [shearEquiv, shearIso, HomotopyEquiv.ofIso]

private lemma inl_shearEquiv_hom_snd (e : HomotopyEquiv C ((A ⊞ B) ⊞ H)) :
    biprod.inl ≫ (shearEquiv e).hom ≫ biprod.snd = e.hom ≫ biprod.map biprod.snd (𝟙 H) := by
  apply biprod.hom_ext <;> simp [shearEquiv, shearIso, HomotopyEquiv.ofIso]

private lemma inr_shearEquiv_hom_snd (e : HomotopyEquiv C ((A ⊞ B) ⊞ H)) :
    biprod.inr ≫ (shearEquiv e).hom ≫ biprod.snd = 0 := by
  apply biprod.hom_ext <;> simp [shearEquiv, shearIso, HomotopyEquiv.ofIso]

namespace SymmetricPoincareComplex

/-! ### Surgery -/

/-- **Duality by degrees.** Let `C ≃ (A ⊞ B) ⊞ H` for the underlying complex `C` of a Poincaré
complex of dimension `n`, where `A` is concentrated in degrees `≤ m`, `B` in degrees `≥ n - m` and
`H` in the degrees strictly between. Then the structure pairs `B` with `A` nonsingularly, and it
induces a Poincaré structure on `H`. -/
private lemma isNonsingularPairing_and_isPoincare (X : J.SymmetricPoincareComplex n)
    (hm : 2 * m < n) (hA : ∀ i, m < i → IsZero (A.X i)) (hB : ∀ i < n - m, IsZero (B.X i))
    (hH : ∀ i, i ≤ m ∨ n - m ≤ i → IsZero (H.X i)) (e : HomotopyEquiv X.complex ((A ⊞ B) ⊞ H)) :
    IsNonsingularPairing ((homologyMap (J.pairingComplexMap
      (J.formDualComplexMap (e.hom ≫ biprod.fst ≫ biprod.snd))
        (J.formDualComplexMap (e.hom ≫ biprod.fst ≫ biprod.fst))) n).hom
          (J.symmetricPairingHomologyForget _ n X.form)) ∧
      IsPoincare ((homologyMap (J.symmetricPairingComplexMap
        (J.formDualComplexMap (e.hom ≫ biprod.snd))) n).hom X.form) := by
  have hX := (isPoincare_iff _).1
    ((isPoincare_homologyMap_formDualComplexMap_iff e X.form).2 X.isPoincare)
  rw [symmetricPairingHomologyForget_homologyMap] at hX
  -- First separate `H` from `A ⊞ B`, which vanishes in the degrees of `H`.
  have hAB (i : ℤ) (h : m < i) (h' : i < n - m) : IsZero ((A ⊞ B).X i) :=
    (isZero_X_biprod_iff A B i).2 ⟨hA i h, hB i h'⟩
  have hb := J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit (A ⊞ B) H)
  have h := (isNonsingularPairing_iff_of_isBilimit hb hb _
    (pairingComplex_formDualComplex_homology_eq_zero (fun i j hij ↦ by
      by_cases hj : j ≤ m ∨ n - m ≤ j
      exacts [.inr (hH j hj), .inl (hAB i (by lia) (by lia))]) _)
    (pairingComplex_formDualComplex_homology_eq_zero (fun i j hij ↦ by
      by_cases hi : i ≤ m ∨ n - m ≤ i
      exacts [.inl (hH i hi), .inr (hAB j (by lia) (by lia))]) _)).1 hX
  -- Then `A` pairs only with `B`: take the summands of `A ⊞ B` in the opposite order on one side.
  let b : BinaryBicone B A :=
    { pt := A ⊞ B, fst := biprod.snd, snd := biprod.fst, inl := biprod.inr, inr := biprod.inl }
  have hb' : b.IsBilimit := isBinaryBilimitOfTotal b (by simp [b, add_comm, ← biprod.total])
  have h' := ((isNonsingularPairing_iff_of_isBilimit (J.isBilimitFormDualComplexBicone hb')
    (J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit A B)) _
    (pairingComplex_formDualComplex_homology_eq_zero (fun i j hij ↦ by
      by_cases hi : i < n - m
      exacts [.inl (hB i hi), .inr (hB j (by lia))]) _)
    (pairingComplex_formDualComplex_homology_eq_zero (fun i j hij ↦ by
      by_cases hi : m < i
      exacts [.inl (hA i hi), .inr (hA j (by lia))]) _)).1 h.1).1
  rw [isPoincare_iff, symmetricPairingHomologyForget_homologyMap]
  simp only [homologyMap_pairingComplexMap_comp_apply, formDualComplexBicone_inl,
    formDualComplexBicone_inr, BinaryBiproduct.bicone_fst, BinaryBiproduct.bicone_snd, b,
    ← formDualComplexMap_comp, Category.assoc] at h h'
  exact ⟨h', h.2⟩

/-- Let `C ≃ (A ⊞ B) ⊞ H` be as in `isNonsingularPairing_and_isPoincare`, where `H` is the complex
of a Poincaré complex `Y` whose structure is the negative of the one induced from `C`. Then
`X ⊕ Y` is the boundary of a Poincaré pair with target `A ⊞ H`. -/
private lemma exists_boundary_eq_orthogonalSum_of_homotopyEquiv (X Y : J.SymmetricPoincareComplex n)
    (hm : 2 * m < n) (hA : ∀ i : ℤ, i < 0 ∨ m < i → IsZero (A.X i))
    (hB : ∀ i < n - m, IsZero (B.X i)) (hY : ∀ i, i ≤ m ∨ n - m ≤ i → IsZero (Y.complex.X i))
    [∀ i, Module.Finite R (A.X i)] [∀ i, Module.Projective R (A.X i)]
    (e : HomotopyEquiv X.complex ((A ⊞ B) ⊞ Y.complex))
    (he : (homologyMap (J.symmetricPairingComplexMap
      (J.formDualComplexMap (e.hom ≫ biprod.snd))) n).hom X.form = -Y.form) :
    ∃ P : J.SymmetricPoincarePair n,
      P.boundary = X.orthogonalSum Y ∧ P.complex = (A ⊞ Y.complex) := by
  have hA' (i : ℤ) (hi : m < i) := hA i (.inr hi)
  refine SymmetricPoincarePair.exists_boundary_eq_of_homotopyEquiv_biprod (X.orthogonalSum Y)
    (fun i hi ↦ (isZero_X_biprod_iff A Y.complex i).2 ⟨hA i (by lia), Y.isZero_X i (by lia)⟩)
    (shearEquiv e) ?_ ?_
  · -- The structure induced on `A ⊞ H` by that of `C` comes from `H`, so it cancels that of `Y`.
    refine (X.homologyMap_formDualComplexMap_orthogonalSum_form Y _).trans ?_
    rw [inl_shearEquiv_hom_fst, inr_shearEquiv_hom_fst, ← neg_eq_iff_eq_neg.2 he, map_neg,
      add_neg_eq_zero, homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply,
      ← homologyMap_formDualComplexMap_snd_inr hm hA' hY (AddCommGrpCat.Hom.hom (homologyMap
        (J.symmetricPairingComplexMap (J.formDualComplexMap (biprod.map _ (𝟙 _)))) n) _)]
    simp only [← homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply,
      biprod.map_snd_assoc, Category.id_comp, Category.assoc]
  · -- The pairing of `B ⊞ H` with `A ⊞ H` is the sum of the pairings of `B` with `A` and of `H`
    -- with itself.
    have h := X.homologyMap_symmetricPairingHomologyForget_orthogonalSum_form Y
      (J.formDualComplexMap ((shearEquiv e).hom ≫ biprod.snd))
      (J.formDualComplexMap ((shearEquiv e).hom ≫ biprod.fst))
    simp only [← formDualComplexMap_comp, inl_shearEquiv_hom_fst, inl_shearEquiv_hom_snd,
      inr_shearEquiv_hom_snd, formDualComplexMap_zero, pairingComplexMap_zero_left,
      homologyMap_zero, AddCommGrpCat.hom_zero, _root_.zero_apply, add_zero] at h
    refine Eq.mpr (congrArg IsNonsingularPairing h) ?_
    obtain ⟨hBA, hYY⟩ := X.isNonsingularPairing_and_isPoincare hm hA' hB hY e
    rw [isPoincare_iff, symmetricPairingHomologyForget_homologyMap] at hYY
    refine (isNonsingularPairing_iff_of_isBilimit
      (J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit B Y.complex))
      (J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit A Y.complex)) _
      (pairingComplex_formDualComplex_homology_eq_zero (fun i j hij ↦ by
        by_cases hi : i < n - m
        exacts [.inl (hB i hi), .inr (hY j (by lia))]) _)
      (pairingComplex_formDualComplex_homology_eq_zero (fun i j hij ↦ by
        by_cases hj : m < j
        exacts [.inr (hA' j hj), .inl (hY i (by lia))]) _)).2 ?_
    simp only [homologyMap_pairingComplexMap_comp_apply, formDualComplexBicone_inl,
      formDualComplexBicone_inr, BinaryBiproduct.bicone_fst, BinaryBiproduct.bicone_snd,
      ← formDualComplexMap_comp, Category.assoc, biprod.map_fst, biprod.map_snd, Category.comp_id]
    exact ⟨hBA, hYY⟩

/-- **Surgery below the middle dimension.** Let `X` be a Poincaré complex of dimension `n` and let
`2m < n`. If the cokernels of the differentials of `X` into the degrees `m` and
`n - m - 1` are projective, then `X` is cobordant to a Poincaré complex `Y` which is concentrated in
the degrees `i` with `m < i < n - m`. Moreover the symmetric structure of `Y` is induced from that
of `X` by a chain map, and the target of the cobordism vanishes above `n` and in the degrees
`≥ n - m`. -/
theorem exists_cobordant_isZero_X (X : J.SymmetricPoincareComplex n)
    (hm : 2 * m < n) [Projective (X.complex.opcycles m)]
    [Projective (X.complex.opcycles (n - m - 1))] :
    ∃ Y : J.SymmetricPoincareComplex n, (∀ i, i ≤ m ∨ n - m ≤ i → IsZero (Y.complex.X i)) ∧
      (∃ φ : X.complex ⟶ Y.complex, (homologyMap (J.symmetricPairingComplexMap
        (J.formDualComplexMap φ)) n).hom X.form = Y.form) ∧
      ∃ P : J.SymmetricPoincarePair n, P.boundary = X.orthogonalSum (-Y) ∧
        ∀ i, n - m ≤ i ∨ n < i → IsZero (P.complex.X i) := by
  obtain ⟨A, B, H, hA, hB, hH, rA, -, rH, ⟨e⟩⟩ :=
    X.complex.exists_homotopyEquiv_biprod_biprod m (n - m - 1)
  have hB' (i : ℤ) (hi : i < n - m) := hB i (by lia)
  have hH' (i : ℤ) (hi : i ≤ m ∨ n - m ≤ i) := hH i (by lia)
  have (i : ℤ) : Module.Finite R (A.X i) := (rA i).some.moduleFinite
  have (i : ℤ) : Module.Projective R (A.X i) := (rA i).some.moduleProjective
  let Y : J.SymmetricPoincareComplex n :=
    { complex := H
      isZero_X i hi := (X.isZero_X i hi).of_mono (rH i).some.i
      finite i := (rH i).some.moduleFinite
      projective i := (rH i).some.moduleProjective
      form := _
      isPoincare := (X.isNonsingularPairing_and_isPoincare hm hA hB' hH' e).2 }
  obtain ⟨P, hP, hP'⟩ := exists_boundary_eq_orthogonalSum_of_homotopyEquiv X (-Y) hm
    (fun i hi ↦ hi.elim (fun hi ↦ (X.isZero_X i (.inl hi)).of_mono (rA i).some.i) (hA i))
    hB' hH' e (neg_neg Y.form).symm
  refine ⟨Y, hH', ⟨e.hom ≫ biprod.snd, rfl⟩, P, hP, fun i hi ↦ ?_⟩
  rw [hP']
  exact (isZero_X_biprod_iff _ _ i).2
    ⟨hA i (by lia), hi.elim (hH' i <| .inr ·) (Y.isZero_X i <| .inr ·)⟩

/-- A Poincaré complex `X` of dimension `2k + 1` is a boundary if the cokernel of its differential
into degree `k` is projective. The null-cobordism is concentrated in degrees `≤ k`. -/
theorem exists_boundary_eq_of_projective_opcycles {k : ℕ}
    (X : J.SymmetricPoincareComplex (2 * k + 1)) [hX : Projective (X.complex.opcycles k)] :
    ∃ P : J.SymmetricPoincarePair (2 * k + 1), P.boundary = X ∧
      ∀ i : ℤ, k < i → IsZero (P.complex.X i) := by
  have : Projective (X.complex.opcycles ((2 * k + 1 : ℕ) - k - 1)) := by
    rwa [show ((2 * k + 1 : ℕ) : ℤ) - k - 1 = k by push_cast; ring]
  obtain ⟨Y, hY, -, P, hP, hP'⟩ := X.exists_cobordant_isZero_X (m := k) (by lia)
  -- No degree remains for `Y`, so `X` is isomorphic to `X ⊕ (-Y)`, the boundary of `P`.
  have hY₀ : IsZero (-Y).complex := by
    rw [IsZero.iff_id_eq_zero]
    ext i : 1
    exact (hY i (by lia)).eq_of_src _ _
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : X.complex ⟶ P.boundary.complex, QuasiIso φ ∧
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ))
        ((2 * k + 1 : ℕ) : ℤ)).hom X.form = P.boundary.form := by
    rw [hP]
    refine ⟨(isoBiprodZero hY₀).hom, inferInstance, ?_⟩
    rw [orthogonalSum_form, hY₀.eq_zero_of_src (biprod.inr : _ ⟶ X.complex ⊞ (-Y).complex)]
    simp
  obtain ⟨P', h, h'⟩ := P.exists_boundary_eq_of_quasiIso φ hφ'
  exact ⟨P', h, fun i hi ↦ h' ▸ hP' i (by lia)⟩

end SymmetricPoincareComplex

/-! ### The short symmetric L-groups -/

namespace ShortSymmetricLGroup

/-- **Surgery below the middle dimension** in the short symmetric L-group: under the hypotheses of
`SymmetricPoincareComplex.exists_cobordant_isZero_X`, the class of `X` is that of a Poincaré complex
concentrated in the degrees `i` with `m < i < n - m`. -/
theorem exists_mk_eq_mk_of_projective_opcycles (X : J.SymmetricPoincareComplex n)
    (hm : 2 * m < n) [Projective (X.complex.opcycles m)]
    [Projective (X.complex.opcycles (n - m - 1))] :
    ∃ Y : J.SymmetricPoincareComplex n,
      (∀ i, i ≤ m ∨ n - m ≤ i → IsZero (Y.complex.X i)) ∧ mk Y = mk X := by
  obtain ⟨Y, hY, -, P, hP, -⟩ := X.exists_cobordant_isZero_X hm
  have h := mk_boundary P
  rw [hP, mk_orthogonalSum, mk_neg, add_neg_eq_zero] at h
  exact ⟨Y, hY, h.symm⟩

/-- A Poincaré complex of dimension `2k + 1` represents zero in the short symmetric L-group if the
cokernel of its differential into degree `k` is projective. -/
theorem mk_eq_zero_of_projective_opcycles {k : ℕ} (X : J.SymmetricPoincareComplex (2 * k + 1))
    [Projective (X.complex.opcycles k)] : mk X = 0 := by
  obtain ⟨P, rfl, -⟩ := X.exists_boundary_eq_of_projective_opcycles
  exact mk_boundary P

section IsSemisimpleRing

variable [IsSemisimpleRing R]

/-- **Odd vanishing.** The short symmetric L-groups of a semisimple ring, for instance of a field,
vanish in odd degrees. -/
theorem subsingleton_of_odd (hn : Odd n) : Subsingleton (J.ShortSymmetricLGroup n) := by
  obtain ⟨k, rfl⟩ := hn
  refine subsingleton_of_forall_eq 0 (mk_surjective.forall.2 fun X ↦ ?_)
  have := Module.projective_of_isSemisimpleRing R (X.complex.opcycles k)
  exact mk_eq_zero_of_projective_opcycles X

/-- Over a semisimple ring, every element of the short symmetric L-group in degree `2k` is the class
of a Poincaré complex concentrated in degree `k`. -/
theorem exists_mk_eq_of_isSemisimpleRing {k : ℕ} (x : J.ShortSymmetricLGroup (2 * k)) :
    ∃ Y : J.SymmetricPoincareComplex (2 * k), (∀ i : ℤ, i ≠ k → IsZero (Y.complex.X i)) ∧
      mk Y = x := by
  obtain ⟨X, rfl⟩ := mk_surjective x
  have (P : ModuleCat.{v} R) : Module.Projective R P := Module.projective_of_isSemisimpleRing R P
  obtain ⟨Y, hY, h⟩ := exists_mk_eq_mk_of_projective_opcycles X (m := k - 1) (by lia)
  exact ⟨Y, fun i hi ↦ hY i (by lia), h⟩

end IsSemisimpleRing

end ShortSymmetricLGroup

/-! ### The short even L-groups -/

namespace EvenShortSymmetricLGroup

/-- **Surgery below the middle dimension** in the short even L-group: under the hypotheses of
`SymmetricPoincareComplex.exists_cobordant_isZero_X`, the class of an even Poincaré complex `X` is
that of an even Poincaré complex concentrated in the degrees `i` with `m < i < n - m`. -/
theorem exists_mk_eq_mk_of_projective_opcycles {X : J.SymmetricPoincareComplex n} (hX : X.IsEven)
    (hm : 2 * m < n) [Projective (X.complex.opcycles m)]
    [Projective (X.complex.opcycles (n - m - 1))] :
    ∃ (Y : J.SymmetricPoincareComplex n) (hY : Y.IsEven),
      (∀ i, i ≤ m ∨ n - m ≤ i → IsZero (Y.complex.X i)) ∧ mk Y hY = mk X hX := by
  obtain ⟨Y, hY, ⟨φ, hφ⟩, P, hP, hP'⟩ := X.exists_cobordant_isZero_X hm
  have hYe := hX.of_homologyMap_eq φ hφ
  -- The target of the pair vanishes in degree `n + 1`, so the pair is even if its boundary is.
  have hPe : P.IsEven := (SymmetricPoincarePair.isEven_iff_isEven_boundary (hP' _ (by lia))).2 <| by
    rw [hP, SymmetricPoincareComplex.isEven_orthogonalSum_iff,
      SymmetricPoincareComplex.isEven_neg_iff]
    exact ⟨hX, hYe⟩
  exact ⟨Y, hYe, hY, (mk_eq_mk_of_boundary_eq hX hYe hPe hP).symm⟩

/-- An even Poincaré complex of dimension `2k + 1` represents zero in the short even L-group if the
cokernel of its differential into degree `k` is projective. -/
theorem mk_eq_zero_of_projective_opcycles {k : ℕ} {X : J.SymmetricPoincareComplex (2 * k + 1)}
    (hX : X.IsEven) [Projective (X.complex.opcycles k)] : mk X hX = 0 := by
  obtain ⟨P, rfl, hP⟩ := X.exists_boundary_eq_of_projective_opcycles
  exact mk_boundary ((SymmetricPoincarePair.isEven_iff_isEven_boundary (hP _ (by lia))).2 hX)

section IsSemisimpleRing

variable [IsSemisimpleRing R]

/-- **Odd vanishing.** The short even L-groups of a semisimple ring, for instance of a field, vanish
in odd degrees. -/
theorem subsingleton_of_odd (hn : Odd n) : Subsingleton (J.EvenShortSymmetricLGroup n) := by
  obtain ⟨k, rfl⟩ := hn
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x with | mk X hX
  have := Module.projective_of_isSemisimpleRing R (X.complex.opcycles k)
  exact mk_eq_zero_of_projective_opcycles hX

/-- Over a semisimple ring, every element of the short even L-group in degree `2k` is the class of
an even Poincaré complex concentrated in degree `k`. -/
theorem exists_mk_eq_of_isSemisimpleRing {k : ℕ} (x : J.EvenShortSymmetricLGroup (2 * k)) :
    ∃ (Y : J.SymmetricPoincareComplex (2 * k)) (hY : Y.IsEven),
      (∀ i : ℤ, i ≠ k → IsZero (Y.complex.X i)) ∧ mk Y hY = x := by
  obtain ⟨X, hX, rfl⟩ := exists_mk_eq x
  have (P : ModuleCat.{v} R) : Module.Projective R P := Module.projective_of_isSemisimpleRing R P
  obtain ⟨Y, hYe, hY, h⟩ := exists_mk_eq_mk_of_projective_opcycles hX (m := k - 1) (by lia)
  exact ⟨Y, hYe, fun i hi ↦ hY i (by lia), h⟩

end IsSemisimpleRing

end EvenShortSymmetricLGroup

end TauCeti.ModuleWithInvolution
