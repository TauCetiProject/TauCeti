/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.GroupTheory.OrderOfElement.PPart.Section
public import TauCeti.RepresentationTheory.BrauerCharacter.GeneralizedDecomposition.Orthogonality
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses.Irreducible
import TauCeti.RepresentationTheory.GroupAlgebra.Split.EnoughRootsOfUnity

/-!
# The matrix of generalized decomposition numbers

Let `G` be a finite group and `p` a prime. Choose representatives `r a` of the conjugacy classes of
elements of `p`-power order of `G`, and for every `a` a complete family `σ a i` of irreducible
representations of `C_G(r a)` over a field `k` of characteristic `p`. The **matrix of generalized
decomposition numbers** `Q` has a row for every irreducible character `χ` of `G` and a column for
every pair `(a, i)`, and its entry is the generalized decomposition number of `χ` at `r a` with
respect to the Brauer character of `σ a i`.

There are as many pairs `(a, i)` as conjugacy classes of `G`, so `Q` is square. It is invertible: a
class function is determined by its generalized decomposition numbers at all the `r a`, since every
element of `G` is conjugate to a product of some `r a` with a `p`-regular element of `C_G(r a)`.

Over `ℂ`, the orthogonality relations say that `Qᴴ * Q` is block diagonal, and that its blocks are
the Cartan matrices of the group algebras `k[C_G(r a)]`. So `|det Q| ^ 2` is the product of the
determinants of these Cartan matrices.

## Main definitions

* `TauCeti.generalizedDecompositionMatrix`: the matrix of generalized decomposition numbers of a
  family of class functions.

## Main results

* `TauCeti.natCard_sigma_eq_natCard_conjClasses`: the number of columns is the number of conjugacy
  classes of `G`.
* `TauCeti.eq_iff_forall_generalizedDecompositionNumber_eq`: a class function is determined by its
  generalized decomposition numbers.
* `TauCeti.det_generalizedDecompositionMatrix_ne_zero`: the matrix of a linearly independent family
  is invertible.
* `TauCeti.conjTranspose_mul_generalizedDecompositionMatrix`: `Qᴴ * Q` is the block diagonal matrix
  of Cartan matrices.
* `TauCeti.norm_det_generalizedDecompositionMatrix_sq`: `|det Q| ^ 2` is the product of the Cartan
  determinants.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Definition 1.9, p. 15, and Theorem 1.14, p. 16.
-/

public section

open IsLocalRing Module Subgroup
open scoped Matrix MonoidAlgebra

namespace TauCeti

universe u v

/-! ### The matrix and its invertibility -/

section Matrix

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
  [CharP k p] {L : Type*} [Field L] [CharZero L] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m L) {A : Type*} {r : A → G}
  (hdvd : ∀ a, ∀ c : centralizer {r a}, p.Coprime (orderOf c) → orderOf c ∣ m)
  {ι : A → Type*} {V : ∀ a, ι a → Type*} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module k (V a i)]
  [∀ a i, FiniteDimensional k (V a i)]
  (σ : ∀ a i, Representation k (centralizer {r a}) (V a i)) [∀ a i, (σ a i).IsIrreducible]
  (h : ∀ a, Pairwise fun i j ↦ IsEmpty ((σ a i).Equiv (σ a j)))
  (hcomp : ∀ a, ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (π : Representation k (centralizer {r a}) W), π.IsIrreducible → ∃ i, Nonempty (π.Equiv (σ a i)))
  {κ : Type*} (χ : κ → ClassFunction L G)

/-- **The matrix of generalized decomposition numbers** of a family `χ` of class functions of `G`,
for elements `r a` of `G` and complete families `σ a` of pairwise inequivalent irreducible
representations of their centralizers over `k`. The entry in row `c` and column `(a, i)` is the
generalized decomposition number of `χ c` at `r a` with respect to the Brauer character of
`σ a i`. -/
noncomputable def generalizedDecompositionMatrix : Matrix κ (Σ a, ι a) L :=
  .of fun c x ↦ generalizedDecompositionNumber p τ (hdvd x.fst) (σ x.fst) (h x.fst) (hcomp x.fst)
    (χ c) x.snd

@[simp]
theorem generalizedDecompositionMatrix_apply (c : κ) (a : A) (i : ι a) :
    generalizedDecompositionMatrix p τ hdvd σ h hcomp χ c ⟨a, i⟩ =
      generalizedDecompositionNumber p τ (hdvd a) (σ a) (h a) (hcomp a) (χ c) i := (rfl)

omit [∀ a i, FiniteDimensional k (V a i)] in
include hdvd h hcomp in
/-- **The matrix of generalized decomposition numbers is square.** If the `r a` represent the
conjugacy classes of elements of `p`-power order of `G`, there are as many pairs of an index `a` and
an irreducible representation of `C_G(r a)` over `k` as there are conjugacy classes of `G`. -/
theorem natCard_sigma_eq_natCard_conjClasses (hrp : ∀ a, ∃ n : ℕ, orderOf (r a) = p ^ n)
    (hr : ∀ a b, IsConj (r a) (r b) → a = b)
    (hcov : ∀ x : G, ∀ n : ℕ, orderOf x = p ^ n → ∃ a, IsConj x (r a)) :
    Nat.card (Σ a, ι a) = Nat.card (ConjClasses G) := by
  have : Finite A := .of_injective r fun a b hab ↦ hr a b (hab ▸ IsConj.refl _)
  let := Fintype.ofFinite A
  have hk (a : A) := scalarSchur_of_hasEnoughRootsOfUnity (k := k) p (hdvd a)
  have (a : A) : Finite (ι a) :=
    (finite_and_card_le_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur p (hk a) (σ a)
      (h a)).1
  rw [Nat.card_sigma, natCard_conjClasses_eq_sum Fact.out r hrp hr hcov]
  exact Finset.sum_congr rfl fun a _ ↦
    card_eq_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur p (hk a) (σ a) (h a) (hcomp a)

/-- **A class function is determined by its generalized decomposition numbers** at representatives
`r a` of the conjugacy classes of elements of `p`-power order: every element of `G` is conjugate to
the product of some `r a` with a `p`-regular element of its centralizer. -/
theorem eq_iff_forall_generalizedDecompositionNumber_eq
    (hcov : ∀ x : G, ∀ n : ℕ, orderOf x = p ^ n → ∃ a, IsConj x (r a)) {f f' : ClassFunction L G} :
    f = f' ↔ ∀ a, generalizedDecompositionNumber p τ (hdvd a) (σ a) (h a) (hcomp a) f =
      generalizedDecompositionNumber p τ (hdvd a) (σ a) (h a) (hcomp a) f' := by
  refine ⟨fun hff _ ↦ by rw [hff], fun hd ↦ ?_⟩
  ext g
  obtain ⟨a, ha⟩ := hcov (pPart p g) _ (orderOf_pPart p g)
  obtain ⟨x, hx⟩ := isConj_iff.1 ha
  have hn := ha.orderOf_eq.symm.trans (orderOf_pPart p g)
  rw [← pPart_conj, pPart_eq_iff_exists_mul_eq Fact.out hn (isOfFinOrder_of_finite _)] at hx
  obtain ⟨s, hs, hsp, hsx⟩ := hx
  have : Finite (ι a) := Module.Finite.finite_basis
    (brauerCharacterBasis p τ (hdvd a) (σ a) (h a) (hcomp a))
  let := Fintype.ofFinite (ι a)
  have key (f : ClassFunction L G) : f.val g =
      ∑ i, generalizedDecompositionNumber p τ (hdvd a) (σ a) (h a) (hcomp a) f i *
        (σ a i).brauerCharacter p τ ⟨s, hs⟩ := by
    rw [← apply_mul_eq_sum_generalizedDecompositionNumber_mul p τ (hdvd a) (σ a) (h a) (hcomp a) f
      (by rw [Subgroup.orderOf_mk]; exact hsp.symm), ← ClassFunction.apply_conj f x g, ← hsx,
      (mem_centralizer_singleton_iff.1 hs).eq]
  rw [key f, key f', hd a]

/-- **The matrix of generalized decomposition numbers is invertible.** Let `r a` be representatives
of the conjugacy classes of elements of `p`-power order of `G`, and let `χ` be a linearly
independent family of as many class functions as `G` has conjugacy classes, for instance the
irreducible characters of `G`. After identifying the rows with the columns, the matrix of
generalized decomposition numbers of `χ` has nonzero determinant. -/
theorem det_generalizedDecompositionMatrix_ne_zero [Fintype (Σ a, ι a)] [DecidableEq (Σ a, ι a)]
    (hcov : ∀ x : G, ∀ n : ℕ, orderOf x = p ^ n → ∃ a, IsConj x (r a))
    (hχ : LinearIndependent L χ) (e : (Σ a, ι a) ≃ κ) :
    ((generalizedDecompositionMatrix p τ hdvd σ h hcomp χ).submatrix e id).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hzero : ∑ x, w x • χ (e x) = 0 := by
    rw [eq_iff_forall_generalizedDecompositionNumber_eq p τ hdvd σ h hcomp hcov]
    intro a
    ext i
    simpa [Matrix.vecMul, dotProduct] using congrFun hw0 ⟨a, i⟩
  exact hw (funext (Fintype.linearIndependent_iff.1 (hχ.comp e e.injective) w hzero))

end Matrix

/-! ### Orthogonality over the complex numbers -/

section Complex

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CharZero O] {G : Type v} [Group G] [Finite G]
  (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p] {m : ℕ} [NeZero m]
  [HasEnoughRootsOfUnity (ResidueField O) m]
  (τ : rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m ℂ)
  {κ : Type*} [Fintype κ] {M : κ → Type*} [∀ c, AddCommGroup (M c)] [∀ c, Module ℂ (M c)]
  (ρ : ∀ c, Representation ℂ G (M c)) [∀ c, (ρ c).IsIrreducible]
  (hρ : Pairwise fun c d ↦ IsEmpty ((ρ c).Equiv (ρ d)))
  (hcard : Nat.card κ = Nat.card (ConjClasses G)) {A : Type*} [DecidableEq A] {r : A → G}
  (hdvd : ∀ a, ∀ c : centralizer {r a}, p.Coprime (orderOf c) → orderOf c ∣ m)
  {ι : A → Type*} {V : ∀ a, ι a → Type*} [∀ a i, AddCommGroup (V a i)]
  [∀ a i, Module (ResidueField O) (V a i)] [∀ a i, FiniteDimensional (ResidueField O) (V a i)]
  (σ : ∀ a i, Representation (ResidueField O) (centralizer {r a}) (V a i))
  [∀ a i, (σ a i).IsIrreducible] (h : ∀ a, Pairwise fun i j ↦ IsEmpty ((σ a i).Equiv (σ a j)))
  (hcomp : ∀ a, ∀ (W : Type (max u v)) [AddCommGroup W] [Module (ResidueField O) W]
    [FiniteDimensional (ResidueField O) W]
    (π : Representation (ResidueField O) (centralizer {r a}) W), π.IsIrreducible →
      ∃ i, Nonempty (π.Equiv (σ a i)))
  {P : ∀ a, ι a → Type*} [∀ a i, AddCommGroup (P a i)] [∀ a i, Module (ResidueField O) (P a i)]
  [∀ a i, Module (ResidueField O)[centralizer {r a}] (P a i)]
  [∀ a i, IsScalarTower (ResidueField O) (ResidueField O)[centralizer {r a}] (P a i)]
  [∀ a i, FiniteDimensional (ResidueField O) (P a i)]
  [∀ a i, IsNoetherian (ResidueField O)[centralizer {r a}] (P a i)]
  [∀ a i, IsArtinian (ResidueField O)[centralizer {r a}] (P a i)]
  {f : ∀ a i, P a i →ₗ[(ResidueField O)[centralizer {r a}]] (σ a i).asModule}

include hρ hcard in
/-- **Orthogonality of the matrix of generalized decomposition numbers.** Let `ρ` be a complete
family of irreducible complex representations of `G`, let the `r a` be pairwise nonconjugate
elements of `p`-power order, and let `P a i` be projective covers of the simple
`k[C_G(r a)]`-modules `σ a i`. For the matrix `Q` of generalized decomposition numbers of the
characters of `ρ`, the product `Qᴴ * Q` is block diagonal, and its block at `a` is the Cartan matrix
of `k[C_G(r a)]`: the entry at `(i, j)` is the multiplicity of `σ a i` in `P a j`, as in
`TauCeti.cartanMatrix_apply`. -/
theorem conjTranspose_mul_generalizedDecompositionMatrix
    (hrp : ∀ a, ∃ n : ℕ, orderOf (r a) = p ^ n) (hr : ∀ a b, IsConj (r a) (r b) → a = b)
    (hf : ∀ a i, IsProjectiveCover (f a i)) :
    (generalizedDecompositionMatrix p τ hdvd σ h hcomp fun c ↦ ClassFunction.ofCharacter (ρ c))ᴴ *
        generalizedDecompositionMatrix p τ hdvd σ h hcomp
          (fun c ↦ ClassFunction.ofCharacter (ρ c)) =
      Matrix.blockDiagonal' fun a ↦ .of fun i j ↦ (jordanHolderMultiplicity
        (ResidueField O)[centralizer {r a}] (P a j) (σ a i).asModule : ℂ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  obtain ⟨n, hn⟩ := hrp a
  -- The entry is the conjugate of the sum in the orthogonality relations, which is an integer.
  have hentry : ((generalizedDecompositionMatrix p τ hdvd σ h hcomp fun c ↦
      ClassFunction.ofCharacter (ρ c))ᴴ * generalizedDecompositionMatrix p τ hdvd σ h hcomp
        fun c ↦ ClassFunction.ofCharacter (ρ c)) ⟨a, i⟩ ⟨b, j⟩ =
      (starRingEnd ℂ) (∑ c, generalizedDecompositionNumber p τ (hdvd a) (σ a) (h a) (hcomp a)
        (ClassFunction.ofCharacter (ρ c)) i * (starRingEnd ℂ) (generalizedDecompositionNumber p τ
          (hdvd b) (σ b) (h b) (hcomp b) (ClassFunction.ofCharacter (ρ c)) j)) := by
    simp [Matrix.mul_apply]
  rw [hentry]
  obtain rfl | hab := eq_or_ne a b
  · rw [sum_generalizedDecompositionNumber_mul_conj_eq_jordanHolderMultiplicity p τ ρ hρ hcard
      (hdvd a) (σ a) (h a) (hcomp a) hn (hf a), map_natCast, Matrix.blockDiagonal'_apply_eq,
      Matrix.of_apply]
  · obtain ⟨n', hn'⟩ := hrp b
    rw [sum_generalizedDecompositionNumber_mul_conj_eq_zero p τ ρ hρ hcard (hdvd a) (hdvd b)
      (σ a) (h a) (hcomp a) (σ b) (h b) (hcomp b) hn hn' (fun hc ↦ hab (hr a b hc)) i j, map_zero,
      Matrix.blockDiagonal'_apply_ne _ _ _ hab]

omit [Fintype κ] in
include hρ hcard in
/-- **The determinant of the matrix of generalized decomposition numbers.** In the situation of
`TauCeti.conjTranspose_mul_generalizedDecompositionMatrix`, identify the rows of `Q` with its
columns. Then `|det Q| ^ 2` is the product over `a` of the determinants of the Cartan matrices of
`k[C_G(r a)]`. -/
theorem norm_det_generalizedDecompositionMatrix_sq [Fintype A] [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (ι a)] (hrp : ∀ a, ∃ n : ℕ, orderOf (r a) = p ^ n)
    (hr : ∀ a b, IsConj (r a) (r b) → a = b) (hf : ∀ a i, IsProjectiveCover (f a i))
    (e : (Σ a, ι a) ≃ κ) :
    ‖((generalizedDecompositionMatrix p τ hdvd σ h hcomp
        fun c ↦ ClassFunction.ofCharacter (ρ c)).submatrix e id).det‖ ^ 2 =
      ((∏ a, (Matrix.of fun i j ↦ (jordanHolderMultiplicity
        (ResidueField O)[centralizer {r a}] (P a j) (σ a i).asModule : ℤ)).det : ℤ) : ℝ) := by
  let := Fintype.ofEquiv _ e
  set Q := generalizedDecompositionMatrix p τ hdvd σ h hcomp
    fun c ↦ ClassFunction.ofCharacter (ρ c)
  have hmul : (Q.submatrix e id)ᴴ * Q.submatrix e id = Qᴴ * Q := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hdet := congrArg Matrix.det hmul
  rw [conjTranspose_mul_generalizedDecompositionMatrix p τ ρ hρ hcard hdvd σ h hcomp hrp hr hf,
    Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_blockDiagonal', RCLike.star_def,
    Complex.conj_mul'] at hdet
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, hdet, Complex.ofReal_intCast, Int.cast_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Int.cast_det]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp)

end Complex

end TauCeti
