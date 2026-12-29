/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.AlgebraicTopology.Cellular.Lacunary
public import TauCeti.Topology.CWComplex.Classical.ComplexProjective

/-!
# The singular homology of complex projective space

The CW structure `TauCeti.ComplexProjectiveSpace.cwComplex` on `CPⁿ` has one cell in each even
dimension `0, 2, …, 2n` and none in odd dimensions. Hence, with coefficients `R` in any abelian
category with coproducts, its cellular chain complex has a copy of `R` in each even degree
`2i ≤ 2n` (`TauCeti.cellularChainGroupIso`) and zero in every other degree, so all of its
differentials vanish, since one end of each differential is zero
(`TauCeti.cellularChainComplex_d_eq_zero_of_isEmpty_or`). Transporting the cellular homology
(`TauCeti.cellularHomologyIsoSigma`) along the cellular–singular comparison
`TauCeti.cellularSingularHomologyIsoUniv` computes the singular homology of `CPⁿ`: it is `R` in the
degrees `0, 2, …, 2n` and zero otherwise.

Each residue class of degrees modulo `2 (n + 1)` contains at most one of `0, 2, …, 2n`, and one
exactly when it is even. So the direct sum of the groups `Hⱼ(CPⁿ; R)` over a residue class `k` is
`R` for even `k` and zero for odd `k`. This is the homology `⊕_{j ≡ i + n} Hⱼ(CPⁿ; R)` that the
cyclically graded Floer homology of `CPⁿ` in degree `i` is compared with, the degrees being read
modulo twice the minimal Chern number `n + 1`.

## Main declarations

* `TauCeti.ComplexProjectiveSpace.cellularChainComplex_d_eq_zero`: every differential of the
  cellular chain complex of `CPⁿ` vanishes.
* `TauCeti.ComplexProjectiveSpace.singularHomologyIso`: for `i ≤ n`, `H₂ᵢ(CPⁿ; R) ≅ R`.
* `TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd`: `Hₖ(CPⁿ; R) = 0` for odd `k`.
* `TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt`: `Hₖ(CPⁿ; R) = 0` for `k > 2n`,
  as is the cellular chain group
  (`TauCeti.ComplexProjectiveSpace.isZero_cellularChainComplex_X_of_lt`).
* `TauCeti.ComplexProjectiveSpace.finite_singularHomology`: with coefficients in a finitely
  generated module, `Hₖ(CPⁿ; M)` is finitely generated in every degree.
* `TauCeti.ComplexProjectiveSpace.sigmaSingularHomologyModEqIso`: for even `k`, the coproduct of
  the groups `Hⱼ(CPⁿ; R)` over the degrees `j ≡ k` modulo `2 (n + 1)` is `R`, and for odd `k` it
  vanishes (`TauCeti.ComplexProjectiveSpace.isZero_sigma_singularHomology_of_odd`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, the cellular homology of `CPⁿ` after Theorem 2.35.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe v u

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] cwComplex Abelian.hasFiniteBiproducts

variable {n : ℕ} {A : Type u} [Category.{v} A] [HasCoproducts.{0} A] [Abelian A] (R : A)

/-- The cells of `CPⁿ` in each dimension form a finite type. -/
instance (m : ℕ) : Finite (cell (univ : Set (ComplexProjectiveSpace n)) m) :=
  have := finite_cwComplex (n := n)
  FiniteType.finite_cell m

/-- In odd dimensions `CPⁿ` has no cells. -/
private lemma isEmpty_cell_of_odd {k : ℕ} (hk : Odd k) :
    IsEmpty (cell (univ : Set (ComplexProjectiveSpace n)) k) :=
  Finite.card_eq_zero_iff.1 <| by
    rw [nat_card_cell_cwComplex, ite_eq_right_iff]
    exact fun h ↦ absurd h.1 (Nat.not_even_iff_odd.2 hk)

/-- Above dimension `2n`, `CPⁿ` has no cells. -/
private lemma isEmpty_cell_of_lt {k : ℕ} (hk : 2 * n < k) :
    IsEmpty (cell (univ : Set (ComplexProjectiveSpace n)) k) :=
  Finite.card_eq_zero_iff.1 <| by
    rw [nat_card_cell_cwComplex, ite_eq_right_iff]
    exact fun h ↦ absurd h.2 (by omega)

/-- For `i ≤ n`, `CPⁿ` has exactly one cell of dimension `2i`. -/
@[instance_reducible]
def uniqueCellCWComplex {i : ℕ} (hi : i ≤ n) :
    Unique (cell (univ : Set (ComplexProjectiveSpace n)) (2 * i)) :=
  have h := Nat.card_eq_one_iff_unique.1 <| by
    rw [nat_card_cell_cwComplex, ite_eq_left_iff]
    exact fun h ↦ absurd ⟨even_two_mul i, by omega⟩ h
  { default := h.2.some
    uniq := fun _ ↦ h.1.elim _ _ }

/-- Of any two consecutive dimensions, `CPⁿ` has no cells in one of them. -/
private lemma isEmpty_cell_or_isEmpty_cell_add_one (k : ℕ) :
    IsEmpty (cell (univ : Set (ComplexProjectiveSpace n)) k) ∨
      IsEmpty (cell (univ : Set (ComplexProjectiveSpace n)) (k + 1)) :=
  (Nat.even_or_odd k).symm.imp isEmpty_cell_of_odd fun hk ↦ isEmpty_cell_of_odd hk.add_one

/-- The cellular chain complex of `CPⁿ` with coefficients in `R`. -/
local notation "K" => cellularChainComplex (univ : Set (ComplexProjectiveSpace n)) R

/-- **The cellular differential of `CPⁿ` vanishes.** Every differential of the cellular chain
complex of `CPⁿ` is zero: the cells of `CPⁿ` all have even dimension, so one of the two chain
groups it connects is zero. -/
@[simp]
theorem cellularChainComplex_d_eq_zero (j k : ℕ) : (K).d j k = 0 := by
  by_cases hjk : j = k + 1
  · subst hjk
    exact cellularChainComplex_d_eq_zero_of_isEmpty_or _ R
      (isEmpty_cell_or_isEmpty_cell_add_one k).symm
  · exact (K).shape j k fun h ↦ hjk h.symm

/-- The singular homology of `CPⁿ` in each degree is the coproduct of one copy of `R` for each cell
of that degree, since all the cellular differentials vanish. -/
private def singularHomologyIsoSigma (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A k).obj R).obj
        (TopCat.of (ComplexProjectiveSpace n)) ≅
      ∐ fun _ : cell (univ : Set (ComplexProjectiveSpace n)) k ↦ R :=
  have := finite_cwComplex (n := n)
  (cellularSingularHomologyIsoUniv R k).symm ≪≫
    cellularHomologyIsoSigma _ R k (isEmpty_cell_or_isEmpty_cell_add_one k)
      fun m hm ↦ hm ▸ isEmpty_cell_or_isEmpty_cell_add_one m

/-- **The even-degree homology of complex projective space.** For `i ≤ n`, `H₂ᵢ(CPⁿ; R) ≅ R`.
The isomorphism is the cellular–singular comparison `TauCeti.cellularSingularHomologyIsoUniv`
followed by the identification `TauCeti.cellularHomologyIsoSigma` of the cellular homology with
the coproduct over the unique `2i`-cell. -/
def singularHomologyIso {i : ℕ} (hi : i ≤ n) :
    ((AlgebraicTopology.singularHomologyFunctor A (2 * i)).obj R).obj
        (TopCat.of (ComplexProjectiveSpace n)) ≅ R :=
  letI := uniqueCellCWComplex hi
  singularHomologyIsoSigma R (2 * i) ≪≫ coproductUniqueIso _

/-- **The odd-degree homology of complex projective space vanishes.** `Hₖ(CPⁿ; R) = 0` for odd
`k`. -/
theorem isZero_singularHomology_of_odd {k : ℕ} (hk : Odd k) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor A k).obj R).obj
      (TopCat.of (ComplexProjectiveSpace n))) :=
  have := finite_cwComplex (n := n)
  have := isEmpty_cell_of_odd (n := n) hk
  (Homeomorph.Set.univ _).symm.toHomotopyEquiv.isZero_singularHomology_of_isEmpty_cell R k

/-- The cellular chain complex of `CPⁿ` vanishes above degree `2n`. -/
theorem isZero_cellularChainComplex_X_of_lt {k : ℕ} (hk : 2 * n < k) : IsZero ((K).X k) := by
  have := isEmpty_cell_of_lt (n := n) hk
  rw [cellularChainComplex_X]
  exact isZero_cellularChainGroup _ k R

/-- The singular homology of `CPⁿ` vanishes above degree `2n`. -/
theorem isZero_singularHomology_of_lt {k : ℕ} (hk : 2 * n < k) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor A k).obj R).obj
      (TopCat.of (ComplexProjectiveSpace n))) :=
  have := finite_cwComplex (n := n)
  isZero_singularHomology_univ_of_isEmpty_cell_gt _ R (fun _ hm ↦ isEmpty_cell_of_lt hm) hk

/-- The singular homology of `CPⁿ` with coefficients in a finitely generated module is finitely
generated in every degree: it is `M` in the degrees `0, 2, …, 2n` and zero otherwise. -/
instance finite_singularHomology {k : Type u} [Ring k] (M : ModuleCat.{u} k) [Module.Finite k M]
    (p : ℕ) :
    Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) p).obj M).obj
      (TopCat.of (ComplexProjectiveSpace n))) := by
  by_cases hp : ∃ i ≤ n, 2 * i = p
  · obtain ⟨i, hi, rfl⟩ := hp
    exact Module.Finite.equiv (singularHomologyIso M hi).toLinearEquiv.symm
  · have hZ : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) p).obj M).obj
        (TopCat.of (ComplexProjectiveSpace n))) := by
      rcases Nat.even_or_odd p with ⟨i, rfl⟩ | hodd
      · exact isZero_singularHomology_of_lt M (by
          by_contra! h
          exact hp ⟨i, by omega, by omega⟩)
      · exact isZero_singularHomology_of_odd M hodd
    have := ModuleCat.isZero_iff_subsingleton.1 hZ
    infer_instance

/-- **The homology of `CPⁿ` in an odd residue class modulo `2 (n + 1)` vanishes.** For odd `k`,
the coproduct of the homology groups `Hⱼ(CPⁿ; R)` over the degrees `j ≡ k` modulo `2 (n + 1)` is
zero, since all these degrees are odd. -/
theorem isZero_sigma_singularHomology_of_odd {k : ℤ} (hk : Odd k) :
    IsZero (∐ fun j : {j : ℕ // (j : ℤ) ≡ k [ZMOD 2 * (n + 1)]} ↦
      ((AlgebraicTopology.singularHomologyFunctor A j).obj R).obj
        (TopCat.of (ComplexProjectiveSpace n))) := by
  refine (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j ↦ ?_)
  refine (isZero_singularHomology_of_odd R ?_).eq_of_src _ _
  -- The modulus is even, so `j` has the parity of `k`.
  have h2 : (j : ℤ) % 2 = k % 2 := j.property.of_mul_right _
  rw [← Int.odd_natCast, Int.odd_iff]
  rw [Int.odd_iff] at hk
  omega

/-- For even `k`, the degrees `j ≡ k` modulo `2 (n + 1)` contain one of `0, 2, …, 2n`: the
remainder of `k` modulo `2 (n + 1)`. -/
private theorem exists_two_mul_modEq {k : ℤ} (hk : Even k) :
    ∃ i : ℕ, i ≤ n ∧ ((2 * i : ℕ) : ℤ) ≡ k [ZMOD 2 * (n + 1)] := by
  have hN : (0 : ℤ) < 2 * (n + 1) := by positivity
  have hr := Int.emod_nonneg k hN.ne'
  have hrN := Int.emod_lt_of_pos k hN
  -- The modulus is even, so the remainder `r` of `k` is even, as `k` is.
  have h2 := Int.emod_emod_of_dvd k (dvd_mul_right 2 ((n : ℤ) + 1))
  have hmod := Int.mod_modEq k (2 * (n + 1))
  rw [Int.even_iff] at hk
  generalize k % (2 * (n + 1)) = r at hr hrN h2 hmod
  have h : (((2 * (r / 2).toNat : ℕ)) : ℤ) = r := by omega
  exact ⟨(r / 2).toNat, by omega, by rwa [h]⟩

/-- In a residue class modulo `2 (n + 1)` containing the degree `2 i` with `i ≤ n`, every other
degree is above `2 n`. -/
private theorem lt_of_modEq_of_ne {k : ℤ} {i j : ℕ} (hi : i ≤ n)
    (hik : ((2 * i : ℕ) : ℤ) ≡ k [ZMOD 2 * (n + 1)]) (hjk : (j : ℤ) ≡ k [ZMOD 2 * (n + 1)])
    (hji : j ≠ 2 * i) : 2 * n < j :=
  lt_of_not_ge fun hj ↦ hji <| (Int.natCast_modEq_iff (n := 2 * (n + 1)).1
    (by exact_mod_cast hjk.trans hik.symm)).eq_of_lt_of_lt (by omega) (by omega)

/-- The inclusion of the summand `H₂ᵢ(CPⁿ; R)`, `i ≤ n`, into the coproduct over its residue class
modulo `2 (n + 1)` is an isomorphism, since the other summands vanish. -/
private theorem isIso_ι_two_mul {k : ℤ} {i : ℕ} (hi : i ≤ n)
    (hik : ((2 * i : ℕ) : ℤ) ≡ k [ZMOD 2 * (n + 1)]) :
    IsIso (Sigma.ι (fun j : {j : ℕ // (j : ℤ) ≡ k [ZMOD 2 * (n + 1)]} ↦
      ((AlgebraicTopology.singularHomologyFunctor A j).obj R).obj
        (TopCat.of (ComplexProjectiveSpace n))) ⟨2 * i, hik⟩) :=
  Cofan.IsColimit.isIso_inj_of_isInitial (coproductIsCoproduct _) _ fun j hj ↦
    (isZero_singularHomology_of_lt R (lt_of_modEq_of_ne hi hik j.property
      fun h ↦ hj (Subtype.ext h))).isInitial

/-- **The homology of `CPⁿ` in an even residue class modulo `2 (n + 1)`.** For even `k`, the
coproduct of the homology groups `Hⱼ(CPⁿ; R)` over the degrees `j ≡ k` modulo `2 (n + 1)` is `R`:
exactly one of these degrees is among `0, 2, …, 2n`, and the homology vanishes in all the others.
On that summand `H₂ᵢ(CPⁿ; R)` it is `TauCeti.ComplexProjectiveSpace.singularHomologyIso`
(`TauCeti.ComplexProjectiveSpace.ι_sigmaSingularHomologyModEqIso_hom`). -/
def sigmaSingularHomologyModEqIso {k : ℤ} (hk : Even k) :
    (∐ fun j : {j : ℕ // (j : ℤ) ≡ k [ZMOD 2 * (n + 1)]} ↦
      ((AlgebraicTopology.singularHomologyFunctor A j).obj R).obj
        (TopCat.of (ComplexProjectiveSpace n))) ≅ R :=
  have hi := (exists_two_mul_modEq (n := n) hk).choose_spec
  have := isIso_ι_two_mul R hi.1 hi.2
  (asIso (Sigma.ι _ ⟨_, hi.2⟩)).symm ≪≫ singularHomologyIso R hi.1

/-- On the summand `H₂ᵢ(CPⁿ; R)`, `i ≤ n`, of its residue class, the isomorphism
`TauCeti.ComplexProjectiveSpace.sigmaSingularHomologyModEqIso` is
`TauCeti.ComplexProjectiveSpace.singularHomologyIso`. -/
@[reassoc (attr := simp)]
theorem ι_sigmaSingularHomologyModEqIso_hom {k : ℤ} (hk : Even k) {i : ℕ} (hi : i ≤ n)
    (hik : ((2 * i : ℕ) : ℤ) ≡ k [ZMOD 2 * (n + 1)]) :
    Sigma.ι (fun j : {j : ℕ // (j : ℤ) ≡ k [ZMOD 2 * (n + 1)]} ↦
        ((AlgebraicTopology.singularHomologyFunctor A j).obj R).obj
          (TopCat.of (ComplexProjectiveSpace n))) ⟨2 * i, hik⟩ ≫
      (sigmaSingularHomologyModEqIso R hk).hom = (singularHomologyIso R hi).hom := by
  have hi₀ := (exists_two_mul_modEq (n := n) hk).choose_spec
  obtain rfl : i = (exists_two_mul_modEq (n := n) hk).choose := by
    have := (Int.natCast_modEq_iff (n := 2 * (n + 1)).1
      (by exact_mod_cast hik.trans hi₀.2.symm)).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have := isIso_ι_two_mul R hi hik
  simp [sigmaSingularHomologyModEqIso]

end TauCeti.ComplexProjectiveSpace
