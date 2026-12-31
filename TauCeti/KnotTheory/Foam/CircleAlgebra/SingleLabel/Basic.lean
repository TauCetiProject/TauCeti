/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Elimination
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Spanning
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.PerfectPairing
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Transport
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.Ring

/-!
# One-labelled equivariant circle algebras

The one-labelled circle at rank `N > 0` is the quotient by the monic polynomial
`x^N - e₁ x^(N-1) + ⋯ + (-1)^N e_N`. Its powers through `x^(N-1)` form a basis
over the full equivariant coefficient ring, and coincide with the prescribed rectangular
Schur classes. Extracting the last coordinate and multiplying by a unit `σ` gives the
normalized perfect sphere trace over arbitrary commutative rings. The Frobenius coalgebra
structure with this trace as counit is `singleLabelCoalgebra`. These bases and
pairings supply the algebraic circle decomposition, without a separability assumption.

The Chern presentation follows H. Wu, *Equivariant colored sl(N)-homology for links*,
arXiv:1002.2662v2, §2.3. The coefficient trace uses the monic-quotient pairing from
`TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.PerfectPairing`.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (N : ℕ)

private def partialPolynomial : ℕ → Polynomial (MvPolynomial (Fin N) R)
  | 0 => 1
  | n + 1 => Polynomial.X * partialPolynomial n +
      Polynomial.C ((-1) ^ (n + 1) * (chernPolynomial (X : Fin N → MvPolynomial _ R)).coeff (n + 1))

private theorem partialPolynomial_monic (n : ℕ) : (partialPolynomial R N n).Monic := by
  nontriviality R
  induction n with
  | zero => exact Polynomial.monic_one
  | succ n ih =>
    apply (Polynomial.monic_X.mul ih).add_of_left
    apply Polynomial.degree_C_le.trans_lt
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by
      rw [Polynomial.natDegree_X_mul ih.ne_zero]; omega)

private theorem partialPolynomial_natDegree [Nontrivial R] (n : ℕ) :
    (partialPolynomial R N n).natDegree = n := by
  induction n with
  | zero => simp [partialPolynomial]
  | succ n ih =>
    rw [partialPolynomial, Polynomial.natDegree_add_C,
      Polynomial.natDegree_X_mul (partialPolynomial_monic R N n).ne_zero, ih]

private theorem complementaryCoefficient_single_succ (n : ℕ) :
    complementaryCoefficient R N 1 (n + 1) =
      (chernPolynomial (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N 1))).coeff (n + 1) -
        X 0 * complementaryCoefficient R N 1 n := by
  rw [complementaryCoefficient_succ]
  congr 1
  rw [Finset.sum_eq_single (0, n)]
  · have hc : (chernPolynomial (X : Fin 1 → DecorationPolynomial R N 1)).coeff 1 = X 0 :=
      chernPolynomial_coeff_succ _ (0 : Fin 1)
    simp only [zero_add, hc]
  · intro ij hij hne
    have hij' : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    have hi0 : ij.1 ≠ 0 := by
      intro h
      apply hne
      exact Prod.ext h (by omega)
    have hi : 1 < ij.1 + 1 := by omega
    rw [chernPolynomial_coeff_eq_zero _ hi, zero_mul]
  · simp

private theorem unique_complementaryCoefficient (n : ℕ) :
    uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1) (complementaryCoefficient R N 1 n) =
      Polynomial.C ((-1) ^ n) * partialPolynomial R N n := by
  induction n with
  | zero => simp [partialPolynomial]
  | succ n ih =>
    rw [complementaryCoefficient_single_succ, map_sub, map_mul, ih]
    have hc := (uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1)).toRingHom.map_chernPolynomial
      (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N 1))
    have hc' := congrArg (fun p ↦ p.coeff (n + 1)) hc
    simp only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_toRingEquiv] at hc'
    rw [hc']
    have he := Polynomial.C.map_chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)
    simp only [uniqueAlgEquiv_apply, eval₂_C, eval₂_X]
    rw [← he, Polynomial.coeff_map]
    simp only [partialPolynomial, map_mul, map_pow, map_neg, map_one,
      pow_succ]
    have hs : (-1 : Polynomial (MvPolynomial (Fin N) R)) ^ n * (-1) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    ring_nf at hs ⊢
    simp_all only [mul_one]

private theorem partialPolynomial_coeff (n i : ℕ) (hi : i ≤ n) :
    (partialPolynomial R N n).coeff i = (-1) ^ (n - i) *
      (chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff (n - i) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [partialPolynomial]
  | succ n ih =>
    cases i with
    | zero =>
      rw [partialPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_C_zero, zero_add, Nat.sub_zero]
    | succ i =>
      simpa only [partialPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, add_zero, Nat.succ_sub_succ_eq_sub]
        using ih i (by omega)

/-- The monic characteristic polynomial with equivariant elementary coefficients.
It is `x^N - e₁ x^(N-1) + ⋯ + (-1)^N e_N`. -/
def singleLabelPolynomial : Polynomial (MvPolynomial (Fin N) R) := partialPolynomial R N N

/-- The characteristic polynomial is monic over every commutative coefficient ring. -/
theorem singleLabelPolynomial_monic : (singleLabelPolynomial R N).Monic :=
  partialPolynomial_monic R N N

/-- Over a nonzero base ring, the characteristic polynomial has degree `N`. -/
@[simp] theorem singleLabelPolynomial_natDegree [Nontrivial R] :
    (singleLabelPolynomial R N).natDegree = N := partialPolynomial_natDegree R N N

/-- The coefficient of `x^i` is the signed equivariant elementary coefficient `e_(N-i)`;
coefficient `e₀` is one. -/
theorem singleLabelPolynomial_coeff (i : ℕ) (hi : i ≤ N) :
    (singleLabelPolynomial R N).coeff i = (-1) ^ (N - i) *
      (chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff (N - i) :=
  partialPolynomial_coeff R N N i hi

/-- The circle polynomial has leading coefficient `1` in degree `N`. -/
@[simp] theorem singleLabelPolynomial_coeff_self : (singleLabelPolynomial R N).coeff N = 1 := by
  simp [singleLabelPolynomial_coeff R N N le_rfl]

/-- The coefficient of `x^(N-k)` in the circle polynomial is `(-1)^k e_k`, for `1 ≤ k ≤ N`;
the variable `i : Fin N` is `e_(i+1)`. -/
theorem singleLabelPolynomial_coeff_sub_succ (i : Fin N) :
    (singleLabelPolynomial R N).coeff (N - (i.val + 1)) = (-1) ^ (i.val + 1) * X i := by
  rw [singleLabelPolynomial_coeff R N _ (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.succ_le_of_lt i.isLt), chernPolynomial_coeff_succ]

/-- The circle polynomial has no coefficients above degree `N`. -/
theorem singleLabelPolynomial_coeff_eq_zero {i : ℕ} (hi : N < i) :
    (singleLabelPolynomial R N).coeff i = 0 := by
  nontriviality R
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi)

/-- At rank two the circle polynomial is `x² - e₁x + e₂`. -/
theorem singleLabelPolynomial_two :
    singleLabelPolynomial R 2 =
      Polynomial.X ^ 2 - Polynomial.C (X 0) * Polynomial.X + Polynomial.C (X 1) := by
  ext n : 2
  have h0 := singleLabelPolynomial_coeff_sub_succ R 2 0
  have h1 := singleLabelPolynomial_coeff_sub_succ R 2 1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  rcases n with _ | _ | _ | n
  · simpa using h1
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using h0
  · simp
  · rw [singleLabelPolynomial_coeff_eq_zero R 2 (by omega)]
    simp [Polynomial.coeff_X_pow]

private theorem unique_decorationRelation (hN : 0 < N) :
    uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1) (decorationRelation R N 1 0) =
      Polynomial.C ((-1) ^ (N + 1)) * singleLabelPolynomial R N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hrel : decorationRelation R (n + 1) 1 0 =
      -complementaryCoefficient R (n + 1) 1 (n + 1) := by
    have hc : chernPolynomial (X : Fin 1 → DecorationPolynomial R (n + 1) 1) =
        1 + Polynomial.C (X 0) * Polynomial.X := chernPolynomial_fin_one _
    have hb : (chernPolynomial (fun j : Fin n ↦
        complementaryCoefficient R (n + 1) 1 (j.val + 1))).coeff n =
        complementaryCoefficient R (n + 1) 1 n := by
      cases n with
      | zero => simp
      | succ n => exact chernPolynomial_coeff_succ _ ⟨n, by omega⟩
    rw [decorationRelation_def]
    simp only [Nat.succ_sub_one, Fin.val_zero, Nat.add_zero]
    rw [hc, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hb,
      chernPolynomial_coeff_eq_zero _ (by omega : n < n + 1), zero_add,
      complementaryCoefficient_single_succ]
    ring
  rw [hrel, map_neg, unique_complementaryCoefficient]
  simp only [singleLabelPolynomial, pow_succ, map_mul, map_neg, map_one]
  ring

private theorem map_decorationIdeal_single (hN : 0 < N) :
    Ideal.map (uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1)).toRingEquiv.toRingHom
      (decorationIdeal R N 1) = Ideal.span {singleLabelPolynomial R N} := by
  have hi : decorationIdeal R N 1 = Ideal.span {decorationRelation R N 1 0} := by
    apply le_antisymm
    · apply (decorationIdeal_le_iff R N 1 _).mpr
      intro r
      have : r = 0 := Subsingleton.elim _ _
      subst r
      exact Ideal.subset_span (Set.mem_singleton _)
    · apply Ideal.span_le.mpr
      rw [Set.singleton_subset_iff]
      exact (decorationIdeal_le_iff R N 1 _).mp le_rfl 0
  rw [hi, Ideal.map_span, Set.image_singleton]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]
  rw [unique_decorationRelation R N hN]
  exact Ideal.span_singleton_mul_left_unit
    ((isUnit_one.neg.pow (N + 1)).map Polynomial.C) _

/-- The one-labelled Chern presentation is the monic characteristic-polynomial quotient,
with its full equivariant coefficient action. -/
def singleLabelEquiv (hN : 0 < N) :
    CircleAlgebra R N 1 ≃ₐ[MvPolynomial (Fin N) R] AdjoinRoot (singleLabelPolynomial R N) :=
  (decorationEquiv R N 1 (by omega)).symm.trans
    (Ideal.quotientEquivAlg (decorationIdeal R N 1) _
      (uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1))
      (map_decorationIdeal_single R N hN).symm)

/-- The first Chern class maps to the distinguished root of the characteristic polynomial. -/
@[simp] theorem singleLabelEquiv_c (hN : 0 < N) :
    singleLabelEquiv R N hN (c 0) = AdjoinRoot.root (singleLabelPolynomial R N) := by
  -- Normalize the coefficient-ring coercions in the two quotient presentations.
  dsimp only [singleLabelEquiv]
  erw [AlgEquiv.trans_apply, decorationEquiv_symm_c,
    Ideal.quotientEquivAlg_mk]
  simp only [uniqueAlgEquiv_apply, eval₂_X]
  exact AdjoinRoot.mk_X

/-- The inverse quotient comparison sends its distinguished root to the first Chern class. -/
@[simp] theorem singleLabelEquiv_symm_root (hN : 0 < N) :
    (singleLabelEquiv R N hN).symm (AdjoinRoot.root (singleLabelPolynomial R N)) = c 0 := by
  apply (singleLabelEquiv R N hN).injective
  simp

private def singleLabelPowerBasis [Nontrivial R] (hN : 0 < N) :
    Module.Basis (Fin N) (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  ((AdjoinRoot.powerBasis' (singleLabelPolynomial_monic R N)).basis.reindex
    (finCongr (singleLabelPolynomial_natDegree R N))).map
      (singleLabelEquiv R N hN).symm.toLinearEquiv

private theorem singleLabelPowerBasis_apply [Nontrivial R] (hN : 0 < N) (i : Fin N) :
    singleLabelPowerBasis R N hN i = (c (R := R) (N := N) (a := 1) 0) ^ i.val := by
  simp [singleLabelPowerBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    (AdjoinRoot.powerBasis' (singleLabelPolynomial_monic R N)).basis_eq_pow]
  -- Reindexing by equality of the bounds preserves the natural-number exponent.
  rfl

private theorem singleLabel_linearIndependent (hN : 0 < N) :
    LinearIndependent (MvPolynomial (Fin N) R)
      (fun i : Fin N ↦ (c (R := R) (N := N) (a := 1) 0) ^ i.val) := by
  nontriviality R
  exact (funext (singleLabelPowerBasis_apply R N hN)) ▸
    (singleLabelPowerBasis R N hN).linearIndependent

private theorem singleLabel_span (hN : 0 < N) :
    Submodule.span (MvPolynomial (Fin N) R)
      (Set.range fun i : Fin N ↦ (c (R := R) (N := N) (a := 1) 0) ^ i.val) = ⊤ := by
  nontriviality R
  exact (funext (singleLabelPowerBasis_apply R N hN)) ▸
    (singleLabelPowerBasis R N hN).span_eq

/-- The basis `1, c₁, …, c₁^(N-1)` of the one-labelled circle, valid over every
commutative base ring. -/
def singleLabelBasis (hN : 0 < N) :
    Module.Basis (Fin N) (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  Module.Basis.mk (singleLabel_linearIndependent R N hN) (singleLabel_span R N hN).ge

@[simp] theorem singleLabelBasis_apply (hN : 0 < N) (i : Fin N) :
    singleLabelBasis R N hN i = (c (R := R) (N := N) (a := 1) 0) ^ i.val := by
  simp [singleLabelBasis]

/-- On a one-labelled circle, a Schur class in the rectangle is the corresponding power
of the first Chern class. -/
theorem schur_singleLabel_eq_pow (μ : YoungDiagram) (hrow : μ.colLen 0 ≤ 1)
    (hcol : μ.rowLen 0 ≤ N - 1) :
    schur R N 1 μ = (c (R := R) (N := N) (a := 1) 0) ^ μ.card := by
  have hp : diagramSchurPoly 1 R μ = (X (0 : Fin 1)) ^ μ.card := by
    simpa only [Fin.prod_univ_one, diagramSchurPoly_bot, mul_one] using
      (diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add (R := R) (N := 1)
        (μ := ⊥) (ν := μ) (c := μ.card) (by simp) hrow (by
          intro j hj
          have : j = 0 := by omega
          subst j
          simp [YoungDiagram.card_eq_rowLen_of_colLen_le_one hrow]))
  have hi : aeval (fun i : Fin 1 ↦ esymm (Fin 1) R (i.val + 1)) =
      AlgHom.id R (MvPolynomial (Fin 1) R) := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp [esymm_one]
  have h := aeval_circleSchurPolynomial (R := R) N 1 μ hcol (fun _ ↦ 0)
  rw [circleSchurPolynomial_eq_rename, aeval_rename] at h
  simp only [Function.comp_def, Sum.elim_inl, hi, AlgHom.id_apply] at h
  apply (polynomialEquiv R N 1).injective
  rw [polynomialEquiv_schur, circleSchurPolynomial_eq_rename, h, hp, map_pow,
    rename_X, map_pow, polynomialEquiv_c]

/-- The prescribed rectangular Schur classes form a basis for the one-labelled circle
at every positive rank, over the full equivariant coefficient ring. -/
def singleLabelSchurBasis (hN : 0 < N) :
    Module.Basis (Set.Iic (YoungDiagram.rect 1 (N - 1))) (MvPolynomial (Fin N) R)
      (CircleAlgebra R N 1) :=
  (singleLabelBasis R N hN).reindex ((YoungDiagram.rectOneEquivFin (N - 1)).trans
    (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ N)))).symm

@[simp] theorem singleLabelSchurBasis_apply (hN : 0 < N)
    (μ : Set.Iic (YoungDiagram.rect 1 (N - 1))) :
    singleLabelSchurBasis R N hN μ = schur R N 1 μ := by
  rw [singleLabelSchurBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    singleLabelBasis_apply, schur_singleLabel_eq_pow R N μ
      (YoungDiagram.le_rect_iff.mp μ.property).1 (YoungDiagram.le_rect_iff.mp μ.property).2]
  simp only [Equiv.trans_apply, finCongr_apply_coe, YoungDiagram.rectOneEquivFin_apply_val]

/-- One-labelled equivariant circle algebras are free, including in positive characteristic. -/
instance [hN : Fact (1 ≤ N)] :
    Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  .of_basis (singleLabelBasis R N hN.out)

/-- The normalized sphere trace on a one-labelled circle. It extracts the coefficient of
`c₁^(N-1)` and multiplies it by the normalization unit `σ`. -/
def singleLabelSphereTrace (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    CircleAlgebra R N 1 →ₗ[MvPolynomial (Fin N) R] MvPolynomial (Fin N) R :=
  (σ : MvPolynomial (Fin N) R) •
    ((AdjoinRoot.lastCoeff (singleLabelPolynomial_monic R N)).comp
      (singleLabelEquiv R N hN).toLinearMap)

/-- Evaluate the normalized trace through the characteristic-polynomial quotient. -/
theorem singleLabelSphereTrace_apply (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ)
    (z : CircleAlgebra R N 1) :
    singleLabelSphereTrace R N hN σ z = (σ : MvPolynomial (Fin N) R) *
      AdjoinRoot.lastCoeff (singleLabelPolynomial_monic R N) (singleLabelEquiv R N hN z) := (rfl)

/-- The sphere trace is `σ` on the top power and zero on all lower basis powers. -/
@[simp] theorem singleLabelSphereTrace_pow (hN : 0 < N)
    (σ : (MvPolynomial (Fin N) R)ˣ) (i : Fin N) :
    singleLabelSphereTrace R N hN σ ((c (R := R) (N := N) (a := 1) 0) ^ i.val) =
      if i.val + 1 = N then (σ : MvPolynomial (Fin N) R) else 0 := by
  nontriviality R
  simp only [singleLabelSphereTrace, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, map_pow, singleLabelEquiv_c]
  rw [AdjoinRoot.lastCoeff_root_pow (singleLabelPolynomial_monic R N)
    (by rw [singleLabelPolynomial_natDegree]; exact i.isLt), singleLabelPolynomial_natDegree]
  split_ifs <;> simp

/-- The sphere trace is determined by its values on the power basis. -/
theorem eq_singleLabelSphereTrace_iff (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ)
    (f : CircleAlgebra R N 1 →ₗ[MvPolynomial (Fin N) R] MvPolynomial (Fin N) R) :
    f = singleLabelSphereTrace R N hN σ ↔ ∀ i : Fin N,
      f ((c (R := R) (N := N) (a := 1) 0) ^ i.val) =
        if i.val + 1 = N then (σ : MvPolynomial (Fin N) R) else 0 := by
  constructor
  · rintro rfl
    exact singleLabelSphereTrace_pow R N hN σ
  · intro h
    apply (singleLabelBasis R N hN).ext
    simpa only [singleLabelBasis_apply, singleLabelSphereTrace_pow] using h

/-- The normalized sphere pairing on the one-labelled circle is perfect over an arbitrary
commutative base ring. This is stronger than nondegeneracy over the integers. -/
instance singleLabelSphereTrace_isPerfPair (hN : 0 < N)
    (σ : (MvPolynomial (Fin N) R)ˣ) :
    ((LinearMap.mul (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)).compr₂
      (singleLabelSphereTrace R N hN σ)).IsPerfPair := by
  let ε := (AdjoinRoot.lastCoeff (singleLabelPolynomial_monic R N)).comp
    (singleLabelEquiv R N hN).toLinearMap
  let p := (LinearMap.mul (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)).compr₂ ε
  have : p.IsPerfPair :=
    ((AdjoinRoot.lastCoeff (singleLabelPolynomial_monic R N)).isPerfPair_mul_compr₂_comp_iff
      (singleLabelEquiv R N hN)).mpr inferInstance
  have := Module.IsReflexive.of_isPerfPair p
  apply LinearMap.IsPerfPair.of_bijective
  convert (LinearEquiv.smulOfUnit
      (M := Module.Dual (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)) σ).bijective.comp
    (LinearMap.IsPerfPair.bijective_left p) using 1
  ext x y
  -- Scalar multiplication on the dual is pointwise multiplication of the trace value.
  rfl

/-- The Frobenius coalgebra structure on the one-labelled circle algebra whose counit is the
sphere trace normalized by `σ`. -/
@[instance_reducible]
def singleLabelCoalgebra (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    Coalgebra (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  LinearMap.frobeniusCoalgebra (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
    (singleLabelSphereTrace R N hN σ)

/-- The coalgebra structure of the one-labelled circle is the Frobenius coalgebra of its normalized
sphere trace. -/
theorem singleLabelCoalgebra_def (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    singleLabelCoalgebra R N hN σ =
      letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
        .of_basis (singleLabelBasis R N hN)
      letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
        .of_basis (singleLabelBasis R N hN)
      LinearMap.frobeniusCoalgebra (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
        (singleLabelSphereTrace R N hN σ) := (rfl)

/-- The counit of the one-labelled circle is its normalized sphere trace. -/
@[simp] theorem singleLabelCoalgebra_counit (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    (singleLabelCoalgebra R N hN σ).counit = singleLabelSphereTrace R N hN σ :=
  letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  LinearMap.frobeniusCoalgebra_counit (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
    (singleLabelSphereTrace R N hN σ)

/-- The coalgebra structure of the one-labelled circle satisfies the Frobenius law. -/
theorem singleLabelCoalgebra_isFrobenius (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    letI := singleLabelCoalgebra R N hN σ
    Coalgebra.IsFrobenius (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  LinearMap.frobeniusCoalgebra_isFrobenius (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
    (singleLabelSphereTrace R N hN σ)

end TauCeti.CircleAlgebra
