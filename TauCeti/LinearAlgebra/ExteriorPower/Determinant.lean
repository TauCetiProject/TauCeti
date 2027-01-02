/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.Matrix.Compound
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
import TauCeti.RingTheory.PicardGroup.IndexIdeal.Basic

/-!
# Determinants of exterior-power actions

The **Sylvester–Franke theorem** computes the determinant of the action of a matrix on an exterior
power: for an `n × n` matrix `A` over a commutative ring and `0 < r`, the `r`-th compound matrix
`A.compound r`, the matrix of `⋀ʳ A` in the exterior-power basis, has determinant
`det A ^ (n - 1).choose (r - 1)`. For instance `⋀ⁿ A` has determinant `det A`, and on a free
module of rank four `⋀² A` has determinant `det A ^ 3`.

The exponent counts the `r`-element subsets containing a given index. Indeed, for a diagonal
matrix `diag(d)` the compound matrix is diagonal with entries `∏ i ∈ S, d i`, so its determinant
is `∏ S, ∏ i ∈ S, d i = (∏ i, d i) ^ (n - 1).choose (r - 1)`. Since the compound matrix is
multiplicative (the Cauchy–Binet formula `Matrix.compound_mul`), the general case over a field
follows from the factorisation of a matrix as a product of transvections and a diagonal matrix,
once one knows that transvections have compound matrices of determinant one. In characteristic
other than two this holds because `A ↦ det (A.compound r)` is multiplicative and a transvection
`t(c) = 1 + c • Eᵢⱼ` satisfies `t(2c) = t(c) ^ 2` while being conjugate to `t(2c)` by a diagonal
matrix. The identity over every commutative ring then follows from the case of the generic matrix
over the fraction field of `MvPolynomial (ι × ι) ℤ`, by specialisation.

The identity is transported to linear maps: on a free module of rank `n` the determinant
of `exteriorPower.map r f` is `det f ^ (n - 1).choose (r - 1)`, and the same holds for
`LinearMap.projectiveDet` on a finite projective module of constant rank `n`, by localising at
maximal ideals. Over a commutative ring, the determinant of the exterior-power action is therefore
a power of the original determinant, compatibly with base change.

For a finite projective module `M` of constant rank `p`, the determinants of the endomorphisms of
`Rᵖ` that factor through `M` generate the unit ideal
(`LinearMap.span_projectiveDet_comp_eq_top`). They are the values of the pairing between `⋀ᵖ M*`
and `⋀ᵖ M` on decomposable elements `φ₁ ∧ … ∧ φₚ` and `v₁ ∧ … ∧ vₚ`. Such elements span, and the
contraction `(⋀ᵖ M)* ⊗ ⋀ᵖ M → R` is onto because `⋀ᵖ M` is invertible.

## Main results

* `Matrix.det_compound`: the Sylvester–Franke theorem
  `det (A.compound r) = det A ^ (n - 1).choose (r - 1)` for `0 < r`.
* `Matrix.det_exteriorSquareFinThree`: the case `n = 3`, `r = 2`, for the exterior square
  `Matrix.exteriorSquareFinThree` of a `3 × 3` matrix: its determinant is `(det A)²`.
* `LinearMap.det_exteriorPower_map`: the same for an endomorphism of a free module.
* `LinearMap.det_exteriorPower_map_of_nonempty_linearEquiv` and
  `LinearEquiv.det_exteriorPower_of_nonempty_linearEquiv`: for `0 < r`, an endomorphism of a free
  module whose `r`-th exterior power is free of rank one, that is, of rank `r`, acts on it with
  its determinant.
* `LinearMap.projectiveDet_exteriorPower_map`: the same for an endomorphism of a finite projective
  module of constant rank.
* `LinearMap.span_projectiveDet_comp_eq_top`: the determinants of the endomorphisms of `Rᵖ`
  factoring through a finite projective module of constant rank `p` generate the unit ideal.

## References

* L. Tornheim, *The Sylvester–Franke theorem*, Amer. Math. Monthly 59 (1952), 389–391.
-/

public section

open Module

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The determinant of the `r`-th compound matrix, as a multiplicative map of square matrices. -/
private noncomputable def detCompoundHom (R : Type*) [CommRing R] (r : ℕ) :
    Matrix ι ι R →* R :=
  detMonoidHom.comp (compoundMonoidHom R ι r)

private theorem detCompoundHom_apply (r : ℕ) (A : Matrix ι ι R) :
    detCompoundHom R r A = (A.compound r).det := by
  simp [detCompoundHom]

/-- When `2` is a unit, transvections have compound matrices of determinant one: the
multiplicative map `A ↦ det (A.compound r)` takes the same value on `t(c)` and on its conjugate
`t(2c) = t(c) ^ 2` by a diagonal matrix, and this value is a unit. -/
private theorem det_compound_transvection (h2 : IsUnit (2 : R)) {i j : ι} (hij : i ≠ j) (c : R)
    (r : ℕ) : ((transvection i j c).compound r).det = 1 := by
  rw [← detCompoundHom_apply]
  set f := detCompoundHom (ι := ι) R r
  -- `t(2c) = t(c) ^ 2`, and `t(c)` is invertible with inverse `t(-c)`.
  have hsq : f (transvection i j (2 * c)) = f (transvection i j c) ^ 2 := by
    rw [sq, ← map_mul, transvection_mul_transvection_same _ _ hij, two_mul]
  have hinv : f (transvection i j c) * f (transvection i j (-c)) = 1 := by
    rw [← map_mul, transvection_mul_transvection_same _ _ hij, add_neg_cancel,
      transvection_zero, map_one]
  -- The diagonal matrix `D = 1 + Eᵢᵢ`, with entry `2` at `i`, conjugates `t(c)` to `t(2c)`.
  let D : Matrix ι ι R := 1 + single i i 1
  let a : R := ↑h2.unit⁻¹
  have hDD' : D * (1 + single i i (-a)) = 1 := by
    simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, single_mul_single_same, one_mul]
    rw [add_assoc, ← single_add, ← single_add,
      show (1 + (-a + -a) : R) = 0 by rw [← h2.mul_val_inv]; ring, single_zero, add_zero]
  have hD : f D * f (1 + single i i (-a)) = 1 := by rw [← map_mul, hDD', map_one]
  have hconj : D * transvection i j c = transvection i j (2 * c) * D := by
    have h0 : single i j (2 * c) * single i i (1 : R) = 0 :=
      single_mul_single_of_ne _ _ _ _ hij.symm _
    rw [transvection, transvection]
    simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h0, single_mul_single_same,
      one_mul, add_zero]
    rw [two_mul, single_add]
    abel
  have hcomm : f (transvection i j c) = f (transvection i j (2 * c)) := by
    have h := congrArg f hconj
    rw [map_mul, map_mul, mul_comm (f _) (f D)] at h
    exact (IsUnit.of_mul_eq_one _ hD).mul_left_cancel h
  have hu : IsUnit (f (transvection i j c)) := IsUnit.of_mul_eq_one _ hinv
  rw [hsq, sq] at hcomm
  exact hu.mul_left_cancel (hcomm.symm.trans (mul_one _).symm)

/-- The Sylvester–Franke theorem over a field of characteristic other than two, from the
factorisation of a matrix as transvections times a diagonal matrix. -/
private theorem det_compound_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix ι ι K) {r : ℕ} (hr : 0 < r) :
    (A.compound r).det = A.det ^ (Fintype.card ι - 1).choose (r - 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  -- Products of transvections have determinant one and compound matrices of determinant one.
  have hcomp (L : List (TransvectionStruct ι K)) :
      detCompoundHom K r (L.map TransvectionStruct.toMatrix).prod = 1 := by
    rw [map_list_prod, List.map_map]
    exact List.prod_eq_one fun x hx ↦ by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      exact (detCompoundHom_apply r _).trans (det_compound_transvection (Ne.isUnit h2) t.hij t.c r)
  have h := hcomp L
  have h' := hcomp L'
  rw [detCompoundHom_apply] at h h'
  rw [compound_mul, compound_mul, det_mul, det_mul, h, h', det_mul, det_mul,
    TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    compound_diagonal, det_diagonal, det_diagonal, Set.powersetCard.prod_prod hr]
  simp only [one_mul, mul_one]

/-- **The Sylvester–Franke theorem**: for `0 < r`, the `r`-th compound matrix of a square matrix
`A` with `n` rows has determinant `det A ^ (n - 1).choose (r - 1)`. -/
theorem det_compound (A : Matrix ι ι R) {r : ℕ} (hr : 0 < r) :
    (A.compound r).det = A.det ^ (Fintype.card ι - 1).choose (r - 1) := by
  -- The identity for the generic matrix `X` over `P = ℤ[Xᵢⱼ]`, checked in its fraction field.
  let P := MvPolynomial (ι × ι) ℤ
  let X := mvPolynomialX ι ι ℤ
  have hX : (X.compound r).det = X.det ^ (Fintype.card ι - 1).choose (r - 1) := by
    have h2 : (2 : FractionRing P) ≠ 0 := by
      have h := (IsFractionRing.injective P (FractionRing P)).ne (two_ne_zero : (2 : P) ≠ 0)
      rwa [map_ofNat, map_zero] at h
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_pow, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, ← compound_map]
    exact det_compound_of_two_ne_zero h2 _ hr
  -- Specialise the generic matrix to `A`.
  let ψ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : ι × ι ↦ A p.1 p.2
  have hA : X.map ψ = A := mvPolynomialX_map_eval₂ _ A
  have h := congrArg ψ hX
  rwa [map_pow, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, ← compound_map, hA] at h

/-- **The determinant of the exterior square** of a `3 × 3` matrix is the square of its
determinant: the case `n = 3`, `r = 2` of `Matrix.det_compound`. -/
@[simp]
theorem det_exteriorSquareFinThree (A : Matrix (Fin 3) (Fin 3) R) :
    (exteriorSquareFinThree R A).det = A.det ^ 2 := by
  rw [exteriorSquareFinThree_eq_submatrix_compound, det_submatrix_equiv_self,
    det_compound _ two_pos, Fintype.card_fin]
  rfl

end Matrix

namespace LinearMap

open TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The Sylvester–Franke theorem** for linear maps: for `0 < r`, an endomorphism `f` of a free
module of rank `n` acts on its `r`-th exterior power with determinant
`det f ^ (n - 1).choose (r - 1)`. In infinite rank both determinants are `1`. -/
theorem det_exteriorPower_map [Module.Free R M] (f : M →ₗ[R] M) {r : ℕ} (hr : 0 < r) :
    LinearMap.det (exteriorPower.map r f) = LinearMap.det f ^ (finrank R M - 1).choose (r - 1) := by
  nontriviality R
  by_cases hM : Module.Finite R M
  · let b := Module.finBasis R M
    rw [← LinearMap.det_toMatrix (b.exteriorPower r), ← LinearMap.det_toMatrix b,
      Module.Basis.toMatrix_exteriorPower_map_eq_compound, Matrix.det_compound _ hr,
      Fintype.card_fin]
  · -- In infinite rank, the exterior power has an infinite basis, so neither module is finite.
    rw [det_eq_one_of_not_module_finite hM, one_pow]
    refine det_eq_one_of_not_module_finite (fun h ↦ ?_) _
    classical
    let b := Module.Free.chooseBasis R M
    let _ : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
    have : Infinite (Module.Free.ChooseBasisIndex R M) :=
      not_finite_iff_infinite.mp fun _ ↦ hM (Module.Finite.of_basis b)
    have : NeZero r := ⟨hr.ne'⟩
    have := Module.Finite.finite_basis (b.exteriorPower r)
    exact not_finite (Set.powersetCard (Module.Free.ChooseBasisIndex R M) r)

/-- An endomorphism `f` of a free module `M` whose `r`-th exterior power `⋀ʳM` is free of rank one,
for `0 < r`, that is, of a free module of rank `r`, acts on `⋀ʳM` with determinant `det f`. -/
theorem det_exteriorPower_map_of_nonempty_linearEquiv [Module.Free R M] {r : ℕ}
    [Nonempty (R ≃ₗ[R] ⋀[R]^r M)] (f : M →ₗ[R] M) (hr : 0 < r) :
    LinearMap.det (exteriorPower.map r f) = LinearMap.det f := by
  nontriviality R
  rw [det_exteriorPower_map f hr]
  by_cases hM : Module.Finite R M
  · obtain ⟨e⟩ := ‹Nonempty (R ≃ₗ[R] ⋀[R]^r M)›
    -- `⋀ʳM` has rank `(finrank R M).choose r = 1`, so `M` has rank `r`
    have h1 : (finrank R M).choose r = 1 := by
      rw [← exteriorPower.finrank_eq, ← e.finrank_eq, Module.finrank_self]
    rw [(Nat.choose_eq_one_iff.1 h1).resolve_left hr.ne', Nat.choose_self, pow_one]
  · rw [det_eq_one_of_not_module_finite hM, one_pow]

/-- **The Sylvester–Franke theorem** for finite projective modules: for `0 < r`, an endomorphism
`f` of a finite projective module of constant rank `d` acts on its `r`-th exterior power with
determinant `projectiveDet f ^ (d - 1).choose (r - 1)`. -/
theorem projectiveDet_exteriorPower_map [Module.Finite R M] [Module.Projective R M] {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := R) M p = d) (f : Module.End R M) {r : ℕ} (hr : 0 < r) :
    projectiveDet (exteriorPower.map r f) = projectiveDet f ^ (d - 1).choose (r - 1) := by
  refine Module.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P _ ↦ ?_
  let A := Localization.AtPrime P
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have hfin : finrank A (A ⊗[R] M) = d := by
    rw [← rankAtStalk_eq_finrank_tensorProduct (M := M) ⟨P, inferInstance⟩, hd]
  -- Over the local ring `A`, the base change of `⋀ʳ f` is conjugate to `⋀ʳ` of the base change
  -- of `f`, an endomorphism of a free module of rank `d`.
  let e := (exteriorPower.baseChangeEquiv R M A r).symm
  have hconj : (exteriorPower.map r f).baseChange A =
      (e : _ →ₗ[A] _) ∘ₗ exteriorPower.map r (f.baseChange A) ∘ₗ (e.symm : _ →ₗ[A] _) := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      TauCeti.exteriorPower.baseChangeEquiv_symm_map]
  simp only [Algebra.linearMap_apply, map_pow, ← projectiveDet_baseChange]
  rw [hconj, projectiveDet_conj, projectiveDet_eq_det, projectiveDet_eq_det,
    det_exteriorPower_map _ hr, hfin]

/-- **Endomorphisms of `Rᵖ` factoring through a module of rank `p`**: if `M` is a finite projective
module of constant rank `p`, the determinants of the composites `Rᵖ → M → Rᵖ` generate the unit
ideal. -/
theorem span_projectiveDet_comp_eq_top [Module.Finite R M] [Module.Projective R M] {p : ℕ}
    (hM : ∀ q, rankAtStalk (R := R) M q = p) :
    Ideal.span (Set.range fun z : (M →ₗ[R] Fin p → R) × ((Fin p → R) →ₗ[R] M) ↦
      projectiveDet (z.1 ∘ₗ z.2)) = ⊤ := by
  have := exteriorPower.invertible_of_rankAtStalk_eq hM
  set I := Ideal.span (Set.range fun z : (M →ₗ[R] Fin p → R) × ((Fin p → R) →ₗ[R] M) ↦
    projectiveDet (z.1 ∘ₗ z.2))
  -- the evaluation pairing of `⋀ᵖ M` with its dual takes values in `I`
  have hpure (φ : Fin p → Dual R M) (v : Fin p → M) :
      exteriorPower.pairingDual R M p (exteriorPower.ιMulti R p φ) (exteriorPower.ιMulti R p v)
        ∈ I := by
    refine Ideal.subset_span ⟨(pi φ, Fintype.linearCombination R v), ?_⟩
    dsimp only
    rw [projectiveDet_eq_det, ← det_toMatrix', ← Matrix.det_transpose,
      exteriorPower.pairingDual_ιMulti_ιMulti]
    congr 1
    ext i j
    simp [toMatrix'_apply, Fintype.linearCombination_apply, Pi.single_apply]
  have hpair (θ : ⋀[R]^p (Dual R M)) (m : ⋀[R]^p M) :
      exteriorPower.pairingDual R M p θ m ∈ I := by
    have hθ : θ ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R p (M := Dual R M))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    have hm : m ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R p (M := M))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    exact LinearMap.BilinMap.apply_apply_mem_of_mem_span I _ _ (exteriorPower.pairingDual R M p)
      (by rintro _ ⟨φ, rfl⟩ _ ⟨v, rfl⟩; exact hpure φ v) θ m hθ hm
  -- the values of all functionals on the line `⋀ᵖ M` generate the unit ideal
  rw [← top_le_iff, ← indexIdeal_id (R := R) (L := ⋀[R]^p M)]
  refine (indexIdeal_le_iff _).2 fun f m ↦ ?_
  obtain ⟨θ, rfl⟩ := (exteriorPower.bijective_pairingDual_of_projective (M := M) p).surjective f
  exact hpair θ m

end LinearMap

namespace LinearEquiv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An automorphism `g` of a free module `M` whose `r`-th exterior power `⋀ʳM` is free of rank one,
for `0 < r`, acts on `⋀ʳM` with determinant `det g`, as a unit. -/
theorem det_exteriorPower_of_nonempty_linearEquiv [Module.Free R M] {r : ℕ}
    [Nonempty (R ≃ₗ[R] ⋀[R]^r M)] (g : M ≃ₗ[R] M) (hr : 0 < r) :
    LinearEquiv.det (g.exteriorPower r) = LinearEquiv.det g :=
  Units.ext <| by
    rw [coe_det, coe_det, exteriorPower_toLinearMap,
      LinearMap.det_exteriorPower_map_of_nonempty_linearEquiv _ hr]

end LinearEquiv
