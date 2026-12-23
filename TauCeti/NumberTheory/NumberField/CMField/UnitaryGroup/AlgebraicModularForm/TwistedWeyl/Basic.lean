/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.AlternantAeval
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarTwist
public import TauCeti.NumberTheory.NumberField.CMType.WeightJumps
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.Intertwining.Transport
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.RingTheory.Polynomial.RootEnumeration

/-!
# Twisted Weyl representations and their characters

Let `E` be a CM field with a CM type `Φ`, `a` odd and `κ` a weight: a dominant weight `κ_v` of
`GL_a` at each infinite place `v`. Let `p` be a predicate on the infinite places. The **extended
embedding** sends `z ∈ GL_a(E)` to the family whose component at `v` is `Φ_v(z)` if `p v`, and the
inverse transpose of the conjugate `conj Φ_v(z)` otherwise; on the unitary group both are
`Φ_v(z)`. The **twisted Weyl representation** `ξ` is the representation of weight `κ` (the
products of Schur matrices `TauCeti.DualWeylModule.prodSchurRep` of the polynomial parts of the
`κ_v`, twisted by powers of the determinants) along the extended embedding, times the `-m`-th power
of the norm of the determinant.

For `y` with separable characteristic polynomial and `m` at least the absolute values of the
exponents, Weyl's character formula computes `tr ξ(y⁻¹)` as a product over the embeddings
`σ : E → ℂ` of integer polynomials `q_σ` in the coefficients of `σ(char y)`: above each place `v`
one of `q_{Φ_v}`, `q_{conj Φ_v}` is `(-c_0) ^ m` and the other is the Schur polynomial whose
exponents are `m` plus the jumps of `κ` at that embedding (`TauCeti.CMType.weightJumps`).

## Main definitions

* `TauCeti.CMType.extendedEmbedding Φ p`: the extended embedding `GL_a(E) → ∏_v GL_a(ℂ)`.
* `TauCeti.CMType.normDetInvPow E a m`: the character `z ↦ (∏_σ σ(det z))⁻¹ ^ m` of `GL_a(E)`.
* `TauCeti.CMType.twistedWeylHom`, `TauCeti.CMType.twistedWeylMatrix`,
  `TauCeti.CMType.twistedWeylRep`: the twisted Weyl representation, as the scalar twist
  (`MonoidHom.scalarTwist`) by `normDetInvPow` of the representation of weight `κ` along the
  extended embedding, as matrices and on `TauCeti.DualWeylModule.WeylCoord`.
* `TauCeti.CMType.weightExponent Φ κ σ`: the jumps of `κ` at `σ`, as a vector.
* `TauCeti.CMType.coeffPoly Φ κ p m σ`: the polynomial `q_σ`.

## Main results

* `TauCeti.CMType.prod_ringHom_eq_prod_infinitePlace`: a product over the embeddings is a product
  over the infinite places of the factors at `Φ_v` and `conj Φ_v`.
* `TauCeti.CMType.trace_twistedWeylRep_inv`: the character formula above.
* `TauCeti.CMType.exists_weightExponent_eq`: every jump is an entry of `weightExponent`.

## Provenance

Adapted from `New.Variety.mul_trace_weylRep_eq_prod_rootCoeffEval`,
`New.Variety.extendedEmbedding`, `New.Variety.twistedWeylMatrix`, `New.Variety.twistedWeylRep`,
`New.Variety.trace_twistedWeylRep_inv`, `New.Variety.weylFormulaExponents`,
`New.Variety.weylEigenExponents`, `New.Variety.coeffSystemPoly`,
`New.Variety.trace_twistedWeylRep_inv_eq_prod_rootCoeffEval` and
`New.Variety.exists_jump_add_eq_shifted_exponent` in `src/Lib/Shimura/Transfer/WeightOccurs.lean`,
and from `New.prod_embeddings_eq_prod_pairs`, of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. Here the
weight is a `TauCeti.EmbeddingWeight`, the representation of weight `κ` is
`TauCeti.DualWeylModule.prodSchurRep` of the polynomial parts and determinant shifts of the `κ_v`,
Weyl's formula is `TauCeti.DualWeylModule.trace_schurRep_mul_det_of_isRoot_charpoly`, and the
exponents of the Schur polynomials are indexed directly by the jumps
(`TauCeti.CMType.weightJumps`).
-/

public section

open Matrix Polynomial NumberField Finset

namespace TauCeti.CMType

variable {E : Type*} [Field E] (Φ : CMType E) {a : ℕ}

/-! ### The twisted Weyl representation -/

/-- The **extended embedding** `GL_a(E) → ∏_v GL_a(ℂ)`: the component at `v` is `Φ_v(z)` if `p v`,
and the inverse transpose of the conjugate `conj Φ_v(z)` otherwise. On unitary `z` both are
`Φ_v(z)`. -/
@[expose]
noncomputable def extendedEmbedding (p : InfinitePlace E → Prop) [DecidablePred p] :
    GL (Fin a) E →* InfinitePlace E → GL (Fin a) ℂ :=
  MonoidHom.pi fun v ↦ if p v then GeneralLinearGroup.map (Φ.embedding v) else
    GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
      (GeneralLinearGroup.map (star (Φ.embedding v)))

/-- The components of the extended embedding. -/
theorem extendedEmbedding_apply (p : InfinitePlace E → Prop) [DecidablePred p]
    (z : GL (Fin a) E) (v : InfinitePlace E) :
    Φ.extendedEmbedding p z v = if p v then GeneralLinearGroup.map (Φ.embedding v) z else
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map (star (Φ.embedding v)) z) := by
  rw [extendedEmbedding, MonoidHom.pi_apply]
  split_ifs <;> rfl

variable (κ : EmbeddingWeight (InfinitePlace E) a)

/-! ### The jumps as exponents -/

open scoped Classical in
/-- The **jumps of `κ` at `σ`** as a vector: `j - λ_j` if `σ ∈ Φ`, and `λ_{a-1-j} + j` otherwise,
with `λ = κ_v` the dominant weight at the place `v` of `σ`. Its entries are the jumps
`TauCeti.CMType.weightJumps Φ κ σ` (`TauCeti.CMType.exists_weightExponent_eq`). -/
@[expose]
noncomputable def weightExponent (σ : E →+* ℂ) (j : Fin a) : ℤ :=
  if σ ∈ Φ then (j : ℤ) - (κ (InfinitePlace.mk σ)).val j
  else (κ (InfinitePlace.mk σ)).val j.rev + j

/-- Every jump of `κ` at `σ` is an entry of `weightExponent Φ κ σ`. -/
theorem exists_weightExponent_eq {σ : E →+* ℂ} {z : ℤ} (hz : z ∈ Φ.weightJumps κ σ) :
    ∃ j, Φ.weightExponent κ σ j = z := by
  by_cases hσ : σ ∈ Φ
  · obtain ⟨j, hj⟩ := (Φ.mem_weightJumps_of_mem κ hσ).1 hz
    exact ⟨j, by rw [weightExponent, ite_eq_left hσ, hj]⟩
  · rw [Φ.weightJumps_of_notMem κ hσ, DominantWeight.mem_hodgeMultiset] at hz
    obtain ⟨i, hi⟩ := hz
    refine ⟨i.rev, ?_⟩
    rw [weightExponent, ite_eq_right hσ, Fin.rev_rev, ← hi, DominantWeight.hodgeShift_apply,
      Fin.val_rev]
    have := i.isLt
    omega

open scoped Classical in
/-- The polynomial `q_σ` in the coefficients `c_0, …, c_{a-1}` of a monic polynomial of degree
`a`: the Schur polynomial with exponents `m + weightExponent Φ κ σ` if `σ` is the embedding above
`v = InfinitePlace.mk σ` that `extendedEmbedding Φ p` reads directly (`σ = Φ_v` with `p v`, or
`σ = conj Φ_v` without), and `(-c_0) ^ m` otherwise. -/
@[expose]
noncomputable def coeffPoly [NeZero a] (p : InfinitePlace E → Prop) (m : ℕ) (σ : E →+* ℂ) :
    MvPolynomial (Fin a) ℤ :=
  if (σ ∈ Φ ↔ p (InfinitePlace.mk σ)) then
    monicAlternantQuotient ℤ fun j ↦ (m + Φ.weightExponent κ σ j).toNat
  else (-MvPolynomial.X 0) ^ m

/-- For `m` at least the absolute values of the exponents, `m + weightExponent` is natural. -/
theorem natCast_toNat_add_weightExponent {m : ℕ} {σ : E →+* ℂ} {j : Fin a}
    (hm : |Φ.weightExponent κ σ j| ≤ m) :
    (((m + Φ.weightExponent κ σ j).toNat : ℕ) : ℤ) = m + Φ.weightExponent κ σ j :=
  Int.toNat_of_nonneg (by have := neg_abs_le (Φ.weightExponent κ σ j); omega)

variable [NumberField E]

/-! ### Products over the embeddings -/

/-- A product over the complex embeddings of `E` is the product over the infinite places `v` of the
factors at `Φ_v` and at its conjugate. -/
theorem prod_ringHom_eq_prod_infinitePlace {M : Type*} [CommMonoid M] (f : (E →+* ℂ) → M) :
    ∏ σ, f σ = ∏ v : InfinitePlace E, f (Φ.embedding v) * f (star (Φ.embedding v)) := by
  classical
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter_mul_prod_filter_not univ (· ∈ Φ)]
  congr 1
  · refine Finset.prod_nbij' InfinitePlace.mk Φ.embedding (by simp) (by simp [Φ.embedding_mem])
      (fun σ hσ ↦ Φ.embedding_mk (Finset.mem_filter.1 hσ).2) (fun v _ ↦ Φ.mk_embedding v)
      (fun σ hσ ↦ by rw [Φ.embedding_mk (Finset.mem_filter.1 hσ).2])
  · have h (σ : E →+* ℂ) (hσ : σ ∉ Φ) : star (Φ.embedding (InfinitePlace.mk σ)) = σ := by
      rw [← InfinitePlace.mk_conjugate_eq σ, Φ.embedding_mk ((Φ.star_mem_iff σ).2 hσ), star_star]
    refine Finset.prod_nbij' InfinitePlace.mk (fun v ↦ star (Φ.embedding v)) (by simp)
      (by simp [Φ.star_mem_iff, Φ.embedding_mem])
      (fun σ hσ ↦ h σ (Finset.mem_filter.1 hσ).2)
      (fun v _ ↦ by rw [InfinitePlace.mk_conjugate_eq, Φ.mk_embedding])
      (fun σ hσ ↦ by rw [h σ (Finset.mem_filter.1 hσ).2])

/-- The number of infinite places is the size of the CM type. -/
theorem card_infinitePlace : Fintype.card (InfinitePlace E) = Nat.card Φ := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr Φ.equivInfinitePlace]

/-! ### Roots of the characteristic polynomial -/

omit [NumberField E] in
/-- For `y` with separable characteristic polynomial and an embedding `σ`, the image of the
characteristic polynomial is `∏ (X - r t)` for distinct nonzero `r t` with product `σ (det y)`. -/
private theorem exists_roots {y : GL (Fin a) E}
    (hy : (y : Matrix (Fin a) (Fin a) E).charpoly.Separable) (σ : E →+* ℂ) :
    ∃ r : Fin a → ℂ, (y : Matrix (Fin a) (Fin a) E).charpoly.map σ = ∏ t, (X - C (r t)) ∧
      Function.Injective r ∧ (∀ t, r t ≠ 0) ∧ σ (y : Matrix (Fin a) (Fin a) E).det = ∏ t, r t := by
  obtain ⟨r, hr⟩ := exists_isEigenvalueEnumeration ((y : Matrix (Fin a) (Fin a) E).map σ)
  have hprod := isEigenvalueEnumeration_iff_charpoly_eq_prod.1 hr
  rw [charpoly_map] at hprod
  have hinj : Function.Injective r :=
    ((isEigenvalueEnumeration_iff_isRootEnumeration.1 hr).injective_iff_separable
      (by rw [charpoly_natDegree_eq_dim]) (charpoly_monic _).ne_zero).2
      (by rw [charpoly_map]; exact hy.map)
  have hdet : σ (y : Matrix (Fin a) (Fin a) E).det = ∏ t, r t := by
    rw [hr.prod_eq_det, RingHom.map_det, RingHom.mapMatrix_apply]
  have hdet₀ : σ (y : Matrix (Fin a) (Fin a) E).det ≠ 0 :=
    (map_ne_zero σ).2 ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
  exact ⟨r, hprod, hinj, fun t ↦ Finset.prod_ne_zero_iff.1 (hdet ▸ hdet₀) t (mem_univ t), hdet⟩

omit [NumberField E] in
/-- If `p v`, the component at `v` of the extended embedding of `y⁻¹` is `Φ_v(y⁻¹)`, whose
characteristic polynomial has the inverses of the roots of `Φ_v(char y)` as roots. -/
private theorem isRoot_charpoly_extendedEmbedding_inv_of_pos (p : InfinitePlace E → Prop)
    [DecidablePred p] {y : GL (Fin a) E} {v : InfinitePlace E} (hv : p v) {r : Fin a → ℂ}
    (hr : (y : Matrix (Fin a) (Fin a) E).charpoly.map (Φ.embedding v) = ∏ t, (X - C (r t)))
    (hne : ∀ t, r t ≠ 0) (i : Fin a) :
    ((Φ.extendedEmbedding p y⁻¹ v : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).charpoly.IsRoot
      (((Units.mk0 (r i) (hne i))⁻¹ : ℂˣ) : ℂ) := by
  rw [Φ.extendedEmbedding_apply, ite_eq_left hv, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    GeneralLinearGroup.map_inv, ← spectrum.inv_mem_iff (r := Units.mk0 (r i) (hne i))
      (a := GeneralLinearGroup.map (Φ.embedding v) y),
    Matrix.mem_spectrum_iff_isRoot_charpoly]
  simp only [Units.val_mk0]
  rw [show ((GeneralLinearGroup.map (Φ.embedding v) y : GL (Fin a) ℂ) :
      Matrix (Fin a) (Fin a) ℂ) = (y : Matrix (Fin a) (Fin a) E).map (Φ.embedding v) from rfl]
  exact IsRoot.def.2 ((isEigenvalueEnumeration_iff_charpoly_eq_prod.2
    (by rw [charpoly_map, hr])).eval_charpoly i)

omit [NumberField E] in
/-- If not `p v`, the component at `v` of the extended embedding of `y⁻¹` is the transpose of
`conj Φ_v(y)`, whose characteristic polynomial has the roots of `(conj Φ_v)(char y)`. -/
private theorem isRoot_charpoly_extendedEmbedding_inv_of_neg (p : InfinitePlace E → Prop)
    [DecidablePred p] {y : GL (Fin a) E} {v : InfinitePlace E} (hv : ¬ p v) {r : Fin a → ℂ}
    (hr : (y : Matrix (Fin a) (Fin a) E).charpoly.map (star (Φ.embedding v)) =
      ∏ t, (X - C (r t)))
    (hne : ∀ t, r t ≠ 0) (i : Fin a) :
    ((Φ.extendedEmbedding p y⁻¹ v : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).charpoly.IsRoot
      ((Units.mk0 (r i) (hne i) : ℂˣ) : ℂ) := by
  set σ := star (Φ.embedding v)
  rw [Φ.extendedEmbedding_apply, ite_eq_right hv, GeneralLinearGroup.coe_inverseTranspose,
    charpoly_transpose, ← GeneralLinearGroup.map_inv, inv_inv,
    show ((GeneralLinearGroup.map σ y : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ) =
      (y : Matrix (Fin a) (Fin a) E).map σ from rfl]
  exact IsRoot.def.2 ((isEigenvalueEnumeration_iff_charpoly_eq_prod.2
    (by rw [charpoly_map, hr])).eval_charpoly i)

/-! ### The representation -/

variable [DecidableEq (InfinitePlace E)] [∀ v, DecidableEq (BoundedSSYT a (κ v).detShiftShape)]

variable (E) in
/-- The character `z ↦ (∏_σ σ(det z))⁻¹ ^ m` of `GL_a(E)`: the `-m`-th power of the norm of the
determinant, with the product over the complex embeddings `σ` of `E`. -/
@[expose]
noncomputable def normDetInvPow (a m : ℕ) : GL (Fin a) E →* ℂˣ :=
  (∏ σ : E →+* ℂ, (Units.map σ.toMonoidHom).comp GeneralLinearGroup.det)⁻¹ ^ m

/-- The **twisted Weyl representation** as a homomorphism to the general linear group: the
representation of weight `κ` (`TauCeti.DualWeylModule.prodSchurRep` of the polynomial parts and
determinant shifts of the `κ_v`) along the extended embedding, twisted by the scalar character
`normDetInvPow E a m`. -/
@[expose]
noncomputable def twistedWeylHom (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ) :
    GL (Fin a) E →* GL (∀ v : InfinitePlace E, BoundedSSYT a (κ v).detShiftShape) ℂ :=
  (normDetInvPow E a m).scalarTwist
    ((DualWeylModule.prodSchurRep (N := fun _ ↦ a) (fun v ↦ (κ v).detShiftShape)
      (fun v ↦ (κ v).detShift)).comp (Φ.extendedEmbedding p))

/-- The matrices of the twisted Weyl representation `twistedWeylHom`. -/
@[expose]
noncomputable def twistedWeylMatrix (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ) :
    GL (Fin a) E →* Matrix (∀ v : InfinitePlace E, BoundedSSYT a (κ v).detShiftShape)
      (∀ v : InfinitePlace E, BoundedSSYT a (κ v).detShiftShape) ℂ :=
  (Units.coeHom _).comp (Φ.twistedWeylHom κ p m)

/-- The matrix of the twisted Weyl representation at `z`: the representation of weight `κ` at the
extended embedding of `z`, times the `m`-th power of `∏_σ σ(det z⁻¹)`. -/
theorem twistedWeylMatrix_apply (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ)
    (z : GL (Fin a) E) :
    Φ.twistedWeylMatrix κ p m z =
      (∏ σ : E →+* ℂ, σ ((z⁻¹ : GL (Fin a) E) : Matrix (Fin a) (Fin a) E).det) ^ m •
        (DualWeylModule.prodSchurRep (N := fun _ ↦ a) (fun v ↦ (κ v).detShiftShape)
          (fun v ↦ (κ v).detShift) (Φ.extendedEmbedding p z) : Matrix _ _ ℂ) := by
  rw [twistedWeylMatrix, MonoidHom.comp_apply, Units.coeHom_apply, twistedWeylHom,
    MonoidHom.coe_scalarTwist_apply, MonoidHom.comp_apply]
  congr 1
  simp [normDetInvPow]

/-- The **twisted Weyl representation** of `GL_a(E)` on the coordinate space
`TauCeti.DualWeylModule.WeylCoord` of the weight `κ`, given by `twistedWeylMatrix`. -/
@[expose]
noncomputable def twistedWeylRep (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ) :
    Representation ℂ (GL (Fin a) E)
      (DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ a) fun v ↦ (κ v).detShiftShape) :=
  (Representation.ofGL (Φ.twistedWeylHom κ p m)).transport
    (DualWeylModule.WeylCoord.toCoords _ _).symm

/-- `z` acts in `twistedWeylRep` on coordinates by the matrix `twistedWeylMatrix z`. -/
@[simp]
theorem coords_twistedWeylRep (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ)
    (z : GL (Fin a) E)
    (x : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ a) fun v ↦ (κ v).detShiftShape) :
    (Φ.twistedWeylRep κ p m z x).coords = Φ.twistedWeylMatrix κ p m z *ᵥ x.coords := by
  simp [twistedWeylRep, twistedWeylMatrix, Representation.transport_apply]

/-- The trace of `twistedWeylRep z` is the trace of the matrix `twistedWeylMatrix z`. -/
theorem trace_twistedWeylRep (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ)
    (z : GL (Fin a) E) :
    LinearMap.trace ℂ _ (Φ.twistedWeylRep κ p m z) =
      Matrix.trace (Φ.twistedWeylMatrix κ p m z) := by
  set e := (DualWeylModule.WeylCoord.toCoords (fun _ : InfinitePlace E ↦ a)
    fun v ↦ (κ v).detShiftShape).symm
  have h : Φ.twistedWeylRep κ p m z =
      e.conj (Representation.ofGL (Φ.twistedWeylHom κ p m) z) :=
    LinearMap.ext fun x ↦ by simp [twistedWeylRep, Representation.transport_apply, e,
      LinearEquiv.conj_apply]
  rw [h, LinearMap.trace_conj', Representation.ofGL_apply, Matrix.toLin'_apply',
    Matrix.trace_mulVecLin_eq, twistedWeylMatrix, MonoidHom.comp_apply, Units.coeHom_apply]

/-! ### The character -/

/-- **The character of the twisted Weyl representation.** Let `a` be odd, `y ∈ GL_a(E)` with
separable characteristic polynomial, and `m` at least the absolute values of the jumps of `κ`.
The trace of `twistedWeylRep Φ κ p m` at `y⁻¹` is the product over the embeddings `σ` of the values
of `coeffPoly Φ κ p m σ` at the coefficients of `σ(char y)`. -/
theorem trace_twistedWeylRep_inv [NeZero a] (ha : Odd a) (p : InfinitePlace E → Prop)
    [DecidablePred p] {m : ℕ} (hm : ∀ σ j, |Φ.weightExponent κ σ j| ≤ m) {y : GL (Fin a) E}
    (hy : (y : Matrix (Fin a) (Fin a) E).charpoly.Separable) :
    LinearMap.trace ℂ _ (Φ.twistedWeylRep κ p m y⁻¹) = ∏ σ : E →+* ℂ, MvPolynomial.aeval
      (fun i : Fin a ↦ ((y : Matrix (Fin a) (Fin a) E).charpoly.map σ).coeff i)
      (Φ.coeffPoly κ p m σ) := by
  classical
  choose r hr hinj hne hdet using fun σ ↦ exists_roots hy σ
  rw [trace_twistedWeylRep]
  simp only [twistedWeylMatrix_apply, inv_inv, trace_smul, smul_eq_mul,
    DualWeylModule.trace_prodSchurRep_eq_prodSchurChar, DualWeylModule.prodSchurChar_def]
  rw [Φ.prod_ringHom_eq_prod_infinitePlace (fun σ ↦ σ (y : Matrix (Fin a) (Fin a) E).det),
    Φ.prod_ringHom_eq_prod_infinitePlace, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [hdet, hdet]
  have hmem : Φ.embedding v ∈ Φ := Φ.embedding_mem v
  have hstar : star (Φ.embedding v) ∉ Φ := by simp [Φ.star_mem_iff, hmem]
  have hmk : InfinitePlace.mk (Φ.embedding v) = v := Φ.mk_embedding v
  have hmk' : InfinitePlace.mk (star (Φ.embedding v)) = v := by
    rw [InfinitePlace.mk_conjugate_eq, hmk]
  have hρ := (κ v).natCast_rowLen_detShiftShape_add_detShift
  by_cases hv : p v
  · -- At `v` the component is `Φ_v(y⁻¹)`: its eigenvalues are the inverses of the `r (Φ_v)`.
    set σ := Φ.embedding v
    have hroot := Φ.isRoot_charpoly_extendedEmbedding_inv_of_pos p hv (hr σ) (hne σ)
    have hχ := DualWeylModule.trace_schurRep_mul_det_of_isRoot_charpoly (κ v).detShiftShape
      (κ v).colLen_zero_detShiftShape_le (κ v).detShift hroot
    rw [coeffPoly, ite_eq_left (by simp [σ, hmem, hmk, hv]), coeffPoly,
      ite_eq_right (by simp [σ, hstar, hmk', hv])]
    refine prod_mul_prod_pow_mul_eq_of_inv ha ((charpoly_monic _).map σ)
      (by rw [(charpoly_monic _).natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin])
      (hr σ) (hr (star σ)) (hne σ) (hinj σ)
      (x := fun i ↦ (Units.mk0 (r σ i) (hne σ i))⁻¹)
      (fun i ↦ by rw [Units.val_inv_eq_inv_val, Units.val_mk0]) (fun b ↦ ?_) hχ
    rw [natCast_toNat_add_weightExponent _ _ (hm _ _), weightExponent, ite_eq_left hmem, hmk,
      ← hρ b]
    ring
  · -- At `v` the component is the transpose of `conj Φ_v(y)`, with eigenvalues the `r (conj Φ_v)`.
    set σ := star (Φ.embedding v)
    have hroot := Φ.isRoot_charpoly_extendedEmbedding_inv_of_neg p hv (hr σ) (hne σ)
    have hχ := DualWeylModule.trace_schurRep_mul_det_of_isRoot_charpoly (κ v).detShiftShape
      (κ v).colLen_zero_detShiftShape_le (κ v).detShift hroot
    rw [coeffPoly, ite_eq_right (by simp [hmem, hmk, hv]), coeffPoly,
      ite_eq_left (by simp [σ, hstar, hmk', hv])]
    refine prod_mul_prod_pow_mul_eq ha ((charpoly_monic _).map σ)
      (by rw [(charpoly_monic _).natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin])
      (hr _) (hr σ) (hne σ) (hinj σ) (x := fun i ↦ Units.mk0 (r σ i) (hne σ i))
      (fun i ↦ Units.val_mk0 _) (fun j ↦ ?_) hχ
    rw [natCast_toNat_add_weightExponent _ _ (hm _ _), weightExponent, ite_eq_right hstar, hmk',
      ← hρ]
    ring

end TauCeti.CMType
