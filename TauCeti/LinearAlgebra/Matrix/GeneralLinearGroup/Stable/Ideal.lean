/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Relative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.BlockSum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Relative algebraic `K₁` of a two-sided ideal

Let `I` be a two-sided ideal of an associative unital ring `R`. The **congruence subgroup**
`GL_∞(R, I)` is the kernel of reduction `GL_∞(R) → GL_∞(R ⧸ I)`: the invertible matrices congruent
to the identity modulo `I`. The **relative elementary subgroup** `E_∞(R, I)` is the normal closure
of the elementary matrices `e_{ij}(a) = 1 + a E_{ij}` with `a ∈ I`; taking the normal closure in
`GL_∞(R)` or in `E_∞(R)` gives the same subgroup. It lies in `E_∞(R) ∩ GL_∞(R, I)`.

The **relative Whitehead lemma** identifies `E_∞(R, I)` with the commutator subgroup
`⁅GL_∞(R, I), GL_∞(R)⁆`. If `u ≡ 1` modulo `I`, then `u ⊕ u⁻¹` is relative elementary already at
finite size (`TauCeti.fromBlocksGL_inv_mem_relativeElementarySubgroupGL`); the commutator of
`u` with `v` is then the commutator of `u ⊕ u⁻¹` with `v ⊕ 1`. Conversely
`E_∞(R, I) = ⁅E_∞(R), E_∞(R, I)⁆`, because `e_{ij}(a) = ⁅e_{ik}(a), e_{kj}(1)⁆` for a third index
`k`.

Both stable subgroups are the unions of their finite-size versions `GLₙ(R, I)` and `Eₙ(R, I)`,
`TauCeti.congruenceSubgroupGL` and `TauCeti.relativeElementarySubgroupGL`.

Consequently the **relative `K₁`**, `K₁(R, I) = GL_∞(R, I) / E_∞(R, I)`, is an abelian group, and
conjugation in `GL_∞(R)` fixes its classes: relabelling the indices does not change a class, and
the class of a block sum `u ⊞ v` is the product of the classes of `u` and `v`. It
is functorial in morphisms of pairs `(R, I) → (S, J)`, that is ring homomorphisms `f` with
`f(I) ⊆ J`, and maps to `K₁(R)`. The sequence `K₁(R, I) → K₁(R) → K₁(R ⧸ I)` is exact at `K₁(R)`:
a class killed in `K₁(R ⧸ I)` has an elementary image, which lifts to an elementary matrix over
`R`, and correcting by that lift gives a representative congruent to `1`. The map
`K₁(R, I) → K₁(R)` need not be injective, so `K₁(R, I)` is not defined as the kernel. For `I = R`
it is an isomorphism, and `K₁(R, 0)` is trivial.

## Main definitions

* `TauCeti.StableGeneralLinearGroup.congruenceSubgroup`: the congruence subgroup `GL_∞(R, I)`.
* `TauCeti.StableGeneralLinearGroup.relativeElementarySubgroup`: the relative elementary subgroup
  `E_∞(R, I)`.
* `TauCeti.idealAlgebraicK1`: the relative `K₁(R, I) = GL_∞(R, I) / E_∞(R, I)`, a commutative
  group.
* `TauCeti.idealAlgebraicK1.mk`: the class in `K₁(R, I)` of a matrix congruent to `1`.
* `TauCeti.idealAlgebraicK1.lift`: a homomorphism out of `GL_∞(R, I)` trivial on `E_∞(R, I)`
  descends to `K₁(R, I)`.
* `TauCeti.idealAlgebraicK1.toAlgebraicK1`: the forgetful map `K₁(R, I) → K₁(R)`.
* `TauCeti.idealAlgebraicK1.map`: functoriality in morphisms of pairs.

## Main results

* `TauCeti.StableGeneralLinearGroup.of_mem_congruenceSubgroup_iff`: an invertible matrix lies in
  `GL_∞(R, I)` exactly when it is entrywise congruent to the identity modulo `I`.
* `TauCeti.StableGeneralLinearGroup.of_mem_congruenceSubgroup_toTwoSided_iff`: over a commutative
  ring, it does so exactly when it lies in the kernel of `GLₙ(R) → GLₙ(R ⧸ I)`.
* `TauCeti.StableGeneralLinearGroup.congruenceSubgroup_eq_iSup`: `GL_∞(R, I)` is the union of the
  images of the finite congruence subgroups `GLₙ(R, I)`.
* `TauCeti.StableGeneralLinearGroup.ker_map`: the kernel of `GL_∞(R) → GL_∞(S)` along any ring
  homomorphism `f` is `GL_∞(R, ker f)`.
* `TauCeti.StableGeneralLinearGroup.inv_map_mul_map_mem_relativeElementarySubgroup`: ring
  homomorphisms which agree modulo `J` agree on `E_∞` modulo `E_∞(·, J)`.
* `TauCeti.StableGeneralLinearGroup.relativeElementarySubgroup_eq_map_normalClosure`: `E_∞(R, I)`
  is also the normal closure in `E_∞(R)`.
* `TauCeti.StableGeneralLinearGroup.commutator_congruenceSubgroup_top_eq_relativeElementarySubgroup`
  (the relative Whitehead lemma): `⁅GL_∞(R, I), GL_∞(R)⁆ = E_∞(R, I)`.
* `TauCeti.StableGeneralLinearGroup.relativeElementarySubgroup_eq_iSup`,
  `TauCeti.StableGeneralLinearGroup.mem_relativeElementarySubgroup_iff`: `E_∞(R, I)` is the union
  of the images of the finite relative elementary subgroups `Eₙ(R, I)`, and
  `TauCeti.StableGeneralLinearGroup.of_mem_relativeElementarySubgroup_iff`: a finite matrix lies in
  it exactly when some stabilization is relative elementary.
* `TauCeti.StableGeneralLinearGroup.commutator_elementarySubgroup_relativeElementarySubgroup`:
  `⁅E_∞(R), E_∞(R, I)⁆ = E_∞(R, I)`.
* `TauCeti.idealAlgebraicK1.mk_mul_mul_inv`, `TauCeti.idealAlgebraicK1.mk_reindexGL`,
  `TauCeti.idealAlgebraicK1.mk_blockSumGL`: conjugation and relabelling fix the classes of
  `K₁(R, I)`, and block sum is multiplication.
* `TauCeti.idealAlgebraicK1.mulExact_toAlgebraicK1_map`: exactness of
  `K₁(R, ker f) → K₁(R) → K₁(S)` at `K₁(R)` for a surjective ring homomorphism `f`, and
  `TauCeti.idealAlgebraicK1.mulExact_toAlgebraicK1_map_mk'` for the quotient map `R → R ⧸ I`.
* `TauCeti.idealAlgebraicK1.toAlgebraicK1_bijective_top`,
  `TauCeti.idealAlgebraicK1.instSubsingletonBot`: `K₁(R, R) ≅ K₁(R)` and `K₁(R, 0) = 0`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Relative Whitehead Lemma 2.1, Definition 2.2 and
  Proposition 2.3.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §4.
-/

public section

noncomputable section

open Matrix TwoSidedIdeal

open scoped commutatorElement

namespace TauCeti

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

namespace StableGeneralLinearGroup

/-! ### The congruence subgroup -/

/-- The image in `GL_∞(R)` of an invertible matrix lies in the kernel of the homomorphism induced
by a ring homomorphism `f` exactly when the matrix is entrywise congruent to the identity modulo
the kernel of `f`. -/
theorem of_mem_ker_map_iff (f : R →+* S) {n : ℕ} {u : GL (Fin n) R} :
    of R n u ∈ (map f).ker ↔
      ∀ i j, (u : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ ker f := by
  rw [MonoidHom.mem_ker, map_of, (of_injective n).eq_iff' (map_one _), ← MonoidHom.mem_ker,
    f.mem_ker_unitsMap_mapMatrix_iff]

/-- The **congruence subgroup** `GL_∞(R, I)` of a two-sided ideal `I`: the kernel of the reduction
`GL_∞(R) → GL_∞(R ⧸ I)`. -/
def congruenceSubgroup (I : TwoSidedIdeal R) : Subgroup (StableGeneralLinearGroup R) :=
  (map I.ringCon.mk').ker

variable {I J : TwoSidedIdeal R}

/-- An element of `GL_∞(R)` lies in `GL_∞(R, I)` exactly when it reduces to the identity modulo
`I`. -/
@[simp]
theorem mem_congruenceSubgroup_iff {x : StableGeneralLinearGroup R} :
    x ∈ congruenceSubgroup I ↔ map I.ringCon.mk' x = 1 :=
  MonoidHom.mem_ker

instance (I : TwoSidedIdeal R) : (congruenceSubgroup I).Normal :=
  MonoidHom.normal_ker _

/-- An invertible matrix lies in `GL_∞(R, I)` exactly when it is entrywise congruent to the
identity modulo `I`. -/
theorem of_mem_congruenceSubgroup_iff {n : ℕ} {u : GL (Fin n) R} :
    of R n u ∈ congruenceSubgroup I ↔
      ∀ i j, (u : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I := by
  rw [congruenceSubgroup, of_mem_ker_map_iff, ker_ringCon_mk']

/-- For an ideal `I` of a commutative ring `A`, an invertible matrix lies in `GL_∞(A, I)` exactly
when it lies in `GLₙ(A, I)`, the kernel of reduction modulo `I`. -/
theorem of_mem_congruenceSubgroup_toTwoSided_iff {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ}
    {g : GL (Fin n) A} : of A n g ∈ congruenceSubgroup I.toTwoSided ↔
      g ∈ (Matrix.GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker := by
  rw [of_mem_congruenceSubgroup_iff, Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff]
  simp

/-- An invertible matrix lies in `GL_∞(R, I)` exactly when it lies in the finite congruence
subgroup `GLₙ(R, I)`. -/
theorem of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL {n : ℕ} {u : GL (Fin n) R} :
    of R n u ∈ congruenceSubgroup I ↔ u ∈ congruenceSubgroupGL (Fin n) I :=
  of_mem_congruenceSubgroup_iff.trans mem_congruenceSubgroupGL_iff.symm

/-- A stabilization `u ⊕ 1` is congruent to the identity modulo `I` exactly when `u` is. -/
@[simp]
theorem _root_.TauCeti.stabilizeGL_mem_congruenceSubgroupGL_iff {m n : ℕ} (h : m ≤ n)
    {u : GL (Fin m) R} :
    stabilizeGL R h u ∈ congruenceSubgroupGL (Fin n) I ↔ u ∈ congruenceSubgroupGL (Fin m) I := by
  rw [← Function.Embedding.extendGL_castLEEmb,
    Function.Embedding.extendGL_mem_congruenceSubgroupGL_iff]

/-- An element of `GL_∞(R)` lies in `GL_∞(R, I)` exactly when it is represented by a matrix of some
finite size in `GLₙ(R, I)`. -/
theorem mem_congruenceSubgroup_iff_exists {x : StableGeneralLinearGroup R} :
    x ∈ congruenceSubgroup I ↔ ∃ n, ∃ u ∈ congruenceSubgroupGL (Fin n) I, of R n u = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, u, hu, h⟩ ↦
    h ▸ of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL.2 hu⟩
  obtain ⟨n, u, rfl⟩ := exists_of x
  exact ⟨n, u, of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL.1 hx, rfl⟩

/-- The congruence subgroup `GL_∞(R, I)` is the union of the images of the finite congruence
subgroups `GLₙ(R, I)`. -/
theorem congruenceSubgroup_eq_iSup :
    congruenceSubgroup I = ⨆ n, (congruenceSubgroupGL (Fin n) I).map (of R n) := by
  ext x
  rw [mem_congruenceSubgroup_iff_exists,
    DirectLimit.mem_iSup_map_iff (fun _ _ ↦ of_comp_stabilizeGL) fun _ _ h ↦
      Subgroup.map_le_iff_le_comap.2 fun _ ↦ (stabilizeGL_mem_congruenceSubgroupGL_iff h).2]

/-- An invertible matrix indexed by a finite type, enumerated along `e`, lies in `GL_∞(R, I)`
exactly when it is entrywise congruent to the identity modulo `I`. -/
theorem ofEquiv_mem_congruenceSubgroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (e : ι ≃ Fin k) {u : GL ι R} :
    ofEquiv R e u ∈ congruenceSubgroup I ↔
      ∀ i j, (u : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ I := by
  rw [ofEquiv_apply, of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL,
    Equiv.reindexGL_mem_congruenceSubgroupGL_iff, mem_congruenceSubgroupGL_iff]

/-- Relabelling the indices along `e : Fin m ≃ Fin n` does not change whether an invertible
matrix lies in `GL_∞(R, I)`. -/
theorem of_reindexGL_mem_congruenceSubgroup_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    {u : GL (Fin m) R} :
    of R n (e.reindexGL R u) ∈ congruenceSubgroup I ↔ of R m u ∈ congruenceSubgroup I := by
  rw [← ofEquiv_apply, ofEquiv_mem_congruenceSubgroup_iff, of_mem_congruenceSubgroup_iff]

/-- The block sum `u ⊞ v` of invertible matrices congruent to the identity modulo `I` lies in
`GL_∞(R, I)`. -/
theorem of_blockSumGL_mem_congruenceSubgroup {m n : ℕ} {u : GL (Fin m) R} {v : GL (Fin n) R}
    (hu : of R m u ∈ congruenceSubgroup I) (hv : of R n v ∈ congruenceSubgroup I) :
    of R (m + n) (blockSumGL R (u, v)) ∈ congruenceSubgroup I := by
  rw [of_blockSumGL]
  exact mul_mem hu ((of_reindexGL_mem_congruenceSubgroup_iff _).2 (by rwa [of_stabilizeGL]))

/-- The kernel of the homomorphism `GL_∞(R) → GL_∞(S)` induced by a ring homomorphism `f` is the
congruence subgroup of the kernel of `f`. -/
theorem ker_map (f : R →+* S) : (map f).ker = congruenceSubgroup (ker f) := by
  ext x
  obtain ⟨n, u, rfl⟩ := exists_of x
  rw [of_mem_ker_map_iff, of_mem_congruenceSubgroup_iff]

/-- The congruence subgroup grows with the ideal. -/
theorem congruenceSubgroup_mono (h : I ≤ J) : congruenceSubgroup I ≤ congruenceSubgroup J := by
  intro x hx
  obtain ⟨n, u, rfl⟩ := exists_of x
  rw [of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL] at hx ⊢
  exact congruenceSubgroupGL_mono h hx

/-- Only the identity is congruent to the identity modulo the zero ideal. -/
@[simp]
theorem congruenceSubgroup_bot : congruenceSubgroup (⊥ : TwoSidedIdeal R) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_of x
  rw [of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL, congruenceSubgroupGL_bot,
    Subgroup.mem_bot] at hx
  rw [hx, map_one]

/-- Every element is congruent to the identity modulo the unit ideal. -/
@[simp]
theorem congruenceSubgroup_top : congruenceSubgroup (⊤ : TwoSidedIdeal R) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_of x
  rw [of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL, congruenceSubgroupGL_top]
  exact Subgroup.mem_top u

/-- A morphism of pairs `(R, I) → (S, J)` carries `GL_∞(R, I)` into `GL_∞(S, J)`. -/
theorem map_congruenceSubgroup_le {J : TwoSidedIdeal S} (f : R →+* S) (h : I ≤ J.comap f) :
    (congruenceSubgroup I).map (map f) ≤ congruenceSubgroup J := by
  refine Subgroup.map_le_iff_le_comap.2 fun x hx ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_of x
  rw [of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL] at hx
  rw [Subgroup.mem_comap, map_of, of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL]
  exact f.map_congruenceSubgroupGL_le h ⟨u, hx, rfl⟩

/-! ### The relative elementary subgroup -/

/-- The **relative elementary subgroup** `E_∞(R, I)`: the normal closure in `GL_∞(R)` of the
elementary matrices `e_{ij}(a)` with `a ∈ I`. By
`TauCeti.StableGeneralLinearGroup.relativeElementarySubgroup_eq_map_normalClosure` it is also the
normal closure in `E_∞(R)`. -/
def relativeElementarySubgroup (I : TwoSidedIdeal R) : Subgroup (StableGeneralLinearGroup R) :=
  Subgroup.normalClosure {g | ∃ p, ∃ a ∈ I, stableTransvection p a = g}

/-- The relative elementary subgroup is the normal closure of the elementary matrices with
parameters in `I`. -/
theorem relativeElementarySubgroup_def :
    relativeElementarySubgroup I =
      Subgroup.normalClosure {g | ∃ p, ∃ a ∈ I, stableTransvection p a = g} :=
  (rfl)

instance (I : TwoSidedIdeal R) : (relativeElementarySubgroup I).Normal :=
  Subgroup.normalClosure_normal

/-- `E_∞(R, I)` is contained in a normal subgroup exactly when every elementary matrix with
parameter in `I` is. -/
theorem relativeElementarySubgroup_le_iff {H : Subgroup (StableGeneralLinearGroup R)} [H.Normal] :
    relativeElementarySubgroup I ≤ H ↔ ∀ p, ∀ a ∈ I, stableTransvection p a ∈ H := by
  rw [relativeElementarySubgroup, ← Subgroup.normalClosure_subset_iff]
  constructor
  · exact fun h p a ha ↦ h ⟨p, a, ha, rfl⟩
  · rintro h _ ⟨p, a, ha, rfl⟩
    exact h p a ha

/-- An elementary matrix `e_{ij}(a)` with `a ∈ I` lies in `E_∞(R, I)`. -/
theorem stableTransvection_mem_relativeElementarySubgroup (p : {p : ℕ × ℕ // p.1 ≠ p.2})
    {a : R} (ha : a ∈ I) : stableTransvection p a ∈ relativeElementarySubgroup I :=
  Subgroup.subset_normalClosure ⟨p, a, ha, rfl⟩

/-- An elementary matrix of finite size with parameter in `I` lies in `E_∞(R, I)`. -/
theorem of_transvectionUnit_mem_relativeElementarySubgroup {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {a : R} (ha : a ∈ I) : of R n (transvectionUnit hij a) ∈ relativeElementarySubgroup I := by
  rw [← stableTransvection_eq_of ⟨(i, j), Fin.val_injective.ne hij⟩ a i.isLt j.isLt]
  exact stableTransvection_mem_relativeElementarySubgroup _ ha

/-- The relative elementary subgroup grows with the ideal. -/
theorem relativeElementarySubgroup_mono (h : I ≤ J) :
    relativeElementarySubgroup I ≤ relativeElementarySubgroup J :=
  relativeElementarySubgroup_le_iff.2 fun p _ ha ↦
    stableTransvection_mem_relativeElementarySubgroup p (h ha)

/-- Relative elementary matrices are stably elementary. -/
theorem relativeElementarySubgroup_le_elementarySubgroup :
    relativeElementarySubgroup I ≤ elementarySubgroup R :=
  relativeElementarySubgroup_le_iff.2 fun p a _ ↦ stableTransvection_mem_elementarySubgroup p a

/-- Relative elementary matrices are congruent to the identity. -/
theorem relativeElementarySubgroup_le_congruenceSubgroup :
    relativeElementarySubgroup I ≤ congruenceSubgroup I := by
  refine relativeElementarySubgroup_le_iff.2 fun p a ha ↦ ?_
  have ha' : I.ringCon.mk' a = 0 := by rwa [← mem_ker, ker_ringCon_mk']
  rw [mem_congruenceSubgroup_iff, map_stableTransvection, ha', stableTransvection_zero]

/-- For the zero ideal, the relative elementary subgroup is trivial. -/
@[simp]
theorem relativeElementarySubgroup_bot : relativeElementarySubgroup (⊥ : TwoSidedIdeal R) = ⊥ :=
  eq_bot_iff.2 <| relativeElementarySubgroup_le_iff.2 fun p a ha ↦ by
    rw [(mem_bot (R := R)).1 ha, stableTransvection_zero]
    exact one_mem _

/-- For the unit ideal, the relative elementary subgroup is the stable elementary subgroup. -/
@[simp]
theorem relativeElementarySubgroup_top :
    relativeElementarySubgroup (⊤ : TwoSidedIdeal R) = elementarySubgroup R := by
  refine le_antisymm relativeElementarySubgroup_le_elementarySubgroup fun x hx ↦ ?_
  obtain ⟨n, u, hu, rfl⟩ := mem_elementarySubgroup_iff.1 hx
  refine (TauCeti.elementarySubgroup_le_iff
    (H := (relativeElementarySubgroup ⊤).comap (of R n))).2 (fun i j hij a ↦ ?_) hu
  exact of_transvectionUnit_mem_relativeElementarySubgroup hij (mem_top R)

/-- A morphism of pairs `(R, I) → (S, J)` carries `E_∞(R, I)` into `E_∞(S, J)`. -/
theorem map_relativeElementarySubgroup_le {J : TwoSidedIdeal S} (f : R →+* S)
    (h : I ≤ J.comap f) :
    (relativeElementarySubgroup I).map (map f) ≤ relativeElementarySubgroup J := by
  refine Subgroup.map_le_iff_le_comap.2 (relativeElementarySubgroup_le_iff.2 fun p a ha ↦ ?_)
  rw [Subgroup.mem_comap, map_stableTransvection]
  exact stableTransvection_mem_relativeElementarySubgroup p ((mem_comap f).1 (h ha))

/-- **Ring homomorphisms which agree modulo an ideal agree on `E_∞` modulo the relative elementary
subgroup.** If `φ a - ψ a ∈ J` for every `a`, then for every stably elementary `x`, the quotient
`φ(x)⁻¹ ψ(x)` lies in `E_∞(S, J)`. -/
theorem inv_map_mul_map_mem_relativeElementarySubgroup {φ ψ : R →+* S} {J : TwoSidedIdeal S}
    (h : ∀ a, φ a - ψ a ∈ J) {x : StableGeneralLinearGroup R} (hx : x ∈ elementarySubgroup R) :
    (map φ x)⁻¹ * map ψ x ∈ relativeElementarySubgroup J := by
  -- The elements `y` with `φ(y) ≡ ψ(y)` modulo `E_∞(S, J)` form the subgroup `H`, whose
  -- membership is by definition the equality of the two classes in `GL_∞(S) ⧸ E_∞(S, J)`.
  let q := QuotientGroup.mk' (relativeElementarySubgroup J)
  let H := MonoidHom.eqLocus (q.comp (map φ)) (q.comp (map ψ))
  have hH (y : StableGeneralLinearGroup R) :
      y ∈ H ↔ (map φ y)⁻¹ * map ψ y ∈ relativeElementarySubgroup J :=
    QuotientGroup.eq
  obtain ⟨n, u, hu, rfl⟩ := mem_elementarySubgroup_iff.1 hx
  refine (hH _).1 <|
    (TauCeti.elementarySubgroup_le_iff (H := H.comap (of R n))).2 (fun i j hij a ↦ ?_) hu
  -- On the stable transvection `e_{ij}(a)`, the quotient is `e_{ij}(ψ a - φ a)`.
  rw [Subgroup.mem_comap, hH, ← stableTransvection_eq_of ⟨(i, j), Fin.val_injective.ne hij⟩ a
    i.isLt j.isLt, map_stableTransvection, map_stableTransvection, stableTransvection_inv,
    ← stableTransvection_add]
  exact stableTransvection_mem_relativeElementarySubgroup _
    (by rw [neg_add_eq_sub, ← neg_sub]; exact neg_mem (h a))

/-- The normal closure defining `E_∞(R, I)` may be taken in `E_∞(R)` instead of `GL_∞(R)`: on
each finite stage, conjugation by an element of `GL_∞(R)` is conjugation by an element of
`E_∞(R)`. -/
theorem relativeElementarySubgroup_eq_map_normalClosure :
    relativeElementarySubgroup I =
      (Subgroup.normalClosure ((elementarySubgroup R).subtype ⁻¹'
        {g | ∃ p, ∃ a ∈ I, stableTransvection p a = g})).map (elementarySubgroup R).subtype := by
  -- By definition, `relativeElementarySubgroup` is the closure of the conjugates of its generators.
  refine le_antisymm ((Subgroup.closure_le _).2 fun x hx ↦ ?_)
    (Subgroup.map_le_iff_le_comap.2 (Subgroup.normalClosure_le_normal
      fun _ hx ↦ Subgroup.subset_normalClosure hx))
  obtain ⟨t, ⟨p, a, ha, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hx
  obtain ⟨g, rfl⟩ := isConj_iff.1 hc
  obtain ⟨e, he, hge⟩ := exists_mem_elementarySubgroup_forall_mul_mul_inv_eq g
    (max p.val.1 p.val.2 + 1)
  have ht : (⟨_, stableTransvection_mem_elementarySubgroup p a⟩ : elementarySubgroup R) ∈
      Subgroup.normalClosure ((elementarySubgroup R).subtype ⁻¹'
        {g | ∃ p, ∃ a ∈ I, stableTransvection p a = g}) :=
    Subgroup.subset_normalClosure ⟨p, a, ha, rfl⟩
  refine ⟨_, Subgroup.normalClosure_normal.conj_mem _ ht ⟨e, he⟩, ?_⟩
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [stableTransvection_eq_of (n := max p.val.1 p.val.2 + 1) p a (by omega) (by omega)]
  exact hge _

/-! ### The relative Whitehead lemma -/

/-- A reindexed elementary matrix with parameter in `I` lies in `E_∞(R, I)`. -/
private theorem ofEquiv_transvectionUnit_mem_relativeElementarySubgroup {m : Type*} [Fintype m]
    [DecidableEq m] {n : ℕ} (e : m ≃ Fin n) {a b : m} (hab : a ≠ b) {c : R} (hc : c ∈ I) :
    ofEquiv R e (transvectionUnit hab c) ∈ relativeElementarySubgroup I := by
  rw [ofEquiv_apply, Equiv.reindexGL_transvectionUnit]
  exact of_transvectionUnit_mem_relativeElementarySubgroup _ hc

/-- A finite relative elementary matrix, enumerated along `e`, lies in `E_∞(R, I)`. -/
theorem _root_.Equiv.ofEquiv_mem_relativeElementarySubgroup {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) {u : GL ι R}
    (hu : u ∈ relativeElementarySubgroupGL ι I) :
    ofEquiv R e u ∈ relativeElementarySubgroup I :=
  map_relativeElementarySubgroupGL_le_of_map_elementarySubgroup_le_normalizer
    (le_top.trans (relativeElementarySubgroup I).normalizer_eq_top.ge)
    (fun _ _ hij _ hx ↦ ofEquiv_transvectionUnit_mem_relativeElementarySubgroup e hij hx)
    ⟨u, hu, rfl⟩

/-- A finite relative elementary matrix lies in `E_∞(R, I)`. -/
theorem of_mem_relativeElementarySubgroup {n : ℕ} {u : GL (Fin n) R}
    (hu : u ∈ relativeElementarySubgroupGL (Fin n) I) :
    of R n u ∈ relativeElementarySubgroup I := by
  simpa using (Equiv.refl (Fin n)).ofEquiv_mem_relativeElementarySubgroup hu

/-- Stabilization maps the relative elementary subgroup into the relative elementary subgroup. -/
theorem _root_.TauCeti.map_stabilizeGL_relativeElementarySubgroupGL_le {m n : ℕ} (h : m ≤ n) :
    (relativeElementarySubgroupGL (Fin m) I).map (stabilizeGL R h) ≤
      relativeElementarySubgroupGL (Fin n) I := by
  rw [← Function.Embedding.extendGL_castLEEmb]
  exact Function.Embedding.map_extendGL_relativeElementarySubgroupGL_le _

/-- The relative elementary subgroup `E_∞(R, I)` is the union of the images of the finite relative
elementary subgroups `Eₙ(R, I)`. -/
theorem relativeElementarySubgroup_eq_iSup :
    relativeElementarySubgroup I =
      ⨆ n, (relativeElementarySubgroupGL (Fin n) I).map (of R n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ Subgroup.map_le_iff_le_comap.2 fun _ hu ↦
    of_mem_relativeElementarySubgroup hu)
  rw [relativeElementarySubgroup_eq_map_normalClosure, Subgroup.map_le_iff_le_comap,
    Subgroup.normalClosure, Subgroup.closure_le]
  intro y hy
  -- A conjugate `e e_{ij}(a) e⁻¹` with `e` elementary is represented at any size where both are.
  obtain ⟨t, ⟨p, a, ha, hp⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hy
  obtain ⟨⟨g, hg⟩, rfl⟩ := isConj_iff.1 hc
  obtain ⟨n, e, he, rfl⟩ := mem_elementarySubgroup_iff.1 hg
  let N := max n (max p.val.1 p.val.2 + 1)
  have hi : p.val.1 < N := by omega
  have hj : p.val.2 < N := by omega
  refine Subgroup.mem_iSup_of_mem N ⟨_,
    mul_transvectionUnit_mul_inv_mem_relativeElementarySubgroupGL
    (map_stabilizeGL_elementarySubgroup_le (le_max_left _ _) ⟨e, he, rfl⟩)
    (i := ⟨_, hi⟩) (j := ⟨_, hj⟩) (fun h ↦ p.property (Fin.ext_iff.1 h)) ha, ?_⟩
  rw [map_mul, map_mul, map_inv, of_stabilizeGL, ← stableTransvection_eq_of p a hi hj, hp]
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]

/-- An element of `GL_∞(R)` lies in `E_∞(R, I)` exactly when it is represented by a relative
elementary matrix of some finite size. -/
theorem mem_relativeElementarySubgroup_iff {x : StableGeneralLinearGroup R} :
    x ∈ relativeElementarySubgroup I ↔
      ∃ n, ∃ u ∈ relativeElementarySubgroupGL (Fin n) I, of R n u = x := by
  rw [relativeElementarySubgroup_eq_iSup]
  exact DirectLimit.mem_iSup_map_iff (fun _ _ ↦ of_comp_stabilizeGL) fun _ _ ↦
    map_stabilizeGL_relativeElementarySubgroupGL_le

/-- An invertible matrix lies in `E_∞(R, I)` exactly when some stabilization of it is relative
elementary. -/
theorem of_mem_relativeElementarySubgroup_iff {n : ℕ} {u : GL (Fin n) R} :
    of R n u ∈ relativeElementarySubgroup I ↔
      ∃ k, ∃ h : n ≤ k, stabilizeGL R h u ∈ relativeElementarySubgroupGL (Fin k) I := by
  rw [relativeElementarySubgroup_eq_iSup]
  exact DirectLimit.map_mem_iSup_map_iff (fun _ _ ↦ of_comp_stabilizeGL)
    (fun n _ _ h ↦ ⟨n, le_rfl, congrArg _ (of_injective n h)⟩) fun _ _ ↦
    map_stabilizeGL_relativeElementarySubgroupGL_le

/-- An upper block unipotent matrix whose block has entries in `I` is relative elementary
after reindexing and stabilization. -/
theorem ofEquiv_upperBlockGL_mem_relativeElementarySubgroup {m k : Type*} [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] {n : ℕ} (e : m ⊕ k ≃ Fin n)
    {X : Matrix m k R} (hX : ∀ i j, X i j ∈ I) :
    ofEquiv R e (upperBlockGL X) ∈ relativeElementarySubgroup I :=
  e.ofEquiv_mem_relativeElementarySubgroup (upperBlockGL_mem_relativeElementarySubgroupGL hX)

/-- A lower block unipotent matrix whose block has entries in `I` is relative elementary
after reindexing and stabilization. -/
theorem ofEquiv_lowerBlockGL_mem_relativeElementarySubgroup {m k : Type*} [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] {n : ℕ} (e : m ⊕ k ≃ Fin n)
    {X : Matrix k m R} (hX : ∀ i j, X i j ∈ I) :
    ofEquiv R e (lowerBlockGL X) ∈ relativeElementarySubgroup I :=
  e.ofEquiv_mem_relativeElementarySubgroup (lowerBlockGL_mem_relativeElementarySubgroupGL hX)

/-- **Whitehead's matrix of a congruence matrix is relative elementary.** If `u` is congruent to
the identity modulo `I`, then `u ⊕ u⁻¹` lies in `E_∞(R, I)`. -/
theorem ofEquiv_fromBlocksGL_inv_mem_relativeElementarySubgroup {n : ℕ} {u : GL (Fin n) R}
    (hu : of R n u ∈ congruenceSubgroup I) :
    ofEquiv R finSumFinEquiv (fromBlocksGL (u, u⁻¹)) ∈ relativeElementarySubgroup I :=
  finSumFinEquiv.ofEquiv_mem_relativeElementarySubgroup <|
    fromBlocksGL_inv_mem_relativeElementarySubgroupGL <|
      of_mem_congruenceSubgroup_iff_mem_congruenceSubgroupGL.1 hu

/-- **Relative Whitehead lemma.** The commutator of an element of `GL_∞(R, I)` with any element of
`GL_∞(R)` lies in `E_∞(R, I)`. -/
theorem commutatorElement_mem_relativeElementarySubgroup {g : StableGeneralLinearGroup R}
    (hg : g ∈ congruenceSubgroup I) (h : StableGeneralLinearGroup R) :
    ⁅g, h⁆ ∈ relativeElementarySubgroup I := by
  obtain ⟨n, u, v, rfl, rfl⟩ := exists_of₂ g h
  -- The image of a matrix `w` of size `n` is that of `w ⊕ 1` of size `n + n`.
  have hblock (w : GL (Fin n) R) :
      of R n w = ofEquiv R finSumFinEquiv (fromBlocksGL (w, (1 : GL (Fin n) R))) := by
    rw [ofEquiv_apply, ← stabilizeGL_eq_reindexGL_fromBlocksGL, of_stabilizeGL]
  have hc : ⁅fromBlocksGL (u, u⁻¹), fromBlocksGL (v, (1 : GL (Fin n) R))⁆ =
      fromBlocksGL (⁅u, v⁆, 1) := by
    rw [← map_commutatorElement]
    simp [commutatorElement_def]
  have hu := ofEquiv_fromBlocksGL_inv_mem_relativeElementarySubgroup hg
  rw [← map_commutatorElement, hblock, ← hc, map_commutatorElement]
  exact Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top _))

/-- **Relative commutator formula for elementary matrices.** `E_∞(R, I)` is its own commutator
with `E_∞(R)`. -/
theorem commutator_elementarySubgroup_relativeElementarySubgroup :
    ⁅elementarySubgroup R, relativeElementarySubgroup I⁆ = relativeElementarySubgroup I := by
  refine le_antisymm (Subgroup.commutator_le_right _ _) fun x hx ↦ ?_
  obtain ⟨n, u, hu, rfl⟩ := mem_relativeElementarySubgroup_iff.1 hx
  -- Stabilize to size `n + 3`, where the finite formula applies.
  have h := map_stabilizeGL_relativeElementarySubgroupGL_le (Nat.le_add_right n 3) ⟨u, hu, rfl⟩
  rw [← commutator_elementarySubgroup_relativeElementarySubgroupGL (by simp)] at h
  rw [← of_stabilizeGL (Nat.le_add_right n 3)]
  exact Subgroup.map_le_iff_le_comap.1 ((Subgroup.map_commutator _ _ _).trans_le
    (Subgroup.commutator_mono
      (Subgroup.map_le_iff_le_comap.2 fun _ ↦ of_mem_elementarySubgroup)
      (Subgroup.map_le_iff_le_comap.2 fun _ ↦ of_mem_relativeElementarySubgroup))) h

/-- **Relative Whitehead lemma.** The relative elementary subgroup `E_∞(R, I)` is the commutator
subgroup `⁅GL_∞(R, I), GL_∞(R)⁆`. Weibel III.2.1 states the weaker inclusion
`⁅GL_∞(R, I), GL_∞(R, I)⁆ ≤ E_∞(R, I)`. -/
theorem commutator_congruenceSubgroup_top_eq_relativeElementarySubgroup :
    ⁅congruenceSubgroup I, ⊤⁆ = relativeElementarySubgroup I := by
  refine le_antisymm (Subgroup.commutator_le.2 fun g hg h _ ↦
    commutatorElement_mem_relativeElementarySubgroup hg h) ?_
  rw [← commutator_elementarySubgroup_relativeElementarySubgroup, Subgroup.commutator_comm]
  exact Subgroup.commutator_mono relativeElementarySubgroup_le_congruenceSubgroup le_top

/-- The commutator subgroup of `GL_∞(R, I)` lies in `E_∞(R, I)` (Weibel III.2.1). -/
theorem commutator_congruenceSubgroup_le_relativeElementarySubgroup :
    ⁅congruenceSubgroup I, congruenceSubgroup I⁆ ≤ relativeElementarySubgroup I :=
  (Subgroup.commutator_mono le_rfl le_top).trans
    commutator_congruenceSubgroup_top_eq_relativeElementarySubgroup.le

end StableGeneralLinearGroup

/-! ### Relative `K₁` -/

open StableGeneralLinearGroup

variable (I : TwoSidedIdeal R)

/-- The **relative algebraic `K₁`** of a two-sided ideal `I`: the quotient
`K₁(R, I) = GL_∞(R, I) / E_∞(R, I)` of the congruence subgroup by the relative elementary
subgroup. It is a commutative group by the relative Whitehead lemma. -/
abbrev idealAlgebraicK1 : Type _ :=
  congruenceSubgroup I ⧸ (relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I)

namespace idealAlgebraicK1

/-- `K₁(R, I)` is commutative: the commutator subgroup of `GL_∞(R, I)` lies in `E_∞(R, I)`. -/
instance instCommGroup : CommGroup (idealAlgebraicK1 I) where
  __ := QuotientGroup.Quotient.group _
  mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2
    (Subgroup.map_le_iff_le_comap.1 ((congruenceSubgroup I).map_subtype_commutator.trans_le
      commutator_congruenceSubgroup_le_relativeElementarySubgroup))).is_comm.comm

/-- The class in `K₁(R, I)` of an element of `GL_∞(R, I)`. -/
def mk : congruenceSubgroup I →* idealAlgebraicK1 I :=
  QuotientGroup.mk' _

/-- The coercion of `GL_∞(R, I)` into the quotient `K₁(R, I)` is the quotient map `mk`. -/
@[simp]
theorem coe_eq_mk (g : congruenceSubgroup I) : (g : idealAlgebraicK1 I) = mk I g :=
  (rfl)

variable {I}

/-- Every class in `K₁(R, I)` is the class of an element of `GL_∞(R, I)`. -/
theorem mk_surjective : Function.Surjective (mk I) :=
  QuotientGroup.mk'_surjective _

/-- The class of an element of `GL_∞(R, I)` is trivial exactly when it is relative elementary. -/
@[simp]
theorem mk_eq_one_iff {g : congruenceSubgroup I} :
    mk I g = 1 ↔ (g : StableGeneralLinearGroup R) ∈ relativeElementarySubgroup I :=
  (QuotientGroup.eq_one_iff g).trans Subgroup.mem_subgroupOf

/-- Two elements of `GL_∞(R, I)` have the same class in `K₁(R, I)` exactly when they differ by a
relative elementary matrix. -/
theorem mk_eq_mk_iff {g h : congruenceSubgroup I} :
    mk I g = mk I h ↔
      (g : StableGeneralLinearGroup R)⁻¹ * h ∈ relativeElementarySubgroup I :=
  QuotientGroup.eq.trans Subgroup.mem_subgroupOf

/-- Every class in `K₁(R, I)` is the class of an invertible matrix of finite size which is
congruent to the identity modulo `I`. -/
theorem exists_mk_of (x : idealAlgebraicK1 I) :
    ∃ (n : ℕ) (u : GL (Fin n) R) (hu : of R n u ∈ congruenceSubgroup I), mk I ⟨_, hu⟩ = x := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := mk_surjective x
  obtain ⟨n, u, rfl⟩ := exists_of g
  exact ⟨n, u, hg, rfl⟩

/-- **Conjugation invariance**: conjugation in `GL_∞(R)` does not change the class in `K₁(R, I)`
of an element of `GL_∞(R, I)`. -/
theorem mk_mul_mul_inv {g : StableGeneralLinearGroup R} (hg : g ∈ congruenceSubgroup I)
    (h : StableGeneralLinearGroup R) :
    mk I ⟨h * g * h⁻¹, (inferInstance : (congruenceSubgroup I).Normal).conj_mem g hg h⟩ =
      mk I ⟨g, hg⟩ := by
  -- `(h g h⁻¹)⁻¹ g` is the inverse of the commutator of `g⁻¹ ∈ GL_∞(R, I)` and `h`.
  rw [mk_eq_mk_iff]
  simpa only [commutatorElement_def, _root_.mul_inv_rev, inv_inv, mul_assoc] using
    inv_mem (commutatorElement_mem_relativeElementarySubgroup (inv_mem hg) h)

/-- **Relabelling the indices does not change the class in `K₁(R, I)`**: for `e : Fin m ≃ Fin n`,
the reindexed matrix is conjugate to the original one by a permutation matrix. -/
theorem mk_reindexGL {m n : ℕ} (e : Fin m ≃ Fin n) {u : GL (Fin m) R}
    (hu : of R m u ∈ congruenceSubgroup I) :
    mk I ⟨of R n (e.reindexGL R u), (of_reindexGL_mem_congruenceSubgroup_iff e).2 hu⟩ =
      mk I ⟨of R m u, hu⟩ := by
  obtain rfl : m = n := by simpa using Fintype.card_congr e
  rw [← mk_mul_mul_inv hu (of R m (permutationGL e))]
  congr 2
  rw [← map_inv, ← map_mul, ← map_mul, permutationGL_mul_mul_inv]

/-- **Block sum is multiplication in `K₁(R, I)`**: the class of `u ⊞ v` is the product of the
classes of `u` and `v`. -/
@[simp]
theorem mk_blockSumGL {m n : ℕ} {u : GL (Fin m) R} {v : GL (Fin n) R}
    (hu : of R m u ∈ congruenceSubgroup I) (hv : of R n v ∈ congruenceSubgroup I) :
    mk I ⟨of R (m + n) (blockSumGL R (u, v)), of_blockSumGL_mem_congruenceSubgroup hu hv⟩ =
      mk I ⟨of R m u, hu⟩ * mk I ⟨of R n v, hv⟩ := by
  -- `u ⊞ v = (u ⊞ 1)(1 ⊞ v)`, where `1 ⊞ v` relabels the stabilization of `v`.
  simp only [← of_stabilizeGL (Nat.le_add_right n m) v]
  rw [← mk_reindexGL (finAddFlip : Fin (n + m) ≃ Fin (m + n)), ← map_mul]
  exact congrArg (mk I) (Subtype.ext (of_blockSumGL u v))

/-- Two homomorphisms out of `K₁(R, I)` agree when they agree on the classes of `GL_∞(R, I)`. -/
@[ext 1200]
theorem hom_ext {G : Type*} [Monoid G] {φ ψ : idealAlgebraicK1 I →* G}
    (h : φ.comp (mk I) = ψ.comp (mk I)) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ h

/-- A homomorphism out of `GL_∞(R, I)` which is trivial on `E_∞(R, I)` descends to `K₁(R, I)`. -/
def lift {G : Type*} [Monoid G] (φ : congruenceSubgroup I →* G)
    (hφ : ∀ g : congruenceSubgroup I,
      (g : StableGeneralLinearGroup R) ∈ relativeElementarySubgroup I → φ g = 1) :
    idealAlgebraicK1 I →* G :=
  QuotientGroup.lift _ φ fun g hg ↦ MonoidHom.mem_ker.2 (hφ g (Subgroup.mem_subgroupOf.1 hg))

/-- The descended homomorphism sends the class of `g` to `φ g`. -/
@[simp]
theorem lift_mk {G : Type*} [Monoid G] (φ : congruenceSubgroup I →* G)
    (hφ : ∀ g : congruenceSubgroup I,
      (g : StableGeneralLinearGroup R) ∈ relativeElementarySubgroup I → φ g = 1)
    (g : congruenceSubgroup I) : lift φ hφ (mk I g) = φ g :=
  (rfl)

variable (I) in
/-- The forgetful homomorphism `K₁(R, I) → K₁(R)`, induced by the inclusion
`GL_∞(R, I) ⊆ GL_∞(R)`. -/
def toAlgebraicK1 : idealAlgebraicK1 I →* AlgebraicK1 R :=
  lift (Group.Abelianization.of.comp (congruenceSubgroup I).subtype) fun _ hg ↦
    AlgebraicK1.of_eq_one_iff.2 (relativeElementarySubgroup_le_elementarySubgroup hg)

/-- The forgetful map sends the class of `g ∈ GL_∞(R, I)` to the class of `g` in `K₁(R)`. -/
@[simp]
theorem toAlgebraicK1_mk (g : congruenceSubgroup I) :
    toAlgebraicK1 I (mk I g) = Group.Abelianization.of (g : StableGeneralLinearGroup R) :=
  (rfl)

/-- The forgetful map sends the class of an invertible matrix congruent to the identity modulo `I`
to the class of that matrix in `K₁(R)`. It is not `@[simp]`, because `toAlgebraicK1_mk` already
rewrites its left-hand side. -/
theorem toAlgebraicK1_mk_of {n : ℕ} {u : GL (Fin n) R} (hu : of R n u ∈ congruenceSubgroup I) :
    toAlgebraicK1 I (mk I ⟨of R n u, hu⟩) = AlgebraicK1.mk R n u :=
  (toAlgebraicK1_mk _).trans (AlgebraicK1.mk_apply n u).symm

/-- The class of `g ∈ GL_∞(R, I)` dies in `K₁(R)` exactly when `g` is stably elementary. -/
theorem toAlgebraicK1_mk_eq_one_iff {g : congruenceSubgroup I} :
    toAlgebraicK1 I (mk I g) = 1 ↔
      (g : StableGeneralLinearGroup R) ∈ StableGeneralLinearGroup.elementarySubgroup R := by
  rw [toAlgebraicK1_mk, AlgebraicK1.of_eq_one_iff]

/-- **Exactness of `K₁(R, I) → K₁(R) → K₁(S)` at `K₁(R)`** for a surjective ring homomorphism
`f` with kernel `I`: a class of `K₁(R)` dies in `K₁(S)` exactly when it comes from `K₁(R, I)`. -/
theorem mulExact_toAlgebraicK1_map {f : R →+* S} (hf : Function.Surjective f) :
    Function.MulExact (toAlgebraicK1 (ker f)) (AlgebraicK1.map f) := by
  intro y
  constructor
  · -- The image of `x` is elementary; correct `x` by an elementary lift of that image.
    intro hy
    obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of _ y
    rw [AlgebraicK1.map_of, AlgebraicK1.of_eq_one_iff,
      ← map_elementarySubgroup_eq_of_surjective f hf] at hy
    obtain ⟨e, he, hex⟩ := hy
    have hxe : x * e⁻¹ ∈ congruenceSubgroup (ker f) := by
      rw [← ker_map, MonoidHom.mem_ker, map_mul, map_inv, hex, mul_inv_cancel]
    have he1 : Group.Abelianization.of e = 1 := AlgebraicK1.of_eq_one_iff.2 he
    exact ⟨mk _ ⟨_, hxe⟩, by simp [he1]⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨g, hg⟩, rfl⟩ := mk_surjective z
    rw [← ker_map, MonoidHom.mem_ker] at hg
    simp [hg]

/-- **Exactness of `K₁(R, I) → K₁(R) → K₁(R ⧸ I)` at `K₁(R)`.** -/
theorem mulExact_toAlgebraicK1_map_mk' :
    Function.MulExact (toAlgebraicK1 I) (AlgebraicK1.map I.ringCon.mk') := by
  have h := mulExact_toAlgebraicK1_map I.ringCon.mk'_surjective
  rwa [ker_ringCon_mk'] at h

/-- `K₁(R, 0)` is trivial. -/
instance instSubsingletonBot : Subsingleton (idealAlgebraicK1 (⊥ : TwoSidedIdeal R)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, rfl⟩ := mk_surjective x
  obtain ⟨⟨h, hh⟩, rfl⟩ := mk_surjective y
  rw [congruenceSubgroup_bot, Subgroup.mem_bot] at hg hh
  subst hg hh
  rfl

/-- For the unit ideal, the forgetful map `K₁(R, R) → K₁(R)` is an isomorphism. -/
theorem toAlgebraicK1_bijective_top :
    Function.Bijective (toAlgebraicK1 (⊤ : TwoSidedIdeal R)) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := mk_surjective x
    rw [toAlgebraicK1_mk_eq_one_iff, ← relativeElementarySubgroup_top] at hx
    exact mk_eq_one_iff.2 hx
  · obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of _ y
    exact ⟨mk _ ⟨x, by simp⟩, toAlgebraicK1_mk _⟩

/-! ### Functoriality -/

variable {J : TwoSidedIdeal S} {K : TwoSidedIdeal T}

/-- The homomorphism `K₁(R, I) → K₁(S, J)` induced by a morphism of pairs, a ring homomorphism
`f` with `f(I) ⊆ J`. -/
def map (f : R →+* S) (h : I ≤ J.comap f) : idealAlgebraicK1 I →* idealAlgebraicK1 J :=
  QuotientGroup.map _ _
    (((StableGeneralLinearGroup.map f).comp (congruenceSubgroup I).subtype).codRestrict _
      fun g ↦ map_congruenceSubgroup_le f h ⟨g, g.property, rfl⟩)
    fun g hg ↦ map_relativeElementarySubgroup_le f h ⟨g, Subgroup.mem_subgroupOf.1 hg, rfl⟩

/-- The induced map sends the class of `g` to the class of its image in `GL_∞(S, J)`. -/
@[simp]
theorem map_mk (f : R →+* S) (h : I ≤ J.comap f) (g : congruenceSubgroup I) :
    map f h (mk I g) = mk J ⟨StableGeneralLinearGroup.map f g,
      map_congruenceSubgroup_le f h ⟨g, g.property, rfl⟩⟩ :=
  (rfl)

/-- The identity ring homomorphism induces the identity of `K₁(R, I)`. -/
@[simp]
theorem map_id : map (RingHom.id R) (fun _ hx ↦ (mem_comap _).2 hx) =
    MonoidHom.id (idealAlgebraicK1 I) := by
  refine hom_ext (MonoidHom.ext fun g ↦ ?_)
  simp

/-- The induced maps on relative `K₁` compose according to the ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    map (g.comp f) (fun _ hx ↦ (mem_comap _).2 ((mem_comap g).1 (hg ((mem_comap f).1 (hf hx))))) =
      (map g hg).comp (map f hf) := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_)
  simp

/-- The forgetful map to `K₁` is natural in morphisms of pairs. -/
@[simp]
theorem toAlgebraicK1_map (f : R →+* S) (h : I ≤ J.comap f) (x : idealAlgebraicK1 I) :
    toAlgebraicK1 J (map f h x) = AlgebraicK1.map f (toAlgebraicK1 I x) := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  simp

end idealAlgebraicK1

end TauCeti
