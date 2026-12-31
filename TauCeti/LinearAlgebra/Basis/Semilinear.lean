/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.Pi
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Transporting coordinates along a ring homomorphism

Let `σ : R →+* S` be a ring homomorphism, `b` a basis of an `R`-module `M` and `b'` a basis of an
`S`-module `M'`, indexed by the same type. Applying `σ` to the coordinates in `b` and reading the
result in `b'` gives the `σ`-semilinear map

`Module.Basis.semilinearMap σ b b' : ∑ₖ aₖ bₖ ↦ ∑ₖ σ(aₖ) b'ₖ`.

This is the comparison map between a based module and its scalar extension along `σ`, presented by
a basis of the extension rather than by a tensor product. It applies `σ` to the matrices of linear
maps and to determinants: a linear map `g` is intertwined with a linear map `f` exactly when its
matrix in the bases `b'` is the image under `σ` of the matrix of `f` in the bases `b`, and the
determinant in `b'` of the image of a family is `σ` of its determinant in `b`. When `σ` is
injective and `S` is a domain, a family is linearly independent exactly when its image is. This is
how invariants computed from matrices, such as the torsion of a based chain complex, are compared
along a homomorphism of fields.

When `σ` is invertible, a `σ`-semilinear equivalence `f : M ≃ₛₗ[σ] M'` carries a basis `b` of `M`
to the basis `f ∘ b` of `M'` (`Module.Basis.mapₛₗ`), and so preserves the rank
(`LinearEquiv.rank_eqₛₗ`, `LinearEquiv.finrank_eqₛₗ`). For instance, a conjugate-linear equivalence
of complex vector spaces carries complex bases to complex bases. Over any commutative star semiring,
a finite basis `b` induces the conjugate-linear coordinate equivalence `Module.Basis.conjEquivFun`,
and any basis induces the conjugation of the coordinates `Module.Basis.coordConj`, the involutive
equivalence form of `Module.Basis.semilinearMap (starRingEnd R) b b`.

## Main declarations

* `Module.Basis.semilinearMap`: the `σ`-semilinear map sending each `b k` to `b' k`.
* `Module.Basis.repr_semilinearMap_apply`: its coordinates are the images of the coordinates under
  `σ`.
* `LinearMap.toMatrix_eq_map_toMatrix_iff`: it intertwines two linear maps exactly when their
  matrices correspond under `σ`.
* `Module.Basis.exists_basis_toMatrix_eq_map`: if a `σ`-semilinear map with spanning range
  intertwines `f` with `g`, and the source has a finite basis `b` and the same rank as the target,
  then the image of `b` is a basis, in which `g` has the image under `σ` of the matrix of `f`
  in `b`.
* `Module.Basis.det_comp_semilinearMap`: the determinant of the image of a family is the image of
  its determinant.
* `Module.Basis.linearIndependent_semilinearMap_comp_iff`: along an injective homomorphism into a
  domain, a family is linearly independent exactly when its image is.
* `Module.Basis.mapₛₗ`: the image of a basis under a semilinear equivalence.
* `Module.Basis.exists_zpow_mapₛₗ`: the images of a basis under the powers of a semilinear
  automorphism.
* `Module.Basis.conjEquivFun`: the conjugate-linear coordinate equivalence `M ≃ₛₗ[starRingEnd R]
  (ι → R)` of a finite basis.
* `Module.Basis.coordConj`: the conjugation of the coordinates in a basis.
* `Module.Basis.eq_coordConj_of_forall_map_eq`: a conjugate-linear map fixing the basis vectors
  is the conjugation of the coordinates.
* `Module.Basis.repr_map_of_forall_map_eq`: a conjugate-linear map fixing the basis vectors
  conjugates the coordinates.
* `LinearEquiv.rank_eqₛₗ`, `LinearEquiv.finrank_eqₛₗ`: semilinear equivalences along ring
  isomorphisms preserve the rank and `finrank`.
* `LinearMap.repr_apply_of_forall_apply_eq_smul`: the coordinates of `Φ x` for a semilinear map that
  sends each vector of a basis to a multiple of the corresponding vector of a second basis.
* `LinearMap.repr_eq_repr_apply_of_forall_eq`: if coordinates on a module `U` with a map `U → V`
  are coordinates on `V`, this remains true after applying compatible semilinear maps to both bases.
* `LinearMap.map_sum_smul_eq_of_eq_single`: a `σ`-semilinear map to `ι → S` sending a family to
  the standard basis applies `σ` to the coefficients of a linear combination of the family.
* `Module.Basis.semilinearMapEquivFun`: evaluating `σ`-semilinear maps on a basis gives a
  `K`-linear equivalence `(M →ₛₗ[σ] M') ≃ₗ[K] (ι → M')` for any commuting scalar action of `K`.
* `Module.Basis.dualBasis_semilinearMapEquivFun_symm_apply`: its inverse for a dual basis.

## References

* `Module.Basis.semilinearMapEquivFun` is adapted and generalized from `New.Period.evalOnBasis` in
  `grh/src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

universe v v'

noncomputable section

namespace Module.Basis

section Semiring

variable {ι R S M M' : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
  (b : Basis ι R M) (b' : Basis ι S M')

/-- The `σ`-semilinear map `∑ₖ aₖ bₖ ↦ ∑ₖ σ(aₖ) b'ₖ`, which applies the ring homomorphism `σ` to
the coordinates in the basis `b` and reads the result in the basis `b'`. -/
def semilinearMap : M →ₛₗ[σ] M' :=
  b'.repr.symm.toLinearMap ∘ₛₗ Finsupp.mapRange.linearMap σ.toSemilinearMap ∘ₛₗ b.repr.toLinearMap

/-- The coordinates of the image of a vector are the images of its coordinates. -/
@[simp]
theorem repr_semilinearMap_apply (x : M) (k : ι) :
    b'.repr (b.semilinearMap σ b' x) k = σ (b.repr x k) := by
  simp [semilinearMap]

/-- The map `semilinearMap σ b b'` sends the basis vector `b k` to `b' k`. -/
@[simp]
theorem semilinearMap_apply_self (k : ι) : b.semilinearMap σ b' (b k) = b' k :=
  b'.repr.injective <| Finsupp.ext fun l ↦ by
    classical
    rw [repr_semilinearMap_apply, repr_self, repr_self, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

end Semiring

section SemilinearMapEquivFun

variable {ι R S M M' : Type*} [Semiring R] [Semiring S] (K : Type*) [Semiring K]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M'] [Module K M']
  [SMulCommClass S K M'] (b : Basis ι R M) (σ : R →+* S)

/-- Evaluating a `σ`-semilinear map `M →ₛₗ[σ] M'` on an `R`-basis `b : Basis ι R M` gives a
`K`-linear equivalence `(M →ₛₗ[σ] M') ≃ₗ[K] (ι → M')` for any semiring `K` whose scalar action on
`M'` commutes with `S`.

Adapted and generalized from `New.Period.evalOnBasis` in
`grh/src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
def semilinearMapEquivFun : (M →ₛₗ[σ] M') ≃ₗ[K] (ι → M') :=
  letI : Module R M' := Module.compHom M' σ
  have hM' : ∀ (a : R) (m : M'), a • m = σ a • m := fun a m ↦
    MulAction.compHom_smul_def σ.toMonoidHom a m
  haveI : SMulCommClass R K M' :=
    ⟨fun r k m ↦ by rw [hM', hM', smul_comm]⟩
  (LinearMap.semilinearEquivLinearOfCompHom K hM').trans (b.constr K).symm

/-- Forward evaluation of `Module.Basis.semilinearMapEquivFun` evaluates the semilinear map on the
basis vectors. -/
@[simp]
theorem semilinearMapEquivFun_apply (f : M →ₛₗ[σ] M') (i : ι) :
    b.semilinearMapEquivFun K σ f i = f (b i) := by
  simp only [semilinearMapEquivFun, LinearEquiv.trans_apply, b.constr_symm_apply,
    LinearMap.semilinearEquivLinearOfCompHom_apply]

/-- Applying the inverse of `Module.Basis.semilinearMapEquivFun` to a tuple `v` gives a semilinear
map taking `b i` to `v i`. -/
@[simp]
theorem semilinearMapEquivFun_symm_apply_basis (v : ι → M') (i : ι) :
    (b.semilinearMapEquivFun K σ).symm v (b i) = v i := by
  simpa only [semilinearMapEquivFun_apply] using
    congrFun ((b.semilinearMapEquivFun K σ).apply_symm_apply v) i

/-- Coordinate formula for the inverse of `Module.Basis.semilinearMapEquivFun` at an arbitrary
vector `x : M`. -/
theorem semilinearMapEquivFun_symm_apply (v : ι → M') (x : M) :
    (b.semilinearMapEquivFun K σ).symm v x = (b.repr x).sum fun i r ↦ σ r • v i := by
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, semilinearMapEquivFun_symm_apply_basis]

/-- Evaluating the inverse of `Module.Basis.semilinearMapEquivFun` on a single-entry tuple
`Pi.single i m'` scales `m'` by `σ (b.repr x i)`. -/
@[simp]
theorem semilinearMapEquivFun_symm_single_apply [DecidableEq ι] (i : ι) (m' : M') (x : M) :
    (b.semilinearMapEquivFun K σ).symm (Pi.single i m') x = σ (b.repr x i) • m' := by
  rw [semilinearMapEquivFun_symm_apply, Finsupp.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- For a finite basis `b`, the semilinear map on the dual module with value `v i` at the `i`-th
member of the dual basis sends a linear form `ℓ` to `∑ i, σ (ℓ (b i)) • v i`. -/
theorem dualBasis_semilinearMapEquivFun_symm_apply {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι] (b : Basis ι R M) (σ : R →+* S)
    (v : ι → M') (ℓ : Module.Dual R M) :
    (b.dualBasis.semilinearMapEquivFun K σ).symm v ℓ = ∑ i, σ (ℓ (b i)) • v i := by
  rw [semilinearMapEquivFun_symm_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [dualBasis_repr]

end SemilinearMapEquivFun

section CommRing

variable {ι R S M M' : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] [Fintype ι] [DecidableEq ι]

/-- The determinant in the basis `b'` of the image of a family `v` is the image under `σ` of the
determinant of `v` in the basis `b`. -/
theorem det_comp_semilinearMap (b : Basis ι R M) (b' : Basis ι S M') (v : ι → M) :
    b'.det (b.semilinearMap σ b' ∘ v) = σ (b.det v) := by
  rw [det_apply, det_apply, RingHom.map_det]
  congr 1
  ext k l
  simp [toMatrix_apply]

end CommRing

section Domain

variable {ι K L M M' : Type*} [CommRing K] [CommRing L] [IsDomain L] (σ : K →+* L)
  [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module L M'] [Finite ι]

/-- Along an injective ring homomorphism `σ` into a domain, a family `v` of vectors is linearly
independent exactly when its image under `semilinearMap σ b b'` is. -/
theorem linearIndependent_semilinearMap_comp_iff (hσ : Function.Injective σ) (b : Basis ι K M)
    (b' : Basis ι L M') {κ : Type*} {v : κ → M} :
    LinearIndependent L (b.semilinearMap σ b' ∘ v) ↔ LinearIndependent K v := by
  have := Fintype.ofFinite ι
  let := σ.toAlgebra
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2 hσ
  -- In the coordinates of `b'`, the image of `v` is the coordinates of `v` in `b`, mapped by `σ`.
  have hw : b'.equivFun.toLinearMap ∘ (b.semilinearMap σ b' ∘ v) =
      fun k ↦ algebraMap K L ∘ (b.equivFun.toLinearMap ∘ v) k := by
    ext k i
    simp [RingHom.algebraMap_toAlgebra]
  rw [← LinearMap.linearIndependent_iff b'.equivFun.toLinearMap (LinearEquiv.ker _), hw,
    linearIndependent_algebraMap_comp_iff,
    LinearMap.linearIndependent_iff b.equivFun.toLinearMap (LinearEquiv.ker _)]

end Domain

section Map

variable {ι R S M M' : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {σ' : S →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']

/-- The image `f ∘ b` of a basis `b` under a `σ`-semilinear equivalence `f`, a basis over the
target scalars. This is the semilinear version of `Module.Basis.map`. -/
def mapₛₗ (b : Basis ι R M) (f : M ≃ₛₗ[σ] M') : Basis ι S M' :=
  let e : R ≃ₛₗ[σ] S :=
    { (RingHomInvPair.toRingEquiv σ σ').toAddEquiv with
      map_smul' := fun r x ↦ by simp }
  Basis.ofRepr (f.symm.trans (b.repr.trans (Finsupp.mapRange.linearEquiv e)))

/-- The mapped basis `b.mapₛₗ f` consists of the images `f (b i)` of the basis vectors. -/
@[simp]
theorem mapₛₗ_apply (b : Basis ι R M) (f : M ≃ₛₗ[σ] M') (i : ι) : b.mapₛₗ f i = f (b i) := by
  simp [mapₛₗ]

/-- The coordinates of a vector in the mapped basis `b.mapₛₗ f` are the `σ`-images of the
coordinates of `f.symm x` in `b`. -/
@[simp]
theorem mapₛₗ_repr (b : Basis ι R M) (f : M ≃ₛₗ[σ] M') (x : M') (i : ι) :
    (b.mapₛₗ f).repr x i = σ (b.repr (f.symm x) i) := by
  simp [mapₛₗ]

/-- For a linear equivalence, `Module.Basis.mapₛₗ` is `Module.Basis.map`. -/
@[simp]
theorem mapₛₗ_eq_map {N : Type*} [AddCommMonoid N] [Module R N] (b : Basis ι R M)
    (f : M ≃ₗ[R] N) : b.mapₛₗ f = b.map f := by
  ext
  rw [mapₛₗ_apply, map_apply]

/-- The images `Fᵏ ∘ b` of a basis `b` of `M` under the integer powers of a semilinear automorphism
`F` of `M`, as bases. -/
theorem exists_zpow_mapₛₗ {τ τ' : R →+* R} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    (b : Basis ι R M) (F : M ≃ₛₗ[τ] M) :
    ∃ B : ℤ → Basis ι R M, B 0 = b ∧ ∀ k, B (k + 1) = (B k).mapₛₗ F := by
  let T : Equiv.Perm (Basis ι R M) :=
    ⟨fun b ↦ b.mapₛₗ F, fun b ↦ b.mapₛₗ F.symm, fun b ↦ by ext; simp, fun b ↦ by ext; simp⟩
  have hT (k : ℤ) : (T ^ (k + 1)) b = T ((T ^ k) b) := by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  exact ⟨fun k ↦ (T ^ k) b, by simp, hT⟩

end Map

section ConjEquivFun

variable {ι R M : Type*} [CommSemiring R] [StarRing R] [AddCommMonoid M] [Module R M]

/-- The conjugate-linear equivalence `M ≃ₛₗ[starRingEnd R] (ι → R)` sending a vector to the
entrywise conjugate of its coordinate tuple in the basis `b`, dual to `Module.Basis.equivFun`. -/
def conjEquivFun [Finite ι] (b : Basis ι R M) : M ≃ₛₗ[starRingEnd R] (ι → R) :=
  b.equivFun.trans (starLinearEquiv R)

/-- Evaluating `b.conjEquivFun` at a vector returns its conjugated coordinate tuple. -/
@[simp]
theorem conjEquivFun_apply [Finite ι] (b : Basis ι R M) (m : M) (i : ι) :
    b.conjEquivFun m i = star (b.repr m i) := by
  simp [conjEquivFun]

/-- Evaluating `b.conjEquivFun.symm` reconstructs a vector from conjugated coordinates. -/
theorem conjEquivFun_symm_apply [Fintype ι] (b : Basis ι R M) (x : ι → R) :
    b.conjEquivFun.symm x = ∑ i, star (x i) • b i := by
  simp [conjEquivFun, equivFun_symm_apply]

/-- `b.conjEquivFun` sends the `j`-th basis vector to the `j`-th standard basis vector. -/
@[simp]
theorem conjEquivFun_self [Finite ι] (b : Basis ι R M) (j : ι) :
    b.conjEquivFun (b j) = Pi.basisFun R ι j := by
  classical
  ext i
  simp [conjEquivFun, Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply,
    apply_ite star, eq_comm]

end ConjEquivFun

section CoordConj

variable {ι R M : Type*} [CommSemiring R] [StarRing R] [AddCommMonoid M] [Module R M]
  (b : Basis ι R M)

/-- The **conjugation of the coordinates** in a basis `b`, the conjugate-linear involution
`∑ₖ aₖ bₖ ↦ ∑ₖ star(aₖ) bₖ`. It is `Module.Basis.semilinearMap (starRingEnd R) b b` as an
equivalence. -/
def coordConj : M ≃ₛₗ[starRingEnd R] M :=
  .ofInvolutive (b.semilinearMap (starRingEnd R) b) fun m ↦ b.ext_elem fun i ↦ by simp

/-- As a function, the conjugation of the coordinates is `semilinearMap (starRingEnd R) b b`. -/
theorem coe_coordConj : ⇑b.coordConj = b.semilinearMap (starRingEnd R) b :=
  LinearEquiv.coe_ofInvolutive _ _

/-- The coordinates of the conjugate of a vector are the conjugates of its coordinates. -/
@[simp]
theorem repr_coordConj (m : M) (i : ι) : b.repr (b.coordConj m) i = star (b.repr m i) := by
  simp [coe_coordConj, starRingEnd_apply]

/-- The conjugation of the coordinates conjugates the coefficients of the expansion in `b`. -/
theorem coordConj_apply [Fintype ι] (m : M) : b.coordConj m = ∑ i, star (b.repr m i) • b i := by
  conv_lhs => rw [← b.sum_repr (b.coordConj m)]
  simp

/-- The conjugation of the coordinates fixes the basis vectors. -/
@[simp]
theorem coordConj_self (i : ι) : b.coordConj (b i) = b i := by
  simp [coe_coordConj]

/-- The conjugation of the coordinates is an involution. -/
@[simp]
theorem coordConj_coordConj (m : M) : b.coordConj (b.coordConj m) = m :=
  b.ext_elem fun i ↦ by simp

/-- The conjugation of the coordinates is its own inverse. -/
@[simp]
theorem coordConj_symm : b.coordConj.symm = b.coordConj :=
  LinearEquiv.ext fun m ↦ b.coordConj.injective (by simp)

/-- A conjugate-linear map fixing every vector of the basis `b` is the conjugation of the
coordinates in `b`. -/
theorem eq_coordConj_of_forall_map_eq (f : M →ₛₗ[starRingEnd R] M) (hf : ∀ i, f (b i) = b i) :
    f = b.coordConj.toLinearMap :=
  b.ext fun i ↦ by simp [hf]

/-- A conjugate-linear map fixing every vector of the basis `b` conjugates the coordinates
in `b`. -/
theorem repr_map_of_forall_map_eq (f : M →ₛₗ[starRingEnd R] M) (hf : ∀ i, f (b i) = b i) (m : M)
    (i : ι) : b.repr (f m) i = star (b.repr m i) := by
  rw [b.eq_coordConj_of_forall_map_eq f hf]
  exact b.repr_coordConj m i

end CoordConj

end Module.Basis

namespace LinearEquiv

variable {R S M M' : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {σ' : S →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']

/-- A semilinear equivalence along a ring isomorphism preserves the rank, up to universe lifts. This
is the semilinear version of `LinearEquiv.lift_rank_eq`. -/
theorem lift_rank_eqₛₗ {M : Type v} {M' : Type v'} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module S M'] (f : M ≃ₛₗ[σ] M') :
    Cardinal.lift.{v'} (Module.rank R M) = Cardinal.lift.{v} (Module.rank S M') :=
  lift_rank_eq_of_equiv_equiv σ f.toAddEquiv
    ⟨fun r s h ↦ by simpa using congrArg σ' h, fun r ↦ ⟨σ' r, by simp⟩⟩ (map_smulₛₗ f)

/-- A semilinear equivalence along a ring isomorphism preserves the rank. This is the semilinear
version of `LinearEquiv.rank_eq`. -/
theorem rank_eqₛₗ {M M' : Type v} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
    (f : M ≃ₛₗ[σ] M') : Module.rank R M = Module.rank S M' := by
  simpa using f.lift_rank_eqₛₗ

/-- A semilinear equivalence along a ring isomorphism preserves `finrank`. This is the semilinear
version of `LinearEquiv.finrank_eq`. -/
theorem finrank_eqₛₗ (f : M ≃ₛₗ[σ] M') : Module.finrank R M = Module.finrank S M' := by
  simpa [Module.finrank] using congrArg Cardinal.toNat f.lift_rank_eqₛₗ

end LinearEquiv

namespace LinearMap

section ToMatrix

variable {ι κ R S M M' N N' : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S}
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
  [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module S N']
  [Fintype ι] [DecidableEq ι] [Finite κ]

/-- Let `f : M → N` and `g : M' → N'` be linear maps. The matrix of `g` in the bases `b'` and `c'`
is the image under `σ` of the matrix of `f` in the bases `b` and `c` exactly when `g` is
intertwined with `f` by the maps `Module.Basis.semilinearMap σ b b'` and
`Module.Basis.semilinearMap σ c c'`. -/
theorem toMatrix_eq_map_toMatrix_iff {b : Module.Basis ι R M} {b' : Module.Basis ι S M'}
    {c : Module.Basis κ R N} {c' : Module.Basis κ S N'} {f : M →ₗ[R] N} {g : M' →ₗ[S] N'} :
    toMatrix b' c' g = (toMatrix b c f).map σ ↔
      ∀ x, g (b.semilinearMap σ b' x) = c.semilinearMap σ c' (f x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.ext fun l k ↦ ?_⟩
  · have hcomp : g ∘ₛₗ b.semilinearMap σ b' = c.semilinearMap σ c' ∘ₛₗ f :=
      b.ext fun k ↦ c'.repr.injective <| Finsupp.ext fun l ↦ by
        simpa [toMatrix_apply] using congrFun (congrFun h l) k
    exact LinearMap.congr_fun hcomp
  · simpa [toMatrix_apply] using congrArg (c'.repr · l) (h (b k))

/-- **Matrices of intertwined endomorphisms.** Let `F : M → M'` be a `σ`-semilinear map whose range
spans `M'`, over a commutative semiring `S` with the Orzech property, for instance a commutative
ring. Let `b` be a finite basis of `M`, and let `M'` have the same rank as `M`. Then the vectors
`F (b i)` form a basis of `M'`. If `F` intertwines an endomorphism `f` of `M` with an endomorphism
`g` of `M'`, then the matrix of `g` in this basis is the image under `σ` of the matrix of `f` in
`b`. -/
theorem _root_.Module.Basis.exists_basis_toMatrix_eq_map [OrzechProperty S]
    (b : Module.Basis ι R M) {F : M →ₛₗ[σ] M'} (hF : Submodule.span S (Set.range F) = ⊤)
    (hrank : Module.finrank R M = Module.finrank S M') {f : M →ₗ[R] M} {g : M' →ₗ[S] M'}
    (h : ∀ x, g (F x) = F (f x)) :
    ∃ c : Module.Basis ι S M', ⇑c = F ∘ b ∧ toMatrix c c g = (toMatrix b b f).map σ := by
  cases subsingleton_or_nontrivial S
  · have := Module.subsingleton S M'
    exact ⟨.ofRepr 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have := σ.domain_nontrivial
  have hspan : ⊤ ≤ Submodule.span S (Set.range (F ∘ b)) := by
    rw [← Submodule.span_range_eq_span_range_comp_of_span_eq_top b.span_eq F, hF]
  let c := basisOfTopLeSpanOfCardEqFinrank (F ∘ b) hspan
    ((Module.finrank_eq_card_basis b).symm.trans hrank)
  have hFc : b.semilinearMap σ c = F := b.ext fun i ↦ by simp [c]
  exact ⟨c, coe_basisOfTopLeSpanOfCardEqFinrank _ _ _,
    toMatrix_eq_map_toMatrix_iff.2 (by simpa only [hFc] using h)⟩

end ToMatrix

/-- If a `σ`-semilinear map `Φ` sends each `b i` to `a i • b' i`, the coordinates of `Φ x` in the
basis `b'` are the `σ(xᵢ) * a i`, for `xᵢ` the coordinates of `x` in the basis `b`. -/
theorem repr_apply_of_forall_apply_eq_smul {ι R S M M' : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
    {Φ : M →ₛₗ[σ] M'} {b : Module.Basis ι R M} {b' : Module.Basis ι S M'} {a : ι → S}
    (h : ∀ i, Φ (b i) = a i • b' i) (x : M) (i : ι) :
    b'.repr (Φ x) i = σ (b.repr x i) * a i := by
  classical
  induction b.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [h, map_smul, smul_apply, b'.repr_self_apply, b.repr_self_apply, smul_eq_mul]
    split_ifs with hji <;> simp [hji]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, add_mul]
  | smul c x _ hx => simp [hx, mul_assoc]

/-- Let the linear maps `f : U → V` and `f' : U' → V'` form a commutative square with the
`σ`-semilinear maps `Ψ : U → U'` and `Φ : V → V'`, let `Φ` carry a basis `e` to a basis `e'`, and
let `Ψ` carry a basis `b` to a basis `b'`. If the coordinates of `x` in `b` are the coordinates of
`f x` in `e` at the indices `g j`, the same holds for `f'`, `b'` and `e'`. -/
theorem repr_eq_repr_apply_of_forall_eq {R S U U' V V' ι κ : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module S U'] [AddCommMonoid V]
    [Module R V] [AddCommMonoid V'] [Module S V'] {Φ : V →ₛₗ[σ] V'} {Ψ : U →ₛₗ[σ] U'}
    {f : U →ₗ[R] V} {f' : U' →ₗ[S] V'} (hf : ∀ x, f' (Ψ x) = Φ (f x)) {e : Module.Basis ι R V}
    {e' : Module.Basis ι S V'} (he : ∀ i, e' i = Φ (e i)) {b : Module.Basis κ R U}
    {b' : Module.Basis κ S U'} (hb : ∀ j, b' j = Ψ (b j)) {g : κ → ι}
    (h : ∀ x j, b.repr x j = e.repr (f x) (g j)) (x : U') (j : κ) :
    b'.repr x j = e'.repr (f' x) (g j) := by
  have hcoord : b'.coord j = e'.coord (g j) ∘ₗ f' := b'.ext fun k ↦ by
    rw [comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply, hb, hf,
      repr_apply_of_forall_apply_eq_smul (a := 1) (b := b) (b' := b') fun i ↦ by simp [hb],
      repr_apply_of_forall_apply_eq_smul (a := 1) (b := e) (b' := e') fun i ↦ by simp [he], h,
      Pi.one_apply, Pi.one_apply]
  exact LinearMap.congr_fun hcoord x

variable {ι R S M : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [AddCommMonoid M] [Module R M]
  [Fintype ι] [DecidableEq ι]

/-- A `σ`-semilinear map `f` to `ι → S` sending a family `e` to the standard basis sends
`∑ᵢ cᵢ • eᵢ` to the family of images `σ (cᵢ)` of the coefficients. -/
theorem map_sum_smul_eq_of_eq_single (f : M →ₛₗ[σ] ι → S) {e : ι → M}
    (he : ∀ i, f (e i) = Pi.single i 1) (c : ι → R) : f (∑ i, c i • e i) = fun i ↦ σ (c i) := by
  ext j
  simp [map_sum, he, Finset.sum_apply, Pi.single_apply]

end LinearMap
