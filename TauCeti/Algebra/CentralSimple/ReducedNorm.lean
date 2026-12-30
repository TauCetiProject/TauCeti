/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Imported publicly: `LinearMap.det` and `Algebra.norm` occur in exported statements, and the
-- reduced-trace module supplies `TauCeti.Algebra.deg`, `TauCeti.Algebra.reducedTrace` (used in the
-- degree-two relation) and the instances making `L ⊗[K] A` and `Aᵐᵒᵖ` central simple.
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.CentralSimple.ReducedTrace
-- Used only in proofs: the separable and algebraic closures and infinite Galois descent, the
-- Skolem-Noether theorem, splitting over a separably closed field, the Galois twist of a splitting
-- and tower base change, the determinant of a base-changed map and of left multiplication on
-- matrices, Cayley-Hamilton for 2 × 2 matrices, and Dedekind-finiteness of Artinian rings.
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CentralSimple.Splitting
import TauCeti.Algebra.CrossedProduct.Splitting.Basic
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.Algebra.Star.Opposite
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
-- Used only by the worked examples: the real numbers and the centrality of the real quaternions.
import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Central.Quaternion

/-!
# The reduced norm of a central simple algebra

Let `A` be a finite-dimensional central simple algebra over a field `K`. This file defines its
**reduced norm** `TauCeti.Algebra.reducedNorm K A : A →* K`: after extending scalars to any field
`L` over which `A` splits, `L ⊗[K] A ≃ₐ[L] Matrix m m L`, the reduced norm of `a` is the
determinant of the image of `1 ⊗ a`. The units of reduced norm one form the norm-one group
`SL₁(A)`. Left multiplication by `a` on `A`, a `K`-vector space of dimension `deg K A ^ 2`, has
determinant `Nrd(a) ^ deg K A` (`TauCeti.Algebra.det_mulLeft_eq_reducedNorm_pow`), so the left
regular representation sends `SL₁(A)` into the special linear group of `A`.

## The construction

The construction is the multiplicative counterpart of that of the reduced trace
(`TauCeti.Algebra.reducedTrace`). It uses the separable closure `SeparableClosure K`, which
splits `A` (`TauCeti.Algebra.isSplittingField_of_isSepClosed`), and a chosen splitting over it.
Two splittings over the same field differ by an automorphism of a matrix algebra, which is inner
by Skolem-Noether, and the determinant is invariant under conjugation. Twisting a splitting by a
Galois automorphism `σ` gives another splitting, so the determinant is `σ`-invariant, and infinite
Galois theory (`InfiniteGalois.mem_range_algebraMap_iff_fixed`) puts it in `K`. An arbitrary
splitting field `L` is compared with the separable closure inside an algebraic closure of `L`;
this gives the characterization `TauCeti.Algebra.algebraMap_reducedNorm`, from which every other
property is derived without unfolding the definition.

## Main results

* `TauCeti.Algebra.reducedNorm`: the reduced norm, a monoid homomorphism `A →* K`.
* `TauCeti.Algebra.algebraMap_reducedNorm`: for every field extension `L / K` and every splitting
  `e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the reduced norm of `a` is the determinant of `e (1 ⊗ a)`.
* `TauCeti.Algebra.reducedNorm_eq_det`, `TauCeti.Algebra.reducedNorm_matrix`: on a matrix algebra
  over `K` the reduced norm is the determinant.
* `TauCeti.Algebra.reducedNorm_algebraMap`: the reduced norm of a scalar `c` is `c ^ deg K A`.
* `TauCeti.Algebra.reducedNorm_algEquiv`, `TauCeti.Algebra.reducedNorm_op`,
  `TauCeti.Algebra.reducedNorm_star`: invariance under algebra isomorphisms, passage to the
  opposite algebra, and invariance under a `K`-linear involution.
* `TauCeti.Algebra.reducedNorm_tmul`: compatibility with base change to a field extension.
* `TauCeti.Algebra.det_mulLeft_eq_reducedNorm_pow`, `TauCeti.Algebra.norm_eq_reducedNorm_pow`:
  the determinant of left multiplication by `a`, which is the algebra norm of `a`, is
  `reducedNorm K A a ^ deg K A`.
* `TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero`: an element is invertible exactly when its
  reduced norm is nonzero; on a central division algebra the reduced norm vanishes only at zero
  (`TauCeti.Algebra.reducedNorm_eq_zero_iff`).
* `TauCeti.Algebra.algebraMap_reducedNorm_eq_reducedTrace_smul_sub_mul_self`: in degree two every
  element is a root of its reduced characteristic polynomial `X² - Trd(a) X + Nrd(a)`.
* `TauCeti.Algebra.reducedNorm_quaternionAlgebra`: on a central simple quaternion algebra the
  reduced norm is the quaternion norm form.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101, Section 2.6 (reduced norms and traces).
* I. Reiner, *Maximal Orders*, London Mathematical Society Monographs 5, Section 9 (reduced norms
  and traces).
* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory*, Section 1.4.1.
-/

public section

namespace TauCeti

open scoped TensorProduct

namespace Algebra

section Splitting

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Two splittings of `A` over the same field have the same determinant: they differ by an
automorphism of a matrix algebra, which is inner by Skolem-Noether. -/
private theorem det_splitting_eq [IsSimpleRing A] [FiniteDimensional K A]
    {L : Type*} [Field L] [Algebra K L]
    {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (e' : L ⊗[K] A ≃ₐ[L] Matrix m' m' L) (x : L ⊗[K] A) :
    (e x).det = (e' x).det := by
  -- Both matrix sizes square to `finrank K A`, which is positive.
  have hm := finrank_eq_sq_of_algEquiv_matrix K A L
    (e.trans (Matrix.reindexAlgEquiv L L (Fintype.equivFin m)))
  have hm' := finrank_eq_sq_of_algEquiv_matrix K A L
    (e'.trans (Matrix.reindexAlgEquiv L L (Fintype.equivFin m')))
  have hcard : Fintype.card m' = Fintype.card m :=
    Nat.pow_left_injective two_ne_zero (hm'.symm.trans hm)
  have : Nonempty m := by
    rw [← Fintype.card_pos_iff, Nat.pos_iff_ne_zero]
    intro h0
    exact Module.finrank_pos.ne' (by rw [hm, h0, zero_pow two_ne_zero])
  let r : m' ≃ m := Fintype.equivOfCardEq hcard
  obtain ⟨u, hu⟩ := exists_unit_conj_of_algEquiv L
    (e.symm.trans (e'.trans (Matrix.reindexAlgEquiv L L r)))
  have h := hu (e x)
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Matrix.coe_reindexAlgEquiv] at h
  rw [← Matrix.det_units_conj u (e x), ← h]
  exact Matrix.det_reindex_self r (e' x)

/-- A splitting over `L` extends to a splitting over any field `Ω` above `L`, and the determinant
moves along `L → Ω`. -/
private theorem exists_splitting_det_eq_algebraMap {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    ∃ e' : Ω ⊗[K] A ≃ₐ[Ω] Matrix m m Ω, ∀ a : A,
      (e' (1 ⊗ₜ a)).det = algebraMap L Ω (e (1 ⊗ₜ a)).det := by
  refine ⟨(TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans (matrixBaseChangeAlgEquiv L Ω m)),
    fun a ↦ ?_⟩
  simp [RingHom.map_det]

end Splitting

section Galois

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  [IsSimpleRing A] [FiniteDimensional K A]

/-- The determinant of a splitting over a Galois extension, evaluated on `1 ⊗ a`, is fixed by the
Galois group: twisting the splitting by `σ` is another splitting, whose determinant is the
`σ`-image. -/
private theorem galois_det_splitting {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L)
    (σ : L ≃ₐ[K] L) (a : A) :
    σ (e (1 ⊗ₜ a)).det = (e (1 ⊗ₜ a)).det := by
  -- The `σ`-twist of `e` by the `L`-algebra automorphism `splittingAut e σ` is again a splitting.
  have h : (e.trans (splittingAut e σ).symm) (1 ⊗ₜ a) = (e (1 ⊗ₜ a)).map σ := by
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, splittingAut_map, AlgEquiv.symm_apply_apply]
    simp
  calc σ (e (1 ⊗ₜ a)).det = ((e (1 ⊗ₜ a)).map σ).det := by
        simpa using RingHom.map_det (σ : L →+* L) (e (1 ⊗ₜ a))
    _ = (e (1 ⊗ₜ a)).det := by rw [← h]; exact det_splitting_eq _ e _

end Galois

section Def

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- A fixed splitting of `A` over the separable closure of `K`. -/
private noncomputable def sepClosureSplitting :
    SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
  (isSplittingField_of_isSepClosed K A (SeparableClosure K)).nonempty_algEquiv_matrix_deg.some

/-- The determinant through `sepClosureSplitting`, as a monoid homomorphism into the separable
closure. -/
private noncomputable def sepClosureNorm : A →* SeparableClosure K :=
  Matrix.detMonoidHom.comp
    (((sepClosureSplitting K A : SeparableClosure K ⊗[K] A →+*
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K)).comp
      (Algebra.TensorProduct.includeRight (R := K) (A := SeparableClosure K) (B := A)).toRingHom
      ).toMonoidHom)

private theorem sepClosureNorm_apply (a : A) :
    sepClosureNorm K A a = (sepClosureSplitting K A (1 ⊗ₜ a)).det :=
  (rfl)

private theorem sepClosureNorm_mem_range (a : A) :
    sepClosureNorm K A a ∈ Set.range (algebraMap K (SeparableClosure K)) := by
  rw [sepClosureNorm_apply]
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ galois_det_splitting _ σ a

/-- The underlying function of the reduced norm: the element of `K` whose image in the separable
closure is `sepClosureNorm K A a`. -/
private noncomputable def reducedNormAux (a : A) : K :=
  (sepClosureNorm_mem_range K A a).choose

private theorem algebraMap_reducedNormAux (a : A) :
    algebraMap K (SeparableClosure K) (reducedNormAux K A a) = sepClosureNorm K A a :=
  (sepClosureNorm_mem_range K A a).choose_spec

/-- **The reduced norm** `Nrd : A → K` of a finite-dimensional central simple algebra `A` over a
field `K`: the determinant of the image of `1 ⊗ a` under any splitting of `A` over a field
extension of `K` (`TauCeti.Algebra.algebraMap_reducedNorm`). -/
noncomputable def reducedNorm : A →* K where
  toFun := reducedNormAux K A
  map_one' := (algebraMap K (SeparableClosure K)).injective <| by
    rw [algebraMap_reducedNormAux, map_one, map_one]
  map_mul' a b := (algebraMap K (SeparableClosure K)).injective <| by
    rw [algebraMap_reducedNormAux, map_mul, map_mul, algebraMap_reducedNormAux,
      algebraMap_reducedNormAux]

private theorem algebraMap_reducedNorm_sepClosure (a : A) :
    algebraMap K (SeparableClosure K) (reducedNorm K A a) = sepClosureNorm K A a :=
  algebraMap_reducedNormAux K A a

variable {K A}

/-- **The reduced norm is the determinant of any splitting.** For every field extension `L / K`
and every `L`-algebra isomorphism `e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the determinant of
`e (1 ⊗ a)` is the reduced norm of `a`, viewed in `L`. -/
theorem algebraMap_reducedNorm {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    algebraMap K L (reducedNorm K A a) = (e (1 ⊗ₜ a)).det := by
  -- Compare `e` with the separable-closure splitting in an algebraically closed field `Ω`
  -- containing both `L` and a copy of the separable closure of `K`.
  let Ω := AlgebraicClosure L
  let φ : SeparableClosure K →ₐ[K] Ω := IsAlgClosed.lift
  let : Algebra (SeparableClosure K) Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) Ω :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  obtain ⟨e₁, he₁⟩ := exists_splitting_det_eq_algebraMap e Ω
  obtain ⟨e₂, he₂⟩ := exists_splitting_det_eq_algebraMap (sepClosureSplitting K A) Ω
  apply (algebraMap L Ω).injective
  rw [← he₁, det_splitting_eq e₁ e₂, he₂, ← sepClosureNorm_apply,
    ← algebraMap_reducedNorm_sepClosure, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- Over the base field itself: if `f : A ≃ₐ[K] Matrix m m K` presents `A` as a matrix algebra, the
reduced norm is the determinant. -/
theorem reducedNorm_eq_det {m : Type*} [Fintype m] [DecidableEq m]
    (f : A ≃ₐ[K] Matrix m m K) (a : A) : reducedNorm K A a = (f a).det := by
  simpa using algebraMap_reducedNorm ((Algebra.TensorProduct.lid K A).trans f) a

/-- The reduced norm of a scalar `c` is `c ^ deg K A`. -/
@[simp]
theorem reducedNorm_algebraMap (c : K) :
    reducedNorm K A (algebraMap K A c) = c ^ deg K A := by
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedNorm (sepClosureSplitting K A), Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
    ← algebraMap_smul (SeparableClosure K) c (1 : SeparableClosure K ⊗[K] A), map_smul, map_one,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, map_pow]

/-- The reduced norm of the base field over itself is the identity. -/
@[simp]
theorem reducedNorm_self (c : K) : reducedNorm K K c = c := by
  simpa using reducedNorm_algebraMap (A := K) c

/-- The reduced norm is invariant under `K`-algebra isomorphisms. -/
@[simp]
theorem reducedNorm_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedNorm K B (f a) = reducedNorm K A a := by
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedNorm (sepClosureSplitting K B),
    algebraMap_reducedNorm
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := SeparableClosure K)
        (A₁ := SeparableClosure K)) f).trans (sepClosureSplitting K B))]
  simp

/-- The reduced norm of the opposite algebra is the reduced norm: `Nrd (op a) = Nrd a`. -/
@[simp]
theorem reducedNorm_op (a : A) :
    reducedNorm K Aᵐᵒᵖ (MulOpposite.op a) = reducedNorm K A a := by
  let e := sepClosureSplitting K A
  -- Transposition turns the opposite of the matrix algebra back into the matrix algebra.
  let eop : SeparableClosure K ⊗[K] Aᵐᵒᵖ ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
    (TensorProduct.baseChangeOpAlgEquiv K (SeparableClosure K) A).trans
      ((AlgEquiv.op e).trans (Matrix.transposeAlgEquiv _ _ _).symm)
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedNorm eop, algebraMap_reducedNorm e]
  simp [eop]

/-- **A `K`-linear involution preserves the reduced norm**: `Nrd (star a) = Nrd a`. -/
@[simp]
theorem reducedNorm_star [StarRing K] [TrivialStar K] [StarRing A] [StarModule K A] (a : A) :
    reducedNorm K A (star a) = reducedNorm K A a := by
  rw [← reducedNorm_op, ← starOpAlgEquiv_apply K, reducedNorm_algEquiv]

/-- **The reduced norm is compatible with base change**: on `L ⊗[K] A`, central simple over `L`,
the reduced norm of `l ⊗ a` is `l ^ deg K A` times the reduced norm of `a`. -/
@[simp]
theorem reducedNorm_tmul (L : Type*) [Field L] [Algebra K L] (l : L) (a : A) :
    reducedNorm L (L ⊗[K] A) (l ⊗ₜ a) = l ^ deg K A * algebraMap K L (reducedNorm K A a) := by
  have h : l ⊗ₜ[K] a = algebraMap L (L ⊗[K] A) l * (1 ⊗ₜ a) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply, one_mul]
  rw [h, map_mul, reducedNorm_algebraMap, deg_baseChange]
  congr 1
  let Ω := AlgebraicClosure L
  obtain ⟨e⟩ := (isSplittingField_of_isSepClosed L (L ⊗[K] A) Ω).nonempty_algEquiv_matrix_deg
  apply (algebraMap L Ω).injective
  rw [algebraMap_reducedNorm e, ← IsScalarTower.algebraMap_apply,
    algebraMap_reducedNorm ((TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans e)]
  simp

/-- **The regular norm is a power of the reduced norm**: the determinant of left multiplication by
`a` on `A` is `reducedNorm K A a ^ deg K A`. -/
theorem det_mulLeft_eq_reducedNorm_pow (a : A) :
    LinearMap.det (LinearMap.mulLeft K a) = reducedNorm K A a ^ deg K A := by
  let e := sepClosureSplitting K A
  apply (algebraMap K (SeparableClosure K)).injective
  -- `Algebra.baseChange_lmul` is stated with `Algebra.lmul R B f`, whose underlying map is
  -- `LinearMap.mulLeft R f` by definition, so the `show` restates it in the `LinearMap.mulLeft`
  -- form in which `LinearMap.det_baseChange` leaves the goal.
  have hconj : LinearMap.mulLeft (SeparableClosure K) (e (1 ⊗ₜ a)) =
      (e.toLinearEquiv : SeparableClosure K ⊗[K] A →ₗ[SeparableClosure K] _) ∘ₗ
        LinearMap.mulLeft (SeparableClosure K) (1 ⊗ₜ[K] a) ∘ₗ
          (e.toLinearEquiv.symm : _ →ₗ[SeparableClosure K] SeparableClosure K ⊗[K] A) :=
    LinearMap.ext fun x ↦ by simp
  -- Left multiplication by `M` on `n × n` matrices is two-sided multiplication by `M` and `1`.
  have hdet := Matrix.det_mulLeft_comp_mulRight (e (1 ⊗ₜ a)) 1
  rw [LinearMap.mulRight_one, LinearMap.comp_id, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin] at hdet
  rw [map_pow, algebraMap_reducedNorm e, ← LinearMap.det_baseChange,
    show (LinearMap.mulLeft K a).baseChange (SeparableClosure K) =
      LinearMap.mulLeft (SeparableClosure K) (1 ⊗ₜ a) from Algebra.baseChange_lmul a,
    ← LinearMap.det_conj _ e.toLinearEquiv, ← hconj, hdet]

/-- **The algebra norm is a power of the reduced norm**: `Algebra.norm K a = Nrd a ^ deg K A`. -/
theorem norm_eq_reducedNorm_pow (a : A) :
    Algebra.norm K a = reducedNorm K A a ^ deg K A := by
  -- `Algebra.lmul K A a` is `LinearMap.mulLeft K a` by definition.
  rw [Algebra.norm_apply, ← det_mulLeft_eq_reducedNorm_pow]
  rfl

/-- **An element is invertible exactly when its reduced norm is nonzero.** -/
theorem isUnit_iff_reducedNorm_ne_zero {a : A} : IsUnit a ↔ reducedNorm K A a ≠ 0 := by
  refine ⟨fun h ↦ (h.map (reducedNorm K A)).ne_zero, fun h ↦ ?_⟩
  -- Left multiplication by `a` has nonzero determinant, so it is onto and `a` has a right
  -- inverse; a finite-dimensional algebra is Artinian, hence Dedekind-finite.
  have hdet : IsUnit (LinearMap.det (LinearMap.mulLeft K a)) := by
    rw [det_mulLeft_eq_reducedNorm_pow]
    exact (pow_ne_zero _ h).isUnit
  rw [← LinearMap.isUnit_iff_isUnit_det] at hdet
  obtain ⟨b, hb⟩ := (Module.End.isUnit_iff _).1 hdet |>.2 1
  have : IsArtinianRing A := .of_finite K A
  exact ⟨⟨a, b, hb, mul_eq_one_symm hb⟩, rfl⟩

/-- **The reduced norm of a central division algebra vanishes only at zero.** -/
@[simp]
theorem reducedNorm_eq_zero_iff {D : Type*} [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] {a : D} : reducedNorm K D a = 0 ↔ a = 0 := by
  rw [← not_iff_not, ← ne_eq, ← isUnit_iff_reducedNorm_ne_zero, isUnit_iff_ne_zero]

end Def

/-- The reduced norm of a full matrix algebra is the determinant. -/
@[simp]
theorem reducedNorm_matrix (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix n n K) : reducedNorm K (Matrix n n K) M = M.det :=
  reducedNorm_eq_det AlgEquiv.refl M

section DegreeTwo

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- **The reduced characteristic polynomial in degree two.** In a central simple algebra of
degree two every element `a` is a root of `X² - Trd(a) X + Nrd(a)`. -/
theorem algebraMap_reducedNorm_eq_reducedTrace_smul_sub_mul_self (h : deg K A = 2) (a : A) :
    algebraMap K A (reducedNorm K A a) = reducedTrace K A a • a - a * a := by
  obtain ⟨e⟩ : Nonempty (SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K]
      Matrix (Fin 2) (Fin 2) (SeparableClosure K)) :=
    h ▸ (isSplittingField_of_isSepClosed K A (SeparableClosure K)).nonempty_algEquiv_matrix_deg
  -- Compare both sides after the injective map `x ↦ e (1 ⊗ x)` into `2 × 2` matrices.
  have hinj : Function.Injective fun x : A ↦ e ((1 : SeparableClosure K) ⊗ₜ[K] x) :=
    e.injective.comp (Algebra.TensorProduct.includeRight_injective
      (algebraMap K (SeparableClosure K)).injective)
  apply hinj
  have hmul : (1 : SeparableClosure K) ⊗ₜ[K] (a * a) = (1 ⊗ₜ a) * (1 ⊗ₜ a) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  -- Cayley–Hamilton for the `2 × 2` matrix `M = e (1 ⊗ a)`: `det M • 1 = trace M • M - M * M`.
  have hCH := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two (e (1 ⊗ₜ a))
  rw [sq, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq] at hCH
  dsimp only
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
    ← algebraMap_smul (SeparableClosure K) _ (1 : SeparableClosure K ⊗[K] A), map_smul, map_one,
    algebraMap_reducedNorm e, hCH, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, hmul, map_sub, map_mul,
    ← algebraMap_smul (SeparableClosure K) (reducedTrace K A a)
      ((1 : SeparableClosure K) ⊗ₜ[K] a), map_smul, algebraMap_reducedTrace e]

end DegreeTwo

section Quaternion

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable {K : Type*} [Field K] {c₁ c₂ c₃ : K}
  [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]] [IsSimpleRing ℍ[K,c₁,c₂,c₃]]

/-- On a central simple quaternion algebra over a field of characteristic other than two, the
reduced norm is the quaternion norm form, `x * star x = Nrd x`. -/
theorem reducedNorm_quaternionAlgebra [NeZero (2 : K)] (x : ℍ[K,c₁,c₂,c₃]) :
    reducedNorm K ℍ[K,c₁,c₂,c₃] x = QuaternionAlgebra.normForm c₁ c₂ c₃ x := by
  have h := algebraMap_reducedNorm_eq_reducedTrace_smul_sub_mul_self deg_quaternionAlgebra x
  rw [reducedTrace_quaternionAlgebra, QuaternionAlgebra.coe_algebraMap,
    ← QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.coe_reducedTrace, add_mul,
    add_sub_cancel_left, QuaternionAlgebra.star_mul_self] at h
  exact QuaternionAlgebra.coe_injective h

end Quaternion

/-! ### Worked examples -/

section Examples

open scoped _root_.Quaternion

/-- On `M₂(ℚ)` the reduced norm is the determinant: `Nrd (diag (2, 3)) = 6`, while the scalar `2`
has reduced norm `2 ^ 2 = 4`. -/
example : reducedNorm ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![2, 0; 0, 3] = 6 ∧
    reducedNorm ℚ (Matrix (Fin 2) (Fin 2) ℚ) (algebraMap ℚ _ 2) = 4 := by
  rw [reducedNorm_matrix, Matrix.det_fin_two_of, reducedNorm_algebraMap, deg_matrix, deg_self]
  norm_num

/-- On the real quaternions `Nrd (1 + i) = 2`, while left multiplication by `1 + i` on the
four-dimensional real space `ℍ` has determinant `4 = Nrd (1 + i) ^ 2`. -/
example : reducedNorm ℝ ℍ[ℝ] (1 + ⟨0, 1, 0, 0⟩) = 2 ∧
    LinearMap.det (LinearMap.mulLeft ℝ (1 + ⟨0, 1, 0, 0⟩ : ℍ[ℝ])) = 4 := by
  have h : reducedNorm ℝ ℍ[ℝ] (1 + ⟨0, 1, 0, 0⟩) = 2 := by
    rw [reducedNorm_quaternionAlgebra, QuaternionAlgebra.normForm_apply_coordinates]
    simp
    norm_num
  refine ⟨h, ?_⟩
  rw [det_mulLeft_eq_reducedNorm_pow, h, deg_quaternionAlgebra]
  norm_num

end Examples

end Algebra

end TauCeti
