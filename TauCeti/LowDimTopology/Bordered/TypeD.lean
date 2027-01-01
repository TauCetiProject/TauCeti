/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Algebra.CharP.Two
public import TauCeti.Algebra.Homology.DG.Ungraded
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Dual
public import TauCeti.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.Tactic.Abel
import TauCeti.Data.Fin.StrictMono
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.TensorAlgebra.MatrixPower

/-!
# Type `D` structures and the box tensor product

Bordered Heegaard Floer homology attaches to a three-manifold with parametrized boundary a type `D`
structure over a differential algebra `A`, and recovers the Floer complex of a closed manifold as a
box tensor product `M ⊠ N` of a module `M` with a type `D` structure `N`. This file sets up type
`D` structures, their morphisms, and the box tensor product with differential right modules, over
an ungraded differential algebra (`TauCeti.IsUngradedDGAlgebra`) over a ring of characteristic
two.

The ground ring of the algebra is a ring of idempotents: `A` comes with a family `ι : S → A`,
for the strands algebras the idempotents `I(s)` of the occupied sets `s`. A type `D` structure is
a module `N` over this ring of idempotents with a map `δ¹ : N → A ⊗ N`. We describe it in a
basis of generators `x : X`, each lying in the summand of one idempotent `ι (idem x)`:
`δ¹ x = ∑ y, coeff x y ⊗ y` with `coeff x y ∈ ι (idem x) * A * ι (idem y)`. The structure equation
`(μ₂ ⊗ 1) ∘ (1 ⊗ δ¹) ∘ δ¹ + (μ₁ ⊗ 1) ∘ δ¹ = 0` then says that the coefficient matrix `δ` is a
Maurer–Cartan element, `d δ + δ * δ = 0` (`TauCeti.TypeDStructure`), the differential `d` acting
on matrices entrywise.

* **Morphisms.** A morphism from `N` to `N'` is a matrix `F` of coefficients compatible with the
  idempotents (`TauCeti.TypeDStructure.morphisms`), with differential
  `∂F = d F + F * δ' + δ * F` (`TauCeti.TypeDStructure.morphismDifferential`). It squares to zero,
  is a derivation for the matrix product, which composes morphisms, and the diagonal matrix of
  idempotents `TauCeti.TypeDStructure.idMorphism` is a two-sided unit and a cycle. The cycles are
  the homomorphisms of type `D` structures and the boundaries their null-homotopic maps.
* **The box tensor product.** For a differential right `A`-module `(M, dM)`, the box tensor
  product `M ⊠ N = M ⊗ N` over the idempotents has the differential
  `∂ (m ⊗ x) = dM m ⊗ x + ∑ y, m * coeff x y ⊗ y`. In the basis, `M ⊗ N` is the submodule of
  row vectors `φ : X → M` with `φ x * ι (idem x) = φ x` (`TauCeti.TypeDStructure.boxTensor`) and the
  differential is `∂ φ = dM φ + φ ⬝ δ` (`TauCeti.TypeDStructure.boxDifferential`), where
  `φ ⬝ F = TauCeti.continuationMap R M F φ` is the action of a matrix on row vectors. It squares to
  zero, and preserves `M ⊗ N` when the idempotents are cycles. Taking `M = A` gives the
  differential left module `A ⊠ N` induced by `N`.
* **Functoriality.** An equivariant map `f : M → M'` acts on box tensor products entrywise,
  `(f ⊠ 1) φ = f ∘ φ` (`TauCeti.TypeDStructure.boxTensorMap`), and `f ⊠ 1` is a chain map when
  `f` commutes with the differentials. A morphism `F` acts on box tensor products by
  `φ ↦ φ ⬝ F`, and `∂ (φ ⬝ F) + (∂ φ) ⬝ F = φ ⬝ ∂F`
  (`TauCeti.TypeDStructure.boxDifferential_continuationMap`). So homomorphisms induce chain maps,
  a morphism `H` with `∂H = F + G` induces a chain homotopy between the maps of `F` and `G`,
  composition is preserved (`TauCeti.continuationMap_matMul`), and the identity morphism acts as
  the identity on `M ⊗ N`.
* **Mapping cones.** A homomorphism `F` from `N` to `N'` has a mapping cone
  (`TauCeti.TypeDStructure.cone`), the type `D` structure on the generators `X ⊕ X'` with
  coefficient matrix `fromBlocks δ F 0 δ'`; a morphism `fromCols G H` into it has differential
  `fromCols (∂G) (G * F + ∂H)` (`TauCeti.TypeDStructure.morphismDifferential_cone_fromCols`).
* **Restriction.** The generators satisfying a predicate `p` span a type `D` structure with the
  same idempotents and coefficients (`TauCeti.TypeDStructure.restrict`) when no coefficient leads
  from a generator satisfying `p` to one that does not. This is how a box tensor product over the
  idempotents is cut out of the one over the ground ring. Between such generators its iterates are
  those of the whole structure (`TauCeti.TypeDStructure.iteratedCoeff_restrict`), so a restriction
  of a bounded structure is bounded (`TauCeti.TypeDStructure.IsBounded.restrict`).
* **Relabelling.** The generators can be relabelled along an equivalence
  (`TauCeti.TypeDStructure.reindex`); relabelling matrices along the same equivalences preserves
  morphisms (`TauCeti.TypeDStructure.reindex_mem_morphisms_reindex_iff`), the identity morphism
  (`TauCeti.TypeDStructure.idMorphism_reindex`) and the differential of morphisms
  (`TauCeti.TypeDStructure.morphismDifferential_reindex`), hence deformation retractions
  (`TauCeti.TypeDStructure.DeformationRetract.reindex`).
* **Deformation retractions.** A deformation retraction of `N'` onto `N`
  (`TauCeti.TypeDStructure.DeformationRetract`), a homotopy equivalence, consists of cycles `F`
  from `N` to `N'` and `P` back with `F * P = 1` and a morphism `H` of `N'` with `∂H = P * F + 1`.
  They compose (`TauCeti.TypeDStructure.DeformationRetract.trans`) and include the identity
  (`TauCeti.TypeDStructure.DeformationRetract.refl`).
* **Iterates of `δ¹`.** The coefficient of `z` in `δᵏ x` is the sum over the paths
  `x = r 0, …, r k = z` of `coeff (r 0) (r 1) ⊗ ⋯ ⊗ coeff (r (k-1)) (r k)` in the `k`-th tensor
  power of `A` over `R` (`TauCeti.TypeDStructure.iteratedCoeff`), with `δ⁰` the identity, `δ¹` the
  structure map and `δᵏ⁺¹ = (1 ⊗ δᵏ) ∘ δ¹`. A type `D` structure is bounded when `δᵏ = 0` for
  large `k` (`TauCeti.TypeDStructure.IsBounded`), for instance when its coefficients strictly
  increase a height function (`TauCeti.TypeDStructure.isBounded_of_lt`), and exactly when its
  coefficient matrix is nilpotent over the tensor algebra of `A`
  (`TauCeti.TypeDStructure.isBounded_iff_isNilpotent`). A finite set of
  generators does not suffice: a generator whose only coefficient is a nonzero coefficient of
  itself gives nonzero iterates of every length over a field
  (`TauCeti.TypeDStructure.not_isBounded_of_coeff_eq_zero_of_coeff_ne_zero`). The tensor power over
  the ring of idempotents is a quotient of the one over `R`, so this boundedness implies the
  vanishing of the iterates over the idempotents. The iterates enter the box tensor product with
  type `A` modules in `TauCeti.LowDimTopology.Bordered.TypeA.Basic`.

Over a ring of characteristic two the type `D` structure equation, the box tensor product and the
morphism complex need no signs; this is the setting of bordered Heegaard Floer homology over `𝔽₂`.
The `ℤ`-graded analogue of the box tensor product with a differential module is the twisted complex
`TauCeti.twistedDifferential`, which needs a `ℤ`-grading compatible with a differential of degree
one and so does not apply to an ungraded differential algebra.

## Main definitions

* `TauCeti.TypeDStructure`: a type `D` structure, given by its generators, their idempotents and
  its coefficient matrix.
* `TauCeti.TypeDStructure.ofIdem`: the type `D` structure with given idempotents and vanishing
  structure map.
* `TauCeti.TypeDStructure.morphisms`, `TauCeti.TypeDStructure.morphismDifferential`,
  `TauCeti.TypeDStructure.idMorphism`: morphisms of type `D` structures, their differential and the
  identity morphism.
* `TauCeti.TypeDStructure.cone`: the mapping cone of a homomorphism.
* `TauCeti.TypeDStructure.restrict`: the restriction to generators closed under `δ¹`.
* `TauCeti.TypeDStructure.reindex`: the relabelling of the generators along an equivalence.
* `TauCeti.TypeDStructure.DeformationRetract`: deformation retractions of type `D` structures,
  with `TauCeti.TypeDStructure.DeformationRetract.refl`,
  `TauCeti.TypeDStructure.DeformationRetract.trans` and
  `TauCeti.TypeDStructure.DeformationRetract.reindex`.
* `TauCeti.TypeDStructure.boxTensor`, `TauCeti.TypeDStructure.boxDifferential`: the box tensor
  product with a right module and its differential, and
  `TauCeti.TypeDStructure.boxTensorDifferential`: the differential restricted to `M ⊗ N`.
* `TauCeti.TypeDStructure.boxTensorProj`: the projection of all row vectors onto `M ⊗ N`.
* `TauCeti.TypeDStructure.boxTensorMap`: the map `f ⊠ 1 : M ⊠ N → M' ⊠ N` induced by an
  equivariant map `f : M → M'`.
* `TauCeti.TypeDStructure.iteratedCoeff`: the iterates `δᵏ` of a type `D` structure.
* `TauCeti.TypeDStructure.IsBounded`: the iterates of a type `D` structure vanish eventually.

## Main results

* `TauCeti.TypeDStructure.boxDifferential_boxDifferential`: `∂ ∘ ∂ = 0` on `M ⊠ N`.
* `TauCeti.TypeDStructure.boxDifferential_mem_boxTensor`: `∂` preserves `M ⊗ N`.
* `TauCeti.TypeDStructure.boxTensorDifferential_boxTensorProj`: the projection of the row vectors
  onto `M ⊗ N` is a chain map.
* `TauCeti.TypeDStructure.boxTensorMap_boxTensorProj`: the projection is natural in the module `M`.
* `TauCeti.TypeDStructure.boxTensorMap_comp_boxTensorDifferential`: `f ⊠ 1` is a chain map when
  `f` is.
* `TauCeti.TypeDStructure.boxDifferential_smul`: `A ⊠ N` is a differential left module.
* `TauCeti.TypeDStructure.coeff_mul_coeff_eq_zero_of_map_coeff_eq_zero`: when the differential
  vanishes on the coefficients, the coefficient matrix squares to zero.
* `TauCeti.TypeDStructure.morphismDifferential_morphismDifferential`,
  `TauCeti.TypeDStructure.morphismDifferential_mul`: the morphisms form a differential category.
* `TauCeti.TypeDStructure.morphismDifferential_eq_zero_of_mul_eq_idMorphism`: a left inverse of a
  cycle, whose composite the other way is a cycle, is a cycle.
* `TauCeti.TypeDStructure.map_fromBlocks_add_fromBlocks_mul_fromBlocks`: the curvature of the
  block matrix `fromBlocks δ F 0 δ'` is `fromBlocks 0 (∂F) 0 0`.
* `TauCeti.TypeDStructure.boxDifferential_continuationMap`: morphisms act on box tensor products
  compatibly with the differentials.
* `TauCeti.TypeDStructure.lift_iteratedCoeff_succ`: the recursion `δᵏ⁺¹ = (1 ⊗ δᵏ) ∘ δ¹`.
* `TauCeti.TypeDStructure.add_le_of_iteratedCoeff_ne_zero`: a nonzero iterate `δᵏ` raises a
  height function increased by the coefficients by at least `k`.
* `TauCeti.TypeDStructure.isBounded_iff_isNilpotent`: boundedness is nilpotence of the coefficient
  matrix over the tensor algebra, and `TauCeti.TypeDStructure.isBounded_cone_iff`: a mapping cone
  is bounded exactly when its source and target are.
* `TauCeti.TypeDStructure.IsBounded.exists_fromBlocks_map_ι_pow_eq_zero`: the matrices
  `fromBlocks δ F 0 δ'` of bounded type `D` structures are nilpotent over the tensor algebra,
  uniformly in `F`.
* `TauCeti.TypeDStructure.iteratedCoeff_eq_zero_of_lt` and
  `TauCeti.TypeDStructure.isBounded_of_lt`: a type `D` structure whose coefficients increase a
  height function is bounded.
* `TauCeti.TypeDStructure.iteratedCoeff_eq_tprod_of_coeff_eq_zero`: along a path of generators
  each of which has no coefficient except to the next, `δᵏ` is the tensor product of the
  coefficients along the path.
* `TauCeti.TypeDStructure.not_isBounded_of_forall_coeff_eq_zero_of_tprod_ne_zero`: such an infinite
  path with nonzero tensor products of coefficients makes a type `D` structure unbounded.
* `TauCeti.TypeDStructure.not_isBounded_of_coeff_eq_zero_of_tprod_ne_zero` and
  `TauCeti.TypeDStructure.not_isBounded_of_coeff_eq_zero_of_coeff_ne_zero`: a generator whose only
  coefficient is a coefficient of itself, with nonzero tensor powers, makes a type `D` structure
  unbounded.
* `TauCeti.TypeDStructure.iteratedCoeff_reindex`, `TauCeti.TypeDStructure.isBounded_reindex_iff`:
  relabelling the generators relabels the iterates and preserves boundedness.
* `TauCeti.TypeDStructure.reindex_mem_morphisms_reindex_iff`,
  `TauCeti.TypeDStructure.morphismDifferential_reindex`: relabelling the generators relabels the
  morphisms and their differential.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (type `D` structures, their morphisms, their iterates and boundedness, and the box
  tensor product, equation (2.29)).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (d : A →ₗ[R] A) {S : Type*}
  (ι : S → A) (X : Type*) [Fintype X]

/-- A **type `D` structure** over the differential algebra `(A, d)` with idempotents `ι`, in a
basis of generators `X`. Each generator `x` lies in the summand of the idempotent `ι (idem x)`, and
`δ¹ x = ∑ y, coeff x y ⊗ y`, so `coeff x y` lies in `ι (idem x) * A * ι (idem y)`. The structure
equation `(μ₂ ⊗ 1) ∘ (1 ⊗ δ¹) ∘ δ¹ + (μ₁ ⊗ 1) ∘ δ¹ = 0` says that the coefficient matrix satisfies
`d coeff + coeff * coeff = 0`, the differential acting entrywise. -/
@[ext]
structure TypeDStructure where
  /-- The idempotent of each generator. -/
  idem : X → S
  /-- The coefficient matrix: `δ¹ x = ∑ y, coeff x y ⊗ y`. -/
  coeff : Matrix X X A
  /-- The coefficients from `x` lie in the summand of the idempotent of `x` on the left. -/
  idem_mul_coeff (x y : X) : ι (idem x) * coeff x y = coeff x y
  /-- The coefficients to `y` lie in the summand of the idempotent of `y` on the right. -/
  coeff_mul_idem (x y : X) : coeff x y * ι (idem y) = coeff x y
  /-- The structure equation `d δ + δ * δ = 0`. -/
  map_coeff_add_coeff_mul_coeff : coeff.map d + coeff * coeff = 0

namespace TypeDStructure

/-- The type `D` structure on the generators `X` with idempotents `idem` and vanishing structure
map, `δ¹ = 0`. Its induced module `A ⊗_I ⟨X⟩` (`TauCeti.TypeDStructure.inducedModule`) depends
only on the idempotents, and when `d` makes `A` a differential algebra and the `ι s` are
idempotent cycles, every square-zero Leibniz differential on it is the box tensor differential of a
type `D` structure (`TauCeti.TypeDStructure.ofInducedDifferential`). -/
def ofIdem {X : Type*} [Fintype X] (idem : X → S) : TypeDStructure d ι X where
  idem := idem
  coeff := 0
  idem_mul_coeff _ _ := mul_zero _
  coeff_mul_idem _ _ := zero_mul _
  map_coeff_add_coeff_mul_coeff := by
    ext x y
    simp

variable {d ι X} {X' X'' : Type*} [Fintype X'] [Fintype X'']

@[simp]
theorem ofIdem_idem (idem : X → S) : (ofIdem d ι idem).idem = idem :=
  (rfl)

@[simp]
theorem ofIdem_coeff (idem : X → S) : (ofIdem d ι idem).coeff = 0 :=
  (rfl)

/-! ### Morphisms -/

/-- The **morphisms** from `N` to `N'`: matrices `F` of coefficients with `F x x'` in
`ι (idem x) * A * ι (idem x')`, describing maps `N → A ⊗ N'` over the idempotents by
`x ↦ ∑ x', F x x' ⊗ x'`. -/
def morphisms (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X') :
    Submodule R (Matrix X X' A) where
  carrier := {F | ∀ x x', ι (N.idem x) * F x x' = F x x' ∧ F x x' * ι (N'.idem x') = F x x'}
  add_mem' {F G} hF hG x x' := by
    simp [mul_add, add_mul, (hF x x').1, (hF x x').2, (hG x x').1, (hG x x').2]
  zero_mem' := by simp
  smul_mem' r F hF x x' := by
    simp [(hF x x').1, (hF x x').2]

variable {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {N'' : TypeDStructure d ι X''}

@[simp]
theorem mem_morphisms_iff {F : Matrix X X' A} :
    F ∈ morphisms N N' ↔
      ∀ x x', ι (N.idem x) * F x x' = F x x' ∧ F x x' * ι (N'.idem x') = F x x' :=
  Iff.rfl

variable (N) in
/-- The coefficient matrix of a type `D` structure is a morphism from it to itself. -/
theorem coeff_mem_morphisms : N.coeff ∈ morphisms N N :=
  fun x y => ⟨N.idem_mul_coeff x y, N.coeff_mul_idem x y⟩

variable (N) in
/-- The **identity morphism**: the diagonal matrix of the idempotents of the generators. -/
def idMorphism [DecidableEq X] : Matrix X X A :=
  Matrix.diagonal fun x => ι (N.idem x)

theorem idMorphism_def [DecidableEq X] : N.idMorphism = Matrix.diagonal fun x => ι (N.idem x) :=
  (rfl)

@[simp]
theorem idMorphism_apply [DecidableEq X] (x y : X) :
    N.idMorphism x y = if x = y then ι (N.idem x) else 0 := by
  simp only [idMorphism, Matrix.diagonal_apply]

/-- Left multiplication by the source identity fixes a matrix exactly when the source
idempotents fix its rows. -/
theorem idMorphism_mul_eq_self_iff [DecidableEq X] {Y : Type*} {F : Matrix X Y A} :
    N.idMorphism * F = F ↔ ∀ x y, ι (N.idem x) * F x y = F x y := by
  simp only [← Matrix.ext_iff, idMorphism_def, Matrix.diagonal_mul]

/-- Right multiplication by the target identity fixes a matrix exactly when the target
idempotents fix its columns. -/
theorem mul_idMorphism_eq_self_iff [DecidableEq X'] {Y : Type*} {F : Matrix Y X' A} :
    F * N'.idMorphism = F ↔ ∀ y x', F y x' * ι (N'.idem x') = F y x' := by
  simp only [← Matrix.ext_iff, idMorphism_def, Matrix.mul_diagonal]

/-- A matrix is a morphism exactly when the identity morphisms of its source and target are
units for it on the left and on the right. -/
theorem mem_morphisms_iff_mul [DecidableEq X] [DecidableEq X'] {F : Matrix X X' A} :
    F ∈ morphisms N N' ↔ N.idMorphism * F = F ∧ F * N'.idMorphism = F := by
  simp only [mem_morphisms_iff, idMorphism_mul_eq_self_iff, mul_idMorphism_eq_self_iff,
    forall_and]

/-- The identity morphism is a left unit for morphisms. -/
theorem idMorphism_mul [DecidableEq X] {F : Matrix X X' A} (hF : F ∈ morphisms N N') :
    N.idMorphism * F = F :=
  idMorphism_mul_eq_self_iff.mpr fun x x' => (mem_morphisms_iff.mp hF x x').1

/-- The identity morphism is a right unit for morphisms. -/
theorem mul_idMorphism [DecidableEq X'] {F : Matrix X X' A} (hF : F ∈ morphisms N N') :
    F * N'.idMorphism = F :=
  mul_idMorphism_eq_self_iff.mpr fun x x' => (mem_morphisms_iff.mp hF x x').2

variable (N) in
/-- When the `ι s` are idempotents, the identity morphism is a morphism. -/
theorem idMorphism_mem_morphisms [DecidableEq X] (hι : ∀ s, IsIdempotentElem (ι s)) :
    N.idMorphism ∈ morphisms N N := by
  have h : N.idMorphism * N.idMorphism = N.idMorphism := by
    simp [idMorphism, Matrix.diagonal_mul_diagonal, (hι _).eq]
  exact mem_morphisms_iff_mul.mpr ⟨h, h⟩

/-- Morphisms compose by matrix multiplication. -/
theorem mul_mem_morphisms {F : Matrix X X' A} {G : Matrix X' X'' A} (hF : F ∈ morphisms N N')
    (hG : G ∈ morphisms N' N'') : F * G ∈ morphisms N N'' := by
  classical
  refine mem_morphisms_iff_mul.mpr ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, idMorphism_mul hF]
  · rw [Matrix.mul_assoc, mul_idMorphism hG]

variable (N N') in
/-- The **differential of morphisms** `∂F = d F + F * δ' + δ * F`, where `δ` and `δ'` are the
coefficient matrices of the source and the target. Its cycles are the homomorphisms of type `D`
structures. -/
def morphismDifferential : Matrix X X' A →ₗ[R] Matrix X X' A where
  toFun F := F.map d + F * N'.coeff + N.coeff * F
  map_add' F G := by
    ext x y
    simp only [Matrix.add_apply, Matrix.map_apply, map_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' r F := by
    ext x y
    simp [Matrix.smul_mul, Matrix.mul_smul]

theorem morphismDifferential_apply (F : Matrix X X' A) :
    morphismDifferential N N' F = F.map d + F * N'.coeff + N.coeff * F :=
  (rfl)

variable (N N') in
/-- The curvature `d C + C * C` of the block upper-triangular matrix `C = fromBlocks δ F 0 δ'` on
`X ⊕ X'` is the differential `∂F` of `F`, in the off-diagonal block. So `C` satisfies the type `D`
structure equation exactly when `F` is a cycle; it is then the coefficient matrix of the mapping
cone of `F`. -/
theorem map_fromBlocks_add_fromBlocks_mul_fromBlocks (F : Matrix X X' A) :
    (Matrix.fromBlocks N.coeff F 0 N'.coeff).map d +
        Matrix.fromBlocks N.coeff F 0 N'.coeff * Matrix.fromBlocks N.coeff F 0 N'.coeff =
      Matrix.fromBlocks 0 (morphismDifferential N N' F) 0 0 := by
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    morphismDifferential_apply]
  have h0 : (0 : Matrix X' X A).map d = 0 := Matrix.map_zero d (map_zero d)
  congr 1
  · simpa using N.map_coeff_add_coeff_mul_coeff
  · abel
  · simp [h0]
  · simpa using N'.map_coeff_add_coeff_mul_coeff

variable (N) in
/-- In characteristic two the structure equation reads `d δ = δ * δ`. -/
theorem map_coeff_eq_coeff_mul_coeff [CharP R 2] :
    N.coeff.map d = N.coeff * N.coeff :=
  (add_eq_zero_iff_eq_of_charTwo R).mp N.map_coeff_add_coeff_mul_coeff

variable (N) in
/-- When the differential vanishes on the coefficients, as over the matched summands with at most
one strand, the structure equation reads `δ * δ = 0`. -/
theorem coeff_mul_coeff_eq_zero_of_map_coeff_eq_zero (h : N.coeff.map d = 0) :
    N.coeff * N.coeff = 0 := by
  simpa [h] using N.map_coeff_add_coeff_mul_coeff

/-- **The morphism differential squares to zero.** -/
@[simp]
theorem morphismDifferential_morphismDifferential [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (F : Matrix X X' A) : morphismDifferential N N' (morphismDifferential N N' F) = 0 := by
  have h2 := add_self_eq_zero_of_charTwo (M := Matrix X X' A) R
  simp only [morphismDifferential_apply, Matrix.map_add _ (map_add d), hd.map_mul_matrix,
    hd.map_map_matrix, map_coeff_eq_coeff_mul_coeff, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  calc _ = (F.map d * N'.coeff + F.map d * N'.coeff) + (N.coeff * F.map d + N.coeff * F.map d) +
        (N.coeff * (F * N'.coeff) + N.coeff * (F * N'.coeff)) +
        (F * (N'.coeff * N'.coeff) + F * (N'.coeff * N'.coeff)) +
        (N.coeff * (N.coeff * F) + N.coeff * (N.coeff * F)) := by abel
    _ = 0 := by simp only [h2]

/-- **The Leibniz rule for composition of morphisms**: `∂(F * G) = ∂F * G + F * ∂G`. -/
theorem morphismDifferential_mul [CharP R 2] (hd : IsUngradedDGAlgebra d) (F : Matrix X X' A)
    (G : Matrix X' X'' A) :
    morphismDifferential N N'' (F * G) =
      morphismDifferential N N' F * G + F * morphismDifferential N' N'' G := by
  have h2 := add_self_eq_zero_of_charTwo (M := Matrix X X'' A) R
  simp only [morphismDifferential_apply, hd.map_mul_matrix, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  calc _ = F.map d * G + F * G.map d + F * (G * N''.coeff) + N.coeff * (F * G) +
        (F * (N'.coeff * G) + F * (N'.coeff * G)) := by rw [h2, add_zero]
    _ = _ := by abel

variable (N) in
/-- When the `ι s` are cycles, the entrywise differential of the identity morphism vanishes. -/
@[simp]
theorem map_idMorphism [DecidableEq X] (hι : ∀ s, d (ι s) = 0) : N.idMorphism.map d = 0 := by
  simp [idMorphism, Matrix.diagonal_map, hι]

variable (N) in
/-- When the `ι s` are cycles, the identity morphism is a cycle: it is a homomorphism. -/
@[simp]
theorem morphismDifferential_idMorphism [CharP R 2] [DecidableEq X] (hι : ∀ s, d (ι s) = 0) :
    morphismDifferential N N N.idMorphism = 0 := by
  simp [morphismDifferential_apply, map_idMorphism N hι, idMorphism_mul (coeff_mem_morphisms N),
    mul_idMorphism (coeff_mem_morphisms N), add_self_eq_zero_of_charTwo R]

/-- When the `ι s` are cycles, the entrywise differential of a morphism is a morphism. -/
theorem map_mem_morphisms (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    {F : Matrix X X' A} (hF : F ∈ morphisms N N') : F.map d ∈ morphisms N N' := by
  classical
  refine mem_morphisms_iff_mul.mpr ⟨?_, ?_⟩
  · have h := hd.map_mul_matrix N.idMorphism F
    rwa [idMorphism_mul hF, map_idMorphism N hι, Matrix.zero_mul, zero_add, eq_comm] at h
  · have h := hd.map_mul_matrix F N'.idMorphism
    rwa [mul_idMorphism hF, map_idMorphism N' hι, Matrix.mul_zero, add_zero, eq_comm] at h

/-- When the `ι s` are cycles, the differential of a morphism is a morphism. -/
theorem morphismDifferential_mem_morphisms (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    {F : Matrix X X' A} (hF : F ∈ morphisms N N') :
    morphismDifferential N N' F ∈ morphisms N N' :=
  add_mem (add_mem (map_mem_morphisms hd hι hF) (mul_mem_morphisms hF (coeff_mem_morphisms N')))
    (mul_mem_morphisms (coeff_mem_morphisms N) hF)

/-- **A left inverse of a cycle is a cycle when the other composite is.** Suppose that `P` from `N`
to `N'` is a cycle, that `F * P` is the identity of `N'` and that `P * F` is a cycle, for instance
because it is homotopic to the identity. Then `F` is a cycle: `P * ∂F = ∂(P * F) = 0`, so
`∂F = F * P * ∂F = 0`. -/
theorem morphismDifferential_eq_zero_of_mul_eq_idMorphism [CharP R 2] [DecidableEq X']
    (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0) {F : Matrix X' X A}
    (hF : F ∈ morphisms N' N) {P : Matrix X X' A} (hdP : morphismDifferential N N' P = 0)
    (hFP : F * P = N'.idMorphism) (hdPF : morphismDifferential N N (P * F) = 0) :
    morphismDifferential N' N F = 0 := by
  have hPdF : P * morphismDifferential N' N F = 0 := by
    rw [← hdPF, morphismDifferential_mul hd, hdP, Matrix.zero_mul, zero_add]
  rw [← idMorphism_mul (morphismDifferential_mem_morphisms hd hι hF), ← hFP, Matrix.mul_assoc, hPdF,
    Matrix.mul_zero]

/-! ### Unit idempotents -/

/-- Assign the unit idempotent to every generator, preserving the coefficient matrix.
Every matrix between structures of this form is a morphism, so any cycle admits a mapping cone
with the same diagonal coefficient blocks. -/
def withUnitIdem (N : TypeDStructure d ι X) : TypeDStructure d (fun _ : Unit => 1) X where
  idem _ := ()
  coeff := N.coeff
  idem_mul_coeff _ _ := one_mul _
  coeff_mul_idem _ _ := mul_one _
  map_coeff_add_coeff_mul_coeff := N.map_coeff_add_coeff_mul_coeff

@[simp]
theorem withUnitIdem_coeff (N : TypeDStructure d ι X) :
    N.withUnitIdem.coeff = N.coeff :=
  (rfl)

/-- With unit idempotents on both sides every matrix is a morphism. -/
theorem mem_morphisms_withUnitIdem {T : Type*} {κ : T → A}
    (N : TypeDStructure d ι X) (N' : TypeDStructure d κ X') (F : Matrix X X' A) :
    F ∈ morphisms N.withUnitIdem N'.withUnitIdem :=
  mem_morphisms_iff.mpr fun _ _ => ⟨one_mul _, mul_one _⟩

/-- Replacing the idempotents by the unit preserves the differential on matrices. -/
@[simp]
theorem morphismDifferential_withUnitIdem (N : TypeDStructure d ι X)
    (N' : TypeDStructure d ι X') :
    morphismDifferential N.withUnitIdem N'.withUnitIdem = morphismDifferential N N' := by
  refine LinearMap.ext fun F => ?_
  rw [morphismDifferential_apply, morphismDifferential_apply, withUnitIdem_coeff,
    withUnitIdem_coeff]

/-! ### Mapping cones -/

variable (N N') in
/-- The **mapping cone** of a homomorphism `F` from `N` to `N'`: the type `D` structure on the
generators `X ⊕ X'` with the idempotents of `N` and of `N'` and the block upper-triangular
coefficient matrix `fromBlocks δ F 0 δ'`. It satisfies the structure equation because `F` is a
cycle (`TauCeti.TypeDStructure.map_fromBlocks_add_fromBlocks_mul_fromBlocks`). -/
def cone (F : Matrix X X' A) (hF : F ∈ morphisms N N') (hF' : morphismDifferential N N' F = 0) :
    TypeDStructure d ι (X ⊕ X') where
  idem := Sum.elim N.idem N'.idem
  coeff := Matrix.fromBlocks N.coeff F 0 N'.coeff
  idem_mul_coeff a b := by
    rcases a with x | x <;> rcases b with y | y
    · exact N.idem_mul_coeff x y
    · exact (hF x y).1
    · simp
    · exact N'.idem_mul_coeff x y
  coeff_mul_idem a b := by
    rcases a with x | x <;> rcases b with y | y
    · exact N.coeff_mul_idem x y
    · exact (hF x y).2
    · simp
    · exact N'.coeff_mul_idem x y
  map_coeff_add_coeff_mul_coeff := by
    rw [map_fromBlocks_add_fromBlocks_mul_fromBlocks, hF', Matrix.fromBlocks_zero]

section Cone

variable {F : Matrix X X' A} {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0}

@[simp]
theorem cone_idem : (cone N N' F hF hF').idem = Sum.elim N.idem N'.idem :=
  (rfl)

@[simp]
theorem cone_coeff : (cone N N' F hF hF').coeff = Matrix.fromBlocks N.coeff F 0 N'.coeff :=
  (rfl)

/-- The differential of a morphism `fromCols G H` from `N''` to the mapping cone of `F`, with
components `G` to `N` and `H` to `N'`: its components are `∂G` and `G * F + ∂H`. -/
theorem morphismDifferential_cone_fromCols (G : Matrix X'' X A) (H : Matrix X'' X' A) :
    morphismDifferential N'' (cone N N' F hF hF') (Matrix.fromCols G H) =
      Matrix.fromCols (morphismDifferential N'' N G) (G * F + morphismDifferential N'' N' H) := by
  simp only [morphismDifferential_apply, cone_coeff, Matrix.fromCols_map,
    Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.mul_zero, add_zero]
  ext x (y | y)
  · simp only [Matrix.add_apply, Matrix.fromCols_apply_inl]
  · simp only [Matrix.add_apply, Matrix.fromCols_apply_inr]
    abel

/-- The differential of a morphism `fromBlocks K₁₁ K₁₂ K₂₁ K₂₂` from the mapping cone of `F` to
itself: its diagonal blocks are `∂K₁₁ + F * K₂₁` and `∂K₂₂ + K₂₁ * F`, and its off-diagonal blocks
are `∂K₁₂ + K₁₁ * F + F * K₂₂` and `∂K₂₁`. -/
theorem morphismDifferential_cone_fromBlocks (K₁₁ : Matrix X X A) (K₁₂ : Matrix X X' A)
    (K₂₁ : Matrix X' X A) (K₂₂ : Matrix X' X' A) :
    morphismDifferential (cone N N' F hF hF') (cone N N' F hF hF')
        (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂) =
      Matrix.fromBlocks (morphismDifferential N N K₁₁ + F * K₂₁)
        (morphismDifferential N N' K₁₂ + K₁₁ * F + F * K₂₂) (morphismDifferential N' N K₂₁)
        (morphismDifferential N' N' K₂₂ + K₂₁ * F) := by
  simp only [morphismDifferential_apply, cone_coeff, Matrix.fromBlocks_map,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add]
  congr 1 <;> abel

/-- The identity morphism of the mapping cone is block diagonal, with the identity morphisms of
`N` and `N'` as its blocks. -/
@[simp]
theorem idMorphism_cone [DecidableEq X] [DecidableEq X'] :
    (cone N N' F hF hF').idMorphism = Matrix.fromBlocks N.idMorphism 0 0 N'.idMorphism := by
  rw [idMorphism_def, idMorphism_def, idMorphism_def, Matrix.fromBlocks_diagonal, cone_idem]
  congr 1
  ext (x | x)
  · simp only [Sum.elim_inl]
  · simp only [Sum.elim_inr]

/-- The mapping cone of a homomorphism between type `D` structures whose coefficients strictly
increase heights `h` and `h'` has coefficients strictly increasing the height that is `h` on `N`
and `h'` shifted above every value of `h` on `N'`. -/
theorem lt_of_cone_coeff_ne_zero {h : X → ℕ} {h' : X' → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y)
    (a b : X ⊕ X') (hab : (cone N N' F hF hF').coeff a b ≠ 0) :
    Sum.elim h (fun y => h' y + (Finset.univ.sup h + 1)) a <
      Sum.elim h (fun y => h' y + (Finset.univ.sup h + 1)) b := by
  rw [cone_coeff] at hab
  rcases a with x | x <;> rcases b with y | y
  · exact hh x y hab
  · have := Finset.le_sup (f := h) (Finset.mem_univ x)
    simp only [Sum.elim_inl, Sum.elim_inr]
    omega
  · simp at hab
  · simpa using hh' x y hab

end Cone

/-! ### Restriction to generators closed under the structure map -/

section Restrict

variable (N) (p : X → Prop) [DecidablePred p]

/-- The **restriction** of a type `D` structure `N` to the generators satisfying `p`, when no
coefficient of `N` leads from a generator satisfying `p` to one that does not: the generators
`{x // p x}` span a type `D` structure with the idempotents and coefficients of `N`. The structure
equation survives because the matrix products of `N` from such a generator to another only pass
through generators satisfying `p`. -/
def restrict (hp : ∀ x y, p x → ¬p y → N.coeff x y = 0) : TypeDStructure d ι {x // p x} where
  idem x := N.idem x
  coeff := N.coeff.submatrix Subtype.val Subtype.val
  idem_mul_coeff x y := N.idem_mul_coeff x y
  coeff_mul_idem x y := N.coeff_mul_idem x y
  map_coeff_add_coeff_mul_coeff := by
    ext x z
    have h : (N.coeff.map d + N.coeff * N.coeff) x z = 0 := by
      rw [N.map_coeff_add_coeff_mul_coeff, Matrix.zero_apply]
    -- The terms of `δ * δ` through generators not satisfying `p` vanish.
    have hout : ∑ y : {y // ¬p y}, N.coeff x y * N.coeff y z = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [hp x y x.property y.property, zero_mul]
    rw [Matrix.add_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype p, hout,
      add_zero] at h
    simpa only [Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.zero_apply]
      using h

variable {p} {hp : ∀ x y, p x → ¬p y → N.coeff x y = 0}

@[simp]
theorem restrict_idem (x : {x // p x}) : (N.restrict p hp).idem x = N.idem x :=
  (rfl)

@[simp]
theorem restrict_coeff (x y : {x // p x}) : (N.restrict p hp).coeff x y = N.coeff x y :=
  (rfl)

/-- The identity morphism of the restriction is the identity morphism of `N` on the generators
satisfying `p`. -/
theorem submatrix_idMorphism [DecidableEq X] :
    N.idMorphism.submatrix Subtype.val Subtype.val = (N.restrict p hp).idMorphism := by
  ext x y
  simp only [Matrix.submatrix_apply, idMorphism_apply, restrict_idem, Subtype.ext_iff]

variable {N} in
/-- **Restriction of morphisms.** The restriction of a morphism `F` from `N` to `N'` to the
generators satisfying `p` and `p'` is a morphism from the restriction of `N` to that of `N'`. -/
theorem submatrix_mem_morphisms {p' : X' → Prop} [DecidablePred p']
    {hp' : ∀ x y, p' x → ¬p' y → N'.coeff x y = 0} {F : Matrix X X' A}
    (hF : F ∈ morphisms N N') :
    F.submatrix Subtype.val Subtype.val ∈ morphisms (N.restrict p hp) (N'.restrict p' hp') :=
  mem_morphisms_iff.mpr fun x x' => by
    simpa only [Matrix.submatrix_apply, restrict_idem] using mem_morphisms_iff.mp hF x x'

/-- **Restriction commutes with the differential of morphisms.** Let `N` and `N'` be restricted to
the generators satisfying `p` and `p'`, and let `F` be a matrix from `N` to `N'` with no
coefficient from a generator satisfying `p` to one that does not satisfy `p'`. Then the
differential of the restriction of `F` is the restriction of `∂F`: the products in
`∂F = d F + F * δ' + δ * F` from a generator satisfying `p` to one satisfying `p'` only pass
through generators satisfying `p` or `p'`. -/
theorem morphismDifferential_submatrix {p' : X' → Prop} [DecidablePred p']
    {hp' : ∀ x y, p' x → ¬p' y → N'.coeff x y = 0} {F : Matrix X X' A}
    (hF : ∀ x x', p x → ¬p' x' → F x x' = 0) :
    morphismDifferential (N.restrict p hp) (N'.restrict p' hp')
        (F.submatrix Subtype.val Subtype.val) =
      (morphismDifferential N N' F).submatrix Subtype.val Subtype.val := by
  have hcoeff : (N.restrict p hp).coeff = N.coeff.submatrix Subtype.val Subtype.val :=
    Matrix.ext (restrict_coeff N)
  have hcoeff' : (N'.restrict p' hp').coeff = N'.coeff.submatrix Subtype.val Subtype.val :=
    Matrix.ext (restrict_coeff N')
  -- The products only pass through generators satisfying `p'`, respectively `p`.
  have hmul' := Matrix.submatrix_val_mul_of_forall F N'.coeff
    (Subtype.val : {x' // p' x'} → X') hF
  have hmul := Matrix.submatrix_val_mul_of_forall N.coeff F
    (Subtype.val : {x' // p' x'} → X') hp
  rw [morphismDifferential_apply, morphismDifferential_apply, hcoeff, hcoeff', ← hmul', ← hmul,
    ← Matrix.submatrix_map]
  simp only [Matrix.submatrix_add, Pi.add_apply]

end Restrict

/-! ### Relabelling the generators -/

section Reindex

variable (N) (e : X ≃ X')

/-- The type `D` structure `N` with its generators relabelled along an equivalence `e : X ≃ X'`:
the generator `x'` has the idempotent and the coefficients of `e.symm x'`. -/
def reindex : TypeDStructure d ι X' where
  idem := N.idem ∘ e.symm
  coeff := Matrix.reindex e e N.coeff
  idem_mul_coeff x y := N.idem_mul_coeff (e.symm x) (e.symm y)
  coeff_mul_idem x y := N.coeff_mul_idem (e.symm x) (e.symm y)
  map_coeff_add_coeff_mul_coeff := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv N.coeff N.coeff _ e.symm,
      ← Matrix.submatrix_map]
    ext x y
    simpa using congrFun (congrFun N.map_coeff_add_coeff_mul_coeff (e.symm x)) (e.symm y)

@[simp]
theorem reindex_idem (x : X') : (N.reindex e).idem x = N.idem (e.symm x) :=
  (rfl)

@[simp]
theorem reindex_coeff (x y : X') : (N.reindex e).coeff x y = N.coeff (e.symm x) (e.symm y) :=
  (rfl)

/-- The coefficient matrix of the relabelled structure is the relabelled coefficient matrix. -/
theorem coeff_reindex : (N.reindex e).coeff = Matrix.reindex e e N.coeff :=
  (rfl)

/-- Relabelling along the identity does nothing. -/
@[simp]
theorem reindex_refl : N.reindex (Equiv.refl X) = N := by
  ext <;> simp

/-- The identity morphism of the relabelled structure is the relabelled identity morphism. -/
theorem idMorphism_reindex [DecidableEq X] [DecidableEq X'] :
    (N.reindex e).idMorphism = Matrix.reindex e e N.idMorphism := by
  ext x y
  simp only [idMorphism_apply, reindex_idem, Matrix.reindex_apply, Matrix.submatrix_apply,
    e.symm.injective.eq_iff]

variable {N} {Z Z' : Type*} [Fintype Z] [Fintype Z'] {N₁ : TypeDStructure d ι Z}

/-- **Relabelling morphisms.** A matrix `F` is a morphism from `N` to `N₁` exactly when its
relabelling along `e` and `e₁` is a morphism between the relabelled structures. -/
theorem reindex_mem_morphisms_reindex_iff (e₁ : Z ≃ Z') {F : Matrix X Z A} :
    Matrix.reindex e e₁ F ∈ morphisms (N.reindex e) (N₁.reindex e₁) ↔ F ∈ morphisms N N₁ := by
  simp only [mem_morphisms_iff, Matrix.reindex_apply, Matrix.submatrix_apply, reindex_idem]
  exact ⟨fun h x z => by simpa using h (e x) (e₁ z), fun h x z => h (e.symm x) (e₁.symm z)⟩

variable (N₁) in
/-- **Relabelling commutes with the differential of morphisms**: the differential of the
relabelling of `F` is the relabelling of `∂F`. -/
theorem morphismDifferential_reindex (e₁ : Z ≃ Z') (F : Matrix X Z A) :
    morphismDifferential (N.reindex e) (N₁.reindex e₁) (Matrix.reindex e e₁ F) =
      Matrix.reindex e e₁ (morphismDifferential N N₁ F) := by
  simp only [morphismDifferential_apply, coeff_reindex, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.submatrix_map, Matrix.submatrix_add, Pi.add_apply]

end Reindex

/-! ### Deformation retractions -/

section DeformationRetract

/-- A **deformation retraction** of `N'` onto `N`, exhibiting `N` as a deformation retract of `N'`:
cycles `hom` from `N` to `N'` and `inv` back with `hom * inv = 1`, and a morphism `homotopy` from
`N'` to itself with `∂ homotopy = inv * hom + 1`. In particular `hom` is a homotopy equivalence with
homotopy inverse `inv`. -/
structure DeformationRetract [DecidableEq X] [DecidableEq X'] (N : TypeDStructure d ι X)
    (N' : TypeDStructure d ι X') where
  /-- The morphism from `N` to `N'`. -/
  hom : Matrix X X' A
  /-- `hom` is a morphism from `N` to `N'`. -/
  hom_mem : hom ∈ morphisms N N'
  /-- The morphism from `N'` back to `N`. -/
  inv : Matrix X' X A
  /-- `inv` is a morphism from `N'` to `N`. -/
  inv_mem : inv ∈ morphisms N' N
  /-- `hom` is a cycle. -/
  morphismDifferential_hom : morphismDifferential N N' hom = 0
  /-- `inv` is a cycle. -/
  morphismDifferential_inv : morphismDifferential N' N inv = 0
  /-- `hom * inv` is the identity of `N`. -/
  hom_mul_inv : hom * inv = N.idMorphism
  /-- The homotopy from `inv * hom` to the identity of `N'`. -/
  homotopy : Matrix X' X' A
  /-- `homotopy` is a morphism from `N'` to itself. -/
  homotopy_mem : homotopy ∈ morphisms N' N'
  /-- `∂ homotopy = inv * hom + 1`. -/
  morphismDifferential_homotopy :
    morphismDifferential N' N' homotopy = inv * hom + N'.idMorphism

namespace DeformationRetract

variable (N) in
/-- The identity deformation retraction of `N`, with the zero homotopy, when the `ι s` are
idempotent cycles. -/
def refl [CharP R 2] [DecidableEq X] (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) : DeformationRetract N N where
  hom := N.idMorphism
  hom_mem := idMorphism_mem_morphisms N hidem
  inv := N.idMorphism
  inv_mem := idMorphism_mem_morphisms N hidem
  morphismDifferential_hom := morphismDifferential_idMorphism N hι
  morphismDifferential_inv := morphismDifferential_idMorphism N hι
  hom_mul_inv := idMorphism_mul (idMorphism_mem_morphisms N hidem)
  homotopy := 0
  homotopy_mem := zero_mem _
  morphismDifferential_homotopy := by
    rw [map_zero, idMorphism_mul (idMorphism_mem_morphisms N hidem),
      add_self_eq_zero_of_charTwo R]

variable (N) in
@[simp]
theorem refl_hom [CharP R 2] [DecidableEq X] (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) : (refl N hidem hι).hom = N.idMorphism := (rfl)

variable (N) in
@[simp]
theorem refl_inv [CharP R 2] [DecidableEq X] (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) : (refl N hidem hι).inv = N.idMorphism := (rfl)

variable (N) in
@[simp]
theorem refl_homotopy [CharP R 2] [DecidableEq X] (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) : (refl N hidem hι).homotopy = 0 := (rfl)

/-- The composite of deformation retractions `f` of `N'` onto `N` and `g` of `N''` onto `N'`, with
the homotopy `g.inv * f.homotopy * g.hom + g.homotopy`. -/
def trans [CharP R 2] [DecidableEq X] [DecidableEq X'] [DecidableEq X'']
    (hd : IsUngradedDGAlgebra d) (f : DeformationRetract N N') (g : DeformationRetract N' N'') :
    DeformationRetract N N'' where
  hom := f.hom * g.hom
  hom_mem := mul_mem_morphisms f.hom_mem g.hom_mem
  inv := g.inv * f.inv
  inv_mem := mul_mem_morphisms g.inv_mem f.inv_mem
  morphismDifferential_hom := by
    rw [morphismDifferential_mul (N' := N') hd, f.morphismDifferential_hom,
      g.morphismDifferential_hom, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  morphismDifferential_inv := by
    rw [morphismDifferential_mul (N' := N') hd, f.morphismDifferential_inv,
      g.morphismDifferential_inv, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  hom_mul_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.hom, g.hom_mul_inv, idMorphism_mul f.inv_mem,
      f.hom_mul_inv]
  homotopy := g.inv * f.homotopy * g.hom + g.homotopy
  homotopy_mem :=
    add_mem (mul_mem_morphisms (mul_mem_morphisms g.inv_mem f.homotopy_mem) g.hom_mem)
      g.homotopy_mem
  morphismDifferential_homotopy := by
    rw [map_add, morphismDifferential_mul (N' := N') hd, morphismDifferential_mul (N' := N') hd,
      g.morphismDifferential_inv, f.morphismDifferential_homotopy, g.morphismDifferential_hom,
      g.morphismDifferential_homotopy, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero,
      Matrix.mul_add, Matrix.add_mul, mul_idMorphism g.inv_mem, add_assoc,
      ← add_assoc (g.inv * g.hom), add_self_eq_zero_of_charTwo R, zero_add]
    simp only [Matrix.mul_assoc]

@[simp]
theorem trans_hom [CharP R 2] [DecidableEq X] [DecidableEq X'] [DecidableEq X'']
    (hd : IsUngradedDGAlgebra d) (f : DeformationRetract N N') (g : DeformationRetract N' N'') :
    (f.trans hd g).hom = f.hom * g.hom := (rfl)

@[simp]
theorem trans_inv [CharP R 2] [DecidableEq X] [DecidableEq X'] [DecidableEq X'']
    (hd : IsUngradedDGAlgebra d) (f : DeformationRetract N N') (g : DeformationRetract N' N'') :
    (f.trans hd g).inv = g.inv * f.inv := (rfl)

@[simp]
theorem trans_homotopy [CharP R 2] [DecidableEq X] [DecidableEq X'] [DecidableEq X'']
    (hd : IsUngradedDGAlgebra d) (f : DeformationRetract N N') (g : DeformationRetract N' N'') :
    (f.trans hd g).homotopy = g.inv * f.homotopy * g.hom + g.homotopy :=
  (rfl)

/-- **Relabelling preserves deformation retractions**: relabelling the morphisms and the homotopy of
a deformation retraction `f` of `N'` onto `N` along `e` gives one of `N'.reindex e` onto `N`. -/
def reindex [DecidableEq X] [DecidableEq X'] [DecidableEq X''] (f : DeformationRetract N N')
    (e : X' ≃ X'') : DeformationRetract N (N'.reindex e) where
  hom := Matrix.reindex (.refl X) e f.hom
  hom_mem := by
    simpa using (reindex_mem_morphisms_reindex_iff (N := N) (.refl X) e).2 f.hom_mem
  inv := Matrix.reindex e (.refl X) f.inv
  inv_mem := by
    simpa using (reindex_mem_morphisms_reindex_iff (N := N') e (.refl X)).2 f.inv_mem
  morphismDifferential_hom := by
    have h := morphismDifferential_reindex (N := N) (.refl X) N' e f.hom
    rw [reindex_refl] at h
    rw [h, f.morphismDifferential_hom]
    simp
  morphismDifferential_inv := by
    have h := morphismDifferential_reindex (N := N') e N (.refl X) f.inv
    rw [reindex_refl] at h
    rw [h, f.morphismDifferential_inv]
    simp
  hom_mul_inv := by
    simpa [Matrix.submatrix_mul_equiv] using f.hom_mul_inv
  homotopy := Matrix.reindex e e f.homotopy
  homotopy_mem := (reindex_mem_morphisms_reindex_iff e e).2 f.homotopy_mem
  morphismDifferential_homotopy := by
    rw [morphismDifferential_reindex, f.morphismDifferential_homotopy, idMorphism_reindex]
    ext x y
    simp [Matrix.mul_apply]

@[simp]
theorem reindex_hom [DecidableEq X] [DecidableEq X'] [DecidableEq X''] (f : DeformationRetract N N')
    (e : X' ≃ X'') : (f.reindex e).hom = Matrix.reindex (.refl X) e f.hom :=
  (rfl)

@[simp]
theorem reindex_inv [DecidableEq X] [DecidableEq X'] [DecidableEq X''] (f : DeformationRetract N N')
    (e : X' ≃ X'') : (f.reindex e).inv = Matrix.reindex e (.refl X) f.inv :=
  (rfl)

@[simp]
theorem reindex_homotopy [DecidableEq X] [DecidableEq X'] [DecidableEq X'']
    (f : DeformationRetract N N') (e : X' ≃ X'') :
    (f.reindex e).homotopy = Matrix.reindex e e f.homotopy :=
  (rfl)

end DeformationRetract

end DeformationRetract

/-! ### The box tensor product -/

section BoxTensor

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

variable (N M) in
/-- The **box tensor product** `M ⊗ N` over the idempotents of a right `A`-module `M` with a type
`D` structure `N`, as the submodule of row vectors `φ : X → M`, standing for `∑ x, φ x ⊗ x`, with
`φ x * ι (idem x) = φ x`. -/
def boxTensor : Submodule R (X → M) where
  carrier := {φ | ∀ x, op (ι (N.idem x)) • φ x = φ x}
  add_mem' {φ ψ} hφ hψ x := by simp [hφ x, hψ x]
  zero_mem' := by simp
  smul_mem' r φ hφ x := by
    simp only [Pi.smul_apply]
    rw [← smul_comm r, hφ x]

@[simp]
theorem mem_boxTensor_iff {φ : X → M} :
    φ ∈ N.boxTensor M ↔ ∀ x, op (ι (N.idem x)) • φ x = φ x :=
  Iff.rfl

/-- `M ⊗ N` is the submodule of row vectors fixed by the identity morphism. -/
theorem mem_boxTensor_iff_continuationMap_idMorphism [DecidableEq X] {φ : X → M} :
    φ ∈ N.boxTensor M ↔ continuationMap R M N.idMorphism φ = φ := by
  simp only [mem_boxTensor_iff, funext_iff, continuationMap_apply (R := R) (M := M) N.idMorphism,
    idMorphism_apply, apply_ite op, op_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The identity morphism acts as the identity on `M ⊗ N`. -/
@[simp]
theorem continuationMap_idMorphism [DecidableEq X] {φ : X → M} (hφ : φ ∈ N.boxTensor M) :
    continuationMap R M N.idMorphism φ = φ :=
  mem_boxTensor_iff_continuationMap_idMorphism.mp hφ

/-- A morphism `F` from `N` to `N'` sends row vectors into `M ⊗ N'`. -/
theorem continuationMap_mem_boxTensor {F : Matrix X X' A} (hF : F ∈ morphisms N N')
    (φ : X → M) : continuationMap R M F φ ∈ N'.boxTensor M := by
  intro z
  simp only [continuationMap_apply (R := R) (M := M) F, Finset.smul_sum, ← mul_smul, ← op_mul,
    ((hF _ z).2)]

variable (N) in
/-- The **differential of the box tensor product** `M ⊠ N`, on row vectors `φ : X → M`:
`∂ φ = dM φ + φ ⬝ δ`, that is `∂ (m ⊗ x) = dM m ⊗ x + ∑ y, m * coeff x y ⊗ y`. -/
noncomputable def boxDifferential (dM : M →ₗ[R] M) : (X → M) →ₗ[R] (X → M) :=
  dM.compLeft X + continuationMap R M N.coeff

theorem boxDifferential_apply (dM : M →ₗ[R] M) (φ : X → M) :
    N.boxDifferential dM φ = (fun x => dM (φ x)) + continuationMap R M N.coeff φ :=
  (rfl)

omit [Fintype X'] in
/-- The box differential of `A ⊠ N` on the row of a matrix `G` at `x` is the row at `x` of
`d G + G * δ`. -/
theorem boxDifferential_row (G : Matrix X' X A) (x : X') :
    N.boxDifferential d (G x) = (G.map d + G * N.coeff) x := by
  funext y
  simp [boxDifferential_apply, continuationMap_apply (R := R) (M := A) N.coeff, Matrix.mul_apply]

/-- The row of the morphism differential `∂K = d K + K * δ' + δ * K` at `x` is the box
differential of the row `K x` plus the row of `δ * K` at `x`. -/
theorem morphismDifferential_row (K : Matrix X X' A) (x : X) :
    morphismDifferential N N' K x = N'.boxDifferential d (K x) + (N.coeff * K) x := by
  rw [boxDifferential_row, morphismDifferential_apply]
  funext y
  simp only [Matrix.add_apply, Pi.add_apply]

/-- **The box tensor differential squares to zero.** This uses only the structure equation of `N`
and the axioms of the differential module `M`. -/
@[simp]
theorem boxDifferential_boxDifferential [CharP R 2] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (φ : X → M) :
    N.boxDifferential dM (N.boxDifferential dM φ) = 0 := by
  have h := congrArg (fun F => continuationMap R M F φ) N.map_coeff_add_coeff_mul_coeff
  simp only [continuationMap_add, continuationMap_matMul, continuationMap_zero,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  ext z
  have hz := congrFun h z
  simp only [Pi.add_apply, Pi.zero_apply] at hz
  simp only [boxDifferential_apply, map_add, Pi.add_apply, hM.map_map, hM.map_continuationMap,
    Pi.zero_apply]
  calc _ = (continuationMap R M N.coeff (fun x => dM (φ x)) z +
        continuationMap R M N.coeff (fun x => dM (φ x)) z) +
        (continuationMap R M (N.coeff.map d) φ z +
          continuationMap R M N.coeff (continuationMap R M N.coeff φ) z) := by
        abel
    _ = 0 := by rw [add_self_eq_zero_of_charTwo R, hz, add_zero]

/-- When the `ι s` are cycles, the box tensor differential preserves `M ⊗ N`. -/
theorem boxDifferential_mem_boxTensor (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) {φ : X → M} (hφ : φ ∈ N.boxTensor M) :
    N.boxDifferential dM φ ∈ N.boxTensor M := by
  rw [boxDifferential_apply]
  refine add_mem (fun x => ?_) (continuationMap_mem_boxTensor (coeff_mem_morphisms N) φ)
  have h := hM.map_smul (ι (N.idem x)) (φ x)
  rwa [hφ x, hι, op_zero, zero_smul, add_zero, eq_comm] at h

variable (N) in
/-- The box tensor differential restricted to `M ⊗ N`, when the `ι s` are cycles. -/
noncomputable def boxTensorDifferential (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) : N.boxTensor M →ₗ[R] N.boxTensor M :=
  (N.boxDifferential dM).restrict fun _ hφ => N.boxDifferential_mem_boxTensor hι hM hφ

@[simp]
theorem coe_boxTensorDifferential_apply (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (φ : N.boxTensor M) :
    (N.boxTensorDifferential hι hM φ : X → M) = N.boxDifferential dM φ :=
  (rfl)

/-- The differential of `M ⊠ N` squares to zero on `M ⊗ N`. -/
@[simp]
theorem boxTensorDifferential_boxTensorDifferential [CharP R 2] (hι : ∀ s, d (ι s) = 0)
    {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM) (φ : N.boxTensor M) :
    N.boxTensorDifferential hι hM (N.boxTensorDifferential hι hM φ) = 0 := by
  ext1
  simp [hM]

variable (N M) in
/-- The **projection onto the box tensor product** `M ⊗ N` of the row vectors `X → M`, when the
`ι s` are idempotents: `φ ↦ (x ↦ φ x * ι (idem x))`. It is the action of the identity morphism on
all row vectors, and it exhibits `M ⊗ N` as a direct summand of `X → M`. -/
noncomputable def boxTensorProj (hidem : ∀ s, IsIdempotentElem (ι s)) :
    (X → M) →ₗ[R] N.boxTensor M :=
  letI := Classical.decEq X
  (continuationMap R M N.idMorphism).codRestrict (N.boxTensor M)
    (continuationMap_mem_boxTensor (idMorphism_mem_morphisms N hidem))

/-- The projection onto `M ⊗ N` is the action of the identity morphism on row vectors. -/
theorem coe_boxTensorProj_eq_continuationMap [DecidableEq X]
    (hidem : ∀ s, IsIdempotentElem (ι s)) (φ : X → M) :
    (N.boxTensorProj M hidem φ : X → M) = continuationMap R M N.idMorphism φ := by
  obtain rfl : ‹DecidableEq X› = Classical.decEq X := Subsingleton.elim _ _
  rfl

@[simp]
theorem coe_boxTensorProj_apply (hidem : ∀ s, IsIdempotentElem (ι s)) (φ : X → M) :
    (N.boxTensorProj M hidem φ : X → M) = fun x => op (ι (N.idem x)) • φ x := by
  classical
  funext x
  rw [coe_boxTensorProj_eq_continuationMap, idMorphism_def, continuationMap_diagonal]

/-- The projection restricts to the identity on `M ⊗ N`. -/
@[simp]
theorem boxTensorProj_coe (hidem : ∀ s, IsIdempotentElem (ι s)) (φ : N.boxTensor M) :
    N.boxTensorProj M hidem φ = φ := by
  classical
  exact Subtype.ext <| (coe_boxTensorProj_eq_continuationMap hidem _).trans
    (continuationMap_idMorphism φ.property)

section BoxTensorMap

open LinearMap

variable {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M']
  [SMulCommClass R Aᵐᵒᵖ M'] [AddCommGroup M''] [Module R M''] [Module Aᵐᵒᵖ M'']
  [SMulCommClass R Aᵐᵒᵖ M'']

variable (N) in
/-- The map `f ⊠ 1 : M ⊠ N → M' ⊠ N` induced by an equivariant map `f : M → M'`, acting on row
vectors entrywise: `(f ⊠ 1) φ = f ∘ φ`, that is `(f ⊠ 1) (m ⊗ x) = f m ⊗ x`. -/
def boxTensorMap (f : M →ₗ[R] M') (hf : ∀ (a : A) m, f (op a • m) = op a • f m) :
    N.boxTensor M →ₗ[R] N.boxTensor M' :=
  (f.compLeft X).restrict fun φ hφ => mem_boxTensor_iff.mpr fun x => by
    rw [compLeft_apply, Function.comp_apply, ← hf, mem_boxTensor_iff.mp hφ x]

@[simp]
theorem coe_boxTensorMap_apply (f : M →ₗ[R] M') (hf : ∀ (a : A) m, f (op a • m) = op a • f m)
    (φ : N.boxTensor M) :
    (N.boxTensorMap f hf φ : X → M') = fun x => f ((φ : X → M) x) :=
  (rfl)

/-- The projection onto the box tensor product is natural in the module: `f ⊠ 1` of the projection
of a row vector `φ` is the projection of `f ∘ φ`. -/
theorem boxTensorMap_boxTensorProj (hidem : ∀ s, IsIdempotentElem (ι s)) (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (φ : X → M) :
    N.boxTensorMap f hf (N.boxTensorProj M hidem φ) = N.boxTensorProj M' hidem (f ∘ φ) := by
  ext x
  simp [hf]

variable (N) in
/-- The identity of `M` induces the identity of `M ⊠ N`. -/
@[simp]
theorem boxTensorMap_id :
    N.boxTensorMap (LinearMap.id : M →ₗ[R] M) (fun _ _ => rfl) = LinearMap.id :=
  (rfl)

variable (N) in
/-- The map induced by a composite is the composite of the induced maps. -/
theorem boxTensorMap_comp (g : M' →ₗ[R] M'') (f : M →ₗ[R] M')
    (hg : ∀ (a : A) m, g (op a • m) = op a • g m) (hf : ∀ (a : A) m, f (op a • m) = op a • f m) :
    N.boxTensorMap (g ∘ₗ f) (fun a m => by rw [comp_apply, hf, hg, comp_apply]) =
      N.boxTensorMap g hg ∘ₗ N.boxTensorMap f hf :=
  (rfl)

/-- An equivariant map `f` commuting with the differentials commutes with the box tensor
differentials on row vectors: `∂ (f ∘ φ) = f ∘ ∂ φ`. -/
theorem boxDifferential_compLeft {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'} (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hfd : f ∘ₗ dM = dM' ∘ₗ f) (φ : X → M) :
    N.boxDifferential dM' (f.compLeft X φ) = f.compLeft X (N.boxDifferential dM φ) := by
  ext y
  simp only [compLeft_apply, Function.comp_apply, boxDifferential_apply, Pi.add_apply,
    continuationMap_apply (R := R) N.coeff, map_add, map_sum, hf, ← comp_apply dM' f, ← hfd,
    comp_apply]

/-- **`f ⊠ 1` is a chain map** when `f` is an equivariant map commuting with the differentials. -/
theorem boxTensorMap_comp_boxTensorDifferential (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    {dM' : M' →ₗ[R] M'} (hM : IsUngradedDGRightModule d dM)
    (hM' : IsUngradedDGRightModule d dM') (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hfd : f ∘ₗ dM = dM' ∘ₗ f) :
    N.boxTensorMap f hf ∘ₗ N.boxTensorDifferential hι hM =
      N.boxTensorDifferential hι hM' ∘ₗ N.boxTensorMap f hf :=
  LinearMap.ext fun φ => Subtype.ext <| by
    simp only [comp_apply, coe_boxTensorMap_apply, coe_boxTensorDifferential_apply]
    exact (boxDifferential_compLeft f hf hfd (φ : X → M)).symm

/-- The differential of `M ⊠ N` squares to zero, as an equation of linear maps. -/
theorem boxTensorDifferential_comp_self [CharP R 2] (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) :
    N.boxTensorDifferential hι hM ∘ₗ N.boxTensorDifferential hι hM = 0 :=
  LinearMap.ext (N.boxTensorDifferential_boxTensorDifferential hι hM)

end BoxTensorMap

/-- **Morphisms act on box tensor products compatibly with the differentials:**
`∂ (φ ⬝ F) + (∂ φ) ⬝ F = φ ⬝ ∂F`. So a homomorphism `F` (`∂F = 0`) induces a chain map
`φ ↦ φ ⬝ F` from `M ⊠ N` to `M ⊠ N'`, and a morphism `H` with `∂H = F + G` induces a chain
homotopy between the maps of `F` and `G`. -/
theorem boxDifferential_continuationMap [CharP R 2] {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) (F : Matrix X X' A) (φ : X → M) :
    N'.boxDifferential dM (continuationMap R M F φ) +
        continuationMap R M F (N.boxDifferential dM φ) =
      continuationMap R M (morphismDifferential N N' F) φ := by
  ext z
  simp only [boxDifferential_apply, morphismDifferential_apply, continuationMap_add,
    continuationMap_matMul, map_add, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply,
    hM.map_continuationMap]
  calc _ = (continuationMap R M F (fun x => dM (φ x)) z +
        continuationMap R M F (fun x => dM (φ x)) z) +
        (continuationMap R M (F.map d) φ z +
          continuationMap R M N'.coeff (continuationMap R M F φ) z +
          continuationMap R M F (continuationMap R M N.coeff φ) z) := by abel
    _ = _ := by rw [add_self_eq_zero_of_charTwo R, zero_add]

/-- A homomorphism of type `D` structures induces a chain map of box tensor products. -/
theorem boxDifferential_continuationMap_of_morphismDifferential_eq_zero [CharP R 2]
    {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM) {F : Matrix X X' A}
    (hF : morphismDifferential N N' F = 0) (φ : X → M) :
    N'.boxDifferential dM (continuationMap R M F φ) =
      continuationMap R M F (N.boxDifferential dM φ) := by
  have h := boxDifferential_continuationMap (N := N) (N' := N') hM F φ
  rw [hF, continuationMap_zero, LinearMap.zero_apply] at h
  exact (add_eq_zero_iff_eq_of_charTwo R).mp h

/-- **The projection onto `M ⊠ N` is a chain map**: when the `ι s` are idempotent cycles, it
carries the box differential of row vectors to the differential of `M ⊠ N`. -/
theorem boxTensorDifferential_boxTensorProj [CharP R 2] (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM) (φ : X → M) :
    N.boxTensorDifferential hι hM (N.boxTensorProj M hidem φ) =
      N.boxTensorProj M hidem (N.boxDifferential dM φ) := by
  classical
  ext1
  simp only [coe_boxTensorDifferential_apply, coe_boxTensorProj_eq_continuationMap]
  exact boxDifferential_continuationMap_of_morphismDifferential_eq_zero hM
    (morphismDifferential_idMorphism N hι) φ

section Cone

variable {F : Matrix X X' A} {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0}

/-- The box differential of the mapping cone of `F` on a row vector `Φ : X ⊕ X' → M`, at a
generator of `N`: the box differential of `N` on the components of `Φ` along `N`. -/
@[simp]
theorem boxDifferential_cone_apply_inl (dM : M →ₗ[R] M) (Φ : X ⊕ X' → M) (y : X) :
    (cone N N' F hF hF').boxDifferential dM Φ (Sum.inl y) =
      N.boxDifferential dM (fun x => Φ (Sum.inl x)) y := by
  simp [boxDifferential_apply, continuationMap_apply (R := R) (M := M) N.coeff,
    continuationMap_apply (R := R) (M := M) (Matrix.fromBlocks N.coeff F 0 N'.coeff),
    Fintype.sum_sum_type]

/-- The box differential of the mapping cone of `F` on a row vector `Φ : X ⊕ X' → M`, at a
generator of `N'`: the image under `F` of the components of `Φ` along `N` plus the box differential
of `N'` on the components of `Φ` along `N'`. -/
@[simp]
theorem boxDifferential_cone_apply_inr (dM : M →ₗ[R] M) (Φ : X ⊕ X' → M) (y : X') :
    (cone N N' F hF hF').boxDifferential dM Φ (Sum.inr y) =
      continuationMap R M F (fun x => Φ (Sum.inl x)) y +
        N'.boxDifferential dM (fun x => Φ (Sum.inr x)) y := by
  simp only [boxDifferential_apply, Pi.add_apply, cone_coeff,
    continuationMap_apply (R := R) (M := M) (Matrix.fromBlocks N.coeff F 0 N'.coeff),
    continuationMap_apply (R := R) (M := M) F, continuationMap_apply (R := R) (M := M) N'.coeff,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
  abel

end Cone

end BoxTensor

/-- **The induced differential module.** On the box tensor product `A ⊠ N` of the algebra with
`N`, the differential satisfies the Leibniz rule for the left action of `A`,
`∂ (b • φ) = d b • φ + b • ∂ φ`; with `boxDifferential_boxDifferential` for the regular module,
this makes `A ⊠ N` a differential left `A`-module. -/
theorem boxDifferential_smul (hd : IsUngradedDGAlgebra d) (N : TypeDStructure d ι X) (b : A)
    (φ : X → A) : N.boxDifferential d (b • φ) = d b • φ + b • N.boxDifferential d φ := by
  ext z
  simp only [boxDifferential_apply, continuationMap_apply (R := R) (M := A) N.coeff,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, hd.map_mul, mul_add,
    Finset.mul_sum, mul_assoc]
  abel

/-! ### Iterates of the structure map -/

section Iterates

variable [DecidableEq X] (N : TypeDStructure d ι X)

/-- The **iterates** `δᵏ` of the structure map of a type `D` structure: the coefficient of the
generator `z` in `δᵏ x ∈ A^{⊗ k} ⊗ N`, the sum over the paths `x = r 0, r 1, …, r k = z` of
`coeff (r 0) (r 1) ⊗ ⋯ ⊗ coeff (r (k - 1)) (r k)`. -/
noncomputable def iteratedCoeff (k : ℕ) (x z : X) : PiTensorProduct R fun _ : Fin k => A :=
  ∑ r : Fin (k + 1) → X with r 0 = x ∧ r (Fin.last k) = z,
    PiTensorProduct.tprod R fun t => N.coeff (r t.castSucc) (r t.succ)

theorem iteratedCoeff_def (k : ℕ) (x z : X) :
    N.iteratedCoeff k x z = ∑ r : Fin (k + 1) → X with r 0 = x ∧ r (Fin.last k) = z,
      PiTensorProduct.tprod R fun t => N.coeff (r t.castSucc) (r t.succ) :=
  (rfl)

/-- `δ⁰` is the identity: the coefficient of `z` in `δ⁰ x` is the empty tensor when `x = z`. -/
@[simp]
theorem iteratedCoeff_zero (x z : X) :
    N.iteratedCoeff 0 x z = if x = z then PiTensorProduct.tprod R Fin.elim0 else 0 := by
  rw [iteratedCoeff_def, Finset.sum_filter, ← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply, Fin.last_zero, Fin.isValue, uniqueElim_const]
  rw [Fintype.sum_eq_single x fun y hy => by simp [hy]]
  simp only [true_and]
  split_ifs
  · exact congrArg _ (Subsingleton.elim _ _)
  · rfl

/-- `δ¹` is the structure map: the coefficient of `z` in `δ¹ x` is `coeff x z`. -/
@[simp]
theorem iteratedCoeff_one (x z : X) :
    N.iteratedCoeff 1 x z = PiTensorProduct.tprod R fun _ => N.coeff x z := by
  rw [iteratedCoeff_def, Finset.sum_filter, ← (piFinTwoEquiv fun _ => X).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.isValue, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.reduceLast, Fin.cons_one,
    Fin.cons_succ, ite_and]
  rw [Fintype.sum_eq_single x fun y hy => by simp [hy],
    Fintype.sum_eq_single z fun y hy => by simp [hy], ite_eq_left rfl, ite_eq_left rfl]
  congr 1
  funext t
  rw [Fin.fin_one_eq_zero t]
  simp

/-- Evaluating a multilinear map on the iterate `δᵏ` sums it over the paths. -/
@[simp]
theorem lift_iteratedCoeff {P : Type*} [AddCommGroup P] [Module R P] (k : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => A) P) (x z : X) :
    PiTensorProduct.lift f (N.iteratedCoeff k x z) =
      ∑ r : Fin (k + 1) → X with r 0 = x ∧ r (Fin.last k) = z,
        f fun t => N.coeff (r t.castSucc) (r t.succ) := by
  simp [iteratedCoeff, map_sum]

/-- Summing multilinear maps evaluated on the iterates `δᵏ x` over the starting generators `x`
sums over all the paths ending at `z`. -/
theorem sum_lift_iteratedCoeff {P : Type*} [AddCommGroup P] [Module R P] (k : ℕ)
    (f : X → MultilinearMap (RingHom.id R) (fun _ : Fin k => A) P) (z : X) :
    ∑ x, PiTensorProduct.lift (f x) (N.iteratedCoeff k x z) =
      ∑ r : Fin (k + 1) → X with r (Fin.last k) = z,
        f (r 0) fun t => N.coeff (r t.castSucc) (r t.succ) := by
  rw [← Finset.sum_fiberwise _ (fun r : Fin (k + 1) → X => r 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lift_iteratedCoeff, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun r _ => and_comm) fun r hr => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rw [hr.2]

/-- The iterate `δᵏ⁺¹ = (1 ⊗ δᵏ) ∘ δ¹`: evaluating a multilinear map on `δᵏ⁺¹ x` evaluates it on
a first coefficient `coeff x y`, followed by `δᵏ y`. -/
theorem lift_iteratedCoeff_succ {P : Type*} [AddCommGroup P] [Module R P] (k : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) => A) P) (x z : X) :
    PiTensorProduct.lift f (N.iteratedCoeff (k + 1) x z) =
      ∑ y, PiTensorProduct.lift (f.curryLeft (N.coeff x y)) (N.iteratedCoeff k y z) := by
  rw [sum_lift_iteratedCoeff, lift_iteratedCoeff, Finset.sum_filter, Finset.sum_filter,
    ← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single x fun y hy => by simp [hy]]
  -- A path of length `k + 1` from `x` is `x` followed by a path of length `k`, its tail.
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, true_and]
  split_ifs
  · rw [MultilinearMap.curryLeft_apply]
    congr 1
    funext t
    -- The first coefficient starts at `x`, the others are the coefficients of the tail.
    refine Fin.cases ?_ (fun t => ?_) t <;> simp
  · rfl

/-- If the coefficients of a type `D` structure strictly increase a height function `h`, then
along a nonzero iterate `δᵏ` from `x` to `z` the height rises by at least `k`:
`h x + k ≤ h z`. -/
theorem add_le_of_iteratedCoeff_ne_zero (h : X → ℕ) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    {k : ℕ} {x z : X} (hxz : N.iteratedCoeff k x z ≠ 0) : h x + k ≤ h z := by
  obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxz
  rw [Finset.mem_filter] at hr
  have hnz (t : Fin k) : N.coeff (r t.castSucc) (r t.succ) ≠ 0 := fun h0 =>
    hne (MultilinearMap.map_coord_zero _ t h0)
  -- Along a path of nonzero coefficients the height rises at each of its `k` steps.
  have hr' : StrictMono (h ∘ r) := Fin.strictMono_iff_lt_succ.mpr fun t => hh _ _ (hnz t)
  simpa [hr.2.1, hr.2.2] using hr'.add_sub_le_nat (Fin.zero_le (Fin.last k))

/-- A type `D` structure whose coefficients strictly increase a height function `h` is bounded:
`δᵏ = 0` as soon as `k` exceeds every height. -/
theorem iteratedCoeff_eq_zero_of_lt (h : X → ℕ) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    {k : ℕ} (hk : Finset.univ.sup h < k) (x z : X) : N.iteratedCoeff k x z = 0 := by
  by_contra hne
  have := N.add_le_of_iteratedCoeff_ne_zero h hh hne
  have := Finset.le_sup (f := h) (Finset.mem_univ z)
  omega

/-- A type `D` structure is **bounded** when its iterates `δᵏ` vanish for all large `k`. -/
def IsBounded : Prop :=
  ∃ K, ∀ k, K ≤ k → ∀ x z, N.iteratedCoeff k x z = 0

/-- Unfolding boundedness: some `K` bounds the lengths of the nonzero iterates. -/
theorem isBounded_iff :
    N.IsBounded ↔ ∃ K, ∀ k, K ≤ k → ∀ x z, N.iteratedCoeff k x z = 0 :=
  Iff.rfl

/-- The iterate `δᵏ` is the `k`-th power of the coefficient matrix over the tensor algebra of `A`,
in which products of coefficients are their tensor products. -/
theorem toTensorAlgebra_iteratedCoeff (k : ℕ) (x z : X) :
    TensorPower.toTensorAlgebra (N.iteratedCoeff k x z) =
      (N.coeff.map (TensorAlgebra.ι R) ^ k) x z := by
  rw [iteratedCoeff_def, map_sum, Matrix.map_ι_pow_apply]
  simp only [TensorPower.toTensorAlgebra_tprod]

/-- **A type `D` structure is bounded exactly when its coefficient matrix is nilpotent over the
tensor algebra** of `A`. -/
theorem isBounded_iff_isNilpotent :
    N.IsBounded ↔ IsNilpotent (N.coeff.map (TensorAlgebra.ι R)) := by
  have hk (k : ℕ) : (∀ x z, N.iteratedCoeff k x z = 0) ↔
      N.coeff.map (TensorAlgebra.ι R) ^ k = 0 := by
    simp only [← Matrix.ext_iff, ← toTensorAlgebra_iteratedCoeff, Matrix.zero_apply,
      map_eq_zero_iff _ (TensorPower.toTensorAlgebra_injective k)]
  simp only [isBounded_iff, hk]
  exact ⟨fun ⟨K, h⟩ => ⟨K, h K le_rfl⟩, fun ⟨K, h⟩ => ⟨K, fun k hKk => pow_eq_zero_of_le hKk h⟩⟩

/-- Assigning unit idempotents does not change boundedness. -/
@[simp]
theorem isBounded_withUnitIdem_iff : N.withUnitIdem.IsBounded ↔ N.IsBounded := by
  rw [isBounded_iff_isNilpotent, isBounded_iff_isNilpotent, withUnitIdem_coeff]

/-- A type `D` structure whose coefficients strictly increase a height function is bounded. -/
theorem isBounded_of_lt (h : X → ℕ) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) : N.IsBounded :=
  ⟨Finset.univ.sup h + 1, fun _ hk => N.iteratedCoeff_eq_zero_of_lt h hh hk⟩

/-- **The iterates along a forced path.** If, for each `i`, the only coefficient out of `p i` is
the coefficient to `p (i + 1)`, then the only path of nonzero coefficients from `p 0` follows `p`,
and `δᵏ (p 0)` has as its coefficient of `p k` the tensor product of the coefficients along `p`. -/
theorem iteratedCoeff_eq_tprod_of_coeff_eq_zero (p : ℕ → X)
    (hp : ∀ i y, y ≠ p (i + 1) → N.coeff (p i) y = 0) (k : ℕ) :
    N.iteratedCoeff k (p 0) (p k) =
      PiTensorProduct.tprod R fun t : Fin k => N.coeff (p t) (p (t + 1)) := by
  rw [iteratedCoeff_def, Finset.sum_eq_single_of_mem (fun i : Fin (k + 1) => p i) (by simp)]
  · simp
  intro r hr' hr
  have hr₀ := (Finset.mem_filter.1 hr').2.1
  by_contra hne
  have hnz (t : Fin k) : N.coeff (r t.castSucc) (r t.succ) ≠ 0 := fun h0 =>
    hne (MultilinearMap.map_coord_zero _ t h0)
  -- Along a path of nonzero coefficients from `p 0`, every step follows `p`.
  have hrp (i : Fin (k + 1)) : r i = p i := by
    induction i using Fin.induction with
    | zero => exact hr₀
    | succ t ih =>
      refine not_not.1 fun h => hnz t ?_
      rw [ih, Fin.val_castSucc]
      exact hp t _ (by simpa using h)
  exact hr (funext hrp)

/-- If the only coefficient out of the generator `x` is the coefficient `coeff x x` of `x` itself,
the only path from `x` stays at `x`, and `δᵏ x` has the `k`-th tensor power of `coeff x x` as its
coefficient of `x`. -/
theorem iteratedCoeff_self_of_coeff_eq_zero {x : X} (hx : ∀ y, y ≠ x → N.coeff x y = 0) (k : ℕ) :
    N.iteratedCoeff k x x = PiTensorProduct.tprod R fun _ => N.coeff x x :=
  N.iteratedCoeff_eq_tprod_of_coeff_eq_zero (fun _ => x) (fun _ => hx) k

/-- **A forced infinite path makes a type `D` structure unbounded.** If, for each `i`, the only
coefficient out of `p i` is the coefficient to `p (i + 1)`, and the tensor products of these
coefficients along `p` never vanish, then the iterates `δᵏ (p 0)` never vanish. -/
theorem not_isBounded_of_forall_coeff_eq_zero_of_tprod_ne_zero (p : ℕ → X)
    (hp : ∀ i y, y ≠ p (i + 1) → N.coeff (p i) y = 0)
    (hne : ∀ k, (PiTensorProduct.tprod R fun t : Fin k => N.coeff (p t) (p (t + 1))) ≠ 0) :
    ¬N.IsBounded :=
  fun ⟨K, hK⟩ => hne K (N.iteratedCoeff_eq_tprod_of_coeff_eq_zero p hp K ▸ hK K le_rfl _ _)

/-- **A loop with no exits makes a type `D` structure unbounded.** If the only coefficient out of
the generator `x` is its own coefficient `coeff x x`, and every tensor power of `coeff x x` is
nonzero, then the iterates `δᵏ x` never vanish. A finite set of generators therefore does not make
a type `D` structure bounded. -/
theorem not_isBounded_of_coeff_eq_zero_of_tprod_ne_zero {x : X}
    (hx : ∀ y, y ≠ x → N.coeff x y = 0)
    (hxx : ∀ k, (PiTensorProduct.tprod R fun _ : Fin k => N.coeff x x) ≠ 0) : ¬N.IsBounded :=
  N.not_isBounded_of_forall_coeff_eq_zero_of_tprod_ne_zero (fun _ => x) (fun _ => hx) hxx

/-- Over an integral domain, with `A` projective over `R` (for instance over a field), a generator
`x` whose only coefficient is a nonzero coefficient `coeff x x` of `x` itself makes a type `D`
structure unbounded: `δᵏ x = (coeff x x)^{⊗ k} ⊗ x ≠ 0` for every `k`. -/
theorem not_isBounded_of_coeff_eq_zero_of_coeff_ne_zero [IsDomain R] [Module.Projective R A]
    {x : X} (hx : ∀ y, y ≠ x → N.coeff x y = 0) (hxx : N.coeff x x ≠ 0) : ¬N.IsBounded :=
  N.not_isBounded_of_coeff_eq_zero_of_tprod_ne_zero hx fun _ =>
    PiTensorProduct.tprod_ne_zero fun _ => hxx

/-- **The iterates of a restriction.** If no coefficient of `N` leads from a generator satisfying
`p` to one that does not, then between generators satisfying `p` the iterates `δᵏ` of the
restriction `N.restrict p hp` are those of `N`: a path of `N` which leaves the generators
satisfying `p` carries a zero coefficient. -/
@[simp]
theorem iteratedCoeff_restrict {p : X → Prop} [DecidablePred p]
    (hp : ∀ x y, p x → ¬p y → N.coeff x y = 0) (k : ℕ) (x z : {x // p x}) :
    (N.restrict p hp).iteratedCoeff k x z = N.iteratedCoeff k x z := by
  -- Compare the two iterates under the multilinear maps to a fixed tensor power, along the
  -- recursion `δᵏ⁺¹ = (1 ⊗ δᵏ) ∘ δ¹`; for `f = tprod` this is the equality itself.
  suffices h : ∀ (m k : ℕ) (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => A)
      (PiTensorProduct R fun _ : Fin m => A)) (x : {x // p x}),
      PiTensorProduct.lift f ((N.restrict p hp).iteratedCoeff k x z) =
        PiTensorProduct.lift f (N.iteratedCoeff k x z) by
    simpa only [PiTensorProduct.lift_tprod, LinearMap.id_apply] using
      h k k (PiTensorProduct.tprod R) x
  intro m k
  induction k with
  | zero => simp only [iteratedCoeff_zero, Subtype.ext_iff, implies_true]
  | succ k ih =>
    intro f x
    rw [lift_iteratedCoeff_succ, lift_iteratedCoeff_succ, ← Fintype.sum_subtype_add_sum_subtype p,
      Finset.sum_eq_zero (s := Finset.univ (α := {y // ¬p y})) fun y _ => by
        rw [hp x y x.property y.property, map_zero, map_zero, LinearMap.zero_apply], add_zero]
    exact Finset.sum_congr rfl fun y _ => ih _ y

variable {N} in
/-- The restriction of a bounded type `D` structure to generators closed under its structure map is
bounded. -/
theorem IsBounded.restrict (hN : N.IsBounded) {p : X → Prop} [DecidablePred p]
    (hp : ∀ x y, p x → ¬p y → N.coeff x y = 0) : (N.restrict p hp).IsBounded :=
  hN.imp fun _ hK k hk x z => by rw [iteratedCoeff_restrict, hK k hk]

/-- Relabelling the generators along `e` relabels the iterates: `δᵏ` of `N.reindex e` from `x` to
`z` is `δᵏ` of `N` from `e.symm x` to `e.symm z`. -/
@[simp]
theorem iteratedCoeff_reindex [DecidableEq X'] (e : X ≃ X') (k : ℕ) (x z : X') :
    (N.reindex e).iteratedCoeff k x z = N.iteratedCoeff k (e.symm x) (e.symm z) := by
  rw [iteratedCoeff_def, iteratedCoeff_def]
  -- A path of generators of `N.reindex e` is relabelled by `e.symm` to a path of `N`.
  exact Finset.sum_equiv (Equiv.piCongrRight fun _ => e.symm) (by simp) fun _ _ => rfl

/-- Relabelling the generators does not change boundedness. -/
@[simp]
theorem isBounded_reindex_iff [DecidableEq X'] (e : X ≃ X') :
    (N.reindex e).IsBounded ↔ N.IsBounded := by
  simp only [isBounded_iff, iteratedCoeff_reindex, e.symm.forall_congr_left, Equiv.symm_symm,
    Equiv.symm_apply_apply]

end Iterates

/-- **Block upper-triangular matrices of bounded type `D` structures are nilpotent**, uniformly in
the off-diagonal block: if `N` and `N'` are bounded, some power of `fromBlocks δ F 0 δ'` over the
tensor algebra vanishes for all matrices `F` at once. A path of generators crosses from `N` to `N'`
at most once, so it contains a long path in `N` or in `N'`. No condition on `F` is needed; when `F`
is a homomorphism this is the coefficient matrix of its mapping cone. -/
theorem IsBounded.exists_fromBlocks_map_ι_pow_eq_zero [DecidableEq X] [DecidableEq X']
    (hN : N.IsBounded) (hN' : N'.IsBounded) :
    ∃ K, ∀ F : Matrix X X' A,
      (Matrix.fromBlocks N.coeff F 0 N'.coeff).map (TensorAlgebra.ι R) ^ K = 0 := by
  obtain ⟨m, hm⟩ := N.isBounded_iff_isNilpotent.mp hN
  obtain ⟨n, hn⟩ := N'.isBounded_iff_isNilpotent.mp hN'
  refine ⟨m + n, fun F => ?_⟩
  rw [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  exact Matrix.fromBlocks_zero₂₁_pow_add_eq_zero hm hn _

/-- **The mapping cone of a homomorphism of type `D` structures is bounded exactly when the source
and the target are**: a path of its generators is a path in `N`, followed by at most one step
through `F` and a path in `N'`. -/
@[simp]
theorem isBounded_cone_iff [DecidableEq X] [DecidableEq X'] {F : Matrix X X' A}
    {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0} :
    (cone N N' F hF hF').IsBounded ↔ N.IsBounded ∧ N'.IsBounded := by
  simp only [isBounded_iff_isNilpotent]
  rw [cone_coeff, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  set D := N.coeff.map (TensorAlgebra.ι R)
  set D' := N'.coeff.map (TensorAlgebra.ι R)
  constructor
  · -- The diagonal blocks of a vanishing power are the powers of the diagonal blocks.
    rintro ⟨k, hk⟩
    rw [Matrix.fromBlocks_zero₂₁_pow, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj] at hk
    exact ⟨⟨k, hk.1⟩, ⟨k, hk.2.2.2⟩⟩
  rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  exact ⟨m + n, Matrix.fromBlocks_zero₂₁_pow_add_eq_zero hm hn _⟩

/-- The mapping cone of a homomorphism between bounded type `D` structures is bounded. -/
theorem isBounded_cone [DecidableEq X] [DecidableEq X'] {F : Matrix X X' A}
    {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0} (hN : N.IsBounded)
    (hN' : N'.IsBounded) : (cone N N' F hF hF').IsBounded :=
  isBounded_cone_iff.2 ⟨hN, hN'⟩

/-- With unit idempotents every matrix is a morphism, so a cycle `F` of the morphism differential
between bounded type `D` structures has a bounded mapping cone. -/
theorem isBounded_cone_withUnitIdem [DecidableEq X] [DecidableEq X'] {F : Matrix X X' A}
    (hN : N.IsBounded) (hN' : N'.IsBounded)
    (hF' : morphismDifferential N.withUnitIdem N'.withUnitIdem F = 0) :
    (cone N.withUnitIdem N'.withUnitIdem F (mem_morphisms_withUnitIdem N N' F) hF').IsBounded :=
  isBounded_cone (N.isBounded_withUnitIdem_iff.mpr hN) (N'.isBounded_withUnitIdem_iff.mpr hN')

end TypeDStructure

end TauCeti
