/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Basic
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.DiagonalCartan
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.Basic
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# The numbered simple-root generators of the split type-D Lie algebra

For `4 ≤ n`, this file puts the Chevalley generators of the split orthogonal Lie algebra
`LieAlgebra.Orthogonal.typeD (Fin n) K`, numbered as in `CartanMatrix.D`, into explicit matrix
form. In the hyperbolic basis, whose Gram matrix is

```text
[ 0  1 ]
[ 1  0 ],
```

Lean indexes both nodes and coordinates from zero. In the numbering of `CartanMatrix.D`, node `0`
is the fork root `ε_{n-2} + ε_{n-1}` and a node `i.rev` with `i + 1 < n` is the chain root
`εᵢ - εᵢ₊₁`; thus node `i` carries the Bourbaki-numbered root at zero-based index `i.rev`. The
chain generator at node `i.rev` is

```text
E_{i,i+1} - E_{\bar{i+1},\bar i},
```

and the fork generator at node `0` is

```text
E_{n-2,\bar{n-1}} - E_{n-1,\bar{n-2}}.
```

The lowering generators are their transposes. The resulting matrices lie in the split orthogonal
Lie algebra and are square-zero in its standard representation. At each numbered node, the
raising, lowering, and Cartan generators form an `sl₂` triple, providing the corresponding
rank-one data for later type-`D` constructions.

These are the carrier-specific numbered root vectors needed to feed the type-`D` spin lattice
into Tau Ceti's existing Kostant-form and toral-closure machinery. Their images under the
even-polarization quadratic equivalence are computed by
`SpinPolarizationData.typeDQuadraticEquiv_rootGenerator`.

The equations `typeDBourbakiForkSwap_forkLeft` and `typeDBourbakiForkSwap_forkRight` describe
the exchange of the two fork coordinates. The chain and fork raising matrices are differences of
two matrix units, as stated in `raisingMatrix_eq_single_sub_single_of_chain` and
`raisingMatrix_eq_single_sub_single_of_fork`. The equation `loweringMatrix_eq_transpose`
identifies each lowering matrix with the transpose of its raising matrix.

## Main definitions and results

* `TauCeti.TypeDStd.raisingMatrix`: the explicit ambient raising matrix.
* `TauCeti.TypeDStd.rootGenerator`: the raising and lowering generators in the type-`D` Lie
  algebra.
* `TauCeti.TypeDStd.cartanGenerator`: the diagonal Cartan generators, numbered as in
  `CartanMatrix.D`.
* `TauCeti.TypeDStd.rootGeneratorWeight`: the integral Cartan weights of the generators.
* `TauCeti.TypeDStd.rootGeneratorWeight_inl_eq_root_simpleIndex` and
  `TauCeti.TypeDStd.rootGeneratorWeight_inr_eq_neg_root_simpleIndex`: that weight is the
  correspondingly numbered simple root of `TauCeti.DynkinType.simplyConnectedRootDatum` at
  `TauCeti.DynkinType.D n`, respectively its negative.
* `TauCeti.TypeDStd.lie_cartanGenerator_rootGenerator`: the Cartan action on the generators.
* `TauCeti.TypeDStd.lie_rootGenerator_inl_inr`: the raising--lowering bracket relations.
* `TauCeti.TypeDStd.isSl2Triple_rootGenerator`: the generators at every numbered node form an
  `sl₂` triple.
* `TauCeti.TypeDStd.lie_rootGenerator_inl_inl_of_cartan_eq_zero`: nonadjacent same-sign
  generators commute.
* `TauCeti.TypeDStd.lie_rootGenerator_inl_lie_rootGenerator_inl`: the adjacent-node Serre
  relations, with a corresponding lowering-generator theorem.
* `TauCeti.TypeDStd.val_rootGenerator_mul_self`: every numbered generator is square-zero in the
  standard representation.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate IV.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§11, 25.
* R. W. Carter, *Simple Groups of Lie Type*, §4.4.
* The combined-generator interface adapts `LieAlgebra.Basis.rootGenerator`,
  `LieAlgebra.Basis.rootGeneratorWeight`, and `LieAlgebra.Basis.lie_h_rootGenerator` from
  `TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Basis`.
* The two named-root identifications follow the formal template of
  `TauCeti.SpStd.rootGeneratorWeight_inl_eq_root_simpleIndex` and its lowering counterpart in
  `TauCeti.Algebra.Lie.Symplectic.StandardCarrier.RootDatum`, specialized to type `D`.

The numbered generators supply root data for the explicit Chevalley--Demazure construction
of pinned ambient groups.
-/

public section

namespace TauCeti.TypeDStd

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ) (hn : 4 ≤ n)

/-! ## Explicit matrices -/

/-- The penultimate coordinate in the standard type-`Dₙ` realization. -/
def forkLeft : Fin n := ⟨n - 2, by omega⟩

/-- The terminal coordinate in the standard type-`Dₙ` realization. -/
def forkRight : Fin n := ⟨n - 1, by omega⟩

/-- The underlying index of `forkLeft`. -/
@[simp]
theorem forkLeft_val : (forkLeft n hn : ℕ) = n - 2 := by
  simp [forkLeft]

/-- The underlying index of `forkRight`. -/
@[simp]
theorem forkRight_val : (forkRight n hn : ℕ) = n - 1 := by
  simp [forkRight]

/-- The successor of a nonterminal simple-root index. -/
def chainNext (i : Fin n) (hi : (i : ℕ) + 1 < n) : Fin n := ⟨(i : ℕ) + 1, hi⟩

/-- The underlying index of `chainNext`. -/
@[simp]
theorem chainNext_val (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    (chainNext n i hi : ℕ) = (i : ℕ) + 1 := by
  simp [chainNext]

/-- A chain node and its successor are distinct. -/
theorem ne_chainNext (i : Fin n) (hi : (i : ℕ) + 1 < n) : i ≠ chainNext n i hi := by
  intro h
  have := congrArg Fin.val h
  simp [chainNext] at this

/-- The two coordinates meeting at the fork are distinct. -/
theorem forkLeft_ne_forkRight : forkLeft n hn ≠ forkRight n hn := by
  intro h
  have := congrArg Fin.val h
  simp [forkLeft, forkRight] at this
  omega

/-- A coordinate is the terminal one exactly when it has no successor in the chain. -/
theorem not_add_one_lt_iff_eq_forkRight (i : Fin n) :
    ¬(i : ℕ) + 1 < n ↔ i = forkRight n hn := by
  rw [Fin.ext_iff, forkRight_val]
  omega

/-- The penultimate fork coordinate precedes the terminal one. -/
theorem forkLeft_lt_forkRight : forkLeft n hn < forkRight n hn := by
  simp only [Fin.lt_def, forkLeft_val, forkRight_val]
  omega

/-- The successor of the penultimate fork coordinate is the terminal coordinate. -/
@[simp]
theorem chainNext_forkLeft (h : (forkLeft n hn : ℕ) + 1 < n) :
    chainNext n (forkLeft n hn) h = forkRight n hn := by
  apply Fin.ext
  simp only [chainNext_val, forkLeft_val, forkRight_val]
  omega

/-- The Bourbaki fork swap sends the penultimate fork coordinate to the terminal one. -/
@[simp]
theorem typeDBourbakiForkSwap_forkLeft (h : 2 ≤ n) :
    DynkinType.typeDBourbakiForkSwap n h (forkLeft n hn) = forkRight n hn := by
  simpa only [forkLeft, forkRight] using DynkinType.typeDBourbakiForkSwap_apply_left n h

/-- The Bourbaki fork swap sends the terminal fork coordinate to the penultimate one. -/
@[simp]
theorem typeDBourbakiForkSwap_forkRight (h : 2 ≤ n) :
    DynkinType.typeDBourbakiForkSwap n h (forkRight n hn) = forkLeft n hn := by
  simpa only [forkLeft, forkRight] using DynkinType.typeDBourbakiForkSwap_apply_right n h

private def forkBlock {K : Type*} [AddGroupWithOne K] : Matrix (Fin n) (Fin n) K :=
  Matrix.single (forkLeft n hn) (forkRight n hn) 1 -
    Matrix.single (forkRight n hn) (forkLeft n hn) 1

private theorem forkBlock_transpose {K : Type*} [AddGroupWithOne K] :
    (forkBlock (K := K) n hn).transpose = -forkBlock n hn := by
  simpa only [forkBlock] using Matrix.transpose_single_sub_single (K := K)
    (forkLeft n hn) (forkRight n hn) (a := 1)

/-- The ambient raising matrix for the Bourbaki-numbered simple root at zero-based index `i`,
namely Bourbaki node `i + 1`, of type `Dₙ`.

For a chain index this is `E_{i,i+1} - E_{\bar{i+1},\bar i}`; at the fork index `n - 1` it is
`E_{n-2,\bar{n-1}} - E_{n-1,\bar{n-2}}`. -/
def bourbakiRaisingMatrix {K : Type*} [AddGroupWithOne K] (i : Fin n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  if hi : (i : ℕ) + 1 < n then
    let A : Matrix (Fin n) (Fin n) K := Matrix.single i (chainNext n i hi) 1
    Matrix.fromBlocks A 0 0 (-A.transpose)
  else
    Matrix.fromBlocks 0 (forkBlock n hn) 0 0

/-- The ambient raising matrix for the simple root at node `i` of type `Dₙ`, numbered as in
`CartanMatrix.D`: the Bourbaki-numbered raising matrix at index `i.rev`.

At a chain node `i.rev` with `i + 1 < n` this is `E_{i,i+1} - E_{\bar{i+1},\bar i}`; at the fork
node `0` it is `E_{n-2,\bar{n-1}} - E_{n-1,\bar{n-2}}`. -/
def raisingMatrix {K : Type*} [AddGroupWithOne K] (i : Fin n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  bourbakiRaisingMatrix n hn i.rev

/-- The raising matrix at node `i.rev` is the Bourbaki-numbered raising matrix at index `i`. -/
theorem raisingMatrix_rev {K : Type*} [AddGroupWithOne K] (i : Fin n) :
    raisingMatrix (K := K) n hn i.rev = bourbakiRaisingMatrix n hn i := by
  rw [raisingMatrix, Fin.rev_rev]

/-- The lowering matrix is the transpose of the corresponding raising matrix. -/
def loweringMatrix {K : Type*} [AddGroupWithOne K] (i : Fin n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  (raisingMatrix n hn i).transpose

/-- The lowering matrix equals the transpose of the corresponding raising matrix. -/
theorem loweringMatrix_eq_transpose {K : Type*} [AddGroupWithOne K] (i : Fin n) :
    loweringMatrix (K := K) n hn i = (raisingMatrix n hn i).transpose := (rfl)

/-- The raising matrix at a chain node: the block `E_{i,i+1}` and its negative transpose. -/
@[simp]
theorem raisingMatrix_of_chain {K : Type*} [AddGroupWithOne K] {i : Fin n}
    (hi : (i : ℕ) + 1 < n) :
    raisingMatrix (K := K) n hn i.rev =
      let A : Matrix (Fin n) (Fin n) K := Matrix.single i (chainNext n i hi) 1
      Matrix.fromBlocks A 0 0 (-A.transpose) := by
  simp [raisingMatrix_rev, bourbakiRaisingMatrix, hi]

/-- The raising matrix at the fork node: the skew block `E_{n-2,n-1} - E_{n-1,n-2}` in the upper
right. -/
@[simp]
theorem raisingMatrix_of_fork {K : Type*} [AddGroupWithOne K] {i : Fin n}
    (hi : ¬(i : ℕ) + 1 < n) :
    raisingMatrix (K := K) n hn i.rev =
      let B : Matrix (Fin n) (Fin n) K :=
        Matrix.single (forkLeft n hn) (forkRight n hn) 1 -
          Matrix.single (forkRight n hn) (forkLeft n hn) 1
      Matrix.fromBlocks 0 B 0 0 := by
  simp [raisingMatrix_rev, bourbakiRaisingMatrix, hi, forkBlock]

/-- A chain raising matrix is a difference of two matrix units. -/
theorem raisingMatrix_eq_single_sub_single_of_chain {K : Type*} [AddGroupWithOne K] {i : Fin n}
    (hi : (i : ℕ) + 1 < n) :
    raisingMatrix (K := K) n hn i.rev =
      Matrix.single (.inl i) (.inl (chainNext n i hi)) 1 -
        Matrix.single (.inr (chainNext n i hi)) (.inr i) 1 := by
  rw [raisingMatrix_of_chain n hn hi]
  ext (j | j) (k | k) <;> simp [Matrix.fromBlocks, Matrix.single_apply]

/-- A non-chain raising matrix is the alternating pair of matrix units at the fork. -/
theorem raisingMatrix_eq_single_sub_single_of_fork {K : Type*} [AddGroupWithOne K] {i : Fin n}
    (hi : ¬(i : ℕ) + 1 < n) :
    raisingMatrix (K := K) n hn i.rev =
      Matrix.single (.inl (forkLeft n hn)) (.inr (forkRight n hn)) 1 -
        Matrix.single (.inl (forkRight n hn)) (.inr (forkLeft n hn)) 1 := by
  rw [raisingMatrix_of_fork n hn hi]
  ext (j | j) (k | k) <;> simp [Matrix.fromBlocks, Matrix.single_apply]

/-- The lowering matrix at a chain node: the block `E_{i+1,i}` in the upper left and its negative
transpose `-E_{i,i+1}` in the lower right. -/
@[simp]
theorem loweringMatrix_of_chain {K : Type*} [AddGroupWithOne K] {i : Fin n}
    (hi : (i : ℕ) + 1 < n) :
    loweringMatrix (K := K) n hn i.rev =
      let A : Matrix (Fin n) (Fin n) K := Matrix.single i (chainNext n i hi) 1
      Matrix.fromBlocks A.transpose 0 0 (-A) := by
  rw [loweringMatrix, raisingMatrix_of_chain n hn hi, Matrix.fromBlocks_transpose]
  simp

/-- The lowering matrix at the fork node: the negated skew block `E_{n-2,n-1} - E_{n-1,n-2}` in the
lower left. -/
@[simp]
theorem loweringMatrix_of_fork {K : Type*} [AddGroupWithOne K] {i : Fin n}
    (hi : ¬(i : ℕ) + 1 < n) :
    loweringMatrix (K := K) n hn i.rev =
      let B : Matrix (Fin n) (Fin n) K :=
        Matrix.single (forkLeft n hn) (forkRight n hn) 1 -
          Matrix.single (forkRight n hn) (forkLeft n hn) 1
      Matrix.fromBlocks 0 0 (-B) 0 := by
  rw [loweringMatrix, raisingMatrix_of_fork n hn hi, Matrix.fromBlocks_transpose]
  -- The branch equation uses a local `B`; expose its definition as `forkBlock` so that the
  -- private transpose lemma can rewrite the lower-left block.
  change Matrix.fromBlocks 0 0 (forkBlock (K := K) n hn).transpose 0 = _
  rw [forkBlock_transpose]
  rfl

/-- A chain raising matrix sends `bas (inl (i + 1))` to `bas (inl i)`, `bas (inr i)` to
`-bas (inr (i + 1))`, and every other coordinate basis vector to `0`. -/
theorem toLinAlgEquiv_raisingMatrix_apply_basis_of_chain {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (bas : Module.Basis (Fin n ⊕ Fin n) K M) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) (c : Fin n ⊕ Fin n) :
    Matrix.toLinAlgEquiv bas (raisingMatrix n hn i.rev) (bas c) =
      (if Sum.inl (chainNext n i hi) = c then bas (.inl i) else 0) -
        if Sum.inr i = c then bas (.inr (chainNext n i hi)) else 0 := by
  rw [raisingMatrix_eq_single_sub_single_of_chain n hn hi,
    map_sub, LinearMap.sub_apply, Module.Basis.toLinAlgEquiv_single_apply_basis,
    Module.Basis.toLinAlgEquiv_single_apply_basis]
  simp

/-- The fork raising matrix sends `bas (inr forkRight)` to `bas (inl forkLeft)`,
`bas (inr forkLeft)` to `-bas (inl forkRight)`, and every other coordinate basis vector to `0`. -/
theorem toLinAlgEquiv_raisingMatrix_apply_basis_of_fork {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (bas : Module.Basis (Fin n ⊕ Fin n) K M) {i : Fin n}
    (hi : ¬(i : ℕ) + 1 < n) (c : Fin n ⊕ Fin n) :
    Matrix.toLinAlgEquiv bas (raisingMatrix n hn i.rev) (bas c) =
      (if Sum.inr (forkRight n hn) = c then bas (.inl (forkLeft n hn)) else 0) -
        if Sum.inr (forkLeft n hn) = c then bas (.inl (forkRight n hn)) else 0 := by
  rw [raisingMatrix_eq_single_sub_single_of_fork n hn hi,
    map_sub, LinearMap.sub_apply, Module.Basis.toLinAlgEquiv_single_apply_basis,
    Module.Basis.toLinAlgEquiv_single_apply_basis]
  simp

/-- A chain lowering matrix sends `bas (inl i)` to `bas (inl (i + 1))`, `bas (inr (i + 1))` to
`-bas (inr i)`, and every other coordinate basis vector to `0`. -/
theorem toLinAlgEquiv_loweringMatrix_apply_basis_of_chain {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (bas : Module.Basis (Fin n ⊕ Fin n) K M) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) (c : Fin n ⊕ Fin n) :
    Matrix.toLinAlgEquiv bas (loweringMatrix n hn i.rev) (bas c) =
      (if Sum.inl i = c then bas (.inl (chainNext n i hi)) else 0) -
        if Sum.inr (chainNext n i hi) = c then bas (.inr i) else 0 := by
  have hmat : loweringMatrix (K := K) n hn i.rev =
      Matrix.single (.inl (chainNext n i hi)) (.inl i) 1 -
        Matrix.single (.inr i) (.inr (chainNext n i hi)) 1 := by
    rw [loweringMatrix_of_chain n hn hi]
    ext (j | j) (k | k) <;> simp [Matrix.fromBlocks, Matrix.single_apply]
  rw [hmat, map_sub, LinearMap.sub_apply, Module.Basis.toLinAlgEquiv_single_apply_basis,
    Module.Basis.toLinAlgEquiv_single_apply_basis]
  simp

/-- The fork lowering matrix sends `bas (inl forkLeft)` to `bas (inr forkRight)`,
`bas (inl forkRight)` to `-bas (inr forkLeft)`, and every other coordinate basis vector to `0`. -/
theorem toLinAlgEquiv_loweringMatrix_apply_basis_of_fork {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (bas : Module.Basis (Fin n ⊕ Fin n) K M) {i : Fin n}
    (hi : ¬(i : ℕ) + 1 < n) (c : Fin n ⊕ Fin n) :
    Matrix.toLinAlgEquiv bas (loweringMatrix n hn i.rev) (bas c) =
      (if Sum.inl (forkLeft n hn) = c then bas (.inr (forkRight n hn)) else 0) -
        if Sum.inl (forkRight n hn) = c then bas (.inr (forkLeft n hn)) else 0 := by
  have hmat : loweringMatrix (K := K) n hn i.rev =
      Matrix.single (.inr (forkRight n hn)) (.inl (forkLeft n hn)) 1 -
        Matrix.single (.inr (forkLeft n hn)) (.inl (forkRight n hn)) 1 := by
    rw [loweringMatrix_of_fork n hn hi]
    ext (j | j) (k | k) <;> simp [Matrix.fromBlocks, Matrix.single_apply]
  rw [hmat, map_sub, LinearMap.sub_apply, Module.Basis.toLinAlgEquiv_single_apply_basis,
    Module.Basis.toLinAlgEquiv_single_apply_basis]
  simp

/-- The explicit raising matrix is skew-adjoint for the split type-`D` Gram matrix. -/
theorem raisingMatrix_mem_typeD {K : Type*} [CommRing K] (i : Fin n) :
    raisingMatrix (K := K) n hn i ∈ LieAlgebra.Orthogonal.typeD (Fin n) K := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  by_cases hi : (i : ℕ) + 1 < n
  · rw [raisingMatrix_of_chain n hn hi]
    exact Matrix.fromBlocks_mem_typeD_iff.mpr ⟨by simp, by simp, rfl⟩
  · rw [raisingMatrix_of_fork n hn hi]
    exact Matrix.fromBlocks_mem_typeD_iff.mpr
      ⟨Matrix.transpose_single_sub_single _ _ _, by simp, by simp⟩

/-- The transpose of an explicit raising matrix is again in the split type-`D` Lie algebra. -/
theorem loweringMatrix_mem_typeD {K : Type*} [CommRing K] (i : Fin n) :
    loweringMatrix (K := K) n hn i ∈ LieAlgebra.Orthogonal.typeD (Fin n) K := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  by_cases hi : (i : ℕ) + 1 < n
  · rw [loweringMatrix, raisingMatrix_of_chain n hn hi,
      Matrix.fromBlocks_transpose]
    exact Matrix.fromBlocks_mem_typeD_iff.mpr ⟨by simp, by simp, rfl⟩
  · rw [loweringMatrix_of_fork n hn hi]
    exact Matrix.fromBlocks_mem_typeD_iff.mpr
      ⟨by simp, by rw [Matrix.transpose_neg, Matrix.transpose_single_sub_single], by simp⟩

/-- The raising and lowering generators, indexed by two copies of the nodes numbered as in
`CartanMatrix.D`. -/
def rootGenerator {K : Type*} [CommRing K] :
    Fin n ⊕ Fin n → LieAlgebra.Orthogonal.typeD (Fin n) K
  | .inl i => ⟨raisingMatrix n hn i, raisingMatrix_mem_typeD n hn i⟩
  | .inr i => ⟨loweringMatrix n hn i, loweringMatrix_mem_typeD n hn i⟩

/-- The diagonal Cartan generator associated to the simple root at node `i`, numbered as in
`CartanMatrix.D`. -/
def cartanGenerator {K : Type*} [CommRing K] (i : Fin n) :
    LieAlgebra.Orthogonal.typeD (Fin n) K :=
  ⟨typeDDiagonalMatrix (fun j => (DynkinType.typeDSimpleRoot n (by omega) i j : K)),
    typeDDiagonalMatrix_mem_typeD _⟩

/-- The underlying matrix of a raising generator is the raising matrix. -/
@[simp]
theorem val_rootGenerator_inl {K : Type*} [CommRing K] (i : Fin n) :
    (rootGenerator (K := K) n hn (.inl i) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = raisingMatrix n hn i :=
  by simp [rootGenerator]

/-- The underlying matrix of a lowering generator is the lowering matrix. -/
@[simp]
theorem val_rootGenerator_inr {K : Type*} [CommRing K] (i : Fin n) :
    (rootGenerator (K := K) n hn (.inr i) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = loweringMatrix n hn i :=
  by simp [rootGenerator]

/-- The underlying matrix of a Cartan generator is the diagonal matrix of the simple root. -/
@[simp]
theorem val_cartanGenerator {K : Type*} [CommRing K] (i : Fin n) :
    (cartanGenerator (K := K) n hn i :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        typeDDiagonalMatrix (fun j => (DynkinType.typeDSimpleRoot n (by omega) i j : K)) :=
  by simp [cartanGenerator]

section CommRing

variable {K : Type*} [CommRing K]

/-- A diagonal Cartan generator is the image of its simple-root coordinate vector under the
coordinate equivalence for the standard diagonal Cartan. -/
theorem cartanGenerator_eq_typeDDiagonalEquiv (i : Fin n) :
    cartanGenerator (K := K) n hn i =
      (typeDDiagonalEquiv (K := K) (ι := Fin n)
        (fun j => (DynkinType.typeDSimpleRoot n (by omega) i j : K)) :
        LieAlgebra.Orthogonal.typeD (Fin n) K) := by
  apply Subtype.ext
  rw [val_cartanGenerator, coe_typeDDiagonalEquiv_apply]

/-- The diagonal type-D Cartan contains every explicit simple-root Cartan generator. -/
theorem cartanGenerator_mem_typeDDiagonalCartan (i : Fin n) :
    cartanGenerator (K := K) n hn i ∈ typeDDiagonalCartan K (Fin n) := by
  rw [cartanGenerator_eq_typeDDiagonalEquiv]
  exact (typeDDiagonalEquiv (K := K) (ι := Fin n)
    (fun j => (DynkinType.typeDSimpleRoot n (by omega) i j : K))).property

/-- The ambient diagonal coordinates of a lifted simple-root Cartan generator are the pinned
type-D simple root. -/
theorem typeDDiagonalCartanBasis_repr_cartanGenerator (i j : Fin n) :
    (typeDDiagonalCartanBasis (K := K) (ι := Fin n)).repr
        (⟨cartanGenerator (K := K) n hn i,
          cartanGenerator_mem_typeDDiagonalCartan n hn i⟩ : typeDDiagonalCartan K (Fin n)) j =
    (DynkinType.typeDSimpleRoot n (by omega) i j : K) := by
  rw [typeDDiagonalCartanBasis_repr_apply, val_cartanGenerator]
  simp only [typeDDiagonalMatrix_apply, typeDDiagonalValue_inl, eq_self, ite_true]

end CommRing

/-! ## Cartan action -/

/-- The integral weight of a raising or lowering generator on the numbered Cartan generators: the
corresponding row of the type-`D` Cartan matrix for a raising generator and its negative for a
lowering generator. -/
def rootGeneratorWeight : Fin n ⊕ Fin n → Fin n → ℤ
  | .inl i => fun j => CartanMatrix.D n i j
  | .inr i => fun j => -CartanMatrix.D n i j

/-- The weight of a raising generator is the corresponding Cartan matrix row. -/
@[simp]
theorem rootGeneratorWeight_inl (i j : Fin n) :
    rootGeneratorWeight n (.inl i) j = CartanMatrix.D n i j := by
  simp [rootGeneratorWeight]

/-- The weight of a lowering generator is the negative of the Cartan matrix row. -/
@[simp]
theorem rootGeneratorWeight_inr (i j : Fin n) :
    rootGeneratorWeight n (.inr i) j = -CartanMatrix.D n i j := by
  simp [rootGeneratorWeight]

/-- Each numbered signed simple-root weight is nonzero as an integral character. -/
theorem rootGeneratorWeight_ne_zero (k : Fin n ⊕ Fin n) :
    rootGeneratorWeight n k ≠ 0 := by
  intro h
  have hdiag := congrFun h (Sum.elim id id k)
  cases k <;> simp [rootGeneratorWeight_inl, rootGeneratorWeight_inr,
    CartanMatrix.D_diag] at hdiag

/-! ### The numbered generators sit at the named simple roots

Neither identification below is a `simp` lemma. Their left-hand sides are already `simp`-normal:
`rootGeneratorWeight_inl` and `rootGeneratorWeight_inr` rewrite an applied weight to an entry of
`CartanMatrix.D n`, and orienting these identifications towards the datum would undo that. -/

/-- **The weight of the `i`-th raising generator is the `i`-th simple root of the uniform pinned
type-`Dₙ` datum.** This is the dispatcher form consumed by a construction indexed by a Dynkin
type rather than by an explicit orthogonal Lie algebra. -/
theorem rootGeneratorWeight_inl_eq_root_simpleIndex (i : Fin n) :
    rootGeneratorWeight n (.inl i) =
      ((DynkinType.D n).simplyConnectedRootDatum (DynkinType.valid_D.mpr hn)).root
        ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i) := by
  -- The rank of `D n` is definitionally `n`, but the dependent root index prevents rewriting the
  -- dispatcher equation directly. Both sides are instead identified with the Cartan-matrix row.
  refine Eq.trans ?_
    (DynkinType.root_simpleIndex (DynkinType.D n) (DynkinType.valid_D.mpr hn) i).symm
  rw [DynkinType.cartanMatrix_D]
  funext j
  rw [rootGeneratorWeight_inl]

/-- **The weight of the `i`-th lowering generator is the negative of the `i`-th simple root of the
uniform pinned type-`Dₙ` datum.** -/
theorem rootGeneratorWeight_inr_eq_neg_root_simpleIndex (i : Fin n) :
    rootGeneratorWeight n (.inr i) =
      -((DynkinType.D n).simplyConnectedRootDatum (DynkinType.valid_D.mpr hn)).root
        ((DynkinType.D n).simpleIndex (DynkinType.valid_D.mpr hn) i) := by
  -- Relating the two signs first keeps that step indexed by `Fin n`, rather than by the
  -- definitionally equal but differently spelled rank of `D n` that the root datum carries.
  have hneg : rootGeneratorWeight n (.inr i) = -rootGeneratorWeight n (.inl i) := by
    funext j
    simp only [rootGeneratorWeight_inr, Pi.neg_apply, rootGeneratorWeight_inl]
  exact hneg.trans (congrArg Neg.neg (rootGeneratorWeight_inl_eq_root_simpleIndex n hn i))

private theorem chainCartanCoeff (i j : Fin n) (hi : (i : ℕ) + 1 < n) :
    DynkinType.typeDSimpleRoot n (by omega) j i -
        DynkinType.typeDSimpleRoot n (by omega) j (chainNext n i hi) =
      CartanMatrix.D n i.rev j := by
  rw [← DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot (by omega) i.rev j,
    DynkinType.typeDSimpleRoot_rev,
    DynkinType.typeDBourbakiSimpleRoot_of_add_one_lt (by omega) hi, sub_dotProduct,
    single_dotProduct, single_dotProduct]
  simp [chainNext]

private theorem forkCartanCoeff (i j : Fin n) (hi : ¬(i : ℕ) + 1 < n) :
    DynkinType.typeDSimpleRoot n (by omega) j (forkLeft n hn) +
        DynkinType.typeDSimpleRoot n (by omega) j (forkRight n hn) =
      CartanMatrix.D n i.rev j := by
  rw [← DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot (by omega) i.rev j,
    DynkinType.typeDSimpleRoot_rev,
    DynkinType.typeDBourbakiSimpleRoot_of_not_add_one_lt (by omega) hi, add_dotProduct,
    single_dotProduct, single_dotProduct]
  simp [forkLeft, forkRight]

private theorem lie_typeDDiagonalMatrix_raisingMatrix_of_chain {K : Type*} [CommRing K]
    (i j : Fin n) (hi : (i : ℕ) + 1 < n) :
    ⁅typeDDiagonalMatrix (fun a => (DynkinType.typeDSimpleRoot n (by omega) j a : K)),
        raisingMatrix (K := K) n hn i.rev⁆ =
      (CartanMatrix.D n i.rev j : K) • raisingMatrix n hn i.rev := by
  rw [raisingMatrix_of_chain n hn hi]
  have hcoeff := congrArg (fun z : ℤ => (z : K)) (chainCartanCoeff n hn i j hi)
  simp only [Int.cast_sub] at hcoeff
  ext (a | a) (b | b)
  · simp only [Matrix.transpose_single, typeDDiagonalMatrix_lie_apply,
      typeDDiagonalValue_inl, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simpa only [mul_one] using hcoeff
    · simp only [mul_zero]
  · simp [typeDDiagonalMatrix_lie_apply, Matrix.fromBlocks]
  · simp [typeDDiagonalMatrix_lie_apply, Matrix.fromBlocks]
  · simp only [Matrix.transpose_single, typeDDiagonalMatrix_lie_apply,
      typeDDiagonalValue_inr, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      linear_combination -hcoeff
    · simp only [neg_zero, mul_zero]

private theorem lie_typeDDiagonalMatrix_raisingMatrix_of_fork {K : Type*} [CommRing K]
    (i j : Fin n) (hi : ¬(i : ℕ) + 1 < n) :
    ⁅typeDDiagonalMatrix (fun a => (DynkinType.typeDSimpleRoot n (by omega) j a : K)),
        raisingMatrix (K := K) n hn i.rev⁆ =
      (CartanMatrix.D n i.rev j : K) • raisingMatrix n hn i.rev := by
  rw [raisingMatrix_of_fork n hn hi]
  have hcoeff := congrArg (fun z : ℤ => (z : K)) (forkCartanCoeff n hn i j hi)
  simp only [Int.cast_add] at hcoeff
  have hne := forkLeft_ne_forkRight n hn
  ext (a | a) (b | b)
  · simp [typeDDiagonalMatrix_lie_apply, Matrix.fromBlocks]
  · by_cases h₁ : forkLeft n hn = a ∧ forkRight n hn = b
    · have h₂ : ¬(forkRight n hn = a ∧ forkLeft n hn = b) := by
        rintro ⟨hra, _⟩
        exact forkLeft_ne_forkRight n hn (h₁.1.trans hra.symm)
      rcases h₁ with ⟨rfl, rfl⟩
      simpa [typeDDiagonalMatrix_lie_apply, Matrix.fromBlocks, Matrix.single_apply, hne]
        using hcoeff
    · by_cases h₂ : forkRight n hn = a ∧ forkLeft n hn = b
      · rcases h₂ with ⟨rfl, rfl⟩
        simpa [typeDDiagonalMatrix_lie_apply, Matrix.fromBlocks, Matrix.single_apply,
          hne, add_comm] using congrArg Neg.neg hcoeff
      · simp [typeDDiagonalMatrix_lie_apply, Matrix.fromBlocks, h₁, h₂]
  · simp [typeDDiagonalMatrix_lie_apply, Matrix.fromBlocks]
  · simp [typeDDiagonalMatrix_lie_apply, Matrix.fromBlocks]

private theorem lie_typeDDiagonalMatrix_raisingMatrix {K : Type*} [CommRing K]
    (i j : Fin n) :
    ⁅typeDDiagonalMatrix (fun a => (DynkinType.typeDSimpleRoot n (by omega) j a : K)),
        raisingMatrix (K := K) n hn i⁆ =
      (CartanMatrix.D n i j : K) • raisingMatrix n hn i := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  by_cases hi : (i : ℕ) + 1 < n
  · exact lie_typeDDiagonalMatrix_raisingMatrix_of_chain n hn i j hi
  · exact lie_typeDDiagonalMatrix_raisingMatrix_of_fork n hn i j hi

private theorem lie_typeDDiagonalMatrix_loweringMatrix {K : Type*} [CommRing K]
    (i j : Fin n) :
    ⁅typeDDiagonalMatrix (fun a => (DynkinType.typeDSimpleRoot n (by omega) j a : K)),
        loweringMatrix (K := K) n hn i⁆ =
      (-CartanMatrix.D n i j : K) • loweringMatrix n hn i := by
  ext a b
  have h := congrFun (congrFun (lie_typeDDiagonalMatrix_raisingMatrix (K := K) n hn i j) b) a
  rw [typeDDiagonalMatrix_lie_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [typeDDiagonalMatrix_lie_apply, loweringMatrix, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  linear_combination -h

/-- The numbered Cartan generators act on the numbered root generators through the type-`D`
Cartan matrix, with the opposite weight on lowering generators. -/
@[simp]
theorem lie_cartanGenerator_rootGenerator {K : Type*} [CommRing K]
    (k : Fin n ⊕ Fin n) (j : Fin n) :
    ⁅cartanGenerator (K := K) n hn j, rootGenerator (K := K) n hn k⁆ =
      ((rootGeneratorWeight n k j : ℤ) : K) • rootGenerator (K := K) n hn k := by
  apply Subtype.ext
  cases k with
  | inl i =>
      rw [LieSubalgebra.coe_bracket, SetLike.val_smul, val_cartanGenerator,
        val_rootGenerator_inl, rootGeneratorWeight_inl]
      -- The subtype coercions have been rewritten away; state the resulting ambient matrix goal
      -- explicitly so that the private Cartan-action lemma applies.
      change ⁅typeDDiagonalMatrix (fun a => (DynkinType.typeDSimpleRoot n (by omega) j a : K)),
          raisingMatrix n hn i⁆ = (CartanMatrix.D n i j : K) • raisingMatrix n hn i
      exact lie_typeDDiagonalMatrix_raisingMatrix n hn i j
  | inr i =>
      rw [LieSubalgebra.coe_bracket, SetLike.val_smul, val_cartanGenerator,
        val_rootGenerator_inr, rootGeneratorWeight_inr, Int.cast_neg]
      -- As in the raising case, this bridge exposes the ambient matrix equality hidden by the
      -- Lie-subalgebra and scalar-action coercions.
      change ⁅typeDDiagonalMatrix (fun a => (DynkinType.typeDSimpleRoot n (by omega) j a : K)),
          loweringMatrix n hn i⁆ = (-CartanMatrix.D n i j : K) • loweringMatrix n hn i
      exact lie_typeDDiagonalMatrix_loweringMatrix n hn i j

/-! ## Generator brackets -/

/-- The numbered Cartan generators commute. -/
@[simp]
theorem lie_cartanGenerator_cartanGenerator {K : Type*} [CommRing K] (i j : Fin n) :
    ⁅cartanGenerator (K := K) n hn i, cartanGenerator (K := K) n hn j⁆ = 0 :=
  congrArg Subtype.val (trivial_lie_zero (typeDDiagonalCartan K (Fin n))
    (typeDDiagonalCartan K (Fin n))
    ⟨_, cartanGenerator_mem_typeDDiagonalCartan n hn i⟩
    ⟨_, cartanGenerator_mem_typeDDiagonalCartan n hn j⟩)

private theorem lie_raisingMatrix_loweringMatrix_self {K : Type*} [CommRing K] (i : Fin n) :
    ⁅raisingMatrix (K := K) n hn i, loweringMatrix (K := K) n hn i⁆ =
      typeDDiagonalMatrix (fun j => (DynkinType.typeDSimpleRoot n (by omega) i j : K)) := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  rw [DynkinType.typeDSimpleRoot_rev]
  by_cases hi : (i : ℕ) + 1 < n
  · rw [raisingMatrix_of_chain n hn hi, loweringMatrix_of_chain n hn hi,
      LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, DynkinType.typeDBourbakiSimpleRoot_of_add_one_lt (by omega) hi]
    ext (a | a) (b | b) <;>
      by_cases hab : a = b
    all_goals simp_all [Matrix.fromBlocks, typeDDiagonalMatrix_apply,
      Matrix.transpose_single, Matrix.single_apply, Pi.single_apply, chainNext,
      eq_comm, Fin.ext_iff]
    all_goals omega
  · rw [raisingMatrix_of_fork n hn hi, loweringMatrix_of_fork n hn hi,
      LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.sub_mul, Matrix.mul_sub,
      DynkinType.typeDBourbakiSimpleRoot_of_not_add_one_lt (by omega) hi]
    have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := forkLeft_ne_forkRight n hn
    ext (a | a) (b | b) <;>
      by_cases hab : a = b
    all_goals simp_all [Matrix.fromBlocks, typeDDiagonalMatrix_apply, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.single_apply, Pi.single_apply, forkLeft, forkRight,
      eq_comm, Fin.ext_iff]
    all_goals split_ifs <;> simp_all [add_comm]

private theorem lie_raisingMatrix_loweringMatrix_chain_fork {K : Type*} [CommRing K]
    (i j : Fin n) (hi : (i : ℕ) + 1 < n) (hj : ¬(j : ℕ) + 1 < n) :
    ⁅raisingMatrix (K := K) n hn i.rev, loweringMatrix (K := K) n hn j.rev⁆ = 0 := by
  have hir : i ≠ forkRight n hn := fun h => (not_add_one_lt_iff_eq_forkRight n hn i).2 h hi
  by_cases hil : i = forkLeft n hn
  · subst i
    have hne := forkLeft_ne_forkRight n hn
    rw [raisingMatrix_of_chain n hn hi, loweringMatrix_of_fork n hn hj,
      LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;>
      simp [Matrix.fromBlocks, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_single,
        hne, hne.symm]
  · rw [raisingMatrix_of_chain n hn hi, loweringMatrix_of_fork n hn hj,
      LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;>
      simp [Matrix.fromBlocks, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_single,
        hil, Ne.symm hil, hir, Ne.symm hir]

private theorem lie_raisingMatrix_loweringMatrix_of_ne {K : Type*} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) :
    ⁅raisingMatrix (K := K) n hn i, loweringMatrix (K := K) n hn j⁆ = 0 := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  replace hij : i ≠ j := fun h => hij (congrArg Fin.rev h)
  by_cases hi : (i : ℕ) + 1 < n
  · by_cases hj : (j : ℕ) + 1 < n
    · have hnext : chainNext n i hi ≠ chainNext n j hj := by
        intro h
        apply hij
        apply Fin.ext
        simp [chainNext, Fin.ext_iff] at h ⊢
        omega
      rw [raisingMatrix_of_chain n hn hi, loweringMatrix_of_chain n hn hj,
        LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      ext (a | a) (b | b) <;>
        simp [Matrix.fromBlocks, Matrix.transpose_single, hij, hij.symm, hnext, hnext.symm]
    · exact lie_raisingMatrix_loweringMatrix_chain_fork n hn i j hi hj
  · by_cases hj : (j : ℕ) + 1 < n
    · apply Matrix.transpose_injective
      rw [Matrix.lie_transpose]
      simpa [loweringMatrix] using
        lie_raisingMatrix_loweringMatrix_chain_fork (K := K) n hn j i hj hi
    · exact absurd ((not_add_one_lt_iff_eq_forkRight n hn i).1 hi |>.trans
        ((not_add_one_lt_iff_eq_forkRight n hn j).1 hj).symm) hij

private theorem lie_raisingMatrix_raisingMatrix_chain_chain_of_cartan_eq_zero
    {K : Type*} [CommRing K] (i j : Fin n) (hi : (i : ℕ) + 1 < n)
    (hj : (j : ℕ) + 1 < n) (hij : CartanMatrix.D n i.rev j.rev = 0) :
    ⁅raisingMatrix (K := K) n hn i.rev, raisingMatrix (K := K) n hn j.rev⁆ = 0 := by
  have hforward : chainNext n i hi ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    simp only [chainNext] at hval
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_rev] at hij
    split_ifs at hij <;> omega
  have hback : chainNext n j hj ≠ i := by
    intro h
    have hval := congrArg Fin.val h
    simp only [chainNext] at hval
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_rev] at hij
    split_ifs at hij <;> omega
  rw [raisingMatrix_of_chain n hn hi, raisingMatrix_of_chain n hn hj,
    LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [Matrix.transpose_single, Matrix.single_mul_single_of_ne _ _ _ _ hforward,
    Matrix.single_mul_single_of_ne _ _ _ _ hback, hforward.symm, hback.symm]

private theorem lie_raisingMatrix_raisingMatrix_chain_fork_of_cartan_eq_zero
    {K : Type*} [CommRing K] (i j : Fin n) (hi : (i : ℕ) + 1 < n)
    (hj : ¬(j : ℕ) + 1 < n) (hij : CartanMatrix.D n i.rev j.rev = 0) :
    ⁅raisingMatrix (K := K) n hn i.rev, raisingMatrix (K := K) n hn j.rev⁆ = 0 := by
  have hne := forkLeft_ne_forkRight n hn
  have hjfork : j = forkRight n hn := (not_add_one_lt_iff_eq_forkRight n hn j).1 hj
  by_cases hil : i = forkLeft n hn
  · subst i
    rw [raisingMatrix_of_chain n hn hi, raisingMatrix_of_fork n hn hj,
      LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_single, Matrix.mul_sub, Matrix.sub_mul, hne, hne.symm]
  · have hinextl : chainNext n i hi ≠ forkLeft n hn := by
      intro h
      have hval := congrArg Fin.val h
      simp only [chainNext, forkLeft] at hval
      simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_rev] at hij
      split_ifs at hij <;> omega
    have hinextr : chainNext n i hi ≠ forkRight n hn := by
      intro h
      have hval := congrArg Fin.val h
      simp only [chainNext, forkRight] at hval
      apply hil
      apply Fin.ext
      simp [forkLeft]
      omega
    rw [raisingMatrix_of_chain n hn hi, raisingMatrix_of_fork n hn hj,
      LieRing.of_associative_ring_bracket, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_single, Matrix.mul_sub, Matrix.sub_mul, hinextl, hinextr,
      hinextl.symm, hinextr.symm]

private theorem lie_raisingMatrix_raisingMatrix_of_cartan_eq_zero
    {K : Type*} [CommRing K] (i j : Fin n) (hij : CartanMatrix.D n i j = 0) :
    ⁅raisingMatrix (K := K) n hn i, raisingMatrix (K := K) n hn j⁆ = 0 := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  by_cases hi : (i : ℕ) + 1 < n
  · by_cases hj : (j : ℕ) + 1 < n
    · exact lie_raisingMatrix_raisingMatrix_chain_chain_of_cartan_eq_zero
        n hn i j hi hj hij
    · exact lie_raisingMatrix_raisingMatrix_chain_fork_of_cartan_eq_zero n hn i j hi hj hij
  · by_cases hj : (j : ℕ) + 1 < n
    · rw [← lie_skew]
      have hji : CartanMatrix.D n j.rev i.rev = 0 := by
        exact ((CartanMatrix.D_isSymm n).apply j.rev i.rev).symm.trans hij
      rw [lie_raisingMatrix_raisingMatrix_chain_fork_of_cartan_eq_zero n hn j i hj hi hji,
        neg_zero]
    · have heq : i = j := (not_add_one_lt_iff_eq_forkRight n hn i).1 hi |>.trans
        ((not_add_one_lt_iff_eq_forkRight n hn j).1 hj).symm
      subst j
      simp [CartanMatrix.D] at hij

/-- A raising generator squares to zero as an endomorphism of the standard split module. -/
@[simp]
theorem raisingMatrix_mul_self {K : Type*} [Ring K] (i : Fin n) :
    raisingMatrix (K := K) n hn i * raisingMatrix n hn i = 0 := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  by_cases hi : (i : ℕ) + 1 < n
  · rw [raisingMatrix_of_chain n hn hi, Matrix.fromBlocks_multiply]
    have hne := ne_chainNext n i hi
    simp [Matrix.transpose_single, Matrix.single_mul_single_of_ne, hne, hne.symm]
  · rw [raisingMatrix_of_fork n hn hi, Matrix.fromBlocks_multiply]
    simp

private theorem raisingMatrix_mul_raisingMatrix_mul_self {K : Type*} [CommRing K]
    (i j : Fin n) :
    raisingMatrix (K := K) n hn i * raisingMatrix (K := K) n hn j *
        raisingMatrix (K := K) n hn i = 0 := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  by_cases hi : (i : ℕ) + 1 < n
  · by_cases hj : (j : ℕ) + 1 < n
    · rw [raisingMatrix_of_chain n hn hi, raisingMatrix_of_chain n hn hj,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext (a | a) (b | b) <;>
        simp [Matrix.fromBlocks, Matrix.transpose_single, Matrix.single_mul_mul_single,
          Matrix.single_apply, chainNext, Fin.ext_iff] <;>
        omega
    · rw [raisingMatrix_of_chain n hn hi, raisingMatrix_of_fork n hn hj,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have hne := forkLeft_ne_forkRight n hn
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_single,
        Matrix.single_mul_mul_single, Matrix.single_apply]
      split_ifs with h₁ h₂ <;> simp_all
  · by_cases hj : (j : ℕ) + 1 < n
    · rw [raisingMatrix_of_fork n hn hi, raisingMatrix_of_chain n hn hj,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp
    · rw [raisingMatrix_of_fork n hn hi, raisingMatrix_of_fork n hn hj,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp

private theorem lie_raisingMatrix_lie_raisingMatrix {K : Type*} [CommRing K]
    (i j : Fin n) :
    ⁅raisingMatrix (K := K) n hn i,
      ⁅raisingMatrix (K := K) n hn i, raisingMatrix (K := K) n hn j⁆⁆ = 0 := by
  have hleft : raisingMatrix (K := K) n hn i *
      (raisingMatrix n hn i * raisingMatrix n hn j) = 0 := by
    rw [← mul_assoc, raisingMatrix_mul_self n hn i, zero_mul]
  have hmiddle : raisingMatrix (K := K) n hn i *
      (raisingMatrix n hn j * raisingMatrix n hn i) = 0 := by
    rw [← mul_assoc, raisingMatrix_mul_raisingMatrix_mul_self n hn i j]
  have hmiddle' : (raisingMatrix (K := K) n hn i * raisingMatrix n hn j) *
      raisingMatrix n hn i = 0 := raisingMatrix_mul_raisingMatrix_mul_self n hn i j
  have hright : (raisingMatrix (K := K) n hn j * raisingMatrix n hn i) *
      raisingMatrix n hn i = 0 := by
    rw [mul_assoc, raisingMatrix_mul_self n hn i, mul_zero]
  rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
  rw [Matrix.mul_sub, Matrix.sub_mul, hleft, hmiddle, hmiddle', hright]
  simp

private theorem lie_loweringMatrix_loweringMatrix_of_cartan_eq_zero
    {K : Type*} [CommRing K] (i j : Fin n) (hij : CartanMatrix.D n i j = 0) :
    ⁅loweringMatrix (K := K) n hn i, loweringMatrix (K := K) n hn j⁆ = 0 := by
  have hji : CartanMatrix.D n j i = 0 :=
    ((CartanMatrix.D_isSymm n).apply j i).symm.trans hij
  apply Matrix.transpose_injective
  rw [Matrix.lie_transpose]
  simpa [loweringMatrix] using
    lie_raisingMatrix_raisingMatrix_of_cartan_eq_zero (K := K) n hn j i hji

private theorem lie_loweringMatrix_lie_loweringMatrix {K : Type*} [CommRing K]
    (i j : Fin n) :
    ⁅loweringMatrix (K := K) n hn i,
      ⁅loweringMatrix (K := K) n hn i, loweringMatrix (K := K) n hn j⁆⁆ = 0 := by
  apply Matrix.transpose_injective
  rw [Matrix.lie_transpose, Matrix.lie_transpose]
  simp only [loweringMatrix, Matrix.transpose_transpose, Matrix.transpose_zero]
  rw [← lie_skew (raisingMatrix n hn j) (raisingMatrix n hn i), neg_lie,
    lie_skew (raisingMatrix n hn i) (⁅raisingMatrix n hn i, raisingMatrix n hn j⁆)]
  exact lie_raisingMatrix_lie_raisingMatrix n hn i j

/-- Raising generators at nonadjacent type-`D` nodes commute. -/
@[simp]
theorem lie_rootGenerator_inl_inl_of_cartan_eq_zero {K : Type*} [CommRing K]
    {i j : Fin n} (hij : CartanMatrix.D n i j = 0) :
    ⁅rootGenerator (K := K) n hn (.inl i), rootGenerator (K := K) n hn (.inl j)⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_rootGenerator_inl, val_rootGenerator_inl]
  -- Rewriting removes the subtype coercions but leaves the ambient bracket definition folded;
  -- expose the matrix equality so that the private bracket lemma applies.
  change ⁅raisingMatrix n hn i, raisingMatrix n hn j⁆ = 0
  exact lie_raisingMatrix_raisingMatrix_of_cartan_eq_zero n hn i j hij

/-- Lowering generators at nonadjacent type-`D` nodes commute. -/
@[simp]
theorem lie_rootGenerator_inr_inr_of_cartan_eq_zero {K : Type*} [CommRing K]
    {i j : Fin n} (hij : CartanMatrix.D n i j = 0) :
    ⁅rootGenerator (K := K) n hn (.inr i), rootGenerator (K := K) n hn (.inr j)⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_rootGenerator_inr, val_rootGenerator_inr]
  -- As in the raising case, state the ambient matrix equality hidden by the Lie-subalgebra
  -- bracket before applying the private bracket lemma.
  change ⁅loweringMatrix n hn i, loweringMatrix n hn j⁆ = 0
  exact lie_loweringMatrix_loweringMatrix_of_cartan_eq_zero n hn i j hij

/-- The raising generators satisfy the simply-laced type-`D` adjacent-node Serre relation.
The formula holds for every pair of nodes, including the nonadjacent and diagonal cases. -/
@[simp]
theorem lie_rootGenerator_inl_lie_rootGenerator_inl {K : Type*} [CommRing K]
    (i j : Fin n) :
    ⁅rootGenerator (K := K) n hn (.inl i),
      ⁅rootGenerator (K := K) n hn (.inl i), rootGenerator (K := K) n hn (.inl j)⁆⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, val_rootGenerator_inl,
    val_rootGenerator_inl]
  -- The two rewritten subtype brackets are definitionally the following nested ambient bracket;
  -- make that bridge explicit so that the private Serre lemma applies.
  change ⁅raisingMatrix n hn i, ⁅raisingMatrix n hn i, raisingMatrix n hn j⁆⁆ = 0
  exact lie_raisingMatrix_lie_raisingMatrix n hn i j

/-- The lowering generators satisfy the simply-laced type-`D` adjacent-node Serre relation.
The formula holds for every pair of nodes, including the nonadjacent and diagonal cases. -/
@[simp]
theorem lie_rootGenerator_inr_lie_rootGenerator_inr {K : Type*} [CommRing K]
    (i j : Fin n) :
    ⁅rootGenerator (K := K) n hn (.inr i),
      ⁅rootGenerator (K := K) n hn (.inr i), rootGenerator (K := K) n hn (.inr j)⁆⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, val_rootGenerator_inr,
    val_rootGenerator_inr]
  -- As above, expose the nested ambient matrix bracket hidden by the subtype coercions before
  -- applying the private Serre lemma.
  change ⁅loweringMatrix n hn i, ⁅loweringMatrix n hn i, loweringMatrix n hn j⁆⁆ = 0
  exact lie_loweringMatrix_lie_loweringMatrix n hn i j

/-- A raising generator bracketed with a lowering generator is the corresponding Cartan
generator on the diagonal and zero off the diagonal. -/
@[simp]
theorem lie_rootGenerator_inl_inr {K : Type*} [CommRing K] (i j : Fin n) :
    ⁅rootGenerator (K := K) n hn (.inl i), rootGenerator (K := K) n hn (.inr j)⁆ =
      if i = j then cartanGenerator (K := K) n hn i else 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_rootGenerator_inl, val_rootGenerator_inr]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, val_cartanGenerator]
    exact lie_raisingMatrix_loweringMatrix_self n hn i
  · rw [ite_eq_right hij]
    -- Rewriting the conditional and subtype coercions leaves this ambient bracket only
    -- definitionally visible; state it explicitly for the private off-diagonal lemma.
    change ⁅raisingMatrix n hn i, loweringMatrix n hn j⁆ = 0
    exact lie_raisingMatrix_loweringMatrix_of_ne n hn i j hij

/-- A lowering generator bracketed with a raising generator is the negative corresponding Cartan
generator on the diagonal and zero off the diagonal. -/
@[simp]
theorem lie_rootGenerator_inr_inl {K : Type*} [CommRing K] (i j : Fin n) :
    ⁅rootGenerator (K := K) n hn (.inr i), rootGenerator (K := K) n hn (.inl j)⁆ =
      if i = j then -cartanGenerator (K := K) n hn i else 0 := by
  calc
    ⁅rootGenerator n hn (.inr i), rootGenerator n hn (.inl j)⁆ =
        -⁅rootGenerator n hn (.inl j), rootGenerator n hn (.inr i)⁆ := (lie_skew _ _).symm
    _ = -(if j = i then cartanGenerator n hn j else 0) := by
      rw [lie_rootGenerator_inl_inr]
    _ = if i = j then -cartanGenerator n hn i else 0 := by
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, Ne.symm hij]

/-- **The numbered raising and lowering generators at a type-`D` node form an `sl₂` triple.** -/
theorem isSl2Triple_rootGenerator {K : Type*} [CommRing K] [Nontrivial K]
    (i : Fin n) :
    _root_.IsSl2Triple (cartanGenerator (K := K) n hn i)
      (rootGenerator (K := K) n hn (.inl i))
      (rootGenerator (K := K) n hn (.inr i)) where
  h_ne_zero := by
    intro hzero
    obtain ⟨i, rfl⟩ := Fin.rev_surjective i
    have hentry :
        (cartanGenerator (K := K) n hn i.rev : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
            (.inl i) (.inl i) = 0 := by
      simpa using congrArg
        (fun A : LieAlgebra.Orthogonal.typeD (Fin n) K =>
          (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (.inl i) (.inl i)) hzero
    rw [val_cartanGenerator] at hentry
    simp only [typeDDiagonalMatrix_apply, typeDDiagonalValue_inl, ↓reduceIte,
      DynkinType.typeDSimpleRoot_rev] at hentry
    by_cases hi : (i : ℕ) + 1 < n
    · rw [DynkinType.typeDBourbakiSimpleRoot_of_add_one_lt (by omega) hi] at hentry
      have hne : i ≠ ⟨(i : ℕ) + 1, hi⟩ := by simp [Fin.ext_iff]
      simp [hne] at hentry
    · have hi_last : i = ⟨n - 1, by omega⟩ := (not_add_one_lt_iff_eq_forkRight n hn i).1 hi
      rw [hi_last, DynkinType.typeDBourbakiSimpleRoot_of_not_add_one_lt (by omega)] at hentry
      · have hne : n - 1 ≠ n - 2 := by omega
        simp [Fin.ext_iff, hne] at hentry
      · omega
  lie_e_f := by simp
  lie_h_e_nsmul := by
    rw [lie_cartanGenerator_rootGenerator, rootGeneratorWeight_inl, CartanMatrix.D_diag]
    simp only [Int.cast_smul_eq_zsmul, two_zsmul, two_nsmul]
  lie_h_f_nsmul := by
    rw [lie_cartanGenerator_rootGenerator, rootGeneratorWeight_inr, CartanMatrix.D_diag]
    simp only [Int.cast_smul_eq_zsmul, neg_zsmul, two_zsmul, two_nsmul]

/-! ## Nilpotence in the standard representation -/

/-- A lowering generator squares to zero as an endomorphism of the standard split module. -/
@[simp]
theorem loweringMatrix_mul_self {K : Type*} [Ring K] (i : Fin n) :
    loweringMatrix (K := K) n hn i * loweringMatrix n hn i = 0 := by
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  by_cases hi : (i : ℕ) + 1 < n
  · rw [loweringMatrix_of_chain n hn hi, Matrix.fromBlocks_multiply]
    have hne := ne_chainNext n i hi
    simp [Matrix.transpose_single, Matrix.single_mul_single_of_ne, hne, hne.symm]
  · rw [loweringMatrix_of_fork n hn hi, Matrix.fromBlocks_multiply]
    simp

/-- Every numbered type-`D` root generator squares to zero in the standard representation. -/
@[simp]
theorem val_rootGenerator_mul_self {K : Type*} [CommRing K] (k : Fin n ⊕ Fin n) :
    (rootGenerator (K := K) n hn k : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
        (rootGenerator (K := K) n hn k : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 0 := by
  cases k with
  | inl i => simp
  | inr i => simp

end TauCeti.TypeDStd
