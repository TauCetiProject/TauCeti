/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Basic
public import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.Algebra.Group.Submonoid.Closure

/-!
# The simply connected root datum of type `Dₙ`

This file constructs, uniformly in the rank `n ≥ 4`, the pinned integral root datum of type `Dₙ` on
the character and cocharacter lattices `Fin n → ℤ`. The character lattice is written in the
fundamental-weight basis and the cocharacter lattice in the simple-coroot basis, so the `i`-th
simple root is the `i`-th row of the Cartan matrix `CartanMatrix.D n` and the `i`-th simple coroot
is the `i`-th standard basis vector. The nodes are numbered as in Mathlib's `CartanMatrix.D`, which
is the reverse of Bourbaki's Plate IV.

## The coordinates

Simple roots and coordinates alike are indexed from zero throughout: the simple root at index `i` is
Bourbaki's node `n - i`, so the fork nodes are at indices `0` and `1` and the branch node at index
`2`, and `e_j` is the zero-based coordinate `j`.

The classical model is `ℤ ^ n` with the dot product: the `2 * n * (n - 1)` roots are the vectors
`±e_a ± e_b` with `a ≠ b`, which are exactly the integral vectors of squared length two, and the
simple roots are `α₀ = e_{n-2} + e_{n-1}` and `αᵢ = e_{n-1-i} - e_{n-i}` for `0 < i`. That model,
its enumeration by `Fin (2 * n * (n - 1))` with the simple roots first, the expansion of every root
in the simple roots, their linear independence and reflection in a root are all supplied by
`TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.Basic` and are consumed here rather than rebuilt.

Type `Dₙ` is simply laced, so `α^∨ = α` under the dot product and both pinned lattices are images
of the one classical model:

```text
typeDWeight x = (x ⬝ᵥ αⱼ)ⱼ,      typeDSimpleRootCoordinates x = the coefficients of x in the αᵢ.
```

The first records a vector by its pairings against the simple coroots, the second by its
coordinates in the simple coroots. Because the second family reconstructs the classical vector,
the pinned pairing is the classical dot product, `typeDWeight_dotProduct_coordinates`, and every
axiom of the datum reduces to a statement about `⬝ᵥ` on `ℤ ^ n`.

The roots are indexed by `Fin (2 * n * (n - 1))` through `TauCeti.DynkinType.typeDRootEquiv`, whose
first `n` values are the simple roots in the order of `CartanMatrix.D`. That index type is
`Fin (DynkinType.D n).numRoots`, since `(DynkinType.D n).numRoots` is `2 * n * (n - 1)` by
definition.

Only the coroots are asked to span their lattice, and only that half is recorded, in
`corootSpan_typeDSimplyConnectedRootDatum_eq_top`. The roots span the root lattice, which sits
inside the weight lattice with index four (Bourbaki, Plate IV), so the datum is a `RootDatum`
carrying no `RootPairing.IsRootSystem` instance. That asymmetry is what "simply connected" means
here.

## Main definitions

* `TauCeti.DynkinType.typeDSimplyConnectedRootDatum`: the pinned root datum of type `Dₙ`.
* `TauCeti.DynkinType.typeDSimplyConnectedBase`: the base formed by the first `n` root indices.

## Main results

* `TauCeti.DynkinType.root_typeDSimpleIndex` and `TauCeti.DynkinType.coroot_typeDSimpleIndex`: the
  `i`-th simple root is the `i`-th row of `CartanMatrix.D n` and the `i`-th simple coroot is
  `Pi.single i 1`, which is what pins the two lattices as the weight and coroot lattices.
* `TauCeti.DynkinType.toLinearMap_typeDSimplyConnectedRootDatum` and
  `TauCeti.DynkinType.toLinearMap_typeDSimplyConnectedRootDatum_single_single`: the pinned pairing
  is the classical dot product, and the standard basis of the character lattice is the family of
  fundamental weights.
* `TauCeti.DynkinType.hasCartanType_typeDSimplyConnectedRootDatum`: the pinned base has Cartan type
  `D n`.
* `TauCeti.DynkinType.corootSpan_typeDSimplyConnectedRootDatum_eq_top`: the coroots span the
  cocharacter lattice, the simply connected condition.

## References

The coordinates follow Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate IV, and
Humphreys, *Introduction to Lie Algebras and Representation Theory*, section 12.1; the node
numbering is the reverse of theirs. The layout of the file follows its sibling
`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic` (#2594), whose type-agnostic
scaffolding — the perfect pairing, the pinned support, the Cartan-type criterion and the coroot span
— now lives in `TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Basic` and is shared with
this file.
-/

public section

namespace TauCeti

open Function Set Submodule

namespace DynkinType

variable {n : ℕ}

/-- A combination of the simple roots orthogonal to every simple root is orthogonal to itself,
hence zero. This is the nondegeneracy behind both injectivity of the roots and linear independence
of the simple ones. -/
private lemma sum_smul_typeDSimpleRoot_eq_zero (hn : 4 ≤ n) {c : Fin n → ℤ}
    (h : ∀ j,
      (∑ i : Fin n, c i • typeDSimpleRoot n (by omega) i) ⬝ᵥ typeDSimpleRoot n (by omega) j = 0) :
    ∑ i : Fin n, c i • typeDSimpleRoot n (by omega) i = 0 := by
  refine dotProduct_self_eq_zero.mp ?_
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, h i, smul_zero]

/-! ## The two pinned coordinate families -/

/-- The character-lattice coordinates of a classical vector of type `Dₙ`: its pairings against the
simple coroots, which for a simply laced type are the simple roots. Reading the
simple roots as the rows of a matrix exhibits this as a linear map. -/
private def typeDWeight (n : ℕ) (hn : 4 ≤ n) : (Fin n → ℤ) →ₗ[ℤ] Fin n → ℤ :=
  (Matrix.of (typeDSimpleRoot n (by omega))).mulVecLin

private lemma typeDWeight_apply (hn : 4 ≤ n) (x : Fin n → ℤ) (j : Fin n) :
    typeDWeight n hn x j = x ⬝ᵥ typeDSimpleRoot n (by omega) j := by
  rw [typeDWeight, Matrix.mulVecLin_apply]
  exact dotProduct_comm _ _

/-- **The pinned pairing is the classical dot product.** Pairing the weight coordinates of a vector
against the coefficients of an integral vector of even coordinate sum, such as a root, evaluates
the first vector on the second, because the coefficients reconstruct it. -/
private lemma typeDWeight_dotProduct_coordinates (hn : 4 ≤ n) (x : Fin n → ℤ) {y : Fin n → ℤ}
    (hy : Even (∑ a, y a)) :
    typeDWeight n hn x ⬝ᵥ typeDSimpleRootCoordinates n (by omega) y = x ⬝ᵥ y := by
  have hleft : typeDWeight n hn x ⬝ᵥ typeDSimpleRootCoordinates n (by omega) y =
      ∑ j : Fin n,
        typeDSimpleRootCoordinates n (by omega) y j • (x ⬝ᵥ typeDSimpleRoot n (by omega) j) := by
    simp only [dotProduct, typeDWeight_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hleft]
  conv_rhs => rw [← sum_smul_typeDSimpleRootCoordinates (by omega) hy]
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => (dotProduct_smul _ _ _).symm

private lemma typeDWeight_injective (hn : 4 ≤ n) :
    Injective fun x : TypeDRoot n => typeDWeight n hn x.val := by
  intro x y hxy
  have hxy' : typeDWeight n hn x.val = typeDWeight n hn y.val := hxy
  -- The difference of two roots is the combination of the simple roots with the difference of
  -- their coordinates, and the hypothesis makes it orthogonal to every simple root.
  have hexp : x.val - y.val = ∑ i : Fin n,
      (typeDSimpleRootCoordinates n (by omega) x - typeDSimpleRootCoordinates n (by omega) y) i •
        typeDSimpleRoot n (by omega) i := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
      sum_smul_typeDSimpleRootCoordinates (by omega) (even_sum_typeDRoot x),
      sum_smul_typeDSimpleRootCoordinates (by omega) (even_sum_typeDRoot y)]
  refine Subtype.ext (sub_eq_zero.mp ?_)
  rw [hexp]
  refine sum_smul_typeDSimpleRoot_eq_zero hn fun j => ?_
  rw [← hexp, ← typeDWeight_apply hn, map_sub, hxy', sub_self, Pi.zero_apply]

private lemma typeDSimpleRootCoordinates_injective (hn : 4 ≤ n) :
    Injective fun x : TypeDRoot n => typeDSimpleRootCoordinates n (by omega) x.val := by
  intro x y h
  have h' : typeDSimpleRootCoordinates n (by omega) x.val =
      typeDSimpleRootCoordinates n (by omega) y.val := h
  refine Subtype.ext ?_
  rw [← sum_smul_typeDSimpleRootCoordinates (by omega) (even_sum_typeDRoot x),
    ← sum_smul_typeDSimpleRootCoordinates (by omega) (even_sum_typeDRoot y), h']

/-! ## Reflections -/

private lemma typeDWeight_typeDRootReflection (hn : 4 ≤ n) (u v : TypeDRoot n) :
    typeDWeight n hn (typeDRootReflection u v).val =
      typeDWeight n hn v.val - (v.val ⬝ᵥ u.val) • typeDWeight n hn u.val := by
  rw [typeDRootReflection_val, map_sub, map_smul]

/-- Reflection in the root indexed by `k`, transported to the enumeration of the roots. -/
private noncomputable def typeDReflectionPerm (n : ℕ) (hn : 4 ≤ n)
    (k : Fin (2 * n * (n - 1))) : Fin (2 * n * (n - 1)) ≃ Fin (2 * n * (n - 1)) :=
  ((typeDRootEquiv n hn).trans (typeDRootReflectionEquiv (typeDRootEquiv n hn k))).trans
    (typeDRootEquiv n hn).symm

private lemma typeDRootEquiv_typeDReflectionPerm (hn : 4 ≤ n) (k l : Fin (2 * n * (n - 1))) :
    typeDRootEquiv n hn (typeDReflectionPerm n hn k l) =
      typeDRootReflection (typeDRootEquiv n hn k) (typeDRootEquiv n hn l) := by
  simp [typeDReflectionPerm]

private lemma typeDReflectionPerm_root (hn : 4 ≤ n) (k l : Fin (2 * n * (n - 1))) :
    typeDWeight n hn (typeDRootEquiv n hn l).val -
        (typeDWeight n hn (typeDRootEquiv n hn l).val ⬝ᵥ
          typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k)) •
          typeDWeight n hn (typeDRootEquiv n hn k).val =
      typeDWeight n hn (typeDRootEquiv n hn (typeDReflectionPerm n hn k l)).val := by
  rw [typeDRootEquiv_typeDReflectionPerm, typeDWeight_typeDRootReflection,
    typeDWeight_dotProduct_coordinates hn _ (even_sum_typeDRoot _)]

private lemma typeDReflectionPerm_coroot (hn : 4 ≤ n) (k l : Fin (2 * n * (n - 1))) :
    typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn l) -
        (typeDWeight n hn (typeDRootEquiv n hn k).val ⬝ᵥ
          typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn l)) •
          typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k) =
      typeDSimpleRootCoordinates n (by omega)
        (typeDRootEquiv n hn (typeDReflectionPerm n hn k l)) := by
  rw [typeDRootEquiv_typeDReflectionPerm, typeDSimpleRootCoordinates_typeDRootReflection,
    typeDWeight_dotProduct_coordinates hn _ (even_sum_typeDRoot _),
    dotProduct_comm (typeDRootEquiv n hn k).val (typeDRootEquiv n hn l).val]

/-! ## The pinned root datum -/

/-- The pinned simply connected root datum of type `Dₙ`, for `n ≥ 4`.

Both lattices are `Fin n → ℤ`: the character lattice in the fundamental-weight basis and the
cocharacter lattice in the simple-coroot basis. The `2 * n * (n - 1)` roots are the classical
`±e_a ± e_b` with `a ≠ b`, enumerated with the simple roots first; see
`TauCeti.DynkinType.root_typeDSimpleIndex`. -/
noncomputable def typeDSimplyConnectedRootDatum (n : ℕ) (hn : 4 ≤ n) :
    RootDatum (Fin (2 * n * (n - 1))) (Fin n → ℤ) (Fin n → ℤ) where
  toLinearMap := dotProductBilin ℤ ℤ
  root := ⟨fun k => typeDWeight n hn (typeDRootEquiv n hn k).val,
    (typeDWeight_injective hn).comp (typeDRootEquiv n hn).injective⟩
  coroot := ⟨fun k => typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k),
    (typeDSimpleRootCoordinates_injective hn).comp (typeDRootEquiv n hn).injective⟩
  root_coroot_two k :=
    (typeDWeight_dotProduct_coordinates hn _ (even_sum_typeDRoot (typeDRootEquiv n hn k))).trans
      (typeDRootEquiv n hn k).property
  reflectionPerm := typeDReflectionPerm n hn
  reflectionPerm_root := typeDReflectionPerm_root hn
  reflectionPerm_coroot := typeDReflectionPerm_coroot hn

-- The body of `typeDSimplyConnectedRootDatum` is not `@[expose]`d, so these three unfolding
-- lemmas are the only proofs that open it up; everything public below goes through them.
private lemma toLinearMap_eq_dotProductBilin (hn : 4 ≤ n) :
    (typeDSimplyConnectedRootDatum n hn).toLinearMap = dotProductBilin ℤ ℤ :=
  rfl

private lemma root_eq_typeDWeight (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) :
    (typeDSimplyConnectedRootDatum n hn).root k = typeDWeight n hn (typeDRootEquiv n hn k).val :=
  rfl

private lemma coroot_eq_typeDSimpleRootCoordinates (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) :
    (typeDSimplyConnectedRootDatum n hn).coroot k =
      typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k) :=
  rfl

/-- **The pinned pairing is the classical dot product**, in both the fundamental-weight and the
simple-coroot coordinates. -/
theorem toLinearMap_typeDSimplyConnectedRootDatum (hn : 4 ≤ n) (x y : Fin n → ℤ) :
    (typeDSimplyConnectedRootDatum n hn).toLinearMap x y = x ⬝ᵥ y := by
  rw [toLinearMap_eq_dotProductBilin]
  rfl

/-- **The standard basis of the character lattice is the family of fundamental weights.** By
`TauCeti.DynkinType.coroot_typeDSimpleIndex` the `j`-th simple coroot is `Pi.single j 1`, so this
says `⟨ωᵢ, αⱼ^∨⟩ = δᵢⱼ`. -/
@[simp] theorem toLinearMap_typeDSimplyConnectedRootDatum_single_single (hn : 4 ≤ n)
    (i j : Fin n) :
    (typeDSimplyConnectedRootDatum n hn).toLinearMap (Pi.single i 1) (Pi.single j 1) =
      if i = j then 1 else 0 := by
  rw [toLinearMap_typeDSimplyConnectedRootDatum, single_dotProduct, one_mul, Pi.single_apply]

/-- The `k`-th root of the pinned datum, in the fundamental-weight basis: its `j`-th coordinate is
the pairing of the `k`-th classical root with the `j`-th simple root. -/
theorem root_typeDSimplyConnectedRootDatum (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) (j : Fin n) :
    (typeDSimplyConnectedRootDatum n hn).root k j =
      (typeDRootEquiv n hn k).val ⬝ᵥ typeDSimpleRoot n (by omega) j := by
  rw [root_eq_typeDWeight, typeDWeight_apply]

/-- The `k`-th coroot of the pinned datum, in the simple-coroot basis: type `Dₙ` is simply laced,
so it is the family of coefficients of the `k`-th classical root in the simple roots. -/
theorem coroot_typeDSimplyConnectedRootDatum (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) :
    (typeDSimplyConnectedRootDatum n hn).coroot k =
      typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k) :=
  coroot_eq_typeDSimpleRootCoordinates hn k

/-- Pairing the `k`-th root of the pinned datum with the simple-root coordinates of an integral
vector `y` of even coordinate sum gives the classical pairing of the `k`-th classical root with
`y`. For `y` a root this is the pinned root--coroot pairing. -/
theorem root_dotProduct_typeDSimpleRootCoordinates (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1)))
    {y : Fin n → ℤ} (hy : Even (∑ a, y a)) :
    (typeDSimplyConnectedRootDatum n hn).root k ⬝ᵥ typeDSimpleRootCoordinates n (by omega) y =
      (typeDRootEquiv n hn k).val ⬝ᵥ y := by
  rw [root_eq_typeDWeight, typeDWeight_dotProduct_coordinates hn _ hy]

/-- The reflection of the pinned datum in the `k`-th root permutes the root indices as the
classical reflection `TauCeti.DynkinType.typeDRootReflection` in the `k`-th classical root permutes
the classical roots. -/
@[simp] theorem typeDRootEquiv_reflectionPerm (hn : 4 ≤ n) (k l : Fin (2 * n * (n - 1))) :
    typeDRootEquiv n hn ((typeDSimplyConnectedRootDatum n hn).reflectionPerm k l) =
      typeDRootReflection (typeDRootEquiv n hn k) (typeDRootEquiv n hn l) :=
  typeDRootEquiv_typeDReflectionPerm hn k l

private lemma pairing_typeDSimplyConnectedRootDatum (hn : 4 ≤ n)
    (k l : Fin (2 * n * (n - 1))) :
    (typeDSimplyConnectedRootDatum n hn).pairing k l =
      (typeDSimplyConnectedRootDatum n hn).root k ⬝ᵥ
        (typeDSimplyConnectedRootDatum n hn).coroot l :=
  rfl

/-- The root--coroot pairing of the pinned type `D` datum is symmetric. -/
theorem pairing_typeDSimplyConnectedRootDatum_comm (hn : 4 ≤ n)
    (k l : Fin (2 * n * (n - 1))) :
    (typeDSimplyConnectedRootDatum n hn).pairing k l =
      (typeDSimplyConnectedRootDatum n hn).pairing l k := by
  rw [pairing_typeDSimplyConnectedRootDatum, pairing_typeDSimplyConnectedRootDatum,
    root_eq_typeDWeight, root_eq_typeDWeight, coroot_eq_typeDSimpleRootCoordinates,
    coroot_eq_typeDSimpleRootCoordinates, typeDWeight_dotProduct_coordinates hn _
      (even_sum_typeDRoot _), typeDWeight_dotProduct_coordinates hn _ (even_sum_typeDRoot _),
    dotProduct_comm]

/-- **The simple roots are the rows of the Cartan matrix.** In the fundamental-weight basis the
`i`-th simple root of the pinned type `Dₙ` datum is the `i`-th row of `CartanMatrix.D n`, which is
what pins the character lattice as the weight lattice. -/
@[simp] theorem root_typeDSimpleIndex (hn : 4 ≤ n) (i : Fin n) :
    (typeDSimplyConnectedRootDatum n hn).root (typeDSimpleIndex n hn i) =
      fun k => CartanMatrix.D n i k := by
  funext k
  rw [root_typeDSimplyConnectedRootDatum, typeDRootEquiv_apply_typeDSimpleIndex]
  exact typeDSimpleRoot_dotProduct_typeDSimpleRoot (by omega) i k

/-- **The simple coroots are the standard basis.** This is what pins the cocharacter lattice as the
coroot lattice, so that the datum is the simply connected one. -/
@[simp] theorem coroot_typeDSimpleIndex (hn : 4 ≤ n) (i : Fin n) :
    (typeDSimplyConnectedRootDatum n hn).coroot (typeDSimpleIndex n hn i) = Pi.single i 1 := by
  rw [coroot_typeDSimplyConnectedRootDatum, typeDRootEquiv_apply_typeDSimpleIndex,
    typeDSimpleRootCoordinates_typeDSimpleRoot]

/-- The pairing of two simple roots of the pinned datum is the corresponding entry of
`CartanMatrix.D n`. -/
@[simp] theorem pairing_typeDSimpleIndex (hn : 4 ≤ n) (i j : Fin n) :
    (typeDSimplyConnectedRootDatum n hn).pairing (typeDSimpleIndex n hn i)
        (typeDSimpleIndex n hn j) = CartanMatrix.D n i j := by
  rw [pairing_typeDSimplyConnectedRootDatum, root_typeDSimpleIndex, coroot_typeDSimpleIndex,
    dotProduct_single, mul_one]

/-! ## The pinned base -/

/-- The support of the pinned base of type `Dₙ`: the first `n` root indices. -/
private abbrev typeDSimpleSupport (n : ℕ) (hn : 4 ≤ n) : Finset (Fin (2 * n * (n - 1))) :=
  simpleSupport (typeDSimpleIndex_injective hn)

private lemma mem_typeDSimpleSupport (hn : 4 ≤ n) {k : Fin (2 * n * (n - 1))} :
    k ∈ typeDSimpleSupport n hn ↔ (k : ℕ) < n :=
  mem_simpleSupport_iff_lt (typeDSimpleIndex_injective hn) (typeDSimpleIndex_val hn)

/-- In the character lattice a root is the combination of the simple roots recorded by its
classical coefficients; the coroot counterpart below uses the same coefficients. -/
private lemma sum_smul_root_typeDSimpleIndex (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) :
    ∑ i : Fin n, typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k) i •
        (typeDSimplyConnectedRootDatum n hn).root (typeDSimpleIndex n hn i) =
      (typeDSimplyConnectedRootDatum n hn).root k := by
  simp only [root_eq_typeDWeight, typeDRootEquiv_apply_typeDSimpleIndex, ← map_smul]
  rw [← map_sum, sum_smul_typeDSimpleRootCoordinates (by omega) (even_sum_typeDRoot _)]

private lemma sum_smul_coroot_typeDSimpleIndex (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) :
    ∑ i : Fin n, typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k) i •
        (typeDSimplyConnectedRootDatum n hn).coroot (typeDSimpleIndex n hn i) =
      (typeDSimplyConnectedRootDatum n hn).coroot k := by
  rw [coroot_typeDSimplyConnectedRootDatum]
  funext j
  simp only [coroot_typeDSimpleIndex, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma image_root_typeDSimpleSupport (hn : 4 ≤ n) :
    (typeDSimplyConnectedRootDatum n hn).root ''
        (typeDSimpleSupport n hn : Set (Fin (2 * n * (n - 1)))) =
      range fun i : Fin n =>
        (typeDSimplyConnectedRootDatum n hn).root (typeDSimpleIndex n hn i) :=
  image_simpleSupport _ _

private lemma image_coroot_typeDSimpleSupport (hn : 4 ≤ n) :
    (typeDSimplyConnectedRootDatum n hn).coroot ''
        (typeDSimpleSupport n hn : Set (Fin (2 * n * (n - 1)))) =
      range fun i : Fin n =>
        (typeDSimplyConnectedRootDatum n hn).coroot (typeDSimpleIndex n hn i) :=
  image_simpleSupport _ _

private lemma linearIndependent_root_typeDSimpleIndex (hn : 4 ≤ n) :
    LinearIndependent ℤ fun i : Fin n =>
      (typeDSimplyConnectedRootDatum n hn).root (typeDSimpleIndex n hn i) := by
  have hroot : (fun i : Fin n =>
      (typeDSimplyConnectedRootDatum n hn).root (typeDSimpleIndex n hn i)) =
      fun i : Fin n => typeDWeight n hn (typeDSimpleRoot n (by omega) i) := by
    funext i
    rw [root_eq_typeDWeight, typeDRootEquiv_apply_typeDSimpleIndex]
  rw [hroot, Fintype.linearIndependent_iff]
  intro g hg
  -- The relation says that `w = ∑ gᵢ αᵢ` is orthogonal to every simple root, hence zero.
  have hzero : typeDWeight n hn (∑ i : Fin n, g i • typeDSimpleRoot n (by omega) i) = 0 := by
    rw [map_sum]
    simpa only [map_smul] using hg
  exact Fintype.linearIndependent_iff.mp (linearIndependent_typeDSimpleRoot (by omega)) g
    (sum_smul_typeDSimpleRoot_eq_zero hn fun j => by
      rw [← typeDWeight_apply hn, hzero, Pi.zero_apply])

private lemma linearIndependent_coroot_typeDSimpleIndex (hn : 4 ≤ n) :
    LinearIndependent ℤ fun i : Fin n =>
      (typeDSimplyConnectedRootDatum n hn).coroot (typeDSimpleIndex n hn i) := by
  simpa only [coroot_typeDSimpleIndex] using Pi.linearIndependent_single_one (Fin n) ℤ

/-- The numbered base of the pinned simply connected root datum of type `Dₙ`. Its support is the set
of the first `n` root indices, carrying the simple roots in the order of `CartanMatrix.D n`, the
reverse of Bourbaki's. -/
noncomputable def typeDSimplyConnectedBase (n : ℕ) (hn : 4 ≤ n) :
    (typeDSimplyConnectedRootDatum n hn).Base where
  support := typeDSimpleSupport n hn
  linearIndepOn_root :=
    linearIndepOn_simpleSupport _ _ (linearIndependent_root_typeDSimpleIndex hn)
  linearIndepOn_coroot :=
    linearIndepOn_simpleSupport _ _ (linearIndependent_coroot_typeDSimpleIndex hn)
  root_mem_or_neg_mem k := by
    rw [image_root_typeDSimpleSupport, ← sum_smul_root_typeDSimpleIndex hn k]
    exact sum_smul_mem_or_neg_mem_closure _ _
      (typeDSimpleRootCoordinates_nonneg_or_nonpos (by omega) (typeDRootEquiv n hn k))
  coroot_mem_or_neg_mem k := by
    rw [image_coroot_typeDSimpleSupport, ← sum_smul_coroot_typeDSimpleIndex hn k]
    exact sum_smul_mem_or_neg_mem_closure _ _
      (typeDSimpleRootCoordinates_nonneg_or_nonpos (by omega) (typeDRootEquiv n hn k))

/-- Membership in the pinned base support is exactly membership among the first `n` root
indices. -/
@[simp] theorem mem_typeDSimplyConnectedBase_support (hn : 4 ≤ n)
    {k : Fin (2 * n * (n - 1))} :
    k ∈ (typeDSimplyConnectedBase n hn).support ↔ (k : ℕ) < n :=
  mem_typeDSimpleSupport hn

private noncomputable def typeDSimpleSupportEquiv (hn : 4 ≤ n) :
    Fin n ≃ (typeDSimplyConnectedBase n hn).support :=
  Equiv.ofBijective (fun i =>
    (⟨typeDSimpleIndex n hn i, by simp⟩ : (typeDSimplyConnectedBase n hn).support))
    (by
      constructor
      · intro i j hij
        exact typeDSimpleIndex_injective hn (congrArg Subtype.val hij)
      · rintro ⟨j, hj⟩
        have hjlt := (mem_typeDSimplyConnectedBase_support hn).mp hj
        refine ⟨⟨j, hjlt⟩, ?_⟩
        apply Subtype.ext
        apply Fin.ext
        simp [typeDSimpleIndex_val])

private lemma sum_typeDSimpleSupport {α : Type*} [AddCommMonoid α] (hn : 4 ≤ n)
    (f : Fin n → α) :
    ∑ j ∈ (typeDSimplyConnectedBase n hn).support,
      (if h : (j : ℕ) < n then f ⟨j, h⟩ else 0) = ∑ i : Fin n, f i := by
  let e := typeDSimpleSupportEquiv hn
  let _ : Fintype (typeDSimplyConnectedBase n hn).support := Fintype.ofEquiv (Fin n) e
  have he_apply (i : Fin n) : (e i : Fin (2 * n * (n - 1))) = typeDSimpleIndex n hn i := by
    rfl
  calc
    _ = ∑ j : (typeDSimplyConnectedBase n hn).support,
        (if h : (j : ℕ) < n then f ⟨j, h⟩ else 0) := by
      simpa using Finset.sum_subtype (typeDSimplyConnectedBase n hn).support
        (p := fun j => j ∈ (typeDSimplyConnectedBase n hn).support) (by simp)
        (fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0)
    _ = ∑ i : Fin n, (if h : ((e i : Fin (2 * n * (n - 1))) : ℕ) < n then
        f ⟨(e i : Fin (2 * n * (n - 1))), h⟩ else 0) :=
      (e.sum_comp (fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0)).symm
    _ = ∑ i : Fin n, f i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he_apply]
      simp

/-! ## Positive roots in the pinned coordinates -/

/-- Positive roots of the pinned type `Dₙ` datum are exactly those whose classical simple-root
coordinates are nonnegative. This sign criterion is the orientation input for the compatible
Borel and its positive nilradical; it does not itself construct that nilradical.
-/
theorem mem_posRoots_typeDSimplyConnectedBase_iff_nonneg (hn : 4 ≤ n)
    (k : Fin (2 * n * (n - 1))) :
    k ∈ posRoots (typeDSimplyConnectedRootDatum n hn) (typeDSimplyConnectedBase n hn) ↔
      ∀ i, 0 ≤ typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k) i := by
  let coeff : Fin (2 * n * (n - 1)) → ℤ := fun j =>
    if h : (j : ℕ) < n then typeDSimpleRootCoordinates n (by omega)
      (typeDRootEquiv n hn k) ⟨j, h⟩ else 0
  have hcoeff := sum_typeDSimpleSupport hn
    (fun i => typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k) i)
  have hroot : (typeDSimplyConnectedRootDatum n hn).root k =
      ∑ j ∈ (typeDSimplyConnectedBase n hn).support, coeff j •
        (typeDSimplyConnectedRootDatum n hn).root j := by
    rw [← sum_smul_root_typeDSimpleIndex hn k]
    rw [← sum_typeDSimpleSupport hn (fun i =>
      typeDSimpleRootCoordinates n (by omega) (typeDRootEquiv n hn k) i •
        (typeDSimplyConnectedRootDatum n hn).root (typeDSimpleIndex n hn i))]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := (mem_typeDSimplyConnectedBase_support hn).mp hj
    have hindex : typeDSimpleIndex n hn ⟨j, hjlt⟩ = j := by
      apply Fin.ext
      simp [typeDSimpleIndex_val]
    simp only [dite_eq_left hjlt]
    rw [hindex]
    simp [coeff, hjlt]
  rw [mem_posRoots]
  constructor
  · intro hk
    rw [RootPairing.Base.isPos_iff,
      (typeDSimplyConnectedBase n hn).height_eq_sum hroot, hcoeff] at hk
    obtain hnonneg | hnonpos :=
      typeDSimpleRootCoordinates_nonneg_or_nonpos (by omega) (typeDRootEquiv n hn k)
    · exact hnonneg
    · exfalso
      have hsum_nonpos : (∑ i : Fin n, typeDSimpleRootCoordinates n (by omega)
          (typeDRootEquiv n hn k) i) ≤ 0 := Finset.sum_nonpos fun i _ => hnonpos i
      exact (not_lt_of_ge hsum_nonpos hk).elim
  · intro hnonneg
    rw [RootPairing.Base.isPos_iff',
      (typeDSimplyConnectedBase n hn).height_eq_sum hroot, hcoeff]
    exact Finset.sum_nonneg fun i _ => hnonneg i

/-- **The pinned datum of type `Dₙ` has Cartan type `D n`.** Its numbered base realizes the standard
Cartan matrix `CartanMatrix.D n`, with the node numbering of `TauCeti.DynkinType`. -/
theorem hasCartanType_typeDSimplyConnectedRootDatum (n : ℕ) (hn : 4 ≤ n) :
    HasCartanType (typeDSimplyConnectedRootDatum n hn) (typeDSimplyConnectedBase n hn) (.D n) :=
  hasCartanType_of_pairing_eq (typeDSimpleIndex_injective (n := n) hn) rfl fun i j =>
    (pairing_typeDSimpleIndex hn i j).trans (by simp)

/-- **The coroots of the pinned type `Dₙ` datum span the cocharacter lattice.** This is the simply
connected lattice condition required by the pinned Chevalley--Demazure construction. Its
counterpart for the roots is deliberately absent: they span the root lattice, which sits inside the
weight lattice with index four (Bourbaki, Plate IV). -/
theorem corootSpan_typeDSimplyConnectedRootDatum_eq_top (n : ℕ) (hn : 4 ≤ n) :
    (typeDSimplyConnectedRootDatum n hn).corootSpan ℤ = ⊤ :=
  corootSpan_eq_top_of_coroot_eq_single (coroot_typeDSimpleIndex hn)

end DynkinType

end TauCeti
