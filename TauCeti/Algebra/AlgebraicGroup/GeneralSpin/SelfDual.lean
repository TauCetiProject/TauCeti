/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.RootDatum
public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.SimpleRoots
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# `GSp₄` is self-dual

The based root datum of `GSp₄` is isomorphic to its dual. In the coordinates `(x₁, x₂; x₀)` of
`TauCeti.gspRootDatum`, where `x₀` belongs to the multiplier, the isomorphism from characters to
cocharacters is given by the symmetric matrix

`((1, 1, 1), (1, 0, 1), (1, 1, 2))`,

of determinant `-1`. It carries the short simple root `ε₁ - ε₂` to the coroot of the long simple
root `2ε₂ - ε₀`, and the long simple root to the coroot of the short one. An isomorphism of lattices
which matches the simple roots and the simple coroots is an isomorphism of based root data. It is
not unique, since the center of `GSp₄` is a one-dimensional torus: the automorphism
`(x₁, x₂; x₀) ↦ (x₁, x₂; -x₁ - x₂ - x₀)` of the characters fixes the roots, and its transpose fixes
the coroots. The isomorphism chosen here is the one which sends the multiplier `ε₀` to the character
`Υ = 2ε₀ + ε₁ + ε₂` of `GSpin₅` (`TauCeti.gspFourDualityEquiv_multiplier`), and not to `-Υ`.

For `n ≥ 3` the root systems of `GSp₂ₙ` and of its dual `GSpin_{2n+1}` have the different types `Cₙ`
and `Bₙ`. For `n = 2` the duality `GSp₄^∨ = GSpin₅` (`TauCeti.flip_gspRootDatum`) says that `GSp₄`
and `GSpin₅` have isomorphic root data.

## Main definitions

* `TauCeti.gspFourDualityMatrix`: the matrix of the duality.
* `TauCeti.gspFourDualityEquiv`: the isomorphism from the characters to the cocharacters.
* `TauCeti.gspFourRootDatumEquivFlip`: the isomorphism of the root datum of `GSp₄` with its dual.

## Main results

* `TauCeti.det_gspFourDualityMatrix` and `TauCeti.isSymm_gspFourDualityMatrix`.
* `TauCeti.gspFourDualityEquiv_root_difference` and
  `TauCeti.gspFourDualityEquiv_root_positiveLong`: the simple roots go to the simple coroots, in the
  opposite order.
* `TauCeti.gspBase_map_gspFourRootDatumEquivFlip`: the isomorphism carries the base to the dual
  base.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*, §5.1.1,
  for the matrix. The basis of characters used there is `(ε₁, ε₂, ε₀)`. The simple roots printed
  there are `ε₁ - ε₂` and `ε₀ - 2ε₂`, with coroots `ε₁∨ - ε₂∨` and `ε₂∨`. The second coroot has the
  wrong sign (`TauCeti.gspRootDatum_two_pairing_negativeLong_positiveLong`). With the simple roots
  `ε₂ - ε₁` and `ε₀ - 2ε₂`, the negatives of those of `TauCeti.gspBase`, and their coroots
  `ε₂∨ - ε₁∨` and `-ε₂∨`, the matrix exchanges simple roots and simple coroots.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17.
-/

public section

open Matrix

namespace TauCeti

open GLSymplecticFin

universe u

/-! ### The matrix -/

/-- The matrix `((1, 1, 1), (1, 0, 1), (1, 1, 2))` of the self-duality of `GSp₄`. -/
def gspFourDualityMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 1, 1; 1, 0, 1; 1, 1, 2]

/-- The entries of the duality matrix. -/
theorem gspFourDualityMatrix_def : gspFourDualityMatrix = !![1, 1, 1; 1, 0, 1; 1, 1, 2] :=
  (rfl)

/-- **The duality matrix is unimodular.** -/
@[simp]
theorem det_gspFourDualityMatrix : gspFourDualityMatrix.det = -1 := by
  simp [gspFourDualityMatrix, det_fin_three]

/-- The duality matrix is symmetric. -/
theorem isSymm_gspFourDualityMatrix : gspFourDualityMatrix.IsSymm := by
  rw [gspFourDualityMatrix]
  decide

/-- The duality matrix sends `ε₂ - ε₁` to `-ε₂∨`. -/
theorem gspFourDualityMatrix_mulVec_short :
    gspFourDualityMatrix *ᵥ ![-1, 1, 0] = ![0, -1, 0] := by
  rw [gspFourDualityMatrix]
  decide

/-- The duality matrix sends `ε₀ - 2ε₂` to `ε₂∨ - ε₁∨`. -/
theorem gspFourDualityMatrix_mulVec_long :
    gspFourDualityMatrix *ᵥ ![0, -2, 1] = ![-1, 1, 0] := by
  rw [gspFourDualityMatrix]
  decide

/-! ### The isomorphism of lattices -/

/-- **The isomorphism from the characters to the cocharacters of the torus of `GSp₄`**,
`(x₁, x₂; x₀) ↦ (x₁ + x₂ + x₀, x₁ + x₀; x₁ + x₂ + 2x₀)`. -/
noncomputable def gspFourDualityEquiv :
    ((ULift.{u} (Fin 2) →₀ ℤ) × ℤ) ≃ₗ[ℤ] ((ULift.{u} (Fin 2) → ℤ) × ℤ) where
  toFun x := (fun i ↦ ![x.1 ⟨0⟩ + x.1 ⟨1⟩ + x.2, x.1 ⟨0⟩ + x.2] i.down,
    x.1 ⟨0⟩ + x.1 ⟨1⟩ + 2 * x.2)
  invFun y := (Finsupp.equivFunOnFinite.symm fun i ↦
    ![y.1 ⟨0⟩ + y.1 ⟨1⟩ - y.2, y.1 ⟨0⟩ - y.1 ⟨1⟩] i.down, y.2 - y.1 ⟨0⟩)
  map_add' x y := by
    ext i
    · obtain ⟨i⟩ := i
      fin_cases i <;> (simp; ring)
    · simp
      ring
  map_smul' c x := by
    ext i
    · obtain ⟨i⟩ := i
      fin_cases i <;> (simp; ring)
    · simp
      ring
  left_inv x := by
    ext i
    · obtain ⟨i⟩ := i
      fin_cases i
      · simp
        ring
      · simp
    · simp
      ring
  right_inv y := by
    ext i
    · obtain ⟨i⟩ := i
      fin_cases i
      · simp
        ring
      · simp
    · simp
      ring

/-- The first coordinate of the image of a character is `x₁ + x₂ + x₀`. -/
@[simp]
theorem gspFourDualityEquiv_apply_fst_zero (x : (ULift.{u} (Fin 2) →₀ ℤ) × ℤ) :
    (gspFourDualityEquiv x).1 ⟨0⟩ = x.1 ⟨0⟩ + x.1 ⟨1⟩ + x.2 :=
  (rfl)

/-- The second coordinate of the image of a character is `x₁ + x₀`. -/
@[simp]
theorem gspFourDualityEquiv_apply_fst_one (x : (ULift.{u} (Fin 2) →₀ ℤ) × ℤ) :
    (gspFourDualityEquiv x).1 ⟨1⟩ = x.1 ⟨0⟩ + x.2 :=
  (rfl)

/-- The multiplier coordinate of the image of a character is `x₁ + x₂ + 2x₀`. -/
@[simp]
theorem gspFourDualityEquiv_apply_snd (x : (ULift.{u} (Fin 2) →₀ ℤ) × ℤ) :
    (gspFourDualityEquiv x).2 = x.1 ⟨0⟩ + x.1 ⟨1⟩ + 2 * x.2 :=
  (rfl)

/-- The first coordinate of the character corresponding to a cocharacter is `y₁ + y₂ - y₀`. -/
@[simp]
theorem gspFourDualityEquiv_symm_apply_fst_zero (y : (ULift.{u} (Fin 2) → ℤ) × ℤ) :
    (gspFourDualityEquiv.symm y).1 ⟨0⟩ = y.1 ⟨0⟩ + y.1 ⟨1⟩ - y.2 :=
  (rfl)

/-- The second coordinate of the character corresponding to a cocharacter is `y₁ - y₂`. -/
@[simp]
theorem gspFourDualityEquiv_symm_apply_fst_one (y : (ULift.{u} (Fin 2) → ℤ) × ℤ) :
    (gspFourDualityEquiv.symm y).1 ⟨1⟩ = y.1 ⟨0⟩ - y.1 ⟨1⟩ :=
  (rfl)

/-- The multiplier coordinate of the character corresponding to a cocharacter is `y₀ - y₁`. -/
@[simp]
theorem gspFourDualityEquiv_symm_apply_snd (y : (ULift.{u} (Fin 2) → ℤ) × ℤ) :
    (gspFourDualityEquiv.symm y).2 = y.2 - y.1 ⟨0⟩ :=
  (rfl)

/-- **The matrix of `gspFourDualityEquiv`** in the coordinates `(x₁, x₂, x₀)` is
`gspFourDualityMatrix`. -/
theorem gspFourDualityMatrix_mulVec (x : (ULift.{u} (Fin 2) →₀ ℤ) × ℤ) :
    gspFourDualityMatrix *ᵥ ![x.1 ⟨0⟩, x.1 ⟨1⟩, x.2] =
      ![(gspFourDualityEquiv x).1 ⟨0⟩, (gspFourDualityEquiv x).1 ⟨1⟩,
        (gspFourDualityEquiv x).2] := by
  ext i
  fin_cases i <;> simp [gspFourDualityMatrix, mulVec, dotProduct, Fin.sum_univ_three]

/-- **The multiplier of `GSp₄` corresponds to the Clifford norm of `GSpin₅`**: the duality sends the
multiplier `ε₀` to the character `Υ = 2ε₀ + ε₁ + ε₂` of `GSpin₅`. -/
theorem gspFourDualityEquiv_multiplier :
    gspFourDualityEquiv.{u} (0, 1) = gspinOddUpsilon.{u} 2 := by
  ext i
  · obtain ⟨i⟩ := i
    fin_cases i <;> simp
  · simp

/-- The pairing of `GSp₄` in coordinates. -/
private theorem gspRootDatum_two_toLinearMap_apply (x : (ULift.{u} (Fin 2) →₀ ℤ) × ℤ)
    (y : (ULift.{u} (Fin 2) → ℤ) × ℤ) :
    (gspRootDatum.{u} 2).toLinearMap x y =
      x.1 ⟨0⟩ * y.1 ⟨0⟩ + x.1 ⟨1⟩ * y.1 ⟨1⟩ + x.2 * y.2 := by
  rw [gspRootDatum_toLinearMap_apply, SplitTorus.dotPairing_apply,
    Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _, ← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]
  simp only [Equiv.ulift_symm_apply]

/-- The duality is symmetric: `⟨x, i(y)⟩ = ⟨y, i(x)⟩`. -/
theorem gspRootDatum_toLinearMap_gspFourDualityEquiv_comm
    (x y : (ULift.{u} (Fin 2) →₀ ℤ) × ℤ) :
    (gspRootDatum.{u} 2).toLinearMap x (gspFourDualityEquiv y) =
      (gspRootDatum.{u} 2).toLinearMap y (gspFourDualityEquiv x) := by
  simp only [gspRootDatum_two_toLinearMap_apply, gspFourDualityEquiv_apply_fst_zero,
    gspFourDualityEquiv_apply_fst_one, gspFourDualityEquiv_apply_snd]
  ring

/-- **The duality sends the short simple root `ε₁ - ε₂` to the coroot of the long simple root
`2ε₂ - ε₀`.** -/
theorem gspFourDualityEquiv_root_difference :
    gspFourDualityEquiv ((gspRootDatum.{u} 2).root (.difference 0 1 zero_ne_one)) =
      (gspRootDatum.{u} 2).coroot (.positiveLong 1) := by
  rw [gspRootDatum_root_difference, gspRootDatum_coroot_positiveLong]
  ext i
  · obtain ⟨i⟩ := i
    fin_cases i <;> simp
  · simp

/-- **The duality sends the long simple root `2ε₂ - ε₀` to the coroot of the short simple root
`ε₁ - ε₂`.** -/
theorem gspFourDualityEquiv_root_positiveLong :
    gspFourDualityEquiv ((gspRootDatum.{u} 2).root (.positiveLong 1)) =
      (gspRootDatum.{u} 2).coroot (.difference 0 1 zero_ne_one) := by
  rw [gspRootDatum_root_positiveLong, gspRootDatum_coroot,
    Symplectic.diagonalRootDatum_coroot_difference]
  ext i
  · obtain ⟨i⟩ := i
    fin_cases i <;> simp
  · simp

/-! ### The isomorphism of root data -/

/-- The root `ε₀ - 2ε₂` pairs with `ε₂∨` to `-2`. So `ε₂∨` is not the coroot of `ε₀ - 2ε₂`, but of
its opposite `2ε₂ - ε₀`. -/
theorem gspRootDatum_two_pairing_negativeLong_positiveLong :
    (gspRootDatum.{u} 2).pairing (.negativeLong 1) (.positiveLong 1) = -2 := by
  rw [← RootPairing.root_coroot_eq_pairing, gspRootDatum_root_negativeLong,
    gspRootDatum_coroot_positiveLong, gspRootDatum_two_toLinearMap_apply]
  simp

/-- The simple roots of `GSp₄` are `ε₁ - ε₂` and `2ε₂ - ε₀`. -/
theorem mem_gspBase_two_support {p : RootSubgroupIndex 2} :
    p ∈ (gspBase.{u} 2).support ↔ p = .difference 0 1 zero_ne_one ∨ p = .positiveLong 1 := by
  have h0 : Symplectic.diagonalSimpleRootIndex 2 0 = .difference 0 1 zero_ne_one :=
    Symplectic.diagonalSimpleRootIndex_of_lt 0 (by simp)
  have h1 : Symplectic.diagonalSimpleRootIndex 2 1 = .positiveLong 1 :=
    Symplectic.diagonalSimpleRootIndex_of_not_lt 1 (by simp)
  rw [mem_gspBase_support, Fin.exists_fin_two, h0, h1, eq_comm, @eq_comm _ _ p]

open Classical in
/-- The exchange of the two simple roots of `GSp₄`. -/
private noncomputable def simpleSwap :
    (gspBase.{u} 2).support ≃ (gspBase.{u} 2).flip.support :=
  (Equiv.swap (.difference 0 1 zero_ne_one) (.positiveLong 1)).subtypeEquiv fun p ↦ by
    rw [RootPairing.Base.flip_support, mem_gspBase_two_support, mem_gspBase_two_support,
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
      Equiv.swap_apply_right, or_comm]

private theorem coe_simpleSwap_difference (h) :
    (simpleSwap.{u} ⟨.difference 0 1 zero_ne_one, h⟩ : RootSubgroupIndex 2) = .positiveLong 1 := by
  classical
  exact Equiv.swap_apply_left _ _

private theorem coe_simpleSwap_positiveLong (h) :
    (simpleSwap.{u} ⟨.positiveLong 1, h⟩ : RootSubgroupIndex 2) =
      .difference 0 1 zero_ne_one := by
  classical
  exact Equiv.swap_apply_right _ _

private theorem gspFourDualityEquiv_simpleRoot (i : (gspBase.{u} 2).support) :
    gspFourDualityEquiv ((gspRootDatum.{u} 2).root i) =
      (gspRootDatum.{u} 2).flip.root (simpleSwap i) := by
  obtain ⟨i, hi⟩ := i
  obtain rfl | rfl := mem_gspBase_two_support.mp hi
  · rw [coe_simpleSwap_difference, RootPairing.flip_root, gspFourDualityEquiv_root_difference]
  · rw [coe_simpleSwap_positiveLong, RootPairing.flip_root, gspFourDualityEquiv_root_positiveLong]

private theorem gspFourDualityEquiv_simpleCoroot (i : (gspBase.{u} 2).support)
    (x : (ULift.{u} (Fin 2) →₀ ℤ) × ℤ) :
    (gspRootDatum.{u} 2).flip.coroot' (simpleSwap i) (gspFourDualityEquiv x) =
      (gspRootDatum.{u} 2).coroot' i x := by
  rw [RootPairing.flip_coroot', RootPairing.root', RootPairing.coroot', LinearMap.flip_apply,
    gspRootDatum_toLinearMap_gspFourDualityEquiv_comm]
  obtain ⟨i, hi⟩ := i
  obtain rfl | rfl := mem_gspBase_two_support.mp hi
  · rw [coe_simpleSwap_difference, gspFourDualityEquiv_root_positiveLong]
  · rw [coe_simpleSwap_positiveLong, gspFourDualityEquiv_root_difference]

/-- **`GSp₄` is self-dual**: the isomorphism of the root datum of `GSp₄` with its dual which is
`TauCeti.gspFourDualityEquiv` on characters. -/
noncomputable def gspFourRootDatumEquivFlip :
    (gspRootDatum.{u} 2).Equiv (gspRootDatum.{u} 2).flip :=
  (gspBase 2).equivOfSimple (gspBase 2).flip gspFourDualityEquiv simpleSwap
    gspFourDualityEquiv_simpleRoot gspFourDualityEquiv_simpleCoroot

/-- On characters, the self-duality of `GSp₄` is `TauCeti.gspFourDualityEquiv`. -/
@[simp]
theorem weightEquiv_gspFourRootDatumEquivFlip :
    gspFourRootDatumEquivFlip.{u}.weightEquiv = gspFourDualityEquiv :=
  RootPairing.Base.weightEquiv_equivOfSimple ..

/-- On the cocharacters of the dual, which are the characters of `GSp₄`, the transpose of the
self-duality of `GSp₄` is again `TauCeti.gspFourDualityEquiv`. -/
@[simp]
theorem coweightEquiv_gspFourRootDatumEquivFlip :
    gspFourRootDatumEquivFlip.{u}.coweightEquiv = gspFourDualityEquiv := by
  ext1 y
  refine (gspRootDatum.{u} 2).flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.toPerfPair_apply, RootPairing.flip_toLinearMap, LinearMap.flip_apply]
  rw [← RootPairing.Equiv.toLinearMap_weightEquiv, weightEquiv_gspFourRootDatumEquivFlip,
    RootPairing.flip_toLinearMap, LinearMap.flip_apply,
    gspRootDatum_toLinearMap_gspFourDualityEquiv_comm]

/-- The map of characters of the self-duality of `GSp₄` is `TauCeti.gspFourDualityEquiv`. -/
@[simp]
theorem weightMap_gspFourRootDatumEquivFlip :
    gspFourRootDatumEquivFlip.{u}.weightMap = gspFourDualityEquiv.toLinearMap :=
  RootPairing.Base.weightMap_equivOfSimple ..

/-- The transposed map of the self-duality of `GSp₄` is `TauCeti.gspFourDualityEquiv` too. -/
@[simp]
theorem coweightMap_gspFourRootDatumEquivFlip :
    gspFourRootDatumEquivFlip.{u}.coweightMap = gspFourDualityEquiv.toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  rw [← RootPairing.Equiv.coweightEquiv_apply, coweightEquiv_gspFourRootDatumEquivFlip,
    LinearEquiv.coe_toLinearMap]

/-- The self-duality of `GSp₄` exchanges the two simple roots. -/
@[simp]
theorem indexEquiv_gspFourRootDatumEquivFlip_difference :
    gspFourRootDatumEquivFlip.{u}.indexEquiv (.difference 0 1 zero_ne_one) = .positiveLong 1 :=
  (RootPairing.Base.indexEquiv_equivOfSimple_apply _ _ _ _ _ _
    ⟨_, mem_gspBase_two_support.mpr (.inl rfl)⟩).trans (coe_simpleSwap_difference _)

/-- The self-duality of `GSp₄` exchanges the two simple roots. -/
@[simp]
theorem indexEquiv_gspFourRootDatumEquivFlip_positiveLong :
    gspFourRootDatumEquivFlip.{u}.indexEquiv (.positiveLong 1) = .difference 0 1 zero_ne_one :=
  (RootPairing.Base.indexEquiv_equivOfSimple_apply _ _ _ _ _ _
    ⟨_, mem_gspBase_two_support.mpr (.inr rfl)⟩).trans (coe_simpleSwap_positiveLong _)

/-- **`GSp₄` is self-dual as a based root datum**: the self-duality carries the base to the dual
base. -/
@[simp]
theorem gspBase_map_gspFourRootDatumEquivFlip :
    (gspBase.{u} 2).map gspFourRootDatumEquivFlip = (gspBase.{u} 2).flip :=
  RootPairing.Base.map_equivOfSimple ..

end TauCeti
