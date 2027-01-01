/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# The pinned simply connected root datum of a Dynkin type

This file assembles the explicit simply connected root data for the nine irreducible
crystallographic Dynkin families into one construction indexed by a valid
`TauCeti.DynkinType`. Both lattices are `Fin t.rank → ℤ`: the character lattice uses the
fundamental-weight basis and the cocharacter lattice uses the simple-coroot basis. Roots are
indexed by `Fin t.numRoots`, with the first `t.rank` indices the Bourbaki-numbered simple roots.

The construction dispatches directly to the coordinate data in the family modules imported
above. It does not choose a root datum from a realization theorem. The branch equations below
make this explicit data available without requiring downstream users to unfold the dispatcher.

## Main definitions

* `TauCeti.DynkinType.simplyConnectedRootDatum`: the pinned datum of a valid Dynkin type.
* `TauCeti.DynkinType.simplyConnectedBase`: its Bourbaki-numbered base.
* `TauCeti.DynkinType.simpleIndex`: the first `t.rank` root indices in Bourbaki order.

## Main results

* `TauCeti.DynkinType.hasCartanType_simplyConnectedRootDatum`: the pinned datum realizes its
  indexing Dynkin type.
* `TauCeti.DynkinType.span_coroot_simplyConnectedRootDatum`: its coroots span the cocharacter
  lattice.
* `TauCeti.DynkinType.corootKer_simplyConnectedRootDatum`: only the character `0` pairs to zero with
  all its coroots.
* `TauCeti.DynkinType.root_simpleIndex`, `coroot_simpleIndex`, and
  `mem_support_simplyConnectedBase`: the entrywise pinning of the simple roots and base.
* `TauCeti.DynkinType.pairing_simpleIndex` and `TauCeti.DynkinType.pairingIn_simpleIndex`: the
  Cartan integers at the simple indices are the entries of the Bourbaki-numbered Cartan matrix.
* `TauCeti.DynkinType.chainBotCoeff_simpleIndex`,
  `TauCeti.DynkinType.root_simpleIndex_add_nsmul_mem_range_iff` and
  `TauCeti.DynkinType.root_reflectionPerm_simpleIndex_simpleIndex`: for distinct nodes `i` and
  `j`, the `α_i`-string through `α_j` starts at `α_j` and has length `-⟨α_j, α_i^∨⟩`, and
  `s_i α_j = α_j - ⟨α_j, α_i^∨⟩ α_i`.
* `TauCeti.DynkinType.card_support_simplyConnectedBase`: the pinned base has `t.rank` elements.
* `TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply` and
  `TauCeti.DynkinType.coroot'_simplyConnectedRootDatum_apply`: the pinned pairing and coroot
  functionals are given by the dot product, uniformly in the type.
* `TauCeti.DynkinType.coroot'_simpleIndex_apply`: evaluation at a simple coroot extracts the
  corresponding fundamental-weight coordinate.
* `TauCeti.DynkinType.simpleIndex_B`, `simpleIndex_F4` and `simpleIndex_G2`: the simple-root
  index of the dispatcher is the type-`B` simple-root index `typeBSimpleIndex`, resp. the first
  four (`Fin.castAdd 44`) and two (`Fin.castAdd 10`) root indices of the `F₄` and `G₂` modules,
  for the three families carrying a special isogeny.
* `TauCeti.DynkinType.g2_root_add_iff` and `TauCeti.DynkinType.root_castAdd_eq_add_g2`: root sums in
  the assembled `G₂` datum, and the additive relations among its first six (positive) roots.

## References

The family data and numbering follow N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*,
Plates I--IX, and J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
Chapter 11.
-/

public section

namespace TauCeti.DynkinType

noncomputable section

/-! ## The uniform pinned datum -/

/-- The pinned simply connected root datum attached to a valid Dynkin type.

This is a definition by cases into the nine explicit family data. The validity proof is used only
by the type `D` construction, whose coordinate model requires `4 ≤ n`; the other family models are
defined at every rank, while validity controls which of them enter the classification list. -/
def simplyConnectedRootDatum (t : DynkinType) (ht : t.Valid) :
    RootDatum (Fin t.numRoots) (Fin t.rank → ℤ) (Fin t.rank → ℤ) :=
  match t with
  | .A n => typeASimplyConnectedRootDatum n
  | .B n => typeBSimplyConnectedRootDatum n
  | .C n => typeCSimplyConnectedRootDatum n
  | .D n => typeDSimplyConnectedRootDatum n (valid_D.mp ht)
  | .E6 => e6SimplyConnectedRootDatum
  | .E7 => e7SimplyConnectedRootDatum
  | .E8 => e8SimplyConnectedRootDatum
  | .F4 => f4SimplyConnectedRootDatum
  | .G2 => g2SimplyConnectedRootDatum

/-- The Bourbaki-numbered base of `simplyConnectedRootDatum`, supported on its first `t.rank`
root indices. -/
def simplyConnectedBase (t : DynkinType) (ht : t.Valid) :
    (t.simplyConnectedRootDatum ht).Base :=
  match t with
  | .A n => typeASimplyConnectedBase n
  | .B n => typeBSimplyConnectedBase n
  | .C n => typeCSimplyConnectedBase n
  | .D n => typeDSimplyConnectedBase n (valid_D.mp ht)
  | .E6 => e6SimplyConnectedBase
  | .E7 => e7SimplyConnectedBase
  | .E8 => e8SimplyConnectedBase
  | .F4 => f4SimplyConnectedBase
  | .G2 => g2SimplyConnectedBase

/-! ## Branch equations -/

@[simp] theorem simplyConnectedRootDatum_A (n : ℕ) (ht : (A n).Valid) :
    (A n).simplyConnectedRootDatum ht = typeASimplyConnectedRootDatum n := (rfl)

@[simp] theorem simplyConnectedRootDatum_B (n : ℕ) (ht : (B n).Valid) :
    (B n).simplyConnectedRootDatum ht = typeBSimplyConnectedRootDatum n := (rfl)

@[simp] theorem simplyConnectedRootDatum_C (n : ℕ) (ht : (C n).Valid) :
    (C n).simplyConnectedRootDatum ht = typeCSimplyConnectedRootDatum n := (rfl)

@[simp] theorem simplyConnectedRootDatum_D (n : ℕ) (ht : (D n).Valid) :
    (D n).simplyConnectedRootDatum ht = typeDSimplyConnectedRootDatum n (valid_D.mp ht) := (rfl)

@[simp] theorem simplyConnectedRootDatum_E6 (ht : E6.Valid) :
    E6.simplyConnectedRootDatum ht = e6SimplyConnectedRootDatum := (rfl)

@[simp] theorem simplyConnectedRootDatum_E7 (ht : E7.Valid) :
    E7.simplyConnectedRootDatum ht = e7SimplyConnectedRootDatum := (rfl)

@[simp] theorem simplyConnectedRootDatum_E8 (ht : E8.Valid) :
    E8.simplyConnectedRootDatum ht = e8SimplyConnectedRootDatum := (rfl)

@[simp] theorem simplyConnectedRootDatum_F4 (ht : F4.Valid) :
    F4.simplyConnectedRootDatum ht = f4SimplyConnectedRootDatum := (rfl)

@[simp] theorem simplyConnectedRootDatum_G2 (ht : G2.Valid) :
    G2.simplyConnectedRootDatum ht = g2SimplyConnectedRootDatum := (rfl)

/-- A root-sum equation in the assembled G₂ datum is equivalent to its coordinate equation. -/
theorem g2_root_add_iff {ht : G2.Valid} (i j k : Fin G2.numRoots) :
    (G2.simplyConnectedRootDatum ht).root k =
        (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root j ↔
      g2Root k = g2Root i + g2Root j := by
  simp +instances only [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_root,
    rank, numRoots]

/-- **Additive relations among the positive roots of `G₂`.** Writing `rₖ` for the root at index
`k` of the native root table: `r₂ = r₀ + r₁`, `r₃ = r₀ + r₂`, `r₄ = r₀ + r₃`, `r₅ = r₃ + r₂` and
`r₅ = r₁ + r₄`. -/
theorem root_castAdd_eq_add_g2 (ht : G2.Valid) :
    (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 2) =
        (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 0) +
          (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 1) ∧
      (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 3) =
        (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 0) +
          (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 2) ∧
      (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 4) =
        (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 0) +
          (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 3) ∧
      (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 5) =
        (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 3) +
          (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 2) ∧
      (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 5) =
        (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 1) +
          (G2.simplyConnectedRootDatum ht).root (Fin.castAdd 6 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (g2_root_add_iff _ _ _).mpr (by simp only [g2Root_apply]; decide)

-- A base is indexed by its datum, so each base equation explicitly transports along the
-- corresponding datum equation instead of exposing either dispatcher's implementation.
@[simp] theorem simplyConnectedBase_A (n : ℕ) (ht : (A n).Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_A n ht))
      ((A n).simplyConnectedBase ht) = typeASimplyConnectedBase n := (rfl)

@[simp] theorem simplyConnectedBase_B (n : ℕ) (ht : (B n).Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_B n ht))
      ((B n).simplyConnectedBase ht) = typeBSimplyConnectedBase n := (rfl)

@[simp] theorem simplyConnectedBase_C (n : ℕ) (ht : (C n).Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_C n ht))
      ((C n).simplyConnectedBase ht) = typeCSimplyConnectedBase n := (rfl)

@[simp] theorem simplyConnectedBase_D (n : ℕ) (ht : (D n).Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_D n ht))
      ((D n).simplyConnectedBase ht) =
        typeDSimplyConnectedBase n (valid_D.mp ht) := (rfl)

@[simp] theorem simplyConnectedBase_E6 (ht : E6.Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_E6 ht))
      (E6.simplyConnectedBase ht) = e6SimplyConnectedBase := (rfl)

@[simp] theorem simplyConnectedBase_E7 (ht : E7.Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_E7 ht))
      (E7.simplyConnectedBase ht) = e7SimplyConnectedBase := (rfl)

@[simp] theorem simplyConnectedBase_E8 (ht : E8.Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_E8 ht))
      (E8.simplyConnectedBase ht) = e8SimplyConnectedBase := (rfl)

@[simp] theorem simplyConnectedBase_F4 (ht : F4.Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_F4 ht))
      (F4.simplyConnectedBase ht) = f4SimplyConnectedBase := (rfl)

@[simp] theorem simplyConnectedBase_G2 (ht : G2.Valid) :
    Eq.mp (congrArg (fun P => P.Base) (simplyConnectedRootDatum_G2 ht))
      (G2.simplyConnectedBase ht) = g2SimplyConnectedBase := (rfl)

/-! ## The uniform Bourbaki pinning -/

/-- The index of the `i`-th Bourbaki simple root in the pinned root enumeration. -/
def simpleIndex (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) : Fin t.numRoots :=
  Fin.castLE (rank_le_numRoots ht) i

/-- The root enumeration index of a simple root has the same zero-based value as its node. -/
@[simp] theorem val_simpleIndex (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    (t.simpleIndex ht i : ℕ) = i := (rfl)

/-- Distinct Bourbaki nodes have distinct simple-root indices. -/
theorem simpleIndex_injective (t : DynkinType) (ht : t.Valid) :
    Function.Injective (t.simpleIndex ht) :=
  Fin.castLE_injective (rank_le_numRoots ht)

@[simp] theorem simpleIndex_inj (t : DynkinType) (ht : t.Valid) {i j : Fin t.rank} :
    t.simpleIndex ht i = t.simpleIndex ht j ↔ i = j :=
  (t.simpleIndex_injective ht).eq_iff

/-! The families `A` to `E₈` each enumerate their own roots and name their own simple-root index.
The equations below identify the dispatcher with those names, so a statement proved for one family
about its own index transfers to the uniform one. The `F₄` and `G₂` modules name no such index;
for them the equations give the dispatcher index as `Fin.castAdd`. -/

/-- The type A dispatcher uses the existing type A simple-root index. -/
@[simp] theorem simpleIndex_A (n : ℕ) (ht : (A n).Valid) (i : Fin n) :
    (A n).simpleIndex ht i = typeASimpleIndex n i := by
  apply Fin.ext
  rw [typeASimpleIndex_val]
  exact val_simpleIndex (A n) ht i

/-- The simple-root index of the dispatcher at type `B n` is type `B`'s own simple-root index. -/
@[simp] theorem simpleIndex_B (n : ℕ) (ht : (B n).Valid) (i : Fin n) :
    (B n).simpleIndex ht i = typeBSimpleIndex n i := by
  apply Fin.ext
  rw [typeBSimpleIndex_val]
  exact val_simpleIndex (B n) ht i

private theorem simpleIndex_C (n : ℕ) (ht : (C n).Valid) (i : Fin n) :
    (C n).simpleIndex ht i = typeCSimpleIndex n i := by
  apply Fin.ext
  rw [typeCSimpleIndex_val]
  exact val_simpleIndex (C n) ht i

private theorem simpleIndex_D (n : ℕ) (ht : (D n).Valid) (i : Fin n) :
    (D n).simpleIndex ht i = typeDSimpleIndex n (valid_D.mp ht) i := by
  apply Fin.ext
  rw [typeDSimpleIndex_val]
  exact val_simpleIndex (D n) ht i

private theorem simpleIndex_E6 (ht : E6.Valid) (i : Fin 6) :
    E6.simpleIndex ht i = e6SimpleIndex i := by
  apply Fin.ext
  rw [e6SimpleIndex_val]
  exact val_simpleIndex E6 ht i

private theorem simpleIndex_E7 (ht : E7.Valid) (i : Fin 7) :
    E7.simpleIndex ht i = e7SimpleIndex i := by
  apply Fin.ext
  rw [e7SimpleIndex_val]
  exact val_simpleIndex E7 ht i

private theorem simpleIndex_E8 (ht : E8.Valid) (i : Fin 8) :
    E8.simpleIndex ht i = e8SimpleIndex i := by
  apply Fin.ext
  rw [e8SimpleIndex_val]
  exact val_simpleIndex E8 ht i

/-- The simple-root index of the dispatcher at type `F₄` is the first four root indices of the `F₄`
module, `Fin.castAdd 44`. -/
@[simp] theorem simpleIndex_F4 (ht : F4.Valid) (i : Fin 4) :
    F4.simpleIndex ht i = Fin.castAdd 44 i := Fin.ext rfl

/-- The simple-root index of the dispatcher at type `G₂` is the first two root indices of the `G₂`
module, `Fin.castAdd 10`. -/
@[simp] theorem simpleIndex_G2 (ht : G2.Valid) (i : Fin 2) :
    G2.simpleIndex ht i = Fin.castAdd 10 i := Fin.ext rfl

/-- The simple coroots of the pinned datum are the standard basis of the cocharacter lattice. -/
@[simp] theorem coroot_simpleIndex (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).coroot (t.simpleIndex ht i) = Pi.single i 1 := by
  cases t <;> dsimp only [rank] at i <;>
    simp only [simplyConnectedRootDatum_A, simplyConnectedRootDatum_B, simplyConnectedRootDatum_C,
      simplyConnectedRootDatum_D, simplyConnectedRootDatum_E6, simplyConnectedRootDatum_E7,
      simplyConnectedRootDatum_E8, simplyConnectedRootDatum_F4, simplyConnectedRootDatum_G2,
      simpleIndex_A, simpleIndex_B, simpleIndex_C, simpleIndex_D, simpleIndex_E6, simpleIndex_E7,
      simpleIndex_E8, simpleIndex_F4, simpleIndex_G2, e6SimplyConnectedRootDatum_coroot,
      e7SimplyConnectedRootDatum_coroot, e8SimplyConnectedRootDatum_coroot,
      f4SimplyConnectedRootDatum_coroot, g2SimplyConnectedRootDatum_coroot] <;>
    first
    | exact coroot_typeASimpleIndex _ | exact coroot_typeBSimpleIndex _
    | exact coroot_typeCSimpleIndex _ | exact coroot_typeDSimpleIndex _ _
    | exact coroot_e6SimpleIndex _ | exact coroot_e7SimpleIndex _ | exact coroot_e8SimpleIndex _
    | exact f4Coroot_castAdd _ | exact g2Coroot_castAdd _

/-- The simple roots of the pinned datum are the rows of its Bourbaki-numbered Cartan matrix. -/
@[simp] theorem root_simpleIndex (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) =
      fun k => t.cartanMatrix i k := by
  cases t <;> dsimp only [rank] at i <;>
    simp only [simplyConnectedRootDatum_A, simplyConnectedRootDatum_B, simplyConnectedRootDatum_C,
      simplyConnectedRootDatum_D, simplyConnectedRootDatum_E6, simplyConnectedRootDatum_E7,
      simplyConnectedRootDatum_E8, simplyConnectedRootDatum_F4, simplyConnectedRootDatum_G2,
      simpleIndex_A, simpleIndex_B, simpleIndex_C, simpleIndex_D, simpleIndex_E6, simpleIndex_E7,
      simpleIndex_E8, simpleIndex_F4, simpleIndex_G2, cartanMatrix_A, cartanMatrix_B,
      cartanMatrix_C, cartanMatrix_D, cartanMatrix_E6, cartanMatrix_E7, cartanMatrix_E8,
      cartanMatrix_F4, cartanMatrix_G2, e6SimplyConnectedRootDatum_root,
      e7SimplyConnectedRootDatum_root, e8SimplyConnectedRootDatum_root,
      f4SimplyConnectedRootDatum_root,
      g2SimplyConnectedRootDatum_root] <;>
    first
    | exact root_typeASimpleIndex _ | exact root_typeBSimpleIndex _ | exact root_typeCSimpleIndex _
    | exact root_typeDSimpleIndex _ _ | exact root_e6SimpleIndex _ | exact root_e7SimpleIndex _
    | exact root_e8SimpleIndex _ | exact f4Root_castAdd _ | exact g2Root_castAdd _

/-- The pinned base is supported exactly on the first `t.rank` root indices. -/
@[simp] theorem mem_support_simplyConnectedBase (t : DynkinType) (ht : t.Valid)
    {k : Fin t.numRoots} :
    k ∈ (t.simplyConnectedBase ht).support ↔ (k : ℕ) < t.rank := by
  cases t with
  | A n => exact mem_typeASimplyConnectedBase_support
  | B n => exact mem_typeBSimplyConnectedBase_support
  | C n => exact mem_support_typeCSimplyConnectedBase
  | D n => exact mem_typeDSimplyConnectedBase_support (valid_D.mp ht)
  | E6 => exact mem_e6SimplyConnectedBase_support
  | E7 => exact mem_support_e7SimplyConnectedBase
  | E8 => exact mem_support_e8SimplyConnectedBase
  | F4 =>
    -- The case split leaves `k` in the dependent motive; expose its concrete index type before
    -- applying the family support equation.
    change Fin 48 at k
    change k ∈ f4SimplyConnectedBase.support ↔ (k : ℕ) < 4
    rw [f4SimplyConnectedBase_support]
    exact mem_f4Support
  | G2 =>
    -- As in the `F4` branch, this only refines the index type retained by the dependent motive.
    change Fin 12 at k
    change k ∈ g2SimplyConnectedBase.support ↔ (k : ℕ) < 2
    rw [g2SimplyConnectedBase_support]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- The Bourbaki numbering identifies the nodes with the support of the pinned integral base. -/
def simpleSupportEquivSimplyConnectedBase (t : DynkinType) (ht : t.Valid) :
    Fin t.rank ≃ (t.simplyConnectedBase ht).support :=
  (Fin.castLEquiv (rank_le_numRoots ht)).trans
    (Equiv.subtypeEquivRight fun _ ↦ (mem_support_simplyConnectedBase t ht).symm)

@[simp] theorem coe_simpleSupportEquivSimplyConnectedBase_apply (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) :
    ((t.simpleSupportEquivSimplyConnectedBase ht i : Fin t.numRoots)) = t.simpleIndex ht i :=
  (rfl)

/-- The inverse of the Bourbaki numbering sends a simple root to its node, with the same
zero-based value. -/
@[simp] theorem val_simpleSupportEquivSimplyConnectedBase_symm (t : DynkinType) (ht : t.Valid)
    (k : (t.simplyConnectedBase ht).support) :
    (((t.simpleSupportEquivSimplyConnectedBase ht).symm k : Fin t.rank) : ℕ) =
      (k : Fin t.numRoots) := (rfl)

/-- The simple root attached to the node of a simple root is that root. -/
@[simp] theorem simpleIndex_simpleSupportEquivSimplyConnectedBase_symm (t : DynkinType)
    (ht : t.Valid) (k : (t.simplyConnectedBase ht).support) :
    t.simpleIndex ht ((t.simpleSupportEquivSimplyConnectedBase ht).symm k) = k :=
  congrArg Subtype.val ((t.simpleSupportEquivSimplyConnectedBase ht).apply_symm_apply k)

/-- The node of the simple root attached to a node is that node. -/
@[simp] theorem simpleSupportEquivSimplyConnectedBase_symm_mk_simpleIndex (t : DynkinType)
    (ht : t.Valid) (i : Fin t.rank) (hk : t.simpleIndex ht i ∈ (t.simplyConnectedBase ht).support) :
    (t.simpleSupportEquivSimplyConnectedBase ht).symm ⟨t.simpleIndex ht i, hk⟩ = i :=
  (t.simpleSupportEquivSimplyConnectedBase ht).symm_apply_eq.2 (Subtype.ext (by simp))

/-- The pinned base has one simple root per Bourbaki node. -/
@[simp]
theorem card_support_simplyConnectedBase (t : DynkinType) (ht : t.Valid) :
    (t.simplyConnectedBase ht).support.card = t.rank := by
  rw [← Fintype.card_coe,
    ← Fintype.card_congr (t.simpleSupportEquivSimplyConnectedBase ht), Fintype.card_fin]

/-- **The pinned pairing is the dot product** of the fundamental-weight and simple-coroot
coordinates, uniformly in the Dynkin type. -/
theorem toLinearMap_simplyConnectedRootDatum_apply_apply (t : DynkinType) (ht : t.Valid)
    (x y : Fin t.rank → ℤ) :
    (t.simplyConnectedRootDatum ht).toLinearMap x y = x ⬝ᵥ y := by
  -- Unlike the entrywise pinning above, no index is retained in a dependent motive here: the case
  -- split refines `t.rank` on a constructor, so `x` and `y` already have the family's index type.
  -- Each branch therefore just rewrites the dispatcher into its family datum and applies that
  -- family's own pairing equation.
  cases t with
  | A n =>
    rw [simplyConnectedRootDatum_A]
    exact toLinearMap_typeASimplyConnectedRootDatum x y
  | B n =>
    rw [simplyConnectedRootDatum_B]
    exact toLinearMap_typeBSimplyConnectedRootDatum x y
  | C n =>
    rw [simplyConnectedRootDatum_C]
    exact toLinearMap_typeCSimplyConnectedRootDatum x y
  | D n =>
    rw [simplyConnectedRootDatum_D]
    exact toLinearMap_typeDSimplyConnectedRootDatum (valid_D.mp ht) x y
  | E6 =>
    rw [simplyConnectedRootDatum_E6]
    exact e6SimplyConnectedRootDatum_toLinearMap x y
  | E7 =>
    rw [simplyConnectedRootDatum_E7]
    exact e7SimplyConnectedRootDatum_toLinearMap_apply x y
  | E8 =>
    rw [simplyConnectedRootDatum_E8]
    exact e8SimplyConnectedRootDatum_toLinearMap_apply x y
  | F4 =>
    rw [simplyConnectedRootDatum_F4]
    exact f4SimplyConnectedRootDatum_toLinearMap_apply_apply x y
  | G2 =>
    rw [simplyConnectedRootDatum_G2]
    exact g2SimplyConnectedRootDatum_toLinearMap x y

/-- Evaluation of a coroot functional of the pinned datum on a weight is the dot product with the
corresponding coroot vector.

Not a `simp` lemma: `RootPairing.coroot'` is an abbreviation for a `LinearMap.flip`, so `simp`
rewrites the left-hand side with `LinearMap.flip_apply` before this could fire. -/
theorem coroot'_simplyConnectedRootDatum_apply (t : DynkinType) (ht : t.Valid)
    (k : Fin t.numRoots) (mu : Fin t.rank → ℤ) :
    (t.simplyConnectedRootDatum ht).coroot' k mu =
      mu ⬝ᵥ (t.simplyConnectedRootDatum ht).coroot k := by
  rw [LinearMap.flip_apply, t.toLinearMap_simplyConnectedRootDatum_apply_apply ht]

/-- Evaluation at the `i`-th simple coroot extracts the `i`-th fundamental-weight coordinate.

Not a `simp` lemma: `RootPairing.coroot'` is an abbreviation for a `LinearMap.flip`, so `simp`
rewrites the left-hand side with `LinearMap.flip_apply` before this could fire. -/
theorem coroot'_simpleIndex_apply (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) (mu : Fin t.rank → ℤ) :
    (t.simplyConnectedRootDatum ht).coroot' (t.simpleIndex ht i) mu = mu i := by
  rw [t.coroot'_simplyConnectedRootDatum_apply ht, t.coroot_simpleIndex ht,
    dotProduct_single, mul_one]

/-- **The Cartan integers of the pinned datum at the simple indices are the entries of its
Bourbaki-numbered Cartan matrix.** The simple root is a row of the Cartan matrix and the simple
coroot is a standard basis vector, so the dot product picks out one entry. -/
@[simp] theorem pairing_simpleIndex (t : DynkinType) (ht : t.Valid) (i j : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).pairing (t.simpleIndex ht i) (t.simpleIndex ht j) =
      t.cartanMatrix i j := by
  rw [← RootPairing.root_coroot_eq_pairing, toLinearMap_simplyConnectedRootDatum_apply_apply,
    root_simpleIndex, coroot_simpleIndex, dotProduct_single, mul_one]

/-- The integral form of `TauCeti.DynkinType.pairing_simpleIndex`.

The priority makes this specialized rule fire before `RootPairing.pairingIn_eq_pairing` when
`TauCeti.LinearAlgebra.RootSystem.PairingInvariance` is also imported. -/
@[simp 1100] theorem pairingIn_simpleIndex (t : DynkinType) (ht : t.Valid) (i j : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).pairingIn ℤ (t.simpleIndex ht i) (t.simpleIndex ht j) =
      t.cartanMatrix i j := by
  simpa using (t.simplyConnectedRootDatum ht).algebraMap_pairingIn ℤ (t.simpleIndex ht i)
    (t.simpleIndex ht j) |>.trans (pairing_simpleIndex t ht i j)

/-- The root string of one simple root through another starts at the latter: `α_j - α_i` is not
a root. -/
@[simp]
theorem chainBotCoeff_simpleIndex {t : DynkinType} {ht : t.Valid} (i j : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).chainBotCoeff (t.simpleIndex ht i) (t.simpleIndex ht j) =
      0 := by
  have h := RootPairing.Base.chainBotCoeff_eq_zero
    (i := t.simpleSupportEquivSimplyConnectedBase ht i)
    (j := t.simpleSupportEquivSimplyConnectedBase ht j)
  rwa [coe_simpleSupportEquivSimplyConnectedBase_apply,
    coe_simpleSupportEquivSimplyConnectedBase_apply] at h

/-- **Root strings through simple roots.** For distinct nodes `i` and `j`, the vector
`α_j + n α_i` is a root exactly when `n ≤ -⟨α_j, α_i^∨⟩`. -/
theorem root_simpleIndex_add_nsmul_mem_range_iff {t : DynkinType} {ht : t.Valid}
    {i j : Fin t.rank} (hij : i ≠ j) (n : ℕ) :
    (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j) +
          n • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) ∈
        Set.range (t.simplyConnectedRootDatum ht).root ↔
      (n : ℤ) ≤ -t.cartanMatrix j i := by
  have hne : t.simpleSupportEquivSimplyConnectedBase ht i ≠
      t.simpleSupportEquivSimplyConnectedBase ht j :=
    (t.simpleSupportEquivSimplyConnectedBase ht).injective.ne hij
  have hli := (t.simplyConnectedBase ht).linearIndependent_pair_of_ne hne
  have htop := RootPairing.Base.chainTopCoeff_eq_of_ne hne
  simp only [coe_simpleSupportEquivSimplyConnectedBase_apply, pairingIn_simpleIndex] at hli htop
  rw [RootPairing.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli, ← htop, Nat.cast_le]

/-- The reflection of the simple root `α_j` in the simple root `α_i` is
`α_j - ⟨α_j, α_i^∨⟩ α_i`. -/
theorem root_reflectionPerm_simpleIndex_simpleIndex {t : DynkinType} {ht : t.Valid}
    (i j : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).root
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht j)) =
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j) -
        t.cartanMatrix j i • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, pairing_simpleIndex]

/-! ## Uniform theorems -/

/-- The pinned datum has Cartan type `t`: its base Cartan matrix agrees with the standard one after
a relabelling of the support. The entrywise Bourbaki pinning is given by `root_simpleIndex` and
`coroot_simpleIndex`. -/
theorem hasCartanType_simplyConnectedRootDatum (t : DynkinType) (ht : t.Valid) :
    HasCartanType (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) t := by
  cases t with
  | A n => exact hasCartanType_typeASimplyConnectedRootDatum n
  | B n => exact hasCartanType_typeBSimplyConnectedRootDatum n
  | C n => exact hasCartanType_typeCSimplyConnectedRootDatum n
  | D n => exact hasCartanType_typeDSimplyConnectedRootDatum n (valid_D.mp ht)
  | E6 => exact hasCartanType_e6SimplyConnectedRootDatum
  | E7 => exact hasCartanType_e7SimplyConnectedRootDatum
  | E8 => exact hasCartanType_e8SimplyConnectedRootDatum
  | F4 => exact hasCartanType_f4SimplyConnectedRootDatum
  | G2 => exact hasCartanType_g2SimplyConnectedRootDatum

/-- The coroots of the pinned datum span the cocharacter lattice. This is the simply connected
lattice condition consumed by the pinned Chevalley--Demazure construction. -/
theorem span_coroot_simplyConnectedRootDatum (t : DynkinType) (ht : t.Valid) :
    Submodule.span ℤ (Set.range (t.simplyConnectedRootDatum ht).coroot) = ⊤ :=
  corootSpan_eq_top_of_coroot_eq_single (coroot_simpleIndex t ht)

/-- The pinned datum is semisimple: only the character `0` pairs to zero with all coroots. -/
@[simp]
theorem corootKer_simplyConnectedRootDatum (t : DynkinType) (ht : t.Valid) :
    (t.simplyConnectedRootDatum ht).corootKer = ⊥ :=
  RootPairing.corootKer_eq_bot_of_corootSpan_eq_top _ (t.span_coroot_simplyConnectedRootDatum ht)

end

end TauCeti.DynkinType
