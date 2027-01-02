/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.RootSystem.BaseChange.CartanType

/-!
# The rational root system of a Dynkin type

`TauCeti.DynkinType.simplyConnectedRootDatum` pins one integral root datum per valid Dynkin type,
on the lattices `Fin t.rank → ℤ`. The constructions which build a semisimple Lie algebra out of a
root system want instead a root *system* over a field of characteristic zero: the roots must span
the ambient space, which they do not in general over the simply connected character lattice, since
that lattice is the weight lattice and the roots only span the root lattice inside it. The two
lattices agree exactly when the Cartan matrix is unimodular, so integrally the roots do span for
`E₈`, `F₄` and `G₂`, and fail to span for every other valid type.

This file base-changes the pinned datum to `ℚ`, using `TauCeti.rootPairingBaseChange`, and proves
that the result is a genuine root system: the roots span, because the `t.rank` simple roots are
linearly independent in a space of dimension `t.rank`, and the coroots span, because they already
did over `ℤ`. The pinned base and the Bourbaki-numbered Cartan matrix survive the base change
unchanged, so the rational system realizes the same Dynkin type as the datum it comes from.

The rational system is also reduced and irreducible, which are the two remaining hypotheses of
Geck's Chevalley basis `RootPairing.GeckConstruction.basis`. Reducedness holds already over `ℤ`,
where it is a property of the explicit root tables, and transports by the general theorem
`TauCeti.isReduced_rootPairingBaseChange`. Irreducibility is not available integrally and is
instead deduced over `ℚ` from connectedness of the pinned Dynkin diagram.

## Main definitions

* `TauCeti.DynkinType.rationalRootSystem`: the pinned datum of a valid Dynkin type, base-changed
  to `ℚ`.
* `TauCeti.DynkinType.rationalBase`: its Bourbaki-numbered base.
* `TauCeti.DynkinType.simpleSupportEquiv`: the Bourbaki numbering of the support of that base.
* `TauCeti.DynkinType.negRootList` and `TauCeti.DynkinType.posRootList`: the negative and the
  positive roots, each listed without repetitions.

## Main results

* `TauCeti.DynkinType.instIsRootSystemRationalRootSystem`: the roots and coroots span.
* `TauCeti.DynkinType.span_range_intCast_eq_top_of_rootSpan_le`: integral weights that generate a
  lattice containing the roots span the rational weight space.
* `TauCeti.DynkinType.hasCartanType_rationalRootSystem`: the rational system realizes its own
  Dynkin type against the pinned numbering.
* `TauCeti.DynkinType.pairingIn_rationalRootSystem`: its Cartan integers are those of the datum.
* `TauCeti.DynkinType.height_rationalBase`: rational base change preserves root heights.
* `TauCeti.DynkinType.instIsReducedRationalRootSystem` and
  `TauCeti.DynkinType.instIsIrreducibleRationalRootSystem`: the rational system is reduced and
  irreducible.
* `TauCeti.DynkinType.coroot'_rationalRootSystem_apply` and
  `TauCeti.DynkinType.coroot'_rationalRootSystem_simpleIndex`: the value of a coroot at a weight is
  the dot product, and a simple coroot reads off a coordinate.
* `TauCeti.DynkinType.forall_mem_support_exists_natCast_coroot'_iff`: the dominant integral weights
  are the vectors of natural numbers.
* `TauCeti.DynkinType.cartanMatrix_rationalBase`: read through the Bourbaki numbering, the Cartan
  matrix of the pinned base is the standard Cartan matrix of the Dynkin type.

## References

The passage from a root datum over `ℤ` to the root system over `ℚ` it determines is standard; see
N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1. This supplies the
root-system input of the Chevalley basis of the pinned Chevalley--Demazure group schemes over `ℤ`.
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix Set
open Submodule (span)

noncomputable section

variable (t : DynkinType) (ht : t.Valid)

/-! ## The base change to `ℚ` -/

/-- **The rational root system of a valid Dynkin type**: the pinned simply connected root datum
with its roots and coroots read in `Fin t.rank → ℚ`. The pairing is again the dot product, and the
reflection permutation is unchanged. -/
def rationalRootSystem :
    RootPairing (Fin t.numRoots) ℚ (Fin t.rank → ℚ) (Fin t.rank → ℚ) :=
  rootPairingBaseChange ℚ (t.simplyConnectedRootDatum ht)
    (toLinearMap_simplyConnectedRootDatum_apply_apply t ht)

/-- Identify the rational root system with entrywise base change of its integral datum.
The body of `rationalRootSystem` is not exposed to importing modules, so use this equation
to apply constructions on base-changed pairings to the rational model. -/
theorem rationalRootSystem_def :
    t.rationalRootSystem ht = rootPairingBaseChange ℚ (t.simplyConnectedRootDatum ht)
      (toLinearMap_simplyConnectedRootDatum_apply_apply t ht) :=
  (rfl)

/-- The Bourbaki-numbered base of `TauCeti.DynkinType.rationalRootSystem`, supported on the same
first `t.rank` root indices as the base of the integral datum. -/
def rationalBase : (t.rationalRootSystem ht).Base :=
  rootPairingBaseChangeBase ℚ (t.simplyConnectedRootDatum ht)
    (toLinearMap_simplyConnectedRootDatum_apply_apply t ht) (t.simplyConnectedBase ht)

@[simp] theorem root_rationalRootSystem (i : Fin t.numRoots) (k : Fin t.rank) :
    (t.rationalRootSystem ht).root i k = ((t.simplyConnectedRootDatum ht).root i k : ℚ) := by
  rw [rationalRootSystem, root_rootPairingBaseChange, piAlgebraMap_apply]
  simp

/-- Rational base change preserves and reflects integral root-string relations. -/
theorem root_rationalRootSystem_eq_add_zsmul_iff (α β γ : Fin t.numRoots) (n : ℤ) :
    (t.rationalRootSystem ht).root γ =
        (t.rationalRootSystem ht).root β + (n : ℚ) • (t.rationalRootSystem ht).root α ↔
      (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root β + n •
          (t.simplyConnectedRootDatum ht).root α := by
  simp only [funext_iff, Pi.add_apply, Pi.smul_apply, root_rationalRootSystem,
    smul_eq_mul, ← Int.cast_mul, ← Int.cast_add, Int.cast_inj]

/-- Rational base change preserves and reflects integral root relations `d = n a + c` with a
natural coefficient `n`. -/
theorem root_rationalRootSystem_eq_nsmul_add_iff (a c d : Fin t.numRoots) (n : ℕ) :
    (t.rationalRootSystem ht).root d =
        n • (t.rationalRootSystem ht).root a + (t.rationalRootSystem ht).root c ↔
      (t.simplyConnectedRootDatum ht).root d =
        n • (t.simplyConnectedRootDatum ht).root a + (t.simplyConnectedRootDatum ht).root c := by
  simpa only [Int.cast_natCast, Nat.cast_smul_eq_nsmul, natCast_zsmul, add_comm] using
    t.root_rationalRootSystem_eq_add_zsmul_iff ht a c d n

/-- Rational base change preserves and reflects integral root relations `d = j a + k b` with
natural coefficients `j` and `k`. -/
theorem root_rationalRootSystem_eq_nsmul_add_nsmul_iff (a b d : Fin t.numRoots) (j k : ℕ) :
    (t.rationalRootSystem ht).root d =
        j • (t.rationalRootSystem ht).root a + k • (t.rationalRootSystem ht).root b ↔
      (t.simplyConnectedRootDatum ht).root d =
        j • (t.simplyConnectedRootDatum ht).root a +
          k • (t.simplyConnectedRootDatum ht).root b :=
  root_rootPairingBaseChange_eq_nsmul_add_nsmul_iff ..

@[simp] theorem coroot_rationalRootSystem (i : Fin t.numRoots) (k : Fin t.rank) :
    (t.rationalRootSystem ht).coroot i k = ((t.simplyConnectedRootDatum ht).coroot i k : ℚ) := by
  rw [rationalRootSystem, coroot_rootPairingBaseChange, piAlgebraMap_apply]
  simp

/-- The rational simple coroots are the standard coordinate vectors. -/
@[simp] theorem coroot_rationalRootSystem_simpleIndex (i : Fin t.rank) :
    (t.rationalRootSystem ht).coroot (t.simpleIndex ht i) = Pi.single i 1 := by
  ext j
  simp only [coroot_rationalRootSystem, coroot_simpleIndex]
  by_cases hij : i = j <;> simp [hij]

@[simp] theorem reflectionPerm_rationalRootSystem :
    (t.rationalRootSystem ht).reflectionPerm = (t.simplyConnectedRootDatum ht).reflectionPerm :=
  reflectionPerm_rootPairingBaseChange ..

/-- The pairing of the rational system is the dot product of `Fin t.rank → ℚ` with itself. -/
@[simp] theorem toLinearMap_rationalRootSystem (x y : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).toLinearMap x y = x ⬝ᵥ y :=
  toLinearMap_rootPairingBaseChange ..

@[simp] theorem pairing_rationalRootSystem (i j : Fin t.numRoots) :
    (t.rationalRootSystem ht).pairing i j = ((t.simplyConnectedRootDatum ht).pairing i j : ℚ) := by
  rw [rationalRootSystem, pairing_rootPairingBaseChange]
  simp

@[simp] theorem support_rationalBase :
    (t.rationalBase ht).support = (t.simplyConnectedBase ht).support :=
  support_rootPairingBaseChangeBase ..

/-- Rational base change preserves the height of every root in the pinned base. -/
@[simp] theorem height_rationalBase (i : Fin t.numRoots) :
    (t.rationalBase ht).height i = (t.simplyConnectedBase ht).height i :=
  height_rootPairingBaseChangeBase ..

/-- The rational and integral pinned bases define the same set of positive root indices. -/
theorem posRoots_rationalRootSystem :
    posRoots (t.rationalRootSystem ht) (t.rationalBase ht) =
      posRoots (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) := by
  ext i
  simp only [mem_posRoots, RootPairing.Base.isPos_iff, height_rationalBase]

/-- The rational and integral pinned bases define the same set of negative root indices. -/
theorem negRoots_rationalRootSystem :
    negRoots (t.rationalRootSystem ht) (t.rationalBase ht) =
      negRoots (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) := by
  rw [← compl_posRoots, posRoots_rationalRootSystem, compl_posRoots]

/-- The rational root of `-γ` is the negative of the rational root of `γ`. -/
theorem root_rationalRootSystem_reflectionPerm_self (γ : Fin t.numRoots) :
    (t.rationalRootSystem ht).root ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) =
      -(t.rationalRootSystem ht).root γ := by
  rw [← reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm_self]

/-- A root `γ` is negative and different from `-α` exactly when `-γ` is positive and different
from `α`, for the pinned rational base. -/
theorem mem_negRoots_diff_singleton_iff_reflectionPerm_self_mem_posRoots (α γ : Fin t.numRoots) :
    γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) \
        {(t.simplyConnectedRootDatum ht).reflectionPerm α α} ↔
      (t.simplyConnectedRootDatum ht).reflectionPerm γ γ ∈
        posRoots (t.rationalRootSystem ht) (t.rationalBase ht) \ {α} := by
  simpa only [reflectionPerm_rationalRootSystem] using
    (reflectionPerm_self_mem_posRoots_diff_singleton_iff (t.rationalRootSystem ht)
      (t.rationalBase ht) α γ).symm

instance instIsCrystallographicRationalRootSystem : (t.rationalRootSystem ht).IsCrystallographic :=
  isCrystallographic_rootPairingBaseChange ..

/-- Extension to the rationals preserves descending root-string lengths. -/
@[simp] theorem chainBotCoeff_rationalRootSystem (i j : Fin t.numRoots) :
    (t.rationalRootSystem ht).chainBotCoeff i j =
      (t.simplyConnectedRootDatum ht).chainBotCoeff i j :=
  chainBotCoeff_rootPairingBaseChange ..

/-- Extension to the rationals preserves ascending root-string lengths. -/
@[simp] theorem chainTopCoeff_rationalRootSystem (i j : Fin t.numRoots) :
    (t.rationalRootSystem ht).chainTopCoeff i j =
      (t.simplyConnectedRootDatum ht).chainTopCoeff i j :=
  chainTopCoeff_rootPairingBaseChange ..

/-- The Cartan integers of the rational system are those of the integral datum. -/
@[simp] theorem pairingIn_rationalRootSystem (i j : Fin t.numRoots) :
    (t.rationalRootSystem ht).pairingIn ℤ i j = (t.simplyConnectedRootDatum ht).pairingIn ℤ i j :=
  pairingIn_rootPairingBaseChange ..

/-! ## The rational system is a root system -/

/-- The coroots of the rational system span the rational cocharacter space, because the coroots of
the simply connected datum already span the cocharacter lattice. -/
theorem span_range_coroot_rationalRootSystem_eq_top :
    span ℚ (range (t.rationalRootSystem ht).coroot) = ⊤ :=
  span_range_coroot_rootPairingBaseChange_eq_top ℚ _ _ (span_coroot_simplyConnectedRootDatum t ht)

/-- The simple roots of the rational system are `t.rank` linearly independent vectors in a space of
dimension `t.rank`, so the roots span the rational character space. This is the statement which
fails integrally outside the unimodular types `E₈`, `F₄` and `G₂`: over `ℤ` the roots span only the
root lattice, which is a proper sublattice of the weight lattice whenever the Cartan matrix has
determinant other than `1`. -/
theorem span_range_root_rationalRootSystem_eq_top :
    span ℚ (range (t.rationalRootSystem ht).root) = ⊤ := by
  have hli : LinearIndependent ℚ fun i : ((t.rationalBase ht).support : Finset _) =>
      (t.rationalRootSystem ht).root i := (t.rationalBase ht).linearIndepOn_root
  have hcard : Fintype.card ((t.rationalBase ht).support : Finset _) =
      Module.finrank ℚ (Fin t.rank → ℚ) := by
    rw [Fintype.card_coe, Module.finrank_fin_fun, support_rationalBase]
    exact card_support_simplyConnectedBase t ht
  refine top_le_iff.mp ?_
  rw [← hli.span_eq_top_of_card_eq_finrank' hcard]
  exact Submodule.span_mono (by rintro - ⟨i, rfl⟩; exact mem_range_self (i : Fin t.numRoots))

/-- Integral weights that generate a lattice containing the roots span the rational weight space. -/
theorem span_range_intCast_eq_top_of_rootSpan_le {η : Type*} {wt : η → Fin t.rank → ℤ}
    (h : (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤ span ℤ (range wt)) :
    span ℚ (range fun a i ↦ (wt a i : ℚ)) = ⊤ := by
  have hle : span ℤ (range wt) ≤
      ((span ℚ (range fun a i ↦ (wt a i : ℚ))).restrictScalars ℤ).comap
        (Pi.algebraMap (Fin t.rank) ℤ ℚ) :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨a, by ext i; simp [piAlgebraMap_apply]⟩
  rw [← top_le_iff, ← span_range_root_rationalRootSystem_eq_top t ht, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hi : (t.rationalRootSystem ht).root i =
      Pi.algebraMap (Fin t.rank) ℤ ℚ ((t.simplyConnectedRootDatum ht).root i) := by
    ext k
    simp [piAlgebraMap_apply]
  rw [hi]
  exact hle (h (Submodule.subset_span ⟨i, rfl⟩))

instance instIsRootSystemRationalRootSystem : (t.rationalRootSystem ht).IsRootSystem where
  span_root_eq_top := span_range_root_rationalRootSystem_eq_top t ht
  span_coroot_eq_top := span_range_coroot_rationalRootSystem_eq_top t ht

/-! ## The rational system is reduced and irreducible -/

/-- **The rational system is reduced.** This is reducedness of the pinned integral datum
transported along the injective base change from `ℤ` to `ℚ`. -/
instance instIsReducedRationalRootSystem : (t.rationalRootSystem ht).IsReduced := by
  let _ := isReduced_simplyConnectedRootDatum t ht
  exact isReduced_rootPairingBaseChange ℚ _ _

/-! ## The rational system realizes its own Dynkin type -/

/-- **The rational system has Cartan type `t`.** The base change leaves both the support of the
pinned base and every Cartan integer alone, so the relabelling exhibited by the integral datum
still works. -/
theorem hasCartanType_rationalRootSystem :
    HasCartanType (t.rationalRootSystem ht) (t.rationalBase ht) t :=
  (hasCartanType_simplyConnectedRootDatum t ht).rootPairingBaseChange ℚ _

/-- **The rational system is irreducible.** The pinned Dynkin diagram of a valid type is connected,
which over a field of characteristic zero forces irreducibility. -/
instance instIsIrreducibleRationalRootSystem : (t.rationalRootSystem ht).IsIrreducible :=
  (hasCartanType_rationalRootSystem t ht).isIrreducible ht

/-! ## The Bourbaki numbering of the base support -/

theorem mem_support_rationalBase {k : Fin t.numRoots} :
    k ∈ (t.rationalBase ht).support ↔ (k : ℕ) < t.rank := by
  rw [support_rationalBase, mem_support_simplyConnectedBase]

/-- **The Bourbaki numbering of the pinned base.** Bourbaki node `i`, at `Fin` index `i - 1`, is
the element `t.simpleIndex ht i` of the support of `TauCeti.DynkinType.rationalBase`. Downstream
constructions index simple roots by `Fin t.rank` and reach the support through this equivalence, so
that no second numbering of the nodes is introduced. -/
def simpleSupportEquiv : Fin t.rank ≃ (t.rationalBase ht).support :=
  (t.simpleSupportEquivSimplyConnectedBase ht).trans
    (supportEquivRootPairingBaseChangeBase ℚ _ _ _).symm

@[simp] theorem coe_simpleSupportEquiv (i : Fin t.rank) :
    ((t.simpleSupportEquiv ht i : Fin t.numRoots)) = t.simpleIndex ht i := by
  let e := supportEquivRootPairingBaseChangeBase ℚ (t.simplyConnectedRootDatum ht)
    (toLinearMap_simplyConnectedRootDatum_apply_apply t ht) (t.simplyConnectedBase ht)
  let x := t.simpleSupportEquivSimplyConnectedBase ht i
  have hcoe : ((e.symm x : Fin t.numRoots)) = (x : Fin t.numRoots) := by
    calc
      (e.symm x : Fin t.numRoots) = (e (e.symm x) : Fin t.numRoots) :=
        (coe_supportEquivRootPairingBaseChangeBase ℚ _ _ _ (e.symm x)).symm
      _ = (x : Fin t.numRoots) := congrArg Subtype.val (e.apply_symm_apply x)
  calc
    ((t.simpleSupportEquiv ht i : Fin t.numRoots)) = (e.symm x : Fin t.numRoots) := rfl
    _ = (x : Fin t.numRoots) := hcoe
    _ = t.simpleIndex ht i := coe_simpleSupportEquivSimplyConnectedBase_apply t ht i

variable {t ht} in
/-- Every Bourbaki-numbered simple root `t.simpleIndex ht i` lies in the support of the pinned
base. -/
theorem simpleIndex_mem_support (i : Fin t.rank) :
    t.simpleIndex ht i ∈ (t.rationalBase ht).support := by
  rw [← coe_simpleSupportEquiv]
  exact (t.simpleSupportEquiv ht i).property

variable {t ht} in
/-- A simple root belongs to the positive roots of the pinned rational base. -/
theorem simpleIndex_mem_posRoots (i : Fin t.rank) :
    t.simpleIndex ht i ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
  (mem_posRoots _ _ _).mpr
    (RootPairing.Base.isPos_of_mem_support (simpleIndex_mem_support i))

variable {t ht} in
/-- A simple root is positive with respect to the pinned integral base. -/
theorem isPos_simplyConnectedBase_simpleIndex (i : Fin t.rank) :
    (t.simplyConnectedBase ht).IsPos (t.simpleIndex ht i) :=
  (t.simplyConnectedBase ht).isPos_of_mem_support
    (by rw [← support_rationalBase]; exact simpleIndex_mem_support i)

variable {t ht} in
/-- The positive roots split into the roots other than a chosen simple root and that root. -/
theorem posRoots_eq_diff_union_simpleIndex (i : Fin t.rank) :
    posRoots (t.rationalRootSystem ht) (t.rationalBase ht) =
      (posRoots (t.rationalRootSystem ht) (t.rationalBase ht) \ {t.simpleIndex ht i}) ∪
        {t.simpleIndex ht i} :=
  (Set.sdiff_union_of_subset
    (Set.singleton_subset_iff.mpr (simpleIndex_mem_posRoots i))).symm

variable {t ht} in
/-- Every element of the support of the pinned base is a Bourbaki-numbered simple root
`t.simpleIndex ht i`. -/
theorem exists_simpleIndex_eq_of_mem_support {k : Fin t.numRoots}
    (hk : k ∈ (t.rationalBase ht).support) : ∃ i, t.simpleIndex ht i = k := by
  obtain ⟨i, hi⟩ := (t.simpleSupportEquiv ht).surjective ⟨k, hk⟩
  exact ⟨i, by rw [← coe_simpleSupportEquiv, hi]⟩

/-! ## Lists of the negative and of the positive roots -/

/-- The negative roots, in some order without repetitions. -/
def negRootList : List (Fin t.numRoots) :=
  (negRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList

/-- The positive roots, in some order without repetitions. -/
def posRootList : List (Fin t.numRoots) :=
  (posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList

variable {t ht} in
/-- The list of the negative roots has no repetitions. -/
theorem nodup_negRootList : (t.negRootList ht).Nodup :=
  Finset.nodup_toList _

variable {t ht} in
/-- The list of the positive roots has no repetitions. -/
theorem nodup_posRootList : (t.posRootList ht).Nodup :=
  Finset.nodup_toList _

variable {t ht} in
/-- The members of `t.negRootList ht` are the negative roots. -/
@[simp]
theorem mem_negRootList {γ : Fin t.numRoots} :
    γ ∈ t.negRootList ht ↔ γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [negRootList, Finset.mem_toList, mem_negRootsFinset]

variable {t ht} in
/-- The members of `t.posRootList ht` are the positive roots. -/
@[simp]
theorem mem_posRootList {γ : Fin t.numRoots} :
    γ ∈ t.posRootList ht ↔ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [posRootList, Finset.mem_toList, mem_posRootsFinset]

/-! ## Coroots in coordinates -/

/-- A coroot of the pinned rational root system is evaluated by the dot product. -/
theorem coroot'_rationalRootSystem_apply (i : Fin t.numRoots) (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).coroot' i x =
      ∑ k, x k * ((t.simplyConnectedRootDatum ht).coroot i k : ℚ) := by
  rw [LinearMap.flip_apply, toLinearMap_rationalRootSystem, dotProduct]
  simp only [coroot_rationalRootSystem]

/-- A simple coroot of the pinned rational root system reads off a coordinate. -/
theorem coroot'_rationalRootSystem_simpleIndex (k : Fin t.rank) (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).coroot' (t.simpleIndex ht k) x = x k := by
  rw [LinearMap.flip_apply, toLinearMap_rationalRootSystem, coroot_rationalRootSystem_simpleIndex,
    dotProduct_single, mul_one]

/-- For the pinned rational root system, a weight takes natural values on the simple coroots exactly
when its coordinates are natural numbers. -/
theorem forall_mem_support_exists_natCast_coroot'_iff {x : Fin t.rank → ℚ} :
    (∀ i ∈ (t.rationalBase ht).support, ∃ n : ℕ, (t.rationalRootSystem ht).coroot' i x = n) ↔
      ∀ k, ∃ n : ℕ, x k = n := by
  refine ⟨fun h k ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa only [coroot'_rationalRootSystem_simpleIndex] using h _ (simpleIndex_mem_support k)
  · obtain ⟨k, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
    simpa only [coroot'_rationalRootSystem_simpleIndex] using h k

/-! ## The Cartan matrix of the pinned base -/

/-- **The Cartan matrix of the pinned base is the standard Cartan matrix of the Dynkin type**, read
through the Bourbaki numbering. This is what lets a construction stated against
`RootPairing.Base.cartanMatrix` be read off `TauCeti.DynkinType.cartanMatrix`. -/
@[simp] theorem cartanMatrix_rationalBase (i j : Fin t.rank) :
    (t.rationalBase ht).cartanMatrix (t.simpleSupportEquiv ht i) (t.simpleSupportEquiv ht j) =
      t.cartanMatrix i j := by
  rw [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    coe_simpleSupportEquiv, coe_simpleSupportEquiv, pairingIn_rationalRootSystem,
    pairingIn_simpleIndex]

/-- The Cartan matrix of the pinned base at two of its simple roots, read through the inverse of
the Bourbaki numbering. This is the form `TauCeti.coxeterMatrixOfBase_eq_coxeterMatrix_reindex`
asks for. -/
theorem cartanMatrix_rationalBase_symm (i j : (t.rationalBase ht).support) :
    (t.rationalBase ht).cartanMatrix i j =
      t.cartanMatrix ((t.simpleSupportEquiv ht).symm i) ((t.simpleSupportEquiv ht).symm j) := by
  rw [← cartanMatrix_rationalBase, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end

end TauCeti.DynkinType
