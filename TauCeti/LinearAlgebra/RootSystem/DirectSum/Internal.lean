/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projection
public import TauCeti.LinearAlgebra.RootSystem.DirectSum.Basic
import Mathlib.Algebra.Ring.Regular
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.HomInvariance.Basic

/-!
# Finite internal direct sums of root pairings

Given an ambient module `M` over a commutative ring `R` with `2 ≠ 0` (`[CommRing R]`,
`[NeZero (2 : R)]`) decomposed as a finite internal direct sum of submodules
`E : κ → Submodule R M` (witnessed by `[Finite κ]`, `iSupIndep E`, and `⨆ c, E c = ⊤`, requiring
neither `Fintype κ` nor `DecidableEq κ`), and a root pairing `P c : RootPairing (ι c) R (E c) (N c)`
on each summand, `RootPairing.internalDirectSum hEi hEt P` assembles them into a root pairing on
`M` and its dual `Module.Dual R M` with the literal evaluation pairing `Module.Dual.eval R M`.

The scalar restriction `NeZero (2 : R)` is required so that each summand's roots and coroots are
nonzero (`RootPairing.ne_zero`, `RootPairing.ne_zero'`), separating roots and coroot functionals
across distinct summands. By contrast, the reflexivity argument needs no `2 ≠ 0` hypothesis and
works over any commutative ring `R`: each summand `E c` is reflexive because its root pairing `P c`
is perfect (`Module.IsReflexive.of_isPerfPair`), so `Module.IsReflexive.pi` makes `∀ c, E c`
reflexive, and `Module.equiv (internalDirectSumEquiv hEi hEt)` transports reflexivity to `M`,
making `Module.Dual.eval R M` a perfect pairing with no field, freeness, or finiteness hypotheses
on `M` or the summands. Each root `⟨c, i⟩` is the inclusion `((P c).root i : M)`, and each coroot
`⟨c, i⟩` is `(P c).coroot' i` composed with `TauCeti.internalProjection hEi hEt c`.

When `[Fintype κ]` and `[DecidableEq κ]` are available, `RootPairing.piEquivInternalDirectSum`
identifies `RootPairing.pi P` with `RootPairing.internalDirectSum hEi hEt P`. Transporting the
external direct-sum theory along this equivalence yields root-system, root-lattice,
subring-valuedness, reducedness, and functoriality results for `internalDirectSum`, requiring only
`[Finite κ]` wherever no `Finset.univ` appears in the statement.

## Main definitions

* `RootPairing.internalDirectSum`: the finite internal direct sum of root pairings on submodules
  `E c ≤ M`, taking values in `M` and `Module.Dual R M` with `Module.Dual.eval R M`.
* `RootPairing.piEquivInternalDirectSum`: the canonical equivalence between `RootPairing.pi P` and
  `RootPairing.internalDirectSum hEi hEt P`.
* `RootPairing.Equiv.internalDirectSumCongr`: functoriality of `RootPairing.internalDirectSum`
  under reindexing and summand equivalences.

## Main results

* `RootPairing.coe_internalDirectSum_root`, `RootPairing.coe_internalDirectSum_coroot`,
  `RootPairing.toPerfPair_symm_internalDirectSum_coroot_comp_same`,
  `RootPairing.range_internalDirectSum_root`,
  `RootPairing.coe_mem_range_internalDirectSum_root_iff`,
  `RootPairing.range_internalDirectSum_coroot`,
  `RootPairing.comp_internalProjection_mem_range_internalDirectSum_coroot_iff`: root and coroot
  evaluations, coroot restriction, and characterization of roots and coroots of an internal direct
  sum inside `M` and `Module.Dual R M`.
* `RootPairing.piEquivInternalDirectSum_weightEquiv`,
  `RootPairing.piEquivInternalDirectSum_weightMap_single`,
  `RootPairing.piEquivInternalDirectSum_weightEquiv_symm_apply`,
  `RootPairing.piEquivInternalDirectSum_coweightMap_apply`,
  `RootPairing.piEquivInternalDirectSum_coweightMap_comp_internalProjection`,
  `RootPairing.piEquivInternalDirectSum_coweightEquiv_symm_apply`,
  `RootPairing.piEquivInternalDirectSum_coweightEquiv_symm_single`: weight and coweight coordinate
  formulas for `piEquivInternalDirectSum` and its inverse.
* `RootPairing.mem_rootSpan_internalDirectSum_iff` and
  `RootPairing.mem_corootSpan_internalDirectSum_iff`: membership in the `S`-span (in particular
  `ℤ`-lattice) of roots and coroots of `internalDirectSum` along `TauCeti.internalProjection` and
  summand restriction.
* `RootPairing.isRootSystem_internalDirectSum_iff`,
  `RootPairing.isValuedIn_internalDirectSum_iff`,
  `RootPairing.isReduced_of_internalDirectSum`,
  `RootPairing.isReduced_internalDirectSum_iff_of_isRegular`,
  `RootPairing.isReduced_internalDirectSum_iff`: characterization and preservation of structural
  properties for internal direct sums.
* `RootPairing.Equiv.internalDirectSumCongr_id`, `RootPairing.Equiv.internalDirectSumCongr_comp`,
  `RootPairing.Equiv.toPerfPair_symm_internalDirectSumCongr_coweightMap`,
  `RootPairing.Equiv.internalDirectSumCongr_coweightMap_comp_internalProjection`: identity,
  composition, and coweight coordinate formulas for `RootPairing.Equiv.internalDirectSumCongr`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI §1, no. 2.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), Appendix C, C.23.
-/

public section

open Function Set Submodule TauCeti

namespace RootPairing

section Internal

variable {κ R M : Type*} [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M]
  {E : κ → Submodule R M} (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
  {ι N : κ → Type*} [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  (P : ∀ c, RootPairing (ι c) R (E c) (N c))

include hEi hEt in
private theorem coe_root_ne_coe {c d : κ} (hdc : d ≠ c) (i : ι d) (x : E c) :
    ((P d).root i : M) ≠ (x : M) := by
  intro h
  have h0 : (P d).root i = 0 := by
    have := congrArg (internalProjection hEi hEt d) h
    simpa [internalProjection_apply_of_ne hEi hEt hdc.symm] using this
  exact (P d).ne_zero i h0

include hEi hEt in
private theorem internalDirectSum_root_injective :
    Function.Injective fun s : Σ c, ι c ↦ ((P s.1).root s.2 : M) := by
  rintro ⟨c, i⟩ ⟨d, j⟩ h
  by_cases hcd : c = d
  · subst hcd
    exact congrArg (Sigma.mk c) ((P c).root.injective (Subtype.ext h))
  · exact (coe_root_ne_coe hEi hEt P hcd i ((P d).root j) h).elim

include hEi hEt in
private theorem coroot'_comp_internalProjection_ne {c d : κ} (hdc : d ≠ c) (i : ι d)
    (g : Module.Dual R (E c)) :
    ((P d).coroot' i).comp (internalProjection hEi hEt d) ≠
      g.comp (internalProjection hEi hEt c) := by
  intro h
  have h0 : (2 : R) = 0 := by
    have hx := LinearMap.congr_fun h ((P d).root i : M)
    simpa [internalProjection_apply_of_ne hEi hEt hdc, root_coroot'_eq_pairing] using hx
  exact two_ne_zero h0

private theorem internalDirectSum_coroot_injective :
    Function.Injective fun s : Σ c, ι c ↦
      ((P s.1).coroot' s.2).comp (internalProjection hEi hEt s.1) := by
  rintro ⟨c, i⟩ ⟨d, j⟩ h
  by_cases hcd : c = d
  · subst hcd
    refine congrArg (Sigma.mk c) ((P c).coroot.injective ?_)
    refine (P c).flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
    have hx := LinearMap.congr_fun h (x : M)
    simpa [coroot'] using hx
  · exact (coroot'_comp_internalProjection_ne hEi hEt P hcd i ((P d).coroot' j) h).elim

/-- **The finite internal direct sum of root pairings on submodules `E c ≤ M`.**

Constructed over a commutative ring `R` with `2 ≠ 0` (`NeZero (2 : R)`), which guarantees nonzero
summand roots and coroots and keeps them separated across distinct summands (while reflexivity of
`M` needs no `2 ≠ 0` restriction). The weight space is `M`, the coweight space is
`Module.Dual R M`, and the pairing is the literal evaluation map `Module.Dual.eval R M`. Each root
`⟨c, i⟩` is the inclusion `((P c).root i : M)` and each coroot `⟨c, i⟩` is `(P c).coroot' i ∘ₗ
TauCeti.internalProjection hEi hEt c`. -/
noncomputable def internalDirectSum [Finite κ] :
    RootPairing (Σ c, ι c) R M (Module.Dual R M) where
  toLinearMap := Module.Dual.eval R M
  isPerfPair_toLinearMap := by
    let _ := Fintype.ofFinite κ
    have : ∀ c, Module.IsReflexive R (E c) := fun c ↦
      Module.IsReflexive.of_isPerfPair (P c).toLinearMap
    have : Module.IsReflexive R (∀ c, E c) := Module.IsReflexive.pi
    have : Module.IsReflexive R M := Module.equiv (internalDirectSumEquiv hEi hEt)
    infer_instance
  root := ⟨fun s ↦ ((P s.1).root s.2 : M), internalDirectSum_root_injective hEi hEt P⟩
  coroot :=
    ⟨fun s ↦ ((P s.1).coroot' s.2).comp (internalProjection hEi hEt s.1),
      internalDirectSum_coroot_injective hEi hEt P⟩
  root_coroot_two s := by
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, LinearMap.comp_apply,
      internalProjection_apply, root_coroot'_eq_pairing, pairing_same]
  reflectionPerm :=
    let _ := Fintype.ofFinite κ
    let _ := Classical.decEq κ
    (pi P).reflectionPerm
  reflectionPerm_root := by
    rintro ⟨c, i⟩ ⟨d, j⟩
    let _ := Fintype.ofFinite κ; classical
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, LinearMap.comp_apply]
    rcases eq_or_ne c d with rfl | hcd
    · rw [pi_reflectionPerm_same, internalProjection_apply]
      have h := congrArg Subtype.val ((P c).reflectionPerm_root i j)
      simpa [Submodule.coe_sub, SetLike.val_smul, coroot'] using h
    · rw [pi_reflectionPerm_ne P hcd, internalProjection_apply_of_ne hEi hEt hcd.symm]; simp
  reflectionPerm_coroot := by
    rintro ⟨c, i⟩ ⟨d, j⟩
    let _ := Fintype.ofFinite κ; classical
    refine LinearMap.ext fun x ↦ ?_
    simp only [Function.Embedding.coeFn_mk, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Module.Dual.eval_apply, smul_eq_mul]
    rcases eq_or_ne c d with rfl | hcd
    · rw [pi_reflectionPerm_same, internalProjection_apply]
      have h := congrArg (fun y ↦ (P c).toLinearMap (internalProjection hEi hEt c x) y)
        ((P c).reflectionPerm_coroot i j)
      simpa [coroot', map_sub, map_smul, smul_eq_mul, mul_comm] using h
    · rw [pi_reflectionPerm_ne P hcd, internalProjection_apply_of_ne hEi hEt hcd]; simp

section Evaluation

variable [Finite κ]

@[simp]
theorem internalDirectSum_toLinearMap :
    (internalDirectSum hEi hEt P).toLinearMap = Module.Dual.eval R M :=
  (rfl)

@[simp]
theorem internalDirectSum_root (c : κ) (i : ι c) :
    (internalDirectSum hEi hEt P).root ⟨c, i⟩ = ((P c).root i : M) :=
  (rfl)

@[simp]
theorem coe_internalDirectSum_root :
    ⇑(internalDirectSum hEi hEt P).root = fun s : Σ c, ι c ↦ ((P s.1).root s.2 : M) :=
  funext fun ⟨c, i⟩ ↦ internalDirectSum_root hEi hEt P c i

@[simp]
theorem internalDirectSum_coroot (c : κ) (i : ι c) :
    (internalDirectSum hEi hEt P).coroot ⟨c, i⟩ =
      ((P c).coroot' i).comp (internalProjection hEi hEt c) :=
  (rfl)

@[simp]
theorem coe_internalDirectSum_coroot :
    ⇑(internalDirectSum hEi hEt P).coroot =
      fun s : Σ c, ι c ↦ ((P s.1).coroot' s.2).comp (internalProjection hEi hEt s.1) :=
  funext fun ⟨c, i⟩ ↦ internalDirectSum_coroot hEi hEt P c i

theorem internalDirectSum_coroot'_apply (c : κ) (i : ι c) (x : M) :
    (internalDirectSum hEi hEt P).coroot' ⟨c, i⟩ x =
      (P c).coroot' i (internalProjection hEi hEt c x) := by
  simp [coroot', internalDirectSum_toLinearMap, internalDirectSum_coroot]

/-- Restricting a coroot of `internalDirectSum` from summand `c` to `E c` recovers `(P c).coroot i`
via the summand perfect pairing. -/
theorem toPerfPair_symm_internalDirectSum_coroot_comp_same (c : κ) (i : ι c) :
    (P c).flip.toPerfPair.symm
        (((internalDirectSum hEi hEt P).coroot ⟨c, i⟩).comp (E c).subtype) =
      (P c).coroot i := by
  rw [internalDirectSum_coroot, comp_internalProjection_comp_subtype, LinearEquiv.symm_apply_eq]
  ext x
  simp [coroot', flip_toLinearMap]

@[simp]
theorem internalDirectSum_pairing_same (c : κ) (i j : ι c) :
    (internalDirectSum hEi hEt P).pairing ⟨c, i⟩ ⟨c, j⟩ = (P c).pairing i j := by
  rw [← root_coroot'_eq_pairing, internalDirectSum_coroot'_apply, internalDirectSum_root,
    internalProjection_apply, root_coroot'_eq_pairing]

@[simp]
theorem internalDirectSum_pairing_ne {c d : κ} (hcd : c ≠ d) (i : ι c) (j : ι d) :
    (internalDirectSum hEi hEt P).pairing ⟨c, i⟩ ⟨d, j⟩ = 0 := by
  rw [← root_coroot'_eq_pairing, internalDirectSum_coroot'_apply, internalDirectSum_root,
    internalProjection_apply_of_ne hEi hEt hcd, map_zero]

@[simp]
theorem internalDirectSum_reflectionPerm_same (c : κ) (i j : ι c) :
    (internalDirectSum hEi hEt P).reflectionPerm ⟨c, i⟩ ⟨c, j⟩ = ⟨c, (P c).reflectionPerm i j⟩ := by
  let _ := Fintype.ofFinite κ; classical
  exact pi_reflectionPerm_same P c i j

@[simp]
theorem internalDirectSum_reflectionPerm_ne {c d : κ} (hcd : c ≠ d) (i : ι c) (j : ι d) :
    (internalDirectSum hEi hEt P).reflectionPerm ⟨c, i⟩ ⟨d, j⟩ = ⟨d, j⟩ := by
  let _ := Fintype.ofFinite κ; classical
  exact pi_reflectionPerm_ne P hcd i j

@[simp]
theorem internalDirectSum_reflection_apply_coe (c : κ) (i : ι c) (x : E c) :
    (internalDirectSum hEi hEt P).reflection ⟨c, i⟩ x = ((P c).reflection i x : M) := by
  simp [reflection_apply]

@[simp]
theorem internalDirectSum_reflection_apply_coe_of_ne {c d : κ} (hdc : d ≠ c) (i : ι c) (x : E d) :
    (internalDirectSum hEi hEt P).reflection ⟨c, i⟩ x = x := by
  simp [reflection_apply, internalProjection_apply_of_ne hEi hEt hdc]

@[simp]
theorem internalProjection_internalDirectSum_reflection_same (c : κ) (i : ι c) (x : M) :
    internalProjection hEi hEt c ((internalDirectSum hEi hEt P).reflection ⟨c, i⟩ x) =
      (P c).reflection i (internalProjection hEi hEt c x) := by
  simp [reflection_apply]

@[simp]
theorem internalProjection_internalDirectSum_reflection_ne {c d : κ} (hdc : d ≠ c) (i : ι c)
    (x : M) :
    internalProjection hEi hEt d ((internalDirectSum hEi hEt P).reflection ⟨c, i⟩ x) =
      internalProjection hEi hEt d x := by
  simp [reflection_apply, internalProjection_apply_of_ne hEi hEt hdc.symm]

@[simp]
theorem internalDirectSum_coreflection_comp_subtype_same (c : κ) (i : ι c)
    (f : Module.Dual R M) :
    ((internalDirectSum hEi hEt P).coreflection ⟨c, i⟩ f).comp (E c).subtype =
      (P c).flip.toPerfPair
        ((P c).coreflection i ((P c).flip.toPerfPair.symm (f.comp (E c).subtype))) := by
  ext x
  simp [coreflection_apply, root', coroot']

@[simp]
theorem internalDirectSum_coreflection_comp_subtype_ne {c d : κ} (hdc : d ≠ c) (i : ι c)
    (f : Module.Dual R M) :
    ((internalDirectSum hEi hEt P).coreflection ⟨c, i⟩ f).comp (E d).subtype =
      f.comp (E d).subtype := by
  ext x
  simp [coreflection_apply, internalProjection_apply_of_ne hEi hEt hdc]

/-- **The roots of a finite internal direct sum are the union of the summands' roots inside `M`.**
In particular, no sum of roots from distinct summands is a root. -/
theorem range_internalDirectSum_root :
    range (internalDirectSum hEi hEt P).root = ⋃ c, Subtype.val '' range (P c).root := by
  rw [coe_internalDirectSum_root, Set.range_sigma_eq_iUnion_range]
  exact iUnion_congr fun c ↦ Set.range_comp' Subtype.val (P c).root

/-- An element `(x : M)` from summand `E c` is a root of `internalDirectSum` iff `x` is a root
of `P c`. -/
theorem coe_mem_range_internalDirectSum_root_iff (c : κ) (x : E c) :
    (x : M) ∈ range (internalDirectSum hEi hEt P).root ↔ x ∈ range (P c).root := by
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨⟨c, i⟩, congrArg Subtype.val hi⟩⟩
  rintro ⟨⟨d, i⟩, h⟩
  rcases eq_or_ne d c with rfl | hdc
  · exact ⟨i, Subtype.ext (by simpa [internalDirectSum_root] using h)⟩
  · exact (coe_root_ne_coe hEi hEt P hdc i x h).elim

/-- **The coroots of a finite internal direct sum are the union of the summands' coroot
functionals extended by `TauCeti.internalProjection`.** -/
theorem range_internalDirectSum_coroot :
    range (internalDirectSum hEi hEt P).coroot =
      ⋃ c, (fun g : Module.Dual R (E c) ↦ g.comp (internalProjection hEi hEt c)) ''
        range (P c).coroot' := by
  rw [coe_internalDirectSum_coroot, Set.range_sigma_eq_iUnion_range]
  exact iUnion_congr fun c ↦
    Set.range_comp' (fun g : Module.Dual R (E c) ↦ g.comp (internalProjection hEi hEt c))
      (P c).coroot'

/-- A functional `g` on `E c` extended by `TauCeti.internalProjection` is a coroot of
`internalDirectSum` iff `g` is a coroot functional of `P c`. -/
theorem comp_internalProjection_mem_range_internalDirectSum_coroot_iff
    (c : κ) (g : Module.Dual R (E c)) :
    g.comp (internalProjection hEi hEt c) ∈ range (internalDirectSum hEi hEt P).coroot ↔
      g ∈ range (P c).coroot' := by
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨⟨c, i⟩, hi ▸ internalDirectSum_coroot hEi hEt P c i⟩⟩
  rintro ⟨⟨d, i⟩, h⟩
  rcases eq_or_ne d c with rfl | hdc
  · refine ⟨i, LinearMap.ext fun y ↦ ?_⟩
    simpa [internalDirectSum_coroot] using LinearMap.congr_fun h (y : M)
  · exact (coroot'_comp_internalProjection_ne hEi hEt P hdc i g h).elim

end Evaluation

/-! ### Equivalence with the external direct sum -/

section EquivPi

variable [Fintype κ]

private theorem pi_mapDual_eq_internalDirectSum [DecidableEq κ] :
    (pi P).mapDual (_root_.Equiv.refl (Σ c, ι c)) (internalDirectSumEquiv hEi hEt) =
      internalDirectSum hEi hEt P := by
  refine ext_of_coroot (by simp) ?_ ?_
  · ext ⟨c, i⟩
    simp [internalDirectSumEquiv_single]
  · ext ⟨c, i⟩ x
    rw [mapDual_coroot_apply, _root_.Equiv.refl_symm, _root_.Equiv.refl_apply,
      pi_coroot'_apply, internalDirectSumEquiv_symm_apply, internalDirectSum_coroot,
      LinearMap.comp_apply]

/-- **Canonical equivalence between the external direct sum `RootPairing.pi P` and the internal
direct sum `RootPairing.internalDirectSum hEi hEt P`.**

* `indexEquiv` is the identity on `Σ c, ι c` (`RootPairing.piEquivInternalDirectSum_indexEquiv`,
  `RootPairing.piEquivInternalDirectSum_indexEquiv_symm`).
* `weightMap` is `TauCeti.internalDirectSumEquiv`
  (`RootPairing.piEquivInternalDirectSum_weightEquiv`,
  `RootPairing.piEquivInternalDirectSum_weightMap_single`), and its inverse `weightEquiv.symm`
  reads off each summand coordinate via `TauCeti.internalProjection`
  (`RootPairing.piEquivInternalDirectSum_weightEquiv_symm_apply`).
* `coweightMap` acts contravariantly, restricting an ambient functional `f : Module.Dual R M` to
  each `E c` and passing through the inverse summand pairing `(P c).flip.toPerfPair.symm`
  (`RootPairing.piEquivInternalDirectSum_coweightMap_apply`,
  `RootPairing.piEquivInternalDirectSum_coweightMap_comp_internalProjection`), while its inverse
  `coweightEquiv.symm` sums the summand pairings against `TauCeti.internalProjection`
  (`RootPairing.piEquivInternalDirectSum_coweightEquiv_symm_apply`,
  `RootPairing.piEquivInternalDirectSum_coweightEquiv_symm_single`). -/
noncomputable def piEquivInternalDirectSum [DecidableEq κ] :
    (pi P).Equiv (internalDirectSum hEi hEt P) :=
  ((pi P).equivMapDual (_root_.Equiv.refl (Σ c, ι c)) (internalDirectSumEquiv hEi hEt)).cast
    (pi_mapDual_eq_internalDirectSum hEi hEt P)

@[simp]
theorem piEquivInternalDirectSum_indexEquiv [DecidableEq κ] (s : Σ c, ι c) :
    (piEquivInternalDirectSum hEi hEt P).indexEquiv s = s := by
  rw [piEquivInternalDirectSum, Equiv.cast_indexEquiv, equivMapDual_indexEquiv,
    _root_.Equiv.refl_apply]

@[simp]
theorem piEquivInternalDirectSum_indexEquiv_symm [DecidableEq κ] (s : Σ c, ι c) :
    (piEquivInternalDirectSum hEi hEt P).indexEquiv.symm s = s := by
  rw [piEquivInternalDirectSum, Equiv.cast_indexEquiv, equivMapDual_indexEquiv,
    _root_.Equiv.refl_symm, _root_.Equiv.refl_apply]

/-- The weight-space linear equivalence of `RootPairing.piEquivInternalDirectSum` is
`TauCeti.internalDirectSumEquiv`.

Not a `simp` lemma: `RootPairing.piEquivInternalDirectSum_weightMap_single` and
`RootPairing.piEquivInternalDirectSum_weightEquiv_symm_apply` are the `@[simp]` normal forms. -/
theorem piEquivInternalDirectSum_weightEquiv [DecidableEq κ] :
    (piEquivInternalDirectSum hEi hEt P).weightEquiv = internalDirectSumEquiv hEi hEt := by
  refine LinearEquiv.ext fun x ↦ ?_
  rw [Equiv.weightEquiv_apply, piEquivInternalDirectSum, Equiv.cast_weightMap,
    ← Equiv.weightEquiv_apply, equivMapDual_weightEquiv]

/-- Applying the weight map of `RootPairing.piEquivInternalDirectSum` to a single-coordinate tuple
returns the coerced vector in `M`. -/
@[simp]
theorem piEquivInternalDirectSum_weightMap_single [DecidableEq κ] (c : κ) (x : E c) :
    (piEquivInternalDirectSum hEi hEt P).weightMap (Pi.single c x) = (x : M) := by
  rw [← Equiv.weightEquiv_apply, piEquivInternalDirectSum_weightEquiv,
    internalDirectSumEquiv_single]

@[simp]
theorem piEquivInternalDirectSum_weightEquiv_symm_apply [DecidableEq κ]
    (x : M) (c : κ) :
    (piEquivInternalDirectSum hEi hEt P).weightEquiv.symm x c = internalProjection hEi hEt c x := by
  rw [piEquivInternalDirectSum_weightEquiv, internalDirectSumEquiv_symm_apply]

@[simp]
theorem piEquivInternalDirectSum_coweightMap_apply [DecidableEq κ]
    (f : Module.Dual R M) (c : κ) :
    (piEquivInternalDirectSum hEi hEt P).coweightMap f c =
      (P c).flip.toPerfPair.symm (f.comp (E c).subtype) := by
  let e := piEquivInternalDirectSum hEi hEt P
  refine (P c).flip.toPerfPair.injective ?_
  rw [LinearEquiv.apply_symm_apply]
  ext x
  have h := e.toLinearMap_weightEquiv (Pi.single c x) f
  simpa [e, pi_toLinearMap, LinearMap.piPairing_single_left, flip_toLinearMap] using h.symm

/-- Restricting a dual functional extended from summand `c` along `TauCeti.internalProjection` via
`(piEquivInternalDirectSum hEi hEt P).coweightMap` recovers the single-coordinate tuple at `c`. -/
@[simp]
theorem piEquivInternalDirectSum_coweightMap_comp_internalProjection [DecidableEq κ]
    (c : κ) (g : Module.Dual R (E c)) :
    (piEquivInternalDirectSum hEi hEt P).coweightMap (g.comp (internalProjection hEi hEt c)) =
      Pi.single c ((P c).flip.toPerfPair.symm g) := by
  ext d
  rcases eq_or_ne d c with rfl | hdc
  · simp
  · simp [hdc, comp_internalProjection_comp_subtype_of_ne hEi hEt hdc]

/-- Assembling a tuple of summand coweights under
`(piEquivInternalDirectSum hEi hEt P).coweightEquiv.symm` evaluates on `x : M` as the sum of the
summand pairings against `internalProjection hEi hEt c x`. -/
@[simp]
theorem piEquivInternalDirectSum_coweightEquiv_symm_apply [DecidableEq κ]
    (y : ∀ c, N c) (x : M) :
    (piEquivInternalDirectSum hEi hEt P).coweightEquiv.symm y x =
      ∑ c, (P c).toLinearMap (internalProjection hEi hEt c x) (y c) := by
  let e := piEquivInternalDirectSum hEi hEt P
  have h := e.toLinearMap_weightEquiv (e.weightEquiv.symm x) (e.coweightEquiv.symm y)
  simpa [e, pi_toLinearMap, LinearMap.piPairing_apply_apply] using h

/-- Assembling a single-coordinate coweight `Pi.single c y` under
`(piEquivInternalDirectSum hEi hEt P).coweightEquiv.symm` yields `(P c).flip.toPerfPair y`
composed with `TauCeti.internalProjection`. -/
@[simp]
theorem piEquivInternalDirectSum_coweightEquiv_symm_single [DecidableEq κ]
    (c : κ) (y : N c) :
    (piEquivInternalDirectSum hEi hEt P).coweightEquiv.symm (Pi.single c y) =
      ((P c).flip.toPerfPair y).comp (internalProjection hEi hEt c) := by
  ext x
  rw [piEquivInternalDirectSum_coweightEquiv_symm_apply,
    Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · simp [flip_toLinearMap]
  · intro d _ hdc
    simp [hdc]

end EquivPi

/-! ### Structural properties -/

section Properties

variable [Finite κ]

/-- Membership in the `S`-span of roots of `internalDirectSum` (in particular, the integral root
lattice `rootSpan ℤ`) decomposes along `TauCeti.internalProjection`. -/
theorem mem_rootSpan_internalDirectSum_iff (S : Type*) [CommRing S] [Algebra S R]
    [Module S M] [IsScalarTower S R M] (x : M) :
    x ∈ (internalDirectSum hEi hEt P).rootSpan S ↔
      ∀ c, internalProjection hEi hEt c x ∈ (P c).rootSpan S := by
  let _ := Fintype.ofFinite κ
  let _ := Classical.decEq κ
  let e := piEquivInternalDirectSum hEi hEt P
  rw [← e.weightMap_weightEquiv_symm x, e.weightMap_mem_rootSpan_iff, RootPairing.rootSpan,
    mem_rootSpan_pi_iff]
  simp [e, RootPairing.rootSpan]

/-- Membership in the `S`-span of coroots of `internalDirectSum` (in particular, the integral coroot
lattice `corootSpan ℤ`) decomposes by restricting dual functionals to each summand via
`(P c).flip.toPerfPair.symm`. -/
theorem mem_corootSpan_internalDirectSum_iff (S : Type*) [CommRing S] [Algebra S R]
    [∀ c, Module S (N c)] [∀ c, IsScalarTower S R (N c)] (f : Module.Dual R M) :
    f ∈ (internalDirectSum hEi hEt P).corootSpan S ↔
      ∀ c, (P c).flip.toPerfPair.symm (f.comp (E c).subtype) ∈ (P c).corootSpan S := by
  let _ := Fintype.ofFinite κ
  let _ := Classical.decEq κ
  let e := piEquivInternalDirectSum hEi hEt P
  rw [← e.coweightMap_mem_corootSpan_iff, RootPairing.corootSpan, mem_corootSpan_pi_iff]
  simp [e, RootPairing.corootSpan]

/-- **A finite internal direct sum of root systems is a root system.** -/
instance isRootSystem_internalDirectSum [∀ c, (P c).IsRootSystem] :
    (internalDirectSum hEi hEt P).IsRootSystem :=
  let _ := Fintype.ofFinite κ; let _ := Classical.decEq κ
  (piEquivInternalDirectSum hEi hEt P).isRootSystem

/-- **A finite internal direct sum is a root system iff every summand is a root system.** -/
theorem isRootSystem_internalDirectSum_iff :
    (internalDirectSum hEi hEt P).IsRootSystem ↔ ∀ c, (P c).IsRootSystem :=
  ⟨fun _ ↦ let _ := Fintype.ofFinite κ; let _ := Classical.decEq κ
    let _ := (piEquivInternalDirectSum hEi hEt P).symm.isRootSystem
    (isRootSystem_pi_iff P).mp ‹_›,
   fun _ ↦ isRootSystem_internalDirectSum hEi hEt P⟩

/-- **A finite internal direct sum of `S`-valued root pairings is `S`-valued.** In particular, an
internal direct sum of crystallographic root pairings is crystallographic. -/
instance isValuedIn_internalDirectSum (S : Type*) [CommRing S] [Algebra S R]
    [∀ c, (P c).IsValuedIn S] : (internalDirectSum hEi hEt P).IsValuedIn S :=
  let _ := Fintype.ofFinite κ; let _ := Classical.decEq κ
  (piEquivInternalDirectSum hEi hEt P).toHom.isValuedIn S

/-- **A finite internal direct sum is `S`-valued iff every summand is `S`-valued.** -/
theorem isValuedIn_internalDirectSum_iff (S : Type*) [CommRing S] [Algebra S R] :
    (internalDirectSum hEi hEt P).IsValuedIn S ↔ ∀ c, (P c).IsValuedIn S :=
  ⟨fun _ ↦ let _ := Fintype.ofFinite κ; let _ := Classical.decEq κ
    let _ := (piEquivInternalDirectSum hEi hEt P).symm.toHom.isValuedIn S
    (isValuedIn_pi_iff P S).mp ‹_›,
   fun _ ↦ isValuedIn_internalDirectSum hEi hEt P S⟩

@[simp]
theorem internalDirectSum_pairingIn_same (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    [∀ c, (P c).IsValuedIn S] (c : κ) (i j : ι c) :
    (internalDirectSum hEi hEt P).pairingIn S ⟨c, i⟩ ⟨c, j⟩ = (P c).pairingIn S i j :=
  FaithfulSMul.algebraMap_injective S R <| by simp

@[simp]
theorem internalDirectSum_pairingIn_ne (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    [∀ c, (P c).IsValuedIn S] {c d : κ} (hcd : c ≠ d) (i : ι c) (j : ι d) :
    (internalDirectSum hEi hEt P).pairingIn S ⟨c, i⟩ ⟨d, j⟩ = 0 :=
  FaithfulSMul.algebraMap_injective S R <| by simp [internalDirectSum_pairing_ne hEi hEt P hcd]

/-- **A finite internal direct sum of reduced root pairings is reduced**, provided `2` is regular
in `R`. -/
theorem isReduced_internalDirectSum_of_isRegular (h2 : IsRegular (2 : R)) [∀ c, (P c).IsReduced] :
    (internalDirectSum hEi hEt P).IsReduced :=
  let _ := Fintype.ofFinite κ; let _ := Classical.decEq κ
  let _ := isReduced_pi_of_isRegular P h2
  (piEquivInternalDirectSum hEi hEt P).isReduced

/-- Every summand of a reduced finite internal direct sum is reduced. -/
theorem isReduced_of_internalDirectSum [(internalDirectSum hEi hEt P).IsReduced] (c : κ) :
    (P c).IsReduced :=
  let _ := Fintype.ofFinite κ; let _ := Classical.decEq κ
  let _ := (piEquivInternalDirectSum hEi hEt P).symm.isReduced
  isReduced_of_pi P c

/-- **Under regularity of `2`, a finite internal direct sum is reduced iff every summand is
reduced.** -/
theorem isReduced_internalDirectSum_iff_of_isRegular (h2 : IsRegular (2 : R)) :
    (internalDirectSum hEi hEt P).IsReduced ↔ ∀ c, (P c).IsReduced :=
  ⟨fun _ c ↦ isReduced_of_internalDirectSum hEi hEt P c,
   fun _ ↦ isReduced_internalDirectSum_of_isRegular hEi hEt P h2⟩

/-- A finite internal direct sum of reduced root pairings over a ring with no zero divisors (and
`2 ≠ 0`) is reduced. -/
instance isReduced_internalDirectSum [NoZeroDivisors R] [∀ c, (P c).IsReduced] :
    (internalDirectSum hEi hEt P).IsReduced :=
  isReduced_internalDirectSum_of_isRegular hEi hEt P (IsRegular.of_ne_zero' two_ne_zero)

/-- **Over a ring with no zero divisors (and `2 ≠ 0`), a finite internal direct sum is reduced iff
every summand is reduced.** -/
theorem isReduced_internalDirectSum_iff [NoZeroDivisors R] :
    (internalDirectSum hEi hEt P).IsReduced ↔ ∀ c, (P c).IsReduced :=
  isReduced_internalDirectSum_iff_of_isRegular hEi hEt P (IsRegular.of_ne_zero' two_ne_zero)

end Properties

end Internal

/-! ### Functoriality -/

section Functoriality

variable {κ κ' R M M' : Type*} [Finite κ] [Finite κ'] [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {E : κ → Submodule R M} {E' : κ' → Submodule R M'}
  {ι N : κ → Type*} [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  {ι' N' : κ' → Type*} [∀ c', AddCommGroup (N' c')] [∀ c', Module R (N' c')]
  {P : ∀ c, RootPairing (ι c) R (E c) (N c)}
  {Q : ∀ c', RootPairing (ι' c') R (E' c') (N' c')}

/-- **Functoriality of finite internal direct sums of root pairings**, obtained by conjugating
`RootPairing.Equiv.piCongr` with `RootPairing.piEquivInternalDirectSum`.

On root indices it reindexes via `⟨c, i⟩ ↦ ⟨eκ c, (e c).indexEquiv i⟩`. On weights it acts
coordinatewise across the summands, mapping `E c` into `E' (eκ c)` via `(e c).weightMap` (and
intertwining `TauCeti.internalProjection`). On coweights it acts contravariantly on ambient
functionals `Module.Dual R M' →ₗ[R] Module.Dual R M`: identifying the restriction of the resulting
functional to `E c` with a coweight of `P c` via `(P c).toLinearMap.flip.toPerfPair.symm` gives
`(e c).coweightMap` applied to the restriction of the input functional to `E' (eκ c)` identified
with a coweight of `Q (eκ c)` via `(Q (eκ c)).toLinearMap.flip.toPerfPair.symm`
(`RootPairing.Equiv.toPerfPair_symm_internalDirectSumCongr_coweightMap`). -/
noncomputable def Equiv.internalDirectSumCongr
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E') (hEt' : ⨆ c', E' c' = ⊤)
    (eκ : κ ≃ κ') (e : ∀ c, (P c).Equiv (Q (eκ c))) :
    (internalDirectSum hEi hEt P).Equiv (internalDirectSum hEi' hEt' Q) :=
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite κ'
  let _ := Classical.decEq κ; let _ := Classical.decEq κ'
  Equiv.comp (piEquivInternalDirectSum hEi' hEt' Q)
    (Equiv.comp (Equiv.piCongr eκ e) ((piEquivInternalDirectSum hEi hEt P).symm))

@[simp]
theorem Equiv.internalDirectSumCongr_indexEquiv
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E') (hEt' : ⨆ c', E' c' = ⊤)
    (eκ : κ ≃ κ') (e : ∀ c, (P c).Equiv (Q (eκ c))) (c : κ) (i : ι c) :
    (Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e).indexEquiv ⟨c, i⟩ =
      ⟨eκ c, (e c).indexEquiv i⟩ := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite κ'; classical
  simp [Equiv.internalDirectSumCongr, Equiv.toHom_comp]

@[simp]
theorem Equiv.internalDirectSumCongr_weightMap_coe
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E') (hEt' : ⨆ c', E' c' = ⊤)
    (eκ : κ ≃ κ') (e : ∀ c, (P c).Equiv (Q (eκ c))) (c : κ) (x : E c) :
    (Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e).weightMap (x : M) =
      ((e c).weightMap x : M') := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite κ'; classical
  have hsingle : (piEquivInternalDirectSum hEi hEt P).weightEquiv.symm (x : M) =
      Pi.single c x := by
    rw [LinearEquiv.symm_apply_eq, Equiv.weightEquiv_apply,
      piEquivInternalDirectSum_weightMap_single]
  simp [Equiv.internalDirectSumCongr, Equiv.toHom_comp, hsingle]

@[simp]
theorem Equiv.internalProjection_internalDirectSumCongr_weightMap
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E') (hEt' : ⨆ c', E' c' = ⊤)
    (eκ : κ ≃ κ') (e : ∀ c, (P c).Equiv (Q (eκ c))) (c : κ) (x : M) :
    internalProjection hEi' hEt' (eκ c)
        ((Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e).weightMap x) =
      (e c).weightMap (internalProjection hEi hEt c x) := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite κ'; classical
  have he : ((Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e).weightEquiv x) =
      (piEquivInternalDirectSum hEi' hEt' Q).weightEquiv
        ((Equiv.piCongr eκ e).weightEquiv
          ((piEquivInternalDirectSum hEi hEt P).weightEquiv.symm x)) := by
    simp only [Equiv.internalDirectSumCongr, Equiv.weightEquiv_apply, Equiv.toHom_comp,
      Hom.comp_weightMap_apply, Equiv.inv_weightMap, LinearEquiv.coe_coe]
  have hproj := congrFun
    (congrArg (piEquivInternalDirectSum hEi' hEt' Q).weightEquiv.symm he) (eκ c)
  rw [LinearEquiv.symm_apply_apply] at hproj
  simpa using hproj

/-- Coordinate formula for the coweight map of `Equiv.internalDirectSumCongr` restricted to each
summand submodule `E c` via the summand perfect pairing. -/
@[simp]
theorem Equiv.toPerfPair_symm_internalDirectSumCongr_coweightMap
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E') (hEt' : ⨆ c', E' c' = ⊤)
    (eκ : κ ≃ κ') (e : ∀ c, (P c).Equiv (Q (eκ c)))
    (g : Module.Dual R M') (c : κ) :
    (P c).toLinearMap.flip.toPerfPair.symm
        (((Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e).coweightMap g).comp (E c).subtype) =
      (e c).coweightMap
        ((Q (eκ c)).toLinearMap.flip.toPerfPair.symm (g.comp (E' (eκ c)).subtype)) := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite κ'; classical
  simp only [← RootPairing.flip_toLinearMap]
  rw [← piEquivInternalDirectSum_coweightMap_apply hEi hEt P]
  simp only [Equiv.internalDirectSumCongr, Equiv.toHom_comp, Hom.comp_coweightMap_apply,
    Equiv.inv_coweightMap, LinearEquiv.coe_coe, ← Equiv.coweightEquiv_apply,
    LinearEquiv.apply_symm_apply]
  simp only [Equiv.coweightEquiv_apply, Equiv.piCongr_coweightMap_apply,
    piEquivInternalDirectSum_coweightMap_apply]

/-- Transporting a dual functional extended from summand `eκ c` along `TauCeti.internalProjection`
via `Equiv.internalDirectSumCongr` precomposes with the summand weight map `(e c).weightMap` and
extends along `TauCeti.internalProjection` at `c`. -/
@[simp]
theorem Equiv.internalDirectSumCongr_coweightMap_comp_internalProjection
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E') (hEt' : ⨆ c', E' c' = ⊤)
    (eκ : κ ≃ κ') (e : ∀ c, (P c).Equiv (Q (eκ c)))
    (c : κ) (g : Module.Dual R (E' (eκ c))) :
    (Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e).coweightMap
        (g.comp (internalProjection hEi' hEt' (eκ c))) =
      (g.comp (e c).weightMap).comp (internalProjection hEi hEt c) := by
  ext x
  have h := (Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e).toLinearMap_weightEquiv x
    (g.comp (internalProjection hEi' hEt' (eκ c)))
  simpa [Equiv.weightEquiv_apply] using h.symm

/-- Assembling the identity equivalences along `Equiv.refl κ` gives the identity equivalence of
`RootPairing.internalDirectSum hEi hEt P`. -/
@[simp]
theorem Equiv.internalDirectSumCongr_id
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤) :
    Equiv.internalDirectSumCongr hEi hEt hEi hEt
        (_root_.Equiv.refl κ) (fun c ↦ Equiv.id (P c)) =
      Equiv.id (internalDirectSum hEi hEt P) := by
  let _ := Fintype.ofFinite κ; classical
  simp [Equiv.internalDirectSumCongr]

/-- Composing two `Equiv.internalDirectSumCongr` equivalences gives
`Equiv.internalDirectSumCongr` on the composite reindexing and reindexed composite summand
equivalences. -/
@[simp]
theorem Equiv.internalDirectSumCongr_comp
    {κ'' M'' : Type*} [Finite κ''] [AddCommGroup M''] [Module R M'']
    {E'' : κ'' → Submodule R M''}
    {ι'' N'' : κ'' → Type*} [∀ c, AddCommGroup (N'' c)] [∀ c, Module R (N'' c)]
    {S : ∀ c, RootPairing (ι'' c) R (E'' c) (N'' c)}
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E') (hEt' : ⨆ c', E' c' = ⊤)
    (hEi'' : iSupIndep E'') (hEt'' : ⨆ c'', E'' c'' = ⊤)
    (eκ : κ ≃ κ') (eκ' : κ' ≃ κ'')
    (e : ∀ c, (P c).Equiv (Q (eκ c)))
    (e' : ∀ c', (Q c').Equiv (S (eκ' c'))) :
    Equiv.comp (Equiv.internalDirectSumCongr hEi' hEt' hEi'' hEt'' eκ' e')
        (Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e) =
      Equiv.internalDirectSumCongr hEi hEt hEi'' hEt'' (eκ.trans eκ')
        fun c ↦ Equiv.comp (e' (eκ c)) (e c) := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite κ'; let _ := Fintype.ofFinite κ''
  classical
  simp only [Equiv.internalDirectSumCongr, Equiv.comp_assoc]
  congr 1
  rw [← Equiv.comp_assoc (piEquivInternalDirectSum hEi' hEt' Q).symm
      (piEquivInternalDirectSum hEi' hEt' Q),
    Equiv.symm_comp_self, Equiv.comp_id, ← Equiv.comp_assoc, Equiv.piCongr_comp]

end Functoriality

end RootPairing
