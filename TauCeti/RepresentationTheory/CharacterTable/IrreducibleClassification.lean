/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.SimpleRing.Pi

/-!
# The Wedderburn blocks of `k[G]` classify its irreducible representations

For a finite monoid `G`, the nonzero blocks of a presentation `e : k[G] ≃ₐ[k] Π i, Matₙᵢ(k)`
over a field `k` carry pairwise inequivalent irreducible representations
(`TauCeti/RepresentationTheory/CharacterTable/BlockRepresentation.lean`). They exhaust the
irreducibles: they inject into the simple module classes, and the block count gives precisely
the number of those classes. No conjugacy-class count or algebraic closure is needed.

Even for an infinite monoid, two presentations by positive-size blocks match up: the algebra
isomorphism matches the factors, and on the corresponding endomorphism algebras it is conjugation
by an intertwining linear equivalence. For finite groups over algebraically closed fields of
nonmodular characteristic we also give the lookup in the chosen models from the character table.

## Main results

* `AlgEquiv.exists_nonempty_equiv_blockRepresentation`: **every irreducible representation of a
  finite monoid is equivalent to a block representation** of a given presentation.
* `AlgEquiv.exists_degree_eq_finrank`: the dimension of an irreducible representation is the degree
  of the block it matches, and `AlgEquiv.exists_isIrreducible_finrank_eq` is the converse, that
  each positive degree is realized.
* `AlgEquiv.exists_equiv_blockRepresentation`: **two Wedderburn presentations of `k[G]` differ by a
  permutation of the blocks**, matching degrees and block representations.
* `AlgEquiv.natCard_degree_fiber_eq`: each degree has the same fibre cardinality in the two
  presentations.
* `AlgEquiv.nonempty_equiv_index_simpleSubmoduleClasses`: the block index is in bijection with the
  isomorphism classes of simple `k[G]`-modules.
* `Representation.existsUnique_nonempty_equiv_irreducibleRepresentation`: every irreducible
  representation, with carrier in any universe, is equivalent to exactly one of the chosen
  irreducible models `Zᵢ = TauCeti.irreducibleRepresentation k i`.
* `TauCeti.existsUnique_nonempty_linearEquiv_irreducibleRepresentation`: the same lookup for simple
  `k[G]`-modules. This is the lookup assigning its class to a simple summand of a representation.

## Implementation notes

For the count and the matching of blocks, `[∀ i, NeZero (d i)]` rules out padding a presentation
with trivial rings. For exhaustion we simply discard such factors. The remaining index is finite
when `G` is finite, since the center is finite-dimensional and splits as one copy of `k` for
each remaining block.

Only the *representation*-level dictionary is new here. The module-level one, that the blocks of a
presentation of any semisimple ring are in bijection with the isomorphism classes of its simple
modules, is `RingEquiv.nonempty_equiv_simpleSubmoduleClasses_of_pi`; its group-algebra case
is recorded below as a corollary, since the two dictionaries are what
`TauCeti/RepresentationTheory/CharacterTable/Wedderburn.lean` names as the statements needed before
its block count may be called the count of irreducible representations.

## References

See J.-P. Serre, *Linear Representations of Finite Groups*, Section 6.4, or C. W. Curtis and
I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*, Section 26.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

universe u v w w'

section Complete

variable {k : Type u} {G : Type v} [Field k] [Monoid G] {ι : Type w} {d : ι → ℕ}
  (e : k[G] ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)

include e in
/-- **The positive-size blocks of a finite monoid algebra index its simple module classes.**
The center of the algebra is finite-dimensional, so the block index is finite and the product
is semisimple. -/
theorem _root_.AlgEquiv.nonempty_equiv_index_simpleSubmoduleClasses [Finite G]
    [∀ i, NeZero (d i)] : Nonempty (ι ≃ SimpleSubmoduleClasses k[G] k[G]) := by
  classical
  have := e.centerMonoidAlgebraAlgEquivPi.toLinearEquiv.finiteDimensional
  have : Finite ι := (Pi.linearIndependent_single_one ι k).finite
  have : IsSemisimpleRing k[G] := e.symm.toRingEquiv.isSemisimpleRing
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, NeZero.pos (d i)⟩⟩
  exact e.toRingEquiv.nonempty_equiv_simpleSubmoduleClasses_of_pi

/-- **The Wedderburn blocks exhaust the irreducible representations of a finite monoid.**
Zero-size factors need not be excluded: the positive-size blocks already account for every
simple module class. -/
theorem _root_.AlgEquiv.exists_nonempty_equiv_blockRepresentation [Finite G]
    {W : Type w'} [AddCommGroup W] [Module k W]
    (σ : Representation k G W) [σ.IsIrreducible] :
    ∃ i, Nonempty (σ.Equiv (blockRepresentation e i)) := by
  let J := {i : ι // Nonempty (Fin (d i))}
  let p : (Π i, Matrix (Fin (d i)) (Fin (d i)) k) ≃ₐ[k]
      Π i : J, Matrix (Fin (d i.val)) (Fin (d i.val)) k :=
    { toFun := fun a i => a i.val
      invFun := Matrix.piMatrixNonemptyExtend k (fun i => Fin (d i))
      left_inv := Matrix.piMatrixNonemptyExtend_restrict
      right_inv := fun a => funext fun i =>
        Matrix.piMatrixNonemptyExtend_apply_of_nonempty a i.property
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have (i : J) : NeZero (d i.val) := ⟨(Fin.pos_iff_nonempty.mpr i.property).ne'⟩
  obtain ⟨c⟩ := (e.trans p).nonempty_equiv_index_simpleSubmoduleClasses
  have := IsNoetherianRing.of_finite k k[G]
  have : Finite J := .of_equiv _ c.symm
  have : IsSemisimpleRing k[G] := (e.trans p).symm.toRingEquiv.isSemisimpleRing
  have (i : J) : (blockRepresentation e i.val).IsIrreducible :=
    isIrreducible_blockRepresentation e i.val
  have hinj := Representation.simpleModuleClass_asModule_injective
    (fun i : J => blockRepresentation e i.val)
    (fun _ _ hij => isEmpty_equiv_blockRepresentation e (Subtype.coe_ne_coe.mpr hij))
  obtain ⟨i, hi⟩ := (hinj.bijective_of_nat_card_le (Nat.card_congr c).ge).surjective
    (simpleModuleClass k[G] σ.asModule)
  exact ⟨i.val, Representation.nonempty_equiv_iff.mpr (simpleModuleClass_eq_iff.mp hi.symm)⟩

include e in
/-- **The dimension of an irreducible representation is one of the Wedderburn degrees.** -/
theorem _root_.AlgEquiv.exists_degree_eq_finrank [Finite G] {W : Type w'}
    [AddCommGroup W] [Module k W]
    (σ : Representation k G W) [σ.IsIrreducible] :
    ∃ i, d i = Module.finrank k W := by
  obtain ⟨i, ⟨φ⟩⟩ := e.exists_nonempty_equiv_blockRepresentation σ
  refine ⟨i, ?_⟩
  rw [φ.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]

include e in
/-- **Every positive Wedderburn degree is the dimension of an irreducible representation**,
namely of the representation carried by that block. -/
theorem _root_.AlgEquiv.exists_isIrreducible_finrank_eq (i : ι) [NeZero (d i)] :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module k W) (σ : Representation k G W),
      σ.IsIrreducible ∧ Module.finrank k W = d i :=
  ⟨Fin (d i) → k, inferInstance, inferInstance, blockRepresentation e i,
    isIrreducible_blockRepresentation e i, Module.finrank_fin_fun k⟩

end Complete

section Uniqueness

variable {k : Type u} {G : Type v} [Field k] [Monoid G]
  {ι : Type w} {d : ι → ℕ} [∀ i, NeZero (d i)]
  {ι' : Type w'} {d' : ι' → ℕ} [∀ j, NeZero (d' j)]
  (e : k[G] ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)
  (e' : k[G] ≃ₐ[k] Π j, Matrix (Fin (d' j)) (Fin (d' j)) k)

/-- **Two presentations of `k[G]` by positive-size blocks agree up to relabelling.**
Matching the simple factors identifies both the degrees and the representations the blocks
carry, even for arbitrary products. -/
theorem _root_.AlgEquiv.exists_equiv_blockRepresentation :
    ∃ σ : ι ≃ ι', ∀ i, d i = d' (σ i) ∧
      Nonempty ((blockRepresentation e i).Equiv (blockRepresentation e' (σ i))) := by
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, NeZero.pos (d i)⟩⟩
  have : ∀ j, Nonempty (Fin (d' j)) := fun j => ⟨⟨0, NeZero.pos (d' j)⟩⟩
  obtain ⟨σ, hσ⟩ := (e.symm.trans e').exists_equiv_factors
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨f, hf⟩ := hσ i
  obtain ⟨T, hT⟩ := (LinearMap.toMatrixAlgEquiv'.trans
    (f.trans Matrix.toLinAlgEquiv')).eq_linearEquivConjAlgEquiv
  refine ⟨by simpa only [Module.finrank_fin_fun] using T.finrank_eq,
    ⟨.mk T fun g => LinearMap.ext fun v => ?_⟩⟩
  have hg := hf (e (MonoidAlgebra.of k G g))
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at hg
  have h := AlgEquiv.congr_fun hT (blockRepresentation e i g)
  simpa only [AlgEquiv.trans_apply, blockRepresentation_apply,
    LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv', hg, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    using (LinearMap.congr_fun h (T v)).symm

include e e' in
/-- **The block count does not depend on the presentation.** -/
theorem _root_.AlgEquiv.natCard_index_eq : Nat.card ι = Nat.card ι' := by
  obtain ⟨σ, -⟩ := e.exists_equiv_blockRepresentation e'
  exact Nat.card_congr σ

include e e' in
/-- **The number of blocks of a given degree does not depend on the presentation.** -/
theorem _root_.AlgEquiv.natCard_degree_fiber_eq (n : ℕ) :
    Nat.card {i // d i = n} = Nat.card {j // d' j = n} := by
  obtain ⟨σ, hσ⟩ := e.exists_equiv_blockRepresentation e'
  exact Nat.card_congr (Equiv.subtypeEquiv σ fun i => by rw [(hσ i).1])

end Uniqueness

section Models

variable (k : Type u) (G : Type v) [Field k] [IsAlgClosed k] [Group G] [Invertible (Nat.card G : k)]

variable {k G} in
/-- **Every irreducible representation is one of the chosen irreducible models**, and only one:
for an irreducible `ρ` there is exactly one row `i` of the character table with `ρ ≃ Zᵢ`. The
carrier of `ρ` may lie in any universe, not only in that of `k`. -/
theorem _root_.Representation.existsUnique_nonempty_equiv_irreducibleRepresentation {V : Type w}
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    ∃! i : Fin (Nat.card (ConjClasses G)), Nonempty (ρ.Equiv (irreducibleRepresentation k i)) := by
  obtain ⟨i, ⟨φ⟩⟩ := ClassFunction.exists_nonempty_equiv (irreducibleRepresentation k)
    (pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp) ρ
  exact ⟨i, ⟨φ⟩, fun j ⟨ψ⟩ ↦ (Representation.nonempty_equiv_iff_eq _
    (pairwise_isEmpty_equiv_irreducibleRepresentation k)).mp ⟨ψ.symm.trans φ⟩⟩

/-- **Every simple `k[G]`-module is one of the chosen irreducible models**, and only one: for a
simple `k[G]`-module `N` there is exactly one row `i` of the character table with `N ≅ Zᵢ` as
`k[G]`-modules. The module `N` may lie in any universe, not only in that of `k`. -/
theorem existsUnique_nonempty_linearEquiv_irreducibleRepresentation (N : Type w) [AddCommGroup N]
    [Module k[G] N] [IsSimpleModule k[G] N] :
    ∃! i : Fin (Nat.card (ConjClasses G)),
      Nonempty (N ≃ₗ[k[G]] (irreducibleRepresentation k i).asModule) := by
  -- View `N` as a representation through the scalars restricted along `k → k[G]`.
  let _ : Module k N := Module.compHom N (algebraMap k k[G])
  have : IsScalarTower k k[G] N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : (_root_.Representation.ofModule' (k := k) (G := G) N).IsIrreducible :=
    (Representation.isIrreducible_ofModule'_iff N).mpr inferInstance
  let eN := (Representation.ofModule'AsModuleEquiv (k := k) (G := G) N).symm
  refine (existsUnique_congr fun i ↦ ?_).mp
    (_root_.Representation.existsUnique_nonempty_equiv_irreducibleRepresentation
      (_root_.Representation.ofModule' (k := k) (G := G) N))
  rw [Representation.nonempty_equiv_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨eN ≪≫ₗ e⟩, fun ⟨e⟩ ↦ ⟨eN.symm ≪≫ₗ e⟩⟩

end Models

end TauCeti
