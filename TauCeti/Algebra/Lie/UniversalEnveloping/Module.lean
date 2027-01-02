/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Lie.Submodule.Atom
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Algebra.Lie.DirectSum

/-!
# The enveloping-algebra dictionary for Lie modules

A module over a Lie algebra `L` is the same data as a module over its universal enveloping algebra
`U(L)`. This file makes that dictionary explicit and, more importantly, extends it to the
structures built on top of a module: Lie submodules are exactly `U(L)`-submodules, and Lie module
homomorphisms are exactly `U(L)`-linear maps.

The two translations of the underlying data are immediate from Mathlib. In one direction the
representation `TauCeti.UniversalEnvelopingAlgebra.representation` supplies a `U(L)`-module
structure by restriction of scalars. In the other direction `LieRingModule.compLieHom` composes the
canonical Lie map `UniversalEnvelopingAlgebra.ι` with the commutator action of an associative
algebra on a module over it.

The dictionary for submodules and homomorphisms is not immediate: it rests on `U(L)` being
generated as an `R`-algebra by the canonical Lie generators
(`TauCeti.UniversalEnvelopingAlgebra.induction_ι`), so that an `R`-submodule stable under the
bracket is automatically stable under all of `U(L)`, and likewise an `R`-linear map commuting with
the bracket is `U(L)`-linear. Everything here is therefore available over an arbitrary commutative
ring, with no Poincaré--Birkhoff--Witt hypothesis.

The dictionary is stated for an *arbitrary* `U(L)`-module structure compatible with the bracket
(the hypothesis `hcompat : ∀ x m, ι R x • m = ⁅x, m⁆`), not only for the one manufactured by
`TauCeti.UniversalEnvelopingAlgebra.asModule`. That is what lets a module produced as a
`U(L)`-module elsewhere — a quotient of `U(L)` by a left ideal is the motivating example — be read
as a Lie module without transporting it along an equivalence first.

This is the `U(L)` analogue of Mathlib's dictionary between representations of a group `G` and
modules over its group algebra `k[G]`, in `Mathlib/RepresentationTheory/`; the correspondence
below is named after its counterparts there wherever one exists.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.asModule`: the `U(L)`-module structure on a Lie module, the
  analogue of `Representation.asModule`. A `def`, not an `instance`, since a global instance would
  compete with the restriction-of-scalars paths already present.
* `TauCeti.UniversalEnvelopingAlgebra.asLieRingModule` and
  `TauCeti.UniversalEnvelopingAlgebra.asLieModule`: the Lie module structure on a `U(L)`-module,
  the converse translation.
* `TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso`: **the dictionary for submodules**, an
  order isomorphism between the Lie submodules of `M` and its `U(L)`-submodules; the analogue of
  `Representation.mapSubmodule`.
* `TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIsoAsModule`: that order isomorphism at the
  canonical structure `TauCeti.UniversalEnvelopingAlgebra.asModule`.
* `TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv`: **the dictionary for homomorphisms**, an
  `R`-linear equivalence between Lie module homomorphisms and `U(L)`-linear maps.
* `TauCeti.UniversalEnvelopingAlgebra.lieModuleEquivEquivLinearEquiv`: the corresponding
  dictionary from Lie-module equivalences to `U(L)`-linear equivalences.
* `TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleLinearEquiv`: the identity equivalence between a
  Lie submodule and its image under an arbitrary compatible submodule dictionary.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem`: an `R`-submodule stable under
  the canonical Lie generators is stable under the whole enveloping algebra; the analogue of
  `Representation.asAlgebraHom_mem_of_forall_mem`.
* `TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul`: an `R`-linear map equivariant for
  the canonical Lie generators is `U(L)`-linear.
* `TauCeti.UniversalEnvelopingAlgebra.representation_apply_eq_smul`: for a `U(L)`-module structure
  compatible with the Lie action, `TauCeti.UniversalEnvelopingAlgebra.representation` is the given
  action of `U(L)`.
* `TauCeti.UniversalEnvelopingAlgebra.representation_eq_smul_of_mem_center_of_lieSpan_eq_top`: a
  central element acting by one scalar on a generating set acts by that scalar everywhere.
* `TauCeti.UniversalEnvelopingAlgebra.map_representation`: a homomorphism of Lie modules
  intertwines the two enveloping-algebra actions; the previous item at the canonical structures.
* `TauCeti.UniversalEnvelopingAlgebra.representation_lof`: `U(L)` acts on a direct sum of Lie
  modules summand by summand.
* `TauCeti.UniversalEnvelopingAlgebra.finite_of_exists_finset_lieSpan_eq_top`: a Lie module
  generated by finitely many vectors is a finitely generated `U(L)`-module.
* `TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan`: the Lie submodule generated by
  a set is its `U(L)`-span.
* `TauCeti.UniversalEnvelopingAlgebra.exists_representation_apply_eq_of_lieSpan_eq_top`: every
  element of a Lie module generated by one vector is a `U(L)`-translate of that vector.
* `TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule`: irreducibility of a Lie
  module is simplicity of the corresponding `U(L)`-module.
* `TauCeti.UniversalEnvelopingAlgebra.complementedLattice_lieSubmodule_iff_isSemisimpleModule`:
  complete reducibility of a Lie module is semisimplicity of the corresponding `U(L)`-module.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Chapter V, §17.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §2.
* `Mathlib/RepresentationTheory/Basic.lean` (Antoine Labelle) and
  `Mathlib/RepresentationTheory/Submodule.lean` (Oliver Nash): the group-algebra dictionary
  `Representation.asAlgebraHom`, `Representation.asModule`,
  `Representation.asAlgebraHom_mem_of_forall_mem` and `Representation.mapSubmodule`, which this
  file follows for `U(L)` in place of `k[G]`.
* `Mathlib/RepresentationTheory/Intertwining.lean` (Stepan Nesterov, Edison Xie):
  `Representation.IntertwiningMap.equivLinearMapAsModule`, the group-algebra homomorphism
  dictionary that `lieModuleHomEquiv` follows.
* `Mathlib/RepresentationTheory/Irreducible.lean` and
  `Mathlib/RepresentationTheory/Semisimple.lean` (Stepan Nesterov): the source of the pattern by
  which the two corollaries below compose an order isomorphism of submodule lattices with
  `isSimpleModule_iff` and `isSemisimpleModule_iff`.
-/

public section

open UniversalEnvelopingAlgebra

universe u v w x

namespace TauCeti.UniversalEnvelopingAlgebra

variable (R : Type u) (L : Type v) (M : Type w) (N : Type x)
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### From a Lie module to a module over the enveloping algebra -/

section OfLieModule

variable [LieRingModule L M] [LieModule R L M]

/-- **The enveloping-algebra module structure** on a Lie module, by restriction of scalars along
`TauCeti.UniversalEnvelopingAlgebra.representation`. This is the `U(L)` analogue of Mathlib's
`Representation.asModule`, carried by `M` itself rather than by a type synonym.

This is a `def` rather than an `instance`: a global instance would compete with the
restriction-of-scalars paths that a module already carries, and the dictionary below is stated for
an arbitrary compatible `U(L)`-module structure, of which this is one. -/
@[instance_reducible]
noncomputable def asModule : Module U M :=
  Module.compHom M (representation R L M).toRingHom

attribute [local instance] asModule

-- The parenthesised proofs here and below keep the definitional step inside this module, so the
-- characterising lemmas are the whole interface and the bodies stay unexposed.
/-- The scalar action of `TauCeti.UniversalEnvelopingAlgebra.asModule` is evaluation of
`TauCeti.UniversalEnvelopingAlgebra.representation`. -/
theorem asModule_smul_def (u : U) (m : M) :
    u • m = representation R L M u m :=
  (rfl)

-- Not a `simp` lemma: `simp` rewrites `UniversalEnvelopingAlgebra.ι` on the left-hand side into
-- the tensor-algebra presentation, exactly as for Mathlib's own `lift_ι_apply`. The simp-normal
-- form is `asModule_ι_smul'` below.
/-- The canonical Lie generators act through `TauCeti.UniversalEnvelopingAlgebra.asModule` by the
Lie bracket. This is the compatibility hypothesis that the dictionary below consumes. -/
theorem asModule_ι_smul (x : L) (m : M) :
    (ι R x : U) • m = ⁅x, m⁆ :=
  (representation_ι_apply R L M x m)

/-- The `simp`-normal form of `TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul`, stated for the
canonical generators as `simp` writes them. -/
@[simp]
theorem asModule_ι_smul' (x : L) (m : M) :
    (mkAlgHom R L (TensorAlgebra.ι R x) : U) • m = ⁅x, m⁆ := by
  rw [← _root_.UniversalEnvelopingAlgebra.ι_apply]
  exact asModule_ι_smul R L M x m

/-- A central element of the universal enveloping algebra that acts by the same scalar on every
element of a Lie-generating set acts by that scalar on the whole module. -/
theorem representation_eq_smul_of_mem_center_of_lieSpan_eq_top
    {u : U} (hu : u ∈ Subalgebra.center R U) {S : Set M} {c : R}
    (hS : ∀ v ∈ S, representation R L M u v = c • v)
    (hgen : LieSubmodule.lieSpan R L S = ⊤) (m : M) :
    representation R L M u m = c • m := by
  let f : M →ₗ⁅R,L⁆ M :=
    { toLinearMap := representation R L M u - c • LinearMap.id
      map_lie' := by
        intro x w
        simp [representation_lie_of_mem_center R L M hu x w] }
  have htop : f.ker = ⊤ := by
    rw [← top_le_iff, ← hgen]
    exact LieSubmodule.lieSpan_le.mpr fun v hv => by
      simpa [LieModuleHom.mem_ker, f] using sub_eq_zero.mpr (hS v hv)
  have hm : m ∈ f.ker := by rw [htop]; exact LieSubmodule.mem_top m
  rw [LieModuleHom.mem_ker] at hm
  simpa [f, sub_eq_zero] using hm

/-- The scalars of `TauCeti.UniversalEnvelopingAlgebra.asModule` extend those of `R`, since
`TauCeti.UniversalEnvelopingAlgebra.representation` is an `R`-algebra homomorphism. -/
theorem isScalarTower_asModule :
    IsScalarTower R U M where
  smul_assoc r u m := by
    simp only [asModule_smul_def, map_smul, LinearMap.smul_apply]

end OfLieModule

/-! ### From a module over the enveloping algebra to a Lie module -/

section OfModule

variable [Module (_root_.UniversalEnvelopingAlgebra R L) M]

attribute [local instance] LieRingModule.ofAssociativeModule

/-- **The Lie module structure on a `U(L)`-module**, obtained by composing the canonical Lie map
`UniversalEnvelopingAlgebra.ι` with the commutator action of `U(L)` on `M`.

This cannot be an instance: the base ring `R` is not determined by the conclusion. -/
@[instance_reducible]
def asLieRingModule : LieRingModule L M :=
  LieRingModule.compLieHom M (ι R)

omit [Module R M] in
/-- The bracket of `TauCeti.UniversalEnvelopingAlgebra.asLieRingModule` is the action of the
canonical Lie generator. -/
theorem asLieRingModule_bracket (x : L) (m : M) :
    letI := asLieRingModule R L M
    ⁅x, m⁆ = (ι R x : U) • m :=
  (rfl)

/-- The bracket of `TauCeti.UniversalEnvelopingAlgebra.asLieRingModule` is `R`-bilinear, so a
`U(L)`-module whose scalars extend those of `R` is a Lie module over `R`. -/
theorem asLieModule [IsScalarTower R U M] :
    letI := asLieRingModule R L M
    LieModule R L M :=
  letI := LieModule.ofAssociativeModule (R := R)
    (A := U) (M := M)
  (LieModule.compLieHom M (ι R))

end OfModule

/-! ### The dictionary for submodules and homomorphisms -/

section Dictionary

variable {R L M N}
variable [Module (_root_.UniversalEnvelopingAlgebra R L) M]
variable [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R L) M]

/-- **An `R`-submodule stable under the canonical Lie generators is stable under the whole
enveloping algebra.** The elements of `U(L)` that preserve the submodule form an `R`-subalgebra,
and it contains the generators, which generate `U(L)`. This is the `U(L)` analogue of
`Representation.asAlgebraHom_mem_of_forall_mem`. -/
theorem smul_mem_of_forall_ι_smul_mem {P : Submodule R M}
    (hP : ∀ (x : L) (m : M), m ∈ P → ι R x • m ∈ P)
    (u : U) (m : M) (hm : m ∈ P) : u • m ∈ P := by
  revert m
  induction u using induction_ι with
  | ι x => exact hP x
  | algebraMap r =>
    intro m hm
    rw [algebraMap_smul]
    exact P.smul_mem r hm
  | add u v hu hv =>
    intro m hm
    rw [add_smul]
    exact P.add_mem (hu m hm) (hv m hm)
  | mul u v hu hv =>
    intro m hm
    rw [mul_smul]
    exact hu _ (hv m hm)

variable [LieRingModule L M]

/-- **The enveloping-algebra dictionary for submodules.** For a `U(L)`-module structure on `M`
compatible with the `R`-structure and with the Lie action, the Lie submodules of `M` are exactly
its `U(L)`-submodules, and the correspondence is the identity on underlying sets. This is the
`U(L)` analogue of `Representation.mapSubmodule`, and the route from the ring-level module theory
of `Mathlib/RingTheory/SimpleModule/` to Lie modules.

The `coe_`/`mem_` lemmas below are the whole interface: nothing downstream unfolds the body. -/
def lieSubmoduleOrderIso
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) :
    LieSubmodule R L M ≃o Submodule U M where
  toFun P :=
    { carrier := P
      zero_mem' := P.zero_mem
      add_mem' := fun ha hb => P.add_mem ha hb
      smul_mem' := fun u _ hm =>
        smul_mem_of_forall_ι_smul_mem
          (fun x m hm => by rw [hcompat]; exact P.lie_mem hm) u _ hm }
  invFun Q :=
    { toSubmodule := Q.restrictScalars R
      lie_mem := fun {x _} hm => by rw [← hcompat]; exact Q.smul_mem _ hm }
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := SetLike.coe_injective rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_lieSubmoduleOrderIso
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (P : LieSubmodule R L M) :
    (lieSubmoduleOrderIso hcompat P : Set M) = P :=
  (rfl)

@[simp]
theorem mem_lieSubmoduleOrderIso
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    {P : LieSubmodule R L M} {m : M} :
    m ∈ lieSubmoduleOrderIso hcompat P ↔ m ∈ P :=
  (Iff.rfl)

@[simp]
theorem coe_lieSubmoduleOrderIso_symm
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (Q : Submodule U M) :
    (((lieSubmoduleOrderIso hcompat).symm Q : LieSubmodule R L M) : Set M) = Q :=
  (rfl)

@[simp]
theorem mem_lieSubmoduleOrderIso_symm
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    {Q : Submodule U M} {m : M} :
    m ∈ (lieSubmoduleOrderIso hcompat).symm Q ↔ m ∈ Q :=
  (Iff.rfl)

/-- **The dictionary carries generated submodules to generated submodules**: the Lie submodule
generated by a set is its `U(L)`-span. In particular a Lie module is generated by a vector exactly
when that vector generates it as a `U(L)`-module, which is how a highest weight vector is checked
to generate its module. -/
theorem lieSubmoduleOrderIso_lieSpan
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) (S : Set M) :
    lieSubmoduleOrderIso hcompat (LieSubmodule.lieSpan R L S) = Submodule.span U S := by
  have h : LieSubmodule.lieSpan R L S ≤
      (lieSubmoduleOrderIso hcompat).symm (Submodule.span U S) :=
    LieSubmodule.lieSpan_le.2 fun n hn =>
      (mem_lieSubmoduleOrderIso_symm hcompat).2 (Submodule.subset_span hn)
  exact le_antisymm ((lieSubmoduleOrderIso hcompat).le_symm_apply.1 h)
    (Submodule.span_le.2 fun m hm =>
      (mem_lieSubmoduleOrderIso hcompat).2 (LieSubmodule.subset_lieSpan hm))

/-- **Finite generation over the enveloping algebra.** A Lie module generated by finitely many
vectors is a finitely generated module over `U(L)`. -/
theorem finite_of_exists_finset_lieSpan_eq_top
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hM : ∃ s : Finset M, LieSubmodule.lieSpan R L (s : Set M) = ⊤) : Module.Finite U M := by
  obtain ⟨s, hs⟩ := hM
  exact ⟨⟨s, by rw [← lieSubmoduleOrderIso_lieSpan hcompat, hs, OrderIso.map_top]⟩⟩

/-- **Irreducibility of a Lie module is simplicity over the enveloping algebra.** -/
theorem isIrreducible_iff_isSimpleModule
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) :
    IsSimpleOrder (LieSubmodule R L M) ↔ IsSimpleModule U M :=
  (lieSubmoduleOrderIso hcompat).isSimpleOrder_iff.trans (isSimpleModule_iff U M).symm

/-- A Lie submodule is irreducible exactly when its image under a compatible enveloping-algebra
submodule dictionary is simple. -/
@[simp]
theorem isSimpleModule_lieSubmoduleOrderIso_iff
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (P : LieSubmodule R L M) :
    IsSimpleModule U (lieSubmoduleOrderIso hcompat P) ↔ LieModule.IsIrreducible R L P :=
  isSimpleModule_iff_isAtom.trans <|
    ((lieSubmoduleOrderIso hcompat).isAtom_iff P).trans
      (TauCeti.isIrreducible_iff_isAtom P).symm

/-- **Complete reducibility is semisimplicity over the enveloping algebra**: every Lie submodule of
`M` has a complement exactly when `M` is a semisimple `U(L)`-module. -/
theorem complementedLattice_lieSubmodule_iff_isSemisimpleModule
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) :
    ComplementedLattice (LieSubmodule R L M) ↔ IsSemisimpleModule U M :=
  (lieSubmoduleOrderIso hcompat).complementedLattice_iff.trans
    (isSemisimpleModule_iff U M).symm

/-- A `U(L)`-module structure compatible with the `R`-structure and with the Lie action makes the
bracket `R`-bilinear: `M` is a Lie module. -/
theorem lieModule_of_ι_smul (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) : LieModule R L M where
  smul_lie t x m := by rw [← hM, ← hM, map_smul, smul_assoc]
  lie_smul t x m := by rw [← hM, ← hM, smul_comm]

/-- **The enveloping representation is the given action**: for a `U(L)`-module structure
compatible with the `R`-structure and with the Lie action,
`TauCeti.UniversalEnvelopingAlgebra.representation` is the scalar action of `U(L)`. -/
theorem representation_apply_eq_smul [LieModule R L M]
    (hcompat : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) (u : U) (m : M) :
    representation R L M u m = u • m := by
  -- Both are algebra maps `U(L) → End R M` extending the Lie action, so they are equal by the
  -- universal property of `U(L)`.
  have h : (Algebra.lsmul R R M : U →ₐ[R] Module.End R M) =
      _root_.UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M) :=
    (_root_.UniversalEnvelopingAlgebra.lift_unique R _ _).mp
      (funext fun x ↦ LinearMap.ext (hcompat x))
  rw [representation_def, ← h, Algebra.lsmul_apply]

section Hom

-- `[LieModule R L N]` is what carries Mathlib's `Module R (M →ₗ⁅R,L⁆ N)` instance
-- (`Mathlib/Algebra/Lie/Basic.lean`), so the `R`-linear equivalence below cannot be stated
-- without it. No such assumption on `M` is needed, and none is made.
variable [LieRingModule L N] [LieModule R L N]
variable [Module (_root_.UniversalEnvelopingAlgebra R L) N]
variable [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R L) N]

omit [LieRingModule L M] [LieRingModule L N] [LieModule R L N] in
/-- **An `R`-linear map equivariant for the canonical Lie generators is `U(L)`-linear.** As in
`TauCeti.UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem`, the elements of `U(L)` over
which the map is equivariant form an `R`-subalgebra containing the generators. -/
theorem map_smul_of_map_ι_smul (f : M →ₗ[R] N)
    (hf : ∀ (x : L) (m : M), f (ι R x • m) = ι R x • f m)
    (u : U) (m : M) :
    f (u • m) = u • f m := by
  revert m
  induction u using induction_ι with
  | ι x => exact hf x
  | algebraMap r =>
    intro m
    rw [algebraMap_smul, algebraMap_smul, map_smul]
  | add u v hu hv =>
    intro m
    rw [add_smul, add_smul, map_add, hu, hv]
  | mul u v hu hv =>
    intro m
    rw [mul_smul, mul_smul, hu, hv]

/-- **The enveloping-algebra dictionary for homomorphisms**: Lie module homomorphisms `M → N` are
exactly `U(L)`-linear maps, by the identity on underlying functions, `R`-linearly in the
homomorphism. As for `TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso`, the `coe_` lemmas
below are the whole interface. -/
def lieModuleHomEquiv
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ι R x • n = ⁅x, n⁆) :
    (M →ₗ⁅R,L⁆ N) ≃ₗ[R] (M →ₗ[U] N) where
  toFun f :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun u m =>
        map_smul_of_map_ι_smul (f : M →ₗ[R] N)
          (fun x m => by rw [hM, hN]; exact f.map_lie x m) u m }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    { toLinearMap := g.restrictScalars R
      map_lie' := fun {x m} => by
        simp only [LinearMap.toFun_eq_coe, LinearMap.coe_restrictScalars]
        rw [← hM, map_smul, hN] }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_lieModuleHomEquiv
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ι R x • n = ⁅x, n⁆) (f : M →ₗ⁅R,L⁆ N) :
    ⇑(lieModuleHomEquiv hM hN f) = ⇑f :=
  (rfl)

@[simp]
theorem coe_lieModuleHomEquiv_symm
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ι R x • n = ⁅x, n⁆)
    (g : M →ₗ[U] N) :
    ⇑((lieModuleHomEquiv hM hN).symm g) = ⇑g :=
  (rfl)

/-- **The central character dictionary.** If every Lie module endomorphism of `M` that commutes
with all others is a scalar, then the commutant `End_{U(L)}(M)` is a central `R`-algebra. With a
faithful action of `R` this gives the hypothesis of `TauCeti.centralCharacterOfBijectiveAlgebraMap`
through `TauCeti.bijective_algebraMap_center_end_of_isCentral`. It holds for absolutely irreducible
modules, all of whose endomorphisms are scalars, and also for modules whose commutant is a central
division algebra, such as the quaternionic real irreducible modules. -/
theorem isCentral_end_of_forall_exists_smul (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (h : ∀ f : M →ₗ⁅R,L⁆ M, (∀ g : M →ₗ⁅R,L⁆ M, f.comp g = g.comp f) →
      ∃ c : R, ∀ m, f m = c • m) :
    Algebra.IsCentral R (Module.End U M) := by
  -- The compatibility `hM` makes the bracket `R`-bilinear, which `lieModuleHomEquiv` needs.
  have := lieModule_of_ι_smul hM
  refine ⟨fun f hf => ?_⟩
  obtain ⟨c, hc⟩ := h ((lieModuleHomEquiv hM hM).symm f) fun g => by
    ext m
    simpa using (LinearMap.congr_fun
      (Subalgebra.mem_center_iff.mp hf (lieModuleHomEquiv hM hM g)) m).symm
  exact ⟨c, LinearMap.ext fun m => by simpa using (hc m).symm⟩

/-! #### Equivalences -/

section Equiv

/-- **The enveloping-algebra dictionary for equivalences**: Lie module equivalences are exactly
`U(L)`-linear equivalences when both actions are compatible with the canonical Lie generators.
The correspondence is the identity on underlying functions. -/
def lieModuleEquivEquivLinearEquiv
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ι R x • n = ⁅x, n⁆) :
    (M ≃ₗ⁅R,L⁆ N) ≃ (M ≃ₗ[U] N) where
  toFun e :=
    { lieModuleHomEquiv hM hN e.toLieModuleHom with
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }
  invFun e :=
    { (lieModuleHomEquiv hM hN).symm e.toLinearMap with
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The forward equivalence dictionary does not change the underlying function. -/
@[simp]
theorem coe_lieModuleEquivEquivLinearEquiv
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ι R x • n = ⁅x, n⁆)
    (e : M ≃ₗ⁅R,L⁆ N) :
    ⇑(lieModuleEquivEquivLinearEquiv (R := R) (L := L) (M := M) (N := N) hM hN e) = ⇑e :=
  (rfl)

/-- The inverse of the forward equivalence dictionary is the original inverse function. -/
@[simp]
theorem coe_lieModuleEquivEquivLinearEquiv_apply_symm
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ι R x • n = ⁅x, n⁆)
    (e : M ≃ₗ⁅R,L⁆ N) :
    ⇑(lieModuleEquivEquivLinearEquiv (R := R) (L := L) (M := M) (N := N) hM hN e).symm =
      ⇑e.symm :=
  (rfl)

/-- The inverse equivalence dictionary does not change the underlying function. -/
@[simp]
theorem coe_lieModuleEquivEquivLinearEquiv_symm
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ι R x • n = ⁅x, n⁆)
    (e : M ≃ₗ[U] N) :
    ⇑((lieModuleEquivEquivLinearEquiv (R := R) (L := L) (M := M) (N := N) hM hN).symm e) =
      ⇑e :=
  (rfl)

/-- The inverse of the backward equivalence dictionary is the original inverse function. -/
@[simp]
theorem coe_lieModuleEquivEquivLinearEquiv_symm_apply_symm
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (hN : ∀ (x : L) (n : N), ι R x • n = ⁅x, n⁆)
    (e : M ≃ₗ[U] N) :
    ⇑((lieModuleEquivEquivLinearEquiv (R := R) (L := L) (M := M) (N := N) hM hN).symm e).symm =
      ⇑e.symm :=
  (rfl)

end Equiv

end Hom

/-! #### Submodule equivalences -/

/-- A Lie submodule with its canonical `U(L)`-action is linearly equivalent, by the identity map,
to its image under an arbitrary compatible enveloping-algebra submodule dictionary. -/
noncomputable def lieSubmoduleLinearEquiv
    [LieModule R L M]
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) (P : LieSubmodule R L M) :
    letI := asModule R L P
    P ≃ₗ[U] lieSubmoduleOrderIso hM P := by
  let : Module U P := asModule R L P
  let : IsScalarTower R U P := isScalarTower_asModule R L P
  exact
    { toFun := fun p => ⟨p, (mem_lieSubmoduleOrderIso hM).mpr p.property⟩
      invFun := fun p => ⟨p, (mem_lieSubmoduleOrderIso hM).mp p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun u p => by
        ext
        exact map_smul_of_map_ι_smul (R := R) (L := L) (M := P) (N := M) P.subtype
          (fun x p => by rw [asModule_ι_smul R L P, hM]; exact P.incl.map_lie x p) u p }

/-- The compatible-action submodule equivalence preserves the underlying ambient element. -/
@[simp]
theorem coe_lieSubmoduleLinearEquiv
    [LieModule R L M]
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) (P : LieSubmodule R L M) :
    letI := asModule R L P
    ⇑(lieSubmoduleLinearEquiv hM P) =
      fun p => ⟨p, (mem_lieSubmoduleOrderIso hM).mpr p.property⟩ :=
  (rfl)

/-- The inverse compatible-action submodule equivalence preserves the underlying ambient element. -/
@[simp]
theorem coe_lieSubmoduleLinearEquiv_symm
    [LieModule R L M]
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆) (P : LieSubmodule R L M) :
    letI := asModule R L P
    ⇑(lieSubmoduleLinearEquiv hM P).symm =
      fun p => ⟨p, (mem_lieSubmoduleOrderIso hM).mp p.property⟩ :=
  (rfl)

/-- Equivalence to a fixed Lie module is the same as linear equivalence from the corresponding
compatible enveloping-algebra submodule. -/
theorem nonempty_lieModuleEquiv_iff_nonempty_linearEquiv
    [LieModule R L M]
    (hM : ∀ (x : L) (m : M), ι R x • m = ⁅x, m⁆)
    (S : Type*) [AddCommGroup S] [Module R S] [LieRingModule L S] [LieModule R L S]
    [Module U S] [IsScalarTower R U S]
    (hS : ∀ (x : L) (s : S), ι R x • s = ⁅x, s⁆)
    (P : LieSubmodule R L M) :
    Nonempty (P ≃ₗ⁅R,L⁆ S) ↔ Nonempty (lieSubmoduleOrderIso hM P ≃ₗ[U] S) := by
  let : Module U P := asModule R L P
  let : IsScalarTower R U P := isScalarTower_asModule R L P
  constructor
  · rintro ⟨e⟩
    exact ⟨(lieSubmoduleLinearEquiv hM P).symm.trans
      (lieModuleEquivEquivLinearEquiv (asModule_ι_smul R L P) hS e)⟩
  · rintro ⟨e⟩
    exact ⟨(lieModuleEquivEquivLinearEquiv (asModule_ι_smul R L P) hS).symm
      ((lieSubmoduleLinearEquiv hM P).trans e)⟩

end Dictionary

/-! ### The dictionary for the canonical enveloping-algebra module structure

The statements above take the `U(L)`-module structure as a hypothesis. Instantiated at
`TauCeti.UniversalEnvelopingAlgebra.asModule`, they say that the lattice of Lie submodules of any
Lie module is the lattice of `U(L)`-submodules of the same module. -/

section Canonical

variable [LieRingModule L M] [LieModule R L M]

attribute [local instance] asModule isScalarTower_asModule

/-- The submodule dictionary for the canonical enveloping-algebra module structure
`TauCeti.UniversalEnvelopingAlgebra.asModule`. -/
noncomputable def lieSubmoduleOrderIsoAsModule :
    LieSubmodule R L M ≃o Submodule U M :=
  lieSubmoduleOrderIso (asModule_ι_smul R L M)

/-- `TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIsoAsModule` is the general dictionary at
the compatibility supplied by `TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul`, so all the
lemmas about the former apply to it. -/
theorem lieSubmoduleOrderIsoAsModule_def :
    lieSubmoduleOrderIsoAsModule R L M = lieSubmoduleOrderIso (asModule_ι_smul R L M) :=
  (rfl)

/-- Membership in the canonical submodule dictionary is membership in the Lie submodule. -/
@[simp]
theorem mem_lieSubmoduleOrderIsoAsModule {P : LieSubmodule R L M} {m : M} :
    m ∈ lieSubmoduleOrderIsoAsModule R L M P ↔ m ∈ P :=
  (Iff.rfl)

/-- Membership in the inverse of the canonical submodule dictionary is membership in the
`U(L)`-submodule. -/
@[simp]
theorem mem_lieSubmoduleOrderIsoAsModule_symm {Q : Submodule U M} {m : M} :
    m ∈ (lieSubmoduleOrderIsoAsModule R L M).symm Q ↔ m ∈ Q :=
  (Iff.rfl)

/-- The canonical `U(L)`-action on a Lie submodule agrees, after inclusion, with the canonical
action on the ambient Lie module. -/
@[simp]
theorem coe_asModule_smul_lieSubmodule (P : LieSubmodule R L M) (u : U) (p : P) :
    ((u • p : P) : M) = u • (p : M) := by
  exact map_smul_of_map_ι_smul (R := R) (L := L) (M := P) (N := M) P.subtype
    (fun x p => by
      rw [asModule_ι_smul R L P, asModule_ι_smul R L M]
      exact P.incl.map_lie x p) u p

variable {R L M} in
/-- **A generator of a Lie module generates it over the enveloping algebra**: if `v` generates `M`
as a Lie module, every element of `M` is `u v` for some `u ∈ U(L)`. -/
theorem exists_representation_apply_eq_of_lieSpan_eq_top {v : M}
    (hv : LieSubmodule.lieSpan R L {v} = ⊤) (m : M) :
    ∃ u : U, representation R L M u v = m := by
  have hspan : Submodule.span U {v} = ⊤ := by
    rw [← lieSubmoduleOrderIso_lieSpan (asModule_ι_smul R L M), hv, map_top]
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top (x := m))
  exact ⟨u, (asModule_smul_def R L M u v).symm.trans hu⟩

variable [LieRingModule L N] [LieModule R L N]

/-- **A homomorphism of Lie modules intertwines the enveloping-algebra actions.** Equivariance for
the canonical Lie generators is the defining property of such a homomorphism, and those generate
`U(L)` as an algebra; this is
`TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul` at the canonical module structures. -/
@[simp]
theorem map_representation (f : M →ₗ⁅R,L⁆ N) (u : U) (m : M) :
    f (representation R L M u m) = representation R L N u (f m) := by
  rw [← asModule_smul_def R L M u m, ← asModule_smul_def R L N u (f m)]
  exact map_smul_of_map_ι_smul (f : M →ₗ[R] N)
    (fun x m => by rw [asModule_ι_smul R L M, asModule_ι_smul R L N]; exact f.map_lie x m) u m

end Canonical

/-! ### Direct sums -/

section DirectSum

open DirectSum

variable {R L} {ι : Type*} [DecidableEq ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)]
  [∀ i, Module R (P i)] [∀ i, LieRingModule L (P i)] [∀ i, LieModule R L (P i)]

/-- **The enveloping algebra acts on a direct sum of Lie modules summand by summand**: on a vector
of the `i`-th summand, an element of `U(L)` acts through the representation on that summand. -/
@[simp]
theorem representation_lof (i : ι) (u : U) (x : P i) :
    representation R L (⨁ i, P i) u (lof R ι P i x) =
      lof R ι P i (representation R L (P i) u x) := by
  have h := map_representation R L (P i) (⨁ i, P i) (lieModuleOf R ι L P i) u x
  rw [lieModuleOf_apply, lieModuleOf_apply] at h
  rw [lof_eq_of, lof_eq_of]
  exact h.symm

end DirectSum

end TauCeti.UniversalEnvelopingAlgebra
