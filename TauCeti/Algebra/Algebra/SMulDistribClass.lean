/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Algebra.Algebra.Tower

/-!
# Semilinear actions are linear over the fixed scalars

Let `G` act on an `A`-algebra `B` by `A`-algebra automorphisms. A *semilinear* action of `G` on a
`B`-module `N` is a distributive action with `g • (b • n) = (g • b) • (g • n)` (Mathlib's
`SMulDistribClass G B N`). Since `G` fixes the image of `A` in `B`, such an action commutes with
the action of `A`, so the invariants of `N` form an `A`-submodule.

The statement only needs scalars `A` acting on `B` and `N` compatibly (`IsScalarTower A B N`) and
fixed by `G` (`SMulCommClass G A B`), so it also applies when `A` is not commutative or `B` is
not an `A`-algebra, for example to the action of a submonoid of `G`.

More generally, for a monoid `G` acting on a semiring `L` by ring endomorphisms and semilinearly on
an `L`-module `D`, the action of each `g : G` on `D` is a semilinear map along the action of `g`
on `L`.

## Main definitions

* `TauCeti.DistribMulAction.toSemilinearMap L D g`: the action of `g` on a semilinear module, as a
  semilinear map along the action of `g` on `L`.

## Main results

* `TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass`: a `B`-semilinear action is
  `A`-linear.
* `TauCeti.MulSemiringAction.smulCommClass_of_forall_apply_eq`: an action of `G` on a
  `k`-algebra `L` is `k`-linear, if it extends to maps of an `L`-algebra `B` which fix the image in
  `B` of a `k`-algebra `A`.
* `TauCeti.MulSemiringAction.smulDistribClass_self`: a semiring with an action by ring
  endomorphisms is a semilinear module over itself.
* `TauCeti.MulSemiringAction.smulDistribClass_of_isScalarTower`: a `B`-semilinear action is
  `A`-semilinear, for scalars `A` acting through `B`.
* `TauCeti.MulSemiringAction.exists_sub_algebraMap_mem_ideal_of_forall_submodule`: if the invariant
  classes of an `A`-algebra `B ⊇ A` modulo `A`-submodules come from scalars, then so do those of `A`
  modulo ideals.
* `TauCeti.DistribMulAction.smul_mem_span_of_forall_smul_mem`: the span of a set is stable under
  an element acting semilinearly if this element maps the set into its span.
-/

public section

namespace TauCeti.MulSemiringAction

variable (A B G : Type*) [Monoid B] [Monoid G] [MulDistribMulAction G B] [SMul A B]
  [SMulCommClass G A B]

/-- A `B`-semilinear action of `G` on `N` is `A`-linear, since `G` fixes the scalars `A`. Thus
the invariants of `N` form an `A`-submodule. -/
theorem smulCommClass_of_smulDistribClass (N : Type*) [MulAction B N] [SMul A N]
    [IsScalarTower A B N] [SMul G N] [SMulDistribClass G B N] :
    SMulCommClass G A N where
  smul_comm g a n := by
    calc g • a • n = g • (a • (1 : B)) • n := by rw [smul_one_smul]
      _ = (g • a • (1 : B)) • g • n := smul_distrib_smul g _ n
      _ = (a • (1 : B)) • g • n := by rw [smul_comm g a (1 : B), smul_one]
      _ = a • g • n := smul_one_smul B a (g • n)

omit [SMul A B] [SMulCommClass G A B] in
/-- A `B`-semilinear action of `G` on `N` is `A`-semilinear, if `A` acts on `N` through `B` and the
actions of `G` on `A` and `B` are compatible. -/
theorem smulDistribClass_of_isScalarTower (N : Type*) [SMul G A] [SMul A B]
    [SMulDistribClass G A B] [MulAction B N] [SMul A N] [IsScalarTower A B N] [SMul G N]
    [SMulDistribClass G B N] : SMulDistribClass G A N where
  smul_distrib_smul g a n := by
    calc g • a • n = g • (a • (1 : B)) • n := by rw [smul_one_smul]
      _ = (g • a • (1 : B)) • g • n := smul_distrib_smul g _ n
      _ = ((g • a) • (1 : B)) • g • n := by rw [smul_distrib_smul g a (1 : B), smul_one]
      _ = (g • a) • g • n := smul_one_smul B (g • a) (g • n)

/-- A semiring `R` on which `G` acts by ring endomorphisms is a semilinear `G`-module over itself.

This is a special case of `TauCeti.smulDistribClass_self`. It states the action of `G` on `R`
through `MulSemiringAction.toDistribMulAction`, which is how it appears in
`SMulDistribClass G R D` for `D := R`. Found through `TauCeti.smulDistribClass_self`, that
instance needs a nested search for `MulDistribMulAction G R` inside a unification problem.
`simp` and `rw` run that search while already solving a pending instance, so it exceeds
the default `maxSynthPendingDepth` and fails. Then lemmas such as `smul_add` do not fire on
tensor products with `R` as a factor (see `TauCeti.SemilinearTensor.lid_smul`). -/
instance smulDistribClass_self (G R : Type*) [Monoid G] [Semiring R] [MulSemiringAction G R] :
    SMulDistribClass G R R :=
  ⟨smul_mul'⟩

/-- Let `A → B` be injective. If `Γ`-invariant classes of `B` modulo `A`-submodules come from `L`,
then so do `Γ`-invariant classes of `A` modulo ideals. -/
theorem exists_sub_algebraMap_mem_ideal_of_forall_submodule {L A B Γ : Type*} [CommSemiring L]
    [CommRing A] [Algebra L A] [Ring B] [Algebra L B] [Algebra A B] [IsScalarTower L A B]
    [Monoid Γ] [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B]
    (hAB : Function.Injective (algebraMap A B))
    (hinv : ∀ (S : Submodule A B) (x : B), (∀ σ : Γ, σ • x - x ∈ S) →
      ∃ c : L, x - algebraMap L B c ∈ S)
    (I : Ideal A) (a : A) (ha : ∀ σ : Γ, σ • a - a ∈ I) : ∃ c : L, a - algebraMap L A c ∈ I := by
  obtain ⟨c, b, hb, hbc⟩ := hinv (Submodule.map (Algebra.linearMap A B) I) (algebraMap A B a)
    fun σ ↦ ⟨σ • a - a, ha σ, by simp [algebraMap.smul']⟩
  have hb' : b = a - algebraMap L A c :=
    hAB (by simpa [← IsScalarTower.algebraMap_apply] using hbc)
  exact ⟨c, hb' ▸ hb⟩

/-- Let `B` be an algebra over `L` and over `A`, compatibly with algebra structures over `k`, with
`L` acting faithfully on `B`. If the action of every `g ∈ G` on `L` extends to a map `B → B` which
is the identity on the image of `A`, then `G` acts on `L` by `k`-linear maps. -/
theorem smulCommClass_of_forall_apply_eq (k L A B : Type*) [CommSemiring k] [CommSemiring L]
    [CommSemiring A] [Semiring B] [Algebra k L] [Algebra k A] [Algebra k B] [Algebra L B]
    [Algebra A B] [IsScalarTower k L B] [IsScalarTower k A B] [FaithfulSMul L B] {G : Type*}
    [Monoid G] [MulDistribMulAction G L] {φ : G → B → B}
    (hA : ∀ g a, φ g (algebraMap A B a) = algebraMap A B a)
    (hL : ∀ g l, φ g (algebraMap L B l) = algebraMap L B (g • l)) : SMulCommClass G k L where
  smul_comm g c l := by
    have h : g • algebraMap k L c = algebraMap k L c := FaithfulSMul.algebraMap_injective L B <| by
      rw [← hL, ← IsScalarTower.algebraMap_apply k L B, IsScalarTower.algebraMap_apply k A B, hA]
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', h]

end TauCeti.MulSemiringAction

namespace TauCeti.DistribMulAction

variable (L : Type*) [Semiring L] (D : Type*) [AddCommMonoid D] [Module L D] {G : Type*}
  [Monoid G] [MulSemiringAction G L] [DistribMulAction G D] [SMulDistribClass G L D]

/-- The action of `g` on an `L`-module `D` on which `G` acts semilinearly, as a semilinear map
along the action of `g` on `L`. -/
def toSemilinearMap (g : G) : D →ₛₗ[MulSemiringAction.toRingHom G L g] D where
  toFun := (g • ·)
  map_add' := smul_add g
  map_smul' := smul_distrib_smul g

@[simp]
theorem toSemilinearMap_apply (g : G) (x : D) : toSemilinearMap L D g x = g • x :=
  (rfl)

variable {L D} in
/-- If `g : G` acts semilinearly and maps a set `S` into its `L`-span, then it maps the whole span
of `S` into itself. -/
theorem smul_mem_span_of_forall_smul_mem {S : Set D} {g : G}
    (hS : ∀ v ∈ S, g • v ∈ Submodule.span L S) {v : D}
    (hv : v ∈ Submodule.span L S) : g • v ∈ Submodule.span L S :=
  (Submodule.span_le (p := (Submodule.span L S).comap (toSemilinearMap L D g))).mpr
    (fun v hv ↦ by simpa using hS v hv) hv

end TauCeti.DistribMulAction
