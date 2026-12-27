/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.Action
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
import TauCeti.Algebra.Module.LinearMap.Semilinear.Average
import TauCeti.RingTheory.SimpleModule.InjectiveProjective

/-!
# Maschke's theorem for skew group algebras

Let a finite group `G` act on a commutative semisimple ring `R` by ring automorphisms, for example
on a field, and suppose that the order of `G` is invertible in `R`. The skew group algebra
`R{G} = SkewMonoidAlgebra R G`, with `single g a * single h b = single (g * h) (a * g • b)`, is
semisimple. Its modules are the semilinear representations of `G` over `R`, so each semilinear
representation is completely reducible.

It follows that each irreducible semilinear representation is a direct summand of the regular
representation `R{G}`. The action of `G` on `R` can be nontrivial, so this is not a case of
Mathlib's theorem for `MonoidAlgebra`.

## Main results

* `SkewMonoidAlgebra.isSemisimpleModule_of_isUnit_natCard`: each module over `R{G}` is semisimple.
* `SkewMonoidAlgebra.instIsSemisimpleRing`: `F{G}` is a semisimple ring for a field `F` in which the
  order of `G` is not zero.
* `SkewMonoidAlgebra.exists_equivariant_leftInverse_of_forall_eq_bot_or_eq_top`: a semilinear
  representation without proper invariant submodules is a direct summand of `R{G}`, by equivariant
  linear maps.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Lemma 4.2.3 and Corollary 4.2.9.
-/

public section

namespace SkewMonoidAlgebra

variable {R G : Type*} [CommRing R] [IsSemisimpleRing R] [Group G] [Finite G]
  [MulSemiringAction G R]

open TauCeti in
/-- Maschke's theorem for a semilinear representation, as a module over the skew group algebra. -/
private theorem isSemisimpleModule_equivariantModuleCat (hG : IsUnit (Nat.card G : R))
    (X : EquivariantModuleCat R G) : IsSemisimpleModule (SkewMonoidAlgebra R G) X := by
  have := Fintype.ofFinite G
  let : Invertible (Fintype.card G : R) := (Nat.card_eq_fintype_card (α := G) ▸ hG).invertible
  refine { toComplementedLattice := ⟨fun N ↦ ?_⟩ }
  obtain ⟨W₀, h₀⟩ := exists_isCompl (N.restrictScalars R)
  obtain ⟨W, hW, hGW⟩ := Submodule.exists_isCompl_forall_smul_mem h₀ fun g w hw ↦ by
    simpa using N.smul_mem (single g 1) hw
  refine ⟨submoduleOfSmulMem W fun g v hv ↦ ?_, (Submodule.isCompl_restrictScalars_iff R).1 hW⟩
  simpa using hGW g v hv

/-- **Maschke's theorem for skew group algebras.** Let a finite group `G` act on a commutative
semisimple ring `R`, and let the order of `G` be invertible in `R`. Then each module over
`SkewMonoidAlgebra R G` is semisimple. -/
theorem isSemisimpleModule_of_isUnit_natCard (hG : IsUnit (Nat.card G : R)) (M : Type*)
    [AddCommGroup M] [Module (SkewMonoidAlgebra R G) M] :
    IsSemisimpleModule (SkewMonoidAlgebra R G) M :=
  have := isSemisimpleModule_equivariantModuleCat hG (TauCeti.EquivariantModuleCat.ofModule R G M)
  .congr (TauCeti.EquivariantModuleCat.counitIso (ModuleCat.of _ M)).toLinearEquiv.symm

/-- **Maschke's theorem for skew group algebras over a field.** If the order of the finite group `G`
is not zero in the field `F`, the skew group algebra of `G` over `F` is a semisimple ring. -/
instance instIsSemisimpleRing {F : Type*} [Field F] [MulSemiringAction G F]
    [NeZero (Nat.card G : F)] : IsSemisimpleRing (SkewMonoidAlgebra F G) :=
  isSemisimpleModule_of_isUnit_natCard (NeZero.ne _).isUnit _

open TauCeti in
/-- The next theorem for an object of the category of semilinear representations. -/
private theorem exists_leftInverse_equivariantModuleCat (hG : IsUnit (Nat.card G : R))
    (X : EquivariantModuleCat R G) [Nontrivial X]
    (hX : ∀ W : Submodule R X, (∀ (g : G), ∀ x ∈ W, g • x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (i : X →ₗ[R] SkewMonoidAlgebra R G) (p : SkewMonoidAlgebra R G →ₗ[R] X), p ∘ₗ i = .id ∧
      (∀ (g : G) (x : X), i (g • x) = single g 1 * i x) ∧
      ∀ (g : G) (y : SkewMonoidAlgebra R G), p (single g 1 * y) = g • p y := by
  have : IsSimpleModule (SkewMonoidAlgebra R G) X := by
    refine { toIsSimpleOrder := { eq_bot_or_eq_top := fun N ↦ ?_ } }
    refine (hX (N.restrictScalars R) fun g x hx ↦ ?_).imp
      (Submodule.restrictScalars_eq_bot_iff ..).1 (Submodule.restrictScalars_eq_top_iff ..).1
    simpa using N.smul_mem (single g 1) hx
  have : IsSemisimpleRing (SkewMonoidAlgebra R G) := isSemisimpleModule_of_isUnit_natCard hG _
  obtain ⟨i, p, hip⟩ :=
    IsSemisimpleRing.exists_leftInverse_of_isSimpleModule (SkewMonoidAlgebra R G) X
  refine ⟨i.restrictScalars R, p.restrictScalars R, LinearMap.ext fun x ↦ LinearMap.congr_fun hip x,
    fun g x ↦ ?_, fun g y ↦ ?_⟩
  · simpa using i.map_smul (single g 1) x
  · simpa using p.map_smul (single g 1) y

/-- **Irreducible semilinear representations are direct summands of the regular representation.**
Let `M` be a semilinear representation of `G` over `R` that is not zero and has no invariant
submodule other than `⊥` and `⊤`. If the order of `G` is invertible in `R`, there are equivariant
`R`-linear maps `i : M → R{G}` and `p : R{G} → M` with `p ∘ i = id`. Here `g : G` acts on `R{G}` by
multiplication by `single g 1` from the left. -/
theorem exists_equivariant_leftInverse_of_forall_eq_bot_or_eq_top (hG : IsUnit (Nat.card G : R))
    {M : Type*} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulDistribClass G R M]
    [Nontrivial M]
    (hM : ∀ W : Submodule R M, (∀ (g : G), ∀ x ∈ W, g • x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (i : M →ₗ[R] SkewMonoidAlgebra R G) (p : SkewMonoidAlgebra R G →ₗ[R] M), p ∘ₗ i = .id ∧
      (∀ (g : G) (x : M), i (g • x) = single g 1 * i x) ∧
      ∀ (g : G) (y : SkewMonoidAlgebra R G), p (single g 1 * y) = g • p y :=
  exists_leftInverse_equivariantModuleCat hG (.of R G M) hM

end SkewMonoidAlgebra
