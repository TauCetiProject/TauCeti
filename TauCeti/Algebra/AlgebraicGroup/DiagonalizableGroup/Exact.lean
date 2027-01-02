/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FaithfullyFlatPoints
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.Algebra.MonoidAlgebra.FaithfullyFlat
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Exactness of the diagonalizable-group functor

A short exact sequence `1 → L → M → N → 1` of commutative groups induces, contravariantly, a
short exact sequence of diagonalizable groups

```text
1 → D(N) → D(M) → D(L) → 1,
```

whose coordinate maps are the group-algebra maps `R[L] → R[M] → R[N]`. Over a nonzero
commutative base ring the converse holds as well, so `D` reflects exactness
(`TauCeti.DiagonalizableGroup.isShortExact_mapDomainBialgHom_iff`). Neither group needs to be
finitely generated, and there is no hypothesis on the characteristic: for instance, for `n ≥ 1`
the sequence `1 → μₙ → 𝔾ₘ → 𝔾ₘ → 1` given by the `n`-th power map is the image of
`0 → ℤ → ℤ → ℤ/n → 0`, so it is short exact also when `n` is divisible by the characteristic.

The inputs are the faithful flatness of `R[L] → R[M]` for injective `L → M`
(`TauCeti.MonoidAlgebra.faithfullyFlat_mapDomainRingHom_iff`) and the ideal-theoretic exactness of
group algebras (`TauCeti.MonoidAlgebra.map_ker_augmentation_eq_ker_mapDomainRingHom`).

## Main declarations

* `TauCeti.DiagonalizableGroup.isShortExact_mapDomainBialgHom`: exact character sequences give
  short exact sequences of diagonalizable groups.
* `TauCeti.DiagonalizableGroup.isShortExact_mapDomainBialgHom_iff`: the converse over a nonzero
  base ring.
* `TauCeti.DiagonalizableGroup.exists_faithfullyFlat_forall_ofConv_single_eq`: characters extend
  after a faithfully flat extension of the ring of values.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9.
-/

public section

open WithConv

namespace TauCeti.DiagonalizableGroup

universe u v w

variable (R : Type u) [CommRing R]
variable {L M N : Type v} [CommGroup L] [CommGroup M] [CommGroup N] (p : L →* M) (q : M →* N)

/-- The coordinate ring map of the diagonalizable-group morphism induced by `f` is
`MonoidAlgebra.mapDomainRingHom R f`. -/
private theorem ofHom_mapDomainBialgHom_toRingHom {A B : Type v} [CommGroup A] [CommGroup B]
    (f : A →* B) :
    (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f)).hom.toAlgHom.toRingHom =
      MonoidAlgebra.mapDomainRingHom R f := by
  rw [_root_.CommHopfAlgCat.hom_ofHom, AlgHom.toRingHom_eq_coe,
    MonoidAlgebra.mapDomainBialgHom_toRingHom]

/-- A short exact sequence `1 → L → M → N → 1` of commutative groups induces a short exact
sequence `1 → D(N) → D(M) → D(L) → 1` of diagonalizable groups over every commutative ring. -/
theorem isShortExact_mapDomainBialgHom (hp : Function.Injective p)
    (hq : Function.Surjective q) (hpq : p.range = q.ker) :
    CommHopfAlgCat.IsShortExact (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p))
      (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R q)) where
  faithfullyFlat := by
    rw [ofHom_mapDomainBialgHom_toRingHom]
    exact MonoidAlgebra.faithfullyFlat_mapDomainRingHom_of_injective R p hp
  surjective := by
    rw [_root_.CommHopfAlgCat.hom_ofHom]
    exact MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R hq
  ker_eq := by
    rw [kernelHopfIdeal_mapDomainBialgHom_toIdeal_of_range_eq_ker R p q hpq,
      ofHom_mapDomainBialgHom_toRingHom]

/-- Over a nonzero commutative ring, the diagonalizable groups `D(N) → D(M) → D(L)` form a short
exact sequence exactly when `1 → L → M → N → 1` is a short exact sequence of commutative
groups. -/
@[simp]
theorem isShortExact_mapDomainBialgHom_iff [Nontrivial R] :
    CommHopfAlgCat.IsShortExact (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p))
        (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R q)) ↔
      Function.Injective p ∧ Function.Surjective q ∧ p.range = q.ker := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hp, hq, hpq⟩ ↦ isShortExact_mapDomainBialgHom R p q hp hq hpq⟩
  · have hp := h.faithfullyFlat
    rw [ofHom_mapDomainBialgHom_toRingHom] at hp
    exact (MonoidAlgebra.faithfullyFlat_mapDomainRingHom_iff R p).mp hp
  · intro n
    obtain ⟨x, hx⟩ := h.surjective (MonoidAlgebra.single n 1)
    refine Finsupp.mem_range_of_mapDomain_ne_zero (x := x.coeff) (b := n) ?_
    have hc := congrArg (fun y : MonoidAlgebra R N ↦ y.coeff n) hx
    simp only [CategoryTheory.ConcreteCategory.hom_ofHom,
      MonoidAlgebra.coeff_mapDomainBialgHom_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hc
    exact hc ▸ one_ne_zero
  · have hker := h.ker_eq
    rw [ofHom_mapDomainBialgHom_toRingHom, kernelHopfIdeal_mapDomainBialgHom_toIdeal] at hker
    ext m
    rw [MonoidHom.mem_ker, ← MonoidAlgebra.single_sub_one_mem_ker_mapDomainRingHom_iff R, hker,
      MonoidAlgebra.single_sub_one_mem_ker_mapDomainRingHom_iff, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]

/-- **Characters extend after a faithfully flat extension.** Let `p : Y →* X` be an injective
homomorphism of commutative groups. A character `χ : Y →* Rˣ`, that is, a rational point of `D(Y)`,
need not extend to `X`. It extends to a point `t` of `D(X)` with values in a faithfully flat
extension of `R`, or of a given `R`-algebra `A`. -/
theorem exists_faithfullyFlat_forall_ofConv_single_eq {R : Type u} [CommRing R] {X Y : Type v}
    [CommGroup X] [CommGroup Y] {p : Y →* X} (hp : Function.Injective p) (χ : Y →* Rˣ)
    (A : Type w) [CommRing A] [Algebra R A] :
    ∃ (B : Type (max u v w)) (_ : CommRing B) (_ : Algebra R B) (i : A →ₐ[R] B)
      (t : WithConv (MonoidAlgebra R X →ₐ[R] B)), i.toRingHom.FaithfullyFlat ∧
        ∀ y, t.ofConv (.single (p y) 1) = algebraMap R B (χ y) := by
  have hf := (isShortExact_mapDomainBialgHom R p (QuotientGroup.mk' p.range) hp
      (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).symm).faithfullyFlat
  obtain ⟨B, _, _, i, t, hi, ht⟩ := CommHopfAlgCat.exists_faithfullyFlat_mapDomain_eq_mapValue _ hf
    (AlgHom.mapValue (Algebra.ofId R A) ((pointsMulEquiv (R := R)).symm χ))
  refine ⟨B, inferInstance, inferInstance, i, t, hi, fun y ↦ ?_⟩
  simpa using congr(($ht).ofConv (.single y 1))

end TauCeti.DiagonalizableGroup
