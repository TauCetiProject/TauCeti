/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Borel subgroups and pinnings for the bases of a root datum

Let `T` be a split maximal torus of a reductive group over a field of characteristic zero. Every
base of its root datum consists of the simple roots of a Borel subgroup containing `T`: twice the
half sum of the positive coroots pairs positively with the positive roots, and its dynamic parabolic
subgroup is a Borel subgroup.

The definition of a root model (`TauCeti.SplitMaximalTorus.RootModel`) does not ask that the
subgroup which selects the simple roots is a Borel subgroup. By the above, `T` is the torus of a
pinning which has a root model for the same root datum, with the same identification of the weights
with the characters, and for any prescribed base.

## Main results

* `TauCeti.SplitMaximalTorus.exists_isBorelOver_forall_isSimpleRoot_iff_mem_support`: the
  Borel subgroup of a base.
* `TauCeti.SplitMaximalTorus.RootModel.exists_pinning_torus_eq`: the pinning of a root model and a
  base.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {r : ℕ} {ι : Type*}

/-- **Every base comes from a Borel subgroup.** Let `T` be a split maximal torus of a reductive
group whose roots are those of a root datum on the lattice `ℤ^r`. For every base `b` of the root
datum there is a Borel subgroup containing `T` whose simple roots are those of `b`. -/
theorem exists_isBorelOver_forall_isSimpleRoot_iff_mem_support [Finite ι] {Y : Type*}
    [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (b : P.Base)
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i)) :
    ∃ B : HopfIdeal k H, B.IsBorelOver k H ∧ B ≤ T.definingIdeal ∧
      ∀ i, T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support := by
  have := b.isReduced
  have : Algebra.Smooth k H := hH.smooth
  let ψ := P.twoWeylCocharacter b
  let B := Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)
  have hB : B.IsBorel k H := T.isBorel_parabolicDefiningHopfIdeal_cocharacter hH <| by
    rw [hroots]
    rintro _ ⟨i, rfl⟩
    exact P.pairing_ofAdd_root_twoWeylCocharacter_ne_zero b i
  have hBT : B ≤ T.definingIdeal :=
    (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
      (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)
  have hψ (i : ι) : 0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ↔ b.IsPos i :=
    (P.pairing_ofAdd_root_twoWeylCocharacter_nonneg_iff b i).trans (mem_posRoots P b i)
  refine ⟨B, hB.isBorelOver, hBT, isSimpleRoot_root_iff_mem_support fun α ↦ ?_⟩
  rw [T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ, hroots]
  constructor
  · rintro ⟨⟨i, hi⟩, hα⟩
    obtain rfl := Multiplicative.ofAdd.injective hi
    exact ⟨i, (hψ i).mp hα, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, (hψ i).mpr hi⟩

/-- **A split maximal torus with a root model is the torus of a pinning.** For every base `c` of the
root datum the pinning can be chosen to have a root model for `c` with the same identification of
the weights with the characters. -/
theorem RootModel.exists_pinning_torus_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} {b : P.Base} {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    [Algebra.Smooth k H] {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (M : T.RootModel B b)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (c : P.Base) :
    ∃ (p : Pinning k H r) (N : p.torus.RootModel p.borel c),
      p.torus = T ∧ N.characterEquiv = M.characterEquiv := by
  classical
  have := M.finite_index
  obtain ⟨B', hB', hT, hs⟩ := T.exists_isBorelOver_forall_isSimpleRoot_iff_mem_support hH
    (c.map (P.equivMapDual (.refl ι) M.characterEquiv))
    (by simpa only [RootPairing.mapDual_root_apply, _root_.Equiv.refl_symm,
      _root_.Equiv.refl_apply] using M.range_root_eq.symm)
  obtain ⟨p, rfl, rfl⟩ := T.exists_pinning hH hB' hT
  exact ⟨p, { M with isSimpleRoot_root_iff := fun i ↦ by simpa using hs i }, rfl, rfl⟩

end TauCeti.SplitMaximalTorus
