/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# A Borel subgroup realizing a prescribed base

Take a split maximal torus in a reductive group in characteristic zero. If the roots
of a root datum on the character lattice are the nonzero adjoint weights and the
normalizer realizes the reflections, every base is realized by a Borel containing
the given torus. The dynamic parabolic of the sum of the positive coroots has the
required positive roots.
-/

public section

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ} {ι Y : Type*} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- If the roots on the coordinate lattice of a split maximal torus are precisely the
nonzero adjoint weights and the reflections are realized by the normalizer, each base
determines a Borel containing that torus. The model identifies characters by the identity. -/
theorem exists_isBorelOver_rootModel (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (b : P.Base)
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (RootPairing.Equiv.reflection P i) ∈
        BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    ∃ B : HopfIdeal k H, B.IsBorelOver k H ∧ B ≤ T.definingIdeal ∧
      ∃ M : T.RootModel B b, M.characterEquiv = LinearEquiv.refl ℤ _ := by
  have : Algebra.Smooth k H := hH.smooth
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  have := b.isReduced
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
  have hpos (α : ULift.{u} (Fin r) →₀ ℤ) :
      T.IsPositiveRoot B α ↔ ∃ i, b.IsPos i ∧ P.root i = α := by
    rw [T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ, hroots]
    constructor
    · rintro ⟨⟨i, hi⟩, hα⟩
      obtain rfl := Multiplicative.ofAdd.injective hi
      exact ⟨i, (hψ i).mp hα, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (hψ i).mpr hi⟩
  let M : T.RootModel B b := .ofWeylGroupEq hroots (isSimpleRoot_root_iff_mem_support hpos)
    (BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) hroots hrefl)
  exact ⟨B, hB.isBorelOver, hBT, M, RootModel.ofWeylGroupEq_characterEquiv _ _ _⟩

end TauCeti.SplitMaximalTorus
