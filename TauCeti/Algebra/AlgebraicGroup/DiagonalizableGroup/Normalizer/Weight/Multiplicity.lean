/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.RealCoweight
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Multiplicity
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence

/-!
# Weight multiplicities recognize cocharacters of a maximal torus

Let `G = Spec H` be a smooth affine group of finite type over an algebraically closed field `k` of
any characteristic, and let `T = D(X)` be a maximal torus of `G`, given by a surjective bialgebra
morphism `π : H → k[X]`, with Weyl group `W = BialgHom.weylGroup π hπ` acting on `X`. Two
cocharacters `ψ` and `ψ'` of `T` have the same weight multiplicities on every finite-dimensional
representation of `G` exactly when they are conjugate under `W`
(`BialgHom.forall_finrank_cocharacterWeightSpace_cocharacter_eq_iff`).

So the conjugacy classes of cocharacters of `G` are the Weyl orbits of cocharacters of `T`: every
cocharacter of `G` is conjugate to one of `T` (`BialgHom.exists_conjCocharacter_cocharacter_eq`),
and two cocharacters of `T` are conjugate in `G` exactly when they are conjugate under `W`
(`BialgHom.exists_conjCocharacter_cocharacter_eq_iff`), because conjugate cocharacters have the same
weight multiplicities.

The same recognition holds for real coweights `ν : X → ℝ` that are geometric, that is with `2 ν(χ)`
an integer for every `χ` (`AddMonoidHom.IsGeometric`; by
`AddMonoidHom.isGeometric_iff_forall_weightSpace_ne_bot` it is enough to check the weights of the
finite-dimensional representations of `G`), and their weight multiplicity functions
`TauCeti.DiagonalizableGroup.realWeightMultiplicity`
(`BialgHom.forall_realWeightMultiplicity_eq_iff`). All representations are needed: for `Spin₈`, the
points `½(1, 1, 1, 1)` and `½(1, 1, 1, -1)` have the same multiplicities on the vector
representation, but they are not conjugate under the Weyl group and a half-spin representation
separates them. The group `G` need not be connected or reductive. Smoothness is stated as
`IsReduced H`, which is equivalent over an algebraically closed field.

## Outline of the proof

Let `V` be a faithful representation. If the multiplicities agree, some `g ∈ G(k)` carries the
weight filtration of `V` for `ψ'` onto the one for `ψ` (`BialgHom.exists_map_weightFiltration_eq`),
so `g ψ' g⁻¹` and `ψ` have the same dynamic parabolic `P`. The maximal tori `T` and `g T g⁻¹` of `G`
both lie in `P`, so some `b ∈ P(k)` carries `g T g⁻¹` to `T`. Then `b g` normalizes `T`, and
`b g ψ' g⁻¹ b⁻¹` is a cocharacter of `T` with the same weight filtration as `ψ`. Two such
cocharacters are equal (`BialgHom.eq_of_forall_weightFiltration_cocharacter_eq`).

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields* (2023), arXiv:2311.15300, Proposition 10.2, for the recognition of real Satake parameters
  by weight multiplicities.
* J. S. Milne, *Algebraic Groups* (2017), §§13.d and 17.b, for dynamic parabolics and the
  conjugacy of maximal tori.
* R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984),
  Lemma 1.1.3, for the conjugacy classes of cocharacters as Weyl orbits.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup Module

namespace BialgHom

section RealWeight

variable {R H X : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [CommRing H]
  [HopfAlgebra R H] [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- **The weight multiplicity function of a real coweight is invariant under the Weyl group.** -/
theorem realWeightMultiplicity_comp_of_mem_weylGroup (V : Type*) [AddCommGroup V] [Module R V]
    [Comodule R H V] {w : MulAut X} (hw : w ∈ weylGroup π hπ) (ν : Additive X →+ ℝ) (i : ℤ) :
    realWeightMultiplicity V π (ν.comp (MonoidHom.toAdditive w.toMonoidHom)) i =
      realWeightMultiplicity V π ν i := by
  rw [realWeightMultiplicity_def, realWeightMultiplicity_def]
  refine finsum_eq_of_bijective w w.bijective fun χ ↦ ?_
  simp [finrank_weightSpace_apply_of_mem_weylGroup π hπ hw]

end RealWeight

section WeylGroup

universe u

variable {k X : Type u} [Field k] [IsAlgClosed k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced H] [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {hπ : Function.Surjective π}

/-- **Equal weight multiplicities imply conjugacy under the Weyl group.** If two cocharacters `ψ`
and `ψ'` of a maximal torus have the same weight multiplicities on every finite-dimensional
representation of `G`, then `ψ' ∘ w = ψ` for some `w` in the Weyl group. -/
theorem exists_mem_weylGroup_comp_eq
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    {ψ ψ' : X →* Multiplicative ℤ}
    (h : ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V] [Comodule k H V] (n : ℤ),
      finrank k ((π.cocharacter ψ).cocharacterWeightSpace V n) =
        finrank k ((π.cocharacter ψ').cocharacterWeightSpace V n)) :
    ∃ w ∈ weylGroup π hπ, ψ'.comp w.toMonoidHom = ψ := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  have := hV.finite
  set I := HopfIdeal.kerOfSurjective π hπ
  obtain ⟨g, hg⟩ := exists_map_weightFiltration_eq V h
  simp only [map_weightFiltration_basePointsRepresentation] at hg
  -- Both `T` and `g T g⁻¹` lie in the dynamic parabolic of `ψ`.
  have hle (ψ : X →* Multiplicative ℤ) : parabolicDefiningHopfIdeal (π.cocharacter ψ) ≤ I :=
    fun _ hx ↦ (HopfIdeal.mem_kerOfSurjective π hπ).mpr <| BialgHom.mem_ker_toAlgHom_toRingHom.mp <|
      π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ (HopfIdeal.mem_toIdeal.mpr hx)
  have hle' : parabolicDefiningHopfIdeal (π.cocharacter ψ) ≤ I.conjugate g := by
    rw [← hV.parabolicDefiningHopfIdeal_eq_of_forall_weightFiltration_eq hg,
      parabolicDefiningHopfIdeal_conjCocharacter]
    exact HopfIdeal.conjugate_mono g (hle ψ')
  obtain ⟨b, hb, hbI⟩ := (hT.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq hT hle'
    (hle ψ)
  have hb' : b ∈ parabolic k (π.cocharacter ψ) := by
    rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    exact hb
  let n : normalizerPoints π hπ := ⟨b * g, by
    rw [mem_normalizerPoints, HopfIdeal.conjugate_mul, hbI]⟩
  refine ⟨normalizerCharacterHom π hπ n⁻¹,
    (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mpr ⟨n⁻¹, rfl⟩,
    eq_of_forall_weightFiltration_cocharacter_eq hπ hV fun a ↦ ?_⟩
  rw [← conjCocharacter_cocharacter, ← conjCocharacter_conjCocharacter,
    ← map_weightFiltration_basePointsRepresentation, hg,
    map_weightFiltration_basePointsRepresentation_of_mem_parabolic _ V hb']

/-- **Weight multiplicities recognize the cocharacters of a maximal torus up to the Weyl group.**
Two cocharacters of a maximal torus have the same weight multiplicities on every finite-dimensional
representation of `G` exactly when they are conjugate under the Weyl group. -/
theorem forall_finrank_cocharacterWeightSpace_cocharacter_eq_iff
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    {ψ ψ' : X →* Multiplicative ℤ} :
    (∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V] [Comodule k H V] (n : ℤ),
      finrank k ((π.cocharacter ψ).cocharacterWeightSpace V n) =
        finrank k ((π.cocharacter ψ').cocharacterWeightSpace V n)) ↔
      ∃ w ∈ weylGroup π hπ, ψ'.comp w.toMonoidHom = ψ := by
  refine ⟨exists_mem_weylGroup_comp_eq hT, ?_⟩
  rintro ⟨w, hw, rfl⟩ V _ _ _ _ n
  obtain ⟨g, rfl⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp hw
  rw [← inv_inv g, ← conjCocharacter_cocharacter, finrank_cocharacterWeightSpace_conjCocharacter]

omit [IsReduced H] in
/-- **Every cocharacter is conjugate to a cocharacter of a given maximal torus**: its image is a
torus, which lies in a maximal torus, and the maximal tori are conjugate. The group need not be
connected or reduced. -/
theorem exists_conjCocharacter_cocharacter_eq
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (g : WithConv (H →ₐ[k] k)) (ψ : X →* Multiplicative ℤ),
      (π.cocharacter ψ).conjCocharacter g = l := by
  obtain ⟨J, hJ, hJT⟩ := HopfIdeal.exists_isMaximalTorus_le H
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (H := H) (CommHopfAlgCat.ofHom l))
  obtain ⟨g, rfl⟩ := hT.exists_conjugate_eq hJT
  obtain ⟨ψ, hψ⟩ := (exists_cocharacter_eq_iff hπ (l := l.conjCocharacter g⁻¹)).mpr fun x hx ↦ by
    have hx' : x ∈ (HopfIdeal.ker l).conjugate g⁻¹ :=
      (HopfIdeal.conjugate_le_iff_le_conjugate_inv _ _ g).mp hJ
        ((HopfIdeal.mem_kerOfSurjective π hπ).mpr hx)
    rw [conjCocharacter_apply]
    exact (HopfIdeal.mem_ker _).mp (HopfIdeal.mem_conjugate.mp hx')
  exact ⟨g, ψ, by rw [hψ, conjCocharacter_conjCocharacter, mul_inv_cancel, conjCocharacter_one]⟩

/-- **Fusion of cocharacters is controlled by the Weyl group**: two cocharacters of a maximal torus
are conjugate in `G` exactly when they are conjugate under the Weyl group. -/
theorem exists_conjCocharacter_cocharacter_eq_iff
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    {ψ ψ' : X →* Multiplicative ℤ} :
    (∃ g, (π.cocharacter ψ').conjCocharacter g = π.cocharacter ψ) ↔
      ∃ w ∈ weylGroup π hπ, ψ'.comp w.toMonoidHom = ψ := by
  refine ⟨fun ⟨g, hg⟩ ↦ exists_mem_weylGroup_comp_eq hT fun V _ _ _ _ n ↦ ?_, ?_⟩
  · rw [← hg, finrank_cocharacterWeightSpace_conjCocharacter]
  · rintro ⟨w, hw, rfl⟩
    exact ((isConjugationEquiv_self_iff hπ).mpr hw).exists_conjCocharacter_cocharacter_eq.imp
      fun g hg ↦ hg ψ'

/-- **Weight multiplicities recognize geometric real coweights up to the Weyl group.** Two geometric
real coweights `ν` and `ν'` of a maximal torus have the same weight multiplicity function on every
finite-dimensional representation of `G` exactly when they are conjugate under the Weyl group. -/
theorem forall_realWeightMultiplicity_eq_iff
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    {ν ν' : Additive X →+ ℝ} (hν : ν.IsGeometric) (hν' : ν'.IsGeometric) :
    (∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V] [Comodule k H V] (i : ℤ),
      realWeightMultiplicity V π ν i = realWeightMultiplicity V π ν' i) ↔
      ∃ w ∈ weylGroup π hπ, ν'.comp (MonoidHom.toAdditive w.toMonoidHom) = ν := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := AddMonoidHom.isGeometric_iff_exists_pairing.mp hν
    obtain ⟨ψ', hψ'⟩ := AddMonoidHom.isGeometric_iff_exists_pairing.mp hν'
    obtain ⟨w, hw, rfl⟩ := exists_mem_weylGroup_comp_eq hT (ψ := ψ) (ψ' := ψ') fun V _ _ _ _ n ↦ by
      rw [← realWeightMultiplicity_eq_finrank_cocharacterWeightSpace hψ, h,
        realWeightMultiplicity_eq_finrank_cocharacterWeightSpace hψ']
    refine ⟨w, hw, AddMonoidHom.ext fun χ ↦ mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_⟩
    exact (hψ' (w χ.toMul)).trans ((hψ χ.toMul).trans (by simp [pairing_def])).symm
  · rintro ⟨w, hw, rfl⟩ V _ _ _ _ i
    exact realWeightMultiplicity_comp_of_mem_weylGroup π hπ V hw ν' i

end WeylGroup

end BialgHom
