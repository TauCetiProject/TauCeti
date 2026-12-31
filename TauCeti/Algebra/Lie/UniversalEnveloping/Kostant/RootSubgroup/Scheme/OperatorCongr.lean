/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.LinearMap

/-!
# Changing the Lie-algebra presentation of a represented toral closure

The Kostant exponential on a fixed integral lattice depends only on the rational operator
acting on it. Consequently, two actions of possibly different Lie algebras whose root operators
match up to a bijection of root indices and whose weight-torus coordinate maps have the same
kernel (for instance, when one weight family is pushed forward from the other along an injective
map of character lattices) define the same integral closed subgroup of `GLₙ`. This permits
replacing a Serre presentation or reindexing simple nodes on a pinned Lie algebra without changing
the represented group scheme, including its nonreduced fibres.

The root operators need only match up to signs
(`kostantToralDefiningIdeal_eq_of_operator_eq_units_smul`): the operator `-X` has the same root
subgroup as `X`, with the opposite parameter. This covers a twist by the Chevalley involution.

If a root operator is the multiple `z • X` of another one, its exponential matrix at a point is the
`z`-th power of that of `X` (`kostantRootSubgroupMatrix_eq_zpow_of_operator_eq_zsmul`). At the
universal point of `𝔾ₐ` this says that the coordinate map of `z • X` kills every function that the
coordinate map of `X` kills (`ker_kostantRootSubgroupCoordinateMap_le_of_operator_eq_zsmul`). For a
sign `z` the two kernels agree, and since the toral defining ideal is the largest Hopf ideal in the
common kernel of the root and torus coordinate maps, the ideals agree. For equal operators the
coordinate maps themselves agree (`kostantRootSubgroupCoordinateMap_eq_of_operator_eq`), which gives
the equality of matrices `kostantRootSubgroupMatrix_eq_of_operator_eq`. No faithfulness,
field-valued point generation, or specialization equality is assumed.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 2 and 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

open WithConv

namespace TauCeti.UniversalEnvelopingAlgebra

variable {L L' : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing L'] [LieAlgebra ℚ L']
  {I I' : Type*} {κ κ' : Type} {V : Type} [AddCommGroup V] [Module ℚ V]
  (e : I → L) (h : κ → L)
  (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
  (M : AddSubgroup V)
  (hM : ∀ u ∈ kostantForm e h, ∀ m ∈ M, ρ u m ∈ M)
  {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
  (e' : I' → L') (h' : κ' → L')
  (ρ' : _root_.UniversalEnvelopingAlgebra ℚ L' →ₐ[ℚ] Module.End ℚ V)
  (hM' : ∀ u ∈ kostantForm e' h', ∀ m ∈ M, ρ' u m ∈ M)

/-- Equality of rational root operators gives the same exponential matrix over every
commutative value ring, not just over the rational field. -/
theorem kostantRootSubgroupMatrix_eq_of_operator_eq
    (i : I) (i' : I')
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hnil' : IsNilpotent (ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i'))))
    (hop : ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) =
      ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i')))
    {A : Type*} [CommRing A]
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra ℤ →ₐ[ℤ] A)) :
    kostantRootSubgroupMatrix e h ρ M hM i hnil b q =
      kostantRootSubgroupMatrix e' h' ρ' M hM' i' hnil' b q := by
  rw [← pointsMulEquiv_kostantRootSubgroupCoordinateMap,
    kostantRootSubgroupCoordinateMap_eq_of_operator_eq e h ρ M hM b e' h' ρ' hM'
      i i' hnil hnil' hop,
    pointsMulEquiv_kostantRootSubgroupCoordinateMap]

/-- If a root operator is an integer multiple `z` of another one, then its exponential matrix at a
point is the `z`-th power of the other exponential matrix at that point. The Lie algebras may be
different; the lattice and its basis are fixed. -/
theorem kostantRootSubgroupMatrix_eq_zpow_of_operator_eq_zsmul (z : ℤ)
    (i : I) (i' : I')
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hnil' : IsNilpotent (ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i'))))
    (hop : ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) =
      z • ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i')))
    {A : Type*} [CommRing A]
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra ℤ →ₐ[ℤ] A)) :
    kostantRootSubgroupMatrix e h ρ M hM i hnil b q =
      kostantRootSubgroupMatrix e' h' ρ' M hM' i' hnil' b q ^ z := by
  rw [← map_zpow, kostantRootSubgroupMatrix_def, kostantRootSubgroupMatrix_def,
    MonoidHom.comp_apply, MonoidHom.comp_apply]
  congr 1
  apply Units.ext
  rw [kostantRootSubgroupPoints_val, kostantRootSubgroupPoints_val, map_zpow, toAdd_zpow,
    zsmul_eq_mul, ← baseChangeExp_zsmul z M _ fun _ => hnil']
  exact baseChangeExp_congr hop M _ _ _

/-- If a root operator is an integer multiple of another one, then its coordinate map kills every
function that the coordinate map of the other one kills. -/
theorem ker_kostantRootSubgroupCoordinateMap_le_of_operator_eq_zsmul (z : ℤ)
    (i : I) (i' : I')
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hnil' : IsNilpotent (ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i'))))
    (hop : ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) =
      z • ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i'))) :
    RingHom.ker
        (kostantRootSubgroupCoordinateMap e' h' ρ' M hM' i' hnil' b).hom.toAlgHom.toRingHom ≤
      RingHom.ker
        (kostantRootSubgroupCoordinateMap e h ρ M hM i hnil b).hom.toAlgHom.toRingHom := by
  -- At every point `q` of `𝔾ₐ`, the first coordinate map is the second one at the power `q ^ z`.
  have key {A : Type} [CommRing A] [hA : Algebra ℤ A]
      (q : WithConv (AdditiveGroup.coordinateHopfAlgebra ℤ →ₐ[ℤ] A)) :
      toConv (q.ofConv.comp (kostantRootSubgroupCoordinateMap e h ρ M hM i hnil b).hom.toAlgHom) =
        toConv ((q ^ z).ofConv.comp
          (kostantRootSubgroupCoordinateMap e' h' ρ' M hM' i' hnil' b).hom.toAlgHom) := by
    obtain rfl : hA = Ring.toIntAlgebra A := Subsingleton.elim _ _
    apply (GeneralLinear.pointsMulEquiv (R := ℤ) n).injective
    rw [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
      pointsMulEquiv_kostantRootSubgroupCoordinateMap,
      pointsMulEquiv_kostantRootSubgroupCoordinateMap, map_zpow,
      kostantRootSubgroupMatrix_eq_zpow_of_operator_eq_zsmul e h ρ M hM b e' h' ρ' hM' z i i'
        hnil hnil' hop]
  intro x hx
  -- Take `q` to be the universal point, the identity of the coordinate algebra.
  have h' := DFunLike.congr_fun (congrArg ofConv (key (toConv (AlgHom.id ℤ _)))) x
  simp only [AlgHom.toRingHom_eq_coe, RingHom.mem_ker, RingHom.coe_coe] at hx ⊢
  rwa [ofConv_toConv, ofConv_toConv, ofConv_toConv, AlgHom.id_comp, AlgHom.comp_apply, hx,
    map_zero] at h'

/-- Two presentations on the same lattice whose root operators match up to signs along a bijection
`σ : I ≃ I'` and whose weight-torus coordinate maps have the same kernel define the same integral
toral closure, even if their Lie algebras, root index sets, or character lattices differ. -/
theorem kostantToralDefiningIdeal_eq_of_operator_eq_units_smul
    [Finite κ] [Finite κ'] (σ : I ≃ I') (u : I → ℤˣ)
    (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hnil' : ∀ i', IsNilpotent (ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i'))))
    (wt : Fin n → κ → ℤ) (wt' : Fin n → κ' → ℤ)
    (hop : ∀ i, ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) =
      (u i : ℤ) • ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' (σ i))))
    (htorus :
      RingHom.ker
          (GeneralLinear.weightTorusCoordinateMap (R := ℤ) wt).hom.toAlgHom.toRingHom =
        RingHom.ker
          (GeneralLinear.weightTorusCoordinateMap (R := ℤ) wt').hom.toAlgHom.toRingHom) :
    kostantToralDefiningIdeal e h ρ M hM hnil b wt =
      kostantToralDefiningIdeal e' h' ρ' M hM' hnil' b wt' := by
  have hop' (i : I) : ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' (σ i))) =
      (u i : ℤ) • ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) := by
    rw [hop i, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  apply le_antisymm <;> rw [le_kostantToralDefiningIdeal_iff]
  · refine ⟨fun i' => ?_,
      htorus ▸ kostantToralDefiningIdeal_toIdeal_le_torus_ker e h ρ M hM hnil b wt⟩
    obtain ⟨i, rfl⟩ := σ.surjective i'
    exact (kostantToralDefiningIdeal_toIdeal_le_root_ker e h ρ M hM hnil b wt i).trans
      (ker_kostantRootSubgroupCoordinateMap_le_of_operator_eq_zsmul e' h' ρ' M hM' b e h ρ hM
        (u i) (σ i) i (hnil' (σ i)) (hnil i) (hop' i))
  · refine ⟨fun i => ?_,
      htorus.symm ▸ kostantToralDefiningIdeal_toIdeal_le_torus_ker e' h' ρ' M hM' hnil' b wt'⟩
    exact (kostantToralDefiningIdeal_toIdeal_le_root_ker e' h' ρ' M hM' hnil' b wt' (σ i)).trans
      (ker_kostantRootSubgroupCoordinateMap_le_of_operator_eq_zsmul e h ρ M hM b e' h' ρ' hM'
        (u i) i (σ i) (hnil i) (hnil' (σ i)) (hop i))

/-- Two presentations on the same lattice whose root operators match along a bijection `σ : I ≃ I'`
and whose weight-torus coordinate maps have the same kernel define the same integral toral closure,
even if their Lie algebras, root index sets, or character lattices differ. -/
theorem kostantToralDefiningIdeal_eq_of_operator_equiv
    [Finite κ] [Finite κ'] (σ : I ≃ I')
    (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hnil' : ∀ i', IsNilpotent (ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i'))))
    (wt : Fin n → κ → ℤ) (wt' : Fin n → κ' → ℤ)
    (hop : ∀ i, ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) =
      ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' (σ i))))
    (htorus :
      RingHom.ker
          (GeneralLinear.weightTorusCoordinateMap (R := ℤ) wt).hom.toAlgHom.toRingHom =
        RingHom.ker
          (GeneralLinear.weightTorusCoordinateMap (R := ℤ) wt').hom.toAlgHom.toRingHom) :
    kostantToralDefiningIdeal e h ρ M hM hnil b wt =
      kostantToralDefiningIdeal e' h' ρ' M hM' hnil' b wt' :=
  kostantToralDefiningIdeal_eq_of_operator_eq_units_smul e h ρ M hM b e' h' ρ' hM' σ 1 hnil hnil'
    wt wt' (fun i => by simpa using hop i) htorus

/-- Companion to `kostantToralDefiningIdeal_eq_of_operator_equiv` when the weight family `wt` is
pushed forward from `wt'` along an injective linear map of character lattices. -/
theorem kostantToralDefiningIdeal_eq_of_operator_equiv_linearMap
    [Finite κ] [Finite κ'] (σ : I ≃ I')
    (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hnil' : ∀ i', IsNilpotent (ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i'))))
    (wt : Fin n → κ → ℤ) (wt' : Fin n → κ' → ℤ)
    (hop : ∀ i, ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) =
      ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' (σ i))))
    {f : (κ' → ℤ) →ₗ[ℤ] (κ → ℤ)} (hf : Function.Injective f)
    (hwt : wt = fun j => f (wt' j)) :
    kostantToralDefiningIdeal e h ρ M hM hnil b wt =
      kostantToralDefiningIdeal e' h' ρ' M hM' hnil' b wt' := by
  refine kostantToralDefiningIdeal_eq_of_operator_equiv e h ρ M hM b e' h' ρ' hM' σ hnil hnil'
    wt wt' hop ?_
  rw [hwt]
  exact GeneralLinear.ker_weightTorusCoordinateMap_linearMap hf wt'

/-- Two presentations with the same numbered root operators on the same lattice and the same
weight torus define the same integral toral closure, even if their Lie algebras differ. -/
theorem kostantToralDefiningIdeal_eq_of_operator_eq
    [Finite κ] (e' : I → L') (h' : κ → L')
    (hM' : ∀ u ∈ kostantForm e' h', ∀ m ∈ M, ρ' u m ∈ M)
    (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hnil' : ∀ i, IsNilpotent (ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i))))
    (wt : Fin n → κ → ℤ)
    (hop : ∀ i, ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) =
      ρ' (_root_.UniversalEnvelopingAlgebra.ι ℚ (e' i))) :
    kostantToralDefiningIdeal e h ρ M hM hnil b wt =
      kostantToralDefiningIdeal e' h' ρ' M hM' hnil' b wt :=
  kostantToralDefiningIdeal_eq_of_operator_equiv e h ρ M hM b e' h' ρ' hM' (Equiv.refl I)
    hnil hnil' wt wt hop rfl

end TauCeti.UniversalEnvelopingAlgebra
