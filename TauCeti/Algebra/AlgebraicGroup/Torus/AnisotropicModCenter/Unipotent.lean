/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Reductive.JacobsonMorozov
import TauCeti.Algebra.AlgebraicGroup.Representation.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.GroupTheory.OrderOfElement.InfiniteOrder

/-!
# Anisotropic groups and unipotent points

Let `G` be a connected affine group of finite type over a field `k` of characteristic zero. If
`G(k)` has no unipotent element other than `1`, then every cocharacter `𝔾ₘ → G` over `k` is central.
Indeed a cocharacter `λ` that is not central has a weight vector `d` of weight `m ≠ 0` in `Lie(G)`.
The point `λ(2)` multiplies `d` by `2 ^ m`, which is not a root of unity, so `d` is nilpotent, and
`exp d` is a unipotent element of `G(k)` other than `1`.

For reductive `G` the converse holds: by the Jacobson–Morozov theorem, a unipotent element of `G(k)`
other than `1` lies in the image of a homomorphism `SL₂ → G` which is not trivial, and the image of
the diagonal torus of `SL₂` is not central. So a connected reductive group over `k` is anisotropic
modulo its centre if and only if `1` is the only unipotent element of `G(k)`. The converse fails for
groups that are not reductive, such as `𝔾ₐ`.

## Main results

* `BialgHom.isAnisotropicModCenter_id_of_forall_isUnipotentPoint_eq_one`: a connected group without
  nontrivial rational unipotent elements is anisotropic modulo its centre.
* `TauCeti.reductiveCommHopfAlgProperty.
    isAnisotropicModCenter_id_iff_forall_isUnipotentPoint_eq_one`:
  the equivalence for reductive groups.

## References

* A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §8.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Theorem 5.8.
-/

public section

open TauCeti TauCeti.HopfAlgebra WithConv

universe u

variable {k : Type u} [Field k] [CharZero k]

/-- **Groups without rational unipotent elements are anisotropic modulo the centre.** If `1` is the
only unipotent rational point of a connected affine group of finite type over a field of
characteristic zero, then every cocharacter of the group is central. -/
theorem BialgHom.isAnisotropicModCenter_id_of_forall_isUnipotentPoint_eq_one
    {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    (h : ∀ u : WithConv (H →ₐ[k] k), IsUnipotentPoint u → u = 1) :
    (BialgHom.id k H).IsAnisotropicModCenter := by
  refine BialgHom.isAnisotropicModCenter_iff.2 fun l ↦ ?_
  rw [BialgHom.comp_id]
  let := Derivation.adjointComodule (R := k) (H := H)
  let V := Module.Dual k (Bialgebra.CotangentSpace k H)
  let t : kˣ := Units.mk0 2 two_ne_zero
  have ht : ¬IsOfFinOrder t := by
    rw [← Units.isOfFinOrder_val, Units.val_mk0]
    exact not_isOfFinOrder_ofNat
  refine l.isCentralPoint_of_forall_basePointsAdjointLieEquiv_eq_self t
    (injective_zpow_iff_not_isOfFinOrder.2 ht) fun x ↦ ?_
  -- It suffices to show that `l(2)` fixes every weight vector `x` of `Lie(G)`.
  have hx : x ∈ ⨆ n, l.cocharacterWeightSpace V n :=
    l.iSup_cocharacterWeightSpace_eq_top V ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mem m x hx =>
    have hg := l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t hx
    rw [Derivation.basePointsAdjointLieEquiv_apply, hg]
    obtain rfl | hm := eq_or_ne m 0
    · simp
    -- If the weight is not `0`, then `x` is nilpotent, hence `0`.
    obtain ⟨d, rfl⟩ := Derivation.cotangentDualLieEquiv.symm.surjective x
    replace hg := (Derivation.basePointsRepresentation_cotangentDualLieEquiv_symm _ d).symm.trans hg
    rw [← map_smul] at hg
    have hd : d = 0 := forall_isUnipotentPoint_eq_one_iff.1 h d <|
      Derivation.exists_iterate_leftInvariantDerivation_eq_zero_of_adDerivation_eq_smul
        (mt Units.isOfFinOrder_val.1 (isOfFinOrder_zpow_iff.not.2 (not_or_intro ht hm)))
        (Derivation.cotangentDualLieEquiv.symm.injective hg)
    simp [hd]

namespace TauCeti.reductiveCommHopfAlgProperty

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A reductive group is anisotropic modulo its centre exactly when it has no nontrivial rational
unipotent elements.** For a connected reductive group `G` over a field `k` of characteristic zero,
every cocharacter of `G` over `k` is central if and only if `1` is the only unipotent element of
`G(k)`. -/
theorem isAnisotropicModCenter_id_iff_forall_isUnipotentPoint_eq_one
    (hH : reductiveCommHopfAlgProperty k H) :
    (BialgHom.id k H).IsAnisotropicModCenter ↔
      ∀ u : WithConv (H →ₐ[k] k), IsUnipotentPoint u → u = 1 := by
  have := hH.geometricallyConnected.connectedSpace
  refine ⟨fun h ↦ forall_isUnipotentPoint_eq_one_iff.2 fun e he ↦ ?_,
    BialgHom.isAnisotropicModCenter_id_of_forall_isUnipotentPoint_eq_one⟩
  by_contra he0
  obtain ⟨_, _, t⟩ := hH.exists_isSl2Triple_iff.2 ⟨he, he0⟩
  exact t.not_isCentralPoint_cocharacter (by
    simpa using BialgHom.isAnisotropicModCenter_iff.1 h t.cocharacter)

end TauCeti.reductiveCommHopfAlgProperty
