/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.Coalgebra.Subcomodule.PointsAction
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Unipotent points and right translation

Let `G` be an affine group over a field `k` with coordinate Hopf algebra `H`, and let `g` be a
`k`-valued point of `G`. The point is unipotent (`TauCeti.HopfAlgebra.IsUnipotentPoint`) when it
acts unipotently on every finite-dimensional representation. It is locally unipotent when every
function on `G` is killed by a power of `ρ_g - 1`, where `ρ_g` is right translation by `g`. This
file proves that the two conditions are equivalent. So the logarithm
`TauCeti.HopfAlgebra.logPoint`, which is defined for locally unipotent points, is defined for every
unipotent point.

## Main results

In the namespace `TauCeti.HopfAlgebra`:

* `IsUnipotentPoint.isNilpotent_endOfPoint_sub_one`: a unipotent point acts
  unipotently on every finite free comodule, in every universe.
* `isUnipotentPoint_of_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`:
  a locally unipotent point is unipotent, over every commutative ring.
* `isUnipotentPoint_iff_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`:
  over a field, the two conditions are equivalent.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.
-/

public section

open TensorProduct WithConv

namespace TauCeti

universe u v w x

namespace HopfAlgebra

variable {k : Type u} {H : Type v}

/-- **A unipotent point acts unipotently on every finite free comodule**, also when the comodule is
not in the universe of the base ring. -/
theorem IsUnipotentPoint.isNilpotent_endOfPoint_sub_one [CommRing k] [Ring H]
    [_root_.HopfAlgebra k H] {K : Type x} [CommRing K] [Algebra k K] {g : WithConv (H →ₐ[k] K)}
    (hg : IsUnipotentPoint g) (M : Type w) [AddCommGroup M] [Module k M] [Module.Free k M]
    [Module.Finite k M] [Comodule k H M] :
    IsNilpotent (Comodule.endOfPoint M g.ofConv - 1) := by
  -- Transport the coaction along a basis to `Fin n → k`, in the universe of `k`.
  let e := (Module.Free.chooseBasis k M).equivFun.trans
    (LinearEquiv.funCongrLeft k k (Fintype.equivFin _).symm)
  let : Comodule k H (Fin (Fintype.card (Module.Free.ChooseBasisIndex k M)) → k) :=
    Comodule.Transport e
  obtain ⟨n, hn⟩ := (isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one g).1 hg
    (FGComoduleCat.of (R := k) (C := H) (Fin (Fintype.card (Module.Free.ChooseBasisIndex k M)) → k))
  let f : Comodule.Hom k H (Fin (Fintype.card (Module.Free.ChooseBasisIndex k M)) → k) M :=
    Comodule.transportInvHom e
  refine ⟨n, LinearMap.ext fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, f.toLinearMap.baseChange K y = z :=
    LinearMap.baseChange_surjective _
      ((Comodule.transportInvHom_toLinearMap (R := k) (C := H) e).symm ▸ e.symm.surjective) z
  rw [← Module.End.map_pow_sub_one_apply (f.toLinearMap.baseChange K)
    (fun x ↦ LinearMap.congr_fun (Comodule.baseChange_comp_endOfPoint f g.ofConv) x) n y]
  exact (congrArg _ (LinearMap.congr_fun hn y)).trans (map_zero _)

/-- **A locally unipotent point is unipotent**, over every commutative ring: if every function is
killed by a power of `ρ_g - 1`, then `g` acts unipotently on every finitely generated comodule. -/
theorem isUnipotentPoint_of_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero
    [CommRing k]
    [CommRing H] [_root_.HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)}
    (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0) :
    IsUnipotentPoint g := by
  rw [isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one]
  refine fun M ↦ (Comodule.isNilpotent_endOfPoint_sub_one_iff g).2
    (Module.End.isNilpotent_iff_of_finite.mpr fun m ↦ ?_)
  -- The coaction embeds `M` in `M ⊗ H` and intertwines the action of `g` with `id ⊗ ρ_g`.
  have h (y : M) : Comodule.coact (R := k) (C := H)
      (Comodule.basePointsRepresentation (H := H) M g y) =
        (rightTranslationAlgHom g).toLinearMap.lTensor M (Comodule.coact y) := by
    rw [Comodule.basePointsRepresentation_apply_eq_tensorComponent,
      ← Comodule.coactComponent_apply, Comodule.coact_coactComponent]
    congr 2
    ext x
    simp [rightTranslationAlgHom_apply_eq_tensorComponent]
  obtain ⟨n, hn⟩ := LinearMap.exists_pow_lTensor_sub_one_apply_eq_zero M hg
    (Comodule.coact (R := k) (C := H) m)
  exact ⟨n, Comodule.coact_injective (R := k) (C := H) (by
    rw [Module.End.map_pow_sub_one_apply _ h, hn, map_zero])⟩

/-- **Over a field, a point is unipotent exactly when it is locally unipotent**: it acts
unipotently on every finite-dimensional representation if and only if every function on the group
is killed by a power of `ρ_g - 1`, where `ρ_g` is right translation by `g`. -/
theorem isUnipotentPoint_iff_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero
    [Field k]
    [CommRing H] [_root_.HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)} :
    IsUnipotentPoint g ↔
      ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0 := by
  refine ⟨fun hg x ↦ ?_, 
    isUnipotentPoint_of_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero⟩
  obtain ⟨n, hn⟩ := Comodule.exists_pow_endOfPoint_sub_one_apply_eq_zero_of_forall_finite
    (M := H) g.ofConv (fun N hN ↦
      have : Module.Finite k N := hN
      hg.isNilpotent_endOfPoint_sub_one N) (1 ⊗ₜ[k] x)
  have h : TensorProduct.lid k H (((Comodule.endOfPoint H g.ofConv - 1) ^ n) (1 ⊗ₜ[k] x)) =
      ((Comodule.basePointsRepresentation (H := H) H g - 1) ^ n)
        (TensorProduct.lid k H (1 ⊗ₜ[k] x)) :=
    Module.End.map_pow_sub_one_apply (TensorProduct.lid k H)
      (Comodule.lid_endOfPoint (M := H) g) n _
  rw [hn, map_zero, TensorProduct.lid_tmul, one_smul,
    Comodule.basePointsRepresentation_self_eq_rightTranslationAlgHom] at h
  exact ⟨n, h.symm⟩

end HopfAlgebra

end TauCeti
