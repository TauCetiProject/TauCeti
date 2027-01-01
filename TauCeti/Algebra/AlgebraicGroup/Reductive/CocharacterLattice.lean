/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
public import TauCeti.Algebra.Lie.TraceForm.CocharacterLattice
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# The cocharacter lattice in the Lie algebra of a reductive group

Let `G` be a connected reductive group over a field of characteristic zero, and let `T` be a split
maximal torus of `G`. The derivatives at `1` of the cocharacters of `T`
(`BialgHom.cocharacterTangent`) form a cocharacter lattice of `Lie G` in the sense of
`TauCeti.IsCocharacterLattice`. Over a field of characteristic `p` this fails if `T ≠ 1`, since the
derivative of the `p`-th power of a cocharacter is zero.

## Main results

* `TauCeti.SplitMaximalTorus.isCocharacterLattice_cocharacterTangent`: the cocharacter lattice of a
  split maximal torus of a connected reductive group in characteristic zero.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§8.17 and 13.18.
-/

public section

open LieAlgebra Module

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- **The cocharacter lattice of a reductive group.** Let `G` be connected reductive over a
field of characteristic zero. The derivatives of the cocharacters of a split maximal torus form a
cocharacter lattice of the Lie algebra of `G`. -/
theorem isCocharacterLattice_cocharacterTangent
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) :
    IsCocharacterLattice k
      (BialgHom.cocharacterTangent (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom) := by
  let X := ULift.{u} (Fin r) →₀ ℤ
  let π : H →ₐc[k] MonoidAlgebra k (Multiplicative X) := T.coordinateMap.hom
  -- Work in the dual of the cotangent space, where the root spaces are defined.
  let d : Dual ℤ X →+ Dual k (Bialgebra.CotangentSpace k H) :=
    (BialgHom.tangentVector π).toAddMonoidHom.comp
      (LinearMap.compRight ℤ (Algebra.linearMap ℤ k)).toAddMonoidHom
  have hd_apply (y) : d y = BialgHom.tangentVector π (Algebra.linearMap ℤ k ∘ₗ y) := rfl
  let W (x : X) := Derivation.adjointWeightSpace π (Multiplicative.ofAdd x)
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let _ : DecidableEq (Multiplicative X) := Classical.decEq _
  have htop : ⨆ x, W x = ⊤ := (Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top
  have hW (x : X) : W x ≤ ⨅ y, (ad k _ (d y)).eigenspace ((y x : ℤ) : k) :=
    le_iInf fun y v hv ↦ End.mem_eigenspace_iff.mpr <| by
      rw [ad_apply, hd_apply, BialgHom.lie_tangentVector π _ hv, LinearMap.comp_apply,
        Algebra.linearMap_apply, eq_intCast]
  have hinj : Function.Injective fun (x : X) (y : Dual ℤ X) ↦ ((y x : ℤ) : k) := fun x x' h ↦
    (Module.forall_dual_apply_eq_zero_iff ℤ (x - x')).mp (fun y ↦ by
      simpa [sub_eq_zero] using congrFun h y) |> sub_eq_zero.mp
  have hspan : LinearMap.range (BialgHom.tangentVector π) ≤ Submodule.span k (Set.range d) := by
    simpa only [← hd_apply] using π.range_tangentVector_eq_span.le
  suffices hd : IsCocharacterLattice k d by
    convert hd.map Derivation.cotangentDualLieEquiv
    refine AddMonoidHom.ext fun y ↦ (BialgHom.cocharacterTangent_apply π y).trans ?_
    rw [← hd_apply]
    exact (Derivation.cotangentDualLieEquiv_apply _).symm
  exact {
    injective := fun y y' h ↦ BialgHom.cocharacterTangent_injective π T.surjective <| by
      rw [BialgHom.cocharacterTangent_apply, BialgHom.cocharacterTangent_apply, ← hd_apply, h,
        hd_apply]
    lie_eq_zero := fun y y' ↦ by
      rw [hd_apply, hd_apply, BialgHom.lie_tangentVector_tangentVector]
    iSup_eigenspace_ad_eq_top := fun y ↦ top_le_iff.mp <| htop ▸ iSup_le fun x ↦
      (hW x).trans ((iInf_le _ y).trans (le_iSup (fun n : ℤ ↦ (ad k _ (d y)).eigenspace (n : k)) _))
    mem_span_range := fun {x} hx ↦ by
      have h0 := iInf_eigenspace_eq_of_iSup_eq_top (fun y ↦ ad k _ (d y)) hW htop hinj 0
      refine hspan ((T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp
        (h0.le ((Submodule.mem_iInf _).mpr fun y ↦ ?_)))
      simpa using hx y
    exists_isSl2Triple := fun {c e} he hc ⟨y, hy⟩ ↦ by
      have hec : e ∈ ⨅ y, (ad k _ (d y)).eigenspace (c y) :=
        (Submodule.mem_iInf _).mpr fun y ↦ End.mem_eigenspace_iff.mpr (hc y)
      obtain ⟨x, rfl⟩ : c ∈ Set.range fun (x : X) (y : Dual ℤ X) ↦ ((y x : ℤ) : k) := by
        by_contra h
        exact he ((Submodule.mem_bot k).mp
          ((iInf_eigenspace_eq_bot_of_iSup_eq_top _ hW htop h).le hec))
      rw [iInf_eigenspace_eq_of_iSup_eq_top (fun y ↦ ad k _ (d y)) hW htop hinj x] at hec
      obtain ⟨h, hh, f, -, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH
        (α := x) (by rintro rfl; simp at hy) hec he
      exact ⟨h, hspan ((T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hh),
        f, t⟩ }

end TauCeti.SplitMaximalTorus
