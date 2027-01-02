/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Translation
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.KrullDimension.GeneralFiber
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# The vanishing ideal of the orbit of a vector and its dimension

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, and let
`M` be a representation of `G`. The orbit map `G → M`, `g ↦ g v`, of a vector `v` is given on
polynomial functions by the orbit coordinates
`TauCeti.Comodule.orbitCoordinates v : Sym(M*) → H`, and its kernel is the ideal of the closure of
the orbit in the affine space `M`. For reduced `G` this is the ideal of the polynomial functions
vanishing at every rational translate `g v`
(`TauCeti.Comodule.mem_ker_orbitCoordinates_iff`).

The dimension theory of orbits in this library is stated for the orbit of the line `[v : 1]` in the
projective space of `M × k`, the image of `TauCeti.Comodule.projectiveOrbitMap`. The main result
says that for integral `G` the closure of the orbit in affine space has the same dimension
(`TauCeti.Comodule.ringKrullDim_quotient_ker_orbitCoordinates`). It makes Krull's height theorem in
the polynomial ring `Sym(M*)` available for orbit closures.

By the theorem on the dimension of the general fibre, `dim G` is the dimension of the closure plus
that of the fibre of the orbit map through some rational point `g`. Right translation by `g` carries
that fibre, `{h | h v = g v}`, onto the stabilizer of `g v`. So both dimensions are the difference
of `dim G` and the dimension of this stabilizer.

## Main results

* `TauCeti.Comodule.mem_ker_orbitCoordinates_iff`: the kernel of the orbit coordinates is the ideal
  of polynomial functions vanishing on the rational orbit.
* `TauCeti.Comodule.ringKrullDim_quotient_ker_orbitCoordinates`: the closure of the orbit in affine
  space and the orbit of `[v : 1]` in projective space have the same dimension.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics **126**, Springer,
  1991, Proposition I.1.8.
-/

public section

open WithConv

namespace TauCeti.Comodule

universe u

attribute [local instance] prodTrivial

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M]

/-- **The kernel of the orbit coordinates is the vanishing ideal of the orbit.** For a reduced
affine group of finite type over an algebraically closed field, a polynomial function on `M` pulls
back to zero along the orbit map of `v` exactly when it vanishes at every rational translate
`g v`. -/
theorem mem_ker_orbitCoordinates_iff [IsReduced H] {v : M}
    {p : SymmetricAlgebra k (Module.Dual k M)} :
    p ∈ RingHom.ker (orbitCoordinates (R := k) (H := H) v :
        SymmetricAlgebra k (Module.Dual k M) →+* H) ↔ ∀ g : WithConv (H →ₐ[k] k),
      SymmetricAlgebra.lift (Module.Dual.eval k M (basePointsRepresentation M g v)) p = 0 := by
  rw [RingHom.mem_ker, RingHom.coe_coe, ← isNilpotent_iff_eq_zero,
    ← forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := k)]
  simp only [← comp_orbitCoordinates]
  exact (WithConv.equiv _).symm.forall_congr_left

/-- The fibre of the orbit map of `v` over `v` has the dimension of the stabilizer of `v`: the two
closed subschemes of the group have the same rational points. -/
private theorem ringKrullDim_quotient_map_ker_lift_eval (v : M) :
    ringKrullDim (H ⧸ (RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M v) :
      SymmetricAlgebra k (Module.Dual k M) →+* k)).map
      (orbitCoordinates (R := k) (H := H) v : SymmetricAlgebra k (Module.Dual k M) →+* H)) =
      ringKrullDim (H ⧸ (stabilizerHopfIdeal k H v).toIdeal) := by
  refine le_antisymm (ringKrullDim_quotient_le_of_le_radical fun x hx ↦ ?_)
    (ringKrullDim_quotient_le_of_le_radical (le_trans ?_ Ideal.le_radical))
  · refine (mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := k) _ x).mpr fun f hf ↦ ?_
    have hfv : basePointsRepresentation M (toConv f) v = v := by
      refine (Module.forall_dual_apply_eq_zero_iff k _).mp (fun φ ↦ ?_) |> sub_eq_zero.mp
      have : SymmetricAlgebra.ι k _ φ - algebraMap k _ (φ v) ∈
          RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k M v) :
            SymmetricAlgebra k (Module.Dual k M) →+* k) := by simp [RingHom.mem_ker]
      have := hf (Ideal.mem_map_of_mem _ this)
      rw [map_sub, sub_eq_zero, ← apply_matrixCoefficient (H := H)]
      simpa [RingHom.mem_ker, sub_eq_zero] using this
    have := (mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff (H := H) v (toConv f)).mpr hfv
    exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp this x hx
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have key : (Ideal.Quotient.mkₐ k (stabilizerHopfIdeal k H v).toIdeal).comp
        (orbitCoordinates (H := H) v) =
          (Algebra.ofId k _).comp (SymmetricAlgebra.lift (Module.Dual.eval k M v)) := by
      ext φ
      have : Ideal.Quotient.mk (stabilizerHopfIdeal k H v).toIdeal
          (matrixCoefficient (C := H) φ v - algebraMap k H (φ v)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (matrixCoefficient_sub_algebraMap_mem_stabilizerHopfIdeal (H := H) v φ)
      rw [map_sub, sub_eq_zero] at this
      change Ideal.Quotient.mk _ (orbitCoordinates (H := H) v (SymmetricAlgebra.ι k _ φ)) =
        algebraMap k _ (SymmetricAlgebra.lift (Module.Dual.eval k M v) (SymmetricAlgebra.ι k _ φ))
      rw [orbitCoordinates_ι, SymmetricAlgebra.lift_ι_apply]
      exact this
    have h := DFunLike.congr_fun key p
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
      show SymmetricAlgebra.lift (Module.Dual.eval k M v) p = 0 from hp, map_zero] at h
    exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h)

/-- The fibre of the orbit map of `v` over `g v` has the dimension of the stabilizer of `g v`:
right translation by `g` identifies it with the fibre of the orbit map of `g v` over `g v`. -/
private theorem ringKrullDim_quotient_map_ker_comp_orbitCoordinates (v : M) (g : H →ₐ[k] k) :
    ringKrullDim (H ⧸ (RingHom.ker (g.comp (orbitCoordinates v) :
      SymmetricAlgebra k (Module.Dual k M) →+* k)).map
        (orbitCoordinates (R := k) (H := H) v : SymmetricAlgebra k (Module.Dual k M) →+* H)) =
      ringKrullDim (H ⧸ (stabilizerHopfIdeal k H
        (basePointsRepresentation M (toConv g) v)).toIdeal) := by
  let σ := HopfAlgebra.rightTranslationAlgAut (toConv g)
  rw [← ringKrullDim_quotient_map_ker_lift_eval, ← comp_orbitCoordinates]
  refine ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ σ.toRingEquiv ?_)
  rw [Ideal.map_map]
  congr 1
  refine RingHom.ext fun p ↦ ?_
  have := DFunLike.congr_fun (rightTranslationAlgHom_comp_orbitCoordinates (toConv g) v) p
  rw [← HopfAlgebra.rightTranslationAlgAut_toAlgHom] at this
  exact this.symm

variable [Module.Finite k M] in
/-- **The dimension of the closure of an orbit.** For an integral affine group of finite type over
an algebraically closed field, the closure of the orbit of a vector `v` in the affine space `M` has
the dimension of the orbit of the line `[v : 1]` in the projective space of `M × k`. -/
theorem ringKrullDim_quotient_ker_orbitCoordinates [IsDomain H] (v : M) :
    ringKrullDim (SymmetricAlgebra k (Module.Dual k M) ⧸
      RingHom.ker (orbitCoordinates (R := k) (H := H) v :
        SymmetricAlgebra k (Module.Dual k M) →+* H)) =
      topologicalKrullDim (Set.range
        (projectiveOrbitMap (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v))) := by
  obtain ⟨g, hg⟩ := exists_algHom_ringKrullDim_eq_add_ringKrullDim_quotient_map_ker
    (orbitCoordinates (R := k) (H := H) v)
  have horbit := topologicalKrullDim_range_projectiveOrbitMap_add_ringKrullDim_stabilizerHopfIdeal
    (k := k) (H := H) (basePointsRepresentation M (toConv g) v)
  rw [range_projectiveOrbitMap_mk_one_basePointsRepresentation, hg,
    ringKrullDim_quotient_map_ker_comp_orbitCoordinates] at horbit
  generalize basePointsRepresentation M (toConv g) v = w at horbit
  have := Bialgebra.nontrivial (A := H ⧸ (stabilizerHopfIdeal k H w).toIdeal) k
  have := finiteRingKrullDim_of_finiteType k (H ⧸ (stabilizerHopfIdeal k H w).toIdeal)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim (H ⧸ (stabilizerHopfIdeal k H w).toIdeal) = n :=
    ⟨_, Order.krullDim_eq_length_of_finiteDimensionalOrder⟩
  rw [hn] at horbit
  exact le_antisymm ((ENat.WithBot.add_le_add_natCast_right_iff (c := n)).mp horbit.ge)
    ((ENat.WithBot.add_le_add_natCast_right_iff (c := n)).mp horbit.le)

end TauCeti.Comodule
