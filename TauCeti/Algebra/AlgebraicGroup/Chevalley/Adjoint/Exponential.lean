/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Elementary
public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Points

/-!
# Root elements of Chevalley groups act by exponentials in the adjoint action

Let `D` be a Chevalley datum with group scheme `G_D` over `ℤ`, let `K` be a commutative ring, and
let `𝔤` be the Lie algebra of `G_D` over `K`. For a commutative `K`-algebra `B`, the group
`D.points B` of matrices is the group of `B`-points of the base change of `G_D` to `K`
(`TauCeti.DynkinType.ChevalleyDatum.baseChangePointsMulEquiv`).

The root subgroups of `G_D` are homomorphisms `𝔾ₐ → G_D`. So, if `B ⊗[K] 𝔤` is a `ℚ`-module, the
elementary subgroup of `D.points B` lies in `Derivation.adjointExpSubgroup`, the subgroup generated
by the points acting on `B ⊗[K] 𝔤` by the exponential of some `ad x`. If the weights of `D` span the
full weight lattice, for instance for the simply connected datum, then we deduce two results.

* If `B` is a field of characteristic zero, the root subgroups generate `D.points B`, so
  `Derivation.adjointExpSubgroup` is the whole group.
* If `B` is any commutative `K`-algebra containing `ℚ`, every point over `B` preserves every
  invariant form on `𝔤`. It is enough to check this for the universal point, over the coordinate
  algebra of `G_D` over `B`. That algebra embeds in the coordinate algebra of the big cell, where
  the universal point becomes a product of root elements.

The corresponding results for `SLₙ` and `Sp₂ₘ` are in
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Exponential` and
`TauCeti.Algebra.AlgebraicGroup.Symplectic.Adjoint.Exponential`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.elementarySubgroup_le_comap_adjointExpSubgroup`: the
  elementary subgroup lies in `Derivation.adjointExpSubgroup`.
* `TauCeti.DynkinType.ChevalleyDatum.adjointExpSubgroup_eq_top`: over a field of characteristic
  zero, the points acting by exponentials generate all points.
* `TauCeti.DynkinType.ChevalleyDatum.adjointFormStabilizer_eq_top`: over every commutative
  `K`-algebra containing `ℚ`, every point preserves every invariant form.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 3 and 5.
* J. S. Milne, *Algebraic Groups* (2017), §10.d (the adjoint representation).
-/

public section

open scoped TensorProduct
open Derivation WithConv

-- Use the `ℤ`-module structures of the coordinate algebra and its cotangent space, rather than
-- those of the underlying additive groups.
attribute [local instance high] Algebra.toModule Ideal.instModuleCotangentOfAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### Root elements act by exponentials -/

section Module

variable {K B : Type*} [CommRing K]

/-- **Root elements act by exponentials**: the root subgroups, and so the elementary subgroup, lie
in `Derivation.adjointExpSubgroup`. -/
theorem elementarySubgroup_le_comap_adjointExpSubgroup [CommRing B] [Algebra K B]
    [Module ℚ (B ⊗[K] Module.Dual K
      (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))] :
    D.elementarySubgroup B ≤ (adjointExpSubgroup K (K ⊗[ℤ] D.coordinateHopfAlgebra) B).comap
      (D.baseChangePointsMulEquiv K B).toMonoidHom := by
  rw [elementarySubgroup_le_iff]
  exact fun γ b ↦ range_mapDomain_le_adjointExpSubgroup _
    ⟨_, (D.baseChangePointsMulEquiv_rootSubgroupPoints γ b.toAdd).symm⟩

/-- **The points acting by exponentials generate all points** over a field `B` such that `B ⊗[K] 𝔤`
is a `ℚ`-module, for instance a field of characteristic zero, if the weights of the datum span the
full weight lattice. -/
theorem adjointExpSubgroup_eq_top [Field B] [Algebra K B]
    [Module ℚ (B ⊗[K] Module.Dual K
      (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))]
    (hD : D.weightLattice = ⊤) :
    adjointExpSubgroup K (K ⊗[ℤ] D.coordinateHopfAlgebra) B = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun q ↦ ?_
  -- Unless the Lie algebra over `B` vanishes, `B` has characteristic zero.
  obtain _ | _ := subsingleton_or_nontrivial (B ⊗[K] Module.Dual K
    (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))
  · exact mem_adjointExpSubgroup_of_eq_exp_ad (x := 0) fun _ ↦ Subsingleton.elim _ _
  have : CharZero B := by
    obtain ⟨x, hx⟩ := exists_ne (0 : B ⊗[K] Module.Dual K
      (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))
    refine charZero_of_inj_zero fun n hn ↦ ?_
    have h : (n : ℚ) • x = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul B, hn, zero_smul]
    exact_mod_cast (smul_eq_zero.1 h).resolve_right hx
  obtain ⟨g, rfl⟩ := (D.baseChangePointsMulEquiv K B).surjective q
  exact D.elementarySubgroup_le_comap_adjointExpSubgroup
    (D.elementarySubgroup_eq_top_of_weightLattice_eq_top hD B ▸ Subgroup.mem_top g)

end Module

/-- **Every point preserves every invariant form** on the Lie algebra over `K`, for every
commutative `K`-algebra `B` containing `ℚ`, if the weights of the datum span the full weight
lattice. -/
theorem adjointFormStabilizer_eq_top {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    [Algebra ℚ B] (hD : D.weightLattice = ⊤)
    {Φ : LinearMap.BilinForm K (Module.Dual K
      (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))}
    (hΦ : Φ.lieInvariant (Module.Dual K
      (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))) :
    adjointFormStabilizer B Φ = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun q ↦ ?_
  -- The point `q` is a specialization of the universal point `x` over `B ⊗ ℤ[G_D]`.
  let x : WithConv (K ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[K] B ⊗[ℤ] D.coordinateHopfAlgebra) :=
    toConv (Algebra.TensorProduct.map (Algebra.ofId K B) (AlgHom.id ℤ _))
  let ev : B ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[B] B :=
    Algebra.TensorProduct.lift (AlgHom.id B B)
      ((AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := K)).symm q).ofConv fun _ _ ↦ .all _ _
  have hq : AlgHom.mapValue (ev.restrictScalars K) x = q := by
    ext h
    simp [x, ev, AlgHom.mapValue_apply]
  -- The image of `x` under the embedding in `B ⊗ ℤ[U⁻ × T × U]` is the generic point of the big
  -- cell, which is a product of root elements.
  let ψ : B ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[B] B ⊗[ℤ] t.BigCellCoordinateRing :=
    Algebra.TensorProduct.map (AlgHom.id B B) (((D.pointsPresentation _).mulEquiv
      (A := CommAlgCat.of ℤ t.BigCellCoordinateRing)).symm D.genericBigCellPoint).ofConv
  let η := (D.pointsPresentation _).map (D.pointsPresentation (B ⊗[ℤ] t.BigCellCoordinateRing))
    (Algebra.TensorProduct.includeRight (R := ℤ)).toRingHom D.genericBigCellPoint
  have hx : AlgHom.mapValue (ψ.restrictScalars K) x = D.baseChangePointsMulEquiv K _ η := by
    rw [← MulEquiv.symm_apply_eq]
    apply Subtype.ext
    apply Units.ext
    rw [coe_baseChangePointsMulEquiv_symm_apply]
    ext i j
    simp [x, ψ, η, AlgHom.mapValue_apply,
      ← D.map_ofConv_symm_coordinateMatrix D.genericBigCellPoint]
  have hη : η ∈ D.elementarySubgroup (B ⊗[ℤ] t.BigCellCoordinateRing) := by
    rw [← D.extendedElementarySubgroup_eq_elementarySubgroup_of_weightLattice_eq_top _ hD]
    exact D.range_bigCellMul_subset_extendedElementarySubgroup _
      (D.map_genericBigCellPoint_mem_range_bigCellMul _)
  let _ : Module ℚ ((B ⊗[ℤ] t.BigCellCoordinateRing) ⊗[K] Module.Dual K
      (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra))) :=
    Module.compHom _ (algebraMap ℚ (B ⊗[ℤ] t.BigCellCoordinateRing))
  have : Module.Flat ℤ B := .trans ℤ ℚ B
  rw [← hq]
  refine mapValue_mem_adjointFormStabilizer _ ?_
  rw [← mapValue_mem_adjointFormStabilizer_iff_of_injective (φ := ψ.restrictScalars K)
    (D.map_ofConv_symm_genericBigCellPoint_injective B), hx]
  exact adjointExpSubgroup_le_adjointFormStabilizer hΦ
    (D.elementarySubgroup_le_comap_adjointExpSubgroup hη)

end TauCeti.DynkinType.ChevalleyDatum
