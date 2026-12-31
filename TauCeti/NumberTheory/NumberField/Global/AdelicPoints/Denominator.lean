/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# Denominators of rational points in compact sets of finite adelic points

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `C` be a compact set in `G(𝔸_{K,f})`. This file bounds the denominators of the points of
`G(K)` that lie in `C`.

* Finitely many functions on `G` take values with one common denominator on `C`. In particular this
  holds for the entries of `r(γ)` and `r(γ)⁻¹`, for a homomorphism `r : G → GL_n` and
  `γ ∈ G(K) ∩ C`.
* Let `V` be a finite-dimensional representation of `G`, and let `L` and `M` be lattices in `V`. If
  `x ∈ C` carries a vector of `L` to a vector `y` of `V`, then `d y ∈ M`, for one nonzero `d ∈ R`
  that depends only on `C`, `L` and `M`. So the vectors of `V` in `C · L` all lie in one lattice.

This is how a compact finite part enters reduction theory: it replaces a condition at the finite
places by membership in a lattice, to which finiteness theorems over the real numbers apply.

## Main declarations

* `TauCeti.AdelicPoints.exists_forall_apply_mul_mem_integralAdeles`,
  `TauCeti.AdelicPoints.exists_forall_apply_mul_mem_range`: the common denominator of finitely many
  functions on a compact set, and on the rational points in it.
* `TauCeti.AdelicPoints.exists_forall_entriesAndInv_mapDomain_mul_mem_range`: the common denominator
  of the entries of `r(γ)` and `r(γ)⁻¹`.
* `TauCeti.AdelicPoints.exists_forall_smul_mem_of_pointsAction_eq`,
  `TauCeti.AdelicPoints.exists_forall_smul_basePointsRepresentation_mem`: the statement on lattices,
  for points of `C` and for rational points in `C`.
* `TauCeti.AdelicPoints.exists_isFullLattice_forall_mem_of_pointsAction_eq`: one lattice contains
  all vectors of `V` in `C · L`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Lemma 4.3, p. 17.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Submodule
open scoped nonZeroDivisors Pointwise TensorProduct

namespace TauCeti.AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

section Functions

variable {H : Type*} [Semiring H] [Bialgebra K H] {C : Set (FiniteAdelicPoints R K H)}

/-- **Finitely many functions have a common denominator on a compact set** of finite adelic points:
some nonzero `d` in `R` makes `d h(x)` integral for every `x` in the set and every `h` in the
family. -/
theorem exists_forall_apply_mul_mem_integralAdeles (hC : IsCompact C) {κ : Type*} [Finite κ]
    (h : κ → H) :
    ∃ d ∈ R⁰, ∀ x ∈ C, ∀ s, x (h s) * algebraMap R (FiniteAdeleRing R K) d ∈
      integralAdeles R K := by
  obtain ⟨d, hd, hdC⟩ := mul_nonZeroDivisor_mem_integralAdeles_of_isCompact (isCompact_iUnion
    fun s ↦ hC.image (PointTopology.continuous_eval_ofConv (h s)))
  exact ⟨d, hd, fun x hx s ↦ hdC _ (Set.mem_iUnion.2 ⟨s, x, hx, rfl⟩)⟩

/-- **Finitely many functions have a common denominator on the rational points in a compact set**:
some nonzero `d` in `R` satisfies `d h(γ) ∈ R` for every `γ ∈ G(K)` in the set and every `h` in the
family. -/
theorem exists_forall_apply_mul_mem_range (hC : IsCompact C) {κ : Type*} [Finite κ] (h : κ → H) :
    ∃ d ∈ R⁰, ∀ γ : WithConv (H →ₐ[K] K), finiteDiagonal R K H γ ∈ C → ∀ s,
      γ (h s) * algebraMap R K d ∈ (algebraMap R K).range := by
  obtain ⟨d, hd, hdC⟩ := exists_forall_apply_mul_mem_integralAdeles hC h
  refine ⟨d, hd, fun γ hγ s ↦ ?_⟩
  rw [← algebraMap_mem_integralAdeles_iff, map_mul, ← IsScalarTower.algebraMap_apply,
    ← finiteDiagonal_apply_apply]
  exact hdC _ hγ s

/-- **The matrices of the rational points in a compact set have bounded denominators.** Let `r` be a
homomorphism `G → GL_n` with coordinate morphism `φ`. Some nonzero `d` in `R` makes all entries of
`d r(γ)` and `d r(γ)⁻¹` elements of `R`, for every `γ ∈ G(K)` in the set. -/
theorem exists_forall_entriesAndInv_mapDomain_mul_mem_range (hC : IsCompact C) {n : ℕ}
    (φ : GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] H) :
    ∃ d ∈ R⁰, ∀ γ : WithConv (H →ₐ[K] K), finiteDiagonal R K H γ ∈ C → ∀ s,
      (GeneralLinear.pointsMulEquiv n (BialgHom.mapDomain φ γ)).entriesAndInv s *
        algebraMap R K d ∈ (algebraMap R K).range := by
  obtain ⟨d, hd, h⟩ := exists_forall_entriesAndInv_mul_mem_range (hC.image
    ((map_continuous (GeneralLinear.pointsContinuousMulEquiv (k := K) (R := FiniteAdeleRing R K)
      n)).comp (BialgHom.continuous_mapDomain φ)))
  refine ⟨d, hd, fun γ hγ ↦ h _ ⟨_, hγ, ?_⟩⟩
  rw [Function.comp_apply, GeneralLinear.pointsContinuousMulEquiv_apply, mapDomain_finiteDiagonal,
    finiteDiagonal_def, GeneralLinear.pointsMulEquiv_mapValue, Algebra.toRingHom_ofId]

end Functions

section Lattice

variable {H : Type*} [Semiring H] [HopfAlgebra K H] {C : Set (FiniteAdelicPoints R K H)}
  {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V] [Comodule K H V]
  [Module R V] [IsScalarTower R K V] {L M : Submodule R V}

/-- **Compact sets of finite adelic points move lattices with bounded denominators.** Let `L` be a
finitely generated `R`-submodule and `M` an `R`-submodule of a finite-dimensional representation `V`
of `G`, and let `M` span `V` over `K`; for instance, `L` and `M` are full lattices. For a compact
set `C` in `G(𝔸_{K,f})` there is a nonzero `d` in `R` such that `d y ∈ M` whenever a point of `C`
carries a vector of `L` to `y ∈ V`. -/
theorem exists_forall_smul_mem_of_pointsAction_eq (hC : IsCompact C) (hL : L.FG)
    (hM : span K (M : Set V) = ⊤) :
    ∃ d ∈ R⁰, ∀ x ∈ C, ∀ w ∈ L, ∀ y : V,
      Comodule.pointsAction V x (1 ⊗ₜ w) = 1 ⊗ₜ y → d • y ∈ M := by
  let b := Module.finBasis K V
  obtain ⟨S, rfl⟩ := hL
  -- the coordinates of `x w`, for `w` a generator of `L`, are values at `x` of these functions
  obtain ⟨d, hd, hdC⟩ := exists_forall_apply_mul_mem_integralAdeles hC
    fun p : Fin (Module.finrank K V) × S ↦ Comodule.matrixCoefficient (C := H) (b.coord p.1) p.2.val
  obtain ⟨c, hc, hcM⟩ := IsLattice.exists_ne_zero_forall_smul_mem K M hM
    (fg_span (Set.finite_range b))
  refine ⟨c * d, mul_mem (mem_nonZeroDivisors_of_ne_zero hc) hd, fun x hx w hw y hy ↦ ?_⟩
  rw [mul_smul]
  refine hcM _ ((b.mem_span_range_iff_forall_repr_mem _).2 fun i ↦ ?_)
  -- the condition on the coordinates of `x w` is linear in `w`
  have hw' : x (Comodule.matrixCoefficient (C := H) (b.coord i) w) *
      algebraMap R (FiniteAdeleRing R K) d ∈ integralAdeles R K := by
    clear hy
    induction hw using span_induction with
    | mem w hw => exact hdC x hx (i, ⟨w, hw⟩)
    | zero => simp
    | add v w _ _ hv hw =>
      simpa only [Comodule.matrixCoefficient_add, map_add, add_mul] using add_mem hv hw
    | smul r w _ hw =>
      rw [← algebraMap_smul K r w, Comodule.matrixCoefficient_smul, map_smul, algebraMap_smul,
        smul_mul_assoc]
      exact (integralAdeles R K).smul_mem hw r
  have hxy : x (Comodule.matrixCoefficient (C := H) (b.coord i) w) =
      algebraMap K (FiniteAdeleRing R K) (b.repr y i) := by
    rw [← Comodule.baseChange_endOfPoint_one_tmul, ← Comodule.pointsAction_toLinearMap,
      LinearEquiv.coe_toLinearMap, hy, Module.Dual.baseChange_apply_tmul, b.coord_apply,
      Algebra.smul_def, mul_one]
  rw [hxy, IsScalarTower.algebraMap_apply R K, ← map_mul, algebraMap_mem_integralAdeles_iff] at hw'
  rw [← algebraMap_smul K d y, map_smul, smul_apply, smul_eq_mul, mul_comm]
  exact hw'

/-- **Rational points in a compact set move lattices with bounded denominators.** Let `L` be a
finitely generated `R`-submodule and `M` an `R`-submodule of a finite-dimensional representation `V`
of `G`, and let `M` span `V` over `K`; for instance, `L` and `M` are full lattices. For a compact
set `C` in `G(𝔸_{K,f})` there is a nonzero `d` in `R` with `d γ L ⊆ M` and `d γ⁻¹ L ⊆ M` for all
`γ ∈ G(K)` in `C`. -/
theorem exists_forall_smul_basePointsRepresentation_mem (hC : IsCompact C) (hL : L.FG)
    (hM : span K (M : Set V) = ⊤) :
    ∃ d ∈ R⁰, ∀ γ : WithConv (H →ₐ[K] K), finiteDiagonal R K H γ ∈ C → ∀ w ∈ L,
      d • Comodule.basePointsRepresentation V γ w ∈ M ∧
        d • Comodule.basePointsRepresentation V γ⁻¹ w ∈ M := by
  obtain ⟨d, hd, h⟩ := exists_forall_smul_mem_of_pointsAction_eq (hC.union hC.inv) hL hM
  have hact (γ : WithConv (H →ₐ[K] K)) (w : V) :
      Comodule.pointsAction V (finiteDiagonal R K H γ) (1 ⊗ₜ w) =
        1 ⊗ₜ Comodule.basePointsRepresentation V γ w := by
    rw [← LinearEquiv.coe_toLinearMap, Comodule.pointsAction_toLinearMap, finiteDiagonal_def,
      Comodule.endOfPoint_mapValue_algebraOfId_tmul]
  refine ⟨d, hd, fun γ hγ w hw ↦ ⟨h _ (.inl hγ) w hw _ (hact γ w), h _ (.inr ?_) w hw _ (hact _ w)⟩⟩
  rwa [Set.mem_inv, map_inv, inv_inv]

/-- **The vectors of `V` in `C · L` lie in one lattice.** Let `L` be a finitely generated
`R`-submodule of a finite-dimensional representation `V` of `G`, for instance the span of one
vector. For a compact set `C` in `G(𝔸_{K,f})` some full lattice of `V` contains every vector `y ∈ V`
to which a point of `C` carries a vector of `L`. -/
theorem exists_isFullLattice_forall_mem_of_pointsAction_eq (hC : IsCompact C) (hL : L.FG) :
    ∃ M : Submodule R V, M.IsFullLattice K ∧ ∀ x ∈ C, ∀ w ∈ L, ∀ y : V,
      Comodule.pointsAction V x (1 ⊗ₜ w) = 1 ⊗ₜ y → y ∈ M := by
  let M : Submodule R V := span R (Set.range (Module.finBasis K V))
  obtain ⟨d, hd, h⟩ := exists_forall_smul_mem_of_pointsAction_eq hC hL (M := M)
    (by rw [span_span_of_tower, Module.Basis.span_eq])
  let u : Kˣ := Units.mk0 (algebraMap R K d)
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)
  refine ⟨u⁻¹ • M, inferInstance, fun x hx w hw y hy ↦ ?_⟩
  refine (mem_smul_pointwise_iff_exists _ _ _).2 ⟨d • y, h x hx w hw y hy, ?_⟩
  rw [inv_smul_eq_iff, Units.smul_def, Units.val_mk0, algebraMap_smul]

end Lattice

end TauCeti.AdelicPoints
