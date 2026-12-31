/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Dual
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Evaluation
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

/-!
# Geometric reductivity

An affine group `G` over a field `k` is *geometrically reductive* when for each finite-dimensional
rational representation `W` and each nonzero invariant vector `w` of `W` there is an invariant
homogeneous polynomial function `F` of positive degree on `W` with `F(w) ≠ 0`. If `F` can always be
linear, then `G` is linearly reductive. Haboush's theorem says that each reductive group is
geometrically reductive, in every characteristic.

This file states the property for a commutative bialgebra `H` over `k`, that is, for the affine
monoid `G = Spec H`. The polynomial functions on `W` are the elements of the symmetric algebra of
the dual `V` of `W`, and a vector of `W` is a functional on `V`. So the data are a
finite-dimensional comodule `V`, a nonzero functional `φ` on `V` with `(φ ⊗ id) (coact v) = φ v ⊗
1`, and an invariant `F` in `Symᵈ V` with `d > 0` whose value at `φ` is not zero. This form needs no
antipode.

The main consequence is a substitute for the exactness of invariants: if `f : V → W` is a morphism
of comodules, of any dimension, and `f v` is invariant, then `(f v) ^ d ∈ Symᵈ W` is the image of an
invariant of `Symᵈ V` for some `d > 0`. If `W` is a commutative comodule algebra, then the power
`(f v) ^ d` can be taken in `W`.

## Main definitions

* `TauCeti.Bialgebra.IsGeometricallyReductive`: geometric reductivity of a commutative bialgebra
  over a field.

## Main results

* `TauCeti.Coalgebra.IsLinearlyReductive.isGeometricallyReductive`: a linearly reductive commutative
  bialgebra is geometrically reductive.
* `TauCeti.Bialgebra.IsGeometricallyReductive.exists_lift_ne_zero`: the defining property for
  comodules in every universe.
* `TauCeti.Bialgebra.IsGeometricallyReductive.exists_map_eq_pow`: some power of an invariant vector
  in the image of a comodule morphism lifts to an invariant of the symmetric algebra.
* `TauCeti.Bialgebra.IsGeometricallyReductive.exists_lift_eq_pow`: the version for a comodule
  morphism to a commutative comodule algebra.
* `TauCeti.Bialgebra.IsGeometricallyReductive.exists_lift_eq_apply_pow`: the version for a
  functional on a comodule of any dimension.
* `TauCeti.Bialgebra.isGeometricallyReductive_iff_exists_lift_ne_algebraMapInv`: it is enough that
  the invariant polynomial functions separate each nonzero invariant functional from the origin.
* `BialgHom.isGeometricallyReductive_of_injective`: geometric reductivity passes to
  sub-bialgebras, that is, to quotient groups.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Appendix 1.A.
* W. J. Haboush, *Reductive groups are geometrically reductive*, Annals of Mathematics 102 (1975).
* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Adv. Math. 26 (1977).
-/

public section

open scoped TensorProduct
open TauCeti.ComoduleAlgebra

namespace TauCeti

universe u v w x

attribute [local instance] ComoduleAlgebra.symmetricAlgebra

variable {k : Type u} [Field k] {H : Type v} [CommSemiring H] [Bialgebra k H]

namespace Bialgebra

variable (k H) in
/-- A commutative bialgebra `H` over a field `k` is **geometrically reductive** when, for each
finite-dimensional comodule `V` and each nonzero invariant functional `φ` on `V`, some invariant
`F ∈ Symᵈ V` with `d > 0` has a nonzero value at `φ`. For the dual `W` of `V`, this says that for
each nonzero invariant vector of `W` there is an invariant homogeneous polynomial function on `W` of
positive degree that does not vanish at it.

The comodule `V` ranges over the universe of `k`;
`TauCeti.Bialgebra.IsGeometricallyReductive.exists_lift_ne_zero` removes this restriction. -/
def IsGeometricallyReductive : Prop :=
  ∀ (V : Type u) [AddCommMonoid V] [Module k V] [Comodule k H V] [Module.Finite k V]
    (φ : Module.Dual k V), φ ≠ 0 →
    (∀ v : V, φ.rTensor H (Comodule.coact (R := k) (C := H) v) = φ v ⊗ₜ[k] 1) →
    ∃ d > 0, ∃ F ∈ coinvariants k H (SymmetricAlgebra k V),
      F ∈ SymmetricAlgebra.homogeneousSubmodule k V d ∧ SymmetricAlgebra.lift φ F ≠ 0

namespace IsGeometricallyReductive

/-- Construct geometric reductivity from its defining property for the comodules in the universe of
the base field. -/
theorem of_forall_exists_lift_ne_zero
    (h : ∀ (V : Type u) [AddCommMonoid V] [Module k V] [Comodule k H V] [Module.Finite k V]
      (φ : Module.Dual k V), φ ≠ 0 →
      (∀ v : V, φ.rTensor H (Comodule.coact (R := k) (C := H) v) = φ v ⊗ₜ[k] 1) →
      ∃ d > 0, ∃ F ∈ coinvariants k H (SymmetricAlgebra k V),
        F ∈ SymmetricAlgebra.homogeneousSubmodule k V d ∧ SymmetricAlgebra.lift φ F ≠ 0) :
    IsGeometricallyReductive k H :=
  h

variable (hH : IsGeometricallyReductive k H)
include hH

/-- For a nonzero invariant functional `φ` on a finite-dimensional comodule `V` over a geometrically
reductive bialgebra, some homogeneous invariant of `Sym V` of positive degree has a nonzero value at
`φ`. The comodule can be in any universe. -/
theorem exists_lift_ne_zero {V : Type w} [AddCommMonoid V] [Module k V] [Comodule k H V]
    [Module.Finite k V] {φ : Module.Dual k V} (h0 : φ ≠ 0)
    (hφ : ∀ v : V, φ.rTensor H (Comodule.coact (R := k) (C := H) v) = φ v ⊗ₜ[k] 1) :
    ∃ d > 0, ∃ F ∈ coinvariants k H (SymmetricAlgebra k V),
      F ∈ SymmetricAlgebra.homogeneousSubmodule k V d ∧ SymmetricAlgebra.lift φ F ≠ 0 := by
  -- Transport the comodule to a space of coordinate vectors, which is in the universe of `k`.
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
  let _ : Comodule k H (Fin (Module.finrank k V) → k) := Comodule.Transport e
  let g : Comodule.Hom k H (Fin (Module.finrank k V) → k) V := Comodule.transportInvHom e
  have hg : g.toLinearMap = e.symm.toLinearMap := Comodule.transportInvHom_toLinearMap e
  obtain ⟨d, hd, F, hF, hFd, hF0⟩ := hH _ (φ ∘ₗ g.toLinearMap)
    (fun h ↦ h0 (LinearMap.ext fun v ↦ by simpa [hg] using LinearMap.congr_fun h (e v)))
    fun x ↦ by
      rw [LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.rTensor_def H g.toLinearMap,
        g.map_coact_apply, hφ, LinearMap.comp_apply, Comodule.Hom.coe_toLinearMap]
  refine ⟨d, hd, SymmetricAlgebra.map k g.toLinearMap F, g.map_mem_coinvariants_symmetricAlgebra hF,
    SymmetricAlgebra.map_mem_homogeneousSubmodule _ hFd, ?_⟩
  rwa [← AlgHom.comp_apply, SymmetricAlgebra.lift_comp_map]

/-- **Lifting a power of an invariant vector.** Let `f : M → N` be a morphism of comodules over a
geometrically reductive bialgebra, and let `f m` be invariant. For some `d > 0`, the power
`(f m) ^ d ∈ Symᵈ N` is the image of an invariant of `Symᵈ M`. The comodules can be
infinite-dimensional. Over a linearly reductive bialgebra this holds with `d = 1`
(`TauCeti.Comodule.Hom.exists_fixed_preimage_of_isLinearlyReductive`). -/
theorem exists_map_eq_pow {M : Type w} {N : Type x} [AddCommMonoid M] [Module k M]
    [Comodule k H M] [AddCommMonoid N] [Module k N] [Comodule k H N] (f : Comodule.Hom k H M N)
    {m : M} (hm : f m ∈ Comodule.fixedSubcomodule k H N) :
    ∃ d > 0, ∃ F ∈ coinvariants k H (SymmetricAlgebra k M),
      F ∈ SymmetricAlgebra.homogeneousSubmodule k M d ∧
        SymmetricAlgebra.map k f.toLinearMap F = SymmetricAlgebra.ι k N (f m) ^ d := by
  let : Ring H := Algebra.semiringToRing k
  by_cases h0 : f m = 0
  · exact ⟨1, one_pos, 0, zero_mem _, zero_mem _, by simp [h0]⟩
  -- On a finite-dimensional subcomodule `V` that contains `m`, the map `f` is `v ↦ φ v • f m`.
  obtain ⟨V, φ, hV, hmV, hfφ, hφ⟩ := f.exists_finite_subcomodule_invariant_dual hm
  obtain ⟨d, hd, F, hF, hFd, hF0⟩ := hH.exists_lift_ne_zero
    (fun h ↦ h0 (by simpa [h] using hfφ ⟨m, hmV⟩)) hφ
  refine ⟨d, hd, (SymmetricAlgebra.lift φ F)⁻¹ • SymmetricAlgebra.map k V.subtype.toLinearMap F,
    Subalgebra.smul_mem _ (V.subtype.map_mem_coinvariants_symmetricAlgebra hF) _,
    Submodule.smul_mem _ _ (SymmetricAlgebra.map_mem_homogeneousSubmodule _ hFd), ?_⟩
  -- So on `Symᵈ V` the map that `f` induces is `(f m) ^ d` times the evaluation at `φ`.
  have h := AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    ((Algebra.ofId k (SymmetricAlgebra k N)).comp (SymmetricAlgebra.lift φ))
    ((SymmetricAlgebra.map k f.toLinearMap).comp (SymmetricAlgebra.map k V.subtype.toLinearMap))
    (SymmetricAlgebra.ι k N (f m)) (fun v ↦ by
      simp [hfφ, Algebra.ofId_apply, Algebra.smul_def, mul_comm]) hFd
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply] at h
  rw [map_smul, h, mul_comm, ← Algebra.smul_def, inv_smul_smul₀ hF0]

/-- **Lifting a power of an invariant function.** Let `f : M → A` be a morphism from a comodule to a
commutative comodule algebra over a geometrically reductive bialgebra, and let `f m` be invariant.
For some `d > 0`, the power `(f m) ^ d` is the image of an invariant of `Symᵈ M` under the algebra
map `Sym M → A` that extends `f`. -/
theorem exists_lift_eq_pow {M : Type w} {A : Type x} [AddCommMonoid M] [Module k M]
    [Comodule k H M] [CommSemiring A] [Algebra k A] [ComoduleAlgebra k H A]
    (f : Comodule.Hom k H M A) {m : M} (hm : f m ∈ coinvariants k H A) :
    ∃ d > 0, ∃ F ∈ coinvariants k H (SymmetricAlgebra k M),
      F ∈ SymmetricAlgebra.homogeneousSubmodule k M d ∧
        SymmetricAlgebra.lift f.toLinearMap F = f m ^ d := by
  obtain ⟨d, hd, F, hF, hFd, h⟩ :=
    hH.exists_map_eq_pow f (mem_coinvariants_iff_mem_fixedSubcomodule.1 hm)
  refine ⟨d, hd, F, hF, hFd, ?_⟩
  rw [← LinearMap.id_comp f.toLinearMap, ← SymmetricAlgebra.lift_comp_map, AlgHom.comp_apply, h,
    map_pow, SymmetricAlgebra.lift_ι_apply, LinearMap.id_apply]

/-- **Nonvanishing at an invariant functional, without finiteness.** Let `ψ` be a functional on a
comodule `M` of any dimension over a geometrically reductive bialgebra, and let `m` be a vector with
`(ψ ⊗ id) (coact m) = ψ m ⊗ 1`. For some `d > 0`, there is an invariant of `Symᵈ M` with value
`(ψ m) ^ d` at `ψ`. The functional has to be constant only along the orbit of `m`. -/
theorem exists_lift_eq_apply_pow {M : Type w} [AddCommMonoid M] [Module k M] [Comodule k H M]
    {ψ : Module.Dual k M} {m : M}
    (hm : ψ.rTensor H (Comodule.coact (R := k) (C := H) m) = ψ m ⊗ₜ[k] 1) :
    ∃ d > 0, ∃ F ∈ coinvariants k H (SymmetricAlgebra k M),
      F ∈ SymmetricAlgebra.homogeneousSubmodule k M d ∧ SymmetricAlgebra.lift ψ F = ψ m ^ d := by
  -- The matrix coefficients of `ψ` form a comodule morphism to `H` that sends `m` to `ψ m`.
  have hc : Comodule.matrixCoefficientHom (C := H) ψ m = algebraMap k H (ψ m) := by
    rw [Comodule.matrixCoefficientHom_apply, Comodule.matrixCoefficient_def,
      ← LinearMap.rTensor_def, hm, TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one]
  obtain ⟨d, hd, F, hF, hFd, h⟩ :=
    hH.exists_lift_eq_pow (Comodule.matrixCoefficientHom ψ) (hc ▸ Subalgebra.algebraMap_mem _ _)
  refine ⟨d, hd, F, hF, hFd, ?_⟩
  -- The counit of the matrix coefficient of `x` is `ψ x`.
  have hψ : (Bialgebra.counitAlgHom k H).comp
      (SymmetricAlgebra.lift (Comodule.matrixCoefficientHom (C := H) ψ).toLinearMap) =
        SymmetricAlgebra.lift ψ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by simp)
  rw [← hψ, AlgHom.comp_apply, h, hc, ← map_pow, AlgHom.commutes, Algebra.algebraMap_self_apply]

end IsGeometricallyReductive

/-- **Geometric reductivity as separation from the origin.** A commutative bialgebra over a field is
geometrically reductive exactly when, for each finite-dimensional comodule `V` and each nonzero
invariant functional `φ` on `V`, some invariant polynomial function takes different values at `φ`
and at the origin. The invariant need not be homogeneous. -/
theorem isGeometricallyReductive_iff_exists_lift_ne_algebraMapInv :
    IsGeometricallyReductive k H ↔
      ∀ (V : Type u) [AddCommMonoid V] [Module k V] [Comodule k H V] [Module.Finite k V]
        (φ : Module.Dual k V), φ ≠ 0 →
        (∀ v : V, φ.rTensor H (Comodule.coact (R := k) (C := H) v) = φ v ⊗ₜ[k] 1) →
        ∃ F ∈ coinvariants k H (SymmetricAlgebra k V),
          SymmetricAlgebra.lift φ F ≠ SymmetricAlgebra.algebraMapInv F := by
  refine ⟨fun hH V _ _ _ _ φ h0 hφ ↦ ?_, fun h ↦ .of_forall_exists_lift_ne_zero
    fun V _ _ _ _ φ h0 hφ ↦ ?_⟩
  · obtain ⟨d, hd, F, hF, hFd, hF0⟩ := hH.exists_lift_ne_zero h0 hφ
    rw [← SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mp
      (HomogeneousIdeal.mem_irrelevant_of_mem _ hd hFd)] at hF0
    exact ⟨F, hF, hF0⟩
  · classical
    obtain ⟨F, hF, hF0⟩ := h V φ h0 hφ
    let 𝒮 := SymmetricAlgebra.homogeneousSubmodule k V
    -- A homogeneous component `F d` takes different values at `φ` and at the origin.
    obtain ⟨d, hd⟩ : ∃ d,
        SymmetricAlgebra.lift φ (DirectSum.decompose 𝒮 F d : SymmetricAlgebra k V) ≠
          SymmetricAlgebra.algebraMapInv (DirectSum.decompose 𝒮 F d : SymmetricAlgebra k V) := by
      by_contra! hc
      refine hF0 ?_
      rw [← DirectSum.sum_support_decompose 𝒮 F, map_sum, map_sum]
      exact Finset.sum_congr rfl fun d _ ↦ hc d
    -- The degree is positive, because a component of degree zero is constant.
    obtain rfl | hpos := d.eq_zero_or_pos
    · obtain ⟨c, hc⟩ := Submodule.mem_one.1 (by
        simpa [𝒮] using SetLike.coe_mem (DirectSum.decompose 𝒮 F 0))
      exact absurd (by rw [← hc, AlgHom.commutes, AlgHom.commutes]) hd
    · refine ⟨d, hpos, _, decompose_mem_coinvariants_symmetricAlgebra hF d, SetLike.coe_mem _, ?_⟩
      rwa [SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mp
        (HomogeneousIdeal.mem_irrelevant_of_mem _ hpos (SetLike.coe_mem _))] at hd

/-- Geometric reductivity passes to a bialgebra `H` from a bialgebra `K` that contains it. For
affine groups, this says that a quotient of a geometrically reductive group is geometrically
reductive. -/
theorem _root_.BialgHom.isGeometricallyReductive_of_injective {K : Type x} [CommSemiring K]
    [Bialgebra k K] (f : H →ₐc[k] K) (hf : Function.Injective f)
    (hK : IsGeometricallyReductive k K) :
    IsGeometricallyReductive k H := by
  refine .of_forall_exists_lift_ne_zero fun V _ _ _ _ φ h0 hφ ↦ ?_
  let : Comodule k K V := Comodule.Corestrict f.toCoalgHom
  obtain ⟨d, hd, F, hF, hFd, hF0⟩ := hK V φ h0 fun v ↦ by
    simpa [LinearMap.rTensor_def, TensorProduct.map_map] using
      congr(TensorProduct.map (.id : k →ₗ[k] k) f.toCoalgHom.toLinearMap $(hφ v))
  rw [f.symmetricAlgebra_corestrict, f.coinvariants_corestrict_of_injective hf] at hF
  exact ⟨d, hd, F, hF, hFd, hF0⟩

end Bialgebra

/-- **A linearly reductive commutative bialgebra is geometrically reductive**: the invariant of
positive degree can be a fixed vector of the comodule itself. -/
theorem Coalgebra.IsLinearlyReductive.isGeometricallyReductive
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    Bialgebra.IsGeometricallyReductive k H := by
  refine .of_forall_exists_lift_ne_zero fun V _ _ _ _ φ h0 hφ ↦ ?_
  obtain ⟨v, hv⟩ := LinearMap.surjective h0 1
  obtain ⟨m, hm, hφm⟩ :=
    Comodule.exists_mem_fixedSubcomodule_apply_eq hH φ ⟨v, by rw [hφ, hv]⟩
  exact ⟨1, one_pos, SymmetricAlgebra.ι k V m, ι_mem_coinvariants_symmetricAlgebra hm,
    SymmetricAlgebra.ι_mem_homogeneousSubmodule k V m, by simp [hφm]⟩

end TauCeti
