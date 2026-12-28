/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.FixedSubmodule.FiniteOrder
public import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.LinearAlgebra.LinearMap.Range
import Mathlib.Dynamics.FixedPoints.Basic
import TauCeti.LinearAlgebra.End.Basic

/-!
# Restricting an intertwiner to fixed vectors

Suppose `f ∘ₗ a = b ∘ₗ f`. The kernel of the restriction of `f` to fixed vectors identifies
with the fixed vectors in its kernel. The analogous statement for the cokernel requires lifting
fixed vectors through a quotient. For finite-order actions with invertible exponent this follows
by averaging a representative with `LinearMap.fixedNorm`. Without an invertible exponent, fixed
vectors still lift along a surjection if the action has finite orbits and the coinvariants of the
kernel are torsion-free (`LinearMap.restrictFixed_surjective_of_isAddTorsionFree`).

These identifications compute the index of the fixed part of an equivariant operator even when
only its kernel and cokernel are finite-dimensional. They enter the sign of a cyclic symmetry
on the determinant line.
-/

public section

namespace LinearMap

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) {a : M →ₗ[R] M} {b : N →ₗ[R] N}
  (h : f ∘ₗ a = b ∘ₗ f)

/-- Restrict an intertwiner to the fixed submodules of the two endomorphisms. -/
def restrictFixed : a.fixedSubmodule →ₗ[R] b.fixedSubmodule :=
  f.restrict fun _ hx ↦ mem_fixedSubmodule_iff.mpr <|
    (show Function.Semiconj f a b from LinearMap.congr_fun h).mapsTo_fixedPoints hx

/-- Restriction to fixed vectors leaves the value in the ambient module unchanged. -/
@[simp]
theorem coe_restrictFixed_apply (x : a.fixedSubmodule) :
    (f.restrictFixed h x : N) = f x :=
  (rfl)

/-- The kernel on fixed vectors is the preimage of the kernel under the inclusion. -/
theorem ker_restrictFixed :
    ker (f.restrictFixed h) = (ker f).comap a.fixedSubmodule.subtype := by
  rw [restrictFixed, ker_restrict]

/-- The kernel of the fixed part is the fixed part of the kernel. -/
def kerRestrictFixedEquiv :
    ker (f.restrictFixed h) ≃ₗ[R]
      (a.restrict fun _ hx ↦ map_mem_ker_of_comp_eq a h.symm hx).fixedSubmodule :=
  a.fixedSubmodule.equivSubtypeMap _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      rw [ker_restrictFixed, Submodule.map_comap_subtype, inf_comm]) ≪≫ₗ
    a.infFixedSubmoduleEquivRestrict (fun _ hx ↦ map_mem_ker_of_comp_eq a h.symm hx)

@[simp]
theorem kerRestrictFixedEquiv_apply (x : ker (f.restrictFixed h)) :
    ((f.kerRestrictFixedEquiv h x).val : M) = x.val := by
  simp [kerRestrictFixedEquiv]

@[simp]
theorem kerRestrictFixedEquiv_symm_apply
    (x : (a.restrict fun _ hx ↦ map_mem_ker_of_comp_eq a h.symm hx).fixedSubmodule) :
    (((f.kerRestrictFixedEquiv h).symm x).val : M) = x.val := by
  simp [kerRestrictFixedEquiv]

/-- If the source action has invertible finite exponent, every fixed vector in the image
has a fixed preimage. No order condition on the action outside the image is needed. -/
theorem range_restrictFixed {n : ℕ} (hn : IsUnit (n : R)) (ha : a ^ n = 1) :
    range (f.restrictFixed h) = (range f).comap b.fixedSubmodule.subtype := by
  ext y
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (f.coe_restrictFixed_apply h x).symm⟩
  rintro ⟨x, hx⟩
  apply ((range (f.restrictFixed h)).smul_mem_iff_of_isUnit hn).mp
  refine ⟨a.fixedNorm ha x, Subtype.ext ?_⟩
  have hpow (i : ℕ) : f ((a ^ i) x) = y := by
    rw [← Module.End.pow_apply_of_comp_eq h, hx,
      pow_apply_of_mem_fixedSubmodule _ y.property]
  rw [coe_restrictFixed_apply, coe_fixedNorm, map_sum]
  simp [hpow, Nat.cast_smul_eq_nsmul]

end Semiring

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {a : M →ₗ[R] M} {b : N →ₗ[R] N}
  (h : f ∘ₗ a = b ∘ₗ f) {n : ℕ} (hn : IsUnit (n : R)) (ha : a ^ n = 1) (hb : b ^ n = 1)

include hn ha in
/-- On fixed vectors the quotient by the image of `f` has kernel equal to the image of
the fixed part of `f`. -/
theorem ker_restrictFixed_mkQ :
    ker ((range f).mkQ.restrictFixed
      ((range f).mapQ_mkQ _ b (h := range_le_comap_range_of_comp_eq h.symm)).symm) =
      range (f.restrictFixed h) := by
  rw [range_restrictFixed f h hn ha, ker_restrictFixed, Submodule.ker_mkQ]

/-- The cokernel of the fixed part identifies with the fixed part of the cokernel
for actions of invertible finite exponent. -/
noncomputable def cokerRestrictFixedEquiv :
    (b.fixedSubmodule ⧸ range (f.restrictFixed h)) ≃ₗ[R]
      ((range f).mapQ (range f) b (range_le_comap_range_of_comp_eq h.symm)).fixedSubmodule :=
  (Submodule.quotEquivOfEq _ _ (f.ker_restrictFixed_mkQ h hn ha).symm).trans
    (quotKerEquivOfSurjective _ (range_eq_top.mp (by
      rw [range_restrictFixed _ _ hn hb, Submodule.range_mkQ, Submodule.comap_top])))

/-- The cokernel comparison takes the class of a fixed vector to its ambient class. -/
@[simp]
theorem cokerRestrictFixedEquiv_apply_mk (y : b.fixedSubmodule) :
    (f.cokerRestrictFixedEquiv h hn ha hb (Submodule.Quotient.mk y)).val =
      Submodule.Quotient.mk (y : N) := by
  rw [cokerRestrictFixedEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    quotKerEquivOfSurjective_apply_mk, coe_restrictFixed_apply, Submodule.mkQ_apply]

/-- **Lifting fixed vectors along a surjection with torsion-free coinvariants on the kernel.** Let
`L → M → N → 0` be exact and compatible with endomorphisms `c`, `a` and `b`, and let the kernel of
`L → M` be torsion. If every element of `M` is periodic under `a` and the coinvariants
`L ⧸ (c - 1) L` are torsion-free, every vector fixed by `b` lifts to a vector fixed by `a`. In
contrast to `LinearMap.range_restrictFixed`, no exponent has to be invertible. -/
theorem restrictFixed_surjective_of_isAddTorsionFree {L : Type*} [AddCommGroup L] [Module R L]
    {i : L →ₗ[R] M} {c : L →ₗ[R] L} (hc : i ∘ₗ c = a ∘ₗ i)
    (hi : ∀ z, i z = 0 → IsOfFinAddOrder z) (hif : Function.Exact i f)
    (hf : Function.Surjective f) (ha : ∀ x, x ∈ Function.periodicPts a)
    [IsAddTorsionFree (L ⧸ range (c - id))] : Function.Surjective (f.restrictFixed h) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨n, hn, hx⟩ := ha x
  -- The obstruction to `x` being fixed is `a x - x = i z`, and the `a`-orbit sum of `i z` vanishes.
  obtain ⟨z, hz⟩ := (hif (a x - x)).mp <| by
    rw [map_sub, ← comp_apply, h, comp_apply, mem_fixedSubmodule_iff.mp hy, sub_self]
  have hsum : IsOfFinAddOrder (∑ j ∈ Finset.range n, (c ^ j) z) := hi _ <| by
    have hpow (j : ℕ) : i ((c ^ j) z) = (a ^ (j + 1)) x - (a ^ j) x := by
      rw [← Module.End.pow_apply_of_comp_eq hc, hz, map_sub, pow_succ, mul_apply_eq_comp]
    rw [map_sum, Finset.sum_congr rfl fun j _ ↦ hpow j, Finset.sum_range_sub (fun j ↦ (a ^ j) x),
      pow_apply_eq_iterate, hx.eq, pow_zero, one_apply_eq_self, sub_self]
  -- Modulo `(c - 1) L` that sum is `n z`, so `z = c w - w` for some `w`.
  have hmk (j : ℕ) : (range (c - id)).mkQ ((c ^ j) z) = (range (c - id)).mkQ z := by
    have hcomp : (range (c - id)).mkQ ∘ₗ c = id ∘ₗ (range (c - id)).mkQ := by
      ext t
      exact (Submodule.Quotient.eq _).mpr ⟨t, rfl⟩
    rw [← Module.End.pow_apply_of_comp_eq hcomp, pow_apply_eq_iterate, id_coe, Function.iterate_id,
      id_eq]
  obtain ⟨w, hw⟩ : z ∈ range (c - id) := by
    have h0 : (range (c - id)).mkQ (∑ j ∈ Finset.range n, (c ^ j) z) = 0 :=
      ((range (c - id)).mkQ.toAddMonoidHom.isOfFinAddOrder hsum).eq_zero'
    rwa [map_sum, Finset.sum_congr rfl fun j _ ↦ hmk j, Finset.sum_const, Finset.card_range,
      nsmul_eq_zero_iff_right hn.ne', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  refine ⟨⟨x - i w, mem_fixedSubmodule_iff.mpr ?_⟩, Subtype.ext ?_⟩
  · rw [map_sub, ← comp_apply a, ← hc, comp_apply, sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← hz, ← hw,
      LinearMap.sub_apply, id_apply]
  · rw [coe_restrictFixed_apply, map_sub, hif.apply_apply_eq_zero, sub_zero]

end Ring

end LinearMap
