/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Integers
public import TauCeti.RingTheory.AdicCompletion.Germ

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DenseFractions

/-!
# Completed residue fields at limits of points

Let `(A, A⁺)` be a Huber pair with `A` a Tate ring, let `x` be a point of `Spa (A, A⁺)`, and write
`V x` for the valuation ring of the completed residue field of `x`. The rings `V x` do not vary
continuously in `x`. But if a family of points `y i` converges to `x` along a proper filter `l`,
then `V x` embeds over `A⁺` into the ring of separated germs of the `V (y i)` along `l`.

Indeed fractions of elements of `A⁺` are dense in `V x`. The conditions `|a| ≤ |b| ≠ 0` define open
subsets of `Spa (A, A⁺)`, so a divisibility `b ∣ a` between elements of `A⁺` which holds in `V x`
with `b ≠ 0` also holds in `V (y i)` eventually along `l`.

The embedding transfers a property from the points of a subset of the adic spectrum to the points of
its closure, if the property passes to rings of separated germs and is detected by injective maps.

## Main results

* `TauCeti.ValuationSpectrum.ResidueFieldIntegers.exists_algHom_adicGerm_injective`: the embedding
  into the ring of separated germs.
-/

public section

namespace TauCeti.ValuationSpectrum.ResidueFieldIntegers

open Filter Huber Topology

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {ι : Type*}
  {l : Filter ι}

section Huber

variable [IsHuberRing A] {S : Pair A} {y : ι → spa S.plus} {x : spa S.plus} {ϖ : S.plus}

/-- If `y i` converges to `x` along `l`, a divisibility `b ∣ a` between elements of `A⁺` which holds
in the valuation ring of the completed residue field at `x` with `b ≠ 0` also holds in the ring of
separated germs of the valuation rings at the `y i`. -/
theorem algebraMap_adicGerm_dvd_of_tendsto (hy : Tendsto y l (𝓝 x)) {a b : S.plus}
    (hb : algebraMap S.plus (ResidueFieldIntegers S x) b ≠ 0)
    (hab : algebraMap S.plus (ResidueFieldIntegers S x) b ∣ algebraMap S.plus _ a) :
    algebraMap S.plus (AdicGerm l fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ) b ∣
        algebraMap S.plus _ a := by
  rw [Ne, algebraMap_eq_zero_iff] at hb
  rw [algebraMap_dvd_algebraMap_iff] at hab
  rw [AdicGerm.algebraMap_apply, AdicGerm.algebraMap_apply]
  refine AdicGerm.mk_dvd_mk_of_eventually ?_
  filter_upwards [((continuous_subtypeVal.tendsto x).comp hy).eventually
    ((isOpen_basicOpen (a : A) (b : A)).mem_nhds
      ((mem_basicOpen_iff_valuation _ _ _).2 ⟨hab, hb⟩))] with i hi
  exact (algebraMap_dvd_algebraMap_iff S (y i)).2 ((mem_basicOpen_iff_valuation _ _ _).1 hi).1

/-- A unit of `A` which lies in `A⁺` is a nonzerodivisor in the ring of separated germs along it of
the valuation rings of completed residue fields. -/
theorem algebraMap_adicGerm_mem_nonZeroDivisors (hϖ : IsUnit (ϖ : A)) :
    algebraMap S.plus (AdicGerm l fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ) ϖ ∈
        nonZeroDivisors _ := by
  rw [AdicGerm.algebraMap_apply]
  exact AdicGerm.mk_mem_nonZeroDivisors <| .of_forall fun _ ↦
    mem_nonZeroDivisors_of_ne_zero (algebraMap_ne_zero hϖ)

/-- The ring of separated germs of the valuation rings of completed residue fields along a proper
filter and a topologically nilpotent element is not zero. -/
theorem nontrivial_adicGerm [l.NeBot] (hϖ : IsTopologicallyNilpotent (ϖ : A)) :
    Nontrivial (AdicGerm l fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ) :=
  AdicGerm.nontrivial <| .of_forall fun _ ↦
    (isAdicComplete (O := S.plus) hϖ).toIsHausdorff.not_isUnit_of_span_singleton

end Huber

variable [IsTateRing A] {S : Pair A} {y : ι → spa S.plus} {x : spa S.plus} {ϖ : S.plus}

/-- **Completed residue fields at limits of points.** Let the points `y i` converge to `x` along a
proper filter `l`. Then the valuation ring of the completed residue field at `x` embeds over `A⁺`
into the ring of separated germs of the valuation rings of the completed residue fields at the
`y i`. -/
theorem exists_algHom_adicGerm_injective [l.NeBot] (hy : Tendsto y l (𝓝 x))
    (hϖ : IsPseudoUniformizer (ϖ : A)) :
    ∃ ψ : ResidueFieldIntegers S x →ₐ[S.plus]
      AdicGerm l fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ,
      Function.Injective ψ := by
  have hc (i) := isAdicComplete (O := S.plus) (x := y i) hϖ.isTopologicallyNilpotent
  have := AdicGerm.isAdicComplete_algebraMap (l := l) (A := fun i ↦ ResidueFieldIntegers S (y i)) ϖ
  have hdvd (a b : S.plus) := algebraMap_adicGerm_dvd_of_tendsto (ϖ := ϖ) hy (a := a) (b := b)
  have hpow (n : ℕ) : algebraMap S.plus (AdicGerm l
      fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ) (ϖ ^ n) ∈ nonZeroDivisors _ := by
    rw [map_pow]
    exact pow_mem (algebraMap_adicGerm_mem_nonZeroDivisors hϖ.isUnit) n
  obtain ⟨ψ⟩ := IsAdicComplete.nonempty_algHom_of_dense_fractions (V := ResidueFieldIntegers S x)
    (algebraMap_ne_zero hϖ.isUnit)
    (fun b hb ↦ by
      obtain ⟨n, hn⟩ := exists_dvd_algebraMap_pow hϖ.isTopologicallyNilpotent hb
      obtain ⟨c, hc⟩ := hdvd (ϖ ^ n) b hb (by rwa [map_pow])
      exact (mul_mem_nonZeroDivisors.1 (hc ▸ hpow n)).1) hdvd
    (fun z ↦ by simpa only [pow_one] using exists_algebraMap_pow_mul_dvd hϖ z 1)
  refine ⟨ψ, (injective_iff_map_eq_zero ψ).2 fun z hz ↦ by_contra fun hz0 ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_dvd_algebraMap_pow hϖ.isTopologicallyNilpotent hz0
  have h0 := map_dvd ψ hn
  rw [hz, ← map_pow, AlgHom.commutes, zero_dvd_iff] at h0
  have := nontrivial_adicGerm (l := l) (y := y) hϖ.isTopologicallyNilpotent
  exact zero_notMem_nonZeroDivisors (h0 ▸ hpow n)

end TauCeti.ValuationSpectrum.ResidueFieldIntegers
