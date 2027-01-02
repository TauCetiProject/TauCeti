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

Let `(A, A⁺)` be a Huber pair, let `x` be a point of `Spa (A, A⁺)`, and write `V x` for the
valuation ring of the completed residue field of `x`. The rings `V x` do not vary continuously in
`x`. But if a family of points `y i` converges to `x` along a proper filter `l`, and `ϖ ∈ A⁺` is
topologically nilpotent and does not vanish at `x`, for example a pseudouniformiser of a Tate ring,
then `V x` embeds over `A⁺` into the ring of separated germs of the `V (y i)` along `l` and `ϖ`.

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

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {ι : Type*} {l : Filter ι} {S : Pair A} {y : ι → spa S.plus} {x : spa S.plus} {ϖ : S.plus}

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
  have hy' := (continuous_subtypeVal.tendsto x).comp hy
  exact (eventually_valuation_le_of_tendsto hy' hab hb).mono fun i hi ↦
    (algebraMap_dvd_algebraMap_iff S (y i)).2 hi.1

/-- An element of `A⁺` which does not vanish at `y i` eventually along `l` is a nonzerodivisor in
the ring of separated germs along it of the valuation rings of the completed residue fields at the
`y i`. -/
theorem algebraMap_adicGerm_mem_nonZeroDivisors
    (hϖ : ∀ᶠ i in l, (y i).val.valuation (ϖ : A) ≠ 0) :
    algebraMap S.plus (AdicGerm l fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ) ϖ ∈
        nonZeroDivisors _ := by
  rw [AdicGerm.algebraMap_apply]
  exact AdicGerm.mk_mem_nonZeroDivisors <| hϖ.mono fun i hi ↦
    mem_nonZeroDivisors_of_ne_zero ((algebraMap_eq_zero_iff S (y i)).not.2 hi)

/-- The ring of separated germs of the valuation rings of completed residue fields along a proper
filter and a topologically nilpotent element is not zero. -/
theorem nontrivial_adicGerm [l.NeBot] (hϖ : IsTopologicallyNilpotent (ϖ : A)) :
    Nontrivial (AdicGerm l fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ) :=
  AdicGerm.nontrivial <| .of_forall fun _ ↦
    (isAdicComplete (O := S.plus) hϖ).toIsHausdorff.not_isUnit_of_span_singleton

/-- **Completed residue fields at limits of points.** Let the points `y i` converge to `x` along a
proper filter `l`, and let `ϖ ∈ A⁺` be topologically nilpotent and not zero at `x`. Then the
valuation ring of the completed residue field at `x` embeds over `A⁺` into the ring of separated
germs along `ϖ` of the valuation rings of the completed residue fields at the `y i`. -/
theorem exists_algHom_adicGerm_injective [l.NeBot] (hy : Tendsto y l (𝓝 x))
    (hϖ : IsTopologicallyNilpotent (ϖ : A)) (hx : x.val.valuation (ϖ : A) ≠ 0) :
    ∃ ψ : ResidueFieldIntegers S x →ₐ[S.plus]
      AdicGerm l fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ,
      Function.Injective ψ := by
  have hc (i) := isAdicComplete (O := S.plus) (x := y i) hϖ
  have := AdicGerm.isAdicComplete_algebraMap (l := l) (A := fun i ↦ ResidueFieldIntegers S (y i)) ϖ
  have hdvd (a b : S.plus) := algebraMap_adicGerm_dvd_of_tendsto (ϖ := ϖ) hy (a := a) (b := b)
  have hy' := (continuous_subtypeVal.tendsto x).comp hy
  have hpow (n : ℕ) : algebraMap S.plus (AdicGerm l
      fun i ↦ algebraMap S.plus (ResidueFieldIntegers S (y i)) ϖ) (ϖ ^ n) ∈ nonZeroDivisors _ := by
    rw [map_pow]
    exact pow_mem (algebraMap_adicGerm_mem_nonZeroDivisors <|
      (eventually_valuation_le_of_tendsto hy' le_rfl hx).mono fun _ ↦ And.right) n
  obtain ⟨ψ⟩ := IsAdicComplete.nonempty_algHom_of_dense_fractions (V := ResidueFieldIntegers S x)
    (mem_nonZeroDivisors_of_ne_zero ((algebraMap_eq_zero_iff S x).not.2 hx))
    (fun b hb ↦ by
      have hb := nonZeroDivisors.ne_zero hb
      obtain ⟨n, hn⟩ := exists_dvd_algebraMap_pow hϖ hb
      obtain ⟨c, hc⟩ := hdvd (ϖ ^ n) b hb (by rwa [map_pow])
      exact (mul_mem_nonZeroDivisors.1 (hc ▸ hpow n)).1)
    (fun a b hb ↦ hdvd a b (nonZeroDivisors.ne_zero hb))
    (fun z ↦ by
      simpa only [pow_one, mem_nonZeroDivisors_iff_ne_zero] using
        exists_algebraMap_pow_mul_dvd hϖ hx z 1)
  refine ⟨ψ, (injective_iff_map_eq_zero ψ).2 fun z hz ↦ by_contra fun hz0 ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_dvd_algebraMap_pow hϖ hz0
  have h0 := map_dvd ψ hn
  rw [hz, ← map_pow, AlgHom.commutes, zero_dvd_iff] at h0
  have := nontrivial_adicGerm (l := l) (y := y) hϖ
  exact zero_notMem_nonZeroDivisors (h0 ▸ hpow n)

end TauCeti.ValuationSpectrum.ResidueFieldIntegers
