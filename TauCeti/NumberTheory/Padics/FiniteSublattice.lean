/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.RingHoms
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Data.ZMod.PiReduction
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi

/-!
# Integral and p-adic sublattices modulo a prime power

Sublattices of `ℤⁿ` containing `pᵏ ℤⁿ` and sublattices of `ℤ_pⁿ` containing `pᵏ ℤ_pⁿ`
have the same finite description: submodules of `(ℤ/pᵏ)ⁿ`. This gives an order isomorphism,
compatible with the inclusion of integral vectors into p-adic vectors. In particular it
preserves flags and the number of intermediate lattices. The additive quotients are identified
by the inclusion of integral vectors, and the p-adic lattice is the p-adic span of its integral
points. These finite correspondences are the lattice-counting input to comparisons of
integral and p-adic double-coset products.

The order and quotient isomorphisms allow any coordinate type. Finiteness of the coordinate
type is needed for the span identification and the finiteness of the intervals.
The exponent zero is included.

## References

* J. A. Rhodes and T. R. Shemanske, *Bruhat–Tits buildings and Hecke operators*,
  12 June 1998 author manuscript, §3.1 Proposition 3.2 and §3.2 Lemma 3.3.
  The bounded lattice correspondence here supplies the intermediate-lattice comparison.
-/

public noncomputable section

namespace TauCeti

variable (ι : Type*) (p k : ℕ) [Fact p.Prime]

/-- The coordinatewise inclusion of integral vectors into p-adic integral vectors. -/
def intVectorToPadic : (ι → ℤ) →ₗ[ℤ] (ι → ℤ_[p]) :=
  (Int.castAddHom ℤ_[p]).toIntLinearMap.compLeft ι

@[simp]
theorem intVectorToPadic_apply (x : ι → ℤ) (i : ι) :
    intVectorToPadic ι p x i = (x i : ℤ_[p]) := (rfl)

/-- Coordinatewise reduction of integral vectors modulo `pᵏ`. -/
def intVectorReduction : (ι → ℤ) →ₛₗ[Int.castRingHom (ZMod (p ^ k))] (ι → ZMod (p ^ k)) where
  __ := ZMod.piReduction ι (p ^ k)
  map_smul' _ _ := by ext; simp

omit [Fact p.Prime] in
/-- Integral reduction modulo `pᵏ` is the coordinatewise reduction `ZMod.piReduction ι (p ^ k)`. -/
theorem coe_intVectorReduction : ⇑(intVectorReduction ι p k) = ⇑(ZMod.piReduction ι (p ^ k)) :=
  (rfl)

/-- Coordinatewise reduction of p-adic integral vectors modulo `pᵏ`. -/
def padicVectorReduction : (ι → ℤ_[p]) →ₛₗ[PadicInt.toZModPow (p := p) k] (ι → ZMod (p ^ k)) where
  toFun x i := PadicInt.toZModPow k (x i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [Fact p.Prime] in
@[simp]
theorem intVectorReduction_apply (x : ι → ℤ) (i : ι) :
    intVectorReduction ι p k x i = (x i : ZMod (p ^ k)) := by
  rw [coe_intVectorReduction, ZMod.piReduction_apply]

@[simp]
theorem padicVectorReduction_apply (x : ι → ℤ_[p]) (i : ι) :
    padicVectorReduction ι p k x i = PadicInt.toZModPow k (x i) := (rfl)

omit [Fact p.Prime] in
/-- Integral vectors surject onto the finite residue vectors. -/
theorem intVectorReduction_surjective : Function.Surjective (intVectorReduction ι p k) := by
  rw [coe_intVectorReduction]
  exact ZMod.piReduction_surjective ι (p ^ k)

/-- P-adic integral vectors surject onto the finite residue vectors. -/
theorem padicVectorReduction_surjective : Function.Surjective (padicVectorReduction ι p k) :=
  Function.Surjective.piMap fun _ ↦ ZMod.ringHom_surjective (PadicInt.toZModPow k)

/-- P-adic reduction modulo `pᵏ` is continuous for the product topologies, the residue vectors
carrying the discrete topology. -/
theorem continuous_padicVectorReduction : Continuous (padicVectorReduction ι p k) :=
  continuous_pi fun i ↦ (PadicInt.continuous_toZModPow k).comp (continuous_apply i)

/-- Reduction commutes with the inclusion of integral vectors into p-adic vectors. -/
@[simp]
theorem padicVectorReduction_intVectorToPadic (x : ι → ℤ) :
    padicVectorReduction ι p k (intVectorToPadic ι p x) = intVectorReduction ι p k x := by
  ext; simp

/-- Reduction and integral inclusion commute as `ℤ`-linear maps. -/
@[simp]
theorem padicVectorReduction_comp_intVectorToPadic :
    (padicVectorReduction ι p k).toAddMonoidHom.toIntLinearMap.comp (intVectorToPadic ι p) =
      (intVectorReduction ι p k).toAddMonoidHom.toIntLinearMap := by
  ext x i
  simp

omit [Fact p.Prime] in
/-- The kernel of integral reduction consists exactly of the multiples of `pᵏ`. -/
theorem mem_ker_intVectorReduction_iff (x : ι → ℤ) :
    x ∈ LinearMap.ker (intVectorReduction ι p k) ↔ ∃ y : ι → ℤ, x = (p : ℤ) ^ k • y := by
  rw [LinearMap.mem_ker, coe_intVectorReduction, ← AddMonoidHom.mem_ker, ← Nat.cast_pow]
  exact ZMod.mem_ker_piReduction_iff ι (p ^ k) x

/-- The kernel of p-adic reduction consists exactly of the multiples of `pᵏ`. -/
theorem mem_ker_padicVectorReduction_iff (x : ι → ℤ_[p]) :
    x ∈ LinearMap.ker (padicVectorReduction ι p k) ↔ ∃ y : ι → ℤ_[p], x = (p : ℤ_[p]) ^ k • y := by
  have h (i : ι) : PadicInt.toZModPow k (x i) = 0 ↔ ∃ y, x i = (p : ℤ_[p]) ^ k * y := by
    rw [PadicInt.toZModPow_eq_zero_iff_dvd, dvd_def]
  rw [LinearMap.mem_ker, funext_iff]
  simp only [padicVectorReduction_apply, Pi.zero_apply, h]
  constructor
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, by simp⟩

/-- Sublattices of `ℤⁿ` containing `pᵏ ℤⁿ`, expressed as the interval above the reduction
kernel, correspond to sublattices of `ℤ_pⁿ` containing `pᵏ ℤ_pⁿ`. Both correspondences use the
same submodule of `(ℤ/pᵏ)ⁿ`. -/
def pPowerSublatticeEquiv :
    Set.Ici (LinearMap.ker (intVectorReduction ι p k)) ≃o
      Set.Ici (LinearMap.ker (padicVectorReduction ι p k)) :=
  (LinearMap.submoduleComapOrderIsoOfSurjective (intVectorReduction ι p k)
    (intVectorReduction_surjective ι p k)).symm.trans
      (LinearMap.submoduleComapOrderIsoOfSurjective (padicVectorReduction ι p k)
        (padicVectorReduction_surjective ι p k))

/-- Membership in the p-adic sublattice is tested in the common finite residue module. -/
theorem mem_pPowerSublatticeEquiv_iff
    (L : Set.Ici (LinearMap.ker (intVectorReduction ι p k))) (x : ι → ℤ_[p]) :
    x ∈ (pPowerSublatticeEquiv ι p k L).val ↔
      padicVectorReduction ι p k x ∈ L.val.map (intVectorReduction ι p k) := by
  simp only [pPowerSublatticeEquiv, OrderIso.trans_apply,
    LinearMap.coe_submoduleComapOrderIsoOfSurjective,
    LinearMap.submoduleComapOrderIsoOfSurjective_symm_apply, Submodule.mem_comap]

/-- On integral vectors the corresponding p-adic sublattice has exactly the original
membership condition. In particular, taking integral points recovers the integral lattice. -/
@[simp]
theorem intVectorToPadic_mem_pPowerSublatticeEquiv_iff
    (L : Set.Ici (LinearMap.ker (intVectorReduction ι p k))) (x : ι → ℤ) :
    intVectorToPadic ι p x ∈ (pPowerSublatticeEquiv ι p k L).val ↔ x ∈ L.val := by
  rw [mem_pPowerSublatticeEquiv_iff, padicVectorReduction_intVectorToPadic,
    ← Submodule.mem_comap, Submodule.comap_map_eq_self L.property]

/-- Taking integral vectors is the inverse of the prime-power sublattice correspondence. -/
@[simp]
theorem mem_pPowerSublatticeEquiv_symm_iff
    (P : Set.Ici (LinearMap.ker (padicVectorReduction ι p k))) (x : ι → ℤ) :
    x ∈ ((pPowerSublatticeEquiv ι p k).symm P).val ↔ intVectorToPadic ι p x ∈ P.val := by
  rw [← intVectorToPadic_mem_pPowerSublatticeEquiv_iff ι p k
    ((pPowerSublatticeEquiv ι p k).symm P), OrderIso.apply_symm_apply]

/-- The corresponding lattices have canonically isomorphic `ℤ`-linear quotients. This preserves
indices and, for finite coordinate sets, the elementary divisors of the finite abelian quotients.
No finiteness assumption is needed to construct the isomorphism. -/
def pPowerSublatticeQuotientEquiv
    (L : Set.Ici (LinearMap.ker (intVectorReduction ι p k))) :
    ((ι → ℤ) ⧸ L.val) ≃ₗ[ℤ]
      ((ι → ℤ_[p]) ⧸ (pPowerSublatticeEquiv ι p k L).val.restrictScalars ℤ) := by
  let P := (pPowerSublatticeEquiv ι p k L).val
  let φ := (P.restrictScalars ℤ).mkQ ∘ₗ intVectorToPadic ι p
  have hker : LinearMap.ker φ = L.val := by
    ext x
    simp [φ, P, intVectorToPadic_mem_pPowerSublatticeEquiv_iff]
  have hφ : Function.Surjective φ := by
    intro a
    obtain ⟨x, rfl⟩ := (P.restrictScalars ℤ).mkQ_surjective a
    obtain ⟨z, hz⟩ := intVectorReduction_surjective ι p k (padicVectorReduction ι p k x)
    refine ⟨z, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply]
    apply (Submodule.Quotient.eq _).mpr
    apply (pPowerSublatticeEquiv ι p k L).property
    rw [LinearMap.mem_ker, map_sub, padicVectorReduction_intVectorToPadic, hz, sub_self]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)

/-- The quotient comparison is induced by the usual inclusion of integral vectors into
p-adic vectors. -/
@[simp]
theorem pPowerSublatticeQuotientEquiv_apply_mk
    (L : Set.Ici (LinearMap.ker (intVectorReduction ι p k))) (x : ι → ℤ) :
    pPowerSublatticeQuotientEquiv ι p k L (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (intVectorToPadic ι p x) := by
  simp only [pPowerSublatticeQuotientEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x

/-- For finitely many coordinates, the correspondence is the usual extension of scalars:
the corresponding p-adic lattice is the p-adic span of the integral lattice. -/
theorem pPowerSublatticeEquiv_eq_span [Finite ι]
    (L : Set.Ici (LinearMap.ker (intVectorReduction ι p k))) :
    (pPowerSublatticeEquiv ι p k L).val = Submodule.span ℤ_[p]
      (intVectorToPadic ι p '' (L.val : Set (ι → ℤ))) := by
  classical
  let := Fintype.ofFinite ι
  let S := Submodule.span ℤ_[p]
    (intVectorToPadic ι p '' (L.val : Set (ι → ℤ)))
  have hcast (x : ι → ℤ) (hx : x ∈ L.val) : intVectorToPadic ι p x ∈ S :=
    Submodule.subset_span ⟨x, hx, rfl⟩
  have hker : LinearMap.ker (padicVectorReduction ι p k) ≤ S := by
    intro x hx
    obtain ⟨y, rfl⟩ := (mem_ker_padicVectorReduction_iff ι p k x).mp hx
    have hsingle (i : ι) : (p : ℤ) ^ k • Pi.single i 1 ∈ L.val :=
      L.property ((mem_ker_intVectorReduction_iff ι p k _).mpr ⟨Pi.single i 1, rfl⟩)
    have heq : (p : ℤ_[p]) ^ k • y = ∑ i, y i •
        intVectorToPadic ι p ((p : ℤ) ^ k • Pi.single i 1) := by
      ext j
      simp [Pi.single_apply, mul_comm]
    rw [heq]
    exact Submodule.sum_mem S fun i _ ↦ S.smul_mem (y i) (hcast _ (hsingle i))
  refine le_antisymm (fun x hx ↦ ?_)
    (Submodule.span_le.mpr (Set.image_subset_iff.mpr fun z hz ↦
      (intVectorToPadic_mem_pPowerSublatticeEquiv_iff ι p k L z).mpr hz))
  obtain ⟨z, hz, hzx⟩ := (mem_pPowerSublatticeEquiv_iff ι p k L x).mp hx
  have hdiff : x - intVectorToPadic ι p z ∈
      LinearMap.ker (padicVectorReduction ι p k) := by
    rw [LinearMap.mem_ker, map_sub, padicVectorReduction_intVectorToPadic, ← hzx, sub_self]
  simpa using S.add_mem (hker hdiff) (hcast z hz)

/-- There are finitely many integral sublattices containing a fixed prime-power multiple
of the standard lattice. -/
instance [Finite ι] : Finite (Set.Ici (LinearMap.ker (intVectorReduction ι p k))) :=
  Finite.of_equiv (Submodule (ZMod (p ^ k)) (ι → ZMod (p ^ k)))
    (LinearMap.submoduleComapOrderIsoOfSurjective (intVectorReduction ι p k)
      (intVectorReduction_surjective ι p k)).toEquiv

/-- There are finitely many p-adic sublattices containing a fixed prime-power multiple
of the standard lattice. -/
instance [Finite ι] : Finite (Set.Ici (LinearMap.ker (padicVectorReduction ι p k))) :=
  Finite.of_equiv (Submodule (ZMod (p ^ k)) (ι → ZMod (p ^ k)))
    (LinearMap.submoduleComapOrderIsoOfSurjective (padicVectorReduction ι p k)
      (padicVectorReduction_surjective ι p k)).toEquiv

end TauCeti
