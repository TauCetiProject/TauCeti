/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.SecondMoment.LatticeGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The standard principal level and finite-adelic equivalence of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ`, prime `N = π conj(π)`, level primes `p₀, p₁`, chosen places
`S.chosen i` (`i : Fin 2`), and a distinguished index `k₀ : κ`.

In `TauCeti.NumberTheory.SecondMoment.LatticeGroup`, the lattice stabiliser
`K = S.latticeStabilizer` and the principal congruence subgroup `K(M) = S.principalLevel` live in
the lattice-basis unitary group `S.latticeUnitaryGroup k₀`. On the other hand, automorphic forms on
a framed hermitian space `V` live on the standard adelic unitary group, whose finite part is
`finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)` in orthonormal local bases.

This file defines the principal level at the chosen places of `S` in orthonormal local bases,
`S.stdPrincipalLevel`, and constructs the finite-adelic isomorphism `S.finiteEquiv` identifying
`finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)` with `S.latticeUnitaryGroup k₀` for any framed
hermitian space `V` whose Gram matrix is the split Gram matrix of `S`, twisted by a finite adelic
point `η` of `U(X₀)`. When the finite frame of `V` is a scalar multiple of
`ι(η) · besselLatticeBasis · x`, `S.finiteEquiv` is conjugation by `x`. When `x ∈ GL_r(Ô)` is
integral, it identifies the integral subgroup `K₀` with `K` and `S.stdPrincipalLevel` with
`S.principalLevel k₀`; if moreover `x` reduces to `1` at every chosen place, it matches reduction
at the chosen places.

## Main definitions

* `TauCeti.SecondMoment.Filling.stdPrincipalLevel`: the open principal level at the chosen places
  of `S` in orthonormal local bases.
* `TauCeti.SecondMoment.Filling.finiteEquiv`: the isomorphism
  `finiteAdelicUnitaryGroup E (BesselIndex ϱ κ) ≃* S.latticeUnitaryGroup k₀` induced by the finite
  frame of `V`, the lattice basis of `S`, and conjugation by `S.inclHFin k₀ η`.

## Main results

* `TauCeti.SecondMoment.Filling.isUnitaryLevel_stdPrincipalLevel`,
  `TauCeti.SecondMoment.Filling.mem_stdPrincipalLevel_iff`,
  `TauCeti.SecondMoment.Filling.conj_mem_stdPrincipalLevel`: `S.stdPrincipalLevel` is a unitary
  level normalised by the integral subgroup `K₀`.
* `TauCeti.SecondMoment.Filling.rightInvariant_mul_ofFinite_of_mem_integralAdelicUnitaryGroup`:
  right translation by an integral element preserves right invariance under `S.stdPrincipalLevel`.
* `TauCeti.SecondMoment.Filling.coe_finiteEquiv_eq_conj`: when the finite frame of `V` has the
  form `u • ι(η) · besselLatticeBasis · x`, `S.finiteEquiv` acts by conjugation by `x`.
* `TauCeti.SecondMoment.Filling.finiteEquiv_mem_latticeStabilizer_iff`: for integral `x`,
  `S.finiteEquiv` carries `K₀` to `K`.
* `TauCeti.SecondMoment.Filling.reduction_finiteEquiv_iff`: when `x` is integral and reduces to `1`
  at the chosen places, `S.finiteEquiv` matches `S.reduction k₀` with the standard reduction
  `residuePi`.
* `TauCeti.SecondMoment.Filling.mem_stdPrincipalLevel_iff_finiteEquiv_mem_principalLevel`: for any
  integral `x`, `g ∈ S.stdPrincipalLevel` iff `S.finiteEquiv g ∈ S.principalLevel k₀`.
* `TauCeti.SecondMoment.Filling.finiteEquiv_finiteRationalEmbedding`: on rational points of `V`,
  `S.finiteEquiv` agrees with `S.ratToFin k₀` conjugated by `(S.inclHFin k₀ η)⁻¹`.

## References

* Adapted from `New.Filling.stdPrincipalLevel`, `New.Filling.Fits.finiteEquiv`,
  `New.Filling.Fits.exists_coe_finiteEquiv_eq_conj`,
  `New.Filling.Fits.finiteEquiv_mem_latticeStabilizer_iff`,
  `New.Filling.Fits.reduction_finiteEquiv_iff`, `New.Filling.Fits.mem_stdPrincipalLevel_iff` and
  `New.Filling.Fits.hasLevel_mul_right` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/PoincareSeries.lean`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### The principal level at the chosen places in orthonormal local bases -/

/-- The principal level at the chosen places of `S` in orthonormal local bases: the open subgroup
of `finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)` consisting of integral matrices that reduce to
`1` at every chosen place above `p₀` and `p₁`. -/
def stdPrincipalLevel : OpenSubgroup (finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) :=
  ⟨residueLevel E (BesselIndex ϱ κ) (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⊥,
    (isUnitaryLevel_residueLevel (Set.finite_range _)).isOpen⟩

/-- The underlying subgroup of `S.stdPrincipalLevel` is the residue level of `⊥` at the chosen
places of `S`. -/
theorem stdPrincipalLevel_def :
    S.stdPrincipalLevel.toSubgroup =
      residueLevel E (BesselIndex ϱ κ) (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⊥ :=
  (rfl)

/-- `S.stdPrincipalLevel` is a unitary level (an open subgroup of the integral subgroup `K₀`). -/
theorem isUnitaryLevel_stdPrincipalLevel : IsUnitaryLevel S.stdPrincipalLevel.toSubgroup :=
  isUnitaryLevel_residueLevel (Set.finite_range _)

/-- `S.stdPrincipalLevel` is contained in the integral subgroup `K₀`. -/
theorem stdPrincipalLevel_le_integralAdelicUnitaryGroup :
    S.stdPrincipalLevel.toSubgroup ≤ integralAdelicUnitaryGroup E (BesselIndex ϱ κ) :=
  fun _ hg ↦ (mem_residueLevel_iff.1 hg).1

/-- An element of `finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)` lies in `S.stdPrincipalLevel`
exactly when it is integral and reduces to `1` at every chosen place of `S`. -/
theorem mem_stdPrincipalLevel_iff {g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)} :
    g ∈ S.stdPrincipalLevel ↔
      ∃ hg : g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ),
        integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
          (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, hg⟩ = 1 :=
  mem_residueLevel_iff.trans <| by simp only [Subgroup.mem_bot]

/-- An integral element lies in `S.stdPrincipalLevel` iff it reduces to `1` at every chosen place
of `S`. -/
@[simp]
theorem coe_mem_stdPrincipalLevel_iff {g : integralAdelicUnitaryGroup E (BesselIndex ϱ κ)} :
    (g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) ∈ S.stdPrincipalLevel ↔
      integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
        (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) g = 1 :=
  coe_mem_residueLevel_iff.trans Subgroup.mem_bot

/-- `S.stdPrincipalLevel` is normalised by the integral subgroup `K₀`. -/
theorem conj_mem_stdPrincipalLevel {k : integralAdelicUnitaryGroup E (BesselIndex ϱ κ)}
    {u : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)} (hu : u ∈ S.stdPrincipalLevel) :
    (k : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))⁻¹ * u * k ∈ S.stdPrincipalLevel := by
  obtain ⟨hu_int, hu_red⟩ := S.mem_stdPrincipalLevel_iff.1 hu
  have hmem : (k : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))⁻¹ * u * k ∈
      integralAdelicUnitaryGroup E (BesselIndex ϱ κ) :=
    mul_mem (mul_mem (inv_mem k.property) hu_int) k.property
  refine S.mem_stdPrincipalLevel_iff.2 ⟨hmem, ?_⟩
  have hsub : (⟨(k : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))⁻¹ * u * k, hmem⟩ :
      integralAdelicUnitaryGroup E (BesselIndex ϱ κ)) = k⁻¹ * ⟨u, hu_int⟩ * k := rfl
  rw [hsub, map_mul, map_mul, map_inv, hu_red, mul_one, inv_mul_cancel]

/-- Right translation by an integral element preserves right invariance under `S.stdPrincipalLevel`,
since `S.stdPrincipalLevel` is normalised by the integral subgroup `K₀`. -/
theorem rightInvariant_mul_ofFinite_of_mem_integralAdelicUnitaryGroup
    {s : BesselIndex ϱ κ → ℤˣ} {α : Type*} {z : adelicUnitaryGroup E s → α}
    (hz : ∀ u ∈ S.stdPrincipalLevel, ∀ g, z (g * adelicUnitaryGroup.ofFinite E s u) = z g)
    (k : integralAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
    ∀ u ∈ S.stdPrincipalLevel, ∀ g,
      z (g * adelicUnitaryGroup.ofFinite E s u * adelicUnitaryGroup.ofFinite E s k) =
        z (g * adelicUnitaryGroup.ofFinite E s k) := by
  intro u hu g
  have hswap : g * adelicUnitaryGroup.ofFinite E s u * adelicUnitaryGroup.ofFinite E s k =
      g * adelicUnitaryGroup.ofFinite E s k *
        adelicUnitaryGroup.ofFinite E s
          ((k : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ))⁻¹ * u * k) := by
    simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  rw [hswap]
  exact hz _ (S.conj_mem_stdPrincipalLevel hu) _

/-! ### Finite-adelic equivalence between orthonormal local bases and the lattice basis -/

section FiniteEquiv

variable {s : BesselIndex ϱ κ → ℤˣ} (k₀ : κ) (V : FramedHermitianSpace E s)
  (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
  (η : finiteAdelicUnitaryGroup E κ)

/-- The isomorphism from the standard finite adelic unitary group onto `S.latticeUnitaryGroup k₀`:
conjugate by the finite frame `V.frame.2`, change to the lattice basis via `S.toLatticeBasis k₀`,
and conjugate by `(S.inclHFin k₀ η)⁻¹`. -/
def finiteEquiv :
    finiteAdelicUnitaryGroup E (BesselIndex ϱ κ) ≃* S.latticeUnitaryGroup k₀ :=
  (MulEquiv.subgroupCongr unitaryGroupOf_one.symm).trans <|
    (unitaryGroupOf.frameEquiv V.star_mul_gram_mul_snd).symm.trans <|
      (MulEquiv.subgroupCongr (congrArg unitaryGroupOf <| by
        rw [hJ, map_splitGram, map_middleGram, map_natCast])).trans <|
        (S.toLatticeBasis k₀).trans (MulAut.conj (S.inclHFin k₀ η)⁻¹)

/-- Explicit matrix formula for `S.finiteEquiv`. -/
theorem coe_finiteEquiv (g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
    (S.finiteEquiv k₀ V hJ η g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (S.inclHFin k₀ η : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])⁻¹ *
        ((besselLatticeBasis κ k₀ ϱ S.π)⁻¹ *
          (V.frame.2 * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * V.frame.2⁻¹) *
          besselLatticeBasis κ k₀ ϱ S.π) *
        (S.inclHFin k₀ η : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) := by
  simp only [finiteEquiv, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv,
    Subgroup.coe_mul, Subgroup.coe_inv, coe_toLatticeBasis, MulEquiv.subgroupCongr_apply,
    unitaryGroupOf.coe_frameEquiv_symm]

/-- Explicit matrix formula for `(S.finiteEquiv k₀ V hJ η).symm`. -/
theorem coe_finiteEquiv_symm (g : S.latticeUnitaryGroup k₀) :
    ((S.finiteEquiv k₀ V hJ η).symm g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      V.frame.2⁻¹ *
        (besselLatticeBasis κ k₀ ϱ S.π *
          ((S.inclHFin k₀ η : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
            (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
            (S.inclHFin k₀ η : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])⁻¹) *
          (besselLatticeBasis κ k₀ ϱ S.π)⁻¹) *
        V.frame.2 := by
  have h := S.coe_finiteEquiv k₀ V hJ η ((S.finiteEquiv k₀ V hJ η).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]
  simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel,
    mul_one]

/-- On rational points of `V`, `S.finiteEquiv` agrees with `S.ratToFin k₀` conjugated by
`(S.inclHFin k₀ η)⁻¹`. -/
theorem finiteEquiv_finiteRationalEmbedding (γ : unitaryGroupOf V.gram) :
    S.finiteEquiv k₀ V hJ η (V.finiteRationalEmbedding γ) =
      (S.inclHFin k₀ η)⁻¹ *
        S.ratToFin k₀ (MulEquiv.subgroupCongr (congrArg unitaryGroupOf hJ) γ) *
        S.inclHFin k₀ η := by
  apply Subtype.ext
  simp only [coe_finiteEquiv, V.coe_finiteRationalEmbedding, Subgroup.coe_mul, Subgroup.coe_inv,
    coe_ratToFin, MulEquiv.subgroupCongr_apply, mul_assoc, mul_inv_cancel_left]

variable {k₀ V hJ η}

/-- When the finite frame `V.frame.2` is a scalar multiple of `ι(η) · besselLatticeBasis · x`,
`S.finiteEquiv` acts by conjugation by `x`. -/
theorem coe_finiteEquiv_eq_conj
    {x : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]} {u : 𝔸ᶠ[E]ˣ}
    (hframe : (V.frame.2 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (u : 𝔸ᶠ[E]) • (((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv η) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π * x :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]))
    (g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
    (S.finiteEquiv k₀ V hJ η g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      x * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * x⁻¹ := by
  set D : GL (BesselIndex ϱ κ) 𝔸ᶠ[E] := Matrix.GeneralLinearGroup.diagonal fun _ ↦ u
  set H : GL (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv η) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])
  set B : GL (BesselIndex ϱ κ) 𝔸ᶠ[E] := besselLatticeBasis κ k₀ ϱ S.π
  have hD_val : (D : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      Matrix.diagonal fun _ ↦ (u : 𝔸ᶠ[E]) := rfl
  have hframeGL : V.frame.2 = H * B * x * D := by
    apply Units.ext
    rw [hframe]
    ext i j
    simp only [Units.val_mul, hD_val, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      mul_comm (u : 𝔸ᶠ[E])]
  have hD_comm (M : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : D * M = M * D := by
    apply Units.ext
    ext i j
    simp only [Units.val_mul, hD_val, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hD_conj : D * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * D⁻¹ = g := by
    rw [hD_comm, mul_inv_cancel_right]
  rw [S.coe_finiteEquiv, S.coe_inclHFin, hframeGL]
  calc (B⁻¹ * H * B)⁻¹ * (B⁻¹ * (H * B * x * D * g * (H * B * x * D)⁻¹) * B) * (B⁻¹ * H * B)
      = (B⁻¹ * H * B)⁻¹ * (B⁻¹ * (H * B * x * (D * g * D⁻¹) * (H * B * x)⁻¹) * B) *
          (B⁻¹ * H * B) := by
        simp only [_root_.mul_inv_rev, mul_assoc]
    _ = (B⁻¹ * H * B)⁻¹ * (B⁻¹ * (H * B * x * g * (H * B * x)⁻¹) * B) * (B⁻¹ * H * B) := by
        rw [hD_conj]
    _ = x * g * x⁻¹ := by
        simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
          inv_mul_cancel, mul_one]

/-- Under the fitting frame equation with an integral matrix `x ∈ GL_r(Ô)`, `S.finiteEquiv g` lies
in `S.latticeStabilizer k₀` iff `g` lies in the integral subgroup `K₀`. -/
theorem finiteEquiv_mem_latticeStabilizer_iff
    {x : GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)} {u : 𝔸ᶠ[E]ˣ}
    (hframe : (V.frame.2 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (u : 𝔸ᶠ[E]) • (((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv η) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π *
        FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) x : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]))
    {g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)} :
    S.finiteEquiv k₀ V hJ η g ∈ S.latticeStabilizer k₀ ↔
      g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ) := by
  rw [S.mem_latticeStabilizer_iff_mem_range_integralGL,
    mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL,
    S.coe_finiteEquiv_eq_conj hframe g]
  have hx : FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) x ∈
      (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range := ⟨x, rfl⟩
  rw [Subgroup.mul_mem_cancel_right _ (inv_mem hx), Subgroup.mul_mem_cancel_left _ hx]

/-- Under the fitting frame equation with an integral matrix `x ∈ GL_r(Ô)`, the reduction of
`S.finiteEquiv g` at a chosen place `w` is the conjugate by the reduction of `x` of the standard
reduction of `g` at `w`. -/
theorem reduction_finiteEquiv_apply
    {x : GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)} {u : 𝔸ᶠ[E]ˣ}
    (hframe : (V.frame.2 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (u : 𝔸ᶠ[E]) • (((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv η) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π *
        FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) x : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]))
    {g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)}
    (h : S.finiteEquiv k₀ V hJ η g ∈ S.latticeStabilizer k₀)
    (h' : g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ))
    (i : Fin 2) (w : S.chosen i) :
    S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g, h⟩ i w =
      FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
        (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) x ⟨i, w⟩ *
      integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
        (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, h'⟩ ⟨i, w⟩ *
      (FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
        (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) x ⟨i, w⟩)⁻¹ := by
  obtain ⟨a, ha⟩ := (integralAdelicUnitaryGroupEquiv E (BesselIndex ϱ κ)).surjective ⟨g, h'⟩
  have ha_val : FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) a.val =
      (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) := by
    simpa only [coe_integralAdelicUnitaryGroupEquiv] using
      congrArg (fun z : integralAdelicUnitaryGroup E (BesselIndex ϱ κ) ↦
        (z.val : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])) ha
  have hconj : FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (x * a.val * x⁻¹) =
      ((S.finiteEquiv k₀ V hJ η g : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) := by
    rw [map_mul, map_mul, map_inv, ha_val, S.coe_finiteEquiv_eq_conj hframe g]
  rw [S.reduction_apply_of_integralGL hconj i w]
  simp only [map_mul, map_inv, ← ha,
    integralAdelicUnitaryGroup.residuePi_integralAdelicUnitaryGroupEquiv,
    FiniteAdeleRing.integralGLResiduePi_apply, GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

/-- Under the fitting frame equation with an integral matrix `x ∈ GL_r(Ô)` reducing to `1` at every
chosen place, `S.finiteEquiv` matches `S.reduction k₀` with the standard reduction `residuePi`. -/
theorem reduction_finiteEquiv_iff
    {x : GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)} {u : 𝔸ᶠ[E]ˣ}
    (hx : FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
      (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) x = 1)
    (hframe : (V.frame.2 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (u : 𝔸ᶠ[E]) • (((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv η) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π *
        FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) x : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]))
    (g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) (t : S.ResidueGL) :
    (∃ h : S.finiteEquiv k₀ V hJ η g ∈ S.latticeStabilizer k₀,
        S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g, h⟩ = t) ↔
      ∃ h : g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ),
        integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
          (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, h⟩ = Sigma.uncurry t := by
  have hred (h : S.finiteEquiv k₀ V hJ η g ∈ S.latticeStabilizer k₀)
      (h' : g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ))
      (i : Fin 2) (w : S.chosen i) :
      S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g, h⟩ i w =
        integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
          (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, h'⟩ ⟨i, w⟩ := by
    rw [S.reduction_finiteEquiv_apply hframe h h' i w, hx, Pi.one_apply, one_mul, inv_one, mul_one]
  refine ⟨fun ⟨h, ht⟩ ↦ ⟨(S.finiteEquiv_mem_latticeStabilizer_iff hframe).1 h, ?_⟩,
    fun ⟨h, ht⟩ ↦ ⟨(S.finiteEquiv_mem_latticeStabilizer_iff hframe).2 h, ?_⟩⟩
  · funext ⟨i, w⟩
    exact (hred h _ i w).symm.trans (congrFun (congrFun ht i) w)
  · funext i w
    exact (hred _ h i w).trans (congrFun ht ⟨i, w⟩)

/-- Under the fitting frame equation with an integral matrix `x ∈ GL_r(Ô)`, `g` lies in
`S.stdPrincipalLevel` iff `S.finiteEquiv g` lies in `S.principalLevel k₀`. -/
theorem mem_stdPrincipalLevel_iff_finiteEquiv_mem_principalLevel
    {x : GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)} {u : 𝔸ᶠ[E]ˣ}
    (hframe : (V.frame.2 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (u : 𝔸ᶠ[E]) • (((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv η) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π *
        FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) x : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]))
    {g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)} :
    g ∈ S.stdPrincipalLevel ↔ S.finiteEquiv k₀ V hJ η g ∈ S.principalLevel k₀ := by
  rw [S.mem_stdPrincipalLevel_iff, S.mem_principalLevel_iff]
  have hconj (h : S.finiteEquiv k₀ V hJ η g ∈ S.latticeStabilizer k₀)
      (h' : g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
      S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g, h⟩ = 1 ↔
        integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
          (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, h'⟩ = 1 := by
    simp only [funext_iff, Pi.one_apply, Sigma.forall, S.reduction_finiteEquiv_apply hframe h h',
      mul_inv_eq_one, mul_eq_left]
  exact ⟨fun ⟨h', hred⟩ ↦
      ⟨(S.finiteEquiv_mem_latticeStabilizer_iff hframe).2 h', (hconj _ h').2 hred⟩,
    fun ⟨h, hred⟩ ↦
      ⟨(S.finiteEquiv_mem_latticeStabilizer_iff hframe).1 h, (hconj h _).1 hred⟩⟩

end FiniteEquiv

end TauCeti.SecondMoment.Filling
