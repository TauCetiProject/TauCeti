/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.SecondMoment.LatticeGroup
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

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
  frame of `V`, the lattice basis of `S`, and conjugation by `(S.inclHFin k₀ η)⁻¹`.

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
* `TauCeti.SecondMoment.Filling.reduction_finiteEquiv_iff_of_commute`,
  `TauCeti.SecondMoment.Filling.reduction_finiteEquiv_iff`: when `x` is integral and its reduction
  at the chosen places commutes with `t` (in particular, when it reduces to `1`), `S.finiteEquiv`
  matches `S.reduction k₀` with the standard reduction `residuePi`.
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
  rw [← OpenSubgroup.mem_toSubgroup, S.stdPrincipalLevel_def]
  simpa only [SetLike.mem_coe, inv_inv] using (Subgroup.mem_set_normalizer_iff.1
    (inv_mem (integralAdelicUnitaryGroup_le_normalizer_residueLevel_bot k.property)) u).1
    (S.stdPrincipalLevel_def ▸ hu)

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
  have hz' : ∀ v ∈ (S.stdPrincipalLevel.toSubgroup.map (adelicUnitaryGroup.ofFinite E s) : Set _),
      ∀ g, z (g * v) = z g := by
    rintro _ ⟨v, hv, rfl⟩ g
    exact hz v hv g
  have hk : adelicUnitaryGroup.ofFinite E s k ∈ Subgroup.normalizer
      (S.stdPrincipalLevel.toSubgroup.map (adelicUnitaryGroup.ofFinite E s) : Set _) :=
    S.stdPrincipalLevel.toSubgroup.le_normalizer_map (adelicUnitaryGroup.ofFinite E s)
      (Subgroup.mem_map_of_mem _
        (integralAdelicUnitaryGroup_le_normalizer_residueLevel_bot k.property))
  exact Subgroup.rightInvariant_mul_of_mem_normalizer hz' hk _ (Subgroup.mem_map_of_mem _ hu) g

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
@[simp]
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
@[simp]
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
  set H : GL (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv η) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])
  set B : GL (BesselIndex ϱ κ) 𝔸ᶠ[E] := besselLatticeBasis κ k₀ ϱ S.π
  have hframeGL : GeneralLinearGroup.scalar (BesselIndex ϱ κ) u * (H * B * x) = V.frame.2 :=
    Units.ext <| (GeneralLinearGroup.coe_scalar_mul u (H * B * x)).trans hframe.symm
  have hconj : V.frame.2 * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * V.frame.2⁻¹ =
      (H * B * x) * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * (H * B * x)⁻¹ :=
    GeneralLinearGroup.forall_conj_eq_iff_exists_scalar_mul_eq.mpr ⟨u, hframeGL⟩ g
  rw [S.coe_finiteEquiv, S.coe_inclHFin, hconj]
  simp only [H, B, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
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
    (hg : g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ))
    (i : Fin 2) (w : S.chosen i) :
    S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g,
        (S.finiteEquiv_mem_latticeStabilizer_iff hframe).2 hg⟩ i w =
      FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
        (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) x ⟨i, w⟩ *
      integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
        (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, hg⟩ ⟨i, w⟩ *
      (FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
        (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) x ⟨i, w⟩)⁻¹ := by
  obtain ⟨a, ha⟩ := (integralAdelicUnitaryGroupEquiv E (BesselIndex ϱ κ)).surjective ⟨g, hg⟩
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

/-- Under the fitting frame equation with an integral matrix `x ∈ GL_r(Ô)` whose reduction at the
chosen places commutes with `Sigma.uncurry t`, `S.finiteEquiv` matches `S.reduction k₀ = t` with
`residuePi = Sigma.uncurry t`. -/
theorem reduction_finiteEquiv_iff_of_commute
    {x : GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)} {u : 𝔸ᶠ[E]ˣ}
    (hframe : (V.frame.2 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (u : 𝔸ᶠ[E]) • (((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv η) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π *
        FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) x : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]))
    {g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)} {t : S.ResidueGL}
    (hx : Commute (FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
      (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) x) (Sigma.uncurry t)) :
    (∃ h : S.finiteEquiv k₀ V hJ η g ∈ S.latticeStabilizer k₀,
        S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g, h⟩ = t) ↔
      ∃ h : g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ),
        integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
          (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, h⟩ = Sigma.uncurry t := by
  have hred (hg : g ∈ integralAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
      S.reduction k₀ ⟨S.finiteEquiv k₀ V hJ η g,
          (S.finiteEquiv_mem_latticeStabilizer_iff hframe).2 hg⟩ = t ↔
        integralAdelicUnitaryGroup.residuePi E (BesselIndex ϱ κ)
          (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, hg⟩ = Sigma.uncurry t := by
    simp only [funext_iff, Sigma.forall, S.reduction_finiteEquiv_apply hframe hg]
    refine forall₂_congr fun i w ↦ ?_
    have hcomm : FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
        (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) x ⟨i, w⟩ * t i w =
        t i w * FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
          (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) x ⟨i, w⟩ :=
      congrFun hx.eq ⟨i, w⟩
    rw [mul_inv_eq_iff_eq_mul, ← hcomm, mul_right_inj]
    rfl
  exact ⟨fun ⟨h, ht⟩ ↦
      ⟨(S.finiteEquiv_mem_latticeStabilizer_iff hframe).1 h, (hred _).1 ht⟩,
    fun ⟨hg, ht⟩ ↦
      ⟨(S.finiteEquiv_mem_latticeStabilizer_iff hframe).2 hg, (hred hg).2 ht⟩⟩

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
          (fun w : Σ i : Fin 2, S.chosen i ↦ w.2.val) ⟨g, h⟩ = Sigma.uncurry t :=
  S.reduction_finiteEquiv_iff_of_commute hframe (hx ▸ Commute.one_left _)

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
  have h1 : Sigma.uncurry (1 : S.ResidueGL) = 1 := funext fun ⟨_, _⟩ ↦ rfl
  rw [S.mem_stdPrincipalLevel_iff, S.mem_principalLevel_iff, ← h1]
  exact (S.reduction_finiteEquiv_iff_of_commute (hJ := hJ) hframe
    (h1 ▸ Commute.one_right _)).symm

end FiniteEquiv

end TauCeti.SecondMoment.Filling
