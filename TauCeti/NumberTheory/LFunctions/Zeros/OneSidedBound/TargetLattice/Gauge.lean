/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Lift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Unitary.Rep

/-!
# The gauge target lattice of the lower chain on good forms

Let `D` be admissible data with chain length `m = 2 ^ D.e`, and let `ξ` run over the `m`-fold twists
of its host field `E = P.hostField (22 * D.e)` at level `p₀ p₁ N`. At the end `j = m` of the lower
chain, the space `Y_m = D.gridSpace W 0 false 0 m` is definite with signs `1`, Gram matrix `1`, and
frame `1`: along any equivalence `eqv : D.GridIndex false 0 m ≃ Fin n`, it is transported to the
standard definite space `FramedHermitianSpace.standard E (Fin n)`, carrying the level
`D.chainLevel (D.lowerChainBlockNumber m) ξ` and character `D.chainLevelChar _ ξ` to those for the
reindexed block numbering `D.lowerChainBlockNumber m ∘ eqv.symm`.

Restricting `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel` to the good forms
`D.goodForms` on `Y_0` and transporting its values along `eqv` gives the family of lifts
`TauCeti.OneSidedBound.AdmissibleData.lowerChainOnGoodForms` into the algebraic modular forms of
Schur–Weyl weight `(μ, e)` on `FramedHermitianSpace.standard E (Fin n)`. Applying
`TauCeti.CMType.twistedLatticeOfIntegralForms` to this family assembles the §5.1 **target lattice**
`TauCeti.OneSidedBound.AdmissibleData.targetLattice` on the good forms: a good form is integral at
a prime-adic pair `ι` exactly when, for every `m`-fold twist `ξ` allowed at the prime of `ι` (i.e.
with norm of its modulus prime to it), its transported lower chain lift is a form of gauge at most
`1` at every finite adelic point (`mem_integralVectors_targetLattice_iff`).

Gauge integrality of a lift is a supremum over all finite adelic points, not a test at chosen class
representatives, so it is insensitive to that choice. The sibling `TauCeti.OneSidedBound`
`.AdmissibleData.chainTargetLattice` of the parent file reads integrality through the Weyl
coordinates of the values at the representatives `q.out` instead; the two agree when the level is
integral at the induced primes *and* those representatives are themselves integral there, since
that is exactly the hypothesis of `TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_rep` by which
the gauge condition reduces to a coordinate test. The gauge condition needs neither hypothesis.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainOnGoodForms`: the lower chain `lowerChainAtLevel`
  restricted to `D.goodForms` on `Y_0` and transported along `eqv` to the standard definite space
  on `Fin n` with `CMType.schurWeightRep`.
* `TauCeti.OneSidedBound.AdmissibleData.targetLattice`: the §5.1 twisted lattice on `D.goodForms`
  assembled from `lowerChainOnGoodForms` with gauge integrality.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.gridSign_lowerChain_end`: at `j = 2 ^ D.e`, all signs of
  the lower space `Y_m` are `+1`.
* `TauCeti.OneSidedBound.AdmissibleData.inner_v_lowerChainOnGoodForms_apply`: the `v`-component of
  the transported lower chain at `g` is the scalar lower chain `lowerChainUpTo` at the reindexed
  finite adelic point.
* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_targetLattice_iff`: a good form is
  integral at a pair `ι` exactly when, for every twist allowed at its prime, its transported lower
  chain lift is a gauge-integral form of that chain level and character.

## Provenance

The lattice follows `New.Data.targetLattice` and `New.Data.mem_integralVectors_targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Matrix MeasureTheory
open NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open TauCeti.integralAdelicUnitaryGroup (residueProj residueProj_apply)
open scoped InnerProductSpace NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)
local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-! ### Standardness of the final lower space `Y_m` and reindexing transport -/

/-- At the end `j = 2 ^ D.e` of the lower chain, all signs of `Y_m` are `+1`. -/
theorem gridSign_lowerChain_end : D.gridSign false 0 0 (2 ^ D.e) = 1 := by
  funext i
  have h := congrFun (D.lowerChainSign_comp_symm_lowerChainGridEquiv (2 ^ D.e)) i
  rw [D.lowerChainSign_eq_one_of_le (Nat.sub_le _ _)] at h
  exact h.symm

private theorem gridSign_lowerChain_end_comp_symm {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n) :
    D.gridSign false 0 0 (2 ^ D.e) ∘ eqv.symm = 1 := by
  rw [D.gridSign_lowerChain_end]
  rfl

private theorem frame_gridSpace_lowerChain_end (W : WeilData (P.hostCMType (22 * D.e))) :
    (D.gridSpace W 0 false 0 (2 ^ D.e)).frame = 1 := by
  rw [D.gridSpace_zero_false_zero W (2 ^ D.e), FramedHermitianSpace.frame_castSigns,
    FramedHermitianSpace.frame_reindex, D.frame_lowerChainSpace_of_le W (Nat.sub_le _ _)]
  simp

private theorem gram_gridSpace_lowerChain_end (W : WeilData (P.hostCMType (22 * D.e))) :
    (D.gridSpace W 0 false 0 (2 ^ D.e)).gram = 1 := by
  have h := (D.gridSpace W 0 false 0 (2 ^ D.e)).star_mul_gram_mul_fst
  rw [D.frame_gridSpace_lowerChain_end W, Prod.fst_one, Units.val_one, star_one, one_mul,
    mul_one] at h
  have hdiag : (Matrix.diagonal fun i : D.GridIndex false 0 (2 ^ D.e) ↦
      ((D.gridSign false 0 0 (2 ^ D.e) i : ℤ) : InfiniteAdeleRing E)) = 1 := by
    ext i j
    simp [D.gridSign_lowerChain_end, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag] at h
  exact Matrix.map_injective (RingHom.injective (algebraMap E (InfiniteAdeleRing E)))
    (h.trans (Matrix.map_one (algebraMap E (InfiniteAdeleRing E)) (map_zero _) (map_one _)).symm)

/-- Reindexing the finite adelic unitary group along a bijection of index types. -/
private def finiteReindexEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    finiteAdelicUnitaryGroup E ι ≃ₜ* finiteAdelicUnitaryGroup E κ :=
  (GeneralLinearGroup.reindexContinuousMulEquiv 𝔸ᶠ[E] e).ofSubgroups _ _ <| by
    ext g
    have hsymm : (GeneralLinearGroup.reindexContinuousMulEquiv 𝔸ᶠ[E] e).toMulEquiv.symm g =
        e.symm.reindexGL 𝔸ᶠ[E] g := by
      rw [MulEquiv.symm_apply_eq, ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.coe_toMulEquiv,
        GeneralLinearGroup.coe_reindexContinuousMulEquiv, Equiv.reindexGL_apply_symm_reindexGL]
    rw [Subgroup.mem_map_equiv, hsymm, finiteAdelicUnitaryGroup, finiteAdelicUnitaryGroup,
      ← Equiv.map_reindexGL_unitarySubgroup e, Equiv.mem_map_reindexGL_iff]

private theorem coe_finiteReindexEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (g : finiteAdelicUnitaryGroup E ι) :
    (finiteReindexEquiv (D := D) e g : GL κ 𝔸ᶠ[E]) = e.reindexGL 𝔸ᶠ[E] g := by
  rw [finiteReindexEquiv, ContinuousMulEquiv.coe_ofSubgroups_apply,
    GeneralLinearGroup.coe_reindexContinuousMulEquiv]

private theorem coe_finiteReindexEquiv_symm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (g : finiteAdelicUnitaryGroup E κ) :
    ((finiteReindexEquiv (D := D) e).symm g : GL ι 𝔸ᶠ[E]) = e.symm.reindexGL 𝔸ᶠ[E] g := by
  rw [finiteReindexEquiv, ContinuousMulEquiv.coe_ofSubgroups_symm_apply,
    GeneralLinearGroup.symm_reindexContinuousMulEquiv,
    GeneralLinearGroup.coe_reindexContinuousMulEquiv]

private theorem finiteReindexEquiv_mem_integral {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ integralAdelicUnitaryGroup E ι) :
    finiteReindexEquiv (D := D) e g ∈ integralAdelicUnitaryGroup E κ := by
  rw [mem_integralAdelicUnitaryGroup_iff] at hg ⊢
  intro i j
  simpa [coe_finiteReindexEquiv, Equiv.coe_reindexGL] using hg (e.symm i) (e.symm j)

private theorem residueProj_finiteReindexEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (w : HeightOneSpectrum (𝓞 E))
    (h : integralAdelicUnitaryGroup E ι) :
    residueProj E κ w ⟨finiteReindexEquiv (D := D) e h.val,
        finiteReindexEquiv_mem_integral D e h.prop⟩ =
      e.reindexGL _ (residueProj E ι w h) := by
  apply Units.ext
  ext i j
  simp only [residueProj_apply, GeneralLinearGroup.map_apply, Equiv.coe_reindexGL,
    Matrix.submatrix_apply]
  congr 1
  apply Subtype.ext
  simp [coe_finiteReindexEquiv, Equiv.coe_reindexGL]

private theorem mem_chainLevel_comp_symm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (blocks : ι → ℕ) (ξ : Twists)
    {k : finiteAdelicUnitaryGroup E κ} (hk : k ∈ D.chainLevel (blocks ∘ e.symm) ξ) :
    (finiteReindexEquiv (D := D) e).symm k ∈ D.chainLevel blocks ξ := by
  obtain ⟨h, hh, hC, hQ⟩ := D.mem_chainLevel_iff.1 hk
  have hmem : (finiteReindexEquiv (D := D) e).symm h.val ∈ integralAdelicUnitaryGroup E ι := by
    have : (finiteReindexEquiv (D := D) e).symm h.val =
        finiteReindexEquiv (D := D) e.symm h.val := by
      apply Subtype.ext
      rw [coe_finiteReindexEquiv_symm, coe_finiteReindexEquiv]
    rw [this]
    exact finiteReindexEquiv_mem_integral D e.symm h.prop
  have hres (w : HeightOneSpectrum (𝓞 E)) :
      residueProj E ι w ⟨_, hmem⟩ = e.symm.reindexGL _ (residueProj E κ w h) := by
    have heq : (⟨(finiteReindexEquiv (D := D) e).symm h.val, hmem⟩ :
        integralAdelicUnitaryGroup E ι) =
        ⟨finiteReindexEquiv (D := D) e.symm h.val,
          finiteReindexEquiv_mem_integral D e.symm h.prop⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      rw [coe_finiteReindexEquiv_symm, coe_finiteReindexEquiv]
    rw [heq, residueProj_finiteReindexEquiv]
  refine D.mem_chainLevel_iff.2 ⟨⟨_, hmem⟩, by simp [hh], fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hres w, hC w hw, map_one]
  · rw [hres w]
    intro i j hij
    simpa [Equiv.coe_reindexGL] using
      hQ w hw (show (blocks ∘ e.symm) (e j) < (blocks ∘ e.symm) (e i) by simpa using hij)

private theorem chainLevelChar_comp_symm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (blocks : ι → ℕ) (ξ : Twists)
    (k : D.chainLevel (blocks ∘ e.symm) ξ) :
    D.chainLevelChar blocks ξ ⟨(finiteReindexEquiv (D := D) e).symm k.val,
        D.mem_chainLevel_comp_symm e blocks ξ k.prop⟩ =
      D.chainLevelChar (blocks ∘ e.symm) ξ k := by
  simp only [chainLevelChar_apply]
  refine Finset.prod_congr rfl fun w _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  congr 2
  apply Units.ext
  simp only [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock]
  set k' : D.chainLevel blocks ξ :=
    ⟨(finiteReindexEquiv (D := D) e).symm k.val, D.mem_chainLevel_comp_symm e blocks ξ k.prop⟩
  have hres : ((ThetaLift.lastLevelResidue w k').val.val : Matrix ι ι _) =
      ((ThetaLift.lastLevelResidue w k).val.val : Matrix κ κ _).submatrix e e := by
    obtain ⟨h, hh, -, -⟩ := D.mem_chainLevel_iff.1 k.prop
    have hmem : finiteReindexEquiv (D := D) e.symm h.val ∈ integralAdelicUnitaryGroup E ι :=
      finiteReindexEquiv_mem_integral D e.symm h.prop
    have h1 : (ThetaLift.lastLevelResidue w k' : GL ι _) =
        residueProj E ι w.val ⟨finiteReindexEquiv (D := D) e.symm h.val, hmem⟩ := by
      refine (ThetaLift.coe_lastLevelResidue_apply (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
        (b := blocks) w k').trans ?_
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      exact (coe_finiteReindexEquiv_symm D e k.val).trans
        (hh ▸ (coe_finiteReindexEquiv D e.symm h.val).symm)
    have h2 : (ThetaLift.lastLevelResidue w k : GL κ _) = residueProj E κ w.val h := by
      refine (ThetaLift.coe_lastLevelResidue_apply (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
        (b := blocks ∘ e.symm) w k).trans ?_
      congr 1
      exact Subtype.ext hh.symm
    have h12 := congrArg Units.val (h1.trans (by rw [residueProj_finiteReindexEquiv, ← h2]))
    simpa [Equiv.coe_reindexGL] using h12
  rw [hres]
  let eb : {i : ι // blocks i = a.val} ≃ {j : κ // (blocks ∘ e.symm) j = a.val} :=
    { toFun := fun i ↦ ⟨e i.val, by simpa using i.prop⟩
      invFun := fun j ↦ ⟨e.symm j.val, j.prop⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j ↦ Subtype.ext (e.apply_symm_apply j.val) }
  have hdet := Matrix.det_reindex_self eb.symm
    (((ThetaLift.lastLevelResidue w k).val.val : Matrix κ κ _).toSquareBlock
      (blocks ∘ e.symm) a.val)
  rw [Matrix.reindex_apply] at hdet
  exact hdet

/-! ### The reindexed Schur–Weyl representation on `Y_m` -/

private def reindexedSchurWeightRep [DecidableEq (InfinitePlace E)] {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] :
    ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))
      (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
  Representation.toContRepresentation <|
    ((P.hostCMType (22 * D.e)).schurWeightRep n μ e).comp
      (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
        (D.gridSign_lowerChain_end_comp_symm eqv)).toMonoidHom

private theorem continuous_reindexedSchurWeightRep [DecidableEq (InfinitePlace E)] {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    (w : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    Continuous fun z ↦ D.reindexedSchurWeightRep eqv μ e z w :=
  (((P.hostCMType (22 * D.e)).continuous_schurWeightRep_apply n μ e w).comp
    (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
      (D.gridSign_lowerChain_end_comp_symm eqv)).continuous).congr fun z ↦ by
    simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]

private theorem isUnitary_reindexedSchurWeightRep [DecidableEq (InfinitePlace E)] {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] :
    (D.reindexedSchurWeightRep eqv μ e).IsUnitary := by
  refine (ContRepresentation.isUnitary_iff_norm_map _).2 fun z x ↦ ?_
  set z' := infiniteAdelicUnitaryGroup.reindexEquiv E eqv
    (D.gridSign_lowerChain_end_comp_symm eqv) z
  let u : ∀ _ : InfinitePlace E, Matrix.unitaryGroup (Fin n) ℂ := fun τ ↦
    ⟨(((P.hostCMType (22 * D.e)).unitaryAt τ 1 z' : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).map
        (starRingEnd ℂ), by
      have hu := ((P.hostCMType (22 * D.e)).unitaryAt τ 1 z').prop
      rw [mem_unitaryGroupOf_iff] at hu
      rw [Matrix.mem_unitaryGroup_iff']
      have hconj : star ((((P.hostCMType (22 * D.e)).unitaryAt τ 1 z' : GL (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)) =
          (star ((((P.hostCMType (22 * D.e)).unitaryAt τ 1 z' : GL (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ))).map (starRingEnd ℂ) := by
        ext i j; simp [Matrix.star_apply]
      rw [hconj, ← Matrix.map_mul]
      simpa [Matrix.map_one] using congrArg (Matrix.map · (starRingEnd ℂ)) hu⟩
  have hact : D.reindexedSchurWeightRep eqv μ e z x =
      WeylCoord.unitaryRep (fun _ : InfinitePlace E ↦ n) μ e u x := by
    apply (WeylCoord.toCoords _ μ).injective
    rw [WeylCoord.toCoords_apply, WeylCoord.toCoords_apply, WeylCoord.coords_unitaryRep]
    simp [reindexedSchurWeightRep, z', u]
  rw [hact]
  exact (ContRepresentation.isUnitary_iff_norm_map _).1
    (WeylCoord.isUnitary_unitaryRep (N := fun _ ↦ n) (μ := μ) e) u x

private theorem isIrreducible_reindexedSchurWeightRep [DecidableEq (InfinitePlace E)] {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    {μ : InfinitePlace E → YoungDiagram} (hμ_rows : ∀ τ, (μ τ).colLen 0 ≤ n)
    (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] :
    (D.reindexedSchurWeightRep eqv μ e).toRepresentation.IsIrreducible := by
  have hirr := (P.hostCMType (22 * D.e)).isIrreducible_schurWeightRep hμ_rows e
  have hcomp :
      (((P.hostCMType (22 * D.e)).schurWeightRep n μ e).comp
        (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
          (D.gridSign_lowerChain_end_comp_symm eqv)).toMonoidHom).comp
        (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
          (D.gridSign_lowerChain_end_comp_symm eqv)).symm.toMonoidHom =
      (P.hostCMType (22 * D.e)).schurWeightRep n μ e := by
    ext z x
    simp
  rw [reindexedSchurWeightRep, Representation.toContRepresentation_toRepresentation]
  have : Representation.IsIrreducible ((((P.hostCMType (22 * D.e)).schurWeightRep n μ e).comp
      (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
        (D.gridSign_lowerChain_end_comp_symm eqv)).toMonoidHom).comp
      (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
        (D.gridSign_lowerChain_end_comp_symm eqv)).symm.toMonoidHom) :=
    hcomp.symm ▸ hirr
  exact Representation.IsIrreducible.of_comp
    (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
      (D.gridSign_lowerChain_end_comp_symm eqv)).symm.toMonoidHom

/-! ### Transporting level forms on `Y_m` to the standard space on `Fin n` -/

private theorem transportLowerChainForm_equivariant [DecidableEq (InfinitePlace E)]
    (W : WeilData (P.hostCMType (22 * D.e))) {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (ξ : Twists)
    (φ : (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
      (D.reindexedSchurWeightRep eqv μ e).toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ))
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram)
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    φ.val.val ((finiteReindexEquiv (D := D) eqv).symm
        ((FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding γ * g)) =
      (FramedHermitianSpace.standard E (Fin n)).coefficientRep
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) γ
        (φ.val.val ((finiteReindexEquiv (D := D) eqv).symm g)) := by
  let γ' : unitaryGroupOf (D.gridSpace W 0 false 0 (2 ^ D.e)).gram :=
    ⟨eqv.symm.reindexGL E γ, by
      rw [D.gram_gridSpace_lowerChain_end W, mem_unitaryGroupOf_iff]
      have hγ : star ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
          ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = 1 := by
        simpa [mem_unitaryGroupOf_iff] using γ.prop
      simpa [Equiv.coe_reindexGL, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv] using
        congrArg (fun M ↦ M.submatrix eqv eqv) hγ⟩
  have hfin : (finiteReindexEquiv (D := D) eqv).symm
      ((FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding γ) =
      (D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalEmbedding γ' := by
    apply Subtype.ext
    rw [coe_finiteReindexEquiv_symm,
      FramedHermitianSpace.coe_finiteRationalEmbedding_standard,
      FramedHermitianSpace.coe_finiteRationalEmbedding,
      D.frame_gridSpace_lowerChain_end W, Prod.snd_one, inv_one, one_mul, mul_one]
    apply Units.ext
    ext i j
    simp [γ', Equiv.coe_reindexGL, GeneralLinearGroup.map_apply]
  have hinf : infiniteAdelicUnitaryGroup.reindexEquiv E eqv
      (D.gridSign_lowerChain_end_comp_symm eqv)
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).infiniteRationalEmbedding γ') =
      (FramedHermitianSpace.standard E (Fin n)).infiniteRationalEmbedding γ := by
    apply Subtype.ext
    rw [infiniteAdelicUnitaryGroup.coe_reindexEquiv,
      FramedHermitianSpace.coe_infiniteRationalEmbedding_standard,
      FramedHermitianSpace.coe_infiniteRationalEmbedding,
      D.frame_gridSpace_lowerChain_end W, Prod.fst_one, inv_one, one_mul, mul_one]
    apply Units.ext
    ext i j
    simp [γ', Equiv.coe_reindexGL, GeneralLinearGroup.map_apply]
  rw [map_mul, hfin, φ.val.prop γ']
  simp only [FramedHermitianSpace.coefficientRep_apply, reindexedSchurWeightRep,
    Representation.toContRepresentation_toRepresentation, MonoidHom.comp_apply]
  exact congrArg (fun z ↦ (P.hostCMType (22 * D.e)).schurWeightRep n μ e z _) hinf

private theorem transportLowerChainForm_mem [DecidableEq (InfinitePlace E)]
    (W : WeilData (P.hostCMType (22 * D.e))) {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (ξ : Twists)
    (φ : (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
      (D.reindexedSchurWeightRep eqv μ e).toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)) :
    (⟨fun g ↦ φ.val.val ((finiteReindexEquiv (D := D) eqv).symm g),
      D.transportLowerChainForm_equivariant W eqv μ e ξ φ⟩ :
      Representation.coindV
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep
          ((P.hostCMType (22 * D.e)).schurWeightRep n μ e))) ∈
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ) := by
  rw [FramedHermitianSpace.mem_algebraicModularFormsOfLevel_iff]
  obtain ⟨hsmooth, hlev⟩ :=
    ((D.gridSpace W 0 false 0 (2 ^ D.e)).mem_algebraicModularFormsOfLevel_iff _).1 φ.prop
  refine ⟨?_, fun k g ↦ ?_⟩
  · rw [FramedHermitianSpace.mem_algebraicModularForms_iff] at hsmooth ⊢
    obtain ⟨U₀, hU₀⟩ := hsmooth
    refine ⟨⟨U₀.toSubgroup.comap (finiteReindexEquiv (D := D) eqv).symm.toMonoidHom,
      U₀.isOpen.preimage (finiteReindexEquiv (D := D) eqv).symm.continuous⟩, fun u hu g ↦ ?_⟩
    dsimp only
    rw [map_mul]
    exact hU₀ _ hu _
  · dsimp only
    rw [map_mul]
    have hk' := D.mem_chainLevel_comp_symm eqv (D.lowerChainBlockNumber (2 ^ D.e)) ξ k.prop
    rw [hlev ⟨_, hk'⟩, D.chainLevelChar_comp_symm eqv (D.lowerChainBlockNumber (2 ^ D.e)) ξ k]

private def transportLowerChainForm [DecidableEq (InfinitePlace E)]
    (W : WeilData (P.hostCMType (22 * D.e))) {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (ξ : Twists) :
    (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
        (D.reindexedSchurWeightRep eqv μ e).toRepresentation
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ) →ₗ[ℂ]
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ) where
  toFun φ :=
    ⟨⟨fun g ↦ φ.val.val ((finiteReindexEquiv (D := D) eqv).symm g),
      D.transportLowerChainForm_equivariant W eqv μ e ξ φ⟩,
      D.transportLowerChainForm_mem W eqv μ e ξ φ⟩
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl

/-! ### The §5.1 target lattice on `goodForms` -/

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) (T : D.TriangleTypes)
  {n : ℕ} (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
  (μ : InfinitePlace (P.hostField (22 * D.e)) → YoungDiagram)
  (e : InfinitePlace (P.hostField (22 * D.e)) → ℤ)
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)), DecidableEq (BoundedSSYT n (μ τ))]
  (hμ_rows : ∀ τ, (μ τ).colLen 0 ≤ n)
  {v : WeylCoord (fun _ : InfinitePlace (P.hostField (22 * D.e)) ↦ n) μ} (hv : ‖v‖ = 1)
  (hμ : T.μ false 0 (2 ^ D.e) =
    haarProb (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.gridSign false 0 0 (2 ^ D.e))))
  (he : T.e false 0 (2 ^ D.e) = fun z ↦
    (Module.finrank ℂ (WeylCoord (fun _ : InfinitePlace (P.hostField (22 * D.e)) ↦ n) μ) : ℂ) *
      ⟪v, (P.hostCMType (22 * D.e)).schurWeightRep n μ e
        (infiniteAdelicUnitaryGroup.reindexEquiv (P.hostField (22 * D.e)) eqv
          (by rw [D.gridSign_lowerChain_end]; rfl) z) v⟫_ℂ)
  {eυ : InfinitePlace (P.hostField (22 * D.e)) → ℤ}
  {υ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e)))
      (P.hostField (22 * D.e)))) →ₜ* Circle}
  (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) eυ 1 υ)
  (θ : ∀ j, W.spaceOfData
    (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
  (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
    ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
  (T_good : ∀ w : D.auxiliaryPrimePlaces,
    MulChar (AlgebraicClosure
      (ResidueField (w.val.adicCompletionIntegers (P.hostField (22 * D.e))))) ℂ)

/-- **The lower chain on good forms, transported to the standard definite space on `Fin n`:**
restricts `lowerChainAtLevel` to `D.goodForms` on `Y_0` and transports its values along `eqv` to
algebraic modular forms of Schur–Weyl weight `(μ, e)` on `FramedHermitianSpace.standard E (Fin n)`
of level `D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ` and character
`D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ`. -/
def lowerChainOnGoodForms (ξ : Twists)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1) :
    D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good →ₗ[ℂ]
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ) :=
  (D.transportLowerChainForm W eqv μ e ξ) ∘ₗ
    (lowerChainAtLevel h₄ h₇ W T
      (D.continuous_reindexedSchurWeightRep eqv μ e)
      (D.isUnitary_reindexedSchurWeightRep eqv μ e)
      (D.isIrreducible_reindexedSchurWeightRep eqv hμ_rows e)
      hv hμ (he.trans (funext fun z ↦ by
        simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]))
      hυ ξ hχ θ hθ) ∘ₗ
    (D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good).subtype

/-- The `v`-component of `lowerChainOnGoodForms` at `g` is the scalar lower chain `lowerChainUpTo`
evaluated at the corresponding reindexed finite adelic point `g₀`. -/
theorem inner_v_lowerChainOnGoodForms_apply (ξ : Twists)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good)
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    {g₀ : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))}
    (hg : (g₀ : GL (D.GridIndex false 0 (2 ^ D.e)) 𝔸ᶠ[E]) = eqv.symm.reindexGL 𝔸ᶠ[E] g) :
    ⟪v, (D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ hχ y).val.val
        g⟫_ℂ =
      (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y.val).val
        (adelicUnitaryGroup.ofFinite E _ g₀) := by
  have hg' : (finiteReindexEquiv (D := D) eqv).symm g = g₀ := by
    apply Subtype.ext
    rw [coe_finiteReindexEquiv_symm, hg]
  have hsc := congrFun (D.scalarCoefficient_lowerChain h₄ h₇ W T
    (D.continuous_reindexedSchurWeightRep eqv μ e)
    (D.isUnitary_reindexedSchurWeightRep eqv μ e)
    (D.isIrreducible_reindexedSchurWeightRep eqv hμ_rows e)
    hv hμ (he.trans (funext fun z ↦ by
      simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]))
    υ ξ hχ θ hθ y.val) (adelicUnitaryGroup.ofFinite E _ g₀)
  rw [FramedHermitianSpace.scalarCoefficient_apply, Representation.adelicFunction_apply,
    adelicUnitaryGroup.infinitePart_ofFinite, adelicUnitaryGroup.finitePart_ofFinite, inv_one,
    map_one, one_apply_eq_self, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hsc
  have hval :
      (D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ hχ y).val.val
        g =
      (lowerChain h₄ h₇ W T
        (D.continuous_reindexedSchurWeightRep eqv μ e)
        (D.isUnitary_reindexedSchurWeightRep eqv μ e)
        (D.isIrreducible_reindexedSchurWeightRep eqv hμ_rows e)
        hv hμ (he.trans (funext fun z ↦ by
          simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]))
        υ ξ hχ θ hθ y.val).val.val g₀ := by
    change (lowerChainAtLevel h₄ h₇ W T _ _ _ _ _ _ _ _ _ _ _ y.val).val.val
      ((finiteReindexEquiv (D := D) eqv).symm g) = _
    rw [hg', coe_lowerChainAtLevel_apply]
  rw [hval]
  exact hsc

variable
  (hχ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield (P.hostField (22 * D.e)))
      (P.hostField (22 * D.e)),
    x.val ∈ IdeleGroup.principalSubgroup (𝓞 (P.hostField (22 * D.e))) (P.hostField (22 * D.e)) →
      D.gridChar υ ξ true j r x = 1)
  [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    Fintype (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))))]

local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints (FramedHermitianSpace.standard E (Fin n)) :
    Set (finiteAdelicUnitaryGroup E (Fin n)))
  (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ :
    Set (finiteAdelicUnitaryGroup E (Fin n)))
local notation "Forms[" ξ "]" => FramedHermitianSpace.algebraicModularFormsOfLevel
  (FramedHermitianSpace.standard E (Fin n))
  (CMType.schurWeightRep (P.hostCMType (22 * D.e)) n μ e)
  (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
  (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)

/-- **The §5.1 target lattice** on the good forms `D.goodForms` on `Y_0`: the twisted lattice
assembled from `lowerChainOnGoodForms` with the class-sum inner product, the Weyl coordinates and
Gram matrix of `TauCeti.CMType.twistedLatticeOfIntegralForms`, gauge integrality at each prime-adic
pair `ι`, and a twist allowed at a prime exactly when the norm of its modulus is prime to it. It is
an abbreviation so that the lemmas on `TauCeti.CMType.twistedLatticeOfIntegralForms` apply directly
to it. -/
abbrev targetLattice :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassNormedAddCommGroup
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassInnerProductSpace
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ]) (Classes[1] × ∀ τ, BoundedSSYT n (μ τ))
      (D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good) :=
  (P.hostCMType (22 * D.e)).twistedLatticeOfIntegralForms μ e
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm))
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm))
    (fun ξ ↦ D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ (hχ ξ))
    fun ξ ℓ ↦ ξ.AllowedAt ℓ

/-- A good form is integral in `targetLattice` at a pair `ι` exactly when, for every `m`-fold twist
whose modulus has norm prime to the prime of `ι`, its transported lower chain lift is a
gauge-integral form of that chain level and character. -/
theorem mem_integralVectors_targetLattice_iff (ι : PrimePadicIso)
    {y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good} :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassNormedAddCommGroup
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassInnerProductSpace
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
    y ∈ (D.targetLattice h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good hχ).integralVectors ι ↔
      ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
        D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ (hχ ξ) y ∈
          (P.hostCMType (22 * D.e)).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom
            (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
            (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ) :=
  (P.hostCMType (22 * D.e)).mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm))
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm))
    (fun ξ ↦ D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ (hχ ξ))
    _ ι

end TauCeti.OneSidedBound.AdmissibleData
