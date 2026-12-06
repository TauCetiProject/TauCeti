/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Tensor.Pi.External

/-!
# Schur's lemma and unitary irreducibility for multi-place dual Weyl modules

For a single place, `Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` is a rational
irreducible representation of `GL_N(ℂ)` whenever `μ.colLen 0 ≤ N`
(`TauCeti.DualWeylModule.isRationalRep_ofGL_schurRep`,
`TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep`), so Weyl's unitarian trick
(`TauCeti.IsRationalRep.isIrreducible_comp_toUnits_iff`) shows its restriction to `U(N)` is
irreducible (`TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep_comp_toUnits`).

For a finite family of places `Φ`, the `Matrix.kroneckerPi` action of `∏_τ U(N_τ)` on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` is equivalent in the tensor product of the standard bases to
`Representation.piExternalTensor` of the one-place unitary representations, hence is irreducible
(`TauCeti.DualWeylModule.isIrreducible_kroneckerPiSchurRep`). This immediately yields:

* **Schur's lemma:** any complex matrix commuting with the `∏_τ U(N_τ)` action via `schurRep` or
  `schurMatrix` is a scalar multiple of the identity;
* **Irreducibility:** the `∏_τ U(N_τ)` translates (and their entrywise-conjugated translates) of
  any nonzero vector span the full coordinate space.

## Main definitions

* `TauCeti.DualWeylModule.kroneckerPiSchurRep`: the bundled representation of
  `∀ τ, unitaryGroup (Fin (N τ)) ℂ` on `(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` given by
  `Matrix.kroneckerPi` of `schurRep`.

## Main results

* `TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep_comp_toUnits`: single-place unitary
  irreducibility of `schurRep μ e`.
* `TauCeti.DualWeylModule.isIrreducible_kroneckerPiSchurRep`: multi-place unitary irreducibility
  of `kroneckerPiSchurRep μ e`.
* `TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_kroneckerPi_schurRep` and
  `TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix`: Schur's lemma
  for multi-place `schurRep` and `schurMatrix` on `∏_τ U(N_τ)`.
* `TauCeti.DualWeylModule.span_range_kroneckerPi_schurRep_mulVec_eq_top` and
  `TauCeti.DualWeylModule.span_range_kroneckerPi_schurRep_conj_mulVec_eq_top`: spanning of
  translates of any nonzero vector under `∏_τ U(N_τ)` and its entrywise complex conjugate.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), 1–182.

## Provenance

These statements follow `New.mem_range_scalar_of_commute_schur`
(`src/Lib/GLn/SchurModule/WeylKernel.lean`) and `New.span_conjWeylRep_eq_top`
(`src/Lib/GLn/SchurModule/Polarisation.lean`) of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, proved here via Weyl's unitarian trick and external tensor products of
irreducible representations in the semistandard-tableau basis.
-/

public section

open Matrix Representation

namespace TauCeti.DualWeylModule

/-- Single-place unitary irreducibility: for `μ.colLen 0 ≤ N` and any integer twist `e`, the
restriction of `Representation.ofGL (schurRep μ e)` to `unitaryGroup (Fin N) ℂ` is irreducible. -/
theorem isIrreducible_ofGL_schurRep_comp_toUnits {N : ℕ} {μ : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ)] (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    Representation.IsIrreducible
      ((Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)).comp Unitary.toUnits) :=
  (isRationalRep_ofGL_schurRep N μ e).isIrreducible_comp_toUnits_iff.mpr
    (isIrreducible_ofGL_schurRep N μ hμ e)

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ}

/-- The multi-place unitary representation of `∀ τ, unitaryGroup (Fin (N τ)) ℂ` on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` given by `Matrix.kroneckerPi` of `schurRep`. -/
noncomputable def kroneckerPiSchurRep (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ) :
    Representation ℂ (∀ τ, unitaryGroup (Fin (N τ)) ℂ)
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) where
  toFun u := (kroneckerPi fun τ ↦
    (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)).mulVecLin
  map_one' := by
    simp only [Pi.one_apply, map_one, Units.val_one, Matrix.kroneckerPi_one, Matrix.mulVecLin_one]
    rfl
  map_mul' u v := by
    simp only [Pi.mul_apply, map_mul, Units.val_mul, Matrix.kroneckerPi_mul, Matrix.mulVecLin_mul]
    rfl

@[simp]
theorem kroneckerPiSchurRep_apply (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    kroneckerPiSchurRep (N := N) μ e u v =
      kroneckerPi (fun τ ↦
        (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) :
          Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v := by
  simp only [kroneckerPiSchurRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVecLin_apply]

/-- **Multi-place unitary irreducibility:** whenever `(μ τ).colLen 0 ≤ N τ` for every `τ`,
`kroneckerPiSchurRep μ e` is an irreducible complex representation of `∏_τ U(N_τ)`. -/
theorem isIrreducible_kroneckerPiSchurRep {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    (kroneckerPiSchurRep (N := N) μ e).IsIrreducible := by
  let ρ : ∀ τ, Representation ℂ (unitaryGroup (Fin (N τ)) ℂ) (BoundedSSYT (N τ) (μ τ) → ℂ) :=
    fun τ ↦ (Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))).comp Unitary.toUnits
  have hirr : (piExternalTensor ρ).IsIrreducible :=
    isIrreducible_piExternalTensor ρ fun τ ↦ isIrreducible_ofGL_schurRep_comp_toUnits (hμ τ) (e τ)
  let b : ∀ τ, Module.Basis (BoundedSSYT (N τ) (μ τ)) ℂ (BoundedSSYT (N τ) (μ τ) → ℂ) :=
    fun τ ↦ Pi.basisFun ℂ (BoundedSSYT (N τ) (μ τ))
  let eEquiv := (Basis.piTensorProduct b).equivFun
  refine isIrreducible_of_linearEquiv eEquiv (fun u x ↦ ?_) hirr
  have hmat : LinearMap.toMatrix (Basis.piTensorProduct b)
      (Basis.piTensorProduct b) (piExternalTensor ρ u) =
      kroneckerPi fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ) := by
    ext p q
    rw [toMatrix_piExternalTensor, Matrix.kroneckerPi_apply]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    simp [ρ, b, Representation.ofGL_apply, LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply']
  rw [kroneckerPiSchurRep_apply, ← hmat]
  ext p
  simp [eEquiv, LinearMap.toMatrix_mulVec_repr]

/-- **Schur's lemma for multi-place `schurRep`:** any complex matrix commuting with
`kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (u τ))` for all `u ∈ ∏_τ U(N_τ)` is a scalar multiple
of the identity. -/
theorem exists_eq_smul_one_of_commute_kroneckerPi_schurRep {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    {M : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hM : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      M * kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)) =
        kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)) * M) :
    ∃ c : ℂ, M = c • 1 := by
  have : (kroneckerPiSchurRep (N := N) μ e).IsIrreducible :=
    isIrreducible_kroneckerPiSchurRep hμ e
  obtain ⟨c, hc⟩ := IsIrreducible.exists_forall_apply_eq_smul
    (ρ := kroneckerPiSchurRep (N := N) μ e) M.mulVecLin fun u v ↦ by
      simp only [kroneckerPiSchurRep_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM u]
  refine ⟨c, ?_⟩
  ext p q
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using
    congrFun (hc (Pi.single q 1)) p

/-- **Schur's lemma for multi-place `schurMatrix`:** any complex matrix commuting with
`kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ))` for all `u ∈ ∏_τ U(N_τ)` is a scalar multiple of
the identity. -/
theorem exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    {M : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hM : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      M * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) =
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) * M) :
    ∃ c : ℂ, M = c • 1 := by
  refine exists_eq_smul_one_of_commute_kroneckerPi_schurRep hμ 0 fun u ↦ ?_
  simpa only [Pi.zero_apply, coe_schurRep_apply, zpow_zero, Units.val_one, one_smul,
    Unitary.val_toUnits_apply] using hM u

/-- **Multi-place unitary irreducibility (spanning translates):** for any `e : Φ → ℤ` and any
nonzero vector `v`, the translates of `v` under `∏_τ U(N_τ)` acting by `kroneckerPi` of `schurRep`
span the entire coordinate space. -/
theorem span_range_kroneckerPi_schurRep_mulVec_eq_top {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    {v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) :
        Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v) = ⊤ := by
  have : (kroneckerPiSchurRep (N := N) μ e).IsIrreducible :=
    isIrreducible_kroneckerPiSchurRep hμ e
  exact IsIrreducible.span_range_apply_eq_top (ρ := kroneckerPiSchurRep (N := N) μ e) hv

/-- **Multi-place unitary irreducibility for the conjugated action `u ↦ ρ_{μ, e}(ū)`:** for any
`e : Φ → ℤ` and any nonzero vector `v`, the translates of `v` under `∏_τ U(N_τ)` acting via
entrywise complex conjugation span the entire coordinate space. -/
theorem span_range_kroneckerPi_schurRep_conj_mulVec_eq_top {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    {v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ)
        (GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (u τ))) :
        Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v) = ⊤ := by
  let conjU (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) : ∀ τ, unitaryGroup (Fin (N τ)) ℂ :=
    fun τ ↦ ⟨(u τ : Matrix _ _ ℂ).map (starRingEnd ℂ),
      Matrix.map_mem_unitary (starRingEnd ℂ) (fun _ ↦ rfl) (u τ).property⟩
  have hconj (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (τ : Φ) :
      GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (u τ)) =
        Unitary.toUnits (conjU u τ) := by
    ext i j
    simp [conjU, Unitary.val_toUnits_apply]
  have hinv (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) : conjU (conjU u) = u := by
    funext τ; ext i j
    simp [conjU]
  have hrange :
      (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
        kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ)
          (GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (u τ))) :
          Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v) =
        Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
          kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) :
            Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v := by
    ext w
    simp only [Set.mem_range, hconj]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨conjU u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨conjU u, by rwa [hinv]⟩⟩
  rw [hrange]
  exact span_range_kroneckerPi_schurRep_mulVec_eq_top hμ e hv

end MultiPlace

end TauCeti.DualWeylModule
