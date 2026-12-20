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
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.WeylEquiv
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Tensor.Pi.External

/-!
# Schur's lemma and unitary irreducibility for multi-place dual Weyl modules

For a finite family of places `Φ`, the `Matrix.kroneckerPi` action of `∏_τ U(N_τ)` on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` (`TauCeti.DualWeylModule.kroneckerPiSchurRep`) is equivalent
in the tensor product of the standard bases to `Representation.piExternalTensor` of the one-place
unitary representations `TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep_comp_toUnits`, hence
is irreducible whenever `(μ τ).colLen 0 ≤ N τ` for all `τ`
(`TauCeti.DualWeylModule.isIrreducible_kroneckerPiSchurRep`). This yields:

* **Schur's lemma:** any complex matrix commuting with the `∏_τ U(N_τ)` action via `schurRep` or
  `schurMatrix` is a scalar multiple of the identity (unconditionally, since when some `μ τ` has
  more than `N τ` rows the coordinate index is empty);
* **Irreducibility:** the `∏_τ U(N_τ)` translates (and their entrywise-conjugated translates) of
  any nonzero vector span the full coordinate space.

## Main definitions

* `TauCeti.DualWeylModule.kroneckerPiSchurRep`: the representation of
  `∀ τ, unitaryGroup (Fin (N τ)) ℂ` on `(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` obtained by
  restricting `Matrix.kroneckerPi` of `schurRep` along `Unitary.toUnits`.
* `TauCeti.DualWeylModule.kroneckerPiConjSchurRep`: the entrywise complex-conjugated unitary
  representation `u ↦ ρ_{μ, e}(ū)` obtained by precomposing `kroneckerPiSchurRep` with
  `Matrix.UnitaryGroup.conj`.

## Main results

* `TauCeti.DualWeylModule.isIrreducible_kroneckerPiSchurRep` and
  `TauCeti.DualWeylModule.isIrreducible_kroneckerPiConjSchurRep`: multi-place unitary
  irreducibility of `kroneckerPiSchurRep N μ e` and `kroneckerPiConjSchurRep N μ e` when
  `(μ τ).colLen 0 ≤ N τ` for every `τ`.
* `TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_kroneckerPi_schurRep`,
  `TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix`, and
  `TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_schurMatrix`: Schur's lemma for
  multi-place and single-place `schurRep` and `schurMatrix` on unitary groups.
* `TauCeti.DualWeylModule.span_range_kroneckerPi_schurRep_mulVec_eq_top`,
  `TauCeti.DualWeylModule.span_range_kroneckerPi_schurMatrix_mulVec_eq_top`, and
  `TauCeti.DualWeylModule.span_range_kroneckerPi_schurRep_conj_mulVec_eq_top`: spanning of
  translates of any nonzero vector under `∏_τ U(N_τ)` (for `schurRep`, untwisted `schurMatrix`,
  and entrywise complex conjugation).
* `TauCeti.DualWeylModule.span_range_prodMvPolynomialMulLeft_eq_multiDualWeylModule` and
  `TauCeti.DualWeylModule.span_range_mvPolynomialMulLeft_eq_dualWeylModule`: polynomial-module form
  of unitary irreducibility for multi-place and single-place dual Weyl modules.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), 1–182.

## Provenance

These statements follow `New.mem_range_scalar_of_commute_schur`
(`src/Lib/GLn/SchurModule/WeylKernel.lean`) and `New.span_conjWeylRep_eq_top`,
`New.mem_span_rowSubst_unitary` (`src/Lib/GLn/SchurModule/Polarisation.lean`) of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, proved here via Weyl's unitarian trick and external tensor products of
irreducible representations in the semistandard-tableau basis.
-/

public section

open Matrix Representation

namespace TauCeti.DualWeylModule

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- The representation of `∀ τ, unitaryGroup (Fin (N τ)) ℂ` on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` obtained by restricting `Matrix.kroneckerPi` of `schurRep`
along `Unitary.toUnits`. -/
noncomputable def kroneckerPiSchurRep (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ) :
    Representation ℂ (∀ τ, unitaryGroup (Fin (N τ)) ℂ)
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) where
  toFun u := (kroneckerPi fun τ ↦
    (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)).mulVecLin
  map_one' := by
    simp only [Pi.one_apply, map_one, Units.val_one, Matrix.kroneckerPi_one, Matrix.mulVecLin_one,
      Module.End.one_eq_id]
  map_mul' u v := by
    simp only [Pi.mul_apply, map_mul, Units.val_mul, Matrix.kroneckerPi_mul, Matrix.mulVecLin_mul,
      Module.End.mul_eq_comp]

@[simp]
theorem kroneckerPiSchurRep_apply (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    kroneckerPiSchurRep N μ e u v =
      kroneckerPi (fun τ ↦
        (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) :
          Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v := by
  simp only [kroneckerPiSchurRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVecLin_apply]

/-- **Multi-place unitary irreducibility:** whenever `(μ τ).colLen 0 ≤ N τ` for every `τ`,
`kroneckerPiSchurRep N μ e` is an irreducible complex representation of `∏_τ U(N_τ)`. -/
theorem isIrreducible_kroneckerPiSchurRep {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    (kroneckerPiSchurRep N μ e).IsIrreducible := by
  let ρ : ∀ τ, Representation ℂ (unitaryGroup (Fin (N τ)) ℂ) (BoundedSSYT (N τ) (μ τ) → ℂ) :=
    fun τ ↦ (Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))).comp Unitary.toUnits
  have hirr : (piExternalTensor ρ).IsIrreducible :=
    isIrreducible_piExternalTensor ρ fun τ ↦
      isIrreducible_ofGL_schurRep_comp_toUnits (N τ) (μ τ) (hμ τ) (e τ)
  let b : ∀ τ, Module.Basis (BoundedSSYT (N τ) (μ τ)) ℂ (BoundedSSYT (N τ) (μ τ) → ℂ) :=
    fun τ ↦ Pi.basisFun ℂ (BoundedSSYT (N τ) (μ τ))
  let eEquiv := (Basis.piTensorProduct b).equivFun
  refine isIrreducible_of_linearEquiv eEquiv (fun u x ↦ ?_) hirr
  have hcoord := ofGL_prodSchurRep_repr_eq_repr_piExternalTensor (R := ℂ) (N := N) μ e
    (fun τ ↦ Unitary.toUnits (u τ)) x
  rw [Representation.ofGL_apply, coe_prodSchurRep_eq_kroneckerPi, Matrix.toLin'_apply',
    Matrix.mulVecLin_apply] at hcoord
  simpa only [kroneckerPiSchurRep_apply, eEquiv, b, ρ, Module.Basis.equivFun_apply,
    piExternalTensor_apply, MonoidHom.comp_apply] using hcoord.symm

/-- The entrywise complex-conjugated unitary representation `u ↦ ρ_{μ, e}(ū)` of `∏_τ U(N_τ)` on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ`. -/
noncomputable def kroneckerPiConjSchurRep (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ) :
    Representation ℂ (∀ τ, unitaryGroup (Fin (N τ)) ℂ)
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :=
  (kroneckerPiSchurRep N μ e).comp
    (MulEquiv.piCongrRight fun τ ↦ Matrix.UnitaryGroup.conj (n := Fin (N τ)) (R := ℂ)).toMonoidHom

/-- `kroneckerPiConjSchurRep` is `kroneckerPiSchurRep` precomposed with entrywise conjugation. -/
theorem kroneckerPiConjSchurRep_apply_eq (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) :
    kroneckerPiConjSchurRep N μ e u =
      kroneckerPiSchurRep N μ e (fun τ ↦ Matrix.UnitaryGroup.conj (u τ)) := by
  rfl

@[simp]
theorem kroneckerPiConjSchurRep_apply (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    kroneckerPiConjSchurRep N μ e u v =
      kroneckerPi (fun τ ↦
        (schurRep (μ τ) (e τ)
          (GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (u τ))) :
          Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v := by
  simp only [kroneckerPiConjSchurRep, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.piCongrRight_apply, kroneckerPiSchurRep_apply, Matrix.UnitaryGroup.toUnits_conj]

/-- **Multi-place unitary irreducibility for the conjugated action:** whenever
`(μ τ).colLen 0 ≤ N τ` for every `τ`, `kroneckerPiConjSchurRep N μ e` is irreducible. -/
theorem isIrreducible_kroneckerPiConjSchurRep {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    (kroneckerPiConjSchurRep N μ e).IsIrreducible := by
  let f := MulEquiv.piCongrRight fun τ ↦ Matrix.UnitaryGroup.conj (n := Fin (N τ)) (R := ℂ)
  exact (f.isIrreducible_comp_equiv_iff (kroneckerPiSchurRep N μ e)).mpr
    (isIrreducible_kroneckerPiSchurRep hμ e)

/-- **Schur's lemma for multi-place `schurRep`:** any complex matrix commuting with
`kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (u τ))` for all `u ∈ ∏_τ U(N_τ)` is a scalar multiple
of the identity. -/
theorem exists_eq_smul_one_of_commute_kroneckerPi_schurRep {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    {M : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hM : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      M * kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)) =
        kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ)) * M) :
    ∃ c : ℂ, M = c • 1 := by
  by_cases hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ
  · have : (kroneckerPiSchurRep N μ e).IsIrreducible := isIrreducible_kroneckerPiSchurRep hμ e
    obtain ⟨c, hc⟩ := IsIrreducible.exists_forall_apply_eq_smul
      (ρ := kroneckerPiSchurRep N μ e) M.mulVecLin fun u v ↦ by
        simp only [kroneckerPiSchurRep_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM u]
    refine ⟨c, ?_⟩
    ext p q
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using
      congrFun (hc (Pi.single q 1)) p
  · have := BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le hμ
    exact ⟨0, Matrix.ext fun p _ ↦ this.elim p⟩

/-- **Schur's lemma for multi-place `schurMatrix`:** any complex matrix commuting with
`kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ))` for all `u ∈ ∏_τ U(N_τ)` is a scalar multiple of
the identity. -/
theorem exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    {M : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hM : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      M * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) =
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) * M) :
    ∃ c : ℂ, M = c • 1 := by
  refine exists_eq_smul_one_of_commute_kroneckerPi_schurRep 0 fun u ↦ ?_
  simpa only [Pi.zero_apply, coe_schurRep_apply, zpow_zero, Units.val_one, one_smul,
    Unitary.val_toUnits_apply] using hM u

/-- **Schur's lemma for single-place `schurMatrix`:** any complex matrix commuting with
`schurMatrix μ u` for all `u ∈ U(N)` is a scalar multiple of the identity. -/
theorem exists_eq_smul_one_of_commute_schurMatrix {N : ℕ} {μ : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ)]
    {M : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hM : ∀ u : unitaryGroup (Fin N) ℂ,
      M * schurMatrix μ (u : Matrix _ _ ℂ) = schurMatrix μ (u : Matrix _ _ ℂ) * M) :
    ∃ c : ℂ, M = c • 1 := by
  have hcomm (u : Unit → unitaryGroup (Fin N) ℂ) :
      M.reindex (Equiv.funUnique Unit _).symm (Equiv.funUnique Unit _).symm *
        kroneckerPi (fun τ : Unit ↦ schurMatrix μ (u τ : Matrix _ _ ℂ)) =
      kroneckerPi (fun τ : Unit ↦ schurMatrix μ (u τ : Matrix _ _ ℂ)) *
        M.reindex (Equiv.funUnique Unit _).symm (Equiv.funUnique Unit _).symm := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kroneckerPi_apply, Equiv.symm_symm, Equiv.funUnique_apply,
      Finset.univ_unique, Finset.prod_singleton]
    have h1 := congrFun (congrFun (hM (u ())) (p ())) (q ())
    simp only [Matrix.mul_apply] at h1
    exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ ↦ rfl).trans
      (h1.trans (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ ↦ rfl).symm)
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix hcomm
  refine ⟨c, Matrix.ext fun T U ↦ ?_⟩
  simpa [Matrix.one_apply, funext_iff] using congrFun (congrFun hc (fun _ ↦ T)) (fun _ ↦ U)

/-- **Multi-place unitary irreducibility (spanning translates):** for any `e : Φ → ℤ` and any
nonzero vector `v`, the translates of `v` under `∏_τ U(N_τ)` acting by `kroneckerPi` of `schurRep`
span the entire coordinate space. -/
theorem span_range_kroneckerPi_schurRep_mulVec_eq_top {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    {v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) :
        Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v) = ⊤ := by
  by_cases hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ
  · have : (kroneckerPiSchurRep N μ e).IsIrreducible := isIrreducible_kroneckerPiSchurRep hμ e
    exact IsIrreducible.span_range_apply_eq_top (ρ := kroneckerPiSchurRep N μ e) hv
  · have := BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le hμ
    exact absurd (Subsingleton.elim _ _) hv

/-- **Multi-place unitary irreducibility for the untwisted Schur matrices:** for any nonzero vector
`v`, the translates `kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ)) *ᵥ v` as `u` ranges over
`∏_τ U(N_τ)` span the entire coordinate space. -/
theorem span_range_kroneckerPi_schurMatrix_mulVec_eq_top {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    {v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) *ᵥ v) =
      ⊤ := by
  classical
  simpa only [Pi.zero_apply, coe_schurRep_apply, zpow_zero, Units.val_one, one_smul,
    Unitary.val_toUnits_apply] using
    span_range_kroneckerPi_schurRep_mulVec_eq_top (N := N) (μ := μ) 0 hv

/-- **Multi-place unitary irreducibility for the conjugated action `u ↦ ρ_{μ, e}(ū)`:** for any
`e : Φ → ℤ` and any nonzero vector `v`, the translates of `v` under `∏_τ U(N_τ)` acting via
entrywise complex conjugation span the entire coordinate space. -/
theorem span_range_kroneckerPi_schurRep_conj_mulVec_eq_top {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    {v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ)
        (GeneralLinearGroup.map (starRingEnd ℂ) (Unitary.toUnits (u τ))) :
        Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ)) *ᵥ v) = ⊤ := by
  by_cases hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ
  · have : (kroneckerPiConjSchurRep N μ e).IsIrreducible :=
      isIrreducible_kroneckerPiConjSchurRep hμ e
    simpa only [kroneckerPiConjSchurRep_apply] using
      IsIrreducible.span_range_apply_eq_top (ρ := kroneckerPiConjSchurRep N μ e) hv
  · have := BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le hμ
    exact absurd (Subsingleton.elim _ _) hv

end MultiPlace

section PolynomialModule

open MvPolynomial
open scoped ComplexOrder

/-- **Unitary irreducibility of multi-place dual Weyl modules.** Assuming `(μ τ).colLen 0 ≤ n τ`
at every place `τ`, for every nonzero polynomial
`f ∈ multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)`, the `ℂ`-span of the translates
`prodMvPolynomialMulLeft (fun τ ↦ (u τ)ᵀ) f` as `u` ranges over `∏ τ, U(N τ)` equals
`multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)`. -/
theorem span_range_prodMvPolynomialMulLeft_eq_multiDualWeylModule {Φ : Type*} [Finite Φ]
    [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) ℂ}
    (hf : f ∈ multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)) (hf_ne : f ≠ 0) :
    Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ) f) =
      multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s) := by
  classical
  have := Fintype.ofFinite Φ
  let W := multiDualWeylModule (n := n) ℂ N (fun τ s ↦ (μ τ).rowLen s)
  let B := multiStandardBasis ℂ N hμ
  -- Twisting the basis coordinate map by `prodGramMatrix` turns the right action
  -- `w ↦ w ᵥ* prodSchurMatrix μ uᵀ` into the left Schur action
  -- `v ↦ kroneckerPi (schurMatrix μ u) *ᵥ v` via `prodGramMatrix_mul_kroneckerPi_schurMatrix`.
  let φ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ]
      MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) ℂ :=
    W.subtype ∘ₗ B.equivFun.symm.toLinearMap ∘ₗ (prodGramMatrix ℂ N μ).mulVecLin
  have hsurj : Function.Surjective (prodGramMatrix ℂ N μ).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      (posDef_prodGramMatrix μ fun _ hx ↦ star_mul_self_pos_iff.mpr hx).isUnit
  have hmem (x : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) ℂ) (hx : x ∈ W) : ∃ v, φ v = x := by
    obtain ⟨v, hv⟩ := hsurj (B.equivFun ⟨x, hx⟩); exact ⟨v, by simp [φ, hv]⟩
  have hcomm (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
      prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ) (φ v) =
        φ (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) *ᵥ
          v) := by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, mulVecLin_apply,
      Submodule.coe_subtype, B]
    rw [prodMvPolynomialMulLeft_multiStandardBasis_equivFun_symm, mulVec_mulVec,
      prodGramMatrix_mul_kroneckerPi_schurMatrix, ← mulVec_mulVec, mulVec_transpose,
      prodSchurMatrix_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) fun g hg ↦ ?_
  · rintro _ ⟨u, rfl⟩
    exact prodMvPolynomialMulLeft_mem_multiDualWeylModule _ hf
  · obtain ⟨v, rfl⟩ := hmem f hf
    obtain ⟨w, rfl⟩ := hmem g hg
    have hw := (span_range_kroneckerPi_schurMatrix_mulVec_eq_top (N := N) (μ := μ) (v := v)
      (fun h ↦ hf_ne (by rw [h, map_zero]))).symm.le (Submodule.mem_top : w ∈ ⊤)
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span φ hw)
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, hcomm u v⟩

/-- **Unitary irreducibility of single-place dual Weyl modules.** Assuming `μ.colLen 0 ≤ n`, for
every nonzero polynomial `f ∈ dualWeylModule ℂ N (fun s ↦ μ.rowLen s)`, the `ℂ`-span of the
translates `mvPolynomialMulLeft (u : Matrix _ _ ℂ)ᵀ f` as `u` ranges over `U(N)` equals
`dualWeylModule ℂ N (fun s ↦ μ.rowLen s)`. -/
theorem span_range_mvPolynomialMulLeft_eq_dualWeylModule {N n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) {f : MvPolynomial (Fin N × Fin n) ℂ}
    (hf : f ∈ dualWeylModule ℂ N (fun s ↦ μ.rowLen s)) (hf_ne : f ≠ 0) :
    Submodule.span ℂ (Set.range fun u : unitaryGroup (Fin N) ℂ ↦
      mvPolynomialMulLeft (u : Matrix (Fin N) (Fin N) ℂ)ᵀ f) =
      dualWeylModule ℂ N (fun s ↦ μ.rowLen s) := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    exact mvPolynomialMulLeft_mem_dualWeylModule _ hf
  · let e := MvPolynomial.renameEquiv ℂ (Equiv.uniqueSigma (fun _ : Unit ↦ Fin N × Fin n))
    have he_symm (h : MvPolynomial (Fin N × Fin n) ℂ) : e.symm h = rename (Sigma.mk ()) h := by
      simp only [e, MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply]
      refine congrArg (fun k ↦ rename k h) (funext fun x ↦ ?_)
      rw [Equiv.uniqueSigma_symm_apply, Subsingleton.elim default ()]
    have hspan := span_range_prodMvPolynomialMulLeft_eq_multiDualWeylModule (Φ := Unit)
      (N := fun _ ↦ N) (n := fun _ ↦ n) (μ := fun _ ↦ μ) (fun _ ↦ hμ)
      (he_symm f ▸ rename_mem_multiDualWeylModule () hf)
      ((map_ne_zero_iff e.symm e.symm.injective).mpr hf_ne)
    have hmem : e.symm g ∈ Submodule.span ℂ (Set.range fun u : ∀ _ : Unit, unitaryGroup (Fin N) ℂ ↦
        prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix (Fin N) (Fin N) ℂ)ᵀ) (e.symm f)) := by
      rw [hspan, he_symm]
      exact rename_mem_multiDualWeylModule () hg
    have himg := Submodule.apply_mem_span_image_of_mem_span e.toLinearMap hmem
    rw [AlgEquiv.toLinearMap_apply, e.apply_symm_apply] at himg
    refine Submodule.span_mono ?_ himg
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨u (), ?_⟩
    dsimp only
    rw [AlgEquiv.toLinearMap_apply, he_symm, prodMvPolynomialMulLeft_rename, ← he_symm,
      e.apply_symm_apply]

end PolynomialModule

end TauCeti.DualWeylModule
