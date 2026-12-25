/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.CoefficientPoly
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Rename

/-!
# Multi-place Schur matrices under a permutation of the places

Let `μ` be a family of Young diagrams indexed by a finite type `Φ` (in the applications the
infinite places of a number field). The multi-place Schur matrix `S_μ(z)`
(`TauCeti.DualWeylModule.prodSchurMatrix`) is the Kronecker product over `τ : Φ` of the one-place
Schur matrices, and the Schur jet matrix `prodSchurJetMatrix μ F` tests a power series `F` in the
variables `X (τ, b, c)` against its entries.

This file records how these objects transform when the place index `Φ` is permuted by
`e : Equiv.Perm Φ`.

* `TauCeti.DualWeylModule.prodSchurMatrix_comp_perm`: reindexing the diagrams, the matrix family
  and the tableaux by `e` leaves the Schur matrix unchanged (its entries are a product over `Φ`,
  insensitive to the order of the factors).
* `TauCeti.DualWeylModule.rename_prodCongr_genericProdSchurMatrix`: renaming the place component of
  the variables of the generic Schur matrix by `e` is the same as passing to the diagram family
  `μ ∘ e.symm` with the tableaux reindexed by `e.symm`.
* `TauCeti.DualWeylModule.prodSchurJetMatrix_rename_perm`: consequently the Schur jet matrix of a
  power series whose place variables are renamed by `e.symm` is the jet matrix for `μ ∘ e.symm`,
  read at the reindexed tableaux.

The last result lets one move a permutation of the places past the jets of a power series: it is
what relates the jets of a theta function to those of its conjugate when an automorphism of `ℂ`
permutes the infinite places of a CM field.

## Attribution

Adapted from `New.schurJet_rename_perm` in
`src/New/OneLift/HeckeValues/CharacterLift.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC). There the diagrams are given by column counts over the places of a number field;
here the ring and the place index type are arbitrary and the tableaux are those of
`TauCeti.DualWeylModule.schurMatrix`.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]

/-- **Reindexing the places.** Permuting the diagrams, the matrices and the tableaux of a
multi-place Schur matrix by `e : Equiv.Perm Φ` leaves it unchanged: each entry is a product over
`Φ` of one-place Schur matrix entries, which does not depend on the order of the places. -/
theorem prodSchurMatrix_comp_perm {N N' : Φ → ℕ} (μ : Φ → YoungDiagram) (e : Equiv.Perm Φ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (T : ∀ τ, BoundedSSYT (N' τ) (μ τ)) (U : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    prodSchurMatrix (fun σ ↦ μ (e.symm σ)) (fun σ ↦ z (e.symm σ))
        (fun σ ↦ T (e.symm σ)) (fun σ ↦ U (e.symm σ)) =
      prodSchurMatrix μ z T U := by
  simp only [prodSchurMatrix_apply]
  exact Equiv.prod_comp e.symm fun τ ↦ schurMatrix (μ τ) (z τ) (T τ) (U τ)

variable {N N' : ℕ} (μ : Φ → YoungDiagram)

/-- **Renaming the places of the generic Schur matrix.** Renaming the place component of the
variables by `e : Equiv.Perm Φ` turns the entry of the generic Schur matrix at tableaux `T`, `U`
into the entry of the generic Schur matrix for the diagram family `μ ∘ e.symm`, at the tableaux
reindexed by `e.symm`. -/
theorem rename_prodCongr_genericProdSchurMatrix (e : Equiv.Perm Φ)
    (T : ∀ τ, BoundedSSYT N' (μ τ)) (U : ∀ τ, BoundedSSYT N (μ τ)) :
    rename (e.prodCongr (Equiv.refl (Fin N' × Fin N))) (genericProdSchurMatrix R N N' μ T U) =
      genericProdSchurMatrix R N N' (fun σ ↦ μ (e.symm σ))
        (fun σ ↦ T (e.symm σ)) (fun σ ↦ U (e.symm σ)) := by
  classical
  -- Renaming the variables is a base change by the ring hom `rename (e.prodCongr 1)`, which sends
  -- `X (τ, b, c)` to `X (e τ, b, c)`; then reindex the Kronecker product by `e`.
  have hmap := congrFun₂ (genericProdSchurMatrix_map (R := R) (N := N) (N' := N') μ
    (rename (σ := Φ × Fin N' × Fin N) (e.prodCongr (Equiv.refl (Fin N' × Fin N)))).toRingHom) T U
  rw [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
  rw [hmap]
  have hvar : (fun τ ↦ Matrix.of fun b c ↦ (rename (e.prodCongr (Equiv.refl (Fin N' × Fin N))))
        (X (τ, b, c) : MvPolynomial (Φ × Fin N' × Fin N) R)) =
      fun τ ↦ Matrix.of fun (b : Fin N') (c : Fin N) ↦
        (X (e τ, b, c) : MvPolynomial (Φ × Fin N' × Fin N) R) := by
    ext τ b c
    simp [Equiv.prodCongr_apply]
  rw [hvar, genericProdSchurMatrix_def, ← prodSchurMatrix_comp_perm μ e
    (fun τ ↦ Matrix.of fun b c ↦ (X (e τ, b, c) : MvPolynomial (Φ × Fin N' × Fin N) R)) T U]
  congr 1
  ext σ b c
  simp [Equiv.apply_symm_apply]

/-- **The Schur jet matrix under a permutation of the places.** The Schur jet matrix of the power
series obtained by renaming the place component of the variables by `e.symm` equals the Schur jet
matrix for the diagram family `μ ∘ e.symm`, read at the tableaux reindexed by `e.symm`. -/
theorem prodSchurJetMatrix_rename_perm (e : Equiv.Perm Φ)
    (F : MvPowerSeries (Φ × Fin N' × Fin N) R)
    (T : ∀ τ, BoundedSSYT N' (μ τ)) (U : ∀ τ, BoundedSSYT N (μ τ)) :
    prodSchurJetMatrix μ
        (MvPowerSeries.rename (e.symm.prodCongr (Equiv.refl (Fin N' × Fin N))) F) T U =
      prodSchurJetMatrix (fun σ ↦ μ (e.symm σ)) F
        (fun σ ↦ T (e.symm σ)) (fun σ ↦ U (e.symm σ)) := by
  classical
  rw [prodSchurJetMatrix_apply, prodSchurJetMatrix_apply, jetPairing_rename_right,
    Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
    rename_prodCongr_genericProdSchurMatrix]

end TauCeti.DualWeylModule
