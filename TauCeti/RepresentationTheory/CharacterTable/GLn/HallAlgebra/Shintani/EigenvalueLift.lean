/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.TorusLift

/-!
# Shintani lifting of eigenvalue sums

For a finite-field extension `k ⊆ k'`, a field `K ⊇ k`, and a function `η : K → ℂ`, this file
specializes the general rank-induction lifting theorems in
`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift` to Green's cuspidal
function `C_η = greenCuspidal K η` and the eigenvalue sum `β_η = eigenvalueSum K η`:

* `TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius`: an `R`-lift of
  `C_η · μ` yields an `R`-lift of `β_η`.
* `exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_pointwiseMul_moebius`:
  if for every positive rank `m + 1` some `R`-linear combination of characters of
  `GL_{m+1}(k') ⋊ Gal(k'/k)` descends to `C_η · μ`, then `β_η` lifts over `R` (handling rank `0`
  automatically).
* `TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum`: for `K ⊇ k'` algebraically closed and a
  multiplicative character `θ` of `K`, the eigenvalue sum `β_θ` lifts over every `R`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from `New.exists_lift_brauerLift` in `src/Lib/LocalGL/Shintani/CosetDescent.lean` of
  grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC).
  `exists_liftsTo_eigenvalueSum` ports the same lemma from
  leanprover-community/riemann-hypothesis at `bc0e48a9c6`
  (https://github.com/leanprover-community/riemann-hypothesis, the same path, Apache 2.0).
-/

public section

namespace TauCeti.HallAlgebra

variable {R k k' K : Type*} [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k']
  [CommRing R] [Algebra R ℂ] [Field K] [Algebra k K]

/-- If `C_η · μ` lifts over `R`, then the eigenvalue sum `β_η = eigenvalueSum K η` lifts over `R`.
-/
theorem exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius (η : K → ℂ) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k) I) :
    ∃ B : HallAlgebra k', LiftsTo R (eigenvalueSum K η : HallAlgebra k) B :=
  hI.exists_of_pointwiseMul_moebius (greenCuspidal_mul_constOne (k := k) K η) (fun _ ↦ rfl)
    (greenCuspidal_eq_mul_constOne (k := k) K η fun _ ↦ rfl)

/-- If for every positive rank `m + 1` some `R`-linear combination of characters of
`GL_{m+1}(k') ⋊ Gal(k'/k)` descends to `C_η · μ`, then the eigenvalue sum `β_η = eigenvalueSum K η`
lifts over `R`. -/
theorem exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_pointwiseMul_moebius (η : K → ℂ)
    (h : ∀ m : ℕ, ∃ Φ ∈ Submodule.span R
        (Set.range (FDRep.character (G := GalSemidirect k k' (Fin (m + 1))))),
      DescendsTo (k := k) (k' := k') Φ
        (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k)) :
    ∃ B : HallAlgebra k', LiftsTo R (eigenvalueSum K η : HallAlgebra k) B := by
  obtain ⟨I, hI⟩ : ∃ I : HallAlgebra k',
      LiftsTo R (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k) I := by
    refine LiftsTo.exists_of_descendsTo ?_
    rintro (_ | m)
    · refine ⟨0, zero_mem _, descendsTo_iff_forall.mpr fun _ _ _ _ _ _ ↦ ?_⟩
      simp [toClassFunction_apply, greenCuspidal_eq_zero_of_dim_eq_zero K η]
    · exact h m
  exact exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius (k := k) (k' := k') (R := R) η hI

open scoped TensorProduct in
/-- For an algebraically closed field `K ⊇ k'` and a multiplicative character `θ` of `K`, the
eigenvalue sum `β_θ = eigenvalueSum K θ` lifts over every `R`: some `B : HallAlgebra k'` satisfies
`LiftsTo R β_θ B`. -/
theorem exists_liftsTo_eigenvalueSum [Algebra k' K] [IsScalarTower k k' K] [IsAlgClosed K]
    (θ : MulChar K ℂ) :
    ∃ B : HallAlgebra k', LiftsTo R (eigenvalueSum K θ : HallAlgebra k) B := by
  classical
  have : Fintype k' := .ofFinite k'
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  refine exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_pointwiseMul_moebius θ fun m ↦ ?_
  let L := FiniteField.Extension k (ringChar k) (m + 1)
  have : Finite (k' ⊗[k] L) := Module.finite_of_finite k'
  have : Fintype (k' ⊗[k] L)ˣ := .ofFinite _
  obtain ⟨Φ, hΦ, hΦ_desc, -⟩ := exists_torus_induced_descendsTo (ι := Fin (m + 1))
    (by rw [FiniteField.finrank_extension, Fintype.card_fin]) θ
    (Algebra.TensorProduct.lift (Algebra.ofId k' K) (IsAlgClosed.lift : L →ₐ[k] K)
      fun _ _ ↦ .all _ _)
  exact ⟨Φ, Submodule.subset_span hΦ, hΦ_desc⟩

end TauCeti.HallAlgebra
