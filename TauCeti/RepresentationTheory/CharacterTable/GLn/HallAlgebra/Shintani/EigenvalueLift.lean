/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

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

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from `New.exists_lift_brauerLift` in `src/Lib/LocalGL/Shintani/CosetDescent.lean` of
  grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC).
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

end TauCeti.HallAlgebra
