/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.HeckeCharacter
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.RankOne.HeckeCharacter
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Rank-one attached Galois representations and algebraic Hecke characters

Let `E` be a CM field with a CM type `Φ` and let `f` be a rank-one algebraic modular form of
weight `(0, e)` on the standard definite hermitian space of rank one (`U(1)`) that is a split
Hecke eigenform for a system `P` of complex polynomials. By
`TauCeti.RankOne.exists_isRankOneHeckeCharacter`, `f` admits a matching algebraic Hecke character
`θ : HeckeCharacter E` of infinity type `normOneInfinityType (Φ.weightToDefault e)` satisfying
`TauCeti.RankOne.IsRankOneHeckeCharacter Φ e f θ`.

Along `mostFrobenii E`, `P y.place = X - C (θ.finiteComponent y.place ϖ)` for every uniformizer
`ϖ` (`TauCeti.RankOne.IsRankOneHeckeCharacter.eventually_eq_X_sub_C_mostFrobenii`). Specializing
the general Hecke-character attachment theorems in
`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.HeckeCharacter`, any
finite-dimensional continuous `p`-adic representation `ρ` of a topological monoid `H` on a
`PadicAlgCl p`-vector space `M` carrying the module topology, attached to `ι ∘ P` along a map
`j : H → G_E`, satisfies `(ρ x).charpoly = X - C (r_θ (j x))`, hence `det (ρ x) = r_θ (j x)` and
`trace (ρ x) = r_θ (j x)`, where `r_θ = θ.galoisCharacter` is the `p`-adic Galois character of `θ`.

## Main results

* `TauCeti.RankOne.IsRankOneHeckeCharacter.charpoly_eq_X_sub_C_galoisCharacter_of_isAttached`,
  `TauCeti.RankOne.IsRankOneHeckeCharacter.linearMap_det_eq_galoisCharacter_of_isAttached`,
  `TauCeti.RankOne.IsRankOneHeckeCharacter.trace_eq_galoisCharacter_of_isAttached`: any continuous
  `p`-adic representation on a finite-dimensional `PadicAlgCl p`-space `M` carrying the module
  topology, attached to `ι ∘ P` along `j`, satisfies `(ρ x).charpoly = X - C (r_θ (j x))`,
  `det (ρ x) = r_θ (j x)`, and `trace (ρ x) = r_θ (j x)` for every `x : H`.
* `TauCeti.RankOne.exists_isRankOneHeckeCharacter_and_linearMap_det_eq_galoisCharacter`,
  `TauCeti.RankOne.exists_isRankOneHeckeCharacter_and_linearMap_det_eq_galoisCharacter_of_subrep`:
  combined existence of `θ` and equality `det ∘ ρ = r_θ ∘ j` for a rank-one split Hecke eigenform
  and a continuous `p`-adic representation on a finite-dimensional `PadicAlgCl p`-space carrying
  the module topology (stated both for `coindRep` and for the `algebraicModularForms`
  subrepresentation).

## Provenance

Adapted and generalized from `New.GaloisRep.Attached.exists_det_eq_avatar` in
`src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), building on the
rank-one Hecke character construction in `RankOne/HeckeCharacter.lean` and the general
Hecke-character attachment API in `MostFrobenii/Attached/HeckeCharacter.lean`. Here `ρ` is any
basis-free finite-dimensional `TauCeti.ContinuousRep` on a `PadicAlgCl p`-space carrying the module
topology, for a topological monoid `H` attached along any map `j : H → G_E`, and
`ι : ℂ →+* PadicAlgCl p` is any ring homomorphism rather than a field isomorphism.
-/

public section

open Filter IsDedekindDomain NumberField Polynomial Representation Topology
open TauCeti.GaloisRep TauCeti.GlobalNumberFields
open scoped Polynomial WithZero

namespace TauCeti.RankOne

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace IsRankOneHeckeCharacter

/-- Along most Frobenii, a rank-one eigenform matching `θ` has Hecke polynomial
`X - C (θ.finiteComponent y.place ϖ)` for some uniformizer `ϖ`. -/
private theorem eventually_exists_eq_X_sub_C {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {θ : HeckeCharacter E} (hθ : IsRankOneHeckeCharacter Φ e f θ)
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]} (hf_eig : (coindRep Φ e).IsSplitHeckeEigenform f P) :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ∃ ϖ : (y.place.adicCompletion E)ˣ,
        Valued.v (ϖ : y.place.adicCompletion E) = WithZero.exp (-1) ∧
          P y.place = X - C (θ.finiteComponent y.place ϖ : ℂ) :=
  (hθ.eventually_eq_X_sub_C_mostFrobenii hf_eig).mono fun y hy ↦
    let ⟨ϖ, hϖ⟩ := y.place.exists_unit_valued_eq_exp E (-1)
    ⟨ϖ, hϖ, hy ϖ hϖ⟩

/-- **The characteristic polynomial of a rank-one attached representation is `X - C (r_θ ∘ j)`.**
If `θ` matches a rank-one split Hecke eigenform `f` of weight `(0, e)` with polynomial system `P`,
and `ρ` is a continuous `p`-adic representation on a finite-dimensional `PadicAlgCl p`-space `M`
carrying the module topology, attached to `ι ∘ P` along `j`, then
`(ρ x).charpoly = X - C (r_θ (j x))` for every `x : H`. -/
theorem charpoly_eq_X_sub_C_galoisCharacter_of_isAttached {Φ : CMType E}
    {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {θ : HeckeCharacter E} (hθ : IsRankOneHeckeCharacter Φ e f θ)
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]} (hf_eig : (coindRep Φ e).IsSplitHeckeEigenform f P)
    {p : ℕ} [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p)
    {H M : Type*} [Monoid H] [TopologicalSpace H] [AddCommGroup M] [Module (PadicAlgCl p) M]
    [FiniteDimensional (PadicAlgCl p) M] [TopologicalSpace M] [IsModuleTopology (PadicAlgCl p) M]
    {ρ : ContinuousRep H (PadicAlgCl p) M} {j : H → Field.absoluteGaloisGroup E}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) (x : H) :
    (ρ x).charpoly = X - C (θ.galoisCharacter hθ.infinityType_eq ι (j x) : PadicAlgCl p) :=
  hρ.charpoly_eq_X_sub_C_galoisCharacter hθ.infinityType_eq
    (hθ.eventually_exists_eq_X_sub_C hf_eig) x

/-- **The determinant of a rank-one attached representation equals `r_θ ∘ j`.**
If `θ` matches a rank-one split Hecke eigenform `f` of weight `(0, e)` with polynomial system `P`,
and `ρ` is a continuous `p`-adic representation on a finite-dimensional `PadicAlgCl p`-space `M`
carrying the module topology, attached to `ι ∘ P` along `j`, then `det (ρ x) = r_θ (j x)` for
every `x : H`. -/
theorem linearMap_det_eq_galoisCharacter_of_isAttached {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {θ : HeckeCharacter E} (hθ : IsRankOneHeckeCharacter Φ e f θ)
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]} (hf_eig : (coindRep Φ e).IsSplitHeckeEigenform f P)
    {p : ℕ} [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p)
    {H M : Type*} [Monoid H] [TopologicalSpace H] [AddCommGroup M] [Module (PadicAlgCl p) M]
    [FiniteDimensional (PadicAlgCl p) M] [TopologicalSpace M] [IsModuleTopology (PadicAlgCl p) M]
    {ρ : ContinuousRep H (PadicAlgCl p) M} {j : H → Field.absoluteGaloisGroup E}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) (x : H) :
    LinearMap.det (ρ x) = (θ.galoisCharacter hθ.infinityType_eq ι (j x) : PadicAlgCl p) :=
  hρ.linearMap_det_eq_galoisCharacter hθ.infinityType_eq
    (hθ.eventually_exists_eq_X_sub_C hf_eig) x

/-- **The trace of a rank-one attached representation equals `r_θ ∘ j`.**
Under the hypotheses of `linearMap_det_eq_galoisCharacter_of_isAttached` (including
`[IsModuleTopology (PadicAlgCl p) M]`), `trace (ρ x) = r_θ (j x)` for every `x : H`. -/
theorem trace_eq_galoisCharacter_of_isAttached {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {θ : HeckeCharacter E} (hθ : IsRankOneHeckeCharacter Φ e f θ)
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]} (hf_eig : (coindRep Φ e).IsSplitHeckeEigenform f P)
    {p : ℕ} [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p)
    {H M : Type*} [Monoid H] [TopologicalSpace H] [AddCommGroup M] [Module (PadicAlgCl p) M]
    [FiniteDimensional (PadicAlgCl p) M] [TopologicalSpace M] [IsModuleTopology (PadicAlgCl p) M]
    {ρ : ContinuousRep H (PadicAlgCl p) M} {j : H → Field.absoluteGaloisGroup E}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) (x : H) :
    LinearMap.trace (PadicAlgCl p) M (ρ x) =
      (θ.galoisCharacter hθ.infinityType_eq ι (j x) : PadicAlgCl p) :=
  hρ.trace_eq_galoisCharacter hθ.infinityType_eq
    (hθ.eventually_exists_eq_X_sub_C hf_eig) x

end IsRankOneHeckeCharacter

/-- **Rank-one attached representations have determinant `r_θ ∘ j`.** For any rank-one algebraic
modular form `f` of weight `(0, e)` that is a split Hecke eigenform for `P`, and any continuous
`p`-adic representation `ρ` on a finite-dimensional `PadicAlgCl p`-space `M` carrying the module
topology, attached to `ι ∘ P` along `j`, there is a matching algebraic Hecke character `θ` of `E`
whose `p`-adic Galois character `r_θ` satisfies `det ∘ ρ = r_θ ∘ j`. -/
theorem exists_isRankOneHeckeCharacter_and_linearMap_det_eq_galoisCharacter {Φ : CMType E}
    {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    (hf : f ∈ (FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e))
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]} (hf_eig : (coindRep Φ e).IsSplitHeckeEigenform f P)
    {p : ℕ} [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p)
    {H M : Type*} [Monoid H] [TopologicalSpace H] [AddCommGroup M] [Module (PadicAlgCl p) M]
    [FiniteDimensional (PadicAlgCl p) M] [TopologicalSpace M] [IsModuleTopology (PadicAlgCl p) M]
    {ρ : ContinuousRep H (PadicAlgCl p) M} {j : H → Field.absoluteGaloisGroup E}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) :
    ∃ (θ : HeckeCharacter E) (hθ : IsRankOneHeckeCharacter Φ e f θ),
      ∀ x : H, LinearMap.det (ρ x) =
        (θ.galoisCharacter hθ.infinityType_eq ι (j x) : PadicAlgCl p) := by
  obtain ⟨θ, hθ⟩ := exists_isRankOneHeckeCharacter hf hf_eig.ne_zero
  exact ⟨θ, hθ, fun x ↦ hθ.linearMap_det_eq_galoisCharacter_of_isAttached hf_eig ι hρ x⟩

/-- **Subrepresentation form.** Version of
`exists_isRankOneHeckeCharacter_and_linearMap_det_eq_galoisCharacter` for a split Hecke eigenform
`φ` inside the subrepresentation `algebraicModularForms` and a continuous `p`-adic representation
on a finite-dimensional `PadicAlgCl p`-space carrying the module topology. -/
theorem exists_isRankOneHeckeCharacter_and_linearMap_det_eq_galoisCharacter_of_subrep
    {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {φ : ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e)).toSubmodule}
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]}
    (hφ : ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e)).toRepresentation.IsSplitHeckeEigenform φ P)
    {p : ℕ} [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p)
    {H M : Type*} [Monoid H] [TopologicalSpace H] [AddCommGroup M] [Module (PadicAlgCl p) M]
    [FiniteDimensional (PadicAlgCl p) M] [TopologicalSpace M] [IsModuleTopology (PadicAlgCl p) M]
    {ρ : ContinuousRep H (PadicAlgCl p) M} {j : H → Field.absoluteGaloisGroup E}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) :
    ∃ (θ : HeckeCharacter E) (hθ : IsRankOneHeckeCharacter Φ e φ.val θ),
      ∀ x : H, LinearMap.det (ρ x) =
        (θ.galoisCharacter hθ.infinityType_eq ι (j x) : PadicAlgCl p) :=
  exists_isRankOneHeckeCharacter_and_linearMap_det_eq_galoisCharacter φ.property
    ((Subrepresentation.isSplitHeckeEigenform_toRepresentation_iff _).1 hφ) ι hρ

end TauCeti.RankOne
