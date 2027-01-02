/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Quasicoherent.ZariskiComparison
public import TauCeti.AlgebraicGeometry.Sites.Etale.ULift
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Quasicoherent.EtaleComparison

/-!
# Zariski, étale and fppf cohomology of a quasi-coherent module

Let `F` be a quasi-coherent module on a scheme `S`, and `F^a : T ↦ Γ(T, T.hom^* F)` the sheaf it
defines on the small étale site (`AlgebraicGeometry.Scheme.Modules.etaleSheaf F`) and on the big
fppf site (`AlgebraicGeometry.Scheme.Modules.fppfSheaf F`). This file proves Stacks,
Proposition 35.9.3 (03DW) for the Zariski, étale and fppf topologies:

`Hⁿ(S_Zar, F) ≃+ Hⁿ(S_ét, F^a) ≃+ Hⁿ(S_fppf, F^a)`,

where the Zariski term is `TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F n`, the étale term
is the cohomology of the étale sheaf `F^a` with coefficients in `AddCommGrpCat.{u}`, and the fppf
term is `AlgebraicGeometry.Scheme.fppfCohomology` of `S` over itself, with coefficients in
`AddCommGrpCat.{u + 1}`.

The first isomorphism is `AlgebraicGeometry.Scheme.Modules.cohomologyEquivEtale`. The second
(`AlgebraicGeometry.Scheme.Modules.etaleCohomologyEquivFppf`) composes two steps: étale cohomology
does not depend on the coefficient universe (`CategoryTheory.Sheaf.H.uliftEquiv`, which applies
because lifting abelian étale sheaves to `AddCommGrpCat.{u + 1}` preserves injective objects), and
the cohomology of the universe lift of `F^a` is the fppf cohomology of `F^a`, by the Leray edge map
of `a_S : (Sch/S)_fppf → S_ét` (`AlgebraicGeometry.Scheme.Modules.etaleLiftCohomologyEquivFppf`).
The theorem `AlgebraicGeometry.Scheme.Modules.quasiCoherent_topology_comparison` states that the two
comparison homomorphisms, written out through the Leray edge maps, are bijective.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.etaleCohomologyEquivFppf`: `Hⁿ(S_ét, F^a) ≃+ Hⁿ(S_fppf, F^a)`.
* `AlgebraicGeometry.Scheme.Modules.cohomologyEquivFppf`: `Hⁿ(S_Zar, F) ≃+ Hⁿ(S_fppf, F^a)`.
* `AlgebraicGeometry.Scheme.Modules.quasiCoherent_topology_comparison`: the canonical comparison
  homomorphisms `Hⁿ(S_Zar, F) → Hⁿ(S_ét, F^a) → Hⁿ(S_fppf, F^a)` are bijective.

## References

* The Stacks Project, Proposition 35.9.3 (tag 03DW), *Quasi-coherent sheaves and topologies*.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {S : Scheme.{u}}

/-- **Étale and fppf cohomology of a quasi-coherent module agree.** For a quasi-coherent
`𝒪_S`-module `F`, the étale cohomology of `F^a`, with coefficients in `AddCommGrpCat.{u}`, is the
fppf cohomology of `F^a` on the big fppf site of `S`, with coefficients in `AddCommGrpCat.{u + 1}`
(Stacks, Proposition 35.9.3 (03DW)). It changes the coefficient universe of the étale cohomology
(`CategoryTheory.Sheaf.H.uliftEquiv`) and then applies the Leray edge map of
`a_S : (Sch/S)_fppf → S_ét` (`AlgebraicGeometry.Scheme.Modules.etaleLiftCohomologyEquivFppf`). -/
def etaleCohomologyEquivFppf (F : S.Modules) [F.IsQuasicoherent] (n : ℕ) :
    (etaleSheaf F).H.{u} n ≃+ fppfCohomology (fppfSheaf F) (Over.mk (𝟙 S)) n :=
  (Sheaf.H.uliftEquiv.{u, u + 1, u + 1} (etaleSheaf F) n).trans (etaleLiftCohomologyEquivFppf F n)

/-- The comparison `etaleCohomologyEquivFppf` lifts the coefficient universe and then compares the
lifted étale cohomology with fppf cohomology. -/
lemma etaleCohomologyEquivFppf_apply (F : S.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : (etaleSheaf F).H.{u} n) :
    etaleCohomologyEquivFppf F n x =
      etaleLiftCohomologyEquivFppf F n
        (Sheaf.H.uliftEquiv.{u, u + 1, u + 1} (etaleSheaf F) n x) :=
  (rfl)

/-- **Zariski and fppf cohomology of a quasi-coherent module agree.** For a quasi-coherent
`𝒪_S`-module `F`, its cohomology `Hⁿ(S, F)` is the fppf cohomology of `F^a` on the big fppf site of
`S` (Stacks, Proposition 35.9.3 (03DW)), through the étale cohomology of `F^a`. -/
def cohomologyEquivFppf (F : S.Modules) [F.IsQuasicoherent] (n : ℕ) :
    TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F n ≃+
      fppfCohomology (fppfSheaf F) (Over.mk (𝟙 S)) n :=
  (cohomologyEquivEtale F n).trans (etaleCohomologyEquivFppf F n)

/-- The comparison `cohomologyEquivFppf` passes through étale cohomology. -/
lemma cohomologyEquivFppf_apply (F : S.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F n) :
    cohomologyEquivFppf F n x = etaleCohomologyEquivFppf F n (cohomologyEquivEtale F n x) :=
  (rfl)

/-- **Quasi-coherent cohomology for the Zariski, étale and fppf topologies** (Stacks,
Proposition 35.9.3 (03DW)). For a quasi-coherent `𝒪_S`-module `F` and every `n`, the canonical
comparison homomorphisms `Hⁿ(S_Zar, F) → Hⁿ(S_ét, F^a) → Hⁿ(S_fppf, F^a)` are bijective.

* The first map identifies `F` with the restriction of `F^a` to the Zariski site and applies the
  Leray edge map of `π : S_ét → S_Zar`. It is
  `AlgebraicGeometry.Scheme.Modules.cohomologyEquivEtale`.
* The second map lifts the coefficient universe, identifies the lift of the étale sheaf `F^a` with
  the restriction of the fppf sheaf `F^a` to the étale site, and applies the Leray edge map of
  `a_S : (Sch/S)_fppf → S_ét`. It is
  `AlgebraicGeometry.Scheme.Modules.etaleCohomologyEquivFppf`. -/
theorem quasiCoherent_topology_comparison (F : S.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Function.Bijective
      ((Sheaf.H.lerayEdge
        ((opensToEtale S).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology S) (smallEtaleTopology S))
        ((opensToEtale S).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (Opens.grothendieckTopology S) (smallEtaleTopology S)
          (AddCommGrpCat.of (ULift ℤ))).inv (etaleSheaf F) n).comp
        (Sheaf.H.map (etaleToZariskiPushforwardObjEtaleSheafIso F).inv n) :
          TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F n →+ (etaleSheaf F).H.{u} n) ∧
    Function.Bijective
      ((fppfCohomology.equivH (fppfSheaf F) n).symm.toAddMonoidHom.comp
        ((Sheaf.H.lerayEdge (aXAdjunction S AddCommGrpCat.{u + 1})
          (aXPullbackConstantSheafIso S AddCommGrpCat.{u + 1}
            (AddCommGrpCat.of (ULift ℤ))).inv (fppfSheaf F) n).comp
          ((Sheaf.H.map (aXPushforwardObjFppfSheafIso F).inv n).comp
            (Sheaf.H.uliftEquiv.{u, u + 1, u + 1} (etaleSheaf F) n).toAddMonoidHom)) :
          (etaleSheaf F).H.{u} n →+ fppfCohomology (fppfSheaf F) (Over.mk (𝟙 S)) n) := by
  refine ⟨(congrArg Function.Bijective (funext (cohomologyEquivEtale_apply F n))).mp
    (cohomologyEquivEtale F n).bijective,
    (congrArg Function.Bijective (funext fun x ↦ ?_)).mp (etaleCohomologyEquivFppf F n).bijective⟩
  refine (AddEquiv.eq_symm_apply _).2 ?_
  rw [etaleCohomologyEquivFppf_apply, equivH_etaleLiftCohomologyEquivFppf]
  -- the composite homomorphism evaluates to the composite of the functions
  rfl

end AlgebraicGeometry.Scheme.Modules
