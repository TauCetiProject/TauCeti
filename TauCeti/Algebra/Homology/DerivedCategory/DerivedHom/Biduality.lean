/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.DerivedCategory.Localization
public import TauCeti.Algebra.Homology.LinearHomComplex.DoubleHom
public import TauCeti.Algebra.Homology.ModuleCat.KInjective

/-!
# The derived biduality map

Let `A` be a commutative ring and `ω` an object of the derived category `D(A)` of `A`-modules.
The *duality functor* `TauCeti.derivedDual A ω : D(A)ᵒᵖ ⥤ D(A)` sends `K` to `RHom_A(K, ω)`, the
derived Hom `TauCeti.derivedHom` (`TauCeti.derivedDual_obj`, `TauCeti.derivedDual_map`). This file
constructs the **biduality map** `TauCeti.derivedBidual A ω : K ⟶ RHom_A(RHom_A(K, ω), ω)`,
natural in `K` and given on cochain models by the signed evaluation `K ⟶ Hom(Hom(K, I), I)` into
the K-injective replacement `I` of `ω`.

For a dualizing complex `ω` over a Noetherian ring `A` this map is an isomorphism for every `K`
in `D^b_Coh(A)` (Stacks, Lemma 47.15.3 (0A7D)). The case `K = A[0]` is
`TauCeti.DualizingComplex.isIso_derivedBidual_app_singleFunctor`.

For every cochain complex `K`, the duality functor is computed by the Hom complex `Hom(K, I)`
(`TauCeti.derivedDualQhObjIso`), naturally in `K` (`TauCeti.derivedDualQhObjIso_hom_naturality`),
with no resolution of `K`. The signed evaluation `K ⟶ Hom(Hom(K, I), I)` of
`TauCeti.linearHomComplexEval` is a natural transformation on the homotopy category, and the
biduality map is its descent along the localization `D(A)` of the homotopy category at the
quasi-isomorphisms (`TauCeti.liftBidual`). On a cochain model the biduality map is the signed
evaluation (`TauCeti.derivedBidual_app_Qh`), so it is invertible exactly when the signed evaluation
is a quasi-isomorphism (`TauCeti.isIso_derivedBidual_app_Qh_iff`). Since the signed evaluation is
dinatural in its target, this condition does not depend on the K-injective model of `ω`: it may be
checked for any complex homotopy equivalent to `I`
(`TauCeti.quasiIso_linearHomComplexEval_iff_of_isIso`). For `ω = A[0]` over a self-injective ring,
this gives the criterion of `TauCeti.isIso_derivedBidual_coefficient_app_Qh_iff` in terms of the
linear dual complex.

## References

* [Stacks Project, Lemma 47.15.3 (0A7D)](https://stacks.math.columbia.edu/tag/0A7D).
* [Stacks Project, Section 15.71 (0A8H)](https://stacks.math.columbia.edu/tag/0A8H).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Opposite

namespace TauCeti

universe w u

variable (A : Type u) [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

local notation "C" => ModuleCat A
local notation "D" => DerivedCategory C
local notation "H" => HomotopyCategory C (ComplexShape.up ℤ)
local notation "q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

omit [HasDerivedCategory.{w} (ModuleCat.{u} A)] in
/-- **The signed evaluation into homotopy equivalent targets.** If `g : M ⟶ M'` is a homotopy
equivalence, then the signed evaluation `K ⟶ Hom(Hom(K, M), M)` is a quasi-isomorphism exactly
when `K ⟶ Hom(Hom(K, M'), M')` is: by dinaturality
(`TauCeti.linearHomComplexEval_comp_linearHomComplexPostcomp`) the two differ by postcomposition
and precomposition with homotopy equivalences. -/
theorem quasiIso_linearHomComplexEval_iff_of_isIso {M M' : CochainComplex C ℤ} (g : M ⟶ M')
    [IsIso ((q).map g)] (K : CochainComplex C ℤ) :
    QuasiIso (linearHomComplexEval K M) ↔ QuasiIso (linearHomComplexEval K M') := by
  have : IsIso ((q).map (linearHomComplexPostcomp A K g)) := by
    rw [← linearHomComplexHomotopyFunctor_obj_map]
    exact Functor.map_isIso _ _
  have : QuasiIso (linearHomComplexPostcomp A (CochainComplex.linearHomComplex A K M) g) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ((HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1 (by
        rw [← linearHomComplexHomotopyFunctor_obj_map]
        exact Functor.map_isIso _ _))
  have : QuasiIso (linearHomComplexPrecomp A (linearHomComplexPostcomp A K g) M') :=
    homotopyEquivalences_le_quasiIso _ _ _
      ((HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1 (by
        rw [← linearHomComplexHomotopyFunctor_map_app]
        exact NatIso.isIso_app_of_isIso _ _))
  rw [← quasiIso_iff_comp_right _ (linearHomComplexPostcomp A _ g),
    linearHomComplexEval_comp_linearHomComplexPostcomp, quasiIso_iff_comp_right]

variable (ω : DerivedCategory (ModuleCat.{u} A))

/-- The **duality functor** `K ↦ RHom_A(K, ω)` on the derived category of `A`-modules, the derived
Hom into `ω` as a contravariant functor. Like `TauCeti.derivedHom`, it is exposed so that its
values on objects and morphisms (`TauCeti.derivedDual_obj`, `TauCeti.derivedDual_map`) have
computed types. -/
@[expose] def derivedDual : Dᵒᵖ ⥤ D :=
  (derivedHom A C).flip.obj ω

/-- The duality functor is the flipped derived Hom functor at `ω`. -/
lemma derivedDual_def : derivedDual A ω = (derivedHom A C).flip.obj ω :=
  (rfl)

/-- The duality functor sends `K` to the derived Hom `RHom_A(K, ω)`. -/
lemma derivedDual_obj (K : Dᵒᵖ) : (derivedDual A ω).obj K = ((derivedHom A C).obj K).obj ω :=
  (rfl)

/-- The duality functor acts on a morphism by the derived Hom in its first variable. -/
lemma derivedDual_map {K L : Dᵒᵖ} (f : K ⟶ L) :
    (derivedDual A ω).map f = ((derivedHom A C).map f).app ω :=
  (rfl)

/-- The Hom complex into the K-injective replacement of `ω`, as a contravariant functor on the
homotopy category. -/
private abbrev homotopyDual : Hᵒᵖ ⥤ H :=
  (linearHomComplexHomotopyFunctor A C).flip.obj ((kInjectiveReplacement C).obj ω)

local notation "F" => homotopyDual A ω
local notation "G" => derivedDual A ω
local notation "Iω" => CategoryTheory.Quotient.as (Functor.obj (kInjectiveReplacement C) ω)

/-- On the class of a complex, the duality functor is computed by precomposition with the unit
of the K-injective replacement. -/
private def homotopyDualComparison : (Qh : H ⥤ D).op ⋙ G ≅ F ⋙ Qh :=
  NatIso.ofComponents
    (fun K ↦
      have : IsIso (derivedHomPrecompUnit A ((q).obj K.unop.as) ω) := inferInstance
      @asIso _ _ _ _ (derivedHomPrecompUnit A K.unop ω) this)
    (fun f ↦ derivedHomPrecompUnit_naturality_left A f.unop ω)

/-- **The duality functor on a cochain model.** For every cochain complex `K`, `RHom_A(K, ω)` is
the Hom complex from `K` into the K-injective replacement `I` of `ω`: precomposition with the
quasi-isomorphism `K ⟶ I(K)` to the K-injective replacement of `K` identifies `Hom(I(K), I)` with
`Hom(K, I)`. -/
def derivedDualQhObjIso (K : CochainComplex C ℤ) :
    (G).obj (op (Qh.obj ((q).obj K))) ≅
      Qh.obj ((q).obj (CochainComplex.linearHomComplex A K Iω)) :=
  (homotopyDualComparison A ω).app (op ((q).obj K))

/-- The comparison `derivedDualQhObjIso` is precomposition with the unit of the K-injective
replacement. -/
lemma derivedDualQhObjIso_hom (K : CochainComplex C ℤ) :
    (derivedDualQhObjIso A ω K).hom =
      (eqToHom (derivedDual_def A ω)).app (op (Qh.obj ((q).obj K))) ≫
        derivedHomPrecompUnit A ((q).obj K) ω := by
  rw [eqToHom_app]
  -- `derivedDual_def` holds by definition, so the transport along it is an identity.
  exact (Category.id_comp _).symm

/-- Under the comparison with Hom complexes, the duality functor acts on a cochain map by
precomposition. -/
@[reassoc]
theorem derivedDualQhObjIso_hom_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (G).map (Qh.map ((q).map f)).op ≫ (derivedDualQhObjIso A ω K).hom =
      (derivedDualQhObjIso A ω L).hom ≫ Qh.map ((q).map (linearHomComplexPrecomp A f Iω)) := by
  simpa only [derivedDualQhObjIso, Iso.app_hom, Functor.comp_obj, Functor.comp_map,
    Functor.op_map, Quiver.Hom.unop_op, homotopyDual, Functor.flip_obj_map,
    linearHomComplexHomotopyFunctor_map_app] using!
    (homotopyDualComparison A ω).hom.naturality ((q).map f).op

private def homotopyBidual : Qh ⟶ (F).rightOp ⋙ (F ⋙ Qh) where
  app K := Qh.map ((q).map (linearHomComplexEval K.as Iω))
  naturality {K L} f := by
    obtain ⟨g, rfl⟩ := (q).map_surjective f
    -- After evaluating the two Hom functors, this square is the chain-level naturality square.
    have h := congrArg (fun g ↦ Qh.map ((q).map g)) (linearHomComplexEval_naturality (M := Iω) g)
    simp only [Functor.map_comp] at h
    simp only [Functor.comp_obj, Functor.comp_map, Functor.rightOp_map, homotopyDual,
      Functor.flip_obj_map]
    exact h

/-- **The derived biduality map** `K ⟶ RHom_A(RHom_A(K, ω), ω)`, natural in `K`. On a cochain
model `K` it is the signed evaluation `K ⟶ Hom(Hom(K, I), I)` into the K-injective replacement
`I` of `ω` (`TauCeti.derivedBidual_app_Qh`). -/
def derivedBidual : 𝟭 D ⟶ (G).rightOp ⋙ G :=
  liftBidual (homotopyDualComparison A ω) (homotopyBidual A ω)

/-- **The biduality map on a cochain model.** For a cochain complex `K`, under the
identifications of `RHom_A(K, ω)` with `Hom(K, I)` and of `RHom_A(Hom(K, I), ω)` with
`Hom(Hom(K, I), I)` (`TauCeti.derivedDualQhObjIso`), the biduality map is the signed evaluation
`K ⟶ Hom(Hom(K, I), I)`, where `I` is the K-injective replacement of `ω`. -/
@[reassoc]
theorem derivedBidual_app_Qh (K : CochainComplex C ℤ) :
    (derivedBidual A ω).app (Qh.obj ((q).obj K)) ≫
      (G).map (derivedDualQhObjIso A ω K).inv.op ≫
      (derivedDualQhObjIso A ω (CochainComplex.linearHomComplex A K Iω)).hom =
      Qh.map ((q).map (linearHomComplexEval K Iω)) :=
  liftBidual_app_Qh (homotopyDualComparison A ω) (homotopyBidual A ω) ((q).obj K)

/-- On a cochain model `K`, the biduality map is invertible exactly when the signed evaluation
`K ⟶ Hom(Hom(K, I), I)` into the K-injective replacement `I` of `ω` is a quasi-isomorphism. -/
theorem isIso_derivedBidual_app_Qh_iff (K : CochainComplex C ℤ) :
    IsIso ((derivedBidual A ω).app (Qh.obj ((q).obj K))) ↔
      QuasiIso (linearHomComplexEval K Iω) :=
  (isIso_liftBidual_app_Qh_iff _ _ _).trans (isIso_Qh_map_quotient_map_iff_quasiIso _)

end TauCeti
