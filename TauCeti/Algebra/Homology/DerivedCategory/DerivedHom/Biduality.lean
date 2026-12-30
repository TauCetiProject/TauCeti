/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.LinearHomComplex.DoubleHom
public import TauCeti.Algebra.Homology.ModuleCat.KInjective

/-!
# The derived biduality map

Let `A` be a commutative ring and `ω` an object of the derived category `D(A)` of `A`-modules.
The *duality functor* `TauCeti.derivedDual A ω : D(A)ᵒᵖ ⥤ D(A)` sends `K` to `RHom_A(K, ω)`, the
derived Hom `TauCeti.derivedHom`. This file constructs the natural **biduality map**

`TauCeti.derivedBidual A ω : K ⟶ RHom_A(RHom_A(K, ω), ω)`,

For a dualizing complex `ω` over a Noetherian ring `A` this map is an isomorphism for every `K`
in `D^b_Coh(A)` (Stacks, Lemma 47.15.3 (0A7D)); Tau Ceti proves it at `K = A[0]` only
(`TauCeti.DualizingComplex.isIso_derivedBidual_app_singleFunctor`).

A natural transformation `𝟭 ⟶ Gᵒᵖ ⋙ G` on the derived category, for a contravariant functor `G`
computed on the homotopy category by a contravariant functor `F`, is obtained from a natural map
`Qh ⟶ Fᵒᵖ ⋙ F ⋙ Qh` by descent along the localization `Qh` (`TauCeti.liftBidual`). Its value on
a class `Qh(K)` is the given map up to the comparisons (`TauCeti.liftBidual_app_Qh`).

Let `I` be the K-injective replacement of `ω`. For every cochain complex `K`, the duality functor
is computed by the Hom complex `Hom(K, I)` (`TauCeti.derivedDualQhObjIso`), naturally in `K`
(`TauCeti.derivedDualQhObjIso_hom_naturality`), with no resolution of `K`. The biduality map is
the descent to `D(A)` of the signed evaluation `K ⟶ Hom(Hom(K, I), I)` of
`TauCeti.linearHomComplexEval`, which is a natural transformation on the homotopy category; it
descends along the localization `D(A)` of the homotopy category at the quasi-isomorphisms
(`TauCeti.liftBidual`). On a
cochain model the biduality map is the signed evaluation (`TauCeti.derivedBidual_app_Qh`), so it is
invertible exactly when the signed evaluation is a quasi-isomorphism
(`TauCeti.isIso_derivedBidual_app_Qh_iff`).

For `ω = A[0]` over a self-injective ring `A`, the coefficient complex `A[0]` is itself
K-injective, and `TauCeti.derivedCoefficientBidual` is a biduality map for the same duality functor
`TauCeti.derivedDual A A[0]`, obtained by the same descent `TauCeti.liftBidual` from the linear dual
complex `Hom(K, A[0])` in place of `Hom(K, I)`. The two maps are not compared here.

## References

* [Stacks Project, Lemma 47.15.3 (0A7D)](https://stacks.math.columbia.edu/tag/0A7D).
* [Stacks Project, Section 15.71 (0A8H)](https://stacks.math.columbia.edu/tag/0A8H).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Opposite

namespace TauCeti

section Descent

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {G : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C}
  {F : (HomotopyCategory C (ComplexShape.up ℤ))ᵒᵖ ⥤ HomotopyCategory C (ComplexShape.up ℤ)}

/-- The double comparison `G(G(Qh K)) ≅ Qh(F(F K))` induced by a comparison of `G` with `F`. -/
private def bidualComparison (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅
      F ⋙ Qh) :
    Qh ⋙ (G.rightOp ⋙ G) ≅ F.rightOp ⋙ (F ⋙ Qh) :=
  let e' : Qh ⋙ G.rightOp ≅ F.rightOp ⋙ (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op :=
    Functor.isoWhiskerLeft (opOp _) (NatIso.op e.symm)
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e' G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.rightOp e

private theorem bidualComparison_hom_app
    (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh)
    (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    (bidualComparison e).hom.app K =
      G.map (e.inv.app (op K)).op ≫ e.hom.app (op (F.obj (op K))) := by
  -- The associators have identity components.
  change 𝟙 _ ≫ G.map (e.inv.app (op K)).op ≫ 𝟙 _ ≫ e.hom.app (op (F.obj (op K))) = _
  simp only [Category.id_comp]

private abbrev bidualLifting
    (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh) :
    Localization.Lifting Qh (HomotopyCategory.quasiIso C _) (F.rightOp ⋙ (F ⋙ Qh))
      (G.rightOp ⋙ G) :=
  ⟨bidualComparison e⟩

/-- **Descent of a biduality map.** Let `G` be a contravariant functor on the derived category and
`e` a comparison of `G` on classes `Qh(K)` with a contravariant functor `F` on the homotopy
category. A natural map `β : Qh(K) ⟶ Qh(F(F(K)))` descends to a natural map `X ⟶ G(G(X))` on the
derived category, whose value on `Qh(K)` is `β` up to `e` (`TauCeti.liftBidual_app_Qh`). -/
def liftBidual (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh)
    (β : Qh ⟶ F.rightOp ⋙ (F ⋙ Qh)) : 𝟭 (DerivedCategory C) ⟶ G.rightOp ⋙ G :=
  letI := bidualLifting e
  Localization.liftNatTrans Qh (HomotopyCategory.quasiIso C _) Qh
    (F.rightOp ⋙ (F ⋙ Qh)) (𝟭 _) (G.rightOp ⋙ G) β

/-- On the class `Qh(K)` of a complex, the descended biduality map followed by the comparisons
`G(G(Qh K)) ≅ G(Qh(F K)) ≅ Qh(F(F K))` is the given map `β`. -/
@[reassoc]
theorem liftBidual_app_Qh
    (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh)
    (β : Qh ⟶ F.rightOp ⋙ (F ⋙ Qh)) (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    (liftBidual e β).app (Qh.obj K) ≫ G.map (e.inv.app (op K)).op ≫
        e.hom.app (op (F.obj (op K))) =
      β.app K := by
  let := bidualLifting e
  let e' := (bidualComparison e).app K
  have h (f : Qh.obj K ⟶ (F.rightOp ⋙ (F ⋙ Qh)).obj K) :
      (Qh.rightUnitor.hom.app K ≫ f ≫ e'.inv) ≫ e'.hom = f := by
    simp only [Functor.rightUnitor_hom_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Category.id_comp f
  rw [← bidualComparison_hom_app, liftBidual, Localization.liftNatTrans_app]
  exact h (β.app K)

/-- On the class `Qh(K)` of a complex, the descended biduality map is invertible exactly when the
given map `β` is. -/
theorem isIso_liftBidual_app_Qh_iff
    (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh)
    (β : Qh ⟶ F.rightOp ⋙ (F ⋙ Qh)) (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    IsIso ((liftBidual e β).app (Qh.obj K)) ↔ IsIso (β.app K) := by
  rw [← liftBidual_app_Qh e β K, isIso_comp_right_iff]

end Descent

universe w u

variable (A : Type u) [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

local notation "C" => ModuleCat A
local notation "D" => DerivedCategory C
local notation "H" => HomotopyCategory C (ComplexShape.up ℤ)
local notation "q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

variable (ω : DerivedCategory (ModuleCat.{u} A))

/-- The **duality functor** `K ↦ RHom_A(K, ω)` on the derived category of `A`-modules, the derived
Hom into `ω` as a contravariant functor. It is exposed so that comparisons for particular `ω`,
such as the coefficient dual over a self-injective ring, can unfold it. -/
@[expose] def derivedDual : Dᵒᵖ ⥤ D :=
  (derivedHom A C).flip.obj ω

/-- The duality functor is the flipped derived Hom functor at `ω`. -/
lemma derivedDual_def : derivedDual A ω = (derivedHom A C).flip.obj ω :=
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
