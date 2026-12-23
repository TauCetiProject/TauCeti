/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Category.ModuleCat.Ext.ExtendScalars
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
public import TauCeti.Algebra.Homology.LocalCohomology.FlatTensor
public import TauCeti.Algebra.Homology.LocalCohomology.RightDerived

/-!
# Local cohomology and flat base change

Let `S` be a flat `R`-algebra and `J` an ideal of `R`, with extension `J S` to `S`. Mathlib's
local cohomology `H^i_J(M) = (localCohomology J i).obj M` is the colimit over `n` of the groups
`Extⁱ_R(R ⧸ Jⁿ, M)`. This file compares local cohomology over `R` and over `S`.

* **Restriction of scalars.** For an `S`-module `P`, the local cohomology of `P` over `S` with
  respect to `J S`, viewed as an `R`-module, is the local cohomology over `R` of `P` viewed as an
  `R`-module, naturally in `P` (`localCohomology.restrictScalarsIso`). On the term of index `n` it
  is the isomorphism `Extⁱ_S(S ⧸ (J S)ⁿ, P) ≅ Extⁱ_S(S ⊗[R] R ⧸ Jⁿ, P) ≅ Extⁱ_R(R ⧸ Jⁿ, P)`
  given by `S ⊗[R] R ⧸ Jⁿ ≅ S ⧸ (J S)ⁿ` (`localCohomology.extendScalarsRingModIdealsIso`) and by
  the adjunction between extension and restriction of scalars
  (`ModuleCat.extendScalarsExtLinearEquiv`). No Noetherian hypothesis is needed.
* **Flat base change.** When `R` is moreover Noetherian, for every `R`-module `M` the
  `S`-modules `S ⊗[R] H^i_J(M)` and `H^i_{J S}(S ⊗[R] M)` are isomorphic
  (`localCohomology.baseChangeIso`). The isomorphism is induced on each term by the functor
  `S ⊗[R] -`: it sends `s ⊗ e`, for a class `e` of `Extⁱ_R(R ⧸ Jⁿ, M)`, to `s` times the class of
  `S ⊗[R] e` in `Extⁱ_S(S ⧸ (J S)ⁿ, S ⊗[R] M)` (`localCohomology.baseChangeIso_hom_tmul`), and it
  is natural in `M` (`localCohomology.baseChangeIso_hom_naturality`). It is
  the composite of the flat tensor isomorphism `S ⊗[R] H^i_J(M) ≅ H^i_J(S ⊗[R] M)` over `R`
  (`localCohomology.tensorIso`), which uses that `R` is Noetherian, with the restriction
  isomorphism above. Only `R` needs to be Noetherian; `S` is an arbitrary flat `R`-algebra.

## References

* Stacks Project, Lemmas 47.10.3 and 47.9.7 (flat base change of local cohomology, through the
  derived torsion functor).
* M. Brodmann and R. Sharp, *Local cohomology: an algebraic introduction with geometric
  applications*, Chapter 4 (independence of the base and flat base change).
-/

public section

noncomputable section

open CategoryTheory Limits Abelian Opposite
open scoped TensorProduct ChangeOfRings

universe u

namespace localCohomology

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (J : Ideal R)

/-- Extension of scalars sends `R ⧸ Jⁿ` to `S ⧸ (J S)ⁿ`: the `S`-linear isomorphism
`S ⊗[R] R ⧸ Jⁿ ≅ S ⧸ (J S)ⁿ`, `s ⊗ r ↦ r s`. It is `ModuleCat.extendScalarsQuotientIso` for the
ideal `Jⁿ`, followed by `Jⁿ S = (J S)ⁿ`. -/
def extendScalarsQuotientPowIso (n : ℕ) :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).obj (ModuleCat.of R (R ⧸ J ^ n)) ≅
      ModuleCat.of S (S ⧸ J.map (algebraMap R S) ^ n) :=
  ModuleCat.extendScalarsQuotientIso (J ^ n) ≪≫
    (Submodule.quotEquivOfEq _ _ (Ideal.map_pow _ J n)).toModuleIso

/-- `localCohomology.extendScalarsQuotientPowIso` sends `s ⊗ r` to the class of `r s`. -/
@[simp]
theorem extendScalarsQuotientPowIso_hom_tmul (n : ℕ) (s : S) (r : R) :
    (extendScalarsQuotientPowIso (S := S) J n).hom
        (s ⊗ₜ[R, algebraMap R S] Ideal.Quotient.mk (J ^ n) r) =
      Ideal.Quotient.mk _ (algebraMap R S r * s) :=
  -- `Submodule.quotEquivOfEq` sends the class of an element to its class
  (congrArg (Submodule.quotEquivOfEq _ _ (Ideal.map_pow _ J n))
    (ModuleCat.extendScalarsQuotientIso_hom_tmul (J ^ n) s r)).trans
      (Submodule.quotEquivOfEq_mk _ _ _ _)

/-- The inverse of `localCohomology.extendScalarsQuotientPowIso` sends the class of `s` to
`s ⊗ 1`. -/
@[simp]
theorem extendScalarsQuotientPowIso_inv_mk (n : ℕ) (s : S) :
    (extendScalarsQuotientPowIso J n).inv (Ideal.Quotient.mk (J.map (algebraMap R S) ^ n) s) =
      s ⊗ₜ[R, algebraMap R S] (1 : R ⧸ J ^ n) := by
  -- the inverse of `Submodule.quotEquivOfEq` sends the class of `s` to its class
  have h : (Submodule.quotEquivOfEq _ _ (Ideal.map_pow (algebraMap R S) J n)).symm
      (Ideal.Quotient.mk (J.map (algebraMap R S) ^ n) s) =
        Ideal.Quotient.mk ((J ^ n).map (algebraMap R S)) s :=
    (LinearEquiv.symm_apply_eq _).2 (Submodule.quotEquivOfEq_mk _ _ _ s).symm
  exact (congrArg (ModuleCat.extendScalarsQuotientIso (S := S) (J ^ n)).inv h).trans
    (ModuleCat.extendScalarsQuotientIso_inv_mk (J ^ n) s)

/-- Extension of scalars sends the diagram of the `R ⧸ Jⁿ` to the diagram of the `S ⧸ (J S)ⁿ`
(`localCohomology.extendScalarsQuotientPowIso`). -/
def extendScalarsRingModIdealsIso :
    ringModIdeals (idealPowersDiagram J) ⋙ ModuleCat.extendScalars.{u, u, u} (algebraMap R S) ≅
      ringModIdeals (idealPowersDiagram (J.map (algebraMap R S))) :=
  NatIso.ofComponents (fun t ↦ extendScalarsQuotientPowIso J t.unop) fun {t t'} w ↦ by
    apply ModuleCat.ExtendScalars.hom_ext
    intro (x : R ⧸ J ^ t.unop)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    -- both sides send `1 ⊗ r` to the class of `r`, as the transition maps send the class of `r`
    -- to the class of `r`
    exact (extendScalarsQuotientPowIso_hom_tmul J t'.unop 1 r).trans
      (congrArg ((ringModIdeals (idealPowersDiagram (J.map (algebraMap R S)))).map w)
        (extendScalarsQuotientPowIso_hom_tmul J t.unop 1 r)).symm

/-- The component of `localCohomology.extendScalarsRingModIdealsIso` at index `n` is
`localCohomology.extendScalarsQuotientPowIso`. -/
@[simp]
theorem extendScalarsRingModIdealsIso_hom_app (t : ℕᵒᵖ) :
    (extendScalarsRingModIdealsIso (S := S) J).hom.app t =
      (extendScalarsQuotientPowIso J t.unop).hom :=
  (rfl)

/-- The component of the inverse of `localCohomology.extendScalarsRingModIdealsIso` at index `n` is
the inverse of `localCohomology.extendScalarsQuotientPowIso`. -/
@[simp]
theorem extendScalarsRingModIdealsIso_inv_app (t : ℕᵒᵖ) :
    (extendScalarsRingModIdealsIso (S := S) J).inv.app t =
      (extendScalarsQuotientPowIso J t.unop).inv :=
  (rfl)

variable [Module.Flat R S] (i : ℕ)

/-- For a flat `R`-algebra `S`, the diagram of the `Extⁱ_S(S ⧸ (J S)ⁿ, -)` defining local
cohomology over `S`, followed by restriction of scalars, is isomorphic to restriction of scalars
followed by the diagram of the `Extⁱ_R(R ⧸ Jⁿ, -)`: on the term of index `n`, precomposition with
`S ⊗[R] R ⧸ Jⁿ ≅ S ⧸ (J S)ⁿ` (`localCohomology.extendScalarsRingModIdealsIso`) followed by
`ModuleCat.extendScalarsExtIso`. -/
def restrictScalarsDiagramIso :
    diagram (idealPowersDiagram (J.map (algebraMap R S))) i ⋙
        (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars (algebraMap R S)) ≅
      diagram (idealPowersDiagram J) i ⋙
        (Functor.whiskeringLeft _ _ _).obj (ModuleCat.restrictScalars (algebraMap R S)) :=
  Functor.isoWhiskerRight (NatIso.op (extendScalarsRingModIdealsIso J))
      (linearExtFunctor S (ModuleCat.{u} S) i ⋙
        (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars (algebraMap R S))) ≪≫
    Functor.isoWhiskerLeft (ringModIdeals (idealPowersDiagram J)).op
      (ModuleCat.extendScalarsExtIso i)

/-- The component of `localCohomology.restrictScalarsDiagramIso` at index `n` is precomposition
with `S ⊗[R] R ⧸ Jⁿ ≅ S ⧸ (J S)ⁿ` followed by the adjunction bijection. -/
theorem restrictScalarsDiagramIso_hom_app_app_apply (t : ℕᵒᵖᵒᵖ) (P : ModuleCat.{u} S)
    (x : Ext ((ringModIdeals (idealPowersDiagram (J.map (algebraMap R S)))).obj t.unop) P i) :
    ((restrictScalarsDiagramIso J i).hom.app t).app P x =
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).extEquiv
        ((Ext.mk₀ ((extendScalarsRingModIdealsIso J).hom.app t.unop)).comp x (zero_add i)) :=
  ModuleCat.extendScalarsExtIso_hom_app_app_apply i _ P
    ((Ext.mk₀ ((extendScalarsRingModIdealsIso J).hom.app t.unop)).comp x (zero_add i))

/-- The inverse of `localCohomology.restrictScalarsDiagramIso` at index `n` is the inverse of the
adjunction bijection followed by precomposition with `S ⧸ (J S)ⁿ ≅ S ⊗[R] R ⧸ Jⁿ`. -/
theorem restrictScalarsDiagramIso_inv_app_app_apply (t : ℕᵒᵖᵒᵖ) (P : ModuleCat.{u} S)
    (z : Ext ((ringModIdeals (idealPowersDiagram J)).obj t.unop)
      ((ModuleCat.restrictScalars (algebraMap R S)).obj P) i) :
    ((restrictScalarsDiagramIso J i).inv.app t).app P z =
      (Ext.mk₀ ((extendScalarsRingModIdealsIso J).inv.app t.unop)).comp
          ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).extEquiv.symm z) (zero_add i) :=
  congrArg (fun y ↦ (Ext.mk₀ ((extendScalarsRingModIdealsIso J).inv.app t.unop)).comp y
    (zero_add i)) (ModuleCat.extendScalarsExtIso_inv_app_app_apply i _ P z)

/-- **Local cohomology and restriction of scalars.** For a flat `R`-algebra `S`, an ideal `J` of
`R` and an `S`-module `P`, the local cohomology `H^i_{J S}(P)` over `S`, viewed as an `R`-module,
is the local cohomology `H^i_J(P)` over `R` of `P` viewed as an `R`-module, naturally in `P`. On the
term of index `n` it is `Extⁱ_S(S ⧸ (J S)ⁿ, P) ≅ Extⁱ_R(R ⧸ Jⁿ, P)`
(`localCohomology.restrictScalarsIso_hom_app_ι_app_apply`). -/
def restrictScalarsIso :
    localCohomology (J.map (algebraMap R S)) i ⋙ ModuleCat.restrictScalars (algebraMap R S) ≅
      ModuleCat.restrictScalars (algebraMap R S) ⋙ localCohomology J i :=
  (colimitCompWhiskeringRightIsoColimitComp _ _).symm ≪≫
    HasColimit.isoOfNatIso (restrictScalarsDiagramIso J i) ≪≫
    colimitCompWhiskeringLeftIsoCompColimit _ _

/-- On the term `Extⁱ_S(S ⧸ (J S)ⁿ, P)` of the colimit defining `H^i_{J S}(P)`, the isomorphism
`localCohomology.restrictScalarsIso` is the component of
`localCohomology.restrictScalarsDiagramIso`. -/
@[reassoc]
theorem restrictScalars_map_ι_restrictScalarsIso_hom_app (t : ℕᵒᵖᵒᵖ) (P : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars (algebraMap R S)).map
        ((colimit.ι (diagram (idealPowersDiagram (J.map (algebraMap R S))) i) t).app P) ≫
        (restrictScalarsIso J i).hom.app P =
      ((restrictScalarsDiagramIso J i).hom.app t).app P ≫
        (colimit.ι (diagram (idealPowersDiagram J) i) t).app
          ((ModuleCat.restrictScalars (algebraMap R S)).obj P) := by
  -- `restrictScalarsIso` is a composite of three isomorphisms of functors, each with its lemma
  -- on the legs of the colimit; its type is that of the composite only after unfolding
  -- `localCohomology` to the colimit defining it, so the composite is written out.
  have h : Functor.whiskerRight
        (colimit.ι (diagram (idealPowersDiagram (J.map (algebraMap R S))) i) t)
        (ModuleCat.restrictScalars (algebraMap R S)) ≫
          (colimitCompWhiskeringRightIsoColimitComp _ _).inv ≫
          (HasColimit.isoOfNatIso (restrictScalarsDiagramIso J i)).hom ≫
          (colimitCompWhiskeringLeftIsoCompColimit _ _).hom =
      (restrictScalarsDiagramIso J i).hom.app t ≫
        Functor.whiskerLeft (ModuleCat.restrictScalars (algebraMap R S))
          (colimit.ι (diagram (idealPowersDiagram J) i) t) := by
    simp
  exact congrArg (fun φ ↦ NatTrans.app φ P) h

/-- `localCohomology.restrictScalarsIso` sends the class of `x : Extⁱ_S(S ⧸ (J S)ⁿ, P)` to the
class of its image in `Extⁱ_R(R ⧸ Jⁿ, P)`. -/
theorem restrictScalarsIso_hom_app_ι_app_apply (t : ℕᵒᵖᵒᵖ) (P : ModuleCat.{u} S)
    (x : ((diagram (idealPowersDiagram (J.map (algebraMap R S))) i).obj t).obj P) :
    (restrictScalarsIso J i).hom.app P (ιApp (J.map (algebraMap R S)) i t P x) =
      ιApp J i t _ (((restrictScalarsDiagramIso J i).hom.app t).app P x) :=
  ConcreteCategory.congr_hom (restrictScalars_map_ι_restrictScalarsIso_hom_app J i t P) x

/-- The inverse of `localCohomology.restrictScalarsIso` sends the class of
`z : Extⁱ_R(R ⧸ Jⁿ, P)` to the class of its image in `Extⁱ_S(S ⧸ (J S)ⁿ, P)`. -/
theorem restrictScalarsIso_inv_app_ι_app_apply (t : ℕᵒᵖᵒᵖ) (P : ModuleCat.{u} S)
    (z : ((diagram (idealPowersDiagram J) i).obj t).obj
      ((ModuleCat.restrictScalars (algebraMap R S)).obj P)) :
    (restrictScalarsIso J i).inv.app P (ιApp J i t _ z) =
      ιApp (J.map (algebraMap R S)) i t P
        (((restrictScalarsDiagramIso J i).inv.app t).app P z) := by
  apply (ConcreteCategory.bijective_of_isIso ((restrictScalarsIso J i).hom.app P)).1
  -- both sides are the class of `z`, by the computation of `restrictScalarsIso` on the legs
  refine Eq.trans ?_ (restrictScalarsIso_hom_app_ι_app_apply J i t P _).symm
  simp only [Iso.inv_hom_id_app_apply]
  exact congrArg (ιApp J i t _)
    ((((restrictScalarsDiagramIso J i).app t).app P).inv_hom_id_apply z).symm

variable [IsNoetherianRing R] (M : ModuleCat.{u} R)

/-- The `R`-linear isomorphism underlying `localCohomology.baseChangeIso`: the flat tensor
isomorphism `S ⊗[R] H^i_J(M) ≅ H^i_J(S ⊗[R] M)` followed by `localCohomology.restrictScalarsIso`. -/
private def baseChangeIsoAux : ModuleCat.of R (S ⊗[R] (localCohomology J i).obj M) ≅
    (ModuleCat.restrictScalars (algebraMap R S)).obj
      ((localCohomology (J.map (algebraMap R S)) i).obj (ModuleCat.of S (S ⊗[R] M))) :=
  tensorIso S J i M ≪≫
    (localCohomology J i).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (S := S) (S ⊗[R] M)).symm ≪≫
    ((restrictScalarsIso (S := S) J i).app (ModuleCat.of S (S ⊗[R] M))).symm

/-- `baseChangeIsoAux` commutes with multiplication by `s : S`. -/
private theorem baseChangeIsoAux_hom_comm (s : S) :
    ModuleCat.ofHom ((Algebra.lsmul R R S s).rTensor _) ≫ (baseChangeIsoAux J i M).hom =
      (baseChangeIsoAux J i M).hom ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map (s • 𝟙 _) := by
  have h : ModuleCat.ofHom ((Algebra.lsmul R R S s).rTensor M) ≫
      (ModuleCat.restrictScalarsAlgebraMapIso (S := S) (S ⊗[R] M)).inv =
        (ModuleCat.restrictScalarsAlgebraMapIso (S := S) (S ⊗[R] M)).inv ≫
          (ModuleCat.restrictScalars (algebraMap R S)).map
            (s • 𝟙 (ModuleCat.of S (S ⊗[R] M))) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    -- both sides are multiplication by `s` on `S ⊗[R] M`
    exact (ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (S := S) _ _).trans
      ((TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor s x).symm.trans
        (congrArg (s • ·) (ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (S := S) _ x).symm))
  -- `s` passes through the flat tensor isomorphism (`tensorIso_hom_naturality`), the
  -- identification `h`, and `restrictScalarsIso` by naturality; local cohomology is `S`-linear.
  have h' :=
    (restrictScalarsIso (S := S) J i).inv.naturality (s • 𝟙 (ModuleCat.of S (S ⊗[R] M)))
  simp only [Functor.comp_map] at h'
  simp only [baseChangeIsoAux, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
    tensorIso_hom_naturality_assoc, ← Functor.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc, h', Functor.map_smul,
    CategoryTheory.Functor.map_id]

/-- **Flat base change of local cohomology.** For a flat algebra `S` over a Noetherian ring `R`, an
ideal `J` of `R` and an `R`-module `M`, the `S`-linear isomorphism
`S ⊗[R] H^i_J(M) ≅ H^i_{J S}(S ⊗[R] M)`. It is induced on each term by `S ⊗[R] -`: it sends `s ⊗ e`
for a class `e` of `Extⁱ_R(R ⧸ Jⁿ, M)` to `s` times the class of `S ⊗[R] e` in
`Extⁱ_S(S ⧸ (J S)ⁿ, S ⊗[R] M)` (`localCohomology.baseChangeIso_hom_tmul`). -/
def baseChangeIso : ModuleCat.of S (S ⊗[R] (localCohomology J i).obj M) ≅
    (localCohomology (J.map (algebraMap R S)) i).obj (ModuleCat.of S (S ⊗[R] M)) :=
  LinearEquiv.toModuleIso
    { toFun x := (baseChangeIsoAux J i M).hom x
      invFun y := (baseChangeIsoAux J i M).inv y
      map_add' := map_add _
      map_smul' s x := by
        rw [TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor]
        exact ConcreteCategory.congr_hom (baseChangeIsoAux_hom_comm J i M s) x
      left_inv := (baseChangeIsoAux J i M).hom_inv_id_apply
      right_inv := (baseChangeIsoAux J i M).inv_hom_id_apply }

/-- `localCohomology.baseChangeIso` is `localCohomology.baseChangeIsoAux` on elements. -/
private theorem baseChangeIso_hom_apply (x : S ⊗[R] (localCohomology J i).obj M) :
    (baseChangeIso J i M).hom x = (baseChangeIsoAux J i M).hom x :=
  (rfl)

/-- `baseChangeIso` sends `1 ⊗ e`, for a class `e` of `Extⁱ_R(R ⧸ Jⁿ, M)`, to the
class of `S ⊗[R] e` in `Extⁱ_S(S ⧸ (J S)ⁿ, S ⊗[R] M)`, through
`S ⊗[R] R ⧸ Jⁿ ≅ S ⧸ (J S)ⁿ` and `S ⊗[R] M`. -/
private theorem baseChangeIso_hom_one_tmul (t : ℕᵒᵖᵒᵖ)
    (e : Ext ((ringModIdeals (idealPowersDiagram J)).obj t.unop) M i) :
    (baseChangeIso J i M).hom ((1 : S) ⊗ₜ ιApp J i t M e) =
      ιApp (J.map (algebraMap R S)) i t (ModuleCat.of S (S ⊗[R] M))
        ((Ext.mk₀ ((extendScalarsRingModIdealsIso J).inv.app t.unop)).comp
          ((e.mapExactFunctor (ModuleCat.extendScalars (algebraMap R S))).comp
            (Ext.mk₀ (ModuleCat.extendScalarsAlgebraMapIso M).hom) (add_zero i)) (zero_add i)) := by
  -- the three steps of `baseChangeIsoAux` on the term of index `t`
  rw [baseChangeIso_hom_apply, baseChangeIsoAux, Iso.trans_hom, Iso.trans_hom,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, tensorIso_hom_tmul,
    Functor.mapIso_hom, Iso.symm_hom, map_ιApp_apply, Iso.symm_hom, Iso.app_inv,
    restrictScalarsIso_inv_app_ι_app_apply, restrictScalarsDiagramIso_inv_app_app_apply]
  -- the adjunction bijection sends `S ⊗[R] e` to `e` followed by `m ↦ 1 ⊗ m`
  exact congrArg (fun y ↦ ιApp _ i t _
      ((Ext.mk₀ ((extendScalarsRingModIdealsIso J).inv.app t.unop)).comp y (zero_add i)))
    ((AddEquiv.symm_apply_eq _).2 ((ModuleCat.extendScalarsExtLinearEquiv_apply _ _ _ _).symm.trans
      (ModuleCat.extendScalarsExtLinearEquiv_mapExactFunctor_comp (S := S) e)).symm)

/-- `localCohomology.baseChangeIso` sends `s ⊗ e`, for a class `e` of `Extⁱ_R(R ⧸ Jⁿ, M)`, to `s`
times the class of `S ⊗[R] e` in `Extⁱ_S(S ⧸ (J S)ⁿ, S ⊗[R] M)`. -/
theorem baseChangeIso_hom_tmul (s : S) (t : ℕᵒᵖᵒᵖ)
    (e : Ext ((ringModIdeals (idealPowersDiagram J)).obj t.unop) M i) :
    (baseChangeIso J i M).hom (s ⊗ₜ ιApp J i t M e) =
      s • ιApp (J.map (algebraMap R S)) i t (ModuleCat.of S (S ⊗[R] M))
        ((Ext.mk₀ ((extendScalarsRingModIdealsIso J).inv.app t.unop)).comp
          ((e.mapExactFunctor (ModuleCat.extendScalars (algebraMap R S))).comp
            (Ext.mk₀ (ModuleCat.extendScalarsAlgebraMapIso M).hom) (add_zero i)) (zero_add i)) := by
  have h : s ⊗ₜ[R] ιApp J i t M e = s • ((1 : S) ⊗ₜ ιApp J i t M e) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, baseChangeIso_hom_one_tmul]

/-- `localCohomology.baseChangeIso` is natural in the module: for an `R`-linear map `f : M → M'`, it
carries `S ⊗[R] H^i_J(f)` to `H^i_{J S}(S ⊗[R] f)`. -/
@[reassoc]
theorem baseChangeIso_hom_naturality {M' : ModuleCat.{u} R} (f : M ⟶ M') :
    ModuleCat.ofHom (((localCohomology J i).map f).hom.baseChange S) ≫
        (baseChangeIso J i M').hom =
      (baseChangeIso J i M).hom ≫ (localCohomology (J.map (algebraMap R S)) i).map
        (ModuleCat.ofHom (f.hom.baseChange S)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s h => ?_
  obtain ⟨t, e, rfl⟩ := exists_ι_app_eq J i M h
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, LinearMap.baseChange_tmul, map_ιApp_apply, baseChangeIso_hom_tmul,
    baseChangeIso_hom_tmul, map_smul, map_ιApp_apply]
  -- On the term of index `t`, both sides are the class of `S ⊗[R] e` followed by `S ⊗[R] f`, as
  -- extension of scalars of `f` is its base change (`extendScalarsAlgebraMapIso_hom_naturality`).
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, ModuleCat.extendScalarsAlgebraMapIso_hom_naturality]

end localCohomology
