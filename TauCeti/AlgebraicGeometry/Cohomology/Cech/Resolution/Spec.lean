/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.CategoryTheory.Limits.Lattice
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients

/-!
# Čech resolution on an affine base

The Čech complex of the modules of sections identifies with the global sections of the direct
image of the sheaf-valued Čech resolution (`cechSheafComplexSpecSectionsIso`). For quasi-coherent
coefficients and a finite family whose nonempty intersections are quasi-compact and quasi-separated
over `Spec R`, the tilde adjunction identifies the sheafification of the sections complex with
the direct image of the sheaf-valued resolution (`tildeCechComplexIso`). The lemmas
`tildeCechComplexIso_hom_f` and `tildeCechComplexIso_hom_f_π` describe its maps in each degree
and on each chart projection, respectively.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

private theorem image_preimage_over_top (V : X.Opens) :
    V.ι ''ᵁ V.ι ⁻¹ᵁ ((X ↘ Spec (.of R)) ⁻¹ᵁ ⊤) = V := by
  rw [Scheme.Hom.preimage_top, Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top]

/-- The global sections of the pushed-forward chart restriction are the sections on the chart,
with their action by the base ring. -/
def cechChartSectionsIso (M : X.Modules) (V : X.Opens) :
    (moduleSpecΓFunctor (R := .of R)).obj
      ((pushforward (X ↘ Spec (.of R))).obj
        ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M))) ≅
        ((sectionsBasePresheafFunctor R).obj M).obj (op V) := by
  let S := Spec (.of R)
  let f := X ↘ S
  let A := V.ι ⁻¹ᵁ (f ⁻¹ᵁ (⊤ : S.Opens))
  let V' := V.ι ''ᵁ A
  let N := (Scheme.Opens.restrictPushforward V).obj M
  let : V.toScheme.Over S := ⟨V.ι ≫ f⟩
  let : V.ι.IsOver S := ⟨rfl⟩
  let : f.IsOver S := ⟨by simp [f, S, specOverSpec_over]⟩
  let K := (pushforward f).obj N
  let a := (pushforwardSectionsBaseLinearEquiv R f N ⊤).toModuleIso
  let b := (pushforwardSectionsBaseLinearEquiv R V.ι (M.restrict V.ι) (f ⁻¹ᵁ ⊤)).toModuleIso
  let := sectionsBaseModule R (M.restrict V.ι) A
  let := sectionsBaseModule R M V'
  let e : Γ(M.restrict V.ι, A) ≃ₗ[R] Γ(M, V') :=
    (M.restrictAppIso V.ι A).addCommGroupIsoToAddEquiv.toLinearEquiv
      (restrictAppIso_hom_smul_baseRing R M V A)
  let c := ((sectionsBasePresheafFunctor R).obj M).mapIso
    (eqToIso (image_preimage_over_top R V).symm).op
  exact ((pushforward f).obj N).globalSectionsModuleSpecΓLinearEquiv.symm.toModuleIso ≪≫
    (globalSectionsLinearEquivSectionsBaseTop R K).toModuleIso ≪≫ a ≪≫ b ≪≫ e.toModuleIso ≪≫ c

/-- On section elements, the chart isomorphism is the global sections equivalence followed
by transport from the ambient image of the chart preimage of the top open back to the chart. -/
@[simp]
theorem cechChartSectionsIso_hom_apply (M : X.Modules) (V : X.Opens)
    (x : (moduleSpecΓFunctor (R := .of R)).obj
      ((pushforward (X ↘ Spec (.of R))).obj
        ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M)))) :
    (cechChartSectionsIso R M V).hom x =
      M.presheaf.map (eqToHom (by
        rw [Scheme.Hom.preimage_top, Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top] :
          V = V.ι ''ᵁ V.ι ⁻¹ᵁ ((X ↘ Spec (.of R)) ⁻¹ᵁ ⊤))).op
        (((pushforward (X ↘ Spec (.of R))).obj
          ((Scheme.Opens.restrictPushforward V).obj M)).moduleSpecΓAddEquiv x) := by
  let K := (pushforward (X ↘ Spec (.of R))).obj ((Scheme.Opens.restrictPushforward V).obj M)
  let f := X ↘ Spec (.of R)
  let A := V.ι ⁻¹ᵁ (f ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens))
  let : V.toScheme.Over (Spec (.of R)) := ⟨V.ι ≫ f⟩
  let : V.ι.IsOver (Spec (.of R)) := ⟨rfl⟩
  let : f.IsOver (Spec (.of R)) := ⟨by simp [f, specOverSpec_over]⟩
  -- Unbundle the composition of module morphisms and evaluate each on its section carrier.
  change M.presheaf.map (eqToHom (image_preimage_over_top R V).symm).op
    ((M.restrictAppIso V.ι A).hom
      ((pushforwardSectionsBaseLinearEquiv R V.ι (M.restrict V.ι) (f ⁻¹ᵁ ⊤))
        ((pushforwardSectionsBaseLinearEquiv R f ((Scheme.Opens.restrictPushforward V).obj M) ⊤)
          (globalSectionsLinearEquivSectionsBaseTop R K
            (K.globalSectionsModuleSpecΓLinearEquiv.symm x))))) = _
  -- The two scalar-restriction equivalences act as the identity on section elements.
  simp only [globalSectionsLinearEquivSectionsBaseTop_apply,
    globalSectionsModuleSpecΓLinearEquiv_symm_apply]
  let y : Γ(M.restrict V.ι, A) := K.moduleSpecΓAddEquiv x
  let ρ := M.presheaf.map (eqToHom (image_preimage_over_top R V).symm).op
  refine Eq.trans (b := ρ ((M.restrictAppIso V.ι A).hom y)) ?_ ?_
  · -- The pushforward formulas are stated on the unbundled section carriers.
    erw [pushforwardSectionsBaseLinearEquiv_apply, pushforwardSectionsBaseLinearEquiv_apply]
    rfl
  · exact congrArg (fun z ↦ ρ z) (restrictAppIso_hom_apply V.ι M A y)

/-- The chart isomorphisms commute with the restriction map for an inclusion of opens. -/
theorem cechChartSectionsIso_naturality (M : X.Modules)
    {V W : X.Opensᵒᵖ} (i : V ⟶ W) :
    (pushforward (X ↘ Spec (.of R)) ⋙ moduleSpecΓFunctor (R := .of R)).map
        ((restrictPushforwardMap (leOfHom i.unop)).app M) ≫
      (cechChartSectionsIso R M W.unop).hom =
      (cechChartSectionsIso R M V.unop).hom ≫ ((sectionsBasePresheafFunctor R).obj M).map i := by
    ext x
    let f := X ↘ Spec (.of R)
    let ψ := (pushforward f).map ((restrictPushforwardMap (leOfHom i.unop)).app M)
    -- Under evaluation, the right map is restriction and the left map is global sections of ψ.
    change (cechChartSectionsIso R M W.unop).hom ((moduleSpecΓFunctor (R := .of R)).map ψ x) =
      M.presheaf.map i ((cechChartSectionsIso R M V.unop).hom x)
    let j (A : X.Opens) := (eqToHom (image_preimage_over_top R A).symm).op
    let s : Γ(M, V.unop.ι ''ᵁ V.unop.ι ⁻¹ᵁ (f ⁻¹ᵁ ⊤)) :=
      ((pushforward f).obj ((Scheme.Opens.restrictPushforward V.unop).obj M)).moduleSpecΓAddEquiv x
    let k := (homOfLE (Scheme.Opens.ι_image_preimage_mono (leOfHom i.unop) (f ⁻¹ᵁ ⊤))).op
    have e := ψ.moduleSpecΓAddEquiv_naturality x
    have e' : ψ.app ⊤ s = M.presheaf.map k s := by
      -- Evaluation at the top open computes restriction on the ambient preimage.
      erw [pushforward_map_app, restrictPushforwardMap_app_app]
      rfl
    have e'' : M.presheaf.map (j W.unop) (M.presheaf.map k s) =
        M.presheaf.map i (M.presheaf.map (j V.unop) s) := by
      rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
      exact congrArg (fun k ↦ M.presheaf.map k s) (Subsingleton.elim _ _)
    rw [cechChartSectionsIso_hom_apply, cechChartSectionsIso_hom_apply, e, e', e'']

private def cechChartSectionsNatIso (M : X.Modules) :
    X.restrictPushforwardPresheaf.flip.obj M ⋙ pushforward (X ↘ Spec (.of R)) ⋙
      moduleSpecΓFunctor (R := .of R) ≅ (sectionsBasePresheafFunctor R).obj M :=
  restrictPushforwardPresheafNatIso M
    (pushforward (X ↘ Spec (.of R)) ⋙ moduleSpecΓFunctor (R := .of R)) _
    (fun V ↦ cechChartSectionsIso R M V.unop) (cechChartSectionsIso_naturality R M)

private theorem cechChartSectionsNatIso_hom_app (M : X.Modules) (V : X.Opensᵒᵖ) :
    let F := pushforward (X ↘ Spec (.of R)) ⋙ moduleSpecΓFunctor (R := .of R)
    (cechChartSectionsNatIso R M).hom.app V =
      F.map (restrictPushforwardPresheafObjIso M V).hom ≫
        (cechChartSectionsIso R M V.unop).hom :=
  restrictPushforwardPresheafNatIso_hom_app M _ _ _ _ V

/-- Over `Spec R`, global sections of the pushed-forward Čech resolution identify with the
Čech complex of `R`-modules of sections of `M`. -/
def cechSheafComplexSpecSectionsIso {ι : Type u} (U : ι → X.Opens) (M : X.Modules) :
    (((pushforward (X ↘ Spec (.of R))).mapHomologicalComplex (.up ℕ) ⋙
        (moduleSpecΓFunctor (R := .of R)).mapHomologicalComplex (.up ℕ)).obj
          ((cechSheafComplexFunctor U).obj M)) ≅
      (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M) :=
  let F := pushforward (X ↘ Spec (.of R)) ⋙ moduleSpecΓFunctor (R := .of R)
  (Functor.mapHomologicalComplexCompIso (Iso.refl F) (.up ℕ)).app _ ≪≫
    (cechSheafComplexFunctorMapIso U F).app M ≪≫
    (cechComplexFunctor U).mapIso (cechChartSectionsNatIso R M)

/-- The affine comparison in degree `n` is given on each chart by the map of its projection
followed by the chart sections isomorphism. -/
@[reassoc]
theorem cechSheafComplexSpecSectionsIso_hom_f_π {ι : Type u}
    (U : ι → X.Opens) (M : X.Modules) (n : ℕ) (a : Fin (n + 1) → ι) :
    let F := pushforward (X ↘ Spec (.of R)) ⋙ moduleSpecΓFunctor (R := .of R)
    let V := ∏ᶜ fun j ↦ U (a j)
    (cechSheafComplexSpecSectionsIso R U M).hom.f n ≫
      Pi.π (fun b : Fin (n + 1) → ι ↦
        ((sectionsBasePresheafFunctor R).obj M).obj (op (∏ᶜ fun j ↦ U (b j)))) a =
      F.map (cechSheafComplexπ U M n a) ≫
        F.map (restrictPushforwardPresheafObjIso M (op V)).hom ≫
          (cechChartSectionsIso R M V).hom := by
  dsimp only
  let F := pushforward (X ↘ Spec (.of R)) ⋙ moduleSpecΓFunctor (R := .of R)
  let P := X.restrictPushforwardPresheaf.flip.obj M
  let d := cechChartSectionsNatIso R M
  simp only [cechSheafComplexSpecSectionsIso, Iso.trans_hom, HomologicalComplex.comp_f, Iso.app_hom,
    Functor.mapHomologicalComplexCompIso_hom_app_f, Iso.refl_hom, NatTrans.id_app,
    Functor.mapIso_hom, Functor.comp_obj,
    cechSheafComplexFunctorMapIso_hom]
  -- The identity from mapping the composite functor is at the iterated section object.
  erw [Category.id_comp]
  -- The projections are on the degreewise products of chart sections.
  erw [Category.assoc, cechComplexFunctor_map_f_π U (P ⋙ F) d.hom n a]
  have hπ := cechSheafComplexFunctorMap_app_f_π U F M n a
  -- The product projection indexed by `(P ⋙ F).obj` agrees with the one indexed by
  -- `F.obj (P.obj _)` after unfolding the composite functor.
  erw [← Category.assoc, hπ]
  exact F.map (cechSheafComplexπ U M n a) ≫=
    cechChartSectionsNatIso_hom_app R M (op (∏ᶜ fun j ↦ U (a j)))

private theorem isQuasicoherent_cechSheafComplexPushforward_X {ι : Type u} [Finite ι]
    (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → QuasiCompact ((s.inf U).ι ≫ (X ↘ Spec (.of R))) ∧
      QuasiSeparated ((s.inf U).ι ≫ (X ↘ Spec (.of R)))) (n : ℕ) :
    ((((pushforward (X ↘ Spec (.of R))).mapHomologicalComplex (.up ℕ)).obj
      ((cechSheafComplexFunctor U).obj M)).X n).IsQuasicoherent := by
  let S := Spec (.of R)
  let f := X ↘ S
  let W (a : Fin (n + 1) → ι) := ∏ᶜ fun j ↦ U (a j)
  let Q (a : Fin (n + 1) → ι) :=
    (pushforward f).obj ((Scheme.Opens.restrictPushforward (W a)).obj M)
  have (a : Fin (n + 1) → ι) : (Q a).IsQuasicoherent := by
    have hqcqs : QuasiCompact ((W a).ι ≫ f) ∧ QuasiSeparated ((W a).ι ≫ f) :=
      CompleteLattice.finite_product_of_forall_finset_inf
        (p := fun V : X.Opens ↦ QuasiCompact (V.ι ≫ f) ∧ QuasiSeparated (V.ι ≫ f)) U hU a
    let : QuasiCompact ((W a).ι ≫ f) := hqcqs.1
    let : QuasiSeparated ((W a).ι ≫ f) := hqcqs.2
    have : ((pushforward ((W a).ι ≫ f)).obj (M.restrict (W a).ι)).IsQuasicoherent := inferInstance
    exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
      ((pushforwardComp (W a).ι f).app _).symm this
  have := Fintype.ofFinite (Fin (n + 1) → ι)
  have hprod : (∏ᶜ Q).IsQuasicoherent :=
    (Scheme.Modules.isQuasicoherent S).prop_product (f := Q) fun a ↦ inferInstance
  let e := (pushforward f).mapIso (cechSheafComplexXIso U M n) ≪≫
    PreservesProduct.iso (pushforward f) (fun a ↦ (W a).restrictPushforward.obj M)
  exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso e.symm hprod

/-- For a quasi-coherent coefficient sheaf, sheafifying the Čech complex of `R`-modules of
sections gives the direct image of the sheaf-valued Čech resolution over `Spec R` for a finite
family whose nonempty finite intersections are quasi-compact and quasi-separated over `Spec R`. -/
def tildeCechComplexIso {ι : Type u} [Finite ι] (U : ι → X.Opens) (M : X.Modules)
    [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → QuasiCompact ((s.inf U).ι ≫ (X ↘ Spec (.of R))) ∧
      QuasiSeparated ((s.inf U).ι ≫ (X ↘ Spec (.of R)))) :
    ((tilde.functor (.of R)).mapHomologicalComplex (.up ℕ)).obj
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)) ≅
      ((pushforward (X ↘ Spec (.of R))).mapHomologicalComplex (.up ℕ)).obj
        ((cechSheafComplexFunctor U).obj M) := by
  let S := Spec (.of R)
  let K := ((pushforward (X ↘ S)).mapHomologicalComplex (.up ℕ)).obj
    ((cechSheafComplexFunctor U).obj M)
  let η := (tilde.adjunction (R := .of R)).counit.mapHomologicalComplex (.up ℕ)
  have (n : ℕ) : (K.X n).IsQuasicoherent := isQuasicoherent_cechSheafComplexPushforward_X R U M hU n
  -- Mapping the counit into complexes evaluates in degree `n` as the counit on `K.X n`.
  have (n : ℕ) : IsIso ((η.app K).f n) :=
    (inferInstance : IsIso (K.X n).fromTildeΓ)
  have : IsIso (η.app K) := HomologicalComplex.Hom.isIso_of_components _
  let e := (Functor.mapHomologicalComplexCompIso
    (Iso.refl (moduleSpecΓFunctor (R := .of R) ⋙ tilde.functor (.of R))) (.up ℕ)).app K
  exact ((tilde.functor (.of R)).mapHomologicalComplex (.up ℕ)).mapIso
    (cechSheafComplexSpecSectionsIso R U M).symm ≪≫ e ≪≫ asIso (η.app K)

/-- In each degree the sheafification comparison applies tilde to the inverse of the
affine sections comparison, then applies the adjunction counit. -/
theorem tildeCechComplexIso_hom_f {ι : Type u} [Finite ι] (U : ι → X.Opens) (M : X.Modules)
    [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → QuasiCompact ((s.inf U).ι ≫ (X ↘ Spec (.of R))) ∧
      QuasiSeparated ((s.inf U).ι ≫ (X ↘ Spec (.of R)))) (n : ℕ) :
    let K := ((pushforward (X ↘ Spec (.of R))).mapHomologicalComplex (.up ℕ)).obj
      ((cechSheafComplexFunctor U).obj M)
    (tildeCechComplexIso R U M hU).hom.f n =
      (tilde.functor (.of R)).map ((cechSheafComplexSpecSectionsIso R U M).inv.f n) ≫
        (K.X n).fromTildeΓ := by
  dsimp only
  simp only [tildeCechComplexIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  -- The intermediate comparison is degreewise identity and the mapped counit evaluates termwise.
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- Projecting the sheafification comparison to a chart agrees with sheafifying the
corresponding sections projection and applying the counit on that chart. -/
@[reassoc]
theorem tildeCechComplexIso_hom_f_π {ι : Type u} [Finite ι] (U : ι → X.Opens) (M : X.Modules)
    [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → QuasiCompact ((s.inf U).ι ≫ (X ↘ Spec (.of R))) ∧
      QuasiSeparated ((s.inf U).ι ≫ (X ↘ Spec (.of R))))
    (n : ℕ) (a : Fin (n + 1) → ι) :
    let f := X ↘ Spec (.of R)
    let V := ∏ᶜ fun j ↦ U (a j)
    let π := cechSheafComplexπ U M n a
    let π' := Pi.π (fun b : Fin (n + 1) → ι ↦
      ((sectionsBasePresheafFunctor R).obj M).obj (op (∏ᶜ fun j ↦ U (b j)))) a
    (tildeCechComplexIso R U M hU).hom.f n ≫
      (pushforward f).map (π ≫ (restrictPushforwardPresheafObjIso M (op V)).hom) =
    (tilde.functor (.of R)).map (π' ≫ (cechChartSectionsIso R M V).inv) ≫
      ((pushforward f).obj ((Scheme.Opens.restrictPushforward V).obj M)).fromTildeΓ := by
  dsimp only
  let f := X ↘ Spec (.of R)
  let V := ∏ᶜ fun j ↦ U (a j)
  let Γ := moduleSpecΓFunctor (R := .of R)
  let T := tilde.functor (.of R)
  let e := cechSheafComplexSpecSectionsIso R U M
  let c := cechChartSectionsIso R M V
  let π := cechSheafComplexπ U M n a
  let π' := Pi.π (fun b : Fin (n + 1) → ι ↦
    ((sectionsBasePresheafFunctor R).obj M).obj (op (∏ᶜ fun j ↦ U (b j)))) a
  let θ := (pushforward f).map (π ≫ (restrictPushforwardPresheafObjIso M (op V)).hom)
  have hproj : e.hom.f n ≫ π' = Γ.map θ ≫ c.hom := by
    simpa only [θ, Functor.comp_map, Functor.map_comp, Category.assoc] using
      cechSheafComplexSpecSectionsIso_hom_f_π R U M n a
  have hinv : e.inv.f n ≫ Γ.map θ = π' ≫ c.inv := by
    apply (cancel_mono c.hom).1
    -- The inverse comparison and inverse chart map cancel on the degreewise products.
    erw [Category.assoc, ← hproj, HomologicalComplex.inv_hom_id_f_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hnat : T.map (Γ.map θ) ≫
      ((pushforward f).obj ((Scheme.Opens.restrictPushforward V).obj M)).fromTildeΓ =
      ((((pushforward f).mapHomologicalComplex (.up ℕ)).obj
        ((cechSheafComplexFunctor U).obj M)).X n).fromTildeΓ ≫ θ :=
    (tilde.adjunction (R := .of R)).counit.naturality θ
  rw [tildeCechComplexIso_hom_f]
  refine (Category.assoc _ _ _).trans <| (_ ≫= hnat.symm).trans ?_
  exact (T.map_comp_assoc _ _ _).symm.trans (congrArg (fun p ↦ T.map p ≫ _) hinv)

end AlgebraicGeometry.Scheme.Modules
