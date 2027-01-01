/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.Quotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct

/-!
# The determinant line on the lattice charts of the loop Grassmannian of `GL_n`

Let `R` be a commutative ring. The chart of pole order `N` of the loop Grassmannian of `GL_n`
(`TauCeti.AffineGrassmannian.latticeChart R n N`) represents the lattices `Λ ⊆ A⸨X⸩ⁿ` with
`X ^ N A⟦X⟧ⁿ ⊆ Λ ⊆ X ^ (-N) A⟦X⟧ⁿ`. The quotients `X ^ (-N) A⟦X⟧ⁿ / Λ` are finite projective over
`A` and glue to a finite locally free sheaf `Q_N` on the chart, the universal quotient
(`TauCeti.AffineGrassmannian.latticeChartQuotient`). Its determinant is the *determinant line*
(`TauCeti.AffineGrassmannian.latticeChartDeterminant`), with the positive convention: at the point
of `Λ` it is the determinant of the quotient `X ^ (-N) A⟦X⟧ⁿ / Λ`, not its dual.

For a morphism `f` over `Spec R` from `Y` to the chart, the sections of `f^* Q_N` over an affine
open `U` of `Y` are `X ^ (-N) Γ(Y, U)⟦X⟧ⁿ / Λ_U`, where `Λ_U` is the lattice of `U`
(`TauCeti.AffineGrassmannian.sectionsPullbackLatticeChartQuotientEquiv`). This description is
compatible with base change along morphisms `Y' ⟶ Y`: the pullback of the class of a Laurent vector
is the class of its coefficientwise image
(`TauCeti.AffineGrassmannian.pullbackSectionsLE_sectionsPullbackLatticeChartQuotientEquiv_symm_mk`).
Likewise, the subquotient of two morphisms to the chart with nested lattices `Λ'_U ≤ Λ_U` has the
sections `Λ_U / Λ'_U` (`TauCeti.AffineGrassmannian.sectionsLatticeChartSubquotientEquiv`).

The determinant line is ample
(`TauCeti.AffineGrassmannian.isAmple_latticeChartDeterminant`), by the ampleness of the Plücker line
bundles of the Grassmannians of the coefficient window. Raising the pole order from `N` to `N + 1`
enlarges the quotient by the free module `X ^ (-N - 1) A⟦X⟧ⁿ / X ^ (-N) A⟦X⟧ⁿ`. For the closed
transition `T` of the charts and a morphism `f` over `Spec R` from `Y` to the chart of pole order
`N`, this gives a short exact sequence `0 ⟶ f^* Q_N ⟶ (f ≫ T)^* Q_{N+1} ⟶ 𝒪_Y^n ⟶ 0`, whose maps
are the inclusion and the lowest coefficient on sections over affine opens
(`TauCeti.AffineGrassmannian.exists_shortExact_latticeChartQuotient`). As the determinant of a free
sheaf is trivial, the determinant lines are compatible with the transitions, so that their classes
form a compatible system of ample classes on the diagram of charts
(`TauCeti.AffineGrassmannian.pullback_latticeChartDiagram_map_mk_latticeChartDeterminant`).

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, for
  the lattice charts and the determinant line bundle.
* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, for line bundles on
  affine Grassmannians.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian
open TauCeti.AlgebraicGeometry TauCeti.HahnModule
open TauCeti.LaurentSeries (map_mem_piLattice piLattice piLattice_antitone
  piLatticeQuotientTensorEquiv rTensor_piLatticeQuotientTensorEquiv_symm_mk)
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

variable (R : Type u) [CommRing R] (n N : ℕ)

/-- The **universal quotient on the chart of pole order `N`**: the finite locally free sheaf whose
restriction to the point of a lattice `Λ` is `X ^ (-N) A⟦X⟧ⁿ / Λ`. -/
def latticeChartQuotient : FiniteLocallyFreeSheaf (latticeChart R n N) :=
  stableClassifiedQuotient _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N))

/-- The universal quotient on the chart is the quotient classified by the identity of the chart. -/
theorem latticeChartQuotient_def :
    latticeChartQuotient R n N =
      stableClassifiedQuotient _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N)) :=
  (rfl)

/-- The projection onto the universal quotient from the pullback of the sheaf of the coefficient
window `X ^ (-N) R⟦X⟧ⁿ / X ^ N R⟦X⟧ⁿ`. -/
def latticeChartQuotientπ :
    (Scheme.Modules.pullback (latticeChartToSpec R n N)).obj
        (tilde (ModuleCat.of R (latticeQuotient R (Fin n → R) (-(N : ℤ)) N))) ⟶
      (latticeChartQuotient R n N).obj :=
  stableClassifiedQuotientπ _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N))

/-- The projection onto the universal quotient on the chart is the projection onto the quotient
classified by the identity of the chart. -/
theorem latticeChartQuotientπ_comp_eqToHom :
    latticeChartQuotientπ R n N ≫ eqToHom (congrArg _ (latticeChartQuotient_def R n N)) =
      stableClassifiedQuotientπ _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N)) :=
  Category.comp_id _

instance : Epi (latticeChartQuotientπ R n N) :=
  inferInstanceAs (Epi (stableClassifiedQuotientπ _ _ (𝟙 _)
    (Category.id_comp (latticeChartToSpec R n N))))

/-- **The rank of the universal quotient** at a point of the chart is the rank of the Grassmannian
whose summand contains the point. -/
@[simp]
theorem rank_latticeChartQuotient (x : latticeChart R n N) :
    (latticeChartQuotient R n N).rank x =
      sigmaIndex (fun r : Fin (2 * N * n + 1) ↦ (schemeStableLocus (r : ℕ)
        (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)).subscheme) x :=
  rank_stableClassifiedQuotient _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N)) x

section Pullback

variable {R n N} {Y : Scheme.{u}} {π : Y ⟶ Spec (.of R)} (f : Y ⟶ latticeChart R n N)
  (hf : f ≫ latticeChartToSpec R n N = π)

/-- The pullback of the universal quotient along a morphism `f` over `Spec R` is the quotient
classified by `f`. -/
def pullbackLatticeChartQuotientIso :
    (FiniteLocallyFreeSheaf.pullback f).obj (latticeChartQuotient R n N) ≅
      stableClassifiedQuotient _ _ f hf :=
  pullbackStableClassifiedQuotientIso _ _ _ _ f hf (Category.comp_id f)

/-- The identification of the pullback of the universal quotient with the quotient classified by `f`
is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem map_latticeChartQuotientπ_pullbackLatticeChartQuotientIso_hom :
    (Scheme.Modules.pullback f).map (latticeChartQuotientπ R n N) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).symm ≫
          (pullbackLatticeChartQuotientIso f hf).hom.hom =
      (Scheme.Modules.pullbackCompIsoOfEq hf).hom.app _ ≫ stableClassifiedQuotientπ _ _ f hf :=
  map_stableClassifiedQuotientπ_pullbackStableClassifiedQuotientIso_hom _ _ _ _ f hf
    (Category.comp_id f)

/-- The identifications of the pullbacks of the universal quotient along `f` and along `f' = g ≫ f`
correspond under base change along `g`. -/
@[reassoc]
theorem map_pullbackLatticeChartQuotientIso_hom_comp {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) {f' : Y' ⟶ latticeChart R n N} (hf' : f' ≫ latticeChartToSpec R n N = π')
    (h : g ≫ f = f') :
    (FiniteLocallyFreeSheaf.pullback g).map (pullbackLatticeChartQuotientIso f hf).hom ≫
        (pullbackStableClassifiedQuotientIso _ _ f hf g hf' h).hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq h).hom.app (latticeChartQuotient R n N) ≫
        (pullbackLatticeChartQuotientIso f' hf').hom :=
  map_pullbackStableClassifiedQuotientIso_hom_comp _ _ (𝟙 _) (Category.id_comp _) f hf
    (Category.comp_id f) g hf' h h

/-- **The universal quotient in terms of lattices.** Let `f` be a morphism over `Spec R` from `Y` to
the chart of pole order `N`, let `U` be an affine open of `Y` with coordinate ring `A`, and let
`Λ ⊆ A⸨X⸩ⁿ` be the lattice of the point `Spec A ≅ U ⟶ latticeChart R n N`. The sections over `U` of
the pullback of the universal quotient along `f` are `X ^ (-N) A⟦X⟧ⁿ / Λ`. -/
def sectionsPullbackLatticeChartQuotientEquiv {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := π.sectionsAlgebra U
    let Λ := (latticeChartEquiv R n N Γ(Y, U)).symm ⟨hU.fromSpec ≫ f,
      by rw [Category.assoc, hf, π.fromSpec_toSpec hU]⟩
    Γ(((FiniteLocallyFreeSheaf.pullback f).obj (latticeChartQuotient R n N)).obj, U) ≃ₗ[Γ(Y, U)]
      piLattice Γ(Y, U) (Fin n) (-(N : ℤ)) ⧸
        Λ.val.toSubmodule.comap (piLattice Γ(Y, U) (Fin n) (-(N : ℤ))).subtype :=
  letI := π.sectionsAlgebra U
  let Λ := (latticeChartEquiv R n N Γ(Y, U)).symm ⟨hU.fromSpec ≫ f,
    by rw [Category.assoc, hf, π.fromSpec_toSpec hU]⟩
  Scheme.Modules.sectionsLinearEquiv
      ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)) U ≪≫ₗ
    sectionsStableClassifiedQuotientEquiv _ _ f hf hU ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (stableCoproductKernel_eq_latticeChartEquiv_symm _ _ _) ≪≫ₗ
    ProjectiveLattice.quotientBoundedTensorEquiv R Γ(Y, U) Λ

/-- The section of the pullback of the universal quotient corresponding to the class of
`v ∈ X ^ (-N) A⟦X⟧ⁿ` is the image of the class of `v` in the scalar-extended coefficient window. -/
theorem sectionsPullbackLatticeChartQuotientEquiv_symm_mk {U : Y.Opens} (hU : IsAffineOpen U)
    (v : piLattice Γ(Y, U) (Fin n) (-(N : ℤ))) :
    letI := π.sectionsAlgebra U
    (sectionsPullbackLatticeChartQuotientEquiv f hf hU).symm (Submodule.Quotient.mk v) =
      (pullbackLatticeChartQuotientIso f hf).inv.hom.app U
        ((stableClassifiedQuotientπ _ _ f hf).app U (π.pullbackTildeSectionsEquiv (.of R _) hU
          ((piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
            (Submodule.Quotient.mk v)))) := by
  let := π.sectionsAlgebra U
  let Λ := (latticeChartEquiv R n N Γ(Y, U)).symm ⟨hU.fromSpec ≫ f,
    by rw [Category.assoc, hf, π.fromSpec_toSpec hU]⟩
  let x := (piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
    (Submodule.Quotient.mk v)
  let s := (stableClassifiedQuotientπ _ _ f hf).app U (π.pullbackTildeSectionsEquiv (.of R _) hU x)
  -- the four factors of `sectionsPullbackLatticeChartQuotientEquiv`
  let i := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)
  let e₁ := Scheme.Modules.sectionsLinearEquiv i U
  let e₂ := sectionsStableClassifiedQuotientEquiv _ _ f hf hU
  let e₃ := Submodule.quotEquivOfEq _ _ (stableCoproductKernel_eq_latticeChartEquiv_symm _
    (hU.fromSpec ≫ f) (by rw [Category.assoc, hf, π.fromSpec_toSpec hU]))
  let e₄ := ProjectiveLattice.quotientBoundedTensorEquiv R Γ(Y, U) Λ
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ?_)
  calc
    -- By definition the equivalence is the composite of `e₁`, `e₂`, `e₃` and `e₄`, and `i.inv` is
    -- the morphism underlying the inverse of `pullbackLatticeChartQuotientIso f hf`. This is `rfl`
    -- since rewriting with the definition times out.
    _ = e₄ (e₃ (e₂ (e₁ (i.inv.app U s)))) := rfl
    _ = e₄ (e₃ (e₂ s)) := by
      rw [← Scheme.Modules.sectionsLinearEquiv_symm_apply, e₁.apply_symm_apply]
    _ = e₄ (e₃ (Submodule.Quotient.mk x)) :=
      congrArg (fun y ↦ e₄ (e₃ y)) (sectionsStableClassifiedQuotientEquiv_π_app _ _ f hf hU x)
    _ = e₄ (Submodule.Quotient.mk x) := congrArg e₄ (Submodule.quotEquivOfEq_mk _ _ _ x)
    _ = Submodule.Quotient.mk v := ProjectiveLattice.quotientBoundedTensorEquiv_mk_symm_mk _ Λ v

/-- A morphism `c` out of the quotient classified by `f`, evaluated on the class of
`v ∈ X ^ (-N) A⟦X⟧ⁿ` through the identification with the pullback of the universal quotient: it is
the value of the composite `p` of `c` with the projection at the class of `v` in the scalar-extended
coefficient window. -/
theorem comp_app_sectionsPullbackLatticeChartQuotientEquiv_symm_mk {P : Y.Modules}
    {c : (stableClassifiedQuotient _ _ f hf).obj ⟶ P}
    {p : (Scheme.Modules.pullback π).obj
      (tilde (ModuleCat.of R (latticeQuotient R (Fin n → R) (-(N : ℤ)) N))) ⟶ P}
    (hc : stableClassifiedQuotientπ _ _ f hf ≫ c = p) {U : Y.Opens} (hU : IsAffineOpen U)
    (v : piLattice Γ(Y, U) (Fin n) (-(N : ℤ))) :
    letI := π.sectionsAlgebra U
    ((pullbackLatticeChartQuotientIso f hf).hom.hom ≫ c).app U
        ((sectionsPullbackLatticeChartQuotientEquiv f hf hU).symm (Submodule.Quotient.mk v)) =
      p.app U (π.pullbackTildeSectionsEquiv (.of R _) hU
        ((piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
          (Submodule.Quotient.mk v))) := by
  let := π.sectionsAlgebra U
  rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk, ← Scheme.Modules.Hom.comp_app_apply,
    ← hc, ← Scheme.Modules.Hom.comp_app_apply, ← ObjectProperty.FullSubcategory.comp_hom_assoc,
    Iso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]

/-- **Base change of the lattice description.** Let `g : Y' ⟶ Y` be a morphism, let `f' = g ≫ f`,
and let `V ≤ g⁻¹ U` be affine opens. Under `g^* f^* Q_N ≅ f'^* Q_N`, the pullback of the section
over `U` given by the class of `v ∈ X ^ (-N) Γ(Y, U)⟦X⟧ⁿ` is the section over `V` given by the class
of the coefficientwise image of `v`. -/
theorem pullbackSectionsLE_sectionsPullbackLatticeChartQuotientEquiv_symm_mk
    {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)} (g : Y' ⟶ Y) {f' : Y' ⟶ latticeChart R n N}
    (hf' : f' ≫ latticeChartToSpec R n N = π') (h : g ≫ f = f') {U : Y.Opens}
    (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (v : piLattice Γ(Y, U) (Fin n) (-(N : ℤ))) :
    ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq h).hom.app (latticeChartQuotient R n N)).hom.app V
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g _).symm).app V
          (g.pullbackSectionsLE _ U V hVU
            ((sectionsPullbackLatticeChartQuotientEquiv f hf hU).symm (Submodule.Quotient.mk v)))) =
      (sectionsPullbackLatticeChartQuotientEquiv f' hf' hV).symm (Submodule.Quotient.mk
        ⟨fun i ↦ HahnSeries.mapRingHom (g.appLE U V hVU).hom (v.val i),
          map_mem_piLattice v.property⟩) := by
  have hπ : g ≫ π = π' := by rw [← hf, ← hf', ← h, Category.assoc]
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  -- the isomorphisms of underlying modules; by definition their components are the underlying
  -- morphisms of those of `pullbackLatticeChartQuotientIso`
  let i := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)
  let i' := (Scheme.Modules.isFiniteLocallyFree Y').ι.mapIso
    (pullbackLatticeChartQuotientIso f' hf')
  let x := (piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
    (Submodule.Quotient.mk v)
  let s := (stableClassifiedQuotientπ _ _ f hf).app U (π.pullbackTildeSectionsEquiv (.of R _) hU x)
  let s' := (pullbackLatticeChartQuotientIso f hf).inv.hom.app U s
  let z := (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g _).symm).app V
    (g.pullbackSectionsLE _ U V hVU s')
  have key := congrArg (fun φ ↦ φ.hom.app V z)
    (map_pullbackLatticeChartQuotientIso_hom_comp f hf g hf' h)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app_apply,
    FiniteLocallyFreeSheaf.pullback_map_hom] at key
  have hz : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g _)).app V z =
      g.pullbackSectionsLE _ U V hVU s' := by
    simp [z, ← Scheme.Modules.Hom.comp_app_apply]
  have hs : (pullbackLatticeChartQuotientIso f hf).hom.hom.app U s' = s :=
    i.modules_inv_hom_id_app_apply U s
  have hx : (Scheme.Hom.appLEₐ g hπ hVU).toLinearMap.rTensor _ x =
      (piLatticeQuotientTensorEquiv R Γ(Y', V) (Fin n) (-(N : ℤ)) N).symm (Submodule.Quotient.mk
        ⟨fun i ↦ HahnSeries.mapRingHom (g.appLE U V hVU).hom (v.val i),
          map_mem_piLattice v.property⟩) := by
    simp only [x, rTensor_piLatticeQuotientTensorEquiv_symm_mk, ← AlgHom.toRingHom_eq_coe,
      Scheme.Hom.appLEₐ_toRingHom]
  rw [hz, Scheme.Hom.pullbackSectionsLE_naturality, hs,
    pullbackStableClassifiedQuotientIso_hom_app_pullbackSectionsLE _ _ f hf g hπ hf' h hU hV hVU x,
    hx] at key
  rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk,
    sectionsPullbackLatticeChartQuotientEquiv_symm_mk]
  refine (Scheme.Modules.sectionsLinearEquiv i' V).injective ?_
  rw [Scheme.Modules.sectionsLinearEquiv_apply, Scheme.Modules.sectionsLinearEquiv_apply]
  exact key.symm.trans (i'.modules_inv_hom_id_app_apply V _).symm

end Pullback

section Subquotient

open ProjectiveLattice

variable {R n N} {Y : Scheme.{u}} {π : Y ⟶ Spec (.of R)} (f : Y ⟶ latticeChart R n N)
  (hf : f ≫ latticeChartToSpec R n N = π) (f' : Y ⟶ latticeChart R n N)
  (hf' : f' ≫ latticeChartToSpec R n N = π)
  (h : ∀ U, (stableClassifiedKernelData _ _ f' hf').submodule U ≤
    (stableClassifiedKernelData _ _ f hf).submodule U)
  {U : Y.Opens} (hU : IsAffineOpen U)
  (Λ Λ' : {Λ : ProjectiveLattice Γ(Y, U)⟦X⟧ Γ(Y, U)⸨X⸩ (Fin n → Γ(Y, U)⸨X⸩) // Λ.IsBounded N})
  (hΛ : letI := π.sectionsAlgebra U
    (latticeChartEquiv R n N Γ(Y, U) Λ).val = hU.fromSpec ≫ f)
  (hΛ' : letI := π.sectionsAlgebra U
    (latticeChartEquiv R n N Γ(Y, U) Λ').val = hU.fromSpec ≫ f')

include hΛ in
private theorem stableCoproductKernel_fromSpec_comp :
    letI := π.sectionsAlgebra U
    stableCoproductKernel _ _ (hU.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec hU]) =
      (boundedTensorEquiv R Γ(Y, U) (Fin n) N Λ).val := by
  simp only [← hΛ, stableCoproductKernel_latticeChartEquiv]

/-- **The subquotient in terms of lattices.** Let `f` and `f'` be morphisms over `Spec R` from `Y`
to the chart with nested classified kernels, and let `Λ` and `Λ'` be the lattices of their
restrictions to an affine open `U`. The sections over `U` of the subquotient of the classified
kernels are `Λ ⧸ Λ'`. -/
def sectionsLatticeChartSubquotientEquiv :
    Γ((stableClassifiedSubquotient _ _ f hf f' hf' h).obj, U) ≃ₗ[Γ(Y, U)]
      RelQuotient Λ.val Λ'.val :=
  letI := π.sectionsAlgebra U
  sectionsStableClassifiedSubquotientEquiv _ _ f hf f' hf' h hU ≪≫ₗ
    Submodule.subquotientEquivOfEq _ _ _ _ (stableCoproductKernel_fromSpec_comp f' hf' hU Λ' hΛ')
      (stableCoproductKernel_fromSpec_comp f hf hU Λ hΛ) ≪≫ₗ
    subquotientBoundedTensorEquiv R Γ(Y, U) Λ Λ'

/-- The section of the subquotient given by the class of `v ∈ Λ` has the same image in the larger
quotient as the class of `v` in the scalar-extended coefficient window. -/
@[simp]
theorem stableClassifiedSubquotientι_app_sectionsLatticeChartSubquotientEquiv_symm_mk
    (v : Λ.val.toSubmodule) :
    letI := π.sectionsAlgebra U
    (stableClassifiedSubquotientι _ _ f hf f' hf' h).app U
        ((sectionsLatticeChartSubquotientEquiv f hf f' hf' h hU Λ Λ' hΛ hΛ').symm
          (Submodule.Quotient.mk v)) =
      (stableClassifiedQuotientπ _ _ f' hf').app U (π.pullbackTildeSectionsEquiv (.of R _) hU
        ((piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
          (Submodule.Quotient.mk ⟨v, (isBounded_iff.mp Λ.property).2 v.property⟩))) := by
  let := π.sectionsAlgebra U
  let x := (piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
    (Submodule.Quotient.mk ⟨v, (isBounded_iff.mp Λ.property).2 v.property⟩)
  have hK := stableCoproductKernel_fromSpec_comp f hf hU Λ hΛ
  have hK' := stableCoproductKernel_fromSpec_comp f' hf' hU Λ' hΛ'
  have hx' : x ∈ (boundedTensorEquiv R Γ(Y, U) (Fin n) N Λ).val :=
    (symm_mk_mem_boundedTensorEquiv_apply_iff Γ(Y, U) Λ _).2 v.property
  have hx := hK.ge hx'
  refine (congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)).trans
    (stableClassifiedSubquotientι_app_sectionsStableClassifiedSubquotientEquiv_symm_mk
      _ _ f hf f' hf' h hU ⟨x, hx⟩)
  -- the three factors of `sectionsLatticeChartSubquotientEquiv`
  let e₁ := sectionsStableClassifiedSubquotientEquiv _ _ f hf f' hf' h hU
  let e₂ := Submodule.subquotientEquivOfEq _ _ _ _ hK' hK
  let e₃ := subquotientBoundedTensorEquiv R Γ(Y, U) Λ Λ'
  calc
    _ = e₃ (Submodule.Quotient.mk ⟨x, hx'⟩) :=
      (subquotientBoundedTensorEquiv_mk_symm_mk Γ(Y, U) Λ Λ' v).symm
    _ = e₃ (e₂ (Submodule.Quotient.mk ⟨x, hx⟩)) :=
      congrArg e₃ (Submodule.subquotientEquivOfEq_mk _ _ _ _ hK' hK ⟨x, hx⟩).symm
    _ = e₃ (e₂ (e₁ (e₁.symm (Submodule.Quotient.mk ⟨x, hx⟩)))) :=
      congrArg (fun y ↦ e₃ (e₂ y)) (e₁.apply_symm_apply _).symm
    -- By definition the equivalence is the composite of `e₁`, `e₂` and `e₃`. This is `rfl` since
    -- rewriting with the definition times out.
    _ = _ := rfl

/-- **Restriction of the subquotient in terms of lattices.** For affine opens `V ≤ U`, the
restriction to `V` of the section over `U` given by the class of `v ∈ Λ` is the section given by the
class of the coefficientwise restriction of `v`, which lies in the lattice `Λ₁` of `V`. -/
theorem map_sectionsLatticeChartSubquotientEquiv_symm_mk {V : Y.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ U)
    (Λ₁ Λ₁' : {Λ : ProjectiveLattice Γ(Y, V)⟦X⟧ Γ(Y, V)⸨X⸩ (Fin n → Γ(Y, V)⸨X⸩) // Λ.IsBounded N})
    (hΛ₁ : letI := π.sectionsAlgebra V
      (latticeChartEquiv R n N Γ(Y, V) Λ₁).val = hV.fromSpec ≫ f)
    (hΛ₁' : letI := π.sectionsAlgebra V
      (latticeChartEquiv R n N Γ(Y, V) Λ₁').val = hV.fromSpec ≫ f')
    (v : Λ.val.toSubmodule)
    (hv : (fun i ↦ HahnSeries.mapRingHom (Y.presheaf.map (homOfLE hVU).op).hom (v.val i)) ∈
      Λ₁.val.toSubmodule) :
    (stableClassifiedSubquotient _ _ f hf f' hf' h).obj.presheaf.map (homOfLE hVU).op
        ((sectionsLatticeChartSubquotientEquiv f hf f' hf' h hU Λ Λ' hΛ hΛ').symm
          (Submodule.Quotient.mk v)) =
      (sectionsLatticeChartSubquotientEquiv f hf f' hf' h hV Λ₁ Λ₁' hΛ₁ hΛ₁').symm
        (Submodule.Quotient.mk ⟨_, hv⟩) := by
  let := π.sectionsAlgebra U
  let := π.sectionsAlgebra V
  have := (shortExact_stableClassifiedSubquotient _ _ f hf f' hf' h).mono_f
  refine Scheme.Modules.Hom.app_injective_of_mono
    (stableClassifiedSubquotientι _ _ f hf f' hf' h) V ?_
  rw [Scheme.Modules.Hom.naturality_apply,
    stableClassifiedSubquotientι_app_sectionsLatticeChartSubquotientEquiv_symm_mk,
    stableClassifiedSubquotientι_app_sectionsLatticeChartSubquotientEquiv_symm_mk,
    ← Scheme.Modules.Hom.naturality_apply, ← π.pullbackTildeSectionsEquiv_rTensor _ hU hV hVU,
    rTensor_piLatticeQuotientTensorEquiv_symm_mk]
  simp only [← AlgHom.toRingHom_eq_coe, Scheme.Hom.resₐ_toRingHom]

end Subquotient

/-- The **determinant line on the chart of pole order `N`**, the determinant of the universal
quotient. At the point of a lattice `Λ` over `A` it is `det (X ^ (-N) A⟦X⟧ⁿ / Λ)`. -/
abbrev latticeChartDeterminant : InvertibleSheaf (latticeChart R n N) :=
  (latticeChartQuotient R n N).det

/-- **The determinant line is ample** on the chart of every pole order, over an arbitrary
commutative ring. -/
theorem isAmple_latticeChartDeterminant :
    (LineBundleClass.mk (latticeChartDeterminant R n N)).IsAmple :=
  isAmple_det_stableClassifiedQuotient _ _ _ _

/-- The determinant line on the chart of pole order `0`, whose universal quotient is zero, is
trivial. -/
@[simp]
theorem mk_latticeChartDeterminant_zero :
    LineBundleClass.mk (latticeChartDeterminant R n 0) = 1 :=
  LineBundleClass.mk_det_eq_one_of_isZero <|
    (latticeChartQuotient R n 0).isZero_obj_iff_forall_rank_eq_zero.2 fun x ↦ by
      rw [rank_latticeChartQuotient]
      omega

/-- **The universal quotients of consecutive charts.** Let `T` be the transition from the chart of
pole order `N` to the chart of pole order `N + 1`, and let `f` be a morphism over `Spec R` from
`π : Y ⟶ Spec R` to the chart of pole order `N`. The pullbacks of the universal quotients of the two
charts fit in a short exact sequence `0 ⟶ f^* Q_N ⟶ (f ≫ T)^* Q_{N+1} ⟶ π^* (R^n)~ ⟶ 0`, and
`π^* (R^n)~` is free of rank `n`. Over an affine open with coordinate ring `A` and lattice `Λ` it is
the sequence
`0 ⟶ X ^ (-N) A⟦X⟧ⁿ / Λ ⟶ X ^ (-N - 1) A⟦X⟧ⁿ / Λ ⟶ X ^ (-N - 1) A⟦X⟧ⁿ / X ^ (-N) A⟦X⟧ⁿ ⟶ 0`:
the first map is induced by the inclusion, and the second one takes the coefficient of
`X ^ (-N - 1)`. -/
theorem exists_shortExact_latticeChartQuotient {R : Type u} [CommRing R] {n N : ℕ} {Y : Scheme.{u}}
    {π : Y ⟶ Spec (.of R)} (f : Y ⟶ latticeChart R n N) (hf : f ≫ latticeChartToSpec R n N = π) :
    have hf' : (f ≫ latticeChartTransition R n N) ≫ latticeChartToSpec R n (N + 1) = π := by
      rw [Category.assoc, latticeChartTransition_toSpec, hf]
    ∃ (a : ((FiniteLocallyFreeSheaf.pullback f).obj (latticeChartQuotient R n N)).obj ⟶
        ((FiniteLocallyFreeSheaf.pullback (f ≫ latticeChartTransition R n N)).obj
          (latticeChartQuotient R n (N + 1))).obj)
      (b : ((FiniteLocallyFreeSheaf.pullback (f ≫ latticeChartTransition R n N)).obj
          (latticeChartQuotient R n (N + 1))).obj ⟶
        (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R (Fin n → R))))
      (h : a ≫ b = 0), (ShortComplex.mk a b h).ShortExact ∧
        ∀ (U : Y.Opens) (hU : IsAffineOpen U),
          letI := π.sectionsAlgebra U
          (∀ v : piLattice Γ(Y, U) (Fin n) (-(N : ℤ)),
            a.app U ((sectionsPullbackLatticeChartQuotientEquiv f hf hU).symm
                (Submodule.Quotient.mk v)) =
              (sectionsPullbackLatticeChartQuotientEquiv _ hf' hU).symm
                (Submodule.Quotient.mk ⟨v, piLattice_antitone (by omega) v.property⟩)) ∧
          ∀ v : piLattice Γ(Y, U) (Fin n) (-((N + 1 : ℕ) : ℤ)),
            b.app U ((sectionsPullbackLatticeChartQuotientEquiv _ hf' hU).symm
                (Submodule.Quotient.mk v)) =
              π.pullbackTildeSectionsEquiv (.of R (Fin n → R)) hU
                ((TensorProduct.piScalarRight R Γ(Y, U) Γ(Y, U) (Fin n)).symm
                  fun i ↦ (v.val i).coeff (-((N + 1 : ℕ) : ℤ))) := by
  intro hf'
  -- the coefficientwise lift of windows and the lowest coefficient; the bounds `↑(N + 1)` of the
  -- chart and `↑N + 1` of the window maps agree by definition
  let φ : latticeQuotient R (Fin n → R) (-(N : ℤ)) N →ₗ[R]
      latticeQuotient R (Fin n → R) (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) :=
    windowTransitionInclusion R n N ∘ₗ windowTransitionSection R n N
  let q : latticeQuotient R (Fin n → R) (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) →ₗ[R] (Fin n → R) :=
    windowTransitionLowestCoeff R n N
  have hK (U : Y.Opens) (hU : IsAffineOpen U) :=
    letI := π.sectionsAlgebra U
    stableCoproductKernel_comp_latticeChartTransition (hU.fromSpec ≫ f)
      (by rw [Category.assoc, hf, π.fromSpec_toSpec hU])
  simp only [Category.assoc] at hK
  obtain ⟨a, b, hz, hex, ha, hb⟩ := exists_shortExact_stableClassifiedQuotient _ _ _ _ f hf
    (f ≫ latticeChartTransition R n N) hf' φ q (windowTransitionLowestCoeff_surjective R n N)
    (fun U hU ↦ letI := π.sectionsAlgebra U
      (comap_map_comap_baseChange_windowTransitionInclusion_comp_section R n N Γ(Y, U) _).symm.trans
        (congrArg (Submodule.comap (φ.baseChange Γ(Y, U))) (hK U hU).symm))
    (fun U hU ↦ letI := π.sectionsAlgebra U
      (ker_baseChange_windowTransitionLowestCoeff R n N Γ(Y, U) _).trans
        (congrArg (· ⊔ LinearMap.range (φ.baseChange Γ(Y, U))) (hK U hU).symm))
  -- the isomorphisms of underlying modules; by definition their components are the underlying
  -- morphisms of those of `pullbackLatticeChartQuotientIso`
  let e₁ := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)
  let e₂ := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
    (pullbackLatticeChartQuotientIso (f ≫ latticeChartTransition R n N) hf')
  have hz' : (e₁.hom ≫ a ≫ e₂.inv) ≫ e₂.hom ≫ b = 0 := by
    rw [Category.assoc, Category.assoc, e₂.inv_hom_id_assoc, hz, comp_zero]
  refine ⟨e₁.hom ≫ a ≫ e₂.inv, e₂.hom ≫ b, hz',
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := .mk a b hz)
      (S₂ := .mk (e₁.hom ≫ a ≫ e₂.inv) (e₂.hom ≫ b) hz') e₁.symm e₂.symm (Iso.refl _)
      (e₁.inv_hom_id_assoc _) ((e₂.inv_hom_id_assoc _).trans (Category.comp_id _).symm)) hex,
    fun U hU ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · let := π.sectionsAlgebra U
    refine (comp_app_sectionsPullbackLatticeChartQuotientEquiv_symm_mk f hf
      ((Category.assoc _ _ _).symm.trans (ha =≫ e₂.inv)) hU v).trans ?_
    rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk, Scheme.Modules.Hom.comp_app_apply,
      Scheme.Modules.Hom.comp_app_apply, π.pullbackTildeSectionsEquiv_naturality]
    refine congrArg (e₂.inv.app U)
      ((sectionsStableClassifiedQuotientEquiv _ _ _ hf' hU).injective ?_)
    rw [sectionsStableClassifiedQuotientEquiv_π_app, sectionsStableClassifiedQuotientEquiv_π_app,
      eq_comm, Submodule.Quotient.eq, hK U hU]
    exact mk_sub_baseChange_windowTransitionInclusion_comp_section_mk_mem_map_comap R n N _ v
  · let := π.sectionsAlgebra U
    refine (comp_app_sectionsPullbackLatticeChartQuotientEquiv_symm_mk _ hf' hb hU v).trans ?_
    rw [π.pullbackTildeSectionsEquiv_naturality]
    exact congrArg _ (baseChange_windowTransitionLowestCoeff_symm_mk R n N v)

/-- **The determinant line is compatible with raising the pole order.** The determinant line on the
chart of pole order `N + 1` restricts to the determinant line on the chart of pole order `N`. -/
-- high priority, so that `simp` applies it before `LineBundleClass.pullback_mk`
@[simp high]
theorem pullback_latticeChartTransition_mk_latticeChartDeterminant :
    LineBundleClass.pullback (latticeChartTransition R n N)
        (.mk (latticeChartDeterminant R n (N + 1))) = .mk (latticeChartDeterminant R n N) := by
  let π := latticeChartToSpec R n N
  obtain ⟨a, b, h, hex, -⟩ := exists_shortExact_latticeChartQuotient (𝟙 _) (Category.id_comp π)
  -- the third term is the free sheaf of rank `n`, whose determinant is trivial
  let e : (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R (Fin n → R))) ≅
      (FiniteLocallyFreeSheaf.free (latticeChart R n N) (ULift.{u} (Fin n))).obj :=
    (Scheme.Modules.pullback π).mapIso (FiniteLocallyFreeSheaf.tildePiIsoFree (.of R) n) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackFreeIso π (ULift.{u} (Fin n)))
  have hz : a ≫ b ≫ e.hom = 0 := by rw [reassoc_of% h, zero_comp]
  have key := LineBundleClass.mk_det_of_shortExact (f := a) (g := b ≫ e.hom) (hz := hz) <|
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := .mk a b h)
      (S₂ := .mk a (b ≫ e.hom) hz) (Iso.refl _) (Iso.refl _) e) hex
  rwa [LineBundleClass.mk_det_free, mul_one, ← LineBundleClass.pullback_mk_det _ (Iso.refl _),
    ← LineBundleClass.pullback_mk_det _ (Iso.refl _), Category.id_comp,
    LineBundleClass.pullback_id] at key

/-- **The determinant lines on the diagram of charts.** For `N ≤ M`, the determinant line on the
chart of pole order `M` restricts to the determinant line on the chart of pole order `N`. -/
-- high priority, so that `simp` applies it before `LineBundleClass.pullback_mk`
@[simp high]
theorem pullback_latticeChartDiagram_map_mk_latticeChartDeterminant {N M : ℕ} (h : N ≤ M) :
    LineBundleClass.pullback ((latticeChartDiagram R n).map (homOfLE h)).left
        (.mk (latticeChartDeterminant R n M)) = .mk (latticeChartDeterminant R n N) := by
  induction M, h using Nat.le_induction with
  | base =>
    exact (congrArg (fun φ ↦ LineBundleClass.pullback φ.left _)
      ((latticeChartDiagram R n).map_id N)).trans (LineBundleClass.pullback_id _)
  | succ M h ih =>
    rw [← homOfLE_comp h M.le_succ, Functor.map_comp, Over.comp_left,
      ← LineBundleClass.pullback_comp, latticeChartDiagram_map_homOfLE_succ_left,
      pullback_latticeChartTransition_mk_latticeChartDeterminant, ih]

end TauCeti.AffineGrassmannian
