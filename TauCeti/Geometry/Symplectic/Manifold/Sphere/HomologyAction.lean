/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.Geometry.Diffeomorphism.HomologyAction
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
public import TauCeti.Geometry.Symplectic.Manifold.Prod.Stabilizer
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.SplitFormClass

/-!
# Equal-area symplectomorphisms of `S² × S²` act on homology by the identity or the swap

Let `S² = OnePoint ℂ` be the Riemann sphere and `σ` a two-form on `S²` of nonzero total area, such
as `a • ω_FS` for `a ≠ 0`. On `S² × S²` consider the equal-area split form
`σ ⊕ σ = pr₁^*σ + pr₂^*σ` (`TauCeti.SmoothTwoForm.prod`). This file shows that every
diffeomorphism preserving `σ ⊕ σ` acts on `H₂(S² × S²; ℝ)` either as the identity or as the factor
swap `(x, y) ↦ (y, x)`, and the same on `H²(S² × S²; ℝ)` and on de Rham cohomology. Consequently
the symplectomorphisms acting trivially on `H₂(S² × S²; ℝ)` form a subgroup of index two of the
symplectomorphism group, whose other coset is that of the swap
(`TauCeti.SmoothTwoForm.relIndex_homologicallyTrivialStabilizer_prod_self_onePoint`).

The proof is cohomological and works for every continuous self-map `g` of `S² × S²` whose pullback
fixes the real class `[σ ⊕ σ] = pr₁^*[σ] + pr₂^*[σ]` (`TauCeti.deRhamHom`), not only for
symplectomorphisms. Since `∫ σ ≠ 0`, the class `[σ]` is a nonzero multiple of the generator of
`H²(S²; ℝ) = ℝ`, so under the stereographic homeomorphism of `S²` with the unit sphere of `ℝ³`
(`TauCeti.onePointHomeomorphTopCatSphere`) the class `[σ ⊕ σ]` is a nonzero multiple of the sum
`a₀ + a₁` of the two factor classes of `H²(S² × S²; ℝ)`. Cup squares are natural, and in the
hyperbolic plane spanned by `a₀` and `a₁` the classes of square zero are the multiples of `a₀` and
of `a₁`; so a self-map fixing `a₀ + a₁` permutes `a₀` and `a₁`
(`TauCeti.singularCohomologyMap_smul_add_sphereSelfProdBasis_eq_iff`). Over the field `ℝ`
cohomology is the dual of homology, naturally (`TopCat.singularCohomologyDualEquiv`), which turns
the statement about `H²` into one about `H₂`.

The identity component of the symplectomorphism group acts trivially on homology
(`TauCeti.SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_joined`), while the swap does not;
here this follows from the computation, since the swap exchanges `a₀` and `a₁`.

Everything here is stated with real coefficients. Gromov's group `G₀` is the kernel of the action
on integral homology `H₂(S² × S²; ℤ)`; identifying it with the real kernel needs the comparison of
the integral and real homology of `S² × S²`, which is not done here.

## Main results

* `TauCeti.singularCohomologyMap_onePointProd_eq_id_or_eq_swap`: a continuous self-map of
  `S² × S²` fixing `[σ ⊕ σ]` acts on `H²(S² × S²; ℝ)` as the identity or as the swap.
* `TauCeti.singularHomologyMap_onePointProd_eq_id_or_eq_swap`: the same on `H₂(S² × S²; ℝ)`.
* `TauCeti.deRhamCohomology.map_onePointProd_eq_id_or_eq_swap`: a smooth self-map of `S² × S²`
  pulling `σ ⊕ σ` back to a cohomologous form acts on `H²_dR(S² × S²)` as the identity or as the
  swap.
* `TauCeti.SmoothTwoForm.singularHomologyAction_eq_one_or_eq_prodComm_onePoint`: a
  symplectomorphism of `σ ⊕ σ` acts on `H₂(S² × S²; ℝ)` as the identity or as the swap.
* `TauCeti.SmoothTwoForm.relIndex_homologicallyTrivialStabilizer_prod_self_onePoint`: the
  symplectomorphisms acting trivially on `H₂(S² × S²; ℝ)` have index two in the symplectomorphism
  group.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §2.4 (the symplectomorphism group of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52** (2012), §9.5.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open deRhamCohomology

/-- The homeomorphism of `S² × S²` with the product of two standard `2`-spheres. -/
private abbrev onePointProdIso :
    TopCat.of (OnePoint ℂ × OnePoint ℂ) ≅ TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2 :=
  TopCat.isoOfHomeo (onePointHomeomorphTopCatSphere.prodCongr onePointHomeomorphTopCatSphere)

/-- The orientation of `S²` by its complex structure, indexed by `Fin 2`. -/
private abbrev onePointOrientation :=
  (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))

/-- The split form `σ ⊕ σ` on `S² × S²` is closed, as every two-form on `S²` is. -/
private theorem prod_self_mem_closedForms (σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) :
    σ.prod σ ∈ closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 :=
  (SmoothTwoForm.isClosed_prod
    (SmoothForm.isClosed_of_finrank_le Complex.finrank_real_complex.le σ)
    (SmoothForm.isClosed_of_finrank_le Complex.finrank_real_complex.le σ)).mem_closedForms

/-- **The real class of the equal-area form is diagonal.** If `σ` has nonzero total area, the real
cohomology class of `σ ⊕ σ` is, through the homeomorphism of `S² × S²` with the product of two
standard spheres, a nonzero multiple of the sum of the two factor classes. -/
private theorem exists_deRhamHom_prod_self_eq_smul {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm onePointOrientation σ.val ≠ 0)
    (hω : σ.prod σ ∈ closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    ∃ c : ℝ, c ≠ 0 ∧
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 (mk _ 2 ⟨σ.prod σ, hω⟩) =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          onePointProdIso.hom 2
          (c • (singularCohomologySphereSelfProdBasis ℝ 1 0 +
            singularCohomologySphereSelfProdBasis ℝ 1 1)) := by
  let hP : TopCat.of (OnePoint ℂ) ≅ TopCat.sphere.{0} 2 :=
    TopCat.isoOfHomeo onePointHomeomorphTopCatSphere
  have hσc : σ ∈ closedForms 𝓘(ℝ, ℂ) (OnePoint ℂ) 2 :=
    mem_closedForms_of_finrank_le 𝓘(ℝ, ℂ) Complex.finrank_real_complex.le σ
  obtain ⟨δ, hδdef⟩ : ∃ δ, deRhamHom 𝓘(ℝ, ℂ) (OnePoint ℂ) 2 (mk _ 2 ⟨σ, hσc⟩) = δ := ⟨_, rfl⟩
  -- The class of `σ` is a multiple of the generator of `H²(S²; ℝ)`, nonzero since `∫ σ ≠ 0`.
  set c : ℝ := singularCohomologyTopCatSphereEquiv ℝ (𝟙_ (ModuleCat.{0} ℝ)) 1
    (TopCat.singularCohomologyMap hP.inv 2 δ)
  have hδ' : TopCat.singularCohomologyMap hP.inv 2 δ =
      c • singularCohomologyTopCatSphereGenerator ℝ 1 := by
    rw [← singularCohomologyTopCatSphereEquiv_symm_eq_smul, LinearEquiv.symm_apply_apply]
    -- The coefficient modules `𝟙_ (ModuleCat ℝ)` and `ModuleCat.of ℝ ℝ` agree by definition.
    rfl
  have hδ : δ = TopCat.singularCohomologyMap hP.hom 2
      (c • singularCohomologyTopCatSphereGenerator ℝ 1) := by
    rw [← hδ', ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hP.hom_inv_id,
      TopCat.singularCohomologyMap_id, CategoryTheory.id_apply]
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul, map_zero] at hδ
    have h := (bijective_deRhamHom 𝓘(ℝ, ℂ) (OnePoint ℂ) 2).injective
      ((hδdef.trans hδ).trans (map_zero _).symm)
    apply hσ
    simpa using congrArg (integral onePointOrientation) h
  refine ⟨c, hc, ?_⟩
  -- The class of `σ ⊕ σ` is `pr₁^*[σ] + pr₂^*[σ]`.
  have hcls : (mk _ 2 ⟨σ.prod σ, hω⟩ :
      deRhamCohomology (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) =
      map Prod.fst contMDiff_fst 2 (mk _ 2 ⟨σ, hσc⟩) +
        map Prod.snd contMDiff_snd 2 (mk _ 2 ⟨σ, hσc⟩) := by
    rw [map_mk, map_mk, ← map_add]
    congr 1
    ext : 1
    simp [closedForms.coe_mpullback, SmoothTwoForm.prod_def]
  rw [hcls, map_add, deRhamHom_map, deRhamHom_map, hδdef, hδ,
    singularCohomologySphereSelfProdBasis_zero,
    singularCohomologySphereSelfProdBasis_one]
  simp only [map_smul, map_add, smul_add, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp]
  -- The projections of `S² × S²` followed by the stereographic homeomorphism are the
  -- homeomorphism with the product of two standard spheres followed by its projections.
  have hfst : TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ ≫ hP.hom =
      onePointProdIso.hom ≫ SemiCartesianMonoidalCategory.fst _ _ := rfl
  have hsnd : TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ ≫ hP.hom =
      onePointProdIso.hom ≫ SemiCartesianMonoidalCategory.snd _ _ := rfl
  -- The rewrite closes the goal up to the definitional agreement of the coefficient modules
  -- `𝟙_ (ModuleCat ℝ)` and `ModuleCat.of ℝ ℝ`, and of the degrees `1 + 1` and `2`.
  rw [hfst, hsnd]

/-- **A self-map fixing the equal-area class acts on `H²(S² × S²; ℝ)` as the identity or the
swap.** Let `σ` be a two-form of nonzero total area on the Riemann sphere `S²`. A continuous
self-map `g` of `S² × S²` whose pullback fixes the real cohomology class of the split form
`σ ⊕ σ = pr₁^*σ + pr₂^*σ` acts on `H²(S² × S²; ℝ)` either as the identity or as the factor swap
`(x, y) ↦ (y, x)`. -/
theorem singularCohomologyMap_onePointProd_eq_id_or_eq_swap
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    (hω : σ.prod σ ∈ closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2)
    {g : TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)}
    (hg : TopCat.singularCohomologyMap g 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 (mk _ 2 ⟨σ.prod σ, hω⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 (mk _ 2 ⟨σ.prod σ, hω⟩)) :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) g 2 =
        𝟙 _ ∨
      TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) g 2 =
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩) 2 := by
  obtain ⟨c, hc, hΩ⟩ := exists_deRhamHom_prod_self_eq_smul hσ hω
  set e := onePointProdIso
  set b := singularCohomologySphereSelfProdBasis ℝ 1
  set H := fun {X Y : TopCat.{0}} (u : X ⟶ Y) ↦
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) u 2
  -- Transported to the product of two standard spheres, `g` fixes `c (a₀ + a₁)`.
  have hf : H (e.inv ≫ g ≫ e.hom) (c • (b 0 + b 1)) = c • (b 0 + b 1) := by
    simp only [H, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    rw [← hΩ, hg, hΩ, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      e.inv_hom_id, TopCat.singularCohomologyMap_id, CategoryTheory.id_apply]
  have hg' : g = e.hom ≫ (e.inv ≫ g ≫ e.hom) ≫ e.inv := by simp
  -- The two coefficient modules `𝟙_ (ModuleCat ℝ)` and `ModuleCat.of ℝ ℝ` agree by definition.
  have key : H (e.inv ≫ g ≫ e.hom) = 𝟙 _ ∨ H (e.inv ≫ g ≫ e.hom) =
      H (β_ (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 2)).hom :=
    (singularCohomologyMap_smul_add_sphereSelfProdBasis_eq_iff two_ne_zero even_two _ hc).1 hf
  rcases key with h | h
  · left
    rw [hg', TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
    simp only [H] at h
    rw [h, Category.comp_id, ← TopCat.singularCohomologyMap_comp, e.hom_inv_id,
      TopCat.singularCohomologyMap_id]
  · right
    rw [hg', TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
    simp only [H] at h
    have hswap : e.hom ≫ (β_ (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 2)).hom ≫ e.inv =
        TopCat.ofHom ⟨Prod.swap, continuous_swap⟩ := by
      -- The composite sends `(x₁, x₂)` to `(h⁻¹ (h x₂), h⁻¹ (h x₁))` for the stereographic
      -- homeomorphism `h`, by unfolding the isomorphism of a homeomorphism and the braiding.
      ext ⟨x₁, x₂⟩
      · exact onePointHomeomorphTopCatSphere.symm_apply_apply x₂
      · exact onePointHomeomorphTopCatSphere.symm_apply_apply x₁
    rw [h, ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, hswap]

/-- **A self-map fixing the equal-area class acts on `H₂(S² × S²; ℝ)` as the identity or the
swap.** Let `σ` be a two-form of nonzero total area on the Riemann sphere `S²`. A continuous
self-map `g` of `S² × S²` whose pullback fixes the real cohomology class of the split form
`σ ⊕ σ = pr₁^*σ + pr₂^*σ` acts on `H₂(S² × S²; ℝ)` either as the identity or as the factor swap
`(x, y) ↦ (y, x)`. -/
theorem singularHomologyMap_onePointProd_eq_id_or_eq_swap
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    (hω : σ.prod σ ∈ closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2)
    {g : TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)}
    (hg : TopCat.singularCohomologyMap g 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 (mk _ 2 ⟨σ.prod σ, hω⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 (mk _ 2 ⟨σ.prod σ, hω⟩)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map g = 𝟙 _ ∨
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map g =
        ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map
          (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩) := by
  have h := singularCohomologyMap_onePointProd_eq_id_or_eq_swap hσ hω hg
  rwa [← TopCat.singularCohomologyMap_id,
    TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff,
    TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff, CategoryTheory.Functor.map_id] at h

/-- A smooth self-map of `S² × S²` pulling the split form `σ ⊕ σ` back to a cohomologous form fixes
the real singular cohomology class of `σ ⊕ σ`. -/
private theorem singularCohomologyMap_deRhamHom_prod_self
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hω : σ.prod σ ∈ closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2)
    {g : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ g)
    (hgω : SmoothForm.mpullback g hg (σ.prod σ) - σ.prod σ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨g, hg.continuous⟩) 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 (mk _ 2 ⟨σ.prod σ, hω⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 (mk _ 2 ⟨σ.prod σ, hω⟩) := by
  rw [← deRhamHom_map hg 2, map_mk]
  congr 1
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  simpa [closedForms.coe_mpullback] using hgω

/-- **A smooth self-map preserving the equal-area class acts on de Rham cohomology as the identity
or the swap.** Let `σ` be a two-form of nonzero total area on the Riemann sphere `S²`. A smooth
self-map `g` of `S² × S²` that pulls the split form `σ ⊕ σ = pr₁^*σ + pr₂^*σ` back to a cohomologous
form acts on `H²_dR(S² × S²)` either as the identity or as the factor swap `(x, y) ↦ (y, x)`. -/
theorem deRhamCohomology.map_onePointProd_eq_id_or_eq_swap
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    {g : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ g)
    (hgω : SmoothForm.mpullback g hg (σ.prod σ) - σ.prod σ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    map g hg 2 = LinearMap.id ∨
      map g hg 2 = map Prod.swap (contMDiff_snd.prodMk contMDiff_fst) 2 := by
  have hω := prod_self_mem_closedForms σ
  have hinj := (bijective_deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2).injective
  rcases singularCohomologyMap_onePointProd_eq_id_or_eq_swap hσ hω
    (singularCohomologyMap_deRhamHom_prod_self hω hg hgω) with h | h
  · left
    refine LinearMap.ext fun c ↦ hinj ?_
    rw [deRhamHom_map, h, LinearMap.id_apply, CategoryTheory.id_apply]
  · right
    refine LinearMap.ext fun c ↦ hinj ?_
    rw [deRhamHom_map, deRhamHom_map, h]

/-- The factor swap acts nontrivially on `H²(S² × S²; ℝ)`: it exchanges the classes pulled back
from the two factors. -/
private theorem singularCohomologyMap_onePointProdSwap_ne_id :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
      (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩ :
        TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)) 2 ≠ 𝟙 _ := by
  intro h
  set e := onePointProdIso
  set b := singularCohomologySphereSelfProdBasis ℝ 1
  have hswap : TopCat.ofHom ⟨Prod.swap, continuous_swap⟩ ≫ e.hom =
      e.hom ≫ (β_ (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 2)).hom := by
    -- Both send `(x₁, x₂)` to `(h x₂, h x₁)` for the stereographic homeomorphism `h`.
    ext ⟨x₁, x₂⟩ <;> rfl
  set H := fun {X Y : TopCat.{0}} (u : X ⟶ Y) ↦
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) u 2
  -- The coefficient modules `𝟙_ (ModuleCat ℝ)` and `ModuleCat.of ℝ ℝ` agree by definition.
  have hb : H (β_ (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 2)).hom (b 0) = b 1 :=
    singularCohomologyMap_braiding_sphereSelfProdBasis_zero 1
  -- Pulled back to `S² × S²`, the first factor class would be fixed by the swap, which carries it
  -- to the second factor class.
  have h01 : H e.hom (b 0) = H e.hom (b 1) := by
    have hcomp := congrArg (fun u ↦ (H u) (b 0)) hswap
    simp only [H, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, h,
      CategoryTheory.id_apply] at hcomp
    exact hcomp.trans (congrArg _ hb)
  have := (ConcreteCategory.injective_of_mono_of_preservesPullback (H e.hom)) h01
  exact zero_ne_one (b.injective this)

/-- A diffeomorphism of `S² × S²` acts on singular homology through its underlying continuous
map. -/
private theorem singularHomologyAction_toHomeomorphHom_apply
    (φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ))
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of (OnePoint ℂ × OnePoint ℂ))) :
    Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 (Diffeomorph.toHomeomorphHom φ) x =
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom ⟨φ, φ.contMDiff.continuous⟩)).hom x := by
  rw [Homeomorph.singularHomologyAction_apply, Diffeomorph.toHomeomorphHom_apply]
  congr 4

namespace SmoothTwoForm

/-- **Equal-area symplectomorphisms of `S² × S²` act on `H₂(S² × S²; ℝ)` as the identity or the
swap.** Let `σ` be a two-form of nonzero total area on the Riemann sphere `S²`, such as `a • ω_FS`
for `a ≠ 0`. A diffeomorphism of `S² × S²` preserving the split form `σ ⊕ σ = pr₁^*σ + pr₂^*σ` acts
on `H₂(S² × S²; ℝ)` either as the identity or as the factor swap `(x, y) ↦ (y, x)`. -/
theorem singularHomologyAction_eq_one_or_eq_prodComm_onePoint
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    {φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ)}
    (hφ : φ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ)) :
    Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 (Diffeomorph.toHomeomorphHom φ) = 1 ∨
      Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 (Diffeomorph.toHomeomorphHom φ) =
        Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 (Diffeomorph.toHomeomorphHom
          (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞)) := by
  have hω := prod_self_mem_closedForms σ
  have hφω : SmoothForm.mpullback φ φ.contMDiff (σ.prod σ) - σ.prod σ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 := by
    rw [SmoothForm.mem_diffeomorphStabilizer.1 hφ, sub_self]
    exact zero_mem _
  rcases singularHomologyMap_onePointProd_eq_id_or_eq_swap hσ hω
    (singularCohomologyMap_deRhamHom_prod_self hω φ.contMDiff hφω) with h | h
  · left
    ext x
    rw [singularHomologyAction_toHomeomorphHom_apply, h, FunLike.coe_one_eq_id, id_eq]
    rfl
  · right
    ext x
    rw [singularHomologyAction_toHomeomorphHom_apply, singularHomologyAction_toHomeomorphHom_apply,
      h]
    congr 3

/-- **The homologically trivial equal-area symplectomorphisms have index two.** Let `σ` be a
two-form of nonzero total area on the Riemann sphere `S²`. Among the diffeomorphisms of `S² × S²`
preserving the split form `σ ⊕ σ`, those acting trivially on `H₂(S² × S²; ℝ)` form a subgroup of
index two; the factor swap lies in the other coset. -/
theorem relIndex_homologicallyTrivialStabilizer_prod_self_onePoint
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0) :
    ((σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℝ ℝ) 2).relIndex
      (SmoothForm.diffeomorphStabilizer (σ.prod σ)) = 2 := by
  set A := (Homeomorph.singularHomologyAction (X := OnePoint ℂ × OnePoint ℂ)
    (ModuleCat.of ℝ ℝ) 2).comp (Diffeomorph.toHomeomorphHom (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (M := OnePoint ℂ × OnePoint ℂ) (n := ∞))
  set τ := Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞
  -- The swap acts nontrivially, and its square is the identity.
  have hτ : A τ ≠ 1 := by
    intro h
    apply singularCohomologyMap_onePointProdSwap_ne_id
    rw [← TopCat.singularCohomologyMap_id,
      TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff, CategoryTheory.Functor.map_id]
    ext x
    have hx := LinearEquiv.congr_fun h x
    rw [MonoidHom.comp_apply, singularHomologyAction_toHomeomorphHom_apply] at hx
    have hτswap : (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩ :
        TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)) =
        TopCat.ofHom ⟨τ, τ.contMDiff.continuous⟩ := by
      ext y <;> simp [τ]
    rw [hτswap, hx]
    rfl
  have hττ : A τ * A τ = 1 := by
    rw [← map_mul, ← map_one A]
    congr 1
  have hτmem : τ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ) :=
    prodComm_mem_diffeomorphStabilizer_prod_self σ
  have hAτ : A τ = Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2
      (Diffeomorph.toHomeomorphHom (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ)
        ∞)) :=
    MonoidHom.comp_apply _ _ _
  clear_value τ
  rw [Subgroup.relIndex, Subgroup.index_eq_two_iff]
  refine ⟨⟨τ, hτmem⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
  have hmem {ψ} (hψ : ψ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ)) :
      ψ ∈ (σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℝ ℝ) 2 ↔ A ψ = 1 := by
    rw [SmoothForm.mem_homologicallyTrivialStabilizer, and_iff_right hψ, MonoidHom.comp_apply]
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, hmem hφ,
    hmem (mul_mem hφ hτmem), map_mul]
  rcases singularHomologyAction_eq_one_or_eq_prodComm_onePoint hσ hφ with h | h
  · rw [show A φ = 1 from h, one_mul]
    simp [hτ]
  · rw [show A φ = A τ from h.trans hAτ.symm, hττ]
    simp [hτ]

end SmoothTwoForm

end TauCeti
