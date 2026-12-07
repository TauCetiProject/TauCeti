/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.Geometry.Diffeomorphism.Sphere.HomologyAction
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
public import TauCeti.Geometry.Symplectic.Manifold.Prod.Stabilizer
public import TauCeti.Topology.Compactification.OnePoint.Sphere
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Equal-area symplectomorphisms of `S² × S²` act on homology by the identity or the swap

Let `S² = OnePoint ℂ` be the Riemann sphere and `σ` a two-form on `S²` of nonzero total area, such
as `a • ω_FS` for `a ≠ 0`. On `S² × S²` consider the equal-area split form
`σ ⊕ σ = pr₁^*σ + pr₂^*σ` (`TauCeti.SmoothTwoForm.prod`). This file shows that every
diffeomorphism preserving `σ ⊕ σ` acts on `H₂(S² × S²; ℝ)` either as the identity or as the factor
swap `(x, y) ↦ (y, x)`, and the same on `H²(S² × S²; ℝ)` and on de Rham cohomology. Consequently
the symplectomorphisms acting trivially on `H₂(S² × S²; ℝ)` form a subgroup of index two of the
symplectomorphism group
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
(`TauCeti.SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_joined`), while the swap does not,
since `H₂(S²; ℝ)` is nontrivial
(`Diffeomorph.singularHomologyAction_toHomeomorphHom_prodComm_ne_one`).

Gromov's group `G₀` is the kernel of the action on integral homology `H₂(S² × S²; ℤ)`. Since the
integral homology of `S² × S²` is free, two diffeomorphisms act in the same way on it exactly when
they act in the same way on real homology
(`TauCeti.SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat`). So the real
computation gives the same conclusions on `H₂(S² × S²; ℤ)`: equal-area symplectomorphisms act on it
as the identity or as the swap
(`TauCeti.SmoothTwoForm.singularHomologyAction_int_eq_one_or_eq_prodComm_onePoint`), and `G₀` has
index two in the symplectomorphism group
(`TauCeti.SmoothTwoForm.relIndex_homologicallyTrivialStabilizer_int_prod_self_onePoint`).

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
* `TauCeti.SmoothTwoForm.singularHomologyAction_int_eq_one_or_eq_prodComm_onePoint`: a
  symplectomorphism of `σ ⊕ σ` acts on `H₂(S² × S²; ℤ)` as the identity or as the swap.
* `TauCeti.SmoothTwoForm.relIndex_homologicallyTrivialStabilizer_int_prod_self_onePoint`: Gromov's
  group `G₀`, of the symplectomorphisms acting trivially on `H₂(S² × S²; ℤ)`, has index two in the
  symplectomorphism group.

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

/-- **The real class of the equal-area form is diagonal.** If `σ` has nonzero total area, the real
cohomology class of `σ ⊕ σ` is, through the homeomorphism of `S² × S²` with the product of two
standard spheres, a nonzero multiple of the sum of the two factor classes. -/
private theorem exists_deRhamHom_prod_self_eq_smul {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm onePointOrientation σ.val ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
          (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩) =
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
  have hcls : (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
        Complex.finrank_real_complex.le
        Complex.finrank_real_complex.le σ σ).mem_closedForms⟩ :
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
  -- homeomorphism with the product of two standard spheres followed by its projections. In
  -- `TopCat` the tensor product is the cartesian product and its projections are `Prod.fst` and
  -- `Prod.snd`, so both sides are the same continuous map by definition.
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
    {g : TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)}
    (hg : TopCat.singularCohomologyMap g 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
          (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
        (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) g 2 =
        𝟙 _ ∨
      TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) g 2 =
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩) 2 := by
  obtain ⟨c, hc, hΩ⟩ := exists_deRhamHom_prod_self_eq_smul hσ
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
    {g : TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)}
    (hg : TopCat.singularCohomologyMap g 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
          (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
        (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map g = 𝟙 _ ∨
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map g =
        ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map
          (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩) := by
  have h := singularCohomologyMap_onePointProd_eq_id_or_eq_swap hσ hg
  rwa [← TopCat.singularCohomologyMap_id,
    TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff,
    TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff, CategoryTheory.Functor.map_id] at h

/-- A smooth self-map of `S² × S²` pulling the split form `σ ⊕ σ` back to a cohomologous form fixes
the real singular cohomology class of `σ ⊕ σ`. -/
private theorem singularCohomologyMap_deRhamHom_prod_self
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    {g : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ g)
    (hgω : SmoothForm.mpullback g hg (σ.prod σ) - σ.prod σ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨g, hg.continuous⟩) 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
          (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
        (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩) := by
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
  have hinj := (bijective_deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2).injective
  rcases singularCohomologyMap_onePointProd_eq_id_or_eq_swap hσ
    (singularCohomologyMap_deRhamHom_prod_self hg hgω) with h | h
  · left
    refine LinearMap.ext fun c ↦ hinj ?_
    rw [deRhamHom_map, h, LinearMap.id_apply, CategoryTheory.id_apply]
  · right
    refine LinearMap.ext fun c ↦ hinj ?_
    rw [deRhamHom_map, deRhamHom_map, h]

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
  have hφω : SmoothForm.mpullback φ φ.contMDiff (σ.prod σ) - σ.prod σ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 := by
    rw [SmoothForm.mem_diffeomorphStabilizer.1 hφ, sub_self]
    exact zero_mem _
  rcases singularHomologyMap_onePointProd_eq_id_or_eq_swap hσ
    (singularCohomologyMap_deRhamHom_prod_self φ.contMDiff hφω) with h | h
  · left
    ext x
    rw [Diffeomorph.singularHomologyAction_toHomeomorphHom_apply, h, ModuleCat.hom_id,
      LinearMap.id_apply, FunLike.coe_one_eq_id, id_eq]
  · right
    -- The factor swap of `S² × S²` is the underlying continuous map of `prodComm`.
    have hswap : (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩ :
        TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)) =
        TopCat.ofHom ⟨_, (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ)
          ∞).continuous⟩ := by
      ext y <;> simp
    ext x
    rw [Diffeomorph.singularHomologyAction_toHomeomorphHom_apply,
      Diffeomorph.singularHomologyAction_toHomeomorphHom_apply, h, hswap]

/-- **The homologically trivial equal-area symplectomorphisms have index two.** Let `σ` be a
two-form of nonzero total area on the Riemann sphere `S²`. Among the diffeomorphisms of `S² × S²`
preserving the split form `σ ⊕ σ`, those acting trivially on `H₂(S² × S²; ℝ)` form a subgroup of
index two. -/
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
  have hτmem : τ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ) :=
    prodComm_mem_diffeomorphStabilizer_prod_self σ
  have hAτ : A τ = Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2
      (Diffeomorph.toHomeomorphHom (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ)
        ∞)) :=
    MonoidHom.comp_apply _ _ _
  -- The swap acts nontrivially, since `H₂(S²; ℝ)` is nontrivial, being isomorphic through the
  -- stereographic homeomorphism to `H₂(TopCat.sphere 2; ℝ) ≅ ℝ`; and its square is the identity.
  have hτ : A τ ≠ 1 := by
    have : Nontrivial (ModuleCat.of ℝ ℝ) := inferInstanceAs (Nontrivial ℝ)
    have : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.sphere.{0} 2)) :=
      (((reducedSingularHomologySuccIso (ModuleCat.of ℝ ℝ) 1).app (TopCat.sphere.{0} 2)).symm ≪≫
        reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℝ ℝ) 2).toLinearEquiv.toEquiv
        |>.nontrivial
    have : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (OnePoint ℂ))) :=
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of (OnePoint ℂ))
          onePointHomeomorphTopCatSphere)).toLinearEquiv.toEquiv.nontrivial
    rw [hAτ]
    exact Diffeomorph.singularHomologyAction_toHomeomorphHom_prodComm_ne_one two_ne_zero
  have hττ : A τ * A τ = 1 := by
    rw [← map_mul, show τ * τ = 1 from Diffeomorph.ext fun x ↦ by simp [τ], map_one]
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

/-- **Equal-area symplectomorphisms of `S² × S²` act on `H₂(S² × S²; ℤ)` as the identity or the
swap.** Let `σ` be a two-form of nonzero total area on the Riemann sphere `S²`, such as `a • ω_FS`
for `a ≠ 0`. A diffeomorphism of `S² × S²` preserving the split form `σ ⊕ σ = pr₁^*σ + pr₂^*σ`
acts on integral homology `H₂(S² × S²; ℤ)` either as the identity or as the factor swap
`(x, y) ↦ (y, x)`. -/
theorem singularHomologyAction_int_eq_one_or_eq_prodComm_onePoint
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    {φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ)}
    (hφ : φ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ)) :
    Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
        (Diffeomorph.toHomeomorphHom φ) = 1 ∨
      Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
          (Diffeomorph.toHomeomorphHom φ) =
        Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
          (Diffeomorph.toHomeomorphHom
            (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞)) := by
  -- Comparing two actions on `H₂(S² × S²; ℤ)` is the same as comparing them on real homology,
  -- since the integral homology is free.
  have hcomp (ψ₁ ψ₂ : (OnePoint ℂ × OnePoint ℂ) ≃ₜ (OnePoint ℂ × OnePoint ℂ)) :
      Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 ψ₁ =
          Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 ψ₂ →
        Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 ψ₁ =
          Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 ψ₂ := fun h ↦
    (Homeomorph.singularHomologyAction_eq_iff_of_iso ULift.moduleEquiv.toModuleIso ψ₁ ψ₂).2
      ((Homeomorph.singularHomologyAction_eq_iff_of_flat (R := ℤ) 2 ψ₁ ψ₂).1 h)
  rcases singularHomologyAction_eq_one_or_eq_prodComm_onePoint hσ hφ with h | h
  · left
    rw [← map_one (Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)]
    exact hcomp _ _ (h.trans (map_one _).symm)
  · exact .inr (hcomp _ _ h)

/-- **Gromov's group `G₀` has index two.** Let `σ` be a two-form of nonzero total area on the
Riemann sphere `S²`. Among the diffeomorphisms of `S² × S²` preserving the split form `σ ⊕ σ`,
those acting trivially on `H₂(S² × S²; ℤ)` form a subgroup of index two, whose other coset contains
the factor swap. -/
theorem relIndex_homologicallyTrivialStabilizer_int_prod_self_onePoint
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0) :
    ((σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).relIndex
      (SmoothForm.diffeomorphStabilizer (σ.prod σ)) = 2 := by
  rw [SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat ℝ]
  exact relIndex_homologicallyTrivialStabilizer_prod_self_onePoint hσ

end SmoothTwoForm

end TauCeti
