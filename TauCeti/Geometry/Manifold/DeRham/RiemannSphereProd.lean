/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere
import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv

/-!
# The second de Rham cohomology of `S² × S²` and its ruling periods

Let `S² = OnePoint ℂ` be the Riemann sphere, with the canonical orientation of its complex
structure, and consider the product `S² × S²` as a real manifold. Through a point `p = (z₀, w₀)`
pass the two **ruling spheres**: the horizontal sphere `z ↦ (z, w₀)`, of class `A = [S² × pt]`,
and the vertical sphere `w ↦ (z₀, w)`, of class `B = [pt × S²]`. The **ruling periods** of a de
Rham class `c ∈ H²_dR(S² × S²)` are its integrals over these two spheres
(`TauCeti.deRhamCohomology.rulingPeriods`).

This file proves that the ruling periods determine the class: they form a linear isomorphism
`H²_dR(S² × S²) ≃ ℝ × ℝ` (`TauCeti.deRhamCohomology.rulingPeriodsEquiv`). So two closed two-forms
on `S² × S²` differ by an exact form exactly when they have the same integrals over the two
ruling spheres through `p`
(`TauCeti.sub_mem_exactForms_iff_integralTopForm_mpullback_eq`).

**Dimension.** The de Rham isomorphism (`TauCeti.deRhamEquiv`) identifies `H²_dR(S² × S²)` with
the real singular cohomology `H²(S² × S²; ℝ)`. Through the stereographic homeomorphism of `S²`
with the unit sphere of `ℝ³`, this is the middle cohomology of the product of two standard
`2`-spheres, which has the basis of the two factor classes
(`TauCeti.singularCohomologySphereSelfProdBasis`). So `H²_dR(S² × S²)` is two-dimensional
(`TauCeti.finrank_deRhamCohomology_two_onePoint_prod`).

**Surjectivity.** Pulling back along the projections, a class `c ∈ H²_dR(S²)` gives the classes
`pr₁^* c` and `pr₂^* c`, whose ruling periods are `(∫ c, 0)` and `(0, ∫ c)`
(`TauCeti.deRhamCohomology.rulingPeriods_map_fst`,
`TauCeti.deRhamCohomology.rulingPeriods_map_snd`): the horizontal sphere followed by the first
projection is the identity, and followed by the second projection it is constant, which pulls
back every two-form to zero. The Fubini–Study form has integral one
(`OnePoint.integralTopForm_fubiniStudyForm`), so the ruling periods are onto `ℝ × ℝ`, hence
bijective by the dimension count.

The ruling periods are the coordinates of the de Rham class of a closed two-form in the basis of
`H²` dual to the ruling classes `A` and `B`. This is how the class of the pullback of the split
symplectic form along a diffeomorphism built from the two rulings is compared with the class of
the split form itself, in Gromov's description of the symplectomorphisms of `S² × S²`.

## Main results

* `TauCeti.finrank_deRhamCohomology_two_onePoint_prod`: `H²_dR(S² × S²)` is two-dimensional.
* `TauCeti.deRhamCohomology.rulingPeriods`: the integrals of a degree-two class over the
  horizontal and vertical spheres through a point.
* `TauCeti.deRhamCohomology.rulingPeriods_bijective`, `TauCeti.deRhamCohomology.rulingPeriodsEquiv`:
  the ruling periods identify `H²_dR(S² × S²)` with `ℝ × ℝ`.
* `TauCeti.sub_mem_exactForms_iff_integralTopForm_mpullback_eq`: two closed two-forms on
  `S² × S²` are cohomologous exactly when they have the same integrals over the two ruling
  spheres through a point.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (the Künneth formula) and §8 (de Rham's theorem).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

/-- The stereographic homeomorphism of the Riemann sphere with the standard `2`-sphere. -/
private def onePointHomeomorphTopCatSphere : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 :=
  (onePointEquivSphereOfFinrankEq (by simp)).trans Homeomorph.ulift.symm

/-- **The second de Rham cohomology of `S² × S²` is two-dimensional.** The de Rham isomorphism
identifies it with the real singular cohomology of the product of two standard `2`-spheres, which
has the basis of the two factor classes. -/
theorem finrank_deRhamCohomology_two_onePoint_prod :
    Module.finrank ℝ
      (deRhamCohomology (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) = 2 := by
  rw [(deRhamEquiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2).finrank_eq]
  -- Singular cohomology is invariant under the homeomorphism `S² × S² ≃ₜ S²_std × S²_std`.
  have e := ((singularCohomologyFunctor (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2).mapIso
    (TopCat.isoOfHomeo (onePointHomeomorphTopCatSphere.prodCongr
      onePointHomeomorphTopCatSphere) :
        TopCat.of (OnePoint ℂ × OnePoint ℂ) ≅ TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2).op)
    |>.toLinearEquiv
  exact e.finrank_eq.symm.trans <|
    (Module.finrank_eq_card_basis (singularCohomologySphereSelfProdBasis ℝ 1)).trans (by simp)

namespace deRhamCohomology

/-- The **ruling periods** of a degree-two de Rham class on `S² × S²`: its integrals over the
horizontal sphere `z ↦ (z, w₀)` and the vertical sphere `w ↦ (z₀, w)` through `p = (z₀, w₀)`,
each parametrized by the Riemann sphere with the canonical orientation of its complex
structure. -/
def rulingPeriods (p : OnePoint ℂ × OnePoint ℂ) :
    deRhamCohomology (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 →ₗ[ℝ] ℝ × ℝ :=
  (integral ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) ∘ₗ
    map (fun z : OnePoint ℂ ↦ (z, p.2)) (contMDiff_id.prodMk contMDiff_const) 2).prod
  (integral ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) ∘ₗ
    map (fun w : OnePoint ℂ ↦ (p.1, w)) (contMDiff_const.prodMk contMDiff_id) 2)

/-- The ruling periods of a class `c` are the integrals of its pullbacks to the horizontal and
vertical spheres through `p`. -/
theorem rulingPeriods_apply (p : OnePoint ℂ × OnePoint ℂ)
    (c : deRhamCohomology (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    rulingPeriods p c =
      (integral ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (map (fun z : OnePoint ℂ ↦ (z, p.2)) (contMDiff_id.prodMk contMDiff_const) 2 c),
        integral ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (map (fun w : OnePoint ℂ ↦ (p.1, w)) (contMDiff_const.prodMk contMDiff_id) 2 c)) :=
  (rfl)

/-- The ruling periods of the class of a closed two-form are the integrals of its pullbacks to the
horizontal and vertical spheres through `p`. -/
@[simp]
theorem rulingPeriods_mk (p : OnePoint ℂ × OnePoint ℂ)
    (φ : closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    rulingPeriods p (mk _ 2 φ) =
      (integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun z : OnePoint ℂ ↦ (z, p.2))
            (contMDiff_id.prodMk contMDiff_const)
            φ.val).val,
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun w : OnePoint ℂ ↦ (p.1, w))
            (contMDiff_const.prodMk contMDiff_id)
            φ.val).val) := by
  simp [rulingPeriods_apply, closedForms.coe_mpullback]

/-- The ruling periods of the pullback `pr₁^* c` of a class `c` on `S²` are `(∫ c, 0)`: the
horizontal sphere followed by the first projection is the identity, and the vertical sphere
followed by it is constant. -/
theorem rulingPeriods_map_fst (p : OnePoint ℂ × OnePoint ℂ)
    (c : deRhamCohomology 𝓘(ℝ, ℂ) (OnePoint ℂ) 2) :
    rulingPeriods p (map Prod.fst contMDiff_fst 2 c) =
      (integral ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) c,
        0) := by
  have hA : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun z : OnePoint ℂ ↦ (z, p.2)) :=
    contMDiff_id.prodMk contMDiff_const
  have hB : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun w : OnePoint ℂ ↦ (p.1, w)) :=
    contMDiff_const.prodMk contMDiff_id
  have hfst : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (Prod.fst : OnePoint ℂ × OnePoint ℂ → _) :=
    contMDiff_fst
  -- The horizontal sphere followed by `pr₁` is the identity, the vertical one is constant.
  have hA' : map _ hA 2 (map _ hfst 2 c) = c := by
    rw [← LinearMap.comp_apply, ← map_comp, map_congr (hfst.comp hA) contMDiff_id rfl, map_id,
      LinearMap.id_apply]
  have hB' : map _ hB 2 (map _ hfst 2 c) = 0 := by
    rw [← LinearMap.comp_apply, ← map_comp,
      map_congr (hfst.comp hB) (contMDiff_const (c := p.1)) rfl, map_const_eq_zero two_ne_zero,
      LinearMap.zero_apply]
  simp [rulingPeriods_apply, hA', hB']

/-- The ruling periods of the pullback `pr₂^* c` of a class `c` on `S²` are `(0, ∫ c)`: the
horizontal sphere followed by the second projection is constant, and the vertical sphere followed
by it is the identity. -/
theorem rulingPeriods_map_snd (p : OnePoint ℂ × OnePoint ℂ)
    (c : deRhamCohomology 𝓘(ℝ, ℂ) (OnePoint ℂ) 2) :
    rulingPeriods p (map Prod.snd contMDiff_snd 2 c) =
      (0, integral ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) c) := by
  have hA : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun z : OnePoint ℂ ↦ (z, p.2)) :=
    contMDiff_id.prodMk contMDiff_const
  have hB : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun w : OnePoint ℂ ↦ (p.1, w)) :=
    contMDiff_const.prodMk contMDiff_id
  have hsnd : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (Prod.snd : OnePoint ℂ × OnePoint ℂ → _) :=
    contMDiff_snd
  -- The horizontal sphere followed by `pr₂` is constant, the vertical one is the identity.
  have hA' : map _ hA 2 (map _ hsnd 2 c) = 0 := by
    rw [← LinearMap.comp_apply, ← map_comp,
      map_congr (hsnd.comp hA) (contMDiff_const (c := p.2)) rfl, map_const_eq_zero two_ne_zero,
      LinearMap.zero_apply]
  have hB' : map _ hB 2 (map _ hsnd 2 c) = c := by
    rw [← LinearMap.comp_apply, ← map_comp, map_congr (hsnd.comp hB) contMDiff_id rfl, map_id,
      LinearMap.id_apply]
  simp [rulingPeriods_apply, hA', hB']

/-- The ruling periods are onto `ℝ × ℝ`: the pullbacks of the class of the Fubini–Study form,
which has integral one, along the two projections have ruling periods `(1, 0)` and `(0, 1)`. -/
theorem rulingPeriods_surjective (p : OnePoint ℂ × OnePoint ℂ) :
    Function.Surjective (rulingPeriods p) := by
  let σ : closedForms 𝓘(ℝ, ℂ) (OnePoint ℂ) 2 :=
    ⟨OnePoint.fubiniStudyForm, (mem_closedForms _ _).2 OnePoint.mextDeriv_fubiniStudyForm⟩
  have h1 : integral ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (mk _ 2 σ) = 1 := by
    rw [integral_mk]
    exact OnePoint.integralTopForm_fubiniStudyForm
  intro x
  refine ⟨x.1 • map Prod.fst contMDiff_fst 2 (mk _ 2 σ) +
    x.2 • map Prod.snd contMDiff_snd 2 (mk _ 2 σ), ?_⟩
  rw [map_add, map_smul, map_smul, rulingPeriods_map_fst, rulingPeriods_map_snd, h1]
  ext <;> simp

/-- **The ruling periods determine the de Rham class.** On `S² × S²` the integrals over the
horizontal and vertical spheres through any point `p` form a bijection from `H²_dR(S² × S²)` onto
`ℝ × ℝ`. -/
theorem rulingPeriods_bijective (p : OnePoint ℂ × OnePoint ℂ) :
    Function.Bijective (rulingPeriods p) := by
  have : FiniteDimensional ℝ
      (deRhamCohomology (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :=
    Module.finite_of_finrank_eq_succ finrank_deRhamCohomology_two_onePoint_prod
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2
    (rulingPeriods_surjective p), rulingPeriods_surjective p⟩
  rw [finrank_deRhamCohomology_two_onePoint_prod, Module.finrank_prod, Module.finrank_self]

/-- The ruling periods of the horizontal and vertical spheres through `p`, as a linear
isomorphism `H²_dR(S² × S²) ≃ ℝ × ℝ`. -/
def rulingPeriodsEquiv (p : OnePoint ℂ × OnePoint ℂ) :
    deRhamCohomology (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 ≃ₗ[ℝ] ℝ × ℝ :=
  LinearEquiv.ofBijective (rulingPeriods p) (rulingPeriods_bijective p)

/-- The linear isomorphism `TauCeti.deRhamCohomology.rulingPeriodsEquiv` is the ruling period
map. -/
@[simp]
theorem coe_rulingPeriodsEquiv (p : OnePoint ℂ × OnePoint ℂ) :
    ⇑(rulingPeriodsEquiv p) = rulingPeriods p :=
  (rfl)

end deRhamCohomology

open deRhamCohomology in
/-- **Two closed two-forms on `S² × S²` are cohomologous exactly when they have the same ruling
periods**: `φ - ψ` is exact if and only if `φ` and `ψ` have the same integrals over the
horizontal sphere `z ↦ (z, w₀)` and over the vertical sphere `w ↦ (z₀, w)` through some, or any,
point `p = (z₀, w₀)`. -/
theorem sub_mem_exactForms_iff_integralTopForm_mpullback_eq (p : OnePoint ℂ × OnePoint ℂ)
    (φ ψ : closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    φ.val - ψ.val ∈ exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 ↔
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun z : OnePoint ℂ ↦ (z, p.2))
            (contMDiff_id.prodMk contMDiff_const) φ.val).val =
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun z : OnePoint ℂ ↦ (z, p.2))
            (contMDiff_id.prodMk contMDiff_const) ψ.val).val ∧
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun w : OnePoint ℂ ↦ (p.1, w))
            (contMDiff_const.prodMk contMDiff_id) φ.val).val =
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun w : OnePoint ℂ ↦ (p.1, w))
            (contMDiff_const.prodMk contMDiff_id) ψ.val).val := by
  have h := LinearMap.map_sub (mk (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (M := OnePoint ℂ × OnePoint ℂ) 2) φ ψ
  refine (mk_eq_zero_iff _ 2 (φ - ψ)).symm.trans ?_
  rw [h, sub_eq_zero,
    ← (rulingPeriods_bijective p).injective.eq_iff, rulingPeriods_mk, rulingPeriods_mk,
    Prod.mk.injEq]

end TauCeti
