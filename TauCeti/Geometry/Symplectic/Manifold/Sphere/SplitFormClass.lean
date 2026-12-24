/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.RiemannSphereProd
public import TauCeti.Geometry.Symplectic.Manifold.Prod.Area

/-!
# The de Rham class of the split form on `S² × S²`

Let `S² = OnePoint ℂ` be the Riemann sphere and give `S² × S²` a split form
`σ ⊕ τ = pr₁^*σ + pr₂^*τ` (`TauCeti.SmoothTwoForm.prod`), for two-forms `σ` and `τ` on `S²`; the
main example is `ω_{a,b} = pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)`, built from the Fubini–Study form
`ω_FS` of total area one. The integrals of `σ ⊕ τ` over the horizontal sphere `z ↦ (z, w₀)` and
the vertical sphere `w ↦ (z₀, w)` are `∫ σ` and `∫ τ`
(`TauCeti.deRhamCohomology.rulingPeriods_mk_prod`). Since these two ruling periods determine the
de Rham class of a closed two-form on `S² × S²`
(`TauCeti.deRhamCohomology.rulingPeriodsEquiv`), a closed two-form `β` is cohomologous to
`σ ⊕ τ` exactly when its integrals over the two ruling spheres through some point are `∫ σ` and
`∫ τ` (`TauCeti.sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq`); for `ω_{a,b}` these
are the areas `a` and `b`
(`TauCeti.sub_prod_smul_fubiniStudyForm_mem_exactForms_iff_integralTopForm_mpullback_eq`).

**Pullbacks along maps preserving the rulings.** Let `F : S² × S² → S² × S²` be smooth and
suppose that `F` carries the horizontal sphere through `p` to a sphere whose components have
degrees `(1, 0)`, of class `A = [S² × pt]`, and the vertical sphere to one with degrees `(0, 1)`,
of class `B = [pt × S²]`. By the degree formula for areas in a product of surfaces
(`TauCeti.integralTopForm_mpullback_prod_eq_degree_mul_add_degree_mul`) the ruling periods of
`F^*(σ ⊕ τ)` are then `∫ σ` and `∫ τ`, so `F^*(σ ⊕ τ) - σ ⊕ τ` is exact
(`TauCeti.mpullback_sub_prod_mem_exactForms`); in particular `F^* ω_{a,b} - ω_{a,b}` is exact.
This is the equality `[F^* ω] = [ω]` of de Rham classes which, in Gromov's description of the
symplectomorphisms of `S² × S²`, lets Moser's argument along the mixed-wedge path from `ω` to
`F^* ω` (`TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_caps`) correct the
diffeomorphism `F` built from the two rulings into a symplectomorphism.

## Main results

* `TauCeti.deRhamCohomology.rulingPeriods_mk_prod`: the ruling periods of a split form
  `σ ⊕ τ` are `(∫ σ, ∫ τ)`.
* `TauCeti.sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq`: a closed two-form is
  cohomologous to `σ ⊕ τ` exactly when its ruling periods are `∫ σ` and `∫ τ`.
* `TauCeti.sub_prod_mem_exactForms_of_eq_on_ruling_spheres`: a closed two-form equal to `σ ⊕ τ`
  along the two ruling spheres through a point is cohomologous to it.
* `TauCeti.sub_prod_smul_fubiniStudyForm_mem_exactForms_iff_integralTopForm_mpullback_eq`: a
  closed two-form is cohomologous to `ω_{a,b}` exactly when its ruling periods are `a` and `b`.
* `TauCeti.mpullback_sub_prod_mem_exactForms`: the pullback of a split form `σ ⊕ τ` along a
  smooth map carrying the two ruling spheres through a point to spheres of classes `A` and `B` is
  cohomologous to `σ ⊕ τ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347, §2.4.
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open deRhamCohomology

/-- The ruling periods of the class of a split form `σ ⊕ τ = pr₁^*σ + pr₂^*τ` on `S² × S²` are
`(∫ σ, ∫ τ)`. -/
theorem deRhamCohomology.rulingPeriods_mk_prod (p : OnePoint ℂ × OnePoint ℂ)
    (σ τ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ))
    (h : σ.prod τ ∈ closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    rulingPeriods p (mk _ 2 ⟨σ.prod τ, h⟩) =
      (integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val,
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          τ.val) := by
  -- Every two-form on `S²` is closed, being of top degree, and the class of `σ ⊕ τ` is
  -- `pr₁^*[σ] + pr₂^*[τ]`.
  have hσ := mem_closedForms_of_finrank_le 𝓘(ℝ, ℂ) Complex.finrank_real_complex.le σ
  have hτ := mem_closedForms_of_finrank_le 𝓘(ℝ, ℂ) Complex.finrank_real_complex.le τ
  have h' : (⟨σ.prod τ, h⟩ : closedForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) =
      closedForms.mpullback Prod.fst contMDiff_fst 2 ⟨σ, hσ⟩ +
        closedForms.mpullback Prod.snd contMDiff_snd 2 ⟨τ, hτ⟩ := by
    ext : 1
    simp [closedForms.coe_mpullback, SmoothTwoForm.prod_def]
  rw [h']
  simp only [map_add, ← map_mk, rulingPeriods_map_fst, rulingPeriods_map_snd, integral_mk]
  simp

/-- **A closed two-form on `S² × S²` is cohomologous to the split form `σ ⊕ τ` exactly when its
ruling periods are `∫ σ` and `∫ τ`**: `β - (pr₁^*σ + pr₂^*τ)` is exact if and only if the
integrals of `β` over the horizontal sphere `z ↦ (z, w₀)` and the vertical sphere `w ↦ (z₀, w)`
through some, or any, point `p = (z₀, w₀)` are `∫ σ` and `∫ τ`. -/
theorem sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq (p : OnePoint ℂ × OnePoint ℂ)
    {β : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} (hβ : β.IsClosed)
    (σ τ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) :
    β - σ.prod τ ∈ exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 ↔
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun z : OnePoint ℂ ↦ (z, p.2))
            (contMDiff_id.prodMk contMDiff_const) β).val =
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          σ.val ∧
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun w : OnePoint ℂ ↦ (p.1, w))
            (contMDiff_const.prodMk contMDiff_id) β).val =
        integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          τ.val := by
  have hστ := (SmoothTwoForm.isClosed_prod_of_finrank_le Complex.finrank_real_complex.le
    Complex.finrank_real_complex.le σ τ).mem_closedForms
  have h := (rulingPeriods_mk p ⟨σ.prod τ, hστ⟩).symm.trans (rulingPeriods_mk_prod p σ τ hστ)
  rw [Prod.mk.injEq] at h
  rw [← h.1, ← h.2]
  exact sub_mem_exactForms_iff_integralTopForm_mpullback_eq p ⟨β, hβ.mem_closedForms⟩
    ⟨σ.prod τ, hστ⟩

/-- **A closed form equal to a split form along two ruling spheres is cohomologous to it.** If a
closed two-form `β` on `S² × S²` equals `σ ⊕ τ` at every point of the horizontal sphere `S² × {p.2}`
and of the vertical sphere `{p.1} × S²` through a point `p`, then `β - σ ⊕ τ` is exact: the two
forms have the same ruling periods. -/
theorem sub_prod_mem_exactForms_of_eq_on_ruling_spheres (p : OnePoint ℂ × OnePoint ℂ)
    {β : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} (hβ : β.IsClosed)
    (σ τ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ))
    (h₁ : ∀ z, β.val (z, p.2) = (σ.prod τ).val (z, p.2))
    (h₂ : ∀ w, β.val (p.1, w) = (σ.prod τ).val (p.1, w)) :
    β - σ.prod τ ∈ exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 := by
  have hω : (σ.prod τ).IsClosed := SmoothTwoForm.isClosed_prod
    (SmoothForm.isClosed_of_finrank_le Complex.finrank_real_complex.le σ)
    (SmoothForm.isClosed_of_finrank_le Complex.finrank_real_complex.le τ)
  have h := (sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq p hω σ τ).1
    (by simp only [sub_self, zero_mem])
  rw [sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq p hβ σ τ,
    SmoothForm.mpullback_eq_of_forall_apply_eq _ h₁,
    SmoothForm.mpullback_eq_of_forall_apply_eq _ h₂]
  exact h

/-- **A closed two-form on `S² × S²` is cohomologous to `ω_{a,b}` exactly when its ruling periods
are the areas `a` and `b`**: for the split form `ω_{a,b} = pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` of the
Fubini–Study form, `β - ω_{a,b}` is exact if and only if `β` has integral `a` over the horizontal
sphere `z ↦ (z, w₀)` and integral `b` over the vertical sphere `w ↦ (z₀, w)` through some, or any,
point `p = (z₀, w₀)`. -/
theorem sub_prod_smul_fubiniStudyForm_mem_exactForms_iff_integralTopForm_mpullback_eq
    (p : OnePoint ℂ × OnePoint ℂ)
    {β : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} (hβ : β.IsClosed)
    (a b : ℝ) :
    β - (a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm) ∈
        exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 ↔
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun z : OnePoint ℂ ↦ (z, p.2))
            (contMDiff_id.prodMk contMDiff_const) β).val = a ∧
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback (fun w : OnePoint ℂ ↦ (p.1, w))
            (contMDiff_const.prodMk contMDiff_id) β).val = b := by
  rw [sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq p hβ]
  simp [integralTopForm_smul, OnePoint.integralTopForm_fubiniStudyForm]

/-- **The pullback of a split form along a map preserving the ruling classes is cohomologous to
it.** Let `F : S² × S² → S² × S²` be smooth, and suppose that it carries the horizontal
sphere `z ↦ (z, w₀)` through `p = (z₀, w₀)` to a sphere whose components have degrees `(1, 0)`,
of class `A = [S² × pt]`, and the vertical sphere `w ↦ (z₀, w)` to one whose components have
degrees `(0, 1)`, of class `B = [pt × S²]`. Then `F^* (σ ⊕ τ) - σ ⊕ τ` is exact for any
two-forms `σ` and `τ` on `S²`, for instance for `ω_{a,b} = pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)`. -/
theorem mpullback_sub_prod_mem_exactForms (p : OnePoint ℂ × OnePoint ℂ)
    {F : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hF : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ F)
    (hA₁ : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (fun z ↦ (F (z, p.2)).1) = 1)
    (hA₂ : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (fun z ↦ (F (z, p.2)).2) = 0)
    (hB₁ : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (fun w ↦ (F (p.1, w)).1) = 0)
    (hB₂ : degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (fun w ↦ (F (p.1, w)).2) = 1)
    (σ τ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) :
    SmoothForm.mpullback F hF (σ.prod τ) - σ.prod τ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 := by
  -- Every two-form on `S²` is closed and compactly supported, `S²` being a compact surface.
  have hc (ρ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) :
      IsCompact (_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) ρ.val) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  have hcl (ρ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)) : ρ.IsClosed :=
    SmoothForm.isClosed_of_finrank_le Complex.finrank_real_complex.le ρ
  rw [sub_prod_mem_exactForms_iff_integralTopForm_mpullback_eq p
    ((SmoothTwoForm.isClosed_prod (hcl σ) (hcl τ)).mpullback F hF)]
  -- Each ruling period of `F^* (σ ⊕ τ)` is given by the degree formula for areas.
  set o := (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
  constructor <;>
    rw [SmoothForm.mpullback_mpullback,
      integralTopForm_mpullback_prod_eq_degree_mul_add_degree_mul o o o (hc σ) (hc τ)] <;>
    simp [Function.comp_def, hA₁, hA₂, hB₁, hB₂]

end TauCeti
