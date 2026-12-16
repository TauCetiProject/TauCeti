/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Arnold
import TauCeti.RingTheory.Grassmannian.Chart.Arnold
import TauCeti.RingTheory.Grassmannian.Chart.Isotropic

/-!
# Arnold charts on the isotropic Grassmannian

In a symplectic basis of rank `2d`, the `2^d` charts indexed by a choice of one vector from
each pair cover the Lagrangian Grassmannian. The cover works over any commutative ring.
More generally, two families give a cover of the isotropic Grassmannian of quotient rank
`d` if the first family is isotropic over the base ring `R` and the cross-pairing matrix
over `R` is diagonal with units on the diagonal.

There is also a section through all of the Arnold charts at once. In particular any two
of them meet when the base ring is nontrivial.

## Main results

* `Module.Grassmannian.iSup_preimage_opensRange_chartι_piecewise_eq_top` gives the cover.
* `Module.Grassmannian.exists_section_mem_chartι_piecewise_of_toMatrix_eq_J` constructs
  a single section that factors through every one of these opens.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {d : ℕ}
  {B : LinearMap.BilinForm R M}

open Classical in
/-- The charts given by choosing one vector from each pair cover the isotropic Grassmannian
of quotient rank `d` provided the first family is isotropic and the cross-pairing is diagonal
with unit diagonal entries. The ambient module need not be free or even finite. -/
theorem iSup_preimage_opensRange_chartι_piecewise_eq_top {e f : Fin d → M}
    (he : ∀ i j, B (e i) (e j) = 0) (hef : ∀ i j, i ≠ j → B (e i) (f j) = 0)
    (hpair : ∀ i, IsUnit (B (e i) (f i))) :
    (⨆ I : Set (Fin d), (schemeIsotropicLocus d B).subschemeι ⁻¹ᵁ
      (chartι R (I.piecewise e f)).opensRange) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
  let Z := (schemeIsotropicLocus d B).subscheme
  let K : Type u := IsLocalRing.ResidueField (Z.presheaf.stalk x)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective
    (Z.fromSpecResidueField x ≫ (schemeIsotropicLocus d B).subschemeι ≫ toSpec R M d)
  let alg : Algebra R K := φ.hom.toAlgebra
  let p := (schemeIsotropicLocusHomEquiv d B K).symm ⟨Z.fromSpecResidueField x, hφ.symm⟩
  let v : M → K ⊗[R] M := fun y ↦ (1 : K) ⊗ₜ[R] y
  have hv (y z) : B.baseChange K (v y) (v z) = algebraMap R K (B y z) :=
    B.baseChange_one_tmul_one_tmul y z
  obtain ⟨I, hI⟩ := LinearMap.BilinForm.exists_isCompl_span_piecewise
    (e := v ∘ e) (f := v ∘ f) p.property (by simp)
    (by intro i j; simp [hv, he]) (by intro i j hij; simp [hv, hef i j hij])
    (by intro i; simpa [hv] using ((hpair i).map (algebraMap R K)).ne_zero)
  have hp : toSchemeHom p.val =
      Z.fromSpecResidueField x ≫ (schemeIsotropicLocus d B).subschemeι :=
    toSchemeHom_schemeIsotropicLocusHomEquiv_symm_apply (A := K) B
      ⟨Z.fromSpecResidueField x, hφ.symm⟩
  have hpx : toSchemeHom p.val (default : Spec (.of K)) =
      (schemeIsotropicLocus d B).subschemeι x := by
    rw [hp]
    exact congrArg (schemeIsotropicLocus d B).subschemeι (Z.fromSpecResidueField_apply x _)
  refine ⟨I, ?_⟩
  rw [Scheme.Hom.mem_preimage, ← hpx, toSchemeHom_apply_mem_opensRange_chartι_iff,
    mem_chart_iff_sup_eq_top]
  have hvI : (fun i ↦ (1 : K) ⊗ₜ[R] I.piecewise e f i) = I.piecewise (v ∘ e) (v ∘ f) :=
    (Set.piecewise_op I e f (fun _ ↦ v)).symm
  rw [hvI]
  exact hI.sup_eq_top

open Classical in
/-- **Arnold chart cover over a commutative ring.** For a symplectic basis, the opens of
the Lagrangian Grassmannian given by transversality to the coordinate Lagrangians cover. -/
theorem iSup_preimage_opensRange_chartι_piecewise_eq_top_of_toMatrix_eq_J
    {b : Basis (Fin d ⊕ Fin d) R M} (hb : B.toMatrix b = Matrix.J (Fin d) R) :
    (⨆ I : Set (Fin d), (schemeIsotropicLocus d B).subschemeι ⁻¹ᵁ
      (chartι R (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr))).opensRange) = ⊤ := by
  obtain ⟨he, hef, hpair⟩ := LinearMap.BilinForm.coordinate_pairings_of_toMatrix_eq_J hb
  exact iSup_preimage_opensRange_chartι_piecewise_eq_top he hef hpair

open Classical in
/-- **All Arnold charts share a section.** The point spanned by the sums of paired basis
vectors works simultaneously for the whole cover, over any commutative base ring. -/
theorem exists_section_mem_chartι_piecewise_of_toMatrix_eq_J
    {b : Basis (Fin d ⊕ Fin d) R M} (hb : B.toMatrix b = Matrix.J (Fin d) R) :
    ∃ s : Spec (.of R) ⟶ (schemeIsotropicLocus d B).subscheme,
      s ≫ (schemeIsotropicLocus d B).subschemeι ≫ toSpec R M d = 𝟙 _ ∧
      ∀ I : Set (Fin d), s ⁻¹ᵁ ((schemeIsotropicLocus d B).subschemeι ⁻¹ᵁ
        (chartι R (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr))).opensRange) = ⊤ := by
  let N := ((chartBasisEquiv b R).symm (-1)).val
  have hN : N.isotropicLocus B = ⊥ := by
    refine (isotropicLocus_chartBasisEquiv_symm_eq_bot_iff b B _).mpr ?_
    intro i j
    simp [chartGraphVector_neg_one, ← LinearMap.BilinForm.toMatrix_apply, hb, Matrix.J]
  let s := schemeIsotropicLocusHomEquiv d B R ⟨N, (isotropicLocus_eq_bot_iff N B).mp hN⟩
  refine ⟨s.val, s.property.trans (Spec.map_id _), fun I ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  let v := I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr)
  let g := (chartHomEquiv R v R).symm ⟨N, chartBasisEquiv_symm_neg_one_mem_chart_piecewise b I⟩
  have hs : s.val ≫ (schemeIsotropicLocus d B).subschemeι = toSchemeHom N :=
    schemeIsotropicLocusHomEquiv_apply_comp_subschemeι B _
  have hg : toSchemeHom N = Spec.map (CommRingCat.ofHom (g : ChartAlgebra R v →+* R)) ≫
      chartι R v := by
    simpa only [g, Equiv.apply_symm_apply] using toSchemeHom_chartHomEquiv v g
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hs, hg,
    Scheme.Hom.comp_apply]
  exact Scheme.Hom.mem_opensRange.mpr ⟨_, rfl⟩

end Module.Grassmannian
