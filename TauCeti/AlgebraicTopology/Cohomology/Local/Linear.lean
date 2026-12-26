/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Holomorphic

/-!
# Linear coordinate changes on local cohomology

An invertible real linear map acts on `Hⁿ(E, E ∖ {0}; R, N)` by the sign of its
determinant. Here the chain coefficient module `R` is projective, while the cochain
coefficient module `N` is arbitrary. The formula holds in every degree, including
for a zero-dimensional space.

In particular, orientation-preserving linear changes of coordinates fix every local
cohomology class, whereas orientation-reversing ones negate it. So two continuous linear
isomorphisms `f f' : V ≃ E` pull a class of `Hⁿ(E, E ∖ {0})` back to classes that differ by the
sign of the determinant of `f⁻¹ ≫ f'`
(`ContinuousLinearEquiv.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`). This is
the transition formula needed to compare the local fibre generators of an oriented Thom class. In
odd dimension the antipodal map `x ↦ -x` therefore acts by `-1`
(`TauCeti.singularCohomologyMap_neg_complZeroPairIso_hom`).

Read through a continuous linear equivalence `f : V ≃L[ℝ] E`, a class of `Hᵈ(V, V ∖ {0}; K)`
generates it exactly when its Kronecker pairing with the image under `f⁻¹` of a generator of
`H_d(E, E ∖ {0}; K)` is a unit
(`ContinuousLinearEquiv.span_singularCohomology_compl_zero_eq_top_iff`).

The proof uses the determinant action on local homology in
`TauCeti.singularHomologyMap_continuousLinearMap_compl_zero` and the relative
Kronecker equivalence in `TauCeti.singularCohomologyComplSingletonKroneckerEquiv`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Section 10 (oriented fibre
  generators of Thom classes).
* A. Hatcher, *Algebraic Topology*, Sections 3.1 and 3.3 (universal coefficients and
  local orientations).
-/

public noncomputable section

open CategoryTheory Module Set Topology Filter

universe w

namespace TauCeti

variable {k : Type*} [CommRing k] (R N : ModuleCat.{w} k) [Module.Projective k R]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An invertible real linear map acts on local cohomology at zero by the sign of its
determinant, with arbitrary cochain coefficients and projective chain coefficients. -/
theorem singularCohomologyMap_continuousLinearMap_compl_zero (f : E →L[ℝ] E)
    (hf : Set.MapsTo f ({0}ᶜ : Set E) {0}ᶜ) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
        (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.ofClass f)) hf) n =
      (SignType.sign f.det : ℤ) • 𝟙 _ := by
  have hx : (0 : E) ∈ (OpenPartialHomeomorph.refl E).source := by simp
  apply ModuleCat.hom_ext
  ext α
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_id,
    LinearMap.id_apply]
  apply (singularCohomologyComplSingletonKroneckerEquiv R N
    (OpenPartialHomeomorph.refl E) hx n).injective
  rw [singularCohomologyComplSingletonKroneckerEquiv_apply,
    singularCohomologyComplSingletonKroneckerEquiv_apply]
  rw [TopPair.singularKronecker_naturality,
    singularHomologyMap_continuousLinearMap_compl_zero]
  simp

variable {R N} in
/-- **Two linear isomorphisms onto `E` read local cohomology classes up to a sign.** For continuous
linear equivalences `f f' : V ≃L[ℝ] E`, pulling a class of `Hⁿ(E, E ∖ {0}; R, N)` back along `f'`
gives its pull-back along `f` multiplied by the sign of the determinant of `f⁻¹ ≫ f'`. -/
theorem _root_.ContinuousLinearEquiv.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul
    {V : Type w} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V] (f f' : V ≃L[ℝ] E) (n : ℕ)
    (c : (TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E)).singularCohomology R k N n) :
    TopPair.singularCohomologyMap f'.complZeroPairIso.hom n c =
      (SignType.sign ((f.symm.trans f' : E ≃L[ℝ] E) : E →L[ℝ] E).det : ℤ) •
        TopPair.singularCohomologyMap f.complZeroPairIso.hom n c := by
  set A := f.symm.trans f'
  have hA : Set.MapsTo (A : E →L[ℝ] E) ({0}ᶜ : Set E) {0}ᶜ := A.mapsTo_compl_zero
  -- `f'` is `f` followed by the automorphism `A = f⁻¹ ≫ f'` of `E`, which acts by its sign.
  have hcomp : f'.complZeroPairIso.hom =
      f.complZeroPairIso.hom ≫
        TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.ofClass ((A : E →L[ℝ] E)))) hA := by
    have h : f' = f.trans A := by ext; simp [A]
    rw [h, ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom]
    exact congrArg _ (ContinuousLinearEquiv.complZeroPairIso_hom _)
  rw [hcomp, TopPair.singularCohomologyMap_comp,
    singularCohomologyMap_continuousLinearMap_compl_zero, Preadditive.zsmul_comp, Category.id_comp]
  exact congr($(ModuleCat.hom_zsmul _ _) c)

/-- **The antipodal map acts by `-1` in odd dimension.** For `E` of odd finite dimension, `x ↦ -x`
acts as `-1` on `Hᵈ(E, E ∖ {0}; R, N)` in every degree `d`, by the sign of
`det (-1) = (-1) ^ finrank E = -1`. -/
@[simp]
theorem singularCohomologyMap_neg_complZeroPairIso_hom (d : ℕ) (hodd : Odd (finrank ℝ E)) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
      (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).complZeroPairIso.hom d = -𝟙 _ := by
  have hdet : ((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E).det = -1 := by
    have hneg : (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (-1 : ℝ) • LinearMap.id := by
      ext; simp
    rw [ContinuousLinearMap.det, hneg, LinearMap.det_smul, LinearMap.det_id, mul_one,
      hodd.neg_one_pow]
  have hf : Set.MapsTo ((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E) ({0}ᶜ : Set E)
      {0}ᶜ :=
    (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).mapsTo_compl_zero
  have hneg : (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).complZeroPairIso.hom =
      TopPair.ofSubsetMap
        (TopCat.ofHom
            (ContinuousMap.ofClass (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E)))) hf :=
    ContinuousLinearEquiv.complZeroPairIso_hom _
  -- The determinant-sign action.
  have hact : TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
      (TopPair.ofSubsetMap
        (TopCat.ofHom
            (ContinuousMap.ofClass (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E)))) hf)
      d = -𝟙 _ := by
    refine (singularCohomologyMap_continuousLinearMap_compl_zero R N _ hf d).trans ?_
    simp [hdet]
  rw [hneg, hact]

/-- **Generators of local cohomology read through a linear isomorphism.** For a continuous linear
equivalence `f : V ≃L[ℝ] E` onto a real normed space of dimension `d` and a generator `y` of
`H_d(E, E ∖ {0}; K)`, a class of `Hᵈ(V, V ∖ {0}; K)` generates it exactly when its Kronecker
pairing with the class `f⁻¹_* y` is a unit. -/
theorem _root_.ContinuousLinearEquiv.span_singularCohomology_compl_zero_eq_top_iff
    {K : Type w} [CommRing K] {V : Type w} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    (f : V ≃L[ℝ] E)
    {y : ((TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E)).singularHomology (ModuleCat.of K K)
      (finrank ℝ E) : ModuleCat.{w} K)} (hy : Submodule.span K {y} = ⊤)
    (c : (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ E)) :
    Submodule.span K {c} = ⊤ ↔
      IsUnit (((TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularKronecker K
        (finrank ℝ E) c).hom (TopPair.singularHomologyMap f.complZeroPairIso.inv (ModuleCat.of K K)
          (finrank ℝ E) y)) := by
  -- Read `c` on `(E, E ∖ {0})` through `f`.
  let Φ : (TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ E) ≃ₗ[K]
      (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ E) :=
    (TopPair.singularCohomologyMapIso (ModuleCat.of K K) K (ModuleCat.of K K)
      f.complZeroPairIso (finrank ℝ E)).toLinearEquiv
  rw [← Φ.apply_symm_apply c, Φ.span_singleton_apply_eq_top_iff,
    span_singularCohomology_complSingleton_eq_top_iff (OpenPartialHomeomorph.refl E)
      (Set.mem_univ 0) hy, Φ.apply_symm_apply, Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply,
    Iso.symm_hom, TopPair.singularCohomologyMapIso_inv, TopPair.singularKronecker_naturality,
    ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Under a holomorphic change of coordinates preserving the zero-normal plane, pullback
on the normal slice agrees with restriction to the slice for projective chain coefficients.
The neighborhood contains no other zero of the normal component. This is the local chart
comparison for classes of the normal model. -/
theorem
  _root_.OpenPartialHomeomorph.singularCohomologyMap_normalSlice_eq_singularCohomologyMap_subtypeVal
    {E E' N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup N]
    [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    (e : OpenPartialHomeomorph (E × N) (E' × N)) (a : E) (R M : ModuleCat ℤ)
    [Module.Projective ℤ R]
    {U : Set N} (hU : U ∈ 𝓝 0) (ha : (a, 0) ∈ e.source)
    (hplane : ∀ᶠ p in 𝓝 (a, (0 : N)), (e p).2 = 0 ↔ p.2 = 0)
    (hslice : ∀ y ∈ U, (e (a, y)).2 = 0 → y = 0)
    (he : DifferentiableAt ℂ e (a, 0)) (hei : DifferentiableAt ℂ e.symm (e (a, 0)))
    (g : C(U, N)) (hg : ∀ y : U, g y = (e (a, y)).2) (d : ℕ) :
    let u : U := ⟨0, mem_of_mem_nhds hU⟩
    let hg' : g ⁻¹' ({0} : Set _) ⊆ {u} := fun y hy =>
      Subtype.ext (hslice y y.property ((hg y).symm.trans hy))
    let hi' : (ContinuousMap.subtypeVal U) ⁻¹' ({0} : Set _) ⊆ {u} := fun _ hy =>
      Subtype.ext hy
    TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := M)
      (TopPair.ofSubsetMap (X := TopCat.of U) (Y := TopCat.of N)
        (B := ({u}ᶜ : Set U)) (B' := ({0}ᶜ : Set N)) (TopCat.ofHom g)
        (fun _ hy hz => hy (hg' hz))) d =
    TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (X := TopCat.of U) (Y := TopCat.of N)
        (B := ({u}ᶜ : Set U)) (B' := ({0}ᶜ : Set N))
        (TopCat.ofHom (ContinuousMap.subtypeVal U)) (fun _ hy hz => hy (hi' hz))) d := by
  dsimp only
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  have (j : ℕ) := projective_singularHomology_complSingleton_subtypeVal R
    (OpenPartialHomeomorph.refl N) (OpenPartialHomeomorph.mem_refl_source _) hU j
  apply ((TopPair.ofSubset (X := TopCat.of U)
    ({(⟨0, mem_of_mem_nhds hU⟩ : U)}ᶜ : Set U)).singularKronecker_bijective_of_projective_homology
      R M _).1
  rw [TopPair.singularKronecker_naturality, TopPair.singularKronecker_naturality]
  have h := e.localHomologyMap_normalSlice_eq_localHomologyMap_subtypeVal a
    R hU ha hplane hslice he hei g hg d
  rw [localHomologyMap_def, localHomologyMap_def] at h
  exact congrArg (· ≫ (TopPair.ofSubset (X := TopCat.of N)
    ({0}ᶜ : Set _)).singularKronecker ℤ _ α) h

end TauCeti
