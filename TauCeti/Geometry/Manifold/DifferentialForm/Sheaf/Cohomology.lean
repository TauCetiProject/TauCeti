/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Sheaf.Functoriality
public import TauCeti.Geometry.Manifold.DifferentialForm.Sheaf.Module
public import TauCeti.Topology.Sheaves.Cohomology.Comap
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The class of a closed form in sheaf cohomology

Let `M` be a smooth manifold, possibly with boundary or corners, and `F` a real Banach space. The
sheaves of smooth `F`-valued forms on `M` resolve the constant sheaf `F`, so a closed smooth
`F`-valued `n`-form on `M` has a class in the cohomology `Hⁿ(M, F)` of the constant sheaf
(`TauCeti.SmoothForm.sheafClass`).

If `M` is finite-dimensional, Hausdorff and `σ`-compact, the sheaves of forms have no cohomology in
positive degrees. Then every class in `Hⁿ(M, F)` is the class of a closed form, and the class of a
form is zero exactly when the form is zero, if `n = 0`, or exact, if `n > 0`. So `Hⁿ(M, F)` is the
space of closed forms modulo exact forms. For `F = ℝ` and `F = ℂ` this is the de Rham theorem of
`TauCeti.Geometry.Manifold.DeRham.SheafCohomology`.

The class is natural. Pulling a form back along a smooth map `f : M → N` corresponds to the map
`f^* : Hⁿ(N, F) → Hⁿ(M, F)` on sheaf cohomology, and applying a continuous linear map
`L : F →L[ℝ] G` to the values of a form corresponds to the map `Hⁿ(M, F) → Hⁿ(M, G)` induced by `L`.
In particular scalars acting on `F` are compatible with their action on the constant sheaf.

## Main declarations

* `TauCeti.SmoothForm.sheafClass`: the class in `Hⁿ(M, F)` of a closed form.
* `TauCeti.SmoothForm.equiv₀_sheafClass_ofFunction_const`: in degree zero, the class of a constant.
* `TauCeti.SmoothForm.sheafClass_surjective`, `TauCeti.SmoothForm.sheafClass_zero_eq_zero_iff`,
  `TauCeti.SmoothForm.sheafClass_succ_eq_zero_iff`: every class is the class of a closed form, and
  the forms of class zero.
* `TauCeti.SmoothForm.sheafClassEquiv`: a family of quotients of the closed forms by the exact ones
  is the cohomology of the constant sheaf.
* `TauCeti.SmoothForm.sheafClass_mpullback`, `TauCeti.SmoothForm.sheafClass_mapCoeff`,
  `TauCeti.SmoothForm.sheafClass_smul`: naturality in smooth maps and in the coefficients.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Sections 8 and 14.
* Frank W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer, 1983, Chapter 5, §5.28–5.36.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

universe u

namespace TauCeti

namespace SmoothForm

/-! ### The class of a closed form -/

section Class

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M F : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Instance search finds these two instances. They are variables because they occur in the type of
-- `Sheaf.H`, and Lean abstracts compound proof terms in the bodies of definitions but not in their
-- types; the kernel is slow to compare the two forms.
variable [HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u})]
  [CompleteSpace F]

/-- **The class of a closed form in sheaf cohomology.** A closed smooth `n`-form on a smooth
manifold `M`, with values in a real Banach space `F`, has a class in the cohomology `Hⁿ(M, F)` of
the constant sheaf, through the de Rham resolution `0 ⟶ F ⟶ Ω⁰(-; F) ⟶ Ω¹(-; F) ⟶ ⋯`. -/
def sheafClass (n : ℕ) :
    LinearMap.ker (mextDerivₗ I n : SmoothForm I M F n →ₗ[ℝ] SmoothForm I M F (n + 1)) →+
      Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of F)) n :=
  AddMonoidHom.mk' (fun φ ↦ (Sheaf.cohomologyPresheafObjIsoH _ n isTerminalTop).hom
      (Sheaf.H'.resolutionClass (smoothDeRhamSheafComplex.augmentation I M F)
        (smoothDeRhamSheafComplex.augmentation_comp_d I M F)
        (smoothDeRhamSheafComplex.exact_augmentation_d I M F)
        (exactAt_smoothDeRhamSheafComplex_succ I M F) ⊤
        ((smoothDeRhamSheafComplex.globalSectionsEquiv I M F n).symm φ.val)
        ((smoothDeRhamSheafComplex.d_hom_app_globalSectionsEquiv_symm_eq_zero_iff I M F).2
          φ.property)))
    fun φ ψ ↦ by
      rw [← map_add, ← Sheaf.H'.resolutionClass_add]
      congr 2
      exact map_add _ φ.val ψ.val

/-- The class of a closed form `φ` is the class `CategoryTheory.Sheaf.H'.resolutionClass` of the
global section of the de Rham resolution given by `φ`. -/
theorem sheafClass_apply (n : ℕ)
    (φ : LinearMap.ker (mextDerivₗ I n : SmoothForm I M F n →ₗ[ℝ] SmoothForm I M F (n + 1))) :
    sheafClass I M F n φ = (Sheaf.cohomologyPresheafObjIsoH _ n isTerminalTop).hom
      (Sheaf.H'.resolutionClass (smoothDeRhamSheafComplex.augmentation I M F)
        (smoothDeRhamSheafComplex.augmentation_comp_d I M F)
        (smoothDeRhamSheafComplex.exact_augmentation_d I M F)
        (exactAt_smoothDeRhamSheafComplex_succ I M F) ⊤
        ((smoothDeRhamSheafComplex.globalSectionsEquiv I M F n).symm φ.val)
        ((smoothDeRhamSheafComplex.d_hom_app_globalSectionsEquiv_symm_eq_zero_iff I M F).2
          φ.property)) :=
  (rfl)

/-- The class in `H⁰(M, F)` of the constant `0`-form `c` corresponds to the constant section `c` of
the constant sheaf. -/
@[simp]
theorem equiv₀_sheafClass_ofFunction_const (c : F) :
    Sheaf.H.equiv₀ _ isTerminalTop (sheafClass I M F 0
        ⟨ofFunction (ContMDiffMap.const c), mextDerivₗ_ofFunction_const I c⟩) =
      (toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((Functor.const _).obj (AddCommGrpCat.of F))).app (op ⊤) c := by
  rw [sheafClass_apply, Sheaf.H.equiv₀_cohomologyPresheafObjIsoH_hom_apply]
  refine Sheaf.H'.cohomologyZeroSectionsEquiv_resolutionClass _ _ _ _ _ _ _ ?_
  rw [smoothDeRhamSheafComplex.augmentation_eq]
  refine (smoothFormSheaf.ofConstantSheaf_hom_app_toSheafify_app I M F (op ⊤) c).trans ?_
  rw [smoothDeRhamSheafComplex.globalSectionsEquiv_symm_eq,
    smoothFormSheaf.globalSectionsEquiv_symm_apply]
  have h : mpullback (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtypeVal
      (ofFunction (I := I) (ContMDiffMap.const c)) = ofFunction (ContMDiffMap.const c) := by
    ext x v
    simp
  exact h.symm

/-- A closed `0`-form has zero class in `H⁰(M, F)` exactly when it is zero. -/
@[simp]
theorem sheafClass_zero_eq_zero_iff
    (φ : LinearMap.ker (mextDerivₗ I 0 : SmoothForm I M F 0 →ₗ[ℝ] SmoothForm I M F (0 + 1))) :
    sheafClass I M F 0 φ = 0 ↔ φ.val = 0 := by
  rw [sheafClass_apply, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).injective,
    Sheaf.H'.resolutionClass_zero_eq_zero_iff, EmbeddingLike.map_eq_zero_iff]

/-! ### Naturality -/

variable {F} {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **The class of a closed form is natural in the coefficients**: applying a continuous linear map
`L : F →L[ℝ] G` to the values of a closed form corresponds to the map `Hⁿ(M, F) → Hⁿ(M, G)` induced
by `L` on constant sheaves. -/
theorem sheafClass_mapCoeff (L : F →L[ℝ] G) {n : ℕ} {φ : SmoothForm I M F n}
    (hφ : mextDerivₗ I n φ = 0) :
    sheafClass I M G n ⟨mapCoeff L φ, by
        rw [LinearMap.mem_ker, mextDerivₗ_mapCoeff, hφ, map_zero]⟩ =
      Sheaf.H.map ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).map
        (AddCommGrpCat.ofHom (L : F →+ G))) n (sheafClass I M F n ⟨φ, hφ⟩) := by
  rw [sheafClass_apply, sheafClass_apply]
  have h := Sheaf.H'.cohomologyPresheafFunctor_map_app_resolutionClass
    (smoothDeRhamSheafComplex.augmentation I M F)
    (smoothDeRhamSheafComplex.augmentation_comp_d I M F)
    (smoothDeRhamSheafComplex.exact_augmentation_d I M F)
    (exactAt_smoothDeRhamSheafComplex_succ I M F) ⊤
    (smoothDeRhamSheafComplex.augmentation I M G)
    (smoothDeRhamSheafComplex.augmentation_comp_d I M G)
    (smoothDeRhamSheafComplex.exact_augmentation_d I M G)
    (exactAt_smoothDeRhamSheafComplex_succ I M G)
    (smoothDeRhamSheafComplex.augmentation_comp_mapCoeff_f I M L)
    ((smoothDeRhamSheafComplex.globalSectionsEquiv I M F n).symm φ)
    ((smoothDeRhamSheafComplex.d_hom_app_globalSectionsEquiv_symm_eq_zero_iff I M F).2 hφ)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    ((Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology (TopCat.of M)) n
      isTerminalTop).hom.naturality _) _)
  refine congrArg _ (Eq.trans ?_ h.symm)
  congr 1
  exact (smoothDeRhamSheafComplex.mapCoeff_f_hom_app_globalSectionsEquiv_symm I M L n φ).symm

/-- **The class of a closed form and scalars**: multiplying the values of a closed form by a scalar
`c`, for instance a complex number if `F = ℂ`, corresponds to the map on `Hⁿ(M, F)` induced by
multiplication by `c` on the constant sheaf. -/
theorem sheafClass_smul {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass ℝ S F] (c : S) {n : ℕ} {φ : SmoothForm I M F n} (hφ : mextDerivₗ I n φ = 0) :
    sheafClass I M F n ⟨c • φ, by
        rw [LinearMap.mem_ker, smul_eq_mapCoeff, mextDerivₗ_mapCoeff, hφ, map_zero]⟩ =
      Sheaf.H.map ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).map
        (AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom F c))) n (sheafClass I M F n ⟨φ, hφ⟩) := by
  have hc : ((c • ContinuousLinearMap.id ℝ F : F →L[ℝ] F) : F →+ F) =
      DistribSMul.toAddMonoidHom F c :=
    AddMonoidHom.ext fun x ↦ by simp
  have h := sheafClass_mapCoeff I M (c • ContinuousLinearMap.id ℝ F) hφ
  simp only [← smul_eq_mapCoeff, hc] at h
  exact h

end Class

section Pullback

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M F : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {E' : Type u} {H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- **The class of a closed form is natural in smooth maps**: pulling a closed form on `N` back
along a smooth map `f : M → N` corresponds to the pullback `f^* : Hⁿ(N, F) → Hⁿ(M, F)` on the
cohomology of constant sheaves. -/
theorem sheafClass_mpullback {f : M → N} (hf : ContMDiff I I' ∞ f) {n : ℕ}
    {φ : SmoothForm I' N F n} (hφ : mextDerivₗ I' n φ = 0) :
    sheafClass I M F n ⟨mpullback f hf φ, by
        rw [LinearMap.mem_ker, mextDerivₗ_mpullback, hφ, map_zero]⟩ =
      (TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComap
        ((TopCat.ofHom ⟨f, hf.continuous⟩).constantSheafComap (AddCommGrpCat.of F)) n
        (sheafClass I' N F n ⟨φ, hφ⟩) := by
  rw [sheafClass_apply, sheafClass_apply]
  have h := TopCat.Hom.cohomologyComap_resolutionClass (TopCat.ofHom ⟨f, hf.continuous⟩)
    (smoothDeRhamSheafComplex.augmentation I' N F)
    (smoothDeRhamSheafComplex.augmentation_comp_d I' N F)
    (smoothDeRhamSheafComplex.exact_augmentation_d I' N F)
    (exactAt_smoothDeRhamSheafComplex_succ I' N F)
    (smoothDeRhamSheafComplex.augmentation I M F)
    (smoothDeRhamSheafComplex.augmentation_comp_d I M F)
    (smoothDeRhamSheafComplex.exact_augmentation_d I M F)
    (exactAt_smoothDeRhamSheafComplex_succ I M F)
    (smoothDeRhamSheafComplex.comap F hf)
    (smoothDeRhamSheafComplex.augmentation_comp_comap_f F hf)
    ((smoothDeRhamSheafComplex.globalSectionsEquiv I' N F n).symm φ)
    ((smoothDeRhamSheafComplex.d_hom_app_globalSectionsEquiv_symm_eq_zero_iff I' N F).2 hφ)
  refine Eq.trans ?_ h.symm
  congr 2
  exact (smoothDeRhamSheafComplex.comap_f_hom_app_globalSectionsEquiv_symm F hf n φ).symm

end Pullback

/-! ### Every class comes from a form -/

section Comparison

variable {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M F : Type) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The terms of the de Rham complex of sheaves have no cohomology in positive degrees. -/
private theorem subsingleton_H'_smoothDeRhamSheafComplex_X (j k : ℕ) :
    Subsingleton (((smoothDeRhamSheafComplex I M F).X j).H' (k + 1) (⊤ : Opens (TopCat.of M))) :=
  TopCat.Sheaf.IsFine.subsingleton_H'_top_of_pos (F := smoothFormSheaf I M F j) (k + 1) k.succ_pos

variable [CompleteSpace F]
  [HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})]

/-- **Every class in `Hⁿ(M, F)` is the class of a closed form**, on a finite-dimensional, Hausdorff
and `σ`-compact smooth manifold `M`. -/
theorem sheafClass_surjective (n : ℕ) : Function.Surjective (sheafClass I M F n) := by
  intro x
  let e := (Sheaf.cohomologyPresheafObjIsoH ((constantSheaf (Opens.grothendieckTopology
    (TopCat.of M)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of F)) n isTerminalTop)
  obtain ⟨s, hs, hx⟩ := Sheaf.H'.resolutionClass_surjective
    (smoothDeRhamSheafComplex.augmentation I M F)
    (smoothDeRhamSheafComplex.augmentation_comp_d I M F)
    (smoothDeRhamSheafComplex.exact_augmentation_d I M F)
    (exactAt_smoothDeRhamSheafComplex_succ I M F) ⊤
    (subsingleton_H'_smoothDeRhamSheafComplex_X I M F) (e.inv x)
  obtain ⟨φ, rfl⟩ := (smoothDeRhamSheafComplex.globalSectionsEquiv I M F n).symm.surjective s
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · exact (smoothDeRhamSheafComplex.d_hom_app_globalSectionsEquiv_symm_eq_zero_iff I M F).1 hs
  · rw [sheafClass_apply]
    exact (congrArg e.hom hx).trans (e.inv_hom_id_apply x)

/-- **A closed form of positive degree has zero class in `Hⁿ⁺¹(M, F)` exactly when it is exact**, on
a finite-dimensional, Hausdorff and `σ`-compact smooth manifold `M`. -/
@[simp]
theorem sheafClass_succ_eq_zero_iff {n : ℕ} (φ : LinearMap.ker
      (mextDerivₗ I (n + 1) : SmoothForm I M F (n + 1) →ₗ[ℝ] SmoothForm I M F (n + 1 + 1))) :
    sheafClass I M F (n + 1) φ = 0 ↔ ∃ ψ : SmoothForm I M F n, mextDerivₗ I n ψ = φ.val := by
  rw [sheafClass_apply, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).injective,
    Sheaf.H'.resolutionClass_succ_eq_zero_iff _ _ _ _ _
      (subsingleton_H'_smoothDeRhamSheafComplex_X I M F),
    (smoothDeRhamSheafComplex.globalSectionsEquiv I M F n).symm.surjective.exists]
  exact exists_congr fun ψ ↦ (Eq.congr_left
    (smoothDeRhamSheafComplex.d_hom_app_globalSectionsEquiv_symm I M F n ψ)).trans
      (EmbeddingLike.apply_eq_iff_eq _)

section Equiv

-- The closed forms are given as a family `Z` of subgroups, since the closed real forms are a real
-- and the closed complex-valued forms a complex subspace.
variable {S : ℕ → Type*} [∀ n, SetLike (S n) (SmoothForm I M F n)]
  [∀ n, AddSubgroupClass (S n) (SmoothForm I M F n)] {Z : ∀ n, S n}
  (hZ : ∀ n φ, φ ∈ Z n ↔ mextDerivₗ I n φ = 0) {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
  (c : ∀ n, Z n →+ A n) (hc : ∀ n, Function.Surjective (c n))
  (hc₀ : ∀ φ, c 0 φ = 0 ↔ (φ : SmoothForm I M F 0) = 0)
  (hc₁ : ∀ n φ, c (n + 1) φ = 0 ↔ ∃ ψ : SmoothForm I M F n, mextDerivₗ I n ψ = φ)

/-- The class in sheaf cohomology, on a subgroup `Z n` consisting of the closed forms. -/
private def sheafClassOfMem (n : ℕ) : Z n →+
    Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of F)) n :=
  (sheafClass I M F n).comp <| AddMonoidHom.mk' (fun φ ↦ ⟨φ, (hZ n φ).1 φ.property⟩)
    fun _ _ ↦ Subtype.ext <| by simp only [AddMemClass.coe_add]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem sheafClassOfMem_apply (n : ℕ) (φ : Z n) :
    sheafClassOfMem I M F hZ n φ = sheafClass I M F n ⟨φ, (hZ n φ).1 φ.property⟩ :=
  rfl

private theorem sheafClassOfMem_surjective (n : ℕ) :
    Function.Surjective (sheafClassOfMem I M F hZ n) := fun x ↦ by
  obtain ⟨φ, rfl⟩ := sheafClass_surjective I M F n x
  exact ⟨⟨φ.val, (hZ n _).2 φ.property⟩, sheafClassOfMem_apply I M F hZ n _⟩

/-- **The de Rham theorem for coefficients in a real Banach space `F`.** Let `Z n` be the group of
closed `F`-valued `n`-forms, and let `c n` be surjective additive maps from `Z n` to groups `A n`,
such that the forms of class zero are the exact ones, that is, only zero if `n = 0`. Then
`A n ≃ Hⁿ(M, F)`, on a finite-dimensional, Hausdorff and `σ`-compact smooth manifold `M`. The
equivalence sends `c n φ` to the class `TauCeti.SmoothForm.sheafClass` of `φ`. -/
def sheafClassEquiv (n : ℕ) : A n ≃+
    Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of F)) n :=
  ((c n).toIntLinearMap.equivOfSurjectiveOfKerEq (sheafClassOfMem I M F hZ n).toIntLinearMap (hc n)
    (sheafClassOfMem_surjective I M F hZ n) <| Submodule.ext fun φ ↦ by
      rw [LinearMap.mem_ker, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
        AddMonoidHom.coe_toIntLinearMap, sheafClassOfMem_apply]
      cases n with
      | zero => rw [hc₀, sheafClass_zero_eq_zero_iff]
      | succ n => rw [hc₁, sheafClass_succ_eq_zero_iff]).toAddEquiv

/-- `TauCeti.SmoothForm.sheafClassEquiv` sends the class `c n φ` of a closed form `φ` to its class
in sheaf cohomology. -/
@[simp]
theorem sheafClassEquiv_apply (n : ℕ) (φ : Z n) :
    sheafClassEquiv I M F hZ c hc hc₀ hc₁ n (c n φ) =
      sheafClass I M F n ⟨φ, (hZ n φ).1 φ.property⟩ := by
  rw [← sheafClassOfMem_apply I M F hZ]
  exact LinearMap.equivOfSurjectiveOfKerEq_apply (c n).toIntLinearMap
    (sheafClassOfMem I M F hZ n).toIntLinearMap (hc n) _ _ φ

/-- The inverse of `TauCeti.SmoothForm.sheafClassEquiv` sends the class of a closed form `φ` in
sheaf cohomology to `c n φ`. -/
@[simp]
theorem sheafClassEquiv_symm_sheafClass (n : ℕ)
    (φ : LinearMap.ker (mextDerivₗ I n : SmoothForm I M F n →ₗ[ℝ] SmoothForm I M F (n + 1))) :
    (sheafClassEquiv I M F hZ c hc hc₀ hc₁ n).symm (sheafClass I M F n φ) =
      c n ⟨φ.val, (hZ n _).2 φ.property⟩ := by
  rw [AddEquiv.symm_apply_eq, sheafClassEquiv_apply]

end Equiv

end Comparison

end SmoothForm

end TauCeti
