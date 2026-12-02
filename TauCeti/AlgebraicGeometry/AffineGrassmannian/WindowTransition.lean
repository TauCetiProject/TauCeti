/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Map
public import TauCeti.AlgebraicGeometry.Grassmannian.Comap
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.CoefficientWindow

import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Closed transitions between stable coefficient windows

Enlarging the symmetric Laurent window from `[-N,N)` to `[-N-1,N+1)` sends a
quotient kernel to its inverse image in `[-N,N+1)`, followed by inclusion in the
larger window. The quotient rank increases by the coefficient rank `n`.
The image consists of kernels containing the top degree and contained in the
middle plus top degrees. All constructions use arbitrary commutative coefficient
algebras, including nonreduced ones. The stable transition composes
`LinearMap.grassmannianStableComap` and `LinearMap.grassmannianStableMap`, using
the projection, inclusion and splitting of the native coefficient-window flag.

The windows are the native Hahn-module lattice quotients with their coefficientwise
scalar action and truncated multiplication by `X`. No Laurent-series algebra
instance is used. The underlying flag splits as coefficient modules, without an
invariant complement.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  §1.1, for the finite lattice charts and their closed transitions.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Module.Grassmannian
open TauCeti.HahnModule

namespace TauCeti.AffineGrassmannian

section CoefficientMaps

variable (R : Type u) [Ring R] (n N : ℕ)

/-- The upper projection from the middle plus top degrees to the old window. -/
noncomputable abbrev windowTransitionProjection :
    latticeQuotient R (Fin n → R) (-(N : ℤ)) ((N : ℤ) + 1) →ₗ[R]
      latticeQuotient R (Fin n → R) (-(N : ℤ)) N :=
  latticeQuotientProjection R (Fin n → R) _ (by omega)

/-- The coefficient-linear section of the upper projection. It need not intertwine shifts. -/
noncomputable def windowTransitionSection :
    latticeQuotient R (Fin n → R) (-(N : ℤ)) N →ₗ[R]
      latticeQuotient R (Fin n → R) (-(N : ℤ)) ((N : ℤ) + 1) :=
  (latticeQuotientSplit R (Fin n → R)
    (by omega : -(N : ℤ) ≤ N) (by omega : (N : ℤ) ≤ N + 1)).symm.toLinearMap ∘ₗ
      LinearMap.inl R _ _

/-- The coefficient section is a right inverse of the window projection. -/
@[simp]
theorem windowTransitionProjection_comp_section :
    windowTransitionProjection R n N ∘ₗ windowTransitionSection R n N = LinearMap.id := by
  apply LinearMap.ext
  intro q
  simp only [windowTransitionSection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.inl_apply, LinearMap.id_apply, windowTransitionProjection]
  rw [← latticeQuotientSplit_fst R (Fin n → R) (by omega : -(N : ℤ) ≤ N),
    LinearEquiv.apply_symm_apply]

/-- The inclusion of the middle plus top degrees in the next symmetric window. -/
noncomputable abbrev windowTransitionInclusion :
    latticeQuotient R (Fin n → R) (-(N : ℤ)) ((N : ℤ) + 1) →ₗ[R]
      latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1) :=
  latticeQuotientInclusion R (Fin n → R) (by omega) _

end CoefficientMaps

variable (R : Type u) [CommRing R] (n N : ℕ)

/-- The fixed rank-`n` quotient imposing containment in the middle plus top degrees. -/
noncomputable def windowTransitionUpperPoint :
    G(n, latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1); R) :=
  ofSurjective ((latticeQuotientInclusionCokerFinEquiv R N n).toLinearMap ∘ₗ
    (LinearMap.range (windowTransitionInclusion R n N)).mkQ)
    ((latticeQuotientInclusionCokerFinEquiv R N n).surjective.comp (Submodule.mkQ_surjective _))
    (Module.rankAtStalk_fin_fun n)

/-- The fixed quotient kernel is precisely the middle plus top degrees. -/
@[simp]
theorem windowTransitionUpperPoint_toSubmodule :
    (windowTransitionUpperPoint R n N).toSubmodule =
      LinearMap.range (windowTransitionInclusion R n N) := by
  simp [windowTransitionUpperPoint, LinearEquiv.ker_comp]

end TauCeti.AffineGrassmannian

namespace Module.Grassmannian

open TauCeti.AffineGrassmannian

variable {R : Type u} [CommRing R] {n N r : ℕ}
variable {A : Type u} [CommRing A] [Algebra R A]

/-- Enlarge a coefficient window by taking the inverse image and then the image of its kernel. -/
noncomputable def windowTransition
    (S : G(r, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A)) :
    G(r + n, A ⊗[R] latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1); A) :=
  (S.comap ((windowTransitionProjection R n N).baseChange A)
    ((windowTransitionProjection R n N).baseChange_surjective A
      (latticeQuotientProjection_surjective R (Fin n → R) _ _))).mapOfInjectiveBaseChange
    (windowTransitionInclusion R n N)
    (latticeQuotientInclusion_injective R (Fin n → R) _ _)
    (windowTransitionUpperPoint R n N) (windowTransitionUpperPoint_toSubmodule R n N)

/-- The transitioned kernel is the image of the inverse image of the old kernel. -/
@[simp]
theorem toSubmodule_windowTransition
    (S : G(r, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A)) :
    S.windowTransition.toSubmodule =
      (S.toSubmodule.comap ((windowTransitionProjection R n N).baseChange A)).map
        ((windowTransitionInclusion R n N).baseChange A) := by
  rw [windowTransition, toSubmodule_mapOfInjectiveBaseChange, toSubmodule_comap]

/-- Enlarging the window preserves and reflects truncated-shift invariance. -/
theorem windowTransition_mem_invtSubmodule_iff
    (S : G(r, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A)) :
    S.windowTransition.toSubmodule ∈ Module.End.invtSubmodule
        ((latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1)).baseChange A) ↔
      S.toSubmodule ∈ Module.End.invtSubmodule
        ((latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N).baseChange A) := by
  rw [windowTransition, mapOfInjectiveBaseChange_mem_invtSubmodule_iff _ _ _ _ _ _ _
    (latticeQuotientInclusion_comp_shift R (Fin n → R) (by omega)),
    ← stableLocus_eq_bot_iff, stableLocus_comap _ _
      (latticeQuotientProjection_surjective R (Fin n → R) _ _) _ _
      (latticeQuotientProjection_comp_shift R (Fin n → R) (by omega)), stableLocus_eq_bot_iff]

end Module.Grassmannian

namespace TauCeti.AffineGrassmannian

variable (R : Type u) [CommRing R] (n N : ℕ)

variable (r : ℕ)

/-- Enlarge the coefficient window, adding the top degree to the kernel and increasing the
quotient rank by `n`. This is the composite of the two incidence immersions. -/
noncomputable def grassmannianWindowTransition :
    scheme R (latticeQuotient R (Fin n → R) (-(N : ℤ)) N) r ⟶
      scheme R (latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1)) (r + n) :=
  (windowTransitionProjection R n N).grassmannianComap
      (latticeQuotientProjection_surjective R (Fin n → R) _ _) r ≫
    (windowTransitionInclusion R n N).grassmannianMap
      (latticeQuotientInclusion_injective R (Fin n → R) _ _) (windowTransitionUpperPoint R n N)
      (windowTransitionUpperPoint_toSubmodule R n N) r

/-- Enlarging a coefficient window is a closed immersion. -/
instance isClosedImmersion_grassmannianWindowTransition :
    IsClosedImmersion (grassmannianWindowTransition R n N r) := by
  unfold grassmannianWindowTransition
  infer_instance

/-- The window transition preserves the structure map to the base ring. -/
@[reassoc (attr := simp)]
theorem grassmannianWindowTransition_toSpec :
    grassmannianWindowTransition R n N r ≫
        toSpec R (latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1)) (r + n) =
      toSpec R (latticeQuotient R (Fin n → R) (-(N : ℤ)) N) r := by
  simp [grassmannianWindowTransition]

/-- The transition pulls back the stability equations exactly, over nonreduced bases as well. -/
theorem comap_grassmannianWindowTransition_schemeStableLocus :
    (schemeStableLocus (r + n)
      (latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1))).comap
        (grassmannianWindowTransition R n N r) =
      schemeStableLocus r (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N) := by
  rw [grassmannianWindowTransition, Scheme.IdealSheafData.comap_comp,
    LinearMap.comap_grassmannianMap_schemeStableLocus _ _ _ _ _ _ _
      (latticeQuotientInclusion_comp_shift R (Fin n → R) (by omega)),
    LinearMap.comap_grassmannianComap_schemeStableLocus _ _ _ _ _
      (latticeQuotientProjection_comp_shift R (Fin n → R) (by omega))]

/-- The closed transition between the truncated-shift-stable quotient Grassmannians. -/
noncomputable def grassmannianStableWindowTransition :
    (schemeStableLocus r
      (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)).subscheme ⟶
    (schemeStableLocus (r + n)
      (latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1))).subscheme :=
  (windowTransitionProjection R n N).grassmannianStableComap
      (latticeQuotientProjection_surjective R (Fin n → R) _ _) r _ _
      (latticeQuotientProjection_comp_shift R (Fin n → R) (by omega)) ≫
    (windowTransitionInclusion R n N).grassmannianStableMap
      (latticeQuotientInclusion_injective R (Fin n → R) _ _) (windowTransitionUpperPoint R n N)
      (windowTransitionUpperPoint_toSubmodule R n N) r _ _
      (latticeQuotientInclusion_comp_shift R (Fin n → R) (by omega))

/-- The stable window transition is a closed immersion. -/
instance isClosedImmersion_grassmannianStableWindowTransition :
    IsClosedImmersion (grassmannianStableWindowTransition R n N r) := by
  unfold grassmannianStableWindowTransition
  infer_instance

/-- The stable window transition lies over the ambient window transition. -/
@[reassoc (attr := simp)]
theorem grassmannianStableWindowTransition_comp_subschemeι :
    grassmannianStableWindowTransition R n N r ≫
        (schemeStableLocus (r + n)
          (latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1))).subschemeι =
      (schemeStableLocus r
        (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)).subschemeι ≫
          grassmannianWindowTransition R n N r := by
  simp [grassmannianStableWindowTransition, grassmannianWindowTransition]

/-- On affine points the transition takes the inverse image and then the image of the kernel. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_comp_grassmannianWindowTransition
    {A : Type u} [CommRing A] [Algebra R A]
    (S : G(r, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A)) :
    toSchemeHom S ≫ grassmannianWindowTransition R n N r =
      toSchemeHom S.windowTransition := by
  simp [grassmannianWindowTransition, Module.Grassmannian.windowTransition]

/-- On stable affine points the transition enlarges the invariant kernel. -/
@[reassoc (attr := simp)]
theorem schemeStableLocusHomEquiv_apply_comp_grassmannianStableWindowTransition
    {A : Type u} [CommRing A] [Algebra R A]
    (S : {S : G(r, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A) //
      S.toSubmodule ∈ Module.End.invtSubmodule
        ((latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N).baseChange A)}) :
    (schemeStableLocusHomEquiv r _ A S).val ≫ grassmannianStableWindowTransition R n N r =
      (schemeStableLocusHomEquiv (r + n) _ A
        ⟨S.val.windowTransition,
          S.val.windowTransition_mem_invtSubmodule_iff.mpr S.property⟩).val := by
  apply (cancel_mono (schemeStableLocus (r + n)
    (latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1))).subschemeι).1
  simp only [Category.assoc, grassmannianStableWindowTransition_comp_subschemeι,
    schemeStableLocusHomEquiv_apply_comp_subschemeι_assoc,
    schemeStableLocusHomEquiv_apply_comp_subschemeι,
    toSchemeHom_comp_grassmannianWindowTransition]

/-- Over every coefficient algebra, the scheme image is exactly the two incidence conditions:
the kernel contains the top degree and lies in the middle plus top degrees. -/
theorem exists_comp_grassmannianWindowTransition_eq_iff
    {A : Type u} [CommRing A] [Algebra R A]
    (T : G(r + n, A ⊗[R]
      latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1); A)) :
    (∃ c : Spec (.of A) ⟶ scheme R
      (latticeQuotient R (Fin n → R) (-(N : ℤ)) N) r,
      c ≫ grassmannianWindowTransition R n N r = toSchemeHom T) ↔
    ((LinearMap.ker (windowTransitionProjection R n N)).baseChange A).map
        ((windowTransitionInclusion R n N).baseChange A) ≤ T.toSubmodule ∧
      T.toSubmodule ≤ ((windowTransitionUpperPoint R n N).baseChange A).toSubmodule := by
  let f := windowTransitionProjection R n N
  let i := windowTransitionInclusion R n N
  have hf : Function.Surjective f :=
    latticeQuotientProjection_surjective R (Fin n → R) _ _
  have hi : Function.Injective i :=
    latticeQuotientInclusion_injective R (Fin n → R) _ _
  let P := windowTransitionUpperPoint R n N
  have hP := windowTransitionUpperPoint_toSubmodule R n N
  constructor
  · rintro ⟨c, hc⟩
    have hcR := congrArg (fun h ↦ h ≫ toSpec R _ (r + n)) hc
    simp only [Category.assoc, grassmannianWindowTransition_toSpec, toSchemeHom_toSpec] at hcR
    obtain ⟨S, rfl⟩ := exists_toSchemeHom_eq c hcR
    rw [toSchemeHom_comp_grassmannianWindowTransition] at hc
    have he := toSchemeHom_injective hc
    subst T
    refine ⟨?_, ?_⟩
    · rw [toSubmodule_windowTransition,
        ← LinearMap.ker_baseChange_of_surjective A f hf]
      exact Submodule.map_mono (by
        simpa only [toSubmodule_comap] using
          S.ker_le_comap (f.baseChange A) (f.baseChange_surjective A hf))
    · rw [toSubmodule_windowTransition,
        toSubmodule_baseChange_eq_range _ _ hP]
      exact LinearMap.map_le_range
  · rintro ⟨hbottom, htop⟩
    let U := (mapEquivOfInjectiveBaseChange r i hi P hP A).symm ⟨T, htop⟩
    have hU : LinearMap.ker (f.baseChange A) ≤ U.toSubmodule := by
      rw [toSubmodule_mapEquivOfInjectiveBaseChange_symm_apply,
        LinearMap.ker_baseChange_of_surjective A f hf]
      exact Submodule.map_le_iff_le_comap.mp hbottom
    refine ⟨toSchemeHom (U.descend (f.baseChange A) (f.baseChange_surjective A hf) hU), ?_⟩
    rw [toSchemeHom_comp_grassmannianWindowTransition, Module.Grassmannian.windowTransition,
      comap_descend]
    simpa only [mapEquivOfInjectiveBaseChange_apply_val] using
      congrArg (fun x ↦ toSchemeHom x.val)
        ((mapEquivOfInjectiveBaseChange r i hi P hP A).apply_symm_apply ⟨T, htop⟩)

/-- The square relating the stable and ambient transitions is cartesian. -/
theorem isPullback_grassmannianStableWindowTransition :
    IsPullback (grassmannianStableWindowTransition R n N r)
      (schemeStableLocus r
        (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)).subschemeι
      (schemeStableLocus (r + n)
        (latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1))).subschemeι
      (grassmannianWindowTransition R n N r) := by
  exact (LinearMap.isPullback_grassmannianStableComap _ _ _ _ _
    (latticeQuotientProjection_comp_shift R (Fin n → R) (by omega))).paste_horiz
      (LinearMap.isPullback_grassmannianStableMap _ _ _ _ _ _ _
        (latticeQuotientInclusion_comp_shift R (Fin n → R) (by omega)))

/-- The two incidence conditions characterize the stable scheme image on arbitrary
coefficient algebras, with no flatness or reducedness hypothesis. -/
theorem exists_comp_grassmannianStableWindowTransition_eq_iff
    {A : Type u} [CommRing A] [Algebra R A]
    (T : {T : G(r + n, A ⊗[R]
      latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1); A) //
      T.toSubmodule ∈ Module.End.invtSubmodule
        ((latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1)).baseChange A)}) :
    (∃ c : Spec (.of A) ⟶ (schemeStableLocus r
      (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)).subscheme,
      c ≫ grassmannianStableWindowTransition R n N r =
        (schemeStableLocusHomEquiv (r + n) _ A T).val) ↔
    ((LinearMap.ker (windowTransitionProjection R n N)).baseChange A).map
        ((windowTransitionInclusion R n N).baseChange A) ≤ T.val.toSubmodule ∧
      T.val.toSubmodule ≤ ((windowTransitionUpperPoint R n N).baseChange A).toSubmodule := by
  rw [← exists_comp_grassmannianWindowTransition_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ≫ (schemeStableLocus r
      (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)).subschemeι, ?_⟩
    rw [Category.assoc, ← grassmannianStableWindowTransition_comp_subschemeι,
      ← Category.assoc, hc, schemeStableLocusHomEquiv_apply_comp_subschemeι]
  · rintro ⟨c, hc⟩
    let h := isPullback_grassmannianStableWindowTransition R n N r
    refine ⟨h.lift (schemeStableLocusHomEquiv (r + n) _ A T).val c ?_, ?_⟩
    · simpa only [schemeStableLocusHomEquiv_apply_comp_subschemeι] using hc.symm
    · exact h.lift_fst _ _ _

/-- In the coefficient splitting, the new kernel is the old kernel plus the top degree.
The section in this formula is coefficient-linear, not shift-equivariant. -/
theorem toSubmodule_windowTransition_eq_sup
    {A : Type u} [CommRing A] [Algebra R A]
    (S : G(r, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A)) :
    S.windowTransition.toSubmodule =
      (S.toSubmodule.map ((windowTransitionSection R n N).baseChange A)).map
          ((windowTransitionInclusion R n N).baseChange A) ⊔
        ((LinearMap.ker (windowTransitionProjection R n N)).baseChange A).map
          ((windowTransitionInclusion R n N).baseChange A) := by
  have hfsA : (windowTransitionProjection R n N).baseChange A ∘ₗ
      (windowTransitionSection R n N).baseChange A = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, windowTransitionProjection_comp_section,
      LinearMap.baseChange_id]
  have hs : (S.toSubmodule.map ((windowTransitionSection R n N).baseChange A)).map
      ((windowTransitionProjection R n N).baseChange A) = S.toSubmodule := by
    rw [← Submodule.map_comp, hfsA, Submodule.map_id]
  have h := Submodule.comap_map_eq ((windowTransitionProjection R n N).baseChange A)
    (S.toSubmodule.map ((windowTransitionSection R n N).baseChange A))
  rw [hs, LinearMap.ker_baseChange_of_surjective A _
    (latticeQuotientProjection_surjective R (Fin n → R) _ _)] at h
  rw [toSubmodule_windowTransition, h, Submodule.map_sup]

/-- With zero coefficient rank the stable window transition is an isomorphism.
The admissible quotient rank is then zero. -/
instance isIso_grassmannianStableWindowTransition_zero :
    IsIso (grassmannianStableWindowTransition R 0 N 0) := by
  have h := grassmannianWindowTransition_toSpec R 0 N 0
  simp only [Nat.add_zero] at h
  have : IsIso (grassmannianWindowTransition R 0 N 0) := IsIso.of_isIso_fac_right h
  exact (isPullback_grassmannianStableWindowTransition R 0 N 0).isIso_fst_of_isIso

end TauCeti.AffineGrassmannian
