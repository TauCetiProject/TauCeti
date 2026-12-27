/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Holomorphic
public import Mathlib.Topology.Sheaves.Sheaf
import TauCeti.Geometry.Manifold.DifferentialForm.Gluing
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Geometry.Manifold.Complex.Compact

/-!
# Functoriality and degree zero of Dolbeault cohomology

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)` and let `F` be a complex normed space. The
Dolbeault cohomology `H^(p,q)_∂bar(M; F)`, `TauCeti.dolbeaultCohomology E M F p q`, is the
cohomology of the Dolbeault complex `TauCeti.dolbeaultComplex E M F p`, with the class map
`TauCeti.dolbeaultCohomology.mk` from the `∂bar`-closed forms of type `(p,q)`.

A holomorphic map of complex manifolds is a smooth map of the underlying real manifolds which is
pseudoholomorphic for their almost complex structures. Pullback along it preserves `∂bar`-closed
and `∂bar`-exact forms of type `(p,q)`, so it induces complex-linear maps on Dolbeault cohomology,
contravariantly functorial in the map. They are the maps induced on cohomology by the cochain
maps `TauCeti.dolbeaultComplex.map` of Dolbeault complexes. Continuous complex-linear coefficient
maps also induce maps on closed forms and cohomology, covariantly functorial in the coefficients
and commuting with holomorphic pullback.

In degree `q = 0` there are no `∂bar`-exact forms, so `H^(p,0)_∂bar(M; F)` is the space of
`∂bar`-closed forms of type `(p,0)`, the holomorphic `p`-forms. For `p = 0` these are the
holomorphic functions `M → F` when the model `E` is finite-dimensional and `F` is complete.

Holomorphic forms also form a sheaf in each degree. Their exterior derivative commutes with
restriction and squares to zero, giving the holomorphic de Rham complex of sheaves.

## Main declarations

* `TauCeti.Dolbeault.closedForms.mpullback`: pullback of `∂bar`-closed forms of type `(p,q)` along
  a holomorphic map, with `mpullback_id`, `mpullback_comp` and `mpullback_mem_exactForms`.
* `TauCeti.dolbeaultCohomology.map`: the map induced by a holomorphic map, with `map_mk`, `map_id`
  and `map_comp`.
* `TauCeti.dolbeaultComplex.homologyMap_map`: the map induced on cohomology by the cochain map
  `TauCeti.dolbeaultComplex.map` of a holomorphic map is `TauCeti.dolbeaultCohomology.map`.
* `TauCeti.Dolbeault.closedForms.mapCoeff`: coefficient change on closed forms, with identity,
  composition, exactness preservation and compatibility with pullback.
* `TauCeti.dolbeaultCohomology.mapCoeff`: induced coefficient change on cohomology, with
  `mapCoeff_mk`, `mapCoeff_id`, `mapCoeff_comp` and `map_mapCoeff`.
* `TauCeti.holomorphicFormD`: exterior differentiation of holomorphic forms.
* `TauCeti.holomorphicDeRhamComplex` and `TauCeti.holomorphicDeRhamSheafComplex`:
  the holomorphic de Rham complexes of forms and of sheaves.
* `TauCeti.dolbeaultCohomology.mkZeroEquiv`: `H^(p,0)_∂bar(M; F)` is the space of `∂bar`-closed
  forms of type `(p,0)`.
* `TauCeti.dolbeaultCohomology.zeroZeroEquiv`: `H^(0,0)_∂bar(M; F)` is the space of holomorphic
  functions `M → F`.
* `TauCeti.dolbeaultCohomology.zeroZeroEquivOfCompactSpace`: on a compact connected complex
  manifold, `H^(0,0)_∂bar(M; F)` is `F`, the space of constants.

## Implementation notes

The map induced by a holomorphic map descends pullback of closed forms along the surjective class
map with `LinearMap.liftOfSurjective`, as `TauCeti.deRhamCohomology.map` in
`TauCeti.Geometry.Manifold.DeRham.Map`. The comparison `TauCeti.dolbeaultComplex.homologyMap_map`
likewise follows `TauCeti.deRhamComplex.homologyMap_map` in the same file.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Chapter 0, §2.
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Holomorphic `p`-forms -/

namespace dolbeaultCohomology

/-- **`H^(p,0)` is the space of holomorphic `p`-forms.** The class map identifies the
`∂bar`-closed forms of type `(p,0)` with the Dolbeault cohomology `H^(p,0)_∂bar(M; F)`. -/
def mkZeroEquiv (p : ℕ) : closedForms E M F p 0 ≃ₗ[ℂ] dolbeaultCohomology E M F p 0 :=
  LinearEquiv.ofBijective (mk p 0)
    ⟨LinearMap.ker_eq_bot.1 <| by
      rw [ker_mk, exactForms_zero, Submodule.comap_bot, Submodule.ker_subtype],
      mk_surjective p 0⟩

/-- The identification of `H^(p,0)` with the `∂bar`-closed forms of type `(p,0)` is the class
map. -/
@[simp]
theorem mkZeroEquiv_apply (p : ℕ) (φ : closedForms E M F p 0) : mkZeroEquiv p φ = mk p 0 φ :=
  (rfl)

variable (E M F) in
/-- The `∂bar`-closed forms of type `(0,0)` are the smooth functions killed by `∂bar`. -/
private def closedFormsZeroZeroEquiv :
    closedForms E M F 0 0 ≃ₗ[ℂ] LinearMap.ker ((ofComplexManifold E M).delBar (F := F) (k := 0))
    where
  toFun φ := ⟨φ.val.val, (mem_closedForms 0 0 φ.val).1 φ.property⟩
  invFun φ := ⟨⟨φ.val, ((ofComplexManifold E M).mem_typeForms 0 0 φ.val).2
    (SmoothForm.isOfType_zero_zero φ.val _)⟩, (mem_closedForms 0 0 _).2 φ.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [FiniteDimensional ℂ E] [CompleteSpace F]

variable (E M F) in
/-- **`H^(0,0)` is the space of holomorphic functions.** On a complex manifold with
finite-dimensional model, the Dolbeault cohomology `H^(0,0)_∂bar(M; F)` is the space of holomorphic
functions `M → F`, the complex `C^∞` maps. -/
def zeroZeroEquiv : dolbeaultCohomology E M F 0 0 ≃ₗ[ℂ] C^∞⟮𝓘(ℂ, E), M; 𝓘(ℂ, F), F⟯ :=
  (mkZeroEquiv 0).symm ≪≫ₗ closedFormsZeroZeroEquiv E M F ≪≫ₗ kerDelBarZeroEquiv E M F

/-- The holomorphic function of the class of a `∂bar`-closed function is the function itself. -/
@[simp]
theorem zeroZeroEquiv_mk (φ : closedForms E M F 0 0) (x : M) :
    zeroZeroEquiv E M F (mk 0 0 φ) x = φ.val.val.val x 0 := by
  rw [zeroZeroEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← mkZeroEquiv_apply,
    LinearEquiv.symm_apply_apply, kerDelBarZeroEquiv_apply]
  rfl

section CompactSpace

variable [CompactSpace M] [PreconnectedSpace M] [Nonempty M]

variable (E M F) in
/-- **`H^(0,0)` of a compact connected complex manifold is the space of constants.** The
holomorphic functions on a compact connected complex manifold with finite-dimensional model are
constant, so evaluation identifies `H^(0,0)_∂bar(M; F)` with `F`. -/
def zeroZeroEquivOfCompactSpace : dolbeaultCohomology E M F 0 0 ≃ₗ[ℂ] F :=
  zeroZeroEquiv E M F ≪≫ₗ holomorphicEquivOfCompactSpace 𝓘(ℂ, E) M

/-- The constant corresponding to the class of a `∂bar`-closed function on a compact connected
complex manifold is the value of that function at any point. This is not a `simp` lemma, since the
point `x` is free on the right. -/
theorem zeroZeroEquivOfCompactSpace_mk (φ : closedForms E M F 0 0) (x : M) :
    zeroZeroEquivOfCompactSpace E M F (mk 0 0 φ) = φ.val.val.val x 0 := by
  rw [← zeroZeroEquiv_mk, zeroZeroEquivOfCompactSpace, LinearEquiv.trans_apply,
    holomorphicEquivOfCompactSpace_apply _ x]

/-- The class corresponding to a vector `c` is the class of the constant function `c`. -/
@[simp]
theorem zeroZeroEquiv_zeroZeroEquivOfCompactSpace_symm_apply (c : F) (x : M) :
    zeroZeroEquiv E M F ((zeroZeroEquivOfCompactSpace E M F).symm c) x = c := by
  rw [zeroZeroEquivOfCompactSpace, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply,
    holomorphicEquivOfCompactSpace_symm_apply]

end CompactSpace

end dolbeaultCohomology

/-! ### Functoriality -/

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℂ, E'') ∞ M'']

namespace Dolbeault.closedForms

/-- Pullback of `∂bar`-closed forms of type `(p,q)` along a holomorphic map `f`, given as a smooth
map of the underlying real manifolds whose differential is complex-linear. -/
def mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    closedForms E' M' F p q →ₗ[ℂ] closedForms E M F p q :=
  (mpullbackType hf hJ p q).restrict fun φ hφ ↦ by
    rw [mem_closedForms, coe_mpullbackType, ← mpullback_delBar _ hf hJ,
      (mem_closedForms p q φ).1 hφ, map_zero]

/-- The underlying smooth form of the pullback of a `∂bar`-closed form is its pullback. -/
@[simp]
theorem coe_mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) :
    (mpullback hf hJ p q φ).val.val = SmoothForm.mpullback f hf φ.val.val :=
  coe_mpullbackType hf hJ p q φ.val

/-- Pullback of `∂bar`-closed forms along the identity is the identity. -/
@[simp]
theorem mpullback_id (p q : ℕ) :
    mpullback (F := F) (f := id) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M))
      p q = LinearMap.id :=
  LinearMap.ext fun φ ↦ Subtype.ext <| LinearMap.congr_fun (mpullbackType_id _ p q) φ.val

/-- Pullback of `∂bar`-closed forms reverses composition. -/
theorem mpullback_comp {f : M → M'} {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    mpullback (F := F) (hg.comp hf) (hJ'.comp hJ) p q =
      mpullback hf hJ p q ∘ₗ mpullback hg hJ' p q :=
  LinearMap.ext fun φ ↦ Subtype.ext <|
    LinearMap.congr_fun (mpullbackType_comp hf hJ hg hJ' p q) φ.val

/-- Pullback along a holomorphic map preserves `∂bar`-exact forms. -/
theorem mpullback_mem_exactForms {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) (hφ : φ.val ∈ exactForms E' M' F p q) :
    (mpullback hf hJ p q φ).val ∈ exactForms E M F p q := by
  cases q with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ ⊢
    refine Subtype.ext ?_
    rw [coe_mpullback, hφ, Submodule.coe_zero, map_zero, Submodule.coe_zero]
  | succ q =>
    obtain ⟨ψ, hψ⟩ := (mem_exactForms_succ p q φ.val).1 hφ
    exact (mem_exactForms_succ p q _).2
      ⟨mpullbackType hf hJ p q ψ, by
        rw [coe_mpullbackType, ← mpullback_delBar _ hf hJ, hψ, coe_mpullback]⟩

end Dolbeault.closedForms

namespace dolbeaultCohomology

/-- Pullback followed by the class map kills the `∂bar`-exact forms. -/
private theorem ker_mk_le_ker_mk_comp_mpullback {f : M → M'}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    LinearMap.ker (mk (E := E') (M := M') (F := F) p q) ≤
      LinearMap.ker ((mk p q).comp (closedForms.mpullback hf hJ p q)) := by
  intro φ hφ
  rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
  rw [LinearMap.mem_ker, LinearMap.comp_apply, mk_eq_zero_iff]
  exact closedForms.mpullback_mem_exactForms hf hJ p q φ hφ

/-- The complex-linear map on Dolbeault cohomology induced by a holomorphic map `f`, given as a
smooth map of the underlying real manifolds whose differential is complex-linear: it pulls back
classes along `f`. -/
def map {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    dolbeaultCohomology E' M' F p q →ₗ[ℂ] dolbeaultCohomology E M F p q :=
  LinearMap.liftOfSurjective (M := closedForms E' M' F p q)
    (M₂ := dolbeaultCohomology E' M' F p q) (M₃ := dolbeaultCohomology E M F p q) (f := mk p q)
    (mk_surjective p q)
    ⟨(mk p q).comp (closedForms.mpullback hf hJ p q), ker_mk_le_ker_mk_comp_mpullback hf hJ p q⟩

/-- The map induced by a holomorphic map sends the class of a `∂bar`-closed form to the class of
its pullback. -/
@[simp]
theorem map_mk {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) :
    map hf hJ p q (mk p q φ) = mk p q (closedForms.mpullback hf hJ p q φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- The map on Dolbeault cohomology induced by the identity is the identity. -/
@[simp]
theorem map_id (p q : ℕ) :
    map (F := F) (f := id) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M)) p q =
      LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective p q c
  rw [map_mk, closedForms.mpullback_id, LinearMap.id_apply, LinearMap.id_apply]

/-- The maps on Dolbeault cohomology induced by holomorphic maps reverse composition. -/
theorem map_comp {f : M → M'} {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    map (F := F) (hg.comp hf) (hJ'.comp hJ) p q = map hf hJ p q ∘ₗ map hg hJ' p q := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective p q c
  rw [LinearMap.comp_apply, map_mk, map_mk, map_mk,
    closedForms.mpullback_comp hf hJ hg hJ', LinearMap.comp_apply]

end dolbeaultCohomology

end Pullback

/-! ### Coefficient functoriality -/

section Coefficients

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Dolbeault.closedForms

/-- Applying a continuous complex-linear map to the coefficients of a closed type form. -/
def mapCoeff (L : F →L[ℂ] G) (p q : ℕ) :
    closedForms E M F p q →ₗ[ℂ] closedForms E M G p q where
  toFun φ := ⟨⟨SmoothForm.mapCoeff (L.restrictScalars ℝ) φ.val.val,
    (ofComplexManifold E M).mapCoeff_mem_typeForms
      (fun _ _ ↦ L.map_smul _ _) φ.val.property⟩, by
      rw [mem_closedForms, ← mapCoeff_delBar _ (fun _ _ ↦ L.map_smul _ _),
        (mem_closedForms p q φ.val).1 φ.property, map_zero]⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| map_add _ _ _
  map_smul' c φ := Subtype.ext <| Subtype.ext <|
    SmoothForm.mapCoeff_smul_of_map_smul _ (fun _ ↦ L.map_smul c _) φ.val.val

/-- The underlying smooth form is obtained by applying the coefficient map pointwise. -/
@[simp]
theorem coe_mapCoeff (L : F →L[ℂ] G) (p q : ℕ) (φ : closedForms E M F p q) :
    (mapCoeff L p q φ).val.val = SmoothForm.mapCoeff (L.restrictScalars ℝ) φ.val.val := (rfl)

/-- The identity coefficient map fixes closed forms. -/
@[simp]
theorem mapCoeff_id (p q : ℕ) :
    mapCoeff (E := E) (M := M) (ContinuousLinearMap.id ℂ F) p q = LinearMap.id := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  apply Subtype.ext
  exact LinearMap.congr_fun SmoothForm.mapCoeff_id φ.val.val

/-- Coefficient changes on closed forms respect composition. -/
theorem mapCoeff_comp (L : F →L[ℂ] G) (K : G →L[ℂ] H) (p q : ℕ) :
    mapCoeff (E := E) (M := M) (K.comp L) p q =
      (mapCoeff K p q).comp (mapCoeff L p q) := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  apply Subtype.ext
  exact LinearMap.congr_fun
    (SmoothForm.mapCoeff_comp (K.restrictScalars ℝ) (L.restrictScalars ℝ)) φ.val.val

/-- Coefficient maps carry exact type forms to exact type forms. -/
theorem mapCoeff_mem_exactForms (L : F →L[ℂ] G) (p q : ℕ)
    (φ : closedForms E M F p q) (hφ : φ.val ∈ exactForms E M F p q) :
    (mapCoeff L p q φ).val ∈ exactForms E M G p q := by
  cases q with
  | zero =>
    have hzero : φ.val = 0 := by simpa using hφ
    have hφzero : φ = 0 := Subtype.ext hzero
    rw [hφzero, map_zero, Submodule.coe_zero]
    exact zero_mem _
  | succ q =>
    obtain ⟨ψ, hψ⟩ := (mem_exactForms_succ p q φ.val).1 hφ
    refine (mem_exactForms_succ p q _).2 ⟨⟨SmoothForm.mapCoeff (L.restrictScalars ℝ) ψ.val,
      (ofComplexManifold E M).mapCoeff_mem_typeForms
        (fun _ _ ↦ L.map_smul _ _) ψ.property⟩, ?_⟩
    rw [← mapCoeff_delBar _ (fun _ _ ↦ L.map_smul _ _), hψ, coe_mapCoeff]

end Dolbeault.closedForms

namespace dolbeaultCohomology

/-- The complex-linear map on Dolbeault cohomology induced by a continuous complex-linear
coefficient map. -/
def mapCoeff (L : F →L[ℂ] G) (p q : ℕ) :
    dolbeaultCohomology E M F p q →ₗ[ℂ] dolbeaultCohomology E M G p q :=
  LinearMap.liftOfSurjective (f := mk (E := E) (M := M) (F := F) p q)
    (mk_surjective p q) ⟨(mk p q).comp (closedForms.mapCoeff L p q), by
      intro φ hφ
      rw [LinearMap.mem_ker, LinearMap.comp_apply, mk_eq_zero_iff]
      exact closedForms.mapCoeff_mem_exactForms L p q φ ((mk_eq_zero_iff p q φ).1 hφ)⟩

/-- On a closed representative, the induced coefficient map is its pointwise coefficient map. -/
@[simp]
theorem mapCoeff_mk (L : F →L[ℂ] G) (p q : ℕ) (φ : closedForms E M F p q) :
    mapCoeff L p q (mk p q φ) = mk p q (closedForms.mapCoeff L p q φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- The identity coefficient map induces the identity on cohomology. -/
@[simp]
theorem mapCoeff_id (p q : ℕ) :
    mapCoeff (E := E) (M := M) (ContinuousLinearMap.id ℂ F) p q = LinearMap.id := by
  apply LinearMap.ext
  intro c
  obtain ⟨φ, rfl⟩ := mk_surjective p q c
  rw [mapCoeff_mk, closedForms.mapCoeff_id, LinearMap.id_apply, LinearMap.id_apply]

/-- Successive coefficient changes induce the coefficient change of the composite. -/
theorem mapCoeff_comp (L : F →L[ℂ] G) (K : G →L[ℂ] H) (p q : ℕ) :
    mapCoeff (E := E) (M := M) (K.comp L) p q =
      (mapCoeff K p q).comp (mapCoeff L p q) := by
  apply LinearMap.ext
  intro c
  obtain ⟨φ, rfl⟩ := mk_surjective p q c
  simp only [LinearMap.comp_apply, mapCoeff_mk, closedForms.mapCoeff_comp]

end dolbeaultCohomology

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
  (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)

/-- Coefficient change commutes with holomorphic pullback on closed type forms. -/
@[simp]
theorem Dolbeault.closedForms.mpullback_mapCoeff (L : F →L[ℂ] G) (p q : ℕ)
    (φ : closedForms E' M' F p q) :
    closedForms.mpullback hf hJ p q (closedForms.mapCoeff L p q φ) =
      closedForms.mapCoeff L p q (closedForms.mpullback hf hJ p q φ) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [closedForms.coe_mpullback, closedForms.coe_mapCoeff]
  exact SmoothForm.mpullback_mapCoeff (L.restrictScalars ℝ) f hf φ.val.val

/-- Coefficient change commutes with holomorphic pullback on Dolbeault cohomology. -/
@[simp]
theorem dolbeaultCohomology.map_mapCoeff (L : F →L[ℂ] G) (p q : ℕ)
    (c : dolbeaultCohomology E' M' F p q) :
    map hf hJ p q (mapCoeff L p q c) = mapCoeff L p q (map hf hJ p q c) := by
  obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective p q c
  simp only [dolbeaultCohomology.mapCoeff_mk, dolbeaultCohomology.map_mk,
    closedForms.mpullback_mapCoeff]

end Coefficients

/-! ### The cochain map of a holomorphic map on cohomology -/

section Complex

/-! The induced cochain maps compare complexes in one universe, so the model spaces share a
universe, as do the manifolds. -/

open CategoryTheory

universe u v

variable {E₁ E₂ E₃ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {M₁ M₂ M₃ : Type v} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) ∞ M₂]
  [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold 𝓘(ℂ, E₃) ∞ M₃]

namespace dolbeaultComplex

/-- The map induced on cohomology by the cochain map of a holomorphic map is pullback on
Dolbeault cohomology. -/
theorem homologyMap_map {f : M₁ → M₂} (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f)
    (p q : ℕ) :
    HomologicalComplex.homologyMap (map (F := F) hf hJ p) q =
      ModuleCat.ofHom (dolbeaultCohomology.map hf hJ p q) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective p q c
  rw [ModuleCat.hom_ofHom, dolbeaultCohomology.map_mk,
    dolbeaultCohomology.mk_eq_moduleCatHomologyClass,
    dolbeaultCohomology.mk_eq_moduleCatHomologyClass]
  exact HomologicalComplex.homologyMap_moduleCatHomologyClass _ _ _ (map hf hJ p) _ _
    (closedForms.mpullback hf hJ p q) (fun φ ↦ map_f_inv_apply hf hJ p q φ.val) φ

end dolbeaultComplex

end Complex

end TauCeti

open CategoryTheory

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Exterior differentiation of a holomorphic form. -/
def holomorphicFormD (p : ℕ) :
    closedForms E M ℂ p 0 →ₗ[ℂ] closedForms E M ℂ (p + 1) 0 where
  toFun φ := ⟨⟨(ofComplexManifold E M).del φ.val.val, by
    apply ((ofComplexManifold E M).mem_typeForms _ _ _).2
    simpa using ((ofComplexManifold E M).mem_typeForms p 0 _).1 φ.val.property |>.del⟩, by
    apply (mem_closedForms _ _ _).2
    change (ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ.val.val) = 0
    rw [delBar_del_ofComplexManifold, (mem_closedForms p 0 φ.val).1 φ.property,
      map_zero, neg_zero]⟩
  map_add' φ ψ := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (ofComplexManifold E M).del φ.val.val ψ.val.val
  map_smul' c φ := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (ofComplexManifold E M).del c φ.val.val

/-- The holomorphic differential agrees with the exterior derivative. -/
theorem holomorphicFormD_coe (p : ℕ) (φ : closedForms E M ℂ p 0) :
    ((holomorphicFormD p φ).val.val : SmoothForm 𝓘(ℝ, E) M ℂ (p + 1)) =
      mextDerivₗ 𝓘(ℝ, E) (p + 0) φ.val.val := by
  change (ofComplexManifold E M).del φ.val.val = _
  symm
  have hbar := (mem_closedForms p 0 φ.val).1 φ.property
  simpa only [hbar, add_zero] using
    (mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ.val.val)

@[simp]
theorem holomorphicFormD_comp (p : ℕ) :
    (holomorphicFormD (E := E) (M := M) (p + 1)).comp (holomorphicFormD p) = 0 := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  apply Subtype.ext
  exact del_del_ofComplexManifold φ.val.val

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']

/-- Holomorphic exterior differentiation commutes with pullback. -/
theorem holomorphicFormD_mpullback {f : M → M'}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (p : ℕ) (φ : closedForms E' M' ℂ p 0) :
    holomorphicFormD p (closedForms.mpullback hf hJ p 0 φ) =
      closedForms.mpullback hf hJ (p + 1) 0 (holomorphicFormD p φ) := by
  apply Subtype.ext
  apply Subtype.ext
  simpa only [holomorphicFormD, LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk,
    closedForms.coe_mpullback] using
    ((ofComplexManifold E M).mpullback_del hf hJ φ.val.val).symm

end TauCeti

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The holomorphic de Rham complex consists of holomorphic forms with exterior derivative. -/
def holomorphicDeRhamComplex : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of
    (fun p ↦ ModuleCat.of ℂ (closedForms E M ℂ p 0))
    (fun p ↦ ModuleCat.ofHom (holomorphicFormD p))
    (fun p ↦ ModuleCat.hom_ext (holomorphicFormD_comp p))

/-- The terms of the holomorphic de Rham complex are holomorphic forms. -/
def holomorphicDeRhamComplexXIso (p : ℕ) :
    (holomorphicDeRhamComplex (E := E) (M := M)).X p ≅
      ModuleCat.of ℂ (closedForms E M ℂ p 0) := Iso.refl _

/-- The differential of the holomorphic de Rham complex is exterior differentiation. -/
theorem holomorphicDeRhamComplex_d_apply (p : ℕ)
    (φ : (holomorphicDeRhamComplex (E := E) (M := M)).X p) :
    (holomorphicDeRhamComplex (E := E) (M := M)).d p (p + 1) φ =
      (holomorphicDeRhamComplexXIso (E := E) (M := M) (p + 1)).inv
        (holomorphicFormD p ((holomorphicDeRhamComplexXIso p).hom φ)) := by
  simp [holomorphicDeRhamComplex, holomorphicDeRhamComplexXIso, CochainComplex.of_d]
  rfl

end TauCeti

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault
open Opposite TopologicalSpace

universe u v

variable {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {M₁ M₂ : Type v} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) ∞ M₂]

/-- Holomorphic pullback as a map of de Rham complexes. -/
def holomorphicDeRhamComplex.map {f : M₁ → M₂}
    (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f) :
    holomorphicDeRhamComplex (E := E₂) (M := M₂) ⟶
      holomorphicDeRhamComplex (E := E₁) (M := M₁) :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (closedForms.mpullback hf hJ p 0)) fun p ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      holomorphicDeRhamComplex, CochainComplex.of_d]
    exact (holomorphicFormD_mpullback hf hJ p φ).symm

end TauCeti

namespace TauCeti

open CategoryTheory Opposite TopologicalSpace SmoothAlmostComplexStructure Dolbeault

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Holomorphic forms on open subsets of a complex manifold, with pullback restrictions. -/
def holomorphicFormsPresheaf (p : ℕ) :
    TopCat.Presheaf (ModuleCat.{max u v} ℂ) (TopCat.of M) where
  obj U := ModuleCat.of ℂ (closedForms E U.unop ℂ p 0)
  map f := ModuleCat.ofHom <| closedForms.mpullback (contMDiff_inclusion f.unop.le)
    (isPseudoholomorphic_ofComplexManifold_inclusion f.unop.le) p 0
  map_id U := by
    apply ModuleCat.hom_ext
    change closedForms.mpullback (f := id) contMDiff_id
      (isPseudoholomorphic_id (ofComplexManifold E (U.unop : Opens M))) p 0 = _
    exact closedForms.mpullback_id p 0
  map_comp f g := by
    apply ModuleCat.hom_ext
    change closedForms.mpullback (contMDiff_inclusion (leOfHom (g.unop ≫ f.unop)))
      (isPseudoholomorphic_ofComplexManifold_inclusion (leOfHom (g.unop ≫ f.unop))) p 0 =
      (closedForms.mpullback (contMDiff_inclusion g.unop.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion g.unop.le) p 0).comp
        (closedForms.mpullback (contMDiff_inclusion f.unop.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion f.unop.le) p 0)
    exact closedForms.mpullback_comp (contMDiff_inclusion g.unop.le)
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) g.unop.le)
      (contMDiff_inclusion f.unop.le)
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) f.unop.le) p 0

/-- Exterior differentiation is a morphism of presheaves of holomorphic forms. -/
def holomorphicFormsPresheafD (p : ℕ) :
    holomorphicFormsPresheaf (E := E) (M := M) p ⟶
      holomorphicFormsPresheaf (E := E) (M := M) (p + 1) where
  app U := ModuleCat.ofHom (holomorphicFormD (E := E) (M := U.unop) p)
  naturality U V h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change holomorphicFormD (E := E) (M := V.unop) p
      (closedForms.mpullback (contMDiff_inclusion h.unop.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h.unop.le) p 0 φ) =
      closedForms.mpullback (contMDiff_inclusion h.unop.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h.unop.le) (p + 1) 0
        (holomorphicFormD (E := E) (M := U.unop) p φ)
    exact holomorphicFormD_mpullback (contMDiff_inclusion h.unop.le)
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h.unop.le) p φ

@[simp]
theorem holomorphicFormsPresheafD_comp (p : ℕ) :
    (holomorphicFormsPresheafD (E := E) (M := M) p) ≫
      (holomorphicFormsPresheafD (E := E) (M := M) (p + 1)) = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact holomorphicFormD_comp p

end TauCeti

namespace TauCeti

open TopologicalSpace CategoryTheory Opposite
open SmoothAlmostComplexStructure Dolbeault

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem exists_closedForms_glue {ι : Type*} {p : ℕ} (U : ι → Opens M)
    (sf : ∀ i, closedForms E (U i) ℂ p 0)
    (hv : ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j),
      (sf i).val.val.val ⟨x, hi⟩ = (sf j).val.val.val ⟨x, hj⟩) :
    ∃ δ : closedForms E (↥(iSup U)) ℂ p 0, ∀ i,
      closedForms.mpullback (contMDiff_inclusion (le_iSup U i))
        (isPseudoholomorphic_ofComplexManifold_inclusion (le_iSup U i)) p 0 δ = sf i := by
  classical
  have hcov (x : ↥(iSup U)) : ∃ i, (x : M) ∈ U i := Opens.mem_iSup.mp x.property
  obtain ⟨β, hβ⟩ := SmoothForm.exists_glue_of_apply_eq (fun i ↦ le_iSup U i) hcov
    (fun i ↦ (sf i).val.val) hv
  have hbval (i : ι) (x : U i) :
      β.val (Opens.inclusion (le_iSup U i) x) = (sf i).val.val.val x := by
    have h := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) (U i) ℂ p ↦ φ.val x) (hβ i)
    simp only [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at h
    exact h
  have ht : β.IsOfType (ofComplexManifold E (↥(iSup U))) p 0 := by
    refine SmoothForm.isOfType_iff_forall.2 ⟨rfl, fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcov x
    have h := (((ofComplexManifold E (U i)).mem_typeForms p 0 _).1
      (sf i).val.property).apply (⟨x, hi⟩ : U i)
    rw [toEndomorphism_ofComplexManifold] at h ⊢
    rw [← hbval i ⟨x, hi⟩] at h
    exact h
  have hb : (ofComplexManifold E (↥(iSup U))).delBar β = 0 := by
    have hr (i : ι) :
        SmoothForm.mpullback (Opens.inclusion (le_iSup U i))
          (contMDiff_inclusion (le_iSup U i)) ((ofComplexManifold E (↥(iSup U))).delBar β) = 0 := by
      rw [SmoothAlmostComplexStructure.mpullback_delBar _ _
        (isPseudoholomorphic_ofComplexManifold_inclusion (le_iSup U i)), hβ i]
      exact (mem_closedForms p 0 (sf i).val).1 (sf i).property
    apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := hcov x
    have h := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) (U i) ℂ (p + 1) ↦
      φ.val (⟨x, hi⟩ : U i)) (hr i)
    simp only [SmoothForm.coe_mpullback, mpullback_inclusion_apply, ZeroMemClass.coe_zero,
      Pi.zero_apply] at h
    exact h
  let δ : closedForms E (↥(iSup U)) ℂ p 0 :=
    ⟨⟨β, ((ofComplexManifold E (↥(iSup U))).mem_typeForms p 0 β).2 ht⟩,
      (mem_closedForms _ _ _).2 hb⟩
  refine ⟨δ, fun i ↦ ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  simp only [closedForms.coe_mpullback]
  exact hβ i

/-- Holomorphic forms satisfy the sheaf condition for open covers. -/
theorem holomorphicFormsPresheaf_isSheaf (p : ℕ) :
    (holomorphicFormsPresheaf (E := E) (M := M) p).IsSheaf := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U sf hs
  change (∀ i : ι, ↥(closedForms E (U i) ℂ p 0)) at sf
  have hv (i j : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
      (sf i).val.val.val ⟨x, hi⟩ = (sf j).val.val.val ⟨x, hj⟩ := by
    have h := hs i j
    change
      closedForms.mpullback (contMDiff_inclusion (inf_le_left : U i ⊓ U j ≤ U i))
        (isPseudoholomorphic_ofComplexManifold_inclusion inf_le_left) p 0 (sf i) =
      closedForms.mpullback (contMDiff_inclusion (inf_le_right : U i ⊓ U j ≤ U j))
        (isPseudoholomorphic_ofComplexManifold_inclusion inf_le_right) p 0 (sf j) at h
    have h' := congrArg (fun φ : closedForms E (↥(U i ⊓ U j)) ℂ p 0 ↦ φ.val.val) h
    change (closedForms.mpullback (contMDiff_inclusion (inf_le_left : U i ⊓ U j ≤ U i))
        (isPseudoholomorphic_ofComplexManifold_inclusion inf_le_left) p 0 (sf i)).val.val =
      (closedForms.mpullback (contMDiff_inclusion (inf_le_right : U i ⊓ U j ≤ U j))
        (isPseudoholomorphic_ofComplexManifold_inclusion inf_le_right) p 0 (sf j)).val.val at h'
    rw [closedForms.coe_mpullback, closedForms.coe_mpullback] at h'
    have h'' := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) (↥(U i ⊓ U j)) ℂ p ↦
      φ.val (⟨x, hi, hj⟩ : ↥(U i ⊓ U j))) h'
    simp only [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at h''
    exact h''
  have hcov (x : ↥(iSup U)) : ∃ i, (x : M) ∈ U i := Opens.mem_iSup.mp x.property
  obtain ⟨δ, hd⟩ := exists_closedForms_glue U sf hv
  change ∃! δ : closedForms E (↥(iSup U)) ℂ p 0, ∀ i : ι,
    closedForms.mpullback (contMDiff_inclusion (le_iSup U i))
      (isPseudoholomorphic_ofComplexManifold_inclusion (le_iSup U i)) p 0 δ = sf i
  refine ⟨δ, hd, fun δ' hd' ↦ ?_⟩
  change ↥(closedForms E (↥(iSup U)) ℂ p 0) at δ'
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨i, hi⟩ := hcov x
  have h' := congrArg (fun φ : closedForms E (U i) ℂ p 0 ↦ φ.val.val)
    ((hd' i).trans (hd i).symm)
  change (closedForms.mpullback (contMDiff_inclusion (le_iSup U i))
    (isPseudoholomorphic_ofComplexManifold_inclusion (le_iSup U i)) p 0 δ').val.val =
    (closedForms.mpullback (contMDiff_inclusion (le_iSup U i))
    (isPseudoholomorphic_ofComplexManifold_inclusion (le_iSup U i)) p 0 δ).val.val at h'
  rw [closedForms.coe_mpullback, closedForms.coe_mpullback] at h'
  have h'' := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) (U i) ℂ p ↦ φ.val (⟨x, hi⟩ : U i)) h'
  simp only [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at h''
  exact h''

/-- The sheaf of holomorphic forms of degree `p`. -/
def holomorphicFormsSheaf (p : ℕ) : TopCat.Sheaf (ModuleCat.{max u v} ℂ) (TopCat.of M) :=
  ⟨holomorphicFormsPresheaf (E := E) (M := M) p, holomorphicFormsPresheaf_isSheaf p⟩

/-- Exterior differentiation as a morphism of sheaves of holomorphic forms. -/
def holomorphicFormsSheafD (p : ℕ) :
    holomorphicFormsSheaf (E := E) (M := M) p ⟶
      holomorphicFormsSheaf (E := E) (M := M) (p + 1) :=
  ⟨holomorphicFormsPresheafD (E := E) (M := M) p⟩

/-- Sections of the degree-`p` sheaf over `U` are the holomorphic `p`-forms on `U`. -/
def holomorphicFormsSheafSectionsIso (p : ℕ) (U : Opens M) :
    (holomorphicFormsSheaf (E := E) (M := M) p).presheaf.obj (op U) ≅
      ModuleCat.of ℂ (closedForms E U ℂ p 0) := Iso.refl _

/-- Restriction of sections is pullback along the inclusion of open subsets. -/
theorem holomorphicFormsSheaf_restrict (p : ℕ) {U V : Opens M} (h : V ≤ U) :
    (holomorphicFormsSheafSectionsIso (E := E) p U).inv ≫
      (holomorphicFormsSheaf (E := E) (M := M) p).presheaf.map (homOfLE h).op ≫
        (holomorphicFormsSheafSectionsIso (E := E) p V).hom =
      ModuleCat.ofHom (closedForms.mpullback (contMDiff_inclusion h)
        (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h) p 0) := by
  simp [holomorphicFormsSheafSectionsIso, holomorphicFormsSheaf, holomorphicFormsPresheaf]

/-- The sheaf differential acts on sections by holomorphic exterior differentiation. -/
theorem holomorphicFormsSheafD_app (p : ℕ) (U : Opens M) :
    (holomorphicFormsSheafSectionsIso (E := E) p U).inv ≫
      (holomorphicFormsSheafD (E := E) (M := M) p).hom.app (op U) ≫
        (holomorphicFormsSheafSectionsIso (E := E) (p + 1) U).hom =
      ModuleCat.ofHom (holomorphicFormD (E := E) (M := U) p) := by
  change 𝟙 (ModuleCat.of ℂ (closedForms E U ℂ p 0)) ≫
    ModuleCat.ofHom (holomorphicFormD (E := E) (M := U) p) ≫
      𝟙 (ModuleCat.of ℂ (closedForms E U ℂ (p + 1) 0)) = _
  simp only [Category.id_comp, Category.comp_id]

@[simp]
theorem holomorphicFormsSheafD_comp (p : ℕ) :
    (holomorphicFormsSheafD (E := E) (M := M) p) ≫
      (holomorphicFormsSheafD (E := E) (M := M) (p + 1)) = 0 := by
  apply Sheaf.hom_ext
  exact holomorphicFormsPresheafD_comp (E := E) (M := M) p

/-- The holomorphic de Rham complex of sheaves, with differential exterior differentiation. -/
def holomorphicDeRhamSheafComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{max u v} ℂ) (TopCat.of M)) ℕ :=
  CochainComplex.of (holomorphicFormsSheaf (E := E) (M := M))
    (holomorphicFormsSheafD (E := E) (M := M)) (holomorphicFormsSheafD_comp (E := E) (M := M))

/-- The terms of the holomorphic de Rham sheaf complex are the sheaves of holomorphic forms. -/
def holomorphicDeRhamSheafComplexXIso (p : ℕ) :
    (holomorphicDeRhamSheafComplex (E := E) (M := M)).X p ≅
      holomorphicFormsSheaf (E := E) (M := M) p := Iso.refl _

/-- The differential of the holomorphic de Rham sheaf complex is exterior differentiation. -/
theorem holomorphicDeRhamSheafComplex_d (p : ℕ) :
    (holomorphicDeRhamSheafComplex (E := E) (M := M)).d p (p + 1) =
      (holomorphicDeRhamSheafComplexXIso (E := E) (M := M) p).hom ≫
        holomorphicFormsSheafD (E := E) (M := M) p ≫
          (holomorphicDeRhamSheafComplexXIso (E := E) (M := M) (p + 1)).inv := by
  simp [holomorphicDeRhamSheafComplex, holomorphicDeRhamSheafComplexXIso, CochainComplex.of_d]

end TauCeti
