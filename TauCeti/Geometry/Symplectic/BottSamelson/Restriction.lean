/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Symplectic.BottSamelson.Ambient
public import TauCeti.Geometry.Symplectic.BottSamelson.Submanifold
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# The symplectic form of the word `121` Bott–Samelson variety

The Bott–Samelson variety of the word `121`,

`X = {(L₁, P, L) | L₁ ⊆ P₀, L₁ ⊆ P, L ⊆ P}`,

is a compact complex threefold in `ℂP² × ℂP² × ℂP²`, where a line `L` is a point `[v]` of the
projectivization `ℙ ℂ (Fin 3 → ℂ)` and a plane `P = ker m` is the point `[m]`
(`TauCeti.BottSamelson.variety`, with the complex manifold structure of
`TauCeti.Geometry.Symplectic.BottSamelson.Submanifold`). The ambient Hamiltonian `U(3)`-space of
`TauCeti.Geometry.Symplectic.BottSamelson.Ambient` models the same triples differently: as points
`(L₁, L', L)` of three copies of the sphere-quotient model `CP²`, with the plane `P = L'^⊥` given by
its orthogonal line. It carries the form `a σ₁ + b σ₂ + c σ₁` (`TauCeti.BottSamelson.ambientForm`),
with `σ₁ = -2π ω_FS` on the lines and `σ₂ = 2π ω_FS` on the planes. This file restricts that form
to `X` and proves that the restriction is symplectic for positive weights.

**The ambient point.** The two models are related by the map
(`TauCeti.BottSamelson.ambientPoint`)

`([v₁], [m], [v]) ↦ ([v₁], [conj m], [v])`,

read through the identification `CP² ≃ ℙ ℂ (Fin 3 → ℂ)` of
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` and complex conjugation of `CP²`
(`TauCeti.ComplexProjectiveSpace.conjugation`): the orthogonal line of `ker m` is spanned by
`conj m`, since `⟪conj m, v⟫ = m ⬝ v`. In Euclidean terms it sends `([v₁], [m], [v])` to the lines
`ℂ ∙ v₁`, `ℂ ∙ conj m` and `ℂ ∙ v`, by
`ComplexProjectiveSpace.toEuclidean_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm_mk`
and `TauCeti.ComplexProjectiveSpace.conjugation_homeomorphProjectivization_symm_mk`. It is
surjective (`TauCeti.BottSamelson.ambientPoint_surjective`), and a triple lies in `X` exactly when
its ambient point satisfies the incidence conditions `L₁ ⊆ P₀`, `L₁ ⊆ L'^⊥`, `L ⊆ L'^⊥` of the
ambient model (`TauCeti.BottSamelson.mem_variety_iff_ambientPoint`). Hence the values of the
ambient torus moment map `a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L)` at the points of `X` form
exactly the hexagon `TauCeti.BottSamelson.momentPolygon`, for nonnegative weights
(`TauCeti.BottSamelson.moment_ambientPoint_range`).

The restricted form is the pullback of `a σ₁ + b σ₂ + c σ₁` along the composite of the inclusion
of `X` with the ambient point (`TauCeti.BottSamelson.varietyForm`).

**Positivity.** Conjugation is antiholomorphic and reverses the Fubini–Study form, so the ambient
point pulls `a σ₁ + b σ₂ + c σ₁` back to the negative of the form

`2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)` (`TauCeti.BottSamelson.kahlerAmbientForm`)

on `ℂP² × ℂP² × ℂP²`, built from the Fubini–Study forms of the three projectivizations
(`TauCeti.BottSamelson.mpullback_ambientPoint_ambientForm`). For `a, b, c > 0` that form is a
positive combination of Kähler forms on the factors, so it is closed and compatible with the
product complex structure. The inclusion of `X` is holomorphic with injective real derivative, so
its restriction is a Kähler form on `X` (`TauCeti.BottSamelson.isKahler_neg_varietyForm`). Hence
the restriction of `a σ₁ + b σ₂ + c σ₁` to `X` is closed and nondegenerate, a symplectic form
(`TauCeti.BottSamelson.isSymplectic_varietyForm`), whose negative is Kähler.

This positivity argument adapts the Kähler form of the blown-up plane
(`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Kahler`): there too a positive combination
of Fubini–Study forms is compatible with the product complex structure, and its restriction along
the pseudoholomorphic inclusion of a complex submanifold is Kähler
(`TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`,
`TauCeti.SmoothTwoForm.Compatible.mpullback`).

## Main definitions

* `TauCeti.BottSamelson.ambientPoint`: the map `([v₁], [m], [v]) ↦ ([v₁], [conj m], [v])` from
  `ℙ ℂ (Fin 3 → ℂ)³` to the ambient model `CP² × CP² × CP²`.
* `TauCeti.BottSamelson.ambientPointInv`: its smooth inverse
  (`TauCeti.BottSamelson.contMDiff_ambientPointInv`).
* `TauCeti.BottSamelson.kahlerAmbientForm`: the form `2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)` on
  `ℙ ℂ (Fin 3 → ℂ)³`.
* `TauCeti.BottSamelson.varietyForm`: the restriction of `a σ₁ + b σ₂ + c σ₁` to `X`.

## Main results

* `TauCeti.BottSamelson.mem_variety_iff_ambientPoint`: the ambient point identifies `X` with the
  incidence locus of the ambient model.
* `TauCeti.BottSamelson.moment_ambientPoint_range`: the ambient torus moment map takes exactly the
  values of the hexagon on `X`.
* `TauCeti.BottSamelson.mpullback_ambientPoint_ambientForm`: the ambient point pulls
  `a σ₁ + b σ₂ + c σ₁` back to `-2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)`.
* `TauCeti.BottSamelson.varietyForm_eq_neg_mpullback_kahlerAmbientForm`: the restricted form is the
  negative of the restriction of `2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)`.
* `TauCeti.BottSamelson.isKahler_neg_varietyForm`: for positive weights, its negative is a Kähler
  form for the complex structure of `X`.
* `TauCeti.BottSamelson.isSymplectic_varietyForm`: for positive weights, the restricted form is
  symplectic.

## References

* L. Escobar, *Brick manifolds and toric varieties of brick polytopes*, Electron. J. Combin. 23
  (2016), §3.2 (Bott–Samelson varieties inside products of Grassmannians).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1 (complex submanifolds of Kähler manifolds are Kähler).
-/

public section

noncomputable section

open Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace TauCeti.BottSamelson

open ComplexProjectiveSpace SmoothAlmostComplexStructure

variable {a b c : ℝ}

/-! ### The ambient point -/

/-- The **ambient point** of a triple `([v₁], [m], [v])` of points of `ℙ ℂ (Fin 3 → ℂ)`: the point
`([v₁], [conj m], [v])` of the ambient model `CP² × CP² × CP²`, read through the identification
`CP² ≃ ℙ ℂ (Fin 3 → ℂ)` of `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. It sends a
triple `(L₁, P, L)` of lines `L₁, L` and a plane `P = ker m` to `(L₁, P^⊥, L)`, since the orthogonal
line of `ker m` is spanned by `conj m`. -/
def ambientPoint (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 :=
  Prod.map (homeomorphProjectivization 2).symm
    (Prod.map (conjugation 2 ∘ (homeomorphProjectivization 2).symm)
      (homeomorphProjectivization 2).symm) x

/-- The ambient point is the product of the inverse identification `ℙ ℂ (Fin 3 → ℂ) ≃ CP²` on the
two line factors and of conjugation after it on the plane factor. -/
theorem ambientPoint_def :
    ambientPoint = Prod.map (homeomorphProjectivization 2).symm
      (Prod.map (conjugation 2 ∘ (homeomorphProjectivization 2).symm)
        (homeomorphProjectivization 2).symm) :=
  (rfl)

@[simp]
theorem ambientPoint_apply (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    ambientPoint x =
      ((homeomorphProjectivization 2).symm x.1,
        conjugation 2 ((homeomorphProjectivization 2).symm x.2.1),
        (homeomorphProjectivization 2).symm x.2.2) :=
  (rfl)

/-- The ambient point is smooth for the underlying real manifolds. -/
theorem contMDiff_ambientPoint :
    ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
      (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) ∞ ambientPoint :=
  (contMDiff_homeomorphProjectivization_symm_real 2 ∞).prodMap
    ((contMDiff_conjugation.comp (contMDiff_homeomorphProjectivization_symm_real 2 ∞)).prodMap
      (contMDiff_homeomorphProjectivization_symm_real 2 ∞))

/-- The **inverse of the ambient point**: the map `(L₁, P^⊥, L) ↦ (L₁, P, L)` from the ambient model
`CP² × CP² × CP²` back to triples of points of `ℙ ℂ (Fin 3 → ℂ)`. It reads each factor through the
identification `CP² ≃ ℙ ℂ (Fin 3 → ℂ)`, after conjugation on the plane factor. -/
def ambientPointInv
    (y : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) :=
  Prod.map (homeomorphProjectivization 2)
    (Prod.map (homeomorphProjectivization 2 ∘ conjugation 2) (homeomorphProjectivization 2)) y

/-- The inverse of the ambient point, factor by factor. -/
@[simp]
theorem ambientPointInv_apply
    (y : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    ambientPointInv y =
      (homeomorphProjectivization 2 y.1, homeomorphProjectivization 2 (conjugation 2 y.2.1),
        homeomorphProjectivization 2 y.2.2) :=
  (rfl)

/-- The inverse of the ambient point undoes it. -/
theorem ambientPointInv_ambientPoint
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    ambientPointInv (ambientPoint x) = x := by
  simp

/-- The ambient point undoes its inverse. -/
theorem ambientPoint_ambientPointInv
    (y : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    ambientPoint (ambientPointInv y) = y := by
  simp

/-- The inverse of the ambient point is smooth for the underlying real manifolds. -/
theorem contMDiff_ambientPointInv :
    ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
      (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) ∞ ambientPointInv :=
  (contMDiff_homeomorphProjectivization_real 2 ∞).prodMap
    (((contMDiff_homeomorphProjectivization_real 2 ∞).comp contMDiff_conjugation).prodMap
      (contMDiff_homeomorphProjectivization_real 2 ∞))

/-- The ambient point is surjective, since the identification `ℙ ℂ (Fin 3 → ℂ) ≃ CP²` is a
homeomorphism and conjugation is an involution. -/
theorem ambientPoint_surjective : Function.Surjective ambientPoint := fun y ↦
  ⟨(homeomorphProjectivization 2 y.1, homeomorphProjectivization 2 (conjugation 2 y.2.1),
    homeomorphProjectivization 2 y.2.2), by simp⟩

/-- **The ambient point identifies the variety with the incidence locus.** A triple of points of
`ℙ ℂ (Fin 3 → ℂ)` lies in the variety `X` exactly when its ambient point `(L₁, L', L)` satisfies
`L₁ ⊆ P₀`, `L₁ ⊆ L'^⊥` and `L ⊆ L'^⊥`: these are the incidence conditions `L₁ ⊆ P₀`, `L₁ ⊆ P` and
`L ⊆ P` for the plane `P = L'^⊥`. -/
theorem mem_variety_iff_ambientPoint
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    x ∈ variety ↔
      (homeomorphFiniteGrassmannian 2 (ambientPoint x).1).toEuclidean ≤ initialPlane ∧
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).1).toEuclidean ≤
          (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.1).toEuclideanᗮ ∧
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.2).toEuclidean ≤
          (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.1).toEuclideanᗮ := by
  obtain ⟨x₁, y, x₃⟩ := x
  induction x₁ with | h v₁ hv₁ => ?_
  induction y with | h m hm => ?_
  induction x₃ with | h v hv => ?_
  -- The orthogonal complement of `ℂ ∙ conj m` is the plane `ker m`, as `⟪conj m, w⟫ = m ⬝ w`.
  have hP (w : EuclideanSpace ℂ (Fin 3)) :
      w ∈ (ℂ ∙ WithLp.toLp 2 (star m))ᗮ ↔ m ⬝ᵥ WithLp.ofLp w = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_star, dotProduct_comm]
  simp only [ambientPoint_apply, conjugation_homeomorphProjectivization_symm_mk,
    toEuclidean_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm_mk]
  rw [mk_mem_variety_iff, Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem,
    mem_initialPlane_iff, hP, hP, WithLp.ofLp_toLp, WithLp.ofLp_toLp]

/-- **The torus moment image of the variety is the hexagon.** For nonnegative weights, the values
of the torus moment map `a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L)` of the ambient space at the
ambient points `(L₁, P^⊥, L)` of the points of `X` form exactly the hexagon
`TauCeti.BottSamelson.momentPolygon`. -/
theorem moment_ambientPoint_range (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    {μ | ∃ x ∈ variety,
      moment a b c (homeomorphFiniteGrassmannian 2 (ambientPoint x).1).toEuclidean
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.1).toEuclideanᗮ
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.2).toEuclidean = μ} =
      momentPolygon a b c := by
  rw [← ambient_moment_range ha hb hc]
  ext μ
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_variety_iff_ambientPoint x).1 hx
    exact ⟨ambientPoint x, h₁, h₂, h₃, rfl⟩
  · rintro ⟨y, h₁, h₂, h₃, rfl⟩
    obtain ⟨x, rfl⟩ := ambientPoint_surjective y
    exact ⟨x, (mem_variety_iff_ambientPoint x).2 ⟨h₁, h₂, h₃⟩, rfl⟩

/-! ### The positive product form -/

variable (a b c) in
/-- The form `2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)` on `ℂP² × ℂP² × ℂP²`, the product of `2π a`, `2π b`
and `2π c` times the Fubini–Study forms of the three projectivizations
(`TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm`). -/
def kahlerAmbientForm :
    SmoothTwoForm (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
      (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :=
  (2 * Real.pi) • ((a • projectivizationFubiniStudyForm 2).prod
    ((b • projectivizationFubiniStudyForm 2).prod (c • projectivizationFubiniStudyForm 2)))

variable (a b c) in
theorem kahlerAmbientForm_def :
    kahlerAmbientForm a b c =
      (2 * Real.pi) • ((a • projectivizationFubiniStudyForm 2).prod
        ((b • projectivizationFubiniStudyForm 2).prod (c • projectivizationFubiniStudyForm 2))) :=
  (rfl)

variable (a b c) in
/-- The form `2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)` is closed. -/
theorem isClosed_kahlerAmbientForm : (kahlerAmbientForm a b c).IsClosed :=
  (SmoothTwoForm.isClosed_prod ((isKahler_projectivizationFubiniStudyForm 2).isClosed.smul a)
    (SmoothTwoForm.isClosed_prod ((isKahler_projectivizationFubiniStudyForm 2).isClosed.smul b)
      ((isKahler_projectivizationFubiniStudyForm 2).isClosed.smul c))).smul _

/-- **The form `2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)` is compatible with the complex structure of
`ℂP² × ℂP² × ℂP²`** for positive weights: it is a positive combination of the Kähler forms of the
three factors. -/
theorem compatible_kahlerAmbientForm (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (kahlerAmbientForm a b c).Compatible
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
          (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))))) :=
  (compatible_prod ((isKahler_projectivizationFubiniStudyForm 2).compatible.smul ha)
    (compatible_prod ((isKahler_projectivizationFubiniStudyForm 2).compatible.smul hb)
      ((isKahler_projectivizationFubiniStudyForm 2).compatible.smul hc))).smul
        (mul_pos two_pos Real.pi_pos)

variable (a b c) in
/-- **The ambient point reverses the sign of the positive product form.** Pulled back along
`([v₁], [m], [v]) ↦ ([v₁], [conj m], [v])`, the ambient form `a σ₁ + b σ₂ + c σ₁` of
`CP² × CP² × CP²`, with `σ₁ = -2π ω_FS` and `σ₂ = 2π ω_FS`, is `-2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)`:
on the line factors `σ₁` is already negative, and on the plane factor conjugation reverses
`ω_FS`. -/
theorem mpullback_ambientPoint_ambientForm :
    SmoothForm.mpullback ambientPoint contMDiff_ambientPoint (ambientForm a b c) =
      -kahlerAmbientForm a b c := by
  have hs := contMDiff_homeomorphProjectivization_symm_real 2 ∞
  have hcs := contMDiff_conjugation.comp hs
  -- On a line factor, `(ℙ ≃ CP²)^* (s ω_FS)` is `s ω_FS` on the projectivization.
  have hline (s : ℝ) : SmoothForm.mpullback _ hs (s • fubiniStudyForm 2) =
      s • projectivizationFubiniStudyForm 2 := by
    rw [map_smul, projectivizationFubiniStudyForm_def]
  -- On the plane factor, conjugation reverses `ω_FS`.
  have hplane (s : ℝ) : SmoothForm.mpullback _ hcs (s • fubiniStudyForm 2) =
      -(s • projectivizationFubiniStudyForm 2) := by
    rw [← SmoothForm.mpullback_mpullback (homeomorphProjectivization 2).symm (conjugation 2) hs
      contMDiff_conjugation, map_smul, mpullback_conjugation_fubiniStudyForm, smul_neg, map_neg,
      ← hline]
  have hl (s : ℝ) : (s * -(2 * Real.pi)) • projectivizationFubiniStudyForm 2 =
      (-(2 * Real.pi)) • (s • projectivizationFubiniStudyForm 2) := by
    module
  have hp : -((b * (2 * Real.pi)) • projectivizationFubiniStudyForm 2) =
      (-(2 * Real.pi)) • (b • projectivizationFubiniStudyForm 2) := by
    module
  rw [ambientForm_def]
  -- By definition `ambientPoint` is the product map of `hs`, `hcs` and `hs`.
  refine (SmoothTwoForm.mpullback_prodMap_prod hs (hcs.prodMap hs) _ _).trans ?_
  rw [SmoothTwoForm.mpullback_prodMap_prod hcs hs, smul_smul, smul_smul, smul_smul, hline,
    hplane, hline, hl, hl, hp, SmoothTwoForm.smul_prod_smul,
    SmoothTwoForm.smul_prod_smul, kahlerAmbientForm_def]
  module

/-! ### The restricted form -/

variable (a b c) in
/-- **The symplectic form of the word `121` Bott–Samelson variety**: the restriction to `X` of the
ambient form `a σ₁ + b σ₂ + c σ₁`, its pullback along the inclusion of `X` followed by the ambient
point `(L₁, P, L) ↦ (L₁, P^⊥, L)`. It is symplectic for positive weights
(`TauCeti.BottSamelson.isSymplectic_varietyForm`). -/
def varietyForm : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) variety :=
  SmoothForm.mpullback (ambientPoint ∘ Subtype.val)
    (contMDiff_ambientPoint.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff)
    (ambientForm a b c)

variable (a b c) in
theorem varietyForm_def :
    varietyForm a b c =
      SmoothForm.mpullback (ambientPoint ∘ Subtype.val)
        (contMDiff_ambientPoint.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff)
        (ambientForm a b c) :=
  (rfl)

variable (a b c) in
/-- The restricted form evaluates as the ambient form `a σ₁ + b σ₂ + c σ₁` on the images of tangent
vectors under the derivative of the composite of the inclusion with the ambient point. -/
theorem eval₂_varietyForm (x : variety) (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x) :
    (varietyForm a b c).eval₂ x v w =
      (ambientForm a b c).eval₂ (ambientPoint x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
          (ambientPoint ∘ Subtype.val) x v)
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
          (ambientPoint ∘ Subtype.val) x w) :=
  SmoothForm.eval₂_mpullback _ _ _ x v w

variable (a b c) in
/-- **The restricted form is the negative of a restricted product form**: the restriction of
`a σ₁ + b σ₂ + c σ₁` to `X` is minus the restriction of `2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)` along the
inclusion `X ⊆ ℂP² × ℂP² × ℂP²`. -/
theorem varietyForm_eq_neg_mpullback_kahlerAmbientForm :
    varietyForm a b c =
      -SmoothForm.mpullback Subtype.val (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff
        (kahlerAmbientForm a b c) := by
  rw [varietyForm_def, ← SmoothForm.mpullback_mpullback Subtype.val ambientPoint
    (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff contMDiff_ambientPoint,
    mpullback_ambientPoint_ambientForm, map_neg]

variable (a b c) in
/-- The restricted form is closed, for all weights. -/
theorem isClosed_varietyForm : (varietyForm a b c).IsClosed := by
  rw [varietyForm_eq_neg_mpullback_kahlerAmbientForm]
  exact ((isClosed_kahlerAmbientForm a b c).mpullback _ _).neg

/-- The inclusion of `X` into `ℂP² × ℂP² × ℂP²` is pseudoholomorphic for the complex structure of
`X` and the product complex structure: its three components are holomorphic. -/
theorem isPseudoholomorphic_subtypeVal_variety :
    IsPseudoholomorphic (ofComplexManifold (Fin 3 → ℂ) variety)
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
          (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)))))
      (Subtype.val : variety → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) := by
  have hval := (isSmoothEmbedding_subtypeVal_variety ∞).contMDiff
  have hsnd := contMDiff_snd.comp hval
  exact isPseudoholomorphic_prod_iff.2
    ⟨isPseudoholomorphic_ofComplexManifold_iff.2
      ((contMDiff_fst.comp hval).mdifferentiable (by simp)),
      isPseudoholomorphic_prod_iff.2
        ⟨isPseudoholomorphic_ofComplexManifold_iff.2
          ((contMDiff_fst.comp hsnd).mdifferentiable (by simp)),
          isPseudoholomorphic_ofComplexManifold_iff.2
            ((contMDiff_snd.comp hsnd).mdifferentiable (by simp))⟩⟩

/-- **The negative of the restricted form is Kähler.** For positive weights, minus the restriction
of `a σ₁ + b σ₂ + c σ₁` to `X` is a Kähler form for the complex structure of `X`: it is the
restriction of the form `2π (a ω_FS ⊕ b ω_FS ⊕ c ω_FS)`, which is closed and positive on the complex
lines of `ℂP² × ℂP² × ℂP²`, along a holomorphic embedding. -/
theorem isKahler_neg_varietyForm (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (-varietyForm a b c).IsKahler (ofComplexManifold (Fin 3 → ℂ) variety) := by
  rw [varietyForm_eq_neg_mpullback_kahlerAmbientForm, _root_.neg_neg]
  exact SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨(isClosed_kahlerAmbientForm a b c).mpullback _ _,
      (compatible_kahlerAmbientForm ha hb hc).mpullback _ isPseudoholomorphic_subtypeVal_variety
        ((isSmoothEmbedding_subtypeVal_variety_real ∞).isImmersion.mfderiv_injective (by simp))⟩

/-- **The word `121` Bott–Samelson variety is symplectic.** For positive weights, the restriction to
`X` of the ambient form `a σ₁ + b σ₂ + c σ₁` is closed and nondegenerate. -/
theorem isSymplectic_varietyForm (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (varietyForm a b c).IsSymplectic := by
  exact SmoothTwoForm.isSymplectic_neg_iff.1 (isKahler_neg_varietyForm ha hb hc).isSymplectic

end TauCeti.BottSamelson
