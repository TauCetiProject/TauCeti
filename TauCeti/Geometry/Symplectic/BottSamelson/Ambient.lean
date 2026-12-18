/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.BottSamelson.Image
public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Hyperplane
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Prod

/-!
# The ambient Hamiltonian `U(3)`-space of the word `121` Bott–Samelson variety

The Bott–Samelson variety of the word `121`,

`X = {(L₁, P, L) | L₁ ⊆ P₀, L₁ ⊆ P, L ⊆ P}`,

with `L₁, L` lines and `P` a plane of `ℂ³` and `P₀ = span(e₀, e₁)`, lies in the product of three
coadjoint orbits of `U(3)`: two copies of the orbit of rank-one projectors, the lines, and between
them the orbit of rank-two projectors, the planes. This file builds that ambient product as a
Hamiltonian `U(3)`-space and computes the moment map of the diagonal torus on it.

Model the lines by `CP²` (`TauCeti.ComplexProjectiveSpace 2`) and the planes by `CP²` too, through
the passage from a line `L'` to the plane `P = L'^⊥`. Identify `𝔲(3)*` with the Hermitian matrices
by `⟨H, X⟩ = -i tr(H X)`. The inclusion of an orbit is a moment map of the negative of its
Kirillov–Kostant–Souriau form, and these negatives are
`σ₁ = 2π ω_FS` on the lines, with moment map `L ↦ ⟨Π_L, ·⟩`
(`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupMomentMap`), and
`σ₂ = -2π ω_FS` on the planes, with moment map `L' ↦ ⟨Π_(L'^⊥), ·⟩`
(`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap`). For
weights `a, b, c` the **ambient form** on `CP² × CP² × CP²` is

`a σ₁ + b σ₂ + c σ₁` (`TauCeti.BottSamelson.ambientForm`),

the product of the weighted forms of the three factors. It is symplectic when no weight vanishes
(`TauCeti.BottSamelson.isSymplectic_ambientForm`). The diagonal action of `U(3)` preserves it, and
its moment map is the covector of the Hermitian matrix `a Π_{L₁} + b Π_P + c Π_L`,

`H(L₁, L', L) = a ⟨Π_{L₁}, ·⟩ + b ⟨Π_(L'^⊥), ·⟩ + c ⟨Π_L, ·⟩`

(`TauCeti.BottSamelson.ambientMomentMap`), a coadjoint-equivariant moment map
(`TauCeti.BottSamelson.isEquivariantMomentMap_ambientMomentMap`). Weighted moment maps are moment
maps of weighted forms (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.smul`), and the moment map
of a product with the diagonal action is the sum
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.prod`).

**The diagonal torus.** Restricted to the Lie algebra of the diagonal torus of `U(3)`, in the
coordinates `θ` of `i diag(θ)`, the moment covector of a line is the projector diagonal of the line
(`TauCeti.ComplexProjectiveSpace.unitaryTorusRestriction_unitaryMomentMap`), and that of `L'` is the
projector diagonal of the plane `L'^⊥`. So the torus moment map of the ambient space is the
diagonal of `H`, the weighted moment map `TauCeti.BottSamelson.moment` of the triple of subspaces
`(L₁, L'^⊥, L)` (`TauCeti.BottSamelson.unitaryTorusRestriction_ambientMomentMap`):

`μ(L₁, L', L) = a diag(Π_{L₁}) + b diag(Π_(L'^⊥)) + c diag(Π_L) ∈ ℝ³`.

With the convention `ι_(ξ_M) ω = -d⟨μ, ξ⟩`, for every `θ ∈ ℝ³` the function
`x ↦ ∑ₖ θₖ μ(x)ₖ` is a Hamiltonian of the fundamental vector field of `i diag(θ)` for the ambient
form (`TauCeti.BottSamelson.isHamiltonianVectorField_ambientForm_unitaryTorusLieMap`). On the
incidence locus
`L₁ ⊆ P₀, L₁ ⊆ L'^⊥, L ⊆ L'^⊥`, the triples of `X`, the values of `μ` for nonnegative weights form
exactly the hexagon `TauCeti.BottSamelson.momentPolygon`
(`TauCeti.BottSamelson.ambient_moment_range`), by the computation of the moment image of `X` in
`TauCeti.Geometry.Symplectic.BottSamelson.Image`.

The restriction of the ambient form to `X` itself and its nondegeneracy there are in
`TauCeti.Geometry.Symplectic.BottSamelson.Restriction`.

## Main definitions

* `TauCeti.BottSamelson.ambientForm`: the form `a σ₁ + b σ₂ + c σ₁` on `CP² × CP² × CP²`.
* `TauCeti.BottSamelson.ambientMomentMap`: its moment map `⟨a Π_{L₁} + b Π_(L'^⊥) + c Π_L, ·⟩` for
  the diagonal action of `U(3)`.

## Main results

* `TauCeti.BottSamelson.isEquivariantMomentMap_ambientMomentMap`: the diagonal action of `U(3)` is
  Hamiltonian with this coadjoint-equivariant moment map.
* `TauCeti.BottSamelson.mpullback_smul_ambientForm`: it preserves the ambient form.
* `TauCeti.BottSamelson.isSymplectic_ambientForm`: for nonzero weights the ambient form is
  symplectic.
* `TauCeti.BottSamelson.unitaryTorusRestriction_ambientMomentMap`,
  `TauCeti.BottSamelson.isHamiltonianVectorField_ambientForm_unitaryTorusLieMap`: the moment map of
  the diagonal torus is the weighted moment map `TauCeti.BottSamelson.moment`.
* `TauCeti.BottSamelson.ambient_moment_range`: on the incidence locus its image is the hexagon.

## References

* L. Escobar, *Brick manifolds and toric varieties of brick polytopes*, Electron. J. Combin. 23
  (2016), §3.2 and §4.1 (Bott–Samelson varieties inside products of Grassmannians).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lectures 22 and 23 (moment maps of products and of coadjoint orbits).
-/

public section

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Matrix Module

namespace TauCeti.BottSamelson

open ComplexProjectiveSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

variable (a b c : ℝ)

/-! ### The ambient form and its moment map -/

/-- The **ambient form** `a σ₁ + b σ₂ + c σ₁` on `CP² × CP² × CP²`: the product of `a (2π ω_FS)`,
`b (-2π ω_FS)` and `c (2π ω_FS)`. The first and last factors model the lines `L₁` and `L` of `ℂ³`
with the form `σ₁ = 2π ω_FS`, and the middle factor models the planes `P = L'^⊥` with the form
`σ₂ = -2π ω_FS`. These are the negatives of the Kirillov–Kostant–Souriau forms of the orbits of
rank-one and of rank-two projectors, for which the inclusions of the orbits are moment maps. -/
def ambientForm :
    SmoothTwoForm (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
      (ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :=
  (a • (2 * Real.pi) • fubiniStudyForm 2).prod
    ((b • (-(2 * Real.pi)) • fubiniStudyForm 2).prod (c • (2 * Real.pi) • fubiniStudyForm 2))

/-- The ambient form is the product of the three weighted forms. -/
theorem ambientForm_def :
    ambientForm a b c =
      (a • (2 * Real.pi) • fubiniStudyForm 2).prod
        ((b • (-(2 * Real.pi)) • fubiniStudyForm 2).prod
          (c • (2 * Real.pi) • fubiniStudyForm 2)) :=
  (rfl)

/-- The **ambient moment map** of the diagonal action of `U(3)` on `CP² × CP² × CP²`: the point
`(L₁, L', L)` goes to the covector `⟨a Π_{L₁} + b Π_(L'^⊥) + c Π_L, ·⟩`, read on the Lie algebra
of the Lie group `U(3)`. It is a coadjoint-equivariant moment map for the ambient form
(`TauCeti.BottSamelson.isEquivariantMomentMap_ambientMomentMap`). -/
def ambientMomentMap
    (x : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ)) (unitaryGroup (Fin 3) ℂ)) :=
  a • unitaryGroupMomentMap 2 x.1 +
    (b • unitaryGroupOrthogonalMomentMap 2 x.2.1 + c • unitaryGroupMomentMap 2 x.2.2)

/-- The ambient moment map is the weighted sum of the moment maps of the three factors. -/
theorem ambientMomentMap_def
    (x : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    ambientMomentMap a b c x =
      a • unitaryGroupMomentMap 2 x.1 +
        (b • unitaryGroupOrthogonalMomentMap 2 x.2.1 + c • unitaryGroupMomentMap 2 x.2.2) :=
  (rfl)

/-- The ambient moment map pairs `ξ` with `(L₁, L', L)` as the weighted moment covectors of the
three factors pair with the skew-Hermitian matrix of `ξ`. -/
@[simp]
theorem ambientMomentMap_apply
    (x : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2)
    (ξ : GroupLieAlgebra (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ)) (unitaryGroup (Fin 3) ℂ)) :
    ambientMomentMap a b c x ξ =
      a * unitaryMomentMap 2 x.1 (unitaryLieAlgebraEquiv (Fin 3) ξ) +
        (b * unitaryOrthogonalMomentMap 2 x.2.1 (unitaryLieAlgebraEquiv (Fin 3) ξ) +
          c * unitaryMomentMap 2 x.2.2 (unitaryLieAlgebraEquiv (Fin 3) ξ)) := by
  simp [ambientMomentMap_def]

/-- **The ambient space is a Hamiltonian `U(3)`-space.** For the diagonal action of `U(3)` on
`CP² × CP² × CP²`, the map `(L₁, L', L) ↦ ⟨a Π_{L₁} + b Π_(L'^⊥) + c Π_L, ·⟩` is a
coadjoint-equivariant moment map for the form `a σ₁ + b σ₂ + c σ₁`. -/
theorem isEquivariantMomentMap_ambientMomentMap :
    (ambientForm a b c).IsEquivariantMomentMap (ambientMomentMap a b c) :=
  (isEquivariantMomentMap_unitaryGroupMomentMap.smul a).prod
    ((isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap.smul b).prod
      (isEquivariantMomentMap_unitaryGroupMomentMap.smul c))

/-- **`U(3)` acts by symplectomorphisms of the ambient form**: for every unitary matrix `A`, the
diagonal action `x ↦ A • x` on `CP² × CP² × CP²` pulls `a σ₁ + b σ₂ + c σ₁` back to itself, since
`A` preserves the Fubini–Study form of each factor. -/
@[simp]
theorem mpullback_smul_ambientForm (A : unitaryGroup (Fin 3) ℂ) :
    SmoothForm.mpullback (A • ·) (contMDiff_const_smul A) (ambientForm a b c) =
      ambientForm a b c := by
  have hA : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (A • · : ComplexProjectiveSpace 2 → ComplexProjectiveSpace 2) := contMDiff_const_smul A
  -- The diagonal action is the product of the actions on the three factors.
  refine (SmoothTwoForm.mpullback_prodMap_prod hA (hA.prodMap hA) _ _).trans ?_
  rw [SmoothTwoForm.mpullback_prodMap_prod hA hA]
  simp only [map_smul, mpullback_smul_fubiniStudyForm, ambientForm_def]

variable {a b c} in
/-- **The ambient form is symplectic for nonzero weights**, as the product of nonzero multiples of
the symplectic form `ω_FS` of `CP²`. -/
theorem isSymplectic_ambientForm (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (ambientForm a b c).IsSymplectic := by
  have h₂ : 2 * Real.pi ≠ 0 := by positivity
  exact ((isSymplectic_fubiniStudyForm.smul _ h₂).smul a ha).prod
    (((isSymplectic_fubiniStudyForm.smul _ (neg_ne_zero.2 h₂)).smul b hb).prod
      ((isSymplectic_fubiniStudyForm.smul _ h₂).smul c hc))

/-! ### The moment map of the diagonal torus -/

/-- **The torus moment map of the ambient space is the weighted moment map of the three
subspaces.** Restricted to the Lie algebra of the diagonal torus of `U(3)`, in the coordinates `θ`
of `i diag(θ)`, the ambient moment map at `(L₁, L', L)` is the diagonal
`a diag(Π_{L₁}) + b diag(Π_(L'^⊥)) + c diag(Π_L)` of the Hermitian matrix of the moment covector. -/
theorem unitaryTorusRestriction_ambientMomentMap
    (x : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
    unitaryTorusRestriction (Fin 3)
        ((ambientMomentMap a b c x).comp (unitaryLieAlgebraEquiv (Fin 3)).symm.toLinearMap) =
      moment a b c (homeomorphFiniteGrassmannian 2 x.1).toEuclidean
        (homeomorphFiniteGrassmannian 2 x.2.1).toEuclideanᗮ
        (homeomorphFiniteGrassmannian 2 x.2.2).toEuclidean := by
  have h : (ambientMomentMap a b c x).comp (unitaryLieAlgebraEquiv (Fin 3)).symm.toLinearMap =
      a • unitaryMomentMap 2 x.1 +
        (b • unitaryOrthogonalMomentMap 2 x.2.1 + c • unitaryMomentMap 2 x.2.2) := by
    ext X
    simp
  simp [h, moment_def, add_assoc]

/-- **The moment map of the diagonal torus on the ambient space.** For `θ ∈ ℝ³`, the function
`(L₁, L', L) ↦ ∑ₖ θₖ μ(L₁, L'^⊥, L)ₖ`, for the weighted moment map `μ` of the three subspaces, is
a Hamiltonian of the fundamental vector field of `i diag(θ)` for the form `a σ₁ + b σ₂ + c σ₁`,
with the convention `ι_(ξ_M) ω = -d⟨μ, ξ⟩`. -/
theorem isHamiltonianVectorField_ambientForm_unitaryTorusLieMap (θ : Fin 3 → ℝ) :
    (ambientForm a b c).IsHamiltonianVectorField
      (fun x ↦ ∑ k, θ k * moment a b c (homeomorphFiniteGrassmannian 2 x.1).toEuclidean
        (homeomorphFiniteGrassmannian 2 x.2.1).toEuclideanᗮ
        (homeomorphFiniteGrassmannian 2 x.2.2).toEuclidean k)
      (InfinitesimalAction.fundamental (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
        (unitaryGroup (Fin 3) ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)))
        (ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2)
        ((unitaryLieAlgebraEquiv (Fin 3)).symm (unitaryTorusLieMap (Fin 3) θ))) := by
  convert (isEquivariantMomentMap_ambientMomentMap a b c).isHamiltonianVectorField
    ((unitaryLieAlgebraEquiv (Fin 3)).symm (unitaryTorusLieMap (Fin 3) θ)) using 1
  ext x
  rw [← unitaryTorusRestriction_ambientMomentMap, ← apply_unitaryTorusLieMap]
  simp

/-- **The torus moment image of the incidence locus is the hexagon.** For nonnegative weights, the
values of the weighted moment map of `(L₁, L'^⊥, L)` at the points `(L₁, L', L)` of the ambient
space with `L₁ ⊆ P₀`, `L₁ ⊆ L'^⊥` and `L ⊆ L'^⊥`, the triples of the Bott–Samelson variety of the
word `121`, form exactly the hexagon `TauCeti.BottSamelson.momentPolygon`. -/
theorem ambient_moment_range {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    {m | ∃ x : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2,
      (homeomorphFiniteGrassmannian 2 x.1).toEuclidean ≤ initialPlane ∧
        (homeomorphFiniteGrassmannian 2 x.1).toEuclidean ≤
          (homeomorphFiniteGrassmannian 2 x.2.1).toEuclideanᗮ ∧
        (homeomorphFiniteGrassmannian 2 x.2.2).toEuclidean ≤
          (homeomorphFiniteGrassmannian 2 x.2.1).toEuclideanᗮ ∧
        moment a b c (homeomorphFiniteGrassmannian 2 x.1).toEuclidean
          (homeomorphFiniteGrassmannian 2 x.2.1).toEuclideanᗮ
          (homeomorphFiniteGrassmannian 2 x.2.2).toEuclidean = m} =
      momentPolygon a b c := by
  rw [← incidence_moment_range ha hb hc]
  ext m
  constructor
  · rintro ⟨x, h₁, h₂, h₃, rfl⟩
    exact ⟨_, _, _, finiteGrassmannian.finrank_toEuclidean _,
      finiteGrassmannian.finrank_orthogonal_toEuclidean _, finiteGrassmannian.finrank_toEuclidean _,
      h₁, h₂, h₃, rfl⟩
  · rintro ⟨L₁, P, L, hL₁, hP, hL, h₁, h₂, h₃, rfl⟩
    obtain ⟨y₁, rfl⟩ := exists_homeomorphFiniteGrassmannian_toEuclidean_eq hL₁
    obtain ⟨y₃, rfl⟩ := exists_homeomorphFiniteGrassmannian_toEuclidean_eq hL
    -- The plane `P` is the orthogonal complement of the line `Pᗮ`.
    have hP' : finrank ℂ Pᗮ = 1 := by
      have := P.finrank_add_finrank_orthogonal
      rw [hP, finrank_euclideanSpace_fin] at this
      omega
    obtain ⟨y₂, hy₂⟩ := exists_homeomorphFiniteGrassmannian_toEuclidean_eq hP'
    rw [← Submodule.orthogonal_orthogonal P, ← hy₂] at h₂ h₃ ⊢
    exact ⟨(y₁, y₂, y₃), h₁, h₂, h₃, rfl⟩

end TauCeti.BottSamelson
