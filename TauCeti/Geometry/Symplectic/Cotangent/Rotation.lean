/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LinearAction
import TauCeti.LinearAlgebra.CrossProduct

/-!
# Moment maps of cotangent-lifted rotations and angular momentum

The rotations of `ℝⁿ` form the orthogonal Lie algebra `so(n)` of skew-symmetric matrices
(`LieAlgebra.Orthogonal.so`), acting on `ℝⁿ = n → ℝ` by `v ↦ A v`: the restriction to `so(n)` of
the Lie module of square matrices on `n → ℝ`, `LieModule.toEnd ℝ (so n ℝ) (n → ℝ)`. Their
cotangent lift acts on the linear cotangent space `ℝⁿ × (ℝⁿ)*` by `(q, p) ↦ (A q, -(p ∘ A))`, and
its moment map is

`⟨μ(q, p), A⟩ = p(A q)` (`TauCeti.rotationMomentMap`),

the restriction along `so(n) → gl(n)` of the moment map `TauCeti.cotangentMomentMap` of the
cotangent-lifted action of all of `gl(n)` (`TauCeti.rotationMomentMap_eq_comp`). Hence:

* `μ` is a moment map of the cotangent-lifted rotation action for the canonical form
  `ω = Σ dpᵢ ∧ dqᵢ` (`TauCeti.isMomentMap_rotationMomentMap`);
* it is infinitesimally equivariant, `{μ_A, μ_B} = -μ_⁅A, B⁆`
  (`TauCeti.poissonBracket_rotationMomentMap`).

The same pairing `p(ξ_V q)` is the moment map `TauCeti.CotangentBundle.momentMap` of the cotangent
lift to the manifold `T*V` of any smooth linear action of a Lie group on a finite-dimensional
normed space `V`: in the global coordinates `T*V ≃ V × V*`
(`TauCeti.CotangentBundle.modelSpaceDiffeomorph`) it is `cotangentMomentMap` restricted along the
differential at the identity of the representation
(`TauCeti.CotangentBundle.momentMap_eq_cotangentMomentMap_comp_fundamentalLinearMap`). So for a
Lie group acting linearly on `ℝⁿ` whose infinitesimal action is by rotations, the intrinsic moment
map of the cotangent bundle `T*ℝⁿ` is the rotation moment map above
(`TauCeti.CotangentBundle.momentMap_eq_rotationMomentMap_comp`).

For a finite-dimensional real inner product space `V`, its orthogonal group
`O(V) = unitary (V →L[ℝ] V)` is a Lie group (`TauCeti.Geometry.Manifold.Instances.Unitary`) acting
linearly on `V`. Through the identification of the Lie algebra of `O(V)` with
`so(V) = skewAdjointLieSubalgebra (innerₗ V)` (`TauCeti.orthogonalLieAlgebraEquiv`), the moment
map of its cotangent lift to `T*V` is the restriction along `so(V) → gl(V)` of
`TauCeti.cotangentMomentMap`:
`TauCeti.CotangentBundle.momentMap_unitary_eq_cotangentMomentMap_comp`.

In dimension two every element `A` of `so(2)` (an infinitesimal rotation) is the multiple `A₁₀ J`
of the quarter turn `J`, and the rotation moment map is `⟨μ(q, p), A⟩ = A₁₀ (q₀ p₁ - q₁ p₀)`, the
planar angular momentum (`TauCeti.cotangentPlanarAngularMomentum`,
`TauCeti.rotationMomentMap_fin_two`), where `pᵢ = p eᵢ`.

In dimension three, the hat map `ξ ↦ ξ̂ = (v ↦ ξ ⨯₃ v)` identifies `ℝ³` with `so(3)`
(`TauCeti.soThreeEquiv`) and the dot product identifies `ℝ³` with `so(3)*`
(`TauCeti.soThreeDualEquiv`). Through these, the rotation moment map is the **angular momentum**
`q ⨯₃ p` (`TauCeti.cotangentAngularMomentum`,
`TauCeti.rotationMomentMap_eq_soThreeDualEquiv_cotangentAngularMomentum`), where the covector `p`
is read as a vector by the dot product: by the scalar triple product,
`p(ξ ⨯₃ q) = ξ ⬝ᵥ (q ⨯₃ p)` (`TauCeti.rotationMomentMap_soThreeEquiv`,
`TauCeti.cotangentMomentMap_crossProduct`). The same identification, stated along the matrix
inclusion `so (Fin 3) ℝ → gl(3)`, is `TauCeti.cotangentMomentMap_comp_eq_soThreeDualEquiv_cross`,
with the moment map property `TauCeti.isMomentMap_soThreeDualEquiv_cross`. The sign is that of the
conventions `-d⟨μ, ξ⟩ = ι_(ξ_M) ω` and `ω = Σ dpᵢ ∧ dqᵢ`: the opposite pairing `q(ξ p)` gives
`p ⨯₃ q`, which is not a moment map (`TauCeti.not_isMomentMap_soThreeDualEquiv_cross_swap`). In
every dimension `n ≥ 2` the negative `A ↦ -p(A q)` of the rotation moment map fails to be one
(`TauCeti.not_isMomentMap_neg_rotationMomentMap`), since the rotation moment map is not constant.
The equivariance of the rotation moment map becomes the Poisson relations of angular momentum,
`{ξ ⬝ᵥ L, η ⬝ᵥ L} = -(ξ ⨯₃ η) ⬝ᵥ L`
(`TauCeti.poissonBracket_dotProduct_cotangentAngularMomentum`).

The same holds at group level for the orthogonal group `O(3)` of Euclidean three-space
`V = EuclideanSpace ℝ (Fin 3)`, acting on the manifold `T*V`. Its Lie algebra is identified with
`so(V)` by `TauCeti.orthogonalLieAlgebraEquiv`, and `so(V)` with `V` by the hat map
`TauCeti.euclideanSoThreeEquiv`, `u ↦ (v ↦ u ⨯₃ v)`. Through these, the moment map of the
cotangent-lifted action is the **angular momentum** `L(q, p) = q ⨯₃ p`
(`TauCeti.CotangentBundle.angularMomentum`), where the covector `p` is read as a vector through
the inner product: `⟨μ(q, p), ξ⟩ = ⟪u, q ⨯₃ p⟫` for the element `ξ` with infinitesimal rotation
`v ↦ u ⨯₃ v` (`TauCeti.CotangentBundle.momentMap_unitary_apply_eq_inner_angularMomentum`). This
is `TauCeti.CotangentBundle.momentMap_unitary_eq_cotangentMomentMap_comp` read through the scalar
triple product `p(u ⨯₃ q) = ⟪u, q ⨯₃ p⟫` (`TauCeti.CotangentBundle.inner_angularMomentum`).

## Main definitions

* `TauCeti.rotationMomentMap`: the moment map `⟨μ(q, p), A⟩ = p(A q)` of the cotangent-lifted
  rotations.
* `TauCeti.cotangentAngularMomentum`: the angular momentum `q ⨯₃ p` of a point of `ℝ³ × (ℝ³)*`.
* `TauCeti.CotangentBundle.angularMomentum`: the angular momentum `q ⨯₃ p` of a covector of
  Euclidean three-space.
* `TauCeti.cotangentPlanarAngularMomentum`: the angular momentum `q₀ p₁ - q₁ p₀` of a point of
  `ℝ² × (ℝ²)*`.

## Main results

* `TauCeti.rotationMomentMap_eq_comp`: the rotation moment map is the restriction of the cotangent
  moment map of `gl(n)` along `so(n) → gl(n)`.
* `TauCeti.isMomentMap_rotationMomentMap`, `TauCeti.poissonBracket_rotationMomentMap`: it is an
  infinitesimally equivariant moment map of the cotangent-lifted rotation action.
* `TauCeti.not_isMomentMap_neg_rotationMomentMap`: its negative is not a moment map.
* `TauCeti.CotangentBundle.momentMap_eq_rotationMomentMap_comp`: for a linear Lie group action on
  `ℝⁿ` whose infinitesimal action is by rotations, the moment map of the cotangent bundle `T*ℝⁿ` is
  the rotation moment map.
* `TauCeti.CotangentBundle.momentMap_unitary_eq_cotangentMomentMap_comp`: the moment map of the
  cotangent-lifted rotations of `V` is the restriction of the `gl(V)` moment map to `so(V)`.
* `TauCeti.rotationMomentMap_eq_soThreeDualEquiv_cotangentAngularMomentum`,
  `TauCeti.cotangentMomentMap_comp_eq_soThreeDualEquiv_cross`,
  `TauCeti.isMomentMap_soThreeDualEquiv_cross`: in dimension three the moment map is the angular
  momentum `q ⨯₃ p`.
* `TauCeti.not_isMomentMap_soThreeDualEquiv_cross_swap`: the opposite pairing `p ⨯₃ q` is not a
  moment map.
* `TauCeti.cotangentAngularMomentum_surjective`: every vector of `ℝ³` is an angular momentum.
* `TauCeti.poissonBracket_dotProduct_cotangentAngularMomentum`: `{ξ ⬝ᵥ L, η ⬝ᵥ L} = -(ξ ⨯₃ η) ⬝ᵥ L`.
* `TauCeti.rotationMomentMap_fin_two`: in dimension two, `⟨μ(q, p), A⟩ = A₁₀ (q₀ p₁ - q₁ p₀)`.
* `TauCeti.CotangentBundle.momentMap_unitary_apply_eq_inner_angularMomentum`: the moment map of the
  cotangent-lifted action of `O(3)` on `T*ℝ³` is the angular momentum.

## References

* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 12.1 (the angular momentum as the momentum
  map of cotangent-lifted rotations).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 22.4.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

/-! ### The moment map of the cotangent-lifted rotations -/

section MomentMap

open Matrix LieAlgebra.Orthogonal

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The **moment map of the cotangent-lifted rotations** of `ℝⁿ`: at `(q, p) ∈ ℝⁿ × (ℝⁿ)*` it is
the linear form `A ↦ p(A q)` on `so(n)`. -/
def rotationMomentMap (x : (n → ℝ) × StrongDual ℝ (n → ℝ)) : Module.Dual ℝ (so n ℝ) :=
  (cotangentMomentMap x).comp (LieModule.toEnd ℝ (so n ℝ) (n → ℝ)).toLinearMap

/-- The rotation moment map pairs `p` with the generated vector `A q`: `⟨μ(q, p), A⟩ = p(A q)`. -/
@[simp]
theorem rotationMomentMap_apply (x : (n → ℝ) × StrongDual ℝ (n → ℝ)) (A : so n ℝ) :
    rotationMomentMap n x A = x.2 ((A : Matrix n n ℝ) *ᵥ x.1) := by
  simp [rotationMomentMap, LieSubalgebra.coe_bracket_of_module]

/-- The rotation moment map is the restriction of the moment map of the cotangent-lifted action of
`gl(n)` along `so(n) → gl(n)`. -/
theorem rotationMomentMap_eq_comp (x : (n → ℝ) × StrongDual ℝ (n → ℝ)) :
    rotationMomentMap n x =
      (cotangentMomentMap x).comp (LieModule.toEnd ℝ (so n ℝ) (n → ℝ)).toLinearMap :=
  (rfl)

/-- **The moment map of the cotangent-lifted rotations.** On `ℝⁿ × (ℝⁿ)*` with the canonical form
`ω = Σ dpᵢ ∧ dqᵢ`, `⟨μ(q, p), A⟩ = p(A q)` is a moment map of the action of `so(n)` by the
cotangent-lifted vector fields `(q, p) ↦ (A q, -(p ∘ A))`. -/
theorem isMomentMap_rotationMomentMap :
    (strongDualCotangentSymplecticForm (V := n → ℝ)).constSmooth.IsMomentMap
      ((InfinitesimalAction.cotangentLinear (n → ℝ)).comp (LieModule.toEnd ℝ (so n ℝ) (n → ℝ)))
      (rotationMomentMap n) :=
  isMomentMap_cotangentMomentMap.comp (LieModule.toEnd ℝ (so n ℝ) (n → ℝ))

/-- **The rotation moment map is infinitesimally equivariant**: `{μ_A, μ_B} = -μ_⁅A, B⁆`. -/
theorem poissonBracket_rotationMomentMap (A B : so n ℝ) (x : (n → ℝ) × StrongDual ℝ (n → ℝ)) :
    (strongDualCotangentSymplecticForm (V := n → ℝ)).constSmooth.poissonBracket
      (fun y ↦ rotationMomentMap n y A) (fun y ↦ rotationMomentMap n y B) x =
      -rotationMomentMap n x ⁅A, B⁆ := by
  simp only [rotationMomentMap_eq_comp, LinearMap.comp_apply, LieHom.coe_toLinearMap,
    poissonBracket_cotangentMomentMap, LieHom.map_lie]

/-- **The opposite sign is not a moment map of the cotangent-lifted rotations.** For `n` with at
least two elements, `(q, p) ↦ (A ↦ -p(A q))` is not a moment map of the cotangent-lifted rotation
action for `ω = Σ dpᵢ ∧ dqᵢ`. On the connected space `ℝⁿ × (ℝⁿ)*` the negative of a moment map is
one only if the moment map is constant, and `⟨μ(eⱼ, eᵢ*), E_(i j) - E_(j i)⟩ = 1` for `i ≠ j`
while `μ(0, 0) = 0`. -/
theorem not_isMomentMap_neg_rotationMomentMap [Nontrivial n] :
    ¬ (strongDualCotangentSymplecticForm (V := n → ℝ)).constSmooth.IsMomentMap
      ((InfinitesimalAction.cotangentLinear (n → ℝ)).comp (LieModule.toEnd ℝ (so n ℝ) (n → ℝ)))
      fun x ↦ -rotationMomentMap n x := by
  rw [isMomentMap_rotationMomentMap.isMomentMap_neg_iff_forall_eq]
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  -- The infinitesimal rotation `E_(i j) - E_(j i)` in the plane of `eᵢ` and `eⱼ`.
  let A : so n ℝ := ⟨single i j 1 - single j i 1, (mem_so n ℝ _).2 <| by
    rw [transpose_sub, transpose_single, transpose_single, neg_sub]⟩
  have hA := LinearMap.congr_fun (h (Pi.single j 1, ContinuousLinearMap.proj i) 0) A
  simp [A, single_apply_of_ne, hij] at hA

end MomentMap

/-! ### Comparison with the moment map of the cotangent bundle -/

namespace CotangentBundle

open LieAlgebra.Orthogonal

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- **The cotangent moment map of a rotation action is the rotation moment map.** If a Lie group
`G` acts linearly on `ℝⁿ` and its infinitesimal action is by rotations, `ξ_V = ψ(ξ)` for a linear
map `ψ : 𝔤 → so(n)`, then the moment map of the cotangent-lifted action on `T*ℝⁿ` is, in the
global coordinates `T*ℝⁿ ≃ ℝⁿ × (ℝⁿ)*`, the rotation moment map restricted along `ψ`. -/
theorem momentMap_eq_rotationMomentMap_comp {n : Type*} [Fintype n] [DecidableEq n]
    [DistribMulAction G (n → ℝ)] [SMulCommClass G ℝ (n → ℝ)]
    [ContMDiffSMul IG 𝓘(ℝ, n → ℝ) 1 G (n → ℝ)]
    {ψ : GroupLieAlgebra IG G →ₗ[ℝ] so n ℝ}
    (hψ : ∀ ξ, fundamentalLinearMap IG G (n → ℝ) ξ = LieModule.toEnd ℝ (so n ℝ) (n → ℝ) (ψ ξ))
    (z : CotangentBundle 𝓘(ℝ, n → ℝ) (n → ℝ)) :
    momentMap IG G z = (rotationMomentMap n (modelSpaceDiffeomorph (n → ℝ) z)).comp ψ := by
  ext ξ
  simp only [momentMap_eq_cotangentMomentMap_comp_fundamentalLinearMap, rotationMomentMap_eq_comp,
    LinearMap.comp_apply, hψ, LieHom.coe_toLinearMap]

end CotangentBundle

/-! ### The cotangent-lifted orthogonal group -/

section Orthogonal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The moment map of cotangent-lifted rotations.** The moment map of the cotangent lift to
`T*V` of the action of the orthogonal group `O(V)` on `V`, `⟨μ(q, p), ξ⟩ = p(ξ_V(q))`, is the
restriction of the moment map `A ↦ p(A q)` of `gl(V)` (`TauCeti.cotangentMomentMap`) along
`so(V) → gl(V)`, read through the identification of the Lie algebra of `O(V)` with `so(V)`. -/
theorem CotangentBundle.momentMap_unitary_eq_cotangentMomentMap_comp
    (z : CotangentBundle 𝓘(ℝ, V) V) :
    CotangentBundle.momentMap (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) z =
      ((cotangentMomentMap (z.proj, z.snd)).comp
        (skewAdjointLieSubalgebra (innerₗ V)).incl.toLinearMap).comp
          (orthogonalLieAlgebraEquiv V).toLinearMap := by
  ext ξ
  -- `O(V)` acts on `V` through the inclusion `Subtype.val : O(V) → V →L[ℝ] V`.
  rw [CotangentBundle.momentMap_apply_eq_cotangentMomentMap (ρ := Subtype.val) (fun _ _ ↦ rfl)
    (Unitary.contMDiff_val.mdifferentiableAt (by simp))]
  simp

end Orthogonal

/-! ### Angular momentum in dimension three -/

section SoThree

open LieAlgebra.Orthogonal Matrix

/-- **Angular momentum.** On the linear cotangent space of `ℝ³`, the moment map `A ↦ p(A q)` of
`gl(3)`, evaluated at the infinitesimal rotation `v ↦ ξ ⨯₃ v`, is `ξ ⬝ᵥ (q ⨯₃ p)`, where the
covector `p` is identified with a vector by the dot product. -/
theorem cotangentMomentMap_crossProduct (q ξ : Fin 3 → ℝ) (p : StrongDual ℝ (Fin 3 → ℝ)) :
    cotangentMomentMap (q, p) (crossProduct ξ) =
      ξ ⬝ᵥ q ⨯₃ (dotProductEquiv ℝ (Fin 3)).symm (p : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
  have hp (w : Fin 3 → ℝ) :
      p w = (dotProductEquiv ℝ (Fin 3)).symm (p : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ⬝ᵥ w :=
    (LinearMap.congr_fun ((dotProductEquiv ℝ (Fin 3)).apply_symm_apply _) w).symm
  rw [cotangentMomentMap_apply, hp, triple_product_permutation]

/-- **The rotation moment map of `T*ℝ³` is the angular momentum.** Restricted along
`so(3) → gl(3)`, the moment map `A ↦ p(A q)` of the cotangent-lifted linear action is the
functional `ν_(q ⨯₃ p) : û ↦ (q ⨯₃ p) ⬝ᵥ u` of `so(3)*` (`TauCeti.soThreeDualEquiv`), where the
covector `p` is identified with a vector by the dot product. -/
theorem cotangentMomentMap_comp_eq_soThreeDualEquiv_cross
    (x : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    (cotangentMomentMap x).comp
        ((lieEquivMatrix' (R := ℝ) (n := Fin 3)).symm.toLieHom.comp (so (Fin 3) ℝ).incl :
          so (Fin 3) ℝ →ₗ[ℝ] Module.End ℝ (Fin 3 → ℝ)) =
      soThreeDualEquiv ℝ (x.1 ⨯₃ (dotProductEquiv ℝ (Fin 3)).symm (x.2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)) := by
  ext A
  obtain ⟨u, rfl⟩ := (soThreeEquiv ℝ).surjective A
  -- The matrix `û` acts on `ℝ³` as `v ↦ u ⨯₃ v`.
  have hu : (lieEquivMatrix' (R := ℝ) (n := Fin 3)).symm (crossProductMatrix ℝ u) =
      crossProduct u :=
    LinearMap.ext fun v ↦ by
      rw [lieEquivMatrix'_symm_apply, Matrix.mulVecLin_apply, crossProductMatrix_mulVec]
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.comp_apply,
    LieSubalgebra.coe_incl, coe_soThreeEquiv, LieEquiv.coe_toLieHom, hu]
  rw [cotangentMomentMap_crossProduct, soThreeDualEquiv_apply_soThreeEquiv, dotProduct_comm]

/-- **Angular momentum is a moment map.** On the linear cotangent space `ℝ³ × (ℝ³)*`, the angular
momentum `(q, p) ↦ ν_(q ⨯₃ p) ∈ so(3)*` is a moment map of the cotangent-lifted infinitesimal
rotations `(q, p) ↦ (A q, -(p ∘ A))`, `A ∈ so(3)`. -/
theorem isMomentMap_soThreeDualEquiv_cross :
    (strongDualCotangentSymplecticForm (V := Fin 3 → ℝ)).constSmooth.IsMomentMap
      ((InfinitesimalAction.cotangentLinear (Fin 3 → ℝ)).comp
        ((lieEquivMatrix' (R := ℝ) (n := Fin 3)).symm.toLieHom.comp (so (Fin 3) ℝ).incl))
      fun x ↦ soThreeDualEquiv ℝ
        (x.1 ⨯₃ (dotProductEquiv ℝ (Fin 3)).symm (x.2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)) := by
  simpa only [cotangentMomentMap_comp_eq_soThreeDualEquiv_cross] using
    (isMomentMap_cotangentMomentMap (V := Fin 3 → ℝ)).comp
      ((lieEquivMatrix' (R := ℝ) (n := Fin 3)).symm.toLieHom.comp (so (Fin 3) ℝ).incl)

end SoThree

section AngularMomentum

open LieAlgebra.Orthogonal Matrix

/-- The **angular momentum** `q ⨯₃ p` of a point `(q, p)` of `ℝ³ × (ℝ³)*`, where the covector `p`
is read as the vector `(p e₀, p e₁, p e₂)` of its values on the standard basis. -/
def cotangentAngularMomentum (x : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  x.1 ⨯₃ (dotProductEquiv ℝ (Fin 3)).symm (x.2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)

/-- The angular momentum is `q ⨯₃ p`, with `p` read as the vector of its values on the standard
basis. -/
theorem cotangentAngularMomentum_apply (x : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    cotangentAngularMomentum x = x.1 ⨯₃ fun i ↦ x.2 (Pi.single i 1) := by
  rw [cotangentAngularMomentum]
  refine congrArg (x.1 ⨯₃ ·) (funext fun i ↦ ?_)
  rw [dotProductEquiv_symm_apply, LinearMap.coe_single, ContinuousLinearMap.coe_coe]

/-- **Every vector is an angular momentum**: every `m ∈ ℝ³` is `q ⨯₃ p` for some point `(q, p)` of
`ℝ³ × (ℝ³)*`. -/
theorem cotangentAngularMomentum_surjective : Function.Surjective cotangentAngularMomentum := by
  intro m
  obtain ⟨q, p, hqp⟩ := exists_cross_eq m
  refine ⟨(q, LinearMap.toContinuousLinearMap (dotProductEquiv ℝ (Fin 3) p)), ?_⟩
  rw [cotangentAngularMomentum, ← hqp, LinearMap.coe_toContinuousLinearMap,
    LinearEquiv.symm_apply_apply]

/-- **The lifted rotation moment map is the angular momentum.** For the rotation `ξ̂ = (v ↦ ξ ⨯₃ v)`
of `ℝ³`, `⟨μ(q, p), ξ̂⟩ = p(ξ ⨯₃ q) = ξ ⬝ᵥ (q ⨯₃ p)`, by the scalar triple product. -/
theorem rotationMomentMap_soThreeEquiv (x : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ))
    (ξ : Fin 3 → ℝ) :
    rotationMomentMap (Fin 3) x (soThreeEquiv ℝ ξ) = ξ ⬝ᵥ cotangentAngularMomentum x := by
  -- The covector `p` is the dot product with the vector of its values on the standard basis.
  have hp (v : Fin 3 → ℝ) :
      x.2 v = (dotProductEquiv ℝ (Fin 3)).symm (x.2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ⬝ᵥ v := by
    rw [← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe]
  simp only [rotationMomentMap_apply, coe_soThreeEquiv, crossProductMatrix_mulVec, hp,
    cotangentAngularMomentum]
  exact triple_product_permutation _ _ _

/-- **The moment map of the cotangent-lifted rotations of `ℝ³` is the angular momentum.** Under the
identification of `ℝ³` with `so(3)*` by the dot product and the hat map, `μ(q, p) = q ⨯₃ p`. -/
theorem rotationMomentMap_eq_soThreeDualEquiv_cotangentAngularMomentum
    (x : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    rotationMomentMap (Fin 3) x = soThreeDualEquiv ℝ (cotangentAngularMomentum x) := by
  refine LinearMap.ext fun A ↦ ?_
  obtain ⟨ξ, rfl⟩ := (soThreeEquiv ℝ).surjective A
  rw [rotationMomentMap_soThreeEquiv, soThreeDualEquiv_apply_soThreeEquiv, dotProduct_comm]

/-- **The opposite pairing does not give a moment map.** On `ℝ³ × (ℝ³)*`, the map
`(q, p) ↦ ν_(p ⨯₃ q)`, with `p` read as the vector of its values on the standard basis, is not a
moment map of the cotangent-lifted rotations for `ω = Σ dpᵢ ∧ dqᵢ`. It is the negative of the
angular momentum `ν_(q ⨯₃ p)`, which is the moment map
(`TauCeti.rotationMomentMap_eq_soThreeDualEquiv_cotangentAngularMomentum`). -/
theorem not_isMomentMap_soThreeDualEquiv_cross_swap :
    ¬ (strongDualCotangentSymplecticForm (V := Fin 3 → ℝ)).constSmooth.IsMomentMap
      ((InfinitesimalAction.cotangentLinear (Fin 3 → ℝ)).comp
        ((lieEquivMatrix' (R := ℝ) (n := Fin 3)).symm.toLieHom.comp (so (Fin 3) ℝ).incl))
      fun x ↦ soThreeDualEquiv ℝ ((fun i ↦ x.2 (Pi.single i 1)) ⨯₃ x.1) := by
  -- The matrix of `A ∈ so(3)` acts on `ℝ³` through the Lie module structure.
  have hA : (lieEquivMatrix' (R := ℝ) (n := Fin 3)).symm.toLieHom.comp (so (Fin 3) ℝ).incl =
      LieModule.toEnd ℝ (so (Fin 3) ℝ) (Fin 3 → ℝ) :=
    LieHom.ext fun A ↦ LinearMap.ext fun v ↦ by simp [LieSubalgebra.coe_bracket_of_module]
  have hμ : (fun x : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ) ↦
      soThreeDualEquiv ℝ ((fun i ↦ x.2 (Pi.single i 1)) ⨯₃ x.1)) =
      fun x ↦ -rotationMomentMap (Fin 3) x := funext fun x ↦ by
    rw [rotationMomentMap_eq_soThreeDualEquiv_cotangentAngularMomentum, ← map_neg,
      cotangentAngularMomentum_apply, cross_anticomm]
  rw [hA, hμ]
  exact not_isMomentMap_neg_rotationMomentMap

/-- **The Poisson brackets of angular momentum.** The components `ξ ⬝ᵥ L` of the angular momentum
`L = q ⨯₃ p` close under the Poisson bracket of `ℝ³ × (ℝ³)*` into minus the cross product:
`{ξ ⬝ᵥ L, η ⬝ᵥ L} = -(ξ ⨯₃ η) ⬝ᵥ L`. -/
theorem poissonBracket_dotProduct_cotangentAngularMomentum (ξ η : Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    (strongDualCotangentSymplecticForm (V := Fin 3 → ℝ)).constSmooth.poissonBracket
      (fun y ↦ ξ ⬝ᵥ cotangentAngularMomentum y) (fun y ↦ η ⬝ᵥ cotangentAngularMomentum y) x =
      -((ξ ⨯₃ η) ⬝ᵥ cotangentAngularMomentum x) := by
  simp only [← rotationMomentMap_soThreeEquiv, poissonBracket_rotationMomentMap, lie_soThreeEquiv]

end AngularMomentum

/-! ### Angular momentum in the plane -/

section PlanarAngularMomentum

open LieAlgebra.Orthogonal Matrix

/-- The **planar angular momentum** `q₀ p₁ - q₁ p₀` of a point `(q, p)` of `ℝ² × (ℝ²)*`, where
`pᵢ = p eᵢ` are the values of the covector `p` on the standard basis. -/
def cotangentPlanarAngularMomentum (x : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  x.1 0 * x.2 (Pi.single 1 1) - x.1 1 * x.2 (Pi.single 0 1)

/-- The planar angular momentum of `(q, p)` is `q₀ p(e₁) - q₁ p(e₀)`. -/
@[simp]
theorem cotangentPlanarAngularMomentum_apply (q : Fin 2 → ℝ) (p : StrongDual ℝ (Fin 2 → ℝ)) :
    cotangentPlanarAngularMomentum (q, p) = q 0 * p (Pi.single 1 1) - q 1 * p (Pi.single 0 1) :=
  (rfl)

/-- **The lifted rotation moment map of the plane is the angular momentum.** Every element `A` of
`so(2)` (an infinitesimal rotation of `ℝ²`) is the multiple `A₁₀ J` of the quarter turn
`J = (e₀ ↦ e₁, e₁ ↦ -e₀)`, and
`⟨μ(q, p), A⟩ = p(A q) = A₁₀ (q₀ p₁ - q₁ p₀)`. -/
theorem rotationMomentMap_fin_two (x : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ))
    (A : so (Fin 2) ℝ) :
    rotationMomentMap (Fin 2) x A =
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * cotangentPlanarAngularMomentum x := by
  -- A skew-symmetric `2 × 2` matrix has zero diagonal and `A₀₁ = -A₁₀`.
  have hA (i j : Fin 2) :
      (A : Matrix (Fin 2) (Fin 2) ℝ) j i = -(A : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    simpa using congrFun₂ ((mem_so (Fin 2) ℝ _).1 A.property) i j
  have h00 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by linarith [hA 0 0]
  have h11 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by linarith [hA 1 1]
  have hv : (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.1 =
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 • (x.1 0 • Pi.single 1 1 - x.1 1 • Pi.single 0 1) := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h00, h11, hA 1 0]
  rw [rotationMomentMap_apply, hv, cotangentPlanarAngularMomentum]
  simp only [map_smul, map_sub, smul_eq_mul]

end PlanarAngularMomentum

/-! ### Angular momentum on Euclidean three-space -/

section EuclideanThree

open Matrix WithLp
open scoped InnerProductSpace

namespace CotangentBundle

/-- The **angular momentum** `q ⨯₃ p` of a covector `p` at the point `q` of Euclidean three-space,
where `p` is read as a vector through the inner product. -/
def angularMomentum
    (z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 3) :=
  toLp 2 (ofLp z.proj ⨯₃
    ofLp ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm z.snd))

/-- The angular momentum is `q ⨯₃ p`, with `p` read as a vector through the inner product. -/
theorem angularMomentum_def
    (z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    angularMomentum z = toLp 2 (ofLp z.proj ⨯₃
      ofLp ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm z.snd)) :=
  (rfl)

/-- The angular momentum pairs with an axis `u` by the scalar triple product: `⟪u, q ⨯₃ p⟫` is
the value of `p` on the velocity `u ⨯₃ q` of `q` under the infinitesimal rotation about `u`. -/
theorem inner_angularMomentum
    (z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, angularMomentum z⟫_ℝ = z.snd (euclideanCrossProduct u z.proj) := by
  -- Read `p` as the vector `p♯` with `p = ⟪p♯, ·⟫`; then this is the triple product identity
  -- `u ⬝ᵥ (q ⨯₃ p♯) = p♯ ⬝ᵥ (u ⨯₃ q)`.
  refine Eq.trans ?_ (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 3)) (x := euclideanCrossProduct u z.proj) (y := z.snd))
  have key (q p : EuclideanSpace ℝ (Fin 3)) :
      ⟪u, toLp 2 (ofLp q ⨯₃ ofLp p)⟫_ℝ = ⟪p, euclideanCrossProduct u q⟫_ℝ := by
    simp only [euclideanCrossProduct_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm, dotProduct_comm _ (ofLp p), triple_product_permutation,
      triple_product_permutation]
  rw [angularMomentum_def]
  exact key _ _

/-- **The moment map of the cotangent-lifted rotations of `ℝ³` is the angular momentum.** For the
orthogonal group `O(3)` acting on Euclidean three-space, the moment map `⟨μ(q, p), ξ⟩ = p(ξ q)` of
the cotangent-lifted action on `T*ℝ³` pairs the element `ξ` of the Lie algebra whose
infinitesimal rotation is `v ↦ u ⨯₃ v` with the angular momentum: `⟨μ(q, p), ξ⟩ = ⟪u, q ⨯₃ p⟫`.
Here the Lie algebra of `O(3)` is identified with `so(3)` by `TauCeti.orthogonalLieAlgebraEquiv`
and `so(3)` with `ℝ³` by the hat map `TauCeti.euclideanSoThreeEquiv`. -/
theorem momentMap_unitary_apply_eq_inner_angularMomentum
    (z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (ξ : GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
      (unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))) :
    momentMap (Unitary.model (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
        (unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) z ξ =
      ⟪euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv (EuclideanSpace ℝ (Fin 3)) ξ),
        angularMomentum z⟫_ℝ := by
  rw [inner_angularMomentum, momentMap_unitary_eq_cotangentMomentMap_comp]
  obtain ⟨u, hu⟩ := euclideanSoThreeEquiv.surjective
    (orthogonalLieAlgebraEquiv (EuclideanSpace ℝ (Fin 3)) ξ)
  simp only [LinearMap.comp_apply, LieEquiv.coe_toLieHom, ← hu, LinearEquiv.symm_apply_apply,
    LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, cotangentMomentMap_apply]
  exact congrArg z.snd (LinearMap.congr_fun (coe_euclideanSoThreeEquiv u) z.proj)

end CotangentBundle

end EuclideanThree

end TauCeti
