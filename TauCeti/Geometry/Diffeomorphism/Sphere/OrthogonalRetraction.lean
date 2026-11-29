/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Diffeomorphism.Sphere.Frame
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
import TauCeti.Geometry.Diffeomorphism.Inversion
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Topology.Algebra.GroupAction.EquivariantSplitting
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.Homotopy.HomotopyEquiv
import TauCeti.Topology.Instances.Matrix

/-!
# The orthogonal retraction of the diffeomorphism group of a sphere

Let `Sⁿ` be the unit sphere of `ℝⁿ⁺¹ = EuclideanSpace ℝ (Fin (n + 1))`, fix a point `p` of it, and
let `1 ≤ m`. This file builds a continuous retraction of the weak Whitney space `Diff(Sⁿ)` of
`C^m` diffeomorphisms onto the reference copy of the orthogonal group `O(n + 1)`, the image of
`TauCeti.orthogonalToDiffSphere n m`, and deduces that `Diff(Sⁿ)` is homeomorphic to `O(n + 1)`
times the fibre of the retraction over the identity.

The construction starts from the frame `TauCeti.sphereFrame p f` of a diffeomorphism `f` at `p`:
the point `f p` followed by the derivative of `f` at `p` applied to the standard basis of the
tangent model. It is a basis (`TauCeti.linearIndependent_sphereFrame_diffeomorph`), each of its
vectors depends continuously on `f` (`TauCeti.continuous_sphereFrame_diffeomorph`), and
postcomposing `f` with an orthogonal transformation `A`, that is, passing to `A ∘ f`, applies `A` to
every frame vector (`TauCeti.sphereFrame_unitSphereEquiv_comp`). The orthogonal factor of the
Iwasawa decomposition `TauCeti.iwasawaHomeomorph` of the matrix of this frame
(`Matrix.GeneralLinearGroup.iwasawaUnitaryFactor`), that is, its Gram–Schmidt
orthonormalisation, therefore depends continuously and `O(n + 1)`-equivariantly on `f`.
Normalised to be `1` at the identity, it is the retraction
`r := TauCeti.diffSphereToOrthogonal p hm`, with

* `r (orthogonalToDiffSphere n m A * f) = A * r f`, so `r (orthogonalToDiffSphere n m A) = A`;
* `orthogonalToDiffSphere n m (r f) p = f p`: the orthogonal map it produces agrees with `f` at
  the base point.

Equivariance splits `Diff(Sⁿ)` as a product, `f ↦ (r f, (orthogonalToDiffSphere n m (r f))⁻¹ * f)`
(`TauCeti.diffSphereHomeomorphProd`, an instance of the general splitting
`TauCeti.homeomorphProdFiber` along an equivariant map to the acting group), the second factor
being the fibre `{f | r f = 1}`: the diffeomorphisms fixing `p` whose frame there has the same
Gram–Schmidt orthonormalisation as the frame of the identity
(`TauCeti.diffSphereToOrthogonal_eq_one_iff`). Consequently, if that fibre is contractible, then
the reference inclusion is a homotopy equivalence with homotopy inverse `r`
(`TauCeti.orthogonalToDiffSphereHomotopyEquiv`), since the inclusion of a slice of a product with a
contractible factor is a homotopy equivalence, with homotopy inverse the projection
(`ContinuousMap.HomotopyEquiv.prodContractibleAt`). For `n = 3` this reduces
the Smale conjecture to the contractibility of the fibre
(`TauCeti.smaleConjecture_of_contractibleSpace`, in
`TauCeti.Geometry.Diffeomorphism.Smale.OrthogonalRetraction`); for `n = 2` the same reduction
applies to Smale's theorem `Diff(S²) ≃ O(3)`. This is the first step of the arguments of Smale and
Hatcher, which identify the fibre, up to homotopy, with the diffeomorphisms of the disc `Dⁿ`
fixing a neighbourhood of its boundary.

The second step makes the derivative at `p` the identity. The frame of `f` in the fibre is the
frame of the identity times an upper triangular matrix `b` with positive diagonal. Postcomposing
`f` with the radial projection `x ↦ ‖A x‖⁻¹ • A x` of the linear automorphism `A` of `ℝⁿ⁺¹` sending
the frame of `f` to `(1 - t)` times it plus `t` times the frame of the identity replaces `b` by
`(1 - t) • b + t • 1`, which is again upper triangular with positive diagonal. As `t` runs from `0`
to `1` this deforms the fibre onto the diffeomorphisms whose frame at `p` is the frame of the
identity, that is, which fix `p` with derivative the identity there, fixing those throughout
(`TauCeti.diffSphereFrameDeformation`). So the fibre is homotopy equivalent to that subspace
(`TauCeti.diffSphereFrameHomotopyEquiv`), and contractible exactly when it is
(`TauCeti.contractibleSpace_diffSphereToOrthogonal_eq_one_iff`).

## Main definitions

* `TauCeti.diffSphereToOrthogonal p hm`: the orthogonal retraction `Diff(Sⁿ) → O(n + 1)`.
* `TauCeti.diffSphereHomeomorphProd p hm`: the homeomorphism of `Diff(Sⁿ)` with `O(n + 1)` times
  the fibre of the retraction over `1`.
* `TauCeti.orthogonalToDiffSphereHomotopyEquiv p hm`: for a contractible fibre, the reference
  inclusion as a homotopy equivalence.
* `TauCeti.diffSphereFrameRetraction p hm`: the retraction of the fibre onto the diffeomorphisms
  with the frame of the identity at `p`, a left inverse of their inclusion
  `ContinuousMap.inclusion (TauCeti.setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm)`.
* `TauCeti.diffSphereFrameDeformation p hm`: the deformation of the fibre onto them, relative to
  them.
* `TauCeti.diffSphereFrameHomotopyEquiv p hm`: the inclusion as a homotopy equivalence.

## Main results

* `TauCeti.continuous_diffSphereToOrthogonal`: the retraction is continuous.
* `TauCeti.diffSphereToOrthogonal_orthogonalToDiffSphere_mul`,
  `TauCeti.diffSphereToOrthogonal_orthogonalToDiffSphere`: it is `O(n + 1)`-equivariant and a
  left inverse of the reference inclusion.
* `TauCeti.orthogonalToDiffSphere_diffSphereToOrthogonal_apply_self`: it agrees with `f` at `p`.
* `TauCeti.diffSphereToOrthogonal_eq_iff`: `r f = A` exactly when the frame of `f` is the frame of
  `orthogonalToDiffSphere n m A` times an upper triangular matrix with positive diagonal.
* `TauCeti.diffSphereToOrthogonal_eq_one_iff`: `f` lies in the fibre over `1` exactly when its
  frame is the frame of the identity times an upper triangular matrix with positive diagonal; in
  particular it fixes `p` (`TauCeti.apply_eq_self_of_diffSphereToOrthogonal_eq_one`), and every
  diffeomorphism equal to the identity near `p` lies in it
  (`TauCeti.diffSphereToOrthogonal_eq_one_of_eventuallyEq_id`), as does every diffeomorphism with
  the frame of the identity (`TauCeti.diffSphereToOrthogonal_eq_one_of_sphereFrame_eq`).
* `TauCeti.sphereFrame_diffSphereFrameDeformation_apply`: the frame of the deformation at time `t`
  is `1 - t` times the frame of `f` plus `t` times the frame of the identity.
* `TauCeti.contractibleSpace_diffSphereToOrthogonal_eq_one_iff`: the fibre is contractible exactly
  when the diffeomorphisms with the frame of the identity at `p` form a contractible space.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
* A. Hatcher, *A proof of the Smale conjecture, Diff(S³) ≃ O(4)*, Ann. of Math. 117 (1983),
  553–607.
-/

public section

open Metric Matrix Function Filter
open scoped Manifold ContDiff EuclideanSpace Topology InnerProductSpace TauCeti.ManifoldWeakWhitney
  TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {n : ℕ} {m : ℕ∞ω}

section Retraction

variable (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The matrix whose columns are the frame of `f` at `p`. -/
private noncomputable def frameMatrix (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (sphereFrame p f j).ofLp i

private theorem frameMatrix_apply (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (i j : Fin (n + 1)) :
    frameMatrix p f i j = (sphereFrame p f j).ofLp i :=
  rfl

private theorem col_frameMatrix (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (j : Fin (n + 1)) :
    (frameMatrix p f).col j = (sphereFrame p f j).ofLp :=
  rfl

private theorem isUnit_frameMatrix (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    IsUnit (frameMatrix p f) := by
  have hcol : (frameMatrix p f).col =
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap ∘ sphereFrame p f :=
    funext fun j ↦ (col_frameMatrix p f j).trans (WithLp.linearEquiv_apply 2 ℝ _ _).symm
  rw [← linearIndependent_col_iff_isUnit, hcol]
  exact (linearIndependent_sphereFrame_diffeomorph p hm f).map' _ (WithLp.linearEquiv 2 ℝ _).ker

/-- The frame matrix of a diffeomorphism, as an invertible matrix. -/
private noncomputable def frameGL (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) : GL (Fin (n + 1)) ℝ :=
  (isUnit_frameMatrix p hm f).unit

private theorem coe_frameGL (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    (frameGL p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = frameMatrix p f :=
  (isUnit_frameMatrix p hm f).unit_spec

private theorem continuous_frameGL (hm : 1 ≤ m) : Continuous (frameGL (m := m) p hm) := by
  refine IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.isInducing.continuous_iff.mpr
    (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_apply, coe_frameGL, frameMatrix_apply]
  exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
    ((continuous_apply j).comp (continuous_sphereFrame_diffeomorph p hm)))

/-- Composing with an orthogonal transformation multiplies the frame matrix by it. -/
private theorem frameGL_orthogonalToDiffSphere_mul (hm : 1 ≤ m)
    (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    frameGL p hm (orthogonalToDiffSphere n m A * f) = Unitary.toUnits A * frameGL p hm f := by
  refine Units.ext ?_
  have hcoe : ⇑(orthogonalToDiffSphere n m A * f) =
      (UnitaryGroup.toLinearIsometryEquiv A).unitSphereEquiv ∘ f := by
    rw [Diffeomorph.coe_mul, coe_orthogonalToDiffSphere]
  rw [Units.val_mul, Unitary.val_toUnits_apply, coe_frameGL, coe_frameGL, ← col_inj]
  -- Column by column: the `j`-th frame vector of `A ∘ f` is `A` applied to that of `f`.
  funext j
  rw [col_mul_eq_mulVec_col, col_frameMatrix, col_frameMatrix, hcoe,
    sphereFrame_unitSphereEquiv_comp, Function.comp_apply,
    UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]

/-- The first column of the orthogonal factor of the frame matrix is `f p`. -/
private theorem col_zero_iwasawaUnitaryFactor_frameGL (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    ((frameGL p hm f).iwasawaUnitaryFactor : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).col 0 =
      (f p : EuclideanSpace ℝ (Fin (n + 1))).ofLp := by
  have hcol : (frameGL p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).col 0 =
      (f p : EuclideanSpace ℝ (Fin (n + 1))).ofLp := by
    rw [coe_frameGL, col_frameMatrix, sphereFrame_zero]
  refine ((frameGL p hm f).col_zero_iwasawaUnitaryFactor ?_).trans hcol
  have h := EuclideanSpace.inner_eq_star_dotProduct (f p : EuclideanSpace ℝ (Fin (n + 1)))
    (f p : EuclideanSpace ℝ (Fin (n + 1)))
  rw [star_trivial, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at h
  rw [hcol, star_trivial, ← h]

/-- **The orthogonal retraction of the diffeomorphism group of a sphere.** For `1 ≤ m` and a point
`p` of `Sⁿ`, it sends a `C^m` diffeomorphism `f` to the orthogonal factor of the frame of `f` at `p`
(the Gram–Schmidt orthonormalisation of `f p` and of the derivative of `f` at `p`), corrected by
that of the identity so that the identity goes to `1`. It is continuous
(`TauCeti.continuous_diffSphereToOrthogonal`), equivariant
(`TauCeti.diffSphereToOrthogonal_orthogonalToDiffSphere_mul`), a left inverse of the reference
inclusion (`TauCeti.diffSphereToOrthogonal_orthogonalToDiffSphere`), and its value agrees with `f`
at `p` (`TauCeti.orthogonalToDiffSphere_diffSphereToOrthogonal_apply_self`). -/
noncomputable def diffSphereToOrthogonal (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  (frameGL p hm f).iwasawaUnitaryFactor * (frameGL p hm 1).iwasawaUnitaryFactor⁻¹

/-- The matrix of frame coordinates `v` against the frame of `g` gives the corresponding linear
combination of the frame vectors. -/
private theorem frameMatrix_mulVec
    (g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v : Fin (n + 1) → ℝ) :
    frameMatrix p g *ᵥ v = (∑ i, v i • sphereFrame p g i).ofLp := by
  rw [mulVec_eq_sum, WithLp.ofLp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [op_smul_eq_smul, WithLp.ofLp_smul, ← col_frameMatrix, col_def]

variable (hm : 1 ≤ m)

/-- The orthogonal retraction is continuous for the weak Whitney topology. -/
theorem continuous_diffSphereToOrthogonal :
    Continuous (diffSphereToOrthogonal (n := n) (m := m) p hm) :=
  (GeneralLinearGroup.continuous_iwasawaUnitaryFactor.comp (continuous_frameGL p hm)).mul
    continuous_const

/-- The orthogonal retraction is equivariant for left multiplication by orthogonal maps. -/
@[simp]
theorem diffSphereToOrthogonal_orthogonalToDiffSphere_mul
    (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    diffSphereToOrthogonal p hm (orthogonalToDiffSphere n m A * f) =
      A * diffSphereToOrthogonal p hm f := by
  simp only [diffSphereToOrthogonal, frameGL_orthogonalToDiffSphere_mul,
    GeneralLinearGroup.iwasawaUnitaryFactor_toUnits_mul, mul_assoc]

/-- The orthogonal retraction sends the identity to `1`. -/
@[simp]
theorem diffSphereToOrthogonal_one : diffSphereToOrthogonal (n := n) (m := m) p hm 1 = 1 :=
  mul_inv_cancel _

/-- The orthogonal retraction is a left inverse of the reference inclusion
`O(n + 1) → Diff(Sⁿ)`. -/
@[simp]
theorem diffSphereToOrthogonal_orthogonalToDiffSphere (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    diffSphereToOrthogonal p hm (orthogonalToDiffSphere n m A) = A := by
  simpa using diffSphereToOrthogonal_orthogonalToDiffSphere_mul p hm A 1

/-- The orthogonal map produced by the retraction agrees with the diffeomorphism at the base
point. -/
@[simp]
theorem orthogonalToDiffSphere_diffSphereToOrthogonal_apply_self
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    orthogonalToDiffSphere n m (diffSphereToOrthogonal p hm f) p = f p := by
  set K₁ := (frameGL p hm 1).iwasawaUnitaryFactor
  -- `r f * K₁` is the orthogonal factor of the frame of `f`.
  have hK : diffSphereToOrthogonal p hm f * K₁ = (frameGL p hm f).iwasawaUnitaryFactor :=
    inv_mul_cancel_right _ _
  apply Subtype.ext
  apply WithLp.ofLp_injective
  -- `K₁` sends `e₀` to `p`, and `r f * K₁` sends it to `f p`.
  calc (orthogonalToDiffSphere n m (diffSphereToOrthogonal p hm f) p :
          EuclideanSpace ℝ (Fin (n + 1))).ofLp
      = (diffSphereToOrthogonal p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
          (p : EuclideanSpace ℝ (Fin (n + 1))).ofLp :=
        ofLp_orthogonalToDiffSphere_apply n m _ p
    _ = (diffSphereToOrthogonal p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
          ((K₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1) := by
        rw [mulVec_single_one, col_zero_iwasawaUnitaryFactor_frameGL, Diffeomorph.one_apply]
    _ = ((diffSphereToOrthogonal p hm f * K₁ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1 := by
        rw [mulVec_mulVec, Submonoid.coe_mul]
    _ = (f p : EuclideanSpace ℝ (Fin (n + 1))).ofLp := by
        rw [hK, mulVec_single_one, col_zero_iwasawaUnitaryFactor_frameGL]

/-- A diffeomorphism in the fibre of the orthogonal retraction over `1` fixes the base point. -/
theorem apply_eq_self_of_diffSphereToOrthogonal_eq_one
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : diffSphereToOrthogonal p hm f = 1) : f p = p := by
  rw [← orthogonalToDiffSphere_diffSphereToOrthogonal_apply_self p hm f, hf, map_one,
    Diffeomorph.one_apply]

/-- Two frames are related by a matrix `B` exactly when the frame matrices are. -/
private theorem frameMatrix_eq_mul_iff
    (f g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    frameMatrix p f = frameMatrix p g * B ↔
      ∀ j, sphereFrame p f j = ∑ i, B i j • sphereFrame p g i := by
  -- Column by column, through the coordinates `ofLp` of `ℝⁿ⁺¹`.
  rw [← col_inj, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [col_mul_eq_mulVec_col, col_frameMatrix, frameMatrix_mulVec,
    (WithLp.ofLp_injective 2).eq_iff]
  simp only [col_apply]

/-- **The values of the orthogonal retraction.** A diffeomorphism `f` is sent to the orthogonal
matrix `A` exactly when its frame at `p` is obtained from the frame of
`orthogonalToDiffSphere n m A` by an upper triangular matrix with positive diagonal, that is, when
the two frames have the same Gram–Schmidt orthonormalisation. -/
theorem diffSphereToOrthogonal_eq_iff
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m)
    (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    diffSphereToOrthogonal p hm f = A ↔
      ∃ b ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ, ∀ j,
        sphereFrame p f j = ∑ i, (b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
          sphereFrame p (orthogonalToDiffSphere n m A) i := by
  set g := orthogonalToDiffSphere n m A
  -- `r f = r g` says that the frame matrices of `f` and of `g` have the same orthogonal factor,
  -- that is, they differ by a positive upper triangular matrix.
  conv_lhs => rw [← diffSphereToOrthogonal_orthogonalToDiffSphere p hm A]
  rw [diffSphereToOrthogonal, diffSphereToOrthogonal, mul_left_inj,
    GeneralLinearGroup.iwasawaUnitaryFactor_eq_iwasawaUnitaryFactor_iff]
  have hframe (b : GL (Fin (n + 1)) ℝ) : frameGL p hm f = frameGL p hm g * b ↔
      ∀ j, sphereFrame p f j = ∑ i, (b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
        sphereFrame p g i := by
    rw [← frameMatrix_eq_mul_iff, ← Units.val_inj, Units.val_mul, coe_frameGL, coe_frameGL]
  refine ⟨fun h ↦ ⟨_, h, (hframe _).mp (mul_inv_cancel_left _ _).symm⟩, ?_⟩
  rintro ⟨b, hb, hfb⟩
  rwa [(hframe b).mpr hfb, inv_mul_cancel_left]

/-- **The fibre of the orthogonal retraction.** A diffeomorphism `f` is sent to `1` exactly when
its frame at `p` is obtained from the frame of the identity by an upper triangular matrix with
positive diagonal, that is, when the two frames have the same Gram–Schmidt orthonormalisation.
In particular `f p = p` (`TauCeti.apply_eq_self_of_diffSphereToOrthogonal_eq_one`). -/
theorem diffSphereToOrthogonal_eq_one_iff
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    diffSphereToOrthogonal p hm f = 1 ↔
      ∃ b ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ, ∀ j,
        sphereFrame p f j =
          ∑ i, (b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j • sphereFrame p id i := by
  rw [diffSphereToOrthogonal_eq_iff, map_one, Diffeomorph.coe_one]

/-- A diffeomorphism whose frame at `p` is the frame of the identity lies in the fibre of the
orthogonal retraction over `1`. -/
theorem diffSphereToOrthogonal_eq_one_of_sphereFrame_eq
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : sphereFrame p f = sphereFrame p id) :
    diffSphereToOrthogonal p hm f = 1 :=
  (diffSphereToOrthogonal_eq_one_iff p hm f).mpr
    ⟨1, one_mem _, fun j ↦ by simp [hf, Matrix.one_apply]⟩

/-- A diffeomorphism equal to the identity near `p` lies in the fibre of the orthogonal retraction
over `1`: its frame at `p` is the frame of the identity. -/
theorem diffSphereToOrthogonal_eq_one_of_eventuallyEq_id
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m} (hf : ⇑f =ᶠ[𝓝 p] id) :
    diffSphereToOrthogonal p hm f = 1 :=
  diffSphereToOrthogonal_eq_one_of_sphereFrame_eq p hm hf.sphereFrame_eq

end Retraction

section Product

variable (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hm : 1 ≤ m)

/-- The action of `O(n + 1)` on `Diff(Sⁿ)` by left multiplication through the reference
inclusion. -/
private noncomputable abbrev orthogonalMulAction :
    MulAction (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
      (Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :=
  MulAction.compHom _ (orthogonalToDiffSphere n m)

attribute [local instance] orthogonalMulAction

/-- An orthogonal matrix acts on `Diff(Sⁿ)` by left multiplication with its diffeomorphism. -/
private theorem orthogonal_smul_def (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    A • f = orthogonalToDiffSphere n m A * f :=
  MulAction.compHom_smul_def _ _ _

private theorem continuousSMul_orthogonalMulAction :
    ContinuousSMul (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
      (Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :=
  ⟨(((continuous_orthogonalToDiffSphere n m).comp continuous_fst).mul continuous_snd).congr
    fun x ↦ (orthogonal_smul_def x.1 x.2).symm⟩

attribute [local instance] continuousSMul_orthogonalMulAction

/-- **`Diff(Sⁿ)` is `O(n + 1)` times the fibre of the orthogonal retraction.** The homeomorphism
sends `f` to `(r f, A⁻¹ f)`, where `r f = diffSphereToOrthogonal p hm f` and `A` is the
diffeomorphism induced by `r f`; its inverse multiplies the two factors. It is the splitting
`TauCeti.homeomorphProdFiber` for the action of `O(n + 1)` on `Diff(Sⁿ)` by left multiplication
through the reference inclusion, along the equivariant retraction. -/
noncomputable def diffSphereHomeomorphProd :
    Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m ≃ₜ
      Matrix.orthogonalGroup (Fin (n + 1)) ℝ ×
        {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
          diffSphereToOrthogonal p hm f = 1} :=
  homeomorphProdFiber (diffSphereToOrthogonal p hm) (continuous_diffSphereToOrthogonal p hm)
    fun A f ↦ by rw [orthogonal_smul_def, diffSphereToOrthogonal_orthogonalToDiffSphere_mul]

@[simp]
theorem diffSphereHomeomorphProd_apply_fst
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    (diffSphereHomeomorphProd p hm f).1 = diffSphereToOrthogonal p hm f :=
  homeomorphProdFiber_apply_fst f

@[simp]
theorem coe_diffSphereHomeomorphProd_apply_snd
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    ((diffSphereHomeomorphProd p hm f).2 : Diff (𝓡 n) _ m) =
      (orthogonalToDiffSphere n m (diffSphereToOrthogonal p hm f))⁻¹ * f :=
  by rw [diffSphereHomeomorphProd, coe_homeomorphProdFiber_apply_snd, orthogonal_smul_def, map_inv]

@[simp]
theorem diffSphereHomeomorphProd_symm_apply
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ×
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1}) :
    (diffSphereHomeomorphProd p hm).symm x = orthogonalToDiffSphere n m x.1 * x.2 := by
  rw [diffSphereHomeomorphProd, homeomorphProdFiber_symm_apply, orthogonal_smul_def]

/-- **The reference inclusion is a homotopy equivalence if the fibre is contractible.** If the
fibre over `1` of the orthogonal retraction is contractible, then the reference inclusion
`O(n + 1) → Diff(Sⁿ)` is a homotopy equivalence, with homotopy inverse the retraction: it is the
slice of `O(n + 1)` at the identity of the fibre
(`ContinuousMap.HomotopyEquiv.prodContractibleAt`), followed by the product decomposition
`TauCeti.diffSphereHomeomorphProd`. -/
noncomputable def orthogonalToDiffSphereHomotopyEquiv
    [ContractibleSpace {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}] :
    ContinuousMap.HomotopyEquiv (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
      (Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :=
  (ContinuousMap.HomotopyEquiv.prodContractibleAt _ ⟨1, diffSphereToOrthogonal_one p hm⟩).trans
    (diffSphereHomeomorphProd p hm).symm.toHomotopyEquiv

/-- The homotopy equivalence `TauCeti.orthogonalToDiffSphereHomotopyEquiv` is the reference
inclusion. -/
@[simp]
theorem orthogonalToDiffSphereHomotopyEquiv_toFun
    [ContractibleSpace {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}] :
    (orthogonalToDiffSphereHomotopyEquiv p hm).toFun = continuousOrthogonalToDiffSphere n m :=
  ContinuousMap.ext fun A ↦ by
    rw [orthogonalToDiffSphereHomotopyEquiv,
      ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
      ContinuousMap.HomotopyEquiv.prodContractibleAt_apply, diffSphereHomeomorphProd_symm_apply,
      continuousOrthogonalToDiffSphere_apply, mul_one]

/-- The homotopy inverse in `TauCeti.orthogonalToDiffSphereHomotopyEquiv` is the orthogonal
retraction. -/
@[simp]
theorem coe_orthogonalToDiffSphereHomotopyEquiv_symm
    [ContractibleSpace {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}] :
    ⇑(orthogonalToDiffSphereHomotopyEquiv p hm).symm = diffSphereToOrthogonal p hm :=
  funext fun f ↦ by simp [orthogonalToDiffSphereHomotopyEquiv]

end Product

section FrameNormalization

/-! ### Normalising the frame inside the fibre

A diffeomorphism `f` in the fibre over `1` has the frame of the identity times an upper triangular
matrix `b` with positive diagonal (`TauCeti.diffSphereToOrthogonal_eq_one_iff`). Postcomposing `f`
with the radial projection of the linear map sending the frame of `f` to the frame
`(1 - t) • (frame of f) + t • (frame of the identity)` replaces `b` by `(1 - t) • b + t • 1`, which
is again upper triangular with positive diagonal; at `t = 1` the frame becomes that of the
identity. -/

variable (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hm : 1 ≤ m)

/-- The triangular factor of the frame of `f` against the frame of the identity. -/
private noncomputable def frameFactor
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) : GL (Fin (n + 1)) ℝ :=
  (frameGL p hm 1)⁻¹ * frameGL p hm f

private theorem frameFactor_mem
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : diffSphereToOrthogonal p hm f = 1) :
    frameFactor p hm f ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ := by
  rw [frameFactor, ← GeneralLinearGroup.iwasawaUnitaryFactor_eq_iwasawaUnitaryFactor_iff]
  rwa [diffSphereToOrthogonal, mul_inv_eq_one] at hf

private theorem coe_frameGL_one :
    (frameGL p hm 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = frameMatrix p id := by
  rw [coe_frameGL, Diffeomorph.coe_one]

private theorem frameGL_eq_mul_frameFactor
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    (frameGL p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      frameMatrix p id * (frameFactor p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  rw [← coe_frameGL_one p hm, ← Units.val_mul, frameFactor, mul_inv_cancel_left]

/-- The frame of `f` in terms of the frame of the identity and the triangular factor. -/
private theorem sphereFrame_eq_sum_frameFactor
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) (j : Fin (n + 1)) :
    sphereFrame p f j = ∑ i, (frameFactor p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
      sphereFrame p id i :=
  (frameMatrix_eq_mul_iff p f id _).mp ((coe_frameGL p hm f).symm.trans
    (frameGL_eq_mul_frameFactor p hm f)) j

/-- The inner product of `p` with a combination of the frame of the identity at `p` is the
coefficient of its first vector `p`. -/
private theorem inner_sum_smul_sphereFrame_id (c : Fin (n + 1) → ℝ) :
    ⟪(p : EuclideanSpace ℝ (Fin (n + 1))), ∑ i, c i • sphereFrame p id i⟫_ℝ = c 0 := by
  have h (k : Fin n) : ⟪(p : EuclideanSpace ℝ (Fin (n + 1))), sphereFrame p id k.succ⟫_ℝ = 0 := by
    simpa using inner_sphereFrame_zero_succ p mdifferentiableAt_id k
  rw [Fin.sum_univ_succ, inner_add_right, inner_sum]
  simp only [real_inner_smul_right, h, mul_zero, Finset.sum_const_zero, add_zero, sphereFrame_zero,
    id, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]

/-- In the fibre, the first row of the triangular factor is that of the identity matrix: the first
frame vector `f p = p` and the derivative vectors are orthogonal to `p`. -/
private theorem frameFactor_zero_apply
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : diffSphereToOrthogonal p hm f = 1) (j : Fin (n + 1)) :
    (frameFactor p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 j = if j = 0 then 1 else 0 := by
  have hfp := apply_eq_self_of_diffSphereToOrthogonal_eq_one p hm hf
  have h := inner_sum_smul_sphereFrame_id p
    fun i ↦ (frameFactor p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j
  rw [← sphereFrame_eq_sum_frameFactor] at h
  rw [← h]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [hfp, norm_eq_of_mem_sphere]
  · simp only [Fin.succ_ne_zero, ↓reduceIte]
    simpa [hfp] using inner_sphereFrame_zero_succ p
      (f.contMDiff.mdifferentiableAt (zero_lt_one.trans_le hm).ne') k

/-- The segment `AffineMap.lineMap b 1 t` from an upper triangular matrix `b` to `1` stays upper
triangular. -/
private theorem isUpperTriangular_lineMap {b : GL (Fin (n + 1)) ℝ}
    (hb : b ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ) (t : unitInterval) :
    (AffineMap.lineMap (b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1 (t : ℝ)).IsUpperTriangular :=
  fun i j hij ↦ by
    have hne : i ≠ j := (ne_of_lt hij).symm
    simp [AffineMap.lineMap_apply_module, (PosUpperTriangularGroup.mem_iff.mp hb).1 hij,
      Matrix.one_apply_ne hne]

private theorem lineMap_apply_self_pos {b : GL (Fin (n + 1)) ℝ}
    (hb : b ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ) (t : unitInterval) (i : Fin (n + 1)) :
    0 < AffineMap.lineMap (b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1 (t : ℝ) i i := by
  have hbi := (PosUpperTriangularGroup.mem_iff.mp hb).2 i
  simp only [AffineMap.lineMap_apply_module, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rcases (unitInterval.le_one t).lt_or_eq with ht | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hbi) (unitInterval.nonneg t)
  · rw [ht, sub_self, zero_mul, zero_add]
    exact one_pos

/-- The segment from a positive upper triangular matrix `b` to `1`, as an invertible matrix. -/
private noncomputable def segmentGL {b : GL (Fin (n + 1)) ℝ}
    (hb : b ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ) (t : unitInterval) : GL (Fin (n + 1)) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero _ <| (isUpperTriangular_lineMap hb t).det_ne_zero_iff.mpr
    fun i ↦ (lineMap_apply_self_pos hb t i).ne'

private theorem coe_segmentGL {b : GL (Fin (n + 1)) ℝ}
    (hb : b ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ) (t : unitInterval) :
    (segmentGL hb t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      AffineMap.lineMap (b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1 (t : ℝ) :=
  (rfl)

/-- The segment from a positive upper triangular matrix to `1` stays positive upper triangular. -/
private theorem segmentGL_mem {b : GL (Fin (n + 1)) ℝ}
    (hb : b ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ) (t : unitInterval) :
    segmentGL hb t ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ :=
  PosUpperTriangularGroup.mem_iff.mpr
    ⟨isUpperTriangular_lineMap hb t, lineMap_apply_self_pos hb t⟩

/-- The invertible matrix of the linear map moving the frame of `f` along the segment to the frame
of the identity: `frame(id) * segment * frame(f)⁻¹`. -/
private noncomputable def deformGL
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    GL (Fin (n + 1)) ℝ :=
  frameGL p hm 1 * segmentGL (frameFactor_mem p hm x.snd.property) x.fst *
    (frameGL p hm x.snd)⁻¹

/-- The linear automorphism of `ℝⁿ⁺¹` of `TauCeti.deformGL`. -/
private noncomputable def deformCLE
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (deformGL p hm x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).toEuclideanCLE
    (deformGL p hm x).det_ne_zero

private theorem ofLp_deformCLE_apply
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (deformCLE p hm x v).ofLp =
      (deformGL p hm x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v.ofLp := by
  rw [deformCLE, Matrix.toEuclideanCLE_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- The linear automorphism sends the frame of `f` to the frame of the identity times the
segment matrix. -/
private theorem deformCLE_sphereFrame
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) (j : Fin (n + 1)) :
    deformCLE p hm x (sphereFrame p x.snd j) =
      ∑ i, AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
        (x.fst : ℝ) i j • sphereFrame p id i := by
  apply WithLp.ofLp_injective
  rw [ofLp_deformCLE_apply, ← col_frameMatrix, ← coe_frameGL p hm, ← mulVec_single_one,
    mulVec_mulVec, ← Units.val_mul, deformGL, inv_mul_cancel_right, Units.val_mul,
    coe_frameGL_one, coe_segmentGL, ← mulVec_mulVec, mulVec_single_one, frameMatrix_mulVec]
  simp only [Matrix.col_apply]

/-- The deformation of the fibre at a time `t` and a diffeomorphism `f`: `f` followed by the
radial projection of `TauCeti.deformCLE`. -/
private noncomputable def deform
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m :=
  (deformCLE p hm x).unitSphereNormalizeDiffeomorph (n := n) (k := n) m *
    (x.snd : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m)

private theorem continuous_deform : Continuous (deform (n := n) (m := m) p hm) := by
  have hf : Continuous fun x : unitInterval ×
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} ↦ frameGL p hm x.snd :=
    (continuous_frameGL p hm).comp (continuous_subtypeVal.comp continuous_snd)
  have hb : Continuous fun x : unitInterval ×
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} ↦
      (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    Units.continuous_val.comp (continuous_const.mul hf)
  have hseg : Continuous fun x : unitInterval ×
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} ↦
      segmentGL (frameFactor_mem p hm x.snd.property) x.fst := by
    refine IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.isInducing.continuous_iff.mpr ?_
    have h := AffineMap.lineMap_continuous_uncurry (R := ℝ)
      (P := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) |>.comp
        (hb.prodMk ((continuous_const (y := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).prodMk
          (continuous_subtypeVal.comp continuous_fst)))
    exact h.congr fun x ↦ (coe_segmentGL _ _).symm
  have hcle : Continuous fun x ↦ (deformCLE (n := n) (m := m) p hm x :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
    have hA : Continuous (deformGL (n := n) (m := m) p hm) :=
      ((continuous_const (y := frameGL p hm 1)).mul hseg).mul <| Units.continuous_iff.mpr
        ⟨Units.continuous_coe_inv.comp hf, by simpa only [inv_inv, Function.comp_def] using
          (Units.continuous_val.comp hf :)⟩
    exact GeneralLinearGroup.continuous_toEuclideanCLE hA
  exact (Diffeomorph.continuous_weakWhitney_iff.mpr
    hcle.toContMDiffMap_unitSphereNormalizeDiffeomorph).mul
    (continuous_subtypeVal.comp continuous_snd)

/-- The frame of the deformed diffeomorphism is the frame of the identity times the segment
matrix. -/
private theorem sphereFrame_deform
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) (j : Fin (n + 1)) :
    sphereFrame p (deform p hm x) j =
      ∑ i, AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
        (x.fst : ℝ) i j • sphereFrame p id i := by
  have hS := isUpperTriangular_lineMap (frameFactor_mem p hm x.snd.property) x.fst
  -- The first row of the segment matrix is that of the identity matrix.
  have hrow (j : Fin (n + 1)) :
      AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
        (x.fst : ℝ) 0 j = if j = 0 then 1 else 0 := by
    simp only [AffineMap.lineMap_apply_module, Matrix.add_apply, Matrix.smul_apply,
      frameFactor_zero_apply p hm x.snd.property, Matrix.one_apply,
      eq_comm (a := (0 : Fin (n + 1))), smul_eq_mul]
    split_ifs <;> ring
  -- The automorphism fixes `p`, the first vector of the frame of `x.snd`.
  have hp : deformCLE p hm x (x.snd.val p) = p := by
    have hcol (i : Fin n) : AffineMap.lineMap
        (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1 (x.fst : ℝ)
          i.succ 0 = 0 :=
      hS (Fin.succ_pos i)
    rw [← sphereFrame_zero p x.snd.val, deformCLE_sphereFrame, Fin.sum_univ_succ]
    simp [hrow, hcol]
  have hframe := sphereFrame_unitSphereNormalizeDiffeomorph_comp p (m := m) (deformCLE p hm x)
    ((x.snd : Diff (𝓡 n) _ m).contMDiff.mdifferentiableAt (zero_lt_one.trans_le hm).ne')
    (by rw [hp, norm_eq_of_mem_sphere]) fun k ↦ by
      rw [hp, deformCLE_sphereFrame, inner_sum_smul_sphereFrame_id, hrow]
      simp only [Fin.succ_ne_zero, ↓reduceIte]
  rw [deform, Diffeomorph.coe_mul, hframe, Function.comp_apply, deformCLE_sphereFrame]

private theorem deform_mem
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    diffSphereToOrthogonal p hm (deform p hm x) = 1 :=
  (diffSphereToOrthogonal_eq_one_iff p hm _).mpr
    ⟨_, segmentGL_mem (frameFactor_mem p hm x.snd.property) x.fst, sphereFrame_deform p hm x⟩

/-- The deformation does not move `f` when the segment is the triangular factor of `f`. -/
private theorem deform_eq_self
    {x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}}
    (hx : AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
      (x.fst : ℝ) = frameFactor p hm x.snd) :
    deform p hm x = x.snd := by
  have hmat : deformGL p hm x = 1 := by
    rw [deformGL, show segmentGL (frameFactor_mem p hm x.snd.property) x.fst =
      frameFactor p hm x.snd from Units.ext (hx ▸ coe_segmentGL _ _), frameFactor,
      mul_inv_cancel_left, mul_inv_cancel]
  refine Diffeomorph.ext fun y ↦ Subtype.ext ?_
  have hy : deformCLE p hm x (x.snd.val y) = x.snd.val y :=
    WithLp.ofLp_injective 2 (by rw [ofLp_deformCLE_apply, hmat, Units.val_one, Matrix.one_mulVec])
  rw [deform, Diffeomorph.mul_apply, ContinuousLinearEquiv.coe_unitSphereNormalizeDiffeomorph_apply,
    hy, NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]

/-- The diffeomorphisms whose frame at `p` is the frame of the identity lie in the fibre of the
orthogonal retraction over `1`; `ContinuousMap.inclusion` of this inclusion is the first map of
`TauCeti.diffSphereFrameHomotopyEquiv`. -/
theorem setOf_sphereFrame_eq_subset_diffSphereToOrthogonal :
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m |
        sphereFrame p f = sphereFrame p id} ⊆ {f | diffSphereToOrthogonal p hm f = 1} :=
  fun _ ↦ diffSphereToOrthogonal_eq_one_of_sphereFrame_eq p hm

/-- A diffeomorphism with the frame of the identity has triangular factor `1`. -/
private theorem frameFactor_eq_one
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : sphereFrame p f = sphereFrame p id) : frameFactor p hm f = 1 := by
  have h : frameGL p hm f = frameGL p hm 1 := Units.ext <| by
    rw [coe_frameGL, coe_frameGL, Diffeomorph.coe_one]
    exact Matrix.ext fun i j ↦ by rw [frameMatrix_apply, frameMatrix_apply, hf]
  rw [frameFactor, h, inv_mul_cancel]

/-- The deformation does not move a diffeomorphism with the frame of the identity. -/
private theorem deform_eq_self_of_sphereFrame_eq (t : unitInterval)
    {f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}}
    (hf : sphereFrame p f = sphereFrame p id) : deform p hm (t, f) = f :=
  deform_eq_self p hm (by rw [frameFactor_eq_one p hm hf, Units.val_one,
    AffineMap.lineMap_same_apply])

/-- The retraction of the fibre of the orthogonal retraction over `1` onto the diffeomorphisms
whose frame at `p` is the frame of the identity: the end of the deformation
`TauCeti.diffSphereFrameDeformation`. It is a left inverse of the inclusion
(`TauCeti.diffSphereFrameRetraction_inclusion`). -/
noncomputable def diffSphereFrameRetraction :
    C({f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1},
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        sphereFrame p f = sphereFrame p id}) where
  toFun f := ⟨deform p hm (1, f), funext fun j ↦ by
    simp [sphereFrame_deform, AffineMap.lineMap_apply_one, Matrix.one_apply]⟩
  continuous_toFun :=
    ((continuous_deform p hm).comp (continuous_const.prodMk continuous_id)).subtype_mk _

/-- The retraction is a left inverse of the inclusion. -/
@[simp]
theorem diffSphereFrameRetraction_inclusion
    (f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      sphereFrame p f = sphereFrame p id}) :
    diffSphereFrameRetraction p hm
      (ContinuousMap.inclusion (setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm) f) = f :=
  Subtype.ext (deform_eq_self_of_sphereFrame_eq p hm 1 f.property)

/-- **Normalising the frame in the fibre of the orthogonal retraction.** A deformation of the fibre
over `1` of `TauCeti.diffSphereToOrthogonal p hm` onto the diffeomorphisms whose frame at `p` is
the frame of the identity, fixing those throughout: a homotopy from the identity of the fibre to
the retraction `TauCeti.diffSphereFrameRetraction` followed by the inclusion, relative to the
diffeomorphisms with the frame of the identity. At time `t` it postcomposes `f` with the radial
projection of a linear automorphism of `ℝⁿ⁺¹` fixing `p`, chosen so that the frame of the result is
`1 - t` times the frame of `f` plus `t` times the frame of the identity
(`TauCeti.sphereFrame_diffSphereFrameDeformation_apply`). -/
noncomputable def diffSphereFrameDeformation :
    ContinuousMap.HomotopyRel (ContinuousMap.id _)
      ((ContinuousMap.inclusion (setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm)).comp
        (diffSphereFrameRetraction p hm))
      {f | sphereFrame p f.val = sphereFrame p id} where
  toFun x := ⟨deform p hm x, deform_mem p hm x⟩
  continuous_toFun := (continuous_deform p hm).subtype_mk _
  map_zero_left _ := Subtype.ext (deform_eq_self p hm (AffineMap.lineMap_apply_zero _ _))
  map_one_left _ := (rfl)
  prop' t _ hf := Subtype.ext (deform_eq_self_of_sphereFrame_eq p hm t hf)

/-- The deformation is `TauCeti.deform`. -/
private theorem coe_diffSphereFrameDeformation_apply (t : unitInterval)
    (f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    (diffSphereFrameDeformation p hm (t, f) : Diff (𝓡 n) _ m) = deform p hm (t, f) :=
  (rfl)

/-- The frame at `p` of the deformation `TauCeti.diffSphereFrameDeformation` at time `t` is
`1 - t` times the frame of `f` plus `t` times the frame of the identity. -/
theorem sphereFrame_diffSphereFrameDeformation_apply (t : unitInterval)
    (f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    sphereFrame p (diffSphereFrameDeformation p hm (t, f) : Diff (𝓡 n) _ m) =
      (1 - (t : ℝ)) • sphereFrame p f + (t : ℝ) • sphereFrame p id := by
  funext j
  rw [coe_diffSphereFrameDeformation_apply, sphereFrame_deform, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, sphereFrame_eq_sum_frameFactor p hm f j, Finset.smul_sum]
  simp [AffineMap.lineMap_apply_module, add_smul, Finset.sum_add_distrib, mul_smul,
    Matrix.one_apply]

/-- **The fibre of the orthogonal retraction is homotopy equivalent to the diffeomorphisms with the
frame of the identity.** The inclusion of the diffeomorphisms whose frame at `p` is that of the
identity, that is, which fix `p` with derivative the identity there, into the fibre of the
orthogonal retraction over `1` is a homotopy equivalence, with homotopy inverse the retraction
`TauCeti.diffSphereFrameRetraction`. -/
noncomputable def diffSphereFrameHomotopyEquiv :
    ContinuousMap.HomotopyEquiv
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        sphereFrame p f = sphereFrame p id}
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} :=
  .ofDeformationRetraction
    (.inclusion (setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm))
    (diffSphereFrameRetraction p hm) (diffSphereFrameRetraction_inclusion p hm)
    ⟨(diffSphereFrameDeformation p hm).toHomotopy.symm⟩

@[simp]
theorem coe_diffSphereFrameHomotopyEquiv :
    ⇑(diffSphereFrameHomotopyEquiv p hm) =
      ContinuousMap.inclusion (setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm) :=
  congrArg DFunLike.coe (ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun ..)

@[simp]
theorem coe_diffSphereFrameHomotopyEquiv_symm :
    ⇑(diffSphereFrameHomotopyEquiv p hm).symm = diffSphereFrameRetraction p hm :=
  funext fun _ ↦ ContinuousMap.HomotopyEquiv.ofDeformationRetraction_symm_apply ..

/-- The fibre of the orthogonal retraction over `1` is contractible exactly when the
diffeomorphisms whose frame at `p` is the frame of the identity form a contractible space. -/
theorem contractibleSpace_diffSphereToOrthogonal_eq_one_iff :
    ContractibleSpace {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} ↔
      ContractibleSpace {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        sphereFrame p f = sphereFrame p id} :=
  (diffSphereFrameHomotopyEquiv p hm).contractibleSpace_iff.symm

end FrameNormalization

end TauCeti
