/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Grassmannian
public import TauCeti.Topology.Grassmannian.StarProjection.OrthogonalLines

/-!
# The full flag manifold as a regular coadjoint orbit of `U(n)`

Identify `𝔲(n)*` with the Hermitian matrices by the trace pairing `⟨H, X⟩ = -i tr(H X)`
(`TauCeti.unitaryTracePairing`). Record the full flag manifold of `ℂⁿ = EuclideanSpace ℂ ι` by its
unitary model: the orthogonal decompositions `ℂⁿ = ⨁ᵢ Lᵢ` into lines indexed by `ι`
(`Euclidean.grassmannian.orthogonalLines ℂ (EuclideanSpace ℂ ι) ι`), each line `Lᵢ` given by its
orthogonal projector `Πᵢ`. For `ι = Fin n` these are the complete flags
`V₁ ⊂ ⋯ ⊂ Vₙ = ℂⁿ`, with `Vₖ = L₀ ⊕ ⋯ ⊕ Lₖ₋₁`.

For real weights `s : ι → ℝ`, the Hermitian matrix `∑ᵢ sᵢ Πᵢ` has eigenvalue `sᵢ` on `Lᵢ`, and
gives the covector

`μ_s(L) = ∑ᵢ sᵢ ⟨Πᵢ, ·⟩ = ⟨∑ᵢ sᵢ Πᵢ, ·⟩`

on `𝔲(n)` (`Euclidean.grassmannian.orthogonalLines.unitaryCovector s`), the sum of the covectors
`Euclidean.grassmannian.unitaryCovector` of the lines weighted by `s`; it is defined on all
families of lines, and studied on the orthogonal decompositions. This file shows that `μ_s`
maps the flag manifold onto the coadjoint orbit of `⟨diag(s), ·⟩`, bijectively when the weights
are pairwise distinct, that is, when the orbit is regular.

* **Equivariance.** A unitary matrix `A` moves `Πᵢ` to `A Πᵢ Aᴴ`, so
  `μ_s(A • L) = Ad*_A μ_s(L)`
  (`Euclidean.grassmannian.orthogonalLines.unitaryCovector_smul`).
* **The orbit.** The decomposition into the coordinate lines `ℂ eᵢ` has the covector
  `⟨diag(s), ·⟩`
  (`Euclidean.grassmannian.orthogonalLines.unitaryCovector_spanLine_single`). Since the unitary
  group acts transitively on orthogonal decompositions into lines
  (`Euclidean.grassmannian.exists_unitary_smul_eq_of_mem_orthogonalLines`), the image of `μ_s` is
  the coadjoint orbit of `⟨diag(s), ·⟩`
  (`Euclidean.grassmannian.orthogonalLines.image_unitaryCovector`), for all weights `s`.
* **Injectivity.** For pairwise distinct weights, `Lⱼ` is the `sⱼ`-eigenspace of `∑ᵢ sᵢ Πᵢ`, so
  `μ_s` is injective on the flag manifold
  (`Euclidean.grassmannian.orthogonalLines.injOn_unitaryCovector`), and the coadjoint
  stabilizer of `μ_s(L)` is the stabilizer of the decomposition `L`
  (`orthogonalLines.mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff`, in the
  namespace `Euclidean.grassmannian`).

So for pairwise distinct weights, `μ_s` is a bijection of the full flag manifold onto the regular
coadjoint orbit of `⟨diag(s), ·⟩` (`Euclidean.grassmannian.orthogonalLines.bijOn_unitaryCovector`),
whose tangent model `𝔲(n)/𝔲(n)_μ` has real dimension
`n (n - 1)`, twice the number of positive roots
(`TauCeti.finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_of_injective`). For `U(3)` and
`s = (1, 0, -1)` this is the six-dimensional orbit of `⟨diag(1, 0, -1), ·⟩`. The singular orbits
of `⟨diag(1_s), ·⟩` for a subset `s` are the Grassmannians of
`TauCeti.Geometry.Symplectic.Coadjoint.Grassmannian`.

* **The torus moment map.** Restricted to the Lie algebra of the diagonal torus, `μ_s(L)` is the
  weighted sum `∑ᵢ sᵢ diag(Πᵢ)` of the projector diagonals of the lines
  (`Euclidean.grassmannian.orthogonalLines.unitaryTorusRestriction_unitaryCovector`), and by
  Kostant's theorem for `U(n)` the image of the flag manifold is the permutohedron, the convex hull
  of the rearrangements of `s`
  (`Euclidean.grassmannian.orthogonalLines.image_unitaryTorusRestriction_unitaryCovector`).

A smooth structure on the flag manifold and the Kirillov–Kostant–Souriau form on it are not
treated here.

## Main definitions

* `Euclidean.grassmannian.orthogonalLines.unitaryCovector s`: the covector
  `⟨∑ᵢ sᵢ Πᵢ, ·⟩` on `𝔲(n)` of a family of lines of `ℂⁿ`.

## Main results

* `Euclidean.grassmannian.orthogonalLines.unitaryCovector_smul`: `μ_s` is coadjoint equivariant.
* `Euclidean.grassmannian.orthogonalLines.image_unitaryCovector`: the image of the flag manifold
  under `μ_s` is the coadjoint orbit of `⟨diag(s), ·⟩`.
* `Euclidean.grassmannian.orthogonalLines.injOn_unitaryCovector`,
  `Euclidean.grassmannian.orthogonalLines.bijOn_unitaryCovector`: for pairwise distinct weights,
  `μ_s` is a bijection of the flag manifold onto the coadjoint orbit of `⟨diag(s), ·⟩`.
* `orthogonalLines.mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff`, in the
  namespace `Euclidean.grassmannian`: the coadjoint stabilizer of `μ_s(L)` is the stabilizer of
  `L`.
* `Euclidean.grassmannian.orthogonalLines.image_unitaryTorusRestriction_unitaryCovector`: the torus
  moment image of the flag manifold is the permutohedron.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits of `U(n)`).
* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 26 (flag manifolds as coadjoint orbits of `U(n)`).
-/

public section

noncomputable section

open Matrix Module Set Submodule TauCeti

namespace Euclidean

namespace grassmannian

namespace orthogonalLines

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covector `μ_s(L) = ∑ᵢ sᵢ ⟨Πᵢ, ·⟩ = ⟨∑ᵢ sᵢ Πᵢ, ·⟩` on `𝔲(n)` of a family `L` of lines of
`ℂⁿ`, with projectors `Πᵢ`, for real weights `s`. On the orthogonal decompositions of `ℂⁿ` into
lines, it maps the full flag manifold onto the coadjoint orbit of `⟨diag(s), ·⟩`
(`Euclidean.grassmannian.orthogonalLines.image_unitaryCovector`), injectively for pairwise
distinct weights (`Euclidean.grassmannian.orthogonalLines.injOn_unitaryCovector`). -/
def unitaryCovector (s : ι → ℝ) (L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1) :
    Module.Dual ℝ (unitaryLieAlgebra ι) :=
  ∑ i, s i • grassmannian.unitaryCovector (L i)

theorem unitaryCovector_def (s : ι → ℝ) (L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1) :
    unitaryCovector s L = ∑ i, s i • grassmannian.unitaryCovector (L i) :=
  (rfl)

/-! ### Equivariance -/

/-- **`μ_s` is coadjoint equivariant**: for a unitary matrix `A`, acting on families of lines
through its unitary operator of `ℂⁿ`, `μ_s(A • L) = Ad*_A μ_s(L)`. -/
@[simp]
theorem unitaryCovector_smul (s : ι → ℝ) (A : unitaryGroup ι ℂ)
    (L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1) :
    unitaryCovector s (matrixUnitaryContinuousMulEquivEuclidean ι ℂ A • L) =
      unitaryCoadjointRepresentation ι A (unitaryCovector s L) := by
  simp [unitaryCovector_def]

/-! ### The orbit -/

/-- **The coordinate lines have the diagonal covector**: for the decomposition of `ℂⁿ` into the
coordinate lines `ℂ eᵢ`, `∑ᵢ sᵢ Πᵢ = diag(s)`, so its covector `μ_s` is `⟨diag(s), ·⟩`. -/
theorem unitaryCovector_spanLine_single (s : ι → ℝ) :
    unitaryCovector s (fun i ↦ spanLine ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.orthonormal_single.ne_zero i)) =
      unitaryTorusDualInclusion ι s := by
  rw [unitaryCovector_def]
  -- The coordinate line of `i` has the covector `⟨diag(1_{i}), ·⟩`.
  have h (i : ι) : grassmannian.unitaryCovector
      (spanLine ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.orthonormal_single.ne_zero i)) =
        unitaryTorusDualInclusion ι (Pi.single i 1) := by
    rw [unitaryCovector_eq_unitaryTorusDualInclusion (s := {i}) (by simp)]
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj]
  simp only [h, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- **The flag manifold maps onto the coadjoint orbit of `⟨diag(s), ·⟩`**: the image of
`μ_s(L) = ⟨∑ᵢ sᵢ Πᵢ, ·⟩` on the orthogonal decompositions of `ℂⁿ` into lines is the orbit of
`⟨diag(s), ·⟩` under the coadjoint representation of `U(n)`, since `μ_s` is equivariant, sends the
coordinate lines to `⟨diag(s), ·⟩`, and `U(n)` acts transitively on the decompositions. With
`Euclidean.grassmannian.orthogonalLines.injOn_unitaryCovector`, `μ_s` is a bijection onto this
orbit for pairwise distinct weights. -/
theorem image_unitaryCovector (s : ι → ℝ) :
    unitaryCovector s '' (orthogonalLines ℂ (EuclideanSpace ℂ ι) ι) =
      range fun A : unitaryGroup ι ℂ ↦
        unitaryCoadjointRepresentation ι A (unitaryTorusDualInclusion ι s) := by
  set L₀ : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1 := fun i ↦
    spanLine ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.orthonormal_single.ne_zero i)
  have hL₀ : L₀ ∈ orthogonalLines ℂ (EuclideanSpace ℂ ι) ι :=
    spanLine_mem_orthogonalLines EuclideanSpace.orthonormal_single
  have hμ₀ : unitaryCovector s L₀ = unitaryTorusDualInclusion ι s :=
    unitaryCovector_spanLine_single s
  ext ν
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨u, rfl⟩ := exists_unitary_smul_eq_of_mem_orthogonalLines (by simp) hL₀ hL
    refine ⟨(matrixUnitaryContinuousMulEquivEuclidean ι ℂ).symm u, ?_⟩
    rw [← hμ₀]
    dsimp only
    rw [← unitaryCovector_smul, ContinuousMulEquiv.apply_symm_apply]
  · rintro ⟨A, rfl⟩
    exact ⟨_, SubMulAction.smul_mem _ _ hL₀, by rw [unitaryCovector_smul, hμ₀]⟩

/-! ### Injectivity -/

/-- Two families of lines with the same covector `μ_s` have the same operator `∑ᵢ sᵢ Πᵢ`. -/
private theorem sum_smul_eq_of_unitaryCovector_eq {s : ι → ℝ}
    {L L' : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1}
    (h : unitaryCovector s L = unitaryCovector s L') :
    ∑ i, (s i : ℂ) • (L i : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) =
      ∑ i, (s i : ℂ) • (L' i : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
  -- `μ_s(L)` is the trace pairing with the Hermitian matrix of `∑ᵢ sᵢ Πᵢ`, and the trace pairing
  -- is injective.
  simp only [unitaryCovector_def, grassmannian.unitaryCovector_def, ← map_smul, ← map_sum] at h
  have h' := congrArg Subtype.val (unitaryTracePairing_injective h)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
  have h'' := congrArg (toEuclideanCLM (n := ι) (𝕜 := ℂ)) h'
  simp only [map_sum, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
    StarAlgEquiv.apply_symm_apply] at h''
  exact h''

/-- **`μ_s` is injective on the flag manifold for pairwise distinct weights**: the line `Lⱼ` of an
orthogonal decomposition is the `sⱼ`-eigenspace of `∑ᵢ sᵢ Πᵢ`, which the trace pairing recovers
from `μ_s(L)`. -/
theorem injOn_unitaryCovector {s : ι → ℝ} (hs : Function.Injective s) :
    InjOn (unitaryCovector s) (orthogonalLines ℂ (EuclideanSpace ℂ ι) ι) := fun _ hL _ hL' h ↦
  eq_of_sum_smul_eq_sum_smul (by simp) hL hL' (Complex.ofReal_injective.comp hs)
    (sum_smul_eq_of_unitaryCovector_eq h)

/-- **The full flag manifold is the regular coadjoint orbit of `⟨diag(s), ·⟩`**: for pairwise
distinct weights, `μ_s` is a bijection of the orthogonal decompositions of `ℂⁿ` into lines onto
the coadjoint orbit of `⟨diag(s), ·⟩`. -/
theorem bijOn_unitaryCovector {s : ι → ℝ} (hs : Function.Injective s) :
    BijOn (unitaryCovector s) (orthogonalLines ℂ (EuclideanSpace ℂ ι) ι)
      (range fun A : unitaryGroup ι ℂ ↦
        unitaryCoadjointRepresentation ι A (unitaryTorusDualInclusion ι s)) :=
  image_unitaryCovector s ▸ (injOn_unitaryCovector hs).bijOn_image

/-- **The coadjoint stabilizer of `μ_s(L)` is the stabilizer of `L`** for an orthogonal
decomposition `L` of `ℂⁿ` into lines and pairwise distinct weights: since `μ_s` is injective and
equivariant, a unitary matrix fixes the covector `μ_s(L)` exactly when its unitary operator fixes
each line of `L`. -/
theorem mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff {s : ι → ℝ}
    (hs : Function.Injective s) {L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1}
    (hL : L ∈ orthogonalLines ℂ (EuclideanSpace ℂ ι) ι) {A : unitaryGroup ι ℂ} :
    A ∈ (unitaryCoadjointRepresentation ι).stabilizer (unitaryCovector s L) ↔
      matrixUnitaryContinuousMulEquivEuclidean ι ℂ A • L = L := by
  rw [Representation.mem_stabilizer, ← unitaryCovector_smul]
  exact (injOn_unitaryCovector hs).eq_iff (SubMulAction.smul_mem _ _ hL) hL

/-! ### The torus moment map and the permutohedron -/

/-- **The torus moment map of a family of lines**: the restriction of `μ_s(L) = ⟨∑ᵢ sᵢ Πᵢ, ·⟩` to
the Lie algebra of the diagonal torus is `∑ᵢ sᵢ diag(Πᵢ)`, the weighted sum of the projector
diagonals of the lines. -/
@[simp]
theorem unitaryTorusRestriction_unitaryCovector (s : ι → ℝ)
    (L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1) :
    unitaryTorusRestriction ι (unitaryCovector s L) =
      ∑ i, s i • (L i : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).range.projectorDiagonal := by
  simp [unitaryCovector_def]

/-- **The torus moment image of the flag manifold is the permutohedron**: the restrictions of the
covectors `μ_s(L)` of the orthogonal decompositions of `ℂⁿ` into lines to the Lie algebra of the
diagonal torus form the convex hull of the rearrangements of `s`. This is Kostant's convexity
theorem for `U(n)` on the coadjoint orbit of `⟨diag(s), ·⟩`, read through
`Euclidean.grassmannian.orthogonalLines.image_unitaryCovector`. -/
theorem image_unitaryTorusRestriction_unitaryCovector (s : ι → ℝ) :
    (fun L ↦ unitaryTorusRestriction ι (unitaryCovector s L)) ''
        (orthogonalLines ℂ (EuclideanSpace ℂ ι) ι) =
      convexHull ℝ (range fun σ : Equiv.Perm ι ↦ s ∘ σ) := by
  rw [← range_unitaryTorusRestriction_unitaryCoadjointRepresentation_unitaryTorusDualInclusion,
    ← image_image (unitaryTorusRestriction ι), image_unitaryCovector, ← range_comp,
    Function.comp_def]

end orthogonalLines

end grassmannian

end Euclidean
