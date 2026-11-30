/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ComplexProjectiveSpace
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

/-!
# Complex projective space as a coadjoint orbit of `U(n + 1)`

Identify `𝔲(n + 1)*` with the Hermitian matrices by the trace pairing `⟨H, X⟩ = -i tr(H X)`
(`TauCeti.unitaryTracePairing`). The moment map of the unitary action on `CPⁿ`,
`μ(L) = ⟨Π_L, ·⟩` for the orthogonal projector `Π_L` onto the line `L`
(`TauCeti.ComplexProjectiveSpace.unitaryMomentMap`), is a moment map for the symplectic form
`σ = -2π ω_FS`, and it is coadjoint equivariant, `μ(A • L) = Ad*_A μ(L)`. This file shows that it
identifies `CPⁿ` with the coadjoint orbit of `U(n + 1)` through `⟨diag(1, 0, …, 0), ·⟩`
(`TauCeti.unitaryTorusDualInclusion` of `Pi.single 0 1`), the projector of the line `[e₀]`, and
that under this identification `σ` is the Kirillov–Kostant–Souriau form of that orbit.

* **The orbit.** A line is determined by its projector, so `μ` is injective
  (`TauCeti.ComplexProjectiveSpace.unitaryMomentMap_injective`). It sends the base point `[e₀]` to
  `⟨diag(1, 0, …, 0), ·⟩` (`TauCeti.ComplexProjectiveSpace.unitaryMomentMap_basePoint`), and
  `U(n + 1)` acts transitively on `CPⁿ`, so by equivariance the image of `μ` is exactly the
  coadjoint orbit of `⟨diag(1, 0, …, 0), ·⟩`
  (`TauCeti.ComplexProjectiveSpace.range_unitaryMomentMap`). Injectivity and equivariance also
  identify the stabilizers: the coadjoint stabilizer of `μ(L)` is the stabilizer of the line `L`
  (`TauCeti.ComplexProjectiveSpace.stabilizer_unitaryCoadjointRepresentation_unitaryMomentMap`),
  which at `[e₀]` is the block subgroup `U(1) × U(n)`
  (`TauCeti.ComplexProjectiveSpace.range_prodBlockSucc_eq_stabilizer`).
* **The dimension.** The tangent model `𝔲(n + 1) ⧸ 𝔲(n + 1)_ν` of the orbit through
  `ν = ⟨diag(1, 0, …, 0), ·⟩` has real dimension `2 n`
  (`TauCeti.finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_single`, in
  `TauCeti.Geometry.Symplectic.Coadjoint.Unitary`), the dimension of `CPⁿ`, modelled on `ℂⁿ`. For
  `U(3)` the orbit through `diag(1, 0, 0)` is thus `CP²`, of dimension `4`, whereas a regular
  orbit, through `diag(1, 0, -1)` say, has dimension `6`
  (`TauCeti.finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_of_injective`).
* **The symplectic form.** The infinitesimal action of `𝔲(n + 1)` on `CPⁿ`
  (`TauCeti.ComplexProjectiveSpace.unitaryAction`) generates every tangent space
  (`TauCeti.ComplexProjectiveSpace.orbitTangent_unitaryAction`): at the line of a unit vector `y`,
  every tangent vector of the sphere at `y` is `X y` for a skew-Hermitian matrix `X`. On the
  generators, `σ` is the Kirillov–Kostant–Souriau form of the point `μ(L)` of the orbit,

  `σ_L(X_L, Y_L) = μ(L) ⁅X, Y⁆ = ω_(μ(L))([X], [Y])`

  (`TauCeti.ComplexProjectiveSpace.eval₂_unitaryAction_eq_kksForm`). Since the generators span
  every tangent space, this determines `σ`: read through `μ`, the form `-2π ω_FS` is the KKS form
  of the coadjoint orbit through `⟨diag(1, 0, …, 0), ·⟩`.

## Main results

* `TauCeti.ComplexProjectiveSpace.unitaryMomentMap_injective`: the moment map is injective.
* `TauCeti.ComplexProjectiveSpace.range_unitaryMomentMap`: its image is the coadjoint orbit of
  `⟨diag(1, 0, …, 0), ·⟩`.
* `TauCeti.ComplexProjectiveSpace.stabilizer_unitaryCoadjointRepresentation_unitaryMomentMap`: the
  coadjoint stabilizer of `μ(L)` is the stabilizer of `L`.
* `TauCeti.ComplexProjectiveSpace.orbitTangent_unitaryAction`: the generators span every tangent
  space of `CPⁿ`.
* `TauCeti.ComplexProjectiveSpace.eval₂_unitaryAction_eq_kksForm`: on the generators, `-2π ω_FS`
  is the KKS form.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits and the Kirillov–Kostant–Souriau form).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513 (the projector as the moment map on coadjoint orbits of `U(n)`).
-/

public section

noncomputable section

open Function Matrix Metric Module Set
open scoped Manifold InnerProductSpace

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The image of the moment map -/

/-- **The moment map is injective**: a line of `ℂⁿ⁺¹` is determined by its projector, and the
trace pairing identifies Hermitian matrices with covectors on `𝔲(n + 1)`. -/
theorem unitaryMomentMap_injective : Injective (unitaryMomentMap n) := fun x y h ↦ by
  rw [unitaryMomentMap_def, unitaryMomentMap_def] at h
  exact hermitianProjector_injective (unitaryTracePairing_injective h)

/-- Two lines have the same moment covector exactly when they are equal. -/
@[simp]
theorem unitaryMomentMap_inj {x y : ComplexProjectiveSpace n} :
    unitaryMomentMap n x = unitaryMomentMap n y ↔ x = y :=
  unitaryMomentMap_injective.eq_iff

variable (n) in
/-- The moment map sends the base point `[e₀]` to `⟨diag(1, 0, …, 0), ·⟩`, the trace pairing with
the projector onto the first coordinate line. -/
@[simp]
theorem unitaryMomentMap_basePoint :
    unitaryMomentMap n (basePoint n) =
      unitaryTorusDualInclusion (Fin (n + 1)) (Pi.single 0 1) := by
  rw [unitaryMomentMap_def, unitaryTorusDualInclusion_apply]
  congr 1
  refine Subtype.ext ?_
  rw [basePoint_def, coe_hermitianProjector_mk]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj <;>
    simp [rankOneHermitianProjector_apply, diagonal_apply, Pi.single_apply,
      eq_comm (a := (0 : Fin (n + 1))), *]

/-- **`CPⁿ` is the coadjoint orbit of `⟨diag(1, 0, …, 0), ·⟩`**: the image of the moment map
`μ(L) = ⟨Π_L, ·⟩` is the orbit of `⟨diag(1, 0, …, 0), ·⟩` under the coadjoint representation of
`U(n + 1)`, since `μ` is equivariant and `U(n + 1)` acts transitively on `CPⁿ`. With
`TauCeti.ComplexProjectiveSpace.unitaryMomentMap_injective`, `μ` is a bijection of `CPⁿ` onto this
orbit. -/
theorem range_unitaryMomentMap :
    range (unitaryMomentMap n) =
      range fun A : unitaryGroup (Fin (n + 1)) ℂ ↦ unitaryCoadjointRepresentation (Fin (n + 1)) A
        (unitaryTorusDualInclusion (Fin (n + 1)) (Pi.single 0 1)) := by
  ext ν
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨A, rfl⟩ := MulAction.exists_smul_eq (unitaryGroup (Fin (n + 1)) ℂ) (basePoint n) x
    exact ⟨A, by rw [unitaryMomentMap_smul, unitaryMomentMap_basePoint]⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A • basePoint n, by rw [unitaryMomentMap_smul, unitaryMomentMap_basePoint]⟩

/-- **The coadjoint stabilizer of `μ(L)` is the stabilizer of `L`**: since the moment map is
injective and equivariant, a unitary matrix fixes the covector `μ(L)` exactly when it fixes the
line `L`. At `L = [e₀]` this is the block subgroup `U(1) × U(n)`
(`TauCeti.ComplexProjectiveSpace.range_prodBlockSucc_eq_stabilizer`). -/
theorem stabilizer_unitaryCoadjointRepresentation_unitaryMomentMap (x : ComplexProjectiveSpace n) :
    (unitaryCoadjointRepresentation (Fin (n + 1))).stabilizer (unitaryMomentMap n x) =
      MulAction.stabilizer (unitaryGroup (Fin (n + 1)) ℂ) x := by
  ext A
  rw [Representation.mem_stabilizer, MulAction.mem_stabilizer_iff, ← unitaryMomentMap_smul,
    unitaryMomentMap_inj]

/-! ### The generators and the Kirillov–Kostant–Souriau form -/

/-- **On the generators, `-2π ω_FS` is the Kirillov–Kostant–Souriau form**: at a line `L`, the
form `σ = -2π ω_FS` on the vector fields generated by `X, Y ∈ 𝔲(n + 1)` is
`μ(L) ⁅X, Y⁆ = ω_(μ(L))([X], [Y])`, the KKS form of the coadjoint orbit at the point `μ(L)`. -/
theorem eval₂_unitaryAction_eq_kksForm (x : ComplexProjectiveSpace n)
    (X Y : unitaryLieAlgebra (Fin (n + 1))) :
    SmoothBundleForm.eval₂ ((-(2 * Real.pi)) • fubiniStudyForm n) x (unitaryAction n X x)
        (unitaryAction n Y x) =
      (unitaryMomentMap n x).kksForm (Submodule.Quotient.mk X) (Submodule.Quotient.mk Y) := by
  rw [SmoothTwoForm.momentCocycle_eq_zero_iff.1 (momentCocycle_unitaryAction x) X Y,
    Dual.kksForm_mk]

/-- **The unitary action generates every tangent space of `CPⁿ`**: every tangent vector at the
line of a unit vector `y` is the image `dmk(v)` of a tangent vector `v` of the sphere, and the
image of `v` in `ℂⁿ⁺¹`, being real orthogonal to `y`, is `X y` for a skew-Hermitian `X`
(`Matrix.exists_conjTranspose_eq_neg_and_toEuclideanCLM_eq`). -/
theorem orbitTangent_unitaryAction (x : ComplexProjectiveSpace n) :
    (unitaryAction n).orbitTangent x = ⊤ := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h y =>
    refine eq_top_iff.2 fun w _ ↦ ((unitaryAction n).mem_orbitTangent_iff _).2 ?_
    obtain ⟨v, rfl⟩ := surjective_mfderiv_mk y w
    -- The image of `v` in `ℂⁿ⁺¹` is real orthogonal to `y`.
    have hv : mvfderiv (𝓡 (2 * n + 1))
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
          y v ∈ (ℝ ∙ (y : EuclideanSpace ℂ (Fin (n + 1))))ᗮ :=
      range_mvfderiv_subtypeVal (n := 2 * n + 1) y ▸ LinearMap.mem_range_self _ v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.real_inner_eq_re_inner] at hv
    obtain ⟨X, hX, hXy⟩ := exists_conjTranspose_eq_neg_and_toEuclideanCLM_eq
      (ne_zero_of_mem_unit_sphere y) hv
    exact ⟨⟨X, mem_unitaryLieAlgebra_iff.2 hX⟩, unitaryAction_apply_mk _ y hXy.symm⟩

end ComplexProjectiveSpace

end TauCeti
