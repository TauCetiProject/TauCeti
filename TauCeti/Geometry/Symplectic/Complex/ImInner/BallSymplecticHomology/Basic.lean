/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Vanishing
public import TauCeti.Analysis.InnerProductSpace.Calculus
public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian

/-!
# Continuation systems on the generators of the ball, and their vanishing direct limits

Let `G` be a nonzero complex inner product space of complex dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫_ℂ`; for `G = ℂⁿ` this is the standard symplectic space, the completion of the unit
ball `D²ⁿ`. The symplectic homology of the ball is the direct limit, over slopes `a → ∞`, of the
Floer homology of the Hamiltonians `a ‖z‖²`, which are linear at infinity with slope `a`
(`TauCeti.isLinearAtInfinity_mul_norm_sq`), connected by continuation maps. This file shows that
such a direct limit vanishes, for every system of twisted complexes and continuation cocycles
carried by the Floer generators of these Hamiltonians, under three hypotheses: the space is
nonzero, the slopes lie outside `π ℤ` and keep crossing multiples of `π`, and the differential
graded algebra of coefficients is concentrated in cohomological degrees `≤ 0`. The coefficients
may then be any differential graded right module over it.

The generators of the Floer complex of `a ‖z‖²` are its one-periodic orbits, graded by
`-CZ`, minus the Conley–Zehnder index (`TauCeti.SymplecticForm.orbitConleyZehnderIndex`).
This is the homological grading in which the constant orbit at a critical point `p` of a small
Hamiltonian has degree `n - ind_p`
(`TauCeti.SymplecticForm.orbitConleyZehnderIndex_const_eq_morseIndex_sub_finrank`), and the Floer
complex of a small `C²` Hamiltonian `H` is the Morse complex of `-H` shifted by `n`. A
continuation system (`TauCeti.ContinuationSystem`) over a preorder `ι` is **graded by the
Hamiltonians `a i ‖z‖²`** (`TauCeti.ContinuationSystem.IsGradedByMulNormSq`) when every generator
at `i` comes with a one-periodic orbit of `a i ‖z‖²` and has minus the Conley–Zehnder index of that
orbit as its index. The twisting cocycles and the continuation cocycles are arbitrary: the
conclusions hold for every choice of them, so in particular for the Floer counts.

* **The generators.** For a slope `a ∉ π ℤ` the only one-periodic orbit of `a ‖z‖²` is the
  constant orbit at the origin, whose Conley–Zehnder index is `-n (2 ⌊a / π⌋ + 1)`
  (`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_periodic`). So in a graded system every
  generator at `i` has index `n (2 ⌊a i / π⌋ + 1)`
  (`TauCeti.ContinuationSystem.IsGradedByMulNormSq.ind_eq`), which rises by `2 n` each time the
  slope crosses a multiple of `π`, the period of a Hopf circle on the boundary sphere
  (`TauCeti.ContinuationSystem.IsGradedByMulNormSq.ind_lt_ind`).
* **The indices escape upwards.** If every slope is followed along `ι` by one across a multiple
  of `π`, as when the slopes are unbounded along `ι`, every `i` has some `j ≥ i` all of whose
  generators have larger index than those at `i`
  (`TauCeti.ContinuationSystem.IsGradedByMulNormSq.exists_le_forall_ind_lt`). Continuation
  cocycles never raise the index, so the continuation maps across a multiple of `π` vanish.
* **The direct limit vanishes.** Hence, over a differential graded algebra concentrated in
  cohomological degrees `≤ 0`, every colimit of the cohomology of the system vanishes in every
  degree, for every coefficient module
  (`TauCeti.ContinuationSystem.IsGradedByMulNormSq.isZero_of_isColimit_homologyFunctor`), and the
  escape feeds the classical and spectral-sequence forms of the vanishing theorem
  (`TauCeti.ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor`,
  `TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X`) as well.

The Floer continuation system of the ball itself, made of the mod-two counts of Floer trajectories
and continuation cylinders of the Hamiltonians `a ‖z‖²`, is built in
`TauCeti.Geometry.Symplectic.Complex.ImInner.BallSymplecticHomology.FloerSystem`
(`TauCeti.ContinuationSystem.mulNormSq`). It is graded in this sense, so, when the slopes are
unbounded along a directed index set, the theorem shows that its direct limit vanishes
(`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_mulNormSq`), with coefficients
in any differential graded right module over a differential graded `ZMod 2`-algebra concentrated
in degrees `≤ 0`, and with no boundedness hypothesis on the homology of the module.

The hypotheses on the slopes and on the dimension matter. The constant system with one generator
of index `n (2 ⌊a / π⌋ + 1)` and the Kronecker continuation cocycles is graded by the constant
slope `a` (`TauCeti.ContinuationSystem.isGradedByMulNormSq_const`); its slope never crosses a
multiple of `π`, and its transition maps are identities, so over a nonempty directed `ι` its direct
limit is the cohomology of
its single twisted complex. On the zero space every orbit has index `0`; the ball `D⁰` is a point.

## Main definitions

* `TauCeti.ContinuationSystem.IsGradedByMulNormSq`: a continuation system whose generators are
  one-periodic orbits of the Hamiltonians `a i ‖z‖²`, with minus their Conley–Zehnder indices
  as indices.

## Main results

* `TauCeti.ContinuationSystem.IsGradedByMulNormSq.ind_eq`: the generators at `i` have index
  `n (2 ⌊a i / π⌋ + 1)`.
* `TauCeti.ContinuationSystem.IsGradedByMulNormSq.exists_le_forall_ind_lt`: the indices escape
  upwards.
* `TauCeti.ContinuationSystem.IsGradedByMulNormSq.isZero_of_isColimit_homologyFunctor`: the
  direct limit vanishes.
* `TauCeti.ContinuationSystem.isGradedByMulNormSq_const`: constant systems on the origin are
  graded by a constant slope.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §3 (the direct limit over slopes, and the symplectic cohomology of the ball).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.7 (symplectic homology with DG
  coefficients).
-/

public section

open CategoryTheory Limits Function Module

namespace TauCeti

universe w uR uA uM uP

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-! ### Continuation systems graded by the quadratic Hamiltonians -/

namespace ContinuationSystem

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ι : Type w} [Preorder ι]

variable (G) in
/-- A continuation system `S` over `ι` is **graded by the Hamiltonians `a i ‖z‖²`** on `G`, for
slopes `a : ι → ℝ`, when every generator `p` at `i` comes with a one-periodic orbit `γ` of the
quadratic Hamiltonian `a i ‖z‖²`, for the symplectic form `Im ⟪·, ·⟫_ℂ`, and the index of `p` is
`-CZ(γ)`, minus the Conley–Zehnder index of that orbit. These are the generators and the grading of
the Floer complexes whose direct limit over the slopes is the symplectic homology of the ball; the
twisting and continuation cocycles of `S` are not constrained. -/
def IsGradedByMulNormSq (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) (a : ι → ℝ) : Prop :=
  ∀ i (p : S.P i), ∃ (γ : ℝ → G) (hγ : ∀ t, HasDerivAt γ
      ((imInnerSymplecticForm G).hamiltonianVectorField (fun y ↦ a i * ‖y‖ ^ 2) (γ t)) t),
    Periodic γ 1 ∧
      (S.ind i p : ℝ) = -(imInnerSymplecticForm G).orbitConleyZehnderIndex
        (contDiff_uncurry_mul_norm_sq ℂ (a i))
        (continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt)

/-- The defining property of a continuation system graded by the Hamiltonians `a i ‖z‖²`. -/
theorem isGradedByMulNormSq_iff (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) (a : ι → ℝ) :
    S.IsGradedByMulNormSq G a ↔
      ∀ i (p : S.P i), ∃ (γ : ℝ → G) (hγ : ∀ t, HasDerivAt γ
          ((imInnerSymplecticForm G).hamiltonianVectorField (fun y ↦ a i * ‖y‖ ^ 2) (γ t)) t),
        Periodic γ 1 ∧
          (S.ind i p : ℝ) = -(imInnerSymplecticForm G).orbitConleyZehnderIndex
            (contDiff_uncurry_mul_norm_sq ℂ (a i))
            (continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt) :=
  Iff.rfl

namespace IsGradedByMulNormSq

variable {S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι} {a : ι → ℝ}

/-- **The index of the generators.** In a continuation system graded by the Hamiltonians
`a i ‖z‖²` on a space of complex dimension `n`, every generator at a slope `a i ∉ π ℤ` has index
`n (2 ⌊a i / π⌋ + 1)`. -/
theorem ind_eq (hS : S.IsGradedByMulNormSq G a) {i : ι} (ha : ∀ k : ℤ, a i ≠ k * Real.pi)
    (p : S.P i) : S.ind i p = finrank ℂ G * (2 * ⌊a i / Real.pi⌋ + 1) := by
  obtain ⟨γ, hγ, hper, hind⟩ := hS i p
  rw [orbitConleyZehnderIndex_mul_norm_sq_of_periodic ha _ hγ hper, neg_mul, neg_neg] at hind
  exact_mod_cast hind

/-- **The index rises across a multiple of `π`.** In a continuation system graded by the
Hamiltonians `a i ‖z‖²` on a nonzero space, if a multiple of `π` lies between the non-resonant
slopes `a i` and `a j`, every generator at `j` has larger index than every generator at `i`. -/
theorem ind_lt_ind [Nontrivial G] (hS : S.IsGradedByMulNormSq G a) {i j : ι}
    (hai : ∀ k : ℤ, a i ≠ k * Real.pi) (haj : ∀ k : ℤ, a j ≠ k * Real.pi)
    (hij : ⌊a i / Real.pi⌋ < ⌊a j / Real.pi⌋) (x : S.P i) (y : S.P j) :
    S.ind i x < S.ind j y := by
  rw [hS.ind_eq hai, hS.ind_eq haj]
  have hn : (0 : ℤ) < finrank ℂ G := by exact_mod_cast finrank_pos
  gcongr

/-- **The indices escape upwards.** In a continuation system graded by the Hamiltonians
`a i ‖z‖²` on a nonzero space, with slopes outside `π ℤ`, if every slope `a i` is followed along
`ι` by a slope `a j` across a multiple of `π`, then every `i` has some `j ≥ i` such that every
generator at `j` has larger index than every generator at `i`. This is the hypothesis of the
vanishing theorems `TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor`,
`TauCeti.ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor` and
`TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X`. -/
theorem exists_le_forall_ind_lt [Nontrivial G] (hS : S.IsGradedByMulNormSq G a)
    (ha : ∀ i (k : ℤ), a i ≠ k * Real.pi)
    (hcross : ∀ i, ∃ j, i ≤ j ∧ ⌊a i / Real.pi⌋ < ⌊a j / Real.pi⌋) (i : ι) :
    ∃ j, i ≤ j ∧ ∀ x y, S.ind i x < S.ind j y :=
  have ⟨j, hij, hfl⟩ := hcross i
  ⟨j, hij, hS.ind_lt_ind (ha i) (ha j) hfl⟩

variable {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

/-- **Direct limits of systems graded by `a ‖z‖²` vanish.** Let `S` be a continuation system
graded by the Hamiltonians `a i ‖z‖²` on a nonzero space, over a differential graded algebra
concentrated in cohomological degrees `≤ 0`, with slopes outside `π ℤ`. If every slope `a i` is
followed along `ι` by a slope `a j` across a multiple of `π`, as when the slopes are unbounded along
`ι`, every colimit of the cohomology of `S` vanishes, in every degree and for every coefficient
module. In particular this applies to the Floer continuation system of the ball,
`TauCeti.ContinuationSystem.mulNormSq`. -/
theorem isZero_of_isColimit_homologyFunctor [Nontrivial G] (hS : S.IsGradedByMulNormSq G a)
    (ha : ∀ i (k : ℤ), a i ≠ k * Real.pi)
    (hcross : ∀ i, ∃ j, i ≤ j ∧ ⌊a i / Real.pi⌋ < ⌊a j / Real.pi⌋)
    (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (n : ℤ)
    {c : Cocone (S.homologyFunctor hM n)} (hc : IsColimit c) : IsZero c.pt :=
  S.isZero_of_isColimit_homologyFunctor hM h𝒜 (hS.exists_le_forall_ind_lt ha hcross) n hc

end IsGradedByMulNormSq

/-- **A constant slope grades the constant system.** For a slope `a ∉ π ℤ`, the constant
continuation system of a twisting cocycle on a single generator of index `n (2 ⌊a / π⌋ + 1)` is
graded by the constant slope `a`, its generator being the constant orbit at the origin. Its slope
never crosses a multiple of `π`. -/
theorem isGradedByMulNormSq_const {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (m : TwistingCocycle 𝒜 d PUnit.{uP + 1} fun _ ↦ finrank ℂ G * (2 * ⌊a / Real.pi⌋ + 1)) :
    (const h ι m).IsGradedByMulNormSq G fun _ ↦ a := fun _ _ ↦
  ⟨fun _ ↦ 0, hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq a, fun _ ↦ rfl, by
    rw [orbitConleyZehnderIndex_mul_norm_sq_of_periodic ha _
      (hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq a) fun _ ↦ rfl, const_ind]
    push_cast
    ring⟩

end ContinuationSystem

end TauCeti
