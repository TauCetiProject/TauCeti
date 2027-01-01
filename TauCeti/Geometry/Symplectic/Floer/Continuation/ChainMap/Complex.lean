/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.ActionSequence
public import TauCeti.Algebra.Homology.DG.Twisted.ScalarMatrix
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex

/-!
# Continuation maps between Floer complexes

Let `H₋` and `H₊` be time-dependent Hamiltonians on a symplectic vector space `(V, ω)`, let `J₋` and
`J₊` be families of almost complex structures, and let `B` be a set containing finitely many
one-periodic orbits of `H₋` and of `H₊`. Suppose that the matrices `∂₋` and `∂₊` of the mod-two
Floer differentials (`TauCeti.SymplecticForm.floerMatrix`) square to zero, so that the Floer
complexes `TauCeti.SymplecticForm.floerComplex` are defined. Floer data on the cylinder that
interpolate between the two ends have a continuation matrix `Φ`
(`TauCeti.SymplecticForm.continuationMatrix`), which counts Floer cylinders modulo two between
orbits of equal Conley–Zehnder index and is zero between orbits of different indices. This file
turns `Φ` into a chain map between the Floer complexes, the **continuation map**, and proves its
formal properties: functoriality, invariance under homotopies, and compatibility with the action
filtration.

The equation `∂₋ Φ = Φ ∂₊` is the hypothesis `hΦ` below. It is a theorem for regular data that
satisfy an a priori bound (`TauCeti.SymplecticForm.floerMatrix_mul_continuationMatrix_eq`), in
particular for regular homotopies that are quadratic at infinity with nondecreasing slope, on a
large ball (`TauCeti.SymplecticForm.floerMatrix_closedBall_mul_continuationMatrix_eq`). It also
holds whenever both Floer matrices vanish.

* **The chain map.** The continuation map `TauCeti.SymplecticForm.floerContinuationHom` sends an
  orbit `x` of `H₋` to `∑ y, Φ x y • y`
  (`TauCeti.SymplecticForm.floerContinuationHom_f_floerComplexBasis`).
* **DG coefficients.** The matrix `Φ` defines a continuation cocycle between the Floer cocycles over
  every differential graded algebra over `ZMod 2`
  (`TauCeti.SymplecticForm.floerContinuationCocycle`), and the continuation map is its morphism of
  twisted complexes with coefficients in `ZMod 2`.
* **Functoriality.** If `Φ` is the identity matrix, so is the continuation map
  (`TauCeti.SymplecticForm.floerContinuationHom_eq_id`). This is the case for a constant homotopy
  of regular data (`TauCeti.SymplecticForm.floerContinuationHom_comp_snd_eq_id`). If the
  continuation matrices multiply, the continuation maps compose
  (`TauCeti.SymplecticForm.floerContinuationHom_comp`).
* **Homotopies.** If a matrix `T` that lowers the degree by one satisfies `Φ₀ + Φ₁ = ∂₋ T + T ∂₊`,
  the continuation maps of `Φ₀` and of `Φ₁` agree on homology
  (`TauCeti.SymplecticForm.homologyMap_floerContinuationHom_eq`). For a regular path of data, the
  matrix `TauCeti.SymplecticForm.continuationFamilyMatrix` of the path satisfies this equation
  exactly when certain numbers of boundary points are even
  (`TauCeti.SymplecticForm.continuationMatrix_add_eq_iff`).
* **Action.** Let `𝒜_H = -A`, for `A` the action `TauCeti.SymplecticForm.hamiltonianAction`, and
  suppose that `A(x) ≤ A(y) + c` for every nonzero entry `Φ x y`. This holds with `c = ∫ b` when
  `-∂_s H ≤ b`
  (`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_continuationMatrix_ne_zero`), and
  with `c = 0` for a monotone homotopy
  (`TauCeti.SymplecticForm.hamiltonianAction_le_of_continuationMatrix_ne_zero_of_monotone`). Then
  the continuation map sends the subcomplex `FC^{<b}(H₋)` into `FC^{<b'}(H₊)` whenever `b + c ≤ b'`,
  and it induces a morphism of the action exact sequences
  (`TauCeti.SymplecticForm.floerActionShortComplexMap`,
  `TauCeti.SymplecticForm.floerSublevelContinuationHom`). These morphisms are functorial
  (`TauCeti.SymplecticForm.floerActionShortComplexMap_eq_id`,
  `TauCeti.SymplecticForm.floerActionShortComplexMap_comp`), and invariant on homology under
  homotopies whose entries satisfy the same action bound
  (`TauCeti.SymplecticForm.homologyMap_floerSublevelContinuationHom_eq`,
  `TauCeti.SymplecticForm.homologyMap_floerActionShortComplexMap_τ₃_eq`). On homology the
  continuation map raises the level of the action filtration and the spectral invariants by at
  most `c`
  (`TauCeti.SymplecticForm.map_floerHomologyFiltration_le`,
  `TauCeti.SymplecticForm.spectralInvariant_homologyMap_floerContinuationHom_le`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on continuation maps and the
  action filtration.
-/

public section

noncomputable section

open CategoryTheory Function Matrix Module
open scoped Manifold NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Jm Jp Jq : ℝ → V → AlmostComplexStructure V} {Hm Hp Hq : ℝ → V → ℝ}
  {B : Set V} {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}
  {hHq : ContDiff ℝ 2 (uncurry Hq)} [Fintype (ω.periodicOrbitsIn Hm B)]
  [Fintype (ω.periodicOrbitsIn Hp B)] [Fintype (ω.periodicOrbitsIn Hq B)]
  {J J₀ J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt Ks₀ Kt₀ Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × ℝ → V → ℝ}
  (hDDm : ω.floerMatrix Jm B hHm * ω.floerMatrix Jm B hHm = 0)
  (hDDp : ω.floerMatrix Jp B hHp * ω.floerMatrix Jp B hHp = 0)
  (hDDq : ω.floerMatrix Jq B hHq * ω.floerMatrix Jq B hHq = 0)

/-! ### Matrices that raise `𝒜_H = -A` by at most `c` -/

section ActionBound

variable {c b b' : ℝ} {M : Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2)}
  (hcM : ∀ x y, M x y ≠ 0 → ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c)
include hcM
omit [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)]

/-- A matrix whose nonzero entries satisfy `A(x) ≤ A(y) + c` vanishes at `(x, y)` when
`-A(x) + c < -A(y)`. -/
private theorem matrix_eq_zero_of_add_lt {x : ω.periodicOrbitsIn Hm B}
    {y : ω.periodicOrbitsIn Hp B}
    (hxy : -ω.hamiltonianAction Hm x + c < -ω.hamiltonianAction Hp y) : M x y = 0 :=
  not_not.1 fun hne ↦ (hcM x y hne).not_gt (by linarith)

/-- If the nonzero entries of a matrix satisfy `A(x) ≤ A(y) + c` and `b + c ≤ b'`, the matrix
vanishes from the orbits with `𝒜_{H₋} < b` to the orbits with `𝒜_{H₊} ≥ b'`. -/
private theorem matrix_eq_zero_of_mem_setOf_lt (hb : b + c ≤ b') :
    ∀ x y, x ∈ {x : ω.periodicOrbitsIn Hm B | -ω.hamiltonianAction Hm x < b} →
      y ∉ {y : ω.periodicOrbitsIn Hp B | -ω.hamiltonianAction Hp y < b'} → M x y = 0 := by
  intro x y hx hy
  rw [Set.mem_ofPred_eq] at hx hy
  exact matrix_eq_zero_of_add_lt hcM (by linarith)

/-- If the nonzero entries of a matrix satisfy `A(x) ≤ A(y) + c` and `b + c ≤ b'`, the matrix
vanishes from outside the orbits with `𝒜_{H₋} ≥ b` to the orbits with `𝒜_{H₊} ≥ b'`. -/
private theorem matrix_eq_zero_of_notMem_setOf_le (hb : b + c ≤ b') :
    ∀ x y, x ∉ {x : ω.periodicOrbitsIn Hm B | b ≤ -ω.hamiltonianAction Hm x} →
      y ∈ {y : ω.periodicOrbitsIn Hp B | b' ≤ -ω.hamiltonianAction Hp y} → M x y = 0 := by
  intro x y hx hy
  rw [Set.mem_ofPred_eq, not_le] at hx
  rw [Set.mem_ofPred_eq] at hy
  exact matrix_eq_zero_of_add_lt hcM (by linarith)

end ActionBound

/-! ### The continuation cocycle over a differential graded algebra -/

section Cocycle

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {𝒜 : ℤ → Submodule (ZMod 2) A}
  [GradedAlgebra 𝒜] {d : A →ₗ[ZMod 2] A} (hd : d 1 = 0)

section Defs

variable (hΦ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J Ks Kt hHm hHp B =
    ω.continuationMatrix J Ks Kt hHm hHp B * ω.floerMatrix Jp B hHp)

/-- **The continuation cocycle of the continuation matrix.** If the continuation matrix commutes
with the Floer differentials of the two ends, its entries, read in a graded algebra `𝒜` over
`ZMod 2` with a differential `d` that kills `1`, form a continuation cocycle between the Floer
cocycles `TauCeti.SymplecticForm.floerTwistingCocycle` of the two ends. -/
def floerContinuationCocycle : ContinuationCocycle (floerTwistingCocycle (𝒜 := 𝒜) hDDm hd)
    (floerTwistingCocycle (𝒜 := 𝒜) hDDp hd) :=
  .ofMatrix (floerTwistingCocycle_m hDDm hd) (floerTwistingCocycle_m hDDp hd) hd
    (ω.continuationMatrix J Ks Kt hHm hHp B)
    (fun x y hxy ↦ by rw [floerDegree_eq_of_continuationMatrix_ne_zero hxy]) hΦ

/-- The entries of the continuation cocycle are the entries of the continuation matrix. -/
@[simp]
theorem floerContinuationCocycle_ν (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B) :
    (floerContinuationCocycle (𝒜 := 𝒜) hDDm hDDp hd hΦ).ν x y =
      algebraMap (ZMod 2) A (ω.continuationMatrix J Ks Kt hHm hHp B x y) :=
  ContinuationCocycle.ofMatrix_ν ..

/-- **The continuation cocycle does not raise `𝒜_H = -A` by more than `c`** if the nonzero entries
of the continuation matrix satisfy `A(x) ≤ A(y) + c`. This is the hypothesis on actions of the
filtration results for twisted complexes, for coefficients in any graded algebra over `ZMod 2`. -/
theorem floerContinuationCocycle_ν_eq_zero_of_add_lt {c : ℝ}
    (hc : ∀ x y, ω.continuationMatrix J Ks Kt hHm hHp B x y ≠ 0 →
      ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c)
    (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B)
    (hxy : -ω.hamiltonianAction Hm x + c < -ω.hamiltonianAction Hp y) :
    (floerContinuationCocycle (𝒜 := 𝒜) hDDm hDDp hd hΦ).ν x y = 0 := by
  rw [floerContinuationCocycle_ν, matrix_eq_zero_of_add_lt hc hxy, map_zero]

/-- If the nonzero entries of the continuation matrix satisfy `A(x) ≤ A(y) + c` and `b + c ≤ b'`,
the continuation cocycle has no nonzero entry from an orbit with `𝒜_{H₋} < b` to an orbit with
`𝒜_{H₊} ≥ b'`. -/
theorem floerContinuationCocycle_ν_eq_zero_of_mem_setOf_lt {c b b' : ℝ}
    (hc : ∀ x y, ω.continuationMatrix J Ks Kt hHm hHp B x y ≠ 0 →
      ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c) (hb : b + c ≤ b')
    (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B)
    (hx : x ∈ {x : ω.periodicOrbitsIn Hm B | -ω.hamiltonianAction Hm x < b})
    (hy : y ∉ {y : ω.periodicOrbitsIn Hp B | -ω.hamiltonianAction Hp y < b'}) :
    (floerContinuationCocycle (𝒜 := 𝒜) hDDm hDDp hd hΦ).ν x y = 0 := by
  rw [floerContinuationCocycle_ν, matrix_eq_zero_of_mem_setOf_lt hc hb x y hx hy, map_zero]

/-- If the nonzero entries of the continuation matrix satisfy `A(x) ≤ A(y) + c` and `b + c ≤ b'`,
the continuation cocycle has no nonzero entry from an orbit outside `𝒜_{H₋} ≥ b` to an orbit with
`𝒜_{H₊} ≥ b'`: it induces a map between the quotient complexes. -/
theorem floerContinuationCocycle_ν_eq_zero_of_notMem_setOf_le {c b b' : ℝ}
    (hc : ∀ x y, ω.continuationMatrix J Ks Kt hHm hHp B x y ≠ 0 →
      ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c) (hb : b + c ≤ b')
    (x : ω.periodicOrbitsIn Hm B) (y : ω.periodicOrbitsIn Hp B)
    (hx : x ∉ {x : ω.periodicOrbitsIn Hm B | b ≤ -ω.hamiltonianAction Hm x})
    (hy : y ∈ {y : ω.periodicOrbitsIn Hp B | b' ≤ -ω.hamiltonianAction Hp y}) :
    (floerContinuationCocycle (𝒜 := 𝒜) hDDm hDDp hd hΦ).ν x y = 0 := by
  rw [floerContinuationCocycle_ν, matrix_eq_zero_of_notMem_setOf_le hc hb x y hx hy, map_zero]

end Defs

/-- If the continuation matrix from `(J₋, H₋)` to itself is the identity matrix, its continuation
cocycle is the Kronecker cocycle. -/
theorem floerContinuationCocycle_eq_refl [DecidableEq (ω.periodicOrbitsIn Hm B)]
    (h1 : ω.continuationMatrix J Ks Kt hHm hHm B = 1)
    (hΦ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J Ks Kt hHm hHm B =
      ω.continuationMatrix J Ks Kt hHm hHm B * ω.floerMatrix Jm B hHm) :
    floerContinuationCocycle (𝒜 := 𝒜) hDDm hDDm hd hΦ =
      .refl hd (floerTwistingCocycle (𝒜 := 𝒜) hDDm hd) :=
  ContinuationCocycle.ofMatrix_eq_refl _ hd h1 _ hΦ

variable (h : IsDGAlgebra 𝒜 d)
  (hΦ₀ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B =
    ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B * ω.floerMatrix Jp B hHp)

section Comp

variable (hΦ₁ : ω.floerMatrix Jp B hHp * ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B =
    ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B * ω.floerMatrix Jq B hHq)
  (hΦ₂ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B =
    ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B * ω.floerMatrix Jq B hHq)

/-- If the continuation matrix from `H₋` to `H_q` is the product of those from `H₋` to `H₊` and from
`H₊` to `H_q`, its continuation cocycle is the composite of theirs. -/
theorem floerContinuationCocycle_comp
    (hmul : ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B * ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B =
      ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B) :
    (floerContinuationCocycle hDDm hDDp h.map_one_eq_zero hΦ₀).comp h
        (floerContinuationCocycle hDDp hDDq h.map_one_eq_zero hΦ₁) =
      floerContinuationCocycle (𝒜 := 𝒜) hDDm hDDq h.map_one_eq_zero hΦ₂ :=
  ContinuationCocycle.ofMatrix_comp_ofMatrix _ _ _ h hmul _ hΦ₀ _ hΦ₁ _ hΦ₂

end Comp

section Homotopy

variable (hΦ₁ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B =
    ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B * ω.floerMatrix Jp B hHp)
  (T : Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2))
  (hT : ∀ x y, T x y ≠ 0 → floerDegree hHp y + 1 = floerDegree hHm x)
  (hadd : ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B + ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B =
    ω.floerMatrix Jm B hHm * T + T * ω.floerMatrix Jp B hHp)

/-- **The parametrized cocycle between two continuation cocycles.** Let `Φ₀` and `Φ₁` be two
continuation matrices from `H₋` to `H₊`. A matrix `T` that lowers the degree by one, with
`Φ₀ + Φ₁ = ∂₋ T + T ∂₊`, is a parametrized cocycle between the continuation cocycles of `Φ₀` and of
`Φ₁`. For a path of data, `T` is meant to be
`TauCeti.SymplecticForm.continuationFamilyMatrix`. -/
def floerContinuationParametrizedCocycle :
    ParametrizedCocycle (floerContinuationCocycle (𝒜 := 𝒜) hDDm hDDp hd hΦ₀)
      (floerContinuationCocycle hDDm hDDp hd hΦ₁) :=
  .ofMatrix (floerTwistingCocycle_m hDDm hd) (floerTwistingCocycle_m hDDp hd) hd
    (floerContinuationCocycle_ν hDDm hDDp hd hΦ₀) (floerContinuationCocycle_ν hDDm hDDp hd hΦ₁)
    T (fun x y hxy ↦ by rw [neg_neg, neg_neg, hT x y hxy])
    (by rw [ZModModule.sub_eq_add, add_comm, hadd])

/-- The entries of the parametrized cocycle of `T` are the entries of `T`. -/
@[simp]
theorem floerContinuationParametrizedCocycle_h (x : ω.periodicOrbitsIn Hm B)
    (y : ω.periodicOrbitsIn Hp B) :
    (floerContinuationParametrizedCocycle (𝒜 := 𝒜) hDDm hDDp hd hΦ₀ hΦ₁ T hT hadd).h x y =
      algebraMap (ZMod 2) A (T x y) :=
  ParametrizedCocycle.ofMatrix_h ..

end Homotopy

end Cocycle

/-! ### The continuation map -/

section Hom

variable (hΦ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J Ks Kt hHm hHp B =
    ω.continuationMatrix J Ks Kt hHm hHp B * ω.floerMatrix Jp B hHp)

/-- **The continuation map** between the Floer complexes of `(H₋, J₋)` and `(H₊, J₊)`, for a
continuation matrix `Φ` that satisfies `∂₋ Φ = Φ ∂₊`: the chain map that sends an orbit `x` to
`∑ y, Φ x y • y`. It is the morphism of the continuation cocycle with coefficients in `ZMod 2`. The
definition is reducible, so that the results on continuation cocycles apply to it. -/
abbrev floerContinuationHom : floerComplex hDDm ⟶ floerComplex hDDp :=
  (floerContinuationCocycle (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDDm hDDp
    (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero hΦ).continuationHom
      (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule

/-- **The continuation map on orbits.** The continuation map sends an orbit `x` of degree `n` to
`∑ y, Φ x y • y`, over the orbits `y` of degree `n`. The entry `Φ x y` of the continuation matrix
is the number modulo two of Floer cylinders from `x` to `y` when `x` and `y` have the same
Conley–Zehnder index, and zero otherwise; equal degrees, the floors of the indices, do not force
equal indices for degenerate orbits. For nondegenerate orbits the degree is the index
(`TauCeti.SymplecticForm.intCast_floerDegree`), so every entry in the sum counts cylinders. -/
@[simp]
theorem floerContinuationHom_f_floerComplexBasis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn Hm B // floerDegree hHm x = n}) :
    ((floerContinuationHom hDDm hDDp hΦ).f n).hom (floerComplexBasis hDDm n x) =
      ∑ y : {y : ω.periodicOrbitsIn Hp B // floerDegree hHp y = n},
        ω.continuationMatrix J Ks Kt hHm hHp B x y • floerComplexBasis hDDp n y := by
  classical
  refine (floerComplexBasis hDDp n).ext_elem fun y ↦ ?_
  rw [Basis.repr_sum_self, floerComplexBasis_repr_apply,
    ContinuationCocycle.continuationHom_f_apply, twistedCochainComplexXEquiv_floerComplexBasis,
    continuationMap_single_apply, floerContinuationCocycle_ν, Algebra.algebraMap_self_apply,
    op_smul_eq_mul, one_mul]

/-- If the continuation matrix from `(J₋, H₋)` to itself is the identity matrix, the continuation
map is the identity. -/
theorem floerContinuationHom_eq_id [DecidableEq (ω.periodicOrbitsIn Hm B)]
    (h1 : ω.continuationMatrix J Ks Kt hHm hHm B = 1)
    (hΦ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J Ks Kt hHm hHm B =
      ω.continuationMatrix J Ks Kt hHm hHm B * ω.floerMatrix Jm B hHm) :
    floerContinuationHom hDDm hDDm hΦ = 𝟙 (floerComplex hDDm) := by
  rw [floerContinuationHom, floerContinuationCocycle_eq_refl hDDm _ h1 hΦ,
    ContinuationCocycle.continuationHom_refl]

variable (hΦ₀ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B =
    ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B * ω.floerMatrix Jp B hHp)

section Comp

variable (hΦ₁ : ω.floerMatrix Jp B hHp * ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B =
    ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B * ω.floerMatrix Jq B hHq)
  (hΦ₂ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B =
    ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B * ω.floerMatrix Jq B hHq)

/-- If the continuation matrix from `H₋` to `H_q` is the product of those from `H₋` to `H₊` and from
`H₊` to `H_q`, its continuation map is the composite of theirs. -/
@[reassoc]
theorem floerContinuationHom_comp
    (hmul : ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B * ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B =
      ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B) :
    floerContinuationHom hDDm hDDp hΦ₀ ≫ floerContinuationHom hDDp hDDq hΦ₁ =
      floerContinuationHom hDDm hDDq hΦ₂ := by
  rw [floerContinuationHom, floerContinuationHom, ← ContinuationCocycle.continuationHom_comp,
    floerContinuationCocycle_comp hDDm hDDp hDDq _ hΦ₀ hΦ₁ hΦ₂ hmul]

end Comp

section Homotopy

variable (hΦ₁ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B =
    ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B * ω.floerMatrix Jp B hHp)
  (T : Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2))
  (hT : ∀ x y, T x y ≠ 0 → floerDegree hHp y + 1 = floerDegree hHm x)
  (hadd : ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B + ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B =
    ω.floerMatrix Jm B hHm * T + T * ω.floerMatrix Jp B hHp)

/-- **The chain homotopy between two continuation maps.** A matrix `T` that lowers the degree by
one, with `Φ₀ + Φ₁ = ∂₋ T + T ∂₊`, gives a chain homotopy between the continuation maps of `Φ₁` and
of `Φ₀`. -/
abbrev floerContinuationHomotopy :
    Homotopy (floerContinuationHom hDDm hDDp hΦ₁) (floerContinuationHom hDDm hDDp hΦ₀) :=
  (floerContinuationParametrizedCocycle hDDm hDDp _ hΦ₀ hΦ₁ T hT hadd).homotopy _

/-- **The chain homotopy on orbits.** The component of the chain homotopy from degree `n + 1` to
degree `n` sends an orbit `x` to `∑ y, T x y • y`, over the orbits `y` of degree `n`. -/
@[simp]
theorem floerContinuationHomotopy_hom_floerComplexBasis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn Hm B // floerDegree hHm x = n + 1}) :
    ((floerContinuationHomotopy hDDm hDDp hΦ₀ hΦ₁ T hT hadd).hom (n + 1) n).hom
        (floerComplexBasis hDDm (n + 1) x) =
      ∑ y : {y : ω.periodicOrbitsIn Hp B // floerDegree hHp y = n},
        T x y • floerComplexBasis hDDp n y := by
  classical
  refine (floerComplexBasis hDDp n).ext_elem fun y ↦ ?_
  rw [Basis.repr_sum_self, floerComplexBasis_repr_apply, ParametrizedCocycle.homotopy_hom_apply,
    twistedCochainComplexXEquiv_floerComplexBasis,
    homotopyMap_single_apply _ _ ((mem_trivialGrading_iff (ZMod 2) (ZMod 2)).2 (Or.inl rfl)),
    floerContinuationParametrizedCocycle_h, Algebra.algebraMap_self_apply, Int.negOnePow_zero,
    one_smul, op_smul_eq_mul, one_mul]

include hT hadd in
/-- **Homotopic data induce the same map on Floer homology.** If a matrix `T` that lowers the degree
by one satisfies `Φ₀ + Φ₁ = ∂₋ T + T ∂₊`, the continuation maps of `Φ₀` and of `Φ₁` agree on
homology. -/
theorem homologyMap_floerContinuationHom_eq (n : ℤ) :
    HomologicalComplex.homologyMap (floerContinuationHom hDDm hDDp hΦ₀) n =
      HomologicalComplex.homologyMap (floerContinuationHom hDDm hDDp hΦ₁) n :=
  ((floerContinuationHomotopy hDDm hDDp hΦ₀ hΦ₁ T hT hadd).homologyMap_eq n).symm

end Homotopy

end Hom

/-! ### The action estimate -/

section Action

variable
  (hactm : ∀ x y : ω.periodicOrbitsIn Hm B,
    ω.floerMatrix Jm B hHm x y ≠ 0 → ω.hamiltonianAction Hm x < ω.hamiltonianAction Hm y)
  (hactp : ∀ x y : ω.periodicOrbitsIn Hp B,
    ω.floerMatrix Jp B hHp x y ≠ 0 → ω.hamiltonianAction Hp x < ω.hamiltonianAction Hp y)
  (hΦ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J Ks Kt hHm hHp B =
    ω.continuationMatrix J Ks Kt hHm hHp B * ω.floerMatrix Jp B hHp)
  {c : ℝ} (hc : ∀ x y, ω.continuationMatrix J Ks Kt hHm hHp B x y ≠ 0 →
    ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c)

section Sublevel

variable {b b' : ℝ} (hb : b + c ≤ b')

open scoped Classical in
/-- **The continuation map on the action exact sequences.** Suppose that the nonzero entries of the
continuation matrix satisfy `A(x) ≤ A(y) + c`, that is, `𝒜(y) ≤ 𝒜(x) + c` for `𝒜 = -A`, and let
`b + c ≤ b'`. Then the continuation map sends the subcomplex spanned by the orbits of `H₋` with
`𝒜 < b` into the subcomplex spanned by the orbits of `H₊` with `𝒜 < b'`. Together with the maps
that it induces on these subcomplexes and on the quotient complexes, it is a morphism between the
exact sequences `TauCeti.SymplecticForm.floerActionShortComplex` of the two ends. -/
def floerActionShortComplexMap :
    floerActionShortComplex hDDm hactm b ⟶ floerActionShortComplex hDDp hactp b' :=
  (floerContinuationCocycle (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDDm hDDp
    (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero hΦ).restrictShortComplexMap
      (isDGAlgebra_trivialGrading (ZMod 2)) _ _ _ _ _ _ _ _ _
        (floerContinuationCocycle_ν_eq_zero_of_mem_setOf_lt hDDm hDDp _ hΦ hc hb)

open scoped Classical in
/-- The first component of the morphism of action exact sequences is the morphism of the
restriction of the continuation cocycle to the orbits of `H₋` with `𝒜 < b` and the orbits of `H₊`
with `𝒜 < b'`. -/
theorem floerActionShortComplexMap_τ₁ :
    (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ hc hb).τ₁ =
      ((floerContinuationCocycle (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDDm hDDp
        (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero hΦ).restrictSubcomplex _
          (TwistingCocycle.m_eq_zero_of_mem_setOf_lt _
            (floerTwistingCocycle_m_eq_zero_of_lt hDDm hactm _)) _
          (TwistingCocycle.m_eq_zero_of_mem_setOf_lt _
            (floerTwistingCocycle_m_eq_zero_of_lt hDDp hactp _))
          (floerContinuationCocycle_ν_eq_zero_of_mem_setOf_lt hDDm hDDp _ hΦ hc hb)).continuationHom
        (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule :=
  ContinuationCocycle.restrictShortComplexMap_τ₁ ..

/-- The middle component of the morphism of action exact sequences is the continuation map. -/
@[simp]
theorem floerActionShortComplexMap_τ₂ :
    (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ hc hb).τ₂ =
      floerContinuationHom hDDm hDDp hΦ := by
  classical
  exact ContinuationCocycle.restrictShortComplexMap_τ₂ ..

open scoped Classical in
/-- The third component of the morphism of action exact sequences, the map between the quotient
complexes `FC^{≥b}(H₋)` and `FC^{≥b'}(H₊)`, is the morphism of the restriction of the continuation
cocycle to the orbits of `H₋` with `𝒜 ≥ b` and the orbits of `H₊` with `𝒜 ≥ b'`. -/
theorem floerActionShortComplexMap_τ₃ :
    (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ hc hb).τ₃ =
      ((floerContinuationCocycle (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDDm hDDp
        (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero hΦ).restrictQuotient
          {x | b ≤ -ω.hamiltonianAction Hm x}
          (TwistingCocycle.m_eq_zero_of_notMem_setOf_le _
            (floerTwistingCocycle_m_eq_zero_of_lt hDDm hactm _))
          {y | b' ≤ -ω.hamiltonianAction Hp y}
          (TwistingCocycle.m_eq_zero_of_notMem_setOf_le _
            (floerTwistingCocycle_m_eq_zero_of_lt hDDp hactp _))
          (floerContinuationCocycle_ν_eq_zero_of_notMem_setOf_le hDDm hDDp _ hΦ hc
            hb)).continuationHom
        (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule :=
  ContinuationCocycle.restrictShortComplexMap_τ₃ ..

/-- **The continuation map `FC^{<b}(H₋) ⟶ FC^{<b'}(H₊)`** between the sublevel complexes, if the
nonzero entries of the continuation matrix satisfy `A(x) ≤ A(y) + c` and `b + c ≤ b'`. For a
monotone homotopy `c = 0`, and `b' = b` is allowed. -/
abbrev floerSublevelContinuationHom :
    floerSublevelComplex hDDm hactm b ⟶ floerSublevelComplex hDDp hactp b' :=
  (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ hc hb).τ₁

/-- **The action estimate for the continuation map.** The continuation map sends `FC^{<b}(H₋)` into
`FC^{<b'}(H₊)` if `b + c ≤ b'`: on `FC^{<b}(H₋)` it is the continuation map between the sublevel
complexes, followed by the inclusion. -/
@[reassoc]
theorem floerSublevelInclusion_comp_floerContinuationHom :
    floerSublevelInclusion hDDm hactm b ≫ floerContinuationHom hDDm hDDp hΦ =
      floerSublevelContinuationHom hDDm hDDp hactm hactp hΦ hc hb ≫
        floerSublevelInclusion hDDp hactp b' := by
  rw [← floerActionShortComplexMap_τ₂ hDDm hDDp hactm hactp hΦ hc hb]
  exact (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ hc hb).comm₁₂.symm

/-- The continuation map between the sublevel complexes sends an orbit `x` to `∑ y, Φ x y • y`, over
the orbits `y` of the same degree with `𝒜 < b'`. -/
@[simp]
theorem floerSublevelContinuationHom_f_floerSublevelComplexBasis (n : ℤ)
    (x : {x : {x : ω.periodicOrbitsIn Hm B | -ω.hamiltonianAction Hm x < b} //
      floerDegree hHm x.val = n}) :
    ((floerSublevelContinuationHom hDDm hDDp hactm hactp hΦ hc hb).f n).hom
        (floerSublevelComplexBasis hDDm hactm b n x) =
      ∑ y : {y : {y : ω.periodicOrbitsIn Hp B | -ω.hamiltonianAction Hp y < b'} //
          floerDegree hHp y.val = n},
        ω.continuationMatrix J Ks Kt hHm hHp B x.val.val y.val.val •
          floerSublevelComplexBasis hDDp hactp b' n y := by
  classical
  refine (floerSublevelComplexBasis hDDp hactp b' n).ext_elem fun y ↦ ?_
  rw [Basis.repr_sum_self, floerSublevelComplexBasis_repr_apply]
  -- The types of the basis vectors depend on the unfolded sublevel complexes, so the formula for
  -- the restricted continuation cocycle cannot be used to rewrite.
  rw [floerSublevelContinuationHom, floerActionShortComplexMap_τ₁]
  refine (congrFun (ContinuationCocycle.continuationHom_f_apply
    (h := isDGAlgebra_trivialGrading (ZMod 2)) _ _ n
    (floerSublevelComplexBasis hDDm hactm b n x)) y.val).trans ?_
  rw [twistedCochainComplexXEquiv_floerSublevelComplexBasis, continuationMap_single_apply,
    ContinuationCocycle.restrictSubcomplex_ν, floerContinuationCocycle_ν,
    Algebra.algebraMap_self_apply, op_smul_eq_mul, one_mul]

/-- **Homotopic data induce the same map on the homology of the sublevel complexes.** Let `Φ` and
`Φ₁` be continuation matrices from `H₋` to `H₊`, and let `T` be a matrix that lowers the degree by
one, with `Φ + Φ₁ = ∂₋ T + T ∂₊`. If the nonzero entries of the three matrices `Φ`, `Φ₁` and `T`
satisfy `A(x) ≤ A(y) + c`, and `b + c ≤ b'`, the continuation maps `FC^{<b}(H₋) ⟶ FC^{<b'}(H₊)` of
`Φ` and of `Φ₁` agree on homology. -/
theorem homologyMap_floerSublevelContinuationHom_eq
    (hΦ₁ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B =
      ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B * ω.floerMatrix Jp B hHp)
    (hc₁ : ∀ x y, ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B x y ≠ 0 →
      ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c)
    (T : Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2))
    (hT : ∀ x y, T x y ≠ 0 → floerDegree hHp y + 1 = floerDegree hHm x)
    (hadd : ω.continuationMatrix J Ks Kt hHm hHp B + ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B =
      ω.floerMatrix Jm B hHm * T + T * ω.floerMatrix Jp B hHp)
    (hcT : ∀ x y, T x y ≠ 0 → ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c) (n : ℤ) :
    HomologicalComplex.homologyMap
        (floerSublevelContinuationHom hDDm hDDp hactm hactp hΦ hc hb) n =
      HomologicalComplex.homologyMap
        (floerSublevelContinuationHom hDDm hDDp hactm hactp hΦ₁ hc₁ hb) n := by
  classical
  rw [floerSublevelContinuationHom, floerSublevelContinuationHom, floerActionShortComplexMap_τ₁,
    floerActionShortComplexMap_τ₁]
  refine ((((floerContinuationParametrizedCocycle hDDm hDDp _ hΦ hΦ₁ T hT
    hadd).restrictSubcomplex _ _ _ _ _ _ fun x y hx hy ↦ ?_).homotopy _).homologyMap_eq n).symm
  rw [floerContinuationParametrizedCocycle_h, matrix_eq_zero_of_mem_setOf_lt hcT hb x y hx hy,
    map_zero]

/-- **Homotopic data induce the same map on the homology of the quotient complexes.** Under the
hypotheses of `TauCeti.SymplecticForm.homologyMap_floerSublevelContinuationHom_eq`, the maps
`FC^{≥b}(H₋) ⟶ FC^{≥b'}(H₊)` induced by the continuation maps of `Φ` and of `Φ₁` agree on
homology. -/
theorem homologyMap_floerActionShortComplexMap_τ₃_eq
    (hΦ₁ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B =
      ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B * ω.floerMatrix Jp B hHp)
    (hc₁ : ∀ x y, ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B x y ≠ 0 →
      ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c)
    (T : Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2))
    (hT : ∀ x y, T x y ≠ 0 → floerDegree hHp y + 1 = floerDegree hHm x)
    (hadd : ω.continuationMatrix J Ks Kt hHm hHp B + ω.continuationMatrix J₁ Ks₁ Kt₁ hHm hHp B =
      ω.floerMatrix Jm B hHm * T + T * ω.floerMatrix Jp B hHp)
    (hcT : ∀ x y, T x y ≠ 0 → ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c) (n : ℤ) :
    HomologicalComplex.homologyMap
        (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ hc hb).τ₃ n =
      HomologicalComplex.homologyMap
        (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ₁ hc₁ hb).τ₃ n := by
  classical
  rw [floerActionShortComplexMap_τ₃, floerActionShortComplexMap_τ₃]
  refine ((((floerContinuationParametrizedCocycle hDDm hDDp _ hΦ hΦ₁ T hT
    hadd).restrictQuotient _ _ _ _ _ _ fun x y hx hy ↦ ?_).homotopy _).homologyMap_eq n).symm
  rw [floerContinuationParametrizedCocycle_h, matrix_eq_zero_of_notMem_setOf_le hcT hb x y hx hy,
    map_zero]

/-- **Naturality of the action long exact sequence.** The connecting morphisms
`HF^{≥b}_i ⟶ HF^{<b}_j`, for `i + 1 = j`, commute with the maps induced by the continuation map on
the quotient complexes and on the sublevel complexes. -/
@[reassoc]
theorem floerActionShortComplexMap_δ (i j : ℤ) (hij : i + 1 = j) :
    (floerActionShortComplex_shortExact hDDm hactm b).δ i j hij ≫
        HomologicalComplex.homologyMap
          (floerSublevelContinuationHom hDDm hDDp hactm hactp hΦ hc hb) j =
      HomologicalComplex.homologyMap
          (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ hc hb).τ₃ i ≫
        (floerActionShortComplex_shortExact hDDp hactp b').δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (floerActionShortComplexMap hDDm hDDp hactm hactp hΦ hc hb) _ _ i j hij

end Sublevel

section Functoriality

variable (hactq : ∀ x y : ω.periodicOrbitsIn Hq B,
    ω.floerMatrix Jq B hHq x y ≠ 0 → ω.hamiltonianAction Hq x < ω.hamiltonianAction Hq y)

open scoped Classical in
/-- If the continuation matrix from `(J₋, H₋)` to itself is the identity matrix, its morphism from
the action exact sequence at level `b` to itself is the identity. -/
theorem floerActionShortComplexMap_eq_id (h1 : ω.continuationMatrix J Ks Kt hHm hHm B = 1)
    (hΦ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J Ks Kt hHm hHm B =
      ω.continuationMatrix J Ks Kt hHm hHm B * ω.floerMatrix Jm B hHm)
    (hc : ∀ x y, ω.continuationMatrix J Ks Kt hHm hHm B x y ≠ 0 →
      ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hm y + c) {b : ℝ} (hb : b + c ≤ b) :
    floerActionShortComplexMap hDDm hDDm hactm hactm hΦ hc hb = 𝟙 _ := by
  have e := floerContinuationCocycle_eq_refl (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDDm
    (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero h1 hΦ
  rw [floerActionShortComplexMap]
  refine Eq.trans ?_ (ContinuationCocycle.restrictShortComplexMap_refl
    (isDGAlgebra_trivialGrading (ZMod 2)) _ _ _ _ _ ?_)
  · -- The two cocycles agree by `e`, which `congr 1` uses to close the goal.
    congr 1
  · rw [← e]
    exact floerContinuationCocycle_ν_eq_zero_of_mem_setOf_lt hDDm hDDm _ hΦ hc hb

open scoped Classical in
/-- The continuation map `FC^{<b}(H₋) ⟶ FC^{<b}(H₋)` of the identity matrix is the identity. -/
theorem floerSublevelContinuationHom_eq_id (h1 : ω.continuationMatrix J Ks Kt hHm hHm B = 1)
    (hΦ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J Ks Kt hHm hHm B =
      ω.continuationMatrix J Ks Kt hHm hHm B * ω.floerMatrix Jm B hHm)
    (hc : ∀ x y, ω.continuationMatrix J Ks Kt hHm hHm B x y ≠ 0 →
      ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hm y + c) {b : ℝ} (hb : b + c ≤ b) :
    floerSublevelContinuationHom hDDm hDDm hactm hactm hΦ hc hb = 𝟙 _ :=
  congrArg ShortComplex.Hom.τ₁ (floerActionShortComplexMap_eq_id hDDm hactm h1 hΦ hc hb)

variable (hΦ₀ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B =
    ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B * ω.floerMatrix Jp B hHp)
  (hΦ₁ : ω.floerMatrix Jp B hHp * ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B =
    ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B * ω.floerMatrix Jq B hHq)
  (hΦ₂ : ω.floerMatrix Jm B hHm * ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B =
    ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B * ω.floerMatrix Jq B hHq)
  {c₀ c₁ c₂ : ℝ} (hc₀ : ∀ x y, ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B x y ≠ 0 →
    ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + c₀)
  (hc₁ : ∀ x y, ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B x y ≠ 0 →
    ω.hamiltonianAction Hp x ≤ ω.hamiltonianAction Hq y + c₁)
  (hc₂ : ∀ x y, ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B x y ≠ 0 →
    ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hq y + c₂)
  {b b' b'' : ℝ} (hb₀ : b + c₀ ≤ b') (hb₁ : b' + c₁ ≤ b'') (hb₂ : b + c₂ ≤ b'')

/-- **The morphisms of action exact sequences compose.** If the continuation matrix `Φ₂` from `H₋`
to `H_q` is the product of the matrices `Φ₀` from `H₋` to `H₊` and `Φ₁` from `H₊` to `H_q`, the
morphism of `Φ₂` from level `b` to level `b''` is the composite of those of `Φ₀` from level `b` to
level `b'` and of `Φ₁` from level `b'` to level `b''`. -/
@[reassoc]
theorem floerActionShortComplexMap_comp
    (hmul : ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B * ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B =
      ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B) :
    floerActionShortComplexMap hDDm hDDp hactm hactp hΦ₀ hc₀ hb₀ ≫
        floerActionShortComplexMap hDDp hDDq hactp hactq hΦ₁ hc₁ hb₁ =
      floerActionShortComplexMap hDDm hDDq hactm hactq hΦ₂ hc₂ hb₂ := by
  classical
  rw [floerActionShortComplexMap, floerActionShortComplexMap, floerActionShortComplexMap]
  refine (ContinuationCocycle.restrictShortComplexMap_comp (hν :=
    ContinuationCocycle.comp_ν_eq_zero_of_forall_eq_zero _ _ _
      (floerContinuationCocycle_ν_eq_zero_of_mem_setOf_lt hDDm hDDp _ hΦ₀ hc₀ hb₀)
      (floerContinuationCocycle_ν_eq_zero_of_mem_setOf_lt hDDp hDDq _ hΦ₁ hc₁ hb₁))
    ..).symm.trans ?_
  congr 1
  exact floerContinuationCocycle_comp hDDm hDDp hDDq _ hΦ₀ hΦ₁ hΦ₂ hmul

/-- If the continuation matrices multiply, the continuation maps between the sublevel complexes
compose: `FC^{<b}(H₋) ⟶ FC^{<b'}(H₊) ⟶ FC^{<b''}(H_q)` is the map of the product. -/
@[reassoc]
theorem floerSublevelContinuationHom_comp
    (hmul : ω.continuationMatrix J₀ Ks₀ Kt₀ hHm hHp B * ω.continuationMatrix J₁ Ks₁ Kt₁ hHp hHq B =
      ω.continuationMatrix J₂ Ks₂ Kt₂ hHm hHq B) :
    floerSublevelContinuationHom hDDm hDDp hactm hactp hΦ₀ hc₀ hb₀ ≫
        floerSublevelContinuationHom hDDp hDDq hactp hactq hΦ₁ hc₁ hb₁ =
      floerSublevelContinuationHom hDDm hDDq hactm hactq hΦ₂ hc₂ hb₂ :=
  congrArg ShortComplex.Hom.τ₁ (floerActionShortComplexMap_comp hDDm hDDp hDDq hactm hactp hactq
    hΦ₀ hΦ₁ hΦ₂ hc₀ hc₁ hc₂ hb₀ hb₁ hb₂ hmul)

end Functoriality

include hc in
/-- **The continuation map on the action filtration of Floer homology.** If the nonzero entries of
the continuation matrix satisfy `A(x) ≤ A(y) + c`, the continuation map sends the classes of level
`b` to classes of level `b + c`. -/
theorem map_floerHomologyFiltration_le (n : ℤ) (b : ℝ) :
    (floerHomologyFiltration hDDm n b).map
        (HomologicalComplex.homologyMap (floerContinuationHom hDDm hDDp hΦ) n).hom ≤
      floerHomologyFiltration hDDp n (b + c) :=
  ContinuationCocycle.map_actionHomologyFiltration_le _ _
    (floerContinuationCocycle_ν_eq_zero_of_add_lt hDDm hDDp _ hΦ hc) n b

include hc in
/-- **The continuation map and spectral invariants.** If the nonzero entries of the continuation
matrix satisfy `A(x) ≤ A(y) + c`, the continuation map raises the spectral invariants of Floer
homology classes by at most `c`. -/
theorem spectralInvariant_homologyMap_floerContinuationHom_le {n : ℤ}
    (σ : (floerComplex hDDm).homology n) :
    spectralInvariant (floerHomologyFiltration hDDp n)
        (HomologicalComplex.homologyMap (floerContinuationHom hDDm hDDp hΦ) n σ) ≤
      spectralInvariant (floerHomologyFiltration hDDm n) σ + c :=
  ContinuationCocycle.spectralInvariant_homologyMap_continuationHom_le _ _
    (floerContinuationCocycle_ν_eq_zero_of_add_lt hDDm hDDp _ hΦ hc) σ

end Action

/-! ### Constant homotopies -/

section Constant

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F} {J : ℝ → F → AlmostComplexStructure F} {H : ℝ → F → ℝ}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The continuation map of a constant homotopy is the identity.** Let `ω = Im ⟪·, ·⟫`. Let `H`
be smooth and `J` jointly `C²`, both of period one in time, with `J` compatible with `ω` and the
suspended vector field of `H` globally Lipschitz, and let the one-periodic orbits of `H` in the set
`B` be nondegenerate. Suppose that the linearized operator on `W^{1,2}` of every nonstationary
connecting trajectory in `B` is surjective. Then the continuation map from the Floer complex of
`(H, J)` to itself, for the data `(J_t, 0, H_t)` that do not depend on `s`, is the identity. -/
theorem floerContinuationHom_comp_snd_eq_id {hH₂ : ContDiff ℝ 2 (uncurry H)}
    [Fintype (ω.periodicOrbitsIn H B)] (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hDD : ω.floerMatrix J B hH₂ * ω.floerMatrix J B hH₂ = 0)
    (hΦ : ω.floerMatrix J B hH₂ *
        ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) hH₂ hH₂ B =
      ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) hH₂ hH₂ B *
        ω.floerMatrix J B hH₂) :
    floerContinuationHom hDD hDD hΦ = 𝟙 (floerComplex hDD) := by
  classical
  exact floerContinuationHom_eq_id hDD
    (continuationMatrix_comp_snd_eq_one hω hH hHper hJ hJper hJc hL hnd hreg) hΦ

end Constant

end TauCeti.SymplecticForm
