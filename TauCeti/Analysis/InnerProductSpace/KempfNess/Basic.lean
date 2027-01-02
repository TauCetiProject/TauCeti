/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Algebra.Lie.SkewAdjoint.Decomposition
public import TauCeti.Geometry.Lie.Subgroup.Units
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint.Unitary
import TauCeti.Analysis.InnerProductSpace.Symmetric.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Lie.Subgroup.Conjugation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Minimal vectors of linear groups on a real inner product space

Let `V` be a real Hilbert space and `G` a subgroup of `GL(V) = (V →L[ℝ] V)ˣ`. Its *symmetric
part* `𝔭 = Subgroup.symmetricPart G` is the set of self-adjoint operators `A` whose exponential
line `t ↦ exp (t A)` lies in `G`; it is the intersection of the exponential-line set
`Subgroup.linearLieAlgebra G` with the self-adjoint operators, which for a closed `G` is
`𝔤 ∩ Sym(V)`. A vector `v` is *minimal* (`Subgroup.minimalVectors G`) when `⟪A v, v⟫ = 0` for
every `A ∈ 𝔭`. The group has a *polar decomposition* (`Subgroup.HasPolarDecomposition G`) when
every `g ∈ G` is `k exp A` with `k ∈ G` an isometry and `A ∈ 𝔭`, that is `G = K exp 𝔭` for
`K = G ∩ O(V)`. A closed subgroup with a polar decomposition is a real reductive linear group in
the sense of Böhm–Lafuente.

The minimal vectors are the starting point of real geometric invariant theory: they are exactly
the vectors of least norm in their orbit, for a group with a polar decomposition
(`Subgroup.minimalVectors_eq_normMinimizers`). One inclusion holds for every subgroup: along
`t ↦ exp (t A) v` the squared norm has derivative `2 ⟪A v, v⟫` at `t = 0`, which vanishes at a norm
minimizer. For the other, `g = k exp A` with `k` isometric gives `‖g v‖ = ‖exp A v‖`, and
`‖exp A v‖² ≥ ‖v‖² + 2 ⟪A v, v⟫ = ‖v‖²` for a minimal `v`
(`LinearMap.IsSymmetric.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq`).

The two extreme cases are recorded: for the whole group `GL(V)` the identity lies in `𝔭`, so only
`0` is minimal (`Subgroup.minimalVectors_top`), while for a group of isometries every vector is
minimal and `𝔭 = 0` (`Subgroup.minimalVectors_eq_univ_of_forall_norm_apply_eq`,
`Subgroup.symmetricPart_eq_zero_of_forall_norm_apply_eq`).

## Main definitions

* `Subgroup.symmetricPart G`: the self-adjoint operators whose exponential line lies in `G`;
  `Subgroup.symmetricPartSubmodule G`: the same set as a linear subspace, for `V`
  finite-dimensional.
* `Subgroup.minimalVectors G`: the vectors `v` with `⟪A v, v⟫ = 0` for every `A ∈ 𝔭`.
* `Subgroup.HasPolarDecomposition G`: every element of `G` is `k exp A` with `k ∈ G` isometric and
  `A ∈ 𝔭`.

## Main results

* `Subgroup.isClosed_symmetricPart`: the symmetric part of a closed subgroup is closed;
  `Subgroup.conj_mem_symmetricPart`: the isometries in `G` act on it by conjugation.
* `Subgroup.isClosed_minimalVectors`, `Subgroup.smul_mem_minimalVectors`: the minimal vectors form
  a closed cone; `Subgroup.apply_mem_minimalVectors`: the isometries in `G` preserve it.
* `Subgroup.minimalVectors_eq_univ_iff`: every vector is minimal exactly when `𝔭 = 0`.
* `Subgroup.hasPolarDecomposition_iff_exists_mul_expUnit_eq`: the polar decomposition as an equation
  `k * exp A = g` in `GL(V)`, with `k` in the group of unitary elements of `G`;
  `Subgroup.HasPolarDecomposition.star_mem`: a group with a polar decomposition is stable under
  adjoints.
* `Subgroup.mem_minimalVectors_of_forall_norm_le`: a vector of least norm in its orbit is minimal.
* `Subgroup.norm_le_norm_apply_of_mem_minimalVectors`: for a group with a polar decomposition, a
  minimal vector has least norm in its orbit.
* `Subgroup.minimalVectors_eq_normMinimizers`: hence the minimal vectors are the norm minimizers.
* `Subgroup.HasPolarDecomposition.orbit_inter_minimalVectors`: under the same hypothesis the minimal
  vectors in the orbit of a minimal vector `w` are the images of `w` under the isometries in `G`.
* `Subgroup.norm_le_of_mem_minimalVectors_of_mem_closure_orbit`: under the same hypotheses a minimal
  vector has least norm in the closure of its orbit.
* `Subgroup.exists_mem_closure_orbit_mem_minimalVectors_forall_norm_le`: on a finite-dimensional
  space the closure of every orbit, of any subgroup, contains a minimal vector of least norm.
* `Subgroup.isClosed_orbit_iff_eq_zero_of_minimalVectors_eq`: hence, if `0` is the only minimal
  vector, only the orbit of `0` is closed.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021), §1
  (condition (1)) and Lemma 5.1.
* R. W. Richardson and P. J. Slodowy, *Minimum vectors for real reductive algebraic groups*,
  J. London Math. Soc. (2) 42 (1990), 409–429.
-/

public section

open NormedSpace Set
open scoped InnerProductSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {G : Subgroup (V →L[ℝ] V)ˣ} {A : V →L[ℝ] V} {v : V}

/-! ### The symmetric part -/

variable (G) in
/-- The symmetric part `𝔭` of a subgroup `G ⊆ GL(V)`: the self-adjoint operators `A` whose
exponential line `t ↦ exp (t A)` lies in `G`. For a closed subgroup this is the intersection
`𝔤 ∩ Sym(V)` of the Lie algebra of `G` with the symmetric operators. In finite dimension it is the
self-adjoint part of the Lie algebra (`Subgroup.coe_selfAdjointSubmodule_linearLieSubalgebra`). -/
def symmetricPart : Set (V →L[ℝ] V) :=
  {A | IsSelfAdjoint A ∧ A ∈ G.linearLieAlgebra}

@[simp]
theorem mem_symmetricPart : A ∈ G.symmetricPart ↔ IsSelfAdjoint A ∧ A ∈ G.linearLieAlgebra :=
  Iff.rfl

/-- An operator lies in the symmetric part of `G` exactly when it is symmetric and every
exponential `exp (t A)`, `t ∈ ℝ`, is an element of `G`. -/
theorem mem_symmetricPart_iff :
    A ∈ G.symmetricPart ↔
      (A : V →ₗ[ℝ] V).IsSymmetric ∧ ∀ t : ℝ, ∃ g ∈ G, (g : V →L[ℝ] V) = exp (t • A) := by
  rw [mem_symmetricPart, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    mem_linearLieAlgebra_iff_forall_exp]

attribute [local instance 100] LieRing.ofAssociativeRing in
variable (G) in
/-- On a finite-dimensional space the self-adjoint part of the Lie algebra of `G` has the symmetric
part of `G` as its carrier. -/
theorem coe_selfAdjointSubmodule_linearLieSubalgebra [FiniteDimensional ℝ V] :
    (G.linearLieSubalgebra.selfAdjointSubmodule : Set (V →L[ℝ] V)) = G.symmetricPart := by
  ext A
  rw [SetLike.mem_coe, LieSubalgebra.mem_selfAdjointSubmodule, mem_linearLieSubalgebra_iff,
    mem_symmetricPart, and_comm]

theorem zero_mem_symmetricPart : (0 : V →L[ℝ] V) ∈ G.symmetricPart :=
  ⟨.zero _, zero_mem_linearLieAlgebra⟩

/-- The symmetric part is stable under real scalars. -/
theorem smul_mem_symmetricPart (c : ℝ) (hA : A ∈ G.symmetricPart) : c • A ∈ G.symmetricPart :=
  ⟨(IsSelfAdjoint.all c).smul hA.1, smul_mem_linearLieAlgebra c hA.2⟩

/-- The exponential of an element of the symmetric part, as a unit, is an element of `G`. -/
theorem expUnit_mem_of_mem_symmetricPart (hA : A ∈ G.symmetricPart) : TauCeti.expUnit A ∈ G :=
  expUnit_mem_of_mem_linearLieAlgebra (mem_symmetricPart.1 hA).2

/-- The isometries in `G` act on the symmetric part of `G` by conjugation. -/
theorem conj_mem_symmetricPart {k : (V →L[ℝ] V)ˣ} (hk : k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ)
    (hA : A ∈ G.symmetricPart) :
    (k : V →L[ℝ] V) * A * ((k⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ∈ G.symmetricPart := by
  obtain ⟨hkG, hkU⟩ := mem_inf.1 hk
  obtain ⟨hAs, hAl⟩ := mem_symmetricPart.1 hA
  refine mem_symmetricPart.2 ⟨?_, ?_⟩
  · rw [← Units.mem_unitary_iff_star_eq_inv.1 (TauCeti.mem_unitary_units_iff.1 hkU)]
    exact hAs.conjugate _
  · simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] using
      (toConjAct_smul_mem_linearLieAlgebra_iff (le_normalizer hkG)).2 hAl

/-- The symmetric part of a closed subgroup of `GL(V)` is closed. -/
theorem isClosed_symmetricPart (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) :
    IsClosed G.symmetricPart := by
  have h : G.symmetricPart = {A | star A = A} ∩ G.linearLieAlgebra :=
    Set.ext fun _ ↦ mem_symmetricPart
  rw [h]
  exact (isClosed_eq continuous_star continuous_id).inter (isClosed_linearLieAlgebra hG)

variable (G) in
/-- The symmetric part of a subgroup of `GL(V)`, for `V` finite-dimensional, as a linear subspace of
the endomorphisms of `V`. Its maximal abelian subspaces are given by
`Submodule.IsMaximalAbelianIn`. -/
noncomputable def symmetricPartSubmodule [FiniteDimensional ℝ V] : Submodule ℝ (V →L[ℝ] V) :=
  selfAdjoint.submodule ℝ (V →L[ℝ] V) ⊓ G.linearLieSubalgebra.toSubmodule

@[simp]
theorem mem_symmetricPartSubmodule [FiniteDimensional ℝ V] :
    A ∈ G.symmetricPartSubmodule ↔ A ∈ G.symmetricPart :=
  and_congr Iff.rfl mem_linearLieSubalgebra_iff

/-- The symmetric part of the whole group `GL(V)` consists of all self-adjoint operators. -/
@[simp]
theorem symmetricPart_top :
    (⊤ : Subgroup (V →L[ℝ] V)ˣ).symmetricPart = {A | IsSelfAdjoint A} :=
  Set.ext fun _ ↦ ⟨fun hA ↦ hA.1, fun hA ↦ ⟨hA, mem_linearLieAlgebra_iff.2 fun _ ↦ mem_top _⟩⟩

/-! ### Minimal vectors -/

variable (G) in
/-- The minimal vectors of a subgroup `G ⊆ GL(V)`: the vectors `v` with `⟪A v, v⟫ = 0` for every
`A` in the symmetric part of `G`. For a group with a polar decomposition they are exactly the
vectors of least norm in their orbit (`Subgroup.minimalVectors_eq_normMinimizers`). -/
def minimalVectors : Set V :=
  {v | ∀ A ∈ G.symmetricPart, ⟪A v, v⟫_ℝ = 0}

@[simp]
theorem mem_minimalVectors : v ∈ G.minimalVectors ↔ ∀ A ∈ G.symmetricPart, ⟪A v, v⟫_ℝ = 0 :=
  Iff.rfl

theorem zero_mem_minimalVectors : (0 : V) ∈ G.minimalVectors := fun A _ ↦ by simp

/-- The minimal vectors form a cone. -/
theorem smul_mem_minimalVectors (c : ℝ) (hv : v ∈ G.minimalVectors) :
    c • v ∈ G.minimalVectors := fun A hA ↦ by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, hv A hA, mul_zero, mul_zero]

/-- The isometries in `G` preserve the minimal vectors of `G`. -/
theorem apply_mem_minimalVectors (hv : v ∈ G.minimalVectors) {k : (V →L[ℝ] V)ˣ}
    (hk : k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ) : (k : V →L[ℝ] V) v ∈ G.minimalVectors := by
  intro A hA
  have h := hv _ (conj_mem_symmetricPart (inv_mem hk) hA)
  rwa [inv_inv, mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,
    Units.star_inv_eq_of_mem_unitary (TauCeti.mem_unitary_units_iff.1 (mem_inf.1 hk).2)] at h

/-- The minimal vectors form a closed set. -/
theorem isClosed_minimalVectors : IsClosed G.minimalVectors := by
  simp_rw [minimalVectors, ofPred_forall]
  exact isClosed_biInter fun A _ ↦ isClosed_eq (by fun_prop) continuous_const

/-- Every vector is minimal exactly when the symmetric part is zero. -/
theorem minimalVectors_eq_univ_iff : G.minimalVectors = univ ↔ G.symmetricPart = {0} := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_univ_of_forall fun v A hA ↦ ?_⟩
  · refine Subset.antisymm (fun A hA ↦ ?_) (singleton_subset_iff.2 zero_mem_symmetricPart)
    have hzero := hA.1.isSymmetric.inner_map_self_eq_zero.1 fun v ↦
      eq_univ_iff_forall.1 h v A hA
    exact ContinuousLinearMap.coe_injective hzero
  · rw [h, mem_singleton_iff] at hA
    simp [hA]

/-- For the whole group `GL(V)` the only minimal vector is `0`: the identity lies in the
symmetric part, and `⟪v, v⟫ = 0` forces `v = 0`. -/
@[simp]
theorem minimalVectors_top : (⊤ : Subgroup (V →L[ℝ] V)ˣ).minimalVectors = {0} := by
  refine Subset.antisymm (fun v hv ↦ ?_) (singleton_subset_iff.2 zero_mem_minimalVectors)
  have h := hv 1 (by simp [IsSelfAdjoint.one])
  rwa [one_apply_eq_self, inner_self_eq_zero] at h

/-! ### Minimal vectors are the norm minimizers -/

/-- **A vector of least norm in its orbit is minimal.** This holds for every subgroup `G` of
`GL(V)`: the squared norm along `t ↦ exp (t A) v` is minimal at `t = 0`, where its derivative is
`2 ⟪A v, v⟫`. -/
theorem mem_minimalVectors_of_forall_norm_le (hv : ∀ g ∈ G, ‖v‖ ≤ ‖(g : V →L[ℝ] V) v‖) :
    v ∈ G.minimalVectors := by
  intro A hA
  obtain ⟨-, hA⟩ := mem_symmetricPart_iff.1 hA
  have hmin : IsLocalMin (fun t : ℝ ↦ ‖exp (t • A) v‖ ^ 2) 0 :=
    Filter.Eventually.of_forall fun t ↦ by
      obtain ⟨g, hg, hgt⟩ := hA t
      simp only [zero_smul, exp_zero, one_apply_eq_self]
      rw [← hgt]
      exact pow_le_pow_left₀ (norm_nonneg _) (hv g hg) 2
  have hderiv := (A.hasDerivAt_exp_smul_apply 0 v).norm_sq
  simp only [zero_smul, exp_zero, one_apply_eq_self] at hderiv
  have h := hmin.hasDerivAt_eq_zero hderiv
  rw [real_inner_comm]
  linarith

variable (G) in
/-- A subgroup `G ⊆ GL(V)` has a polar decomposition `G = K exp 𝔭` when every `g ∈ G` is
`k exp A` with `k ∈ G` an isometry and `A` in the symmetric part `𝔭` of `G`. Together with
closedness this is the definition of a real reductive linear group of Böhm–Lafuente. -/
def HasPolarDecomposition : Prop :=
  ∀ g ∈ G, ∃ k ∈ G, (∀ v : V, ‖(k : V →L[ℝ] V) v‖ = ‖v‖) ∧
    ∃ A ∈ G.symmetricPart, (g : V →L[ℝ] V) = k * exp A

theorem hasPolarDecomposition_iff :
    G.HasPolarDecomposition ↔
      ∀ g ∈ G, ∃ k ∈ G, (∀ v : V, ‖(k : V →L[ℝ] V) v‖ = ‖v‖) ∧
        ∃ A ∈ G.symmetricPart, (g : V →L[ℝ] V) = k * exp A :=
  Iff.rfl

/-- The polar decomposition `G = K exp 𝔭`, with `K` written as the group of unitary elements of
`G`. -/
theorem hasPolarDecomposition_iff_exists_mul_expUnit_eq : G.HasPolarDecomposition ↔
    ∀ g ∈ G, ∃ k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ, ∃ A ∈ G.symmetricPart,
      k * TauCeti.expUnit A = g := by
  simp only [hasPolarDecomposition_iff, mem_inf, and_assoc,
    ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq, Units.ext_iff, Units.val_mul,
    TauCeti.expUnit_coe, eq_comm]

/-- A subgroup of `GL(V)` with a polar decomposition is stable under adjoints. -/
theorem HasPolarDecomposition.star_mem (hG : G.HasPolarDecomposition) {g : (V →L[ℝ] V)ˣ}
    (hg : g ∈ G) : star g ∈ G := by
  -- `(k * exp A)† = exp A * k⁻¹`
  obtain ⟨k, hk, A, hA, rfl⟩ := hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG g hg
  obtain ⟨hkG, hkU⟩ := mem_inf.1 hk
  have hk' : star k = k⁻¹ := Units.ext
    (Units.mem_unitary_iff_star_eq_inv.1 (TauCeti.mem_unitary_units_iff.1 hkU))
  rw [star_mul, hk', ← TauCeti.expUnit_star, (mem_symmetricPart.1 hA).1.star_eq]
  exact mul_mem (expUnit_mem_of_mem_symmetricPart hA) (inv_mem hkG)

/-- A group of isometries has the polar decomposition with trivial symmetric factor. -/
theorem hasPolarDecomposition_of_forall_norm_apply_eq
    (h : ∀ g ∈ G, ∀ v : V, ‖(g : V →L[ℝ] V) v‖ = ‖v‖) : G.HasPolarDecomposition :=
  fun g hg ↦ ⟨g, hg, h g hg, 0, zero_mem_symmetricPart, by rw [exp_zero, mul_one]⟩

/-- **A minimal vector has least norm in its orbit.** For a subgroup of `GL(V)` with a polar
decomposition `G = K exp 𝔭`, write `g = k exp A`; then `‖g v‖ = ‖exp A v‖ ≥ ‖v‖` because
`⟪A v, v⟫ = 0`. -/
theorem norm_le_norm_apply_of_mem_minimalVectors
    (hG : G.HasPolarDecomposition) (hv : v ∈ G.minimalVectors) {g : (V →L[ℝ] V)ˣ} (hg : g ∈ G) :
    ‖v‖ ≤ ‖(g : V →L[ℝ] V) v‖ := by
  obtain ⟨k, -, hk, A, hA, hgk⟩ := hG g hg
  rw [hgk, mul_apply_eq_comp, hk]
  exact hA.1.isSymmetric.norm_le_norm_exp_apply_of_inner_nonneg (hv A hA).ge

/-- **Minimal vectors minimize the norm on their orbit** (Böhm–Lafuente, Lemma 5.1). For a
subgroup of `GL(V)` with a polar decomposition `G = K exp 𝔭`, `v` is minimal exactly when
`‖v‖ ≤ ‖g v‖` for every `g ∈ G`. In particular this holds for every real reductive linear group. -/
theorem minimalVectors_eq_normMinimizers (hG : G.HasPolarDecomposition) :
    G.minimalVectors = {v | ∀ g ∈ G, ‖v‖ ≤ ‖(g : V →L[ℝ] V) v‖} :=
  Set.ext fun _ ↦ ⟨fun hv _ hg ↦ norm_le_norm_apply_of_mem_minimalVectors hG hv hg,
    mem_minimalVectors_of_forall_norm_le⟩

/-- **The minimal vectors in an orbit form one orbit of `K`.** For a subgroup `G` of `GL(V)` with a
polar decomposition, on a real Hilbert space `V`, the minimal vectors in the orbit of a minimal
vector `w` are the images of `w` under the isometries in `G`. In particular this holds for every
real reductive linear group. -/
theorem HasPolarDecomposition.orbit_inter_minimalVectors (hG : G.HasPolarDecomposition) {w : V}
    (hw : w ∈ MulAction.orbit G v ∩ G.minimalVectors) :
    MulAction.orbit G v ∩ G.minimalVectors =
      MulAction.orbit (G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ : Subgroup (V →L[ℝ] V)ˣ) w := by
  obtain ⟨hwv, hwmin⟩ := hw
  rw [← MulAction.orbit_eq_iff.2 hwv]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨g, hg⟩, rfl⟩, hu⟩
    obtain ⟨k, hk, A, hA, rfl⟩ := hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG g hg
    simp only [smul_eq_apply] at hu ⊢
    -- Both vectors have least norm in the orbit, so `exp A` preserves the norm of `w`.
    have h := norm_le_norm_apply_of_mem_minimalVectors hG hu (inv_mem hg)
    rw [ContinuousLinearMap.units_inv_apply_apply, Units.val_mul, mul_apply_eq_comp,
      TauCeti.expUnit_coe,
      ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq.1 (mem_inf.1 hk).2] at h
    have hA0 := (mem_symmetricPart.1 hA).1.isSymmetric.apply_eq_zero_of_norm_exp_apply_le
      (mem_minimalVectors.1 hwmin A hA).ge h
    rw [Units.val_mul, mul_apply_eq_comp, TauCeti.expUnit_coe,
      ContinuousLinearMap.exp_apply_of_apply_eq_zero hA0]
    exact ⟨⟨k, hk⟩, by simp only [smul_eq_apply]⟩
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    simp only [smul_eq_apply]
    exact ⟨⟨⟨k, (mem_inf.1 hk).1⟩, by simp only [smul_eq_apply]⟩,
      apply_mem_minimalVectors hwmin hk⟩

/-- **A minimal vector has least norm in the closure of its orbit**, for a subgroup of `GL(V)` with
a polar decomposition. -/
theorem norm_le_of_mem_minimalVectors_of_mem_closure_orbit
    (hG : G.HasPolarDecomposition) (hv : v ∈ G.minimalVectors) {w : V}
    (hw : w ∈ _root_.closure (MulAction.orbit G v)) : ‖v‖ ≤ ‖w‖ := by
  refine closure_minimal (t := {w | ‖v‖ ≤ ‖w‖}) ?_ (isClosed_le continuous_const continuous_norm) hw
  rintro _ ⟨g, rfl⟩
  exact norm_le_norm_apply_of_mem_minimalVectors hG hv g.property

variable (G) in
/-- **The closure of every orbit contains a minimal vector of least norm.** This holds for every
subgroup of `GL(V)` on a finite-dimensional space. -/
theorem exists_mem_closure_orbit_mem_minimalVectors_forall_norm_le [FiniteDimensional ℝ V] (v : V) :
    ∃ w ∈ _root_.closure (MulAction.orbit G v), w ∈ G.minimalVectors ∧
      ∀ z ∈ _root_.closure (MulAction.orbit G v), ‖w‖ ≤ ‖z‖ := by
  obtain ⟨w, hw, hwmin⟩ := isClosed_closure.exists_infDist_eq_dist
    (s := _root_.closure (MulAction.orbit G v))
    ⟨v, _root_.subset_closure (MulAction.mem_orbit_self v)⟩ 0
  have hle (z) (hz : z ∈ _root_.closure (MulAction.orbit G v)) : ‖w‖ ≤ ‖z‖ := by
    simpa [hwmin] using Metric.infDist_le_dist_of_mem (x := 0) hz
  refine ⟨w, hw, mem_minimalVectors_of_forall_norm_le fun g hg ↦ hle _ ?_, hle⟩
  refine map_mem_closure (g : V →L[ℝ] V).continuous hw fun z hz ↦ ?_
  exact MulAction.mem_orbit_of_mem_orbit (⟨g, hg⟩ : G) hz

/-- If `0` is the only minimal vector of a subgroup of `GL(V)` on a finite-dimensional space, then
the orbit of `v` is closed only for `v = 0`. -/
theorem isClosed_orbit_iff_eq_zero_of_minimalVectors_eq [FiniteDimensional ℝ V]
    (h : G.minimalVectors = {0}) : IsClosed (MulAction.orbit G v) ↔ v = 0 := by
  constructor
  · intro hv
    obtain ⟨w, hw, hmin, -⟩ := G.exists_mem_closure_orbit_mem_minimalVectors_forall_norm_le v
    rw [hv.closure_eq] at hw
    rw [h, mem_singleton_iff] at hmin
    obtain ⟨g, hg⟩ := hw
    exact (smul_eq_zero_iff_eq g).1 (hg.trans hmin)
  · rintro rfl
    have h0 : MulAction.orbit G (0 : V) = {0} := by
      ext w
      simp only [MulAction.mem_orbit_iff, smul_zero, exists_const, mem_singleton_iff, eq_comm]
    rw [h0]
    exact isClosed_singleton

/-- For a group of isometries every vector is minimal. -/
theorem minimalVectors_eq_univ_of_forall_norm_apply_eq
    (h : ∀ g ∈ G, ∀ v : V, ‖(g : V →L[ℝ] V) v‖ = ‖v‖) : G.minimalVectors = univ :=
  eq_univ_of_forall fun v ↦ mem_minimalVectors_of_forall_norm_le fun g hg ↦ (h g hg v).ge

/-- The symmetric part of a group of isometries is zero: a self-adjoint `A` whose exponential
line consists of isometries vanishes. -/
theorem symmetricPart_eq_zero_of_forall_norm_apply_eq
    (h : ∀ g ∈ G, ∀ v : V, ‖(g : V →L[ℝ] V) v‖ = ‖v‖) : G.symmetricPart = {0} :=
  minimalVectors_eq_univ_iff.1 (minimalVectors_eq_univ_of_forall_norm_apply_eq h)

end Subgroup
