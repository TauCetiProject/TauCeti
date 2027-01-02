/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.Exponential.Units.Trotter
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Subgroup.Immersed.LieAlgebra
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# The Lie algebra and tangent spaces of a subgroup of the units of a normed algebra

For the Lie group `Rˣ` of units of a finite-dimensional real normed algebra, the canonical
identification `TauCeti.Lie.unitsLieAlgebraLieEquiv` of its Lie algebra with `R` turns the
abstract exponential into the Banach-algebra exponential `TauCeti.expUnit`. This file reads
`TauCeti.Lie.lieSubalgebraOfSubgroup` through that identification, so that a subgroup of `Rˣ` given
by a condition on algebra elements can have its Lie algebra computed entirely inside `R`.

The exponential-line set `Subgroup.linearLieAlgebra` is defined for any complete real normed
algebra. Its elementary closure properties need no finite-dimensionality or closedness. In finite
dimension, `Subgroup.linearLieSubalgebra` transports the intrinsic Lie subalgebra as a bundled
Lie subalgebra, and its carrier is the exponential-line set, whether or not the subgroup is closed.
This is `TauCeti.Lie.mem_lieSubalgebraOfSubgroup_iff` read in the coordinates of `R`, after
replacing `R` by an isomorphic algebra of real matrices, which lies in the universe of `ℝ`.

For an embedded Lie subgroup `K ≤ Rˣ`, the differential of the inclusion `K → R` at the identity
has range `K.linearLieSubalgebra`; left translation by `g ∈ K` carries this range onto
`g · K.linearLieSubalgebra`, and adjoint invariance `Ad(g) 𝔤 = 𝔤` identifies the left and right
translates `g · 𝔤 = 𝔤 · g`.

## Main results

* `Subgroup.mem_linearLieAlgebra_of_hasDerivAt` puts the velocity at the identity of a curve
  in a closed subgroup of units in the linear Lie algebra of that subgroup.
* `Subgroup.linearLieAlgebra`: the exponential-line set for a complete real normed algebra.
* `Subgroup.linearLieSubalgebra`: the bundled transported Lie subalgebra.
* `Subgroup.mem_linearLieSubalgebra_iff` and `Subgroup.coe_linearLieSubalgebra`: membership and
  the carrier equation, for every subgroup.
* `Subgroup.expUnit_mem_ambientConnectedComponentOfOne`: the exponentials of its elements lie in the
  identity component of the subgroup, and `Subgroup.expUnit_mem_of_mem_linearLieAlgebra`: they lie
  in the subgroup.
* `Subgroup.mem_linearLieAlgebra_comap_iff`: the exponential-line set of the preimage of a
  subgroup under a continuous homomorphism of algebras.
* `TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff`: the abstract exponential
  line of `x : R` is the Banach-algebra exponential line.
* `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff`: for every
  subgroup, membership in its Lie algebra is that exponential line staying inside the subgroup.
* `Subgroup.eventually_log_mem_linearLieAlgebra_of_isClosed` puts the local logarithm
  of an element of a closed subgroup in its linear Lie algebra near the identity.
* `Subgroup.eventually_exists_expUnit_of_isClosed` shows that each element of a closed
  subgroup near one is the exponential of an element of its linear Lie algebra.
* `Subgroup.star_mem_linearLieAlgebra`: the exponential-line set of a subgroup is invariant under
  a star that preserves the subgroup.
* `Subgroup.star_mem_linearLieSubalgebra`: the same for the bundled Lie algebra.
* `Subgroup.conj_mem_linearLieSubalgebra`,
  `Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer`,
  and `Subgroup.map_mulLeft_linearLieSubalgebra_eq_map_mulRight`: adjoint invariance and equality
  `g · 𝔤 = 𝔤 · g` for elements of the normalizer.
* `Subgroup.le_of_linearLieSubalgebra_le`: a closed connected subgroup lies in every subgroup
  whose Lie algebra contains its own.
* `TauCeti.Lie.EmbeddedLieSubgroupData.injective_mfderiv_unitsVal_subtypeVal` and
  `TauCeti.Lie.EmbeddedLieSubgroupData.isSmoothEmbedding_unitsVal_subtypeVal`: the inclusion
  `K → R` of an embedded Lie subgroup `K ≤ Rˣ` has injective differential (for any complete normed
  algebra `R`) and is a smooth embedding (in finite dimension).
* `TauCeti.Lie.EmbeddedLieSubgroupData.range_mvfderiv_unitsVal_subtypeVal` and
  `TauCeti.Lie.EmbeddedLieSubgroupData.range_mvfderiv_unitsVal_subtypeVal_eq_mulRight`: the
  tangent space in `R` at `g ∈ K` of an embedded Lie subgroup `K ≤ Rˣ` is `g · 𝔤 = 𝔤 · g`.
-/

public section

open Manifold
open scoped ContDiff Manifold

noncomputable section

attribute [local instance] TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Lie

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

local instance finiteDimensionalCompleteSpaceSubgroupUnits : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

/-- Read through `TauCeti.Lie.unitsLieAlgebraLieEquiv`, the abstract one-parameter subgroup
generated by `x : R` is the Banach-algebra exponential line `t ↦ expUnit (t • x)`. No hypothesis on
the subgroup is needed. -/
theorem forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff (K : Subgroup Rˣ) (x : R) :
    (∀ t : ℝ, lieExp ((unitsLieAlgebraLieEquiv (R := R)).symm (t • x)) ∈ K) ↔
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ K := by
  simp only [unitsLieAlgebraLieEquiv_symm_apply, lieExp_eq_expUnit,
    LinearEquiv.apply_symm_apply]

end TauCeti.Lie

namespace Subgroup

section Complete

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The elements whose entire exponential line is contained in a subgroup of algebra units. -/
def linearLieAlgebra (G : Subgroup Rˣ) : Set R :=
  {x | ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G}

variable {G : Subgroup Rˣ} {x y : R}

/-- Membership in the linear Lie algebra means containment of the whole exponential line. -/
theorem mem_linearLieAlgebra_iff :
    x ∈ G.linearLieAlgebra ↔ ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G :=
  Iff.rfl

/-- For a closed subgroup it suffices to check the exponential line at rational times. -/
theorem _root_.IsClosed.mem_linearLieAlgebra_iff_forall_rat (hc : IsClosed (G : Set Rˣ)) :
    x ∈ G.linearLieAlgebra ↔ ∀ q : ℚ, TauCeti.expUnit ((q : ℝ) • x) ∈ G := by
  rw [mem_linearLieAlgebra_iff]
  refine ⟨fun h q ↦ h _, fun h t ↦ ?_⟩
  exact Rat.denseRange_cast.induction_on (p := fun r : ℝ ↦ TauCeti.expUnit (r • x) ∈ G) t
    (hc.preimage (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const))) h

/-- In algebra coordinates, the exponential line consists of elements underlying units of the
subgroup. -/
theorem mem_linearLieAlgebra_iff_forall_exp :
    x ∈ G.linearLieAlgebra ↔
      ∀ t : ℝ, ∃ g ∈ G, (g : R) = NormedSpace.exp (t • x) := by
  rw [mem_linearLieAlgebra_iff]
  refine forall_congr' fun t => ?_
  rw [← TauCeti.expUnit_coe (t • x)]
  exact (Units.val_injective.mem_set_image
    (s := (G : Set Rˣ)) (a := TauCeti.expUnit (t • x))).symm

/-- A larger subgroup of `Rˣ` has a larger linear Lie algebra in `R`. -/
theorem linearLieAlgebra_mono {K K' : Subgroup Rˣ} (h : K ≤ K') :
    K.linearLieAlgebra ⊆ K'.linearLieAlgebra := fun _ hx t ↦ h (hx t)

/-- Zero lies in every linear Lie algebra. -/
@[simp]
theorem zero_mem_linearLieAlgebra : (0 : R) ∈ G.linearLieAlgebra := by
  intro t
  simpa only [smul_zero, TauCeti.expUnit_zero] using G.one_mem

/-- The linear Lie algebra of the whole unit group is the whole algebra. -/
@[simp]
theorem linearLieAlgebra_top : (⊤ : Subgroup Rˣ).linearLieAlgebra = Set.univ :=
  Set.eq_univ_of_forall fun _ _ ↦ mem_top _

/-- Scalar multiplication preserves the exponential-line condition for any subgroup. -/
theorem smul_mem_linearLieAlgebra (c : ℝ) (hx : x ∈ G.linearLieAlgebra) :
    c • x ∈ G.linearLieAlgebra := by
  intro t
  simpa only [smul_smul] using hx (t * c)

/-- Negation preserves the linear Lie algebra of any subgroup. -/
theorem neg_mem_linearLieAlgebra (hx : x ∈ G.linearLieAlgebra) :
    -x ∈ G.linearLieAlgebra := by
  simpa only [neg_one_smul] using smul_mem_linearLieAlgebra (-1) hx

/-- The exponential of an element of the linear Lie algebra of a subgroup lies in the identity
component of the subgroup. -/
theorem expUnit_mem_ambientConnectedComponentOfOne (hx : x ∈ G.linearLieAlgebra) :
    TauCeti.expUnit x ∈ G.ambientConnectedComponentOfOne := by
  simpa using mem_ambientConnectedComponentOfOne_of_continuous
    (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const))
    (mem_linearLieAlgebra_iff.1 hx) (x₀ := 0) (by simp) 1

/-- The exponential of an element of the linear Lie algebra of a subgroup lies in the subgroup. -/
theorem expUnit_mem_of_mem_linearLieAlgebra (hx : x ∈ G.linearLieAlgebra) :
    TauCeti.expUnit x ∈ G :=
  G.ambientConnectedComponentOfOne_le (expUnit_mem_ambientConnectedComponentOfOne hx)

/-- For a continuous homomorphism `f` of algebras, `y` lies in the exponential-line set of the
preimage of `G` exactly when `f y` lies in that of `G`. -/
theorem mem_linearLieAlgebra_comap_iff {S : Type*} [NormedRing S] [NormedAlgebra ℝ S]
    [CompleteSpace S] {f : S →ₐ[ℝ] R} (hf : Continuous f) {y : S} :
    y ∈ (G.comap (Units.map (f : S →* R))).linearLieAlgebra ↔ f y ∈ G.linearLieAlgebra := by
  have hexp (t : ℝ) :
      Units.map (f : S →* R) (TauCeti.expUnit (t • y)) = TauCeti.expUnit (t • f y) := by
    refine Units.ext ?_
    rw [Units.coe_map, TauCeti.expUnit_coe, TauCeti.expUnit_coe, ← map_smul]
    exact NormedSpace.map_exp f hf _
  simp only [mem_linearLieAlgebra_iff, mem_comap, hexp]

/-- The linear Lie algebra of a subgroup stable under a continuous star is stable under the
star. -/
theorem star_mem_linearLieAlgebra [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    (hstar : ∀ y ∈ G, star y ∈ G) (hx : x ∈ G.linearLieAlgebra) :
    star x ∈ G.linearLieAlgebra := by
  intro t
  rw [← star_trivial t, ← star_smul, TauCeti.expUnit_star]
  exact hstar _ (hx t)

/-- The linear Lie algebra of a closed subgroup is a closed subset of the ambient algebra. -/
theorem isClosed_linearLieAlgebra (hG : IsClosed (G : Set Rˣ)) :
    IsClosed G.linearLieAlgebra := by
  have hset : G.linearLieAlgebra =
      ⋂ t : ℝ, (fun x : R => TauCeti.expUnit (t • x)) ⁻¹' (G : Set Rˣ) := by
    ext x
    simp only [mem_linearLieAlgebra_iff, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
  rw [hset]
  exact isClosed_iInter fun t => hG.preimage
    (TauCeti.continuous_expUnit.comp (continuous_const_smul t))

open Set Filter Topology NormedSpace in
/-- If a curve passes through the identity and lies locally in a closed subgroup of units,
its velocity at zero belongs to the linear Lie algebra of the subgroup. -/
theorem mem_linearLieAlgebra_of_hasDerivAt {H : Subgroup Rˣ}
    (hc : IsClosed (H : Set Rˣ)) {x : R} {f : ℝ → R}
    (hf : HasDerivAt f x 0) (h0 : f 0 = 1)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ u ∈ H, (u : R) = f t) : x ∈ H.linearLieAlgebra := by
  let g (s : ℝ) := Function.invFun (Units.val : Rˣ → R) (f s)
  have hg : ∀ᶠ s in 𝓝 (0 : ℝ), g s ∈ H ∧ (g s : R) = f s := by
    filter_upwards [hm] with s hs
    obtain ⟨u, hu, heq⟩ := hs
    have he : g s = u := by
      unfold g
      rw [← heq, Function.leftInverse_invFun Units.val_injective u]
    rw [he]
    exact ⟨hu, heq⟩
  have hg0 : g 0 = 1 := Units.ext (hg.self_of_nhds.2.trans h0)
  have hd : HasDerivAt (fun s ↦ (g s : R)) x 0 :=
    hf.congr_of_eventuallyEq (hg.mono fun _ h ↦ h.2)
  rw [Subgroup.mem_linearLieAlgebra_iff]
  intro r
  apply hc.mem_of_tendsto (TauCeti.tendsto_pow_div_of_hasDerivAt hg0 hd r)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat r).eventually hg] with n hn
  exact H.pow_mem hn.1 n

end Complete

section FiniteDimensional

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

local instance finiteDimensionalCompleteSpaceLinearLieAlgebra : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

/-- The intrinsic Lie subalgebra of a subgroup of units, transported to algebra coordinates.
Its carrier is `Subgroup.linearLieAlgebra` (`Subgroup.coe_linearLieSubalgebra`). -/
def linearLieSubalgebra (G : Subgroup Rˣ) : LieSubalgebra ℝ R :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) G).map
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).toLieHom

/-- The transported Lie subalgebra is the image under the canonical units Lie equivalence. -/
theorem linearLieSubalgebra_eq_map (G : Subgroup Rˣ) :
    G.linearLieSubalgebra =
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) G).map
        (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).toLieHom := by
  rfl

variable {G : Subgroup Rˣ} {x y : R}

/-- Membership in the transported Lie subalgebra is membership of the corresponding element in
the intrinsic Lie algebra of the subgroup. -/
theorem mem_linearLieSubalgebra :
    x ∈ G.linearLieSubalgebra ↔
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm x ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) G := by
  rw [linearLieSubalgebra_eq_map, LieSubalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply]
  · exact fun hx ↦ ⟨_, hx, LieEquiv.apply_symm_apply _ x⟩

/-- `Subgroup.mem_linearLieSubalgebra_iff` in the universe of `ℝ`. -/
private theorem mem_linearLieSubalgebra_iff_of_type {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] (G : Subgroup Rˣ) {x : R} :
    x ∈ G.linearLieSubalgebra ↔ x ∈ G.linearLieAlgebra := by
  have : ProperSpace R := FiniteDimensional.proper_real R
  have : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  rw [mem_linearLieSubalgebra, mem_linearLieAlgebra_iff,
    ← TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff]
  simp only [map_smul]
  exact TauCeti.Lie.mem_lieSubalgebraOfSubgroup_iff (I := 𝓘(ℝ, R)) G

open scoped Matrix.Norms.L2Operator in
/-- For every subgroup `G` of the units, closed or not, `x` lies in the Lie algebra of `G` exactly
when `exp (t • x) ∈ G` for every real `t`. -/
theorem mem_linearLieSubalgebra_iff :
    x ∈ G.linearLieSubalgebra ↔ x ∈ G.linearLieAlgebra := by
  -- `R` is isomorphic to an algebra of real matrices, which lies in the universe of `ℝ`.
  let S := (Algebra.leftMulMatrix (Module.finBasis ℝ R)).range
  let e : S ≃ₐ[ℝ] R := (AlgEquiv.ofInjective (Algebra.leftMulMatrix (Module.finBasis ℝ R))
    (Algebra.leftMulMatrix_injective _)).symm
  let L := (G.comap (Units.map ((e : S →ₐ[ℝ] R) : S →* R))).linearLieSubalgebra
  have hL {y : R} : e.symm y ∈ L ↔ y ∈ G.linearLieAlgebra := by
    rw [mem_linearLieSubalgebra_iff_of_type, mem_linearLieAlgebra_comap_iff
      (e : S →ₐ[ℝ] R).toLinearMap.continuous_of_finiteDimensional, AlgEquiv.coe_toAlgHom,
      e.apply_symm_apply]
  constructor
  · intro hx
    let A : LieSubalgebra ℝ R :=
      { carrier := G.linearLieAlgebra
        add_mem' hx hy := hL.1 (by rw [map_add]; exact L.add_mem (hL.2 hx) (hL.2 hy))
        zero_mem' := zero_mem_linearLieAlgebra
        smul_mem' c x hx := hL.1 (by rw [map_smul]; exact L.smul_mem c (hL.2 hx))
        lie_mem' {x y} hx hy := hL.1 (by
          have h : e.symm ⁅x, y⁆ = ⁅e.symm x, e.symm y⁆ := by
            simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]
          rw [h]
          exact L.lie_mem (hL.2 hx) (hL.2 hy)) }
    have hA : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) G ≤
        A.comap (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).toLieHom := by
      refine TauCeti.Lie.lieSubalgebraOfSubgroup_le_iff.2 fun X hX ↦ ?_
      refine mem_linearLieAlgebra_iff.2
        ((TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff G _).1 fun t ↦ ?_)
      have h : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm
          (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R) X) = X := LieEquiv.symm_apply_apply _ X
      rw [map_smul]
      exact h.symm ▸ hX t
    have h := hA (mem_linearLieSubalgebra.1 hx)
    rwa [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply] at h
  · intro hx
    refine mem_linearLieSubalgebra.2 (TauCeti.Lie.mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_)
    rw [← map_smul]
    exact (TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff G x).2
      (mem_linearLieAlgebra_iff.1 hx) t

/-- The Lie algebra of `G` consists of the `x` whose exponential line lies in `G`. -/
theorem mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem :
    x ∈ G.linearLieSubalgebra ↔ ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G :=
  mem_linearLieSubalgebra_iff.trans mem_linearLieAlgebra_iff

/-- **The Lie algebra of a subgroup of `Rˣ`, in algebra coordinates.** An element of `R` lies in
the Lie algebra of a subgroup `K`, closed or not, exactly when the Banach-algebra exponential line
it generates stays inside `K`. -/
theorem _root_.TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    {K : Subgroup Rˣ} (x : R) :
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm x ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K ↔
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ K :=
  mem_linearLieSubalgebra.symm.trans mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem

variable (G) in
/-- The transported Lie subalgebra has the exponential-line set as its carrier. -/
theorem coe_linearLieSubalgebra : (G.linearLieSubalgebra : Set R) = G.linearLieAlgebra :=
  Set.ext fun _ => mem_linearLieSubalgebra_iff

/-- Addition preserves the linear Lie algebra of a subgroup. -/
theorem add_mem_linearLieAlgebra (hx : x ∈ G.linearLieAlgebra) (hy : y ∈ G.linearLieAlgebra) :
    x + y ∈ G.linearLieAlgebra := by
  rw [← mem_linearLieSubalgebra_iff] at hx hy ⊢
  exact G.linearLieSubalgebra.add_mem hx hy

/-- The associative commutator preserves the linear Lie algebra of a subgroup. -/
theorem commutator_mem_linearLieAlgebra (hx : x ∈ G.linearLieAlgebra)
    (hy : y ∈ G.linearLieAlgebra) :
    x * y - y * x ∈ G.linearLieAlgebra := by
  rw [← mem_linearLieSubalgebra_iff] at hx hy ⊢
  exact G.linearLieSubalgebra.lie_mem hx hy

/-- Conjugation by an element of the normalizer of `K` preserves `K.linearLieSubalgebra`. -/
theorem conj_mem_linearLieSubalgebra_of_mem_normalizer {K : Subgroup Rˣ} {g : Rˣ}
    (hg : g ∈ Subgroup.normalizer (K : Set Rˣ)) {x : R} (hx : x ∈ K.linearLieSubalgebra) :
    (g : R) * x * ((g⁻¹ : Rˣ) : R) ∈ K.linearLieSubalgebra := by
  rw [mem_linearLieSubalgebra] at hx ⊢
  convert TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) hg hx using 1
  rw [LieEquiv.symm_apply_eq, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply,
    TauCeti.Lie.unitsLieAlgebraEquiv_Ad, ← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply,
    LieEquiv.apply_symm_apply]

/-- The Lie algebra of a subgroup `G` of `Rˣ` is invariant under conjugation by `G`: this is
`TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup`, read through `TauCeti.Lie.unitsLieAlgebraLieEquiv`,
under which the adjoint action is conjugation in `R` (`TauCeti.Lie.unitsLieAlgebraEquiv_Ad`). -/
theorem conj_mem_linearLieSubalgebra {y : Rˣ} (hy : y ∈ G) (hx : x ∈ G.linearLieSubalgebra) :
    (y : R) * x * ↑y⁻¹ ∈ G.linearLieSubalgebra :=
  conj_mem_linearLieSubalgebra_of_mem_normalizer (Subgroup.le_normalizer hy) hx

/-- The Lie algebra of a subgroup stable under a continuous star is stable under the star. -/
theorem star_mem_linearLieSubalgebra [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    (hstar : ∀ y ∈ G, star y ∈ G) (hx : x ∈ G.linearLieSubalgebra) :
    star x ∈ G.linearLieSubalgebra :=
  mem_linearLieSubalgebra_iff.2 <|
    star_mem_linearLieAlgebra hstar (mem_linearLieSubalgebra_iff.1 hx)

/-- A larger subgroup of `Rˣ` has a larger linear Lie subalgebra in `R`. -/
theorem linearLieSubalgebra_mono {K K' : Subgroup Rˣ} (h : K ≤ K') :
    K.linearLieSubalgebra ≤ K'.linearLieSubalgebra := fun _ hx ↦
  mem_linearLieSubalgebra.2
    (TauCeti.Lie.lieSubalgebraOfSubgroup_mono h (mem_linearLieSubalgebra.1 hx))

/-- The linear Lie subalgebra of an intersection of subgroups of `Rˣ`, closed or not, is the
intersection of the linear Lie subalgebras. -/
theorem linearLieSubalgebra_inf {K K' : Subgroup Rˣ} :
    (K ⊓ K').linearLieSubalgebra = K.linearLieSubalgebra ⊓ K'.linearLieSubalgebra := by
  ext x
  simp only [LieSubalgebra.mem_inf, mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem, mem_inf,
    forall_and]

/-- For `g` in the normalizer of `K`, the left and right translates of `K.linearLieSubalgebra`
by `g` coincide: `g · 𝔤 = 𝔤 · g`. -/
theorem map_mulLeft_linearLieSubalgebra_eq_map_mulRight {K : Subgroup Rˣ} {g : Rˣ}
    (hg : g ∈ Subgroup.normalizer (K : Set Rˣ)) :
    K.linearLieSubalgebra.toSubmodule.map (LinearMap.mulLeft ℝ (g : R)) =
      K.linearLieSubalgebra.toSubmodule.map (LinearMap.mulRight ℝ (g : R)) := by
  ext v
  simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(g : R) * x * ((g⁻¹ : Rˣ) : R),
      conj_mem_linearLieSubalgebra_of_mem_normalizer hg hx, ?_⟩
    simp [mul_assoc]
  · rintro ⟨x, hx, rfl⟩
    have hg' : g⁻¹ ∈ Subgroup.normalizer (K : Set Rˣ) := inv_mem hg
    refine ⟨((g⁻¹ : Rˣ) : R) * x * (g : R), ?_, ?_⟩
    · simpa only [inv_inv] using conj_mem_linearLieSubalgebra_of_mem_normalizer hg' hx
    · simp [mul_assoc]

end FiniteDimensional

end Subgroup

namespace TauCeti.Lie

section CompleteEmbeddedTangent

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {K : Subgroup Rˣ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- At every `k ∈ K`, the differential of the inclusion `K → R` of an embedded Lie subgroup
`K ≤ Rˣ` into a complete real normed algebra `R` is injective. -/
theorem EmbeddedLieSubgroupData.injective_mfderiv_unitsVal_subtypeVal
    (d : EmbeddedLieSubgroupData 𝓘(ℝ, R) K E') (k : K) :
    let _ : ChartedSpace E' K := d.chartedSpace
    Function.Injective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, R) (fun x : K ↦ ((x : Rˣ) : R)) k) := by
  dsimp only
  let _ : ChartedSpace E' K := d.chartedSpace
  have hcomp : (fun x : K ↦ ((x : Rˣ) : R)) = Units.val ∘ fun x : K ↦ (x : Rˣ) := rfl
  rw [hcomp, mfderiv_comp k (Units.hasMFDerivAt_val (𝕜 := ℝ) _).mdifferentiableAt
    (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)),
    (Units.hasMFDerivAt_val (𝕜 := ℝ) _).mfderiv]
  exact d.injective_mfderiv_subtypeVal k

end CompleteEmbeddedTangent

section EmbeddedTangent

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {K : Subgroup Rˣ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

local instance finiteDimensionalCompleteSpaceEmbeddedTangent : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

/-- The inclusion of an embedded Lie subgroup `K ≤ Rˣ` into the ambient normed algebra `R` is
smooth. -/
theorem EmbeddedLieSubgroupData.contMDiff_unitsVal_subtypeVal
    (d : EmbeddedLieSubgroupData 𝓘(ℝ, R) K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, R) ∞ (fun k : K ↦ ((k : Rˣ) : R)) := by
  let _ : ChartedSpace E' K := d.chartedSpace
  exact (Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).comp d.contMDiff_subtypeVal

/-- The inclusion `K → R` of an embedded Lie subgroup `K ≤ Rˣ` into a finite-dimensional real
normed algebra is a smooth embedding. -/
theorem EmbeddedLieSubgroupData.isSmoothEmbedding_unitsVal_subtypeVal
    (d : EmbeddedLieSubgroupData 𝓘(ℝ, R) K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E') 𝓘(ℝ, R) ∞ (fun k : K ↦ ((k : Rˣ) : R)) := by
  let _ : ChartedSpace E' K := d.chartedSpace
  exact ⟨Units.isImmersion_val_comp d.isSmoothEmbedding_subtypeVal.isImmersion,
    Units.isOpenEmbedding_val.isEmbedding.comp d.isSmoothEmbedding_subtypeVal.isEmbedding⟩

variable [FiniteDimensional ℝ E']

/-- At the identity, the range of the differential of the inclusion `K → R` of an embedded Lie
subgroup `K ≤ Rˣ` is `K.linearLieSubalgebra`. -/
theorem EmbeddedLieSubgroupData.range_mvfderiv_unitsVal_subtypeVal_one
    (d : EmbeddedLieSubgroupData 𝓘(ℝ, R) K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    (mvfderiv 𝓘(ℝ, E') (fun k : K ↦ ((k : Rˣ) : R)) (1 : K)).range =
      K.linearLieSubalgebra.toSubmodule := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  let eK := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, E')) (G := K)
  have hval_D (D : LeftInvariantDerivation 𝓘(ℝ, E') K) :
      mvfderiv 𝓘(ℝ, E') (fun k : K ↦ ((k : Rˣ) : R)) (1 : K) (eK D) =
        unitsLieAlgebraLieEquiv (R := R) (d.lieMapSubtypeVal D) := by
    have hfun : (fun k : K ↦ ((k : Rˣ) : R)) = (Units.val : Rˣ → R) ∘ ⇑d.subtypeVal :=
      funext fun k ↦ (congrArg Units.val (d.subtypeVal_apply k)).symm
    have hsub := ((d.contMDiff_subtypeVal.congr fun k ↦ d.subtypeVal_apply k).mdifferentiable
      (by simp)).mdifferentiableAt (x := (1 : K))
    have hval := ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiable
      (by simp)).mdifferentiableAt (x := (1 : Rˣ))
    have h1 := mvfderiv_comp_apply_of_eq (I' := 𝓘(ℝ, E')) (I := 𝓘(ℝ, R)) (x := (1 : K))
      hval hsub (map_one d.subtypeVal) (eK D)
    rw [← hfun, Units.mvfderiv_val] at h1
    have hlie := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap d.subtypeVal D
    dsimp only at hlie
    refine h1.trans ?_
    -- Unfold `mvfderiv` on `d.subtypeVal` to `mfderiv` so `hlie` applies.
    change mfderiv 𝓘(ℝ, E') 𝓘(ℝ, R) (⇑d.subtypeVal) (1 : K) (eK D) = _
    rw [← hlie]
    simp only [unitsLieAlgebraLieEquiv_apply, unitsLieAlgebraEquiv_apply,
      leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply,
      leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
      EmbeddedLieSubgroupData.lieMapSubtypeVal_apply]
    -- Both sides are `leftInvariantDerivationEquivGroupLieAlgebra _ _ (lieMap d.subtypeVal D)`.
    rfl
  have hcomp :
      (mvfderiv 𝓘(ℝ, E') (fun k : K ↦ ((k : Rˣ) : R)) (1 : K)).toLinearMap.comp
          eK.toLinearEquiv.toLinearMap =
        (unitsLieAlgebraLieEquiv (R := R)).toLieHom.toLinearMap.comp
          d.lieMapSubtypeVal.toLinearMap := LinearMap.ext hval_D
  dsimp only
  rw [← LinearMap.range_comp_of_range_eq_top
      (mvfderiv 𝓘(ℝ, E') (fun k : K ↦ ((k : Rˣ) : R)) (1 : K)).toLinearMap
      (LinearEquiv.range eK.toLinearEquiv),
    hcomp, LinearMap.range_comp, ← LieHom.range_toSubmodule, d.range_lieMapSubtypeVal_eq,
    Subgroup.linearLieSubalgebra_eq_map]
  -- `((S.map f) : LieSubalgebra _ _).toSubmodule` is definitionally
  -- `S.toSubmodule.map f.toLinearMap`.
  rfl

/-- At any `g ∈ K`, the tangent space in `R` of an embedded Lie subgroup `K ≤ Rˣ` is the left
translate `g · 𝔤` of its Lie subalgebra. -/
theorem EmbeddedLieSubgroupData.range_mvfderiv_unitsVal_subtypeVal
    (d : EmbeddedLieSubgroupData 𝓘(ℝ, R) K E') (g : K) :
    let _ : ChartedSpace E' K := d.chartedSpace
    (mvfderiv 𝓘(ℝ, E') (fun k : K ↦ ((k : Rˣ) : R)) g).range =
      K.linearLieSubalgebra.toSubmodule.map (LinearMap.mulLeft ℝ ((g : Rˣ) : R)) := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  let L_R : R →L[ℝ] R := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ ((g : Rˣ) : R))
  have hfun : (fun k : K ↦ ((k : Rˣ) : R)) ∘ Diffeomorph.smul 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ g =
      L_R ∘ (fun k : K ↦ ((k : Rˣ) : R)) :=
    funext fun k ↦ by simp [L_R]
  have hι :=
    (d.contMDiff_unitsVal_subtypeVal.mdifferentiable (by simp)).mdifferentiableAt (x := (1 : K))
  have h1 : (mvfderiv 𝓘(ℝ, E') (fun k : K ↦ ((k : Rˣ) : R)) g).range =
      (mvfderiv 𝓘(ℝ, E') ((fun k : K ↦ ((k : Rˣ) : R)) ∘
        Diffeomorph.smul 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ g) 1).range := by
    have h := ((Diffeomorph.smul 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ g).isLocalDiffeomorph 1).range_mvfderiv_comp
      (by simp) (g := fun k : K ↦ ((k : Rˣ) : R))
    simp only [Diffeomorph.smul_apply, smul_eq_mul] at h
    rw [mul_one] at h; exact h.symm
  have hcomp : mvfderiv 𝓘(ℝ, E') (L_R ∘ fun k : K ↦ ((k : Rˣ) : R)) 1 =
      L_R.comp (mvfderiv 𝓘(ℝ, E') (fun k : K ↦ ((k : Rˣ) : R)) 1) :=
    ContinuousLinearMap.ext fun w ↦ L_R.mvfderiv_comp_apply hι w
  dsimp only
  rw [h1, hfun, hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    d.range_mvfderiv_unitsVal_subtypeVal_one]
  -- `L_R.toLinearMap` is definitionally `LinearMap.mulLeft ℝ ((g : Rˣ) : R)`.
  rfl

/-- At any `g ∈ K`, the tangent space in `R` of an embedded Lie subgroup `K ≤ Rˣ` is also the
right translate `𝔤 · g` of its Lie subalgebra. -/
theorem EmbeddedLieSubgroupData.range_mvfderiv_unitsVal_subtypeVal_eq_mulRight
    (d : EmbeddedLieSubgroupData 𝓘(ℝ, R) K E') (g : K) :
    let _ : ChartedSpace E' K := d.chartedSpace
    (mvfderiv 𝓘(ℝ, E') (fun k : K ↦ ((k : Rˣ) : R)) g).range =
      K.linearLieSubalgebra.toSubmodule.map (LinearMap.mulRight ℝ ((g : Rˣ) : R)) := by
  dsimp only; rw [d.range_mvfderiv_unitsVal_subtypeVal g]
  exact Subgroup.map_mulLeft_linearLieSubalgebra_eq_map_mulRight (Subgroup.le_normalizer g.property)

end EmbeddedTangent

end TauCeti.Lie

open Set Filter Topology NormedSpace TauCeti.Lie

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

private theorem eventually_log_mem_linearLieAlgebra_of_data
    {K : Subgroup Rˣ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : EmbeddedLieSubgroupData 𝓘(ℝ, R) K E) :
    ∀ᶠ u : K in 𝓝 1, log u.val.val ∈ K.linearLieAlgebra := by
  let _ : ChartedSpace E K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E) ∞ K := d.lieGroup
  let L := unitsLieAlgebraEquiv.toLinearMap ∘ₗ d.lieMapSubtypeVal.toLinearMap
  have ht : Tendsto (fun u : K ↦ L (lieLog (I := 𝓘(ℝ, E)) u)) (𝓝 1) (𝓝 0) := by
    simpa only [Function.comp_def, lieLog_one, map_zero] using
      L.continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (contMDiffAt_lieLog_one (I := 𝓘(ℝ, E)) (G := K)).continuousAt.tendsto
  filter_upwards [eventually_lieExp_lieLog (I := 𝓘(ℝ, E)) (G := K),
    ht.eventually (eventually_log_exp R)] with u hu hlog
  let X := lieLog (I := 𝓘(ℝ, E)) u
  have he : u.val.val = exp (L X) := by
    have h := d.coe_lieExp_smul X 1
    unfold X at h
    rw [one_smul, one_smul, d.subtypeVal_apply, hu] at h
    simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LieHom.coe_toLinearMap] using h
  rw [he]
  have hX : log (exp (L X)) = L X := by simpa only [X] using hlog
  rw [hX]
  rw [Subgroup.mem_linearLieAlgebra_iff_forall_exp]
  intro t
  refine ⟨_, (lieExp (t • X) : K).property, ?_⟩
  have ht' := d.coe_lieExp_smul X t
  rw [d.subtypeVal_apply] at ht'
  exact ht'

/-- The local logarithm takes values in the linear Lie algebra of any
closed subgroup near the identity. -/
theorem eventually_log_mem_linearLieAlgebra_of_isClosed {K : Subgroup Rˣ}
    (hK : IsClosed (K : Set Rˣ)) :
    ∀ᶠ u : K in 𝓝 1, log u.val.val ∈ K.linearLieAlgebra := by
  obtain ⟨d⟩ :=
    nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := 𝓘(ℝ, R)) hK
  exact eventually_log_mem_linearLieAlgebra_of_data d

/-- Every element of a closed subgroup near the identity is the
exponential of a member of its linear Lie algebra. -/
theorem eventually_exists_expUnit_of_isClosed (K : Subgroup Rˣ)
    (hK : IsClosed (K : Set Rˣ)) :
    ∀ᶠ u : K in 𝓝 1, ∃ X ∈ K.linearLieAlgebra, TauCeti.expUnit X = u.val := by
  have ht : Tendsto (fun u : K ↦ u.val.val) (𝓝 1) (𝓝 1) :=
    (Units.continuous_val.comp continuous_subtypeVal).continuousAt
  filter_upwards [eventually_log_mem_linearLieAlgebra_of_isClosed hK,
    ht.eventually (eventually_exp_log R)] with u hu he
  refine ⟨log u.val.val, hu, Units.ext ?_⟩
  rw [TauCeti.expUnit_coe]
  exact he

/-- A closed connected subgroup `G` of `Rˣ` lies in every subgroup `L`, closed or not, whose Lie
algebra contains its own: near `1` the elements of `G` are exponentials of elements of the Lie
algebra of `L`, so `G ⊓ L` is a neighbourhood of `1` in the connected group `G`. -/
theorem le_of_linearLieSubalgebra_le {G L : Subgroup Rˣ} (hG : IsClosed (G : Set Rˣ))
    (hconn : IsPreconnected (G : Set Rˣ)) (h : G.linearLieSubalgebra ≤ L.linearLieSubalgebra) :
    G ≤ L := by
  have : PreconnectedSpace G := Subtype.preconnectedSpace hconn
  have hS : (L.subgroupOf G).toSubmonoid = ⊤ := by
    refine Submonoid.eq_top_of_mem_nhds_one ?_
    filter_upwards [G.eventually_exists_expUnit_of_isClosed hG] with u ⟨X, hX, hu⟩
    have hXL := mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.1
      (h (mem_linearLieSubalgebra_iff.2 hX)) 1
    rw [one_smul, hu] at hXL
    exact mem_subgroupOf.2 hXL
  intro g hg
  have hg' : (⟨g, hg⟩ : G) ∈ (L.subgroupOf G).toSubmonoid := hS ▸ Submonoid.mem_top _
  exact mem_subgroupOf.1 hg'

end Subgroup
