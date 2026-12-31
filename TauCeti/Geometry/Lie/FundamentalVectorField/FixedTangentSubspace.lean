/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace
public import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
public import TauCeti.RepresentationTheory.Subrepresentation

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Invariants.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Fundamental vector fields in fixed tangent subspaces

Consider a `C¹` action of a `C¹` Lie group `G` on `M`, with `x` fixed by a subgroup `S` of `G`.
The differentials at `x` of the elements `k` of `S` carry the fundamental vector field `ξ_M(x)` to
`(Ad_k ξ)_M(x)` (`TauCeti.mfderiv_smul_fundamentalVectorField`). So when `ξ` is fixed by the
adjoint action of `S` (for instance when `G` is commutative, where the adjoint action is trivial),
`ξ_M(x)` is fixed by all these differentials: it lies in the fixed tangent subspace of `S` at `x`.
When `G` admits the exponential, the same holds if every `exp (t ξ)` normalizes `S`, since each
`k ∈ S` then fixes every point `exp (t ξ) • x` of the orbit curve of `ξ` through `x`.

For a smooth action of a finite-dimensional smooth Lie group on a smooth Banach manifold,
there is a converse for a *compact* subgroup `K` fixing `x`. The adjoint representation of `K` is
semisimple, and `ξ ↦ ξ_M(x)` intertwines it with the action of `K` on `T_x M` by differentials.
Hence every fixed vector of its image is the image of a fixed vector.
For every subspace `𝔞` of the Lie algebra invariant under the adjoint action of `K`,

`𝔞 · x ∩ (T_x M)^K = (𝔞 ∩ 𝔤^K) · x`,

and these are also the orbit directions `ξ_M(x)`, `ξ ∈ 𝔞`, of the one-parameter subgroups
normalizing `K`. For an orbit-type piece of a moment level, with `𝔞` the coadjoint stabilizer
algebra, this identifies the null directions of the symplectic form with the orbit directions of
the group that preserves the piece.

## Main results

* `TauCeti.fundamentalVectorField_mem_fixedTangentSubspace`: if `ξ` is fixed by the adjoint
  action of a subgroup `S`, the fundamental vector field `ξ_M` at a point fixed by `S` is fixed by
  the differentials of `S`.
* `TauCeti.fundamentalVectorField_mem_fixedTangentSubspace_of_mulInvariantExp_mem_normalizer`:
  the same when every `exp (t ξ)` normalizes `S`.
* `TauCeti.fundamentalIntertwiningMap`: at a point `x` fixed by a subgroup `K`, the evaluation
  `ξ ↦ ξ_M(x)` as an intertwining map from the adjoint action of `K` to its action on `T_x M`.
* `TauCeti.eval_fundamental_adjointRepresentation`: its elementwise form for the stabilizer of `x`,
  `(Ad_k ξ)_M(x) = dk_x (ξ_M(x))`.
* `TauCeti.map_eval_inf_fixedTangentSubspace_eq`: for a compact subgroup `K` fixing `x` and an
  `Ad(K)`-invariant subspace `𝔞`, `𝔞 · x ∩ (T_x M)^K = (𝔞 ∩ 𝔤^K) · x`.
* `TauCeti.orbitTangent_inf_fixedTangentSubspace_eq`: the case `𝔞 = 𝔤`,
  `𝔤 · x ∩ (T_x M)^K = 𝔤^K · x`.
* `TauCeti.mem_map_eval_inf_fixedTangentSubspace_iff`: the vectors of `𝔞 · x` fixed by `K` are the
  `ξ_M(x)` with `ξ ∈ 𝔞` whose one-parameter subgroup normalizes `K`.
* `TauCeti.mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff`: for `K` inside the coadjoint
  stabilizer `G_ν`, the vectors of `𝔤_ν · x` fixed by `K` are the orbit directions of the
  one-parameter subgroups of `N_G(K) ∩ G_ν`.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [LieGroup I 1 G] [ContMDiffSMul I I' 1 G M] in
/-- **Fundamental vector fields at fixed points.** For a `C¹` action of a `C¹` Lie group
`G`, a point `x` fixed by a subgroup `S` and an element `ξ` of the Lie algebra fixed by the adjoint
action of `S`, the fundamental vector field `ξ_M` takes at `x` a value fixed by the differentials
at `x` of the elements of `S`. -/
theorem fundamentalVectorField_mem_fixedTangentSubspace (S : Subgroup G) {x : M}
    (hx : x ∈ MulAction.fixedPoints S M) {ξ : GroupLieAlgebra I G}
    (hξ : ∀ k ∈ S, Lie.adjointContinuousLinearMap (I := I) k ξ = ξ) :
    fundamentalVectorField I' ξ x ∈ fixedTangentSubspace I' S x := by
  refine (mem_fixedTangentSubspace_iff_of_mem_fixedPoints hx).2 fun k ↦ ?_
  have hkx : (k : G) • x = x := hx k
  have := mfderiv_smul_fundamentalVectorField (I := I) (I' := I') (k : G) ξ x
  rwa [hξ k k.property, hkx] at this

/-! ### Fixed orbit directions of a compact subgroup -/

section OrbitTangent

attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Fundamental vector fields of one-parameter subgroups normalizing a subgroup.** Let `x` be a
point fixed by a subgroup `K` of `G`, with orbit map differentiable at the identity and each element
of `K` acting differentiably at `x`. If every `exp (t ξ)` normalizes `K`, then `ξ_M(x)` is fixed by
the differentials at `x` of the elements of `K`: each `k ∈ K` fixes every point `exp (t ξ) • x` of
the orbit curve of `ξ` through `x`, since `exp (-t ξ) k exp (t ξ) ∈ K`. For a boundaryless
Banach Lie group, group operations of class `minSmoothness ℝ 3` suffice. -/
theorem fundamentalVectorField_mem_fixedTangentSubspace_of_mulInvariantExp_mem_normalizer
    [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
    (K : Subgroup G) {x : M}
    (hx : x ∈ MulAction.fixedPoints K M) (horbit : MDifferentiableAt I I' (fun k : G ↦ k • x) 1)
    (hK : ∀ k : K, MDifferentiableAt I' I' (fun y : M ↦ k • y) x) {ξ : GroupLieAlgebra I G}
    (hξ : ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ Subgroup.normalizer (K : Set G)) :
    fundamentalVectorField I' ξ x ∈ fixedTangentSubspace I' K x := by
  refine (mem_fixedTangentSubspace_iff_of_mem_fixedPoints hx).2 fun k ↦ ?_
  -- The orbit curve `γ t = exp (t ξ) • x` is fixed pointwise by `k`.
  have hfix (t : ℝ) : k • mulInvariantExp (I := I) (t • ξ) • x =
      mulInvariantExp (I := I) (t • ξ) • x := by
    set n := mulInvariantExp (I := I) (t • ξ)
    have hconj : n⁻¹ * k * n ∈ K := by
      rw [← Subgroup.mem_normalizer_iff''.1 (hξ t)]
      exact k.property
    have h := hx ⟨_, hconj⟩
    rw [Subgroup.mk_smul, mul_smul, mul_smul] at h
    rw [Subgroup.smul_def, ← smul_left_cancel_iff n⁻¹, h, inv_smul_smul]
  -- Differentiate the identity along the exponential orbit at time zero.
  have hγ := horbit.hasMFDerivAt_mulInvariantExp_smul_smul_zero ξ
  rw [← funext hfix] at hγ
  -- The tangent spaces at `x` and `k • x` are both the model space `E'` by definition.
  exact (hK k).mfderiv_fundamentalVectorField_eq_of_hasMFDerivAt horbit hγ

variable [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M] [FiniteDimensional ℝ E] [CompleteSpace E']
  [IsManifold I' ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **The orbit map intertwines the adjoint and tangent representations.** For `k` in the
stabilizer of `x`, the evaluation `ξ ↦ ξ_M(x)` sends `Ad_k ξ` to `dk_x (ξ_M(x))`. This is the
elementwise form of `TauCeti.fundamentalIntertwiningMap` for the stabilizer itself. -/
theorem eval_fundamental_adjointRepresentation [CompleteSpace E] {x : M}
    (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    (k : MulAction.stabilizer G x) (ξ : GroupLieAlgebra I G) :
    (InfinitesimalAction.fundamental I G I' M).eval x
        ((Lie.adjointRepresentation ℝ I G).comp (MulAction.stabilizer G x).subtype k ξ) =
      ((tangentRepresentation hd).toRepresentation : Representation ℝ _ _) k
        ((InfinitesimalAction.fundamental I G I' M).eval x ξ) := by
  simp only [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
    MonoidHom.comp_apply, Subgroup.coe_subtype, Lie.adjointRepresentation_apply]
  exact (tangentRepresentation_fundamentalVectorField hd k ξ).symm

omit [FiniteDimensional ℝ E] in
variable (I) in
/-- **Evaluation of fundamental vector fields as an intertwining map.** At a point `x` fixed by a
subgroup `K` of `G`, the evaluation `ξ ↦ ξ_M(x)` intertwines the adjoint action of `K` on the Lie
algebra with the action of `K` on `T_x M` by the differentials at `x`
(`TauCeti.tangentRepresentation_fundamentalVectorField`). -/
noncomputable def fundamentalIntertwiningMap [CompleteSpace E] {K : Subgroup G} {x : M}
    (hKx : K ≤ MulAction.stabilizer G x)
    (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x) :
    Representation.IntertwiningMap ((Lie.adjointRepresentation ℝ I G).comp K.subtype)
      ((tangentRepresentation hd).toRepresentation.comp (Subgroup.inclusion hKx)) :=
  { toLinearMap := (InfinitesimalAction.fundamental I G I' M).eval x
    isIntertwining' k := LinearMap.ext fun ξ ↦ by
      have hk : Subgroup.inclusion hKx k = ⟨k, hKx k.property⟩ :=
        Subtype.ext (Subgroup.coe_inclusion hKx k)
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, hk, Subgroup.coe_subtype,
        Lie.adjointRepresentation_apply, InfinitesimalAction.eval_apply,
        InfinitesimalAction.fundamental_apply]
      exact (tangentRepresentation_fundamentalVectorField hd ⟨k, hKx k.property⟩ ξ).symm }

omit [FiniteDimensional ℝ E] in
/-- The intertwining map `TauCeti.fundamentalIntertwiningMap` sends `ξ` to `ξ_M(x)`. -/
@[simp]
theorem fundamentalIntertwiningMap_apply [CompleteSpace E] {K : Subgroup G} {x : M}
    (hKx : K ≤ MulAction.stabilizer G x)
    (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    (ξ : GroupLieAlgebra I G) :
    fundamentalIntertwiningMap I hKx hd ξ = fundamentalVectorField I' ξ x := by
  simp [fundamentalIntertwiningMap]

/-- **Fixed orbit directions of a compact subgroup.** Let `x` be a point fixed by a compact subgroup
`K` of `G`, and let `𝔞` be a subspace of the Lie algebra invariant under the adjoint action of `K`.
The orbit directions `𝔞 · x` fixed by the differentials of `K` at `x` are exactly the orbit
directions of the `Ad(K)`-fixed part of `𝔞`:

`𝔞 · x ∩ (T_x M)^K = (𝔞 ∩ 𝔤^K) · x`.

The adjoint representation of the compact group `K` on `𝔞` is semisimple, and `ξ ↦ ξ_M(x)`
intertwines it with the action of `K` on `T_x M` by differentials. -/
theorem map_eval_inf_fixedTangentSubspace_eq {K : Subgroup G} (hK : IsCompact (K : Set G))
    {x : M} (hx : x ∈ MulAction.fixedPoints K M)
    (𝔞 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp K.subtype)) :
    𝔞.toSubmodule.map ((InfinitesimalAction.fundamental I G I' M).eval x) ⊓
        fixedTangentSubspace I' K x =
      (𝔞.toSubmodule ⊓ Representation.invariants
          ((Lie.adjointRepresentation ℝ I G).comp K.subtype)).map
        ((InfinitesimalAction.fundamental I G I' M).eval x) := by
  have hKx : K ≤ MulAction.stabilizer G x := fun k hk ↦ hx ⟨k, hk⟩
  have hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt (by simp)
  have heval (ξ : GroupLieAlgebra I G) :
      (InfinitesimalAction.fundamental I G I' M).eval x ξ = fundamentalVectorField I' ξ x :=
    fundamentalIntertwiningMap_apply hKx hd ξ
  have := Lie.isSemisimpleRepresentation_adjointRepresentation_comp_subtype (I := I) hK
  have : 𝔞.toRepresentation.IsSemisimpleRepresentation :=
    𝔞.subtype.isSemisimpleRepresentation_of_injective 𝔞.subtype_injective
  -- On `𝔞`, `ξ ↦ ξ_M(x)` intertwines `Ad(K)` with the action of `K` on `T_x M` by differentials.
  let f := (fundamentalIntertwiningMap I hKx hd).comp 𝔞.subtype
  have hτ (k : K) (v : TangentSpace I' x) :
      (tangentRepresentation hd).toRepresentation.comp (Subgroup.inclusion hKx) k v =
        mfderiv I' I' (fun y : M ↦ (k : G) • y) x v := by
    rw [MonoidHom.comp_apply, ContRepresentation.toRepresentation_apply,
      tangentRepresentation_apply, Subgroup.coe_inclusion]
    -- Definitional: the representation types the differential as an endomorphism of `T_x M`,
    -- while `mfderiv` lands in `T_{k • x} M`; both tangent spaces are the model space `E'`.
    rfl
  have hf (η : 𝔞.toSubmodule) :
      f.toLinearMap η = fundamentalVectorField I' (η : GroupLieAlgebra I G) x := by
    rw [Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.comp_apply,
      Subrepresentation.coe_subtype, fundamentalIntertwiningMap_apply]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨ξ, hξ, rfl⟩, hv⟩
    rw [SetLike.mem_coe, heval] at hv
    have hmem : f.toLinearMap ⟨ξ, hξ⟩ ∈
        LinearMap.range f.toLinearMap ⊓ Representation.invariants
          ((tangentRepresentation hd).toRepresentation.comp (Subgroup.inclusion hKx)) :=
      ⟨LinearMap.mem_range_self _ _, fun k ↦ by
        rw [hτ, hf]
        exact (mem_fixedTangentSubspace_iff_of_mem_fixedPoints hx).1 hv k⟩
    rw [← f.map_invariants_eq_range_inf_invariants] at hmem
    obtain ⟨η, hη, hfη⟩ := hmem
    rw [hf, hf] at hfη
    exact ⟨η, ⟨η.property, fun k ↦ congrArg Subtype.val (hη k)⟩, by rw [heval, heval, hfη]⟩
  · rintro _ ⟨ξ, ⟨hξ, hξK⟩, rfl⟩
    refine ⟨⟨ξ, hξ, rfl⟩, ?_⟩
    rw [SetLike.mem_coe, heval]
    exact fundamentalVectorField_mem_fixedTangentSubspace K hx fun k hk ↦ by
      simpa using hξK ⟨k, hk⟩

/-- **Fixed orbit directions are orbit directions of the adjoint invariants.** At a point `x` fixed
by a compact subgroup `K` of `G`, the tangent vectors to the orbit fixed by the differentials of
`K` are the orbit directions of the elements of the Lie algebra fixed by `Ad(K)`:
`𝔤 · x ∩ (T_x M)^K = 𝔤^K · x`. -/
theorem orbitTangent_inf_fixedTangentSubspace_eq {K : Subgroup G} (hK : IsCompact (K : Set G))
    {x : M} (hx : x ∈ MulAction.fixedPoints K M) :
    (InfinitesimalAction.fundamental I G I' M).orbitTangent x ⊓ fixedTangentSubspace I' K x =
      (Representation.invariants ((Lie.adjointRepresentation ℝ I G).comp K.subtype)).map
        ((InfinitesimalAction.fundamental I G I' M).eval x) := by
  simpa [InfinitesimalAction.orbitTangent_eq_range, ← Submodule.map_top] using
    map_eval_inf_fixedTangentSubspace_eq hK hx ⊤

/-- **Fixed orbit directions are orbit directions of the normalizer.** Let `x` be a point fixed by
a compact subgroup `K` of `G`, and let `𝔞` be a subspace of the Lie algebra invariant under the
adjoint action of `K`. A vector of `𝔞 · x` is fixed by the differentials of `K` at `x` exactly
when it is `ξ_M(x)` for some `ξ ∈ 𝔞` whose one-parameter subgroup normalizes `K`. -/
theorem mem_map_eval_inf_fixedTangentSubspace_iff [T2Space G] {K : Subgroup G}
    (hK : IsCompact (K : Set G)) {x : M} (hx : x ∈ MulAction.fixedPoints K M)
    (𝔞 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp K.subtype))
    {v : TangentSpace I' x} :
    v ∈ 𝔞.toSubmodule.map ((InfinitesimalAction.fundamental I G I' M).eval x) ⊓
        fixedTangentSubspace I' K x ↔
      ∃ ξ ∈ 𝔞.toSubmodule, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈
        Subgroup.normalizer (K : Set G)) ∧ fundamentalVectorField I' ξ x = v := by
  rw [map_eval_inf_fixedTangentSubspace_eq hK hx]
  refine ⟨fun ⟨ξ, ⟨hξ, hξK⟩, hv⟩ ↦ ⟨ξ, hξ, fun t ↦ Subgroup.centralizer_le_normalizer _
      (Lie.mem_invariants_adjointRepresentation_comp_subtype_iff.1 hξK t), by simpa using hv⟩, ?_⟩
  rintro ⟨ξ, hξ, hN, rfl⟩
  rw [← map_eval_inf_fixedTangentSubspace_eq hK hx]
  exact ⟨⟨ξ, hξ, by simp⟩,
    fundamentalVectorField_mem_fixedTangentSubspace_of_mulInvariantExp_mem_normalizer K hx
      (ContMDiffSMul.mdifferentiableAt_smul_const (n := ∞) (by simp) x 1)
      (fun k ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) (k : G)).mdifferentiableAt
        (by simp)) hN⟩

/-- **Fixed orbit directions of a coadjoint stabilizer algebra.** Let `x` be a point fixed by a
compact subgroup `K` of the coadjoint stabilizer `G_ν` of `ν ∈ 𝔤*`. A vector of `𝔤_ν · x` is fixed
by the differentials of `K` at `x` exactly when it is `ξ_M(x)` for some `ξ` whose one-parameter
subgroup lies in `N_G(K) ∩ G_ν`. -/
theorem mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff [T2Space G] {K : Subgroup G}
    (hK : IsCompact (K : Set G)) {x : M} (hx : x ∈ MulAction.fixedPoints K M)
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hKν : K ≤ (Lie.coadjointRepresentation ℝ I G).stabilizer ν) {v : TangentSpace I' x} :
    v ∈ (lieAnnihilator ℝ (GroupLieAlgebra I G) ν).toSubmodule.map
        ((InfinitesimalAction.fundamental I G I' M).eval x) ⊓ fixedTangentSubspace I' K x ↔
      ∃ ξ : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈
          Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer ν) ∧
        fundamentalVectorField I' ξ x = v := by
  rw [← Lie.toSubmodule_lieAnnihilatorSubrepresentation ν hKν,
    mem_map_eval_inf_fixedTangentSubspace_iff hK hx]
  simp only [Lie.toSubmodule_lieAnnihilatorSubrepresentation, LieSubalgebra.mem_toSubmodule,
    ← Lie.mulInvariantExp_smul_mem_stabilizer_coadjointRepresentation_iff, Subgroup.mem_inf,
    forall_and]
  exact ⟨fun ⟨ξ, hν, hN, hv⟩ ↦ ⟨ξ, ⟨hN, hν⟩, hv⟩, fun ⟨ξ, ⟨hN, hν⟩, hv⟩ ↦ ⟨ξ, hν, hN, hv⟩⟩

end OrbitTangent

end TauCeti
