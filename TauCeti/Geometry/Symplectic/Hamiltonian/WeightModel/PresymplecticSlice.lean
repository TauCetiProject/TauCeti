/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
public import TauCeti.Geometry.Symplectic.Manifold.SliceChart
import TauCeti.Geometry.Lie.Representation
import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# The weight normal form on a slice for the null directions of a two-form

Let `σ` be a closed two-form on a manifold `P` whose null directions are the orbit directions of a
Lie group `K`, so that `σ` is the pullback of a symplectic form on the orbit space `P / K` where the
latter makes sense. Let a compact commutative Lie group `A` act on `P`, preserving `σ`, with a
moment map `μ`, and let `x` be a point fixed by `A` at which `K` acts locally freely.

The weight normal form of a symplectic torus action at a fixed point
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`) does not apply to `P`, on which `σ` is
degenerate. This file proves its counterpart on a slice for `K`: there is a map `s` from a ball of
`ℂⁿ`, `2n = dim P - dim K`, to `P` with `s 0 = x`, whose slice map `(k, z) ↦ k • s z` is a local
diffeomorphism, along which `σ` is the standard symplectic form, `A` acts by the rotations of `n`
characters, and `μ` is the weight model moment map.

The slice is found by averaging. The null space of `σ` at `x` is invariant under the tangent
representation of the compact group `A`, so it has an invariant complement `Z`, and `Z` is the
tangent space at `x` of an `A`-equivariant map `Z → P`. Near `0` its slice map is a local
diffeomorphism, so `σ` is symplectic on an `A`-invariant neighbourhood of `0` in `Z`, and the weight
normal form applies there. The actions of `A` and `K` need not commute, and `K` need not be compact
or connected.

## Main results

* `TauCeti.SmoothTwoForm.exists_isCompl_ker_bilinFormAt`: at a fixed point of a compact group
  preserving a two-form, the null space has an invariant complement.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice`: the weight normal form on a slice.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 3 (the
  local normal form of a torus action on a symplectic orbifold).
-/

public section

noncomputable section

open Function Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  {σ : SmoothTwoForm IP P} {x : P}

variable (IA) in
omit [FiniteDimensional ℝ EA] in
/-- **Invariant complements of the null space of a two-form.** Let a compact Lie group `A` act on
`P`, fixing `x` and preserving the two-form `σ`. Then the null space of `σ` at `x` has a complement
`Z` in `T_x P` that is invariant under the differentials `da_x`, and these form a continuous
representation of `A` on `Z`. -/
theorem exists_isCompl_ker_bilinFormAt [Group A] [LieGroup IA ∞ A] [CompactSpace A]
    [MulAction A P] [ContMDiffSMul IA IP ∞ A P]
    (hA : ∀ a : A, SmoothForm.mpullback (fun y : P ↦ a • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IA) a) σ = σ) (hx : ∀ a : A, a • x = x) :
    ∃ (Z : Submodule ℝ EP) (ρ : ContRepresentation ℝ A Z), Continuous ρ ∧
      IsCompl (LinearMap.ker (σ.bilinFormAt x)) Z ∧
      ∀ (a : A) (z : Z), (ρ a z : EP) = mfderiv IP IP (fun y : P ↦ a • y) x (z : EP) := by
  have : T2Space A := IA.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup A := topologicalGroup_of_lieGroup IA ∞
  obtain ⟨ρ, -, hρ, -, -, -, -, -, hρx, -⟩ :=
    exists_equivariant_contMDiff_chart_of_compactSpace (I := IP) (n := ⊤) IA le_top hx
  have hss := ρ.isSemisimpleRepresentation_of_continuous hρ
  -- The null space of `σ` at `x` is a subrepresentation, as `a` preserves `σ` and fixes `x`.
  let W : Subrepresentation ρ.toRepresentation :=
    { toSubmodule := LinearMap.ker (σ.bilinFormAt x)
      apply_mem_toSubmodule a v hv := by
        have h := ker_bilinFormAt_of_eval₂_mfderiv_eq
          ((Diffeomorph.smul IA IP ∞ a (M := P)).isInvertible_mfderiv (by simp) (x := x)).surjective
          (SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := IA) hA a x)
        have hv' : v ∈ (LinearMap.ker (σ.bilinFormAt (a • x))).comap
            (mfderiv IP IP (a • ·) x).toLinearMap := h ▸ hv
        rw [hx a, ← hρx] at hv'
        exact hv' }
  obtain ⟨V, hV⟩ := exists_isCompl W
  have hVρ : ∀ a, ∀ v ∈ V.toSubmodule, ρ a v ∈ V.toSubmodule := fun a _ hv ↦
    V.apply_mem_toSubmodule a hv
  refine ⟨V.toSubmodule, ρ.subrepresentation V.toSubmodule hVρ,
    ContRepresentation.continuous_subrepresentation hρ,
    Subrepresentation.isCompl_toSubmodule.mpr hV, fun a z ↦ ?_⟩
  rw [ContRepresentation.coe_subrepresentation_apply, hρx]
  -- `TangentSpace IP x` is the model space `EP`, so the two sides agree by definition.
  rfl

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup IK ∞ K]
  [MulAction K P] [ContMDiffSMul IK IP ∞ K P]

variable (IA IK) in
/-- **Equivariant slices for the null directions.** Let the null space of `σ` at `x` be the orbit
tangent space of `K`, acting locally freely at `x`, and let the compact Lie group `A` fix `x` and
preserve `σ`. Then there are a subspace `Z` of `T_x P`, with a smooth linear action of `A`, and an
`A`-equivariant smooth map `ι : Z → P` with `ι 0 = x` whose slice map `(k, z) ↦ k • ι z` is a local
diffeomorphism on `K × U`, for a neighbourhood `U` of `0`. -/
private theorem exists_equivariant_slice [Group A] [LieGroup IA ∞ A] [CompactSpace A]
    [MulAction A P] [ContMDiffSMul IA IP ∞ A P]
    (hker : LinearMap.ker (σ.bilinFormAt x) =
      (InfinitesimalAction.fundamental IK K IP P).orbitTangent x)
    (hK : (InfinitesimalAction.fundamental IK K IP P).isotropy x = ⊥)
    (hA : ∀ a : A, SmoothForm.mpullback (fun y : P ↦ a • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IA) a) σ = σ) (hx : ∀ a : A, a • x = x) :
    ∃ (Z : Submodule ℝ EP) (_ : DistribMulAction A Z) (ι : Z → P) (U : Opens Z),
      ContMDiffSMul IA 𝓘(ℝ, Z) ∞ A Z ∧ ContMDiff 𝓘(ℝ, Z) IP ∞ ι ∧ ι 0 = x ∧
      (∀ (a : A) z, ι (a • z) = a • ι z) ∧ 0 ∈ U ∧
      ∀ z ∈ U, ∀ k : K, IsLocalDiffeomorphAt (IK.prod 𝓘(ℝ, Z)) IP ∞
        (fun p : K × Z ↦ p.1 • ι p.2) (k, z) := by
  obtain ⟨Z, ρ, hρ, hZ, hρx⟩ := exists_isCompl_ker_bilinFormAt IA hA hx
  -- `A` acts on `Z` through `ρ`.
  let _ : DistribMulAction A Z := DistribMulAction.compHom Z ρ.toMonoidHom
  -- The action of `a` is `ρ a`, by the definition of `DistribMulAction.compHom`.
  have hsmul (a : A) (z : Z) : a • z = ρ a z := rfl
  have : ContMDiffSMul IA 𝓘(ℝ, Z) ∞ A Z := ⟨by simpa only [hsmul] using ρ.contMDiff_apply hρ⟩
  obtain ⟨ι, hι, hι0, hdι, hιA⟩ := exists_equivariant_contMDiff_mfderiv_eq IA hx
    (Z.subtypeL : Z →L[ℝ] TangentSpace IP x) fun a z ↦ by rw [hsmul]; exact hρx a z
  subst hι0
  -- The differential of `ι` at `0` is the inclusion of a complement of the orbit directions.
  have hloc : IsLocalDiffeomorphAt (IK.prod 𝓘(ℝ, Z)) IP ∞
      (fun p : K × Z ↦ p.1 • ι p.2) (1, 0) := by
    refine (isLocalDiffeomorphAt_smul_slice_iff hι.contMDiffOn isOpen_univ (mem_univ 0)).2
      ⟨hK, ?_, ?_⟩
    · rw [hdι]
      exact Subtype.val_injective
    · rw [hdι, ← hker]
      exact (Submodule.range_subtype Z).symm ▸ hZ
  exact ⟨Z, inferInstance, ι, ⟨_, isOpen_interior⟩, inferInstance, hι, rfl, hιA,
    mem_interior_iff_mem_nhds.2 hloc.eventually_forall_smul_slice, fun _ hz ↦ interior_subset hz⟩

omit [FiniteDimensional ℝ EP] [IP.Boundaryless] in
/-- If a chart `c` of `X` pulls the standard form back to `j^* σ`, then `j ∘ c⁻¹` pulls `σ` back to
the standard form. -/
private theorem eval₂_mfderiv_comp_symm {n : ℕ} {EX X : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] [TopologicalSpace X] [ChartedSpace EX X] [IsManifold 𝓘(ℝ, EX) ∞ X]
    {j : X → P} (hj : ContMDiff 𝓘(ℝ, EX) IP ∞ j)
    (c : PartialDiffeomorph 𝓘(ℝ, EX) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) X
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞)
    (hc : ∀ y ∈ c.source, ∀ v w : TangentSpace 𝓘(ℝ, EX) y,
      (SmoothForm.mpullback j hj σ).eval₂ y v w =
        stdSymplecticForm (mvfderiv 𝓘(ℝ, EX) c y v) (mvfderiv 𝓘(ℝ, EX) c y w))
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ c.target)
    (v w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    σ.eval₂ (j (c.symm z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP (j ∘ c.symm) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP (j ∘ c.symm) z w) =
      stdSymplecticForm v w := by
  -- `dc` inverts `d(c⁻¹)`, and `d(j ∘ c⁻¹) = dj ∘ d(c⁻¹)`.
  have hd (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      mvfderiv 𝓘(ℝ, EX) c (c.symm z) (mfderiv 𝓘(ℝ, _) 𝓘(ℝ, EX) c.symm z v) = v :=
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans
      (c.mfderiv_apply_mfderiv_symm_apply (by simp) hz v)
  have hj' (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    mfderiv_comp_apply (I' := 𝓘(ℝ, EX)) (g := j) (f := c.symm) z
      (hj.mdifferentiableAt (by simp)) (c.symm.mdifferentiableAt (by simp) hz) v
  exact ((congrArg₂ (σ.eval₂ (j (c.symm z))) (hj' v) (hj' w)).trans
    ((SmoothForm.eval₂_mpullback _ hj σ _ _ _).symm.trans (hc _ (c.symm.map_source hz) _ _))).trans
    (congrArg₂ (fun v w ↦ stdSymplecticForm v w) (hd v) (hd w))

variable (IK) in
/-- **The weight normal form on a slice.** Let `σ` be a closed two-form on `P` whose null directions
are the orbit directions of a Lie group `K`, acting locally freely at `x`. Let a compact commutative
Lie group `A`, with Lie algebra `𝔞 = EA`, act on `P`, fixing `x` and preserving `σ`, with moment map
`μ`. Then there are continuous characters `χₖ : A → S¹`, `k < n`, with real weights `βₖ ∈ 𝔞*`
determined by `χₖ (exp ξ) = e^{i βₖ(ξ)}`, and a map `s` from `ℂⁿ = ℝⁿ × ℝⁿ` to `P` with `s 0 = x`
such that, over a ball `B = {‖q‖² + ‖p‖² < r²}`,

* the slice map `(k, z) ↦ k • s z` is a local diffeomorphism on `K × B`;
* `s` intertwines the rotation `zₖ ↦ χₖ(a) zₖ` with the action of `a`;
* `s` pulls `σ` back to the standard symplectic form;
* `μ (s z) = μ x - ½ Σₖ |zₖ|² βₖ`.

For `K` trivial and `σ` symplectic this is the inverse of the chart of
`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`. -/
theorem IsMomentMap.exists_weightModelSlice [T2Space A] [CommGroup A] [LieGroup IA ∞ A]
    [CompactSpace A] [MulAction A P] [ContMDiffSMul IA IP ∞ A P]
    {μ : P → Dual ℝ (GroupLieAlgebra IA A)}
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental IA A IP P) μ) (hσ : σ.IsClosed)
    (hker : ∀ y, LinearMap.ker (σ.bilinFormAt y) =
      (InfinitesimalAction.fundamental IK K IP P).orbitTangent y)
    (hK : (InfinitesimalAction.fundamental IK K IP P).isotropy x = ⊥)
    (hA : ∀ a : A, SmoothForm.mpullback (fun y : P ↦ a • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IA) a) σ = σ)
    (hx : ∀ a : A, a • x = x) :
    ∃ (n : ℕ) (χ : Fin n → A →ₜ* Circle) (β : Fin n → StrongDual ℝ EA) (r : ℝ)
      (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → P),
      (∀ k (ξ : GroupLieAlgebra IA A), χ k (mulInvariantExp (I := IA) ξ) = Circle.exp (β k ξ)) ∧
      0 < r ∧ s 0 = x ∧
      IsLocalDiffeomorphOn
        (IK.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) IP ∞
        (fun p : K × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ p.1 • s p.2)
        (univ ×ˢ {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2}) ∧
      ∀ z, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2 →
        (∀ a : A, s (weightRotation (fun k ↦ Complex.arg (χ k a)) z) = a • s z) ∧
        (∀ v w, σ.eval₂ (s z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s z w) =
            stdSymplecticForm v w) ∧
        ∀ ξ, μ (s z) ξ = μ x ξ + weightMomentMap β z ξ := by
  have : IsTopologicalGroup A := topologicalGroup_of_lieGroup IA ∞
  obtain ⟨Z, _, ι, U₀, _, hι, rfl, hιA, h0U, hloc⟩ :=
    exists_equivariant_slice IA IK (hker x) hK hA hx
  have : ContinuousSMul A Z := ContMDiffSMul.continuousSMul (I := IA) (I' := 𝓘(ℝ, Z)) ∞
  -- The restriction `j` of the slice to an invariant neighbourhood `U` of `0`.
  have h0 : (0 : Z) ∈ U₀.invariantCore A := Opens.mem_invariantCore.2 fun a ↦ by rwa [smul_zero]
  set U := U₀.invariantCore A
  let j : U → P := fun z ↦ ι z
  have hj : ContMDiff 𝓘(ℝ, Z) IP ∞ j := hι.comp contMDiff_subtypeVal
  have hjA (a : A) (z : U) : j (a • z) = a • j z := by
    simp only [j, U, Opens.coe_smul_invariantCore, hιA]
  have hjloc : IsLocalDiffeomorph (IK.prod 𝓘(ℝ, Z)) IP ∞ fun p : K × U ↦ p.1 • j p.2 := fun p ↦
    IsLocalDiffeomorphAt.comp (hf := ((Diffeomorph.refl IK K ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorph_subtype_val p.2))
      (hg := hloc _ (Opens.invariantCore_le A U₀ p.2.property) p.1)
  -- So `j^* σ` is an invariant symplectic form on `U`, with moment map `μ ∘ j`.
  have hsymp : IsSymplectic (SmoothForm.mpullback j hj σ) :=
    isSymplectic_mpullback_of_isLocalDiffeomorph_smul (ι := id) contMDiff_id σ hσ
      (fun y ↦ by rw [SmoothForm.mpullback_id]; exact hker y) hjloc
  have hjinv (a : A) : SmoothForm.mpullback (fun z : U ↦ a • z)
      (ContMDiffSMul.contMDiff_const_smul (I := IA) a) (SmoothForm.mpullback j hj σ) =
        SmoothForm.mpullback j hj σ := by
    rw [SmoothForm.mpullback_mpullback_of_comp_eq _ hj hj
      (ContMDiffSMul.contMDiff_const_smul (I := IA) a) (funext fun z ↦ hjA a z), hA]
  have hμj := hμ.mpullback (a' := InfinitesimalAction.fundamental IA A 𝓘(ℝ, Z) U) hj
    fun ξ z ↦ by
      simp only [InfinitesimalAction.fundamental_apply]
      exact mfderiv_fundamentalVectorField_of_map_smul (hj.mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (I := IA) (n := ∞) z).mdifferentiableAt (by simp))
        (fun a ↦ hjA a z) ξ
  obtain ⟨n, χ, β, c, r, hχ, -, h0c, hc0, hr, hct, hcA, hcσ, -, hcμ⟩ :=
    hμj.exists_weightModelChart hsymp hjinv (p := ⟨0, h0⟩) fun a ↦
      Subtype.ext (by rw [Opens.coe_smul_invariantCore, smul_zero])
  have hB {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
      (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2) : z ∈ c.target := by rwa [hct]
  refine ⟨n, χ, β, r, j ∘ c.symm, hχ, hr, by rw [← hc0]; exact congrArg j (c.left_inv h0c), ?_,
    fun z hz ↦ ⟨fun a ↦ ?_, eval₂_mfderiv_comp_symm hj c hcσ (hB hz), fun ξ ↦ ?_⟩⟩
  · rintro ⟨⟨k, z⟩, -, hz⟩
    exact IsLocalDiffeomorphAt.comp (hf := ((Diffeomorph.refl IK K ∞).isLocalDiffeomorph k).prodMap
      (c.symm.isLocalDiffeomorphAt _ _ _ (hB hz))) (hg := hjloc (k, c.symm z))
  · obtain ⟨h₁, h₂⟩ := hcA a (c.symm z) (c.symm.map_source (hB hz))
    rw [show c (c.symm z) = z from c.right_inv (hB hz)] at h₂
    rw [← h₂, comp_apply, comp_apply, ← hjA]
    exact congrArg j (c.left_inv h₁)
  · have h := hcμ (c.symm z) (c.symm.map_source (hB hz)) ξ
    rwa [show c (c.symm z) = z from c.right_inv (hB hz)] at h

end TauCeti.SmoothTwoForm
