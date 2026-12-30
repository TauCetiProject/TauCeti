/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Lie.Subgroup.Stabilizer.Exponential
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isotropy
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.PresymplecticSlice
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.LinearAlgebra.Dual.SeparatingBasis
import TauCeti.LinearAlgebra.Projection.Bijective

/-!
# Exponential coordinates on the isotropy groups of a toric orbifold

Let `σ`, `π : G → T` and `μ : P → 𝔱*` be a presentation of a symplectic toric orbifold `P / K`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`), where `K` is the kernel of `π`, `T` is
compact and `P / K` is compact and connected. The stabilizer `G_x` of a point `x` of `P` is a torus
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.isTorus_stabilizer`). This file constructs a
basis of its period lattice `{ξ ∈ 𝔤_x | exp (2π ξ) = 1}` which is adapted to the moment map: near
`x`, the image of `μ` is a corner whose coordinates along `𝔤_x` are those of the basis.

It is a local statement about the group `G`, not about its quotient `T`: the image of the basis in
`𝔱` consists of multiples of the primitive normals of the facets of the moment polytope through
`μ x`, and these multiples are the labels of Lerman and Tolman.

## The proof

* Take a slice `s : ℂⁿ → P` at `x` for the locally free action of `K`, on which `G_x` rotates the
  coordinates with weights `β₁, …, βₙ ∈ 𝔤_x*`, and on which `μ` is the quadratic model
  `μ x - ½ Σₖ |zₖ|² βₖ` along `𝔤_x`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice`).
* An element of `G` which fixes the slice is `1`, since `G_x` acts faithfully on the tangent space
  of the orbifold
  (`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.eq_one_of_forall_mfderiv_smul_eq_add`). So
  `exp (2π ξ) = 1` exactly when all the `βₖ(ξ)` are integers.
* At most `dim 𝔤_x` of the weights are nonzero, because `G_x` fixes a subspace of dimension
  `2 (dim T - dim 𝔤_x)` of the tangent space of the orbifold
  (`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isDarbouxBasis_bijective_stabilizer`),
  which has dimension `2 dim T`.
* The weights separate the points of `𝔤_x`, since no component of `μ` is locally constant. So the
  nonzero weights are a basis of `𝔤_x*`, and the basis of `𝔤_x` is the dual of their negatives.

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isOpenQuotientMap_isotropy`: the
  exponential map `𝔤_x → G_x` is an open quotient homomorphism.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.coe_stabilizer_eq_image_mulInvariantExp`:
  `G_x` is `exp 𝔤_x`.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_basis_isotropy`: the basis of the
  period lattice of `G_x` adapted to the moment map.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 6.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339 (the manifold case).
-/

public section

noncomputable section

open Filter Function Module MulAction Set Topology
open scoped ContDiff IsMulCommutative Manifold

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

/-! ### Weights on a slice -/

section Slice

variable {n : ℕ} {s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → P}

omit [FiniteDimensional ℝ ET] [I.Boundaryless] [IP.Boundaryless] in
/-- The elements of `G_x` fix the null directions of the form at `x` modulo null directions. -/
private theorem exists_mem_ker_mfderiv_smul_eq_add_of_mem_ker
    (h : σ.IsToricOrbifoldPresentation I π μ) {x : P} {g : G} (hg : g ∈ stabilizer G x)
    {u : TangentSpace IP x} (hu : u ∈ LinearMap.ker (σ.bilinFormAt x)) :
    ∃ w ∈ LinearMap.ker (σ.bilinFormAt x), mfderiv IP IP (fun y : P ↦ g • y) x u = u + w := by
  refine h.exists_mem_ker_mfderiv_smul_eq_add hg ?_
  rw [h.ker_bilinFormAt] at hu
  obtain ⟨κ, -, hκ⟩ := hu
  exact (InfinitesimalAction.mem_orbitTangent_iff _ _).2
    ⟨κ, (InfinitesimalAction.eval_apply _ _ _).symm.trans hκ⟩

omit [FiniteDimensional ℝ EP] [IP.Boundaryless] [IsManifold IP ∞ P] in
/-- The tangent spaces of `P` at `y` and at `f y` are both the model space `EP`, so vectors of both
can be added. If `df u = u + u'` and `df w = w`, then `df (u + w) = (u + w) + u'`. -/
private theorem mfderiv_add_eq_add_add {f : P → P} {y : P} {u w u' : EP}
    (hu : (mfderiv IP IP f y u : EP) = u + u') (hw : (mfderiv IP IP f y w : EP) = w) :
    (mfderiv IP IP f y (u + w) : EP) = u + w + u' :=
  (map_add _ _ _).trans ((congrArg₂ (· + ·) hu hw).trans (add_right_comm _ _ _))

/-- **The isotropy group acts faithfully on a slice.** An element of `G` which fixes the points
near `0` of a slice transverse to the null directions of `σ` is `1`. -/
private theorem eq_one_of_eventually_smul_slice_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    [ProperSMul G P] [PreconnectedSpace (orbitRel.Quotient π.ker P)]
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    {g : G} (hg : ∀ᶠ z in 𝓝 0, g • s z = s z) : g = 1 := by
  have hg0 : g ∈ stabilizer G (s 0) := hg.self_of_nhds
  refine h.eq_one_of_forall_mfderiv_smul_eq_add hg0 fun w ↦ ?_
  obtain ⟨u, hu, v, rfl⟩ := hspan w
  obtain ⟨u', hu', hgu⟩ := h.exists_mem_ker_mfderiv_smul_eq_add_of_mem_ker hg0 hu
  have hv := mfderiv_slice_weightRotation (IP := IP) (θ := 0)
    (ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g (s 0))
    (hg.mono fun z hz ↦ by simpa using hz.symm) v
  rw [weightRotation_zero] at hv
  exact ⟨u', hu', mfderiv_add_eq_add_add hgu hv.symm⟩

omit [IP.Boundaryless] [FiniteDimensional ℝ EP] in
/-- A slice pulling `σ` back to the standard form at `0` has a differential which maps no nonzero
vector to a null direction. -/
private theorem eq_zero_of_mfderiv_slice_mem_ker
    (hform : ∀ v w, σ.eval₂ (s 0)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w) =
        stdSymplecticForm v w)
    {v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v ∈
      LinearMap.ker (σ.bilinFormAt (s 0))) : v = 0 := by
  refine (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).nondegenerate.1 _ fun w ↦ ?_
  refine (hform v w).symm.trans ((SmoothForm.bilinFormAt_apply _ _ _ _).symm.trans ?_)
  exact congr($(LinearMap.mem_ker.1 hv) _)

omit [FiniteDimensional ℝ ET] [I.Boundaryless] [IP.Boundaryless] in
/-- Let `g ∈ G_x` act on a slice as the rotation by the angles `θ`. If the vector `ds v` agrees
modulo null directions with a vector fixed by `dg`, then the rotation fixes `v`. -/
private theorem weightRotation_apply_eq_self_of_mfderiv_smul_eq
    (h : σ.IsToricOrbifoldPresentation I π μ)
    (hform : ∀ v w, σ.eval₂ (s 0)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w) =
        stdSymplecticForm v w)
    {g : G} (hg : g ∈ stabilizer G (s 0)) {θ : Fin n → ℝ}
    (hgs : ∀ᶠ z in 𝓝 0, s (weightRotation θ z) = g • s z)
    {v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {u w : TangentSpace IP (s 0)}
    (hu : u ∈ LinearMap.ker (σ.bilinFormAt (s 0)))
    (hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = u + w)
    (hw : (mfderiv IP IP (fun y : P ↦ g • y) (s 0) w : EP) = w) : weightRotation θ v = v := by
  obtain ⟨u', hu', hgu⟩ := h.exists_mem_ker_mfderiv_smul_eq_add_of_mem_ker hg hu
  have hrv := mfderiv_slice_weightRotation (IP := IP)
    (ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g (s 0)) hgs v
  have hsum : (mfderiv IP IP (fun y : P ↦ g • y) (s 0) (u + w) : EP) = (u + w : EP) + u' :=
    mfderiv_add_eq_add_add hgu hw
  refine sub_eq_zero.1 (eq_zero_of_mfderiv_slice_mem_ker hform ?_)
  have hsub : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
      (weightRotation θ v - v) : EP) = u' := by
    refine (map_sub _ _ _).trans ?_
    rw [hv] at hrv ⊢
    exact (sub_eq_iff_eq_add' (G := EP)).2 (hrv.trans hsum)
  exact Set.mem_of_eq_of_mem hsub hu'

/-- **At most `dim 𝔤_x` weights of a slice are nonzero.** -/
private theorem ncard_setOf_weight_ne_zero_le (h : σ.IsToricOrbifoldPresentation I π μ)
    [ProperSMul G P] [PreconnectedSpace (orbitRel.Quotient π.ker P)]
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    (hform : ∀ v w, σ.eval₂ (s 0)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w) =
        stdSymplecticForm v w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : Fin n → StrongDual ℝ F}
    (hβ : ∀ η, ∃ g ∈ stabilizer G (s 0),
      ∀ᶠ z in 𝓝 0, s (weightRotation (fun k ↦ β k η) z) = g • s z) :
    {k | β k ≠ 0}.ncard ≤
      finrank ℝ ((InfinitesimalAction.fundamental I G IP P).isotropy (s 0)) := by
  obtain ⟨V, ρ, -, b, χ, t, hV, hρ, -, -, hrot, ht, hcard, -⟩ :=
    h.exists_isDarbouxBasis_bijective_stabilizer (s 0)
  -- The null directions of `σ`, as a subspace of the model space `EP` of `T_x P`.
  let A : Submodule ℝ EP := LinearMap.ker (σ.bilinFormAt (s 0))
  let ds : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] EP :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
  -- The differential of `s` agrees modulo the null directions with a bijection onto `V`.
  obtain ⟨L, ⟨hLi, hLs⟩, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V,
      Bijective L ∧ ∀ v, ds v - L v ∈ A :=
    Submodule.exists_bijective_sub_mem_of_isCompl (M := EP) (A := A) (V := V) hV ds.toLinearMap
      (fun v hv ↦ eq_zero_of_mfderiv_slice_mem_ker hform hv) hspan
  -- `G_x` fixes the planes of the trivial characters, which `L` maps to coordinates of weight zero.
  let F' : Submodule ℝ V := Submodule.span ℝ (range fun p : {k // k ∉ t} × Fin 2 ↦ b (p.1, p.2))
  have hfix (g : stabilizer G (s 0)) (w : V) (hw : w ∈ F') : ρ g w = w := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨⟨k, hk⟩, j⟩, rfl⟩ := hw
      have := hrot g k
      fin_cases j <;> simp_all
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, hv, hw]
    | smul c w _ hw => rw [map_smul, hw]
  have hle : F' ≤ (coordSubmodule {k | β k = 0}).map L := by
    intro w hw
    obtain ⟨v, rfl⟩ := hLs w
    refine ⟨v, mem_coordSubmodule.2 ?_, rfl⟩
    refine (forall_weightRotation_apply_eq_self_iff β v).1 fun η ↦ ?_
    obtain ⟨g, hg, hgs⟩ := hβ η
    exact h.weightRotation_apply_eq_self_of_mfderiv_smul_eq hform hg hgs (hL v)
      (sub_add_cancel (ds v) (L v : EP)).symm
      ((hρ ⟨g, hg⟩ (L v)).symm.trans (congrArg Subtype.val (hfix ⟨g, hg⟩ _ hw)))
  -- The basis vectors spanning `F'` are linearly independent, so `dim F' = 2 (dim V / 2 - |t|)`.
  have hli : LinearIndependent ℝ fun p : {k // k ∉ t} × Fin 2 ↦ b (p.1, p.2) :=
    b.linearIndependent.comp (Prod.map Subtype.val id) (Subtype.val_injective.prodMap injective_id)
  have h1 := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le L _)
  rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_subtype_compl,
    finrank_eq_two_mul_ncard_of_mem_iff _ fun _ ↦ mem_coordSubmodule] at h1
  have h2 := LinearMap.finrank_le_finrank_of_injective hLi
  have h3 := finrank_eq_card_basis b
  have h4 := Set.ncard_add_ncard_compl {k | β k = 0}
  simp only [finrank_prod, finrank_euclideanSpace_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Nat.card_eq_fintype_card] at h1 h2 h3 h4
  rw [compl_ofPred] at h4
  rw [← hcard]
  simp only [ne_eq]
  omega

end Slice

variable [CompactSpace T] [PreconnectedSpace (Quotient (orbitRel π.ker P))] [T2Space G]

/-! ### The exponential map of an isotropy group -/

/-- **The exponential map of an isotropy group of a toric orbifold.** For a toric orbifold
presentation with `T` compact and `P / K` connected, where `K` is the kernel of `π`, the exponential
map of `G` restricts to a homomorphism of the isotropy algebra `𝔤_x` onto the torus `G_x`, written
additively, which is an open quotient map. -/
theorem exists_isOpenQuotientMap_isotropy (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    ∃ Φ : (InfinitesimalAction.fundamental I G IP P).isotropy x →+ Additive (stabilizer G x),
      IsOpenQuotientMap Φ ∧ ∀ ξ, ((Φ ξ).toMul : G) =
        mulInvariantExp (I := I) (G := G) (ξ : GroupLieAlgebra I G) := by
  have := h.properSMul
  have hA := h.isTorus_stabilizer x
  have := hA.isMulCommutative
  have := isConnected_iff_connectedSpace.1 hA.isConnected
  let dA := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hA.isCompact.isClosed
  let _ := dA.chartedSpace
  have := dA.lieGroup
  have := dA.finiteDimensional
  let FA := (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
  have : IsTopologicalGroup (stabilizer G x) := topologicalGroup_of_lieGroup 𝓘(ℝ, FA) ∞
  obtain ⟨e, he⟩ := Lie.exists_linearEquiv_isotropy (I' := IP) x dA
  have hexp : IsOpenQuotientMap (mulInvariantExpAddMonoidHom 𝓘(ℝ, FA) (stabilizer G x)) :=
    ⟨mulInvariantExpAddMonoidHom_surjective, continuous_mulInvariantExpAddMonoidHom,
      isOpenMap_mulInvariantExpAddMonoidHom⟩
  have hec : IsOpenQuotientMap e.symm :=
    e.symm.toContinuousLinearEquiv.toHomeomorph.isOpenQuotientMap
  refine ⟨(mulInvariantExpAddMonoidHom 𝓘(ℝ, FA) (stabilizer G x)).comp
    (AddMonoidHom.ofClass e.symm), hexp.comp hec, e.surjective.forall.2 fun η ↦ ?_⟩
  have hη : (mulInvariantExpAddMonoidHom 𝓘(ℝ, FA) (stabilizer G x)) (e.symm (e η)) =
      Additive.ofMul (mulInvariantExp (I := 𝓘(ℝ, FA)) (G := stabilizer G x) η) := by
    rw [e.symm_apply_apply, mulInvariantExpAddMonoidHom_apply]
  exact (congrArg (fun g : Additive (stabilizer G x) ↦ (g.toMul : G)) hη).trans (he η).2

/-- **The isotropy groups are the exponentials of the isotropy algebras.** For a toric orbifold
presentation with `T` compact and `P / K` connected, the stabilizer `G_x` is `exp 𝔤_x`. -/
theorem coe_stabilizer_eq_image_mulInvariantExp (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    (stabilizer G x : Set G) =
      mulInvariantExp (I := I) '' (InfinitesimalAction.fundamental I G IP P).isotropy x := by
  obtain ⟨Φ, hΦ, hΦe⟩ := h.exists_isOpenQuotientMap_isotropy x
  refine Subset.antisymm (fun g hg ↦ ?_) ?_
  · obtain ⟨ξ, hξ⟩ := hΦ.surjective (Additive.ofMul ⟨g, hg⟩)
    exact ⟨ξ, ξ.property, by rw [← hΦe, hξ, toMul_ofMul]⟩
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact hΦe ⟨ξ, hξ⟩ ▸ (Φ ⟨ξ, hξ⟩).toMul.property

/-! ### Exponential coordinates on the isotropy groups -/

/-- **The weight normal form on a slice for the kernel**, from
`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice`: there are a slice `s` at `x` for the
kernel of `π`, defined on a neighbourhood `U` of `0` in `ℂⁿ`, transverse to the null directions of
`σ` and pulling `σ` back to the standard form at `0`, and weights `β` on the Lie algebra of `G_x`,
such that `exp η` rotates the slice by the angles `βₖ(η)` and `μ` is `μ x - ½ Σₖ |zₖ|² βₖ` along the
Lie algebra of `G_x`. -/
private theorem exists_slice (h : σ.IsToricOrbifoldPresentation I π μ) (x : P)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (dA : Lie.EmbeddedLieSubgroupData I (stabilizer G x) F) :
    letI := dA.chartedSpace
    haveI := dA.lieGroup
    ∃ (n : ℕ) (β : Fin n → StrongDual ℝ F)
      (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → P)
      (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      U ∈ 𝓝 0 ∧ s 0 = x ∧
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 ∧
      (∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
        u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w) ∧
      (∀ v w, σ.eval₂ (s 0)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w) =
          stdSymplecticForm v w) ∧
      (∀ᶠ y in 𝓝 x, ∃ z ∈ U, μ (s z) = μ y) ∧
      ∀ η : F, (mulInvariantExp (I := 𝓘(ℝ, F)) (G := stabilizer G x) η = 1 →
          ∀ k, ∃ m : ℤ, β k η = m * (2 * Real.pi)) ∧
        ∀ z ∈ U, s (weightRotation (fun k ↦ β k η) z) =
            mulInvariantExp (I := 𝓘(ℝ, F)) (G := stabilizer G x) η • s z ∧
          μ (s z) (π.groupLieAlgebraMap I IT
              ((stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η)) =
            μ x (π.groupLieAlgebraMap I IT
              ((stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η)) -
              ∑ k, halfSqRadii z k * β k η := by
  have := h.properSMul
  -- The kernel `K` of `π`, a Lie group acting on `P`.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h.isClosed_ker
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  let FK := (Lie.lieSubalgebraOfSubgroup (I := I) π.ker).toSubmodule
  have : ContMDiffSMul 𝓘(ℝ, FK) IP 1 π.ker P := ContMDiffSMul.of_le (M := P) (m := ∞) (by simp)
  -- The torus `G_x`.
  have hA := h.isTorus_stabilizer x
  have := hA.isMulCommutative
  let _ := dA.chartedSpace
  have := dA.lieGroup
  have := dA.finiteDimensional
  have := dA.contMDiffSMul (I'' := IP) (M := P)
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨n, χ, β, r, s, hχ, hr, rfl, hloc, hs⟩ :=
    (h.isEquivariantMomentMap.toIsMomentMap.comp_monoidHom (stabilizer G x).subtype
      (dA.contMDiff_subtypeVal.mdifferentiableAt (by simp)) fun _ _ ↦ rfl).exists_weightModelSlice
        𝓘(ℝ, FK) h.isClosed (h.ker_bilinFormAt_eq_orbitTangent d) (h.isotropy_ker_eq_bot d x)
        (fun a ↦ h.mpullback_smul a) (fun a ↦ a.property)
  have hU : IsOpen {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2} := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
    {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2} := by simpa using pow_pos hr 2
  have hs0 := ((contMDiffOn_of_contMDiffOn_smul_slice hloc.contMDiffOn).contMDiffAt
    (hU.mem_nhds h0)).mdifferentiableAt (by simp)
  refine ⟨n, β, s, _, hU.mem_nhds h0, rfl, hs0, fun w ↦ ?_, (hs 0 h0).2.1, ?_,
    fun η ↦ ⟨fun hη k ↦ ?_, fun z hz ↦ ⟨?_, ((hs z hz).2.2 η).trans ?_⟩⟩⟩
  · -- The null directions are the orbit directions of `K`.
    exact h.exists_mem_ker_add_mfderiv_eq d hs0
      ((hloc ⟨(1, 0), mem_univ _, h0⟩).isInvertible_mfderiv (by simp)).surjective w
  · have hnhds := hloc.isLocalHomeomorphOn.map_nhds_eq (x := (1, 0)) ⟨mem_univ _, h0⟩
    rw [← one_smul π.ker (s 0), ← hnhds, eventually_map]
    filter_upwards [(continuous_snd.tendsto ((1 : π.ker), _)).eventually (hU.mem_nhds h0)]
      with ⟨k, z⟩ hz
    exact ⟨z, hz, (h.apply_smul_eq (k : G) (s z)).symm⟩
  · simpa only [hη, map_one, eq_comm (a := (1 : Circle)), Circle.exp_eq_one] using hχ k η
  · have harg := (congrArg weightRotation (funext fun k ↦ congrArg (fun u : Circle ↦ Complex.arg u)
      (hχ k η))).trans (weightRotation_arg_circleExp fun k ↦ β k η)
    exact harg ▸ (hs z hz).1 (mulInvariantExp (I := 𝓘(ℝ, F)) η)
  · refine (congrArg (_ + ·) ((weightMomentMap_apply β z η).trans ?_)).trans
      (sub_eq_add_neg _ _).symm
    simp only [halfSqRadii_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **A slice with its weights.** There are a slice `s` at `x` for the kernel of `π`, defined on a
neighbourhood `U` of `0` in `ℂⁿ`, and linear forms `β` on the isotropy algebra `𝔤_x`, at most
`dim 𝔤_x` of them nonzero, such that `exp ξ` rotates the slice by the angles `βₖ(ξ)` and the moment
map on it is `μ x - ½ Σₖ |zₖ|² βₖ` along `𝔤_x`. An element of `G` fixing the slice is `1`. -/
private theorem exists_slice_weights (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    ∃ (n : ℕ) (β : Fin n → Dual ℝ ((InfinitesimalAction.fundamental I G IP P).isotropy x))
      (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → P)
      (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      U ∈ 𝓝 0 ∧ s 0 = x ∧ ContinuousAt s 0 ∧ (∀ᶠ y in 𝓝 x, ∃ z ∈ U, μ (s z) = μ y) ∧
      {k | β k ≠ 0}.ncard ≤ finrank ℝ ((InfinitesimalAction.fundamental I G IP P).isotropy x) ∧
      (∀ g : G, (∀ z ∈ U, g • s z = s z) → g = 1) ∧
      ∀ ξ : (InfinitesimalAction.fundamental I G IP P).isotropy x,
        (mulInvariantExp (I := I) (G := G) (ξ : GroupLieAlgebra I G) = 1 →
          ∀ k, ∃ m : ℤ, β k ξ = m * (2 * Real.pi)) ∧
        ∀ z ∈ U, s (weightRotation (fun k ↦ β k ξ) z) =
            mulInvariantExp (I := I) (G := G) (ξ : GroupLieAlgebra I G) • s z ∧
          μ (s z) (π.groupLieAlgebraMap I IT ξ) =
            μ x (π.groupLieAlgebraMap I IT ξ) - ∑ k, halfSqRadii z k * β k ξ := by
  have := h.properSMul
  let dA := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I)
    (ProperSMul.isCompact_stabilizer (G := G) x).isClosed
  let _ := dA.chartedSpace
  have := dA.lieGroup
  obtain ⟨e, he⟩ := Lie.exists_linearEquiv_isotropy (I' := IP) x dA
  obtain ⟨n, β, s, U, hU, rfl, hs0, hspan, hform, hnhds, hs⟩ := h.exists_slice x dA
  have hβ (k η) : ((β k).toLinearMap ∘ₗ e.symm.toLinearMap) (e η) = β k η :=
    congrArg (β k) (e.symm_apply_apply η)
  have hβ0 : {k | (β k).toLinearMap ∘ₗ e.symm.toLinearMap ≠ 0} = {k | β k ≠ 0} := by
    ext k
    refine not_congr ⟨fun hk ↦ ContinuousLinearMap.ext fun η ↦ ?_,
      fun hk ↦ LinearMap.ext fun ξ ↦ congr($hk (e.symm ξ))⟩
    exact (hβ k η).symm.trans congr($hk (e η))
  refine ⟨n, fun k ↦ (β k).toLinearMap ∘ₗ e.symm.toLinearMap, s, U, hU, rfl, hs0.continuousAt,
    hnhds, ?_, fun g hg ↦ h.eq_one_of_eventually_smul_slice_eq hspan (eventually_of_mem hU hg),
    e.surjective.forall.2 fun η ↦ ?_⟩
  · rw [hβ0]
    refine h.ncard_setOf_weight_ne_zero_le hspan hform fun η ↦
      ⟨_, SetLike.coe_mem (mulInvariantExp (I := 𝓘(ℝ, _)) (G := stabilizer G (s 0)) η), ?_⟩
    filter_upwards [hU] with z hz using ((hs η).2 z hz).1
  · simp only [hβ]
    rw [← (he η).2, (he η).1]
    exact ⟨fun hη ↦ (hs η).1 (Subtype.ext hη), (hs η).2⟩

variable [CompactSpace (Quotient (orbitRel π.ker P))]

/-- **Exponential coordinates on the isotropy groups of a symplectic toric orbifold.** Consider a
toric orbifold presentation `σ`, `π : G → T`, `μ` with `T` compact and `P / K` compact and
connected, where `K` is the kernel of `π`, and let `x ∈ P`. The isotropy algebra `𝔤_x` has a basis
`b` such that

* `exp (2π ξ) = 1` exactly when `ξ ∈ 𝔤_x` has integral coordinates in `b`, so `b` is a basis of the
  period lattice of the torus `G_x`;
* the component of `μ` along each `dπ (b k)` is minimal at `x`;
* for every set `S` of indices there are points `y` arbitrarily close to `x` with
  `⟨μ y - μ x, dπ ξ⟩ = ε ∑_(k ∈ S) ξₖ` for `ξ ∈ 𝔤_x`, where `ε > 0` and `ξₖ` are the coordinates of
  `ξ` in `b`, whose isotropy algebra contains every `ξ` with `ξₖ = 0` for all `k ∈ S`. -/
theorem exists_basis_isotropy (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    ∃ b : Basis (Fin (finrank ℝ ((InfinitesimalAction.fundamental I G IP P).isotropy x))) ℝ
        ((InfinitesimalAction.fundamental I G IP P).isotropy x),
      (∀ ξ : (InfinitesimalAction.fundamental I G IP P).isotropy x,
        mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • (ξ : GroupLieAlgebra I G)) = 1 ↔
          ∀ k, ∃ m : ℤ, b.repr ξ k = m) ∧
      (∀ k y, μ x (π.groupLieAlgebraMap I IT (b k)) ≤ μ y (π.groupLieAlgebraMap I IT (b k))) ∧
      ∀ S : Finset (Fin (finrank ℝ ((InfinitesimalAction.fundamental I G IP P).isotropy x))),
        ∃ᶠ y in 𝓝 x, ∃ ε > 0, ∀ ξ : (InfinitesimalAction.fundamental I G IP P).isotropy x,
          μ y (π.groupLieAlgebraMap I IT ξ) =
            μ x (π.groupLieAlgebraMap I IT ξ) + ε * ∑ k ∈ S, b.repr ξ k ∧
          ((∀ k ∈ S, b.repr ξ k = 0) →
            (ξ : GroupLieAlgebra I G) ∈ (InfinitesimalAction.fundamental I G IP P).isotropy y) := by
  obtain ⟨n, β, s, U, hU, rfl, hsc, hnhds, hcard, hfaith, hs⟩ := h.exists_slice_weights x
  -- The weights separate the points of `𝔤_x`, since no component of `μ` is locally constant. So
  -- the nonzero ones are the coordinates of a basis `b'`; take its opposite `b`.
  obtain ⟨κ, b', hκ, hκ0, hb'⟩ := exists_basis_repr_eq_of_separating hcard fun ξ hξ ↦ by
    refine Subtype.ext (h.injOn_groupLieAlgebraMap_isotropy (s 0) ξ.property (zero_mem _) ?_)
    refine (h.eq_zero_of_eventually_apply_eq (x := s 0) ?_).trans (map_zero _).symm
    filter_upwards [hnhds] with y ⟨z, hz, hzy⟩
    simp [← hzy, ((hs ξ).2 z hz).2, hξ]
  let b := b'.map (LinearEquiv.neg ℝ)
  have hb (ξ i) : b.repr ξ i = -β (κ i) ξ := by simp [b, hb']
  have hμ {z} (hz : z ∈ U) (ξ : (InfinitesimalAction.fundamental I G IP P).isotropy (s 0)) :
      μ (s z) (π.groupLieAlgebraMap I IT ξ) =
        μ (s 0) (π.groupLieAlgebraMap I IT ξ) + ∑ i, halfSqRadii z (κ i) * b.repr ξ i := by
    rw [((hs ξ).2 z hz).2, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      Fintype.sum_of_injective κ hκ _ (fun k ↦ -(halfSqRadii z k * β k ξ))
        (fun k hk ↦ by simp [hκ0 k hk]) fun i ↦ by rw [hb, mul_neg]]
  refine ⟨b, fun ξ ↦ ⟨fun hξ k ↦ ?_, fun hξ ↦ hfaith _ fun z hz ↦ ?_⟩, fun k y ↦ ?_, fun S ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (hs ((2 * Real.pi) • ξ)).1 hξ (κ k)
    refine ⟨-m, ?_⟩
    rw [map_smul, smul_eq_mul, mul_comm] at hm
    rw [hb, mul_right_cancel₀ Real.two_pi_pos.ne' hm, Int.cast_neg]
  · refine (((hs ((2 * Real.pi) • ξ)).2 z hz).1.symm.trans (congrArg s ?_))
    refine (weightRotation_apply_eq_self_iff _ _).2 fun k _ ↦ ?_
    by_cases hk : k ∈ range κ
    · obtain ⟨i, rfl⟩ := hk
      obtain ⟨m, hm⟩ := hξ i
      refine ⟨-m, ?_⟩
      rw [hb] at hm
      rw [map_smul, smul_eq_mul, Int.cast_neg, ← hm]
      ring
    · exact ⟨0, by simp [hκ0 k hk]⟩
  · refine h.isMinOn_of_isLocalMin (x := s 0) ?_ (mem_univ y)
    filter_upwards [hnhds] with y ⟨z, hz, hzy⟩
    rw [← hzy, hμ hz]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (halfSqRadii_nonneg z _) ?_)
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  · refine hsc.tendsto.frequently (((frequently_halfSqRadii_eq hκ S).and_eventually hU).mono ?_)
    rintro z ⟨⟨ε, hε, hzκ, hz0⟩, hzU⟩
    refine ⟨ε, hε, fun ξ ↦ ⟨?_, fun hξ ↦ ?_⟩⟩
    · rw [hμ hzU]
      simp only [hzκ, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    · refine Lie.mem_isotropy_fundamental_iff.2 fun t ↦ ?_
      refine mem_stabilizer_iff.2 (((hs (t • ξ)).2 _ hzU).1.symm.trans (congrArg s ?_))
      refine (weightRotation_apply_eq_self_iff _ _).2 fun k hk ↦ ⟨0, ?_⟩
      obtain ⟨i, hi, rfl⟩ := hz0 k hk
      have := hξ i hi
      rw [hb, neg_eq_zero] at this
      simp [this]

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
