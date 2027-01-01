/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.OrbitSubmersion

import TauCeti.Geometry.Lie.Submersion

/-!
# The product whose quotient is an associated bundle

Let `θ : A → G` be a homomorphism of groups and let `A` act on `S`. The associated bundle `G ×_A S`
is the quotient of `G × S` by the action `a • (h, y) = (h θ(a)⁻¹, a • y)` of `A`. This action
commutes with left multiplication by `G` on the first factor, so the product `G × A` acts by
`(g, a) • (h, y) = (g h θ(a)⁻¹, a • y)`. The type `TauCeti.AssociatedProd θ S` is `G × S` with this
action. It has its own name because `G × A` may also act on `G × S` factor by factor. For a subgroup
`K` of `G`, the associated bundle itself is `TauCeti.BalancedProduct K K.RightTranslation S`.

If `G` and `A` are Lie groups and `S` is a manifold on which `A` acts smoothly, the action of
`G × A` is smooth, and it is proper if `A` is compact. Subgroups of `G × 1` act by left
multiplication on the group factor, so closed ones act properly for every `A`. A homomorphism
`π : G → T` of Lie groups which is a surjective submersion therefore induces an orbit submersion
(`TauCeti.IsOrbitSubmersion`) from the product for `θ` to the product for `π ∘ θ`, along
`π × id : G × A → T × A`. This allows one to replace the group `G` by its quotient `T` while
keeping the fibre `S` and the group `A`.

## Main definitions

* `TauCeti.AssociatedProd`: the product `G × S` with the action of `G × A`.
* `TauCeti.AssociatedProd.map`: the map `G × S → T × S` induced by a homomorphism `G → T`.

## Main results

* `TauCeti.AssociatedProd.map_smul`: the map induced by a homomorphism `π` is equivariant along
  `π × id`.
* `TauCeti.AssociatedProd.mem_stabilizer_mk_one_iff`: the stabilizer of `(1, y)` is the graph of `θ`
  over the stabilizer of `y`.
* `TauCeti.AssociatedProd.properSMul`: the action is proper if `A` is compact.
* `TauCeti.AssociatedProd.properSMul_of_le_ker_snd`: closed subgroups of `G × 1` act properly.
* `TauCeti.AssociatedProd.contMDiffSMul`: the action is smooth.
* `TauCeti.AssociatedProd.contMDiff_map`: the map induced by a smooth homomorphism is smooth.
* `TauCeti.AssociatedProd.isOrbitSubmersion_map`: the map induced by a surjective submersive
  homomorphism is an orbit submersion.

## References

* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Chapter 2
  (associated fibre bundles and tubes of proper actions).
-/

public section

open Function Manifold MulAction Set Topology
open scoped ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The space and its action -/

section Action

variable {G A S : Type*} [Group G] [Group A]

/-- **The product `G × S` with the action of `G × A` along a homomorphism `θ : A → G`**, where `A`
acts on `S`: `(g, a) • (h, y) = (g h θ(a)⁻¹, a • y)`. The quotient by the second factor `A` is the
associated bundle `G ×_A S`, on which `G` acts. -/
@[expose] def AssociatedProd (_θ : A →* G) (S : Type*) : Type _ := G × S

namespace AssociatedProd

variable (θ : A →* G)

/-- The identification of `G × S` with the space `AssociatedProd θ S`. -/
@[expose] def mk (g : G) (y : S) : AssociatedProd θ S := (g, y)

variable {θ}

/-- The component in the group. -/
@[expose] def fst (q : AssociatedProd θ S) : G := Prod.fst q

/-- The component in the fibre. -/
@[expose] def snd (q : AssociatedProd θ S) : S := Prod.snd q

@[simp] theorem fst_mk (g : G) (y : S) : (mk θ g y).fst = g := rfl

@[simp] theorem snd_mk (g : G) (y : S) : (mk θ g y).snd = y := rfl

@[simp] theorem mk_fst_snd (q : AssociatedProd θ S) : mk θ q.fst q.snd = q := rfl

@[ext] theorem ext {q q' : AssociatedProd θ S} (h₁ : q.fst = q'.fst) (h₂ : q.snd = q'.snd) :
    q = q' :=
  Prod.ext h₁ h₂

instance [Nonempty S] : Nonempty (AssociatedProd θ S) := inferInstanceAs (Nonempty (G × S))

/-- **The map of products induced by a homomorphism**: the map `G × S → T × S` induced by a
homomorphism `π : G → T`. It intertwines the actions of `G × A` along `θ` and of `T × A` along
`π ∘ θ`. -/
def map {T : Type*} [Group T] (π : G →* T) (q : AssociatedProd θ S) :
    AssociatedProd (π.comp θ) S :=
  mk _ (π q.fst) q.snd

section Map

variable {T : Type*} [Group T] (π : G →* T)

@[simp] theorem fst_map (q : AssociatedProd θ S) : (map π q).fst = π q.fst := (rfl)

@[simp] theorem snd_map (q : AssociatedProd θ S) : (map π q).snd = q.snd := (rfl)

@[simp] theorem map_mk (g : G) (y : S) : map π (mk θ g y) = mk (π.comp θ) (π g) y := (rfl)

variable {π} in
/-- A surjective homomorphism induces a surjective map of the products. -/
theorem map_surjective (hπ : Surjective π) :
    Surjective (map π : AssociatedProd θ S → AssociatedProd (π.comp θ) S) := fun q ↦ by
  obtain ⟨g, hg⟩ := hπ q.fst
  exact ⟨mk θ g q.snd, ext hg rfl⟩

end Map

variable [MulAction A S]

/-- The product `G × A` acts on `G × S` by `(g, a) • (h, y) = (g h θ(a)⁻¹, a • y)`. -/
instance : SMul (G × A) (AssociatedProd θ S) where
  smul p q := mk θ (p.1 * q.fst * (θ p.2)⁻¹) (p.2 • q.snd)

@[simp] theorem fst_smul (p : G × A) (q : AssociatedProd θ S) :
    (p • q).fst = p.1 * q.fst * (θ p.2)⁻¹ :=
  (rfl)

@[simp] theorem snd_smul (p : G × A) (q : AssociatedProd θ S) : (p • q).snd = p.2 • q.snd :=
  (rfl)

@[simp] theorem smul_mk (g h : G) (a : A) (y : S) :
    (g, a) • mk θ h y = mk θ (g * h * (θ a)⁻¹) (a • y) :=
  (rfl)

instance : MulAction (G × A) (AssociatedProd θ S) where
  one_smul q := by ext <;> simp
  mul_smul p p' q := by ext <;> simp [mul_assoc, mul_smul]

/-- The stabilizer of `(1, y)` in `G × A` is the graph of `θ` over the stabilizer of `y`. -/
theorem mem_stabilizer_mk_one_iff {p : G × A} {y : S} :
    p ∈ MulAction.stabilizer (G × A) (mk θ 1 y) ↔
      p.1 = θ p.2 ∧ p.2 ∈ MulAction.stabilizer A y := by
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, AssociatedProd.ext_iff, fst_smul,
    snd_smul, fst_mk, snd_mk, mul_one, mul_inv_eq_one]

/-- **The map induced by a homomorphism `π : G → T` is equivariant** along `π × id : G × A → T × A`.
-/
theorem map_smul {T : Type*} [Group T] (π : G →* T) (p : G × A) (q : AssociatedProd θ S) :
    map π (p • q) = π.prodMap (MonoidHom.id A) p • map π q := by
  ext <;> simp

end AssociatedProd

end Action

/-! ### Topology and smooth structure -/

namespace AssociatedProd

section Topology

variable {G A S : Type*} [Group G] [Group A] {θ : A →* G} [TopologicalSpace G]
  [TopologicalSpace S]

instance : TopologicalSpace (AssociatedProd θ S) := inferInstanceAs (TopologicalSpace (G × S))

/-- The component in the group is continuous. -/
@[fun_prop]
theorem continuous_fst : Continuous (fst : AssociatedProd θ S → G) :=
  _root_.continuous_fst

/-- The component in the fibre is continuous. -/
@[fun_prop]
theorem continuous_snd : Continuous (snd : AssociatedProd θ S → S) :=
  _root_.continuous_snd

/-- The component in the fibre maps the neighbourhoods of `q` to the neighbourhoods of `q.snd`. -/
theorem map_snd_nhds (q : AssociatedProd θ S) :
    Filter.map (snd : AssociatedProd θ S → S) (𝓝 q) = 𝓝 q.snd :=
  _root_.map_snd_nhds q

/-- The identification of `G × S` with `AssociatedProd θ S` is continuous. -/
theorem continuous_mk : Continuous fun p : G × S ↦ mk θ p.1 p.2 :=
  continuous_id

instance [T2Space G] [T2Space S] : T2Space (AssociatedProd θ S) :=
  inferInstanceAs (T2Space (G × S))

instance [PreconnectedSpace G] [PreconnectedSpace S] : PreconnectedSpace (AssociatedProd θ S) :=
  inferInstanceAs (PreconnectedSpace (G × S))

/-- **The action of `G × A` is proper** when `A` is compact: the action of `G` on itself is. -/
theorem properSMul [IsTopologicalGroup G] [T2Space G] [TopologicalSpace A] [CompactSpace A]
    [T2Space S] [MulAction A S] [ContinuousSMul A S] (hθ : Continuous θ) :
    ProperSMul (G × A) (AssociatedProd θ S) := by
  have hfst : Continuous (fst : AssociatedProd θ S → G) := continuous_fst
  have hsmul : ContinuousSMul (G × A) (AssociatedProd θ S) :=
    ⟨continuous_mk.comp ((((_root_.continuous_fst.fst).mul (hfst.comp _root_.continuous_snd)).mul
      (hθ.comp _root_.continuous_fst.snd).inv).prodMk ((_root_.continuous_fst.snd).smul
        (continuous_snd.comp _root_.continuous_snd)))⟩
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto.2 ⟨hsmul, fun 𝒰 q q' hq ↦ ?_⟩
  -- The component in the compact group `A` converges, which determines the component in `G`.
  obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun p ↦ p.1.2) (by simp)
  have ha' : Filter.Tendsto (fun p : (G × A) × AssociatedProd θ S ↦ p.1.2) 𝒰 (𝓝 a) := ha
  have h₁ := (hfst.tendsto q).comp (hq.fst_nhds)
  have h₂ := (hfst.tendsto q').comp (hq.snd_nhds)
  have h : Filter.Tendsto (fun p : (G × A) × AssociatedProd θ S ↦ p.1) 𝒰
      (𝓝 (q.fst * θ a * q'.fst⁻¹, a)) := by
    refine Filter.Tendsto.prodMk_nhds ?_ ha'
    refine ((h₁.mul ((hθ.tendsto a).comp ha')).mul h₂.inv).congr fun p ↦ ?_
    simp
  exact ⟨_, tendsto_nhds_unique (h.smul hq.snd_nhds) hq.fst_nhds, h⟩

/-- **Closed subgroups of `G × 1` act properly**, for every `θ`, `A` and action of `A` on a
Hausdorff space `S`: they act by left multiplication on the group factor. For instance the kernel
of `π × id : G × A → T × A` for a continuous homomorphism `π : G → T` to a Hausdorff group. -/
theorem properSMul_of_le_ker_snd [IsTopologicalGroup G] [T2Space S]
    [TopologicalSpace A] [MulAction A S] {N : Subgroup (G × A)} (hN : IsClosed (N : Set (G × A)))
    (hle : N ≤ (MonoidHom.snd G A).ker) : ProperSMul N (AssociatedProd θ S) := by
  have h₁ (n : N) : (n : G × A).2 = 1 := by simpa using MonoidHom.mem_ker.1 (hle n.property)
  have hsmul (n : N) (q : AssociatedProd θ S) : n • q = mk θ ((n : G × A).1 * q.fst) q.snd := by
    ext <;> simp [Subgroup.smul_def, h₁]
  have hcont : ContinuousSMul N (AssociatedProd θ S) := ⟨by
    simp_rw [hsmul]
    exact continuous_mk.comp (((continuous_subtypeVal.fst.comp _root_.continuous_fst).mul
      (continuous_fst.comp _root_.continuous_snd)).prodMk
        (continuous_snd.comp _root_.continuous_snd))⟩
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto.2 ⟨hcont, fun 𝒰 q q' hq ↦ ?_⟩
  -- The component in `G` of `n` is `(n • q).fst * q.fst⁻¹`, which converges.
  have h : Filter.Tendsto (fun p : N × AssociatedProd θ S ↦ (p.1 : G × A)) 𝒰
      (𝓝 (q.fst * q'.fst⁻¹, 1)) := by
    refine Filter.Tendsto.prodMk_nhds ?_ (tendsto_const_nhds.congr fun p ↦ (h₁ p.1).symm)
    refine (((continuous_fst.tendsto q).comp hq.fst_nhds).mul
      ((continuous_fst.tendsto q').comp hq.snd_nhds).inv).congr fun p ↦ ?_
    simp [hsmul]
  refine ⟨⟨_, hN.mem_of_tendsto h (.of_forall fun p ↦ p.1.property)⟩, ?_, tendsto_subtype_rng.2 h⟩
  -- The components in `S` of `n • q` and of `q` agree, so their limits do.
  have hsnd : q'.snd = q.snd := tendsto_nhds_unique ((continuous_snd.tendsto q').comp hq.snd_nhds)
    (((continuous_snd.tendsto q).comp hq.fst_nhds).congr fun p ↦ by simp [hsmul])
  ext <;> simp [hsmul, hsnd]

end Topology

section Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [Group A]
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
  [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S]
  {θ : A →* G} {n : ℕ∞ω}

instance : ChartedSpace (ModelProd H HS) (AssociatedProd θ S) :=
  inferInstanceAs (ChartedSpace (ModelProd H HS) (G × S))

instance [IsManifold I n G] [IsManifold J n S] : IsManifold (I.prod J) n (AssociatedProd θ S) :=
  inferInstanceAs (IsManifold (I.prod J) n (G × S))

omit [TopologicalSpace A] in
/-- The component in the group is a smooth function. -/
theorem contMDiff_fst : ContMDiff (I.prod J) I n (fst : AssociatedProd θ S → G) :=
  _root_.contMDiff_fst

omit [TopologicalSpace A] in
/-- The component in the fibre is a smooth function. -/
theorem contMDiff_snd : ContMDiff (I.prod J) J n (snd : AssociatedProd θ S → S) :=
  _root_.contMDiff_snd

omit [TopologicalSpace A] in
/-- The identification of `G × S` with `AssociatedProd θ S` is smooth. -/
theorem contMDiff_mk : ContMDiff (I.prod J) (I.prod J) n fun p : G × S ↦ mk θ p.1 p.2 :=
  contMDiff_id

omit [TopologicalSpace A] in
/-- The map induced by a smooth homomorphism `π : G → T` is smooth. -/
theorem contMDiff_map {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET]
    [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT} {T : Type*} [TopologicalSpace T]
    [ChartedSpace HT T] [Group T] {π : G →* T} (hπ : ContMDiff I IT n π) :
    ContMDiff (I.prod J) (IT.prod J) n
      (map π : AssociatedProd θ S → AssociatedProd (π.comp θ) S) :=
  contMDiff_mk.comp ((hπ.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The action of `G × A` is smooth when `θ` and the action of `A` on `S` are. -/
theorem contMDiffSMul [LieGroup I n G] [MulAction A S] [ContMDiffSMul IA J n A S]
    (hθ : ContMDiff IA I n θ) :
    ContMDiffSMul (I.prod IA) (I.prod J) n (G × A) (AssociatedProd θ S) where
  contMDiff_smul :=
    ((((_root_.contMDiff_fst.comp _root_.contMDiff_fst).mul
      (contMDiff_fst.comp _root_.contMDiff_snd)).mul
        (hθ.comp (_root_.contMDiff_snd.comp _root_.contMDiff_fst)).inv).prodMk
      ((_root_.contMDiff_snd.comp _root_.contMDiff_fst).smul
        (contMDiff_snd.comp _root_.contMDiff_snd)))

section Map

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [Group T] [LieGroup IT ∞ T]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [I.Boundaryless]
  [IsManifold J ∞ S] [MulAction A S]

/-- **Quotients of the group factor.** Let `π : G → T` be a homomorphism of Lie groups which is a
surjective submersion. The induced map `G × S → T × S` is an orbit submersion along
`π × id : G × A → T × A`: its fibres are the orbits of the kernel of `π`, which acts freely and
properly by left multiplication on the group factor. -/
theorem isOrbitSubmersion_map [LieGroup IA ∞ A] [T2Space S] {θ : A →* G} {π : G →* T}
    (hπ : ContMDiff I IT ∞ π) (hπs : Surjective π) (hdπ : Surjective (π.groupLieAlgebraMap I IT)) :
    IsOrbitSubmersion (I.prod IA) (IT.prod IA) (I.prod J) (IT.prod J)
      (π.prodMap (MonoidHom.id A)) (map π : AssociatedProd θ S → AssociatedProd (π.comp θ) S) where
  contMDiff_hom := hπ.prodMap contMDiff_id
  surjective_hom := hπs.prodMap surjective_id
  surjective_groupLieAlgebraMap := by
    rw [MonoidHom.groupLieAlgebraMap_prodMap _ _ (hπ.mdifferentiableAt (by simp))
      mdifferentiableAt_id, MonoidHom.groupLieAlgebraMap_id]
    exact hdπ.prodMap surjective_id
  -- `map π` is `Prod.map π id` on `G × S` by definition, with the product manifold structures.
  isSubmersion :=
    (ContMDiffMonoidMorphism.isSubmersion_of_surjective_lieMap ⟨π, hπ⟩
      (ContMDiffMonoidMorphism.surjective_lieMap_of_surjective_groupLieAlgebraMap ⟨π, hπ⟩
        hdπ)).prodMap (IsSubmersion.id (I := J))
  map_smul := map_smul π
  exists_smul_eq {q q'} h := by
    refine ⟨(q'.fst * q.fst⁻¹, 1), ?_, ext (by simp) (by simpa using congrArg snd h)⟩
    have h₁ : π q.fst = π q'.fst := congrArg fst h
    simp [MonoidHom.mem_ker, h₁]
  eq_one_of_smul_eq {p} hp q h := by
    have h₁ : p.2 = 1 := by simpa using congrArg Prod.snd (MonoidHom.mem_ker.1 hp)
    have h₂ := congrArg fst h
    rw [fst_smul, h₁, map_one, inv_one, mul_one, mul_eq_right] at h₂
    exact Prod.ext h₂ h₁
  properSMul_ker := by
    have : T2Space T := IT.t2Space_of_lieGroup ∞
    have : T2Space A := IA.t2Space_of_lieGroup ∞
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    exact properSMul_of_le_ker_snd
      (isClosed_singleton.preimage (hπ.continuous.prodMap continuous_id))
      fun p hp ↦ MonoidHom.mem_ker.2 <| by simpa using congrArg Prod.snd (MonoidHom.mem_ker.1 hp)

end Map

end Manifold

end AssociatedProd

end TauCeti
