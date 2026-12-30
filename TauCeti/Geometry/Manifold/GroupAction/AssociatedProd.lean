/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.OrbitSubmersion

import TauCeti.Geometry.Lie.Submersion
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# The product whose quotient is an associated bundle

Let `θ : A → G` be a homomorphism of groups and let `A` act on `S`. The associated bundle `G ×_A S`
is the quotient of `G × S` by the action `a • (h, y) = (h θ(a)⁻¹, a • y)` of `A`. This action
commutes with left multiplication by `G` on the first factor, so the product `G × A` acts by
`(g, a) • (h, y) = (g h θ(a)⁻¹, a • y)`. The type `TauCeti.AssociatedProd θ S` is `G × S` with this
action. It has its own name because `G × A` may also act on `G × S` factor by factor. For a subgroup
`K` of `G`, the associated bundle itself is `TauCeti.BalancedProduct K K.RightTranslation S`.

If `G` and `A` are Lie groups and `S` is a manifold on which `A` acts smoothly, the action of
`G × A` is smooth, and it is proper if `A` is compact. A homomorphism `π : G → T` of Lie groups
which is a surjective submersion induces an orbit submersion (`TauCeti.IsOrbitSubmersion`) from the
product for `θ` to the product for `π ∘ θ`, along `π × id : G × A → T × A`. This allows one to
replace the group `G` by its quotient `T` while keeping the fibre `S` and the group `A`.

## Main definitions

* `TauCeti.AssociatedProd`: the product `G × S` with the action of `G × A`.
* `TauCeti.AssociatedProd.map`: the map `G × S → T × S` induced by a homomorphism `G → T`.

## Main results

* `TauCeti.AssociatedProd.properSMul`: the action is proper if `A` is compact.
* `TauCeti.AssociatedProd.contMDiffSMul`: the action is smooth.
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
theorem surjective_map (hπ : Surjective π) :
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

theorem smul_mk (g h : G) (a : A) (y : S) :
    (g, a) • mk θ h y = mk θ (g * h * (θ a)⁻¹) (a • y) :=
  (rfl)

instance : MulAction (G × A) (AssociatedProd θ S) where
  one_smul q := by ext <;> simp
  mul_smul p p' q := by ext <;> simp [mul_assoc, mul_smul]

end AssociatedProd

end Action

/-! ### Topology and smooth structure -/

namespace AssociatedProd

section Topology

variable {G A S : Type*} [Group G] [Group A] {θ : A →* G} [TopologicalSpace G]
  [TopologicalSpace S]

instance : TopologicalSpace (AssociatedProd θ S) := inferInstanceAs (TopologicalSpace (G × S))

/-- **The action of `G × A` is proper** when `A` is compact: the action of `G` on itself is. -/
theorem properSMul [IsTopologicalGroup G] [T2Space G] [TopologicalSpace A] [CompactSpace A]
    [T2Space S] [MulAction A S] [ContinuousSMul A S] (hθ : Continuous θ) :
    ProperSMul (G × A) (AssociatedProd θ S) := by
  have : T2Space (AssociatedProd θ S) := inferInstanceAs (T2Space (G × S))
  have hfst : Continuous (fst : AssociatedProd θ S → G) := continuous_fst
  have hsnd : Continuous (snd : AssociatedProd θ S → S) := continuous_snd
  have hsmul : ContinuousSMul (G × A) (AssociatedProd θ S) :=
    ⟨(((continuous_fst.fst).mul (hfst.comp continuous_snd)).mul
      (hθ.comp continuous_fst.snd).inv).prodMk ((continuous_fst.snd).smul
        (hsnd.comp continuous_snd))⟩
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
  [FiniteDimensional ℝ ES] [IsManifold J ∞ S] [J.Boundaryless] [MulAction A S]

/-- **Quotients of the group factor.** Let `A` be compact and let `π : G → T` be a homomorphism of
Lie groups which is a surjective submersion. The induced map `G × S → T × S` is an orbit submersion
along `π × id : G × A → T × A`: its fibres are the orbits of the kernel of `π`, which acts freely
and properly by left multiplication on the group factor. -/
theorem isOrbitSubmersion_map [LieGroup IA ∞ A] [CompactSpace A] [T2Space S]
    [ContinuousSMul A S] {θ : A →* G} (hθ : Continuous θ) {π : G →* T} (hπ : ContMDiff I IT ∞ π)
    (hπs : Surjective π) (hdπ : Surjective (π.groupLieAlgebraMap I IT)) :
    IsOrbitSubmersion (I.prod IA) (IT.prod IA) (I.prod J) (IT.prod J)
      (π.prodMap (MonoidHom.id A)) (map π : AssociatedProd θ S → AssociatedProd (π.comp θ) S) where
  contMDiff_hom := hπ.prodMap contMDiff_id
  surjective_hom := hπs.prodMap surjective_id
  surjective_groupLieAlgebraMap := by
    rintro ⟨η, α⟩
    obtain ⟨ξ, rfl⟩ := hdπ η
    have hd := mfderiv_prodMap (p := ((1 : G), (1 : A))) (hπ.mdifferentiableAt (by simp))
      (mdifferentiableAt_id (I := IA))
    refine ⟨(ξ, α), (MonoidHom.groupLieAlgebraMap_apply _ _ _).trans
      ((DFunLike.congr_fun hd (ξ, α)).trans (Prod.ext (π.groupLieAlgebraMap_apply I ξ).symm ?_))⟩
    exact DFunLike.congr_fun (mfderiv_id (I := IA) (x := (1 : A))) α
  isSubmersion := by
    refine ((hπ.prodMap contMDiff_id).isSubmersionOfComplement_of_surjective_mfderiv (by simp)
      fun q ↦ ?_).isSubmersion
    rw [mfderiv_prodMap (hπ.mdifferentiableAt (by simp)) mdifferentiableAt_id]
    exact Surjective.prodMap
      (ContMDiffMonoidMorphism.surjective_mfderiv_of_surjective_groupLieAlgebraMap ⟨π, hπ⟩ hdπ q.1)
      (by rw [mfderiv_id]; exact surjective_id)
  map_smul p q := by
    ext <;> simp
  exists_smul_eq {q q'} h := by
    refine ⟨(q'.fst * q.fst⁻¹, 1), ?_, ext (by simp) (by simpa using congrArg snd h)⟩
    have h₁ : π q.fst = π q'.fst := congrArg fst h
    simp [MonoidHom.mem_ker, h₁]
  eq_one_of_smul_eq {p} hp q h := by
    have h₁ : p.2 = 1 := congrArg Prod.snd (MonoidHom.mem_ker.1 hp)
    have h₂ := congrArg fst h
    rw [fst_smul, h₁, map_one, inv_one, mul_one, mul_eq_right] at h₂
    exact Prod.ext h₂ h₁
  properSMul_ker := by
    have : T2Space G := I.t2Space_of_lieGroup ∞
    have : T2Space T := IT.t2Space_of_lieGroup ∞
    have : T2Space A := IA.t2Space_of_lieGroup ∞
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have := properSMul (S := S) hθ
    have : IsClosed ((π.prodMap (MonoidHom.id A)).ker : Set (G × A)) :=
      isClosed_singleton.preimage (hπ.continuous.prodMap continuous_id)
    infer_instance

end Map

end Manifold

end AssociatedProd

end TauCeti
