/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linear extension of vertex data over a realization

A family `p : ι → E` of points of a real vector space, indexed by the vertices of an abstract
simplicial complex `K`, extends to the map `K.linearExtension p : |K| → E` sending a point with
barycentric coordinates `x` to the combination `∑ v, x v • p v`. It takes the value `p v` at the
vertex `v`, is linear in barycentric coordinates on every closed simplex, and is continuous as soon
as addition and real scalar multiplication on `E` are.

This is the common construction behind secant maps of maps out of a realization, where
`p = f ∘ vertex K`, and behind the comparison map from the realization of the vertex scheme of a
geometric complex to its ambient space, where `p` is the inclusion of the vertices.

An injective linear extension is affinely independent on every face: a nontrivial affine relation
among the values at the vertices of a face would move the barycenter of the face along a segment on
which the extension is constant. When the values are points of another realization `|L|`, they are
then linearly independent, since they lie on the hyperplane of coordinate sum `1`, and the
extension does not lower dimensions: its value at `x` has at least as many nonzero barycentric
coordinates as `x`. This applies to homeomorphisms of realizations which are linear on simplices,
such as the canonical homeomorphism of a subdivision.

## Main definitions

* `AbstractSimplicialComplex.linearExtension K p`: the extension of `p` linear in barycentric
  coordinates on every closed simplex.
* `AbstractSimplicialComplex.secantMap K f`: the secant map of `f : Realization K → E`, the
  linear extension of its values at the vertices.

## Main results

* `AbstractSimplicialComplex.linearExtension_vertex`: the extension takes the value `p v` at the
  vertex `v`.
* `AbstractSimplicialComplex.injOn_linearCombination_space`,
  `AbstractSimplicialComplex.injective_of_injective_linearExtension`: injectivity of the extension
  passes to the linear combination of `p` on the standard geometric complex and to `p` itself.
* `AbstractSimplicialComplex.linearExtension_faceInclusion`: on a closed simplex the extension is
  the combination of the values of `p` at its vertices.
* `AbstractSimplicialComplex.range_linearExtension_comp_faceInclusion`: the image of a closed
  simplex is the convex hull of the vertex data on that face.
* `AbstractSimplicialComplex.eq_linearExtension`: uniqueness from the formula on each closed face.
* `AbstractSimplicialComplex.continuous_linearExtension`: the extension is continuous.
* `AbstractSimplicialComplex.secantMap_linearExtension`: taking the secant map fixes linear
  extensions.
* `AbstractSimplicialComplex.eq_secantMap`: a map that is linear in barycentric coordinates on
  every closed simplex, with the same vertex values as `f`, is the secant map of `f`.
* `AbstractSimplicialComplex.secantMap_eq_self_iff`: a map is its own secant map exactly when it is
  linear in barycentric coordinates on every closed simplex.
* `AbstractSimplicialComplex.lineMap_secantMap_faceInclusion_eq_sum`: interpolating a map with its
  secant map by a cut-off gives a map linear on every closed simplex on which the cut-off is one.
* `AbstractSimplicialComplex.affineIndependent_of_injective_linearExtension`: an injective linear
  extension is affinely independent on every face.
* `AbstractSimplicialComplex.linearIndependent_of_injective_linearExtension`: with values in a
  realization, it is linearly independent on every face.
* `AbstractSimplicialComplex.card_support_le_card_support_linearExtension`: an injective linear
  extension into a realization does not lower the number of barycentric coordinates.

Naturality under simplicial maps is proved in
`TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (simplicial maps and their linear extensions).
-/

public section

noncomputable section

open Set Function Topology TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*} {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : AbstractSimplicialComplex ι)

/-- The extension of vertex data `p : ι → E` over the realization of `K`, sending a point with
barycentric coordinates `x` to the combination `∑ v, x v • p v`. -/
def linearExtension (p : ι → E) (x : Realization K) : E :=
  Finsupp.linearCombination ℝ p x.val

variable {K}

/-- The linear extension evaluates the barycentric coordinates as a linear combination of the
vertex data. -/
theorem linearExtension_apply (p : ι → E) (x : Realization K) :
    K.linearExtension p x = Finsupp.linearCombination ℝ p x.val :=
  (rfl)

/-- The linear extension takes the value `p v` at the vertex `v`. -/
@[simp]
theorem linearExtension_vertex (p : ι → E) (v : ι) : K.linearExtension p (vertex K v) = p v := by
  simp [linearExtension_apply]

/-- If the linear extension of `p` over `|K|` is injective, then so is the linear combination
of `p` on the underlying space of the standard geometric complex of `K`. -/
theorem injOn_linearCombination_space {p : ι → E} (hp : Injective (K.linearExtension p)) :
    InjOn (Finsupp.linearCombination ℝ p) K.standardGeometricComplex.space :=
  fun x hx y hy hxy => congrArg Subtype.val (hp (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) <| by
    rwa [linearExtension_apply, linearExtension_apply])

/-- If the linear extension of `p` over `|K|` is injective, then so is `p`. -/
theorem injective_of_injective_linearExtension {p : ι → E}
    (hp : Injective (K.linearExtension p)) : Injective p := fun v w hvw =>
  K.vertex_injective <| hp <| by rw [linearExtension_vertex, linearExtension_vertex, hvw]

/-- If the barycentric support of a point lies in a finite vertex set `σ`, the linear extension
at that point is the combination of the values of `p` at the vertices of `σ`. -/
theorem linearExtension_eq_sum_of_support_subset (p : ι → E) {σ : Finset ι} {x : Realization K}
    (hx : x.val.support ⊆ σ) : K.linearExtension p x = ∑ a : σ, x.val a • p a := by
  rw [linearExtension_apply, Finsupp.linearCombination_apply_of_mem_supported ℝ hx]
  exact (Finset.sum_coe_sort σ fun a => x.val a • p a).symm

/-- On a closed simplex `σ`, the linear extension is the combination of the values of `p` at the
vertices of `σ`, weighted by the barycentric coordinates. -/
theorem linearExtension_faceInclusion (p : ι → E) (σ : Face K) (x : StandardSimplex σ.val) :
    K.linearExtension p (faceInclusion K σ x) = ∑ a : σ.val, x.val a • p a := by
  have hx := (mem_range_faceInclusion_iff K σ _).mp (Set.mem_range_self x)
  rw [linearExtension_eq_sum_of_support_subset p hx, faceInclusion_val]

/-- The image of a closed simplex under the linear extension is the convex hull of the
vertex data on that face. -/
theorem range_linearExtension_comp_faceInclusion (p : ι → E) (σ : Face K) :
    range (K.linearExtension p ∘ faceInclusion K σ) =
      convexHull ℝ (range fun a : σ.val => p a) := by
  rw [← Finset.range_linearCombination_standardSimplex]
  exact congrArg range (funext fun x => by
    rw [comp_apply, linearExtension_faceInclusion, Fintype.linearCombination_apply])

/-- The linear extension of vertex data into a space with continuous addition and continuous real
scalar multiplication is continuous for the weak topology on the realization. -/
theorem continuous_linearExtension [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (p : ι → E) : Continuous (K.linearExtension p) := by
  refine continuous_iff_faceInclusion.mpr fun σ => ?_
  have hcoord (a : ι) : Continuous fun x : StandardSimplex σ.val => x.val a :=
    (continuous_apply a).comp continuous_induced_dom
  simp_rw [comp_def, linearExtension_faceInclusion]
  exact continuous_finsetSum _ fun a _ => (hcoord a).smul continuous_const

/-- A map with the prescribed barycentric formula on each closed face is the linear extension
of its vertex data. -/
theorem eq_linearExtension {p : ι → E} {g : Realization K → E}
    (hg : ∀ (σ : Face K) (x : StandardSimplex σ.val),
      g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • p a) :
    g = K.linearExtension p := by
  funext x
  obtain ⟨y, hy⟩ := mem_range_faceInclusion_carrier K x
  calc
    g x = g (faceInclusion K (carrier K x) y) := congrArg g hy.symm
    _ = K.linearExtension p (faceInclusion K (carrier K x) y) := by
      rw [hg, linearExtension_faceInclusion]
    _ = K.linearExtension p x := congrArg (K.linearExtension p) hy

variable (K)

/-- The secant map of `f : |K| → E`: the map which agrees with `f` at the vertices of `K` and is
linear in barycentric coordinates on every closed simplex, the linear extension of the values of
`f` at the vertices. -/
def secantMap (f : Realization K → E) (x : Realization K) : E :=
  K.linearExtension (fun v => f (vertex K v)) x

variable {K}

/-- The secant map evaluates a point of the realization as the combination, with its
barycentric coordinates as weights, of the values of `f` at the vertices. -/
theorem secantMap_apply (f : Realization K → E) (x : Realization K) :
    K.secantMap f x = x.val.sum fun v t => t • f (vertex K v) :=
  (linearExtension_apply _ x).trans (Finsupp.linearCombination_apply ℝ x.val)

/-- The secant map agrees with `f` at every vertex. -/
@[simp]
theorem secantMap_vertex (f : Realization K → E) (v : ι) :
    K.secantMap f (vertex K v) = f (vertex K v) :=
  linearExtension_vertex _ v

/-- On a closed simplex `σ`, the secant map is the combination of the values of `f` at the
vertices of `σ`, weighted by the barycentric coordinates. -/
theorem secantMap_faceInclusion (f : Realization K → E) (σ : Face K) (x : StandardSimplex σ.val) :
    K.secantMap f (faceInclusion K σ x) = ∑ a : σ.val, x.val a • f (vertex K a) :=
  linearExtension_faceInclusion _ σ x

/-- The secant map is continuous. -/
theorem continuous_secantMap [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (f : Realization K → E) : Continuous (K.secantMap f) :=
  continuous_linearExtension _

/-- The secant map of a linear extension is that extension. -/
@[simp]
theorem secantMap_linearExtension (p : ι → E) :
    K.secantMap (K.linearExtension p) = K.linearExtension p := by
  funext x
  simp only [secantMap, linearExtension_vertex]

/-- Taking secant maps is idempotent. -/
@[simp]
theorem secantMap_secantMap (f : Realization K → E) :
    K.secantMap (K.secantMap f) = K.secantMap f :=
  secantMap_linearExtension _

/-- **Uniqueness of secant maps.** A map that is linear in barycentric coordinates on every closed
simplex, and agrees with `f` at the vertices, is the secant map of `f`. -/
theorem eq_secantMap {f g : Realization K → E}
    (hg : ∀ (σ : Face K) (x : StandardSimplex σ.val),
      g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • g (vertex K a))
    (hfg : ∀ v : ι, g (vertex K v) = f (vertex K v)) :
    g = K.secantMap f :=
  eq_linearExtension fun σ x => by simp only [hg, hfg]

/-- A map is its own secant map exactly when it is linear in barycentric coordinates on every
closed simplex. -/
theorem secantMap_eq_self_iff {g : Realization K → E} :
    K.secantMap g = g ↔ ∀ (σ : Face K) (x : StandardSimplex σ.val),
      g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • g (vertex K a) :=
  ⟨fun h σ x => by
    conv_lhs => rw [← h]
    exact secantMap_faceInclusion g σ x,
   fun hg => (eq_secantMap hg fun _ => rfl).symm⟩

/-- Interpolating a map `f` with its secant map by a function `φ`, as
`AffineMap.lineMap (f x) (K.secantMap f x) (φ x)`, gives a map which is linear in barycentric
coordinates on every closed simplex on which `φ = 1`: there it is the secant map. -/
theorem lineMap_secantMap_faceInclusion_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : Realization K → E} {φ : Realization K → ℝ} (σ : Face K)
    (hφ : ∀ y ∈ range (faceInclusion K σ), φ y = 1) (x : StandardSimplex σ.val) :
    AffineMap.lineMap (f (faceInclusion K σ x)) (K.secantMap f (faceInclusion K σ x))
        (φ (faceInclusion K σ x)) =
      ∑ a : σ.val, x.val a •
        AffineMap.lineMap (f (vertex K a)) (K.secantMap f (vertex K a)) (φ (vertex K a)) := by
  have hv (a : σ.val) : φ (vertex K a) = 1 :=
    hφ _ ((mem_range_faceInclusion_iff K σ _).mpr (by simp))
  simp [hφ _ (mem_range_self x), hv, secantMap_faceInclusion]

/-! ### Injective linear extensions -/

section Injective

/-- Moving the barycenter of a face `σ` of `K` by a small nonzero multiple of a vector supported on
`σ` with coordinate sum `0` stays in `|K|`. -/
private theorem exists_ne_zero_faceBarycenter_add_smul_mem {σ : Finset ι} (hσ : σ ∈ K)
    {l : ι →₀ ℝ} (hl : l.support ⊆ σ) (hsum : ∑ v ∈ σ, l v = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ faceBarycenter K ⟨σ, hσ⟩ + t • l ∈ (standardGeometricComplex K).space := by
  classical
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = (σ.card : ℝ)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c :=
    hc_eq ▸ inv_pos.2 (Nat.cast_pos.2 (K.isRelLowerSet_faces.prop_of_mem hσ).card_pos)
  -- For small `t`, the coordinates `c + t l v` on `σ` stay positive.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v ∈ σ, 0 < c + t * l v :=
    (Filter.eventually_all_finset σ).2 fun v _ => ((continuous_const.add
      (continuous_id.mul continuous_const)).tendsto' 0 c (by simp)).eventually (lt_mem_nhds hc)
  obtain ⟨t, ht, ht₀⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  refine ⟨t, ht₀, mem_realization_iff.2 ⟨σ, hσ, ?_⟩⟩
  have hx (v : ι) : (faceBarycenter K ⟨σ, hσ⟩ + t • l) v = if v ∈ σ then c + t * l v else 0 := by
    split_ifs with hv
    · simp [hc_eq, hv]
    · simp [hv, Finsupp.notMem_support_iff.1 fun h => hv (hl h)]
  have hsupp : (faceBarycenter K ⟨σ, hσ⟩ + t • l).support ⊆ σ := fun v hv => by
    by_contra h
    exact Finsupp.mem_support_iff.1 hv (by simp [hx, h])
  rw [Finset.coe_image]
  refine mem_standardSimplex_iff.2 ⟨fun v => ?_, ?_, hsupp⟩
  · rw [hx]
    split_ifs with hv
    exacts [(ht v hv).le, le_rfl]
  · rw [Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => rfl]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
    exact sum_faceBarycenter_eq_one_of_subset K ⟨σ, hσ⟩ subset_rfl

/-- **An injective linear extension is affinely independent on faces.** If the linear extension
of `p` over `|K|` is injective, the values of `p` at the vertices of each face of `K` are affinely
independent: a nontrivial affine relation among them would move the barycenter of the face along a
segment of `|K|` on which the extension is constant. -/
theorem affineIndependent_of_injective_linearExtension {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ι → E} (hp : Injective (K.linearExtension p)) {σ : Finset ι} (hσ : σ ∈ K) :
    AffineIndependent ℝ fun v : σ => p v := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hwp
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hwp
  -- The weights as a vector `l` of `ι →₀ ℝ` supported on `σ`, with coordinate sum `0`, killed by
  -- the linear combination of `p`.
  set l : ι →₀ ℝ :=
    Finsupp.embDomain (Embedding.subtype (· ∈ σ)) (Finsupp.equivFunOnFinite.symm w) with hl_def
  have hl (v : σ) : l v = w v := by
    simpa using Finsupp.embDomain_apply_self (Embedding.subtype (· ∈ σ))
      (Finsupp.equivFunOnFinite.symm w) v
  have hlσ : l.support ⊆ σ := fun v hv => by
    rw [hl_def, Finsupp.support_embDomain] at hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hv
    exact u.property
  have hlp : Finsupp.linearCombination ℝ p l = 0 := by
    rw [Finsupp.linearCombination_apply, hl_def, Finsupp.sum_embDomain]
    simpa [Finsupp.sum_fintype] using hwp
  have hlsum : ∑ v ∈ σ, l v = 0 := by
    rw [← Finset.sum_coe_sort σ]
    simpa [hl] using hw
  -- The extension takes the same value at the barycenter of `σ` and at a point moved by `t • l`,
  -- so `t • l = 0`, hence `l = 0`.
  obtain ⟨t, ht₀, hmem⟩ := exists_ne_zero_faceBarycenter_add_smul_mem hσ hlσ hlsum
  have heq := congrArg Subtype.val (hp (a₁ := ⟨_, hmem⟩)
    (a₂ := ⟨_, mem_realization_iff.2 ⟨σ, hσ, faceBarycenter_mem K ⟨σ, hσ⟩⟩⟩) (by
      simp only [linearExtension_apply, map_add, map_smul, hlp, smul_zero, add_zero]))
  have hl0 : l = 0 := (smul_eq_zero.1 (add_eq_left.1 heq)).resolve_left ht₀
  intro v
  rw [← hl v, hl0, Finsupp.coe_zero, Pi.zero_apply]

variable {κ : Type*} {L : AbstractSimplicialComplex κ}

/-- **An injective linear extension into a realization is linearly independent on faces.** If the
linear extension over `|K|` of points `p v` of `|L|` is injective, the points `p v` at the vertices
of each face of `K` are linearly independent in `κ →₀ ℝ`: they are affinely independent, and they
lie on the affine hyperplane of coordinate sum `1`, which does not pass through `0`. -/
theorem linearIndependent_of_injective_linearExtension {p : ι → Realization L}
    (hp : Injective (K.linearExtension fun v => (p v : κ →₀ ℝ))) {σ : Finset ι} (hσ : σ ∈ K) :
    LinearIndependent ℝ fun v : σ => (p v : κ →₀ ℝ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- The coordinate sum is linear and equal to `1` at every point of `|L|`, so `∑ g = 0`.
  have hsum : ∑ v, g v = 0 := by
    have h := congrArg (Finsupp.linearCombination ℝ fun _ : κ => (1 : ℝ)) hg
    simpa [map_sum, Finsupp.linearCombination_apply, Realization.sum_eq_one] using h
  have h := (affineIndependent_iff_of_fintype ℝ _).1
    (affineIndependent_of_injective_linearExtension hp hσ) g hsum
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at h
  exact h hg

/-- If the linear extension over `|K|` of points `p v` of `|L|` takes the value `y` at `x`, the
support of `y` contains the support of each `p v` with `v` in the support of `x`: the barycentric
coordinates are nonnegative. -/
theorem support_subset_support_linearExtension (p : ι → Realization L) {x : Realization K} {v : ι}
    (hv : v ∈ x.val.support) :
    (p v : κ →₀ ℝ).support ⊆ (K.linearExtension (fun v => (p v : κ →₀ ℝ)) x).support := by
  intro u hu
  rw [Finsupp.mem_support_iff] at hu ⊢
  have hle : x.val v * (p v : κ →₀ ℝ) u ≤
      ∑ w ∈ x.val.support, x.val w * (p w : κ →₀ ℝ) u :=
    Finset.single_le_sum (f := fun w => x.val w * (p w : κ →₀ ℝ) u)
      (fun w _ => mul_nonneg (Realization.nonneg K x w) (Realization.nonneg L (p w) u)) hv
  have hpos : 0 < x.val v * (p v : κ →₀ ℝ) u :=
    mul_pos (Realization.pos_of_mem_support K x hv)
      ((Realization.nonneg L (p v) u).lt_of_ne' hu)
  rw [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact (hpos.trans_le hle).ne'

/-- **An injective linear extension does not lower dimensions.** If the linear extension over
`|K|` of points of `|L|` is injective, the support of its value at `x` has at least as many
elements as the support of `x`: the images of the vertices of the carrier of `x` are linearly
independent vectors supported on the support of the value. -/
theorem card_support_le_card_support_linearExtension {p : ι → Realization L}
    (hp : Injective (K.linearExtension fun v => (p v : κ →₀ ℝ))) (x : Realization K) :
    x.val.support.card ≤ (K.linearExtension (fun v => (p v : κ →₀ ℝ)) x).support.card := by
  classical
  set T := (K.linearExtension (fun v => (p v : κ →₀ ℝ)) x).support
  -- Restricting the images of the vertices of the carrier to coordinates in `T` keeps them
  -- linearly independent, since they are supported in `T`.
  let r : (κ →₀ ℝ) →ₗ[ℝ] (T → ℝ) := (LinearMap.funLeft ℝ ℝ ((↑) : T → κ)).comp Finsupp.lcoeFun
  have hli : LinearIndependent ℝ (r ∘ fun v : x.val.support => (p v : κ →₀ ℝ)) :=
    (linearIndependent_of_injective_linearExtension hp (support_mem K x)).map (by
      rw [Submodule.disjoint_def]
      intro f hf hrf
      have hfT : (f.support : Set κ) ⊆ T := by
        refine (Finsupp.mem_supported ℝ f).1 ((Submodule.span_le.2 ?_) hf)
        rintro _ ⟨v, rfl⟩
        exact (Finsupp.mem_supported ℝ _).2
          (Finset.coe_subset.2 (support_subset_support_linearExtension p v.property))
      ext u
      by_cases hu : u ∈ T
      · exact congrFun (LinearMap.mem_ker.1 hrf) ⟨u, hu⟩
      · exact Finsupp.notMem_support_iff.1 fun h => hu (hfT h))
  simpa using LinearIndependent.fintype_card_le_finrank hli

end Injective

end AbstractSimplicialComplex
