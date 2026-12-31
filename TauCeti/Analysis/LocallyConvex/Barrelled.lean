/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.OpenMapping.FSpace
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Quasi-barrelled spaces, equicontinuity, and separately continuous bilinear maps

A topological vector space `E` over `𝕜` is *quasi-barrelled* (`TauCeti.QuasiBarrelledSpace`) if
every lower semicontinuous `𝕜`-seminorm bounded above on every von Neumann bounded set is
continuous; every barrelled space is quasi-barrelled
(`TauCeti.QuasiBarrelledSpace.of_barrelledSpace`).
On a quasi-barrelled space `E`, every von Neumann bounded set of continuous semilinear maps into a
polynormable space `F` is uniformly equicontinuous (`Bornology.IsVonNBounded.uniformEquicontinuous`)
and hence equicontinuous (`Bornology.IsVonNBounded.equicontinuous`). On a barrelled space, every
von Neumann bounded subset of the weak-star dual is equicontinuous
(`Bornology.IsVonNBounded.equicontinuous_weakDual`).

Similarly, a family of continuous semilinear maps `T x : E → F` indexed by a locally compact space,
with `x ↦ T x v` continuous for every `v`, is continuous jointly in `x` and `v`
(`ContinuousLinearMap.continuous_uncurry_of_barrelledSpace`), since it is equicontinuous over
compact sets of parameters.

A bilinear map `B : E × F → G` that is continuous in each variable separately need not be jointly
continuous. It is when `E` is barrelled and both `E` and `F` are first countable, for instance
when `E` and `F` are Fréchet spaces (`LinearMap.continuous_uncurry_of_barrelledSpace`), and
between Fréchet spaces when `g (B x y)` is separately continuous for one injective continuous map
`g` into a Hausdorff space (`LinearMap.continuous_uncurry_of_injective`). Without first
countability, a separately continuous bilinear map `B : E × F → G` with `E` barrelled is still
**hypocontinuous**: `x ↦ B(x, ·)` is continuous from `E` to `F →L[𝕜] G` with the topology of
uniform convergence on bounded sets (`LinearMap.continuous_of_barrelledSpace`).

## Main results

* `TauCeti.QuasiBarrelledSpace`, `TauCeti.QuasiBarrelledSpace.of_barrelledSpace`: quasi-barrelled
  topological vector spaces, generalizing `BarrelledSpace`.
* `Seminorm.continuous_of_lowerSemicontinuous_of_bddAbove`, `Seminorm.continuous_iSup_of_bddAbove`:
  continuity of lower semicontinuous seminorms and pointwise bounded suprema on quasi-barrelled
  spaces.
* `Bornology.IsVonNBounded.uniformEquicontinuous`, `Bornology.IsVonNBounded.equicontinuous`: von
  Neumann bounded families of continuous semilinear maps out of a quasi-barrelled space into a
  polynormable space are uniformly equicontinuous and equicontinuous.
* `Bornology.IsVonNBounded.equicontinuous_weakDual`: on a barrelled space, every von Neumann
  bounded subset of the weak-star dual is equicontinuous.
* `ContinuousLinearMap.continuous_uncurry_of_barrelledSpace`: a pointwise continuous family of
  continuous semilinear maps from a barrelled space into a polynormable space, indexed by a weakly
  locally compact space, is jointly continuous.
* `LinearMap.continuous_uncurry_of_barrelledSpace`: a separately continuous bilinear map on the
  product of a first countable barrelled space and a first countable space is continuous.
* `LinearMap.continuous_uncurry_of_injective`: a bilinear map `B` between Fréchet spaces is
  continuous as soon as `g (B x y)` is continuous in `x` and in `y`, for one injective continuous
  map `g` into a Hausdorff space.
* `LinearMap.continuous_of_barrelledSpace`: a separately continuous bilinear map on the
  product of a barrelled space and a topological vector space, with values in a locally convex
  (polynormable) space, is hypocontinuous.

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter III, §4, no. 2, and §5, no. 3, Proposition 6
  and Corollary 1.
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Theorem 34.1 and
  Corollary 1.
-/

public section

open Filter Topology Uniformity

namespace TauCeti

/-- A topological vector space `E` over `𝕜` is **quasi-barrelled** if every lower semicontinuous
`𝕜`-seminorm on `E` that is bounded above on every von Neumann bounded set is continuous. -/
class QuasiBarrelledSpace (𝕜 E : Type*) [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every lower semicontinuous seminorm bounded above on every von Neumann bounded set is
  continuous. -/
  continuous_of_lowerSemicontinuous_of_bddAbove :
    ∀ p : Seminorm 𝕜 E, LowerSemicontinuous p →
      (∀ s : Set E, Bornology.IsVonNBounded 𝕜 s → BddAbove (p '' s)) → Continuous p

/-- Every barrelled space is quasi-barrelled. -/
instance QuasiBarrelledSpace.of_barrelledSpace {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E]
    [SMul 𝕜 E] [TopologicalSpace E] [BarrelledSpace 𝕜 E] : QuasiBarrelledSpace 𝕜 E where
  continuous_of_lowerSemicontinuous_of_bddAbove p hp _ :=
    p.continuous_of_lowerSemicontinuous hp

end TauCeti

namespace Seminorm

/-- In a quasi-barrelled space, a lower semicontinuous seminorm bounded above on every von Neumann
bounded set is continuous. -/
theorem continuous_of_lowerSemicontinuous_of_bddAbove {𝕜 E : Type*} [SeminormedRing 𝕜]
    [AddGroup E] [SMul 𝕜 E] [TopologicalSpace E] [TauCeti.QuasiBarrelledSpace 𝕜 E]
    (p : Seminorm 𝕜 E) (hp : LowerSemicontinuous p)
    (hbdd : ∀ s : Set E, Bornology.IsVonNBounded 𝕜 s → BddAbove (p '' s)) : Continuous p :=
  TauCeti.QuasiBarrelledSpace.continuous_of_lowerSemicontinuous_of_bddAbove p hp hbdd

/-- In a quasi-barrelled space, the supremum of a pointwise bounded family of continuous seminorms
is continuous whenever it is bounded above on every von Neumann bounded set. -/
theorem continuous_iSup_of_bddAbove {ι : Sort*} {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [TauCeti.QuasiBarrelledSpace 𝕜 E] (p : ι → Seminorm 𝕜 E)
    (hp : ∀ i, Continuous (p i)) (bdd : BddAbove (Set.range p))
    (hbdd : ∀ s : Set E, Bornology.IsVonNBounded 𝕜 s → BddAbove ((⨆ i, p i) '' s)) :
    Continuous (⨆ i, p i) := by
  rw [← Seminorm.coe_iSup_eq bdd]
  refine Seminorm.continuous_of_lowerSemicontinuous_of_bddAbove _ ?_ ?_
  · rw [Seminorm.coe_iSup_eq bdd, show (⨆ i, (p i : E → ℝ)) = fun x ↦ ⨆ i, p i x from
      funext fun _ ↦ iSup_apply]
    exact lowerSemicontinuous_ciSup (Seminorm.bddAbove_range_iff.mp bdd)
      fun i ↦ (hp i).lowerSemicontinuous
  · intro s hs
    simpa only [Seminorm.coe_iSup_eq bdd] using hbdd s hs

end Seminorm

namespace Bornology

section Uniform

private lemma bddAbove_comp_of_isVonNBounded {𝕜₁ 𝕜₂ E F : Type*} [NormedField 𝕜₁]
    [NontriviallyNormedField 𝕜₂] {σ₁₂ : 𝕜₁ →+* 𝕜₂}
    [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜₂ F] {S : Set (E →SL[σ₁₂] F)} (hS : IsVonNBounded 𝕜₂ S)
    {q : Seminorm 𝕜₂ F} (hq : Continuous q) {s : Set E} (hs : IsVonNBounded 𝕜₁ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : S, ∀ x ∈ s, q (f.val x) ≤ C := by
  have himg : IsVonNBounded 𝕜₂ (Set.image2 (fun f x ↦ f x) S s) :=
    ContinuousLinearMap.isVonNBounded_image2_apply hS hs
  obtain ⟨C, hC⟩ := himg.bddAbove_image_seminorm hq
  refine ⟨max C 0, le_max_right C 0, fun f x hx ↦ ?_⟩
  exact (hC ⟨f.val x, ⟨f.val, f.property, x, hx, rfl⟩, rfl⟩).trans (le_max_left C 0)

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NormedField 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ₁₂]
  [AddCommGroup E] [Module 𝕜₁ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜₁ E]
  [TauCeti.QuasiBarrelledSpace 𝕜₁ E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F] [PolynormableSpace 𝕜₂ F]

/-- Every von Neumann bounded set of continuous semilinear maps from a quasi-barrelled space into
a polynormable space is uniformly equicontinuous. -/
protected theorem IsVonNBounded.uniformEquicontinuous {S : Set (E →SL[σ₁₂] F)}
    (hS : IsVonNBounded 𝕜₂ S) : UniformEquicontinuous fun f : S ↦ (f.val : E → F) := by
  let _ : NontriviallyNormedField 𝕜₂ :=
    { ‹NormedField 𝕜₂› with
      non_trivial :=
        let ⟨c, hc⟩ := NontriviallyNormedField.non_trivial (α := 𝕜₁)
        ⟨σ₁₂ c, by rwa [RingHomIsometric.norm_map]⟩ }
  have hF := PolynormableSpace.withSeminorms 𝕜₂ F
  refine (hF.uniformEquicontinuous_iff_bddAbove_and_continuous_iSup
    (fun f : S ↦ f.val.toLinearMap)).2 fun q ↦ ?_
  have hbdd_pt : BddAbove (Set.range fun f : S ↦ q.val.comp f.val.toLinearMap) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    obtain ⟨C, _, hC⟩ := bddAbove_comp_of_isVonNBounded hS q.property (isVonNBounded_singleton x)
    exact ⟨C, Set.forall_mem_range.2 fun f ↦ hC f x (Set.mem_singleton x)⟩
  refine ⟨hbdd_pt, Seminorm.continuous_iSup_of_bddAbove _
    (fun f ↦ q.property.comp f.val.continuous) hbdd_pt fun s hs ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := bddAbove_comp_of_isVonNBounded hS q.property hs
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [iSup_apply]
  exact Real.iSup_le (fun f ↦ hC f x hx) hC0

end Uniform

section Topological

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NormedField 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ₁₂]
  [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜₁ E] [TauCeti.QuasiBarrelledSpace 𝕜₁ E]
  [AddCommGroup F] [Module 𝕜₂ F] [UniformSpace F] [IsUniformAddGroup F] [PolynormableSpace 𝕜₂ F]

/-- Every von Neumann bounded set of continuous semilinear maps from a quasi-barrelled topological
vector space into a uniformly topologized polynormable space is equicontinuous. -/
protected theorem IsVonNBounded.equicontinuous {S : Set (E →SL[σ₁₂] F)}
    (hS : IsVonNBounded 𝕜₂ S) : Equicontinuous fun f : S ↦ (f.val : E → F) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact hS.uniformEquicontinuous.equicontinuous

end Topological

section WeakDual

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]

/-- **Banach–Steinhaus theorem for functionals.** On a barrelled space, every bounded subset of the
weak-star dual is equicontinuous. -/
theorem IsVonNBounded.equicontinuous_weakDual {s : Set (WeakDual 𝕜 E)} (hs : IsVonNBounded 𝕜 s) :
    Equicontinuous fun f : s ↦ ((f : WeakDual 𝕜 E) : E → 𝕜) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have H := (PolynormableSpace.banach_steinhaus
    (𝓕 := fun f : s ↦ WeakDual.toStrongDual (f : WeakDual 𝕜 E)) fun x ↦ ?_).equicontinuous
  · simpa only [Function.comp_def, WeakDual.coe_toStrongDual] using H
  -- Evaluation at `x` is continuous on the weak-star dual, so it maps `s` to a bounded set.
  simpa only [Set.image_eq_range, LinearMap.IsWeak.eval_apply_apply, WeakDual.pairing_apply_apply,
    WeakDual.toStrongDual_apply] using hs.image (LinearMap.IsWeak.eval (WeakDual.pairing 𝕜 E) x)

end WeakDual

end Bornology

section Family

variable {𝕜₁ 𝕜₂ E F X : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ₁₂]
  [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜₁ E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [PolynormableSpace 𝕜₂ F]
  [TopologicalSpace X]

/-- **Pointwise continuous families of operators on barrelled spaces are jointly continuous.** Let
`T x : E → F`, for `x` in a weakly locally compact space `X`, be continuous semilinear maps from a
barrelled space into a polynormable space. If `x ↦ T x v` is continuous for every `v`, then `(x, v)
↦ T x v` is continuous: over a compact set of parameters the operators are pointwise bounded, hence
equicontinuous. -/
theorem ContinuousLinearMap.continuous_uncurry_of_barrelledSpace [WeaklyLocallyCompactSpace X]
    [BarrelledSpace 𝕜₁ E] {T : X → E →SL[σ₁₂] F} (hT : ∀ v, Continuous fun x ↦ T x v) :
    Continuous fun p : X × E ↦ T p.1 p.2 := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsTopologicalAddGroup F := (PolynormableSpace.withSeminorms 𝕜₂ F).isTopologicalAddGroup
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have : ContinuousSMul 𝕜₂ F := (PolynormableSpace.withSeminorms 𝕜₂ F).continuousSMul
  refine continuous_iff_continuousAt.2 fun ⟨x, v⟩ ↦ ?_
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  have he : UniformEquicontinuous ((↑) ∘ fun y : K ↦ T y) :=
    PolynormableSpace.banach_steinhaus fun w ↦ by
      simpa only [Set.image_eq_range] using
        (hK.image (hT w)).isVonNBounded 𝕜₂
  exact (he.equicontinuous.continuousOn_uncurry (F := fun y w ↦ T y w)
    fun w ↦ (hT w).continuousOn).continuousAt (prod_mem_nhds hKx Filter.univ_mem)

end Family

section FirstCountable

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [BarrelledSpace 𝕜 E] [FirstCountableTopology E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [FirstCountableTopology F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G] [PolynormableSpace 𝕜 G]

namespace LinearMap

/-- **Separately continuous bilinear maps on barrelled spaces are continuous.** A bilinear map
`B : E × F → G` into a locally convex space, continuous in each variable, is jointly continuous
when `E` is barrelled and `E` and `F` are first countable, for instance when both are Fréchet
spaces. -/
theorem continuous_uncurry_of_barrelledSpace (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (h₁ : ∀ y, Continuous fun x ↦ B x y) (h₂ : ∀ x, Continuous (B x)) :
    Continuous fun z : E × F ↦ B z.1 z.2 := by
  -- Continuity at the origin, along sequences.
  have h₀ : Tendsto (fun z : E × F ↦ B z.1 z.2) (𝓝 0) (𝓝 0) := by
    refine tendsto_iff_seq_tendsto.2 fun u hu ↦ ?_
    have hu₁ : Tendsto (fun m ↦ (u m).1) atTop (𝓝 0) := (continuous_fst.tendsto 0).comp hu
    have hu₂ : Tendsto (fun m ↦ (u m).2) atTop (𝓝 0) := (continuous_snd.tendsto 0).comp hu
    -- The continuous linear maps `B(·, yₘ)` tend to zero pointwise, hence are equicontinuous.
    let T : ℕ → E →L[𝕜] G := fun m ↦ ⟨B.flip (u m).2, h₁ (u m).2⟩
    have hT_apply (m : ℕ) (x : E) : T m x = B x (u m).2 := rfl
    have hT : UniformEquicontinuous ((↑) ∘ T) := PolynormableSpace.banach_steinhaus fun x ↦ by
      have : Tendsto (fun m ↦ B x (u m).2) atTop (𝓝 0) := by
        simpa [Function.comp_def] using ((h₂ x).tendsto 0).comp hu₂
      exact this.isVonNBounded_range 𝕜
    rw [nhds_eq_comap_uniformity, tendsto_comap_iff]
    refine fun V hV ↦ (hu₁.eventually (hT.equicontinuous 0 V hV)).mono fun m hm ↦ ?_
    simpa [hT_apply] using hm m
  refine continuous_of_continuousAt_zero₂ (toAddMonoidHom'.comp B.toAddMonoidHom)
    ?_ (fun x ↦ (h₂ x).continuousAt) (fun y ↦ (h₁ y).continuousAt)
  rw [ContinuousAt]
  convert h₀ using 2 <;> simp

end LinearMap

end FirstCountable

section Frechet

variable {𝕜 E F G X : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [FirstCountableTopology E] [T0Space E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [FirstCountableTopology F] [T0Space F] [ContinuousSMul 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G] [CompleteSpace G]
  [FirstCountableTopology G] [PolynormableSpace 𝕜 G] [TopologicalSpace X] [T2Space X]

/-- **Joint continuity of bilinear maps, tested through an injective continuous map.** Let
`B : E × F → G` be a bilinear map between Fréchet spaces (`E` and `F` need not be locally convex)
and `g : G → X` an injective continuous map into a Hausdorff space. If `g (B x y)` is continuous in
`x` and in `y` separately, then `B` is jointly continuous: it is separately continuous by the closed
graph theorem (`LinearMap.continuous_of_injective_comp_eq`), and `E` is barrelled. -/
theorem LinearMap.continuous_uncurry_of_injective (B : E →ₗ[𝕜] F →ₗ[𝕜] G) {g : G → X}
    (hg : Continuous g) (hg_inj : Function.Injective g) (h₁ : ∀ y, Continuous fun x ↦ g (B x y))
    (h₂ : ∀ x, Continuous fun y ↦ g (B x y)) : Continuous fun z : E × F ↦ B z.1 z.2 := by
  have : BaireSpace E := TauCeti.baireSpace_of_complete_isUniformAddGroup
  exact B.continuous_uncurry_of_barrelledSpace
    (fun y ↦ (B.flip y).continuous_of_injective_comp_eq (h₁ y) hg hg_inj fun _ ↦ rfl)
    fun x ↦ (B x).continuous_of_injective_comp_eq (h₂ x) hg hg_inj fun _ ↦ rfl

end Frechet

section Hypocontinuity

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [PolynormableSpace 𝕜 G]

namespace LinearMap

/-- **Separately continuous bilinear maps on a barrelled space are hypocontinuous.** Let
`B : E × F → G` be bilinear into a locally convex space, continuous in each variable, with `E`
barrelled. In curried form, `x ↦ B(x, ·)` is then continuous from `E` to `F →L[𝕜] G` with the
topology of uniform convergence on bounded sets: `B(x, y) → 0` uniformly in `y` in each bounded set
as `x → 0`. Compare `ContinuousLinearMap.continuous_of_continuous_uncurry`, which assumes joint
continuity of `B` instead of barrelledness of `E`. -/
theorem continuous_of_barrelledSpace (B : E →ₗ[𝕜] F →L[𝕜] G)
    (hB : ∀ y, Continuous fun x ↦ B x y) : Continuous B := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have _ : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  refine continuous_of_continuousAt_zero B.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  refine (ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff).2
    fun ⟨S, U⟩ ⟨hS, hU⟩ ↦ ?_
  -- The maps `B(·, y)`, `y ∈ S`, are pointwise bounded: `y ↦ B(x, y)` is continuous and linear,
  -- so it maps the bounded set `S` to a bounded set. Hence they are equicontinuous.
  let T : S → E →L[𝕜] G := fun y ↦
    { toFun x := B x y
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      cont := hB y }
  have hT : UniformEquicontinuous ((↑) ∘ T) := PolynormableSpace.banach_steinhaus fun x ↦
    (hS.image (B x)).subset (Set.range_subset_iff.2 fun y ↦ Set.mem_image_of_mem (B x) y.property)
  -- Equicontinuity at `0` is the uniform smallness of `B(x, y)` for `y ∈ S`.
  have hU' : {p : G × G | p.2 - p.1 ∈ U} ∈ 𝓤 G := by
    rw [uniformity_eq_comap_nhds_zero G]
    exact ⟨U, hU, fun _ h ↦ h⟩
  filter_upwards [hT.equicontinuous 0 _ hU'] with x hx y hy
  simpa [T] using hx ⟨y, hy⟩

end LinearMap

end Hypocontinuity
