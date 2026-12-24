/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.PathSpace.Moore.Pullback
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv

/-!
# The homology of the loop space from a cover by two contractible open sets

Let `f : Y → X` be a weak homotopy equivalence, `b` a point of `X` and `Y = U ∪ V` a cover by two
contractible open sets. Let `σ` and `τ` be continuous families of Moore paths from `b` to the
points `f y`, for `y ∈ U` and for `y ∈ V`. Over the intersection they differ by the **clutching
loops** `l y = σ y ⋆ (τ y)⁻¹`, a map `l : U ∩ V → Ω_b X`. For every ring `k` and every `n`, the map

`Hₙ₊₁((U ∩ V) × Ω_b X; k) → Hₙ₊₁(Ω_b X; k) × Hₙ₊₁(Ω_b X; k)`

induced by the projection `(y, ω) ↦ ω` and by the multiplication `(y, ω) ↦ ω * l y` is bijective
(`TauCeti.MoorePathPullback.bijective_singularHomologyMap_snd_prod_mul`).

This is the Mayer–Vietoris sequence of the pullback `E` along `f` of the based path fibration
`P_b X → X`, for the open cover of `E` by the preimages of `U` and `V`. Since `f` is a weak
homotopy equivalence and `P_b X` is contractible, `E` has no reduced homology. The families `σ` and
`τ` trivialize `E` over `U` and `V`, and give homotopy equivalences of both preimages with the loop
space. Reading the preimage of `U ∩ V` through `σ`, the two inclusions become the projection and
the multiplication by the clutching loops.

The main application is `X = ΣW` the reduced suspension of a space and `Y = SW` its unreduced
suspension, covered by its two open cones; the clutching loops are then the meridians. This is the
computation of the homology of `ΩΣW` of Bott and Samelson
(`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.BottSamelson`).

## Main results

* `TauCeti.MoorePathPullback.isWeakHomotopyEquivalence_toMoorePathFrom`: the pullback of the path
  fibration along a weak homotopy equivalence is weakly equivalent to the path space.
* `TauCeti.MoorePathPullback.bijective_singularHomologyMap_snd_prod_mul`: the theorem above.

## References

* R. Bott, H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory ContinuousMap Function Limits Set

universe w

namespace TauCeti.MoorePathPullback

section Transition

variable {D X : Type*} [TopologicalSpace D] [TopologicalSpace X] {f : C(D, X)} {b : X}
  {S T : Set D} (hST : S ⊆ T) [ContractibleSpace T] (τ : C(T, MoorePath X))
  (hτ₀ : ∀ d, (τ d).source = b) (hτ₁ : ∀ d, (τ d).target = f.restrict T d)
  (σ : C(S, MoorePath X)) (hσ₀ : ∀ d, (σ d).source = b) (hσ₁ : ∀ d, (σ d).target = f.restrict S d)

/-- Trivializing the pullback over `S` with `σ`, and then reading it in the loop space with a
family `τ` over a larger contractible subset, is multiplication by the loops `σ d ⋆ (τ d)⁻¹`. -/
private theorem preimageLoopHomotopyEquiv_comp (l : C(S, MooreLoopSpace X b))
    (hl : ∀ d, (l d).toMoorePath = (σ d).trans (τ ⟨d, hST d.property⟩).symm
      (by simp [hσ₁, hτ₁])) :
    (preimageLoopHomotopyEquiv τ hτ₀ hτ₁).toFun.comp
        ((ContinuousMap.inclusion (preimage_mono hST)).comp
          (preimageHomotopyEquiv σ hσ₀ hσ₁).toFun) =
      ⟨fun z ↦ z.2 * l z.1, by fun_prop⟩ := by
  ext z : 1
  refine MooreLoopSpace.ext ((toMoorePath_preimageLoopHomotopyEquiv τ hτ₀ hτ₁ _).trans ?_)
  simpa [hl] using MoorePath.trans_assoc ..

/-- Trivializing the pullback over `S`, and then reading it in the loop space, both with the same
family over a larger contractible subset, is homotopic to the projection. -/
private theorem preimageLoopHomotopyEquiv_comp_homotopic_snd
    (h : ∀ d, σ d = τ ⟨d, hST d.property⟩) :
    ((preimageLoopHomotopyEquiv τ hτ₀ hτ₁).toFun.comp
      ((ContinuousMap.inclusion (preimage_mono hST)).comp
        (preimageHomotopyEquiv σ hσ₀ hσ₁).toFun)).Homotopic ContinuousMap.snd := by
  have key : (preimageLoopHomotopyEquiv τ hτ₀ hτ₁).toFun.comp
      ((ContinuousMap.inclusion (preimage_mono hST)).comp
        (preimageHomotopyEquiv σ hσ₀ hσ₁).toFun) =
      ContinuousMap.snd.comp ((trivializationInverse σ hσ₀ hσ₁).comp
        (trivializationMap σ hσ₀ hσ₁)) := by
    ext z : 1
    refine MooreLoopSpace.ext ((toMoorePath_preimageLoopHomotopyEquiv τ hτ₀ hτ₁ _).trans ?_)
    simp [h]
  rw [key]
  exact (Homotopic.refl _).comp ⟨(trivializationLeftHomotopy σ hσ₀ hσ₁).toHomotopy.symm⟩

end Transition

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {f : C(Y, X)}

/-- The pullback of the based path fibration `P_b X → X` along a weak homotopy equivalence is
weakly homotopy equivalent to `P_b X`, by the projection. -/
theorem isWeakHomotopyEquivalence_toMoorePathFrom (hf : f.IsWeakHomotopyEquivalence) (b : X) :
    (toMoorePathFrom (f := f) (b := b)).IsWeakHomotopyEquivalence := by
  let p : TopCat.of (MoorePathFrom X b) ⟶ TopCat.of X := TopCat.ofHom (MoorePathFrom.endpoint X b)
  have h := TopCat.isWeakHomotopyEquivalence_pullbackSnd (g := TopCat.ofHom f)
    ((MoorePathFrom.isHurewiczFibration_endpoint.{0} b).mem_serreFibrations (p := p)) hf
  -- the two pullbacks are cut out of `Y × P_b X` by the same equation, read in both directions
  let e : MoorePathPullback f b ≃ₜ {z : Y × MoorePathFrom X b // f z.1 = p z.2} :=
    Homeomorph.subtype (Homeomorph.refl _) fun _ ↦ by
      simp [p, MoorePathFrom.endpoint_apply, eq_comm]
  convert h.comp e.isWeakHomotopyEquivalence using 1
  ext x : 1
  exact toMoorePathFrom_apply x

/-- The pullback of the based path fibration along a weak homotopy equivalence has no homology in
positive degrees. -/
theorem isZero_singularHomologyFunctor (hf : f.IsWeakHomotopyEquivalence) (b : X)
    (k : Type w) [Ring k] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of (MoorePathPullback f b))) := by
  have := (isWeakHomotopyEquivalence_toMoorePathFrom hf b).isIso_singularHomologyMap
    (ModuleCat.of k k) n
  exact (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k)
    (TopCat.of (MoorePathFrom X b)) hn).of_iso (asIso (((singularHomologyFunctor _
      n).obj (ModuleCat.of k k)).map (TopCat.ofHom (toMoorePathFrom (f := f) (b := b)))))

/-- **The homology of a loop space from a cover by two contractible open sets.** Let `f : Y → X` be
a weak homotopy equivalence and `Y = U ∪ V` with `U` and `V` open and contractible, let `σ` and `τ`
be continuous families of Moore paths from `b` to the points `f y` over `U` and `V`, and let
`l y = σ y ⋆ (τ y)⁻¹` be their clutching loops over `U ∩ V`. Then in positive degrees the
projection and `(y, ω) ↦ ω * l y` identify the homology of `(U ∩ V) × Ω_b X` with two copies of the
homology of `Ω_b X`. -/
theorem bijective_singularHomologyMap_snd_prod_mul {b : X} (hf : f.IsWeakHomotopyEquivalence)
    {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) [ContractibleSpace U]
    [ContractibleSpace V] (σ : C(U, MoorePath X)) (hσ₀ : ∀ y, (σ y).source = b)
    (hσ₁ : ∀ y, (σ y).target = f y) (τ : C(V, MoorePath X)) (hτ₀ : ∀ y, (τ y).source = b)
    (hτ₁ : ∀ y, (τ y).target = f y) (l : C(↥(U ∩ V), MooreLoopSpace X b))
    (hl : ∀ y, (l y).toMoorePath = (σ ⟨y, y.property.1⟩).trans (τ ⟨y, y.property.2⟩).symm
      (by simp [hσ₁, hτ₁])) (k : Type w) [Ring k] (n : ℕ) :
    Bijective fun x ↦
      (singularHomologyMap k (n + 1)
        (ContinuousMap.snd : C(↥(U ∩ V) × MooreLoopSpace X b, MooreLoopSpace X b)) x,
      singularHomologyMap k (n + 1) (⟨fun z ↦ z.2 * l z.1, by fun_prop⟩ :
        C(↥(U ∩ V) × MooreLoopSpace X b, MooreLoopSpace X b)) x) := by
  let σ' : C(↥(U ∩ V), MoorePath X) := σ.comp (ContinuousMap.inclusion inter_subset_left)
  -- the preimage of `U ∩ V` is the intersection of the preimages by definition
  let a : ↥(U ∩ V) × MooreLoopSpace X b ≃ₕ ↥(proj f b ⁻¹' U ∩ proj f b ⁻¹' V) :=
    preimageHomotopyEquiv (f := f) σ' (fun _ ↦ hσ₀ _) fun _ ↦ hσ₁ _
  let q := preimageLoopHomotopyEquiv σ hσ₀ hσ₁
  let r := preimageLoopHomotopyEquiv τ hτ₀ hτ₁
  have hq : (q.toFun.comp ((ContinuousMap.inclusion inter_subset_left).comp a.toFun)).Homotopic
      ContinuousMap.snd :=
    preimageLoopHomotopyEquiv_comp_homotopic_snd inter_subset_left σ hσ₀ hσ₁ σ' _ _ fun _ ↦ rfl
  have hr : r.toFun.comp ((ContinuousMap.inclusion inter_subset_right).comp a.toFun) =
      ⟨fun z ↦ z.2 * l z.1, by fun_prop⟩ :=
    preimageLoopHomotopyEquiv_comp inter_subset_right τ hτ₀ hτ₁ σ' _ _ l hl
  have hMV := bijective_singularHomologyMap_inclusion_prod_neg (k := k) (n := n)
    (hU.preimage (proj f b).continuous) (hV.preimage (proj f b).continuous)
    (by rw [← preimage_union, hUV, preimage_univ])
    (by rw [reducedSingularHomologyFunctor_succ]
        exact isZero_singularHomologyFunctor hf b k n.succ_ne_zero)
    (by rw [reducedSingularHomologyFunctor_succ]
        exact isZero_singularHomologyFunctor hf b k (n + 1).succ_ne_zero)
  convert (((q.bijective_singularHomologyMap k (n + 1)).prodMap (neg_involutive.bijective.comp
    (r.bijective_singularHomologyMap k (n + 1)))).comp hMV).comp
      (a.bijective_singularHomologyMap k (n + 1)) using 1
  funext x
  simp only [Function.comp_apply, Prod.map_apply, map_neg, neg_neg]
  rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, ← singularHomologyMap_comp,
    ← singularHomologyMap_comp, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, hr,
    singularHomologyMap_eq_of_homotopic k _ hq]

end TauCeti.MoorePathPullback
