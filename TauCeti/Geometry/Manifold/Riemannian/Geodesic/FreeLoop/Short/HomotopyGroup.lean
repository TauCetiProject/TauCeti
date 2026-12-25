/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Length
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Short.Basic
import TauCeti.Topology.Homotopy.GenLoop.Homotopic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform

/-!
# Triviality of short free-loop families

A based family of short loops represents the class of the constant loops at its evaluation
points. On a compact Riemannian manifold there is one positive length threshold for all
basepoints and nonempty cube index types. If the corresponding homotopy group of the manifold
is trivial, every based loop family below this threshold represents the trivial class in
the space of contractible loops. Consequently, a representative of a nontrivial class
whose constituent loops are C¹ contains a loop above a uniform positive angular length bound.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.27.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology.Homotopy

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} {N : Type*} {x : M}

/-- A based family of loops in their evaluation balls represents the constant-loop lift of
its evaluation class. -/
theorem homotopyGroup_mk_eq_map_constContractibleLoop_of_mem_freeLoopsInEvalBall
    (hN : ∀ y : M, IsNormalDomain I M y (ball 0 r))
    (F : Ω^ N (contractibleLoops M) (constContractibleLoop x))
    (hF : ∀ z, (F z).val ∈ freeLoopsInEvalBall r) :
    (⟦F⟧ : HomotopyGroup N (contractibleLoops M) (constContractibleLoop x)) =
      HomotopyGroup.map constContractibleLoop rfl
        (HomotopyGroup.map basepointContractibleLoop
          (basepointContractibleLoop_constContractibleLoop x)
          (⟦F⟧ : HomotopyGroup N (contractibleLoops M) (constContractibleLoop x))) := by
  rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
  let lift : C((N → unitInterval), freeLoopsInEvalBall (M := M) r) :=
    ⟨fun z ↦ ⟨(F z).val, hF z⟩, (continuous_subtypeVal.comp F.val.continuous).subtype_mk _⟩
  let G : C(unitInterval × (N → unitInterval), C(Circle, M)) :=
    (radialFreeLoop hN).comp ((ContinuousMap.id unitInterval).prodMap lift)
  let K : C(unitInterval × (N → unitInterval), contractibleLoops M) :=
    ⟨fun p ↦ ⟨G p, mem_contractibleLoops_of_mem_freeLoopsInEvalBall hN
      (radialFreeLoop_mem hN p.1 (lift p.2))⟩, G.continuous.subtype_mk _⟩
  apply Quotient.sound
  apply GenLoop.Homotopic.symm
  refine GenLoop.homotopic_of_continuousMap K (fun z ↦ ?_) (fun z ↦ ?_) (fun t z hz ↦ ?_)
  · apply Subtype.ext
    simp [K, G, lift, basepointContractibleLoop_apply, coe_constContractibleLoop]
  · exact Subtype.ext (radialFreeLoop_one hN (lift z))
  · have hb := GenLoop.boundary F z hz
    have hr : 0 < r := by
      simpa using mem_freeLoopsInEvalBall.1 (hF z) (1 : Circle)
    apply Subtype.ext
    have he : lift z = ⟨ContinuousMap.const Circle x, const_mem_freeLoopsInEvalBall hr x⟩ :=
      Subtype.ext (by simpa [lift, coe_constContractibleLoop] using congrArg Subtype.val hb)
    -- Expose the radial loop under the contractible-loop subtype before rewriting its input.
    change radialFreeLoop hN (t, lift z) = (constContractibleLoop x).val
    rw [he, radialFreeLoop_const hN hr, coe_constContractibleLoop]

include I in
/-- On a compact Riemannian manifold, a positive length bound uniform in the basepoint and
cube index ensures that a based family of short loops represents the trivial class whenever
the corresponding homotopy group of the manifold is trivial. -/
theorem exists_pos_forall_eVariationOn_lt_homotopyGroup_mk_eq_one [CompactSpace M] :
    ∃ r : ℝ, 0 < r ∧
      ∀ (N : Type*) [DecidableEq N] [Nonempty N] (x : M),
        Subsingleton (HomotopyGroup N M x) →
        ∀ F : Ω^ N (contractibleLoops M) (constContractibleLoop x),
          (∀ z, eVariationOn ((F z).val ∘ unitToCircle) univ < ENNReal.ofReal r) →
          ⟦F⟧ = (1 : HomotopyGroup N (contractibleLoops M) (constContractibleLoop x)) := by
  obtain ⟨r, hr, U, -, hU, hN⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  refine ⟨r, hr, fun N _ _ x hπ F hF ↦ ?_⟩
  rw [homotopyGroup_mk_eq_map_constContractibleLoop_of_mem_freeLoopsInEvalBall
    (fun y ↦ hN y (hU (mem_univ y))) F
    (fun z ↦ mem_freeLoopsInEvalBall_of_eVariationOn_lt (hF z))]
  have h : HomotopyGroup.map (N := N) basepointContractibleLoop
      (basepointContractibleLoop_constContractibleLoop x) ⟦F⟧ = 1 := hπ.elim _ _
  rw [h]
  exact map_one (HomotopyGroup.mapHom constContractibleLoop rfl)

include I in
/-- On a compact manifold, a nontrivial based family of C¹ contractible loops contains a
loop of uniformly positive length whenever the corresponding ambient homotopy group is trivial. -/
theorem exists_pos_forall_exists_le_pathELength_of_homotopyGroup_mk_ne_one [CompactSpace M] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : Type*) [DecidableEq N] [Nonempty N] (x : M),
        Subsingleton (HomotopyGroup N M x) →
        ∀ F : Ω^ N (contractibleLoops M) (constContractibleLoop x),
          (∀ z, ContMDiff (𝓡 1) I 1 ((F z).val : sphere (0 : ℂ) 1 → M)) →
          ⟦F⟧ ≠ (1 : HomotopyGroup N (contractibleLoops M) (constContractibleLoop x)) →
          ∃ z, ENNReal.ofReal δ ≤
            pathELength I (fun t ↦ (F z).val (Circle.exp t)) (-Real.pi) Real.pi := by
  obtain ⟨δ, hδ, htrivial⟩ :=
    exists_pos_forall_eVariationOn_lt_homotopyGroup_mk_eq_one (I := I) (M := M)
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  refine ⟨δ, hδ, fun N _ _ x hπ F hF hne ↦ ?_⟩
  by_contra! hshort
  apply hne
  exact htrivial N x hπ F fun z ↦
    (eVariationOn_comp_unitToCircle_eq_pathELength (hF z)).trans_lt (hshort z)

end TauCeti.Manifold
