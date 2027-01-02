/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralInvariant
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ContinuationChainSystem
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactification
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.ActionShift
import TauCeti.Geometry.Symplectic.Floer.Continuation.Stationary

/-!
# The filtration estimate for continuation maps with DG coefficients

Let `ω = dα` be a nondegenerate exact two-form, and let `(G, J)` be a homotopy of Floer data from
`(H₀, J₀)` to `(H₁, J₁)`. The compactified moduli space of continuation cylinders from `p` to `q`
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy.brokenContinuationSpace`) consists of
broken cylinders: Floer trajectories of `(H₀, J₀)`, one continuation cylinder, and Floer
trajectories of `(H₁, J₁)`. The trajectories at the two ends do not raise the action, and the
continuation cylinder raises it by at most any action shift bound `δ` of the homotopy
(`TauCeti.SmoothTwoForm.IsActionShiftBound`). So the space is empty if `A₀(p) + δ < A₁(q)`.

This gives the filtration estimate for DG continuation maps. Let `ν x y` be any chains of the
compactified moduli spaces that satisfy the continuation equation
(`TauCeti.ContinuationChainSystem`), and let evaluation maps of the moduli spaces into a topological
monoid, such as the Moore loops of a space, be given that are multiplicative for the composition
maps. The push-forwards of the chains form a continuation cocycle, which defines a map of twisted
complexes with coefficients in any DG right module over the cubical chains of the monoid. Since
there are no chains on an empty space, this map sends the chains of action `< a` to chains of action
`< a + δ`. For a homotopy with `∂ₛG ≥ 0` it preserves the action filtration. No transversality is
used, and the estimate holds whatever the chains are.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy`:

* `exactLoopAction_le_add_of_nonempty`: a broken continuation cylinder raises the action by at most
  `δ`; `brokenContinuationSpace_eq_empty_of_add_lt`: the compactified moduli space is empty if
  `A₀(p) + δ < A₁(q)`.
* `chain_eq_zero_of_add_lt`, `continuationCocycle_ν_eq_zero_of_add_lt`: the chains of a
  continuation chain system, and the entries of its continuation cocycles, vanish there.
* `map_actionFiltration_le`, `map_actionHomologyFiltration_le`: **the filtration estimate**, on
  chains and on homology: the continuation map raises the level by at most `δ`.
* `map_actionFiltration_le_of_monotone`, `map_actionHomologyFiltration_le_of_monotone`: for a
  homotopy that is nondecreasing in `s`, the continuation map preserves the level.
* `spectralInvariant_homologyMap_le`: the continuation map raises spectral invariants by at most
  `δ`.
* `nonempty_brokenContinuationSpace_of_eq_add`, `exactLoopAction_eq_add_of_eq_add`: the estimate is
  sharp for the homotopies `H(t) + ε(s)`. Every orbit is joined to itself by a stationary
  continuation cylinder, and its action rises by exactly the action shift bound `ε(-r) - ε(r)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.22 and Corollaries 3.24
  and 3.25. There continuation maps run from the positive end to the negative one.
-/

public section

open CategoryTheory Filter Function MeasureTheory Set Topology
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy

open Floer

universe uP

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {r : ℝ≥0} {G : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {ι₀ ι₁ : Type*} {c₀ : ι₀ → ℝ} {c₁ : ι₁ → ℝ} {m : ℝ} [FiniteDimensional ℝ E] [I.Boundaryless]
  [T2Space M] {hω : ω.IsNondegenerate} (h : hω.IsTiltedFloerHomotopy α r G J Q H₀ J₀ H₁ J₁ c₀ c₁ m)
  {δ : ℝ}

/-! ### The action estimate for broken continuation cylinders -/

section Broken

variable {p : floerCylinderSpace ω H₀ J₀ Q} {q : floerCylinderSpace ω H₁ J₁ Q}

include h in
/-- Along one orbit of a broken cylinder, the action, lowered by `δ` over the end `+∞`, does not
increase. -/
private theorem sub_ite_le (hδ : ω.IsActionShiftBound r G J Q δ)
    {x y y' : shiftedCylinderSpace ω r G J Q}
    (hx : x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet y ∩
      (shiftedCylinderFlow ω r G J Q).stableSet y') :
    (shiftedAction α r G y'.val - if y'.val.1 = ⊤ then δ else 0) ≤
      shiftedAction α r G y.val - if y.val.1 = ⊤ then δ else 0 := by
  rcases fst_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet hx with
    ⟨hx', hy, hy'⟩ | ⟨⟨a, ha⟩, hy, hy'⟩ | ⟨hx', hy, hy'⟩
  · simpa [hy, hy'] using h.shiftedAction_le_of_mem_unstableSet_inter_stableSet h.mextDeriv_eq
      h.isCompact hx (.inl hx')
  · simpa [hy, hy'] using h.shiftedAction_le_add_of_mem_unstableSet_inter_stableSet h.mextDeriv_eq
      h.isCompact hδ hx ha
  · simpa [hy, hy'] using h.shiftedAction_le_of_mem_unstableSet_inter_stableSet h.mextDeriv_eq
      h.isCompact hx (.inr hx')

/-- **The action estimate for broken continuation cylinders.** If there is a broken continuation
cylinder from `p` to `q`, then `A₁(q) ≤ A₀(p) + δ` for every action shift bound `δ` of the
homotopy. -/
theorem exactLoopAction_le_add_of_nonempty (hδ : ω.IsActionShiftBound r G J Q δ)
    (hne : (h.brokenContinuationSpace p q).Nonempty) :
    exactLoopAction α.val H₁ (fun t ↦ q.val (0, t)) ≤
      exactLoopAction α.val H₀ (fun t ↦ p.val (0, t)) + δ := by
  obtain ⟨w, hw⟩ := hne
  rw [h.brokenContinuationSpace_eq_brokenOrbitSpace, Flow.mem_brokenOrbitSpace] at hw
  obtain ⟨-, k, y, z, hb, h0, hl, -⟩ := hw
  have hanti : Antitone fun j ↦
      shiftedAction α r G (y j).val - if (y j).val.1 = ⊤ then δ else 0 :=
    Fin.antitone_iff_succ_le.2 fun j ↦ h.sub_ite_le hδ (hb.rel j)
  have hle := hanti (Fin.zero_le (Fin.last k))
  simp only [h0, hl, h.shiftedAction_endCylinder] at hle
  simp only [h.coe_endCylinder, ite_true, bot_ne_top, ite_false, sub_zero] at hle
  linarith

/-- **The compactified moduli space is empty if the action rises by more than `δ`**, for an action
shift bound `δ` of the homotopy. -/
theorem brokenContinuationSpace_eq_empty_of_add_lt (hδ : ω.IsActionShiftBound r G J Q δ)
    (hpq : exactLoopAction α.val H₀ (fun t ↦ p.val (0, t)) + δ <
      exactLoopAction α.val H₁ fun t ↦ q.val (0, t)) :
    h.brokenContinuationSpace p q = ∅ :=
  not_nonempty_iff_eq_empty.1 fun hne ↦ hpq.not_ge (h.exactLoopAction_le_add_of_nonempty hδ hne)

end Broken

/-! ### The estimate is sharp -/

section Sharp

variable {H' : ℝ → M → ℝ} {ε : ℝ → ℝ} (hG : ∀ s t x, G (s, t) x = H' t x + ε s)

include h hG

omit [I.Boundaryless] [T2Space M] in
/-- **Adding a function of `s` shifts the action.** For a homotopy `H(t) + ε(s)`, the action of a
loop for the Hamiltonians at the end `+∞` is its action for those at the end `-∞` plus
`ε(-r) - ε(r)`, the action shift bound of `TauCeti.SmoothTwoForm.isActionShiftBound_of_eq_add`. -/
theorem exactLoopAction_eq_add_of_eq_add {γ : ℝ → M} (hγ : Continuous γ) :
    exactLoopAction α.val H₁ γ = exactLoopAction α.val H₀ γ + (ε (-r) - ε r) := by
  have hH₀ : Continuous fun t ↦ H₀ t (γ t) :=
    (h.contMDiff_of_isFloerEnd h.left).continuous.comp (continuous_id.prodMk hγ)
  have hH₁ (t : ℝ) : H₁ t (γ t) = H₀ t (γ t) + (ε r - ε (-r)) := by
    rw [← h.left.hamiltonian_eq, ← h.right.hamiltonian_eq, shiftPoint_bot, shiftPoint_top, hG, hG]
    ring
  simp only [exactLoopAction_def, hH₁]
  rw [intervalIntegral.integral_add (hH₀.intervalIntegrable _ _) (by simp)]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  ring

/-- **The action estimate is sharp for the homotopies `H(t) + ε(s)`.** The stationary cylinder at a
one-periodic orbit is a continuation cylinder from this orbit to itself. So the compactified moduli
space between rest points `p` and `q` over the two ends with the same loop is not empty. By
`exactLoopAction_eq_add_of_eq_add`, the action rises from `p` to `q` by exactly the action shift
bound `ε(-r) - ε(r)`. -/
theorem nonempty_brokenContinuationSpace_of_eq_add
    (p : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (q : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (hpq : ∀ t, p.val.val (0, t) = q.val.val (0, t)) :
    (h.brokenContinuationSpace p.val q.val).Nonempty := by
  have hp := (mem_floerCylinderSpace.1 p.val.property).1
  have hpc : (p.val.val : ℝ × ℝ → M) = fun z ↦ p.val.val (0, z.2) :=
    funext fun z ↦ forall_floerCylinderFlow_eq_iff.1 p.property z.1 z.2
  have hcont : Continuous fun t ↦ p.val.val (0, t) := by fun_prop
  refine ⟨_, (h.continuationCylinderRecord p q ⟨p.val.val, mem_continuationCylinderSpace.2
    ⟨⟨hp.contMDiff_one, hp.apply_add_one, fun z ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩,
      (mem_floerCylinderSpace.1 p.val.property).2⟩⟩).property⟩
  · -- The Hamiltonians `G z` and `H₀` differ by a constant.
    have hz := mfderiv_comp_snd_add_eq_zero_of_mem_periodicSolutions
      (mem_periodicSolutions_of_floerCylinderFlow_eq p.property) (fun z ↦ ε z.1 - ε (-r)) z
      (J z (p.val.val (0, z.2)))
    have hGz : (fun x ↦ H₀ z.2 x + (ε z.1 - ε (-r))) = G z := by
      funext x
      rw [← h.left.hamiltonian_eq, shiftPoint_bot, ← Prod.mk.eta (p := z), hG, hG]
      ring
    rw [hGz] at hz
    rw [hpc]
    exact isComplexLinearMap_perturbedMFDeriv_zero_left_iff.2 hz
  · rw [hpc]
    exact (hcont.tendsto t).comp tendsto_snd
  · rw [hpc, ← hpq]
    exact (hcont.tendsto t).comp tendsto_snd

end Sharp

/-! ### Chains and cocycles -/

section Chains

variable {P P' : Type uP} [Fintype P] [Fintype P'] {ind : P → ℤ} {ind' : P' → ℤ}
  {p : P → floerCylinderSpace ω H₀ J₀ Q} {q : P' → floerCylinderSpace ω H₁ J₁ Q}
  {L : P → P → Type*} [∀ x y, TopologicalSpace (L x y)]
  {L' : P' → P' → Type*} [∀ x y, TopologicalSpace (L' x y)]
  {ι : ∀ x y z, C(L x y × L y z, L x z)} {ι' : ∀ x y z, C(L' x y × L' y z, L' x z)}
  {κ : ∀ x y z, C(L x y × h.brokenContinuationSpace (p y) (q z),
    h.brokenContinuationSpace (p x) (q z))}
  {κ' : ∀ x y z, C(h.brokenContinuationSpace (p x) (q y) × L' y z,
    h.brokenContinuationSpace (p x) (q z))}
  {R : Type*} [CommRing R] {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem ind' ι' R}

/-- **The chains of a continuation chain system vanish where the action rises by more than `δ`**,
for an action shift bound `δ` of the homotopy. The composition maps `κ`, `κ'` may be any, for
instance those of the compactified moduli spaces. -/
theorem chain_eq_zero_of_add_lt (T : ContinuationChainSystem κ κ' S S')
    (hδ : ω.IsActionShiftBound r G J Q δ) {x : P} {y : P'}
    (hxy : exactLoopAction α.val H₀ (fun t ↦ (p x).val (0, t)) + δ <
      exactLoopAction α.val H₁ fun t ↦ (q y).val (0, t)) :
    T.chain x y = 0 := by
  have : IsEmpty (h.brokenContinuationSpace (p x) (q y)) :=
    isEmpty_coe_sort.2 (h.brokenContinuationSpace_eq_empty_of_add_lt hδ hxy)
  exact Subsingleton.elim _ _

variable {K : Type*} [Monoid K] [TopologicalSpace K] [ContinuousMul K]
  {e : ∀ x y, C(L x y, K)} {e' : ∀ x y, C(L' x y, K)}
  {f : ∀ x y, C(h.brokenContinuationSpace (p x) (q y), K)}
  (T : ContinuationChainSystem κ κ' S S')
  (he : ∀ x z y (u : L x z) (v : L z y), e x y (ι x z y (u, v)) = e x z u * e z y v)
  (he' : ∀ x z y (u : L' x z) (v : L' z y), e' x y (ι' x z y (u, v)) = e' x z u * e' z y v)
  (hκ : ∀ x z y (u : L x z) (v : h.brokenContinuationSpace (p z) (q y)),
    f x y (κ x z y (u, v)) = e x z u * f z y v)
  (hκ' : ∀ x z y (u : h.brokenContinuationSpace (p x) (q z)) (v : L' z y),
    f x y (κ' x z y (u, v)) = f x z u * e' z y v)

/-- **The continuation cocycles raise the action by at most `δ`**: the entry from `x` to `y` of the
cocycle of push-forwards of a continuation chain system vanishes if `A₀(x) + δ < A₁(y)`. -/
theorem continuationCocycle_ν_eq_zero_of_add_lt (hδ : ω.IsActionShiftBound r G J Q δ) {x : P}
    {y : P'} (hxy : exactLoopAction α.val H₀ (fun t ↦ (p x).val (0, t)) + δ <
      exactLoopAction α.val H₁ fun t ↦ (q y).val (0, t)) :
    (T.continuationCocycle f he he' hκ hκ').ν x y = 0 := by
  rw [ContinuationChainSystem.continuationCocycle_ν, h.chain_eq_zero_of_add_lt T hδ hxy, map_zero]

/-! ### The filtration estimate -/

variable {N : Type*} [AddCommGroup N] [Module R N]
  [Module (normalizedCubicalChainAlgebra K R)ᵐᵒᵖ N]
  [IsScalarTower R (normalizedCubicalChainAlgebra K R)ᵐᵒᵖ N]
  [SMulCommClass R (normalizedCubicalChainAlgebra K R)ᵐᵒᵖ N]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition (cubicalChainGrading K R)).opposite.piece 𝒩]
  {dN : N →ₗ[R] N} (hN : IsDGRightModule (cubicalChain_isDGAlgebra K R) 𝒩 dN)

/-- **The filtration estimate for DG continuation maps.** Let `δ` be an action shift bound of the
homotopy. The continuation map of a continuation chain system on the compactified moduli spaces,
with coefficients in any DG right module, sends the chains supported on the orbits of `H₀` of action
`< a` to chains supported on the orbits of `H₁` of action `< a + δ`. -/
theorem map_actionFiltration_le (hδ : ω.IsActionShiftBound r G J Q δ) (n : ℤ) (a : ℝ) :
    (actionFiltration ((S.twistingCocycle e he).generatorSubmodule hN n)
        (fun x ↦ exactLoopAction α.val H₀ fun t ↦ (p x).val (0, t)) a).map
        (((T.continuationCocycle f he he' hκ hκ').continuationHom hN).f n).hom ≤
      actionFiltration ((S'.twistingCocycle e' he').generatorSubmodule hN n)
        (fun y ↦ exactLoopAction α.val H₁ fun t ↦ (q y).val (0, t)) (a + δ) :=
  (T.continuationCocycle f he he' hκ hκ').map_actionFiltration_generatorSubmodule_le hN
    (fun _ _ ↦ h.continuationCocycle_ν_eq_zero_of_add_lt T he he' hκ hκ' hδ) n a

/-- **Monotone homotopies preserve the action filtration.** If `G` is nondecreasing in `s` at the
points of `Q`, the continuation map sends the chains supported on the orbits of `H₀` of action `< a`
to chains supported on the orbits of `H₁` of action `< a`. -/
theorem map_actionFiltration_le_of_monotone
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q, Monotone fun s ↦ G (s, t) x) (n : ℤ) (a : ℝ) :
    (actionFiltration ((S.twistingCocycle e he).generatorSubmodule hN n)
        (fun x ↦ exactLoopAction α.val H₀ fun t ↦ (p x).val (0, t)) a).map
        (((T.continuationCocycle f he he' hκ hκ').continuationHom hN).f n).hom ≤
      actionFiltration ((S'.twistingCocycle e' he').generatorSubmodule hN n)
        (fun y ↦ exactLoopAction α.val H₁ fun t ↦ (q y).val (0, t)) a := by
  simpa only [add_zero] using h.map_actionFiltration_le T he he' hκ hκ' hN
    (isActionShiftBound_zero_of_monotone hmono) n a

/-- **The filtration estimate on homology.** The continuation map in homology sends the classes of
level `a` of the action filtration to classes of level `a + δ`, for an action shift bound `δ` of the
homotopy. -/
theorem map_actionHomologyFiltration_le (hδ : ω.IsActionShiftBound r G J Q δ) (n : ℤ) (a : ℝ) :
    ((S.twistingCocycle e he).actionHomologyFiltration hN
        (fun x ↦ exactLoopAction α.val H₀ fun t ↦ (p x).val (0, t)) n a).map
        (HomologicalComplex.homologyMap
          ((T.continuationCocycle f he he' hκ hκ').continuationHom hN) n).hom ≤
      (S'.twistingCocycle e' he').actionHomologyFiltration hN
        (fun y ↦ exactLoopAction α.val H₁ fun t ↦ (q y).val (0, t)) n (a + δ) :=
  (T.continuationCocycle f he he' hκ hκ').map_actionHomologyFiltration_le hN
    (fun _ _ ↦ h.continuationCocycle_ν_eq_zero_of_add_lt T he he' hκ hκ' hδ) n a

/-- **Monotone homotopies preserve the action filtration of the homology**: if `G` is nondecreasing
in `s` at the points of `Q`, the continuation map sends classes of level `a` to classes of
level `a`. -/
theorem map_actionHomologyFiltration_le_of_monotone
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q, Monotone fun s ↦ G (s, t) x) (n : ℤ) (a : ℝ) :
    ((S.twistingCocycle e he).actionHomologyFiltration hN
        (fun x ↦ exactLoopAction α.val H₀ fun t ↦ (p x).val (0, t)) n a).map
        (HomologicalComplex.homologyMap
          ((T.continuationCocycle f he he' hκ hκ').continuationHom hN) n).hom ≤
      (S'.twistingCocycle e' he').actionHomologyFiltration hN
        (fun y ↦ exactLoopAction α.val H₁ fun t ↦ (q y).val (0, t)) n a := by
  simpa only [add_zero] using h.map_actionHomologyFiltration_le T he he' hκ hκ' hN
    (isActionShiftBound_zero_of_monotone hmono) n a

/-- **Continuation maps raise spectral invariants by at most `δ`**, for an action shift bound `δ`
of the homotopy. -/
theorem spectralInvariant_homologyMap_le (hδ : ω.IsActionShiftBound r G J Q δ) {n : ℤ}
    (σ : ((S.twistingCocycle e he).twistedCochainComplex dN hN).homology n) :
    spectralInvariant ((S'.twistingCocycle e' he').actionHomologyFiltration hN
        (fun y ↦ exactLoopAction α.val H₁ fun t ↦ (q y).val (0, t)) n)
        (HomologicalComplex.homologyMap
          ((T.continuationCocycle f he he' hκ hκ').continuationHom hN) n σ) ≤
      spectralInvariant ((S.twistingCocycle e he).actionHomologyFiltration hN
        (fun x ↦ exactLoopAction α.val H₀ fun t ↦ (p x).val (0, t)) n) σ + δ :=
  (T.continuationCocycle f he he' hκ hκ').spectralInvariant_homologyMap_continuationHom_le hN
    (fun _ _ ↦ h.continuationCocycle_ν_eq_zero_of_add_lt T he he' hκ hκ' hδ) σ

end Chains

end TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy
