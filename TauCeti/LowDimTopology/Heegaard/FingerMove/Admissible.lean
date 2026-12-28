/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.FingerMove.Connected
public import TauCeti.LowDimTopology.Heegaard.Periodic.Transport
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Admissible diagrams by finger moves

Ozsváth and Szabó make a pointed Heegaard diagram admissible by winding its `α`-curves
(arXiv:math/0101206, Lemmas 5.2 and 5.4). The criteria of
`TauCeti.LowDimTopology.Heegaard.Winding` and
`TauCeti.LowDimTopology.Heegaard.Periodic.Transport` take a wound diagram as a hypothesis: one with
regions on which the periodic domains `P` have multiplicities `N aᵢ(P)` and `-N aᵢ(P)`, up to fixed
terms, where `aᵢ(P)` is the multiplicity of `αᵢ` in the boundary of `P`. This file constructs such
diagrams, by finger moves on the incidence data, from a diagram in which the boundary of every
region is a single closed walk for some signs of the crossings compatible with the labels
(`TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries`), as when the regions are discs.

**Incidence data and surfaces.** Both the hypothesis and the moves are conditions on the labels of
the regions. As explained at `TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries`, the signs
need not be the geometric ones when some labels at a crossing coincide, and a finger path
(`TauCeti.HeegaardRegionSystem.IsFingerPath`) need not come from a finger on the surface. The new
diagram is the one obtained by winding the `α`-curves on the surface, with the Euler characteristics
of its regions, when each finger path is realized by a finger that cuts a disc off its region. The
results below do not assume this: they hold for the incidence data in any case.

**Pushing a finger along a path.** A finger of an `α`-arc on `αᵢ` that crosses a `β`-arc into a
region has a tip on which `P` has the multiplicity of that region, lowered by `aᵢ(P)`. The finger
then has an `α`-arc with that region on its left, so it can be pushed on. In this way the finger
reaches every region `r` of the component of `Σ - α` to the left of `αᵢ`, along a path of distinct
regions, and the last tip has multiplicity `P(r) - aᵢ(P)`. The finger moves exist by
`TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries.exists_isFingerPath`.

**Weak admissibility.** If `r` is the region of a basepoint, then `P(r) = 0` and the tip has
multiplicity `-aᵢ(P)`. The same construction with the `α`-curves reversed gives a region of
multiplicity `aᵢ(P)`. When every component of `Σ - β` contains a basepoint, a nonzero `P` has some
`aᵢ(P) ≠ 0`, so it has both positive and negative multiplicities.

**Strong admissibility.** If `Σ - α` is connected, the next finger can be pushed into the last tip,
so `N` fingers of `αᵢ` give a region of multiplicity `-N aᵢ(P)`. A large enough `N` serves all
generators of the original diagram at once.

The curves are recorded up to orientation, so a sequence of finger moves
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.IsFingerMoveSequence`) may also reverse curves.

## Main definitions

* `TauCeti.HeegaardRegionSystem.PeriodicTransport.IsFingerMoveSequence`: a periodic transport is
  composed of finger moves of `α`-arcs across `β`-arcs and of reversals of curves.

## Main results

* `TauCeti.HeegaardRegionSystem.PeriodicTransport.IsFingerMoveSequence.trans`: sequences of finger
  moves compose.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.IsFingerMoveSequence.extendedBy`: the regions
  persist along a sequence of finger moves, with the multiplicities of the periodic domains.
* In the namespace `TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries`,
  `exists_isFingerMoveSequence_weaklyAdmissible`: finger moves lead to a weakly admissible diagram.
* In the same namespace, `exists_isFingerMoveSequence_stronglyAdmissible`: if `Σ - α` is
  connected, they lead to a diagram that is strongly admissible at every generator of the original
  one.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5: Lemma 5.2 (weakly admissible
  diagrams by winding) and Lemma 5.4 (strongly admissible diagrams by winding).
-/

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section RegionPath

variable {k : ℕ} {p : Point} {f : ℕ → Region}

/-- The regions `f 0`, …, `f k` are distinct, consecutive ones lie on the two sides of a `β`-arc,
and the first one is to the left of the `α`-arc at `p`: a finger of this arc can be pushed along
them. -/
private structure IsRegionPath (H : HeegaardRegionSystem n Point Region Basepoint) (k : ℕ)
    (p : Point) (f : ℕ → Region) : Prop where
  zero : f 0 = H.alphaLeft p
  injOn : Set.InjOn f {i | i ≤ k}
  exists_arc : ∀ i < k, ∃ q, (H.betaLeft q = f (i + 1) ∧ H.betaRight q = f i) ∨
    (H.betaLeft q = f i ∧ H.betaRight q = f (i + 1))

/-- A path of regions leads to every region of the component of `Σ - α`. -/
private theorem SameAlphaComponent.exists_isRegionPath {r : Region}
    (h : H.SameAlphaComponent (H.alphaLeft p) r) :
    ∃ (k : ℕ) (f : ℕ → Region), H.IsRegionPath k p f ∧ f k = r := by
  let G : SimpleGraph Region := .fromRel fun x y => ∃ q, H.betaLeft q = x ∧ H.betaRight q = y
  have hG : G.Reachable (H.alphaLeft p) r := by
    refine SimpleGraph.ConnectedComponent.eq.1 (h.apply_eq (f := G.connectedComponentMk)
      fun q => SimpleGraph.ConnectedComponent.eq.2 ?_)
    by_cases hq : H.betaLeft q = H.betaRight q
    · rw [hq]
    · exact ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hq, Or.inl ⟨q, rfl, rfl⟩⟩).reachable
  obtain ⟨w, hw⟩ := hG.exists_isPath
  refine ⟨w.length, w.getVert, ⟨w.getVert_zero, hw.getVert_injOn, fun i hi => ?_⟩,
    w.getVert_length⟩
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 (w.adj_getVert_succ hi)).2 with ⟨q, hq⟩ | ⟨q, hq⟩
  exacts [⟨q, Or.inr hq⟩, ⟨q, Or.inl hq⟩]

/-- A path of regions never returns to its first region. -/
private theorem IsRegionPath.ne (h : H.IsRegionPath (k + 1) p f) {i : ℕ} (hi : i ≤ k) :
    f (i + 1) ≠ H.alphaLeft p := fun hf =>
  absurd (h.injOn (by simpa using hi) (by simp) (hf.trans h.zero.symm)) (by simp)

private theorem IsRegionPath.reverseBeta (h : H.IsRegionPath k p f) :
    H.reverseBeta.IsRegionPath k p f where
  zero := by simpa using h.zero
  injOn := h.injOn
  exists_arc i hi := by
    obtain ⟨q, hq⟩ := h.exists_arc i hi
    exact ⟨H.betaNext q, by simpa [and_comm] using hq.symm⟩

/-- After a finger move into the second region of a path of regions, the rest of the path starts to
the left of the first new point, at the tip of the finger. -/
private theorem IsRegionPath.fingerMove [DecidableEq Point] {F : FingerPath Point}
    (hF : H.IsFingerPath F) (h : H.IsRegionPath (k + 1) F.alphaStart f)
    (hb : H.betaLeft F.betaStart = f 1) :
    (H.fingerMove hF).IsRegionPath k (Sum.inr 0) fun i => Sum.inl (f (i + 1)) where
  zero := by simp [← hb]
  injOn i hi j hj hij := by
    have := h.injOn (by simpa using hi) (by simpa using hj) (Sum.inl_injective hij)
    omega
  exists_arc i hi := by
    obtain ⟨q, hq⟩ := h.exists_arc (i + 1) (by omega)
    have hi₁ := h.ne (show i ≤ k by omega)
    have hi₂ := h.ne (show i + 1 ≤ k by omega)
    have hl : q ∉ F.betaLeftCut := fun hl => by
      have := hF.betaLeft_eq_of_mem_betaLeftCut hl
      rcases hq with hq | hq
      exacts [hi₂ (hq.1.symm.trans this), hi₁ (hq.1.symm.trans this)]
    have hr : q ∉ F.betaRightCut := fun hr => by
      have := hF.betaRight_eq_of_mem_betaRightCut hr
      rcases hq with hq | hq
      exacts [hi₁ (hq.2.symm.trans this), hi₂ (hq.2.symm.trans this)]
    exact ⟨Sum.inl q, by simpa [hl, hr] using hq⟩

end RegionPath

variable [Fintype Point] [Fintype Region] [DecidableEq Region] {χ : Region → ℤ}

public section Sequence

namespace PeriodicTransport

/-- A periodic transport is a **sequence of finger moves** when it is composed, starting from the
identity of `H`, of reversals of the orientations of `α`- and `β`-curves and of finger moves of
`α`-arcs across `β`-arcs. These are finger moves on the incidence data: each one is made along a
finger path that satisfies the conditions of `TauCeti.HeegaardRegionSystem.IsFingerPath` on the
labels, and the cut-off piece is assigned Euler characteristic one. When each finger path is
realized on the surface by a finger that cuts a disc off its region, the target is the diagram after
an isotopy of the `α`-curves that never crosses a basepoint, up to the orientations of the curves,
and `χ'` gives the Euler characteristics of its regions if `χ` gives those of the regions of `H`. -/
inductive IsFingerMoveSequence : ∀ {Point' : Type u} {Region' : Type v} [Fintype Point']
    [Fintype Region'] [DecidableEq Region']
    {H' : HeegaardRegionSystem n Point' Region' Basepoint} {χ' : Region' → ℤ},
    PeriodicTransport H χ H' χ' → Prop
  /-- The empty sequence. -/
  | refl : IsFingerMoveSequence (.refl H χ)
  /-- Reversal of the `β`-curves of the target. -/
  | reverseBeta {Point' : Type u} {Region' : Type v} [Fintype Point'] [Fintype Region']
      [DecidableEq Region'] {H' : HeegaardRegionSystem n Point' Region' Basepoint}
      {χ' : Region' → ℤ} {T : PeriodicTransport H χ H' χ'} (hT : IsFingerMoveSequence T) :
      IsFingerMoveSequence T.reverseBeta
  /-- Reversal of some `α`-curves of the target. -/
  | reverseAlpha {Point' : Type u} {Region' : Type v} [Fintype Point'] [Fintype Region']
      [DecidableEq Region'] {H' : HeegaardRegionSystem n Point' Region' Basepoint}
      {χ' : Region' → ℤ} {T : PeriodicTransport H χ H' χ'} (hT : IsFingerMoveSequence T)
      (s : Finset (Fin n)) : IsFingerMoveSequence (T.reverseAlpha s)
  /-- A finger move of the target, with a cut-off piece of Euler characteristic one. -/
  | fingerMove {Point' : Type u} {Region' : Type v} [Fintype Point'] [Fintype Region']
      [DecidableEq Region'] [DecidableEq Point']
      {H' : HeegaardRegionSystem n Point' Region' Basepoint} {χ' : Region' → ℤ}
      {T : PeriodicTransport H χ H' χ'} (hT : IsFingerMoveSequence T) {P : FingerPath Point'}
      (hP : H'.IsFingerPath P) : IsFingerMoveSequence (T.fingerMove hP 1)

/-- **Sequences of finger moves compose.** -/
theorem IsFingerMoveSequence.trans {Point' Point'' : Type u} {Region' Region'' : Type v}
    [Fintype Point'] [Fintype Region'] [DecidableEq Region'] [Fintype Point''] [Fintype Region'']
    [DecidableEq Region''] {H' : HeegaardRegionSystem n Point' Region' Basepoint}
    {χ' : Region' → ℤ} {H'' : HeegaardRegionSystem n Point'' Region'' Basepoint}
    {χ'' : Region'' → ℤ} {T : PeriodicTransport H χ H' χ'} {T' : PeriodicTransport H' χ' H'' χ''}
    (hT : T.IsFingerMoveSequence) (hT' : T'.IsFingerMoveSequence) :
    (T.trans T').IsFingerMoveSequence := by
  induction hT' with
  | refl => simpa using hT
  | reverseBeta _ ih => simpa using ih.reverseBeta
  | reverseAlpha _ s ih => simpa using ih.reverseAlpha s
  | fingerMove _ hP ih => simpa using ih.fingerMove hP

/-- Every region of a diagram persists along a sequence of finger moves, with the multiplicities of
the periodic domains on it. -/
theorem IsFingerMoveSequence.extendedBy {Point' : Type u} {Region' : Type v} [Fintype Point']
    [Fintype Region'] [DecidableEq Region']
    {H' : HeegaardRegionSystem n Point' Region' Basepoint} {χ' : Region' → ℤ}
    {T : PeriodicTransport H χ H' χ'} (hT : T.IsFingerMoveSequence) :
    (PeriodicTransport.refl H χ).ExtendedBy T := by
  induction hT with
  | refl => exact .refl _
  | reverseBeta _ ih => exact ih.trans (extendedBy_reverseBeta _)
  | reverseAlpha _ s ih => exact ih.trans (extendedBy_reverseAlpha _ s)
  | fingerMove _ hP ih => exact ih.trans (extendedBy_fingerMove _ hP 1)

end PeriodicTransport

end Sequence

section Stage

/-! ### Winding, one finger at a time -/

variable (H χ) in
/-- A diagram reached from `H` by a sequence of finger moves, with what the next finger moves need:
the regions have connected boundaries, every component of `Σ - α` has a basepoint, every `α`-curve
has an intersection point, and the transported periodic domains `P` have `αᵢ` in their boundaries
with multiplicity `a i P`. -/
private structure Stage (a : Fin n → H.periodicDomains → ℤ) where
  Point' : Type u
  Region' : Type v
  [fintypePoint : Fintype Point']
  [fintypeRegion : Fintype Region']
  [decidableEqRegion : DecidableEq Region']
  diagram : HeegaardRegionSystem n Point' Region' Basepoint
  euler : Region' → ℤ
  transport : PeriodicTransport H χ diagram euler
  isFingerMoveSequence : transport.IsFingerMoveSequence
  connected : diagram.HasConnectedRegionBoundaries
  cover (r) : ∃ z, diagram.SameAlphaComponent r (diagram.basepoint z)
  surjective : Function.Surjective diagram.alpha
  alphaBoundary_eq (P) (q) : diagram.alphaBoundary (transport.equiv P) q = a (diagram.alpha q) P

namespace Stage

attribute [local instance] fintypePoint fintypeRegion decidableEqRegion

variable {a : Fin n → H.periodicDomains → ℤ} (S : Stage H χ a)

/-- Some region has multiplicity `f P` in every transported periodic domain `P`. -/
private def Has (f : H.periodicDomains → ℤ) : Prop :=
  ∃ r, ∀ P, (S.transport.equiv P : S.Region' → ℤ) r = f P

variable {S} in
private theorem Has.congr {f g : H.periodicDomains → ℤ} (h : S.Has f) (hfg : ∀ P, f P = g P) :
    S.Has g :=
  h.imp fun _ hr P => (hr P).trans (hfg P)

/-- All the regions of the diagram lie in one component of `Σ - α`. -/
private def IsAlphaConnected : Prop :=
  ∀ r r', S.diagram.SameAlphaComponent r r'

/-- A stage follows another one when its regions include those of the other one, and it has a
connected surface `Σ - α` if the other one has. -/
private def Le {b : Fin n → H.periodicDomains → ℤ} (S' : Stage H χ b) : Prop :=
  S.transport.ExtendedBy S'.transport ∧ (S.IsAlphaConnected → S'.IsAlphaConnected)

private theorem Le.refl : S.Le S :=
  ⟨.refl _, id⟩

variable {S} in
private theorem Le.trans {b c : Fin n → H.periodicDomains → ℤ} {S' : Stage H χ b}
    {S'' : Stage H χ c} (h : S.Le S') (h' : S'.Le S'') : S.Le S'' :=
  ⟨h.1.trans h'.1, h'.2 ∘ h.2⟩

variable {S} in
private theorem Le.has {b : Fin n → H.periodicDomains → ℤ} {S' : Stage H χ b} (h : S.Le S')
    {f : H.periodicDomains → ℤ} (hf : S.Has f) : S'.Has f :=
  h.1.exists_apply_eq hf

/-- Reversing the `β`-curves. -/
private def reverseBeta : Stage H χ a where
  Point' := S.Point'
  Region' := S.Region'
  diagram := S.diagram.reverseBeta
  euler := S.euler
  transport := S.transport.reverseBeta
  isFingerMoveSequence := S.isFingerMoveSequence.reverseBeta
  connected := S.connected.reverseBeta
  cover r := by simpa using S.cover r
  surjective := by simpa using S.surjective
  alphaBoundary_eq P q := by simpa using S.alphaBoundary_eq P q

private theorem le_reverseBeta : S.Le S.reverseBeta :=
  ⟨S.transport.extendedBy_reverseBeta, fun h r r' => (h r r').reverseBeta⟩

/-- Reversing the `β`-curves keeps the multiplicities of the transported periodic domains. -/
private theorem coe_transport_reverseBeta (P : H.periodicDomains) (r : S.Region') :
    (S.reverseBeta.transport.equiv P : S.reverseBeta.Region' → ℤ) r =
      (S.transport.equiv P : S.Region' → ℤ) r :=
  congrFun (S.transport.coe_reverseBeta_equiv_apply P) r

/-- Reversing the `β`-curves keeps the `α`-curves of the points. -/
private theorem diagram_reverseBeta_alpha (p : S.Point') :
    S.reverseBeta.diagram.alpha p = S.diagram.alpha p := by
  simp [reverseBeta]

/-- Reversing all the `α`-curves. -/
private def reverseAlpha : Stage H χ (-a) where
  Point' := S.Point'
  Region' := S.Region'
  diagram := S.diagram.reverseAlpha Finset.univ
  euler := S.euler
  transport := S.transport.reverseAlpha Finset.univ
  isFingerMoveSequence := S.isFingerMoveSequence.reverseAlpha _
  connected := S.connected.reverseAlpha _
  cover r := by simpa using S.cover r
  surjective := by simpa using S.surjective
  alphaBoundary_eq P q := by
    rw [PeriodicTransport.coe_reverseAlpha_equiv_apply,
      alphaBoundary_reverseAlpha_apply_of_mem _ (Finset.mem_univ _), S.alphaBoundary_eq]
    simp

private theorem le_reverseAlpha : S.Le S.reverseAlpha :=
  ⟨S.transport.extendedBy_reverseAlpha _, fun h r r' =>
    sameAlphaComponent_reverseAlpha_iff.2 (h r r')⟩

/-- A finger move. -/
private def fingerMove [DecidableEq S.Point'] {F : FingerPath S.Point'}
    (hF : S.diagram.IsFingerPath F) (hc : (S.diagram.fingerMove hF).HasConnectedRegionBoundaries) :
    Stage H χ a where
  Point' := S.Point' ⊕ Fin 2
  Region' := S.Region' ⊕ Fin 2
  diagram := S.diagram.fingerMove hF
  euler := S.diagram.fingerMoveEuler F S.euler 1
  transport := S.transport.fingerMove hF 1
  isFingerMoveSequence := S.isFingerMoveSequence.fingerMove hF
  connected := hc
  cover := exists_sameAlphaComponent_fingerMove_basepoint hF S.cover
  surjective i := by
    obtain ⟨q, hq⟩ := S.surjective i
    exact ⟨Sum.inl q, by simpa using hq⟩
  alphaBoundary_eq P q := by
    rw [PeriodicTransport.alphaBoundary_fingerMove_equiv, fingerMove_alpha]
    rcases q with q | k <;> simp only [Sum.elim_inl, Sum.elim_inr, S.alphaBoundary_eq]

private theorem le_fingerMove [DecidableEq S.Point'] {F : FingerPath S.Point'}
    (hF : S.diagram.IsFingerPath F)
    (hc : (S.diagram.fingerMove hF).HasConnectedRegionBoundaries) : S.Le (S.fingerMove hF hc) := by
  refine ⟨S.transport.extendedBy_fingerMove hF 1, fun h => ?_⟩
  intro r r'
  obtain ⟨r₀, h₀⟩ := exists_sameAlphaComponent_fingerMove_inl hF r
  obtain ⟨r₁, h₁⟩ := exists_sameAlphaComponent_fingerMove_inl hF r'
  exact (h₀.trans ((h r₀ r₁).fingerMove hF)).trans h₁.symm

/-- A finger move keeps the multiplicities of the transported periodic domains on the old
regions. -/
private theorem coe_transport_fingerMove_inl [DecidableEq S.Point'] {F : FingerPath S.Point'}
    (hF : S.diagram.IsFingerPath F) (hc : (S.diagram.fingerMove hF).HasConnectedRegionBoundaries)
    (P : H.periodicDomains) (r : S.Region') :
    ((S.fingerMove hF hc).transport.equiv P : (S.fingerMove hF hc).Region' → ℤ) (Sum.inl r) =
      (S.transport.equiv P : S.Region' → ℤ) r :=
  (congrFun (S.transport.coe_fingerMove_equiv_apply hF 1 P) (Sum.inl r)).trans
    (S.diagram.fingerMoveDomain_inl F _ r)

/-- The first new point of a finger move is on the `α`-curve of the finger. -/
private theorem diagram_fingerMove_alpha_inr_zero [DecidableEq S.Point'] {F : FingerPath S.Point'}
    (hF : S.diagram.IsFingerPath F)
    (hc : (S.diagram.fingerMove hF).HasConnectedRegionBoundaries) :
    (S.fingerMove hF hc).diagram.alpha (Sum.inr 0 : S.Point' ⊕ Fin 2) =
      S.diagram.alpha F.alphaStart := by
  simp [fingerMove]

/-- **Pushing a finger along a path of regions** starting to the left of the `α`-arc at `p` gives a
region on which the transported periodic domains `P` have their multiplicity on the last region of
the path, lowered by the multiplicity of the `α`-curve of `p` in their boundary. -/
private theorem exists_push_of_isRegionPath (k : ℕ) : ∀ (S : Stage H χ a) (p : S.Point')
    (f : ℕ → S.Region'), S.diagram.IsRegionPath k p f →
    ∃ S' : Stage H χ a, S.Le S' ∧ S'.Has fun P =>
      (S.transport.equiv P : S.Region' → ℤ) (f k) - a (S.diagram.alpha p) P := by
  induction k with
  | zero =>
    intro S p f hf
    refine ⟨S, .refl S, S.diagram.alphaRight p, fun P => ?_⟩
    simp only [← S.alphaBoundary_eq, alphaBoundary_apply, hf.zero]
    ring
  | succ k ih =>
    intro S p f hf
    classical
    by_cases hp : S.diagram.alphaRight p = S.diagram.alphaLeft p
    · refine ⟨S, .refl S, f (k + 1), fun P => ?_⟩
      simp only [← S.alphaBoundary_eq, alphaBoundary_apply, hp]
      ring
    -- The step across a `β`-arc having the finger on its right.
    have step (S : Stage H χ a) (p : S.Point') (f : ℕ → S.Region')
        (hf : S.diagram.IsRegionPath (k + 1) p f)
        (hp : S.diagram.alphaRight p ≠ S.diagram.alphaLeft p) (b : S.Point')
        (hb₁ : S.diagram.betaLeft b = f 1) (hb₀ : S.diagram.betaRight b = f 0) :
        ∃ S' : Stage H χ a, S.Le S' ∧ S'.Has fun P =>
          (S.transport.equiv P : S.Region' → ℤ) (f (k + 1)) - a (S.diagram.alpha p) P := by
      obtain ⟨F, rfl, rfl, hF, hc⟩ := S.connected.exists_isFingerPath (hb₀.trans hf.zero).symm hp
        (hb₁ ▸ hf.ne (Nat.zero_le k))
      obtain ⟨S', hS', h⟩ := ih (S.fingerMove hF hc) (Sum.inr 0) _ (hf.fingerMove hF hb₁)
      refine ⟨S', (S.le_fingerMove hF hc).trans hS', h.congr fun P => ?_⟩
      rw [S.coe_transport_fingerMove_inl hF hc, S.diagram_fingerMove_alpha_inr_zero hF hc]
    obtain ⟨b, ⟨hb₁, hb₀⟩ | ⟨hb₀, hb₁⟩⟩ := hf.exists_arc 0 (by omega)
    · exact step S p f hf hp b hb₁ hb₀
    · -- Across a `β`-arc having the finger on its left, reverse the `β`-curves first.
      obtain ⟨S', hS', h⟩ := step S.reverseBeta p f hf.reverseBeta (by simpa [reverseBeta] using hp)
        (S.diagram.betaNext b) (by simpa [reverseBeta] using hb₁)
        (by simpa [reverseBeta] using hb₀)
      refine ⟨S', S.le_reverseBeta.trans hS', h.congr fun P => ?_⟩
      rw [S.coe_transport_reverseBeta, S.diagram_reverseBeta_alpha]

/-- Pushing a finger of the `α`-arc at `p` into a region `r` of the component of `Σ - α` to the left
of this arc. -/
private theorem exists_push {p : S.Point'} {r : S.Region'}
    (h : S.diagram.SameAlphaComponent (S.diagram.alphaLeft p) r) :
    ∃ S' : Stage H χ a, S.Le S' ∧ S'.Has fun P =>
      (S.transport.equiv P : S.Region' → ℤ) r - a (S.diagram.alpha p) P := by
  obtain ⟨k, f, hf, rfl⟩ := h.exists_isRegionPath
  exact exists_push_of_isRegionPath k S p f hf

/-- Pushing a finger of `αᵢ` into the region of a basepoint gives a region with multiplicity
`-aᵢ`. -/
private theorem exists_has_neg (i : Fin n) :
    ∃ S' : Stage H χ a, S.Le S' ∧ S'.Has fun P => -a i P := by
  obtain ⟨p, rfl⟩ := S.surjective i
  obtain ⟨z, hz⟩ := S.cover (S.diagram.alphaLeft p)
  obtain ⟨S', hS', h⟩ := S.exists_push hz
  refine ⟨S', hS', h.congr fun P => ?_⟩
  rw [basepoint_eq_zero_of_mem_periodicDomains (S.transport.equiv P).property, zero_sub]

/-- When `Σ - α` is connected, winding `αᵢ` in one direction `N` times gives a region with
multiplicity `-N aᵢ`. -/
private theorem exists_has_neg_mul (hS : S.IsAlphaConnected) (i : Fin n) (N : ℕ) :
    ∃ S' : Stage H χ a, S.Le S' ∧ S'.Has fun P => -(N * a i P) := by
  induction N with
  | zero =>
    obtain ⟨p, -⟩ := S.surjective i
    obtain ⟨z, -⟩ := S.cover (S.diagram.alphaLeft p)
    exact ⟨S, .refl S, S.diagram.basepoint z, fun P => by
      simp [basepoint_eq_zero_of_mem_periodicDomains (S.transport.equiv P).property]⟩
  | succ N ih =>
    obtain ⟨S', hS', r, hr⟩ := ih
    obtain ⟨p, rfl⟩ := S'.surjective i
    obtain ⟨S'', hS'', h⟩ := S'.exists_push (hS'.2 hS (S'.diagram.alphaLeft p) r)
    refine ⟨S'', hS'.trans hS'', h.congr fun P => ?_⟩
    rw [hr]
    push_cast
    ring

/-- Winding one curve after the other: regions found for each `i` separately, starting from any
stage, are all found in a single stage. -/
private theorem exists_forall_has {f : Fin n → H.periodicDomains → ℤ} {Q : Stage H χ a → Prop}
    (hQ : ∀ {S S' : Stage H χ a}, S.Le S' → Q S → Q S')
    (h : ∀ S : Stage H χ a, Q S → ∀ i, ∃ S' : Stage H χ a, S.Le S' ∧ S'.Has (f i)) (hS : Q S) :
    ∃ S' : Stage H χ a, S.Le S' ∧ ∀ i, S'.Has (f i) := by
  suffices ∀ t : Finset (Fin n), ∃ S' : Stage H χ a, S.Le S' ∧ ∀ i ∈ t, S'.Has (f i) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨S, .refl S, by simp⟩
  | insert i t _ ih =>
    obtain ⟨S', hS', h'⟩ := ih
    obtain ⟨S'', hS'', h''⟩ := h S' (hQ hS' hS) i
    refine ⟨S'', hS'.trans hS'', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    exacts [h'', hS''.has (h' j hj)]

/-- **Winding in both directions.** If one can wind each curve in the direction in which the
multiplicities `-g i` appear, for every diagram and both orientations of the `α`-curves, then a
single stage has regions of multiplicities `g i` and `-g i` for all `i`. -/
private theorem exists_forall_has_and_has_neg {S : Stage H χ a} {c : ℤ}
    {Q : ∀ {b : Fin n → H.periodicDomains → ℤ}, Stage H χ b → Prop}
    (hQ : ∀ {b b' : Fin n → H.periodicDomains → ℤ} {S : Stage H χ b} {S' : Stage H χ b'},
      S.Le S' → Q S → Q S')
    (h : ∀ {b : Fin n → H.periodicDomains → ℤ} (S : Stage H χ b), Q S → ∀ i,
      ∃ S' : Stage H χ b, S.Le S' ∧ S'.Has fun P => -(c * b i P)) (hS : Q S) :
    ∃ S' : Stage H χ (-a), (∀ i, S'.Has fun P => c * a i P) ∧
      ∀ i, S'.Has fun P => -(c * a i P) := by
  obtain ⟨S₁, hS₁, h₁⟩ := S.exists_forall_has hQ (fun S hS => h S hS) hS
  have hle := hS₁.trans S₁.le_reverseAlpha
  obtain ⟨S₂, hS₂, h₂⟩ := S₁.reverseAlpha.exists_forall_has hQ (fun S hS => h S hS) (hQ hle hS)
  exact ⟨S₂, fun i => (h₂ i).congr fun P => by simp, fun i =>
    (S₁.le_reverseAlpha.trans hS₂).has (h₁ i)⟩

end Stage

/-- The initial stage: no finger moves. -/
private def Stage.initial (hc : H.HasConnectedRegionBoundaries)
    (hα : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) {s : Fin n → Point}
    (hs : ∀ i, H.alpha (s i) = i) :
    Stage H χ fun i P => H.periodicAlphaMultiplicity s i P where
  Point' := Point
  Region' := Region
  diagram := H
  euler := χ
  transport := .refl H χ
  isFingerMoveSequence := .refl
  connected := hc
  cover := hα
  surjective i := ⟨s i, hs i⟩
  alphaBoundary_eq P q := by
    simp [alphaBoundary_eq_alphaMultiplicity_alpha hs P.property q]

end Stage

public section Admissible

/-! ### Admissible diagrams -/

variable (χ)

/-- **Weakly admissible diagrams by finger moves.** Let the boundary of every region of `H` be a
single closed walk for some signs of the crossings compatible with the labels, let every `α`-curve
have an intersection point, and let every component of `Σ - α` and every component of `Σ - β`
contain a basepoint. Then a sequence of finger moves leads from `H` to a weakly admissible diagram
with the same property of the boundaries of its regions.

This is the winding construction of [Ozsváth–Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Lemma 5.2], carried out on the incidence data. The signs need not be
the geometric ones, see `TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries`, and the moves
are isotopies on the surface under the condition stated at
`TauCeti.HeegaardRegionSystem.PeriodicTransport.IsFingerMoveSequence`. -/
theorem HasConnectedRegionBoundaries.exists_isFingerMoveSequence_weaklyAdmissible
    (hc : H.HasConnectedRegionBoundaries) (hs : Function.Surjective H.alpha)
    (hα : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z))
    (hβ : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) :
    ∃ (Point' : Type u) (Region' : Type v) (_ : Fintype Point') (_ : Fintype Region')
      (_ : DecidableEq Region') (H' : HeegaardRegionSystem n Point' Region' Basepoint)
      (χ' : Region' → ℤ) (T : PeriodicTransport H χ H' χ'),
      T.IsFingerMoveSequence ∧ H'.HasConnectedRegionBoundaries ∧ H'.WeaklyAdmissible := by
  choose s hs using hs
  obtain ⟨S, hp, hn⟩ := Stage.exists_forall_has_and_has_neg (c := 1) (Q := fun _ => True)
    (S := Stage.initial (χ := χ) hc hα hs) (fun _ _ => trivial)
    (fun S _ i => by simpa using S.exists_has_neg i) trivial
  let _ := S.fintypePoint
  let _ := S.fintypeRegion
  let _ := S.decidableEqRegion
  refine ⟨_, _, _, _, _, _, _, S.transport, S.isFingerMoveSequence, S.connected,
    weaklyAdmissible_iff.2 fun D hD hD0 => ?_⟩
  obtain ⟨P, hP⟩ := S.transport.equiv.surjective ⟨D, hD⟩
  have hPD (r) : (S.transport.equiv P : S.Region' → ℤ) r = D r := by rw [hP]
  have h0 : P = 0 := eq_zero_of_periodicAlphaMultiplicity_eq_zero hβ hs P fun i => by
    obtain ⟨r, hr⟩ := hp i
    obtain ⟨r', hr'⟩ := hn i
    have h₁ : D r = _ := (hPD r).symm.trans ((hr P).trans (one_mul _))
    have h₂ : D r' = _ := (hPD r').symm.trans ((hr' P).trans (congrArg Neg.neg (one_mul _)))
    have h₃ : 0 ≤ D r := hD0 r
    have h₄ : 0 ≤ D r' := hD0 r'
    omega
  subst h0
  rw [map_zero] at hP
  exact (congrArg Subtype.val hP).symm

/-- **Strongly admissible diagrams by finger moves.** Let the boundary of every region of `H` be a
single closed walk for some signs of the crossings compatible with the labels, let every `α`-curve
have an intersection point, let `Σ - α` be connected, and let every component of `Σ - β` contain a
basepoint. Then a sequence of finger moves leads from `H` to a diagram, with the same property of
the boundaries of its regions, that is weakly admissible and is strongly admissible at every
generator of `H`: one diagram serves all generators of `H`, whatever their `Spinᶜ` structures.

This is the winding construction of [Ozsváth–Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Lemma 5.4], carried out on the incidence data. The signs need not be
the geometric ones, see `TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries`, and the moves
are isotopies on the surface, with `χ'` the Euler characteristics of the new regions, under the
condition stated at `TauCeti.HeegaardRegionSystem.PeriodicTransport.IsFingerMoveSequence`. -/
theorem HasConnectedRegionBoundaries.exists_isFingerMoveSequence_stronglyAdmissible
    (hc : H.HasConnectedRegionBoundaries) (hs : Function.Surjective H.alpha)
    (hα : ∀ r r', H.SameAlphaComponent r r')
    (hβ : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) :
    ∃ (Point' : Type u) (Region' : Type v) (_ : Fintype Point') (_ : Fintype Region')
      (_ : DecidableEq Region') (H' : HeegaardRegionSystem n Point' Region' Basepoint)
      (χ' : Region' → ℤ) (T : PeriodicTransport H χ H' χ'),
      T.IsFingerMoveSequence ∧ H'.HasConnectedRegionBoundaries ∧ H'.WeaklyAdmissible ∧
        ∀ x, H'.StronglyAdmissible χ' (T.generator x) := by
  choose s hs using hs
  obtain ⟨N₁, h₁⟩ :=
    PeriodicTransport.exists_forall_weaklyAdmissible_of_winding_periodicAlphaMultiplicity.{
      u, v, w, u, v, w} H χ hβ hs 0 0
  obtain ⟨N₂, h₂⟩ :=
    PeriodicTransport.exists_forall_stronglyAdmissible_of_winding_periodicAlphaMultiplicity.{
      u, v, w, u, v, w} χ hβ hs 0 0
  obtain ⟨S, hp, hn⟩ := Stage.exists_forall_has_and_has_neg (c := (max N₁ N₂ : ℕ))
    (Q := Stage.IsAlphaConnected)
    (S := Stage.initial (χ := χ) hc (fun r => (hβ r).imp fun z _ => hα r _) hs) (fun h => h.2)
    (fun S hS i => S.exists_has_neg_mul hS i _) hα
  let _ := S.fintypePoint
  let _ := S.fintypeRegion
  let _ := S.decidableEqRegion
  have hp' (i) := (hp i).congr fun P => (zero_add _).symm
  have hn' (i) := (hn i).congr fun P => (zero_sub _).symm
  exact ⟨_, _, _, _, _, _, _, S.transport, S.isFingerMoveSequence, S.connected,
    h₁ _ (le_max_left _ _) S.transport hp' hn', h₂ _ (le_max_right _ _) S.transport hp' hn'⟩

end Admissible

end HeegaardRegionSystem

end TauCeti
