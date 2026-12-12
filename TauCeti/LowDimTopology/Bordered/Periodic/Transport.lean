/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.FingerMove.Left
public import TauCeti.LowDimTopology.Bordered.Winding

/-!
# Transporting periodic domains of bordered diagrams along finger moves

Lipshitz, Ozsváth and Thurston make a bordered Heegaard diagram admissible, or provincially
admissible, by winding its `α`-curves along dual curves away from the boundary, as Ozsváth and
Szabó do for closed diagrams. The winding is a sequence of finger moves, each pushing an
`α`-segment across a `β`-arc. The criteria of `TauCeti.LowDimTopology.Bordered.Winding` take the
result as a hypothesis: a region system `H'` and an additive map from a lattice onto its
(provincial) periodic domains, with regions on which the transported domains `P` have
multiplicities `p_i(P) + N aᵢ(P)` and `q_i(P) - N aᵢ(P)`. This file produces such maps from finger
moves and checks the criteria on them, as `TauCeti.LowDimTopology.Heegaard.Periodic.Transport`
does for closed diagrams.

**Periodic transports.** A periodic transport from `H` to `H'`
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport`) records what a sequence of finger moves
does to the periodic domains: an additive equivalence of the periodic domains that keeps their
border classes, the parts of their boundaries along `∂Σ`. Since the provincial periodic domains are
the periodic domains with vanishing border class, a periodic transport restricts to an equivalence
of the provincial periodic domains
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.provincialEquiv`). Periodic transports
compose (`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.trans`), and a periodic transport
into `H'` extends along every finger move of `H'`, across a `β`-arc having the finger on its right
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.fingerMove`) or on its left
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.leftFingerMove`). Reversing the
`β`-circles changes no periodic domain and no border class, so periodic transports also extend
along it (`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.reverseBeta`).

**The tip of a finger.** After a finger move along `F`, a transported periodic domain `P` has its
old multiplicities on the old regions, and on the tip of the finger
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.fingerMove_equiv_inr_one`) it has the
multiplicity of the region beyond the `β`-arc, lowered by the coefficient `a(P)` of the
`α`-segment of the finger in the boundary of `P`. The three new `α`-segments carry that same
coefficient
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.alphaBoundary_fingerMove_equiv`), and on
a periodic domain it is the multiplicity of the whole `α`-curve
(`TauCeti.BorderedHeegaardRegionSystem.alphaBoundary_eq_alphaMultiplicity_alphaCurve`). So pushing
the finger further, from the `α`-segment around its tip across a `β`-arc beyond which `P` already
has multiplicity `q(P) - k a(P)`, produces a tip of multiplicity `q(P) - (k + 1) a(P)` (in the
namespace `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport`,
`fingerMove_equiv_inr_one_eq_sub_mul`, and `fingerMove_provincialEquiv_inr_one_eq_sub_mul` for the
provincial periodic domains): these are the winding regions of the criteria, one finger move at a
time. A `β`-arc having the finger on its left ends at `F.betaStart`, and the region beyond it is
the region `H'.betaRight (H'.betaNext.symm F.betaStart)` to its right
(`leftFingerMove_equiv_inr_one`); the same step of winding holds
(`leftFingerMove_equiv_inr_one_eq_sub_mul` and `leftFingerMove_provincialEquiv_inr_one_eq_sub_mul`).
Symmetrically, if the `α`-segment of the finger has coefficient `-a(P)` and `P` has multiplicity
`p(P) + k a(P)` beyond the `β`-arc, the tip has multiplicity `p(P) + (k + 1) a(P)`
(`fingerMove_equiv_inr_one_eq_add_mul` and `fingerMove_provincialEquiv_inr_one_eq_add_mul`).

**Admissibility.** For detecting coordinates `aᵢ` on the periodic domains of `H`, there is a single
winding amount `N₀` such that every diagram `H'` reached by a periodic transport and having winding
regions with any `N ≥ N₀` is admissible, and likewise for provincial admissibility and coordinates
on the provincial periodic domains (in the namespace
`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport`, `exists_forall_admissible_of_winding`
and `exists_forall_provinciallyAdmissible_of_winding`). When `Σ - β` is connected the multiplicities
of the `α`-curves, respectively of the `α`-circles, are such coordinates.

Fingers of `α`-segments into the region to their left, across `β`-arcs having it on either side,
produce the regions `q(P) - N a(P)` of the criteria. The steps of winding upwards need an
`α`-segment with coefficient `-a(P)`; reversing `α`-curves provides one, and with it the regions
`p(P) + N a(P)`, in `TauCeti.LowDimTopology.Bordered.Periodic.Transport.ReverseAlpha`. The choice of
the finger paths along a curve dual to an `α`-curve, which places the winding regions in an actual
diagram, is not made here.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport`: an identification of periodic domains
  keeping their border classes.
* `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.provincialEquiv`: its restriction to the
  provincial periodic domains.
* `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.fingerMove` and
  `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.leftFingerMove`: the extensions along
  the finger moves across a `β`-arc having the finger on its right and on its left.
* `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.reverseBeta`: the extension along the
  reversal of the `β`-circles.

## Main results

In the namespace `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport`:

* `fingerMove_equiv_inr_one`: the multiplicity of a transported periodic domain on the tip of the
  finger.
* `fingerMove_equiv_inr_one_eq_sub_mul` and `fingerMove_provincialEquiv_inr_one_eq_sub_mul`: one
  step of winding.
* `leftFingerMove_equiv_inr_one`, `leftFingerMove_equiv_inr_one_eq_sub_mul` and
  `leftFingerMove_provincialEquiv_inr_one_eq_sub_mul`: the same across a `β`-arc having the finger
  on its left.
* `fingerMove_equiv_inr_one_eq_add_mul` and `fingerMove_provincialEquiv_inr_one_eq_add_mul`: one
  step of winding upwards, along an `α`-segment with coefficient `-a(P)`.
* `exists_forall_admissible_of_winding` and `exists_forall_provinciallyAdmissible_of_winding`:
  admissibility and provincial admissibility of diagrams with winding regions reached by a periodic
  transport.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §4.4:
  admissibility and provincial admissibility of bordered Heegaard diagrams, achieved by isotopies
  of the `α`-curves.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5, Lemma 5.2 (weakly admissible
  diagrams by winding) and §7.3 (isotopies as finger moves).
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r u' v' w' r' u'' v'' w'' r''

variable {g g' n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  {Arc' : Type u'} {AlphaCircle' : Type v'} {Point' : Type w'} {Region' : Type r'}

/-- A **periodic transport** from `H` to `H'`, as produced by a sequence of finger moves: an
identification of the periodic domains of `H` with those of `H'` keeping their border classes. -/
@[ext]
structure PeriodicTransport (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
    (H' : BorderedHeegaardRegionSystem g' n Arc' AlphaCircle' Point' Region') where
  /-- The identification of the periodic domains. -/
  equiv : H.periodicDomains ≃+ H'.periodicDomains
  /-- A transported periodic domain has the old border class. -/
  borderClass_equiv (P : H.periodicDomains) :
    H'.borderClass (equiv P : Region' → ℤ) = H.borderClass P

namespace PeriodicTransport

attribute [simp] borderClass_equiv

variable {H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region}
  {H' : BorderedHeegaardRegionSystem g' n Arc' AlphaCircle' Point' Region'}

section Provincial

variable (T : PeriodicTransport H H')

/-- A transported periodic domain is provincial exactly when the original one is. -/
theorem mem_provincialPeriodicDomains_equiv_iff (P : H.periodicDomains) :
    (T.equiv P : Region' → ℤ) ∈ H'.provincialPeriodicDomains ↔
      (P : Region → ℤ) ∈ H.provincialPeriodicDomains := by
  simp only [mem_provincialPeriodicDomains_iff, SetLike.coe_mem, true_and, T.borderClass_equiv]

/-- **The provincial periodic domains** of `H` and `H'` are identified by a periodic transport:
they are the periodic domains with vanishing border class. -/
def provincialEquiv : H.provincialPeriodicDomains ≃+ H'.provincialPeriodicDomains where
  toFun P := ⟨T.equiv ⟨P, provincialPeriodicDomains_le_periodicDomains _ P.property⟩,
    (T.mem_provincialPeriodicDomains_equiv_iff _).mpr P.property⟩
  invFun P := ⟨T.equiv.symm ⟨P, provincialPeriodicDomains_le_periodicDomains _ P.property⟩, by
    rw [← T.mem_provincialPeriodicDomains_equiv_iff, AddEquiv.apply_symm_apply]
    exact P.property⟩
  left_inv P := by simp
  right_inv P := by simp
  map_add' P Q := Subtype.ext <| by
    simp only [AddSubgroup.coe_add]
    exact congrArg Subtype.val (map_add T.equiv ⟨P, _⟩ ⟨Q, _⟩)

@[simp]
theorem coe_provincialEquiv_apply (P : H.provincialPeriodicDomains) :
    (T.provincialEquiv P : Region' → ℤ) =
      T.equiv ⟨P, provincialPeriodicDomains_le_periodicDomains _ P.property⟩ :=
  (rfl)

@[simp]
theorem coe_provincialEquiv_symm_apply (P : H'.provincialPeriodicDomains) :
    (T.provincialEquiv.symm P : Region → ℤ) =
      T.equiv.symm ⟨P, provincialPeriodicDomains_le_periodicDomains _ P.property⟩ :=
  (rfl)

end Provincial

section Composition

variable (H) in
/-- The identity periodic transport. -/
def refl : PeriodicTransport H H where
  equiv := AddEquiv.refl _
  borderClass_equiv _ := rfl

@[simp]
theorem refl_equiv : (refl H).equiv = AddEquiv.refl _ :=
  (rfl)

variable {Arc'' : Type u''} {AlphaCircle'' : Type v''} {Point'' : Type w''} {Region'' : Type r''}
  {g'' : ℕ} {H'' : BorderedHeegaardRegionSystem g'' n Arc'' AlphaCircle'' Point'' Region''}

/-- The composition of two periodic transports. -/
def trans (T : PeriodicTransport H H') (T' : PeriodicTransport H' H'') :
    PeriodicTransport H H'' where
  equiv := T.equiv.trans T'.equiv
  borderClass_equiv P := (T'.borderClass_equiv _).trans (T.borderClass_equiv P)

@[simp]
theorem trans_equiv (T : PeriodicTransport H H') (T' : PeriodicTransport H' H'') :
    (T.trans T').equiv = T.equiv.trans T'.equiv :=
  (rfl)

end Composition

section FingerMove

variable [DecidableEq Point'] [DecidableEq Arc'] {F : FingerPath Point' Arc' n}
  (T : PeriodicTransport H H') (hF : H'.IsFingerPath F)

/-- The extension of a periodic transport into `H'` along a finger move of `H'`. -/
def fingerMove : PeriodicTransport H (H'.fingerMove hF) where
  equiv := T.equiv.trans (H'.fingerMovePeriodicDomainsEquiv hF)
  borderClass_equiv P := by
    rw [AddEquiv.trans_apply, coe_fingerMovePeriodicDomainsEquiv_apply,
      borderClass_fingerMove_fingerMoveDomain, T.borderClass_equiv]

@[simp]
theorem coe_fingerMove_equiv_apply (P : H.periodicDomains) :
    ((T.fingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) = H'.fingerMoveDomain F (T.equiv P) := by
  simp [fingerMove]

/-- **The tip of a finger.** After a finger move, a transported periodic domain has on the tip of
the finger the multiplicity of the region beyond the `β`-arc, lowered by the coefficient of the
`α`-segment of the finger in its boundary. -/
theorem fingerMove_equiv_inr_one (P : H.periodicDomains) :
    ((T.fingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      (T.equiv P : Region' → ℤ) (H'.betaLeft F.betaStart) -
        H'.alphaBoundary (T.equiv P) F.alphaStart := by
  rw [coe_fingerMove_equiv_apply, fingerMoveDomain_inr_one_eq_sub_alphaBoundary]

/-- After a finger move, the `α`-boundary of a transported periodic domain is the old one, with the
coefficient of the `α`-segment of the finger on each of the three new segments. -/
theorem alphaBoundary_fingerMove_equiv (P : H.periodicDomains) :
    (H'.fingerMove hF).alphaBoundary ((T.fingerMove hF).equiv P) =
      Sum.elim (H'.alphaBoundary (T.equiv P))
          (fun _ => H'.alphaBoundary (T.equiv P) F.alphaStart) ∘
        fingerMoveNodeEquiv := by
  rw [coe_fingerMove_equiv_apply, alphaBoundary_fingerMove_fingerMoveDomain]

/-- **One step of winding.** If a transported periodic domain `P` has multiplicity
`q(P) - k a(P)` on the region beyond the `β`-arc of a finger move, and the `α`-segment of the
finger has coefficient `a(P)` in its boundary, then after the finger move it has multiplicity
`q(P) - (k + 1) a(P)` on the tip of the finger. -/
theorem fingerMove_equiv_inr_one_eq_sub_mul {q a : H.periodicDomains →+ ℤ} {k : ℤ}
    (hq : ∀ P, (T.equiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = q P - k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.equiv P) F.alphaStart = a P) (P : H.periodicDomains) :
    ((T.fingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) = q P - (k + 1) * a P := by
  rw [fingerMove_equiv_inr_one, hq, ha]
  ring

/-- **One step of winding, for provincial periodic domains.** If a transported provincial periodic
domain `P` has multiplicity `q(P) - k a(P)` on the region beyond the `β`-arc of a finger move, and
the `α`-segment of the finger has coefficient `a(P)` in its boundary, then after the finger move it
has multiplicity `q(P) - (k + 1) a(P)` on the tip of the finger. -/
theorem fingerMove_provincialEquiv_inr_one_eq_sub_mul {q a : H.provincialPeriodicDomains →+ ℤ}
    {k : ℤ}
    (hq : ∀ P, (T.provincialEquiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = q P - k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.provincialEquiv P) F.alphaStart = a P)
    (P : H.provincialPeriodicDomains) :
    ((T.fingerMove hF).provincialEquiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      q P - (k + 1) * a P := by
  rw [coe_provincialEquiv_apply, fingerMove_equiv_inr_one, ← coe_provincialEquiv_apply, hq, ha]
  ring

/-- **One step of winding upwards.** If the `α`-segment of a finger has coefficient `-a(P)` in the
boundary of a transported periodic domain `P`, which has multiplicity `p(P) + k a(P)` on the region
beyond the `β`-arc of the finger, then after the finger move it has multiplicity
`p(P) + (k + 1) a(P)` on the tip of the finger. -/
theorem fingerMove_equiv_inr_one_eq_add_mul {p a : H.periodicDomains →+ ℤ} {k : ℤ}
    (hp : ∀ P, (T.equiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = p P + k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.equiv P) F.alphaStart = -a P) (P : H.periodicDomains) :
    ((T.fingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) = p P + (k + 1) * a P := by
  rw [fingerMove_equiv_inr_one, hp, ha]
  ring

/-- **One step of winding upwards, for provincial periodic domains.** If the `α`-segment of a
finger has coefficient `-a(P)` in the boundary of a transported provincial periodic domain `P`,
which has multiplicity `p(P) + k a(P)` on the region beyond the `β`-arc of the finger, then after
the finger move it has multiplicity `p(P) + (k + 1) a(P)` on the tip of the finger. -/
theorem fingerMove_provincialEquiv_inr_one_eq_add_mul {p a : H.provincialPeriodicDomains →+ ℤ}
    {k : ℤ}
    (hp : ∀ P, (T.provincialEquiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = p P + k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.provincialEquiv P) F.alphaStart = -a P)
    (P : H.provincialPeriodicDomains) :
    ((T.fingerMove hF).provincialEquiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      p P + (k + 1) * a P := by
  rw [coe_provincialEquiv_apply, fingerMove_equiv_inr_one, ← coe_provincialEquiv_apply, hp, ha]
  ring

end FingerMove

section ReverseBeta

variable (T : PeriodicTransport H H')

/-- A periodic transport into `H'` is one into `H'.reverseBeta`, which has the same periodic domains
and border classes. -/
def reverseBeta : PeriodicTransport H H'.reverseBeta where
  equiv := T.equiv.trans (AddEquiv.addSubgroupCongr H'.periodicDomains_reverseBeta.symm)
  borderClass_equiv P := by
    rw [AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply, borderClass_reverseBeta,
      T.borderClass_equiv]

@[simp]
theorem coe_reverseBeta_equiv_apply (P : H.periodicDomains) :
    (T.reverseBeta.equiv P : Region' → ℤ) = T.equiv P := by
  rw [reverseBeta, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]

end ReverseBeta

section LeftFingerMove

variable [DecidableEq Point'] [DecidableEq Arc'] {F : FingerPath Point' Arc' n}
  (T : PeriodicTransport H H') (hF : H'.reverseBeta.IsFingerPath F)

/-- The extension of a periodic transport into `H'` along a finger move of `H'` across a `β`-arc
having the finger on its left. -/
def leftFingerMove : PeriodicTransport H (H'.leftFingerMove hF) where
  equiv := T.equiv.trans (H'.leftFingerMovePeriodicDomainsEquiv hF)
  borderClass_equiv P := by
    rw [AddEquiv.trans_apply, coe_leftFingerMovePeriodicDomainsEquiv_apply,
      borderClass_leftFingerMove_fingerMoveDomain, T.borderClass_equiv]

@[simp]
theorem coe_leftFingerMove_equiv_apply (P : H.periodicDomains) :
    ((T.leftFingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) =
      H'.reverseBeta.fingerMoveDomain F (T.equiv P) := by
  simp [leftFingerMove]

/-- **The tip of a finger across a `β`-arc having the finger on its left.** After the move, a
transported periodic domain has on the tip of the finger the multiplicity of the region beyond the
`β`-arc, which ends at `F.betaStart` and has that region on its right, lowered by the coefficient
of the `α`-segment of the finger in its boundary. -/
theorem leftFingerMove_equiv_inr_one (P : H.periodicDomains) :
    ((T.leftFingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      (T.equiv P : Region' → ℤ) (H'.betaRight (H'.betaNext.symm F.betaStart)) -
        H'.alphaBoundary (T.equiv P) F.alphaStart := by
  rw [coe_leftFingerMove_equiv_apply, fingerMoveDomain_inr_one_eq_sub_alphaBoundary,
    reverseBeta_betaLeft, alphaBoundary_reverseBeta]

/-- After a left finger move, the `α`-boundary of a transported periodic domain is the old one,
with the coefficient of the `α`-segment of the finger on each of the three new segments. -/
theorem alphaBoundary_leftFingerMove_equiv (P : H.periodicDomains) :
    (H'.leftFingerMove hF).alphaBoundary ((T.leftFingerMove hF).equiv P) =
      Sum.elim (H'.alphaBoundary (T.equiv P))
          (fun _ => H'.alphaBoundary (T.equiv P) F.alphaStart) ∘
        fingerMoveNodeEquiv := by
  rw [coe_leftFingerMove_equiv_apply, leftFingerMove_def, alphaBoundary_reverseBeta,
    alphaBoundary_fingerMove_fingerMoveDomain, alphaBoundary_reverseBeta]

/-- **One step of winding across a `β`-arc having the finger on its left.** If a transported
periodic domain `P` has multiplicity `q(P) - k a(P)` on the region beyond the `β`-arc, and the
`α`-segment of the finger has coefficient `a(P)` in its boundary, then after the move it has
multiplicity `q(P) - (k + 1) a(P)` on the tip of the finger. -/
theorem leftFingerMove_equiv_inr_one_eq_sub_mul {q a : H.periodicDomains →+ ℤ} {k : ℤ}
    (hq : ∀ P, (T.equiv P : Region' → ℤ) (H'.betaRight (H'.betaNext.symm F.betaStart)) =
      q P - k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.equiv P) F.alphaStart = a P) (P : H.periodicDomains) :
    ((T.leftFingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) = q P - (k + 1) * a P := by
  rw [leftFingerMove_equiv_inr_one, hq, ha]
  ring

/-- **One step of winding across a `β`-arc having the finger on its left, for provincial periodic
domains.** If a transported provincial periodic domain `P` has multiplicity `q(P) - k a(P)` on the
region beyond the `β`-arc, and the `α`-segment of the finger has coefficient `a(P)` in its
boundary, then after the move it has multiplicity `q(P) - (k + 1) a(P)` on the tip of the
finger. -/
theorem leftFingerMove_provincialEquiv_inr_one_eq_sub_mul
    {q a : H.provincialPeriodicDomains →+ ℤ} {k : ℤ}
    (hq : ∀ P, (T.provincialEquiv P : Region' → ℤ) (H'.betaRight (H'.betaNext.symm F.betaStart)) =
      q P - k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.provincialEquiv P) F.alphaStart = a P)
    (P : H.provincialPeriodicDomains) :
    ((T.leftFingerMove hF).provincialEquiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      q P - (k + 1) * a P := by
  rw [coe_provincialEquiv_apply, leftFingerMove_equiv_inr_one, ← coe_provincialEquiv_apply, hq,
    ha]
  ring

end LeftFingerMove

section Winding

variable {ι : Type*} [Finite ι]

variable (H) in
/-- **Admissibility by winding, along a periodic transport.** Let the coordinates `aᵢ` detect the
periodic domains of `H`. Then there is `N₀` such that, for every `N ≥ N₀`, a bordered diagram `H'`
reached from `H` by a periodic transport is admissible as soon as, for each `i`, there are regions
of `H'` on which the transported periodic domains `P` have multiplicities `p_i(P) + N aᵢ(P)` and
`q_i(P) - N aᵢ(P)`. -/
theorem exists_forall_admissible_of_winding {a : ι → H.periodicDomains →+ ℤ}
    (ha : ∀ P, (∀ i, a i P = 0) → P = 0) (p q : ι → H.periodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {g' : ℕ} {Arc' : Type u'} {AlphaCircle' : Type v'}
      {Point' : Type w'} {Region' : Type r'}
      {H' : BorderedHeegaardRegionSystem g' n Arc' AlphaCircle' Point' Region'}
      (T : PeriodicTransport H H'),
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = p i P + N * a i P) →
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = q i P - N * a i P) → H'.Admissible := by
  obtain ⟨N₀, hN₀⟩ := BorderedHeegaardRegionSystem.exists_forall_admissible_of_winding ha p q
  exact ⟨N₀, fun N hN _ _ _ _ _ H' T hp hq =>
    hN₀ N hN H' (H'.periodicDomains.subtype.comp T.equiv.toAddMonoidHom)
      (fun D hD => ⟨T.equiv.symm ⟨D, hD⟩, by simp⟩) hp hq⟩

variable (H) in
/-- **Provincial admissibility by winding, along a periodic transport.** Let the coordinates `aᵢ`
detect the provincial periodic domains of `H`. Then there is `N₀` such that, for every `N ≥ N₀`, a
bordered diagram `H'` reached from `H` by a periodic transport is provincially admissible as soon
as, for each `i`, there are regions of `H'` on which the transported provincial periodic domains `P`
have multiplicities `p_i(P) + N aᵢ(P)` and `q_i(P) - N aᵢ(P)`. -/
theorem exists_forall_provinciallyAdmissible_of_winding
    {a : ι → H.provincialPeriodicDomains →+ ℤ} (ha : ∀ P, (∀ i, a i P = 0) → P = 0)
    (p q : ι → H.provincialPeriodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {g' : ℕ} {Arc' : Type u'} {AlphaCircle' : Type v'}
      {Point' : Type w'} {Region' : Type r'}
      {H' : BorderedHeegaardRegionSystem g' n Arc' AlphaCircle' Point' Region'}
      (T : PeriodicTransport H H'),
      (∀ i, ∃ r, ∀ P, (T.provincialEquiv P : Region' → ℤ) r = p i P + N * a i P) →
      (∀ i, ∃ r, ∀ P, (T.provincialEquiv P : Region' → ℤ) r = q i P - N * a i P) →
      H'.ProvinciallyAdmissible := by
  obtain ⟨N₀, hN₀⟩ :=
    BorderedHeegaardRegionSystem.exists_forall_provinciallyAdmissible_of_winding ha p q
  exact ⟨N₀, fun N hN _ _ _ _ _ H' T hp hq =>
    hN₀ N hN H' (H'.provincialPeriodicDomains.subtype.comp T.provincialEquiv.toAddMonoidHom)
      (fun D hD => ⟨T.provincialEquiv.symm ⟨D, hD⟩, by simp⟩) hp hq⟩

variable {s : AlphaCircle → Point}

variable (H) in
/-- **Admissibility by winding along curves dual to all the `α`-curves, along a periodic
transport.** Let `Σ - β` be connected in `H`, with a point `s c` on each `α`-circle `c`. Then there
is `N₀` such that, for every `N ≥ N₀`, a bordered diagram `H'` reached from `H` by a periodic
transport is admissible as soon as, for each `α`-curve `c` of `H`, there are regions of `H'` on
which the transported periodic domains `P` have multiplicities `p_c(P) + N a_c(P)` and
`q_c(P) - N a_c(P)`, where `a_c(P)` is the multiplicity of `c` in the boundary of `P`. -/
theorem exists_forall_admissible_of_winding_alphaCurve [Finite Arc] [Finite AlphaCircle]
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0))
    (hs : ∀ c, H.alpha (s c) = .inr c) (p q : Arc ⊕ AlphaCircle → H.periodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {g' : ℕ} {Arc' : Type u'} {AlphaCircle' : Type v'}
      {Point' : Type w'} {Region' : Type r'}
      {H' : BorderedHeegaardRegionSystem g' n Arc' AlphaCircle' Point' Region'}
      (T : PeriodicTransport H H'),
      (∀ c, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r =
        p c P + N * H.periodicAlphaMultiplicity s c P) →
      (∀ c, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r =
        q c P - N * H.periodicAlphaMultiplicity s c P) → H'.Admissible :=
  exists_forall_admissible_of_winding H (eq_zero_of_periodicAlphaMultiplicity_eq_zero hconn hs) p q

variable (H) in
/-- **Provincial admissibility by winding along curves dual to the `α`-circles, along a periodic
transport.** Let `Σ - β` be connected in `H`, with a point `s c` on each `α`-circle `c`. Then there
is `N₀` such that, for every `N ≥ N₀`, a bordered diagram `H'` reached from `H` by a periodic
transport is provincially admissible as soon as, for each `α`-circle `c` of `H`, there are regions
of `H'` on which the transported provincial periodic domains `P` have multiplicities
`p_c(P) + N a_c(P)` and `q_c(P) - N a_c(P)`, where `a_c(P)` is the multiplicity of `c` in the
boundary of `P`. No winding along the `α`-arcs is needed. -/
theorem exists_forall_provinciallyAdmissible_of_winding_alphaCircle [Finite AlphaCircle]
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0))
    (hs : ∀ c, H.alpha (s c) = .inr c) (p q : AlphaCircle → H.provincialPeriodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {g' : ℕ} {Arc' : Type u'} {AlphaCircle' : Type v'}
      {Point' : Type w'} {Region' : Type r'}
      {H' : BorderedHeegaardRegionSystem g' n Arc' AlphaCircle' Point' Region'}
      (T : PeriodicTransport H H'),
      (∀ c, ∃ r, ∀ P, (T.provincialEquiv P : Region' → ℤ) r =
        p c P + N * H.provincialAlphaMultiplicity s c P) →
      (∀ c, ∃ r, ∀ P, (T.provincialEquiv P : Region' → ℤ) r =
        q c P - N * H.provincialAlphaMultiplicity s c P) → H'.ProvinciallyAdmissible :=
  exists_forall_provinciallyAdmissible_of_winding H
    (eq_zero_of_provincialAlphaMultiplicity_eq_zero hconn hs) p q

end Winding

end PeriodicTransport

end BorderedHeegaardRegionSystem

end TauCeti
