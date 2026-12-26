/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Left
public import TauCeti.LowDimTopology.Heegaard.Periodic.Lattice
public import TauCeti.LowDimTopology.Heegaard.Winding

/-!
# Transporting periodic domains along finger moves, and admissibility by winding

Ozsváth and Szabó make a pointed Heegaard diagram admissible by winding its `α`-curves along
curves dual to them. Winding is an isotopy of the `α`-curves away from the basepoint, creating
intersection points in pairs: a sequence of finger moves, each pushing an `α`-arc across a
`β`-arc. The criteria of `TauCeti.LowDimTopology.Heegaard.Winding` take the result of this
isotopy as a hypothesis: a region system `H'` and an additive map `e : L →+ (Region' → ℤ)` from a
lattice `L` onto its periodic domains, with prescribed Maslov indices and with regions on which
`e P` has multiplicities `p_i(P) + N aᵢ(P)` and `q_i(P) - N aᵢ(P)`. This file produces such
transports from finger moves and checks the criteria on them.

**Periodic transports.** A periodic transport from `H` to `H'`
(`TauCeti.HeegaardRegionSystem.PeriodicTransport`) records what a sequence of moves does to the
periodic domains: an additive equivalence of the periodic domains, a map sending the generators
of `H` to generators of `H'`, and the law that transported periodic domains keep their Maslov
indices at transported generators, for Euler characteristics `χ` of the regions of `H` and `χ'` of
those of `H'`. Periodic transports compose
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.trans`), and a periodic transport into `H'`
extends along every finger move of `H'`, across a `β`-arc having the finger on its right
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.fingerMove`) or on its left
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.leftFingerMove`), with the Euler characteristics
`TauCeti.HeegaardRegionSystem.fingerMoveEuler` of the new regions. Reversing the `β`-curves
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.reverseBeta`), reversing some of the `α`-curves
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.reverseAlpha`) or exchanging the roles of the two
families of curves (`TauCeti.HeegaardRegionSystem.PeriodicTransport.swap`) changes no periodic
domain, so periodic transports extend along these too. Compositions of these steps give the finger
moves of `β`-arcs across `α`-arcs, as finger moves of `H'.swap`, and the finger moves of `α`-arcs
into the region to their right, as finger moves of `H'.reverseAlpha Finset.univ`, in which all
`α`-curves are reversed. The number of curves may change along a periodic transport, as it does
under stabilization; periodic transports along handle slides and stabilizations are in
`TauCeti.LowDimTopology.Heegaard.Periodic.Transport.HandleSlide` and
`TauCeti.LowDimTopology.Heegaard.Periodic.Transport.Stabilization`.

**Extensions.** A periodic transport `T` is extended by a periodic transport `T'` with the same
source (`TauCeti.HeegaardRegionSystem.PeriodicTransport.ExtendedBy`) when every region of the target
of `T` has a counterpart in the target of `T'` on which the transported periodic domains have the
same multiplicities. The extensions along reversals, exchanges and finger moves extend the original
transport, the old regions keeping their labels
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.extendedBy_fingerMove`), and extensions compose.
So a region on which the transported periodic domains have prescribed multiplicities persists along
every sequence of the moves that have such extensions (finger moves, reversals, exchanges, and the
handle slides, stabilizations and destabilizations of the two files named above)
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.ExtendedBy.exists_apply_eq`).

**The tip of a finger.** After a finger move along `F`, a transported periodic domain `P` has its
old multiplicities on the old regions, and on the tip of the finger
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.fingerMove_equiv_inr_one`) it has the multiplicity
of the region beyond the `β`-arc, lowered by the coefficient `a(P)` of the `α`-arc of the finger in
the boundary of `P`. The three new `α`-arcs carry that same coefficient
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.alphaBoundary_fingerMove_equiv`), and on a periodic
domain it is the multiplicity of the whole `α`-curve
(`TauCeti.HeegaardRegionSystem.alphaBoundary_eq_alphaMultiplicity_alpha`). So pushing the finger
further, from the `α`-arc around its tip across a `β`-arc beyond which `P` already has
multiplicity `q(P) - k a(P)`, produces a tip of multiplicity `q(P) - (k + 1) a(P)`
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.fingerMove_equiv_inr_one_eq_sub_mul`): these are
the winding regions of the criteria, one finger move at a time. In the diagram with the `α`-curves
reversed the coefficients of the `α`-arcs change sign, so the same steps there produce regions of
multiplicity `p(P) + k a(P)`.

**Admissibility.** For a lattice `L = H.periodicDomains` with detecting coordinates `aᵢ`, there is a
single winding amount `N₀` such that every diagram `H'` reached by a periodic transport and having
winding regions with any `N ≥ N₀` is weakly admissible
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.exists_forall_weaklyAdmissible_of_winding`),
weakly admissible at a transported generator when the `aᵢ` detect the periodic domains of Maslov
index zero there
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.exists_forall_weaklyAdmissibleAt_of_winding`), and
strongly admissible at every transported generator at once
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.exists_forall_stronglyAdmissible_of_winding`). When
every component of `Σ - β` contains a basepoint, the `α`-multiplicities detect the periodic domains,
and the criteria hold with them as the coordinates (in the namespace
`TauCeti.HeegaardRegionSystem`,
`PeriodicTransport.exists_forall_weaklyAdmissible_of_winding_periodicAlphaMultiplicity` and
`PeriodicTransport.exists_forall_stronglyAdmissible_of_winding_periodicAlphaMultiplicity`).

These criteria take the winding regions as a hypothesis. For a diagram whose regions have connected
boundaries for some signs of the crossings compatible with the labels,
`TauCeti.LowDimTopology.Heegaard.FingerMove.Admissible` chooses the finger moves that create them.

## Main definitions

* `TauCeti.HeegaardRegionSystem.PeriodicTransport`: an identification of periodic domains keeping
  the Maslov indices at transported generators.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.fingerMove`,
  `TauCeti.HeegaardRegionSystem.PeriodicTransport.leftFingerMove`: the extension along a finger
  move.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.ExtendedBy`: one periodic transport is extended
  by another, keeping the multiplicities of the transported periodic domains on the old regions.

## Main results

* `TauCeti.HeegaardRegionSystem.PeriodicTransport.fingerMove_equiv_inr_one` and
  `TauCeti.HeegaardRegionSystem.PeriodicTransport.leftFingerMove_equiv_inr_one`: the multiplicity of
  a transported periodic domain on the tip of the finger.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.fingerMove_equiv_inr_one_eq_sub_mul` and
  `TauCeti.HeegaardRegionSystem.PeriodicTransport.leftFingerMove_equiv_inr_one_eq_sub_mul`: one step
  of winding.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.ExtendedBy.exists_apply_eq`: regions with
  prescribed multiplicities persist along extensions.
* `TauCeti.HeegaardRegionSystem.PeriodicTransport.exists_forall_weaklyAdmissible_of_winding`,
  `TauCeti.HeegaardRegionSystem.PeriodicTransport.exists_forall_weaklyAdmissibleAt_of_winding` and
  `TauCeti.HeegaardRegionSystem.PeriodicTransport.exists_forall_stronglyAdmissible_of_winding`:
  admissibility of diagrams with winding regions reached by a periodic transport.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5: Lemma 5.2 (weakly admissible
  diagrams by winding) and Lemma 5.4 (strongly admissible diagrams by winding), and §7.3 (isotopies
  as finger moves).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w u' v' w' u'' v'' w'' u''' v''' w'''

variable {n n' : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {Point' : Type u'} {Region' : Type v'} {Basepoint' : Type w'}
  [Fintype Point] [Fintype Region] [DecidableEq Region]
  [Fintype Point'] [Fintype Region'] [DecidableEq Region']

/-- A **periodic transport** from `H` to `H'`, for Euler characteristics `χ` of the regions of `H`
and `χ'` of those of `H'`, as produced by a sequence of moves of Heegaard diagrams: an
identification of the periodic domains of `H` with those of `H'`, and a map sending the generators
of `H` to generators of `H'`, such that transported periodic domains keep their Maslov indices at
transported generators. -/
@[ext]
structure PeriodicTransport (H : HeegaardRegionSystem n Point Region Basepoint) (χ : Region → ℤ)
    (H' : HeegaardRegionSystem n' Point' Region' Basepoint') (χ' : Region' → ℤ) where
  /-- The identification of the periodic domains. -/
  equiv : H.periodicDomains ≃+ H'.periodicDomains
  /-- The generators of `H`, as generators of `H'`. -/
  generator : H.Generator → H'.Generator
  /-- A transported periodic domain has the old Maslov index at a transported generator. -/
  maslovIndex_equiv (x : H.Generator) (P : H.periodicDomains) :
    H'.maslovIndex χ' (generator x) (generator x) (equiv P : Region' → ℤ) =
      H.maslovIndex χ x x P

namespace PeriodicTransport

variable {H : HeegaardRegionSystem n Point Region Basepoint} {χ : Region → ℤ}
  {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ}

section Composition

variable (H χ) in
/-- The identity periodic transport. -/
def refl : PeriodicTransport H χ H χ where
  equiv := AddEquiv.refl _
  generator := id
  maslovIndex_equiv _ _ := rfl

@[simp]
theorem refl_equiv : (refl H χ).equiv = AddEquiv.refl _ :=
  (rfl)

@[simp]
theorem refl_generator : (refl H χ).generator = id :=
  (rfl)

variable {n'' : ℕ} {Point'' : Type u''} {Region'' : Type v''} {Basepoint'' : Type w''}
  [Fintype Point''] [Fintype Region''] [DecidableEq Region'']
  {H'' : HeegaardRegionSystem n'' Point'' Region'' Basepoint''} {χ'' : Region'' → ℤ}

/-- The composition of two periodic transports. -/
def trans (T : PeriodicTransport H χ H' χ') (T' : PeriodicTransport H' χ' H'' χ'') :
    PeriodicTransport H χ H'' χ'' where
  equiv := T.equiv.trans T'.equiv
  generator := T'.generator ∘ T.generator
  maslovIndex_equiv x P := (T'.maslovIndex_equiv _ _).trans (T.maslovIndex_equiv x P)

@[simp]
theorem trans_equiv (T : PeriodicTransport H χ H' χ') (T' : PeriodicTransport H' χ' H'' χ'') :
    (T.trans T').equiv = T.equiv.trans T'.equiv :=
  (rfl)

@[simp]
theorem trans_generator (T : PeriodicTransport H χ H' χ') (T' : PeriodicTransport H' χ' H'' χ'') :
    (T.trans T').generator = T'.generator ∘ T.generator :=
  (rfl)

@[simp]
theorem trans_refl (T : PeriodicTransport H χ H' χ') : T.trans (refl H' χ') = T :=
  (rfl)

@[simp]
theorem refl_trans (T : PeriodicTransport H χ H' χ') : (refl H χ).trans T = T :=
  (rfl)

end Composition

section Extension

variable {n'' : ℕ} {Point'' : Type u''} {Region'' : Type v''} {Basepoint'' : Type w''}
  [Fintype Point''] [Fintype Region''] [DecidableEq Region'']
  {H'' : HeegaardRegionSystem n'' Point'' Region'' Basepoint''} {χ'' : Region'' → ℤ}

/-- A periodic transport `T` from `H` to `H'` is **extended by** a periodic transport `T'` from `H`
to `H''` when every region of `H'` has a counterpart in `H''` on which every transported periodic
domain has the multiplicity it has under `T`. The extensions of a periodic transport along finger
moves, reversals, exchanges, handle slides, stabilizations and destabilizations of its target
diagram extend it, the old regions keeping their labels, so a region on which the transported
periodic domains have prescribed multiplicities, such as a winding region of the admissibility
criteria, persists along every sequence of these moves
(`TauCeti.HeegaardRegionSystem.PeriodicTransport.ExtendedBy.exists_apply_eq`). -/
def ExtendedBy (T : PeriodicTransport H χ H' χ') (T' : PeriodicTransport H χ H'' χ'') : Prop :=
  ∃ ι : Region' → Region'', ∀ P r, (T'.equiv P : Region'' → ℤ) (ι r) = (T.equiv P : Region' → ℤ) r

theorem extendedBy_iff {T : PeriodicTransport H χ H' χ'} {T' : PeriodicTransport H χ H'' χ''} :
    T.ExtendedBy T' ↔ ∃ ι : Region' → Region'',
      ∀ P r, (T'.equiv P : Region'' → ℤ) (ι r) = (T.equiv P : Region' → ℤ) r :=
  Iff.rfl

/-- A periodic transport is extended by itself. -/
@[refl]
theorem ExtendedBy.refl (T : PeriodicTransport H χ H' χ') : T.ExtendedBy T :=
  extendedBy_iff.2 ⟨id, fun _ _ => rfl⟩

variable {n''' : ℕ} {Point''' : Type u'''} {Region''' : Type v'''} {Basepoint''' : Type w'''}
  [Fintype Point'''] [Fintype Region'''] [DecidableEq Region''']
  {H''' : HeegaardRegionSystem n''' Point''' Region''' Basepoint'''} {χ''' : Region''' → ℤ}

/-- Extensions of periodic transports compose. -/
@[trans]
theorem ExtendedBy.trans {T : PeriodicTransport H χ H' χ'} {T' : PeriodicTransport H χ H'' χ''}
    {T'' : PeriodicTransport H χ H''' χ'''} (h : T.ExtendedBy T') (h' : T'.ExtendedBy T'') :
    T.ExtendedBy T'' := by
  obtain ⟨ι, hι⟩ := extendedBy_iff.1 h
  obtain ⟨ι', hι'⟩ := extendedBy_iff.1 h'
  exact extendedBy_iff.2 ⟨ι' ∘ ι, fun P r => (hι' P (ι r)).trans (hι P r)⟩

/-- **Regions persist along extensions.** If some region of `H'` carries the multiplicity `f P` of
every periodic domain `P` transported by `T`, then so does some region of the target of every
extension of `T`. -/
theorem ExtendedBy.exists_apply_eq {T : PeriodicTransport H χ H' χ'}
    {T' : PeriodicTransport H χ H'' χ''} (h : T.ExtendedBy T') {f : H.periodicDomains → ℤ}
    (hf : ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = f P) :
    ∃ r, ∀ P, (T'.equiv P : Region'' → ℤ) r = f P := by
  obtain ⟨ι, hι⟩ := extendedBy_iff.1 h
  obtain ⟨r, hr⟩ := hf
  exact ⟨ι r, fun P => (hι P r).trans (hr P)⟩

end Extension

section Reorientation

variable (T : PeriodicTransport H χ H' χ')

/-- A periodic transport into `H'` is one into `H'.reverseBeta`, which has the same periodic
domains and Maslov indices. -/
def reverseBeta : PeriodicTransport H χ H'.reverseBeta χ' where
  equiv := T.equiv.trans (AddEquiv.addSubgroupCongr H'.periodicDomains_reverseBeta.symm)
  generator := H'.reverseBetaGeneratorEquiv ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]
    exact (DFunLike.congr_fun (H'.maslovIndex_reverseBeta χ' _ _) _).trans (T.maslovIndex_equiv x P)

@[simp]
theorem coe_reverseBeta_equiv_apply (P : H.periodicDomains) :
    (T.reverseBeta.equiv P : Region' → ℤ) = T.equiv P := by
  rw [reverseBeta, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]

@[simp]
theorem reverseBeta_generator :
    T.reverseBeta.generator = H'.reverseBetaGeneratorEquiv ∘ T.generator :=
  (rfl)

/-- Reversing the `β`-curves keeps the regions. -/
theorem extendedBy_reverseBeta : T.ExtendedBy T.reverseBeta :=
  extendedBy_iff.2 ⟨id, fun P r => by simp⟩

/-- A periodic transport into `H'` is one into `H'.reverseAlpha s`, which has the same periodic
domains and Maslov indices. -/
def reverseAlpha (s : Finset (Fin n')) : PeriodicTransport H χ (H'.reverseAlpha s) χ' where
  equiv := T.equiv.trans (AddEquiv.addSubgroupCongr (H'.periodicDomains_reverseAlpha s).symm)
  generator := H'.reverseAlphaGeneratorEquiv s ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]
    exact (DFunLike.congr_fun (H'.maslovIndex_reverseAlpha s χ' _ _) _).trans
      (T.maslovIndex_equiv x P)

@[simp]
theorem coe_reverseAlpha_equiv_apply (s : Finset (Fin n')) (P : H.periodicDomains) :
    ((T.reverseAlpha s).equiv P : Region' → ℤ) = T.equiv P := by
  rw [reverseAlpha, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]

@[simp]
theorem reverseAlpha_generator (s : Finset (Fin n')) :
    (T.reverseAlpha s).generator = H'.reverseAlphaGeneratorEquiv s ∘ T.generator :=
  (rfl)

/-- Reversing some `α`-curves keeps the regions. -/
theorem extendedBy_reverseAlpha (s : Finset (Fin n')) : T.ExtendedBy (T.reverseAlpha s) :=
  extendedBy_iff.2 ⟨id, fun P r => by simp⟩

/-- A periodic transport into `H'` is one into `H'.swap`, which has the same periodic domains and
Maslov indices. -/
def swap : PeriodicTransport H χ H'.swap χ' where
  equiv := T.equiv.trans (AddEquiv.addSubgroupCongr H'.periodicDomains_swap.symm)
  generator := H'.swapGeneratorEquiv ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]
    exact (DFunLike.congr_fun (H'.maslovIndex_swap χ' _ _) _).trans (T.maslovIndex_equiv x P)

@[simp]
theorem coe_swap_equiv_apply (P : H.periodicDomains) :
    (T.swap.equiv P : Region' → ℤ) = T.equiv P := by
  rw [swap, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]

@[simp]
theorem swap_generator : T.swap.generator = H'.swapGeneratorEquiv ∘ T.generator :=
  (rfl)

/-- Exchanging the two families of curves keeps the regions. -/
theorem extendedBy_swap : T.ExtendedBy T.swap :=
  extendedBy_iff.2 ⟨id, fun P r => by simp⟩

variable {n'' : ℕ} {Point'' : Type u''} {Region'' : Type v''} {Basepoint'' : Type w''}
  [Fintype Point''] [Fintype Region''] [DecidableEq Region'']
  {H'' : HeegaardRegionSystem n'' Point'' Region'' Basepoint''} {χ'' : Region'' → ℤ}

@[simp]
theorem trans_reverseBeta (T' : PeriodicTransport H' χ' H'' χ'') :
    T.trans T'.reverseBeta = (T.trans T').reverseBeta :=
  (rfl)

@[simp]
theorem trans_reverseAlpha (T' : PeriodicTransport H' χ' H'' χ'') (s : Finset (Fin n'')) :
    T.trans (T'.reverseAlpha s) = (T.trans T').reverseAlpha s :=
  (rfl)

@[simp]
theorem trans_swap (T' : PeriodicTransport H' χ' H'' χ'') :
    T.trans T'.swap = (T.trans T').swap :=
  (rfl)

end Reorientation

section FingerMove

variable [DecidableEq Point'] {F : FingerPath Point'} (T : PeriodicTransport H χ H' χ')

variable (hF : H'.IsFingerPath F)

/-- The extension of a periodic transport into `H'` along a finger move of `H'`, for the Euler
characteristic `e` of the piece cut off from the region of the finger. -/
def fingerMove (e : ℤ) : PeriodicTransport H χ (H'.fingerMove hF) (H'.fingerMoveEuler F χ' e) where
  equiv := T.equiv.trans (H'.fingerMovePeriodicDomainsEquiv hF)
  generator := H'.fingerMoveGenerator hF ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, coe_fingerMovePeriodicDomainsEquiv_apply]
    exact (H'.maslovIndex_fingerMove_fingerMoveDomain hF χ' e _ _ _).trans (T.maslovIndex_equiv x P)

variable (e : ℤ)

@[simp]
theorem coe_fingerMove_equiv_apply (P : H.periodicDomains) :
    ((T.fingerMove hF e).equiv P : Region' ⊕ Fin 2 → ℤ) = H'.fingerMoveDomain F (T.equiv P) := by
  simp [fingerMove]

@[simp]
theorem fingerMove_generator :
    (T.fingerMove hF e).generator = H'.fingerMoveGenerator hF ∘ T.generator :=
  (rfl)

/-- A finger move keeps the old regions, as the regions `Sum.inl r` of the new diagram. -/
theorem extendedBy_fingerMove : T.ExtendedBy (T.fingerMove hF e) :=
  extendedBy_iff.2 ⟨Sum.inl, fun P r => by simp⟩

/-- **The tip of a finger.** After a finger move, a transported periodic domain has on the tip of
the finger the multiplicity of the region beyond the `β`-arc, lowered by the coefficient of the
`α`-arc of the finger in its boundary. -/
theorem fingerMove_equiv_inr_one (P : H.periodicDomains) :
    ((T.fingerMove hF e).equiv P : Region' ⊕ Fin 2 → ℤ) (Sum.inr 1) =
      (T.equiv P : Region' → ℤ) (H'.betaLeft F.betaStart) -
        H'.alphaBoundary (T.equiv P) F.alphaStart := by
  rw [coe_fingerMove_equiv_apply, fingerMoveDomain_inr_one_eq_sub_alphaBoundary]

/-- After a finger move, the `α`-boundary of a transported periodic domain is the old one, with the
coefficient of the `α`-arc of the finger on each of the three new arcs. -/
theorem alphaBoundary_fingerMove_equiv (P : H.periodicDomains) :
    (H'.fingerMove hF).alphaBoundary ((T.fingerMove hF e).equiv P) =
      Sum.elim (H'.alphaBoundary (T.equiv P))
        fun _ => H'.alphaBoundary (T.equiv P) F.alphaStart := by
  rw [coe_fingerMove_equiv_apply, alphaBoundary_fingerMove_fingerMoveDomain]

/-- **One step of winding.** If a transported periodic domain `P` has multiplicity
`q(P) - k a(P)` on the region beyond the `β`-arc of a finger move, and the `α`-arc of the finger
has coefficient `a(P)` in its boundary, then after the finger move it has multiplicity
`q(P) - (k + 1) a(P)` on the tip of the finger. -/
theorem fingerMove_equiv_inr_one_eq_sub_mul {q a : H.periodicDomains →+ ℤ} {k : ℤ}
    (hq : ∀ P, (T.equiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = q P - k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.equiv P) F.alphaStart = a P) (P : H.periodicDomains) :
    ((T.fingerMove hF e).equiv P : Region' ⊕ Fin 2 → ℤ) (Sum.inr 1) = q P - (k + 1) * a P := by
  rw [fingerMove_equiv_inr_one, hq, ha]
  ring

variable {n'' : ℕ} {Point'' : Type u''} {Region'' : Type v''} {Basepoint'' : Type w''}
  [Fintype Point''] [Fintype Region''] [DecidableEq Region'']
  {H'' : HeegaardRegionSystem n'' Point'' Region'' Basepoint''} {χ'' : Region'' → ℤ}

omit [DecidableEq Point'] in
@[simp]
theorem trans_fingerMove [DecidableEq Point''] {F' : FingerPath Point''}
    (T' : PeriodicTransport H' χ' H'' χ'') (hF' : H''.IsFingerPath F') (e : ℤ) :
    T.trans (T'.fingerMove hF' e) = (T.trans T').fingerMove hF' e :=
  (rfl)

end FingerMove

section LeftFingerMove

variable [DecidableEq Point'] {F : FingerPath Point'} (T : PeriodicTransport H χ H' χ')

variable (hF : H'.reverseBeta.IsFingerPath F)

/-- The extension of a periodic transport into `H'` along a finger move of `H'` across a `β`-arc
having the finger on its left, for the Euler characteristic `e` of the piece cut off from the
region of the finger. -/
def leftFingerMove (e : ℤ) :
    PeriodicTransport H χ (H'.leftFingerMove hF) (H'.fingerMoveEuler F χ' e) where
  equiv := T.equiv.trans (H'.leftFingerMovePeriodicDomainsEquiv hF)
  generator := H'.leftFingerMoveGenerator hF ∘ T.generator
  maslovIndex_equiv x P := by
    rw [AddEquiv.trans_apply, coe_leftFingerMovePeriodicDomainsEquiv_apply]
    exact (H'.maslovIndex_leftFingerMove_fingerMoveDomain hF χ' e _ _ _).trans
      (T.maslovIndex_equiv x P)

variable (e : ℤ)

@[simp]
theorem coe_leftFingerMove_equiv_apply (P : H.periodicDomains) :
    ((T.leftFingerMove hF e).equiv P : Region' ⊕ Fin 2 → ℤ) =
      H'.reverseBeta.fingerMoveDomain F (T.equiv P) := by
  simp [leftFingerMove]

@[simp]
theorem leftFingerMove_generator :
    (T.leftFingerMove hF e).generator = H'.leftFingerMoveGenerator hF ∘ T.generator :=
  (rfl)

/-- A finger move across a `β`-arc having the finger on its left keeps the old regions, as the
regions `Sum.inl r` of the new diagram. -/
theorem extendedBy_leftFingerMove : T.ExtendedBy (T.leftFingerMove hF e) :=
  extendedBy_iff.2 ⟨Sum.inl, fun P r => by simp⟩

/-- **The tip of a finger across a `β`-arc having the finger on its left.** After the move, a
transported periodic domain has on the tip of the finger the multiplicity of the region beyond the
`β`-arc, which ends at `F.betaStart` and has that region on its right, lowered by the coefficient of
the `α`-arc of the finger in its boundary. -/
theorem leftFingerMove_equiv_inr_one (P : H.periodicDomains) :
    ((T.leftFingerMove hF e).equiv P : Region' ⊕ Fin 2 → ℤ) (Sum.inr 1) =
      (T.equiv P : Region' → ℤ) (H'.betaRight (H'.betaNext.symm F.betaStart)) -
        H'.alphaBoundary (T.equiv P) F.alphaStart := by
  rw [coe_leftFingerMove_equiv_apply, fingerMoveDomain_inr_one_eq_sub_alphaBoundary,
    reverseBeta_betaLeft, alphaBoundary_reverseBeta]

/-- After a left finger move, the `α`-boundary of a transported periodic domain is the old one,
with the coefficient of the `α`-arc of the finger on each of the three new arcs. -/
theorem alphaBoundary_leftFingerMove_equiv (P : H.periodicDomains) :
    (H'.leftFingerMove hF).alphaBoundary ((T.leftFingerMove hF e).equiv P) =
      Sum.elim (H'.alphaBoundary (T.equiv P))
        fun _ => H'.alphaBoundary (T.equiv P) F.alphaStart := by
  rw [coe_leftFingerMove_equiv_apply, leftFingerMove_def, alphaBoundary_reverseBeta,
    alphaBoundary_fingerMove_fingerMoveDomain, alphaBoundary_reverseBeta]

/-- **One step of winding across a `β`-arc having the finger on its left.** If a transported
periodic domain `P` has multiplicity `q(P) - k a(P)` on the region beyond the `β`-arc, and the
`α`-arc of the finger has coefficient `a(P)` in its boundary, then after the move it has
multiplicity `q(P) - (k + 1) a(P)` on the tip of the finger. -/
theorem leftFingerMove_equiv_inr_one_eq_sub_mul {q a : H.periodicDomains →+ ℤ} {k : ℤ}
    (hq : ∀ P, (T.equiv P : Region' → ℤ) (H'.betaRight (H'.betaNext.symm F.betaStart)) =
      q P - k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.equiv P) F.alphaStart = a P) (P : H.periodicDomains) :
    ((T.leftFingerMove hF e).equiv P : Region' ⊕ Fin 2 → ℤ) (Sum.inr 1) =
      q P - (k + 1) * a P := by
  rw [leftFingerMove_equiv_inr_one, hq, ha]
  ring

variable {n'' : ℕ} {Point'' : Type u''} {Region'' : Type v''} {Basepoint'' : Type w''}
  [Fintype Point''] [Fintype Region''] [DecidableEq Region'']
  {H'' : HeegaardRegionSystem n'' Point'' Region'' Basepoint''} {χ'' : Region'' → ℤ}

omit [DecidableEq Point'] in
@[simp]
theorem trans_leftFingerMove [DecidableEq Point''] {F' : FingerPath Point''}
    (T' : PeriodicTransport H' χ' H'' χ'') (hF' : H''.reverseBeta.IsFingerPath F') (e : ℤ) :
    T.trans (T'.leftFingerMove hF' e) = (T.trans T').leftFingerMove hF' e :=
  (rfl)

end LeftFingerMove

section Winding

variable {ι : Type*} [Finite ι]

/-- The periodic domains of `H'`, as domains, reached from those of `H` by a periodic
transport. -/
private theorem exists_coe_equiv_eq (T : PeriodicTransport H χ H' χ') {D : Region' → ℤ}
    (hD : D ∈ H'.periodicDomains) :
    ∃ P, (H'.periodicDomains.subtype.comp T.equiv.toAddMonoidHom) P = D :=
  ⟨T.equiv.symm ⟨D, hD⟩, by simp⟩

variable (H χ) in
/-- **Weak admissibility by winding, along a periodic transport.** Let the coordinates `aᵢ` detect
the periodic domains of `H`. Then there is `N₀` such that, for every `N ≥ N₀`, a diagram `H'`
reached from `H` by a periodic transport is weakly admissible as soon as, for each `i`, there are
regions of `H'` on which the transported periodic domains `P` have multiplicities
`p_i(P) + N aᵢ(P)` and `q_i(P) - N aᵢ(P)`. -/
theorem exists_forall_weaklyAdmissible_of_winding {a : ι → H.periodicDomains →+ ℤ}
    (ha : ∀ P, (∀ i, a i P = 0) → P = 0) (p q : ι → H.periodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {n' : ℕ} {Point' : Type u'} {Region' : Type v'}
      {Basepoint' : Type w'} [Fintype Point'] [Fintype Region'] [DecidableEq Region']
      {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ}
      (T : PeriodicTransport H χ H' χ'),
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = p i P + N * a i P) →
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = q i P - N * a i P) → H'.WeaklyAdmissible := by
  obtain ⟨N₀, hN₀⟩ := HeegaardRegionSystem.exists_forall_weaklyAdmissible_of_winding ha p q
  exact ⟨N₀, fun N hN _ _ _ _ _ _ _ H' _ T hp hq =>
    hN₀ N hN H' _ (fun _ hD => T.exists_coe_equiv_eq hD) hp hq⟩

variable (χ) in
/-- **Weak admissibility at a generator by winding, along a periodic transport.** Let the
coordinates `aᵢ` detect the periodic domains of `H` of Maslov index zero at `x`. Then there is `N₀`
such that, for every `N ≥ N₀`, a diagram `H'` reached from `H` by a periodic transport `T` is
weakly admissible at `T.generator x` as soon as, for each `i`, there are regions of `H'` on which
the transported periodic domains `P` have multiplicities `p_i(P) + N aᵢ(P)` and
`q_i(P) - N aᵢ(P)`. -/
theorem exists_forall_weaklyAdmissibleAt_of_winding (x : H.Generator)
    {a : ι → H.periodicDomains →+ ℤ}
    (ha : ∀ P : H.periodicDomains, H.maslovIndex χ x x P = 0 → (∀ i, a i P = 0) → P = 0)
    (p q : ι → H.periodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {n' : ℕ} {Point' : Type u'} {Region' : Type v'}
      {Basepoint' : Type w'} [Fintype Point'] [Fintype Region'] [DecidableEq Region']
      {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ}
      (T : PeriodicTransport H χ H' χ'),
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = p i P + N * a i P) →
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = q i P - N * a i P) →
      H'.WeaklyAdmissibleAt χ' (T.generator x) := by
  obtain ⟨N₀, hN₀⟩ := HeegaardRegionSystem.exists_forall_weaklyAdmissibleAt_of_winding
    ((H.maslovIndex χ x x).comp H.periodicDomains.subtype) ha p q
  exact ⟨N₀, fun N hN _ _ _ _ _ _ _ H' χ' T hp hq =>
    hN₀ N hN H' χ' (T.generator x) _ (fun _ hD => T.exists_coe_equiv_eq hD)
      (T.maslovIndex_equiv x) hp hq⟩

variable (χ) in
/-- **Strong admissibility by winding, along a periodic transport.** Let the coordinates `aᵢ`
detect the periodic domains of `H`. Then there is `N₀` such that, for every `N ≥ N₀`, a diagram
`H'` reached from `H` by a periodic transport `T` is strongly admissible at `T.generator x` for
every generator `x` of `H`, as soon as, for each `i`, there are regions of `H'` on which the
transported periodic domains `P` have multiplicities `p_i(P) + N aᵢ(P)` and `q_i(P) - N aᵢ(P)`. -/
theorem exists_forall_stronglyAdmissible_of_winding {a : ι → H.periodicDomains →+ ℤ}
    (ha : ∀ P, (∀ i, a i P = 0) → P = 0) (p q : ι → H.periodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {n' : ℕ} {Point' : Type u'} {Region' : Type v'}
      {Basepoint' : Type w'} [Fintype Point'] [Fintype Region'] [DecidableEq Region']
      {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ}
      (T : PeriodicTransport H χ H' χ'),
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = p i P + N * a i P) →
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r = q i P - N * a i P) →
      ∀ x, H'.StronglyAdmissible χ' (T.generator x) := by
  -- One winding amount for each generator, from the criterion for its Maslov functional; the
  -- generators are finite, so the largest of them serves all generators at once.
  choose N₀ hN₀ using fun x : H.Generator =>
    HeegaardRegionSystem.exists_forall_stronglyAdmissible_of_winding
      ((H.maslovIndex χ x x).comp H.periodicDomains.subtype) ha p q
  obtain ⟨M, hM⟩ := (Set.finite_range N₀).bddAbove
  exact ⟨M, fun N hN _ _ _ _ _ _ _ H' χ' T hp hq x =>
    hN₀ x N ((hM ⟨x, rfl⟩).trans hN) H' χ' (T.generator x) _
      (fun _ hD => T.exists_coe_equiv_eq hD) (T.maslovIndex_equiv x) hp hq⟩

variable {s : Fin n → Point}

variable (H χ) in
/-- **Weak admissibility by winding along curves dual to the `α`-curves.** Let every component of
`Σ - β` contain a basepoint of `H`, and let `s i` lie on `αᵢ`. Then there is `N₀` such that, for
every `N ≥ N₀`, a diagram `H'` reached from `H` by a periodic transport is weakly admissible as soon
as, for each `i`, there are regions of `H'` on which the transported periodic domains `P` have
multiplicities `p_i(P) + N aᵢ(P)` and `q_i(P) - N aᵢ(P)`, where `aᵢ(P)` is the multiplicity of `αᵢ`
in the boundary of `P`. -/
theorem exists_forall_weaklyAdmissible_of_winding_periodicAlphaMultiplicity
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) (hs : ∀ i, H.alpha (s i) = i)
    (p q : Fin n → H.periodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {n' : ℕ} {Point' : Type u'} {Region' : Type v'}
      {Basepoint' : Type w'} [Fintype Point'] [Fintype Region'] [DecidableEq Region']
      {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ}
      (T : PeriodicTransport H χ H' χ'),
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r =
        p i P + N * H.periodicAlphaMultiplicity s i P) →
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r =
        q i P - N * H.periodicAlphaMultiplicity s i P) → H'.WeaklyAdmissible :=
  exists_forall_weaklyAdmissible_of_winding H χ
    (eq_zero_of_periodicAlphaMultiplicity_eq_zero hcover hs) p q

variable (χ) in
/-- **Strong admissibility by winding along curves dual to the `α`-curves.** Let every component of
`Σ - β` contain a basepoint of `H`, and let `s i` lie on `αᵢ`. Then there is `N₀` such that, for
every `N ≥ N₀`, a diagram `H'` reached from `H` by a periodic transport `T` is strongly admissible
at `T.generator x` for every generator `x` of `H`, as soon as, for each `i`, there are regions of
`H'` on which the transported periodic domains `P` have multiplicities `p_i(P) + N aᵢ(P)` and
`q_i(P) - N aᵢ(P)`, where `aᵢ(P)` is the multiplicity of `αᵢ` in the boundary of `P`. -/
theorem exists_forall_stronglyAdmissible_of_winding_periodicAlphaMultiplicity
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) (hs : ∀ i, H.alpha (s i) = i)
    (p q : Fin n → H.periodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {n' : ℕ} {Point' : Type u'} {Region' : Type v'}
      {Basepoint' : Type w'} [Fintype Point'] [Fintype Region'] [DecidableEq Region']
      {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} {χ' : Region' → ℤ}
      (T : PeriodicTransport H χ H' χ'),
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r =
        p i P + N * H.periodicAlphaMultiplicity s i P) →
      (∀ i, ∃ r, ∀ P, (T.equiv P : Region' → ℤ) r =
        q i P - N * H.periodicAlphaMultiplicity s i P) →
      ∀ x, H'.StronglyAdmissible χ' (T.generator x) :=
  exists_forall_stronglyAdmissible_of_winding χ
    (eq_zero_of_periodicAlphaMultiplicity_eq_zero hcover hs) p q

end Winding

end PeriodicTransport

end HeegaardRegionSystem

end TauCeti
