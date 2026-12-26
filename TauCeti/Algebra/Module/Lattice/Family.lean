/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.RingTheory.Ideal.Quotient.Semilocal
public import Mathlib.Algebra.Module.Lattice.Full

/-!
# Reconstructing a lattice from its localizations on an affine curve

At a maximal ideal `p` of a domain `R`, a lattice in the generic fibre determines
a local lattice by allowing denominators outside `p`. We represent this local lattice
inside the generic fibre by the saturation of the original lattice.

For a Noetherian domain of dimension at most one, take a family of such presentations
with finite range, as happens for a fixed rational frame with finitely many modifications.
The intersection of the prescribed local lattices is a full lattice and recovers every
prescribed localization. Over a PID this gives a free module on the affine chart.
-/

public section

namespace Submodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

variable [Ring.DimensionLEOne R] [IsNoetherianRing R]

/-- A vector misses only finitely many local lattices if each presentation contains
a nonzero multiple of the vector and there are only finitely many presentations. -/
theorem finite_setOfPred_notMem_saturation_primeCompl (B : MaximalSpectrum R → Submodule R V)
    (hB : (Set.range B).Finite) (x : V) (hx : ∀ p, (B p).colon {x} ≠ ⊥) :
    {p | x ∉ saturation p.asIdeal.primeCompl (B p)}.Finite := by
  have hf := hB.biUnion (t := fun L ↦ {p : MaximalSpectrum R | L.colon {x} ≤ p.asIdeal})
    (by
      rintro _ ⟨p, rfl⟩
      have h := Ideal.finite_setOfPred_isMaximal_and_le_of_ne_bot (hx p)
      exact (h.preimage (f := MaximalSpectrum.asIdeal)
        (fun _ _ _ _ he ↦ MaximalSpectrum.ext he)).subset fun q hq ↦ ⟨q.isMaximal, hq⟩)
  apply hf.subset
  intro p hp
  refine Set.mem_biUnion (Set.mem_range_self p) ?_
  intro r hr
  exact by_contra fun hn ↦ hp (mem_saturation_iff.mpr ⟨r, hn, mem_colon_singleton.mp hr⟩)

/-- Membership in the prescribed localization at `p` allows one denominator outside
`p` to clear all remaining local membership conditions simultaneously. -/
theorem mem_saturation_iInf_saturation_primeCompl (B : MaximalSpectrum R → Submodule R V)
    (hB : (Set.range B).Finite) (x : V) (hx : ∀ p, (B p).colon {x} ≠ ⊥)
    (p : MaximalSpectrum R) (hp : x ∈ saturation p.asIdeal.primeCompl (B p)) :
    x ∈ saturation p.asIdeal.primeCompl (⨅ q, saturation q.asIdeal.primeCompl (B q)) := by
  classical
  have hf := finite_setOfPred_notMem_saturation_primeCompl B hB x hx
  let t := hf.toFinset
  have he (q : t) : ∃ a ∈ p.asIdeal.primeCompl,
      a • x ∈ saturation q.val.asIdeal.primeCompl (B q) := by
    have hn : x ∉ saturation q.val.asIdeal.primeCompl (B q) :=
      hf.mem_toFinset.mp q.property
    have hd : p.asIdeal ≠ q.val.asIdeal := fun e ↦ hn (MaximalSpectrum.ext e ▸ hp)
    obtain ⟨a, ha, b, hb, hab⟩ := Ideal.exists_mul_mem_of_isPrime_of_ne_of_ne_bot hd (hx q)
    refine ⟨a, ha, mem_saturation_iff.mpr ⟨b, hb, ?_⟩⟩
    rw [← mul_smul, mul_comm]
    exact mem_colon_singleton.mp hab
  choose a ha he' using he
  refine mem_saturation_iff.mpr ⟨∏ i, a i, p.asIdeal.primeCompl.prod_mem (fun i _ ↦ ha i), ?_⟩
  refine (mem_iInf _).mpr fun q ↦ ?_
  by_cases hq : q ∈ t
  · let i : t := ⟨q, hq⟩
    rw [← Finset.mul_prod_erase _ a (Finset.mem_univ i), mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (he' i)
  · exact Submodule.smul_mem _ _ (by_contra fun hn ↦ hq (hf.mem_toFinset.mpr hn))

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  [Module K V] [IsScalarTower R K V]

/-- The intersection recovers each prescribed localization of a spanning submodule. -/
theorem saturation_iInf_saturation_primeCompl (B : MaximalSpectrum R → Submodule R V)
    (hB : (Set.range B).Finite)
    (hspan : ∀ p, span K (B p : Set V) = ⊤) (p : MaximalSpectrum R) :
    saturation p.asIdeal.primeCompl (⨅ q, saturation q.asIdeal.primeCompl (B q)) =
      saturation p.asIdeal.primeCompl (B p) := by
  refine le_antisymm ?_ fun x hx ↦
    mem_saturation_iInf_saturation_primeCompl B hB x (fun q ↦ ?_) p hx
  · exact ((saturation _).monotone (iInf_le _ p)).trans_eq ((saturation _).idempotent _)
  · obtain ⟨d, hd, hm⟩ := IsLattice.exists_ne_zero_smul_mem K (B q)
      (hspan q) x
    intro he
    have h : d ∈ (B q).colon {x} := mem_colon_singleton.mpr hm
    rw [he] at h
    exact hd h

omit [Ring.DimensionLEOne R] in
/-- The global lattice is finitely generated and spans the generic fibre. -/
theorem isFullLattice_iInf_saturation_primeCompl (B : MaximalSpectrum R → Submodule R V)
    (hB : (Set.range B).Finite) [∀ p, IsFullLattice K (B p)] :
    IsFullLattice K (⨅ q, saturation q.asIdeal.primeCompl (B q)) := by
  classical
  have := IsDomain.of_faithfulSMul R K
  have hfg : (⨅ q, saturation q.asIdeal.primeCompl (B q)).FG := by
    let := hB.to_subtype
    let S : Set.range B → Submodule R V := Subtype.val
    have hf : (iSup S).FG := fg_iSup S (by rintro ⟨_, p, rfl⟩; exact IsLattice.fg K (B p))
    apply hf.of_le
    rw [← iInf_saturation_primeCompl (iSup S)]
    exact iInf_mono fun p ↦ (saturation _).monotone (le_iSup S ⟨_, Set.mem_range_self p⟩)
  have hm (p : MaximalSpectrum R) : B p ∈ hB.toFinset :=
    hB.mem_toFinset.mpr (Set.mem_range_self p)
  obtain ⟨m, hm', _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
  have hn : hB.toFinset.Nonempty := ⟨_, hm ⟨m, hm'⟩⟩
  have : IsFullLattice K (hB.toFinset.inf' hn id) := by
    apply Finset.inf'_induction
    · exact fun A hA C hC ↦ IsFullLattice.inf K A C
    · intro A hA
      obtain ⟨p, rfl⟩ := hB.mem_toFinset.mp hA
      exact inferInstanceAs (IsFullLattice K (B p))
  refine IsFullLattice.of_le_of_fg K (M := hB.toFinset.inf' hn id) (le_iInf fun p ↦ ?_) hfg
  exact (Finset.inf'_le id (hm p)).trans ((saturation _).le_closure _)

/-- A family with a common presentation off a finite set determines a unique
global lattice. The presentations at the exceptional points are arbitrary. -/
theorem existsUnique_isFullLattice_saturation_primeCompl_eq
    (M : Submodule R V) [IsFullLattice K M] (L : MaximalSpectrum R → Submodule R V)
    (hL : ∀ p, ∃ B : Submodule R V, IsFullLattice K B ∧
      saturation p.asIdeal.primeCompl B = L p)
    (hfin : {p | saturation p.asIdeal.primeCompl M ≠ L p}.Finite) :
    ∃! B : Submodule R V, IsFullLattice K B ∧
      ∀ p, saturation p.asIdeal.primeCompl B = L p := by
  classical
  choose A hA he using hL
  let B (p : MaximalSpectrum R) := if saturation p.asIdeal.primeCompl M = L p then M else A p
  have hb (p) : IsFullLattice K (B p) ∧ saturation p.asIdeal.primeCompl (B p) = L p := by
    unfold B
    split
    · exact ⟨inferInstance, by assumption⟩
    · exact ⟨hA p, he p⟩
  have hB : (Set.range B).Finite := by
    apply ((hfin.image A).insert M).subset
    rintro _ ⟨p, rfl⟩
    unfold B
    split
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (by assumption))
  have : ∀ p, IsFullLattice K (B p) := fun p ↦ (hb p).1
  refine ⟨_, ⟨isFullLattice_iInf_saturation_primeCompl K B hB,
    fun p ↦ (saturation_iInf_saturation_primeCompl K B hB
      (fun _ ↦ IsFullLattice.span_eq_top) p).trans (hb p).2⟩, ?_⟩
  intro N hN
  rw [← iInf_saturation_primeCompl N]
  exact iInf_congr fun p ↦ (hN.2 p).trans (hb p).2.symm

end Submodule
