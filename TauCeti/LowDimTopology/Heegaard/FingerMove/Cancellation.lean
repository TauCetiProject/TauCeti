/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.BlockElimination
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.LowDimTopology.Heegaard.FingerMove.Tip
public import TauCeti.LowDimTopology.Heegaard.StableInvariant

/-!
# Cancelling the new generators of a finger move

A finger move (`TauCeti.HeegaardRegionSystem.fingerMove`) creates two new intersection points
`Sum.inr 0` and `Sum.inr 1` on the `α`-curve `A` of the finger, and the generators of the new
diagram that use them come in pairs, joined by the tip of the finger
(`TauCeti.LowDimTopology.Heegaard.FingerMove.Tip`). This file cancels all these pairs at once in
the hat complex of the new diagram, by block Gaussian elimination
(`LinearMap.blockEliminationContraction`). What is left is a complex on the old generators, with
the same homology.

**The two families.** Write `K` for the generators of the new diagram using `Sum.inr 1` on `A`
and `L` for those using `Sum.inr 0` (`TauCeti.HeegaardRegionSystem.fingerMoveTipGenerators`).
Exchanging the new point is a bijection `K ≃ L`
(`TauCeti.HeegaardRegionSystem.fingerMoveTipEquiv`), and the generators outside `K ∪ L` are
exactly the old ones (`TauCeti.HeegaardRegionSystem.compl_union_fingerMoveTipGenerators`,
`TauCeti.HeegaardRegionSystem.fingerMoveGeneratorComplEquiv`).

**The pivot block is unitriangular.** When the original diagram is weakly admissible, the hat
differential has coefficient one from each generator of `K` to its partner in `L`
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_fingerMoveTipGenerator_one_zero`).
Order `K` by declaring `g < g'` when some domain from `g` to `g'` avoiding the basepoints is
nonnegative and nonzero on the old regions. This is transitive, since such domains add, and
irreflexive, since a domain from `g` to itself avoiding the basepoints is periodic and restricts
to a periodic domain of the original diagram, which weak admissibility forces to vanish when it is
nonnegative. A domain counted by the hat differential from `g` to the partner of `g' ≠ g`, minus
the tip, is a domain from `g` to `g'` with the same coefficients on the old regions. Those
coefficients are nonnegative, and they are not all zero: otherwise the domain from `g` to `g'`
would be the transport of zero, which only joins a generator to itself. So the coefficient vanishes
unless `g < g'`, and the pivot block of the hat differential from the chains on `K` to the
coefficients on `L` is bijective
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_fingerMove`).

**The cancellation.** Block Gaussian elimination then contracts the hat complex of the new diagram
onto a reduced differential on the free module on the old generators, whose coefficients are the
Schur complements of the pivot block (`LinearMap.blockElimination_single_apply`)
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipContraction`), and its inclusion
identifies the homology of the reduced complex with the hat homology of the new diagram
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipHomologyEquiv`). Comparing the reduced
differential with the hat differential of the original diagram needs the coefficients of the hat
differential between old and new generators, which are not computed here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.fingerMoveTipGenerators`: the generators of the new diagram using
  a given new point.
* `TauCeti.HeegaardRegionSystem.fingerMoveTipEquiv`: exchanging the new point.
* `TauCeti.HeegaardRegionSystem.fingerMoveGeneratorComplEquiv`: the old generators are the
  generators using neither new point.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipContraction`: the contraction of the
  hat complex of the new diagram cancelling the pairs of new generators.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipHomologyEquiv`: the induced
  isomorphism of homologies.

## Main results

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_fingerMove`: the
  pivot block of the hat differential at the pairs of new generators is bijective.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §7.1 (Lemmas 7.3–7.5 and Proposition 7.6: cancelling a unitriangular block) and §7.2
  (invariance under nice isotopies).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (isotopy invariance).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

section Generator

/-- The generators of the diagram after a finger move using the new point `Sum.inr k` on the
`α`-curve of the finger. -/
def fingerMoveTipGenerators (k : Fin 2) : Set (H.fingerMove hP).Generator :=
  {g | (g.2 (H.alpha P.alphaStart) : Point ⊕ Fin 2) = Sum.inr k}

variable {H hP} {g : (H.fingerMove hP).Generator} {k : Fin 2}

@[simp]
theorem mem_fingerMoveTipGenerators :
    g ∈ H.fingerMoveTipGenerators hP k ↔
      (g.2 (H.alpha P.alphaStart) : Point ⊕ Fin 2) = Sum.inr k :=
  Iff.rfl

/-- A generator using a new point matches the `α`-curve of the finger with the `β`-curve it
crosses, on which the new points lie. -/
theorem fst_alpha_of_mem_fingerMoveTipGenerators (hg : g ∈ H.fingerMoveTipGenerators hP k) :
    g.1 (H.alpha P.alphaStart) = H.beta P.betaStart := by
  have hβ := (H.fingerMove hP).beta_coe g (H.alpha P.alphaStart)
  rw [mem_fingerMoveTipGenerators.mp hg] at hβ
  simpa using hβ.symm

theorem fingerMoveTipGenerator_mem_fingerMoveTipGenerators (y : (H.fingerMove hP).Generator)
    (hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart) (k : Fin 2) :
    H.fingerMoveTipGenerator hP y hy k ∈ H.fingerMoveTipGenerators hP k :=
  fingerMoveTipGenerator_val_alpha k

/-- A generator using the new point `Sum.inr k` is the generator using `Sum.inr k` built from
itself. -/
theorem fingerMoveTipGenerator_eq_self (hg : g ∈ H.fingerMoveTipGenerators hP k) :
    H.fingerMoveTipGenerator hP g (fst_alpha_of_mem_fingerMoveTipGenerators hg) k = g := by
  refine (H.fingerMove hP).point_injective (funext fun i => ?_)
  by_cases hi : i = H.alpha P.alphaStart
  · subst hi
    simpa using hg.symm
  · simp [hi]

/-- The generators using the second new point and those using the first are disjoint. -/
theorem disjoint_fingerMoveTipGenerators {k l : Fin 2} (hkl : k ≠ l) :
    Disjoint (H.fingerMoveTipGenerators hP k) (H.fingerMoveTipGenerators hP l) :=
  Set.disjoint_left.mpr fun _ hk hl => hkl (Sum.inr_injective (hk.symm.trans hl))

variable (H hP) in
/-- **Exchanging the new point.** The generators using the new point `Sum.inr k` correspond to
those using `Sum.inr l`, by using the other new point on the `α`-curve of the finger. -/
def fingerMoveTipEquiv (k l : Fin 2) :
    H.fingerMoveTipGenerators hP k ≃ H.fingerMoveTipGenerators hP l where
  toFun g := ⟨H.fingerMoveTipGenerator hP g
    (fst_alpha_of_mem_fingerMoveTipGenerators g.property) l,
    fingerMoveTipGenerator_mem_fingerMoveTipGenerators _ _ l⟩
  invFun g := ⟨H.fingerMoveTipGenerator hP g
    (fst_alpha_of_mem_fingerMoveTipGenerators g.property) k,
    fingerMoveTipGenerator_mem_fingerMoveTipGenerators _ _ k⟩
  left_inv g := Subtype.ext <| by
    simp only [fingerMoveTipGenerator_fingerMoveTipGenerator]
    exact fingerMoveTipGenerator_eq_self g.property
  right_inv g := Subtype.ext <| by
    simp only [fingerMoveTipGenerator_fingerMoveTipGenerator]
    exact fingerMoveTipGenerator_eq_self g.property

@[simp]
theorem coe_fingerMoveTipEquiv_apply {k l : Fin 2} (g : H.fingerMoveTipGenerators hP k) :
    (H.fingerMoveTipEquiv hP k l g : (H.fingerMove hP).Generator) =
      H.fingerMoveTipGenerator hP g (fst_alpha_of_mem_fingerMoveTipGenerators g.property) l :=
  (rfl)

@[simp]
theorem fingerMoveTipEquiv_symm {k l : Fin 2} :
    (H.fingerMoveTipEquiv hP k l).symm = H.fingerMoveTipEquiv hP l k :=
  (rfl)

variable (H hP) in
/-- **The old generators are the generators using neither new point.** -/
theorem compl_union_fingerMoveTipGenerators :
    (H.fingerMoveTipGenerators hP 1 ∪ H.fingerMoveTipGenerators hP 0)ᶜ =
      Set.range (H.fingerMoveGenerator hP) := by
  ext g
  simp only [Set.mem_compl_iff, Set.mem_union, mem_fingerMoveTipGenerators, not_or,
    Set.mem_range]
  refine ⟨fun ⟨h₁, h₀⟩ => ?_, ?_⟩
  · rcases H.exists_eq_fingerMoveGenerator_or_eq_fingerMoveTipGenerator hP g with
      ⟨x, rfl⟩ | ⟨hy, k, hk⟩
    · exact ⟨x, rfl⟩
    · rw [hk, fingerMoveTipGenerator_val_alpha] at h₁ h₀
      fin_cases k <;> simp_all
  · rintro ⟨x, rfl⟩
    simp

variable (H hP) in
/-- The old generators, as the generators of the diagram after the finger move using neither new
point. -/
noncomputable def fingerMoveGeneratorComplEquiv :
    H.Generator ≃ ((H.fingerMoveTipGenerators hP 1 ∪ H.fingerMoveTipGenerators hP 0)ᶜ :
      Set (H.fingerMove hP).Generator) :=
  (Equiv.ofInjective _ (H.fingerMoveGenerator_injective hP)).trans
    (Equiv.subtypeEquivRight fun g => by rw [compl_union_fingerMoveTipGenerators])

@[simp]
theorem coe_fingerMoveGeneratorComplEquiv_apply (x : H.Generator) :
    (H.fingerMoveGeneratorComplEquiv hP x : (H.fingerMove hP).Generator) =
      H.fingerMoveGenerator hP x := by
  simp [fingerMoveGeneratorComplEquiv]

end Generator

section Order

variable {H hP}

/-- `g` precedes `g'` when some domain from `g` to `g'` avoiding the basepoints is nonnegative and
nonzero on the old regions. -/
private def TipPrecedes (g g' : (H.fingerMove hP).Generator) : Prop :=
  ∃ D, (H.fingerMove hP).IsDomainBetween g g' D ∧
    (∀ z, D ((H.fingerMove hP).basepoint z) = 0) ∧ 0 ≤ D ∘ Sum.inl ∧ D ∘ Sum.inl ≠ 0

private theorem TipPrecedes.trans {g g' g'' : (H.fingerMove hP).Generator}
    (h : TipPrecedes g g') (h' : TipPrecedes g' g'') : TipPrecedes g g'' := by
  obtain ⟨D, hD, hz, h0, hne⟩ := h
  obtain ⟨E, hE, hz', h0', -⟩ := h'
  have hc : (D + E) ∘ Sum.inl = D ∘ Sum.inl + E ∘ Sum.inl := by
    ext r
    simp
  refine ⟨D + E, hD.add hE, fun z => by rw [Pi.add_apply, hz z, hz' z, add_zero], ?_,
    fun h => hne ?_⟩
  · rw [hc]
    exact add_nonneg h0 h0'
  · rw [hc] at h
    exact le_antisymm (eq_neg_of_add_eq_zero_left h ▸ neg_nonpos.mpr h0') h0

private theorem WeaklyAdmissible.not_tipPrecedes_self (hW : H.WeaklyAdmissible)
    (g : (H.fingerMove hP).Generator) : ¬TipPrecedes g g := by
  rintro ⟨D, hD, hz, h0, hne⟩
  exact hne (weaklyAdmissible_iff.mp hW _
    (H.mem_periodicDomains_fingerMove_iff.mp (isDomainBetween_self_iff.mp ⟨hD, hz⟩)).2 h0)

end Order

section Cancellation

variable [DecidableEq Region] [Fintype Point] [Fintype Region] {H hP}

/-- The hat differential has coefficient one from a generator using the second new point to its
partner, when the original diagram is weakly admissible. -/
private theorem WeaklyAdmissible.hatCoefficient_fingerMoveTipEquiv (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (e : ℤ) (g : H.fingerMoveTipGenerators hP 1) :
    (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) g
      (H.fingerMoveTipEquiv hP 1 0 g) = 1 := by
  have h := hW.hatCoefficient_fingerMoveTipGenerator_one_zero (hP := hP) (y := g)
    (hy := fst_alpha_of_mem_fingerMoveTipGenerators g.property) χ e
  rwa [fingerMoveTipGenerator_eq_self g.property] at h

/-- A domain counted by the hat differential from a generator `g` using the second new point to
the partner of another one `g'`, minus the tip of the finger, makes `g` precede `g'`. -/
private theorem tipPrecedes_of_hatCoefficient_ne_zero (χ' : Region ⊕ Fin 2 → ℤ)
    {g g' : H.fingerMoveTipGenerators hP 1} (hgg' : g ≠ g')
    (h : (H.fingerMove hP).hatCoefficient χ' g (H.fingerMoveTipEquiv hP 1 0 g') ≠ 0) :
    TipPrecedes (g : (H.fingerMove hP).Generator) g' := by
  obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero h
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  set T : Region ⊕ Fin 2 → ℤ := Pi.single (Sum.inr 1) 1
  -- The tip joins `g'` to its partner, so removing it from `D` gives a domain from `g` to `g'`.
  have hT : (H.fingerMove hP).IsDomainBetween g' (H.fingerMoveTipEquiv hP 1 0 g') T := by
    have := isDomainBetween_fingerMove_single_inr_one (hP := hP) (y := g')
      (hy := fst_alpha_of_mem_fingerMoveTipGenerators g'.property)
    rwa [fingerMoveTipGenerator_eq_self g'.property] at this
  have hE : (H.fingerMove hP).IsDomainBetween g g' (D + -T) := hD.add hT.neg
  have hinl : (D + -T) ∘ Sum.inl = D ∘ Sum.inl := by
    ext r
    simp [T]
  refine ⟨D + -T, hE, fun z => by simpa [T] using hz z, hinl ▸ fun r => hD0 (Sum.inl r),
    fun h0 => hgg' (Subtype.ext ?_)⟩
  -- A domain between two generators using the same new point is the transport of its
  -- restriction to the old regions, here zero.
  have hE' : (H.fingerMove hP).IsDomainBetween
      (H.fingerMoveTipGenerator hP g (fst_alpha_of_mem_fingerMoveTipGenerators g.property) 1)
      (H.fingerMoveTipGenerator hP g' (fst_alpha_of_mem_fingerMoveTipGenerators g'.property) 1)
      (D + -T) := by
    rwa [fingerMoveTipGenerator_eq_self g.property, fingerMoveTipGenerator_eq_self g'.property]
  have hzero := eq_fingerMoveDomain_add_of_isDomainBetween_fingerMoveTipGenerator hE'
  rw [h0, map_zero, sub_self, zero_smul, add_zero] at hzero
  exact isDomainBetween_zero_iff.mp (hzero ▸ hE)

variable (hP) in
/-- **The pairs of new generators can be cancelled.** When the original diagram is weakly
admissible, the block of the hat differential of the diagram after a finger move, from the chains
on the generators using the second new point to the coefficients on those using the first, is
bijective: it is unitriangular for the order in which `g` precedes `g'` when a domain from `g` to
`g'` avoiding the basepoints is nonnegative and nonzero on the old regions. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_fingerMove (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (e : ℤ) :
    Function.Bijective (((H.fingerMove hP).hatDifferential
      (H.fingerMoveEuler P χ e)).blockEliminationPivot (H.fingerMoveTipGenerators hP 1)
        (H.fingerMoveTipGenerators hP 0)) := by
  let r (g g' : H.fingerMoveTipGenerators hP 1) : Prop :=
    TipPrecedes (g : (H.fingerMove hP).Generator) g'
  have : IsTrans _ r := ⟨fun _ _ _ => TipPrecedes.trans⟩
  have : Std.Irrefl r := ⟨fun g => hW.not_tipPrecedes_self (g : (H.fingerMove hP).Generator)⟩
  refine LinearMap.bijective_blockEliminationPivot_of_isUnit_of_lt (r := r)
    (H.fingerMoveTipEquiv hP 1 0) (fun g => ?_) (fun g g' hgg' h => ?_)
  · rw [hatDifferential_single_apply, one_mul, hW.hatCoefficient_fingerMoveTipEquiv χ e g]
    exact isUnit_one
  · rw [hatDifferential_single_apply, one_mul] at h
    exact tipPrecedes_of_hatCoefficient_ne_zero _ hgg' h

variable (hW : H.WeaklyAdmissible) (hP) (χ : Region → ℤ) (e : ℤ)
  (hd : (H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) ∘ₗ
    (H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) = 0)

/-- **Cancelling the new generators of a finger move.** When the original diagram is weakly
admissible and the hat differential of the new diagram squares to zero, block Gaussian
elimination of the pairs of new generators contracts the hat complex of the new diagram onto the
reduced differential on the free module on the generators using neither new point, that is, on the
old generators (`TauCeti.HeegaardRegionSystem.fingerMoveGeneratorComplEquiv`). Its coefficients
are the Schur complements of the pivot block (`LinearMap.blockElimination_single_apply`). This is
`LinearMap.blockEliminationContraction`, whose `simp` lemmas compute its inclusion, projection and
homotopy. -/
noncomputable abbrev WeaklyAdmissible.fingerMoveTipContraction :
    LinearSpecialContraction ((H.fingerMove hP).hatDifferential (H.fingerMoveEuler P χ e))
      (LinearMap.blockElimination (hW.bijective_blockEliminationPivot_fingerMove hP χ e)) :=
  LinearMap.blockEliminationContraction _ _ _ _ hd (disjoint_fingerMoveTipGenerators (by decide))

/-- **The hat homology after cancelling the new generators.** When the original diagram is weakly
admissible and the hat differential of the diagram after a finger move squares to zero, the
inclusion of the cancellation of the pairs of new generators identifies the homology of the reduced
differential on the old generators with the hat homology of the new diagram. This is
`TauCeti.LinearContraction.homologyEquiv`, which sends the class of a cycle to the class of its
inclusion. -/
noncomputable abbrev WeaklyAdmissible.fingerMoveTipHomologyEquiv :
    (LinearMap.blockElimination (hW.bijective_blockEliminationPivot_fingerMove hP χ e)).homology
        ((hW.fingerMoveTipContraction hP χ e hd).dN_comp_dN_eq_zero hd) ≃ₗ[ZMod 2]
      (H.fingerMove hP).hatHomology (H.fingerMoveEuler P χ e) hd :=
  (hW.fingerMoveTipContraction hP χ e hd).toLinearContraction.homologyEquiv hd

end Cancellation

end HeegaardRegionSystem

end TauCeti
