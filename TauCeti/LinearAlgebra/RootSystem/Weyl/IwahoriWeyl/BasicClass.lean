/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedConjClasses.Straight
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Frobenius
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Basic straight classes of the Iwahori–Weyl group

Let `P` be a root datum with cocharacter lattice `N` and base `b`, and let `Γ` act on `P` through
the powers of an automorphism `φ`. Let `σ` be an endomorphism of the Iwahori–Weyl group `N ⋊ W`
which is the action of an inner form of `φ` (`RootPairing.IsInnerFrobenius`), and suppose that `σ`
maps the length-zero subgroup `Ω` into itself, as the action of Frobenius does for an Iwahori
subgroup which Frobenius preserves. A `σ`-conjugacy class in `N ⋊ W` has a dominant Newton point in
`ℚ ⊗ N` and a Kottwitz class in the coinvariants `(N ⧸ ℤΦ^∨)_Γ`. The class is **basic** when all
roots vanish on its Newton point, and it is straight when it contains a `σ`-straight element for the
length `ℓ`.

The basic straight classes are the classes of the elements of `Ω`. Indeed some twisted norm of `w`
is a translation. If `w` is straight and basic, the length of this norm is a positive multiple of
`ℓ(w)`, and it is zero because all roots vanish on the translation. As `Ω` is isomorphic to
`N ⧸ ℤΦ^∨`, it follows that the Kottwitz class is a bijection from the basic straight classes onto
`(N ⧸ ℤΦ^∨)_Γ`. The basic elements of the Kottwitz set `B(G)` of an unramified group are classified
by the same coinvariants.

## Main results

* `RootPairing.Base.mk_eq_mk_iff_of_mem_componentAlcoveStabilizer`: two elements of `Ω` are
  `σ`-conjugate in `N ⋊ W` exactly when they have the same Kottwitz class.
* `RootPairing.IsInnerFrobenius.isStraight_and_mem_corootKer_iff`: the basic straight classes are
  the classes of the elements of `Ω`.
* `RootPairing.IsInnerFrobenius.bijOn_twistedConjClassesToCoinvariants`: **the basic straight
  classes are classified by the Kottwitz class**.
* `RootPairing.IsInnerFrobenius.existsUnique_isStraight_of_mem_corootKer`: each basic class has the
  same two invariants as exactly one straight class.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §§2–3, for the comparison of the straight classes with `B(G)`.
* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5, for the
  classification of the basic elements of `B(G)`.
-/

public section

open Function MonoidHom Module Representation Set TauCeti TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Finite ι]
  [Free ℤ N] [Module.Finite ℤ N]
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut} {φ : Γ}

/-- **The elements of `Ω` are classified up to `σ`-conjugacy by the Kottwitz class.** Here `σ` maps
`Ω` into itself and acts on the translation parts modulo the coroot lattice as `μ φ`, and `Γ` acts
through the powers of `μ φ`. -/
theorem Base.mk_eq_mk_iff_of_mem_componentAlcoveStabilizer (b : P.Base)
    (hΩ : ∀ f : P.extendedAffineWeylGroup, f.val ∈ P.componentAlcoveStabilizer b →
      (σ f).val ∈ P.componentAlcoveStabilizer b)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ f, (σ f).val 0 - (μ φ).coweightEquiv.symm (f.val 0) ∈ P.corootSpan ℤ)
    {v w : P.extendedAffineWeylGroup} (hv : v.val ∈ P.componentAlcoveStabilizer b)
    (hw : w.val ∈ P.componentAlcoveStabilizer b) :
    TwistedConjClasses.mk σ v = TwistedConjClasses.mk σ w ↔
      P.hodgeSharp μ (v.val 0) = P.hodgeSharp μ (w.val 0) := by
  have := b.isReduced
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg (twistedConjClassesToCoinvariants fun f ↦
      extendedAffineWeylGroupToCoinvariants_map_of_sub_mem (hσ f)) h
  -- The class of the translation part, as a homomorphism. It is injective on `Ω`.
  let κ : P.extendedAffineWeylGroup →* Multiplicative (N ⧸ P.corootSpan ℤ) :=
    (P.componentAlcoveStabilizerEquivQuotient b).toMonoidHom.comp <|
      SemidirectProduct.rightHom.comp (P.componentAlcoveStabilizerMulEquiv b).symm.toMonoidHom
  have hκ (f) : κ f = .ofAdd (Submodule.Quotient.mk (f.val 0)) := by
    simp [κ, componentAlcoveStabilizerMulEquiv_symm_apply_right,
      -componentAlcoveStabilizerEquivQuotient_apply]
  have hκσ (f) : κ (σ f) = .ofAdd (P.fundamentalGroupRepresentation μ φ (κ f).toAdd) := by
    rw [hκ, hκ, toAdd_ofAdd, fundamentalGroupRepresentation_mk, dualGaloisRepresentation_apply,
      dualGaloisAction_apply, Equiv.autFlip_smul_coweight, (Submodule.Quotient.eq _).mpr (hσ f)]
  have hinj {f g : P.extendedAffineWeylGroup} (hf : f.val ∈ P.componentAlcoveStabilizer b)
      (hg : g.val ∈ P.componentAlcoveStabilizer b) (hfg : κ f = κ g) : f = g := by
    have := (P.componentAlcoveStabilizerEquivQuotient b).injective (a₁ := ⟨_, hf⟩) (a₂ := ⟨_, hg⟩)
      (by simpa [hκ] using hfg)
    exact Subtype.ext congr(($this).val)
  obtain ⟨z, hz⟩ := (P.hodgeSharp_eq_hodgeSharp_iff_of_forall_mem_zpowers μ hφ).mp h
  obtain ⟨g, hg⟩ := (P.componentAlcoveStabilizerEquivQuotient b).surjective (.ofAdd z)
  let g' := Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) g
  have hκg : κ g' = .ofAdd z := by
    rw [← hg, hκ, componentAlcoveStabilizerEquivQuotient_apply, Subgroup.coe_inclusion]
  -- The element `v` is `g'⁻¹ w σ(g')`, as both lie in `Ω` and have the same class.
  suffices hvw : v = g'⁻¹ * w * σ g' by rw [hvw, TwistedConjClasses.mk_inv_mul_mul]
  refine hinj hv (mul_mem (mul_mem (inv_mem g.property) hw) (hΩ g' g.property)) ?_
  rw [map_mul, map_mul, map_inv, hκσ, hκg, hκ, hκ, toAdd_ofAdd, ← ofAdd_neg, ← ofAdd_add,
    ← ofAdd_add, sub_eq_iff_eq_add.mp hz.symm]
  congr 1
  abel

namespace IsInnerFrobenius

variable [P.IsReduced] [P.flip.IsReduced] [Free ℤ M] [Module.Finite ℤ M] {b : P.Base}
  [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] {F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N}

/-- **The basic straight classes are the classes of the elements of `Ω`**, for the action `σ` of an
inner form which maps `Ω` into itself. -/
theorem isStraight_and_mem_corootKer_iff {g : P.Aut} (h : P.IsInnerFrobenius g σ F)
    (hΩ : ∀ f : P.extendedAffineWeylGroup, f.val ∈ P.componentAlcoveStabilizer b →
      (σ f).val ∈ P.componentAlcoveStabilizer b) (c : σ.TwistedConjClasses) :
    c.IsStraight b.iwahoriWeylLength ∧
        b.twistedConjClassesNewtonPoint h.mem_periodicPts c ∈ (P.flip.baseChange ℚ).corootKer ↔
      ∃ w, TwistedConjClasses.mk σ w = c ∧ w.val ∈ P.componentAlcoveStabilizer b := by
  -- All roots vanish on the Newton point of `w` when a twisted norm which is a translation has
  -- length zero.
  have key (w : P.extendedAffineWeylGroup) : ∃ n ≠ 0,
      b.dominantNewtonPoint σ w ∈ (P.flip.baseChange ℚ).corootKer ↔
        b.iwahoriWeylLength (σ.twistedNorm n w) = 0 := by
    obtain ⟨n, x, hx⟩ := h.exists_isNormTranslation w
    have hnorm : σ.twistedNorm n w = P.cocharacterTranslation (.ofAdd x) :=
      Subtype.ext (by simpa using hx.map_twistedNorm_eq)
    refine ⟨n, hx.ne_zero, ?_⟩
    rw [hnorm, ← b.iwahoriWeylLength_cocharacterTranslation_dominantRepresentative,
      b.iwahoriWeylLength_cocharacterTranslation_eq_zero_iff, b.dominantNewtonPoint_eq_tmul hx]
    simp [mem_corootKer, hx.ne_zero]
  constructor
  · rintro ⟨hc, hν⟩
    obtain ⟨w, rfl, hw⟩ := TwistedConjClasses.isStraight_iff.mp hc
    obtain ⟨n, hn, hnw⟩ := key w
    rw [Base.twistedConjClassesNewtonPoint_mk, hnw, isStraight_iff.mp hw] at hν
    exact ⟨w, rfl, (b.iwahoriWeylLength_eq_zero_iff w).mp ((Nat.mul_eq_zero.mp hν).resolve_left hn)⟩
  · rintro ⟨w, rfl, hw⟩
    have hnorm (n : ℕ) : b.iwahoriWeylLength (σ.twistedNorm n w) = 0 :=
      (b.iwahoriWeylLength_eq_zero_iff _).mpr <|
        twistedNorm_mem σ (H := (P.componentAlcoveStabilizer b).subgroupOf _) hΩ hw n
    obtain ⟨n, -, hnw⟩ := key w
    refine ⟨IsStraight.mk (isStraight_iff.mpr fun n ↦ ?_), ?_⟩
    · rw [hnorm, (b.iwahoriWeylLength_eq_zero_iff w).mpr hw, mul_zero]
    · rw [Base.twistedConjClassesNewtonPoint_mk, hnw, hnorm]

/-- **The basic straight classes are classified by the Kottwitz class.** Let `σ` be the action of an
inner form of `μ φ` which maps `Ω` into itself, and let `Γ` act through the powers of `μ φ`.
The Kottwitz class is a bijection from the straight `σ`-conjugacy classes on whose Newton point all
roots vanish onto the coinvariants `(N ⧸ ℤΦ^∨)_Γ`. -/
theorem bijOn_twistedConjClassesToCoinvariants (h : P.IsInnerFrobenius (μ φ) σ F)
    (hΩ : ∀ f : P.extendedAffineWeylGroup, f.val ∈ P.componentAlcoveStabilizer b →
      (σ f).val ∈ P.componentAlcoveStabilizer b)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) :
    BijOn (twistedConjClassesToCoinvariants fun f ↦
        extendedAffineWeylGroupToCoinvariants_map_of_sub_mem
          (h.map_apply_zero_sub_mem_corootSpan f))
      {c | c.IsStraight b.iwahoriWeylLength ∧
        b.twistedConjClassesNewtonPoint h.mem_periodicPts c ∈ (P.flip.baseChange ℚ).corootKer}
      univ := by
  simp only [h.isStraight_and_mem_corootKer_iff hΩ]
  refine ⟨mapsTo_univ _ _, ?_, fun c _ ↦ ?_⟩
  · rintro _ ⟨v, rfl, hv⟩ _ ⟨w, rfl, hw⟩ hvw
    rw [twistedConjClassesToCoinvariants_mk, twistedConjClassesToCoinvariants_mk] at hvw
    exact (b.mk_eq_mk_iff_of_mem_componentAlcoveStabilizer hΩ hφ
      h.map_apply_zero_sub_mem_corootSpan hv hw).mpr hvw
  · obtain ⟨x, rfl⟩ := P.hodgeSharp_surjective μ c
    obtain ⟨ω, hω⟩ := (P.componentAlcoveStabilizerEquivQuotient b).surjective
      (.ofAdd (Submodule.Quotient.mk x))
    refine ⟨_, ⟨Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω,
      rfl, ω.property⟩, ?_⟩
    rw [componentAlcoveStabilizerEquivQuotient_apply, Multiplicative.ofAdd.injective.eq_iff] at hω
    rw [twistedConjClassesToCoinvariants_mk, hodgeSharp_apply, hodgeSharp_apply, ← hω,
      Subgroup.coe_inclusion]

/-- **Every basic class has the invariants of a unique straight class.** If all roots vanish on the
Newton point of the `σ`-conjugacy class `c`, there is exactly one straight class with the same
Newton point and the same Kottwitz class as `c`. The hypotheses are those of
`RootPairing.IsInnerFrobenius.bijOn_twistedConjClassesToCoinvariants`. -/
theorem existsUnique_isStraight_of_mem_corootKer (h : P.IsInnerFrobenius (μ φ) σ F)
    (hΩ : ∀ f : P.extendedAffineWeylGroup, f.val ∈ P.componentAlcoveStabilizer b →
      (σ f).val ∈ P.componentAlcoveStabilizer b)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) {c : σ.TwistedConjClasses}
    (hc : b.twistedConjClassesNewtonPoint h.mem_periodicPts c ∈
      (P.flip.baseChange ℚ).corootKer) :
    ∃! c' : σ.TwistedConjClasses, c'.IsStraight b.iwahoriWeylLength ∧
      b.twistedConjClassesNewtonPoint h.mem_periodicPts c' =
        b.twistedConjClassesNewtonPoint h.mem_periodicPts c ∧
      twistedConjClassesToCoinvariants (fun f ↦ extendedAffineWeylGroupToCoinvariants_map_of_sub_mem
        (h.map_apply_zero_sub_mem_corootSpan f)) c' =
      twistedConjClassesToCoinvariants (fun f ↦ extendedAffineWeylGroupToCoinvariants_map_of_sub_mem
        (h.map_apply_zero_sub_mem_corootSpan f)) c := by
  have hbij := h.bijOn_twistedConjClassesToCoinvariants hΩ hφ
  obtain ⟨c', ⟨hs, hν⟩, hκ⟩ := hbij.surjOn (mem_univ (twistedConjClassesToCoinvariants _ c))
  refine ⟨c', ⟨hs, ?_, hκ⟩, fun d ⟨hd, hdν, hdκ⟩ ↦
    hbij.injOn ⟨hd, hdν ▸ hc⟩ ⟨hs, hν⟩ (hdκ.trans hκ.symm)⟩
  obtain ⟨v, rfl⟩ := TwistedConjClasses.mk_surjective σ c'
  obtain ⟨w, rfl⟩ := TwistedConjClasses.mk_surjective σ c
  simp only [Base.twistedConjClassesNewtonPoint_mk, twistedConjClassesToCoinvariants_mk]
    at hc hν hκ ⊢
  exact h.dominantNewtonPoint_eq_of_mem_corootKer hφ hν hc hκ

end IsInnerFrobenius

end RootPairing
