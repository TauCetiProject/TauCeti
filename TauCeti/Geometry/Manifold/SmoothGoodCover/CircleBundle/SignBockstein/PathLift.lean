/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Kronecker

/-!
# Actual local deck changes along lifted paths

A continuous lift contained in the domain of a fixed local inverse has a constant deck
change relative to that inverse. This is the local calculation used in an ordered path
subdivision; no connectedness of the total covering space is required.
-/

public noncomputable section

open CategoryTheory TopologicalSpace

namespace TauCeti.SignLine

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)

/-- The actual deck change from a fixed local section to a continuous lifted path. -/
@[expose] def liftedPathDeckChange (e : E) (Γ : C(unitInterval, E))
    (hΓ : ∀ t, q (Γ t) ∈ (hq.isLocalHomeomorph.localInverseAt e).source) :
    LocallyConstant unitInterval ℤˣ where
  toFun t := hq.deckChange e (Γ t) (q (Γ t))
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    exact Filter.Tendsto.eventually Γ.continuous.continuousAt
      (hq.eventually_deckChange_apply_eq (hΓ t))

/-- The actual local deck change is constant along a lifted path in one local domain. -/
theorem deckChange_liftedPath_eq (e : E) (Γ : C(unitInterval, E))
    (hΓ : ∀ t, q (Γ t) ∈ (hq.isLocalHomeomorph.localInverseAt e).source)
    (s t : unitInterval) :
    hq.deckChange e (Γ s) (q (Γ s)) = hq.deckChange e (Γ t) (q (Γ t)) :=
  (liftedPathDeckChange hq e Γ hΓ).apply_eq_of_preconnectedSpace s t

/-- The marked deck bit likewise remains constant along this actual local lift. -/
theorem deckBit_liftedPath_eq (e : E) (Γ : C(unitInterval, E))
    (hΓ : ∀ t, q (Γ t) ∈ (hq.isLocalHomeomorph.localInverseAt e).source)
    (s t : unitInterval) :
    deckBit hq e (Γ s) (q (Γ s)) = deckBit hq e (Γ t) (q (Γ t)) :=
  congrArg (fun g : ℤˣ ↦ additiveIntUnitsAddEquiv (Additive.ofMul g))
    (deckChange_liftedPath_eq hq e Γ hΓ s t)

/-- For an actual finite subdivision of a continuous lifted path into local domains,
the ordered deck bits telescope to the difference of the two endpoint gauges. -/
theorem sum_deckBit_liftedSubdivision (Γ : C(unitInterval, E))
    (v : ℕ → unitInterval) (σ : ℕ → C(unitInterval, unitInterval)) (e : ℕ → E) (n : ℕ)
    (hσ₀ : ∀ i < n, σ i 0 = v i) (hσ₁ : ∀ i < n, σ i 1 = v (i + 1))
    (hlocal : ∀ i < n, ∀ s, q (Γ (σ i s)) ∈
      (hq.isLocalHomeomorph.localInverseAt (e i)).source)
    (hvertex : ∀ i ≤ n, q (Γ (v i)) ∈
      (hq.isLocalHomeomorph.localInverseAt (e i)).source) :
    ∑ i ∈ Finset.range n, deckBit hq (e i) (e (i + 1)) (q (Γ (v (i + 1)))) =
      deckBit hq (e 0) (Γ (v 0)) (q (Γ (v 0))) -
        deckBit hq (e n) (Γ (v n)) (q (Γ (v n))) := by
  let g := fun i ↦ deckBit hq (e i) (Γ (v i)) (q (Γ (v i)))
  calc
    _ = ∑ i ∈ Finset.range n, (g i - g (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := Finset.mem_range.mp hi
      have hl := hlocal i hin 1
      rw [hσ₁ i hin] at hl
      have hc := deckBit_add_deckBit hq (e i) (e (i + 1)) (Γ (v (i + 1)))
        ⟨⟨hl, hvertex (i + 1) (by omega)⟩,
          hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
      have hh := deckBit_liftedPath_eq hq (e i) (Γ.comp (σ i)) (hlocal i hin) 0 1
      simp only [ContinuousMap.comp_apply, hσ₀ i hin, hσ₁ i hin] at hh
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hc.trans hh.symm))
    _ = _ := Finset.sum_range_sub' g n

/-- The deck bit between the actual endpoints of a lifted loop is precisely the
marked monodromy of that loop, with the native opposite action retained. -/
theorem deckBit_actualLift_eq_monodromy {x : M} (γ : Path x x) (a : q ⁻¹' {x})
    (Γ : C(unitInterval, E)) (hΓ : ∀ t, q (Γ t) = γ t) (h₀ : Γ 0 = a) :
    deckBit hq a (Γ 1) x =
      (monodromyBitHom hq a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  have ha : q (a : E) = x := a.property
  have h₁ : q (Γ 1) = x := (hΓ 1).trans γ.target
  have hm := hq.isCoveringMap.monodromy_eq_apply_one (γ := γ) (e := a)
    (Γ := Γ) (funext hΓ) h₀
  have hmem₀ := hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := (a : E))
  have hmem₁ := hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := Γ 1)
  rw [ha] at hmem₀
  rw [h₁] at hmem₁
  have hd' := hq.deckChange_smul_localInverseAt ⟨hmem₀, hmem₁⟩
  have hi₀ := hq.isLocalHomeomorph.localInverseAt_apply_self (x := (a : E))
  have hi₁ := hq.isLocalHomeomorph.localInverseAt_apply_self (x := Γ 1)
  rw [ha] at hi₀
  rw [h₁] at hi₁
  rw [hi₀, hi₁] at hd'
  have hf : hq.fundamentalGroupToMulOpposite a
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        MulOpposite.op (hq.deckChange a (Γ 1) x) :=
    hq.fundamentalGroupToMulOpposite_apply_eq_iff.mpr (hd'.trans hm.symm)
  change additiveIntUnitsAddEquiv (Additive.ofMul (hq.deckChange a (Γ 1) x)) =
    additiveIntUnitsAddEquiv (Additive.ofMul
      (hq.fundamentalGroupToMulOpposite a _).unop)
  rw [hf, MulOpposite.unop_op]

/-- The deck bits of an actual lifted-loop subdivision, closed in its marked local
section, sum to the original loop's native monodromy bit. -/
theorem sum_deckBit_liftedLoopSubdivision {x : M} (γ : Path x x) (a : q ⁻¹' {x})
    (Γ : C(unitInterval, E)) (hΓ : ∀ t, q (Γ t) = γ t) (h₀ : Γ 0 = a)
    (v : ℕ → unitInterval) (σ : ℕ → C(unitInterval, unitInterval)) (e : ℕ → E) (n : ℕ)
    (hv₀ : v 0 = 0) (hvₙ : v n = 1) (he₀ : e 0 = a) (heₙ : e n = a)
    (hσ₀ : ∀ i < n, σ i 0 = v i) (hσ₁ : ∀ i < n, σ i 1 = v (i + 1))
    (hlocal : ∀ i < n, ∀ s, q (Γ (σ i s)) ∈
      (hq.isLocalHomeomorph.localInverseAt (e i)).source)
    (hvertex : ∀ i ≤ n, q (Γ (v i)) ∈
      (hq.isLocalHomeomorph.localInverseAt (e i)).source) :
    ∑ i ∈ Finset.range n, deckBit hq (e i) (e (i + 1)) (q (Γ (v (i + 1)))) =
      (monodromyBitHom hq a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  have hs := sum_deckBit_liftedSubdivision hq Γ v σ e n hσ₀ hσ₁ hlocal hvertex
  have h₁ : q (Γ 1) = x := (hΓ 1).trans γ.target
  rw [hv₀, hvₙ, he₀, heₙ, h₀, deckBit_self, zero_sub,
    ZMod.neg_eq_self_mod_two, h₁] at hs
  exact hs.trans (deckBit_actualLift_eq_monodromy hq γ a Γ hΓ h₀)

/-- The product of the actual local deck changes of this finite lifted-loop subdivision
is the native marked deck element, rather than only a chosen abstract character. -/
theorem prod_deckChange_liftedLoopSubdivision {x : M} (γ : Path x x) (a : q ⁻¹' {x})
    (Γ : C(unitInterval, E)) (hΓ : ∀ t, q (Γ t) = γ t) (h₀ : Γ 0 = a)
    (v : ℕ → unitInterval) (σ : ℕ → C(unitInterval, unitInterval)) (e : ℕ → E) (n : ℕ)
    (hv₀ : v 0 = 0) (hvₙ : v n = 1) (he₀ : e 0 = a) (heₙ : e n = a)
    (hσ₀ : ∀ i < n, σ i 0 = v i) (hσ₁ : ∀ i < n, σ i 1 = v (i + 1))
    (hlocal : ∀ i < n, ∀ s, q (Γ (σ i s)) ∈
      (hq.isLocalHomeomorph.localInverseAt (e i)).source)
    (hvertex : ∀ i ≤ n, q (Γ (v i)) ∈
      (hq.isLocalHomeomorph.localInverseAt (e i)).source) :
    ∏ i ∈ Finset.range n, hq.deckChange (e i) (e (i + 1)) (q (Γ (v (i + 1)))) =
      (hq.fundamentalGroupToMulOpposite a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).unop := by
  have hs := sum_deckBit_liftedLoopSubdivision hq γ a Γ hΓ h₀ v σ e n
    hv₀ hvₙ he₀ heₙ hσ₀ hσ₁ hlocal hvertex
  apply (AddEquiv.toMultiplicativeRight additiveIntUnitsAddEquiv).injective
  change Multiplicative.ofAdd (additiveIntUnitsAddEquiv (Additive.ofMul
    (∏ i ∈ Finset.range n, hq.deckChange (e i) (e (i + 1)) (q (Γ (v (i + 1))))))) = _
  rw [ofMul_prod, map_sum]
  exact congrArg Multiplicative.ofAdd hs

end TauCeti.SignLine
