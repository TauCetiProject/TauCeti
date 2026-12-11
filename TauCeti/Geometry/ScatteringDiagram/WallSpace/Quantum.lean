/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Completion
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Basic

/-!
# Directed wall spaces for based quantum tori

Given positive degree data `(L, P, δ)` and an alternating integral bilinear form `β` on `L`, the
strictly positive Lie algebra `TauCeti.QuantumTorus.strictlyPositiveSubmodule d u β` of
`TauCeti.QuantumTorus R L u β` carries a `TauCeti.DirectedWallSpaces` structure over the spatial
identity map `AddMonoidHom.id L`.

At a nonzero degree `n ∈ P`, a wall normal `m : L →+ ℤ` is eligible
(`LinearMap.BilinForm.IsEligibleNormal`) when it is nonzero and rationally proportional over `ℤ`
to the contracted normal `v ↦ β v n`. On eligible pairs `(n, m)` the wall submodule is `R ∙ z^n`,
and on all other pairs it is `⊥`.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii).
-/

public section

namespace TauCeti.QuantumTorus

open TauCeti

section WallSpaces

variable {R S L : Type*} [CommRing R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

private noncomputable def quantumWallLine (n : L) (m : L →+ ℤ) :
    Submodule R (strictlyPositiveSubmodule d u β) := by
  classical
  exact if h : (n ∈ d.monoid ∧ n ≠ 0) ∧ β.IsEligibleNormal n m then
    R ∙ positiveLieMonomial d u β n h.1.1 h.1.2
  else
    ⊥

private theorem quantumWallLine_of_eligible {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {m : L →+ ℤ} (hm : β.IsEligibleNormal n m) :
    quantumWallLine (R := R) d u β n m = R ∙ positiveLieMonomial d u β n hn hn0 := by
  classical
  simp [quantumWallLine, hn, hn0, hm]

private theorem quantumWallLine_of_not_eligible {n : L} {m : L →+ ℤ}
    (h : ¬((n ∈ d.monoid ∧ n ≠ 0) ∧ β.IsEligibleNormal n m)) :
    quantumWallLine (R := R) d u β n m = ⊥ := by
  rw [quantumWallLine]
  exact dite_eq_right h

private theorem quantumWallLine_lie_mem (hβ : β.IsAlt) {n n' : L} {m m' : L →+ ℤ}
    {x y : strictlyPositiveSubmodule d u β}
    (hx : x ∈ quantumWallLine d u β n m) (hy : y ∈ quantumWallLine d u β n' m') :
    ⁅x, y⁆ ∈ quantumWallLine d u β (n + n')
      (TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m') := by
  classical
  by_cases hn : (n ∈ d.monoid ∧ n ≠ 0) ∧ β.IsEligibleNormal n m
  swap
  · rw [quantumWallLine_of_not_eligible d u β hn, Submodule.mem_bot] at hx
    rw [hx, zero_lie]
    exact zero_mem _
  by_cases hn' : (n' ∈ d.monoid ∧ n' ≠ 0) ∧ β.IsEligibleNormal n' m'
  swap
  · rw [quantumWallLine_of_not_eligible d u β hn', Submodule.mem_bot] at hy
    rw [hy, lie_zero]
    exact zero_mem _
  obtain ⟨⟨hn, hn0⟩, hm⟩ := hn
  obtain ⟨⟨hn', hn0'⟩, hm'⟩ := hn'
  rw [quantumWallLine_of_eligible d u β hn hn0 hm, Submodule.mem_span_singleton] at hx
  rw [quantumWallLine_of_eligible d u β hn' hn0' hm', Submodule.mem_span_singleton] at hy
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  rw [smul_lie, lie_smul, positiveLieMonomial_lie hβ hn hn0 hn' hn0']
  by_cases hnn' : β n n' = 0
  · simp [hnn']
  · have hbr := hm.bracketCharacter hβ hm' hnn'
    rw [quantumWallLine_of_eligible d u β (d.monoid.add_mem hn hn')
      (d.add_ne_zero hn hn' hn0) hbr]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

/-- Directed wall spaces on the strictly positive Lie algebra of `QuantumTorus R L u β` for an
alternating form `β`. -/
noncomputable def wallSpaces (hβ : β.IsAlt) :
    DirectedWallSpaces (AddMonoidHom.id L) (strictlyPositiveGrading d u β) where
  wall := quantumWallLine d u β
  wall_le_piece n m := by
    classical
    by_cases h : (n ∈ d.monoid ∧ n ≠ 0) ∧ β.IsEligibleNormal n m
    · rw [quantumWallLine_of_eligible d u β h.1.1 h.1.2 h.2, Submodule.span_singleton_le_iff_mem]
      exact positiveLieMonomial_mem_strictlyPositiveGrading h.1.1 h.1.2
    · rw [quantumWallLine_of_not_eligible d u β h]
      exact bot_le
  zero_normal n :=
    quantumWallLine_of_not_eligible d u β fun h ↦ h.2.ne_zero rfl
  nontangent n m hm :=
    quantumWallLine_of_not_eligible d u β fun h ↦ hm (h.2.apply_self_eq_zero hβ)
  rescale n m c hc := by
    classical
    simp [quantumWallLine, LinearMap.BilinForm.isEligibleNormal_zsmul_iff hc]
  bracket_mem := quantumWallLine_lie_mem d u β hβ

/-- On an allowed nonzero degree and an eligible normal, the wall space is the `R`-span of
the corresponding positive Lie monomial. -/
theorem wallSpaces_wall_eq_span (hβ : β.IsAlt) {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {m : L →+ ℤ} (hm : β.IsEligibleNormal n m) :
    (wallSpaces (R := R) d u β hβ).wall n m = R ∙ positiveLieMonomial d u β n hn hn0 :=
  quantumWallLine_of_eligible d u β hn hn0 hm

/-- Outside allowed nonzero degrees, every wall space vanishes. -/
theorem wallSpaces_wall_eq_bot_of_notMem_or_eq_zero (hβ : β.IsAlt) {n : L}
    (hn : n ∉ d.monoid ∨ n = 0) (m : L →+ ℤ) :
    (wallSpaces (R := R) d u β hβ).wall n m = ⊥ :=
  quantumWallLine_of_not_eligible d u β fun h ↦ hn.elim (· h.1.1) (h.1.2 ·)

/-- A non-eligible normal carries no nonzero wall elements. -/
theorem wallSpaces_wall_eq_bot_of_not_isEligibleNormal (hβ : β.IsAlt) (n : L) {m : L →+ ℤ}
    (hm : ¬ β.IsEligibleNormal n m) :
    (wallSpaces (R := R) d u β hβ).wall n m = ⊥ :=
  quantumWallLine_of_not_eligible d u β fun h ↦ hm h.2

/-- When two degrees pair to zero under `β`, elements in their wall spaces commute: each eligible
normal annihilates the other degree, so this is
`TauCeti.DirectedWallSpaces.lie_eq_zero_of_apply_eq_zero`. -/
theorem lie_eq_zero_of_form_eq_zero (hβ : β.IsAlt) {n n' : L} {m m' : L →+ ℤ}
    {x y : strictlyPositiveSubmodule d u β}
    (hx : x ∈ (wallSpaces (R := R) d u β hβ).wall n m)
    (hy : y ∈ (wallSpaces (R := R) d u β hβ).wall n' m')
    (hnn' : β n n' = 0) :
    ⁅x, y⁆ = 0 := by
  by_cases hm : β.IsEligibleNormal n m
  swap
  · rw [wallSpaces_wall_eq_bot_of_not_isEligibleNormal d u β hβ n hm, Submodule.mem_bot] at hx
    rw [hx, zero_lie]
  by_cases hm' : β.IsEligibleNormal n' m'
  swap
  · rw [wallSpaces_wall_eq_bot_of_not_isEligibleNormal d u β hβ n' hm', Submodule.mem_bot] at hy
    rw [hy, lie_zero]
  refine (wallSpaces d u β hβ).lie_eq_zero_of_apply_eq_zero hx hy ?_ ?_
  · rw [AddMonoidHom.id_apply, hm.apply_eq_zero_iff, ← neg_eq_zero, hβ.neg_eq n' n, hnn']
  · rw [AddMonoidHom.id_apply, hm'.apply_eq_zero_iff, hnn']

section Naturality

variable [CommRing S] {u' : Sˣ}

/-- Coefficient ring maps send wall elements to wall elements of the same degree and normal. -/
theorem mapPositiveRingHom_mem_wallSpaces (hβ : β.IsAlt) (φ : R →+* S) (hφ : φ (u : R) = u')
    {n : L} {m : L →+ ℤ} {x : strictlyPositiveSubmodule d u β}
    {y : strictlyPositiveSubmodule d u' β}
    (hy : y.val = mapPositiveRingHom β φ hφ x.val)
    (hx : x ∈ (wallSpaces (R := R) d u β hβ).wall n m) :
    y ∈ (wallSpaces (R := S) d u' β hβ).wall n m := by
  classical
  by_cases h : (n ∈ d.monoid ∧ n ≠ 0) ∧ β.IsEligibleNormal n m
  · rw [wallSpaces_wall_eq_span d u β hβ h.1.1 h.1.2 h.2, Submodule.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [wallSpaces_wall_eq_span d u' β hβ h.1.1 h.1.2 h.2, Submodule.mem_span_singleton]
    refine ⟨φ r, Subtype.ext ?_⟩
    rw [hy]
    simp only [val_positiveLieMonomial, Submodule.coe_smul_of_tower, mapPositiveRingHom_smul,
      mapPositiveRingHom_positiveMonomial]
  · have hbot : (wallSpaces (R := R) d u β hβ).wall n m = ⊥ :=
      quantumWallLine_of_not_eligible d u β h
    rw [hbot, Submodule.mem_bot] at hx
    have hy0 : y = 0 :=
      Subtype.ext (by rw [hy, hx, Submodule.coe_zero, map_zero, Submodule.coe_zero])
    rw [hy0]
    exact zero_mem _

/-- Over rational algebras, `mapStrictlyPositiveLieHom` preserves all quantum wall spaces. -/
theorem mapStrictlyPositiveLieHom_mem_wallSpaces [Algebra ℚ R] [Algebra ℚ S]
    (hβ : β.IsAlt) (φ : R →+* S) (hφ : φ (u : R) = u') {n : L} {m : L →+ ℤ}
    {x : strictlyPositiveSubmodule d u β}
    (hx : x ∈ (wallSpaces (R := R) d u β hβ).wall n m) :
    mapStrictlyPositiveLieHom d β φ hφ x ∈ (wallSpaces (R := S) d u' β hβ).wall n m :=
  mapPositiveRingHom_mem_wallSpaces d u β hβ φ hφ (val_mapStrictlyPositiveLieHom d β φ hφ x) hx

end Naturality

end WallSpaces

end TauCeti.QuantumTorus
