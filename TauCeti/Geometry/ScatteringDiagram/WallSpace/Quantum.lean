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
strictly positive Lie algebra `TauCeti.QuantumTorus.strictlyPositiveLieSubalgebra d u β` of
`TauCeti.QuantumTorus R L u β` carries a `TauCeti.DirectedWallSpaces` structure over the spatial
identity map `AddMonoidHom.id L`.

At a nonzero degree `n ∈ P`, a wall normal `m : L →+ ℤ` is eligible when it is nonzero and
rationally proportional over `ℤ` to the contracted normal `v ↦ β v n`, matching the integral-normal
walls of a skew lattice datum. On eligible pairs `(n, m)` the wall submodule is `R ∙ z^n`, and on
all other pairs it is `⊥`.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii).
-/

public section

namespace TauCeti.QuantumTorus

open TauCeti

section Normals

variable {L : Type*} [AddCommGroup L]

/-- The integral linear functional `v ↦ β v n` paired with a degree `n : L` by a bilinear form
`β`. For an alternating form it annihilates `n`. -/
def normalOf (β : LinearMap.BilinForm ℤ L) (n : L) : L →+ ℤ :=
  (β.flip n).toAddMonoidHom

@[simp]
theorem normalOf_apply (β : LinearMap.BilinForm ℤ L) (n v : L) :
    normalOf β n v = β v n :=
  (rfl)

@[simp]
theorem normalOf_add (β : LinearMap.BilinForm ℤ L) (n n' : L) :
    normalOf β (n + n') = normalOf β n + normalOf β n' := by
  ext v
  simp

theorem normalOf_self_eq_zero {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt) (n : L) :
    normalOf β n n = 0 :=
  hβ n

/-- An integral normal `m : L →+ ℤ` is eligible at degree `n` for `β` when `m ≠ 0` and `m` is
rationally proportional over `ℤ` to `normalOf β n`. -/
def IsEligibleNormal (β : LinearMap.BilinForm ℤ L) (n : L) (m : L →+ ℤ) : Prop :=
  m ≠ 0 ∧ ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • m = b • normalOf β n

theorem IsEligibleNormal.ne_zero {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    (hm : IsEligibleNormal β n m) : m ≠ 0 :=
  hm.1

theorem IsEligibleNormal.normalOf_ne_zero {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    (hm : IsEligibleNormal β n m) : normalOf β n ≠ 0 := by
  intro h0
  obtain ⟨a, b, ha, -, hab⟩ := hm.2
  rw [h0, smul_zero] at hab
  apply hm.1
  ext v
  have hv : a * m v = 0 := by simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab
  exact (Int.mul_eq_zero.mp hv).resolve_left ha

theorem IsEligibleNormal.apply_self_eq_zero {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt)
    {n : L} {m : L →+ ℤ} (hm : IsEligibleNormal β n m) :
    m n = 0 := by
  obtain ⟨a, b, ha, -, hab⟩ := hm.2
  have hv : a * m n = b * β n n := by
    simpa using congrArg (fun f : L →+ ℤ ↦ f n) hab
  rw [hβ n, mul_zero] at hv
  exact (Int.mul_eq_zero.mp hv).resolve_left ha

theorem IsEligibleNormal.of_normalOf {β : LinearMap.BilinForm ℤ L} {n : L}
    (hn : normalOf β n ≠ 0) :
    IsEligibleNormal β n (normalOf β n) :=
  ⟨hn, 1, 1, one_ne_zero, one_ne_zero, rfl⟩

@[simp]
theorem isEligibleNormal_zsmul_iff {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    {c : ℤ} (hc : c ≠ 0) :
    IsEligibleNormal β n (c • m) ↔ IsEligibleNormal β n m := by
  have hm0 : c • m ≠ 0 ↔ m ≠ 0 := not_congr ⟨fun h ↦ by
    ext v
    have hv : c * m v = 0 := by simpa using congrArg (fun f : L →+ ℤ ↦ f v) h
    exact (Int.mul_eq_zero.mp hv).resolve_left hc, fun h ↦ by simp [h]⟩
  refine ⟨fun ⟨hc0, a, b, ha, hb, hab⟩ ↦ ?_, fun ⟨hm, a, b, ha, hb, hab⟩ ↦ ?_⟩
  · refine ⟨hm0.mp hc0, a * c, b, mul_ne_zero ha hc, hb, ?_⟩
    rwa [mul_smul]
  · refine ⟨hm0.mpr hm, a, c * b, ha, mul_ne_zero hc hb, ?_⟩
    rw [smul_comm, hab, mul_smul]

/-- An integral normal is eligible at `n` if and only if it is nonzero and has the same kernel as
`normalOf β n`. -/
theorem isEligibleNormal_iff_ker_eq {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ} :
    IsEligibleNormal β n m ↔ m ≠ 0 ∧ m.ker = (normalOf β n).ker := by
  constructor
  · rintro ⟨hm0, a, b, ha, hb, hab⟩
    refine ⟨hm0, AddSubgroup.ext fun v ↦ ?_⟩
    have hv : a * m v = b * normalOf β n v := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab
    simp only [AddMonoidHom.mem_ker, normalOf_apply]
    constructor
    · intro hmv
      rw [hmv, mul_zero] at hv
      exact (Int.mul_eq_zero.mp hv.symm).resolve_left hb
    · intro hnv
      simp only [normalOf_apply, hnv, mul_zero] at hv
      exact (Int.mul_eq_zero.mp hv).resolve_left ha
  · rintro ⟨hm0, hker⟩
    obtain ⟨a, b, ha, hab⟩ := (normalOf β n).exists_ne_zero_zsmul_eq_of_ker_le m hker.ge
    refine ⟨hm0, a, b, ha, ?_, hab⟩
    intro hb
    rw [hb, zero_smul] at hab
    apply hm0
    ext v
    have hv : a * m v = 0 := by simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab
    exact (Int.mul_eq_zero.mp hv).resolve_left ha

/-- Eligible normals with nonvanishing form pairing contract via `bracketCharacter` to an eligible
normal at the sum degree. -/
theorem IsEligibleNormal.bracketCharacter {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt)
    {n n' : L} {m m' : L →+ ℤ}
    (hm : IsEligibleNormal β n m) (hm' : IsEligibleNormal β n' m') (hnn' : β n n' ≠ 0) :
    IsEligibleNormal β (n + n') (TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m') := by
  obtain ⟨a, b, ha, hb, hab⟩ := hm.2
  obtain ⟨a', b', ha', hb', hab'⟩ := hm'.2
  have hrel : (a * a') • TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m' =
      (b * b' * β n' n) • normalOf β (n + n') := by
    ext v
    have hmn' : a * m n' = b * β n' n := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f n') hab
    have hm'n : a' * m' n = - (b' * β n' n) := by
      have h0 : a' * m' n = b' * β n n' := by
        simpa using congrArg (fun f : L →+ ℤ ↦ f n) hab'
      rw [h0, ← hβ.neg_eq n' n]
      ring
    have hmv : a * m v = b * β v n := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab
    have hm'v : a' * m' v = b' * β v n' := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab'
    simp only [TauCeti.bracketCharacter_apply, AddMonoidHom.coe_id, id_eq,
      AddMonoidHom.zsmul_apply, zsmul_eq_mul, normalOf_add, AddMonoidHom.add_apply,
      normalOf_apply]
    calc
      a * a' * (m n' * m' v - m' n * m v)
        = (a * m n') * (a' * m' v) - (a' * m' n) * (a * m v) := by ring
      _ = (b * β n' n) * (b' * β v n') - (-(b' * β n' n)) * (b * β v n) := by
            rw [hmn', hm'n, hmv, hm'v]
      _ = b * b' * β n' n * (β v n + β v n') := by ring
  have hnorm : normalOf β (n + n') ≠ 0 := by
    intro h0
    have hn0 : normalOf β (n + n') n = 0 := by simp [h0]
    simp only [normalOf_add, AddMonoidHom.add_apply, normalOf_apply, hβ n, zero_add] at hn0
    exact hnn' hn0
  have hbc : b * b' * β n' n ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hb hb') ?_
    intro h0
    apply hnn'
    have := hβ.neg_eq n' n
    rw [h0, neg_zero] at this
    exact this.symm
  have hchar : TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m' ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hrel
    apply hnorm
    ext v
    have hv : b * b' * β n' n * normalOf β (n + n') v = 0 := by
      simpa only [AddMonoidHom.zsmul_apply, AddMonoidHom.zero_apply, smul_eq_mul] using
        congrArg (fun f : L →+ ℤ ↦ f v) hrel.symm
    exact (Int.mul_eq_zero.mp hv).resolve_left hbc
  exact ⟨hchar, a * a', b * b' * β n' n, mul_ne_zero ha ha', hbc, hrel⟩

end Normals

section WallSpaces

variable {R S L : Type*} [CommRing R] [AddCommGroup L]
  (d : PositiveDegrees L) (u : Rˣ) (β : LinearMap.BilinForm ℤ L)

private noncomputable def quantumWallLine (n : L) (m : L →+ ℤ) :
    Submodule R (strictlyPositiveLieSubalgebra d u β) := by
  classical
  exact if h : (n ∈ d.monoid ∧ n ≠ 0) ∧ IsEligibleNormal β n m then
    R ∙ positiveLieMonomial d u β n h.1.1 h.1.2
  else
    ⊥

private theorem quantumWallLine_of_eligible {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {m : L →+ ℤ} (hm : IsEligibleNormal β n m) :
    quantumWallLine (R := R) d u β n m = R ∙ positiveLieMonomial d u β n hn hn0 := by
  classical
  simp [quantumWallLine, hn, hn0, hm]

private theorem quantumWallLine_lie_mem (hβ : β.IsAlt) {n n' : L} {m m' : L →+ ℤ}
    {x y : strictlyPositiveLieSubalgebra d u β}
    (hx : x ∈ quantumWallLine d u β n m) (hy : y ∈ quantumWallLine d u β n' m') :
    ⁅x, y⁆ ∈ quantumWallLine d u β (n + n')
      (TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m') := by
  classical
  by_cases hn : (n ∈ d.monoid ∧ n ≠ 0) ∧ IsEligibleNormal β n m
  swap
  · have hx0 : x = 0 := by simpa [quantumWallLine, hn] using hx
    simp [hx0]
  by_cases hn' : (n' ∈ d.monoid ∧ n' ≠ 0) ∧ IsEligibleNormal β n' m'
  swap
  · have hy0 : y = 0 := by simpa [quantumWallLine, hn'] using hy
    simp [hy0]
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
    by_cases h : (n ∈ d.monoid ∧ n ≠ 0) ∧ IsEligibleNormal β n m
    · rw [quantumWallLine_of_eligible d u β h.1.1 h.1.2 h.2, Submodule.span_singleton_le_iff_mem]
      exact positiveLieMonomial_mem_strictlyPositiveGrading h.1.1 h.1.2
    · simp [quantumWallLine, h]
  zero_normal n := by
    classical
    simp [quantumWallLine, IsEligibleNormal]
  nontangent n m hm := by
    classical
    have hnot : ¬ IsEligibleNormal β n m := fun hel ↦ hm (hel.apply_self_eq_zero hβ)
    simp [quantumWallLine, hnot]
  rescale n m c hc := by
    classical
    simp [quantumWallLine, isEligibleNormal_zsmul_iff hc]
  bracket_mem := quantumWallLine_lie_mem d u β hβ

/-- On an allowed nonzero degree and an eligible normal, the wall space is the `R`-span of
the corresponding positive Lie monomial. -/
theorem wallSpaces_wall_eq_span (hβ : β.IsAlt) {n : L} (hn : n ∈ d.monoid) (hn0 : n ≠ 0)
    {m : L →+ ℤ} (hm : IsEligibleNormal β n m) :
    (wallSpaces (R := R) d u β hβ).wall n m = R ∙ positiveLieMonomial d u β n hn hn0 :=
  quantumWallLine_of_eligible d u β hn hn0 hm

/-- Outside allowed nonzero degrees, every wall space vanishes. -/
theorem wallSpaces_wall_eq_bot_of_notMem_or_eq_zero (hβ : β.IsAlt) {n : L}
    (hn : n ∉ d.monoid ∨ n = 0) (m : L →+ ℤ) :
    (wallSpaces (R := R) d u β hβ).wall n m = ⊥ := by
  classical
  rcases hn with h | rfl
  · simp [wallSpaces, quantumWallLine, h]
  · simp [wallSpaces, quantumWallLine]

/-- A non-eligible normal carries no nonzero wall elements. -/
theorem wallSpaces_wall_eq_bot_of_not_isEligibleNormal (hβ : β.IsAlt) (n : L) {m : L →+ ℤ}
    (hm : ¬ IsEligibleNormal β n m) :
    (wallSpaces (R := R) d u β hβ).wall n m = ⊥ := by
  classical
  simp [wallSpaces, quantumWallLine, hm]

/-- When two degrees pair to zero under `β`, elements in their wall spaces commute. -/
theorem lie_eq_zero_of_form_eq_zero (hβ : β.IsAlt) {n n' : L} {m m' : L →+ ℤ}
    {x y : strictlyPositiveLieSubalgebra d u β}
    (hx : x ∈ (wallSpaces (R := R) d u β hβ).wall n m)
    (hy : y ∈ (wallSpaces (R := R) d u β hβ).wall n' m')
    (hnn' : β n n' = 0) :
    ⁅x, y⁆ = 0 := by
  classical
  by_cases hn : (n ∈ d.monoid ∧ n ≠ 0) ∧ IsEligibleNormal β n m
  swap
  · have hx0 : x = 0 := by simpa [wallSpaces, quantumWallLine, hn] using hx
    simp [hx0]
  by_cases hn' : (n' ∈ d.monoid ∧ n' ≠ 0) ∧ IsEligibleNormal β n' m'
  swap
  · have hy0 : y = 0 := by simpa [wallSpaces, quantumWallLine, hn'] using hy
    simp [hy0]
  rw [wallSpaces_wall_eq_span d u β hβ hn.1.1 hn.1.2 hn.2, Submodule.mem_span_singleton] at hx
  rw [wallSpaces_wall_eq_span d u β hβ hn'.1.1 hn'.1.2 hn'.2, Submodule.mem_span_singleton] at hy
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  rw [smul_lie, lie_smul, positiveLieMonomial_lie hβ hn.1.1 hn.1.2 hn'.1.1 hn'.1.2]
  simp [hnn']

section Naturality

variable [CommRing S] {u' : Sˣ}

/-- Coefficient ring maps send wall elements to wall elements of the same degree and normal. -/
theorem mapPositiveRingHom_mem_wallSpaces (hβ : β.IsAlt) (φ : R →+* S) (hφ : φ (u : R) = u')
    {n : L} {m : L →+ ℤ} {x : strictlyPositiveLieSubalgebra d u β}
    {y : strictlyPositiveLieSubalgebra d u' β}
    (hy : y.val = mapPositiveRingHom β φ hφ x.val)
    (hx : x ∈ (wallSpaces (R := R) d u β hβ).wall n m) :
    y ∈ (wallSpaces (R := S) d u' β hβ).wall n m := by
  classical
  by_cases h : (n ∈ d.monoid ∧ n ≠ 0) ∧ IsEligibleNormal β n m
  · rw [wallSpaces_wall_eq_span d u β hβ h.1.1 h.1.2 h.2, Submodule.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [wallSpaces_wall_eq_span d u' β hβ h.1.1 h.1.2 h.2, Submodule.mem_span_singleton]
    refine ⟨φ r, Subtype.ext ?_⟩
    rw [hy]
    simp only [val_positiveLieMonomial, Submodule.coe_smul_of_tower, mapPositiveRingHom_smul,
      mapPositiveRingHom_positiveMonomial]
  · have hx0 : x = 0 := by simpa [wallSpaces, quantumWallLine, h] using hx
    have hy0 : y = 0 := Subtype.ext (by rw [hy, hx0]; simp)
    simp [hy0]

/-- Over rational algebras, `mapStrictlyPositiveLieHom` preserves all quantum wall spaces. -/
theorem mapStrictlyPositiveLieHom_mem_wallSpaces [Algebra ℚ R] [Algebra ℚ S]
    (hβ : β.IsAlt) (φ : R →+* S) (hφ : φ (u : R) = u') {n : L} {m : L →+ ℤ}
    {x : strictlyPositiveLieSubalgebra d u β}
    (hx : x ∈ (wallSpaces (R := R) d u β hβ).wall n m) :
    mapStrictlyPositiveLieHom d β φ hφ x ∈ (wallSpaces (R := S) d u' β hβ).wall n m :=
  mapPositiveRingHom_mem_wallSpaces d u β hβ φ hφ (val_mapStrictlyPositiveLieHom d β φ hφ x) hx

end Naturality

end WallSpaces

end TauCeti.QuantumTorus
