/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Inertia
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-!
# Transport of decomposition, inertia, and Frobenius conditions for absolute values

Two transport mechanisms for `AbsoluteValue` decomposition groups (`MulAction.stabilizer G w`),
inertia groups (`AbsoluteValue.inertia G w`), and Frobenius congruences
`∀ y, w y ≤ 1 → w (σ • y - y ^ q) < 1`:

* **Pullback along a bijective ring homomorphism** `e : L' →+* L` (`g • e x = e (g' • x)`):
  `isNonarchimedean_comp_iff_of_surjective`, `mem_stabilizer_comp_iff`,
  `forall_apply_smul_sub_pow_lt_one_comp_iff`, `mem_inertia_comp_iff`,
  `stabilizerComapHom`, and `inertiaComapHom`.
* **Extension from a dense range** `e : Ω → K`: `forall_apply_map_eq_iff_of_denseRange`,
  `forall_apply_sub_pow_lt_one_iff_of_denseRange`, `forall_apply_sub_lt_one_iff_of_denseRange`,
  `mem_stabilizer_iff_of_denseRange`, and `mem_inertia_iff_of_denseRange`.

## References

* `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `grh/src/Lib/GaloisRep/Main/LocalConditions.lean`.
-/

public section

namespace AbsoluteValue

section SurjectiveSemiring
variable {L L' S : Type*} [Semiring L] [Semiring L'] [Semiring S]

/-- Pullback of an absolute value along a bijective ring hom is nonarchimedean iff `w` is. -/
theorem isNonarchimedean_comp_iff_of_surjective [LinearOrder S] (w : AbsoluteValue L S)
    {e : L' →+* L} (he_inj : Function.Injective e) (he_surj : Function.Surjective e) :
    IsNonarchimedean (w.comp he_inj) ↔ IsNonarchimedean w := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ isNonarchimedean_comp h he_inj⟩
  obtain ⟨x', rfl⟩ := he_surj x; obtain ⟨y', rfl⟩ := he_surj y
  simpa only [AbsoluteValue.comp_apply, map_add] using h x' y'

variable {G G' : Type*} [Group G] [Group G'] [MulSemiringAction G L] [MulSemiringAction G' L']
  [PartialOrder S]

/-- Along an equivariant bijective `e : L' →+* L`, `g` stabilizes `w` iff `g'` stabilizes it. -/
theorem mem_stabilizer_comp_iff {w : AbsoluteValue L S} {e : L' →+* L}
    (he_inj : Function.Injective e) (he_surj : Function.Surjective e) {g : G} {g' : G'}
    (h : ∀ x, g • e x = e (g' • x)) :
    g ∈ MulAction.stabilizer G w ↔ g' ∈ MulAction.stabilizer G' (w.comp he_inj) := by
  rw [mem_stabilizer_iff_forall_apply_smul_eq, mem_stabilizer_iff_forall_apply_smul_eq,
    he_surj.forall]
  simp only [AbsoluteValue.comp_apply, h]

/-- The homomorphism of decomposition groups induced by an equivariant bijective ring hom. -/
def stabilizerComapHom (w : AbsoluteValue L S) {φ : G' →* G} {e : L' →+* L}
    (he_inj : Function.Injective e) (he_surj : Function.Surjective e)
    (hφ : ∀ g x, φ g • e x = e (g • x)) :
    MulAction.stabilizer G' (w.comp he_inj) →* MulAction.stabilizer G w :=
  (φ.comp (MulAction.stabilizer G' (w.comp he_inj)).subtype).codRestrict _ fun g ↦
    (mem_stabilizer_comp_iff he_inj he_surj (hφ g.val)).2 g.property

/-- Underlying group element of `stabilizerComapHom`. -/
@[simp] theorem stabilizerComapHom_apply (w : AbsoluteValue L S) {φ : G' →* G} {e : L' →+* L}
    (he_inj : Function.Injective e) (he_surj : Function.Surjective e)
    (hφ : ∀ g x, φ g • e x = e (g • x)) (g : MulAction.stabilizer G' (w.comp he_inj)) :
    (stabilizerComapHom w he_inj he_surj hφ g : G) = φ g := (rfl)
end SurjectiveSemiring

section SurjectiveRing
variable {G G' L L' S : Type*} [Ring L] [Ring L']

/-- Along an equivariant bijective `e : L' →+* L`, `g` satisfies the `q`-Frobenius congruence. -/
theorem forall_apply_smul_sub_pow_lt_one_comp_iff [SMul G L] [SMul G' L'] [Semiring S]
    [PartialOrder S] {w : AbsoluteValue L S} {e : L' →+* L} (he_inj : Function.Injective e)
    (he_surj : Function.Surjective e) {g : G} {g' : G'} (h : ∀ x, g • e x = e (g' • x)) (q : ℕ) :
    (∀ y, w y ≤ 1 → w (g • y - y ^ q) < 1) ↔
      ∀ x, (w.comp he_inj) x ≤ 1 → (w.comp he_inj) (g' • x - x ^ q) < 1 := by
  rw [he_surj.forall]
  simp only [AbsoluteValue.comp_apply, h, map_sub, map_pow]

variable [Group G] [Group G'] [MulSemiringAction G L] [MulSemiringAction G' L']
  [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]

/-- Along equivariant bijective `e : L' →+* L`, `g ∈ w.inertia G` iff `g' ∈ pullback inertia`. -/
theorem mem_inertia_comp_iff {w : AbsoluteValue L S} {e : L' →+* L}
    (he_inj : Function.Injective e) (he_surj : Function.Surjective e) {g : G} {g' : G'}
    (h : ∀ x, g • e x = e (g' • x)) :
    g ∈ w.inertia G ↔ g' ∈ (w.comp he_inj).inertia G' := by
  rw [mem_inertia_iff, mem_inertia_iff, ← MulAction.mem_stabilizer_iff,
    ← MulAction.mem_stabilizer_iff, mem_stabilizer_comp_iff he_inj he_surj h,
    isNonarchimedean_comp_iff_of_surjective w he_inj he_surj]
  refine and_congr_right' (imp_congr_right fun _ ↦ ?_)
  simpa only [pow_one] using forall_apply_smul_sub_pow_lt_one_comp_iff he_inj he_surj h 1

/-- The homomorphism of inertia groups induced by an equivariant bijective ring hom. -/
def inertiaComapHom (w : AbsoluteValue L S) {φ : G' →* G} {e : L' →+* L}
    (he_inj : Function.Injective e) (he_surj : Function.Surjective e)
    (hφ : ∀ g x, φ g • e x = e (g • x)) :
    (w.comp he_inj).inertia G' →* w.inertia G :=
  (φ.comp ((w.comp he_inj).inertia G').subtype).codRestrict _ fun g ↦
    (mem_inertia_comp_iff he_inj he_surj (hφ g.val)).2 g.property

/-- Underlying group element of `inertiaComapHom`. -/
@[simp] theorem inertiaComapHom_apply (w : AbsoluteValue L S) {φ : G' →* G} {e : L' →+* L}
    (he_inj : Function.Injective e) (he_surj : Function.Surjective e)
    (hφ : ∀ g x, φ g • e x = e (g • x)) (g : (w.comp he_inj).inertia G') :
    (inertiaComapHom w he_inj he_surj hφ g : G) = φ g := (rfl)
end SurjectiveRing

section DenseRange
/-- A continuous `g : K → K` intertwining `σ : Ω → Ω` along a dense `e : Ω → K` preserves a
continuous `AbsoluteValue` on `K` iff it preserves it on `Set.range e`. -/
theorem forall_apply_map_eq_iff_of_denseRange {Ω K S : Type*} [Semiring K] [TopologicalSpace K]
    [Semiring S] [PartialOrder S] [TopologicalSpace S] [T2Space S] {w : AbsoluteValue K S}
    (hw : Continuous w) {e : Ω → K} (he : DenseRange e) {g : K → K} (hg : Continuous g)
    {σ : Ω → Ω} (hge : ∀ x, g (e x) = e (σ x)) :
    (∀ y, w (g y) = w y) ↔ ∀ x, w (e (σ x)) = w (e x) :=
  ⟨fun h x ↦ hge x ▸ h (e x),
    fun h y ↦ he.induction_on y (isClosed_eq (hw.comp hg) hw) fun x ↦ hge x ▸ h x⟩

/-- When `{y | w y ≤ 1}` is open and `{y | w y < 1}` is closed, the `q`-Frobenius congruence for a
continuous `g : K → K` intertwining `σ : Ω → Ω` extends from a dense `e : Ω → K` to all of `K`. -/
theorem forall_apply_sub_pow_lt_one_iff_of_denseRange {Ω K S : Type*} [Ring K]
    [TopologicalSpace K] [ContinuousSub K] [ContinuousMul K] [Semiring S] [PartialOrder S]
    {w : AbsoluteValue K S} (hopen : IsOpen {y : K | w y ≤ 1})
    (hclosed : IsClosed {y : K | w y < 1}) {e : Ω → K} (he : DenseRange e) {g : K → K}
    (hg : Continuous g) {σ : Ω → Ω} (hge : ∀ x, g (e x) = e (σ x)) (q : ℕ) :
    (∀ y, w y ≤ 1 → w (g y - y ^ q) < 1) ↔ ∀ x, w (e x) ≤ 1 → w (e (σ x) - e x ^ q) < 1 :=
  ⟨fun h x hx ↦ hge x ▸ h (e x) hx, fun h y ↦ he.induction_on y
    (isClosed_imp hopen (hclosed.preimage (hg.sub (continuous_pow q)))) fun x hx ↦ hge x ▸ h x hx⟩

/-- When `{y | w y ≤ 1}` is open and `{y | w y < 1}` is closed, the inertia congruence (`q = 1`)
for a continuous `g : K → K` intertwining `σ : Ω → Ω` extends from a dense `e : Ω → K` to `K`. -/
theorem forall_apply_sub_lt_one_iff_of_denseRange {Ω K S : Type*} [Ring K]
    [TopologicalSpace K] [ContinuousSub K] [Semiring S] [PartialOrder S]
    {w : AbsoluteValue K S} (hopen : IsOpen {y : K | w y ≤ 1})
    (hclosed : IsClosed {y : K | w y < 1}) {e : Ω → K} (he : DenseRange e) {g : K → K}
    (hg : Continuous g) {σ : Ω → Ω} (hge : ∀ x, g (e x) = e (σ x)) :
    (∀ y, w y ≤ 1 → w (g y - y) < 1) ↔ ∀ x, w (e x) ≤ 1 → w (e (σ x) - e x) < 1 :=
  ⟨fun h x hx ↦ hge x ▸ h (e x) hx, fun h y ↦ he.induction_on y
    (isClosed_imp hopen (hclosed.preimage (hg.sub continuous_id))) fun x hx ↦ hge x ▸ h x hx⟩

/-- Along an injective dense `e : Ω →+* K`, if `w` and `(g • ·)` are continuous and
`g • e x = e (σ • x)`, then `g ∈ MulAction.stabilizer G w` iff `σ` stabilizes `w.comp he_inj`. -/
theorem mem_stabilizer_iff_of_denseRange {G G' Ω K S : Type*} [Group G] [Group G']
    [Semiring Ω] [Semiring K] [MulSemiringAction G K] [MulSemiringAction G' Ω]
    [TopologicalSpace K] [Semiring S] [PartialOrder S] [TopologicalSpace S] [T2Space S]
    {w : AbsoluteValue K S} (hw : Continuous w) {e : Ω →+* K} (he_inj : Function.Injective e)
    (he : DenseRange e) {g : G} (hg : Continuous (g • · : K → K)) {σ : G'}
    (hge : ∀ x, g • e x = e (σ • x)) :
    g ∈ MulAction.stabilizer G w ↔ σ ∈ MulAction.stabilizer G' (w.comp he_inj) := by
  rw [mem_stabilizer_iff_forall_apply_smul_eq, mem_stabilizer_iff_forall_apply_smul_eq]
  simpa only [AbsoluteValue.comp_apply] using forall_apply_map_eq_iff_of_denseRange hw he hg hge

/-- Along an injective dense `e : Ω →+* K`, if `w` is continuous and nonarchimedean with open
`{y | w y ≤ 1}` and closed `{y | w y < 1}`, `(g • ·)` is continuous, and `g • e x = e (σ • x)`,
then `g ∈ w.inertia G` iff `σ ∈ (w.comp he_inj).inertia G'`. -/
theorem mem_inertia_iff_of_denseRange {G G' Ω K S : Type*} [Group G] [Group G']
    [Ring Ω] [Ring K] [MulSemiringAction G K] [MulSemiringAction G' Ω]
    [TopologicalSpace K] [ContinuousSub K] [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] [TopologicalSpace S] [T2Space S] {w : AbsoluteValue K S}
    (hw : Continuous w) (hna : IsNonarchimedean w) (hopen : IsOpen {y : K | w y ≤ 1})
    (hclosed : IsClosed {y : K | w y < 1}) {e : Ω →+* K} (he_inj : Function.Injective e)
    (he : DenseRange e) {g : G} (hg : Continuous (g • · : K → K)) {σ : G'}
    (hge : ∀ x, g • e x = e (σ • x)) :
    g ∈ w.inertia G ↔ σ ∈ (w.comp he_inj).inertia G' := by
  rw [mem_inertia_iff_of_isNonarchimedean hna,
    mem_inertia_iff_of_isNonarchimedean (isNonarchimedean_comp hna he_inj),
    mem_stabilizer_iff_of_denseRange hw he_inj he hg hge]
  refine and_congr_right' ?_
  simpa only [AbsoluteValue.comp_apply, map_sub] using
    forall_apply_sub_lt_one_iff_of_denseRange hopen hclosed he hg hge
end DenseRange

end AbsoluteValue
