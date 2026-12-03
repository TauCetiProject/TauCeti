/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Saturation of a submodule by a submonoid

For a commutative semiring `R`, an `R`-module `X`, a submodule `P : Submodule R X`, and a
submonoid `M : Submonoid R`, the saturation `P.saturation M` consists of all `x : X` such that
`r • x ∈ P` for some `r ∈ M`.

## Main definitions

* `Submodule.saturation`: the submodule `{x : X | ∃ r ∈ M, r • x ∈ P}`.

## Main results

* `Submodule.mem_saturation_iff`: `x ∈ P.saturation M ↔ ∃ r ∈ M, r • x ∈ P`.
* `Submodule.le_saturation`: `P ≤ P.saturation M`.
* `Submodule.saturation_le`, `Submodule.saturation_eq_self_iff`: universal property characterizing
  `P.saturation M` as the least `M`-saturated submodule containing `P`.
* `Submodule.saturation_mono`, `Submodule.saturation_mono_right`: monotonicity in `P` and in `M`.
* `Submodule.saturation_saturation`: idempotence `(P.saturation M).saturation M = P.saturation M`.
* `Submodule.saturation_bot_submonoid`, `Submodule.top_saturation`, `Submodule.bot_saturation`,
  `Submodule.comap_saturation`: interaction with `⊥`, `⊤`, `torsion'`, and `Submodule.comap`.
* `Submodule.mem_saturation_of_smul_mem`: if `r ∣ s` with `s ∈ M` and `r • x ∈ P.saturation M`,
  then `x ∈ P.saturation M`.
* `Submodule.saturation_le_of_smul_le` and `Submodule.saturation_eq_of_smul_le`: if an element of
  `M` multiplies `P` into `Q`, then `P.saturation M ≤ Q.saturation M` (and symmetrically for
  equality).
* `Submodule.map_mem_saturation_of_dvd`: a `σ`-semilinear map carrying `P` into `P₂` carries
  `P.saturation M` into `P₂.saturation M₂` whenever every `σ r` (`r ∈ M`) divides some element of
  `M₂`.
* `Submodule.mem_of_mem_saturation_of_functional_dvd`: membership in `P` for an element of
  `P.saturation M` whose scaled functional values lie in the image of `algebraMap B Y`, provided
  `M` acts regularly on `X` and the functional family detects `M`-divisibility in `P`.
* `Submodule.saturation_induction`: induction principle for saturation by a submonoid `closure s`.
* `Submodule.saturation_eq_comap_torsion'`: over a commutative ring and additive commutative group,
  `P.saturation M = (torsion' R (X ⧸ P) M).comap P.mkQ`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Kisin/Modules.lean` (`saturateBy`, `mem_saturateBy_of_mem`,
`mem_saturateBy_of_smul`, `saturateBy_induction`) and `src/Lib/PadicHodge/Kisin/FrameTheorem.lean`
(`saturateBy_tau_span_kisinModule`, `mem_kisinAinf_of_crysForms`, `smul_mem_kisinAinf`).
-/

public section

namespace Submodule

section CommSemiring

variable {R X : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]

/-- The saturation of a submodule `P` of `X` by a submonoid `M : Submonoid R`: the submodule of
elements `x : X` such that `r • x ∈ P` for some `r ∈ M`. -/
def saturation (P : Submodule R X) (M : Submonoid R) : Submodule R X where
  carrier := {x : X | ∃ r ∈ M, r • x ∈ P}
  zero_mem' := ⟨1, M.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨r, hr, hrx⟩ ⟨s, hs, hsy⟩
    refine ⟨r * s, M.mul_mem hr hs, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm r s x]
    exact P.add_mem (P.smul_mem s hrx) (P.smul_mem r hsy)
  smul_mem' := by
    rintro c x ⟨r, hr, hrx⟩
    exact ⟨r, hr, by rw [smul_comm]; exact P.smul_mem c hrx⟩

@[simp]
theorem mem_saturation_iff {P : Submodule R X} {M : Submonoid R} {x : X} :
    x ∈ P.saturation M ↔ ∃ r ∈ M, r • x ∈ P := by
  rfl

theorem le_saturation (P : Submodule R X) (M : Submonoid R) : P ≤ P.saturation M :=
  fun _ hx ↦ ⟨1, M.one_mem, by simpa using hx⟩

theorem mem_saturation_of_mem {P : Submodule R X} {M : Submonoid R} {x : X} (hx : x ∈ P) :
    x ∈ P.saturation M :=
  le_saturation P M hx

/-- Universal property of `P.saturation M`: if `Q` contains `P` and is closed under cancelling
scalar multiplication by elements of `M`, then `P.saturation M ≤ Q`. -/
theorem saturation_le {P Q : Submodule R X} {M : Submonoid R} (hPQ : P ≤ Q)
    (hQ : ∀ r ∈ M, ∀ x : X, r • x ∈ Q → x ∈ Q) : P.saturation M ≤ Q := by
  rintro x ⟨r, hr, hrx⟩
  exact hQ r hr x (hPQ hrx)

/-- A submodule `P` equals its `M`-saturation if and only if it is closed under cancelling scalar
multiplication by elements of `M`. -/
theorem saturation_eq_self_iff {P : Submodule R X} {M : Submonoid R} :
    P.saturation M = P ↔ ∀ r ∈ M, ∀ x : X, r • x ∈ P → x ∈ P :=
  ⟨fun h r hr _ hrx ↦ h ▸ ⟨r, hr, hrx⟩,
    fun h ↦ le_antisymm (saturation_le le_rfl h) (le_saturation P M)⟩

theorem saturation_mono {P Q : Submodule R X} (M : Submonoid R) (h : P ≤ Q) :
    P.saturation M ≤ Q.saturation M :=
  fun _ ⟨r, hr, hrx⟩ ↦ ⟨r, hr, h hrx⟩

theorem saturation_mono_right (P : Submodule R X) {M N : Submonoid R} (h : M ≤ N) :
    P.saturation M ≤ P.saturation N :=
  fun _ ⟨r, hr, hrx⟩ ↦ ⟨r, h hr, hrx⟩

@[simp]
theorem saturation_saturation (P : Submodule R X) (M : Submonoid R) :
    (P.saturation M).saturation M = P.saturation M := by
  refine le_antisymm ?_ (le_saturation _ M)
  rintro x ⟨r, hr, s, hs, hsrx⟩
  exact ⟨s * r, M.mul_mem hs hr, by rwa [mul_smul]⟩

@[simp]
theorem saturation_bot_submonoid (P : Submodule R X) : P.saturation ⊥ = P := by
  ext x
  simp

@[simp]
theorem top_saturation (M : Submonoid R) : (⊤ : Submodule R X).saturation M = ⊤ :=
  eq_top_iff.mpr (le_saturation ⊤ M)

@[simp]
theorem bot_saturation (M : Submonoid R) : (⊥ : Submodule R X).saturation M = torsion' R X M := by
  ext x
  simp

theorem comap_saturation {Y : Type*} [AddCommMonoid Y] [Module R Y] (f : Y →ₗ[R] X)
    (P : Submodule R X) (M : Submonoid R) :
    (P.saturation M).comap f = (P.comap f).saturation M := by
  ext y
  simp [map_smul]

/-- If `r` divides an element `s ∈ M` and `r • x ∈ P.saturation M`, then `x ∈ P.saturation M`. -/
theorem mem_saturation_of_smul_mem {P : Submodule R X} {M : Submonoid R} {r s : R} {x : X}
    (hrs : r ∣ s) (hs : s ∈ M) (hx : r • x ∈ P.saturation M) :
    x ∈ P.saturation M := by
  obtain ⟨c, rfl⟩ := hrs
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a * (r * c), M.mul_mem ha hs,
    by simpa [mul_smul, smul_comm c] using P.smul_mem c hax⟩

/-- If `r ∈ M` multiplies every vector of `P` into `Q`, then `P.saturation M ≤ Q.saturation M`. -/
theorem saturation_le_of_smul_le {P Q : Submodule R X} {M : Submonoid R} {r : R} (hr : r ∈ M)
    (h : ∀ x ∈ P, r • x ∈ Q) : P.saturation M ≤ Q.saturation M := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := mem_saturation_iff.mp hx
  exact mem_saturation_iff.mpr ⟨r * a, M.mul_mem hr ha, by rw [mul_smul]; exact h _ hax⟩

/-- If `r, s ∈ M` multiply `P` into `Q` and `Q` into `P` respectively, then `P` and `Q` have the
same `M`-saturation. -/
theorem saturation_eq_of_smul_le {P Q : Submodule R X} {M : Submonoid R} {r s : R}
    (hr : r ∈ M) (hs : s ∈ M) (hPQ : ∀ x ∈ P, r • x ∈ Q) (hQP : ∀ x ∈ Q, s • x ∈ P) :
    P.saturation M = Q.saturation M :=
  le_antisymm (saturation_le_of_smul_le hr hPQ) (saturation_le_of_smul_le hs hQP)

/-- If a `σ`-semilinear map `f : X →ₛₗ[σ] X₂` maps `P` into `P₂` and every `σ r` with `r ∈ M`
divides some element of `M₂`, then `f` maps `P.saturation M` into `P₂.saturation M₂`. -/
theorem map_mem_saturation_of_dvd {R₂ X₂ : Type*} [CommSemiring R₂] [AddCommMonoid X₂]
    [Module R₂ X₂] {P : Submodule R X} {P₂ : Submodule R₂ X₂} {M : Submonoid R}
    {M₂ : Submonoid R₂} {σ : R →+* R₂} (f : X →ₛₗ[σ] X₂) (hf : ∀ x ∈ P, f x ∈ P₂)
    (hM : ∀ r ∈ M, ∃ s ∈ M₂, σ r ∣ s) {x : X} (hx : x ∈ P.saturation M) :
    f x ∈ P₂.saturation M₂ := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  obtain ⟨s, hs, hdvd⟩ := hM r hr
  refine mem_saturation_of_smul_mem hdvd hs (mem_saturation_of_mem ?_)
  rw [← map_smulₛₗ]
  exact hf _ hrx

/-- If `x ∈ P.saturation M`, every element of `M` acts regularly on `X`, a family `F` of `R`-linear
functionals detects `M`-divisibility in `P` after scaling by `c`, and `c • μ x` lies in the image
of `algebraMap B Y` for all `μ ∈ F`, then `x ∈ P`. -/
theorem mem_of_mem_saturation_of_functional_dvd {B Y : Type*} [CommSemiring B]
    [CommSemiring Y] [Algebra R Y] [Algebra B Y] {P : Submodule R X} {M : Submonoid R}
    {F : Set (X →ₗ[R] Y)} {c : R} {x : X} (hx : x ∈ P.saturation M)
    (hreg : ∀ r ∈ M, IsSMulRegular X r)
    (hdiv : ∀ r ∈ M, ∀ y ∈ P,
      (∀ μ ∈ F, c • μ y ∈ Submodule.span B {algebraMap R Y r}) → ∃ w ∈ P, r • w = y)
    (hval : ∀ μ ∈ F, ∃ s : B, c • μ x = algebraMap B Y s) :
    x ∈ P := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  obtain ⟨w, hw, hw_eq⟩ := hdiv r hr (r • x) hrx fun μ hμ ↦ by
    obtain ⟨s, hs⟩ := hval μ hμ
    refine Submodule.mem_span_singleton.mpr ⟨s, ?_⟩
    rw [map_smul, smul_comm c r, hs]
    simp [Algebra.smul_def, mul_comm]
  exact hreg r hr hw_eq ▸ hw

/-- Induction principle on the saturation of `P` by the submonoid generated by a set `s : Set R`:
a property holding on `P` and closed under cancelling scalar multiplication by any `r ∈ s` holds on
the entire saturation. -/
@[elab_as_elim]
theorem saturation_induction {P : Submodule R X} {s : Set R} {motive : X → Prop}
    (h₀ : ∀ x ∈ P, motive x) (h₁ : ∀ r ∈ s, ∀ x, motive (r • x) → motive x)
    {x : X} (hx : x ∈ P.saturation (Submonoid.closure s)) : motive x := by
  obtain ⟨r, hr, hrx⟩ := hx
  induction hr using Submonoid.closure_induction_right generalizing x with
  | one => exact h₀ x (by simpa using hrx)
  | mul_right _ _ t ht ih => exact h₁ t ht x (ih (by simpa [mul_smul] using hrx))

end CommSemiring

section CommRing

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]

/-- Over a commutative ring, `P.saturation M` is the preimage of the `M`-torsion submodule of
`X ⧸ P` under the quotient map. -/
theorem saturation_eq_comap_torsion' (P : Submodule R X) (M : Submonoid R) :
    P.saturation M = (torsion' R (X ⧸ P) M).comap P.mkQ := by
  ext x
  simp [Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_smul]

end CommRing

end Submodule

end
