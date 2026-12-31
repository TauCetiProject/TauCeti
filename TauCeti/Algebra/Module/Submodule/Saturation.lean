/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
import TauCeti.Algebra.Module.Submodule.LocalGlobal
public import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Saturation of a submodule by a submonoid

For a commutative semiring `R`, an `R`-module `X`, a submodule `P : Submodule R X`, and a
submonoid `M : Submonoid R`, the saturation `saturation M P` consists of all `x : X` such that
`r • x ∈ P` for some `r ∈ M`.

## Main definitions

* `Submodule.saturation`: the closure operator on `Submodule R X` sending `P` to
  `{x : X | ∃ r ∈ M, r • x ∈ P}`. Extensivity, monotonicity, idempotence, minimality and
  `saturation M ⊤ = ⊤` are the generic `ClosureOperator` API (`le_closure`, `monotone`,
  `idempotent`, `closure_min`, `closure_top`).

## Main results

* `Submodule.mem_saturation_iff`: `x ∈ saturation M P ↔ ∃ r ∈ M, r • x ∈ P`.
* `Submodule.iInf_saturation_primeCompl`: recovery from saturations at maximal ideals.
* `Submodule.isClosed_saturation_iff`: the closed submodules of `saturation M` are those closed
  under cancelling scalar multiplication by elements of `M`.
* `Submodule.saturation_mono_left`: monotonicity in `M`.
* `Submodule.saturation_bot_submonoid`, `Submodule.bot_saturation`,
  `Submodule.comap_saturation`: interaction with `⊥`, `torsion'`, and `Submodule.comap`.
* `Submodule.mem_saturation_of_smul_mem`: if `r ∣ s` with `s ∈ M` and `r • x ∈ saturation M P`,
  then `x ∈ saturation M P`.
* `Submodule.saturation_le_of_smul_le` and `Submodule.saturation_eq_of_smul_le`: if an element of
  `M` multiplies `P` into `Q`, then `saturation M P ≤ saturation M Q` (and symmetrically for
  equality).
* `Submodule.FG.exists_smul_mem_of_le_saturation`: if `P` is finitely generated and contained in
  `saturation M Q`, then a single element of `M` multiplies `P` into `Q`.
* `Submodule.map_mem_saturation_of_dvd`: a `σ`-semilinear map carrying `P` into `P₂` carries
  `saturation M P` into `saturation M₂ P₂` whenever every `σ r` (`r ∈ M`) divides some element of
  `M₂`.
* `Submodule.smul_mem_saturation_restrictScalars`: the `R`-saturation of an `A`-submodule is stable
  under the action of `A`.
* `Submodule.mem_of_mem_saturation_of_functional_dvd`: membership in `P` for an element of
  `saturation M P` whose scaled functional values lie in the image of `algebraMap B Y`, provided
  `M` acts regularly on `X` and the functional family detects `M`-divisibility in `P`.
* `Submodule.saturation_induction`: induction principle for saturation by a submonoid `closure s`.
* `Submodule.saturation_eq_comap_torsion'`: over a commutative ring and additive commutative group,
  `saturation M P = (torsion' R (X ⧸ P) M).comap P.mkQ`.
* `Submodule.isClosed_saturation_nonZeroDivisors_iff`: `P` is saturated for the nonzerodivisors of
  `R` if and only if `X ⧸ P` is torsion-free.

## Provenance

The simultaneous denominator argument for intersections generalizes the gluing step in
GromovWitten/Algebra/TameGluing.lean (GromovWitten contributors, Apache 2.0, revision
`f27f369076556f42df6f09bb02cdd802fc0bfa2f`).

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

/-- The saturation of submodules of `X` by a submonoid `M : Submonoid R`, as a closure operator:
it sends `P` to the submodule of elements `x : X` such that `r • x ∈ P` for some `r ∈ M`. Its
closed elements are the submodules closed under cancelling scalar multiplication by elements of
`M` (`Submodule.isClosed_saturation_iff`). -/
def saturation (M : Submonoid R) : ClosureOperator (Submodule R X) :=
  .ofPred
    (fun P ↦
      { carrier := {x : X | ∃ r ∈ M, r • x ∈ P}
        zero_mem' := ⟨1, M.one_mem, by simp⟩
        add_mem' := by
          rintro x y ⟨r, hr, hrx⟩ ⟨s, hs, hsy⟩
          refine ⟨r * s, M.mul_mem hr hs, ?_⟩
          rw [smul_add, mul_smul, mul_smul, smul_comm r s x]
          exact P.add_mem (P.smul_mem s hrx) (P.smul_mem r hsy)
        smul_mem' := by
          rintro c x ⟨r, hr, hrx⟩
          exact ⟨r, hr, by rw [smul_comm]; exact P.smul_mem c hrx⟩ })
    (fun Q ↦ ∀ r ∈ M, ∀ x : X, r • x ∈ Q → x ∈ Q)
    (fun _ _ hx ↦ ⟨1, M.one_mem, by simpa using hx⟩)
    (fun _ r hr x ⟨s, hs, hsrx⟩ ↦ ⟨s * r, M.mul_mem hs hr, by rwa [mul_smul]⟩)
    (fun _ _ hPQ hQ _ ⟨r, hr, hrx⟩ ↦ hQ r hr _ (hPQ hrx))

@[simp]
theorem mem_saturation_iff {P : Submodule R X} {M : Submonoid R} {x : X} :
    x ∈ saturation M P ↔ ∃ r ∈ M, r • x ∈ P :=
  Iff.rfl

theorem mem_saturation_of_mem {P : Submodule R X} {M : Submonoid R} {x : X} (hx : x ∈ P) :
    x ∈ saturation M P :=
  (saturation M).le_closure P hx

/-- A submodule is closed for `saturation M` if and only if it is closed under cancelling scalar
multiplication by elements of `M`. -/
@[simp]
theorem isClosed_saturation_iff {Q : Submodule R X} {M : Submonoid R} :
    (saturation M).IsClosed Q ↔ ∀ r ∈ M, ∀ x : X, r • x ∈ Q → x ∈ Q :=
  Iff.rfl

theorem saturation_mono_left (P : Submodule R X) {M N : Submonoid R} (h : M ≤ N) :
    saturation M P ≤ saturation N P :=
  fun _ ⟨r, hr, hrx⟩ ↦ ⟨r, h hr, hrx⟩

@[simp]
theorem saturation_bot_submonoid (P : Submodule R X) : saturation ⊥ P = P := by
  ext x
  simp

@[simp]
theorem bot_saturation (M : Submonoid R) : saturation M (⊥ : Submodule R X) = torsion' R X M := by
  ext x
  simp

/-- A vector belonging to all but finitely many submodules is in the saturation of their
intersection exactly when it belongs to each saturation. Only the exceptional indices
contribute factors to a common denominator. -/
theorem mem_saturation_iInf_iff_of_finite {ι : Type*} {P : ι → Submodule R X}
    {M : Submonoid R} {x : X} (hf : {i | x ∉ P i}.Finite) :
    x ∈ saturation M (⨅ i, P i) ↔ ∀ i, x ∈ saturation M (P i) := by
  classical
  refine ⟨fun hx i ↦ (saturation M).monotone (iInf_le P i) hx, fun hx ↦ ?_⟩
  choose a ha hax using fun i ↦ mem_saturation_iff.mp (hx i)
  refine mem_saturation_iff.mpr ⟨∏ i ∈ hf.toFinset, a i,
    M.prod_mem (fun i _ ↦ ha i), (mem_iInf _).mpr fun i ↦ ?_⟩
  by_cases hi : x ∈ P i
  · exact (P i).smul_mem _ hi
  · obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a (hf.mem_toFinset.mpr hi)
    rw [hb, mul_comm, mul_smul]
    exact (P i).smul_mem b (hax i)

/-- Saturation commutes with finite intersections. -/
theorem saturation_iInf {ι : Type*} [Finite ι] (M : Submonoid R) (P : ι → Submodule R X) :
    saturation M (⨅ i, P i) = ⨅ i, saturation M (P i) := by
  ext x
  rw [mem_saturation_iInf_iff_of_finite (Set.toFinite _), mem_iInf]

/-- Saturation commutes with binary intersections. -/
theorem saturation_inf (M : Submonoid R) (P Q : Submodule R X) :
    saturation M (P ⊓ Q) = saturation M P ⊓ saturation M Q := by
  rw [inf_eq_iInf, saturation_iInf, iInf_bool_eq]
  rfl

theorem comap_saturation {Y : Type*} [AddCommMonoid Y] [Module R Y] (f : Y →ₗ[R] X)
    (P : Submodule R X) (M : Submonoid R) :
    (saturation M P).comap f = saturation M (P.comap f) := by
  ext y
  simp [map_smul]

/-- If `r` divides an element `s ∈ M` and `r • x ∈ saturation M P`, then `x ∈ saturation M P`. -/
theorem mem_saturation_of_smul_mem {P : Submodule R X} {M : Submonoid R} {r s : R} {x : X}
    (hrs : r ∣ s) (hs : s ∈ M) (hx : r • x ∈ saturation M P) :
    x ∈ saturation M P := by
  obtain ⟨c, rfl⟩ := hrs
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a * (r * c), M.mul_mem ha hs,
    by simpa [mul_smul, smul_comm c] using P.smul_mem c hax⟩

/-- If `r ∈ M` multiplies every vector of `P` into `Q`, then `saturation M P ≤ saturation M Q`. -/
theorem saturation_le_of_smul_le {P Q : Submodule R X} {M : Submonoid R} {r : R} (hr : r ∈ M)
    (h : ∀ x ∈ P, r • x ∈ Q) : saturation M P ≤ saturation M Q := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := mem_saturation_iff.mp hx
  exact mem_saturation_iff.mpr ⟨r * a, M.mul_mem hr ha, by rw [mul_smul]; exact h _ hax⟩

/-- If `r, s ∈ M` multiply `P` into `Q` and `Q` into `P` respectively, then `P` and `Q` have the
same `M`-saturation. -/
theorem saturation_eq_of_smul_le {P Q : Submodule R X} {M : Submonoid R} {r s : R}
    (hr : r ∈ M) (hs : s ∈ M) (hPQ : ∀ x ∈ P, r • x ∈ Q) (hQP : ∀ x ∈ Q, s • x ∈ P) :
    saturation M P = saturation M Q :=
  le_antisymm (saturation_le_of_smul_le hr hPQ) (saturation_le_of_smul_le hs hQP)

/-- If a finitely generated submodule `P` lies in the `M`-saturation of `Q`, then a single element
of `M` multiplies `P` into `Q`. -/
theorem FG.exists_smul_mem_of_le_saturation {P Q : Submodule R X} {M : Submonoid R} (hP : P.FG)
    (h : P ≤ saturation M Q) : ∃ r ∈ M, ∀ x ∈ P, r • x ∈ Q := by
  induction P, hP using fg_induction with
  | singleton x =>
    obtain ⟨r, hr, hx⟩ := mem_saturation_iff.mp (h (mem_span_singleton_self x))
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hy
    exact smul_comm r a x ▸ Q.smul_mem a hx
  | sup P₁ P₂ _ _ h₁ h₂ =>
    obtain ⟨r, hr, hrQ⟩ := h₁ (le_sup_left.trans h)
    obtain ⟨s, hs, hsQ⟩ := h₂ (le_sup_right.trans h)
    refine ⟨s * r, M.mul_mem hs hr, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    rw [smul_add, mul_smul, mul_smul, smul_comm s r z]
    exact Q.add_mem (Q.smul_mem s (hrQ y hy)) (Q.smul_mem r (hsQ z hz))

/-- If a `σ`-semilinear map `f : X →ₛₗ[σ] X₂` maps `P` into `P₂` and every `σ r` with `r ∈ M`
divides some element of `M₂`, then `f` maps `saturation M P` into `saturation M₂ P₂`. -/
theorem map_mem_saturation_of_dvd {R₂ X₂ : Type*} [CommSemiring R₂] [AddCommMonoid X₂]
    [Module R₂ X₂] {P : Submodule R X} {P₂ : Submodule R₂ X₂} {M : Submonoid R}
    {M₂ : Submonoid R₂} {σ : R →+* R₂} (f : X →ₛₗ[σ] X₂) (hf : ∀ x ∈ P, f x ∈ P₂)
    (hM : ∀ r ∈ M, ∃ s ∈ M₂, σ r ∣ s) {x : X} (hx : x ∈ saturation M P) :
    f x ∈ saturation M₂ P₂ := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  obtain ⟨s, hs, hdvd⟩ := hM r hr
  refine mem_saturation_of_smul_mem hdvd hs (mem_saturation_of_mem ?_)
  rw [← map_smulₛₗ]
  exact hf _ hrx

/-- If `N` is a submodule over an `R`-algebra `A`, or more generally over a semiring `A` whose
action on `X` is compatible with that of `R`, then the saturation of `N` by a submonoid of `R` is
stable under the action of `A`. -/
theorem smul_mem_saturation_restrictScalars {A : Type*} [Semiring A] [Module A X] [SMul R A]
    [IsScalarTower R A X] [SMulCommClass R A X] {N : Submodule A X} {M : Submonoid R} (a : A)
    {x : X} (hx : x ∈ saturation M (N.restrictScalars R)) :
    a • x ∈ saturation M (N.restrictScalars R) := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  exact mem_saturation_iff.mpr ⟨r, hr, by rw [smul_comm]; exact N.smul_mem a hrx⟩

/-- If `x ∈ saturation M P`, every element of `M` acts regularly on `X`, a family `F` of `R`-linear
functionals detects `M`-divisibility in `P` after scaling by `c`, and `c • μ x` lies in the image
of `algebraMap B Y` for all `μ ∈ F`, then `x ∈ P`. -/
theorem mem_of_mem_saturation_of_functional_dvd {B Y : Type*} [CommSemiring B]
    [CommSemiring Y] [Algebra R Y] [Algebra B Y] {P : Submodule R X} {M : Submonoid R}
    {F : Set (X →ₗ[R] Y)} {c : R} {x : X} (hx : x ∈ saturation M P)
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
    {x : X} (hx : x ∈ saturation (Submonoid.closure s) P) : motive x := by
  obtain ⟨r, hr, hrx⟩ := hx
  induction hr using Submonoid.closure_induction_right generalizing x with
  | one => exact h₀ x (by simpa using hrx)
  | mul_right _ _ t ht ih => exact h₁ t ht x (ih (by simpa [mul_smul] using hrx))

/-- A submodule can be recovered by intersecting its saturations at maximal ideals. -/
theorem iInf_saturation_primeCompl (B : Submodule R X) :
    (⨅ p : MaximalSpectrum R, saturation p.asIdeal.primeCompl B) = B := by
  refine le_antisymm ?_ (le_iInf fun _ ↦ (saturation _).le_closure _)
  intro x hx
  exact mem_of_forall_maximal_exists_smul_mem B x fun q hq ↦
    mem_saturation_iff.mp ((mem_iInf _).mp hx ⟨q, hq⟩)

end CommSemiring

section Quotient

variable {R X : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]

/-- Saturation commutes with a quotient by a submodule contained in the given submodule. -/
theorem saturation_map_of_surjective {Y : Type*} [AddCommGroup Y] [Module R Y]
    {f : X →ₗ[R] Y} (hf : Function.Surjective f) {P : Submodule R X} (hk : LinearMap.ker f ≤ P)
    (T : Submonoid R) : saturation T (P.map f) = (saturation T P).map f := by
  calc
    _ = ((saturation T (P.map f)).comap f).map f := (map_comap_eq_of_surjective hf _).symm
    _ = _ := by rw [comap_saturation, comap_map_eq_self hk]

end Quotient

section CommRing

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]


/-- Over a commutative ring, `saturation M P` is the preimage of the `M`-torsion submodule of
`X ⧸ P` under the quotient map. -/
theorem saturation_eq_comap_torsion' (P : Submodule R X) (M : Submonoid R) :
    saturation M P = (torsion' R (X ⧸ P) M).comap P.mkQ := by
  ext x
  simp [Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_smul]

/-- A submodule is saturated for the nonzerodivisors of `R` if and only if its quotient module is
torsion-free. -/
theorem isClosed_saturation_nonZeroDivisors_iff {P : Submodule R X} :
    (saturation (nonZeroDivisors R)).IsClosed P ↔ Module.IsTorsionFree R (X ⧸ P) := by
  rw [isTorsionFree_quotient_iff, isClosed_saturation_iff]
  exact ⟨fun h c z hc ↦ h c (isRegular_iff_mem_nonZeroDivisors.1 hc) z,
    fun h r hr x ↦ h r x (isRegular_iff_mem_nonZeroDivisors.2 hr)⟩

/-- The index of a submodule in its saturation is the cardinality of the corresponding torsion
submodule of the quotient. -/
theorem relIndex_saturation (P : Submodule R X) (M : Submonoid R) :
    P.toAddSubgroup.relIndex (saturation M P).toAddSubgroup =
      Nat.card (torsion' R (X ⧸ P) M) := by
  have hmap : (saturation M P).map P.mkQ = torsion' R (X ⧸ P) M := by
    rw [saturation_eq_comap_torsion', map_comap_eq_self]
    rw [range_mkQ]
    exact le_top
  have hmap' := congrArg Submodule.toAddSubgroup hmap
  rw [map_toAddSubgroup] at hmap'
  have hindex := AddSubgroup.relIndex_ker (saturation M P).toAddSubgroup P.mkQ.toAddMonoidHom
  rw [← LinearMap.ker_toAddSubgroup, ker_mkQ] at hindex
  exact hindex.trans (congrArg (fun S : AddSubgroup (X ⧸ P) ↦ Nat.card S) hmap')

end CommRing

end Submodule

end
