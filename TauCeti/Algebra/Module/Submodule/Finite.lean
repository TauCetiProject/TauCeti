/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.Order.CompactlyGenerated

/-!
# Finiteness for submodules and quotients

An independent family of submodules whose supremum is finitely generated has only finitely
many nonzero members. This specializes `iSupIndep.finite_ne_bot_of_isCompactElement` using the
equivalence between finite generation and compactness in the lattice of submodules.

`Submodule.toAddSubgroup` is reducible and keeps the carrier set, so `p` and `p.toAddSubgroup`
have the same elements and the same `ℤ`-module structure. Instance search is nevertheless keyed
on the head symbol, so a `Module.Finite ℤ p` instance is never tried against the goal
`Module.Finite ℤ p.toAddSubgroup`. This file records that transfer once, for every `ℤ`-submodule,
rather than at each lattice presented to an API that reads additive subgroups.

For compatible actions of a semiring `A` and a ring `R`, an `R`-submodule `N` and its
quotient being finite over `A` implies that the ambient module is finite over `A`. The
quotient is formed over `R`; the scalar semiring `A` need not be a ring. This is the
scalar-restriction version of Mathlib's `Module.Finite.of_submodule_quotient`.

Finitely generated submodules can be lifted and split: one inside the range of a linear map is
the image of a finitely generated submodule, one inside `B ⊔ C` lies in `B ⊔ C'` for a finitely
generated `C' ≤ C`, and one inside `I • N` lies in `I • W` for a finitely generated `W ≤ N`.
One below the supremum of a directed family of submodules lies below a single member.

If `M ⧸ K` is noetherian, for instance finite, then `I • N` agrees with `J • N` modulo `K` for some
finitely generated ideal `J ≤ I`, even if `I` is not finitely generated.

## Main declarations

* `Submodule.finite_iff_fg_restrictScalars`: an `R`-submodule is finite over a compatible scalar
  semiring `A` exactly when its restriction of scalars to `A` is finitely generated.
* `Module.Finite.of_fg_range_of_fg_ker`: a linear map over a semiring with finitely generated
  image and kernel has finitely generated source if the source has additive inverses.
* `Module.Finite.of_restrictScalars_submodule_quotient`: finiteness of a submodule and quotient
  over a compatible semiring implies finiteness of the ambient module.
* `Module.Finite.of_isCompl`: a complement of a submodule of a finitely generated module is
  finitely generated.
* `Module.Finite.span_image`: the span of the image of a finite set is finitely generated.
* `iSupIndep.finite_ne_bot_of_fg`: an independent family of submodules with finitely generated
  supremum has finite support.
* `Submodule.FG.exists_fg_map_eq_of_le_range`, `Submodule.FG.exists_fg_le_sup`,
  `Submodule.FG.exists_fg_le_smul`: a finitely generated submodule of a range, a supremum or an
  ideal multiple is controlled by a finitely generated submodule of the relevant piece.
* `Ideal.exists_fg_smul_le_smul_sup`: modulo a submodule with noetherian quotient, the multiple of a
  submodule by an ideal is its multiple by a finitely generated ideal contained in that ideal.
* `Submodule.FG.exists_le_of_le_iSup`: a finitely generated submodule below a directed supremum
  lies below one member.
* `Submodule.fg_comap_subtype_iff`: the pullback of `N` into a submodule `P` is finitely
  generated exactly when `P ⊓ N` is.
* `TauCeti.instModuleFiniteToAddSubgroup`: a finitely generated `ℤ`-submodule stays finitely
  generated when read as an additive subgroup.
-/

public section

/-- An independent family of submodules spanning a finitely generated submodule has only finitely
many nonzero members. -/
theorem iSupIndep.finite_ne_bot_of_fg {R ι M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : ι → Submodule R M} (hAi : iSupIndep A) (hAf : (⨆ i, A i).FG) :
    {i | A i ≠ ⊥}.Finite :=
  hAi.finite_ne_bot_of_isCompactElement ((Submodule.fg_iff_compact _).mp hAf)

namespace TauCeti

/-- A finitely generated `ℤ`-submodule is still finitely generated when read as an additive
subgroup, the two being the same type. -/
instance instModuleFiniteToAddSubgroup {M : Type*} [AddCommGroup M] (p : Submodule ℤ M)
    [Module.Finite ℤ p] : Module.Finite ℤ p.toAddSubgroup :=
  inferInstanceAs (Module.Finite ℤ p)

end TauCeti

/-- If the relative index of `L` in `N` is finite, then so is `N / (L ∩ N)`. -/
instance Submodule.finite_quotient_submoduleOf {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] (L N : Submodule R V) [L.toAddSubgroup.IsFiniteRelIndex N.toAddSubgroup] :
    Finite (N ⧸ (L.submoduleOf N).toAddSubgroup) :=
  inferInstanceAs (Finite (N.toAddSubgroup ⧸ L.toAddSubgroup.addSubgroupOf N.toAddSubgroup))

/-- An `R`-submodule is a finite module over a compatible scalar semiring `A` exactly when its
restriction of scalars to `A` is finitely generated. -/
theorem Submodule.finite_iff_fg_restrictScalars {A R M : Type*} [Semiring A] [Semiring R]
    [AddCommMonoid M] [Module A M] [Module R M] [SMul A R] [IsScalarTower A R M]
    (N : Submodule R M) : Module.Finite A N ↔ (N.restrictScalars A).FG := by
  rw [← Module.Finite.iff_fg]
  let e := (N.restrictScalarsEquiv A).restrictScalars A
  exact ⟨fun _ ↦ .equiv e.symm, fun _ ↦ .equiv e⟩

/-- A complement of a submodule of a finitely generated module is finitely generated: it is the
image of the finitely generated module under the projection onto it. -/
theorem Module.Finite.of_isCompl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {T T' : Submodule R M} (hcompl : IsCompl T T') : Module.Finite R T :=
  Module.Finite.of_surjective (T.projectionOnto T' hcompl) (T.projectionOnto_surjective hcompl)

/-- The vectors `f i` with `i` in a finite set `s` span a finitely generated submodule. -/
instance Module.Finite.span_image {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : ι → M) (s : Set ι) [Finite s] : Module.Finite R (Submodule.span R (f '' s)) :=
  Module.Finite.span_of_finite R ((Set.toFinite s).image f)

namespace Submodule

variable {R M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']

section Semiring

variable [Semiring R] [Module R M] [Module R M']

/-- A finitely generated submodule contained in the range of a linear map is the image of a
finitely generated submodule of the source. -/
theorem FG.exists_fg_map_eq_of_le_range {f : M →ₗ[R] M'} {N' : Submodule R M'} (hN' : N'.FG)
    (h : N' ≤ LinearMap.range f) : ∃ N : Submodule R M, N.FG ∧ N.map f = N' := by
  induction N', hN' using Submodule.fg_induction with
  | singleton y =>
    obtain ⟨x, rfl⟩ := h (mem_span_singleton_self y)
    exact ⟨R ∙ x, fg_span_singleton x, by simp [map_span]⟩
  | sup N₁ N₂ _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hP₁, rfl⟩ := ih₁ (le_sup_left.trans h)
    obtain ⟨P₂, hP₂, rfl⟩ := ih₂ (le_sup_right.trans h)
    exact ⟨P₁ ⊔ P₂, hP₁.sup hP₂, Submodule.map_sup _ _ _⟩

/-- A finitely generated submodule of `B ⊔ C` lies in `B ⊔ C'` for some finitely generated
`C' ≤ C`. -/
theorem FG.exists_fg_le_sup {A B C : Submodule R M} (hA : A.FG) (h : A ≤ B ⊔ C) :
    ∃ C' : Submodule R M, C'.FG ∧ C' ≤ C ∧ A ≤ B ⊔ C' := by
  induction A, hA using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_sup.1 (h (mem_span_singleton_self x))
    refine ⟨R ∙ c, fg_span_singleton c, (span_singleton_le_iff_mem _ _).2 hc, ?_⟩
    rw [span_singleton_le_iff_mem]
    exact add_mem (mem_sup_left hb) (mem_sup_right (mem_span_singleton_self c))
  | sup A₁ A₂ _ _ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁, hC₁C, hA₁⟩ := ih₁ (le_sup_left.trans h)
    obtain ⟨C₂, hC₂, hC₂C, hA₂⟩ := ih₂ (le_sup_right.trans h)
    exact ⟨C₁ ⊔ C₂, hC₁.sup hC₂, sup_le hC₁C hC₂C,
      sup_le (hA₁.trans (sup_le_sup_left le_sup_left _))
        (hA₂.trans (sup_le_sup_left le_sup_right _))⟩

/-- A finitely generated submodule below the supremum of a nonempty directed family of submodules
lies below one member of the family: it is a compact element of the lattice of submodules. -/
theorem FG.exists_le_of_le_iSup {ι : Type*} [Nonempty ι] {N : ι → Submodule R M}
    (hN : Directed (· ≤ ·) N) {A : Submodule R M} (hA : A.FG) (h : A ≤ ⨆ i, N i) :
    ∃ i, A ≤ N i := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).1
    ((fg_iff_compact A).1 hA) (Set.range N) (Set.range_nonempty N) hN.directedOn_range
    (by rwa [sSup_range])
  exact ⟨i, hi⟩

/-- The pullback of `N` into a submodule `P` is finitely generated exactly when `P ⊓ N` is. -/
theorem fg_comap_subtype_iff {P N : Submodule R M} : (N.comap P.subtype).FG ↔ (P ⊓ N).FG := by
  rw [← fg_map_iff P.subtype P.injective_subtype, map_comap_subtype]

end Semiring

variable [CommSemiring R] [Module R M]

/-- A finitely generated submodule of `I • N` lies in `I • W` for some finitely generated
`W ≤ N`. -/
theorem FG.exists_fg_le_smul {I : Ideal R} {N C : Submodule R M} (hC : C.FG) (h : C ≤ I • N) :
    ∃ W : Submodule R M, W.FG ∧ W ≤ N ∧ C ≤ I • W := by
  induction C, hC using Submodule.fg_induction with
  | singleton x =>
    have hx : x ∈ I • N := h (mem_span_singleton_self x)
    simp only [span_singleton_le_iff_mem]
    clear h
    induction hx using Submodule.smul_induction_on' with
    | smul r hr n hn =>
      exact ⟨R ∙ n, fg_span_singleton n, (span_singleton_le_iff_mem _ _).2 hn,
        smul_mem_smul hr (mem_span_singleton_self n)⟩
    | add x _ y _ hx hy =>
      obtain ⟨W₁, hW₁, hW₁N, hxW⟩ := hx
      obtain ⟨W₂, hW₂, hW₂N, hyW⟩ := hy
      exact ⟨W₁ ⊔ W₂, hW₁.sup hW₂, sup_le hW₁N hW₂N,
        add_mem ((smul_mono_right I le_sup_left : I • W₁ ≤ I • (W₁ ⊔ W₂)) hxW)
          ((smul_mono_right I le_sup_right : I • W₂ ≤ I • (W₁ ⊔ W₂)) hyW)⟩
  | sup C₁ C₂ _ _ ih₁ ih₂ =>
    obtain ⟨W₁, hW₁, hW₁N, hC₁⟩ := ih₁ (le_sup_left.trans h)
    obtain ⟨W₂, hW₂, hW₂N, hC₂⟩ := ih₂ (le_sup_right.trans h)
    exact ⟨W₁ ⊔ W₂, hW₁.sup hW₂, sup_le hW₁N hW₂N, sup_le
      (hC₁.trans (smul_mono_right _ le_sup_left)) (hC₂.trans (smul_mono_right _ le_sup_right))⟩

end Submodule

/-- If `M ⧸ K` is noetherian, then modulo `K` the multiple `I • N` of a submodule `N` of `M` is the
multiple of `N` by a finitely generated ideal contained in `I`. -/
theorem Ideal.exists_fg_smul_le_smul_sup {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (N K : Submodule R M) [IsNoetherian R (M ⧸ K)] :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ I • N ≤ J • N ⊔ K := by
  -- Take `J` such that the image of `J • N` in `M ⧸ K` is maximal.
  obtain ⟨J, ⟨hJ, hJI⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun J : Ideal R ↦ J.FG ∧ J ≤ I) (fun J ↦ (J • N).map K.mkQ) ⟨⊥, Submodule.fg_bot, bot_le⟩
  refine ⟨J, hJ, hJI, Submodule.smul_le.2 fun r hr n hn ↦ ?_⟩
  have h := hmax ⟨Submodule.FG.sup hJ (Submodule.fg_span_singleton r),
    sup_le hJI ((span_singleton_le_iff_mem _).2 hr)⟩
    (Submodule.map_mono (Submodule.smul_mono_left le_sup_left))
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ, sup_comm K] at h
  exact h (Submodule.smul_mem_smul (mem_sup_right (mem_span_singleton_self r)) hn)

/-- **Finiteness from the image and kernel over a semiring.** If the image and kernel of a
linear map are finitely generated, then so is its source. Only the source needs additive
inverses to subtract a lift of the image of each vector. -/
theorem Module.Finite.of_fg_range_of_fg_ker {R M P : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P)
    (hr : (LinearMap.range f).FG) (hk : (LinearMap.ker f).FG) : Module.Finite R M := by
  obtain ⟨S, hS, hmap⟩ := hr.exists_fg_map_eq_of_le_range (f := f) le_rfl
  have htop : S ⊔ LinearMap.ker f = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp
      (show f x ∈ S.map f by rw [hmap]; exact LinearMap.mem_range_self f x)
    exact Submodule.mem_sup.mpr
      ⟨y, hy, x - y, f.sub_mem_ker_iff_eq.mpr hyx.symm, add_sub_cancel _ _⟩
  exact ⟨htop ▸ hS.sup hk⟩

/-- If an `R`-submodule and its quotient are finite over a compatible scalar semiring `A`,
then so is the ambient module. The quotient is formed over the ring `R`, so `A` need not
be a ring or commutative. -/
theorem Module.Finite.of_restrictScalars_submodule_quotient
    {A R M : Type*} [Semiring A] [Ring R] [AddCommGroup M]
    [Module A M] [Module R M] [SMul A R] [IsScalarTower A R M]
    (N : Submodule R M) [Module.Finite A N] [Module.Finite A (M ⧸ N)] :
    Module.Finite A M := by
  apply Module.Finite.of_fg_range_of_fg_ker (N.mkQ.restrictScalars A)
  · rw [LinearMap.range_eq_top_of_surjective (N.mkQ.restrictScalars A) N.mkQ_surjective]
    exact Module.Finite.fg_top
  · rw [LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
    exact N.finite_iff_fg_restrictScalars.mp inferInstance
