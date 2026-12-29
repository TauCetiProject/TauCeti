/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Module.Filtration.Basic
import TauCeti.Algebra.Exact.Basic

/-!
# Exactness of filtered modules

## Exactness from the associated graded

Let `f : M → N` and `g : N → P` be linear maps with `g ∘ f = 0` that respect filtrations `F`,
`G` and `H` by submodules indexed by `ℤ`. If the filtration `G` of `N` is increasing, exhaustive
and bounded below, then `M → N → P` is exact as soon as all the induced sequences of graded pieces
`gr^F_p M → gr^G_p N → gr^H_p P` are exact (`TauCeti.exact_of_exact_gradedPiece_map`). An element
`y ∈ G_p N` with `g y = 0` has a class in `gr^G_p N` killed by `gr g`, hence the class of `f x`
for some `x ∈ F_p M`; then `y - f x` lies in `G_{p-1} N` and is again killed by `g`, and an
induction on `p`, starting where the filtration vanishes, puts `y` in the image of `f`. Nothing is
assumed of the filtrations of `M` and `P`.

This is how exactness of a filtered complex is read off its associated graded, for instance for
the standard complex of a Lie algebra, whose associated graded for the PBW filtration is a Koszul
complex. None of the three hypotheses on `G` can be dropped. For `M = P = 0` and `N ≠ 0`, the
filtrations `G_p = N` for all `p` (exhaustive and increasing), `G_p = 0` for all `p` (bounded below
and increasing) and `G_p = N` for `p < 0`, `G_p = 0` for `p ≥ 0` (exhaustive and bounded below)
all have vanishing graded pieces. Nor can `g ∘ f = 0` be dropped: the identity maps of `R ≠ 0`,
filtered by `F_p = G_p = R` for `p ≥ 0` and `H_p = R` for `p ≥ -1` (and `0` below), are exact on
all graded pieces.

For a cochain complex of modules filtered by subcomplexes, the corresponding statement, phrased
with subobjects in the category of complexes and the cohomology of the graded pieces, is
`CochainComplex.isZero_homology_cokernel_arrow_of_exhaustive`.

## Exactness on filtration steps

Exactness passes to filtration steps along strict maps. Let `u : M → N` be strict for
`F` and `G`, meaning `u (F_p M) = u M ∩ G_p N` for every `p` (`LinearMap.IsStrict`). Then an element
of `G_p N` lifts to `F_p M` as soon as it lifts to `M`. So if `u` is surjective, its restriction
`F_p M → G_p N` is surjective, and if `M → N → P` is exact, it stays exact after restricting to the
submodules of index `p`. These statements hold over a semiring and for any index type, so they
apply to gradings as well as to filtrations.

## Main results

* `TauCeti.exact_of_exact_gradedPiece_map`: exactness on all graded pieces implies exactness,
  when the filtration of the middle term is exhaustive and bounded below.
* `LinearMap.IsStrict.mem_range_restrict_iff`, `LinearMap.IsStrict.surjective_restrict`,
  `LinearMap.IsStrict.exact_restrict`: lifting, surjectivity and exactness on each step for a
  strict map.
-/

public section

namespace TauCeti

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {F : ℤ → Submodule R M} {G : ℤ → Submodule R N}
  {H : ℤ → Submodule R P}

/-- **Exactness from the associated graded.** Let `f : M → N` and `g : N → P` be filtered linear
maps with `g ∘ f = 0`, where the filtration `G` of `N` is increasing, exhaustive and bounded below.
If every sequence of graded pieces `gr^F_p M → gr^G_p N → gr^H_p P` is exact, then so is
`M → N → P`. -/
theorem exact_of_exact_gradedPiece_map {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : ∀ p, F p ≤ (G p).comap f) (hg : ∀ p, G p ≤ (H p).comap g) (hgf : g ∘ₗ f = 0)
    (hG : Monotone G) (hex : ⨆ p, G p = ⊤) {p₀ : ℤ} (hp₀ : G p₀ = ⊥)
    (h : ∀ p, Function.Exact (GradedPiece.map f hf p) (GradedPiece.map g hg p)) :
    Function.Exact f g := by
  -- An element of `G_{p₀ + n}` killed by `g` lies in the range of `f`, by induction on `n`.
  have key (n : ℕ) : ∀ y ∈ G (p₀ + n), g y = 0 → y ∈ LinearMap.range f := by
    induction n with
    | zero =>
      intro y hy _
      rw [Nat.cast_zero, add_zero, hp₀, Submodule.mem_bot] at hy
      exact hy ▸ zero_mem _
    | succ n ih =>
      intro y hy hgy
      -- The class of `y` is killed by `gr g`, so it is the class of some `f x`.
      obtain ⟨x, hx⟩ := (h _ (Submodule.Quotient.mk ⟨y, hy⟩)).1 <| by simp [hgy]
      induction x using Submodule.Quotient.induction_on with | _ x
      have hn : p₀ + ((n + 1 : ℕ) : ℤ) - 1 = p₀ + n := by omega
      rw [GradedPiece.map_mk, Submodule.Subquotient.mk_eq_mk_iff, hn] at hx
      obtain ⟨z, hz⟩ := ih (f x - y) hx <| by
        rw [map_sub, ← LinearMap.comp_apply, hgf, hgy, LinearMap.zero_apply, sub_zero]
      exact ⟨x - z, by rw [map_sub, hz, sub_sub_cancel]⟩
  refine LinearMap.exact_of_comp_of_mem_range hgf fun y hy ↦ ?_
  obtain ⟨p, hp⟩ := (Submodule.mem_iSup_of_directed G hG.directed_le).1
    (hex ▸ Submodule.mem_top)
  exact key (p - p₀).toNat y (hG (by omega) hp) hy

end TauCeti

namespace LinearMap.IsStrict

variable {R M N P ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {u : M →ₗ[R] N} {v : N →ₗ[R] P}
  {F : ι → Submodule R M} {G : ι → Submodule R N}

/-- For a strict map, an element of `G_p N` is the image of an element of `F_p M` exactly when it
is the image of an element of `M`. -/
theorem mem_range_restrict_iff (h : u.IsStrict F G) (p : ι) (y : G p) :
    y ∈ range (u.restrict (h.le_comap p)) ↔ (y : N) ∈ range u := by
  rw [range_restrict, Submodule.mem_comap, isStrict_iff.mp h p, Submodule.mem_inf,
    Submodule.subtype_apply, and_iff_left y.property]

/-- A strict surjective map is surjective on each filtration step. -/
theorem surjective_restrict (h : u.IsStrict F G) (hu : Function.Surjective u) (p : ι) :
    Function.Surjective (u.restrict (h.le_comap p)) :=
  (surjective_restrict_iff _).mpr (h.map_eq_of_surjective hu p)

/-- **A strict map preserves exactness on each filtration step.** If `M → N → P` is exact and
`u : M → N` is strict, then `F_p M → G_p N → K` is exact for every submodule `K` of `P` containing
the image of `G_p N`. -/
theorem exact_restrict (h : u.IsStrict F G) (huv : Function.Exact u v) (p : ι)
    {K : Submodule R P} (hv : ∀ y ∈ G p, v y ∈ K) :
    Function.Exact (u.restrict (h.le_comap p)) (v.restrict hv) := by
  rw [exact_restrict_iff, isStrict_iff.mp h p, exact_iff.mp huv, inf_comm]

end LinearMap.IsStrict
