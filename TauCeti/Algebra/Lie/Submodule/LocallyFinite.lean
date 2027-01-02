/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.RingTheory.Finiteness.Bilinear

import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Locally nilpotent and locally finite vectors of a Lie module

Let `L` be a Lie algebra over a commutative ring `R` and let `M` be an `L`-module. Two
finiteness conditions on a vector of `M` are collected here, both of them conditions that hold on a
Lie submodule and are therefore either vacuous or universal on an irreducible module.

* `x : L` acts **locally nilpotently** at `m` when `x^k` annihilates `m` for some `k`. The set of
  such `m` is the generalized `0`-eigenspace of the action of `x`, and it is a Lie submodule as
  soon as `ad x` acts locally nilpotently on `L`: this is Mathlib's
  `LieModule.lie_mem_maxGenEigenspace_toEnd` at the eigenvalue `0 + 0`.
* A set `S ⊆ L` acts **locally finitely** at `m` when `m` lies in a finitely generated
  `R`-submodule of `M` stable under bracketing with every element of `S`. The set of such `m` is a
  Lie submodule whenever `L` itself is a finite `R`-module: if `N` is finitely generated and
  `S`-stable then so is `N + ⁅L, N⁆`, and the latter contains `⁅y, m⁆` for every `y : L`.

Both statements are the mechanism behind an "integrability" argument: an irreducible module
containing a *single* vector with the finiteness property has the property everywhere. The
motivating instance is the highest weight vector of an irreducible highest weight module, which is
annihilated by a power of each simple root vector; see
`TauCeti/Algebra/Lie/HighestWeight/Integrable.lean`.

## Main definitions

* `TauCeti.locallyNilpotentSubmodule`: the vectors annihilated by a power of a fixed element whose
  adjoint action is locally nilpotent, as a Lie submodule.
* `TauCeti.locallyFiniteSubmodule`: the vectors lying in a finitely generated subspace stable under
  a fixed set of elements, as a Lie submodule.

## Main results

* `TauCeti.exists_pow_toEnd_eq_zero_of_isIrreducible`: on an irreducible module, an element whose
  adjoint action is locally nilpotent and which is locally nilpotent at one nonzero vector is
  locally nilpotent everywhere.
* `TauCeti.exists_pow_toEnd_eq_zero_of_lieSpan_singleton_eq_top`: the same on a cyclic module,
  from a power of the element annihilating the generator.
* `TauCeti.locallyFiniteSubmodule_span`: only the span of `S` matters, so the condition may be
  stated against a generating set and consumed against the subalgebra it generates.
* `TauCeti.locallyFiniteSubmodule_eq_top_of_isIrreducible`: on an irreducible module, a set that
  acts locally finitely at one nonzero vector acts locally finitely everywhere.
* `TauCeti.tmul_mem_locallyFiniteSubmodule` and
  `TauCeti.locallyFiniteSubmodule_tensorProduct_eq_top`: a pure tensor of locally finite vectors
  is locally finite for the diagonal action, so local finiteness passes to tensor products.

## Implementation notes

The underlying subspace of `TauCeti.locallyNilpotentSubmodule` is Mathlib's
`Module.End.maxGenEigenspace` of the action of `x` at the eigenvalue `0`, which Mathlib itself
promotes to a Lie submodule only as `LieModule.genWeightSpaceOf`, under the hypothesis that `L` is
a *nilpotent* Lie algebra. That hypothesis fails for the semisimple Lie algebras this file is
written for, and the local nilpotence of `ad x` replaces it: it is what makes every element of `L`
lie in the generalized `0`-eigenspace of `ad x`, which is all the argument of `genWeightSpaceOf`
ever uses.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §21.2.
* V. G. Kac, *Infinite Dimensional Lie Algebras*, 3rd ed., §3.6.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

open scoped TensorProduct

universe u v w

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-! ### Locally nilpotent vectors -/

variable (R M) in
/-- The vectors of `M` annihilated by some power of the action of `x`, as a Lie submodule.

The underlying subspace is the generalized `0`-eigenspace of `x` acting on `M`; it is stable under
all of `L` because `ad x` is assumed locally nilpotent, so that every element of `L` lies in the
generalized `0`-eigenspace of `ad x`. -/
def locallyNilpotentSubmodule (x : L)
    (hx : ∀ y : L, ∃ k : ℕ, ((ad R L x) ^ k) y = 0) : LieSubmodule R L M where
  __ := (toEnd R L M x).maxGenEigenspace 0
  lie_mem {y m} hm := by
    have hy : y ∈ (ad R L x).maxGenEigenspace 0 := by simpa using hx y
    simpa using lie_mem_maxGenEigenspace_toEnd (χ₁ := 0) (χ₂ := 0) hy hm

@[simp]
theorem mem_locallyNilpotentSubmodule {x : L}
    {hx : ∀ y : L, ∃ k : ℕ, ((ad R L x) ^ k) y = 0} {m : M} :
    m ∈ locallyNilpotentSubmodule R M x hx ↔ ∃ k : ℕ, ((toEnd R L M x) ^ k) m = 0 := by
  simp [locallyNilpotentSubmodule]

/-- Local nilpotence of an element with locally nilpotent adjoint action spreads from a
cyclic vector to the whole module. -/
theorem exists_pow_toEnd_eq_zero_of_lieSpan_singleton_eq_top {x : L}
    (hx : ∀ y : L, ∃ k : ℕ, ((ad R L x) ^ k) y = 0) {m₀ : M}
    (hgen : LieSubmodule.lieSpan R L {m₀} = ⊤) {k₀ : ℕ}
    (hk₀ : ((toEnd R L M x) ^ k₀) m₀ = 0) (m : M) :
    ∃ k : ℕ, ((toEnd R L M x) ^ k) m = 0 := by
  have htop : locallyNilpotentSubmodule R M x hx = ⊤ :=
    eq_top_of_mem_of_lieSpan_singleton_eq_top
      (mem_locallyNilpotentSubmodule.mpr ⟨k₀, hk₀⟩) hgen
  exact mem_locallyNilpotentSubmodule.mp (htop ▸ LieSubmodule.mem_top m)

/-- **Local nilpotence spreads over an irreducible module.** If `ad x` is locally nilpotent and
some nonzero vector of an irreducible module `M` is annihilated by a power of `x`, then every
vector of `M` is. -/
theorem exists_pow_toEnd_eq_zero_of_isIrreducible [LieModule.IsIrreducible R L M] {x : L}
    (hx : ∀ y : L, ∃ k : ℕ, ((ad R L x) ^ k) y = 0) {m₀ : M} (hm₀ : m₀ ≠ 0) {k₀ : ℕ}
    (hk₀ : ((toEnd R L M x) ^ k₀) m₀ = 0) (m : M) :
    ∃ k : ℕ, ((toEnd R L M x) ^ k) m = 0 :=
  exists_pow_toEnd_eq_zero_of_lieSpan_singleton_eq_top hx
    (lieSpan_singleton_eq_top_of_ne_zero hm₀) hk₀ m

/-! ### Locally finite vectors -/

variable (R M) in
/-- The vectors of `M` lying in some finitely generated `R`-submodule stable under bracketing with
every element of `S`, as a Lie submodule of `M`.

Stability under all of `L` uses that `L` is a finite `R`-module: if `N` is finitely generated and
`S`-stable, then `N + ⁅L, N⁆` is again finitely generated and `S`-stable, and it contains `⁅y, m⁆`
for every `y : L` and `m ∈ N`. -/
def locallyFiniteSubmodule [Module.Finite R L] (S : Set L) : LieSubmodule R L M where
  carrier := {m | ∃ N : Submodule R M, N.FG ∧ (∀ x ∈ S, ∀ u ∈ N, ⁅x, u⁆ ∈ N) ∧ m ∈ N}
  zero_mem' := ⟨⊥, Submodule.fg_bot, by simp, Submodule.zero_mem ⊥⟩
  add_mem' := by
    rintro a c ⟨N₁, hfg₁, hst₁, ha⟩ ⟨N₂, hfg₂, hst₂, hc⟩
    refine ⟨N₁ ⊔ N₂, hfg₁.sup hfg₂, fun x hx u hu => ?_,
      add_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hc)⟩
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.mp hu
    rw [lie_add]
    exact add_mem (Submodule.mem_sup_left (hst₁ x hx b hb))
      (Submodule.mem_sup_right (hst₂ x hx d hd))
  smul_mem' := by
    rintro c a ⟨N, hfg, hst, ha⟩
    exact ⟨N, hfg, hst, N.smul_mem c ha⟩
  lie_mem := by
    rintro y m ⟨N, hfg, hst, hm⟩
    -- `Q = ⁅L, N⁆` is finitely generated because `L` and `N` are.
    let Q : Submodule R M := Submodule.map₂ (toEnd R L M : L →ₗ[R] End R M) ⊤ N
    have hbr : ∀ (z : L) {u : M}, u ∈ N → ⁅z, u⁆ ∈ Q := fun z _ hu =>
      Submodule.apply_mem_map₂ _ Submodule.mem_top hu
    refine ⟨N ⊔ Q, hfg.sup (Module.Finite.fg_top.map₂ _ hfg), fun x hx u hu => ?_,
      Submodule.mem_sup_right (hbr y hm)⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [lie_add]
    refine add_mem (Submodule.mem_sup_left (hst x hx a ha)) ?_
    -- `Q` is spanned by the brackets `⁅z, u⁆` with `u ∈ N`, which the Jacobi identity
    -- `⁅x, ⁅z, u⁆⁆ = ⁅⁅x, z⁆, u⁆ + ⁅z, ⁅x, u⁆⁆` sends back into `Q`.
    refine (Submodule.map₂_le (r := (N ⊔ Q).comap (toEnd R L M x))).mpr
      (fun z _ u hu => ?_) hb
    simp only [LieHom.coe_toLinearMap, toEnd_apply_apply, Submodule.mem_comap]
    rw [leibniz_lie]
    exact add_mem (Submodule.mem_sup_right (hbr ⁅x, z⁆ hu))
      (Submodule.mem_sup_right (hbr z (hst x hx u hu)))

@[simp]
theorem mem_locallyFiniteSubmodule [Module.Finite R L] {S : Set L} {m : M} :
    m ∈ locallyFiniteSubmodule R M S ↔
      ∃ N : Submodule R M, N.FG ∧ (∀ x ∈ S, ∀ u ∈ N, ⁅x, u⁆ ∈ N) ∧ m ∈ N :=
  Iff.rfl

/-- Only the span of `S` matters: a subspace stable under `S` is stable under the `R`-submodule
that `S` generates, the stability condition being linear in the bracketing element. -/
@[simp]
theorem locallyFiniteSubmodule_span [Module.Finite R L] (S : Set L) :
    locallyFiniteSubmodule R M (Submodule.span R S : Set L) = locallyFiniteSubmodule R M S := by
  refine le_antisymm ?_ ?_
  · rintro m ⟨N, hfg, hst, hm⟩
    exact ⟨N, hfg, fun x hx => hst x (Submodule.subset_span hx), hm⟩
  · rintro m ⟨N, hfg, hst, hm⟩
    refine ⟨N, hfg, fun x hx => ?_, hm⟩
    induction hx using Submodule.span_induction with
    | mem z hz => exact hst z hz
    | zero => simp
    | add a c _ _ ha hc => exact fun u hu => by rw [add_lie]; exact add_mem (ha u hu) (hc u hu)
    | smul c a _ ha => exact fun u hu => by rw [smul_lie]; exact N.smul_mem c (ha u hu)

section Map

variable {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- A morphism of Lie modules carries locally finite vectors to locally finite vectors. -/
theorem map_locallyFiniteSubmodule_le [Module.Finite R L] (f : M →ₗ⁅R,L⁆ N) (S : Set L) :
    (locallyFiniteSubmodule R M S).map f ≤ locallyFiniteSubmodule R N S := by
  rintro _ ⟨m, ⟨W, hfg, hst, hm⟩, rfl⟩
  refine ⟨W.map (f : M →ₗ[R] N), hfg.map _, ?_, Submodule.mem_map_of_mem hm⟩
  rintro x hx _ ⟨u, hu, rfl⟩
  exact ⟨⁅x, u⁆, hst x hx u hu, f.map_lie x u⟩

/-- Over a Noetherian ring, a vector is locally finite as soon as its image under an injective
morphism of Lie modules is. -/
theorem comap_locallyFiniteSubmodule_le [Module.Finite R L] [IsNoetherianRing R]
    {f : M →ₗ⁅R,L⁆ N} (hf : Function.Injective f) (S : Set L) :
    (locallyFiniteSubmodule R N S).comap f ≤ locallyFiniteSubmodule R M S := by
  rintro m ⟨W, hfg, hst, hm⟩
  refine ⟨W.comap (f : M →ₗ[R] N), ?_, fun x hx u hu ↦ ?_, hm⟩
  · exact Submodule.fg_of_fg_map_injective (f : M →ₗ[R] N) hf
      (hfg.of_le (Submodule.map_comap_le _ _))
  · simpa [Submodule.mem_comap, f.map_lie] using hst x hx _ hu

end Map

section TensorProduct

variable {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- **A pure tensor of locally finite vectors is locally finite.** If `m` lies in a finitely
generated `S`-stable subspace `V` of `M` and `n` in a finitely generated `S`-stable subspace `W` of
`N`, then `m ⊗ₜ n` lies in the image of `V ⊗ W` in `M ⊗ N`, which is finitely generated and
`S`-stable for the diagonal action `x (u ⊗ v) = x u ⊗ v + u ⊗ x v`. -/
theorem tmul_mem_locallyFiniteSubmodule [Module.Finite R L] {S : Set L} {m : M} {n : N}
    (hm : m ∈ locallyFiniteSubmodule R M S) (hn : n ∈ locallyFiniteSubmodule R N S) :
    m ⊗ₜ[R] n ∈ locallyFiniteSubmodule R (M ⊗[R] N) S := by
  obtain ⟨V, hVfg, hVst, hmV⟩ := hm
  obtain ⟨W, hWfg, hWst, hnW⟩ := hn
  let U := Submodule.map₂ (TensorProduct.mk R M N) V W
  refine ⟨U, hVfg.map₂ _ hWfg, fun x hx t ht ↦ ?_, Submodule.apply_mem_map₂ _ hmV hnW⟩
  refine (Submodule.map₂_le (r := U.comap (toEnd R L (M ⊗[R] N) x))).2 (fun u hu v hv ↦ ?_) ht
  rw [Submodule.mem_comap, toEnd_apply_apply, TensorProduct.mk_apply,
    TensorProduct.LieModule.lie_tmul_right]
  exact add_mem (Submodule.apply_mem_map₂ _ (hVst x hx u hu) hv)
    (Submodule.apply_mem_map₂ _ hu (hWst x hx v hv))

/-- **Local finiteness passes to tensor products.** If every vector of `M` and every vector of `N`
lies in a finitely generated `S`-stable subspace, then so does every vector of `M ⊗ N`. -/
theorem locallyFiniteSubmodule_tensorProduct_eq_top [Module.Finite R L] {S : Set L}
    (hM : locallyFiniteSubmodule R M S = ⊤) (hN : locallyFiniteSubmodule R N S = ⊤) :
    locallyFiniteSubmodule R (M ⊗[R] N) S = ⊤ := by
  rw [← LieSubmodule.toSubmodule_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top,
    Submodule.span_le]
  rintro _ ⟨m, n, rfl⟩
  exact tmul_mem_locallyFiniteSubmodule (hM ▸ LieSubmodule.mem_top m) (hN ▸ LieSubmodule.mem_top n)

end TensorProduct

/-- **Local finiteness spreads over an irreducible module.** If some nonzero vector of an
irreducible module lies in a finitely generated `S`-stable subspace, then every vector does. -/
theorem locallyFiniteSubmodule_eq_top_of_isIrreducible [Module.Finite R L]
    [LieModule.IsIrreducible R L M] {S : Set L} {N₀ : Submodule R M} (hfg₀ : N₀.FG)
    (hst₀ : ∀ x ∈ S, ∀ u ∈ N₀, ⁅x, u⁆ ∈ N₀) {m₀ : M} (hm₀ : m₀ ≠ 0) (hmem₀ : m₀ ∈ N₀) :
    locallyFiniteSubmodule R M S = ⊤ :=
  have : Nontrivial (locallyFiniteSubmodule R M S) :=
    nontrivial_of_ne ⟨m₀, mem_locallyFiniteSubmodule.mpr ⟨N₀, hfg₀, hst₀, hmem₀⟩⟩ 0
      (by simpa [Subtype.ext_iff] using hm₀)
  (locallyFiniteSubmodule R M S).eq_top_of_isIrreducible R L M

end TauCeti
