/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Cohomology.Cech.InfinitesimalLift
import TauCeti.AlgebraicGeometry.Scheme.JacobsonRadical
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Line bundles trivial on infinitesimal neighbourhoods

Let `R` be a Noetherian ring, `I` an ideal of `R` contained in its Jacobson radical, and `X` a
scheme proper over `Spec R`. Write `X ×_R (R ⧸ I ^ n)` for the base change of `X` along
`Spec (R ⧸ I ^ n) → Spec R`, the `n`-th infinitesimal neighbourhood of the inverse image of `V(I)`
in `X`; when `R` is local and `I` is its maximal ideal, these are the infinitesimal neighbourhoods
of the closed fibre. For a line bundle `L` on `X` flat over `R` there is a bound `c`, depending
on `L`, such that triviality of `L` on `X ×_R (R ⧸ I ^ n)` for a single `n > c` already implies
triviality of `L`.

This is the step of the theorem of the cube which passes from the Artinian rings `R ⧸ m ^ n` to a
neighbourhood of a point (Mumford, §10). A nowhere vanishing section on `X ×_R (R ⧸ I ^ n)` agrees
modulo `I` with the pullback of a global section `s` of `L`
(`TauCeti.AlgebraicGeometry.exists_forall_sub_pullbackSectionsLE_mem`, by the Artin–Rees lemma on
a finite complex of projective modules computing the cohomology of every base change of `L`).
The difference is a nilpotent multiple, whose nonvanishing locus is empty
(`AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_bot_of_mem_smul_top`), so the pullback of
`s` vanishes nowhere. Hence the nonvanishing locus of `s` is an open set containing the inverse
image of `V(I)`; as `X` is universally closed over `R` and `I` lies in the Jacobson radical, it is
all of `X` (`TauCeti.AlgebraicGeometry.eq_top_of_forall_pullback_fst_mem`).

## Main results

In the namespace `TauCeti.AlgebraicGeometry.InvertibleSheaf`:

* `exists_forall_infinitesimalNeighborhood_trivial_imp_mk_eq_one`: for a line bundle `L` on `X`
  flat over `R`, there is `c`, depending on `L`, such that if `L` is trivial on
  `X ×_R (R ⧸ I ^ n)` for some `n > c`, then `L` is trivial;
* `mk_eq_one_of_forall_infinitesimalNeighborhood_trivial`: a line bundle trivial on every
  `X ×_R (R ⧸ I ^ n)` is trivial.

## References

* D. Mumford, *Abelian Varieties*, §5 (the complex computing the cohomology of all base changes)
  and §10 (the theorem of the cube).
* R. Hartshorne, *Algebraic Geometry*, III.12 (cohomology and base change).
* [Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4) (the theorem of the
  cube).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **A line bundle trivial on a deep enough infinitesimal neighbourhood is trivial.** Let `R` be
a Noetherian ring, `I` an ideal contained in the Jacobson radical of `R`, and `X` a scheme proper
over `Spec R`. For a line bundle `L` on `X` flat over `R` there is a bound `c` such that, for every
`n > c`, if the restriction of `L` to `X ×_R (R ⧸ I ^ n)` is trivial, then `L` is trivial. -/
theorem exists_forall_infinitesimalNeighborhood_trivial_imp_mk_eq_one [IsNoetherianRing R]
    [IsProper (X ↘ Spec (.of R))] (L : InvertibleSheaf X)
    (hL : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x)) {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) :
    ∃ c : ℕ, ∀ n : ℕ, c < n → LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ n))))) (LineBundleClass.mk L) = 1 →
        LineBundleClass.mk L = 1 := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange
  let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) :=
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have hcover : ⨆ i, U i = ⊤ := 𝒰.iSup_opensRange
  obtain ⟨c, hc⟩ := exists_forall_sub_pullbackSectionsLE_mem L.obj hL
    (finite_cohomology_of_isProper R L.obj) U hU hcover I
  refine ⟨c, fun n hn h ↦ ?_⟩
  let φ := Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ n)))
  let Y := Limits.pullback (X ↘ Spec (.of R)) φ
  let g := pullback.fst (X ↘ Spec (.of R)) φ
  let : Y.Over (Spec (.of (R ⧸ I ^ n))) := ⟨pullback.snd _ _⟩
  let N := (Scheme.Modules.pullback g).obj L.obj
  rw [LineBundleClass.pullback_mk, mk_eq_one_iff_exists_nonvanishingLocus_eq_top] at h
  obtain ⟨t, ht⟩ : ∃ t : Γ(N, ⊤), N.nonvanishingLocus t = ⊤ := h
  obtain ⟨s, hs⟩ := hc n hn (IsPullback.of_hasPullback _ φ) t
  -- Every point of `X ×_R (R ⧸ I ^ n)` lies in the nonvanishing locus of `g^* s`.
  have hY (y : Y) : g y ∈ L.obj.nonvanishingLocus s := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover.ge (Set.mem_univ (g y)))
    -- On `g⁻¹ U i`, the section `t - g^* s` is a nilpotent multiple, so it vanishes at `y`.
    have h₀ := N.nonvanishingLocus_eq_bot_of_mem_smul_top (Ideal.map_mk_pow_le_nilradical I n)
      (hs i)
    rw [nonvanishingLocus_map] at h₀
    have h₁ : y ∉ N.nonvanishingLocus (t - g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s) := by
      intro hy
      have h : y ∈ g ⁻¹ᵁ U i ⊓
          N.nonvanishingLocus (t - g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s) :=
        ⟨hi, hy⟩
      rw [h₀] at h
      exact Opens.mem_bot.1 h
    have h₂ := mem_nonvanishingLocus_sub (ht.ge (Set.mem_univ y)) h₁
    rw [sub_sub_cancel, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE] at h₂
    exact h₂.2
  exact LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus s
    (eq_top_of_forall_pullback_fst_mem _ (X ↘ Spec (.of R)).isClosedMap
      ((Ideal.pow_le_self (by omega)).trans hI) _ hY).ge

/-- **A line bundle trivial on every infinitesimal neighbourhood is trivial.** Let `R` be a
Noetherian ring, `I` an ideal contained in the Jacobson radical of `R`, for instance the maximal
ideal of a local ring, and `X` a scheme proper over `Spec R`. A line bundle `L` on `X` flat over
`R` whose restriction to `X ×_R (R ⧸ I ^ n)` is trivial for every `n` is trivial. -/
theorem mk_eq_one_of_forall_infinitesimalNeighborhood_trivial [IsNoetherianRing R]
    [IsProper (X ↘ Spec (.of R))] (L : InvertibleSheaf X)
    (hL : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x)) {I : Ideal R}
    (hI : I ≤ Ring.jacobson R)
    (h : ∀ n : ℕ, LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ n))))) (LineBundleClass.mk L) = 1) :
    LineBundleClass.mk L = 1 := by
  obtain ⟨c, hc⟩ := L.exists_forall_infinitesimalNeighborhood_trivial_imp_mk_eq_one hL hI
  exact hc (c + 1) c.lt_succ_self (h _)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
