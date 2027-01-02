/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Inflation
public import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Pointed.Serre
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Algebra.CharP.ArtinSchreier
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Witt's theorem: `H²(G_K, 𝔽_p) = 0` in characteristic `p`

Let `K` be a field of characteristic `p`. The Artin–Schreier sequence

```text
0 → 𝔽_p → Kˢ → Kˢ → 0,   x ↦ x ^ p - x,
```

of discrete `G_K`-modules is exact, since `X ^ p - X - a` is separable for every `a`. Its long
exact sequence places `H²(G_K, 𝔽_p)` between `H¹(G_K, Kˢ)` and `H²(G_K, Kˢ)`, which both vanish
(`TauCeti.subsingleton_H1_forcedDiscrete`, `TauCeti.subsingleton_H2_forcedDiscrete`). Hence
`H²(G_K, 𝔽_p) = 0`. Inflation from the maximal pro-`p` quotient `G_K(p)` is injective in degree
two, so `H²(G_K(p), 𝔽_p) = 0` as well, which for the pro-`p` group `G_K(p)` says
`cd_p G_K(p) ≤ 1`. By Serre's theorem `G_K(p)` is then a free pro-`p` group, on a set of
generators converging to `1`.

The vanishing also holds over every extension of `K` inside `Kˢ`, in particular over the fixed field
of a Sylow pro-`p` subgroup `P` of `G_K`. So `H²(P, 𝔽_p) = 0`, which gives `cd_p G_K = cd_p P ≤ 1`.

The argument only uses that `x ↦ x ^ p - x` is surjective on the Galois extension `L/K` in
question, as it is on a separable closure (`IsSepClosed.pow_sub_self_surjective`). The sequence is
then a short exact sequence of discrete `Gal(L/K)`-modules
(`TauCeti.artinSchreierShortExact`), and its connecting map
`H¹(Gal(L/K), L) → H²(Gal(L/K), 𝔽_p)` is onto because the middle term has vanishing `H¹` and `H²`
(`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_bijective_of_subsingleton`).

## Main definitions

* `TauCeti.artinSchreierShortExact`: the Artin–Schreier sequence as a short exact sequence of
  discrete modules.

## Main results

* `TauCeti.subsingleton_cohomFp_two_of_charP`: `H²(Gal(L/K), 𝔽_p) = 0` for a Galois extension
  `L/K` of characteristic `p` on which `x ↦ x ^ p - x` is surjective.
* `TauCeti.subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP`: `H²(G_K, 𝔽_p) = 0` for a field
  `K` of characteristic `p`.
* `TauCeti.cohomologicalDimensionAt_le_one_of_charP` and
  `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP`: `cd_p Gal(L/K) ≤ 1` for
  such an extension `L/K`, and `cd_p G_K ≤ 1`.
* `TauCeti.subsingleton_cohomFp_two_absoluteGaloisGroupProP_of_charP` and
  `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroupProP_le_one_of_charP`:
  `H²(G_K(p), 𝔽_p) = 0` and `cd_p G_K(p) ≤ 1`.
* `TauCeti.exists_convergesToOne_continuousMulEquiv_presentation_absoluteGaloisGroupProP_of_charP`:
  `G_K(p)` is free pro-`p` on a subset converging to `1`.

## References

* J.-P. Serre, *Galois Cohomology*, II, §2.2, Proposition 3 and its proof.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VI, §1.
-/

public section

namespace TauCeti

open ContCohomology groupCohomology

universe u

section ShortExact

variable (p : ℕ) [Fact p.Prime] {G L : Type*} [Monoid G] [Field L] [CharP L p]

variable (L) in
/-- The Artin–Schreier map `x ↦ x ^ p - x` on the discrete module `L`. -/
private def artinSchreierHom : ForcedDiscrete L →+ ForcedDiscrete L where
  toFun x := ForcedDiscrete.addEquiv L
    ((ForcedDiscrete.addEquiv L).symm x ^ p - (ForcedDiscrete.addEquiv L).symm x)
  map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_add' x y := by rw [map_add, ← pow_sub_self_add_pow_sub_self, map_add]

private theorem artinSchreierHom_addEquiv (x : L) :
    artinSchreierHom p L (ForcedDiscrete.addEquiv L x) =
      ForcedDiscrete.addEquiv L (x ^ p - x) := by
  simp [artinSchreierHom]

variable (L) in
/-- The inclusion of the prime field `𝔽_p` in the discrete module `L`. -/
private def zmodInclHom : ZMod p →+ ForcedDiscrete L :=
  (ForcedDiscrete.addEquiv L).toAddMonoidHom.comp (ZMod.castHom dvd_rfl L).toAddMonoidHom

private theorem zmodInclHom_apply (m : ZMod p) :
    zmodInclHom p L m = ForcedDiscrete.addEquiv L (ZMod.castHom dvd_rfl L m) := by
  simp [zmodInclHom]

/-- The kernel of `x ↦ x ^ p - x` on `L` is the prime field. -/
private theorem exact_zmodInclHom_artinSchreierHom :
    Function.Exact (zmodInclHom p L) (artinSchreierHom p L) := by
  intro x
  obtain ⟨y, rfl⟩ := (ForcedDiscrete.addEquiv L).surjective x
  rw [artinSchreierHom_addEquiv, map_eq_zero_iff _ (ForcedDiscrete.addEquiv L).injective,
    sub_eq_zero, Set.mem_range]
  simp_rw [zmodInclHom_apply, (ForcedDiscrete.addEquiv L).injective.eq_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := ArtinSchreier.exists_zmod_eq_of_pow_eq_self (ZMod.castHom dvd_rfl L) y hy
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, ZMod.pow_card]

variable [MulSemiringAction G L] [DistribMulAction G (ZMod p)]

/-- **The Artin–Schreier sequence** `0 → 𝔽_p → L → L → 0`, `x ↦ x ^ p - x`, of discrete
`G`-modules, for a field `L` of characteristic `p` on which `G` acts by ring homomorphisms and
`x ↦ x ^ p - x` is surjective. The action of `G` on `𝔽_p` is trivial. -/
def artinSchreierShortExact (htriv : ∀ (g : G) (m : ZMod p), g • m = m)
    (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) :
    DiscreteShortExact G (ZMod p) (ForcedDiscrete L) (ForcedDiscrete L) where
  incl := zmodInclHom p L
  proj := artinSchreierHom p L
  incl_equivariant g m := by
    rw [htriv, zmodInclHom_apply, ForcedDiscrete.smul_addEquiv]
    -- The prime field has only one embedding in `L`, so `g` fixes it.
    exact congrArg (fun f : ZMod p →+* L ↦ ForcedDiscrete.addEquiv L (f m)) (Subsingleton.elim
      (ZMod.castHom dvd_rfl L) ((MulSemiringAction.toRingHom G L g).comp (ZMod.castHom dvd_rfl L)))
  proj_equivariant g x := by
    obtain ⟨y, rfl⟩ := (ForcedDiscrete.addEquiv L).surjective x
    rw [ForcedDiscrete.smul_addEquiv, artinSchreierHom_addEquiv, artinSchreierHom_addEquiv,
      ForcedDiscrete.smul_addEquiv, smul_sub, smul_pow']
  incl_injective m₁ m₂ h := by
    rw [zmodInclHom_apply, zmodInclHom_apply] at h
    exact (ZMod.castHom dvd_rfl L).injective ((ForcedDiscrete.addEquiv L).injective h)
  proj_surjective x := by
    obtain ⟨x, rfl⟩ := (ForcedDiscrete.addEquiv L).surjective x
    obtain ⟨y, rfl⟩ := hsurj x
    exact ⟨_, artinSchreierHom_addEquiv p y⟩
  exact := exact_zmodInclHom_artinSchreierHom p

/-- The inclusion of the Artin–Schreier sequence is the canonical map `𝔽_p → L`. -/
@[simp]
theorem artinSchreierShortExact_incl_apply (htriv : ∀ (g : G) (m : ZMod p), g • m = m)
    (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) (m : ZMod p) :
    (artinSchreierShortExact p htriv hsurj).incl m = ForcedDiscrete.addEquiv L m.cast :=
  zmodInclHom_apply p m

/-- The projection of the Artin–Schreier sequence is `x ↦ x ^ p - x`. -/
@[simp]
theorem artinSchreierShortExact_proj_addEquiv (htriv : ∀ (g : G) (m : ZMod p), g • m = m)
    (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) (x : L) :
    (artinSchreierShortExact p htriv hsurj).proj (ForcedDiscrete.addEquiv L x) =
      ForcedDiscrete.addEquiv L (x ^ p - x) :=
  artinSchreierHom_addEquiv p x

end ShortExact

section Galois

variable (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [CharP L p]

/-- `H²(Gal(L/K), 𝔽_p) = 0` on explicit cocycles, for a trivial action of `Gal(L/K)` on `𝔽_p`.
Since `H¹(Gal(L/K), L)` and `H²(Gal(L/K), L)` vanish, the connecting map
`H¹(Gal(L/K), L) → H²(Gal(L/K), 𝔽_p)` of the Artin–Schreier sequence is onto. -/
private theorem subsingleton_H2_zmod_of_charP [DistribMulAction Gal(L/K) (ZMod p)]
    [ContinuousSMul Gal(L/K) (ZMod p)] (htriv : ∀ (σ : Gal(L/K)) (m : ZMod p), σ • m = m)
    (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) :
    Subsingleton (H2 Gal(L/K) (ZMod p)) := by
  have := subsingleton_H1_forcedDiscrete (K := K) (L := L)
  have := subsingleton_H2_forcedDiscrete (K := K) (L := L)
  exact (artinSchreierShortExact p htriv hsurj).explicitDelta1_bijective_of_subsingleton
    |>.surjective.subsingleton

/-- **`H²(Gal(L/K), 𝔽_p)` vanishes in characteristic `p`** for a Galois extension `L/K` on which
the Artin–Schreier map `x ↦ x ^ p - x` is surjective, for instance a separable closure. -/
theorem subsingleton_cohomFp_two_of_charP (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) :
    Subsingleton (cohomFp p Gal(L/K) 2) := by
  let := trivialZModAction p Gal(L/K)
  have : ContinuousSMul Gal(L/K) (ZMod p) := ⟨continuous_snd⟩
  have := subsingleton_H2_zmod_of_charP p (K := K) (fun _ _ ↦ rfl) hsurj
  exact (cohomFpAddEquivH2 p _ fun _ _ ↦ rfl).subsingleton

end Galois

/-- **`cd_p Gal(L/K) ≤ 1` in characteristic `p`** for a Galois extension `L/K` on which the
Artin–Schreier map `x ↦ x ^ p - x` is surjective: a Sylow pro-`p` subgroup is the Galois group of
`L` over its fixed field, on which `H²` with coefficients `𝔽_p` vanishes. -/
theorem cohomologicalDimensionAt_le_one_of_charP (p : ℕ) [Fact p.Prime] {K : Type*} {L : Type u}
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [CharP L p]
    (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) :
    cohomologicalDimensionAt.{u} p Gal(L/K) ≤ 1 := by
  obtain ⟨P, hP⟩ := exists_isProPSylow p Gal(L/K)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  rw [hP.cohomologicalDimensionAt_eq]
  refine mod_cast (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 1).2 ?_
  obtain ⟨E, rfl⟩ : ∃ E : IntermediateField K L, E.fixingSubgroup = P :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨P, hP.isClosed⟩⟩
  have := subsingleton_cohomFp_two_of_charP p (K := E) hsurj
  exact (cohomFpLinearEquiv p E.fixingSubgroupContinuousMulEquiv 2).toEquiv.subsingleton

variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]

/-- **Witt's theorem**: `H²(G_K, 𝔽_p) = 0` for a field `K` of characteristic `p`. -/
theorem subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP :
    Subsingleton (cohomFp p (Field.absoluteGaloisGroup K) 2) := by
  have : CharP (SeparableClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
  have := subsingleton_cohomFp_two_of_charP p (K := K)
    (IsSepClosed.pow_sub_self_surjective p (SeparableClosure K))
  exact (cohomFpLinearEquiv p (absoluteGaloisGroupRestrictEquiv K) 2).toEquiv.subsingleton

/-- **`cd_p Gal(Kˢ/K) ≤ 1`** for a field `K` of characteristic `p` (Serre, *Galois Cohomology*, II,
§2.2, Proposition 3). -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) ≤ 1 :=
  have : CharP (SeparableClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
  cohomologicalDimensionAt_le_one_of_charP p
    (IsSepClosed.pow_sub_self_surjective p (SeparableClosure K))

/-- **`H²(G_K(p), 𝔽_p) = 0`** for a field `K` of characteristic `p`: it injects into
`H²(G_K, 𝔽_p)` by inflation. -/
theorem subsingleton_cohomFp_two_absoluteGaloisGroupProP_of_charP :
    Subsingleton (cohomFp p (absoluteGaloisGroupProP p K) 2) :=
  have := subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP p K
  (inflH2AbsoluteGaloisProP_injective p K).subsingleton

/-- **`cd_p G_K(p) ≤ 1`** for a field `K` of characteristic `p`: for the pro-`p` group `G_K(p)`
this is the vanishing of `H²(G_K(p), 𝔽_p)`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroupProP_le_one_of_charP :
    cohomologicalDimensionAt.{u} p (absoluteGaloisGroupProP p K) ≤ 1 := by
  exact_mod_cast
    ((isProP_absoluteGaloisGroupProP p K).cohomologicalDimensionAt_le_iff_subsingleton_cohomFp
      1).2 (subsingleton_cohomFp_two_absoluteGaloisGroupProP_of_charP p K)

/-- **`G_K(p)` is free pro-`p`** for a field `K` of characteristic `p`: some subset `s` of `G_K(p)`
converging to `1` has a presentation `F_p(insert 1 s, 1) → G_K(p)` that is a topological
isomorphism. -/
theorem exists_convergesToOne_continuousMulEquiv_presentation_absoluteGaloisGroupProP_of_charP :
    ∃ s : Set (absoluteGaloisGroupProP p K), ConvergesToOne s ∧
      ∃ e : freeProPInsertOne p s ≃ₜ* absoluteGaloisGroupProP p K,
        ⇑e = ⇑((isProP_absoluteGaloisGroupProP p K).presentation s) :=
  (isProP_absoluteGaloisGroupProP p K)
    |>.exists_convergesToOne_continuousMulEquiv_presentation_of_cohomologicalDimensionAt_le_one
      (cohomologicalDimensionAt_absoluteGaloisGroupProP_le_one_of_charP p K)

end TauCeti
