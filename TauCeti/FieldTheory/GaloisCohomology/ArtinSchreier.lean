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
import TauCeti.Algebra.CharP.ArtinSchreier
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact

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

The argument only uses that `x ↦ x ^ p - x` is surjective on the Galois extension `L/K` in
question, as it is on a separable closure (`IsSepClosed.pow_sub_self_surjective`). The sequence is
then a short exact sequence of discrete `Gal(L/K)`-modules
(`TauCeti.ContCohomology.DiscreteShortExact`), and its connecting map
`H¹(Gal(L/K), L) → H²(Gal(L/K), 𝔽_p)` is onto because the middle term has vanishing `H¹` and `H²`
(`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_bijective_of_subsingleton`).

## Main results

* `TauCeti.subsingleton_cohomFp_two_of_charP`: `H²(Gal(L/K), 𝔽_p) = 0` for a Galois extension
  `L/K` of characteristic `p` on which `x ↦ x ^ p - x` is surjective.
* `TauCeti.subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP`: `H²(G_K, 𝔽_p) = 0` for a field
  `K` of characteristic `p`.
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

section Galois

variable (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [CharP L p]

/-- `H²(Gal(L/K), 𝔽_p) = 0` on explicit cocycles, for a trivial action of `Gal(L/K)` on `𝔽_p`.
The Artin–Schreier sequence `0 → 𝔽_p → L → L → 0` of discrete modules is short exact, and
`H¹(Gal(L/K), L)` and `H²(Gal(L/K), L)` vanish, so its connecting map
`H¹(Gal(L/K), L) → H²(Gal(L/K), 𝔽_p)` is onto. -/
private theorem subsingleton_H2_zmod_of_charP [DistribMulAction Gal(L/K) (ZMod p)]
    [ContinuousSMul Gal(L/K) (ZMod p)] (htriv : ∀ (σ : Gal(L/K)) (m : ZMod p), σ • m = m)
    (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) :
    Subsingleton (H2 Gal(L/K) (ZMod p)) := by
  -- The prime field `𝔽_p ⊆ L`, fixed by every automorphism.
  let ι : ZMod p →+* L := ZMod.castHom dvd_rfl L
  have hι (σ : Gal(L/K)) (m : ZMod p) : σ (ι m) = ι m :=
    congrArg (· m) (Subsingleton.elim ((σ : L →+* L).comp ι) ι)
  let e := ForcedDiscrete.addEquiv L
  -- The Artin–Schreier map `x ↦ x ^ p - x` on the discrete module `L`.
  let ℘ : ForcedDiscrete L →+ ForcedDiscrete L :=
    { toFun x := e (e.symm x ^ p - e.symm x)
      map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' x y := by rw [map_add, ← pow_sub_self_add_pow_sub_self, map_add] }
  let S : DiscreteShortExact Gal(L/K) (ZMod p) (ForcedDiscrete L) (ForcedDiscrete L) :=
    { incl := e.toAddMonoidHom.comp ι.toAddMonoidHom
      proj := ℘
      incl_equivariant σ m := by
        change e (ι (σ • m)) = σ • e (ι m)
        rw [htriv, ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def, hι]
      proj_equivariant σ x := by
        obtain ⟨y, rfl⟩ := e.surjective x
        change e (e.symm (σ • e y) ^ p - e.symm (σ • e y)) =
          σ • e (e.symm (e y) ^ p - e.symm (e y))
        rw [ForcedDiscrete.smul_addEquiv, ForcedDiscrete.smul_addEquiv, e.symm_apply_apply,
          e.symm_apply_apply, AlgEquiv.smul_def, AlgEquiv.smul_def, map_sub σ, map_pow σ]
      incl_injective := e.injective.comp ι.injective
      proj_surjective x := by
        obtain ⟨y, hy⟩ := hsurj (e.symm x)
        refine ⟨e y, ?_⟩
        change e (e.symm (e y) ^ p - e.symm (e y)) = x
        rw [e.symm_apply_apply, ← e.apply_symm_apply x]
        exact congrArg e hy
      exact x := by
        obtain ⟨y, rfl⟩ := e.surjective x
        change e (e.symm (e y) ^ p - e.symm (e y)) = 0 ↔ ∃ c, e (ι c) = e y
        rw [e.symm_apply_apply, map_eq_zero_iff e e.injective, sub_eq_zero]
        refine ⟨fun hy ↦ ?_, ?_⟩
        · obtain ⟨c, rfl⟩ := ArtinSchreier.exists_zmod_eq_of_pow_eq_self ι y hy
          exact ⟨c, rfl⟩
        · rintro ⟨c, hc⟩
          rw [← e.injective hc, ← map_pow, ZMod.pow_card] }
  have := subsingleton_H1_forcedDiscrete (K := K) (L := L)
  have := subsingleton_H2_forcedDiscrete (K := K) (L := L)
  exact S.explicitDelta1_bijective_of_subsingleton.surjective.subsingleton

/-- **`H²(Gal(L/K), 𝔽_p)` vanishes in characteristic `p`** for a Galois extension `L/K` on which
the Artin–Schreier map `x ↦ x ^ p - x` is surjective, for instance a separable closure. -/
theorem subsingleton_cohomFp_two_of_charP (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) :
    Subsingleton (cohomFp p Gal(L/K) 2) := by
  let := trivialZModAction p Gal(L/K)
  have : ContinuousSMul Gal(L/K) (ZMod p) := ⟨continuous_snd⟩
  have := subsingleton_H2_zmod_of_charP p (K := K) (fun _ _ ↦ rfl) hsurj
  exact (cohomFpAddEquivH2 p _ fun _ _ ↦ rfl).subsingleton

end Galois

variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]

/-- **Witt's theorem**: `H²(G_K, 𝔽_p) = 0` for a field `K` of characteristic `p`. -/
theorem subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP :
    Subsingleton (cohomFp p (Field.absoluteGaloisGroup K) 2) := by
  have : CharP (SeparableClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
  have := subsingleton_cohomFp_two_of_charP p (K := K)
    (IsSepClosed.pow_sub_self_surjective p (SeparableClosure K))
  exact (cohomFpLinearEquiv p (absoluteGaloisGroupRestrictEquiv K) 2).toEquiv.subsingleton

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
