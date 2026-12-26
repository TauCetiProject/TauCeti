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
import TauCeti.FieldTheory.ArtinSchreier.Basic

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

The argument is run on explicit cocycles, and only uses that `x ↦ x ^ p - x` is surjective on the
Galois extension `L/K` in question, as it is on a separable closure. Let `z` be a continuous
`2`-cocycle of `Gal(L/K)` with values in `𝔽_p`. Read in `L`, it is the coboundary of a continuous
`b : Gal(L/K) → L`. Applying `x ↦ x ^ p - x`, which kills `𝔽_p`, makes `σ ↦ b σ ^ p - b σ` a
`1`-cocycle, hence `σ x - x` for some `x : L`. If `y ^ p - y = x`, then `σ ↦ b σ - (σ y - y)`
takes values in `𝔽_p`, and it is a continuous `𝔽_p`-valued primitive of `z`.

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

/-- **The Artin–Schreier correction.** Let `x ↦ x ^ p - x` be surjective on `L`. A locally constant
`b : Gal(L/K) → L` whose coboundary `(g, h) ↦ g (b h) - b (g h) + b g` takes values in the prime
field, the roots of `X ^ p - X`, differs from a prime-field-valued cochain by the coboundary
`σ ↦ σ y - y` of some `y : L`. The Artin–Schreier image of `b` is a `1`-cocycle, hence
`σ ↦ σ x - x` by the additive Hilbert 90, and `y ^ p - y = x` does it. -/
private theorem exists_forall_pow_sub_d0_eq (hsurj : Function.Surjective fun x : L ↦ x ^ p - x)
    {b : Gal(L/K) → L} (hb : IsLocallyConstant b)
    (hd : ∀ g h : Gal(L/K), (g (b h) - b (g * h) + b g) ^ p = g (b h) - b (g * h) + b g) :
    ∃ y : L, ∀ σ : Gal(L/K), (b σ - (σ y - y)) ^ p = b σ - (σ y - y) := by
  have hcocycle : IsCocycle₁ fun σ ↦ b σ ^ p - b σ := fun g h ↦ by
    have hp := hd g h
    rw [add_pow_char, sub_pow_char] at hp
    simp only [AlgEquiv.smul_def, map_sub, map_pow]
    linear_combination (-1 : L) * hp
  obtain ⟨x, hx⟩ := isCoboundary₁_of_isCocycle₁_of_isLocallyConstant hcocycle
    (hb.comp fun m ↦ m ^ p - m)
  obtain ⟨y, hy⟩ := hsurj x
  refine ⟨y, fun σ ↦ ?_⟩
  have hσ : σ y ^ p - σ y = σ x := by rw [← map_pow, ← map_sub, ← hy]
  have hxσ := hx σ
  rw [AlgEquiv.smul_def] at hxσ
  rw [sub_pow_char, sub_pow_char]
  linear_combination -hσ - hxσ + hy

/-- `H²(Gal(L/K), 𝔽_p) = 0` on explicit cocycles, for a trivial action of `Gal(L/K)` on `𝔽_p`.
The cocycle read in the discrete module `L` is the coboundary of a continuous `b`, which
`exists_forall_pow_sub_d0_eq` corrects to a continuous primitive with values in `𝔽_p`. -/
private theorem subsingleton_H2_zmod_of_charP [DistribMulAction Gal(L/K) (ZMod p)]
    [ContinuousSMul Gal(L/K) (ZMod p)] (htriv : ∀ (σ : Gal(L/K)) (m : ZMod p), σ • m = m)
    (hsurj : Function.Surjective fun x : L ↦ x ^ p - x) :
    Subsingleton (H2 Gal(L/K) (ZMod p)) := by
  -- The prime field `𝔽_p ⊆ L`, fixed by every automorphism, and the same inclusion into the
  -- discrete module `L`.
  let ι : ZMod p →+* L := ZMod.castHom dvd_rfl L
  have hι (σ : Gal(L/K)) (m : ZMod p) : σ (ι m) = ι m :=
    congrArg (· m) (Subsingleton.elim ((σ : L →+* L).comp ι) ι)
  let φ : ZMod p →+ ForcedDiscrete L :=
    (ForcedDiscrete.addEquiv L).toAddMonoidHom.comp ι.toAddMonoidHom
  have hφ_apply (m : ZMod p) : φ m = ForcedDiscrete.addEquiv L (ι m) := rfl
  have hφ (σ : Gal(L/K)) (m : ZMod p) : φ (σ • m) = σ • φ m := by
    rw [hφ_apply, hφ_apply, htriv, ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def, hι]
  have hφinj : Function.Injective φ := (ForcedDiscrete.addEquiv L).injective.comp ι.injective
  have := subsingleton_H2_forcedDiscrete (K := K) (L := L)
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  induction z using QuotientAddGroup.induction_on with
  | H z₀ =>
    obtain ⟨z, hzmem⟩ := z₀
    obtain ⟨hzc, hz⟩ := mem_Z2_iff.1 hzmem
    -- Read in the discrete module `L`, the cocycle `z` is the coboundary of a continuous `b`.
    have hz' : (fun q ↦ φ (z q)) ∈ Z2 Gal(L/K) (ForcedDiscrete L) :=
      mem_Z2_iff.2 ⟨continuous_of_discreteTopology.comp hzc, fun g h j ↦ by
        simp only [← hφ, ← map_add, hz g h j]⟩
    obtain ⟨b, hbc, hb⟩ :=
      mem_B2_iff.1 (H2pi_eq_zero_iff.1 (Subsingleton.elim (H2pi _ _ ⟨_, hz'⟩) 0))
    let b₀ : Gal(L/K) → L := fun σ ↦ (ForcedDiscrete.addEquiv L).symm (b σ)
    have hb₀ (g h : Gal(L/K)) : g (b₀ h) - b₀ (g * h) + b₀ g = ι (z (g, h)) := by
      have key := congrFun hb (g, h)
      rw [d1_apply, ← (ForcedDiscrete.addEquiv L).apply_symm_apply (b h),
        ForcedDiscrete.smul_addEquiv] at key
      exact (ForcedDiscrete.addEquiv L).injective (by simpa [b₀, hφ_apply] using key)
    -- Correcting `b` by the coboundary of some `y` gives values in the prime field.
    obtain ⟨y, hy⟩ := exists_forall_pow_sub_d0_eq p hsurj (b := b₀)
      (((IsLocallyConstant.iff_continuous b).2 hbc).comp (ForcedDiscrete.addEquiv L).symm)
      fun g h ↦ by rw [hb₀, ← map_pow, ZMod.pow_card]
    choose c hc using fun σ ↦ ArtinSchreier.exists_zmod_eq_of_pow_eq_self ι _ (hy σ)
    have hφc (σ : Gal(L/K)) :
        φ (c σ) = b σ - d0 Gal(L/K) (ForcedDiscrete L) (ForcedDiscrete.addEquiv L y) σ := by
      rw [d0_apply, ForcedDiscrete.smul_addEquiv, ← map_sub,
        ← (ForcedDiscrete.addEquiv L).apply_symm_apply (b σ), ← map_sub, hφ_apply, hc,
        AlgEquiv.smul_def]
    refine H2pi_eq_zero_iff.2 (mem_B2_iff'.2 ⟨c, continuous_of_injective_comp hφinj ?_,
      fun g h ↦ hφinj ?_⟩)
    · simp only [hφc]
      exact hbc.sub (continuous_d0_apply _)
    · rw [htriv, hφ_apply, hφ_apply]
      congr 1
      rw [map_add, map_sub, ← hι g (c h), hc, hc, hc, ← hb₀ g h, map_sub, map_sub,
        AlgEquiv.mul_apply]
      ring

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
  have := subsingleton_cohomFp_two_of_charP p (K := K) (L := SeparableClosure K) fun a ↦ by
    obtain ⟨x, hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p
      (1 : SeparableClosure K) (-1) (-a) dvd_rfl (Fact.out : p.Prime).two_le
      (neg_ne_zero.mpr one_ne_zero)
    exact ⟨x, by linear_combination hx⟩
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
