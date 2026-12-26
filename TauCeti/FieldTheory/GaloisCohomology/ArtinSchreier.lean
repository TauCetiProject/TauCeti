/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
import Mathlib.FieldTheory.Separable
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact

/-!
# The Artin–Schreier exact sequence in Galois cohomology

For a field `K` of prime characteristic `p` with separable closure `Kˢ`, the Artin–Schreier map
`x ↦ x ^ p - x` is an additive, Galois-equivariant surjection `Kˢ → Kˢ` whose kernel is the
prime field `ℤ/p`. Viewing `Kˢ` with the discrete topology (`TauCeti.ForcedDiscrete`), this yields
the short exact sequence of discrete `G_K`-modules

```text
0 → ℤ/p → Kˢ → Kˢ → 0
```

(`TauCeti.artinSchreierShortExact`). Because `H¹(G_K, Kˢ) = 0` and `H²(G_K, Kˢ) = 0` by the additive
Hilbert 90, the long exact sequence immediately gives the vanishing of `H²(G_K, ℤ/p)` for any
field `K` of characteristic `p` (`TauCeti.subsingleton_H2_zmod_of_charP`).

## Main definitions

* `TauCeti.artinSchreierShortExact`: the Artin–Schreier short exact sequence of discrete
  `G_K`-modules.

## Main results

* `TauCeti.subsingleton_H2_zmod_of_charP`: **`H²(G_K, ℤ/p) = 0`** for every field `K` of prime
  characteristic `p` and trivial `G_K`-action on `ℤ/p`.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. II, §2.2, Proposition 3.
* H. Koch, *Galois Theory of p-Extensions*, Theorem 9.1.
-/

public section

open Polynomial

namespace TauCeti

open ContCohomology

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
  [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
  [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p)]

private theorem artinSchreier_exists_root {F : Type*} [Field F] [IsSepClosed F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (a : F) : ∃ y : F, y ^ p - y = a := by
  have hsep : (X ^ p - X - C a : F[X]).Separable := by
    simpa [sub_eq_add_neg] using
      separable_C_mul_X_pow_add_C_mul_X_add_C' p p (1 : F) (-1) (-a) dvd_rfl (by simp)
  have hdeg : (X ^ p - X - C a : F[X]).degree ≠ 0 := by
    rw [degree_eq_natDegree (monic_X_pow_sub_X_sub_C a (Fact.out : p.Prime).one_lt).ne_zero,
      natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root _ hdeg hsep
  exact ⟨y, sub_eq_zero.1 (by simpa [eval_sub, eval_pow, eval_X, eval_C] using hy)⟩

/-- **The Artin–Schreier short exact sequence** `0 → ℤ/p → Kˢ → Kˢ → 0` of discrete `G_K`-modules
for a field `K` of prime characteristic `p` and trivial `G_K`-action on `ℤ/p`. -/
noncomputable def artinSchreierShortExact
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : ZMod p), g • x = x) :
    DiscreteShortExact (AbsoluteGaloisGroup K) (ZMod p)
      (ForcedDiscrete (SeparableClosure K)) (ForcedDiscrete (SeparableClosure K)) := by
  haveI : CharP (SeparableClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
  let ι : ZMod p →+ SeparableClosure K := (ZMod.castHom dvd_rfl (SeparableClosure K)).toAddMonoidHom
  let ℘ : SeparableClosure K →+ SeparableClosure K :=
    { toFun := fun x ↦ x ^ p - x
      map_zero' := by simp [(Fact.out : p.Prime).ne_zero]
      map_add' := fun x y ↦ by rw [add_pow_char]; abel }
  let e := ForcedDiscrete.addEquiv (SeparableClosure K)
  refine
    { incl := e.toAddMonoidHom.comp ι
      proj := e.toAddMonoidHom.comp (℘.comp e.symm.toAddMonoidHom)
      incl_equivariant := fun g x ↦ by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, htriv]
        rw [ForcedDiscrete.smul_addEquiv]
        refine congrArg e ?_
        have hhom : g.toRingHom.comp (ZMod.castHom dvd_rfl (SeparableClosure K)) =
            ZMod.castHom dvd_rfl (SeparableClosure K) := Subsingleton.elim _ _
        exact (DFunLike.congr_fun hhom x).symm
      proj_equivariant := fun g x ↦ by
        obtain ⟨y, rfl⟩ := e.surjective x
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply]
        rw [ForcedDiscrete.smul_addEquiv, AddEquiv.symm_apply_apply, ForcedDiscrete.smul_addEquiv]
        exact congrArg e (by simp [℘, AlgEquiv.smul_def, map_sub, map_pow])
      incl_injective := e.injective.comp (ZMod.castHom dvd_rfl (SeparableClosure K)).injective
      proj_surjective := fun z ↦ by
        obtain ⟨a, rfl⟩ := e.surjective z
        obtain ⟨y, hy⟩ := artinSchreier_exists_root p a
        exact ⟨e y, by simpa [℘] using congrArg e hy⟩
      exact := fun z ↦ by
        obtain ⟨y, rfl⟩ := e.surjective z
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply, map_eq_zero_iff _ e.injective, Set.mem_range,
          e.injective.eq_iff, ℘, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_eq_zero, ι]
        refine ⟨fun hy ↦ TauCeti.ArtinSchreier.exists_zmod_eq_of_pow_eq_self
          (ZMod.castHom dvd_rfl (SeparableClosure K)) y hy, ?_⟩
        rintro ⟨c, rfl⟩
        change (ZMod.castHom dvd_rfl (SeparableClosure K) c) ^ p =
          ZMod.castHom dvd_rfl (SeparableClosure K) c
        rw [← map_pow, ZMod.pow_card] }

/-- **`H²(G_K, ℤ/p) = 0` in characteristic `p`.** For any field `K` of prime characteristic `p`
and trivial `G_K`-action on `ℤ/p`, the explicit second continuous cohomology vanishes: by the
Artin–Schreier exact sequence `0 → ℤ/p → Kˢ → Kˢ → 0`, it is trapped between `H¹(G_K, Kˢ)` and
`H²(G_K, Kˢ)`, both of which vanish by the additive Hilbert 90. -/
theorem subsingleton_H2_zmod_of_charP
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : ZMod p), g • x = x) :
    Subsingleton (H2 (AbsoluteGaloisGroup K) (ZMod p)) := by
  let S := artinSchreierShortExact K p htriv
  have hrange : (S.explicitDelta1).range = (explicitCoeff2 (AbsoluteGaloisGroup K) (ZMod p)
      S.inclDistribMulActionHom continuous_of_discreteTopology).ker := S.explicitLongExact_H2A
  have hinj : Function.Injective (explicitCoeff2 (AbsoluteGaloisGroup K) (ZMod p)
      S.inclDistribMulActionHom continuous_of_discreteTopology) := by
    rw [← AddMonoidHom.ker_eq_bot_iff, ← hrange]
    exact eq_bot_iff.2 fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, Subsingleton.elim x 0, map_zero]; rfl
  exact hinj.subsingleton

end TauCeti
