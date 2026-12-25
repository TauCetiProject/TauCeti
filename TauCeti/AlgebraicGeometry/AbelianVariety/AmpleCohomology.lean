/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Rank
import TauCeti.AlgebraicGeometry.Cohomology.SplitVanishing
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Trace
import TauCeti.Data.Int.MulPred

/-!
# Vanishing of the higher cohomology of a symmetric ample line bundle on an abelian variety

Let `A` be an abelian variety over a field `K` and `L` an ample line bundle on `A` which is
symmetric, `[-1]^* L ≅ L`. Then `H^q(A, L) = 0` for every `q > 0`, in every characteristic of `K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.subsingleton_cohomology_of_isAmple_of_symmetric`).

The proof follows the argument by multiplication pullback, trace and Serre vanishing. Choose a
prime `ℓ` invertible in `K` (`2`, or `3` in characteristic `2`). By the theorem of the cube,
multiplication `[ℓ]` pulls the symmetric class of `L` back to its `ℓ²`-th power. Multiplication by
`ℓ` is an isogeny of degree `ℓ ^ rank T_ℓ A`, which is invertible in `K`, so the trace of the finite
locally free morphism `[ℓ]` splits `𝒪_A` off `[ℓ]_* 𝒪_A`
(`AlgebraicGeometry.Scheme.Hom.traceRetract`). The cohomology of `L` is then a direct summand of
that of `L ⊗ L^{(ℓ² - 1)n}` for all `n`, which vanishes for `n` large by Serre vanishing
(`InvertibleSheaf.subsingleton_cohomology_of_split_pushforward_of_isAmple`).

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.subsingleton_cohomology_of_isAmple_of_symmetric`:
  a symmetric ample line bundle on an abelian variety has no higher cohomology.

## References

* D. Mumford, *Abelian Varieties*, §16, The vanishing theorem.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {K : Type u} [Field K]

/-- **A symmetric ample line bundle on an abelian variety has no higher cohomology.** If `L` is
ample and `[-1]^* L ≅ L`, then `H^q(A, L) = 0` for every `q > 0`, over every field. -/
theorem subsingleton_cohomology_of_isAmple_of_symmetric (A : AbelianVariety K)
    {L : InvertibleSheaf A.toScheme} (hL : (LineBundleClass.mk L).IsAmple)
    (hsym : pullback ι[A.toOver].left (LineBundleClass.mk L) = LineBundleClass.mk L)
    {q : ℕ} (hq : 0 < q) : Subsingleton (Cohomology L.obj q) := by
  obtain ⟨ℓ, hℓ, hℓK⟩ := exists_prime_natCast_ne_zero K
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let g := Hom.toSchemeHom (mulBy A ℓ)
  have hg : IsIsogeny (mulBy A ℓ) := isIsogeny_mulBy A (by exact_mod_cast hℓ.ne_zero)
  have := hg.isFinite
  have := hg.flat
  -- The degree `ℓ ^ rank T_ℓ A` of `[ℓ]` is invertible on `A`, so the trace of `[ℓ]` splits.
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have hunit : IsUnit ((deg (mulBy A ℓ) : ℕ) : Γ(A.toScheme, ⊤)) := by
    rw [← pow_finrank_tateModule A hℓK, Nat.cast_pow,
      ← map_natCast (Scheme.Modules.baseRingToGlobalSections (X := A.toScheme) K)]
    exact ((IsUnit.mk0 _ hℓK).map _).pow _
  let split := g.traceRetract (fun y ↦ (deg_eq_finrank hg y).symm) hunit
  -- By the theorem of the cube, `[ℓ]` pulls the symmetric class of `L` back to its `ℓ²`-th power.
  have hcube : pullback g (LineBundleClass.mk L) = LineBundleClass.mk L ^ (ℓ ^ 2 - 1 + 1) := by
    have hu : pullback η[A.toOver].left (LineBundleClass.mk L) = 1 :=
      Subsingleton.elim (α := LineBundleClass (Spec (.of K))) _ _
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hℓ.pos), ← zpow_natCast, Nat.cast_pow]
    change pullback (Hom.toSchemeHom (mulBy A (ℓ : ℤ))) _ = _
    rw [Hom.toSchemeHom, mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id,
      pullback_zpow_id_left_of_cubeClass_eq_one (cubeClass_eq_one _), pullback_one_point hu,
      one_zpow, _root_.mul_one, hsym, ← zpow_add,
      Int.mul_add_one_ediv_two_add_mul_sub_one_ediv_two]
  have : IsProper A.toOver.hom := A.isProper
  refine InvertibleSheaf.subsingleton_cohomology_of_split_pushforward_of_isAmple L A.toOver.hom g
    (𝟙_ _) split (ℓ ^ 2 - 1) hcube
    (by rw [LineBundleClass.mk_tensorUnit, pullback_one, one_pow]) ?_ q hq
  rw [LineBundleClass.mk_tensorUnit, one_mul]
  exact hL.pow (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hℓ.one_lt))

end TauCeti.AlgebraicGeometry.AbelianVariety
