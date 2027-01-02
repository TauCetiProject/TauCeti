/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AbelianVariety.Cohomology.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.AbelianVariety.PullbackMulBy
import TauCeti.AlgebraicGeometry.AbelianVariety.SymmetricTranslate
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Rank
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
import TauCeti.AlgebraicGeometry.Cohomology.SplitVanishing
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Nonvanishing
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.PairingKernel
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Trace

/-!
# The cohomology of an ample line bundle on an abelian variety

Let `A` be an abelian variety over a field `K` and `L` an ample line bundle on `A`. This file proves
that `H^q(A, L) = 0` for every `q > 0` and that `H^0(A, L) ≠ 0`. Hence the Euler characteristic of
`L` is `χ(A, L) = dim_K H^0(A, L) > 0`. There is no assumption on `K`.

## The proofs

By flat base change both statements may be checked over an algebraic closure of `K`.

*Vanishing.* Over an algebraically closed field some translate of `L` is symmetric
(`AbelianVariety.exists_pullback_inv_pullback_mulLeft_eq_of_finite_pairingKernel`), and a
translation, being an isomorphism, does not change the cohomology. So let `[-1]^* L ≅ L`. Choose a
prime `ℓ` invertible in `K` (`2`, or `3` in characteristic `2`). By the theorem of the cube,
multiplication `[ℓ]` pulls the class of `L` back to its `ℓ²`-th power. Multiplication by `ℓ` is an
isogeny of degree `ℓ ^ rank T_ℓ A`, which is invertible in `K`, so the trace of the finite locally
free morphism `[ℓ]` splits `𝒪_A` off `[ℓ]_* 𝒪_A` (`AlgebraicGeometry.Scheme.Hom.traceRetract`). The
cohomology of `L` is then a direct summand of that of `[ℓ]^* L ≅ L^{ℓ²}`. Iterating, it is a direct
summand of the cohomology of `L^{ℓ^{2k}}` for all `k`, which vanishes for `k` large by Serre
vanishing (`InvertibleSheaf.subsingleton_cohomology_of_split_pushforward_of_isAmple`).

*Nonvanishing.* Over an algebraically closed field an ample line bundle has nonzero cohomology in
some degree (`TauCeti.GroupScheme.exists_nontrivial_cohomology_of_finite_pairingKernel`), and the
degree is `0` by the vanishing.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.subsingleton_cohomology_of_isAmple`: an ample line
  bundle on an abelian variety has no higher cohomology.
* `TauCeti.AlgebraicGeometry.AbelianVariety.nontrivial_cohomology_zero_of_isAmple` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.finrank_cohomology_zero_pos_of_isAmple`: it has a
  nonzero global section, so its space of sections has positive dimension.
* `TauCeti.AlgebraicGeometry.AbelianVariety.lengthEulerChar_eq_finrank_cohomology_zero_of_isAmple`:
  its Euler characteristic is the dimension of its space of sections.

## References

* D. Mumford, *Abelian Varieties*, §8, Theorem 1 and its proof, for the symmetric translate and the
  nonvanishing, and §16, The vanishing theorem.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {K : Type u} [Field K]

/-- The case of a symmetric line bundle of `subsingleton_cohomology_of_isAmple`. -/
private lemma subsingleton_cohomology_of_isAmple_of_symmetric (A : AbelianVariety K)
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
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hℓ.pos), ← zpow_natCast, Nat.cast_pow]
    exact pullback_toSchemeHom_mulBy_of_symmetric A hsym ℓ
  have : IsProper A.toOver.hom := A.isProper
  refine InvertibleSheaf.subsingleton_cohomology_of_split_pushforward_of_isAmple L A.toOver.hom g
    (𝟙_ _) split (ℓ ^ 2 - 1) hcube
    (by rw [LineBundleClass.mk_tensorUnit, pullback_one, one_pow]) ?_ q hq
  rw [LineBundleClass.mk_tensorUnit, one_mul]
  exact hL.pow (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hℓ.one_lt))

/-- The case of an algebraically closed field of `subsingleton_cohomology_of_isAmple`. -/
private lemma subsingleton_cohomology_of_isAmple_of_isAlgClosed [IsAlgClosed K]
    (A : AbelianVariety K) {L : InvertibleSheaf A.toScheme} (hL : (LineBundleClass.mk L).IsAmple)
    {q : ℕ} (hq : 0 < q) : Subsingleton (Cohomology L.obj q) := by
  have : Finite (pairingKernel (G := A.toOver) (LineBundleClass.mk L) (𝟙_ _)) :=
    GroupScheme.finite_pairingKernel_of_isRelativelyAmple A.toOver (hL.isRelativelyAmple _) (𝟙 _)
  obtain ⟨b, hb⟩ :=
    A.exists_pullback_inv_pullback_mulLeft_eq_of_finite_pairingKernel (LineBundleClass.mk L)
  rw [← leftTranslation_hom] at hb
  let t := (leftTranslation b).hom.left
  rw [← t.subsingleton_cohomology_pullback_iff_of_isIso, ← InvertibleSheaf.pullback_obj_obj]
  exact A.subsingleton_cohomology_of_isAmple_of_symmetric
    (by simpa only [LineBundleClass.pullback_mk] using hL.pullback t)
    (by simpa only [LineBundleClass.pullback_mk] using hb) hq

/-- **An ample line bundle on an abelian variety has no higher cohomology.** If `L` is an ample line
bundle on an abelian variety `A` over a field, then `H^q(A, L) = 0` for every `q > 0`. -/
theorem subsingleton_cohomology_of_isAmple (A : AbelianVariety K) {L : InvertibleSheaf A.toScheme}
    (hL : (LineBundleClass.mk L).IsAmple) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology L.obj q) := by
  rw [← A.subsingleton_cohomology_pullback_baseChangeπ_iff (AlgebraicClosure K),
    ← InvertibleSheaf.pullback_obj_obj]
  refine subsingleton_cohomology_of_isAmple_of_isAlgClosed _ ?_ hq
  rwa [← LineBundleClass.pullback_mk, isAmple_pullback_baseChangeπ_iff]

/-- **An ample line bundle on an abelian variety has a nonzero global section.** If `L` is an ample
line bundle on an abelian variety `A` over a field, then `H^0(A, L) ≠ 0`. -/
theorem nontrivial_cohomology_zero_of_isAmple (A : AbelianVariety K)
    {L : InvertibleSheaf A.toScheme} (hL : (LineBundleClass.mk L).IsAmple) :
    Nontrivial (Cohomology L.obj 0) := by
  let L' := (InvertibleSheaf.pullback (A.baseChangeπ (AlgebraicClosure K))).obj L
  have hL' : (LineBundleClass.mk L').IsAmple := by
    rwa [← LineBundleClass.pullback_mk, isAmple_pullback_baseChangeπ_iff]
  rw [← not_subsingleton_iff_nontrivial,
    ← A.subsingleton_cohomology_pullback_baseChangeπ_iff (AlgebraicClosure K),
    not_subsingleton_iff_nontrivial, ← InvertibleSheaf.pullback_obj_obj]
  have : Finite (pairingKernel (G := (A.baseChange (AlgebraicClosure K)).toOver)
      (LineBundleClass.mk L') (𝟙_ _)) :=
    GroupScheme.finite_pairingKernel_of_isRelativelyAmple _ (hL'.isRelativelyAmple _) (𝟙 _)
  -- Some cohomology group is nonzero, and those in positive degree vanish.
  obtain ⟨n, hn⟩ := GroupScheme.exists_nontrivial_cohomology_of_finite_pairingKernel L'
  obtain rfl | hn₀ := n.eq_zero_or_pos
  · exact hn
  · exact absurd (subsingleton_cohomology_of_isAmple _ hL' hn₀) (not_subsingleton _)

/-- **The dimension of the space of sections of an ample line bundle on an abelian variety is
positive**: `0 < dim_K H^0(A, L)`. -/
theorem finrank_cohomology_zero_pos_of_isAmple (A : AbelianVariety K)
    {L : InvertibleSheaf A.toScheme} (hL : (LineBundleClass.mk L).IsAmple) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    0 < Module.finrank K (Cohomology L.obj 0) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have := finite_cohomology_of_isProper K L.obj 0
  have := A.nontrivial_cohomology_zero_of_isAmple hL
  exact Module.finrank_pos

/-- **The Euler characteristic of an ample line bundle on an abelian variety is the dimension of its
space of sections**: `χ(A, L) = dim_K H^0(A, L)`. -/
theorem lengthEulerChar_eq_finrank_cohomology_zero_of_isAmple (A : AbelianVariety K)
    {L : InvertibleSheaf A.toScheme} (hL : (LineBundleClass.mk L).IsAmple) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    lengthEulerChar K L.obj = Module.finrank K (Cohomology L.obj 0) :=
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  lengthEulerChar_eq_finrank_cohomology_zero K L.obj fun _ hi ↦
    A.subsingleton_cohomology_of_isAmple hL hi

end TauCeti.AlgebraicGeometry.AbelianVariety
