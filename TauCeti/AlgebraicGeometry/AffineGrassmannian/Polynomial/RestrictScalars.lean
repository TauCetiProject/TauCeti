/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Polynomial.SchubertClosure
public import TauCeti.RingTheory.AffineGrassmannian.Polynomial.RestrictScalars

/-!
# Restriction of scalars for polynomial Schubert closures

Let `R` be a commutative ring and let `q ∈ R[X]`. Let `a (k, l)`, for `k` in a finite type `κ` and
`l < e`, and `b k` be points of the affine line over `R` such that
`q - b k = ∏ l, (X - a (k, l))` for all `k`. So the map `X ↦ q` of affine lines sends the points
`a (k, l)` to `b k`, and a lattice of rank `n` over `R[X]` becomes a lattice of rank `n e` when
`R[X]` acts on it through `X ↦ q`.

Let `ν (k, l) ∈ ℤⁿ` be coweights of `GLₙ`, and let `restrictScalarsCoweight ν k ∈ ℤ^(n e)` consist
of the entries of the coweights `ν (k, l)` for `l < e`. This file proves that restriction of scalars
defines a closed immersion of the polynomial Schubert closure of `ν` at the points `a`, for `GLₙ`,
into the polynomial Schubert closure of `restrictScalarsCoweight ν` at the points `b`, for
`GL_{n e}`. The assumption is that the differences `a x - a y` for `x ≠ y` are not zero divisors in
`R`. For instance, `R` may be a domain and `a` injective. The points may still collide modulo a
prime of `R`.

When `κ` has one element, `R` is the ring of integers of a splitting field of a totally ramified
extension `K / F` of degree `e`, the `a l` are the conjugates of a uniformizer of `K` with
Eisenstein polynomial `E`, and `b` is a uniformizer of `F`, the substitution is `q = E + b`. This is
the substitution that relates the local models of `Res_{K/F} GLₙ` and `GL_{n e}` in the work of
Kisin, Pappas and Zhou. Here both sides are the polynomial Schubert closures over `R`. Their
identification with local models is not proved.

## The proof

The two closures lie in Grassmannians of windows that are isomorphic through
`TauCeti.AffineGrassmannian.restrictScalarsWindowEquiv`. When the differences of the points `a x`
are invertible, the diagonal lattices of the two sides correspond under some isomorphism of windows
that is linear along `X ↦ q`. Every jet of `GLₙ` over the window ring of the points `a` is linear
over the window ring of the points `b`, so orbits are mapped into orbits. In general the polynomial
Schubert closures are the schematic closures of those over the total ring of fractions of `R`, where
the differences are invertible.

## Main declarations

* `TauCeti.AffineGrassmannian.restrictScalarsGrassmannianIso`: the isomorphism between the
  Grassmannians of the windows.
* `TauCeti.AffineGrassmannian.polynomialSchubertClosureRestrictScalars`: the morphism of polynomial
  Schubert closures, a closed immersion by
  `TauCeti.AffineGrassmannian.isClosedImmersion_polynomialSchubertClosureRestrictScalars`.
* `TauCeti.AffineGrassmannian.polynomialSchubertClosureRestrictScalars_comp_baseChange`: its
  compatibility with a change of the base ring.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §3.3.18 and Proposition 3.3.20.
* B. Levin, *Local models for Weil-restricted groups*, Compositio Math. 152 (2016), §4.2.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Module.Grassmannian Polynomial
open scoped TensorProduct nonZeroDivisors

namespace TauCeti.AffineGrassmannian

variable {R : Type u} [CommRing R] {κ : Type*} [Fintype κ] {e n : ℕ} {a : κ × Fin e → R}
  {b : κ → R} {q : R[X]} (hq : ∀ k, q - C (b k) = ∏ l, (X - C (a (k, l)))) {N : ℕ}
  {ν : κ × Fin e → Fin n → ℤ} (hν : ∀ i j, |ν i j| ≤ N)

section Iso

variable (N ν) in
/-- **The Grassmannian of the window under restriction of scalars.** The isomorphism from the
Grassmannian of the window `(R[X] ⧸ S_a²)ⁿ` to that of `(R[X] ⧸ S_b²)^(n e)` given by the inverse of
`restrictScalarsWindowEquiv`. The ranks of the quotients agree by
`splitRank_restrictScalarsCoweight`. -/
noncomputable def restrictScalarsGrassmannianIso :
    scheme R (Fin n → SplitWindowRing a N) (splitRank N ν) ≅
      scheme R (Fin (n * e) → SplitWindowRing b N) (splitRank N (restrictScalarsCoweight ν)) :=
  schemeIsoOfLinearEquiv _ (restrictScalarsWindowEquiv n N hq).symm ≪≫
    eqToIso (congrArg (scheme R _) (splitRank_restrictScalarsCoweight N ν).symm)

/-- The isomorphism `restrictScalarsGrassmannianIso` sends the point classifying `W` to the point
classifying the submodule `W'` that corresponds to `W` under the base change of
`restrictScalarsWindowEquiv`. -/
theorem toSchemeHom_comp_restrictScalarsGrassmannianIso_hom {A : Type u} [CommRing A] [Algebra R A]
    (W : G(splitRank N ν, A ⊗[R] (Fin n → SplitWindowRing a N); A))
    (W' : G(splitRank N (restrictScalarsCoweight ν),
      A ⊗[R] (Fin (n * e) → SplitWindowRing b N); A))
    (h : W'.toSubmodule.map ((restrictScalarsWindowEquiv n N hq).baseChange R A _ _).toLinearMap =
      W.toSubmodule) :
    toSchemeHom W ≫ (restrictScalarsGrassmannianIso hq N ν).hom = toSchemeHom W' := by
  -- the ranks are equal, but not by definition
  have key {M : Type u} [AddCommGroup M] [Module R M] {k k' : ℕ} (hk : k = k')
      (P : G(k, A ⊗[R] M; A)) (P' : G(k', A ⊗[R] M; A)) (hP : P.toSubmodule = P'.toSubmodule) :
      toSchemeHom P ≫ eqToHom (congrArg (scheme R M) hk) = toSchemeHom P' := by
    subst hk
    rw [eqToHom_refl, Category.comp_id, Module.Grassmannian.ext hP]
  rw [restrictScalarsGrassmannianIso, Iso.trans_hom, eqToIso.hom,
    toSchemeHom_comp_schemeIsoOfLinearEquiv_hom_assoc]
  refine key (splitRank_restrictScalarsCoweight N ν).symm _ _ ?_
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, LinearEquiv.baseChange_symm]
  exact (Submodule.map_symm_eq_iff _).2 h

/-- The isomorphism `restrictScalarsGrassmannianIso` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem restrictScalarsGrassmannianIso_hom_toSpec :
    (restrictScalarsGrassmannianIso hq N ν).hom ≫ toSpec R _ _ = toSpec R _ _ := by
  have h {M : Type u} [AddCommGroup M] [Module R M] {k k' : ℕ} (hk : k = k') :
      eqToHom (congrArg (scheme R M) hk) ≫ toSpec R M k' = toSpec R M k := by
    subst hk; simp
  simp [restrictScalarsGrassmannianIso, h]

section BaseChange

variable (R' : Type u) [CommRing R'] [Algebra R R']

attribute [local instance] splitWindowAlgebra isScalarTower_splitWindowRing
  isPushout_splitWindowRing

/-- The isomorphism `restrictScalarsGrassmannianIso` is compatible with a change of the base ring
`R`. -/
@[reassoc]
theorem restrictScalarsGrassmannianIso_hom_comp_grassmannianSchemeHom :
    (restrictScalarsGrassmannianIso (map_sub_C_eq_prod_X_sub_C hq R') N ν).hom ≫
        (Algebra.IsPushout.isBaseChange_compLeft R (SplitWindowRing b N) R'
          (SplitWindowRing (algebraMap R R' ∘ b) N) (Fin (n * e))).grassmannianSchemeHom _ =
      (Algebra.IsPushout.isBaseChange_compLeft R (SplitWindowRing a N) R'
          (SplitWindowRing (algebraMap R R' ∘ a) N) (Fin n)).grassmannianSchemeHom _ ≫
        (restrictScalarsGrassmannianIso hq N ν).hom := by
  -- the ranks are equal, but not by definition
  have key {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
      [Module R' M'] [IsScalarTower R R' M'] {f : M →ₗ[R] M'} (hf : IsBaseChange R' f) {k k' : ℕ}
      (hk : k = k') : eqToHom (congrArg (scheme R' M') hk) ≫ hf.grassmannianSchemeHom k' =
        hf.grassmannianSchemeHom k ≫ eqToHom (congrArg (scheme R M) hk) := by
    subst hk
    simp
  simp only [restrictScalarsGrassmannianIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [key _ (splitRank_restrictScalarsCoweight N ν).symm, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (IsBaseChange.grassmannianSchemeHom_comp_schemeIsoOfLinearEquiv_hom _ _
    (restrictScalarsWindowEquiv n N hq).symm
      (restrictScalarsWindowEquiv n N (map_sub_C_eq_prod_X_sub_C hq R')).symm fun m ↦ ?_).symm
  obtain ⟨t, rfl⟩ := (restrictScalarsWindowEquiv n N hq).surjective m
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply]
  exact restrictScalarsWindowEquiv_algebraMap_comp hq R' t

end BaseChange

end Iso

section Closure

attribute [local instance] Algebra.WeilRestriction.generalLinearStandardComodule

/-- When the differences of the points `a` are invertible, the polynomial Schubert closure of `ν` is
mapped into that of `restrictScalarsCoweight ν`. -/
private theorem exists_comp_ι_of_isUnit (ha : Pairwise fun x y ↦ IsUnit (a x - a y)) :
    ∃ r : polynomialSchubertClosure a hν ⟶
        polynomialSchubertClosure b (abs_restrictScalarsCoweight_le hν),
      r ≫ polynomialSchubertClosureι b (abs_restrictScalarsCoweight_le hν) =
        polynomialSchubertClosureι a hν ≫ (restrictScalarsGrassmannianIso hq N ν).hom := by
  obtain ⟨θ, hθ, hW⟩ := exists_linearEquiv_map_splitWindowPoint hq ha hν
  -- the ranks are equal, but not by definition
  have key {k : ℕ} (hk : splitRank N ν = k)
      (W₀ : G(k, Fin (n * e) → SplitWindowRing b N; R))
      (hW₀ : ∀ t ∈ W₀.toSubmodule, θ t ∈ (splitWindowPoint a hν).toSubmodule) :
      ∃ p, Comodule.grassmannianOrbitMap (SplitJetAlgebra n a N) (splitWindowPoint a hν) ≫
          (schemeIsoOfLinearEquiv _ (restrictScalarsWindowEquiv n N hq).symm).hom ≫
            eqToHom (congrArg (scheme R _) hk) =
        p ≫ Comodule.grassmannianOrbitMap (SplitJetAlgebra (n * e) b N) W₀ := by
    subst hk
    simpa using Algebra.WeilRestriction.exists_grassmannianOrbitMap_comp_schemeIsoOfLinearEquiv_eq
      (restrictScalarsWindowRingHom N hq) _ θ (restrictScalarsWindowEquiv_smul hq) hθ hW₀
  obtain ⟨p, hp⟩ := key (splitRank_restrictScalarsCoweight N ν).symm _ hW
  have h : (polynomialSchubertClosureι b (abs_restrictScalarsCoweight_le hν)).ker ≤
      (polynomialSchubertClosureι a hν ≫ (restrictScalarsGrassmannianIso hq N ν).hom).ker := by
    rw [Comodule.ker_grassmannianOrbitClosureι, Scheme.Hom.ker_imageι_comp,
      restrictScalarsGrassmannianIso, Iso.trans_hom, eqToIso.hom, hp]
    exact Scheme.Hom.le_ker_comp _ _
  exact ⟨_, IsClosedImmersion.lift_fac _ _ h⟩

variable (ha : Pairwise fun x y ↦ a x - a y ∈ R⁰)

include ha in
/-- The case of invertible differences, over the total ring of fractions of `R`, gives the general
case, since the closures are the schematic closures of those over the total ring of fractions. -/
private theorem ker_polynomialSchubertClosureι_le :
    (polynomialSchubertClosureι b (abs_restrictScalarsCoweight_le hν)).ker ≤
      (polynomialSchubertClosureι a hν ≫ (restrictScalarsGrassmannianIso hq N ν).hom).ker := by
  let K := FractionRing R
  obtain ⟨r, hr⟩ := exists_comp_ι_of_isUnit (map_sub_C_eq_prod_X_sub_C hq K) hν fun x y hxy ↦ by
    simpa using IsLocalization.map_units K ⟨_, ha hxy⟩
  rw [← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant
      (polynomialSchubertClosureBaseChange a hν K),
    polynomialSchubertClosureBaseChange_comp_ι_assoc,
    ← restrictScalarsGrassmannianIso_hom_comp_grassmannianSchemeHom hq K, ← reassoc_of% hr,
    ← polynomialSchubertClosureBaseChange_comp_ι, ← Category.assoc]
  exact Scheme.Hom.le_ker_comp _ _

/-- **Restriction of scalars for polynomial Schubert closures.** Let `q - b k = ∏ l, (X - a (k, l))`
for all `k`, and suppose that the differences `a x - a y` for `x ≠ y` are not zero divisors. The
morphism from the polynomial Schubert closure of the coweights `ν` of `GLₙ` at the points `a` to
that of the coweights `restrictScalarsCoweight ν` of `GL_{n e}` at the points `b` that regards a
lattice over `R[X]` as a lattice over `R[X]` through `X ↦ q`. It is the restriction of
`restrictScalarsGrassmannianIso`. -/
noncomputable def polynomialSchubertClosureRestrictScalars :
    polynomialSchubertClosure a hν ⟶
      polynomialSchubertClosure b (abs_restrictScalarsCoweight_le hν) :=
  IsClosedImmersion.lift (polynomialSchubertClosureι b (abs_restrictScalarsCoweight_le hν))
    (polynomialSchubertClosureι a hν ≫ (restrictScalarsGrassmannianIso hq N ν).hom)
    (ker_polynomialSchubertClosureι_le hq hν ha)

/-- The morphism of polynomial Schubert closures is the restriction of the isomorphism between the
Grassmannians of the windows. -/
@[reassoc (attr := simp)]
theorem polynomialSchubertClosureRestrictScalars_comp_ι :
    polynomialSchubertClosureRestrictScalars hq hν ha ≫
        polynomialSchubertClosureι b (abs_restrictScalarsCoweight_le hν) =
      polynomialSchubertClosureι a hν ≫ (restrictScalarsGrassmannianIso hq N ν).hom :=
  IsClosedImmersion.lift_fac _ _ _

/-- The morphism of polynomial Schubert closures lies over `Spec R`. -/
@[reassoc]
theorem polynomialSchubertClosureRestrictScalars_toSpec :
    polynomialSchubertClosureRestrictScalars hq hν ha ≫
        polynomialSchubertClosureToSpec b (abs_restrictScalarsCoweight_le hν) =
      polynomialSchubertClosureToSpec a hν := by
  rw [polynomialSchubertClosureRestrictScalars_comp_ι_assoc,
    restrictScalarsGrassmannianIso_hom_toSpec]

/-- **Restriction of scalars is a closed immersion** of polynomial Schubert closures. -/
instance isClosedImmersion_polynomialSchubertClosureRestrictScalars :
    IsClosedImmersion (polynomialSchubertClosureRestrictScalars hq hν ha) := by
  have : IsClosedImmersion (polynomialSchubertClosureRestrictScalars hq hν ha ≫
      polynomialSchubertClosureι b (abs_restrictScalarsCoweight_le hν)) := by
    rw [polynomialSchubertClosureRestrictScalars_comp_ι]
    infer_instance
  exact .of_comp _ (polynomialSchubertClosureι b (abs_restrictScalarsCoweight_le hν))

/-- The morphism of polynomial Schubert closures is compatible with a change of the base ring
`R`. -/
@[reassoc]
theorem polynomialSchubertClosureRestrictScalars_comp_baseChange (R' : Type u) [CommRing R']
    [Algebra R R']
    (ha' : Pairwise fun x y ↦ (algebraMap R R' ∘ a) x - (algebraMap R R' ∘ a) y ∈ R'⁰) :
    polynomialSchubertClosureRestrictScalars (map_sub_C_eq_prod_X_sub_C hq R') hν ha' ≫
        polynomialSchubertClosureBaseChange b (abs_restrictScalarsCoweight_le hν) R' =
      polynomialSchubertClosureBaseChange a hν R' ≫
        polynomialSchubertClosureRestrictScalars hq hν ha := by
  rw [← cancel_mono (polynomialSchubertClosureι b (abs_restrictScalarsCoweight_le hν)),
    Category.assoc, Category.assoc, polynomialSchubertClosureBaseChange_comp_ι,
    polynomialSchubertClosureRestrictScalars_comp_ι_assoc,
    restrictScalarsGrassmannianIso_hom_comp_grassmannianSchemeHom hq R',
    polynomialSchubertClosureRestrictScalars_comp_ι,
    polynomialSchubertClosureBaseChange_comp_ι_assoc]

end Closure

end TauCeti.AffineGrassmannian
