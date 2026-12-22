/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
public import TauCeti.RingTheory.Grassmannian.Pi

/-!
# The direct-sum embedding of a finite product of Grassmannians

Let `M` be a module over a commutative ring `R` and `q : Fin n → ℕ` a list of quotient ranks. A
point of the product `∏ i, G(q i, M)` of Grassmannian schemes over `Spec R`
(`TauCeti.AlgebraicGeometry.flagGrassmannianProduct`) over an `R`-algebra `A` is a family of
submodules `N i ⊆ A ⊗[R] M` whose quotients are finite projective of ranks `q i`. Their direct sum
`∏ i, N i ⊆ A ⊗[R] (Fin n → M)` has quotient of rank `∑ i, q i`
(`Module.Grassmannian.piBaseChange`). This file constructs the morphism of schemes

```text
∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)
```

which does this on points (`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom`), and
identifies its image. A point `T` of `G(∑ i, q i, Fin n → M)` is a direct sum exactly when it is
stable under the coordinate idempotents and, for each `i`, the image of the axis `i` in the
quotient by `T` has rank at most `q i` at every prime; since the ranks add up to `∑ i, q i`, they
are then exactly `q i` (`Module.Grassmannian.piLocus_eq_bot_iff`). Both conditions are closed, and
cut out the *direct-sum locus* (`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiLocus`).
Recovering each summand as the intersection with its axis gives an inverse on points, so the
direct-sum morphism is an isomorphism onto the direct-sum locus
(`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiIso`), and in particular a closed immersion,
for every module `M`. Stability alone does not suffice: for `n = 2`, `q = (1, 1)` and `M = R²`
over a nontrivial ring `R`, the plane `R² × 0` of `G(2, R² × R²)` is stable, but its axes have
quotient ranks `0` and `2`.

When `M = O^h` and the lattices `Λ₀ ⊋ ⋯ ⊋ Λ_{n-1}` of a segment of a periodic lattice chain are
identified with `M` by bases, this is the direct-sum embedding of the product of the
Grassmannians of the lattices `Λ_i` into the Grassmannian of their direct sum `⊕ Λ_i`. Composed
with the closed immersion of a lattice-chain incidence scheme into the product
(`TauCeti.AlgebraicGeometry.transitionSchemeι`), it embeds the chain model into a single
Grassmannian of the total lattice. In particular, a morphism `f` to the product is a closed
immersion as soon as `f ≫ flagGrassmannianProductPiHom R M q` is one
(`AlgebraicGeometry.IsClosedImmersion.of_comp_isClosedImmersion`), so that closedness of a
morphism into the chain model can be tested in the Grassmannian of the total lattice. For two
factors and two modules this is `Module.Grassmannian.schemeProdHom`.

## Main definitions

* `TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom R M q`: the direct-sum morphism
  `∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)`.
* `TauCeti.AlgebraicGeometry.flagGrassmannianProductPiLocus R M q`: the ideal sheaf of the
  direct-sum locus in `G(∑ i, q i, Fin n → M)`.
* `TauCeti.AlgebraicGeometry.flagGrassmannianProductPiIso R M q`: the isomorphism of
  `∏ i, G(q i, M)` with the direct-sum locus.

## Main results

* `flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom`: on points it sends
  `(N i)ᵢ` to `∏ i, N i`.
* `TauCeti.AlgebraicGeometry.eq_flagGrassmannianProductPiHom`: it is the unique morphism doing so.
* `TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom_toSpec`: it is a morphism over
  `Spec R`.
* `TauCeti.AlgebraicGeometry.mono_flagGrassmannianProductPiHom`: it is a monomorphism.
* `TauCeti.AlgebraicGeometry.flagGrassmannianProductPiLocus_le_ker_toSchemeHom_iff`: the affine
  points of the direct-sum locus are the direct sums.
* `TauCeti.AlgebraicGeometry.flagGrassmannianProductPiIso_hom_subschemeι`: the isomorphism onto
  the direct-sum locus is compatible with the direct-sum morphism.
* `TauCeti.AlgebraicGeometry.ker_flagGrassmannianProductPiHom`: the image of the direct-sum
  morphism is the direct-sum locus.
* `TauCeti.AlgebraicGeometry.isClosedImmersion_flagGrassmannianProductPiHom`: the direct-sum
  morphism is a closed immersion.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for the direct-sum embedding of products of
  Grassmannians of lattices.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Lemma 2.3.1, for its image.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}
  {q : Fin n → ℕ}

variable (R M q) in
/-- **The direct-sum morphism of a finite product of Grassmannian schemes.** The morphism
`∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)` sending a family of points `(N i)ᵢ` over an
`R`-algebra `A` to their direct sum `∏ i, N i ⊆ A ⊗[R] (Fin n → M)`
(`flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom`). -/
noncomputable def flagGrassmannianProductPiHom :
    (flagGrassmannianProduct R M q).left ⟶ scheme R (Fin n → M) (∑ i, q i) :=
  Scheme.homOfAffinePointsOver (flagGrassmannianProduct R M q).hom
    (fun _ _ _ a ha ↦
      toSchemeHom (piBaseChange (flagGrassmannianProductHomEquiv (Over.homMk a ha))))
    fun _ _ _ _ _ _ f _ _ _ ↦ by
      rw [← toSchemeHom_map, map_piBaseChange]
      exact congrArg _ (congrArg _ (funext (flagGrassmannianProductHomEquiv_apply_of_comp f rfl)))

/-- **The direct-sum morphism on affine points.** A morphism `a : Spec A ⟶ ∏ i, G(q i, M)` over
`Spec R`, followed by `flagGrassmannianProductPiHom`, classifies the direct sum of the family of
points classified by `a`. -/
theorem comp_flagGrassmannianProductPiHom {A : Type u} [CommRing A] [Algebra R A]
    (a : Spec (.of A) ⟶ (flagGrassmannianProduct R M q).left)
    (ha : a ≫ (flagGrassmannianProduct R M q).hom = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    a ≫ flagGrassmannianProductPiHom R M q =
      toSchemeHom (piBaseChange (flagGrassmannianProductHomEquiv (Over.homMk a ha))) :=
  Scheme.comp_homOfAffinePointsOver _ _ _ a ha

/-- **The direct-sum morphism on points.** The morphism classifying a family of points `(N i)ᵢ`
over an `R`-algebra `A`, followed by `flagGrassmannianProductPiHom`, classifies their direct
sum. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom {A : Type u}
    [CommRing A] [Algebra R A] (N : ∀ i, G(q i, A ⊗[R] M; A)) :
    (flagGrassmannianProductHomEquiv.symm N).left ≫ flagGrassmannianProductPiHom R M q =
      toSchemeHom (piBaseChange N) := by
  rw [comp_flagGrassmannianProductPiHom _ (Over.w _), Over.homMk_eta, Equiv.apply_symm_apply]

/-- **Uniqueness of the direct-sum morphism.** A morphism
`∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)` sending every family of points over every `R`-algebra
to its direct sum is `flagGrassmannianProductPiHom`. -/
theorem eq_flagGrassmannianProductPiHom
    {g : (flagGrassmannianProduct R M q).left ⟶ scheme R (Fin n → M) (∑ i, q i)}
    (hg : ∀ (A : Type u) [CommRing A] [Algebra R A] (N : ∀ i, G(q i, A ⊗[R] M; A)),
      (flagGrassmannianProductHomEquiv.symm N).left ≫ g = toSchemeHom (piBaseChange N)) :
    g = flagGrassmannianProductPiHom R M q :=
  Scheme.hom_ext_of_forall_spec_over (flagGrassmannianProduct R M q).hom fun A _ _ a ha ↦ by
    -- `a` is the morphism classifying the family of points it determines
    have h := hg A (flagGrassmannianProductHomEquiv (Over.homMk a ha))
    rw [Equiv.symm_apply_apply] at h
    exact h.trans (comp_flagGrassmannianProductPiHom a ha).symm

/-- The direct-sum morphism is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductPiHom_toSpec :
    flagGrassmannianProductPiHom R M q ≫ toSpec R (Fin n → M) (∑ i, q i) =
      (flagGrassmannianProduct R M q).hom :=
  Scheme.hom_ext_of_forall_spec_over (flagGrassmannianProduct R M q).hom fun A _ _ a ha ↦ by
    rw [reassoc_of% comp_flagGrassmannianProductPiHom a ha, toSchemeHom_toSpec, ha]

/-- **The direct-sum morphism is a monomorphism**: a family of points is determined by its direct
sum. -/
instance mono_flagGrassmannianProductPiHom : Mono (flagGrassmannianProductPiHom R M q) := by
  refine ⟨fun {T} g h hgh ↦ Scheme.hom_ext_of_forall_spec fun B b ↦ ?_⟩
  have hb : (b ≫ h) ≫ flagGrassmannianProductPiHom R M q =
      (b ≫ g) ≫ flagGrassmannianProductPiHom R M q := by
    simp [hgh]
  generalize b ≫ g = a at hb ⊢
  generalize b ≫ h = a' at hb ⊢
  induction a using Scheme.affinePointOver_induction (flagGrassmannianProduct R M q).hom with
  | over A a ha =>
    -- `a'` lies over `Spec R` through the same algebra structure, so it is a family of points too
    have ha' : a' ≫ (flagGrassmannianProduct R M q).hom =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
      simpa [ha] using congrArg (· ≫ toSpec R (Fin n → M) (∑ i, q i)) hb
    rw [comp_flagGrassmannianProductPiHom a ha, comp_flagGrassmannianProductPiHom a' ha'] at hb
    exact (congrArg CommaMorphism.left (flagGrassmannianProductHomEquiv.injective
      (piBaseChange_inj.1 (toSchemeHom_injective hb)))).symm

/-! ### The image of the direct-sum morphism -/

variable (R M q) in
/-- The ideal sheaf of the **direct-sum locus** in `G(∑ i, q i, Fin n → M)`: the closed subscheme
over which the universal submodule is stable under the coordinate idempotents and the image of
each axis `i` in the universal quotient has rank at most `q i`
(`Module.Grassmannian.piLocus`). A morphism `Spec A ⟶ G(∑ i, q i, Fin n → M)` over `Spec R`
factors through it exactly when the point it classifies is the direct sum of a family of points
of ranks `q i` (`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiLocus_le_ker_toSchemeHom_iff`),
and it is the scheme-theoretic image of the direct-sum morphism
(`TauCeti.AlgebraicGeometry.ker_flagGrassmannianProductPiHom`). -/
noncomputable def flagGrassmannianProductPiLocus :
    (scheme R (Fin n → M) (∑ i, q i)).IdealSheafData :=
  schemeIdealLocus (R := R) (M := Fin n → M) (k := ∑ i, q i) (fun T ↦ T.piLocus q)
    fun f T ↦ piLocus_map q f T

/-- **The universal property of the direct-sum locus.** For an `R`-algebra `A`, the morphism
`Spec A ⟶ G(∑ i, q i, Fin n → M)` classifying a point `T` factors through the direct-sum locus
exactly when `T` is the direct sum of a family of points of ranks `q i`. -/
theorem flagGrassmannianProductPiLocus_le_ker_toSchemeHom_iff {A : Type u} [CommRing A]
    [Algebra R A] (T : G(∑ i, q i, A ⊗[R] (Fin n → M); A)) :
    flagGrassmannianProductPiLocus R M q ≤ (toSchemeHom T).ker ↔
      T ∈ Set.range (piBaseChange (k := q)) :=
  (schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := Fin n → M) (k := ∑ i, q i)
    (fun T ↦ T.piLocus q) (fun f T ↦ piLocus_map q f T) T).trans (piLocus_eq_bot_iff T)

/-- The direct sum of a family of points, as an affine point of the direct-sum locus. -/
private noncomputable def piLocusPoint {A : Type u} [CommRing A] [Algebra R A]
    (N : ∀ i, G(q i, A ⊗[R] M; A)) :
    Spec (.of A) ⟶ (flagGrassmannianProductPiLocus R M q).subscheme :=
  (schemeIdealLocusHomEquiv (R := R) (M := Fin n → M) (k := ∑ i, q i) (fun T ↦ T.piLocus q)
    (fun f T ↦ piLocus_map q f T) A ⟨piBaseChange N, (piLocus_eq_bot_iff _).2 ⟨N, rfl⟩⟩).val

@[reassoc]
private theorem piLocusPoint_subschemeι {A : Type u} [CommRing A] [Algebra R A]
    (N : ∀ i, G(q i, A ⊗[R] M; A)) :
    piLocusPoint N ≫ (flagGrassmannianProductPiLocus R M q).subschemeι =
      toSchemeHom (piBaseChange N) :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := R) (M := Fin n → M) (k := ∑ i, q i)
    (fun T ↦ T.piLocus q) (fun f T ↦ piLocus_map q f T) _

/-- The point of the direct-sum locus classified by an affine point `a` over `Spec R`. -/
private noncomputable def piLocusPointEquivSymm {A : Type u} [CommRing A] [Algebra R A]
    (a : Spec (.of A) ⟶ (flagGrassmannianProductPiLocus R M q).subscheme)
    (ha : a ≫ (flagGrassmannianProductPiLocus R M q).subschemeι ≫
      toSpec R (Fin n → M) (∑ i, q i) = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    {T : G(∑ i, q i, A ⊗[R] (Fin n → M); A) // T.piLocus q = ⊥} :=
  (schemeIdealLocusHomEquiv (R := R) (M := Fin n → M) (k := ∑ i, q i) (fun T ↦ T.piLocus q)
    (fun f T ↦ piLocus_map q f T) A).symm ⟨a, ha⟩

private theorem toSchemeHom_piLocusPointEquivSymm {A : Type u} [CommRing A] [Algebra R A]
    (a : Spec (.of A) ⟶ (flagGrassmannianProductPiLocus R M q).subscheme) (ha) :
    toSchemeHom (piLocusPointEquivSymm a ha).val =
      a ≫ (flagGrassmannianProductPiLocus R M q).subschemeι :=
  toSchemeHom_schemeIdealLocusHomEquiv_symm_apply (R := R) (M := Fin n → M) (k := ∑ i, q i)
    (fun T ↦ T.piLocus q) (fun f T ↦ piLocus_map q f T) _

/-- The factorization of the direct-sum morphism through the direct-sum locus. -/
private noncomputable def piLocusLift :
    (flagGrassmannianProduct R M q).left ⟶ (flagGrassmannianProductPiLocus R M q).subscheme :=
  Scheme.homOfAffinePointsOver (flagGrassmannianProduct R M q).hom
    (fun _ _ _ a ha ↦ piLocusPoint (flagGrassmannianProductHomEquiv (Over.homMk a ha)))
    fun _ _ _ _ _ _ f _ _ _ ↦ by
      rw [← cancel_mono (flagGrassmannianProductPiLocus R M q).subschemeι, Category.assoc,
        piLocusPoint_subschemeι, piLocusPoint_subschemeι, ← toSchemeHom_map, map_piBaseChange]
      exact congrArg _ (congrArg _ (funext (flagGrassmannianProductHomEquiv_apply_of_comp f rfl)))

@[reassoc]
private theorem piLocusLift_subschemeι :
    piLocusLift ≫ (flagGrassmannianProductPiLocus R M q).subschemeι =
      flagGrassmannianProductPiHom R M q :=
  Scheme.hom_ext_of_forall_spec_over (flagGrassmannianProduct R M q).hom fun A _ _ a ha ↦ by
    rw [piLocusLift, Scheme.comp_homOfAffinePointsOver_assoc _ _ _ a ha, piLocusPoint_subschemeι,
      comp_flagGrassmannianProductPiHom a ha]

/-- The inverse of `piLocusLift`: an affine point of the direct-sum locus classifies a direct sum,
and goes to the family of its summands. -/
private noncomputable def piLocusLiftInv :
    (flagGrassmannianProductPiLocus R M q).subscheme ⟶ (flagGrassmannianProduct R M q).left :=
  Scheme.homOfAffinePointsOver
    ((flagGrassmannianProductPiLocus R M q).subschemeι ≫ toSpec R (Fin n → M) (∑ i, q i))
    (fun _ _ _ a ha ↦ (flagGrassmannianProductHomEquiv.symm
      (piBaseChangeComponent (piLocusPointEquivSymm a ha).val
        ((piLocus_eq_bot_iff _).1 (piLocusPointEquivSymm a ha).property))).left)
    fun _ _ _ _ _ _ f a ha hb ↦ by
      -- the point classified by `Spec B ⟶ Spec A ⟶ Z` is the base change of the one classified
      -- by `a`, so their summands correspond under base change
      have hT : (piLocusPointEquivSymm _ hb).val = map f (piLocusPointEquivSymm a ha).val :=
        toSchemeHom_injective (by
          rw [toSchemeHom_piLocusPointEquivSymm, toSchemeHom_map, toSchemeHom_piLocusPointEquivSymm,
            Category.assoc])
      rw [specMap_comp_flagGrassmannianProductHomEquiv_symm_left, map_piBaseChangeComponent]
      exact congrArg (fun N ↦ (flagGrassmannianProductHomEquiv.symm N).left)
        (piBaseChange_inj.1 (by rw [piBaseChange_piBaseChangeComponent,
          piBaseChange_piBaseChangeComponent, hT]))

@[reassoc]
private theorem piLocusLiftInv_flagGrassmannianProductPiHom :
    piLocusLiftInv ≫ flagGrassmannianProductPiHom R M q =
      (flagGrassmannianProductPiLocus R M q).subschemeι :=
  Scheme.hom_ext_of_forall_spec_over
    ((flagGrassmannianProductPiLocus R M q).subschemeι ≫ toSpec R (Fin n → M) (∑ i, q i))
    fun A _ _ a ha ↦ by
      rw [piLocusLiftInv, Scheme.comp_homOfAffinePointsOver_assoc _ _ _ a ha,
        flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom,
        piBaseChange_piBaseChangeComponent, toSchemeHom_piLocusPointEquivSymm]

variable (R M q) in
/-- **The direct-sum embedding is an isomorphism onto the direct-sum locus.** The product
`∏ i, G(q i, M)` is identified with the closed subscheme of `G(∑ i, q i, Fin n → M)` cut out by
stability under the coordinate idempotents and the rank bounds `q i` on the axes, compatibly with
the direct-sum morphism (`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiIso_hom_subschemeι`).
No finiteness of `M` is needed. -/
noncomputable def flagGrassmannianProductPiIso :
    (flagGrassmannianProduct R M q).left ≅ (flagGrassmannianProductPiLocus R M q).subscheme where
  hom := piLocusLift
  inv := piLocusLiftInv
  hom_inv_id := by
    rw [← cancel_mono (flagGrassmannianProductPiHom R M q), Category.assoc,
      piLocusLiftInv_flagGrassmannianProductPiHom, piLocusLift_subschemeι, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (flagGrassmannianProductPiLocus R M q).subschemeι, Category.assoc,
      piLocusLift_subschemeι, piLocusLiftInv_flagGrassmannianProductPiHom, Category.id_comp]

/-- The isomorphism onto the direct-sum locus, followed by its inclusion, is the direct-sum
morphism. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductPiIso_hom_subschemeι :
    (flagGrassmannianProductPiIso R M q).hom ≫ (flagGrassmannianProductPiLocus R M q).subschemeι =
      flagGrassmannianProductPiHom R M q :=
  piLocusLift_subschemeι

/-- The inverse of the isomorphism onto the direct-sum locus, followed by the direct-sum morphism,
is the inclusion of the direct-sum locus. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductPiIso_inv_flagGrassmannianProductPiHom :
    (flagGrassmannianProductPiIso R M q).inv ≫ flagGrassmannianProductPiHom R M q =
      (flagGrassmannianProductPiLocus R M q).subschemeι :=
  piLocusLiftInv_flagGrassmannianProductPiHom

/-- **The image of the direct-sum embedding.** The closed subscheme cut out by the kernel of the
direct-sum morphism `∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)` is the direct-sum locus: the
submodules stable under the coordinate idempotents on whose axes the quotient has rank `q i`. -/
theorem ker_flagGrassmannianProductPiHom :
    (flagGrassmannianProductPiHom R M q).ker = flagGrassmannianProductPiLocus R M q := by
  rw [← flagGrassmannianProductPiIso_hom_subschemeι, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_subschemeι]

/-- **The direct-sum embedding of a finite product of Grassmannians.** The direct-sum morphism
`∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)` is a closed immersion. -/
instance isClosedImmersion_flagGrassmannianProductPiHom :
    IsClosedImmersion (flagGrassmannianProductPiHom R M q) := by
  rw [← flagGrassmannianProductPiIso_hom_subschemeι]
  infer_instance

end TauCeti.AlgebraicGeometry
