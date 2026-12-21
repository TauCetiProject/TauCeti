/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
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

which does this on points (`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom`). It is a
monomorphism, and when `M` is finite over `R` it is proper, hence a closed immersion: a proper
monomorphism of schemes is a closed immersion
(`AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono`).

When `M = O^h` and the lattices `Λ₀ ⊋ ⋯ ⊋ Λ_{n-1}` of a segment of a periodic lattice chain are
identified with `M` by bases, this is the direct-sum embedding of the product of the
Grassmannians of the lattices `Λ_i` into the Grassmannian of their direct sum `⊕ Λ_i`. Composed
with the closed immersion of a lattice-chain incidence scheme into the product
(`TauCeti.AlgebraicGeometry.transitionSchemeι`), it embeds the chain model into a single
Grassmannian of the total lattice. In particular, for finite `M`, a morphism `f` to the product
is a closed immersion as soon as `f ≫ flagGrassmannianProductPiHom R M q` is one
(`AlgebraicGeometry.IsClosedImmersion.of_comp_isClosedImmersion`), so that closedness of a
morphism into the chain model can be tested in the Grassmannian of the total lattice. For two
factors and two modules this is `Module.Grassmannian.schemeProdHom`.

## Main definitions

* `TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom R M q`: the direct-sum morphism
  `∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)`.

## Main results

* `flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom`: on points it sends
  `(N i)ᵢ` to `∏ i, N i`.
* `TauCeti.AlgebraicGeometry.eq_flagGrassmannianProductPiHom`: it is the unique morphism doing so.
* `TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom_toSpec`: it is a morphism over
  `Spec R`.
* `TauCeti.AlgebraicGeometry.mono_flagGrassmannianProductPiHom`: it is a monomorphism.
* `TauCeti.AlgebraicGeometry.isClosedImmersion_flagGrassmannianProductPiHom`: for finite `M` it
  is a closed immersion.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for the direct-sum embedding of products of
  Grassmannians of lattices.
* [The Stacks Project, Tag 04XV](https://stacks.math.columbia.edu/tag/04XV), for proper
  monomorphisms.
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

/-- For finite `M`, the direct-sum morphism is proper. -/
instance isProper_flagGrassmannianProductPiHom [Module.Finite R M] :
    IsProper (flagGrassmannianProductPiHom R M q) := by
  have : IsProper (flagGrassmannianProductPiHom R M q ≫ toSpec R (Fin n → M) (∑ i, q i)) := by
    rw [flagGrassmannianProductPiHom_toSpec]
    infer_instance
  exact IsProper.of_comp _ (toSpec R (Fin n → M) (∑ i, q i))

/-- **The direct-sum embedding of a finite product of Grassmannians.** For finite `M`, the
direct-sum morphism `∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)` is a closed immersion. -/
instance isClosedImmersion_flagGrassmannianProductPiHom [Module.Finite R M] :
    IsClosedImmersion (flagGrassmannianProductPiHom R M q) :=
  (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨inferInstance, inferInstance⟩

end TauCeti.AlgebraicGeometry
