/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Pairing
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Total.Transition

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# The polarized total-lattice embedding of a pairing scheme

Let `M` be a module over a commutative ring `R`. A point of the pairing scheme
`TauCeti.AlgebraicGeometry.pairingScheme R M q s t α u v ω` is a family of submodules `N j` of
`A ⊗[R] M` that is compatible with the transitions `α` and such that `N (u b)` and `N (v b)` are
orthogonal for the bilinear form `ω b`, for every pairing condition `b`. This file describes these
orthogonality conditions on the direct sum of the members of the family classified by
`TauCeti.AlgebraicGeometry.transitionSchemeTotalHom`: they say that a single submodule is isotropic
for a single form.

Let `e : Fin m → Fin n` be a list of members of the family, `σ` a self-map of `Fin m` and `Ω i` a
bilinear form on `M` for every `i : Fin m`. The total form on `Fin m → M` is the twisted orthogonal
sum `∑ i, Ω i (x i) (y (σ i))` (`LinearMap.BilinForm.twistedPi`). The direct sum of the `N (e i)` is
isotropic for it exactly when `N (e i)` and `N (e (σ i))` are orthogonal for `Ω i`, for every `i`
(`TauCeti.AlgebraicGeometry.comap_transitionSchemeTotalHom_schemeIsotropicLocus`). So if every
triple `(e i, e (σ i), Ω i)` is one of the pairing conditions `(u b, v b, ω b)`, the total-lattice
morphism restricts to a morphism from the pairing scheme to the isotropic Grassmannian of the total
form (`TauCeti.AlgebraicGeometry.pairingSchemeTotalHom`), which is a closed immersion if `e` is
surjective. If conversely every pairing condition is one of these triples, the pairing scheme is the
whole inverse image of the isotropic Grassmannian.

This is the construction of Kisin and Pappas for symplectic lattice chains: `Fin m` indexes a
segment of the chain that is stable under duality, `σ` is the duality, and the total form is
alternating and perfect. It is specialized to the standard symplectic chains in
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.Total`.

## Main definitions

* `TauCeti.AlgebraicGeometry.pairingSchemeTotalHom`: the morphism from the pairing scheme to the
  isotropic Grassmannian of the total form.

## Main results

* `TauCeti.AlgebraicGeometry.comap_transitionSchemeTotalHom_schemeIsotropicLocus`: isotropy of the
  direct sum of the `N (e i)` for the total form is the pairing incidence of the triples
  `(e i, e (σ i), Ω i)`.
* `TauCeti.AlgebraicGeometry.isClosedImmersion_pairingSchemeTotalHom`: for surjective `e`, the
  morphism to the isotropic Grassmannian is a closed immersion.
* `TauCeti.AlgebraicGeometry.isPullback_pairingSchemeTotalHom`: if the pairing conditions are
  exactly the triples, the pairing scheme is the pullback of the isotropic Grassmannian along the
  total-lattice morphism.
* `TauCeti.AlgebraicGeometry.ker_pairingSchemeTotalHom_subschemeι`: if moreover `e` is surjective,
  the image of the pairing scheme in the Grassmannian is the intersection of the total transition
  locus and the isotropic Grassmannian.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for the form on the direct sum of the lattices of a
  self-dual chain segment.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian
  Scheme.IdealSheafData
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {m n : ℕ}
  {q : Fin n → ℕ} {ι : Type*} {s t : ι → Fin n} {α : ι → Module.End R M}
  {κ : Type*} {u v : κ → Fin n} {ω : κ → LinearMap.BilinForm R M}
  {e : Fin m → Fin n} {σ : Fin m → Fin m} {Ω : Fin m → LinearMap.BilinForm R M}

variable (R M q s t α e σ Ω) in
/-- **Isotropy of the total summand.** The inverse image, along the total-lattice morphism, of the
isotropic Grassmannian of the total form `∑ i, Ω i (x i) (y (σ i))` is cut out by the pairing
incidence of the conditions that the members `e i` and `e (σ i)` are orthogonal for `Ω i`. -/
theorem comap_transitionSchemeTotalHom_schemeIsotropicLocus :
    (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).comap
        (transitionSchemeTotalHom R M q s t α e) =
      pairingIncidence R M q s t α e (e ∘ σ) Ω := by
  -- compare the pullbacks along every affine point of the transition scheme
  have key (B : CommRingCat.{u}) (a : Spec B ⟶ (transitionScheme R M q s t α).left) :
      ((schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).comap
        (transitionSchemeTotalHom R M q s t α e)).comap a =
      (pairingIncidence R M q s t α e (e ∘ σ) Ω).comap a := by
    induction a using Scheme.affinePointOver_induction (transitionScheme R M q s t α).hom with
    | over A a ha =>
      obtain ⟨g, rfl⟩ : ∃ g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
          transitionScheme R M q s t α, g.left = a := ⟨Over.homMk a ha, Over.homMk_left _ _⟩
      rw [← comap_comp, comp_transitionSchemeTotalHom, comap_toSchemeHom_schemeIsotropicLocus,
        isotropicLocus_piBaseChange_twistedPi, comap_pairingIncidence]
      simp only [Function.comp_apply]
  exact ext_of_comap_openCover (transitionScheme R M q s t α).left.affineCover fun i ↦ key _ _

variable (q s t α) in
/-- **The polarized total-lattice morphism.** If the triples `(e i, e (σ i), Ω i)` are among the
pairing conditions `(u b, v b, ω b)`, the total-lattice morphism along `e` maps the pairing scheme
to the isotropic Grassmannian of the total form `∑ i, Ω i (x i) (y (σ i))` on `Fin m → M`. -/
noncomputable def pairingSchemeTotalHom
    (h : Set.range (fun i ↦ (e i, e (σ i), Ω i)) ⊆ Set.range fun b ↦ (u b, v b, ω b)) :
    (pairingScheme R M q s t α u v ω).left ⟶
      (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).subscheme :=
  IsClosedImmersion.lift (schemeIsotropicLocus _ _).subschemeι
    ((pairingSchemeι R M q s t α u v ω).left ≫ transitionSchemeTotalHom R M q s t α e) (by
      rw [ker_subschemeι, Scheme.Hom.ker_comp, ker_pairingSchemeι, le_map_iff_comap_le,
        comap_transitionSchemeTotalHom_schemeIsotropicLocus]
      exact pairingIncidence_le_of_range_subset h)

variable (h : Set.range (fun i ↦ (e i, e (σ i), Ω i)) ⊆ Set.range fun b ↦ (u b, v b, ω b))

/-- The polarized total-lattice morphism is the restriction of the total-lattice morphism of the
transition scheme. -/
@[reassoc (attr := simp)]
theorem pairingSchemeTotalHom_subschemeι :
    pairingSchemeTotalHom q s t α h ≫
        (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).subschemeι =
      (pairingSchemeι R M q s t α u v ω).left ≫ transitionSchemeTotalHom R M q s t α e :=
  IsClosedImmersion.lift_fac _ _ _

/-- The polarized total-lattice morphism is a morphism over `Spec R`. -/
@[reassoc]
theorem pairingSchemeTotalHom_subschemeι_toSpec :
    pairingSchemeTotalHom q s t α h ≫
        (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).subschemeι ≫
          toSpec R (Fin m → M) (∑ i, q (e i)) =
      (pairingScheme R M q s t α u v ω).hom := by
  rw [pairingSchemeTotalHom_subschemeι_assoc, transitionSchemeTotalHom_toSpec, Over.w]

/-- **The polarized total-lattice morphism on points.** The point `g` of the pairing scheme is sent
to the direct sum of the members `e i` of the family classified by `g`. -/
theorem comp_pairingSchemeTotalHom_subschemeι {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pairingScheme R M q s t α u v ω) :
    g.left ≫ pairingSchemeTotalHom q s t α h ≫
        (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).subschemeι =
      toSchemeHom (piBaseChange (k := fun i ↦ q (e i))
        fun i ↦ (pairingSchemeHomEquiv g).val (e i)) := by
  rw [pairingSchemeTotalHom_subschemeι, ← Category.assoc, ← Over.comp_left,
    comp_transitionSchemeTotalHom, transitionSchemeHomEquiv_comp_pairingSchemeι]

/-- **The polarized total-lattice embedding.** If every member of the family occurs in the list `e`,
the pairing scheme is a closed subscheme of the isotropic Grassmannian of the total form. -/
theorem isClosedImmersion_pairingSchemeTotalHom (he : Function.Surjective e) :
    IsClosedImmersion (pairingSchemeTotalHom q s t α h) := by
  have := isClosedImmersion_transitionSchemeTotalHom (R := R) (M := M) (q := q) (s := s) (t := t)
    (α := α) he
  have : IsClosedImmersion (pairingSchemeTotalHom q s t α h ≫
      (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).subschemeι) := by
    rw [pairingSchemeTotalHom_subschemeι]
    infer_instance
  exact IsClosedImmersion.of_comp _
    (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).subschemeι

variable (h' : Set.range (fun b ↦ (u b, v b, ω b)) ⊆ Set.range fun i ↦ (e i, e (σ i), Ω i))

include h h' in
/-- If the pairing conditions are the triples `(e i, e (σ i), Ω i)`, the pairing scheme is cut out
in the transition scheme by the isotropy of the direct sum of the `N (e i)` for the total form. -/
private theorem comap_transitionSchemeTotalHom_schemeIsotropicLocus_eq_ker :
    (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).comap
        (transitionSchemeTotalHom R M q s t α e) = (pairingSchemeι R M q s t α u v ω).left.ker := by
  rw [comap_transitionSchemeTotalHom_schemeIsotropicLocus, ker_pairingSchemeι]
  exact le_antisymm (pairingIncidence_le_of_range_subset h) (pairingIncidence_le_of_range_subset h')

include h' in
/-- **The pairing scheme is the isotropic part of the transition scheme.** If the pairing conditions
are the triples `(e i, e (σ i), Ω i)`, the pairing scheme is the pullback of the isotropic
Grassmannian of the total form along the total-lattice morphism of the transition scheme. -/
theorem isPullback_pairingSchemeTotalHom :
    IsPullback (pairingSchemeι R M q s t α u v ω).left (pairingSchemeTotalHom q s t α h)
      (transitionSchemeTotalHom R M q s t α e)
      (schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ)).subschemeι := by
  refine isPullback_of_isClosedImmersion _ _ _ _ (pairingSchemeTotalHom_subschemeι h).symm ?_
  rw [ker_subschemeι, comap_transitionSchemeTotalHom_schemeIsotropicLocus_eq_ker h h']

include h' in
/-- **The image of the polarized total-lattice embedding.** If the pairing conditions are the
triples `(e i, e (σ i), Ω i)` and every member of the family occurs in the list `e`, the image of
the pairing scheme in the Grassmannian of `Fin m → M` is the intersection of the total transition
locus and the isotropic Grassmannian of the total form. -/
theorem ker_pairingSchemeTotalHom_subschemeι (he : Function.Surjective e) :
    (pairingSchemeTotalHom q s t α h ≫
        (schemeIsotropicLocus (∑ i, q (e i))
          (LinearMap.BilinForm.twistedPi Ω σ)).subschemeι).ker =
      schemeIsotropicLocus (∑ i, q (e i)) (LinearMap.BilinForm.twistedPi Ω σ) ⊔
        transitionSchemeTotalLocus R M q s t α e := by
  have := isClosedImmersion_transitionSchemeTotalHom (R := R) (M := M) (q := q) (s := s) (t := t)
    (α := α) he
  rw [pairingSchemeTotalHom_subschemeι, Scheme.Hom.ker_comp,
    ← comap_transitionSchemeTotalHom_schemeIsotropicLocus_eq_ker h h',
    map_comap_of_isClosedImmersion, ker_transitionSchemeTotalHom he]

end TauCeti.AlgebraicGeometry
