/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver
public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality
public import TauCeti.AlgebraicTopology.Singular.Twisted.Over

/-!
# Classes with local coefficients living over the fundamental class

Let `p : E → M` be a map to a manifold, for instance the projection of a fibration, let `b ∈ M`,
and let `K` be a local coefficient system on `E`. A class `α ∈ Hₖ(E; K)` **lives over the
fundamental class** of `M` at `b` if its **localization at the fibre**

`Hₖ(E; K) → Hₖ(E, E ∖ p⁻¹(b); K)`

(`TauCeti.LocalCoefficientSystem.fiberLocalization`) is nonzero
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`). This is the form of Definition 2.3 of
Barraud, Damian, Humilière and Oancea that applies over a base `M` which is not orientable. Such a
base has no integral fundamental class, only the twisted class `[M]_or ∈ Hₙ(M; or_M)`
(`TauCeti.Manifold.OrientationCover.twistedFundamentalClass`), so the total space carries the
pulled-back coefficients `K = p*or_M`. For a Serre fibration and a pulled-back system the relative
group is the shifted homology of the fibre, by the twisted shriek map of the inclusion of `b`
(`LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyComplFiberIso_hom_ne_zero`).
As for constant coefficients (`TauCeti.LivesOverFundamentalClass`), the relative group is used in
the definition because it does not depend on a chart at `b`.

* **Naturality** (the topological form of the source's Proposition 2.12, with coefficients). A map
  `σ : E → E'` over `M`, that is with `p' ∘ σ = p`, is a map of pairs
  `(E, E ∖ p⁻¹(b)) → (E', E' ∖ p'⁻¹(b))`, and localization commutes with the maps it induces with
  coefficients `σ*K'` and `K'`
  (`TauCeti.LocalCoefficientSystem.twistedHomologyMap_comp_fiberLocalization`). So if `σ_* α`
  lives over the fundamental class, so does `α`
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass.of_twistedHomologyMap`).
* **Maps over a base.** For maps `p : E ⟶ B` and `p' : E' ⟶ B` and a map `σ : E ⟶ E'` with
  `σ ≫ p' = p`, the pulled-back coefficients `p*L` and `σ*(p'*L)` of a local system `L` on `B`
  agree, so `σ` induces `Hₖ(E, E ∖ p⁻¹(b); p*L) → Hₖ(E', E' ∖ p'⁻¹(b); p'*L)`
  (`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap`), and localization at the fibre
  commutes with it and with the map `Hₖ(E; p*L) → Hₖ(E'; p'*L)` of spaces over `B`
  (`TauCeti.LocalCoefficientSystem.homologyMap_overTwistedChainComplexMap_comp_fiberLocalization`).
  So if the image of `α ∈ Hₖ(E; p*L)` lives over the fundamental class, so does `α`
  (`LivesOverFundamentalClass.of_homologyMap_overTwistedChainComplexMap`), and the converse holds
  when `σ` has a left inverse over `B` up to a homotopy through maps over `B`
  (`livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff_of_homotopicWith`), both
  in the namespace `TauCeti.LocalCoefficientSystem`. In particular it holds for a fibre homotopy
  equivalence (`livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff` in the
  namespace `TauCeti.FiberHomotopyEquiv`): transport in a system pulled back from `B` along a
  homotopy through maps over `B` is trivial.
* **Change of coefficients.** Localization commutes with morphisms of local systems
  (`TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_fiberLocalization`). If the
  image of `α` under a morphism lives over the fundamental class, so does `α`
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass.of_twistedHomologyCoefficientMap`), and
  an isomorphism of local systems preserves and reflects living over the fundamental class
  (`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_twistedHomologyCoefficientMap_iff`).
* **Constant coefficients.** For a constant system with fibre `N`, twisted homology is ordinary
  homology with coefficients in `N`, and under this identification the two notions of living over
  the fundamental class agree
  (`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_constantFunctor_iff`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.fiberLocalization`: the map `Hₖ(E; K) → Hₖ(E, E ∖ p⁻¹(b); K)`.
* `TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction`: the restriction
  `Hₖ(E, E ∖ T; K) → Hₖ(E, E ∖ S; K)` for `S ⊆ T`, compatible with localization at the fibre
  (`TauCeti.LocalCoefficientSystem.fiberLocalization_comp_twistedHomologyComplRestriction`).
* `TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap`: the map
  `Hₖ(E, E ∖ p⁻¹(b); p*L) → Hₖ(E', E' ∖ p'⁻¹(b); p'*L)` induced by a map over the base.
* `TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`: its value at `α` is nonzero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Example 2.4,
  Lemma 2.9, Proposition 2.12).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, homology with local coefficients and the orientation local system.
-/

public section

noncomputable section

open CategoryTheory Set

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {E E' : TopCat.{v}} {M : Type*}

section Localization

variable (K : LocalCoefficientSystem.{u, v, max v w} R E)

/-- The **localization at the fibre** of a map `p : E → M` over a point `b`, with coefficients in a
local system `K` on `E`: the map `Hₖ(E; K) → Hₖ(E, E ∖ p⁻¹(b); K)` from the twisted homology of `E`
to its twisted homology relative to the complement of the fibre. A class lives over the
fundamental class of `M` at `b` when its localization is nonzero
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`). -/
abbrev fiberLocalization (p : E → M) (b : M) (k : ℕ) :
    K.twistedHomology k ⟶ (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomology K k :=
  (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyπ K k

/-- **Naturality of the localization at the fibre in the coefficients**: a morphism `η : K ⟶ K'`
of local systems on `E` commutes with the localization at the fibre of `p` over `b`. -/
@[reassoc]
theorem twistedHomologyCoefficientMap_comp_fiberLocalization
    {K K' : LocalCoefficientSystem.{u, v, max v w} R E} (η : K ⟶ K') (p : E → M) (b : M)
    (k : ℕ) :
    twistedHomologyCoefficientMap η k ≫ K'.fiberLocalization p b k =
      K.fiberLocalization p b k ≫
        (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientMap η k :=
  ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyπ_comp_twistedHomologyCoefficientMap
    η k).symm

/-- The map of pairs `(E, E ∖ p⁻¹(b)) ⟶ (E', E' ∖ p'⁻¹(b))` given by a map `σ : E ⟶ E'` over
`M`, that is with `p' ∘ σ = p`. It is `TopPair.ofSubsetMap σ`, restated here so that its ambient
component is `σ` by definition: the twisted homology of its source then has the coefficients
`σ*K'` of a local system `K'` on `E'`, without a transport along `TopPair.ofSubsetMap_fst`. -/
abbrev fiberComplPairMap (σ : E ⟶ E') {p : E → M} {p' : E' → M} (h : p' ∘ σ = p) (b : M) :
    TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E) ⟶ TopPair.ofSubset ((p' ⁻¹' {b})ᶜ : Set E') :=
  have hσ : MapsTo σ ((p ⁻¹' {b})ᶜ) ((p' ⁻¹' {b})ᶜ) := by
    subst h
    exact fun _ hx ↦ hx
  TopPair.ofHom σ (TopCat.ofHom ⟨hσ.restrict, σ.hom.continuous.restrict hσ⟩)

/-- `TauCeti.LocalCoefficientSystem.fiberComplPairMap` is the map of pairs
`TopPair.ofSubsetMap σ`. -/
theorem fiberComplPairMap_eq_ofSubsetMap (σ : E ⟶ E') {p : E → M} {p' : E' → M} (h : p' ∘ σ = p)
    (b : M) (hσ : MapsTo σ ((p ⁻¹' {b})ᶜ) ((p' ⁻¹' {b})ᶜ)) :
    fiberComplPairMap σ h b = TopPair.ofSubsetMap σ hσ := by
  ext x : 3
  · exact Subtype.ext (TopPair.ofSubsetMap_snd_apply σ hσ x).symm
  · exact (TopPair.ofSubsetMap_fst_apply σ hσ x).symm

/-- **Naturality of the localization at the fibre**: for a map `σ : E ⟶ E'` over `M`, that is
with `p' ∘ σ = p`, and a local system `K'` on `E'`, localizing `σ_* α` at the fibre of `p'` over
`b` is the image under the map of pairs `(E, E ∖ p⁻¹(b)) → (E', E' ∖ p'⁻¹(b))` of the localization
of `α` at the fibre of `p`, with coefficients `σ*K'`. This is the topological form of the
naturality of the shriek map of a point under maps of fibrations
(Barraud–Damian–Humilière–Oancea, Proposition 2.12), with local coefficients. -/
@[reassoc]
theorem twistedHomologyMap_comp_fiberLocalization (σ : E ⟶ E') {p : E → M} {p' : E' → M}
    (h : p' ∘ σ = p) (b : M) (K' : LocalCoefficientSystem.{u, v, max v w} R E') (k : ℕ) :
    twistedHomologyMap σ K' k ≫ K'.fiberLocalization p' b k =
      ((pullback σ.hom).obj K').fiberLocalization p b k ≫
        TopPair.twistedHomologyMap (fiberComplPairMap σ h b) K' k :=
  TopPair.twistedHomologyπ_naturality (fiberComplPairMap σ h b) K' k

/-- The **restriction of twisted local homology** along an inclusion `S ⊆ T` of subsets of `E`: the
map `Hₖ(E, E ∖ T; K) → Hₖ(E, E ∖ S; K)` induced by the map of pairs `(E, E ∖ T) ⟶ (E, E ∖ S)`. That
map of pairs has the identity of `E` as ambient component by definition, so its twisted homology
map has source coefficients the pullback of `K` along the identity, identified with `K` first. This
is the twisted counterpart of `TauCeti.localHomologyRestriction`. The map of pairs is
`TopPair.ofSubsetMap (𝟙 E)` written out, as for
`TauCeti.LocalCoefficientSystem.fiberComplPairMap`, so that its ambient component is `𝟙 E` by
definition and the pullback of `K` along it can be identified with `K`. -/
noncomputable def twistedHomologyComplRestriction {S T : Set E} (h : S ⊆ T) (k : ℕ) :
    (TopPair.ofSubset Tᶜ).twistedHomology K k ⟶ (TopPair.ofSubset Sᶜ).twistedHomology K k :=
  have hσ : MapsTo (𝟙 E : E ⟶ E) Tᶜ Sᶜ := fun _ hx hxS ↦ hx (h hxS)
  (TopPair.ofSubset Tᶜ).twistedHomologyCoefficientMap ((pullbackIdIso E).inv.app K) k ≫
    TopPair.twistedHomologyMap
      (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ.restrict, (𝟙 E : E ⟶ E).hom.continuous.restrict hσ⟩)
        : TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ) K k

/-- `TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction` is the identification of `K`
with its pullback along the identity of `E`, followed by the map of pairs `(E, E ∖ T) ⟶ (E, E ∖ S)`
whose ambient component is the identity of `E`. -/
theorem twistedHomologyComplRestriction_def {S T : Set E} (h : S ⊆ T) (k : ℕ) :
    K.twistedHomologyComplRestriction h k =
      (TopPair.ofSubset Tᶜ).twistedHomologyCoefficientMap ((pullbackIdIso E).inv.app K) k ≫
        TopPair.twistedHomologyMap
          (TopPair.ofHom (𝟙 E)
              (TopCat.ofHom ⟨MapsTo.restrict (𝟙 E : E ⟶ E) Tᶜ Sᶜ (compl_subset_compl.2 h),
                (𝟙 E : E ⟶ E).hom.continuous.restrict (compl_subset_compl.2 h)⟩)
            : TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ) K k :=
  (rfl)

/-- Restricting twisted local homology along `S ⊆ S` is the identity. -/
@[simp]
theorem twistedHomologyComplRestriction_refl (S : Set E) (k : ℕ) :
    K.twistedHomologyComplRestriction (subset_refl S) k = 𝟙 _ := by
  have hσ : MapsTo (𝟙 E : E ⟶ E) Sᶜ Sᶜ := fun _ hx ↦ hx
  rw [twistedHomologyComplRestriction_def K _ k, pullbackIdIso_inv_app_eq_eqToHom]
  have hg : (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ.restrict,
      (𝟙 E : E ⟶ E).hom.continuous.restrict hσ⟩) : TopPair.ofSubset Sᶜ ⟶ TopPair.ofSubset Sᶜ) =
      𝟙 _ := by
    ext x : 3 <;> rfl
  -- The coefficient systems are matched along equalities, since the ambient space
  -- `(TopPair.ofSubset _).fst` is `E` only up to unfolding.
  exact (TopPair.twistedHomologyCoefficientMap_comp_twistedHomologyMap_of_eq_id _ hg
    (N := K) (S := K) (pullback_obj_id E K).symm rfl k).trans
      (TopPair.twistedHomologyCoefficientMap_id _ _ _)

/-- Restricting twisted local homology along `T ⊆ W` and then along `S ⊆ T` is restricting along
`S ⊆ W`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem twistedHomologyComplRestriction_comp {S T W : Set E} (h₁ : S ⊆ T) (h₂ : T ⊆ W) (k : ℕ) :
    K.twistedHomologyComplRestriction h₂ k ≫ K.twistedHomologyComplRestriction h₁ k =
      K.twistedHomologyComplRestriction (h₁.trans h₂) k := by
  have hσ₁ : MapsTo (𝟙 E : E ⟶ E) Tᶜ Sᶜ := fun _ hx hxS ↦ hx (h₁ hxS)
  have hσ₂ : MapsTo (𝟙 E : E ⟶ E) Wᶜ Tᶜ := fun _ hx hxS ↦ hx (h₂ hxS)
  have hσ : MapsTo (𝟙 E : E ⟶ E) Wᶜ Sᶜ := fun _ hx hxS ↦ hx (h₂ (h₁ hxS))
  rw [twistedHomologyComplRestriction_def K h₂ k,
    twistedHomologyComplRestriction_def K h₁ k,
    twistedHomologyComplRestriction_def K (h₁.trans h₂) k,
    pullbackIdIso_inv_app_eq_eqToHom]
  have hw : (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ.restrict,
      (𝟙 E : E ⟶ E).hom.continuous.restrict hσ⟩) : TopPair.ofSubset Wᶜ ⟶ TopPair.ofSubset Sᶜ) =
      (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ₂.restrict,
        (𝟙 E : E ⟶ E).hom.continuous.restrict hσ₂⟩) : TopPair.ofSubset Wᶜ ⟶ TopPair.ofSubset Tᶜ) ≫
      (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ₁.restrict,
        (𝟙 E : E ⟶ E).hom.continuous.restrict hσ₁⟩) :
        TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ) := by
    ext x : 3 <;> rfl
  -- As in `twistedHomologyComplRestriction_refl`, the coefficient systems are matched along
  -- equalities.
  exact (TopPair.twistedHomologyCoefficientMap_comp_twistedHomologyMap_of_eq_comp _ _ _ hw
    (N := K) (M := K) (S := K) rfl (pullback_obj_id E K).symm (pullback_obj_id E K).symm
    (pullback_obj_id E K).symm k).symm.trans
      ((TopPair.twistedHomologyCoefficientMap_id _ _ _ =≫ _).trans (Category.id_comp _))

/-- **Restriction of twisted local homology commutes with the passage from absolute homology**: for
`S ⊆ T`, the image of a class in `Hₖ(E, E ∖ T; K)` restricts to its image in `Hₖ(E, E ∖ S; K)`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem twistedHomologyπ_comp_twistedHomologyComplRestriction {S T : Set E} (h : S ⊆ T) (k : ℕ) :
    (TopPair.ofSubset Tᶜ).twistedHomologyπ K k ≫ K.twistedHomologyComplRestriction h k =
      (TopPair.ofSubset Sᶜ).twistedHomologyπ K k := by
  -- The ambient space `(TopPair.ofSubset _).fst` of the pairs is `E` only up to unfolding, so the
  -- rewrites are `erw`.
  erw [TopPair.twistedHomologyπ_comp_twistedHomologyCoefficientMap_assoc,
    ← TopPair.twistedHomologyπ_naturality, twistedHomologyMap_id]
  erw [← twistedHomologyCoefficientMap_comp_assoc, Iso.inv_hom_id_app,
    twistedHomologyCoefficientMap_id, Category.id_comp]

/-- **Localization at a fibre restricts to localization at a smaller fibre**: if the fibre of
`q : E → M'` over `c` lies in the fibre of `p : E → M` over `b`, for instance a point of the fibre
of `p` with `q` the identity, then the localization at the fibre of `p` followed by the restriction
`Hₖ(E, E ∖ p⁻¹(b); K) → Hₖ(E, E ∖ q⁻¹(c); K)` is the localization at the fibre of `q`. -/
@[reassoc, elementwise nosimp]
theorem fiberLocalization_comp_twistedHomologyComplRestriction {M' : Type*} {p : E → M}
    {q : E → M'} {b : M} {c : M'} (h : q ⁻¹' {c} ⊆ p ⁻¹' {b}) (k : ℕ) :
    K.fiberLocalization p b k ≫ K.twistedHomologyComplRestriction h k =
      K.fiberLocalization q c k :=
  K.twistedHomologyπ_comp_twistedHomologyComplRestriction h k

end Localization

section Over

variable {B : TopCat.{v}} {p : E ⟶ B} {p' : E' ⟶ B}
  (L : LocalCoefficientSystem.{u, v, max v w} R B) {σ : E ⟶ E'}

/-- The map `Hₖ(E, E ∖ p⁻¹(b); p*L) → Hₖ(E', E' ∖ p'⁻¹(b); p'*L)` induced by a map `σ : E ⟶ E'`
over `B`, that is with `σ ≫ p' = p`, for a local system `L` on `B`. It is the change of
coefficients identifying `p*L` with `σ*(p'*L)`, followed by the map of pairs
`TauCeti.LocalCoefficientSystem.fiberComplPairMap`. It is the relative form of the map
`Hₖ(E; p*L) → Hₖ(E'; p'*L)` of spaces over `B`
(`TauCeti.LocalCoefficientSystem.homologyMap_overTwistedChainComplexMap_comp_fiberLocalization`).
-/
noncomputable def fiberComplTwistedHomologyMap (hσ : σ ≫ p' = p) (b : B) (k : ℕ) :
    (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomology ((pullback p.hom).obj L) k ⟶
      (TopPair.ofSubset ((p' ⁻¹' {b})ᶜ : Set E')).twistedHomology ((pullback p'.hom).obj L) k :=
  (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientMap
      (eqToIso (congrArg (fun g : E ⟶ B ↦ (pullback g.hom).obj L) hσ.symm) ≪≫
        (pullbackCompIso (TopPair.Hom.fst (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ
          (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)).hom p'.hom).app L).hom k ≫
    TopPair.twistedHomologyMap
      (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)
      ((pullback p'.hom).obj L) k

/-- `TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap` is the change of coefficients
from `p*L` to `σ*(p'*L)` followed by the map of pairs
`TauCeti.LocalCoefficientSystem.fiberComplPairMap`. -/
theorem fiberComplTwistedHomologyMap_def (hσ : σ ≫ p' = p) (b : B) (k : ℕ) :
    fiberComplTwistedHomologyMap L hσ b k =
      (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientMap
          (eqToIso (congrArg (fun g : E ⟶ B ↦ (pullback g.hom).obj L) hσ.symm) ≪≫
            (pullbackCompIso (TopPair.Hom.fst (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ
              (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)).hom p'.hom).app L).hom k ≫
        TopPair.twistedHomologyMap
          (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)
          ((pullback p'.hom).obj L) k := by
  rw [fiberComplTwistedHomologyMap]

/-- `TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap_def`, followed by a further
morphism. -/
-- The coefficient systems in this composite are typed on the ambient spaces of the pairs only up to
-- unfolding, so `reassoc` cannot reassociate it; the statement is given by hand.
theorem fiberComplTwistedHomologyMap_def_assoc (hσ : σ ≫ p' = p) (b : B) (k : ℕ)
    {Z : ModuleCat.{max v w} R}
    (h : (TopPair.ofSubset ((p' ⁻¹' {b})ᶜ : Set E')).twistedHomology ((pullback p'.hom).obj L) k ⟶
      Z) :
    fiberComplTwistedHomologyMap L hσ b k ≫ h =
      (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientMap
          (eqToIso (congrArg (fun g : E ⟶ B ↦ (pullback g.hom).obj L) hσ.symm) ≪≫
            (pullbackCompIso (TopPair.Hom.fst (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ
              (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)).hom p'.hom).app L).hom k ≫
        TopPair.twistedHomologyMap
          (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)
          ((pullback p'.hom).obj L) k ≫ h :=
  (congrArg (· ≫ h) (fiberComplTwistedHomologyMap_def L hσ b k)).trans (Category.assoc _ _ _)

/-- **Localization at the fibre commutes with maps over the base.** For a map `σ : E ⟶ E'` with
`σ ≫ p' = p` and a local system `L` on `B`, localizing the image of a class of `Hₖ(E; p*L)` in
`Hₖ(E'; p'*L)` at the fibre of `p'` over `b` is the image under
`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap` of its localization at the fibre of
`p`. -/
@[reassoc]
theorem homologyMap_overTwistedChainComplexMap_comp_fiberLocalization (hσ : σ ≫ p' = p) (b : B)
    (k : ℕ) :
    HomologicalComplex.homologyMap (overTwistedChainComplexMap L σ hσ) k ≫
        ((pullback p'.hom).obj L).fiberLocalization p' b k =
      ((pullback p.hom).obj L).fiberLocalization p b k ≫ fiberComplTwistedHomologyMap L hσ b k := by
  rw [overTwistedChainComplexMap_def, HomologicalComplex.homologyMap_comp, Category.assoc,
    twistedHomologyMap_comp_fiberLocalization σ (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b,
    fiberComplTwistedHomologyMap_def]
  -- The two coefficient comparisons agree up to unfolding the ambient space of the pair, so the
  -- naturality square of the localization in the coefficients applies as a term.
  exact twistedHomologyCoefficientMap_comp_fiberLocalization_assoc _ _ _ _ _

end Over

section LivesOver

variable (K : LocalCoefficientSystem.{u, v, max v w} R E)

/-- A class `α ∈ Hₖ(E; K)` with coefficients in a local system `K` **lives over the fundamental
class** of `M` at `b`, for a map `p : E → M`, if its localization
`Hₖ(E; K) → Hₖ(E, E ∖ p⁻¹(b); K)` at the fibre over `b` is nonzero.

For a Serre fibration over a manifold and a system pulled back from the base, the target is
identified with the homology of the fibre shifted by the dimension
(`TauCeti.TopCat.twistedHomologyComplFiberIso`), and the localization with the twisted shriek map of
the inclusion of `b`. With `K` the pullback of the orientation local system of the base, this is
Definition 2.3 of Barraud–Damian–Humilière–Oancea over a base which need not be orientable. For a
constant system it is `TauCeti.LivesOverFundamentalClass`
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_constantFunctor_iff`). -/
def LivesOverFundamentalClass (p : E → M) (b : M) {k : ℕ} (α : K.twistedHomology k) : Prop :=
  (K.fiberLocalization p b k).hom α ≠ 0

theorem livesOverFundamentalClass_iff (p : E → M) (b : M) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p b α ↔ (K.fiberLocalization p b k).hom α ≠ 0 :=
  Iff.rfl

/-- Living over the fundamental class only depends on the fibre: for maps `p : E → M` and
`p' : E → M'` with `p⁻¹(b) = p'⁻¹(b')`, a class lives over the fundamental class at `b` for `p`
exactly when it does at `b'` for `p'`. -/
theorem livesOverFundamentalClass_congr {M' : Type*} {p : E → M} {p' : E → M'} {b : M} {b' : M'}
    (h : p ⁻¹' {b} = p' ⁻¹' {b'}) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p b α ↔ K.LivesOverFundamentalClass p' b' α := by
  rw [livesOverFundamentalClass_iff, livesOverFundamentalClass_iff, fiberLocalization,
    fiberLocalization, h]

/-- The zero class does not live over the fundamental class. -/
@[simp]
theorem not_livesOverFundamentalClass_zero (p : E → M) (b : M) (k : ℕ) :
    ¬K.LivesOverFundamentalClass p b (0 : K.twistedHomology k) :=
  fun h ↦ h (map_zero _)

variable {K} in
/-- A class lives over the fundamental class at `b` if one of its scalar multiples does. -/
theorem LivesOverFundamentalClass.of_smul {p : E → M} {b : M} {k : ℕ} {α : K.twistedHomology k}
    (c : R) (h : K.LivesOverFundamentalClass p b (c • α)) : K.LivesOverFundamentalClass p b α :=
  fun h' ↦ h (by rw [map_smul, h', smul_zero])

variable {K} in
/-- **Classes living over the fundamental class pull back along morphisms of coefficients.** If
the image of `α` under a morphism `η : K ⟶ K'` of local systems lives over the fundamental class at
`b`, then so does `α`. -/
theorem LivesOverFundamentalClass.of_twistedHomologyCoefficientMap
    {K' : LocalCoefficientSystem.{u, v, max v w} R E} (η : K ⟶ K') {p : E → M} {b : M} {k : ℕ}
    {α : K.twistedHomology k}
    (h : K'.LivesOverFundamentalClass p b ((twistedHomologyCoefficientMap η k).hom α)) :
    K.LivesOverFundamentalClass p b α := by
  intro h'
  apply h
  rw [← ModuleCat.comp_apply, twistedHomologyCoefficientMap_comp_fiberLocalization,
    ModuleCat.comp_apply, h', map_zero]

variable {K} in
/-- **Living over the fundamental class is invariant under isomorphisms of coefficients**: for an
isomorphism `e : K ≅ K'` of local systems on `E`, the image of `α` under `e` lives over the
fundamental class at `b` exactly when `α` does. -/
theorem livesOverFundamentalClass_twistedHomologyCoefficientMap_iff
    {K' : LocalCoefficientSystem.{u, v, max v w} R E} (e : K ≅ K') {p : E → M} {b : M} {k : ℕ}
    (α : K.twistedHomology k) :
    K'.LivesOverFundamentalClass p b ((twistedHomologyCoefficientMap e.hom k).hom α) ↔
      K.LivesOverFundamentalClass p b α := by
  rw [livesOverFundamentalClass_iff, livesOverFundamentalClass_iff, ← ModuleCat.comp_apply,
    twistedHomologyCoefficientMap_comp_fiberLocalization, ModuleCat.comp_apply]
  let P := TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)
  exact not_congr (Iso.toLinearEquiv
    ⟨P.twistedHomologyCoefficientMap e.hom k, P.twistedHomologyCoefficientMap e.inv k,
      P.twistedHomologyCoefficientMap_hom_inv_id e k,
      P.twistedHomologyCoefficientMap_inv_hom_id e k⟩).map_eq_zero_iff

/-- **Classes living over the fundamental class pull back along maps over the base.** If
`σ : E ⟶ E'` satisfies `p' ∘ σ = p`, `K'` is a local system on `E'` and `σ_* α` lives over the
fundamental class at `b` for `p'`, then `α`, with coefficients `σ*K'`, lives over the fundamental
class at `b` for `p`. -/
theorem LivesOverFundamentalClass.of_twistedHomologyMap (σ : E ⟶ E') {p : E → M} {p' : E' → M}
    (h : p' ∘ σ = p) {b : M} {K' : LocalCoefficientSystem.{u, v, max v w} R E'} {k : ℕ}
    {α : ((pullback σ.hom).obj K').twistedHomology k}
    (hα : K'.LivesOverFundamentalClass p' b ((twistedHomologyMap σ K' k).hom α)) :
    ((pullback σ.hom).obj K').LivesOverFundamentalClass p b α := by
  intro h'
  apply hα
  -- The relative group of `E'` is stated on the ambient space of a pair, which is `E'` only up to
  -- unfolding, so the naturality square is applied as a term rather than by rewriting.
  exact (congrArg (fun φ ↦ φ.hom α) (twistedHomologyMap_comp_fiberLocalization σ h b K' k)).trans
    ((congrArg (TopPair.twistedHomologyMap (fiberComplPairMap σ h b) K' k).hom h').trans
      (map_zero _))

/-- If the image `p_* α ∈ Hₖ(M; L)` of a class `α ∈ Hₖ(E; p*L)` lives over the fundamental class
at `b` for the identity of `M`, then `α` lives over the fundamental class at `b` for `p`. -/
theorem LivesOverFundamentalClass.of_twistedHomologyMap_proj {B : TopCat.{v}} (p : E ⟶ B)
    {b : B} {L : LocalCoefficientSystem.{u, v, max v w} R B} {k : ℕ}
    {α : ((pullback p.hom).obj L).twistedHomology k}
    (hα : L.LivesOverFundamentalClass id b ((twistedHomologyMap p L k).hom α)) :
    ((pullback p.hom).obj L).LivesOverFundamentalClass p b α :=
  .of_twistedHomologyMap p (Function.id_comp _) hα

end LivesOver

section OverLivesOver

variable {B : TopCat.{v}} {p : E ⟶ B} {p' : E' ⟶ B}
  (L : LocalCoefficientSystem.{u, v, max v w} R B) {σ : E ⟶ E'}

/-- **Classes living over the fundamental class pull back along maps over the base, with
pulled-back coefficients.** For a map `σ : E ⟶ E'` with `σ ≫ p' = p` and a local system `L` on
`B`, if the image of `α ∈ Hₖ(E; p*L)` in `Hₖ(E'; p'*L)` lives over the fundamental class at `b`
for `p'`, then `α` lives over the fundamental class at `b` for `p`. -/
theorem LivesOverFundamentalClass.of_homologyMap_overTwistedChainComplexMap (hσ : σ ≫ p' = p)
    {b : B} {k : ℕ} {α : ((pullback p.hom).obj L).twistedHomology k}
    (hα : ((pullback p'.hom).obj L).LivesOverFundamentalClass p' b
      ((HomologicalComplex.homologyMap (overTwistedChainComplexMap L σ hσ) k).hom α)) :
    ((pullback p.hom).obj L).LivesOverFundamentalClass p b α := by
  intro h'
  apply hα
  rw [← ModuleCat.comp_apply,
    homologyMap_overTwistedChainComplexMap_comp_fiberLocalization L hσ b k, ModuleCat.comp_apply,
    h', map_zero]

/-- **Maps over the base with a left inverse up to fibrewise homotopy preserve and reflect classes
living over the fundamental class, with pulled-back coefficients.** Let `σ : E ⟶ E'` and
`τ : E' ⟶ E` be maps over `B`, with `σ ≫ p' = p` and `τ ≫ p = p'`, such that `τ ∘ σ` is homotopic
to the identity of `E` through maps over `B`, and let `L` be a local system on `B`. Then the image
of `α ∈ Hₖ(E; p*L)` in `Hₖ(E'; p'*L)` lives over the fundamental class at `b` for `p'` exactly when
`α` lives over the fundamental class at `b` for `p`. -/
theorem livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff_of_homotopicWith
    (hσ : σ ≫ p' = p) (τ : E' ⟶ E) (hτ : τ ≫ p = p')
    (hστ : (τ.hom.comp σ.hom).HomotopicWith (ContinuousMap.id E) fun f ↦ p.hom.comp f = p.hom)
    (b : B) {k : ℕ} (α : ((pullback p.hom).obj L).twistedHomology k) :
    ((pullback p'.hom).obj L).LivesOverFundamentalClass p' b
        ((HomologicalComplex.homologyMap (overTwistedChainComplexMap L σ hσ) k).hom α) ↔
      ((pullback p.hom).obj L).LivesOverFundamentalClass p b α := by
  refine ⟨LivesOverFundamentalClass.of_homologyMap_overTwistedChainComplexMap L hσ, fun hα ↦ ?_⟩
  obtain ⟨H⟩ := hστ
  -- `τ` lies over `B` on the nose, so the homotopy from `τ ≫ p` to `p'` is constant.
  let G : TopCat.Homotopy (τ ≫ p) p' :=
    (ContinuousMap.Homotopy.refl (τ ≫ p).hom).cast rfl (congrArg TopCat.Hom.hom hτ)
  -- The fibrewise homotopy from `τ ∘ σ` to the identity and `G` both trace constant paths in `B`,
  -- so transport along them in `L` agrees, and `τ_* ∘ σ_*` is the identity of `Hₖ(E; p*L)`.
  have hp (x : E) : p (τ (σ x)) = p x := by
    rw [← ConcreteCategory.comp_apply, hτ, ← ConcreteCategory.comp_apply, hσ]
  have key := homologyMap_overTwistedChainComplexMap_eq_comp L σ hσ (𝟙 E) (Category.id_comp p) τ G
    H.toHomotopy (fun x ↦ by
      congr 2
      ext t
      exact (apply_homotopyWith H t x).trans (hp x).symm) k
  rw [overTwistedChainComplexMap_id, HomologicalComplex.homologyMap_id] at key
  have hα' := congrArg (fun φ ↦ φ.hom α) key
  simp only [ModuleCat.id_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at hα'
  rw [hα'] at hα
  exact (LivesOverFundamentalClass.of_twistedHomologyMap τ (congrArg (fun g : E' ⟶ B ↦ ⇑g) hτ)
    hα).of_twistedHomologyCoefficientMap _

end OverLivesOver

section Constant

variable {E : TopCat.{v}} {M : Type v}

/-- **With constant coefficients, living over the fundamental class is the untwisted notion.** For
the constant local system with fibre `N` on `E`, a class `α` of twisted homology lives over the
fundamental class at `b` exactly when its image in ordinary homology with coefficients in `N`
(`TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso`) does, in the sense of
`TauCeti.LivesOverFundamentalClass`. -/
theorem livesOverFundamentalClass_constantFunctor_iff (N : ModuleCat.{v} R) (p : E → M) (b : M)
    {k : ℕ} (α : ((constantFunctor E).obj N).twistedHomology k) :
    ((constantFunctor E).obj N).LivesOverFundamentalClass p b α ↔
      TauCeti.LivesOverFundamentalClass N p b ((twistedHomologyConstantIso E N k).hom.hom α) := by
  have h := congrArg (fun φ ↦ φ.hom α)
    ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyπ_comp_twistedHomologyConstantIso_hom
      N k)
  -- The untwisted localization is stated on `TopCat.of E`, which is `E` only up to unfolding, so
  -- the two sides are compared as terms rather than by rewriting.
  exact ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyConstantIso N
    k).toLinearEquiv.map_ne_zero_iff.symm.trans <| (Iff.of_eq (congrArg (· ≠ 0) h)).trans
      (TauCeti.livesOverFundamentalClass_iff N p b _).symm

end Constant

end TauCeti.LocalCoefficientSystem

namespace TauCeti.FiberHomotopyEquiv

open LocalCoefficientSystem

variable {R : Type u} [Ring R] {E E' B : TopCat.{v}} {p : E ⟶ B} {p' : E' ⟶ B}

/-- **A fibre homotopy equivalence preserves and reflects classes living over the fundamental
class, with pulled-back coefficients.** For a fibre homotopy equivalence `Φ` from `p : E ⟶ B` to
`p' : E' ⟶ B` and a local system `L` on `B`, the image under `Φ` of a class `α ∈ Hₖ(E; p*L)` in
`Hₖ(E'; p'*L)` lives over the fundamental class at `b` for `p'` exactly when `α` lives over the
fundamental class at `b` for `p`. With `L` the orientation local system of a base which need not
be orientable, this compares a fibration with its Moore-path replacement. -/
theorem livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff
    (Φ : FiberHomotopyEquiv p.hom p'.hom) (L : LocalCoefficientSystem.{u, v, max v w} R B)
    (b : B) {k : ℕ} (α : ((LocalCoefficientSystem.pullback p.hom).obj L).twistedHomology k) :
    ((LocalCoefficientSystem.pullback p'.hom).obj L).LivesOverFundamentalClass p' b
        ((HomologicalComplex.homologyMap (overTwistedChainComplexMap L (TopCat.ofHom Φ.toFun)
          (TopCat.hom_ext Φ.comp_toFun)) k).hom α) ↔
      ((LocalCoefficientSystem.pullback p.hom).obj L).LivesOverFundamentalClass p b α :=
  livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff_of_homotopicWith L
    (σ := TopCat.ofHom Φ.toFun) (TopCat.hom_ext Φ.comp_toFun) (TopCat.ofHom Φ.invFun)
    (TopCat.hom_ext Φ.comp_invFun) Φ.left_inv b α

end TauCeti.FiberHomotopyEquiv
