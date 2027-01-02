/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.FundamentalGroup
public import TauCeti.RepresentationTheory.Coinvariants.Congr
public import TauCeti.RepresentationTheory.Coinvariants.Restriction

/-!
# Inner twists and the algebraic fundamental group

Let `G` and `G'` be reductive groups over a field `k`, and let `ψ : G ≃ G'` be an inner twist: an
isomorphism over the algebraic closure such that, for every absolute Galois automorphism `σ`, the
isomorphisms `σ(ψ)` and `ψ` differ by an inner automorphism (`TauCeti.GaloisPoints.IsInnerTwist`).
Then `G` and `G'` have the same based root datum with its Galois action, and the same algebraic
fundamental group as a Galois module. The Galois modules of cocharacters of maximal tori of `G` and
`G'` are not isomorphic in general, not even for `G' = G`.

The isomorphism `π₁(G) ≃ π₁(G')` is `TauCeti.AbsoluteRootData.fundamentalGroupEquiv`. It is defined
for every isomorphism over the algebraic closure, and it does not depend on a choice of points
conjugating the maximal tori. The assumption that `ψ` is an inner twist makes it equivariant: the
actions of `σ` on the two sides differ by an inner automorphism, which acts on the cocharacters
through the Weyl group, and the Weyl group acts trivially on the quotient by the coroots.

For a group over a local field, the Kottwitz homomorphism takes values in the coinvariants of
`π₁(G)` under the inertia group, and the Kottwitz map on `B(G)` in those under the full Galois
group. The isomorphism on coinvariants is given here for every homomorphism `f : Γ → Gal(k)`, and it
is compatible with a change of `Γ`.

As in the other files on absolute root data, `ψ` is given by its coordinate map `e`, from the
coordinate algebra of `G'` to that of `G`. The case `G' = G`, with `ψ` the identity
(`TauCeti.GaloisPoints.isInnerTwist_refl`), compares two maximal tori of one group.

## Main definitions

* `TauCeti.AbsoluteRootData.fundamentalGroupRepresentationEquiv`: the isomorphism of Galois modules
  `π₁(G) ≃ π₁(G')` of an inner twist.
* `TauCeti.AbsoluteRootData.fundamentalGroupCoinvariantsEquiv`: the isomorphism
  `π₁(G)_Γ ≃ π₁(G')_Γ` for a homomorphism from `Γ` to the absolute Galois group.

## Main results

* `TauCeti.AbsoluteRootData.autCongr_comparison_comp_galoisAction`: the canonical equivalence of
  based root data of an inner twist commutes with the Galois actions.
* `TauCeti.AbsoluteRootData.autCongr_comparison_dualGaloisAction_of_isInnerTwist`: so does the
  equivalence of the dual based root data. For the action of a group over the Galois group, such as
  a Weil group, this is `TauCeti.AbsoluteRootData.dualGaloisAction_comp_eq_autCongr`.
* `TauCeti.AbsoluteRootData.ker_galoisAction_eq_of_isInnerTwist`: the same Galois automorphisms act
  trivially on the based root data of `G` and `G'`.
* `TauCeti.AbsoluteRootData.fundamentalGroupRepresentationEquiv_trans_conjIso` and
  `TauCeti.AbsoluteRootData.fundamentalGroupCoinvariantsEquiv_trans_conjIso`: the isomorphisms of
  Galois modules and on coinvariants only depend on `ψ` up to inner automorphisms.
* `TauCeti.AbsoluteRootData.compMap_fundamentalGroupCoinvariantsEquiv`: the isomorphisms on
  coinvariants commute with the projections `π₁(G)_Γ' → π₁(G)_Γ`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math. J.
  171 (2022), Notational conventions, for the invariance of the algebraic fundamental group under
  inner twists.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1.
* T. A. Springer, *Reductive groups*, §3.2.
-/

public section

open CategoryTheory RootPairing TauCeti.GaloisPoints
open Representation (Coinvariants)

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H H' H'' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H' ι' X' Y')
  (D'' : AbsoluteRootData H'' ι'' X'' Y'')
  {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
  {e' : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H''.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj}

/-! ### The based root datum -/

/-- **Inner forms have the same based root datum with its Galois action**: the canonical equivalence
of based root data given by an inner twist carries one Galois action to the other. -/
theorem autCongr_comparison_comp_galoisAction (h : IsInnerTwist e) :
    ((D.comparison D' e).autCongr : D.rootDatum.Aut →* D'.rootDatum.Aut).comp D.galoisAction =
      D'.galoisAction :=
  MonoidHom.ext fun σ ↦ (isInnerTwist_iff.mp h σ).elim fun _ hg ↦
    D.autCongr_comparison_galoisAction D' hg

/-- **Inner forms have the same dual based root datum with its Galois action.** This determines the
L-group. -/
theorem autCongr_comparison_dualGaloisAction_of_isInnerTwist (h : IsInnerTwist e)
    (σ : Field.absoluteGaloisGroup k) :
    (RootPairing.Equiv.symm _ _ (D.comparison D' e).flip).autCongr
        (D.base.dualGaloisAction D.basedGaloisAction σ : D.rootDatum.flip.Aut) =
      D'.base.dualGaloisAction D'.basedGaloisAction σ :=
  (isInnerTwist_iff.mp h σ).elim fun _ hg ↦ D.autCongr_comparison_dualGaloisAction D' hg

/-- **Inner forms have the same dual based root datum with the action of a group over the Galois
group**, for example of the Weil group of a number field. -/
theorem dualGaloisAction_comp_eq_autCongr (h : IsInnerTwist e) {W : Type*} [Monoid W]
    (f : W →* Field.absoluteGaloisGroup k) (w : W) :
    (D'.base.dualGaloisAction (D'.basedGaloisAction.comp f) w : D'.rootDatum.flip.Aut) =
      (RootPairing.Equiv.symm _ _ (D.comparison D' e).flip).autCongr
        (D.base.dualGaloisAction (D.basedGaloisAction.comp f) w : D.rootDatum.flip.Aut) := by
  simpa using (D.autCongr_comparison_dualGaloisAction_of_isInnerTwist D' h (f w)).symm

/-- **The Galois automorphisms which act trivially on the based root datum are the same for inner
forms.** -/
theorem ker_galoisAction_eq_of_isInnerTwist (h : IsInnerTwist e) :
    D.galoisAction.ker = D'.galoisAction.ker :=
  Subgroup.ext fun σ ↦ (isInnerTwist_iff.mp h σ).elim fun _ hg ↦ D.galoisAction_eq_one_congr D' hg

/-! ### The algebraic fundamental group -/

/-- **An inner twist identifies the algebraic fundamental groups as Galois modules**: the
isomorphism `TauCeti.AbsoluteRootData.fundamentalGroupEquiv`, which commutes with the Galois
actions. -/
noncomputable def fundamentalGroupRepresentationEquiv (h : IsInnerTwist e) :
    D.fundamentalGroupRepresentation.Equiv D'.fundamentalGroupRepresentation :=
  .mk (D.fundamentalGroupEquiv D' e) fun σ ↦ LinearMap.ext fun c ↦
    (isInnerTwist_iff.mp h σ).elim fun _ hg ↦
      D.fundamentalGroupEquiv_fundamentalGroupRepresentation D' hg c

/-- The isomorphism of Galois modules of an inner twist is the canonical isomorphism. -/
@[simp]
theorem fundamentalGroupRepresentationEquiv_apply (h : IsInnerTwist e) (c : D.fundamentalGroup) :
    D.fundamentalGroupRepresentationEquiv D' h c = D.fundamentalGroupEquiv D' e c :=
  (rfl)

/-- The isomorphism of Galois modules for an absolute root datum and itself, through the identity of
`G`, is the identity. -/
@[simp]
theorem fundamentalGroupRepresentationEquiv_self :
    D.fundamentalGroupRepresentationEquiv D (isInnerTwist_refl _ _) = .refl _ := by
  ext c
  simp

/-- **The isomorphism of Galois modules only depends on the inner twist `ψ` up to inner
automorphisms of `G`**: `ψ` and `ψ ∘ Ad(g)` give the same one. -/
@[simp]
theorem fundamentalGroupRepresentationEquiv_trans_conjIso (h : IsInnerTwist e)
    (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    D.fundamentalGroupRepresentationEquiv D' ((isInnerTwist_conjIso g).trans h) =
      D.fundamentalGroupRepresentationEquiv D' h := by
  ext c
  simp

/-- **Inner automorphisms of `G` induce the identity of the Galois module `π₁(G)`.** -/
@[simp]
theorem fundamentalGroupRepresentationEquiv_conjIso
    (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    D.fundamentalGroupRepresentationEquiv D (isInnerTwist_conjIso g) = .refl _ := by
  ext c
  simp

/-- **The isomorphisms of Galois modules of inner twists compose.** -/
@[simp]
theorem fundamentalGroupRepresentationEquiv_trans (h : IsInnerTwist e) (h' : IsInnerTwist e') :
    (D.fundamentalGroupRepresentationEquiv D' h).trans
        (D'.fundamentalGroupRepresentationEquiv D'' h') =
      D.fundamentalGroupRepresentationEquiv D'' (h.trans h') := by
  ext c
  simp

/-- The inverse of the isomorphism of Galois modules of an inner twist is that of the inverse inner
twist. -/
@[simp]
theorem fundamentalGroupRepresentationEquiv_symm (h : IsInnerTwist e) :
    (D.fundamentalGroupRepresentationEquiv D' h).symm =
      D'.fundamentalGroupRepresentationEquiv D h.symm := by
  ext c
  apply EquivLike.injective (D.fundamentalGroupRepresentationEquiv D' h)
  simp

/-! ### Coinvariants -/

variable {Γ Γ' : Type*} [Monoid Γ] [Monoid Γ'] (f : Γ →* Field.absoluteGaloisGroup k)

/-- **An inner twist identifies the coinvariants of the algebraic fundamental groups** for every
monoid `Γ` acting through a homomorphism `f` to the absolute Galois group. For the inclusion of the
inertia group this is the isomorphism `π₁(G)_I ≃ π₁(G')_I`, and for `f` the identity it is the
isomorphism of the Galois coinvariants. -/
noncomputable def fundamentalGroupCoinvariantsEquiv (h : IsInnerTwist e) :
    Coinvariants (D.fundamentalGroupRepresentation.comp f) ≃ₗ[ℤ]
      Coinvariants (D'.fundamentalGroupRepresentation.comp f) :=
  Coinvariants.congr ((D.fundamentalGroupRepresentationEquiv D' h).res f)

/-- The isomorphism on coinvariants is `Representation.Coinvariants.congr` of the isomorphism of
Galois modules, restricted along `f`. -/
theorem fundamentalGroupCoinvariantsEquiv_def (h : IsInnerTwist e) :
    D.fundamentalGroupCoinvariantsEquiv D' f h =
      Coinvariants.congr ((D.fundamentalGroupRepresentationEquiv D' h).res f) :=
  (rfl)

/-- The isomorphism on coinvariants is induced by the canonical isomorphism of algebraic fundamental
groups. -/
@[simp]
theorem fundamentalGroupCoinvariantsEquiv_mk (h : IsInnerTwist e) (c : D.fundamentalGroup) :
    D.fundamentalGroupCoinvariantsEquiv D' f h (Coinvariants.mk _ c) =
      Coinvariants.mk _ (D.fundamentalGroupEquiv D' e c) := by
  rw [fundamentalGroupCoinvariantsEquiv]
  -- The semiring structure on `ℤ` is found through its commutative ring structure in the general
  -- lemma, and directly here. The two agree only after unfolding, so `rw` does not apply the lemma.
  exact (Coinvariants.congr_mk _ c).trans <| by
    rw [Representation.Equiv.res_apply, fundamentalGroupRepresentationEquiv_apply]

/-- The isomorphism on coinvariants for an absolute root datum and itself, through the identity of
`G`, is the identity. -/
@[simp]
theorem fundamentalGroupCoinvariantsEquiv_self :
    D.fundamentalGroupCoinvariantsEquiv D f (isInnerTwist_refl _ _) = .refl ℤ _ := by
  rw [fundamentalGroupCoinvariantsEquiv_def, fundamentalGroupRepresentationEquiv_self,
    Representation.Equiv.res_refl]
  exact Coinvariants.congr_refl _

/-- **The isomorphism on coinvariants only depends on the inner twist `ψ` up to inner automorphisms
of `G`**: `ψ` and `ψ ∘ Ad(g)` give the same one. -/
@[simp]
theorem fundamentalGroupCoinvariantsEquiv_trans_conjIso (h : IsInnerTwist e)
    (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    D.fundamentalGroupCoinvariantsEquiv D' f ((isInnerTwist_conjIso g).trans h) =
      D.fundamentalGroupCoinvariantsEquiv D' f h := by
  rw [fundamentalGroupCoinvariantsEquiv_def, fundamentalGroupRepresentationEquiv_trans_conjIso,
    fundamentalGroupCoinvariantsEquiv_def]

/-- Inner automorphisms of `G` induce the identity on the coinvariants of `π₁(G)`. -/
@[simp]
theorem fundamentalGroupCoinvariantsEquiv_conjIso
    (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    D.fundamentalGroupCoinvariantsEquiv D f (isInnerTwist_conjIso g) = .refl ℤ _ := by
  rw [fundamentalGroupCoinvariantsEquiv_def, fundamentalGroupRepresentationEquiv_conjIso,
    Representation.Equiv.res_refl]
  exact Coinvariants.congr_refl _

/-- The isomorphisms on coinvariants compose. -/
@[simp]
theorem fundamentalGroupCoinvariantsEquiv_trans (h : IsInnerTwist e) (h' : IsInnerTwist e') :
    (D.fundamentalGroupCoinvariantsEquiv D' f h).trans
        (D'.fundamentalGroupCoinvariantsEquiv D'' f h') =
      D.fundamentalGroupCoinvariantsEquiv D'' f (h.trans h') := by
  rw [fundamentalGroupCoinvariantsEquiv_def, fundamentalGroupCoinvariantsEquiv_def,
    fundamentalGroupCoinvariantsEquiv_def, ← D.fundamentalGroupRepresentationEquiv_trans D' D'',
    Representation.Equiv.res_trans]
  exact (Coinvariants.congr_trans _ _).symm

/-- The isomorphisms on coinvariants compose, applied to a class. -/
@[simp]
theorem fundamentalGroupCoinvariantsEquiv_fundamentalGroupCoinvariantsEquiv_apply
    (h : IsInnerTwist e) (h' : IsInnerTwist e')
    (c : Coinvariants (D.fundamentalGroupRepresentation.comp f)) :
    D'.fundamentalGroupCoinvariantsEquiv D'' f h' (D.fundamentalGroupCoinvariantsEquiv D' f h c) =
      D.fundamentalGroupCoinvariantsEquiv D'' f (h.trans h') c := by
  rw [← LinearEquiv.trans_apply, fundamentalGroupCoinvariantsEquiv_trans]

/-- The inverse of the isomorphism on coinvariants is that of the inverse inner twist. -/
@[simp]
theorem fundamentalGroupCoinvariantsEquiv_symm (h : IsInnerTwist e) :
    (D.fundamentalGroupCoinvariantsEquiv D' f h).symm =
      D'.fundamentalGroupCoinvariantsEquiv D f h.symm := by
  have hres : ((D.fundamentalGroupRepresentationEquiv D' h).res f).symm =
      (D'.fundamentalGroupRepresentationEquiv D h.symm).res f := by
    ext c
    apply EquivLike.injective ((D.fundamentalGroupRepresentationEquiv D' h).res f)
    simp
  rw [fundamentalGroupCoinvariantsEquiv_def, fundamentalGroupCoinvariantsEquiv_def, ← hres]
  exact (Coinvariants.congr_symm _).symm

/-- **The isomorphisms on coinvariants commute with a change of the acting monoid**, for instance
with the projection from the coinvariants under inertia to those under the Galois group. -/
@[simp]
theorem compMap_fundamentalGroupCoinvariantsEquiv (φ : Γ' →* Γ) (h : IsInnerTwist e)
    (c : Coinvariants (D.fundamentalGroupRepresentation.comp (f.comp φ))) :
    Coinvariants.compMap (D'.fundamentalGroupRepresentation.comp f) φ
        (MonoidHom.comp_assoc φ f _).symm
        (D.fundamentalGroupCoinvariantsEquiv D' (f.comp φ) h c) =
      D.fundamentalGroupCoinvariantsEquiv D' f h
        (Coinvariants.compMap (D.fundamentalGroupRepresentation.comp f) φ
          (MonoidHom.comp_assoc φ f _).symm c) := by
  have h' := Coinvariants.compMap_comp_map (D.fundamentalGroupRepresentation.comp f) φ
    (MonoidHom.comp_assoc φ f _).symm
    ((D.fundamentalGroupRepresentationEquiv D' h).res f).toIntertwiningMap
    (MonoidHom.comp_assoc φ f _).symm
    (f' := ((D.fundamentalGroupRepresentationEquiv D' h).res (f.comp φ)).toIntertwiningMap)
    fun c ↦ by simp
  rw [← Coinvariants.toLinearMap_congr, ← Coinvariants.toLinearMap_congr] at h'
  rw [fundamentalGroupCoinvariantsEquiv, fundamentalGroupCoinvariantsEquiv]
  -- As in `fundamentalGroupCoinvariantsEquiv_mk`, the structures on `ℤ` agree after unfolding.
  exact LinearMap.congr_fun h' c

end TauCeti.AbsoluteRootData
