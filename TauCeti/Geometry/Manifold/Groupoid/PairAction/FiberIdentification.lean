/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.PairAction.Equivalence

/-!
# Smooth actions of the pair groupoid without a base point

Let `M` be a Hausdorff second-countable smooth manifold. The trivialisation `X ≅ M × p⁻¹(m₀)` of a
smooth action of the pair groupoid of `M` on `p : X → M` depends on the choice of a point `m₀`. This
file states the correspondence without a base point: a smooth action is a coherent family of
identifications of the fibres of `p`, bijections `θ m n : p⁻¹(m) ≃ p⁻¹(n)` with
`θ n k ∘ θ m n = θ m k`, for which the total map

`X × M → X`, `(x, n) ↦ θ (p x) n x`

is smooth (`TauCeti.PairGroupoid.isLieGroupoidAction_ofFiberIdentification_iff`).
The total map is defined on the whole product `X × M`, so its smoothness involves neither the fibre
product on which an action is defined nor the manifold structures of the fibres. The equivariant
maps are the maps commuting with the identifications
(`TauCeti.GroupoidAction.isEquivariant_codiscrete_iff`).

In terms of the equivalence of categories `TauCeti.PairGroupoid.equivalence`, the identifications
are natural isomorphisms `fiberFunctor m ≅ fiberFunctor n` between the fibre functors at any two
points (`TauCeti.PairGroupoid.fiberFunctorIso`), and they are coherent
(`TauCeti.PairGroupoid.fiberFunctorIso_trans`). So the equivalence does not depend on the base
point, up to a coherent choice of natural isomorphisms.

## Main definitions

* `TauCeti.PairGroupoid.fiberIso`: the transport between two fibres, as an isomorphism of manifolds.
* `TauCeti.PairGroupoid.fiberFunctorIso`: the natural isomorphism between the fibre functors at two
  points.

## Main results

* `TauCeti.PairGroupoid.isLieGroupoidAction_iff_contMDiff_act`: an action of the pair groupoid on a
  smooth map `p : X → M` is smooth exactly when `(x, n) ↦ (n, p x) · x` is smooth on `X × M`.
* `TauCeti.PairGroupoid.isLieGroupoidAction_ofFiberIdentification_iff`: the action
  given by coherent identifications of the fibres is smooth exactly when their total map is.
* `TauCeti.PairGroupoid.fiberFunctorIso_refl`, `TauCeti.PairGroupoid.fiberFunctorIso_symm`,
  `TauCeti.PairGroupoid.fiberFunctorIso_trans`: the coherence of the natural isomorphisms.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

universe u v w

namespace TauCeti.PairGroupoid

/-! ### Smoothness of the total map -/

section Smooth

variable {E H EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  (K : ModelWithCorners ℝ EX HX) [K.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  {p : X → Codiscrete M}

/-- **Smoothness of an action of the pair groupoid, without a base point.** An action of the pair
groupoid of `M` on a smooth map `p : X → M` is smooth exactly when the map `(x, n) ↦ (n, p x) · x`,
which moves the point `x` to the fibre over `n`, is smooth on `X × M`. -/
theorem isLieGroupoidAction_iff_contMDiff_act [GroupoidAction (Codiscrete M) p]
    (hp : ContMDiff K I ∞ p) :
    IsLieGroupoidAction I (I.prod I) K p ↔
      ContMDiff (K.prod I) K ∞ fun q : X × M ↦
        GroupoidAction.act (⟨p q.1, Codiscrete.mk q.2, default⟩ : Quiver.Total (Codiscrete M))
          q.1 rfl := by
  refine ⟨fun _ ↦ ?_, fun h ↦ isLieGroupoidAction_of_eq I (I.prod I) hp
    (Φ := fun r ↦ GroupoidAction.act
      (⟨p r.2, r.1.right, default⟩ : Quiver.Total (Codiscrete M)) r.2 rfl) ?_ fun r ↦ ?_⟩
  · have ha : ContMDiff (K.prod I) (I.prod I) ∞ fun q : X × M ↦
        (⟨p q.1, Codiscrete.mk q.2, default⟩ : Quiver.Total (Codiscrete M)) :=
      contMDiff_arrows_iff.2 ⟨hp.comp contMDiff_fst, contMDiff_objects_iff.2 contMDiff_snd⟩
    exact ha.groupoidAct I (I.prod I) le_rfl contMDiff_fst fun _ ↦ rfl
  · exact h.comp <| contMDiff_snd.prodMk <| (contMDiff_objects_iff.1
      (IsLieGroupoid.contMDiff_target I (I.prod I) (Codiscrete M))).comp contMDiff_fst
  · obtain ⟨⟨⟨m, n, f⟩, x⟩, h : m = p x⟩ := r
    subst h
    exact GroupoidAction.act_congr (congrArg (Quiver.Total.mk _ _) (Subsingleton.elim _ _)) rfl _ _

/-- **Smooth actions of the pair groupoid are smooth coherent identifications of the fibres.** For a
smooth map `p : X → M` and bijections `θ m n : p⁻¹(m) ≃ p⁻¹(n)` with `θ n k ∘ θ m n = θ m k`, the
corresponding action of the pair groupoid is smooth exactly when `(x, n) ↦ θ (p x) n x` is smooth on
`X × M`. -/
theorem isLieGroupoidAction_ofFiberIdentification_iff (hp : ContMDiff K I ∞ p)
    (θ : ∀ m n : M, {x : X // p x = Codiscrete.mk m} ≃ {x : X // p x = Codiscrete.mk n})
    (hθ : ∀ m n k y, θ n k (θ m n y) = θ m k y) :
    letI := GroupoidAction.ofFiberIdentification θ hθ
    IsLieGroupoidAction I (I.prod I) K p ↔
      ContMDiff (K.prod I) K ∞ fun q : X × M ↦ (θ (p q.1).as q.2 ⟨q.1, rfl⟩ : X) :=
  letI := GroupoidAction.ofFiberIdentification θ hθ
  (isLieGroupoidAction_iff_contMDiff_act I K hp).trans <| contMDiff_congr fun q ↦
    GroupoidAction.act_ofFiberIdentification θ hθ ⟨p q.1, Codiscrete.mk q.2, default⟩ q.1 rfl

end Smooth

/-! ### Independence of the fibre functor from the base point -/

section FiberFunctor

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- The transport `y ↦ (n, m) · y` from the fibre over `m` to the fibre over `n` of a smooth action
of the pair groupoid, as an isomorphism of manifolds. -/
def fiberIso (m n : M) (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M)) :
    (fiberFunctor I m).obj X ≅ (fiberFunctor I n).obj X :=
  ManifoldCat.isoOfDiffeomorph <| IsLieGroupoidAction.fiberDiffeomorph I (I.prod I)
    (default : Codiscrete.mk m ⟶ Codiscrete.mk n)
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m))
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk n))

/-- The isomorphism between the fibres over `m` and `n` is the transport. -/
@[simp]
theorem fiberIso_hom_apply (m n : M)
    (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M))
    (y : {x : X // X.anchor x = Codiscrete.mk m}) :
    (fiberIso I m n X).hom y =
      GroupoidAction.fiberMap (default : Codiscrete.mk m ⟶ Codiscrete.mk n) y :=
  IsLieGroupoidAction.fiberDiffeomorph_apply I (I.prod I) default
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m))
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk n)) y

/-- The inverse of the isomorphism between the fibres over `m` and `n` is the transport back. -/
@[simp]
theorem fiberIso_inv_apply (m n : M)
    (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M))
    (y : {x : X // X.anchor x = Codiscrete.mk n}) :
    (fiberIso I m n X).inv y =
      GroupoidAction.fiberMap (default : Codiscrete.mk n ⟶ Codiscrete.mk m) y :=
  (IsLieGroupoidAction.fiberDiffeomorph_symm_apply I (I.prod I) default
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m))
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk n)) y).trans <|
      congrArg (GroupoidAction.fiberMap · y) (Subsingleton.elim _ _)

/-- **The fibre functor does not depend on the base point.** The natural isomorphism between the
fibre functors at `m` and at `n`: on a smooth action it is the transport `y ↦ (n, m) · y` from the
fibre over `m` to the fibre over `n`. -/
def fiberFunctorIso (m n : M) :
    (fiberFunctor I m : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ _) ≅
      fiberFunctor I n :=
  NatIso.ofComponents (fiberIso I m n) fun {X Y} φ ↦ ManifoldCat.hom_ext <| ContMDiffMap.ext
    fun (y : {x : X // X.anchor x = Codiscrete.mk m}) ↦
      (fiberIso_hom_apply I m n Y (φ.isEquivariant.fiberRestrict _ y)).trans <|
        (φ.isEquivariant.fiberRestrict_fiberMap default y).symm.trans <|
          congrArg (φ.isEquivariant.fiberRestrict _) (fiberIso_hom_apply I m n X y).symm

/-- The natural isomorphism between the fibre functors is the transport between the fibres. -/
@[simp]
theorem fiberFunctorIso_hom_app (m n : M)
    (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M)) :
    (fiberFunctorIso I m n).hom.app X = (fiberIso I m n X).hom :=
  (rfl)

/-- The inverse of the natural isomorphism between the fibre functors is the transport back. -/
@[simp]
theorem fiberFunctorIso_inv_app (m n : M)
    (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M)) :
    (fiberFunctorIso I m n).inv.app X = (fiberIso I m n X).inv :=
  (rfl)

/-- The natural isomorphism from the fibre functor at `m` to itself is the identity. -/
@[simp]
theorem fiberFunctorIso_refl (m : M) :
    (fiberFunctorIso I m m :
      (fiberFunctor I m : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ _) ≅ _) =
      Iso.refl _ :=
  Iso.ext <| NatTrans.ext <| funext fun X ↦ ManifoldCat.hom_ext <| ContMDiffMap.ext
    fun (y : {x : X // X.anchor x = Codiscrete.mk m}) ↦
      (fiberIso_hom_apply I m m X y).trans (GroupoidAction.fiberMap_codiscrete_self _ y)

/-- **The natural isomorphisms between the fibre functors are coherent**: passing from `m` to `n`
and then to `k` is passing from `m` to `k`. -/
@[simp]
theorem fiberFunctorIso_trans (m n k : M) :
    (fiberFunctorIso I m n :
      (fiberFunctor I m : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ _) ≅ _) ≪≫
      fiberFunctorIso I n k = fiberFunctorIso I m k :=
  Iso.ext <| NatTrans.ext <| funext fun X ↦ ManifoldCat.hom_ext <| ContMDiffMap.ext
    fun (y : {x : X // X.anchor x = Codiscrete.mk m}) ↦
      (fiberIso_hom_apply I n k X ((fiberIso I m n X).hom y)).trans <|
        (congrArg (GroupoidAction.fiberMap default) (fiberIso_hom_apply I m n X y)).trans <|
          (GroupoidAction.fiberMap_fiberMap_codiscrete _ _ _ y).trans
            (fiberIso_hom_apply I m k X y).symm

/-- The inverse of the natural isomorphism from `m` to `n` is the one from `n` to `m`. -/
@[simp]
theorem fiberFunctorIso_symm (m n : M) :
    (fiberFunctorIso I m n).symm =
      (fiberFunctorIso I n m :
        (fiberFunctor I n : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ _) ≅
          _) := by
  rw [← Iso.refl_trans (fiberFunctorIso I n m), ← Iso.symm_self_id (fiberFunctorIso I m n),
    Iso.trans_assoc, fiberFunctorIso_trans, fiberFunctorIso_refl, Iso.trans_refl]

end FiberFunctor

end TauCeti.PairGroupoid
