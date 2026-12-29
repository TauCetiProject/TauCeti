/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Surjective
import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent.Irreducible
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Finite
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.GeometricPoints
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Fiber

/-!
# Finiteness and degree of the Lang map, and points over finite extensions

Let `G` be a commutative group scheme of finite type over a finite field `k` with `q` elements,
and `F` its `q`-power Frobenius. For an extension `E` of `k` of degree `n`, embedded in a field `Ω`,
the points of `G` over `E` are the points over `Ω` killed by the endomorphism `F ^ n − id`
(`TauCeti.GroupScheme.extensionPointsMulEquiv`). The kernel of
`F ^ n − id` is finite étale over `k`, so its rank is the number of its points over an algebraically
closed field, that is `|G(E)|`.

For every endomorphism `ψ` of `G`, the endomorphism `F ≫ ψ − id` is étale, and it is finite because
its kernel is. When `G` is geometrically connected it is also surjective (Lang's theorem), so it is
an isogeny (`TauCeti.GroupScheme.isIsogeny_qPowerFrobeniusCommGrpHom_comp_sub_id`), and `F ^ n − id`
is an isogeny of degree `|G(E)|`. For an abelian variety `A` over `k` this is the formula
`#A(E) = deg (F ^ n − 1)` (Milne, *Abelian Varieties*, II.1).

The case `n = 1` is that of the Lang map `L = F − id`. For geometrically connected `G` it is a
finite étale covering of `G` of constant rank `|G(k)|`
(`TauCeti.GroupScheme.isogenyOfDegree_langMap`, `TauCeti.GroupScheme.finrank_langMap`). It becomes,
after base change along itself, the projection from the constant group `G(k)` times `G`; this is the
covering from which the character sheaves of `G` are built.

## Main results

* `TauCeti.GroupScheme.isIsogeny_qPowerFrobeniusCommGrpHom_comp_sub_id`: `F ≫ ψ − id` is an
  isogeny, for every endomorphism `ψ` of a geometrically connected commutative group scheme
  locally of finite presentation over a finite field.
* `TauCeti.GroupScheme.degree_qPowerFrobeniusCommGrpHom_pow_sub_id`: the degree of `F ^ n − id` is
  `|G(E)|`, for an extension `E` of `k` of degree `n`.
* `TauCeti.GroupScheme.isogenyOfDegree_qPowerFrobeniusCommGrpHom_pow_sub_id`: if `G` is
  geometrically connected, `F ^ n − id` is an isogeny of degree `|G(E)|`.
* `TauCeti.GroupScheme.degree_langMap`: the degree of the Lang map is `|G(k)|`.
* `TauCeti.GroupScheme.isFinite_langMap`: the Lang map of a commutative group scheme of finite
  type over a finite field is finite.
* `TauCeti.GroupScheme.isogenyOfDegree_langMap`: if `G` is geometrically connected, the Lang map is
  an isogeny of degree `|G(k)|`.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter II, §1.
* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* P. Deligne, *Sommes trig.*, in SGA 4½, Lecture Notes in Math. 569, Springer, 1977, §1.
* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), §1.1.3.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace TauCeti.GroupScheme

universe u

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a) (G : CommGrp (Over (Spec (CommRingCat.of k))))

/-! ### The endomorphisms `F ≫ ψ − id` -/

/-- **`F ≫ ψ − id` is finite**, for every endomorphism `ψ` of a commutative group scheme `G` of
finite type over the finite field `k`. -/
theorem isFinite_qPowerFrobeniusCommGrpHom_comp_sub_id [QuasiCompact G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (ψ : G ⟶ G) :
    IsFinite (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G).hom.hom.hom.left := by
  let f := (CommGrp.forget₂Grp _).map (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G)
  have : Etale f.hom.hom.left := etale_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G ψ
  exact (Grp.isFinite_iff_isFinite_kernel_of_flat_of_field f).2 inferInstance

/-- **`F ≫ ψ − id` is an isogeny**, for every endomorphism `ψ` of a geometrically connected
commutative group scheme `G` locally of finite presentation over the finite field `k`. -/
theorem isIsogeny_qPowerFrobeniusCommGrpHom_comp_sub_id [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] (ψ : G ⟶ G) :
    IsIsogeny ((CommGrp.forget₂Grp _).map (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G)) :=
  have : ConnectedSpace G.X.left := GeometricallyConnected.connectedSpace_of_subsingleton G.X.hom
  have : QuasiCompact G.X.hom := G.toGrp.quasiCompact_of_connectedSpace
  have := etale_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G ψ
  (isIsogeny_iff _).2 ⟨isFinite_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G ψ,
    inferInstanceAs (Flat (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G).hom.hom.hom.left),
    surjective_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G ψ⟩

/-- **The Lang map is finite.** The Lang map `F − id` of a commutative group scheme `G` of finite
type over a finite field `k` is a finite morphism. -/
instance isFinite_langMap [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    IsFinite (langMap k a ha G).hom.hom.hom.left := by
  simpa [langMap_def] using isFinite_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G (𝟙 G)

/-! ### Points over finite extensions -/

section Extension

variable (E : Type u) [Field E] [Algebra k E] [Module.Finite k E]

/-- A positive power of Frobenius is Frobenius followed by a power of Frobenius. -/
private theorem qPowerFrobeniusCommGrpHom_pow_eq_comp {n : ℕ} (hn : n ≠ 0) :
    (End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ n).asHom =
      qPowerFrobeniusCommGrpHom k a ha G ≫
        (End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ (n - 1)).asHom := by
  conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), pow_succ, End.mul_asHom]

/-- **The points over a finite extension are counted by the degree of `F ^ n − id`.** For a
commutative group scheme `G` of finite type over the finite field `k` and an extension `E` of `k`
of degree `n`, the degree of `F ^ n − id`, the rank of its kernel, is `|G(E)|`. -/
theorem degree_qPowerFrobeniusCommGrpHom_pow_sub_id [QuasiCompact G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (s : Spec (CommRingCat.of k)) :
    degree ((CommGrp.forget₂Grp _).map
        ((End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ Module.finrank k E).asHom - 𝟙 G)) s =
      Nat.card (Over.mk (Spec.algebraMap k E) ⟶ G.X) := by
  let e : E →ₐ[k] AlgebraicClosure E := IsScalarTower.toAlgHom k E (AlgebraicClosure E)
  let x := Spec.algebraMap k (AlgebraicClosure E)
  let f := (CommGrp.forget₂Grp _).map
    ((End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ Module.finrank k E).asHom - 𝟙 G)
  have hf : f = (CommGrp.forget₂Grp _).map (qPowerFrobeniusCommGrpHom k a ha G ≫
      (End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ (Module.finrank k E - 1)).asHom - 𝟙 G) := by
    rw [← qPowerFrobeniusCommGrpHom_pow_eq_comp k a ha G Module.finrank_pos.ne']
  have : Etale (kernel f).X.hom := by
    rw [hf]
    infer_instance
  have : IsFinite (kernel f).X.hom := by
    rw [hf]
    infer_instance
  rw [degree_apply, Subsingleton.elim s (x default), ← natCard_ker_eq_finrank_kernel f x]
  -- The points over `E` are the points over the algebraic closure killed by `F ^ n - id`.
  exact (Nat.card_congr (extensionPointsMulEquiv k a ha G E e).toEquiv).symm

variable [LocallyOfFinitePresentation G.X.hom] [GeometricallyConnected G.X.hom]

/-- **`F ^ n − id` is an isogeny of degree `|G(E)|`** for a geometrically connected commutative
group scheme `G` of finite type over the finite field `k` and an extension `E` of `k` of
degree `n`. -/
theorem isogenyOfDegree_qPowerFrobeniusCommGrpHom_pow_sub_id :
    IsogenyOfDegree ((CommGrp.forget₂Grp _).map
        ((End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ Module.finrank k E).asHom - 𝟙 G))
      (Nat.card (Over.mk (Spec.algebraMap k E) ⟶ G.X)) where
  isIsogeny := by
    rw [qPowerFrobeniusCommGrpHom_pow_eq_comp k a ha G Module.finrank_pos.ne']
    exact isIsogeny_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G _
  degree_eq :=
    have : ConnectedSpace G.X.left := GeometricallyConnected.connectedSpace_of_subsingleton G.X.hom
    have : QuasiCompact G.X.hom := G.toGrp.quasiCompact_of_connectedSpace
    degree_qPowerFrobeniusCommGrpHom_pow_sub_id k a ha G E

/-- **`F ^ n − id` has rank `|G(E)|` everywhere**, for a geometrically connected commutative group
scheme `G` of finite type over the finite field `k` and an extension `E` of `k` of degree `n`. -/
theorem finrank_qPowerFrobeniusCommGrpHom_pow_sub_id (x : G.X.left) :
    ((End.of (qPowerFrobeniusCommGrpHom k a ha G) ^ Module.finrank k E).asHom -
        𝟙 G).hom.hom.hom.left.finrank x = Nat.card (Over.mk (Spec.algebraMap k E) ⟶ G.X) :=
  (isogenyOfDegree_qPowerFrobeniusCommGrpHom_pow_sub_id k a ha G E).finrank_eq x

end Extension

/-! ### Rational points -/

/-- **The degree of the Lang map is `|G(k)|`.** For a commutative group scheme `G` of finite type
over a finite field `k`, the degree of the Lang map, the rank of its kernel, is the number of
`k`-rational points of `G`. -/
theorem degree_langMap [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (s : Spec (CommRingCat.of k)) :
    degree ((CommGrp.forget₂Grp _).map (langMap k a ha G)) s =
      Nat.card (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) := by
  have h := degree_qPowerFrobeniusCommGrpHom_pow_sub_id k a ha G k s
  rw [Module.finrank_self, pow_one, ← langMap_def] at h
  have hk : Spec.algebraMap k k = 𝟙 (Spec (CommRingCat.of k)) := by simp
  rw [h, hk]
  -- `rfl`: the unit object of `Over (Spec k)` is `Over.mk (𝟙 _)`.
  rfl

/-- **The kernel of the Lang map has rank `|G(k)|`.** For a commutative group scheme `G` of finite
type over a finite field `k`, the rank over `k` of the kernel of the Lang map is the number of
`k`-rational points of `G`. -/
theorem finrank_langKernel [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (s : Spec (CommRingCat.of k)) :
    (langKernel k a ha G).X.hom.finrank s =
      Nat.card (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) := by
  rw [langKernel_eq_kernel, ← degree_apply, degree_langMap]

variable [LocallyOfFinitePresentation G.X.hom] [GeometricallyConnected G.X.hom]

/-- **The Lang map is an isogeny of degree `|G(k)|`.** The Lang map of a geometrically connected
commutative group scheme `G` of finite type over a finite field `k` is finite, flat and surjective,
and its kernel has rank equal to the number of `k`-rational points of `G`. -/
theorem isogenyOfDegree_langMap :
    IsogenyOfDegree ((CommGrp.forget₂Grp _).map (langMap k a ha G))
      (Nat.card (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)) where
  isIsogeny := by
    simpa [langMap_def] using isIsogeny_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G (𝟙 G)
  degree_eq :=
    have : ConnectedSpace G.X.left := GeometricallyConnected.connectedSpace_of_subsingleton G.X.hom
    have : QuasiCompact G.X.hom := G.toGrp.quasiCompact_of_connectedSpace
    degree_langMap k a ha G

/-- **The Lang map has rank `|G(k)|` everywhere.** For a geometrically connected commutative group
scheme `G` of finite type over a finite field `k`, the rank of the Lang map at every point of `G`
is the number of `k`-rational points of `G`. -/
theorem finrank_langMap (x : G.X.left) :
    (langMap k a ha G).hom.hom.hom.left.finrank x =
      Nat.card (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :=
  (isogenyOfDegree_langMap k a ha G).finrank_eq x

end TauCeti.GroupScheme
