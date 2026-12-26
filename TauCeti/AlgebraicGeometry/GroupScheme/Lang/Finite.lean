/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Surjective
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Affine
-- Identify the degree of the Lang map with the rank of `langKernel`, defined as its kernel.
import all TauCeti.AlgebraicGeometry.GroupScheme.Lang.Basic

/-!
# Finiteness and degree of the Lang map

Let `G` be a commutative group scheme of finite type over a finite field `k` with `q` elements,
and `L = F − id` its Lang map, where `F` is the `q`-power Frobenius. The kernel of `L` is the
disjoint union of copies of `Spec k` indexed by the group `G(k)` of rational points
(`TauCeti.GroupScheme.isIso_sigmaDesc_langKernelLift`), so it is finite étale of rank `|G(k)|`
over `k` (`TauCeti.GroupScheme.finrank_langKernel`).

When `G` is moreover geometrically connected, `L` is étale and surjective (Lang's theorem), and its
kernel pair `G ×_{L, G, L} G` is `ker L × G` (`TauCeti.GroupScheme.isPullback_langMap`). The base
change of `L` along the fppf covering `L` itself is thus the projection `ker L × G ⟶ G`, which is
finite, and finiteness descends along fppf coverings. Hence `L` is finite
(`TauCeti.GroupScheme.isFinite_langMap`): the Lang map is a finite étale covering of `G`, of
constant rank `|G(k)|` (`TauCeti.GroupScheme.finrank_langMap`). In the language of isogenies, `L`
is an isogeny of degree `|G(k)|` (`TauCeti.GroupScheme.isogenyOfDegree_langMap`). The Lang map is
thus a finite étale covering of `G` which becomes, after base change along itself, the projection
from the constant group `G(k)` times `G`; this is the covering from which the character sheaves of
`G` are built.

## Main results

* `TauCeti.GroupScheme.finrank_langKernel`: the kernel of the Lang map has rank `|G(k)|` over `k`.
* `TauCeti.GroupScheme.degree_langMap`: the degree of the Lang map is `|G(k)|`.
* `TauCeti.GroupScheme.isFinite_langMap`: the Lang map of a geometrically connected commutative
  group scheme of finite type over a finite field is finite.
* `TauCeti.GroupScheme.isogenyOfDegree_langMap`: the Lang map is an isogeny of degree `|G(k)|`.
* `TauCeti.GroupScheme.finrank_langMap`: the Lang map has rank `|G(k)|` at every point.

## References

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

/-- **The kernel of the Lang map has rank `|G(k)|`.** For a commutative group scheme `G` of finite
type over a finite field `k`, the rank over `k` of the kernel of the Lang map is the number of
`k`-rational points of `G`. -/
theorem finrank_langKernel [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (s : Spec (CommRingCat.of k)) :
    (langKernel k a ha G).X.hom.finrank s =
      Nat.card (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) := by
  let P := 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X
  let H := (langKernel k a ha G).X
  have : Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H) := H.hom.finite_points_of_isFinite
  have : Finite P := .of_equiv _ (langKernelRationalPointsMulEquiv k a ha G).toEquiv
  let : Fintype P := .ofFinite P
  -- The kernel is the disjoint union of copies of `Spec k` indexed by `P`, that is `Spec (P → k)`.
  let t (x : P) : Spec (CommRingCat.of k) ⟶ H.left := (langKernelLift k a ha x (by simp)).left
  have : IsIso (Sigma.desc t) := isIso_sigmaDesc_langKernelLift k a ha G
  have hc : Sigma.desc t ≫ H.hom = sigmaSpec (fun _ : P ↦ CommRingCat.of k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (P → k))) := by
    refine Sigma.hom_ext _ _ fun x ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, ι_sigmaSpec_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (Over.w (langKernelLift k a ha x (by simp))).trans (Spec.map_id _).symm
  rw [← congrFun (Hom.finrank_comp_left_of_isIso (Sigma.desc t) H.hom) s, hc,
    Hom.finrank_comp_left_of_isIso]
  refine (Hom.finrank_SpecMap_algebraMap k (P → k) s).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]
  -- The constant function `Fintype.card P` evaluated at `s`.
  rfl

/-- **The degree of the Lang map is `|G(k)|`.** For a commutative group scheme `G` of finite type
over a finite field `k`, the degree of the Lang map, the rank of its kernel, is the number of
`k`-rational points of `G`. -/
theorem degree_langMap [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (s : Spec (CommRingCat.of k)) :
    degree ((CommGrp.forget₂Grp _).map (langMap k a ha G)) s =
      Nat.card (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) := by
  rw [degree_apply]
  -- The kernel of the Lang map is by definition the kernel of this homomorphism.
  exact finrank_langKernel k a ha G s

/-- **The Lang map is finite.** The Lang map `F − id` of a geometrically connected commutative
group scheme `G` of finite type over a finite field `k` is a finite morphism. Its base change
along itself is the projection from the product of `G` with the finite kernel, and finiteness
descends along the fppf covering given by the Lang map. -/
instance isFinite_langMap [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] : IsFinite (langMap k a ha G).hom.hom.hom.left := by
  have := surjective_langMap k a ha G
  -- The kernel pair of the Lang map, as a cartesian square of schemes.
  have h : IsPullback
      ((fst (langKernel k a ha G).X G.X ≫ langKernelι k a ha G) * snd _ G.X).left
      (snd (langKernel k a ha G).X G.X).left (langMap k a ha G).hom.hom.hom.left
      (langMap k a ha G).hom.hom.hom.left :=
    (isPullback_langMap k a ha G).map (Over.forget _)
  refine MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsFinite) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) h.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  -- The projection `ker L × G ⟶ G` is the base change of the finite morphism `ker L ⟶ Spec k`.
  rw [Over.snd_left]
  infer_instance

variable [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [GeometricallyConnected G.X.hom]

/-- **The Lang map is an isogeny of degree `|G(k)|`.** The Lang map of a geometrically connected
commutative group scheme `G` of finite type over a finite field `k` is finite, flat and surjective,
and its kernel has rank equal to the number of `k`-rational points of `G`. -/
theorem isogenyOfDegree_langMap :
    IsogenyOfDegree ((CommGrp.forget₂Grp _).map (langMap k a ha G))
      (Nat.card (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)) where
  isIsogeny := (isIsogeny_iff _).2 ⟨isFinite_langMap k a ha G,
    inferInstanceAs (Flat (langMap k a ha G).hom.hom.hom.left), surjective_langMap k a ha G⟩
  degree_eq := degree_langMap k a ha G

/-- **The Lang map has rank `|G(k)|` everywhere.** For a geometrically connected commutative group
scheme `G` of finite type over a finite field `k`, the rank of the Lang map at every point of `G`
is the number of `k`-rational points of `G`. -/
theorem finrank_langMap (x : G.X.left) :
    (langMap k a ha G).hom.hom.hom.left.finrank x =
      Nat.card (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :=
  (isogenyOfDegree_langMap k a ha G).finrank_eq x

end TauCeti.GroupScheme
