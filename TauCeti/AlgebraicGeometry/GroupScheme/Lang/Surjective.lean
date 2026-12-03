/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Etale
public import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.AlgClosed

/-!
# Lang's theorem for commutative group schemes over a finite field

Let `k` be a finite field with `q` elements and `G` a commutative group scheme over `k`, locally
of finite presentation and geometrically connected, with `q`-power Frobenius `F`. **Lang's
theorem** says that the Lang map `L = F − id` of `G` is surjective. With the étaleness of `L` and
the description of its kernel as the constant group `G(k)`, it makes `L` an étale `G(k)`-torsor,
the Lang torsor of `G`, finite when `G` is of finite type.

The Lang map is étale (`TauCeti.GroupScheme.etale_langMap`), hence an open map, and so is its
base change to an algebraic closure `K` of `k`, a homomorphism of group schemes over `K` onto the
connected group scheme `G_K`. Such a homomorphism is surjective
(`TauCeti.GroupScheme.surjective_of_isOpenMap`): its image is an open subgroup, which is closed
because its translates by the `K`-points of `G_K` cover `G_K`. Surjectivity descends from `K`
to `k`.

The torsor structure is the cartesian square
`G(k) × G ⟶ G`, `(x, g) ↦ x · g`, over `L`, `L`: two points of `G` with the same image under `L`
differ by a unique point of its kernel. So `G ×_{L, G, L} G ≅ G(k) × G`, and `L` is a torsor under
the constant group `G(k)`, the kernel of `L`, which is the disjoint union of copies of `Spec k`
indexed by the `k`-rational points of `G` (`TauCeti.GroupScheme.isIso_sigmaDesc_langKernelLift`).

Connectedness is needed: for the constant group `ℤ/2` over `k`, Frobenius is the identity and the
Lang map is zero.

## Main results

* `TauCeti.GroupScheme.surjective_langMap`: **Lang's theorem**, the Lang map of a geometrically
  connected commutative group scheme locally of finite presentation over `k` is surjective.
* `TauCeti.GroupScheme.isPullback_langMap`: the kernel pair of the Lang map is the product of the
  kernel with `G`, through `(x, g) ↦ (x · g, g)`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Theorem 16.1 (Lang's
  theorem for algebraic groups over a finite field).
* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), §1.1.3 (the Lang torsor and the character sheaves built from
  it).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a) (G : CommGrp (Over (Spec (CommRingCat.of k))))

/-- **Lang's theorem** for commutative group schemes. The Lang map `F − id` of a geometrically
connected commutative group scheme `G` locally of finite presentation over a finite field `k` is
surjective. -/
theorem surjective_langMap [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] : Surjective (langMap k a ha G).hom.hom.hom.left := by
  let L := (langMap k a ha G).hom.hom.hom
  -- Base change to an algebraic closure `K` of `k`.
  let K := AlgebraicClosure k
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let GK := (Over.pullback s).mapGrp.obj ((CommGrp.forget₂Grp _).obj G)
  let LK : GK ⟶ GK := (Over.pullback s).mapGrp.map ((CommGrp.forget₂Grp _).map (langMap k a ha G))
  let φ : pullback G.X.hom s ⟶ pullback G.X.hom s := LK.hom.hom.left
  have hφ₁ : φ ≫ pullback.fst G.X.hom s = pullback.fst G.X.hom s ≫ L.left :=
    pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd G.X.hom s = pullback.snd G.X.hom s :=
    pullback.lift_snd _ _ _
  -- The base change of `L` is a base change of `L` as a morphism of schemes.
  have hsq : IsPullback φ (pullback.fst G.X.hom s) (pullback.fst G.X.hom s) L.left := by
    refine (IsPullback.of_bot (h₁₁ := pullback.fst G.X.hom s) (v₁₁ := φ)
      (v₂₁ := pullback.snd G.X.hom s) (v₂₂ := G.X.hom) ?_ hφ₁.symm
      (IsPullback.of_hasPullback G.X.hom s)).flip
    rw [hφ₂, Over.w L]
    exact IsPullback.of_hasPullback G.X.hom s
  have : UniversallyOpen L.left := UniversallyOpen.of_flat L.left
  have hopen : IsOpenMap φ := UniversallyOpen.universally_isOpenMap (f := L.left) _ _ _ hsq
  have : LocallyOfFiniteType GK.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom s))
  have : ConnectedSpace GK.X.left :=
    GeometricallyConnected.geometrically_connectedSpace (f := G.X.hom) s _ _
      (IsPullback.of_hasPullback G.X.hom s)
  have : Surjective φ := surjective_of_isOpenMap (K := K) LK.hom.hom hopen
  -- Surjectivity descends along the surjective base change `G_K ⟶ G`.
  have : Surjective s := ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective (φ ≫ pullback.fst G.X.hom s) := inferInstance
  rw [hφ₁] at this
  exact Surjective.of_comp (pullback.fst G.X.hom s) L.left

/-- **The Lang map is a torsor under its kernel.** The square with upper map
`(x, g) ↦ x · g` from the product of the kernel of the Lang map with `G`, left map the second
projection, and right and lower maps the Lang map, is cartesian: `G ×_{L, G, L} G ≅ ker L × G`.
With `TauCeti.GroupScheme.surjective_langMap` and `TauCeti.GroupScheme.etale_langMap`, the Lang
map is an étale torsor under its kernel, the constant group `G(k)`
(`TauCeti.GroupScheme.isIso_sigmaDesc_langKernelLift`), which is finite when `G` is of finite
type (`TauCeti.GroupScheme.isFinite_langKernel`). -/
theorem isPullback_langMap :
    IsPullback ((fst (langKernel k a ha G).X G.X ≫ langKernelι k a ha G) * snd _ G.X)
      (snd (langKernel k a ha G).X G.X) (langMap k a ha G).hom.hom.hom
      (langMap k a ha G).hom.hom.hom :=
  isPullback_mul_of_isPullback_one _ _ (isPullback_langKernelι k a ha G)

end TauCeti.GroupScheme
