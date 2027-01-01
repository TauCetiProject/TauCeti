/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Surjective
import TauCeti.CategoryTheory.Sites.DescHom

/-!
# Descent of the Mumford map to the quotient by `K(L)`

Let `G` be a group scheme over `S` and `L` a line bundle on `G` with trivial cube class. The Mumford
map `φ_L` sends the points of `G` to `Pic⁰`, and its kernel is `K(L)`. Mumford constructs the dual
of an abelian variety `A` as the quotient `A/K(L)` for an ample `L`, so that `φ_L` becomes the
quotient map. This file proves the part of that construction which concerns the functor `Pic⁰`,
for a Grothendieck topology `J` on the schemes over `S` and an arbitrary homomorphism `q : G ⟶ H` to
a monoid scheme that generates a covering sieve. For the fpqc topology, `q` may be an fpqc cover
(`TauCeti.AlgebraicGeometry.IsFpqcCover.generate_singleton_mem_fpqcTopology_over`).

Assume that `Pic⁰` is a sheaf for `J`, as for the fpqc topology and an abelian scheme over a locally
Noetherian base (`TauCeti.GroupScheme.isSheaf_rigidifiedPicardZeroFunctor_fpqc`). If the kernel of
`q` is contained in `K(L)`, then `φ_L` descends uniquely to a homomorphism from the points of `H` to
`Pic⁰` (`CategoryTheory.Presieve.IsSheafFor.descHom`). If moreover the kernel of `q` is all of
`K(L)`, and the presheaf represented by `H` is a sheaf, for instance because `J` is subcanonical,
then

* the descended homomorphism is injective on points with values in every `S`-scheme;
* it is bijective on points with values in an algebraically closed field `Ω`, lying over a point
  `x : Spec Ω ⟶ S` for which the fibre of `G` is proper and geometrically integral and `L` is ample
  on it;
* it is bijective on points with values in every `S`-scheme, so that `H` represents `Pic⁰`, exactly
  when `φ_L` is locally surjective for `J`: every family of line bundles in `Pic⁰` is, on the
  members of a covering sieve of the parameter scheme, of the form `t_a^* L ⊗ L⁻¹`, up to
  normalization along the unit section. For a relatively ample `L` on a proper flat group scheme
  with geometrically integral fibres over a locally Noetherian base this holds for the fppf and the
  fpqc topology
  (`TauCeti.GroupScheme.isLocallySurjective_mumfordPicardZeroMap_of_isRelativelyAmple`).

The condition that the kernel of `q` is `K(L)` is stated on points: `a ≫ q = 1` if and only if
`a ∈ K(L)(T)`, for all `T`-points `a` of `G`. No scheme representing `K(L)` is needed.

## Main definitions

* `TauCeti.GroupScheme.mumfordPicardZeroDescHom`: the descended Mumford homomorphism
  `H(T) → Pic⁰(T)`.

## Main results

* `TauCeti.GroupScheme.eq_mumfordPicardZeroDescHom`: the descended homomorphism is the only natural
  family of maps through which `φ_L` factors.
* `TauCeti.GroupScheme.mumfordPicardZeroDescHom_injective_iff`: it is injective on all points
  exactly when the kernel of `q` is `K(L)`.
* `TauCeti.GroupScheme.mumfordPicardZeroDescHom_bijective_iff`: it is bijective on all points
  exactly when the kernel of `q` is `K(L)` and `φ_L` is locally surjective.
* `TauCeti.GroupScheme.mumfordPicardZeroDescHom_bijective_of_isAmple`: bijectivity on geometric
  points for ample `L`.
* `TauCeti.GroupScheme.exists_mumfordPicardZeroMorphism_eq_iff`: `H` represents `Pic⁰` with `q` as
  the represented Mumford morphism exactly when the kernel of `q` is `K(L)` and `φ_L` is
  locally surjective.
* `CategoryTheory.Functor.RepresentableBy.homEquiv'_eq_mumfordPicardZeroDescHom`: the bijection of
  such a representation is the descended Mumford homomorphism.

## References

* D. Mumford, *Abelian Varieties*, §8 and §13.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}}

variable {G H : Over S} [GrpObj G] [MonObj H] {L : InvertibleSheaf G.left}
  {J : GrothendieckTopology (Over S)}
  (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (q : G ⟶ H) [IsMonHom q]
  (hcov : Sieve.generate (Presieve.singleton q) ∈ J H)
  (hF : Presheaf.IsSheaf J (rigidifiedPicardZeroFunctor G))
  (hq : ∀ ⦃T : Over S⦄ (a : T ⟶ G), a ≫ q = 1 →
    a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T)

variable (G) in
/-- The functor `Pic⁰` with values in monoids, to which the general descent of
`TauCeti.CategoryTheory.Sites.DescHom` applies. By definition, its values are the groups `Pic⁰(T)`,
and its composite with `forget MonCat` is `rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat`. The
applications of the general descent below rely on this identification, for the values of `Pic⁰` and
for its representations. -/
private noncomputable abbrev rigidifiedPicardZeroMonFunctor : (Over S)ᵒᵖ ⥤ MonCat :=
  rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat

include hF in
/-- If `Pic⁰` is a sheaf, its underlying presheaf of sets, formed through `MonCat`, is one too. -/
private lemma isSheaf_forget :
    Presieve.IsSheaf J (rigidifiedPicardZeroMonFunctor G ⋙ forget MonCat) :=
  Sheaf.isSheaf_obj_comp ⟨_, hF⟩ (forget CommGrpCat)

/-- **The descended Mumford homomorphism.** Let `q : G ⟶ H` be a homomorphism from the
group scheme `G` to a monoid scheme that generates a covering sieve and whose kernel lies in `K(L)`.
If `Pic⁰` is a sheaf, this is the homomorphism `H(T) → Pic⁰(T)` through which the Mumford
homomorphism `φ_L` factors. For an abelian variety `A` and `H = A/K(L)` it compares `A/K(L)` with
the dual of `A`. -/
noncomputable def mumfordPicardZeroDescHom (T : Over S) :
    (T ⟶ H) →* (rigidifiedPicardZeroFunctor G).obj (op T) :=
  ((isSheaf_forget hF).isSheafFor _ hcov).descHom (isSheaf_forget hF).isSeparated hcov
    (mumfordPicardZeroHom hc)
    (fun _ _ ↦ rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom hc)
    (fun _ a ha ↦ (mumfordPicardZeroHom_eq_one_iff hc a).2 (hq a ha)) T

/-- The descended Mumford homomorphism sends the image of a point `a` of `G` to `φ_L(a)`. -/
@[simp]
theorem mumfordPicardZeroDescHom_comp {T : Over S} (a : T ⟶ G) :
    mumfordPicardZeroDescHom hc q hcov hF hq T (a ≫ q) = mumfordPicardZeroHom hc T a :=
  Presieve.IsSheafFor.descHom_comp _ _ hcov _ _ _ a

/-- The descended Mumford homomorphism is natural in the test scheme: pulling its value at `x` back
along `g : T' ⟶ T` gives its value at `g ≫ x`. -/
theorem rigidifiedPicardZeroFunctor_map_mumfordPicardZeroDescHom {T T' : Over S} (g : T' ⟶ T)
    (x : T ⟶ H) :
    (rigidifiedPicardZeroFunctor G).map g.op (mumfordPicardZeroDescHom hc q hcov hF hq T x) =
      mumfordPicardZeroDescHom hc q hcov hF hq T' (g ≫ x) :=
  Presieve.IsSheafFor.map_descHom (F := rigidifiedPicardZeroMonFunctor G) _ _ hcov _ _ _ g x

/-- The descended Mumford homomorphism is the only natural family of maps from the points of `H` to
`Pic⁰` through which the Mumford homomorphism factors. -/
theorem eq_mumfordPicardZeroDescHom
    (ψ : ∀ T : Over S, (T ⟶ H) → (rigidifiedPicardZeroFunctor G).obj (op T))
    (hψ : ∀ ⦃T T' : Over S⦄ (g : T' ⟶ T) (x : T ⟶ H),
      (rigidifiedPicardZeroFunctor G).map g.op (ψ T x) = ψ T' (g ≫ x))
    (h : ∀ ⦃T : Over S⦄ (a : T ⟶ G), ψ T (a ≫ q) = mumfordPicardZeroHom hc T a) {T : Over S}
    (x : T ⟶ H) :
    ψ T x = mumfordPicardZeroDescHom hc q hcov hF hq T x :=
  Presieve.IsSheafFor.eq_descHom (F := rigidifiedPicardZeroMonFunctor G) _ _ hcov _ _ _ ψ hψ h x

/-- If the kernel of `q` is `K(L)`, and the presheaf represented by `H` is separated, for instance
for a subcanonical topology, then the descended Mumford homomorphism is injective on `T`-points for
every test scheme `T`. -/
theorem mumfordPicardZeroDescHom_injective (hH : Presieve.IsSeparated J (yoneda.obj H))
    (hq' : ∀ ⦃T : Over S⦄ (a : T ⟶ G),
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T → a ≫ q = 1) (T : Over S) :
    Function.Injective (mumfordPicardZeroDescHom hc q hcov hF hq T) :=
  Presieve.IsSheafFor.descHom_injective _ _ hcov _ _ _ hH
    (fun _ a ha ↦ hq' a ((mumfordPicardZeroHom_eq_one_iff hc a).1 ha)) T

/-- **`G/K(L)` embeds in `Pic⁰`.** Suppose that the presheaf represented by `H` is separated, for
instance that the topology is subcanonical. The descended Mumford homomorphism is injective on
`T`-points for every test scheme `T` exactly when the kernel of `q`, which lies in `K(L)` by
assumption, is all of `K(L)`. -/
theorem mumfordPicardZeroDescHom_injective_iff (hH : Presieve.IsSeparated J (yoneda.obj H)) :
    (∀ T : Over S, Function.Injective (mumfordPicardZeroDescHom hc q hcov hF hq T)) ↔
      ∀ ⦃T : Over S⦄ (a : T ⟶ G),
        a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T → a ≫ q = 1 := by
  simp only [← mumfordPicardZeroHom_eq_one_iff hc]
  exact Presieve.IsSheafFor.descHom_injective_iff _ _ hcov _ _ _ hH

/-- **When the quotient by `K(L)` is `Pic⁰`.** Suppose that the presheaf represented by `H` is a
sheaf, for instance that the topology is subcanonical. The descended Mumford homomorphism is
bijective on `T`-points for every test scheme `T` exactly when the kernel of `q` is `K(L)` and the
Mumford map `φ_L` is locally surjective. -/
theorem mumfordPicardZeroDescHom_bijective_iff (hH : Presieve.IsSheaf J (yoneda.obj H)) :
    (∀ T : Over S, Function.Bijective (mumfordPicardZeroDescHom hc q hcov hF hq T)) ↔
      (∀ ⦃T : Over S⦄ (a : T ⟶ G),
        a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T → a ≫ q = 1) ∧
      Presheaf.IsLocallySurjective J (mumfordPicardZeroMap hc) := by
  simp only [← mumfordPicardZeroHom_eq_one_iff hc, isLocallySurjective_mumfordPicardZeroMap_iff]
  exact Presieve.IsSheafFor.descHom_bijective_iff _ _ hcov _ _ _ hH

/-- **`G/K(L)` and `Pic⁰` have the same geometric points.** Suppose that the kernel of `q` is
`K(L)` and that the presheaf represented by `H` is separated, for instance that the topology is
subcanonical. Let `x : Spec Ω ⟶ S` be a point with values in an algebraically closed field such that
the fibre of `G` over `x` is proper and geometrically integral and `L` is ample on it. Then the
descended Mumford homomorphism is bijective on points over `x`. -/
theorem mumfordPicardZeroDescHom_bijective_of_isAmple (hH : Presieve.IsSeparated J (yoneda.obj H))
    (hq' : ∀ ⦃T : Over S⦄ (a : T ⟶ G),
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T → a ≫ q = 1)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S)
    [IsProper (pullback.fst x G.hom)] [GeometricallyIntegral (pullback.fst x G.hom)]
    (hL : (LineBundleClass.pullback (pullback.snd x G.hom) (LineBundleClass.mk L)).IsAmple) :
    Function.Bijective (mumfordPicardZeroDescHom hc q hcov hF hq (Over.mk x)) := by
  refine ⟨mumfordPicardZeroDescHom_injective hc q hcov hF hq hH hq' _, fun ξ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mumfordPicardZeroHom_surjective_of_isAmple hc x hL ξ
  exact ⟨a ≫ q, mumfordPicardZeroDescHom_comp hc q hcov hF hq a⟩

include hcov hF in
/-- **Representability of `Pic⁰` by the quotient by `K(L)`.** Let `q : G ⟶ H` be a homomorphism
from the group scheme `G` to a monoid scheme that generates a covering sieve. Suppose that `Pic⁰` is
a sheaf, and so is the presheaf represented by `H`, for instance because the topology is
subcanonical. Then `H` represents `Pic⁰` in such a way that `q` is the Mumford morphism of `L`, if
and only if the kernel of `q` is `K(L)` and the Mumford map `φ_L` is locally surjective. -/
theorem exists_mumfordPicardZeroMorphism_eq_iff (hH : Presieve.IsSheaf J (yoneda.obj H)) :
    (∃ hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy H,
        hP.mumfordPicardZeroMorphism hc = q) ↔
      (∀ ⦃T : Over S⦄ (a : T ⟶ G),
        a ≫ q = 1 ↔ a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T) ∧
      Presheaf.IsLocallySurjective J (mumfordPicardZeroMap hc) := by
  simp only [← mumfordPicardZeroHom_eq_one_iff hc, isLocallySurjective_mumfordPicardZeroMap_iff]
  refine Iff.trans (exists_congr fun hP ↦ ?_) <|
    ((isSheaf_forget hF).isSheafFor _ hcov).exists_representableBy_iff
      (isSheaf_forget hF).isSeparated hcov (mumfordPicardZeroHom hc)
      (fun _ _ ↦ rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom hc) hH
  -- a representation is compatible with `q` on all points if it is so at the universal point `𝟙 G`
  refine ⟨fun h T a ↦ h ▸ hP.homEquiv'_comp_mumfordPicardZeroMorphism hc a, fun h ↦ ?_⟩
  refine hP.homEquiv.injective ((hP.homEquiv'_mumfordPicardZeroMorphism hc).trans ?_)
  simpa only [Category.id_comp] using (h (𝟙 G)).symm

/-- **The representing bijection is the descended Mumford homomorphism.** If `H` represents `Pic⁰`
in such a way that `q` is the Mumford morphism of `L`, then the class of a point `x` of `H` is the
value of the descended Mumford homomorphism at `x`. -/
theorem _root_.CategoryTheory.Functor.RepresentableBy.homEquiv'_eq_mumfordPicardZeroDescHom
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy H)
    (h : hP.mumfordPicardZeroMorphism hc = q) {T : Over S} (x : T ⟶ H) :
    hP.homEquiv' x = mumfordPicardZeroDescHom hc q hcov hF hq T x :=
  Presieve.IsSheafFor.homEquiv_eq_descHom
    (F := rigidifiedPicardZeroMonFunctor G) _ _ hcov _ _ _ hP
    (fun _ a ↦ h ▸ hP.homEquiv'_comp_mumfordPicardZeroMorphism hc a) x

end TauCeti.GroupScheme
