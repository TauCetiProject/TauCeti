/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Surjective
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.CategoryTheory.Sites.DescHom
import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Descent of the Mumford map to the quotient by `K(L)`

Let `G` be a group scheme over `S` and `L` a line bundle on `G` with trivial cube class. The Mumford
map `φ_L` sends the points of `G` to `Pic⁰`, and its kernel is `K(L)`. Mumford constructs the dual
of an abelian variety `A` as the quotient `A/K(L)` for an ample `L`, so that `φ_L` becomes the
quotient map. This file proves the part of that construction which concerns the functor `Pic⁰`,
for an arbitrary homomorphism `q : G ⟶ H` of group schemes that generates a covering sieve of the
fpqc topology, for instance an fpqc cover
(`TauCeti.AlgebraicGeometry.IsFpqcCover.generate_singleton_mem_fpqcTopology_over`).

Assume that `Pic⁰` is an fpqc sheaf. If the kernel of `q` is contained in `K(L)`, then `φ_L`
descends uniquely to a homomorphism from the points of `H` to `Pic⁰`
(`CategoryTheory.Presieve.IsSheaf.descHom`). If moreover the kernel of `q` is all of `K(L)`, then

* the descended homomorphism is injective on points with values in every `S`-scheme;
* it is bijective on points with values in an algebraically closed field `Ω`, lying over a point
  `x : Spec Ω ⟶ S` for which the fibre of `G` is proper and geometrically integral and `L` is ample
  on it;
* it is bijective on points with values in every `S`-scheme, so that `H` represents `Pic⁰`, exactly
  when `φ_L` is locally surjective for the fpqc topology: every family of line bundles in `Pic⁰`
  is, after an fpqc cover of the parameter scheme, of the form `t_a^* L ⊗ L⁻¹`, up to
  normalization along the unit section.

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
  exactly when the kernel of `q` is `K(L)` and `φ_L` is fpqc-locally surjective.
* `TauCeti.GroupScheme.mumfordPicardZeroDescHom_bijective_of_isAmple`: bijectivity on geometric
  points for ample `L`.
* `TauCeti.GroupScheme.exists_mumfordPicardZeroMorphism_eq_iff`: `H` represents `Pic⁰` with `q` as
  the represented Mumford morphism exactly when the kernel of `q` is `K(L)` and `φ_L` is
  fpqc-locally surjective.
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

variable {G H : Over S} [GrpObj G] [GrpObj H] {L : InvertibleSheaf G.left}
  (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (q : G ⟶ H) [IsMonHom q]
  (hcov : Sieve.generate (Presieve.singleton q) ∈ Scheme.fpqcTopology.over S H)
  (hF : Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (rigidifiedPicardZeroFunctor G))
  (hq : ∀ ⦃T : Over S⦄ (a : T ⟶ G), a ≫ q = 1 →
    a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T)

private lemma mumfordPicardZeroHom_eq_one_iff {T : Over S} (a : T ⟶ G) :
    mumfordPicardZeroHom hc T a = 1 ↔
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T := by
  rw [← ker_mumfordPicardZeroHom hc, MonoidHom.mem_ker]

/-- Local surjectivity of `φ_L`, spelled out on points. -/
private lemma isLocallySurjective_mumfordPicardZeroMap_iff :
    Presheaf.IsLocallySurjective (Scheme.fpqcTopology.over S) (mumfordPicardZeroMap hc) ↔
      ∀ ⦃T : Over S⦄ (s : (rigidifiedPicardZeroFunctor G).obj (op T)),
        ∃ R ∈ Scheme.fpqcTopology.over S T, ∀ ⦃U : Over S⦄ (g : U ⟶ T), R g →
          ∃ a : U ⟶ G, mumfordPicardZeroHom hc U a =
            (rigidifiedPicardZeroFunctor G).map g.op s := by
  refine ⟨fun h T s ↦ ⟨_, h.imageSieve_mem (U := T) s, fun U g ⟨a, ha⟩ ↦
    ⟨a.down, (mumfordPicardZeroHom_apply hc _).trans ha⟩⟩, fun h ↦ ⟨fun {T} s ↦ ?_⟩⟩
  obtain ⟨R, hR, hs⟩ := h s
  refine (Scheme.fpqcTopology.over S).superset_covering (fun U g hg ↦ ?_) hR
  obtain ⟨a, ha⟩ := hs g hg
  exact ⟨⟨a⟩, (mumfordPicardZeroHom_apply hc a).symm.trans ha⟩

/-- **The descended Mumford homomorphism.** Let `q : G ⟶ H` be a homomorphism of group schemes that
generates an fpqc covering sieve and whose kernel lies in `K(L)`. If `Pic⁰` is an fpqc sheaf, this
is the homomorphism `H(T) → Pic⁰(T)` through which the Mumford homomorphism `φ_L` factors. For an
abelian variety `A` and `H = A/K(L)` it compares `A/K(L)` with the dual of `A`. -/
noncomputable def mumfordPicardZeroDescHom (T : Over S) :
    (T ⟶ H) →* (rigidifiedPicardZeroFunctor G).obj (op T) :=
  (Sheaf.isSheaf_obj_comp ⟨_, hF⟩ (forget CommGrpCat)).descHom
    (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) hcov
    (mumfordPicardZeroHom hc)
    (fun _ _ ↦ rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom hc)
    (fun _ a ha ↦ (mumfordPicardZeroHom_eq_one_iff hc a).2 (hq a ha)) T

/-- The descended Mumford homomorphism sends the image of a point `a` of `G` to `φ_L(a)`. -/
@[simp]
theorem mumfordPicardZeroDescHom_comp {T : Over S} (a : T ⟶ G) :
    mumfordPicardZeroDescHom hc q hcov hF hq T (a ≫ q) = mumfordPicardZeroHom hc T a :=
  Presieve.IsSheaf.descHom_comp _ hcov _ _ _ a

/-- The descended Mumford homomorphism is natural in the test scheme: pulling its value at `x` back
along `g : T' ⟶ T` gives its value at `g ≫ x`. -/
theorem rigidifiedPicardZeroFunctor_map_mumfordPicardZeroDescHom {T T' : Over S} (g : T' ⟶ T)
    (x : T ⟶ H) :
    (rigidifiedPicardZeroFunctor G).map g.op (mumfordPicardZeroDescHom hc q hcov hF hq T x) =
      mumfordPicardZeroDescHom hc q hcov hF hq T' (g ≫ x) :=
  Presieve.IsSheaf.map_descHom
    (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) _ hcov _ _ _ g x

/-- The descended Mumford homomorphism is the only natural family of maps from the points of `H` to
`Pic⁰` through which the Mumford homomorphism factors. -/
theorem eq_mumfordPicardZeroDescHom
    (ψ : ∀ T : Over S, (T ⟶ H) → (rigidifiedPicardZeroFunctor G).obj (op T))
    (hψ : ∀ ⦃T T' : Over S⦄ (g : T' ⟶ T) (x : T ⟶ H),
      (rigidifiedPicardZeroFunctor G).map g.op (ψ T x) = ψ T' (g ≫ x))
    (h : ∀ ⦃T : Over S⦄ (a : T ⟶ G), ψ T (a ≫ q) = mumfordPicardZeroHom hc T a) {T : Over S}
    (x : T ⟶ H) :
    ψ T x = mumfordPicardZeroDescHom hc q hcov hF hq T x :=
  Presieve.IsSheaf.eq_descHom
    (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) _ hcov _ _ _ ψ hψ h x

/-- If the kernel of `q` is `K(L)`, the descended Mumford homomorphism is injective on `T`-points
for every test scheme `T`. -/
theorem mumfordPicardZeroDescHom_injective
    (hq' : ∀ ⦃T : Over S⦄ (a : T ⟶ G),
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T → a ≫ q = 1) (T : Over S) :
    Function.Injective (mumfordPicardZeroDescHom hc q hcov hF hq T) :=
  Presieve.IsSheaf.descHom_injective _ hcov _ _ _
    (fun _ a ha ↦ hq' a ((mumfordPicardZeroHom_eq_one_iff hc a).1 ha)) T

/-- **`G/K(L)` embeds in `Pic⁰`.** The descended Mumford homomorphism is injective on `T`-points for
every test scheme `T` exactly when the kernel of `q`, which lies in `K(L)` by assumption, is all of
`K(L)`. -/
theorem mumfordPicardZeroDescHom_injective_iff :
    (∀ T : Over S, Function.Injective (mumfordPicardZeroDescHom hc q hcov hF hq T)) ↔
      ∀ ⦃T : Over S⦄ (a : T ⟶ G),
        a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T → a ≫ q = 1 := by
  simp only [← mumfordPicardZeroHom_eq_one_iff hc]
  exact Presieve.IsSheaf.descHom_injective_iff _ hcov _ _ _

/-- **When the quotient by `K(L)` is `Pic⁰`.** The descended Mumford homomorphism is bijective on
`T`-points for every test scheme `T` exactly when the kernel of `q` is `K(L)` and the Mumford map
`φ_L` is fpqc-locally surjective. -/
theorem mumfordPicardZeroDescHom_bijective_iff :
    (∀ T : Over S, Function.Bijective (mumfordPicardZeroDescHom hc q hcov hF hq T)) ↔
      (∀ ⦃T : Over S⦄ (a : T ⟶ G),
        a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T → a ≫ q = 1) ∧
      Presheaf.IsLocallySurjective (Scheme.fpqcTopology.over S) (mumfordPicardZeroMap hc) := by
  simp only [← mumfordPicardZeroHom_eq_one_iff hc, isLocallySurjective_mumfordPicardZeroMap_iff]
  exact Presieve.IsSheaf.descHom_bijective_iff _ hcov _ _ _

/-- **`G/K(L)` and `Pic⁰` have the same geometric points.** Suppose that the kernel of `q` is
`K(L)`, and let `x : Spec Ω ⟶ S` be a point with values in an algebraically closed field such that
the fibre of `G` over `x` is proper and geometrically integral and `L` is ample on it. Then the
descended Mumford homomorphism is bijective on points over `x`. -/
theorem mumfordPicardZeroDescHom_bijective_of_isAmple
    (hq' : ∀ ⦃T : Over S⦄ (a : T ⟶ G),
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T → a ≫ q = 1)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S)
    [IsProper (pullback.fst x G.hom)] [GeometricallyIntegral (pullback.fst x G.hom)]
    (hL : (LineBundleClass.pullback (pullback.snd x G.hom) (LineBundleClass.mk L)).IsAmple) :
    Function.Bijective (mumfordPicardZeroDescHom hc q hcov hF hq (Over.mk x)) := by
  refine ⟨mumfordPicardZeroDescHom_injective hc q hcov hF hq hq' _, fun ξ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mumfordPicardZeroHom_surjective_of_isAmple hc x hL ξ
  exact ⟨a ≫ q, mumfordPicardZeroDescHom_comp hc q hcov hF hq a⟩

include hcov hF in
/-- **Representability of `Pic⁰` by the quotient by `K(L)`.** Let `q : G ⟶ H` be a homomorphism of
group schemes that generates an fpqc covering sieve, and suppose that `Pic⁰` is an fpqc sheaf. Then
`H` represents `Pic⁰` in such a way that `q` is the Mumford morphism of `L`, if and only if the
kernel of `q` is `K(L)` and the Mumford map `φ_L` is fpqc-locally surjective. -/
theorem exists_mumfordPicardZeroMorphism_eq_iff :
    (∃ hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy H,
        hP.mumfordPicardZeroMorphism hc = q) ↔
      (∀ ⦃T : Over S⦄ (a : T ⟶ G),
        a ≫ q = 1 ↔ a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T) ∧
      Presheaf.IsLocallySurjective (Scheme.fpqcTopology.over S) (mumfordPicardZeroMap hc) := by
  simp only [← mumfordPicardZeroHom_eq_one_iff hc, isLocallySurjective_mumfordPicardZeroMap_iff]
  refine Iff.trans (exists_congr fun hP ↦ ?_) <|
    (Sheaf.isSheaf_obj_comp ⟨_, hF⟩ (forget CommGrpCat)).exists_representableBy_iff
      (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) hcov
      (mumfordPicardZeroHom hc)
      (fun _ _ ↦ rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom hc)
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
  Presieve.IsSheaf.homEquiv_eq_descHom
    (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) _ hcov _ _ _ hP
    (fun _ a ↦ h ▸ hP.homEquiv'_comp_mumfordPicardZeroMorphism hc a) x

end TauCeti.GroupScheme
