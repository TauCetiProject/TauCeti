/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The product of a homomorphism and a morphism into an affine group scheme

Let `G` and `N` be affine group schemes over a commutative ring `R`, and let `ν : N → G` be a
homomorphism, given on coordinate Hopf algebras by `i : O(G) ⟶ O(N)`. Let `Q` be any affine scheme
over `R`, and let `Q → G` be a morphism of schemes, given by an algebra map
`s : O(G) →ₐ[R] O(Q)`. On points we also write `s` for this morphism. This file studies the morphism
of schemes

```text
N × Q → G,   (n, g) ↦ ν(n) · s(g).
```

On coordinate algebras it is the algebra map `(i ⊗ s) ∘ Δ : O(G) → O(N) ⊗ O(Q)`. The name comes from
the case where `N` is the kernel of a quotient map `G → Q` and `s` is a regular section of it; then
the morphism is an isomorphism (`CommHopfAlgCat.Hom.sectionProductAlgEquiv`).

## Main declarations

* `CommHopfAlgCat.Hom.sectionProductAlgHom`: the coordinate map of `(n, g) ↦ ν(n) · s(g)`.
* `CommHopfAlgCat.Hom.toAlgHom_map_comp_comulBialgHom`: for commutative `G` and a homomorphism `s`,
  it underlies a morphism of bialgebras.
* `CommHopfAlgCat.Hom.projectLeft_sectionProductAlgHom` and
  `CommHopfAlgCat.Hom.projectRight_sectionProductAlgHom`: if `Q` is an affine monoid scheme, the two
  components of `(i ⊗ s) ∘ Δ` are `i`, provided that `s` is a homomorphism, and `s`.
* `CommHopfAlgCat.Hom.map_sectionProductAlgHom`: it is natural.
* `CommHopfAlgCat.Hom.toConv_productMap_comp_sectionProductAlgHom`: its effect on points.
* `CommHopfAlgCat.Hom.mapDomain_mapDomain_mul_toConv_comp` and
  `CommHopfAlgCat.Hom.sectionProductAlgHom_comp_toAlgHom`: if `s` is a section of a homomorphism
  `G → Q` which is trivial on `N`, then the image of `ν(n) · s(g)` in `Q` is `g`.
* `CommHopfAlgCat.Hom.exists_comp_sectionProductAlgHom_eq_iff`: its specializations are the products
  `ν(n) · s(g)`.
* `CommHopfAlgCat.Hom.sectionProductAlgHom_surjective`: a criterion for the morphism to be a closed
  immersion.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2 (products and semidirect products) and §2.e
  (torsors).
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u v v' w

namespace CommHopfAlgCat.Hom

variable {R : Type u} [CommRing R] {G N : CommHopfAlgCat.{v} R}
  {Q : Type v'} [CommRing Q] [Algebra R Q]

/-- The coordinate map of the morphism of schemes `N × Q → G`, `(n, g) ↦ ν(n) · s(g)`, attached to
a homomorphism `ν : N → G` of affine group schemes with coordinate map `i` and a morphism of schemes
`Q → G` with coordinate map `s`: the composite `(i ⊗ s) ∘ Δ` of the comultiplication of `O(G)` with
`i ⊗ s`. Here `Q` is any affine scheme over `R`, not necessarily a group. -/
noncomputable def sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q) : G →ₐ[R] N ⊗[R] Q :=
  (Algebra.TensorProduct.map i.hom.toAlgHom s).comp (Bialgebra.comulAlgHom R G)

/-- The coordinate map of `(n, g) ↦ ν(n) · s(g)` is `(i ⊗ s) ∘ Δ`. -/
theorem sectionProductAlgHom_def (i : G ⟶ N) (s : G →ₐ[R] Q) :
    i.sectionProductAlgHom s =
      (Algebra.TensorProduct.map i.hom.toAlgHom s).comp (Bialgebra.comulAlgHom R G) := by
  unfold sectionProductAlgHom
  rfl

/-- The underlying linear map of `i.sectionProductAlgHom s` is `(i ⊗ s) ∘ Δ`. -/
theorem sectionProductAlgHom_toLinearMap (i : G ⟶ N) (s : G →ₐ[R] Q) :
    (i.sectionProductAlgHom s).toLinearMap =
      TensorProduct.map (i.hom.toCoalgHom : G →ₗ[R] N) s.toLinearMap ∘ₗ Coalgebra.comul := by
  apply LinearMap.ext
  intro x
  simp [sectionProductAlgHom_def,
    TensorProduct.AlgebraTensorModule.map_eq, AlgHom.toLinearMap_eq_coe i.hom.toAlgHom,
    BialgHom.toAlgHom_toLinearMap, BialgHom.toCoalgHom_toLinearMap]

/-- For a commutative affine group `G`, the homomorphism `N × Q → G`, `(n, g) ↦ ν(n) · σ(g)`, given
by homomorphisms `N → G` and `Q → G`, has as underlying morphism of schemes the one with coordinate
map `sectionProductAlgHom`. Here `Q` is an affine monoid scheme. -/
theorem toAlgHom_map_comp_comulBialgHom {Q : Type*} [CommRing Q] [Bialgebra R Q]
    [Coalgebra.IsCocomm R G] (i : G ⟶ N) (r : G →ₐc[R] Q) :
    ((Bialgebra.TensorProduct.map i.hom r).comp (Bialgebra.comulBialgHom R G)).toAlgHom =
      i.sectionProductAlgHom r.toAlgHom := by
  -- Mathlib defines `comulBialgHom` by extending `comulAlgHom`, with no lemma for this projection.
  have h : (Bialgebra.comulBialgHom R G).toAlgHom = Bialgebra.comulAlgHom R G := rfl
  rw [BialgHom.comp_toAlgHom, Bialgebra.TensorProduct.map_toAlgHom, h, sectionProductAlgHom_def]

/-- If `Q → G` is a homomorphism, with coordinate map `r`, then the first component of
`(i ⊗ r) ∘ Δ` is `i`: the restriction of `(n, g) ↦ ν(n) · r(g)` to `N` is `ν`. -/
@[simp]
theorem projectLeft_sectionProductAlgHom {Q : Type*} [CommRing Q] [Bialgebra R Q] (i : G ⟶ N)
    (r : G →ₐc[R] Q) (x : G) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (i.sectionProductAlgHom r.toAlgHom x) =
      i.hom x := by
  rw [sectionProductAlgHom_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Bialgebra.TensorProduct.projectLeft_map_apply,
    TauCeti.Bialgebra.TensorProduct.projectLeft_comul, BialgHom.coe_toAlgHom]

/-- The second component of `(i ⊗ s) ∘ Δ` is `s`: the restriction of `(n, g) ↦ ν(n) · s(g)` to
`Q` is `s`. Here `Q` is an affine monoid scheme, but `s` need not be a homomorphism. -/
@[simp]
theorem projectRight_sectionProductAlgHom {Q : Type*} [CommRing Q] [Bialgebra R Q] (i : G ⟶ N)
    (s : G →ₐ[R] Q) (x : G) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (i.sectionProductAlgHom s x) = s x := by
  rw [sectionProductAlgHom_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Bialgebra.TensorProduct.projectRight_map_apply,
    TauCeti.Bialgebra.TensorProduct.projectRight_comul]

/-- The coordinate map of `(n, g) ↦ ν(n) · s(g)` is natural in homomorphisms of groups compatible
with `ν` and with `s`. -/
theorem map_sectionProductAlgHom {G' N' : CommHopfAlgCat.{v} R} {Q' : Type*} [CommRing Q']
    [Algebra R Q'] (i : G ⟶ N) (s : G →ₐ[R] Q) (i' : G' ⟶ N') (s' : G' →ₐ[R] Q') (f : G ⟶ G')
    (a : N ⟶ N') (b : Q →ₐ[R] Q') (ha : i ≫ a = f ≫ i') (hb : b.comp s = s'.comp f.hom.toAlgHom)
    (x : G) :
    Algebra.TensorProduct.map a.hom.toAlgHom b (i.sectionProductAlgHom s x) =
      i'.sectionProductAlgHom s' (f.hom x) := by
  have ha' : a.hom.toAlgHom.comp i.hom.toAlgHom = i'.hom.toAlgHom.comp f.hom.toAlgHom := by
    simpa only [hom_comp, BialgHom.comp_toAlgHom] using congrArg (fun g ↦ g.hom.toAlgHom) ha
  have h : (Algebra.TensorProduct.map a.hom.toAlgHom b).comp (i.sectionProductAlgHom s) =
      (i'.sectionProductAlgHom s').comp f.hom.toAlgHom := by
    simp only [sectionProductAlgHom_def, AlgHom.comp_assoc, ← BialgHom.map_comp_comulAlgHom]
    simp only [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, ha', hb]
  exact DFunLike.congr_fun h x

variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- On points, the morphism with coordinate map `i.sectionProductAlgHom s` sends a pair `(n, g)`
of a point of `N` and a point of `Q` to the product `ν(n) · s(g)` of their images in the group of
points of `G`. -/
theorem toConv_productMap_comp_sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q)
    (n : N →ₐ[R] A) (g : Q →ₐ[R] A) :
    toConv ((Algebra.TensorProduct.productMap n g).comp (i.sectionProductAlgHom s)) =
      BialgHom.mapDomain i.hom (toConv n) * toConv (g.comp s) := by
  simp only [AlgHom.convMul_def, sectionProductAlgHom_def,
    Algebra.TensorProduct.productMap_eq_comp_map, BialgHom.mapDomain_apply,
    Algebra.TensorProduct.map_comp, AlgHom.comp_assoc]

/-- On points, the morphism with coordinate map `i.sectionProductAlgHom s` sends a point `f` of
`N × Q` to the product of the images in `G` of its two coordinates. -/
theorem toConv_comp_sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q) (f : N ⊗[R] Q →ₐ[R] A) :
    toConv (f.comp (i.sectionProductAlgHom s)) =
      BialgHom.mapDomain i.hom (toConv (f.comp Algebra.TensorProduct.includeLeft)) *
        toConv ((f.comp Algebra.TensorProduct.includeRight).comp s) := by
  rw [← toConv_productMap_comp_sectionProductAlgHom,
    AlgHom.productMap_comp_includeLeft_includeRight]

/-- Let `G → Q` be a homomorphism to an affine monoid scheme, with coordinate map `p`, which is
trivial on `N`, and let `s` be a section of it. Then the image of the point `ν(n) · s(g)` in `Q` is
`g`. -/
theorem mapDomain_mapDomain_mul_toConv_comp {Q : Type*} [CommRing Q] [Bialgebra R Q] (i : G ⟶ N)
    (s : G →ₐ[R] Q) {p : Q →ₐc[R] G} (hp : ∀ x, i.hom (p x) = algebraMap R N (Coalgebra.counit x))
    (hs : s.comp p.toAlgHom = AlgHom.id R Q) (n : WithConv (N →ₐ[R] A))
    (g : WithConv (Q →ₐ[R] A)) :
    BialgHom.mapDomain p (BialgHom.mapDomain i.hom n * toConv (g.ofConv.comp s)) = g := by
  rw [map_mul, BialgHom.mapDomain_mapDomain_eq_one hp, one_mul]
  simp only [BialgHom.mapDomain_apply, AlgHom.comp_assoc, hs, AlgHom.comp_id, toConv_ofConv]

/-- If `G → Q` is a homomorphism which is trivial on `N` and `s` is a section of it, then the
coordinate map of `(n, g) ↦ ν(n) · s(g)` sends a function pulled back from `Q` to the same function
of the second coordinate. -/
theorem sectionProductAlgHom_comp_toAlgHom {Q : Type*} [CommRing Q] [Bialgebra R Q] (i : G ⟶ N)
    (s : G →ₐ[R] Q) {p : Q →ₐc[R] G} (hp : ∀ x, i.hom (p x) = algebraMap R N (Coalgebra.counit x))
    (hs : s.comp p.toAlgHom = AlgHom.id R Q) :
    (i.sectionProductAlgHom s).comp p.toAlgHom = Algebra.TensorProduct.includeRight := by
  have hid := i.toConv_comp_sectionProductAlgHom s (AlgHom.id R (N ⊗[R] Q))
  rw [AlgHom.id_comp, AlgHom.id_comp, AlgHom.id_comp] at hid
  have h := i.mapDomain_mapDomain_mul_toConv_comp s hp hs (A := N ⊗[R] Q)
    (toConv Algebra.TensorProduct.includeLeft) (toConv Algebra.TensorProduct.includeRight)
  rw [ofConv_toConv, ← hid, BialgHom.mapDomain_apply, ofConv_toConv] at h
  exact toConv_injective h

/-- The coordinate map of `(n, g) ↦ ν(n) · s(g)` sends a function `x` pulled back from `Q` to
`1 ⊗ x`, if `G → Q` is a homomorphism which is trivial on `N` and `s` is a section of it. -/
theorem sectionProductAlgHom_apply_apply {Q : Type*} [CommRing Q] [Bialgebra R Q] (i : G ⟶ N)
    (s : G →ₐ[R] Q) {p : Q →ₐc[R] G} (hp : ∀ x, i.hom (p x) = algebraMap R N (Coalgebra.counit x))
    (hs : s.comp p.toAlgHom = AlgHom.id R Q) (x : Q) :
    i.sectionProductAlgHom s (p x) = 1 ⊗ₜ[R] x := by
  simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, Algebra.TensorProduct.includeRight_apply]
    using DFunLike.congr_fun (i.sectionProductAlgHom_comp_toAlgHom s hp hs) x

/-- The specializations of `i.sectionProductAlgHom s` are the products `ν(n) · s(g)` of the
images of a point `n` of `N` and a point `g` of `Q`. -/
theorem exists_comp_sectionProductAlgHom_eq_iff (i : G ⟶ N) (s : G →ₐ[R] Q)
    (x : WithConv (G →ₐ[R] A)) :
    (∃ f : N ⊗[R] Q →ₐ[R] A, f.comp (i.sectionProductAlgHom s) = x.ofConv) ↔
      ∃ (n : WithConv (N →ₐ[R] A)) (g : WithConv (Q →ₐ[R] A)),
        BialgHom.mapDomain i.hom n * toConv (g.ofConv.comp s) = x :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨_, toConv (f.comp Algebra.TensorProduct.includeRight),
      (i.toConv_comp_sectionProductAlgHom s f).symm.trans (congrArg toConv hf)⟩,
    fun ⟨n, g, h⟩ ↦ ⟨Algebra.TensorProduct.productMap n.ofConv g.ofConv, WithConv.toConv_injective
      ((i.toConv_productMap_comp_sectionProductAlgHom s n.ofConv g.ofConv).trans h)⟩⟩

/-- **A criterion for `(n, g) ↦ ν(n) · s(g)` to be a closed immersion.** If `ν` is the inclusion of
a closed subgroup, that is, if `i` is surjective, then the pullback of functions is surjective as
soon as the functions on `Q` lie in its image: over the image the points `ν(n) · s(g)` and `s(g)`
are both defined, hence so is `n`. -/
theorem sectionProductAlgHom_surjective (i : G ⟶ N) (hi : Function.Surjective i.hom)
    (s : G →ₐ[R] Q) (h : ∀ y : Q, 1 ⊗ₜ[R] y ∈ (i.sectionProductAlgHom s).range) :
    Function.Surjective (i.sectionProductAlgHom s) := by
  -- The points with values in the range form a subgroup.
  have hmem (a : G →ₐ[R] N ⊗[R] Q) :
      toConv a ∈ (AlgHom.mapValue (H := G) (i.sectionProductAlgHom s).range.val).range ↔
        ∀ x, a x ∈ (i.sectionProductAlgHom s).range := by
    simpa only [MonoidHom.mem_mrange, MonoidHom.mem_range, Subalgebra.range_val] using
      AlgHom.mem_mrange_mapValue_iff (φ := (i.sectionProductAlgHom s).range.val) (f := toConv a)
        Subtype.val_injective
  have hs := (hmem (Algebra.TensorProduct.includeRight.comp s)).mpr fun x ↦ h (s x)
  have hp := (hmem _).mpr (i.sectionProductAlgHom s).mem_range_self
  have hid := i.toConv_comp_sectionProductAlgHom s (AlgHom.id R (N ⊗[R] Q))
  rw [AlgHom.id_comp, AlgHom.id_comp, AlgHom.id_comp, BialgHom.mapDomain_apply, ofConv_toConv]
    at hid
  rw [hid] at hp
  have hl := (hmem _).mp ((Subgroup.mul_mem_cancel_right _ hs).mp hp)
  rw [← AlgHom.range_eq_top, ← top_le_iff, ← Algebra.TensorProduct.adjoin_tmul_eq_top,
    Algebra.adjoin_le_iff]
  rintro _ ⟨n, y, rfl⟩
  obtain ⟨x, rfl⟩ := hi n
  simpa using mul_mem (hl x) (h y)

end CommHopfAlgCat.Hom
