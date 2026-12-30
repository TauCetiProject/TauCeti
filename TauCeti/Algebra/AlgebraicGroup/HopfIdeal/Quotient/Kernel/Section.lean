/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Product

public import TauCeti.Algebra.HopfAlgebra.Antipode
/-!
# An extension of affine groups with a regular section is a product of schemes

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups over a commutative ring `R`,
given on coordinate Hopf algebras by `p : O(Q) ⟶ O(G)` and `i : O(G) ⟶ O(N)`
(`TauCeti.CommHopfAlgCat.IsShortExact`). A *regular section* of `G → Q` is a morphism of the
underlying affine schemes `Q → G` that is a right inverse of the quotient map; on coordinate
algebras it is an algebra map `s : O(G) →ₐ[R] O(Q)` with `s ∘ p = id`. It need not be a group
homomorphism.

Such a section trivializes the `N`-torsor `G → Q`: the morphism of schemes

```text
N × Q → G,   (n, g) ↦ n · s(g)
```

is an isomorphism, with inverse `e ↦ (e · s(π(e))⁻¹, π(e))`, where `π : G → Q` is the quotient
map. On coordinate algebras it is the algebra map `(i ⊗ s) ∘ Δ : O(G) → O(N) ⊗ O(Q)`,
`CommHopfAlgCat.Hom.sectionProductAlgHom`, and this file proves that it is bijective. It is an
isomorphism of schemes only: the group law of `G` corresponds to a multiplication on `N × Q`
twisted by the conjugation action of `Q` on `N` and by the factor set of the section.

For restriction of injective comodules to `N` we also use the trivialization
`Q × N → G`, `(q, n) ↦ s(q)⁻¹ n`. Its coordinate map is
`((s ∘ S) ⊗ i) ∘ Δ : O(G) → O(Q) ⊗ O(N)`, where `S` is the antipode of `O(G)`.

The proof is on points over every commutative `R`-algebra `A`, followed by the Yoneda lemma. If
`n · s(g) = n' · s(g')`, applying `π` gives `g = g'`, and then `n = n'` because `N(A) → G(A)` is
injective. Given `e ∈ G(A)`, the point `e · s(π(e))⁻¹` lies in the kernel of `π`, which is the
image of `N(A)`.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsShortExact.bijective_map_comp_antipode_comul`: the coordinate
  map of the second trivialization `(q, n) ↦ s(q)⁻¹ n` is bijective.
* `CommHopfAlgCat.Hom.sectionProductAlgHom`: the coordinate map of `(n, g) ↦ n · s(g)`.
* `CommHopfAlgCat.Hom.toConv_productMap_comp_sectionProductAlgHom`: its effect on points.
* `CommHopfAlgCat.Hom.sectionProductAlgHom_surjective`: a criterion for `(n, g) ↦ n · s(g)` to
  be a closed immersion.
* `TauCeti.CommHopfAlgCat.IsShortExact.sectionProductPointsEquiv`: the bijection
  `N(A) × Q(A) ≃ G(A)`, `(n, g) ↦ n · s(g)`, for every commutative algebra `A`; the coordinates of
  a point `e` of `G` are `e · s(π(e))⁻¹` and `π(e)`
  (`mapDomain_sectionProductPointsEquiv_symm_apply_fst`,
  `sectionProductPointsEquiv_symm_apply_snd`), and the bijection is natural in `A`
  (`mapValue_sectionProductPointsEquiv`).
* `TauCeti.CommHopfAlgCat.IsShortExact.sectionProductAlgEquiv`: **the isomorphism of coordinate
  algebras `O(G) ≃ O(N) ⊗ O(Q)`.** It induces the bijection above on points
  (`sectionProductPointsEquiv_pointsMulEquiv`,
  `pointsMulEquiv_toConv_comp_sectionProductAlgEquiv_symm`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.e (torsors) and §§15.9–15.10.
* G. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §§2.2–2.3.
-/

public section

open WithConv
open scoped TensorProduct

universe u v v' w

namespace CommHopfAlgCat.Hom

variable {R : Type u} [CommRing R] {G N : CommHopfAlgCat.{v} R}
  {Q : Type v'} [CommRing Q] [Algebra R Q]

/-- The coordinate map of the morphism of schemes `N × Q → G`, `(n, g) ↦ n · s(g)`, attached to
a closed subgroup `N ⊆ G` with coordinate map `i` and a morphism of schemes `Q → G` with
coordinate map `s`: the composite `(i ⊗ s) ∘ Δ` of the comultiplication of `O(G)` with `i ⊗ s`.
Here `Q` is any affine scheme over `R`, not necessarily a group. -/
noncomputable def sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q) : G →ₐ[R] N ⊗[R] Q :=
  (Algebra.TensorProduct.map i.hom.toAlgHom s).comp (Bialgebra.comulAlgHom R G)

/-- The coordinate map of `(n, g) ↦ n · s(g)` is `(i ⊗ s) ∘ Δ`. -/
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

variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- On points, the morphism with coordinate map `i.sectionProductAlgHom s` sends a pair `(n, g)`
of a point of `N` and a point of `Q` to the product `n · s(g)` in the group of points of `G`. -/
theorem toConv_productMap_comp_sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q)
    (n : N →ₐ[R] A) (g : Q →ₐ[R] A) :
    toConv ((Algebra.TensorProduct.productMap n g).comp (i.sectionProductAlgHom s)) =
      BialgHom.mapDomain i.hom (toConv n) * toConv (g.comp s) := by
  simp only [AlgHom.convMul_def, sectionProductAlgHom_def,
    Algebra.TensorProduct.productMap_eq_comp_map, BialgHom.mapDomain_apply,
    Algebra.TensorProduct.map_comp, AlgHom.comp_assoc]

/-- On points, the morphism with coordinate map `i.sectionProductAlgHom s` sends a point `f` of
`N × Q` to the product of its first coordinate with the section at its second coordinate. -/
theorem toConv_comp_sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q) (f : N ⊗[R] Q →ₐ[R] A) :
    toConv (f.comp (i.sectionProductAlgHom s)) =
      BialgHom.mapDomain i.hom (toConv (f.comp Algebra.TensorProduct.includeLeft)) *
        toConv ((f.comp Algebra.TensorProduct.includeRight).comp s) := by
  rw [← toConv_productMap_comp_sectionProductAlgHom,
    AlgHom.productMap_comp_includeLeft_includeRight]

/-- The specializations of `i.sectionProductAlgHom s` are the products `n · s(g)` of a point `n` of
`N` and the image of a point `g` of `Q`. -/
theorem exists_comp_sectionProductAlgHom_eq_iff (i : G ⟶ N) (s : G →ₐ[R] Q)
    (x : WithConv (G →ₐ[R] A)) :
    (∃ f : N ⊗[R] Q →ₐ[R] A, f.comp (i.sectionProductAlgHom s) = x.ofConv) ↔
      ∃ (n : WithConv (N →ₐ[R] A)) (g : WithConv (Q →ₐ[R] A)),
        BialgHom.mapDomain i.hom n * toConv (g.ofConv.comp s) = x :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨_, toConv (f.comp Algebra.TensorProduct.includeRight),
      (i.toConv_comp_sectionProductAlgHom s f).symm.trans (congrArg toConv hf)⟩,
    fun ⟨n, g, h⟩ ↦ ⟨Algebra.TensorProduct.productMap n.ofConv g.ofConv, WithConv.toConv_injective
      ((i.toConv_productMap_comp_sectionProductAlgHom s n.ofConv g.ofConv).trans h)⟩⟩

/-- **A criterion for `(n, g) ↦ n · s(g)` to be a closed immersion.** For a closed subgroup `N` the
pullback of functions is surjective as soon as the functions on `Q` lie in its image: over the image
the points `n · s(g)` and `s(g)` are both defined, hence so is `n`. -/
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

namespace TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R}

section Points

variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- A regular section of a morphism of affine groups `G → Q`, with coordinate map `p`, is a
section on points. -/
theorem mapDomain_hom_toConv_comp {p : Q ⟶ G} (s : G →ₐ[R] Q)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) (g : Q →ₐ[R] A) :
    BialgHom.mapDomain p.hom (toConv (g.comp s)) = toConv g := by
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_assoc, hs, AlgHom.comp_id]

end Points

namespace IsShortExact

variable {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i) (s : G →ₐ[R] Q)
  (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q)

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

include h hs in
/-- For a short exact sequence `1 → N → G → Q → 1` with a regular section `s`, the map
`N(A) × Q(A) → G(A)`, `(n, g) ↦ n · s(g)`, is bijective for every commutative algebra `A`. -/
theorem bijective_mapDomain_mul_toConv_comp :
    Function.Bijective fun q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ↦
      BialgHom.mapDomain i.hom q.1 * toConv (q.2.ofConv.comp s) := by
  constructor
  · rintro ⟨n, g⟩ ⟨n', g'⟩ heq
    have heq' : BialgHom.mapDomain i.hom n * toConv (g.ofConv.comp s) =
        BialgHom.mapDomain i.hom n' * toConv (g'.ofConv.comp s) := heq
    -- Applying the quotient map recovers the second coordinate.
    have hg := congrArg (BialgHom.mapDomain p.hom) heq'
    simp only [map_mul, h.mapDomain_hom_mapDomain_hom_eq_one, one_mul,
      mapDomain_hom_toConv_comp s hs, toConv_ofConv] at hg
    -- The first coordinates then agree, since `N(A) → G(A)` is injective.
    rw [hg, mul_left_inj] at heq'
    rw [BialgHom.mapDomain_injective_of_surjective i.hom h.surjective heq', hg]
  · intro e
    -- The point `e · s(π(e))⁻¹` lies in the kernel of the quotient map, so it comes from `N`.
    have hker : e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ ∈
        (BialgHom.mapDomain (A := A) p.hom).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mapDomain_hom_toConv_comp s hs, toConv_ofConv,
        mul_inv_cancel]
    obtain ⟨n, hn⟩ : ∃ n : WithConv (N →ₐ[R] A), BialgHom.mapDomain i.hom n =
        e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ :=
      (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of R A)).le hker
    exact ⟨(n, BialgHom.mapDomain p.hom e), by simp only [hn, inv_mul_cancel_right]⟩

variable (A) in
/-- **An extension with a regular section is a product on points.** For a short exact sequence
`1 → N → G → Q → 1` with a regular section `s`, the points of `G` over a commutative algebra `A`
are the pairs of a point `n` of `N` and a point `g` of `Q`, through `(n, g) ↦ n · s(g)`. This is a
bijection of sets, not of groups. -/
noncomputable def sectionProductPointsEquiv :
    WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ≃ WithConv (G →ₐ[R] A) :=
  Equiv.ofBijective _ (h.bijective_mapDomain_mul_toConv_comp s hs)

/-- The point with coordinates `(n, g)` is the product `n · s(g)`. -/
@[simp]
theorem sectionProductPointsEquiv_apply (q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A)) :
    h.sectionProductPointsEquiv s hs A q =
      BialgHom.mapDomain i.hom q.1 * toConv (q.2.ofConv.comp s) := (rfl)

/-- The `Q`-coordinate of a point of `G` is its image under the quotient map. -/
@[simp]
theorem sectionProductPointsEquiv_symm_apply_snd (e : WithConv (G →ₐ[R] A)) :
    ((h.sectionProductPointsEquiv s hs A).symm e).2 = BialgHom.mapDomain p.hom e := by
  have he := congrArg (BialgHom.mapDomain p.hom)
    ((h.sectionProductPointsEquiv s hs A).apply_symm_apply e)
  rw [sectionProductPointsEquiv_apply, map_mul, h.mapDomain_hom_mapDomain_hom_eq_one, one_mul,
    mapDomain_hom_toConv_comp s hs, toConv_ofConv] at he
  exact he

/-- The `N`-coordinate of a point `e` of `G` is `e · s(π(e))⁻¹`, where `π` is the quotient map. -/
theorem mapDomain_sectionProductPointsEquiv_symm_apply_fst (e : WithConv (G →ₐ[R] A)) :
    BialgHom.mapDomain i.hom ((h.sectionProductPointsEquiv s hs A).symm e).1 =
      e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ := by
  have he := (h.sectionProductPointsEquiv s hs A).apply_symm_apply e
  rw [sectionProductPointsEquiv_apply, sectionProductPointsEquiv_symm_apply_snd] at he
  rw [eq_mul_inv_iff_mul_eq, he]

/-- The identification of the points of `G` with pairs of points of `N` and `Q` is natural in the
value algebra. -/
theorem mapValue_sectionProductPointsEquiv {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A)) :
    AlgHom.mapValue φ (h.sectionProductPointsEquiv s hs A q) =
      h.sectionProductPointsEquiv s hs B (AlgHom.mapValue φ q.1, AlgHom.mapValue φ q.2) := by
  simp only [sectionProductPointsEquiv_apply, map_mul, BialgHom.mapDomain_mapValue_apply]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc]

/-- The identification of points `(n, g) ↦ n · s(g)` is induced by the morphism of schemes
`N × Q → G` with coordinate map `i.sectionProductAlgHom s`. -/
theorem sectionProductPointsEquiv_pointsMulEquiv (f : WithConv (N ⊗[R] Q →ₐ[R] A)) :
    h.sectionProductPointsEquiv s hs A (AffineGroup.Product.pointsMulEquiv f) =
      toConv (f.ofConv.comp (i.sectionProductAlgHom s)) := by
  simp only [i.toConv_comp_sectionProductAlgHom, sectionProductPointsEquiv_apply,
    AffineGroup.Product.pointsMulEquiv_apply, BialgHom.mapDomain_apply,
    Bialgebra.TensorProduct.includeLeft_toAlgHom, Bialgebra.TensorProduct.includeRight_toAlgHom]

end Points

include h hs in
/-- The coordinate map of `N × Q → G`, `(n, g) ↦ n · s(g)`, is bijective when `s` is a regular
section of a short exact sequence `1 → N → G → Q → 1`. -/
theorem sectionProductAlgHom_bijective : Function.Bijective (i.sectionProductAlgHom s) := by
  -- The Yoneda lemma: precomposition is bijective on points with values in every algebra, and it
  -- is used for the algebras `O(G)` and `O(N) ⊗ O(Q)`.
  have hbij (A : Type v) [CommRing A] [Algebra R A] :
      Function.Bijective fun f : N ⊗[R] Q →ₐ[R] A ↦ f.comp (i.sectionProductAlgHom s) := by
    have hfun : (fun f : N ⊗[R] Q →ₐ[R] A ↦ f.comp (i.sectionProductAlgHom s)) =
        ofConv ∘ h.sectionProductPointsEquiv s hs A ∘ AffineGroup.Product.pointsMulEquiv ∘
          toConv :=
      funext fun f ↦
        congrArg ofConv (h.sectionProductPointsEquiv_pointsMulEquiv s hs (toConv f)).symm
    rw [hfun]
    exact ofConv_bijective.comp (((h.sectionProductPointsEquiv s hs A).bijective.comp
      AffineGroup.Product.pointsMulEquiv.bijective).comp toConv_bijective)
  obtain ⟨ψ, hψ : ψ.comp (i.sectionProductAlgHom s) = AlgHom.id R G⟩ :=
    (hbij G).2 (AlgHom.id R G)
  have hψ' : (i.sectionProductAlgHom s).comp ψ = AlgHom.id R (N ⊗[R] Q) :=
    (hbij (N ⊗[R] Q)).1 <| by
      simp only [AlgHom.comp_assoc, hψ, AlgHom.comp_id, AlgHom.id_comp]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, fun x ↦ DFunLike.congr_fun hψ x, fun y ↦ DFunLike.congr_fun hψ' y⟩

/-- **An extension of affine groups with a regular section is a product of schemes.** For a short
exact sequence `1 → N → G → Q → 1` and a regular section `s` of `G → Q`, the morphism of schemes
`N × Q → G`, `(n, g) ↦ n · s(g)`, is an isomorphism: on coordinate algebras,
`(i ⊗ s) ∘ Δ : O(G) → O(N) ⊗ O(Q)` is an isomorphism of algebras. It is not compatible with the
group structures unless `s` is a homomorphism commuting with `N`. -/
noncomputable def sectionProductAlgEquiv : G ≃ₐ[R] N ⊗[R] Q :=
  AlgEquiv.ofBijective (i.sectionProductAlgHom s) (h.sectionProductAlgHom_bijective s hs)

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)` is the coordinate map of `(n, g) ↦ n · s(g)`. -/
@[simp]
theorem sectionProductAlgEquiv_apply (x : G) :
    h.sectionProductAlgEquiv s hs x = i.sectionProductAlgHom s x := (rfl)

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)`, as an algebra map, is the coordinate map of
`(n, g) ↦ n · s(g)`. -/
@[simp]
theorem toAlgHom_sectionProductAlgEquiv :
    (h.sectionProductAlgEquiv s hs).toAlgHom = i.sectionProductAlgHom s := (rfl)

include h hs in
/-- The second coordinate of `n · s(g)` is `g`: the coordinate map of `(n, g) ↦ n · s(g)` sends a
function pulled back from the quotient `Q` to the same function of the second coordinate. -/
theorem sectionProductAlgHom_comp_hom :
    (i.sectionProductAlgHom s).comp p.hom.toAlgHom = Algebra.TensorProduct.includeRight := by
  have hid := i.toConv_comp_sectionProductAlgHom s (AlgHom.id R (N ⊗[R] Q))
  rw [AlgHom.id_comp, AlgHom.id_comp, AlgHom.id_comp] at hid
  have hp := congrArg (BialgHom.mapDomain p.hom) hid
  rw [map_mul, h.mapDomain_hom_mapDomain_hom_eq_one, one_mul, mapDomain_hom_toConv_comp s hs,
    BialgHom.mapDomain_apply, ofConv_toConv] at hp
  exact toConv_injective hp

include h hs in
/-- The coordinate map of `(n, g) ↦ n · s(g)` sends a function `x` pulled back from the quotient
to `1 ⊗ x`. -/
theorem sectionProductAlgHom_hom_apply (x : Q) :
    i.sectionProductAlgHom s (p.hom x) = 1 ⊗ₜ[R] x :=
  DFunLike.congr_fun (h.sectionProductAlgHom_comp_hom s hs) x

/-- The inverse of the isomorphism `O(G) ≃ O(N) ⊗ O(Q)` sends `1 ⊗ x` to the pullback of `x`
along the quotient map: the `Q`-coordinate of a point of `G` is its image in `Q`. -/
@[simp]
theorem sectionProductAlgEquiv_symm_one_tmul (x : Q) :
    (h.sectionProductAlgEquiv s hs).symm (1 ⊗ₜ[R] x) = p.hom x := by
  rw [AlgEquiv.symm_apply_eq, sectionProductAlgEquiv_apply, h.sectionProductAlgHom_hom_apply s hs]

/-- The inverse isomorphism of schemes `G → N × Q` sends a point of `G` to its coordinates
`(e · s(π(e))⁻¹, π(e))` with respect to the section. -/
theorem pointsMulEquiv_toConv_comp_sectionProductAlgEquiv_symm {A : Type w} [CommRing A]
    [Algebra R A] (e : WithConv (G →ₐ[R] A)) :
    AffineGroup.Product.pointsMulEquiv
        (toConv (e.ofConv.comp (h.sectionProductAlgEquiv s hs).symm.toAlgHom)) =
      (h.sectionProductPointsEquiv s hs A).symm e := by
  rw [Equiv.eq_symm_apply, sectionProductPointsEquiv_pointsMulEquiv, ofConv_toConv]
  exact WithConv.ofConv_injective <| AlgHom.ext fun x ↦
    congrArg e.ofConv ((h.sectionProductAlgEquiv s hs).symm_apply_apply x)

end IsShortExact

end TauCeti.CommHopfAlgCat

open CategoryTheory
open scoped TensorProduct
namespace TauCeti
namespace CommHopfAlgCat.IsShortExact

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R} {p : Q ⟶ G} {i : G ⟶ N}

/-- For a short exact sequence `1 → N → G → Q → 1` of affine groups with a regular section `s` of
`G → Q`, the morphism `Q × N → G`, `(q, n) ↦ s(q)⁻¹ n`, is an isomorphism: its coordinate map is
bijective. -/
theorem bijective_map_comp_antipode_comul (h : IsShortExact p i) (s : G →ₐ[R] Q)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    Function.Bijective
      (TensorProduct.map (s.toLinearMap ∘ₗ HopfAlgebra.antipode R)
        (i.hom.toCoalgHom : G →ₗ[R] N) ∘ₗ Coalgebra.comul) := by
  let e : G ≃ₗ[R] Q ⊗[R] N :=
    (HopfAlgebra.antipodeAlgEquiv (R := R) (A := G)).toLinearEquiv ≪≫ₗ
      (h.sectionProductAlgEquiv s hs).toLinearEquiv ≪≫ₗ
      TensorProduct.comm R N Q ≪≫ₗ
      (HopfAlgebra.antipodeAlgEquiv (R := R) (A := N)).toLinearEquiv.lTensor Q
  convert e.bijective using 1
  funext x
  simp only [e, LinearEquiv.trans_apply, AlgEquiv.coe_toLinearEquiv,
    HopfAlgebra.antipodeAlgEquiv_apply]
  rw [h.sectionProductAlgEquiv_apply, i.sectionProductAlgHom_def, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply, HopfAlgebra.antipode_comul_antidistrib_apply,
    LinearMap.comp_apply]
  induction Coalgebra.comul (R := R) x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    have hb : HopfAlgebra.antipode R (i.hom (HopfAlgebra.antipode R b)) = i.hom b := by
      rw [← BialgHomClass.map_antipode, HopfAlgebra.antipode_antipode]
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      LinearEquiv.lTensor_tmul, AlgEquiv.coe_toLinearEquiv, HopfAlgebra.antipodeAlgEquiv_apply]
    exact congrArg (s (HopfAlgebra.antipode R a) ⊗ₜ[R] ·) hb.symm


end CommHopfAlgCat.IsShortExact

end TauCeti
