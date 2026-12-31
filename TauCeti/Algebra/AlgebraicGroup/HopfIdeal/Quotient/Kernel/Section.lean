/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SectionProduct
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints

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
image of `N(A)`. This only uses that `N` is the scheme-theoretic kernel of `π`, and not that `π` is
faithfully flat, so the statements that the two maps `N(A) × Q(A) → G(A)` and
`O(G) → O(N) ⊗ O(Q)` are bijective are proved under this weaker hypothesis.

## Main declarations

* `CommHopfAlgCat.Hom.bijective_mapDomain_mul_toConv_comp` and
  `CommHopfAlgCat.Hom.sectionProductAlgHom_bijective`: if `N` is the kernel of `G → Q`, then
  `(n, g) ↦ n · s(g)` is bijective on points, and its coordinate map is bijective.
* `TauCeti.CommHopfAlgCat.IsShortExact.bijective_map_comp_antipode_comul`: the coordinate
  map of the second trivialization `(q, n) ↦ s(q)⁻¹ n` is bijective.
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

universe u v w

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

section Kernel

/-- Let `N` be the kernel of a homomorphism `G → Q` of affine groups with a regular section `s`.
Then the map `N(A) × Q(A) → G(A)`, `(n, g) ↦ n · s(g)`, is bijective for every commutative algebra
`A`. -/
theorem _root_.CommHopfAlgCat.Hom.bijective_mapDomain_mul_toConv_comp (i : G ⟶ N) {p : Q ⟶ G}
    (hi : Function.Surjective i.hom)
    (hker : RingHom.ker i.hom.toAlgHom.toRingHom = (kernelHopfIdeal p).toIdeal)
    (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q)
    {A : Type w} [CommRing A] [Algebra R A] :
    Function.Bijective fun q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ↦
      BialgHom.mapDomain i.hom q.1 * toConv (q.2.ofConv.comp s) := by
  constructor
  · rintro ⟨n, g⟩ ⟨n', g'⟩ heq
    have heq' : BialgHom.mapDomain i.hom n * toConv (g.ofConv.comp s) =
        BialgHom.mapDomain i.hom n' * toConv (g'.ofConv.comp s) := heq
    -- Applying the quotient map recovers the second coordinate.
    have hg := congrArg (BialgHom.mapDomain p.hom) heq'
    simp only [map_mul, i.mapDomain_mapDomain_eq_one_of_kernelHopfIdeal_le hker.ge, one_mul,
      mapDomain_hom_toConv_comp s hs, toConv_ofConv] at hg
    -- The first coordinates then agree, since `N(A) → G(A)` is injective.
    rw [hg, mul_left_inj] at heq'
    rw [BialgHom.mapDomain_injective_of_surjective i.hom hi heq', hg]
  · intro e
    -- The point `e · s(π(e))⁻¹` lies in the kernel of the quotient map, so it comes from `N`.
    have he : e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ ∈
        quotientPointsSubgroup G (HopfIdeal.kerOfSurjective i.hom hi) (CommAlgCat.of R A) := by
      rw [i.kerOfSurjective_eq_kernelHopfIdeal hi hker,
        mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff, mapDomain_hom_toConv_comp s hs,
        toConv_ofConv]
    obtain ⟨n, hn⟩ :=
      (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range i.hom hi (.of R A)).le he
    exact ⟨(n, BialgHom.mapDomain p.hom e), by simp only [hn, inv_mul_cancel_right]⟩

/-- Let `N` be the kernel of a homomorphism `G → Q` of affine groups with a regular section `s`.
Then the coordinate map of `N × Q → G`, `(n, g) ↦ n · s(g)`, is bijective. -/
theorem _root_.CommHopfAlgCat.Hom.sectionProductAlgHom_bijective (i : G ⟶ N) {p : Q ⟶ G}
    (hi : Function.Surjective i.hom)
    (hker : RingHom.ker i.hom.toAlgHom.toRingHom = (kernelHopfIdeal p).toIdeal)
    (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    Function.Bijective (i.sectionProductAlgHom s) := by
  -- The Yoneda lemma: precomposition is bijective on points with values in every algebra, and it
  -- is used for the algebras `O(G)` and `O(N) ⊗ O(Q)`.
  have hbij (A : Type v) [CommRing A] [Algebra R A] :
      Function.Bijective fun f : N ⊗[R] Q →ₐ[R] A ↦ f.comp (i.sectionProductAlgHom s) := by
    have hfun : (fun f : N ⊗[R] Q →ₐ[R] A ↦ f.comp (i.sectionProductAlgHom s)) =
        ofConv ∘ (fun q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ↦
          BialgHom.mapDomain i.hom q.1 * toConv (q.2.ofConv.comp s)) ∘
            AffineGroup.Product.pointsMulEquiv ∘ toConv := by
      funext f
      simpa [AffineGroup.Product.pointsMulEquiv_apply] using
        congrArg ofConv (i.toConv_comp_sectionProductAlgHom s f)
    rw [hfun]
    exact ofConv_bijective.comp (((i.bijective_mapDomain_mul_toConv_comp hi hker s hs).comp
      AffineGroup.Product.pointsMulEquiv.bijective).comp toConv_bijective)
  obtain ⟨ψ, hψ : ψ.comp (i.sectionProductAlgHom s) = AlgHom.id R G⟩ :=
    (hbij G).2 (AlgHom.id R G)
  have hψ' : (i.sectionProductAlgHom s).comp ψ = AlgHom.id R (N ⊗[R] Q) :=
    (hbij (N ⊗[R] Q)).1 <| by
      simp only [AlgHom.comp_assoc, hψ, AlgHom.comp_id, AlgHom.id_comp]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, fun x ↦ DFunLike.congr_fun hψ x, fun y ↦ DFunLike.congr_fun hψ' y⟩

/-- The second coordinate of `n · s(g)` is `g` if `N` maps to the identity of `Q`: the coordinate
map of `(n, g) ↦ n · s(g)` sends a function pulled back from `Q` to the same function of the second
coordinate. -/
theorem _root_.CommHopfAlgCat.Hom.sectionProductAlgHom_comp_hom (i : G ⟶ N) {p : Q ⟶ G}
    (hle : (kernelHopfIdeal p).toIdeal ≤ RingHom.ker i.hom.toAlgHom.toRingHom)
    (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    (i.sectionProductAlgHom s).comp p.hom.toAlgHom = Algebra.TensorProduct.includeRight := by
  have hid := i.toConv_comp_sectionProductAlgHom s (AlgHom.id R (N ⊗[R] Q))
  rw [AlgHom.id_comp, AlgHom.id_comp, AlgHom.id_comp] at hid
  have hp := congrArg (BialgHom.mapDomain p.hom) hid
  rw [map_mul, i.mapDomain_mapDomain_eq_one_of_kernelHopfIdeal_le hle, one_mul,
    mapDomain_hom_toConv_comp s hs, BialgHom.mapDomain_apply, ofConv_toConv] at hp
  exact toConv_injective hp

/-- The coordinate map of `(n, g) ↦ n · s(g)` sends a function `x` pulled back from `Q` to `1 ⊗ x`
if `N` maps to the identity of `Q`. -/
theorem _root_.CommHopfAlgCat.Hom.sectionProductAlgHom_hom_apply (i : G ⟶ N) {p : Q ⟶ G}
    (hle : (kernelHopfIdeal p).toIdeal ≤ RingHom.ker i.hom.toAlgHom.toRingHom)
    (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) (x : Q) :
    i.sectionProductAlgHom s (p.hom x) = 1 ⊗ₜ[R] x :=
  DFunLike.congr_fun (i.sectionProductAlgHom_comp_hom hle s hs) x

end Kernel

namespace IsShortExact

variable {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i) (s : G →ₐ[R] Q)
  (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q)

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

variable (A) in
/-- **An extension with a regular section is a product on points.** For a short exact sequence
`1 → N → G → Q → 1` with a regular section `s`, the points of `G` over a commutative algebra `A`
are the pairs of a point `n` of `N` and a point `g` of `Q`, through `(n, g) ↦ n · s(g)`. This is a
bijection of sets, not of groups. -/
noncomputable def sectionProductPointsEquiv :
    WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ≃ WithConv (G →ₐ[R] A) :=
  Equiv.ofBijective _ (i.bijective_mapDomain_mul_toConv_comp h.surjective h.ker_eq s hs)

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

/-- **An extension of affine groups with a regular section is a product of schemes.** For a short
exact sequence `1 → N → G → Q → 1` and a regular section `s` of `G → Q`, the morphism of schemes
`N × Q → G`, `(n, g) ↦ n · s(g)`, is an isomorphism: on coordinate algebras,
`(i ⊗ s) ∘ Δ : O(G) → O(N) ⊗ O(Q)` is an isomorphism of algebras. It is not compatible with the
group structures unless `s` is a homomorphism commuting with `N`. -/
noncomputable def sectionProductAlgEquiv : G ≃ₐ[R] N ⊗[R] Q :=
  AlgEquiv.ofBijective (i.sectionProductAlgHom s)
    (i.sectionProductAlgHom_bijective h.surjective h.ker_eq s hs)

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)` is the coordinate map of `(n, g) ↦ n · s(g)`. -/
@[simp]
theorem sectionProductAlgEquiv_apply (x : G) :
    h.sectionProductAlgEquiv s hs x = i.sectionProductAlgHom s x := (rfl)

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)`, as an algebra map, is the coordinate map of
`(n, g) ↦ n · s(g)`. -/
@[simp]
theorem toAlgHom_sectionProductAlgEquiv :
    (h.sectionProductAlgEquiv s hs).toAlgHom = i.sectionProductAlgHom s := (rfl)

/-- The inverse of the isomorphism `O(G) ≃ O(N) ⊗ O(Q)` sends `1 ⊗ x` to the pullback of `x`
along the quotient map: the `Q`-coordinate of a point of `G` is its image in `Q`. -/
@[simp]
theorem sectionProductAlgEquiv_symm_one_tmul (x : Q) :
    (h.sectionProductAlgEquiv s hs).symm (1 ⊗ₜ[R] x) = p.hom x := by
  rw [AlgEquiv.symm_apply_eq, sectionProductAlgEquiv_apply,
    i.sectionProductAlgHom_hom_apply h.ker_eq.ge s hs]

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
