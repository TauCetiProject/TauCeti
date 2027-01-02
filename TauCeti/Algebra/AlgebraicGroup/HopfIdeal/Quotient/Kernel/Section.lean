/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SectionProduct
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel

/-!
# An extension of affine groups with a regular section is a product of schemes

Let `G → Q` be a homomorphism of affine groups over a commutative ring `R` with scheme-theoretic
kernel `N`. On coordinate Hopf algebras it is given by `p : O(Q) ⟶ O(G)`, and the inclusion of `N`
by a surjective morphism `i : O(G) ⟶ O(N)` whose kernel is the kernel Hopf ideal
`TauCeti.CommHopfAlgCat.kernelHopfIdeal p`. This holds in particular for a short exact sequence
`1 → N → G → Q → 1` (`TauCeti.CommHopfAlgCat.IsShortExact.kerOfSurjective_eq_kernelHopfIdeal`). It
is not assumed that `G → Q` is faithfully flat. For instance, `G` may be the closed subgroup
`2x = 0` of the additive group over `ℤ`, which is not flat, and `Q` the trivial group.

A *regular section* of `G → Q` is a morphism of the underlying affine schemes `Q → G` that is a
right inverse of `G → Q`; on coordinate algebras it is an algebra map `s : O(G) →ₐ[R] O(Q)` with
`s ∘ p = id`. It need not be a group homomorphism.

Such a section identifies `G` with `N × Q` as a scheme over `Q`: the morphism of schemes

```text
N × Q → G,   (n, g) ↦ n · s(g)
```

is an isomorphism, with inverse `e ↦ (e · s(π(e))⁻¹, π(e))`, where `π : G → Q` is the given
homomorphism. On coordinate algebras it is the algebra map `(i ⊗ s) ∘ Δ : O(G) → O(N) ⊗ O(Q)`,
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

* `CommHopfAlgCat.Hom.mapDomain_mul_toConv_comp_bijective` and
  `CommHopfAlgCat.Hom.sectionProductAlgHom_bijective`: if `N` is the kernel of `G → Q`, then
  `(n, g) ↦ n · s(g)` is bijective on points, and its coordinate map is bijective.
* `CommHopfAlgCat.Hom.map_comp_antipode_comul_bijective`: the coordinate map of the second
  trivialization `(q, n) ↦ s(q)⁻¹ n` is bijective.
* `CommHopfAlgCat.Hom.sectionProductPointsEquiv`: the bijection
  `N(A) × Q(A) ≃ G(A)`, `(n, g) ↦ n · s(g)`, for every commutative algebra `A`; the coordinates of
  a point `e` of `G` are `e · s(π(e))⁻¹` and `π(e)`
  (`mapDomain_sectionProductPointsEquiv_symm_apply_fst`,
  `sectionProductPointsEquiv_symm_apply_snd`), and the bijection is natural in `A`
  (`mapValue_sectionProductPointsEquiv`).
* `CommHopfAlgCat.Hom.sectionProductAlgEquiv`: **the isomorphism of coordinate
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

end TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] {Q G N : CommHopfAlgCat.{v} R} (i : G ⟶ N) {p : Q ⟶ G}
  {hi : Function.Surjective i.hom} (hker : HopfIdeal.kerOfSurjective i.hom hi = kernelHopfIdeal p)
  (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q)

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

include hker hs in
/-- Let `N` be the kernel of a homomorphism `G → Q` of affine groups with a regular section `s`.
Then the map `N(A) × Q(A) → G(A)`, `(n, g) ↦ n · s(g)`, is bijective for every commutative algebra
`A`. -/
theorem mapDomain_mul_toConv_comp_bijective :
    Function.Bijective fun q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ↦
      BialgHom.mapDomain i.hom q.1 * toConv (q.2.ofConv.comp s) := by
  constructor
  · rintro ⟨n, g⟩ ⟨n', g'⟩ heq
    have heq' : BialgHom.mapDomain i.hom n * toConv (g.ofConv.comp s) =
        BialgHom.mapDomain i.hom n' * toConv (g'.ofConv.comp s) := heq
    -- Applying `G → Q` recovers the second coordinate.
    have hp := i.kernelHopfIdeal_le_kerOfSurjective_iff.mp hker.ge
    have hg := congrArg (BialgHom.mapDomain p.hom) heq'
    rw [i.mapDomain_mapDomain_mul_toConv_comp s hp hs,
      i.mapDomain_mapDomain_mul_toConv_comp s hp hs] at hg
    -- The first coordinates then agree, since `N(A) → G(A)` is injective.
    rw [hg, mul_left_inj] at heq'
    rw [BialgHom.mapDomain_injective_of_surjective i.hom hi heq', hg]
  · intro e
    -- The point `e · s(π(e))⁻¹` lies in the kernel of `G → Q`, so it comes from `N`.
    have he : e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ ∈
        quotientPointsSubgroup G (HopfIdeal.kerOfSurjective i.hom hi) (CommAlgCat.of R A) := by
      rw [hker, mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff,
        mapDomain_hom_toConv_comp s hs, toConv_ofConv]
    obtain ⟨n, hn⟩ :=
      (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range i.hom hi (.of R A)).le he
    exact ⟨(n, BialgHom.mapDomain p.hom e), by simp only [hn, inv_mul_cancel_right]⟩

variable (A) in
/-- **An extension with a regular section is a product on points.** Let `N` be the kernel of a
homomorphism `G → Q` with a regular section `s`. Then the points of `G` over a commutative algebra
`A` are the pairs of a point `n` of `N` and a point `g` of `Q`, through `(n, g) ↦ n · s(g)`. This is
a bijection of sets, not of groups. -/
noncomputable def sectionProductPointsEquiv :
    WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ≃ WithConv (G →ₐ[R] A) :=
  Equiv.ofBijective _ (i.mapDomain_mul_toConv_comp_bijective hker s hs)

/-- The point with coordinates `(n, g)` is the product `n · s(g)`. -/
@[simp]
theorem sectionProductPointsEquiv_apply (q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A)) :
    i.sectionProductPointsEquiv hker s hs A q =
      BialgHom.mapDomain i.hom q.1 * toConv (q.2.ofConv.comp s) := (rfl)

/-- The `Q`-coordinate of a point of `G` is its image under `G → Q`. -/
@[simp]
theorem sectionProductPointsEquiv_symm_apply_snd (e : WithConv (G →ₐ[R] A)) :
    ((i.sectionProductPointsEquiv hker s hs A).symm e).2 = BialgHom.mapDomain p.hom e := by
  have he := congrArg (BialgHom.mapDomain p.hom)
    ((i.sectionProductPointsEquiv hker s hs A).apply_symm_apply e)
  rwa [sectionProductPointsEquiv_apply, i.mapDomain_mapDomain_mul_toConv_comp s
    (i.kernelHopfIdeal_le_kerOfSurjective_iff.mp hker.ge) hs] at he

/-- The `N`-coordinate of a point `e` of `G` is `e · s(π(e))⁻¹`, where `π` is the homomorphism
`G → Q`. -/
theorem mapDomain_sectionProductPointsEquiv_symm_apply_fst (e : WithConv (G →ₐ[R] A)) :
    BialgHom.mapDomain i.hom ((i.sectionProductPointsEquiv hker s hs A).symm e).1 =
      e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ := by
  have he := (i.sectionProductPointsEquiv hker s hs A).apply_symm_apply e
  rw [sectionProductPointsEquiv_apply, sectionProductPointsEquiv_symm_apply_snd] at he
  rw [eq_mul_inv_iff_mul_eq, he]

/-- The identification of the points of `G` with pairs of points of `N` and `Q` is natural in the
value algebra. -/
theorem mapValue_sectionProductPointsEquiv {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A)) :
    AlgHom.mapValue φ (i.sectionProductPointsEquiv hker s hs A q) =
      i.sectionProductPointsEquiv hker s hs B (AlgHom.mapValue φ q.1, AlgHom.mapValue φ q.2) := by
  simp only [sectionProductPointsEquiv_apply, map_mul, BialgHom.mapDomain_mapValue_apply]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc]

/-- The identification of points `(n, g) ↦ n · s(g)` is induced by the morphism of schemes
`N × Q → G` with coordinate map `i.sectionProductAlgHom s`. -/
theorem sectionProductPointsEquiv_pointsMulEquiv (f : WithConv (N ⊗[R] Q →ₐ[R] A)) :
    i.sectionProductPointsEquiv hker s hs A (AffineGroup.Product.pointsMulEquiv f) =
      toConv (f.ofConv.comp (i.sectionProductAlgHom s)) := by
  simp only [i.toConv_comp_sectionProductAlgHom, sectionProductPointsEquiv_apply,
    AffineGroup.Product.pointsMulEquiv_apply, BialgHom.mapDomain_apply,
    Bialgebra.TensorProduct.includeLeft_toAlgHom, Bialgebra.TensorProduct.includeRight_toAlgHom]

end Points

include hker hs in
/-- Let `N` be the kernel of a homomorphism `G → Q` of affine groups with a regular section `s`.
Then the coordinate map of `N × Q → G`, `(n, g) ↦ n · s(g)`, is bijective. -/
theorem sectionProductAlgHom_bijective : Function.Bijective (i.sectionProductAlgHom s) := by
  -- The Yoneda lemma: precomposition is bijective on points with values in every algebra, and it
  -- is used for the algebras `O(G)` and `O(N) ⊗ O(Q)`.
  have hbij (A : Type v) [CommRing A] [Algebra R A] :
      Function.Bijective fun f : N ⊗[R] Q →ₐ[R] A ↦ f.comp (i.sectionProductAlgHom s) := by
    have hfun : (fun f : N ⊗[R] Q →ₐ[R] A ↦ f.comp (i.sectionProductAlgHom s)) =
        ofConv ∘ i.sectionProductPointsEquiv hker s hs A ∘ AffineGroup.Product.pointsMulEquiv ∘
          toConv :=
      funext fun f ↦ by
        simp only [Function.comp_apply, sectionProductPointsEquiv_pointsMulEquiv, ofConv_toConv]
    rw [hfun]
    exact ofConv_bijective.comp (((i.sectionProductPointsEquiv hker s hs A).bijective.comp
      AffineGroup.Product.pointsMulEquiv.bijective).comp toConv_bijective)
  obtain ⟨ψ, hψ : ψ.comp (i.sectionProductAlgHom s) = AlgHom.id R G⟩ :=
    (hbij G).2 (AlgHom.id R G)
  have hψ' : (i.sectionProductAlgHom s).comp ψ = AlgHom.id R (N ⊗[R] Q) :=
    (hbij (N ⊗[R] Q)).1 <| by
      simp only [AlgHom.comp_assoc, hψ, AlgHom.comp_id, AlgHom.id_comp]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, fun x ↦ DFunLike.congr_fun hψ x, fun y ↦ DFunLike.congr_fun hψ' y⟩

/-- **An extension of affine groups with a regular section is a product of schemes.** For the kernel
`N` of a homomorphism `G → Q` and a regular section `s` of `G → Q`, the morphism of schemes
`N × Q → G`, `(n, g) ↦ n · s(g)`, is an isomorphism: on coordinate algebras,
`(i ⊗ s) ∘ Δ : O(G) → O(N) ⊗ O(Q)` is an isomorphism of algebras. It is not compatible with the
group structures unless `s` is a homomorphism commuting with `N`. -/
noncomputable def sectionProductAlgEquiv : G ≃ₐ[R] N ⊗[R] Q :=
  AlgEquiv.ofBijective (i.sectionProductAlgHom s) (i.sectionProductAlgHom_bijective hker s hs)

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)` is the coordinate map of `(n, g) ↦ n · s(g)`. -/
theorem sectionProductAlgEquiv_apply (x : G) :
    i.sectionProductAlgEquiv hker s hs x = i.sectionProductAlgHom s x := (rfl)

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)`, as an algebra map, is the coordinate map of
`(n, g) ↦ n · s(g)`. -/
@[simp]
theorem toAlgHom_sectionProductAlgEquiv :
    (i.sectionProductAlgEquiv hker s hs).toAlgHom = i.sectionProductAlgHom s := (rfl)

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)` sends a function `x` pulled back from `Q` to `1 ⊗ x`. -/
@[simp]
theorem sectionProductAlgEquiv_hom_apply (x : Q) :
    i.sectionProductAlgEquiv hker s hs (p.hom x) = 1 ⊗ₜ[R] x := by
  rw [sectionProductAlgEquiv_apply, i.sectionProductAlgHom_apply_apply s
    (i.kernelHopfIdeal_le_kerOfSurjective_iff.mp hker.ge) hs]

/-- The inverse of the isomorphism `O(G) ≃ O(N) ⊗ O(Q)` sends `1 ⊗ x` to the pullback of `x`
along `G → Q`: the `Q`-coordinate of a point of `G` is its image in `Q`. -/
@[simp]
theorem sectionProductAlgEquiv_symm_one_tmul (x : Q) :
    (i.sectionProductAlgEquiv hker s hs).symm (1 ⊗ₜ[R] x) = p.hom x := by
  rw [AlgEquiv.symm_apply_eq, sectionProductAlgEquiv_hom_apply]

/-- The inverse isomorphism of schemes `G → N × Q` sends a point of `G` to its coordinates
`(e · s(π(e))⁻¹, π(e))` with respect to the section. -/
theorem pointsMulEquiv_toConv_comp_sectionProductAlgEquiv_symm {A : Type w} [CommRing A]
    [Algebra R A] (e : WithConv (G →ₐ[R] A)) :
    AffineGroup.Product.pointsMulEquiv
        (toConv (e.ofConv.comp (i.sectionProductAlgEquiv hker s hs).symm.toAlgHom)) =
      (i.sectionProductPointsEquiv hker s hs A).symm e := by
  rw [Equiv.eq_symm_apply, sectionProductPointsEquiv_pointsMulEquiv]
  simp only [← i.toAlgHom_sectionProductAlgEquiv hker s hs, AlgHom.comp_assoc, AlgEquiv.symm_comp,
    AlgHom.comp_id, toConv_ofConv]

include hker hs in
/-- Let `N` be the kernel of a homomorphism `G → Q` of affine groups with a regular section `s`.
Then the morphism `Q × N → G`, `(q, n) ↦ s(q)⁻¹ n`, is an isomorphism: its coordinate map is
bijective. -/
theorem map_comp_antipode_comul_bijective :
    Function.Bijective
      (TensorProduct.map (s.toLinearMap ∘ₗ HopfAlgebra.antipode R)
        (i.hom.toCoalgHom : G →ₗ[R] N) ∘ₗ Coalgebra.comul) := by
  let e : G ≃ₗ[R] Q ⊗[R] N :=
    (HopfAlgebra.antipodeAlgEquiv (R := R) (A := G)).toLinearEquiv ≪≫ₗ
      (i.sectionProductAlgEquiv hker s hs).toLinearEquiv ≪≫ₗ
      TensorProduct.comm R N Q ≪≫ₗ
      (HopfAlgebra.antipodeAlgEquiv (R := R) (A := N)).toLinearEquiv.lTensor Q
  convert e.bijective using 1
  funext x
  simp only [e, LinearEquiv.trans_apply, AlgEquiv.coe_toLinearEquiv,
    HopfAlgebra.antipodeAlgEquiv_apply]
  rw [sectionProductAlgEquiv_apply, i.sectionProductAlgHom_def, AlgHom.comp_apply,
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

end CommHopfAlgCat.Hom
