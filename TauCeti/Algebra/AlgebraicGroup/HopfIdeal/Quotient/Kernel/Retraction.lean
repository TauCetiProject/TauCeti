/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section

/-!
# A split extension of commutative affine groups is a product of groups

Let `π : G → Q` be a homomorphism of affine groups over a commutative ring `R` with kernel `N`,
where `G` is commutative, and suppose that `π` has a section `σ : Q → G` that is a homomorphism.
Then

```text
N × Q → G,   (n, g) ↦ n · σ(g)
```

is an isomorphism of affine groups. On coordinate Hopf algebras, `π` and `σ` are morphisms
`p : O(Q) ⟶ O(G)` and `r : O(G) ⟶ O(Q)` with `p ≫ r = 𝟙`, commutativity of `G` is cocommutativity
of `O(G)`, and the isomorphism is `(i ⊗ r) ∘ Δ : O(G) ≃ O(N) ⊗ O(Q)`, where `i : O(G) ⟶ O(N)` is
the restriction to `N`.

The homomorphism `π` is not required to be faithfully flat, so the sequence `1 → N → G → Q → 1` need
not be short exact in the sense of `TauCeti.CommHopfAlgCat.IsShortExact`. For a short exact sequence
and a section which is only a morphism of schemes, or for noncommutative `G`, the map above is still
an isomorphism of algebras (`TauCeti.CommHopfAlgCat.IsShortExact.sectionProductAlgEquiv`), but in
general not of Hopf algebras.

## Main declarations

* `CommHopfAlgCat.Hom.sectionProductBialgEquiv`: the isomorphism of bialgebras
  `O(G) ≃ O(N) ⊗ O(Q)`.
* `CommHopfAlgCat.Hom.map_sectionProductBialgEquiv`: it is natural.
* `TauCeti.CommHopfAlgCat.IsShortExact.toAlgEquiv_sectionProductBialgEquiv`: for a short exact
  sequence, its underlying isomorphism of algebras is `IsShortExact.sectionProductAlgEquiv`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2 (products and semidirect products).
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R] {G N Q : CommHopfAlgCat.{v} R} [Coalgebra.IsCocomm R G]

namespace CommHopfAlgCat.Hom

variable (i : G ⟶ N) {p : Q ⟶ G} (hi : Function.Surjective i.hom)
  (hker : RingHom.ker i.hom.toAlgHom.toRingHom = (kernelHopfIdeal p).toIdeal)
  (r : G ⟶ Q) (hr : p ≫ r = 𝟙 Q)

/-- **A split extension of commutative affine groups is a product.** Let `N` be the kernel of a
homomorphism `G → Q` of affine groups with `G` commutative, and let `r` be the coordinate map of a
section of `G → Q` that is a homomorphism. Then `N × Q → G`, `(n, g) ↦ n · σ(g)`, is an isomorphism
of affine groups; on coordinate algebras it is `(i ⊗ r) ∘ Δ : O(G) ≃ O(N) ⊗ O(Q)`. -/
noncomputable def sectionProductBialgEquiv : G ≃ₐc[R] N ⊗[R] Q :=
  BialgEquiv.ofBijective
    ((Bialgebra.TensorProduct.map i.hom r.hom).comp (Bialgebra.comulBialgHom R G)) <| by
      rw [← BialgHom.coe_toAlgHom, toAlgHom_map_comp_comulBialgHom]
      exact i.sectionProductAlgHom_bijective hi hker r.hom.toAlgHom
        (toAlgHom_comp_eq_id_of_comp_eq_id hr)

/-- The isomorphism of bialgebras `O(G) ≃ O(N) ⊗ O(Q)` is the coordinate map `(i ⊗ r) ∘ Δ` of
`(n, g) ↦ n · σ(g)`. -/
theorem sectionProductBialgEquiv_apply (x : G) :
    i.sectionProductBialgEquiv hi hker r hr x = i.sectionProductAlgHom r.hom.toAlgHom x := by
  rw [sectionProductBialgEquiv, BialgEquiv.ofBijective_apply, ← toAlgHom_map_comp_comulBialgHom,
    BialgHom.coe_toAlgHom]

/-- The first component of `O(G) ≃ O(N) ⊗ O(Q)` is the restriction to `N`. -/
@[simp]
theorem projectLeft_sectionProductBialgEquiv (x : G) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R)
      (i.sectionProductBialgEquiv hi hker r hr x) = i.hom x := by
  rw [sectionProductBialgEquiv_apply, projectLeft_sectionProductAlgHom]

/-- The second component of `O(G) ≃ O(N) ⊗ O(Q)` is the restriction to `Q` along the section. -/
@[simp]
theorem projectRight_sectionProductBialgEquiv (x : G) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R)
      (i.sectionProductBialgEquiv hi hker r hr x) = r.hom x := by
  rw [sectionProductBialgEquiv_apply, projectRight_sectionProductAlgHom, BialgHom.coe_toAlgHom]

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)` sends a function `y` pulled back from `Q` to `1 ⊗ y`. -/
@[simp]
theorem sectionProductBialgEquiv_hom_apply (y : Q) :
    i.sectionProductBialgEquiv hi hker r hr (p.hom y) = 1 ⊗ₜ[R] y := by
  rw [sectionProductBialgEquiv_apply,
    i.sectionProductAlgHom_hom_apply hker.ge _ (toAlgHom_comp_eq_id_of_comp_eq_id hr)]

/-- The inverse of `O(G) ≃ O(N) ⊗ O(Q)` sends `1 ⊗ y` to the pullback of `y` along `G → Q`. -/
@[simp]
theorem sectionProductBialgEquiv_symm_one_tmul (y : Q) :
    (i.sectionProductBialgEquiv hi hker r hr).symm (1 ⊗ₜ[R] y) = p.hom y := by
  rw [← i.sectionProductBialgEquiv_hom_apply hi hker r hr, BialgEquiv.symm_apply_apply]

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)` is natural in homomorphisms compatible with the inclusions
of the kernels and with the sections. -/
theorem map_sectionProductBialgEquiv {G' N' Q' : CommHopfAlgCat.{v} R} [Coalgebra.IsCocomm R G']
    (i' : G' ⟶ N') {p' : Q' ⟶ G'} (hi' : Function.Surjective i'.hom)
    (hker' : RingHom.ker i'.hom.toAlgHom.toRingHom = (kernelHopfIdeal p').toIdeal)
    (r' : G' ⟶ Q') (hr' : p' ≫ r' = 𝟙 Q') (f : G ⟶ G') (a : N ⟶ N') (b : Q ⟶ Q')
    (ha : i ≫ a = f ≫ i') (hb : r ≫ b = f ≫ r') (x : G) :
    Bialgebra.TensorProduct.map a.hom b.hom (i.sectionProductBialgEquiv hi hker r hr x) =
      i'.sectionProductBialgEquiv hi' hker' r' hr' (f.hom x) := by
  rw [sectionProductBialgEquiv_apply, sectionProductBialgEquiv_apply, ← BialgHom.coe_toAlgHom,
    Bialgebra.TensorProduct.map_toAlgHom]
  have hb' : b.hom.toAlgHom.comp r.hom.toAlgHom = r'.hom.toAlgHom.comp f.hom.toAlgHom := by
    simpa only [hom_comp, BialgHom.comp_toAlgHom] using congrArg (fun g ↦ g.hom.toAlgHom) hb
  exact i.map_sectionProductAlgHom _ i' _ f a b.hom.toAlgHom ha hb' x

end CommHopfAlgCat.Hom

/-- For a short exact sequence, the isomorphism of algebras underlying the isomorphism of bialgebras
`O(G) ≃ O(N) ⊗ O(Q)` is the one attached to `r` as a regular section. -/
@[simp]
theorem TauCeti.CommHopfAlgCat.IsShortExact.toAlgEquiv_sectionProductBialgEquiv {p : Q ⟶ G}
    {i : G ⟶ N} (h : IsShortExact p i) (r : G ⟶ Q) (hr : p ≫ r = 𝟙 Q) :
    (i.sectionProductBialgEquiv h.surjective h.ker_eq r hr : G ≃ₐ[R] N ⊗[R] Q) =
      h.sectionProductAlgEquiv r.hom.toAlgHom (toAlgHom_comp_eq_id_of_comp_eq_id hr) :=
  AlgEquiv.ext fun x ↦ (i.sectionProductBialgEquiv_apply h.surjective h.ker_eq r hr x).trans
    (h.sectionProductAlgEquiv_apply _ _ x).symm
