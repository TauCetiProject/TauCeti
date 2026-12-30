/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section

/-!
# A split extension of commutative affine groups is a product of groups

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups over a commutative ring `R`, with
`G` commutative, and suppose that `π : G → Q` has a section `σ : Q → G` that is a homomorphism. Then

```text
N × Q → G,   (n, g) ↦ n · σ(g)
```

is an isomorphism of affine groups. On coordinate Hopf algebras, `π` and `σ` are morphisms
`p : O(Q) ⟶ O(G)` and `r : O(G) ⟶ O(Q)` with `p ≫ r = 𝟙`, commutativity of `G` is cocommutativity
of `O(G)`, and the isomorphism is `(i ⊗ r) ∘ Δ : O(G) ≃ O(N) ⊗ O(Q)`, where `i : O(G) ⟶ O(N)` is
the restriction to `N`.

For a section which is only a morphism of schemes, or for noncommutative `G`, this map is still an
isomorphism of algebras (`TauCeti.CommHopfAlgCat.IsShortExact.sectionProductAlgEquiv`), but in
general not of Hopf algebras.

## Main declarations

* `CommHopfAlgCat.Hom.projectLeft_sectionProductAlgHom` and
  `CommHopfAlgCat.Hom.projectRight_sectionProductAlgHom`: the two components of `(i ⊗ r) ∘ Δ` are
  `i` and `r`.
* `TauCeti.CommHopfAlgCat.IsShortExact.sectionProductBialgEquiv`: the isomorphism of bialgebras
  `O(G) ≃ O(N) ⊗ O(Q)`.
* `TauCeti.CommHopfAlgCat.IsShortExact.map_sectionProductBialgEquiv`: it is natural.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2 (products and semidirect products).
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R] {G N Q : CommHopfAlgCat.{v} R}

namespace CommHopfAlgCat.Hom

/-- The first component of `(i ⊗ r) ∘ Δ` is `i`: the restriction of `(n, g) ↦ ν(n) · σ(g)` to
`N` is `ν`. -/
@[simp]
theorem projectLeft_sectionProductAlgHom (i : G ⟶ N) (r : G ⟶ Q) (x : G) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R)
      (i.sectionProductAlgHom r.hom.toAlgHom x) = i.hom x := by
  rw [i.sectionProductAlgHom_def]
  exact (Bialgebra.TensorProduct.projectLeft_map_apply i.hom.toAlgHom r.hom _).trans
    (congrArg i.hom (TauCeti.Bialgebra.TensorProduct.projectLeft_comul x))

/-- The second component of `(i ⊗ r) ∘ Δ` is `r`: the restriction of `(n, g) ↦ ν(n) · σ(g)` to
`Q` is `σ`. -/
@[simp]
theorem projectRight_sectionProductAlgHom (i : G ⟶ N) (r : G ⟶ Q) (x : G) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R)
      (i.sectionProductAlgHom r.hom.toAlgHom x) = r.hom x := by
  rw [i.sectionProductAlgHom_def]
  exact (Bialgebra.TensorProduct.projectRight_map_apply i.hom r.hom.toAlgHom _).trans
    (congrArg r.hom (TauCeti.Bialgebra.TensorProduct.projectRight_comul x))

end CommHopfAlgCat.Hom

namespace TauCeti.CommHopfAlgCat.IsShortExact

variable {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i) (r : G ⟶ Q) (hr : p ≫ r = 𝟙 Q)
  [Coalgebra.IsCocomm R G]

/-- **A split extension of commutative affine groups is a product.** Let `1 → N → G → Q → 1` be a
short exact sequence of affine groups with `G` commutative, and let `r` be the coordinate map of a
section of `G → Q` that is a homomorphism. Then `N × Q → G`, `(n, g) ↦ n · σ(g)`, is an isomorphism
of affine groups; on coordinate algebras it is `(i ⊗ r) ∘ Δ : O(G) ≃ O(N) ⊗ O(Q)`. -/
noncomputable def sectionProductBialgEquiv : G ≃ₐc[R] N ⊗[R] Q :=
  BialgEquiv.ofBijective
    ((_root_.Bialgebra.TensorProduct.map i.hom r.hom).comp (Bialgebra.comulBialgHom R G)) <| by
      convert h.sectionProductAlgHom_bijective r.hom.toAlgHom
        (toAlgHom_comp_eq_id_of_comp_eq_id hr) using 1
      -- Both sides are the function `(i ⊗ r) ∘ Δ`, underlying a bialgebra and an algebra morphism.
      rw [i.sectionProductAlgHom_def]
      rfl

/-- The isomorphism of bialgebras `O(G) ≃ O(N) ⊗ O(Q)` is the coordinate map `(i ⊗ r) ∘ Δ` of
`(n, g) ↦ n · σ(g)`. -/
theorem sectionProductBialgEquiv_apply (x : G) :
    h.sectionProductBialgEquiv r hr x = i.sectionProductAlgHom r.hom.toAlgHom x := by
  rw [i.sectionProductAlgHom_def]
  -- Both sides are `(i ⊗ r) (Δ x)`.
  rfl

/-- The underlying isomorphism of algebras is the one attached to `r` as a regular section. -/
@[simp]
theorem toAlgEquiv_sectionProductBialgEquiv :
    (h.sectionProductBialgEquiv r hr : G ≃ₐ[R] N ⊗[R] Q) =
      h.sectionProductAlgEquiv r.hom.toAlgHom (toAlgHom_comp_eq_id_of_comp_eq_id hr) :=
  AlgEquiv.ext fun x ↦
    (h.sectionProductBialgEquiv_apply r hr x).trans (h.sectionProductAlgEquiv_apply _ _ x).symm

/-- The first component of `O(G) ≃ O(N) ⊗ O(Q)` is the restriction to `N`. -/
@[simp]
theorem projectLeft_sectionProductBialgEquiv (x : G) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (h.sectionProductBialgEquiv r hr x) =
      i.hom x := by
  rw [sectionProductBialgEquiv_apply, i.projectLeft_sectionProductAlgHom]

/-- The second component of `O(G) ≃ O(N) ⊗ O(Q)` is the restriction to `Q` along the section. -/
@[simp]
theorem projectRight_sectionProductBialgEquiv (x : G) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (h.sectionProductBialgEquiv r hr x) =
      r.hom x := by
  rw [sectionProductBialgEquiv_apply, i.projectRight_sectionProductAlgHom]

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)` sends a function `y` pulled back from the quotient to
`1 ⊗ y`. -/
@[simp]
theorem sectionProductBialgEquiv_hom_apply (y : Q) :
    h.sectionProductBialgEquiv r hr (p.hom y) = 1 ⊗ₜ[R] y := by
  rw [sectionProductBialgEquiv_apply,
    h.sectionProductAlgHom_hom_apply _ (toAlgHom_comp_eq_id_of_comp_eq_id hr)]

/-- The inverse of `O(G) ≃ O(N) ⊗ O(Q)` sends `1 ⊗ y` to the pullback of `y` along the quotient
map. -/
@[simp]
theorem sectionProductBialgEquiv_symm_one_tmul (y : Q) :
    (h.sectionProductBialgEquiv r hr).symm (1 ⊗ₜ[R] y) = p.hom y := by
  rw [← h.sectionProductBialgEquiv_hom_apply r hr, BialgEquiv.symm_apply_apply]

/-- The isomorphism `O(G) ≃ O(N) ⊗ O(Q)` is natural in homomorphisms compatible with the inclusions
of the kernels and with the sections. -/
theorem map_sectionProductBialgEquiv {G' N' Q' : _root_.CommHopfAlgCat.{v} R}
    [Coalgebra.IsCocomm R G'] {p' : Q' ⟶ G'} {i' : G' ⟶ N'} (h' : IsShortExact p' i')
    (r' : G' ⟶ Q') (hr' : p' ≫ r' = 𝟙 Q') (f : G ⟶ G') (a : N ⟶ N') (b : Q ⟶ Q')
    (ha : i ≫ a = f ≫ i') (hb : r ≫ b = f ≫ r') (x : G) :
    _root_.Bialgebra.TensorProduct.map a.hom b.hom (h.sectionProductBialgEquiv r hr x) =
      h'.sectionProductBialgEquiv r' hr' (f.hom x) := by
  rw [sectionProductBialgEquiv_apply, sectionProductBialgEquiv_apply]
  exact i.map_sectionProductAlgHom _ i' _ f a b.hom.toAlgHom ha
    (congrArg (fun g ↦ g.hom.toAlgHom) hb) x

end TauCeti.CommHopfAlgCat.IsShortExact
