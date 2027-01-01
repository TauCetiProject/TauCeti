/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.CategoryTheory.Preadditive.Comma
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.OneObject

/-!
# Mapping cones of split monomorphisms, and maps of mapping cones

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short complex of homological complexes which is split in the
category of complexes: the retraction `r : X₂ ⟶ X₁` of `f` and the section `s : X₃ ⟶ X₂` of `g`
are chain maps. Then the mapping cone `homotopyCofiber f` of `f` is homotopy equivalent to the
cokernel `X₃`. The map from the cone is `homotopyCofiber.desc f g`, which exists because
`f ≫ g = 0`, and its homotopy inverse is `s` followed by the inclusion `homotopyCofiber.inr f` of
`X₂` into the cone. One composite is `s ≫ g = 𝟙`, and the other is homotopic to the identity
through the homotopy which sends the `X₂`-summand of the cone to its `X₁`-summand by `-r`.

We assume, as Mathlib's `homotopyCofiber.inrCompHomotopy` does, that every index of the complex
shape is the target of some relation. This holds for `ComplexShape.up ℤ`, `ComplexShape.down ℤ`
and the one-object shape `ComplexShape.refl Unit`.

The motivating example is multiplication by `X - a` on the polynomial extension `A[X] ⊗[A] K` of
a complex `K` of `A`-modules, split by division by `X - a` and by the constant polynomials (see
`TauCeti.Algebra.Homology.PolynomialExtension`). This is how the stabilization invariance of grid
homology compares a grid complex with the mapping cone of `V₁ - V₂`.

Conversely, a one-object complex (over the shape `ComplexShape.refl Unit`) whose object splits as
a direct sum `K ⊕ L`, with `L` a subcomplex, is the mapping cone of the component `K ⟶ L` of its
differential. This is how the unblocked complex of a stabilized grid diagram is presented as a
mapping cone.

The mapping cone of an identity is contractible (`homotopyCofiber.homotopyToZeroOfId`), the
analogue for `homotopyCofiber` of Mathlib's `CochainComplex.mappingCone.homotopyToZeroOfId`. The
mapping cone of a morphism `φ : F ⟶ G` whose source `F` is contractible is homotopy equivalent to
`G` (`homotopyCofiber.homotopyEquivOfContraction`).

Finally, a morphism of arrows `α` from `φ : F ⟶ G` to `φ' : F' ⟶ G'` induces a map of mapping
cones `homotopyCofiber.mapArrowHom φ φ' _ α`. If both components of `α` are
quasi-isomorphisms, so is the induced map of cones; comparing with the acyclic cone of `𝟙 F`,
the mapping cone of a quasi-isomorphism is acyclic. For grid stabilization, this transfers a
quasi-isomorphism on the off-center states to the comparison map for the whole stabilized
complex. Both cones sit in the degreewise split short exact sequences
`G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` (`homotopyCofiber.coneShortComplex`), whose
last term is `F` shifted by one degree with negated differential; the same sequence computes the
torsion of a mapping cone of based complexes.

In an abelian category, the splitting hypothesis of the first paragraph can be dropped up to
quasi-isomorphism: for every short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes, the map
`homotopyCofiber.desc f g` from the mapping cone of `f` to `X₃` is a quasi-isomorphism. Its kernel
is the contractible mapping cone of `𝟙 X₁`.

## Main definitions

* `CategoryTheory.ShortComplex.Splitting.homotopyCofiberHomotopyEquiv`: the homotopy equivalence
  between the mapping cone of `S.f` and `S.X₃` for a split short complex of complexes `S`.
* `HomologicalComplex.homotopyCofiber.isoOfSplitting`: a one-object complex with a block
  lower-triangular differential is isomorphic to the mapping cone of its off-diagonal block.
* `HomologicalComplex.homotopyCofiber.homotopyToZeroOfId`: a contraction of the mapping cone of
  an identity.
* `HomologicalComplex.homotopyCofiber.acyclic_id`: the mapping cone of an identity is acyclic.
* `HomologicalComplex.homotopyCofiber.descOfContraction`,
  `HomologicalComplex.homotopyCofiber.homotopyEquivOfContraction`: the retraction onto `G` of the
  mapping cone of `φ : F ⟶ G` given by a contraction of `F`, and the homotopy equivalence it
  belongs to.
* `HomologicalComplex.homotopyCofiber.coneShortComplex`: the degreewise split short complex
  `G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` of a mapping cone, with its degreewise
  splitting `HomologicalComplex.homotopyCofiber.coneShortComplexSplitting` and its functoriality
  `HomologicalComplex.homotopyCofiber.coneShortComplexMap` in morphisms of arrows.
* `HomologicalComplex.homotopyCofiber.arrowFunctor`: the mapping cone, as an additive functor on
  morphisms of complexes.

## Main results

* `HomologicalComplex.homotopyCofiber.fstX_inlX_add_sndX_inrX`: the projections and inclusions of
  the summands of a term of a mapping cone decompose its identity.
* `HomologicalComplex.homotopyCofiber.desc_ofEq_f`: the map out of a mapping cone induced by a
  morphism with zero composite is that morphism on the second summand and zero on the first.
* `HomologicalComplex.homotopyCofiber.XIsoBiprod_hom_snd`: under `XIsoBiprod`, the projection
  `sndX` is the second biproduct projection.
* `HomologicalComplex.homotopyCofiber.fstX_inlX_zero`: the term of the mapping cone of `F ⟶ 0` is
  identified with a term of `F` by `fstX` and `inlX`.
* `HomologicalComplex.homotopyCofiber.hom_ext_zero`: a morphism to the mapping cone of `F ⟶ 0` is
  determined by its components in `F`.
* `HomologicalComplex.homotopyCofiber.coneShortComplex_shortExact`: the short complex
  `G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` is short exact.
* `CategoryTheory.ShortComplex.Splitting.quasiIso_homotopyCofiberDesc`: the map from the mapping
  cone of `S.f` to `S.X₃` induced by `S.g` is a quasi-isomorphism.
* `CategoryTheory.ShortComplex.ShortExact.shortExact_mapArrowHom_desc`: for a short exact sequence
  `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes, the mapping cones of `𝟙 X₁` and `X₁ ⟶ X₂` and `X₃` form a
  short exact sequence.
* `CategoryTheory.ShortComplex.ShortExact.quasiIso_homotopyCofiberDesc`: the same holds for every
  short exact sequence of complexes in an abelian category, split or not.
* `HomologicalComplex.homotopyCofiber.inr_mapArrowHom`,
  `HomologicalComplex.homotopyCofiber.inrX_mapArrowHom_f`,
  `HomologicalComplex.homotopyCofiber.inlX_mapArrowHom_f`,
  `HomologicalComplex.homotopyCofiber.mapArrowHom_f_sndX`,
  `HomologicalComplex.homotopyCofiber.mapArrowHom_f_fstX`: the components of a map of cones.
* `HomologicalComplex.homotopyCofiber.mono_mapArrowHom_f`: a map of cones induced by degreewise
  monomorphisms is a degreewise monomorphism.
* `HomologicalComplex.homotopyCofiber.quasiIso_mapArrowHom`: a map of mapping cones induced by
  quasi-isomorphisms is a quasi-isomorphism.
* `HomologicalComplex.homotopyCofiber.quasiIso_mapArrowHom_id`: any morphism induces a
  quasi-isomorphism between the mapping cones of identities.
* `HomologicalComplex.homotopyCofiber.acyclic_of_quasiIso`: the mapping cone of a
  quasi-isomorphism is acyclic.

## References

* C. A. Weibel, *An introduction to homological algebra*, Section 1.5.
* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, Section 5.2.
-/

public section

open CategoryTheory Category HomologicalComplex

namespace CategoryTheory.ShortComplex.Splitting

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {S : ShortComplex (HomologicalComplex C c)} (σ : S.Splitting) [HasHomotopyCofiber S.f]
  (hc : ∀ j, ∃ i, c.Rel i j)

/-- For a short complex of complexes `S` split by chain maps, the mapping cone of `S.f` is
homotopy equivalent to `S.X₃`. The map from the cone is induced by `S.g`, and its homotopy inverse
is the section `σ.s` followed by the inclusion of `S.X₂` into the cone. -/
noncomputable def homotopyCofiberHomotopyEquiv :
    _root_.HomotopyEquiv (homotopyCofiber S.f) S.X₃ where
  hom := homotopyCofiber.desc S.f S.g (_root_.Homotopy.ofEq S.zero)
  inv := σ.s ≫ homotopyCofiber.inr S.f
  homotopyInvHomId := _root_.Homotopy.ofEq (by simp)
  -- On the `X₂`-summand of the cone, the homotopy is `-r` into the `X₁`-summand.
  homotopyHomInvId.hom i j := if hij : c.Rel j i then
      -(homotopyCofiber.sndX S.f i ≫ σ.r.f i ≫ homotopyCofiber.inlX S.f i j hij) else 0
  homotopyHomInvId.zero _ _ hij := dite_eq_right hij
  homotopyHomInvId.comm j := by
    obtain ⟨i, hij⟩ := hc j
    have hfr (k : ι) : S.f.f k ≫ σ.r.f k = 𝟙 _ := by
      rw [← comp_f, σ.f_r, id_f]
    have hrf : σ.r.f j ≫ S.f.f j = 𝟙 _ - S.g.f j ≫ σ.s.f j := by
      simpa using congrArg (fun φ ↦ φ.f j) σ.r_f
    rw [prevD_eq _ hij, dite_eq_left hij]
    by_cases hj : c.Rel j (c.next j)
    · rw [dNext_eq _ hj, dite_eq_left hj]
      apply homotopyCofiber.ext_from_X S.f (c.next j) j hj
      · simp [homotopyCofiber.desc_f _ _ _ _ _ hj, homotopyCofiber.d_sndX_assoc _ _ _ hj,
          reassoc_of% hfr]
      · simp [homotopyCofiber.desc_f _ _ _ _ _ hj, homotopyCofiber.inlX_d S.f i j _ hij hj,
          homotopyCofiber.d_sndX_assoc _ _ _ hj, reassoc_of% hrf]
    · rw [dNext_eq_zero _ _ hj, zero_add]
      apply homotopyCofiber.ext_from_X' S.f j hj
      simp [homotopyCofiber.desc_f' _ _ _ _ hj, homotopyCofiber.inlX_d' S.f i j hij hj,
        reassoc_of% hrf]

/-- The map from the mapping cone in `homotopyCofiberHomotopyEquiv` is induced by `S.g`. -/
@[simp]
theorem homotopyCofiberHomotopyEquiv_hom :
    (σ.homotopyCofiberHomotopyEquiv hc).hom =
      homotopyCofiber.desc S.f S.g (_root_.Homotopy.ofEq S.zero) :=
  (rfl)

/-- The homotopy inverse in `homotopyCofiberHomotopyEquiv` is the section `σ.s` followed by the
inclusion of `S.X₂` into the mapping cone. -/
@[simp]
theorem homotopyCofiberHomotopyEquiv_inv :
    (σ.homotopyCofiberHomotopyEquiv hc).inv = σ.s ≫ homotopyCofiber.inr S.f :=
  (rfl)

include σ hc in
/-- For a short complex of complexes `S` split by chain maps, the map from the mapping cone of
`S.f` to `S.X₃` induced by `S.g` is a quasi-isomorphism. -/
theorem quasiIso_homotopyCofiberDesc [∀ i, (homotopyCofiber S.f).HasHomology i]
    [∀ i, S.X₃.HasHomology i] :
    _root_.QuasiIso (homotopyCofiber.desc S.f S.g (_root_.Homotopy.ofEq S.zero)) :=
  σ.homotopyCofiberHomotopyEquiv_hom hc ▸ (σ.homotopyCofiberHomotopyEquiv hc).quasiIso_hom

end CategoryTheory.ShortComplex.Splitting

/-! ### Mapping cones of one-object complexes -/

namespace HomologicalComplex.homotopyCofiber

open Limits

variable {C : Type*} [Category* C] [Preadditive C]
  {K L M : HomologicalComplex C (ComplexShape.refl Unit)} (φ : K ⟶ L) [HasHomotopyCofiber φ]
  {inr : L.X () ⟶ M.X ()} {fst : M.X () ⟶ K.X ()} {w : inr ≫ fst = 0}
  (σ : (ShortComplex.mk inr fst w).Splitting)
  (hs : σ.s ≫ M.d () () = φ.f () ≫ inr - K.d () () ≫ σ.s)
  (hr : inr ≫ M.d () () = L.d () () ≫ inr)

/-- **A triangular one-object complex is a mapping cone.** Let `M` be a one-object complex whose
object is split as `M.X () = K.X () ⊕ L.X ()` by `σ`, with `inr` and `σ.s` the inclusions of the
summands, in such a way that `L.X ()` is a subcomplex (`hr`) and the differential of `M` restricted
to `K.X ()` is `φ - d_K` in block form (`hs`). Then `M` is the mapping cone of `φ`.

The sign in `hs` is that of Mathlib's `homotopyCofiber`, whose differential is `-d_K` on the
`K`-summand; over a ring of characteristic two it disappears. -/
noncomputable def isoOfSplitting : homotopyCofiber φ ≅ M :=
  Hom.isoOfComponents
    (fun _ =>
      { hom := fstX φ () () (ComplexShape.refl_rel_self ()) ≫ σ.s + sndX φ () ≫ inr
        inv := fst ≫ inlX φ () () (ComplexShape.refl_rel_self ()) + σ.r ≫ inrX φ ()
        hom_inv_id := by
          have hsg : σ.s ≫ fst = 𝟙 _ := σ.s_g
          have hsr : σ.s ≫ σ.r = 0 := σ.s_r
          have hfr : inr ≫ σ.r = 𝟙 _ := σ.f_r
          apply ext_from_X φ () () (ComplexShape.refl_rel_self ()) <;>
            simp [reassoc_of% hsg, reassoc_of% hsr, reassoc_of% hfr, reassoc_of% w]
        inv_hom_id := by
          simpa [add_comm] using σ.id })
    (by
      rintro ⟨⟩ ⟨⟩ -
      -- The components are those of the map `homotopyCofiber.desc φ inr σ.s`, a chain map.
      let α : L ⟶ M := { f _ := inr, comm' := fun _ _ _ => hr }
      let h : Homotopy (φ ≫ α) 0 :=
        { hom _ _ := σ.s
          zero _ _ hij := absurd (ComplexShape.refl_rel_self ()) hij
          comm _ := by
            rw [dNext_eq _ (ComplexShape.refl_rel_self ()),
              prevD_eq _ (ComplexShape.refl_rel_self ()), hs]
            simp [α] }
      dsimp only
      rw [← desc_f φ α h () () (ComplexShape.refl_rel_self ())]
      exact (desc φ α h).comm () ())

/-- On the cone, `isoOfSplitting` is `σ.s` on the `K`-summand and `inr` on the `L`-summand. -/
@[simp]
theorem isoOfSplitting_hom_f :
    (isoOfSplitting φ σ hs hr).hom.f () =
      fstX φ () () (ComplexShape.refl_rel_self ()) ≫ σ.s + sndX φ () ≫ inr :=
  (rfl)

/-- The inverse of `isoOfSplitting` sends `M` into the cone through `fst` and the retraction
`σ.r`. -/
@[simp]
theorem isoOfSplitting_inv_f :
    (isoOfSplitting φ σ hs hr).inv.f () =
      fst ≫ inlX φ () () (ComplexShape.refl_rel_self ()) + σ.r ≫ inrX φ () :=
  (rfl)

end HomologicalComplex.homotopyCofiber

/-! ### The decomposition of the terms of a mapping cone -/

namespace HomologicalComplex.homotopyCofiber

open Limits ZeroObject

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (φ : F ⟶ G) [HasHomotopyCofiber φ]

/-- In a degree `i` with `c.Rel i j`, the term of the mapping cone of `φ : F ⟶ G` is the biproduct
of `F.X j` and `G.X i`: the projections `fstX`, `sndX` and the inclusions `inlX`, `inrX` decompose
its identity. -/
lemma fstX_inlX_add_sndX_inrX (i j : ι) (hij : c.Rel i j) :
    fstX φ i j hij ≫ inlX φ j i hij + sndX φ i ≫ inrX φ i = 𝟙 _ :=
  ext_from_X φ j i hij (by simp) (by simp)

/-- The inclusion `inr φ` of `G` into the mapping cone of `φ : F ⟶ G` is a monomorphism, since
it is split in each degree by the projection `sndX`. -/
instance mono_inr : Mono (inr φ) :=
  mono_of_mono_f _ fun i ↦ mono_of_mono_fac (inrX_sndX φ i)

/-- The map out of the mapping cone of `φ` induced by `ψ` with `φ ≫ ψ = 0`, using the homotopy
given by this equality, vanishes on the summand `F` and is `ψ` on the summand `G`. -/
@[simp, reassoc]
lemma desc_ofEq_f {K : HomologicalComplex C c} (ψ : G ⟶ K) (h : φ ≫ ψ = 0) (i : ι) :
    (desc φ ψ (Homotopy.ofEq h)).f i = sndX φ i ≫ ψ.f i := by
  by_cases hi : c.Rel i (c.next i)
  · simp [desc_f _ _ _ _ _ hi]
  · exact desc_f' _ _ _ _ hi

/-- In a degree `i` with `c.Rel i j`, the second projection `sndX` is the second biproduct
projection under the identification `XIsoBiprod` of the term of the mapping cone with
`F.X j ⊞ G.X i`. -/
@[reassoc (attr := simp)]
lemma XIsoBiprod_hom_snd (i j : ι) (hij : c.Rel i j) :
    haveI := HasHomotopyCofiber.hasBinaryBiproduct φ _ _ hij
    (XIsoBiprod φ i j hij).hom ≫ biprod.snd = sndX φ i := by
  have := HasHomotopyCofiber.hasBinaryBiproduct φ _ _ hij
  rw [← Category.id_comp (XIsoBiprod φ i j hij).hom, ← fstX_inlX_add_sndX_inrX φ i j hij]
  simp

/-- In the mapping cone of `F ⟶ 0`, the composite of the projection `fstX` and the inclusion
`inlX` is the identity, as the other summand vanishes. -/
lemma fstX_inlX_zero [HasZeroObject C] [HasHomotopyCofiber (0 : F ⟶ 0)] (i j : ι)
    (hij : c.Rel i j) : fstX (0 : F ⟶ 0) i j hij ≫ inlX (0 : F ⟶ 0) j i hij = 𝟙 _ := by
  have h₀ : IsZero ((0 : HomologicalComplex C c).X i) :=
    (eval C c i).map_isZero (Limits.isZero_zero _)
  rw [← fstX_inlX_add_sndX_inrX (0 : F ⟶ 0) i j hij, h₀.eq_of_tgt (sndX _ i) 0, zero_comp,
    add_zero]

/-- Morphisms to the mapping cone of `F ⟶ 0` agree if their components `fstX` in `F` do. -/
lemma hom_ext_zero [HasZeroObject C] [HasHomotopyCofiber (0 : F ⟶ 0)] {K : HomologicalComplex C c}
    {a b : K ⟶ homotopyCofiber (0 : F ⟶ 0)}
    (h : ∀ i j (hij : c.Rel i j), a.f i ≫ fstX (0 : F ⟶ 0) i j hij =
      b.f i ≫ fstX (0 : F ⟶ 0) i j hij) : a = b := by
  ext i : 1
  have h₀ : IsZero ((0 : HomologicalComplex C c).X i) :=
    (eval C c i).map_isZero (Limits.isZero_zero _)
  by_cases hi : c.Rel i (c.next i)
  · exact ext_to_X (0 : F ⟶ 0) i _ hi (h _ _ hi) (h₀.eq_of_tgt _ _)
  · exact ext_to_X' (0 : F ⟶ 0) i hi (h₀.eq_of_tgt _ _)

end HomologicalComplex.homotopyCofiber

/-! ### The mapping cone of an identity is contractible -/

namespace HomologicalComplex.homotopyCofiber

open Limits

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι} [DecidableRel c.Rel]
  (K : HomologicalComplex C c) [HasHomotopyCofiber (𝟙 K)]

/-- **The mapping cone of an identity is contractible.** In the cone of `𝟙 K`, whose term in
degree `i` is `K.X j ⊞ K.X i` for `c.Rel i j`, the contracting homotopy sends the second summand
identically onto the first summand of the term in the previous degree. This needs every index
of the complex shape to be the target of some relation. -/
noncomputable def homotopyToZeroOfId (hc : ∀ j, ∃ i, c.Rel i j) :
    Homotopy (𝟙 (homotopyCofiber (𝟙 K))) 0 where
  hom i j := if hij : c.Rel j i then sndX (𝟙 K) i ≫ inlX (𝟙 K) i j hij else 0
  zero _ _ hij := dite_eq_right hij
  comm j := by
    obtain ⟨i, hij⟩ := hc j
    rw [prevD_eq _ hij, dite_eq_left hij]
    by_cases hj : c.Rel j (c.next j)
    · rw [dNext_eq _ hj, dite_eq_left hj]
      apply ext_from_X (𝟙 K) (c.next j) j hj
      · simp [d_sndX_assoc _ _ _ hj]
      · simp [inlX_d (𝟙 K) i j _ hij hj, d_sndX_assoc _ _ _ hj]
    · rw [dNext_eq_zero _ _ hj, zero_add]
      apply ext_from_X' (𝟙 K) j hj
      simp [inlX_d' (𝟙 K) i j hij hj]

/-- The mapping cone of an identity is acyclic. -/
lemma acyclic_id [∀ i, (homotopyCofiber (𝟙 K)).HasHomology i]
    (hc : ∀ j, ∃ i, c.Rel i j) : (homotopyCofiber (𝟙 K)).Acyclic :=
  (homotopyToZeroOfId K hc).acyclic

end HomologicalComplex.homotopyCofiber

/-! ### The mapping cone of a morphism from a contractible complex -/

namespace HomologicalComplex.homotopyCofiber

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (φ : F ⟶ G) [HasHomotopyCofiber φ] (s : Homotopy (𝟙 F) 0)

/-- For a morphism `φ : F ⟶ G` whose source has a contraction `s`, the retraction
`(x, y) ↦ y + φ (s x)` of the mapping cone of `φ` onto `G`. -/
noncomputable def descOfContraction : homotopyCofiber φ ⟶ G :=
  desc φ (𝟙 G) (((Homotopy.ofEq (by simp)).trans (s.compRight φ)).trans
    (Homotopy.ofEq Limits.zero_comp))

/-- On the summand `F` of the mapping cone, `descOfContraction` is the contraction of `F` followed
by `φ`. -/
@[reassoc (attr := simp)]
lemma inlX_descOfContraction_f (i j : ι) (hij : c.Rel j i) :
    inlX φ i j hij ≫ (descOfContraction φ s).f j = s.hom i j ≫ φ.f j := by
  simp [descOfContraction]

/-- On the summand `G` of the mapping cone, `descOfContraction` is the identity. -/
@[reassoc (attr := simp)]
lemma inrX_descOfContraction_f (i : ι) :
    inrX φ i ≫ (descOfContraction φ s).f i = 𝟙 _ := by
  simp [descOfContraction]

/-- `descOfContraction` is a retraction of the inclusion of `G` into the mapping cone. -/
@[reassoc (attr := simp)]
lemma inr_descOfContraction : inr φ ≫ descOfContraction φ s = 𝟙 G := by
  simp [descOfContraction]

/-- **The mapping cone of a morphism from a contractible complex.** If `F` has a contraction `s`,
the mapping cone of `φ : F ⟶ G` is homotopy equivalent to `G`, through `descOfContraction` and the
inclusion `inr` of `G`. As in Mathlib's `homotopyCofiber.inrCompHomotopy`, every index of the
complex shape has to be the target of some relation. -/
noncomputable def homotopyEquivOfContraction (hc : ∀ j, ∃ i, c.Rel i j) :
    HomotopyEquiv (homotopyCofiber φ) G where
  hom := descOfContraction φ s
  inv := inr φ
  homotopyInvHomId := Homotopy.ofEq (inr_descOfContraction φ s)
  -- The homotopy is the contraction `s` on the summand `F` of the cone, and zero on `G`.
  homotopyHomInvId.hom i j := if hij : c.Rel j i then
    if hi : c.Rel i (c.next i) then fstX φ i _ hi ≫ s.hom _ i ≫ inlX φ i j hij else 0 else 0
  homotopyHomInvId.zero _ _ hij := dite_eq_right hij
  homotopyHomInvId.comm j := by
    obtain ⟨i, hij⟩ := hc j
    obtain rfl := c.next_eq' hij
    rw [prevD_eq _ hij, dite_eq_left hij]
    by_cases hj : c.Rel (c.next i) (c.next (c.next i))
    · have hs := s.comm (c.next (c.next i))
      rw [prevD_eq _ hj, id_f, zero_f, add_zero] at hs
      rw [dNext_eq _ hj, dite_eq_left hj, dite_eq_left hj]
      apply ext_from_X φ _ _ hj
      · have hs' := congr($hs ≫ inlX φ _ _ hj)
        by_cases hk : c.Rel (c.next (c.next i)) (c.next (c.next (c.next i)))
        · rw [dNext_eq _ hk] at hs'
          simp only [id_comp, Preadditive.add_comp, assoc] at hs'
          simp [hk, inlX_d_assoc φ _ _ _ hj hk, inlX_d φ _ _ _ hij hj]
          grind
        · rw [dNext_eq_zero _ _ hk, zero_add, id_comp, assoc] at hs'
          simp [hk, inlX_d φ _ _ _ hij hj]
          grind
      · split_ifs <;> simp
    · rw [dNext_eq_zero _ _ hj, zero_add, dite_eq_right hj]
      apply ext_from_X' φ _ hj
      simp

@[simp]
lemma homotopyEquivOfContraction_hom (hc : ∀ j, ∃ i, c.Rel i j) :
    (homotopyEquivOfContraction φ s hc).hom = descOfContraction φ s :=
  (rfl)

@[simp]
lemma homotopyEquivOfContraction_inv (hc : ∀ j, ∃ i, c.Rel i j) :
    (homotopyEquivOfContraction φ s hc).inv = inr φ :=
  (rfl)

end HomologicalComplex.homotopyCofiber

/-! ### Maps of mapping cones -/

namespace HomologicalComplex.homotopyCofiber

open Limits ZeroObject

section MapArrowHom

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c} (φ : F ⟶ G) (φ' : F' ⟶ G') [HasHomotopyCofiber φ]
  [HasHomotopyCofiber φ'] (hc : ∀ j, ∃ i, c.Rel i j) (α : Arrow.mk φ ⟶ Arrow.mk φ')

/-- The map of cones induced by a morphism of arrows `α` restricts to `α.right` on the inclusion
of the target. -/
@[reassoc (attr := simp)]
lemma inr_mapArrowHom : inr φ ≫ mapArrowHom φ φ' hc α = α.right ≫ inr φ' := by
  simp [mapArrowHom]

/-- On the summand `G` of the mapping cone, the map of cones induced by a morphism of arrows `α`
is `α.right`. -/
@[reassoc (attr := simp)]
lemma inrX_mapArrowHom_f (i : ι) :
    inrX φ i ≫ (mapArrowHom φ φ' hc α).f i = α.right.f i ≫ inrX φ' i := by
  simp [mapArrowHom]

/-- On the summand `F` of the mapping cone, the map of cones induced by a morphism of arrows `α`
is `α.left`. -/
@[reassoc (attr := simp)]
lemma inlX_mapArrowHom_f (i j : ι) (hij : c.Rel j i) :
    inlX φ i j hij ≫ (mapArrowHom φ φ' hc α).f j = α.left.f i ≫ inlX φ' i j hij := by
  simp [mapArrowHom, inrCompHomotopy_hom _ _ _ _ hij]

/-- The projection of the map of cones induced by `α` onto the summand `G'` is `α.right` after
the projection onto `G`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma mapArrowHom_f_sndX (i : ι) :
    (mapArrowHom φ φ' hc α).f i ≫ sndX φ' i = sndX φ i ≫ α.right.f i := by
  by_cases hi : c.Rel i (c.next i)
  · exact ext_from_X φ _ i hi (by simp) (by simp)
  · exact ext_from_X' φ i hi (by simp)

/-- The projection of the map of cones induced by `α` onto the summand `F'` is `α.left` after
the projection onto `F`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma mapArrowHom_f_fstX (i j : ι) (hij : c.Rel i j) :
    (mapArrowHom φ φ' hc α).f i ≫ fstX φ' i j hij = fstX φ i j hij ≫ α.left.f j :=
  ext_from_X φ j i hij (by simp) (by simp)

/-- The map of cones induced by `α` is a monomorphism in degree `i` when `α.left` is one in the
next degree and `α.right` is one in degree `i`. -/
lemma mono_mapArrowHom_f (i : ι) [Mono (α.left.f (c.next i))] [Mono (α.right.f i)] :
    Mono ((mapArrowHom φ φ' hc α).f i) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro A x hx
  have h₂ : x ≫ sndX φ i = 0 := by
    rw [← cancel_mono (α.right.f i)]
    simpa using hx =≫ sndX φ' i
  by_cases hi : c.Rel i (c.next i)
  · refine ext_to_X φ i _ hi ?_ (by simpa using h₂)
    rw [← cancel_mono (α.left.f (c.next i))]
    simpa using hx =≫ fstX φ' i _ hi
  · exact ext_to_X' φ i hi (by simpa using h₂)

/-- The map of cones induced by a morphism of arrows is additive in the morphism. -/
@[simp]
lemma mapArrowHom_add (α β : Arrow.mk φ ⟶ Arrow.mk φ') :
    mapArrowHom φ φ' hc (α + β) = mapArrowHom φ φ' hc α + mapArrowHom φ φ' hc β := by
  ext i : 1
  obtain ⟨j, hij⟩ | hi : (∃ j, c.Rel i j) ∨ ¬c.Rel i (c.next i) := by grind
  · exact ext_from_X φ j i hij (by simp) (by simp)
  · exact ext_from_X' φ i hi (by simp)

end MapArrowHom

section Functor

variable {C ι : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] (c : ComplexShape ι)
  [DecidableRel c.Rel] (hc : ∀ j, ∃ i, c.Rel i j)

/-- **The mapping cone functor** from morphisms of complexes to complexes. -/
-- Exposed so that the `simps` lemmas are definitional.
@[expose, simps]
noncomputable def arrowFunctor : Arrow (HomologicalComplex C c) ⥤ HomologicalComplex C c where
  obj φ := homotopyCofiber φ.hom
  map α := mapArrowHom _ _ hc α
  map_id φ := mapArrowHom_id φ.hom hc
  map_comp α β := mapArrowHom_comp _ _ _ hc α β

instance : (arrowFunctor (C := C) c hc).Additive where
  map_add := mapArrowHom_add _ _ hc _ _

end Functor

section Identity

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {F F' : HomologicalComplex C c} [HasHomotopyCofiber (𝟙 F)] [HasHomotopyCofiber (𝟙 F')]
  [∀ i, (homotopyCofiber (𝟙 F)).HasHomology i]
  [∀ i, (homotopyCofiber (𝟙 F')).HasHomology i] (hc : ∀ j, ∃ i, c.Rel i j)

/-- The map of cones of identities induced by any morphism is a quasi-isomorphism, since both
cones are contractible. The morphism itself need not be a quasi-isomorphism. -/
lemma quasiIso_mapArrowHom_id (a : F ⟶ F') :
    QuasiIso (mapArrowHom (𝟙 F) (𝟙 F') hc (Arrow.homMk a a)) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact ((acyclic_id F hc i).isZero_homology).isIso
    (acyclic_id F' hc i).isZero_homology _

end Identity

section ConeShortComplex

variable {C ι : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  {c : ComplexShape ι} [DecidableRel c.Rel] {F G F' G' : HomologicalComplex C c} (φ : F ⟶ G)
  (φ' : F' ⟶ G') (hc : ∀ j, ∃ i, c.Rel i j)

/-- The degreewise split short exact sequence `G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)`
of a mapping cone: the inclusion of `G`, followed by the projection onto the mapping cone of
`F ⟶ 0`, which forgets the summand `G`. -/
noncomputable abbrev coneShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (inr φ) (mapArrowHom φ (0 : F ⟶ 0) hc (Arrow.homMk (𝟙 F) 0)) (by ext i; simp)

/-- The splitting of the sequence `G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` in a degree
`i` with a successor, given by the two summands of the mapping cone. -/
noncomputable def coneShortComplexSplitting (i : ι) (hi : c.Rel i (c.next i)) :
    ((coneShortComplex φ hc).map (eval C c i)).Splitting where
  r := sndX φ i
  s := fstX (0 : F ⟶ 0) i _ hi ≫ inlX φ _ i hi
  f_r := by simp
  s_g := ext_from_X (0 : F ⟶ 0) _ i hi (by simp)
    (((eval C c i).map_isZero (Limits.isZero_zero _)).eq_of_src _ _)
  id := ext_from_X φ _ i hi (by simp) (by simp)

/-- The retraction of `coneShortComplexSplitting` is the projection onto the summand `G`. -/
@[simp]
theorem coneShortComplexSplitting_r (i : ι) (hi : c.Rel i (c.next i)) :
    (coneShortComplexSplitting φ hc i hi).r = sndX φ i :=
  (rfl)

/-- The section of `coneShortComplexSplitting` is the inclusion of the summand `F`. -/
@[simp]
theorem coneShortComplexSplitting_s (i : ι) (hi : c.Rel i (c.next i)) :
    (coneShortComplexSplitting φ hc i hi).s = fstX (0 : F ⟶ 0) i _ hi ≫ inlX φ _ i hi :=
  (rfl)

/-- A morphism of arrows `α` from `φ : F ⟶ G` to `φ' : F' ⟶ G'` induces a morphism from the
sequence `G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` to that of `φ'`. -/
noncomputable def coneShortComplexMap (α : Arrow.mk φ ⟶ Arrow.mk φ') :
    coneShortComplex φ hc ⟶ coneShortComplex φ' hc where
  τ₁ := α.right
  τ₂ := mapArrowHom φ φ' hc α
  τ₃ := mapArrowHom (0 : F ⟶ 0) (0 : F' ⟶ 0) hc (Arrow.homMk α.left 0)
  comm₁₂ := by simp
  comm₂₃ := by
    simp only [← mapArrowHom_comp]
    congr 1
    ext <;> simp

section

variable (α : Arrow.mk φ ⟶ Arrow.mk φ')

/-- On the first terms, `coneShortComplexMap` is the component of `α` on the targets. -/
@[simp]
theorem coneShortComplexMap_τ₁ : (coneShortComplexMap φ φ' hc α).τ₁ = α.right :=
  (rfl)

/-- On the middle terms, `coneShortComplexMap` is the induced map of mapping cones. -/
@[simp]
theorem coneShortComplexMap_τ₂ : (coneShortComplexMap φ φ' hc α).τ₂ = mapArrowHom φ φ' hc α :=
  (rfl)

/-- On the third terms, `coneShortComplexMap` is the map of the mapping cones of `F ⟶ 0` and
`F' ⟶ 0` induced by the component of `α` on the sources. -/
@[simp]
theorem coneShortComplexMap_τ₃ : (coneShortComplexMap φ φ' hc α).τ₃ =
    mapArrowHom (0 : F ⟶ 0) (0 : F' ⟶ 0) hc (Arrow.homMk α.left 0) :=
  (rfl)

end

end ConeShortComplex

section QuasiIso

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c} (φ : F ⟶ G) (φ' : F' ⟶ G') (hc : ∀ j, ∃ i, c.Rel i j)

/-- The sequence `G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` of a mapping cone is short
exact. -/
lemma coneShortComplex_shortExact : (coneShortComplex φ hc).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun i => ?_
  by_cases hi : c.Rel i (c.next i)
  · exact (coneShortComplexSplitting φ hc i hi).shortExact
  · have hz : IsZero ((homotopyCofiber (0 : F ⟶ 0)).X i) :=
      isZero_X (0 : F ⟶ 0) i ((eval C c i).map_isZero (Limits.isZero_zero _))
        fun j hij => absurd (c.next_eq' hij ▸ hij) hi
    refine ShortComplex.Splitting.shortExact
      { r := sndX φ i
        s := 0
        f_r := by simp
        s_g := hz.eq_of_src _ _
        id := by simpa using sndX_inrX φ i hi }

/-- **Maps of mapping cones preserve quasi-isomorphisms.** If a morphism of arrows `α` from
`φ : F ⟶ G` to `φ' : F' ⟶ G'` consists of quasi-isomorphisms, the induced map of mapping cones
`homotopyCofiber φ ⟶ homotopyCofiber φ'` is a quasi-isomorphism. -/
lemma quasiIso_mapArrowHom (α : Arrow.mk φ ⟶ Arrow.mk φ') [QuasiIso α.left]
    [QuasiIso α.right] : QuasiIso (mapArrowHom φ φ' hc α) := by
  -- Compare the sequences `G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` of `φ` and `φ'`.
  -- Their third terms are compared through the same sequences for `𝟙 F` and `𝟙 F'`, whose middle
  -- terms are acyclic.
  have h₃ : QuasiIso (coneShortComplexMap φ φ' hc α).τ₃ :=
    HomologySequence.quasiIso_τ₃
      (coneShortComplexMap (𝟙 F) (𝟙 F') hc (Arrow.homMk α.left α.left))
      (coneShortComplex_shortExact _ hc) (coneShortComplex_shortExact _ hc) ‹QuasiIso α.left›
      (quasiIso_mapArrowHom_id hc α.left)
  exact HomologySequence.quasiIso_τ₂ (coneShortComplexMap φ φ' hc α)
    (coneShortComplex_shortExact φ hc) (coneShortComplex_shortExact φ' hc) ‹QuasiIso α.right› h₃

include hc in
/-- **The mapping cone of a quasi-isomorphism is acyclic.** The map to `homotopyCofiber φ` from
the acyclic mapping cone of `𝟙 F`, induced by `𝟙 F` and `φ`, is a quasi-isomorphism. -/
lemma acyclic_of_quasiIso [QuasiIso φ] : (homotopyCofiber φ).Acyclic := by
  let α : Arrow.mk (𝟙 F) ⟶ Arrow.mk φ := Arrow.homMk (𝟙 F) φ (by simp)
  have : QuasiIso α.left := by
    -- The arrow abbreviation hides from typeclass search that its left component is `𝟙 F`.
    change QuasiIso (𝟙 F)
    infer_instance
  have : QuasiIso α.right := by
    -- The arrow abbreviation similarly hides its right component `φ`.
    change QuasiIso φ
    infer_instance
  have := quasiIso_mapArrowHom (𝟙 F) φ hc α
  exact fun i ↦ (exactAt_iff_of_quasiIsoAt (mapArrowHom (𝟙 F) φ hc α) i).1 (acyclic_id F hc i)

end QuasiIso

end HomologicalComplex.homotopyCofiber

/-! ### The mapping cone of the first map of a short exact sequence -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex HomologicalComplex.homotopyCofiber

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (hc : ∀ j, ∃ i, c.Rel i j)

include hS in
/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes, the map from the mapping cone
of `𝟙 X₁` to the mapping cone of `X₁ ⟶ X₂` induced by `X₁ ⟶ X₂`, followed by the map from the
latter to `X₃` induced by `X₂ ⟶ X₃`, is a short exact sequence. -/
theorem shortExact_mapArrowHom_desc :
    (ShortComplex.mk (mapArrowHom (𝟙 S.X₁) S.f hc (Arrow.homMk (𝟙 S.X₁) S.f (by simp)))
      (desc S.f S.g (_root_.Homotopy.ofEq S.zero))
      (by ext i; simpa using sndX (𝟙 S.X₁) i ≫= (S.map (eval C c i)).zero)).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  have hSi := (shortExact_iff_degreewise_shortExact S).1 hS i
  let α : Arrow.mk (𝟙 S.X₁) ⟶ Arrow.mk S.f := Arrow.homMk (𝟙 S.X₁) S.f (by simp)
  have : Mono (α.left.f (c.next i)) := by dsimp [α]; infer_instance
  have : Mono (α.right.f i) := by dsimp [α]; exact hSi.mono_f
  have : Epi (S.g.f i) := hSi.epi_g
  refine ShortComplex.ShortExact.mk' ?_ (mono_mapArrowHom_f _ _ hc α i)
    (epi_of_epi_fac (inrX_desc_f _ _ _ i))
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x₂ hx₂
  obtain ⟨A', π, _, y, hy⟩ := hSi.exact.exact_up_to_refinements (x₂ ≫ sndX S.f i)
    (by simpa using hx₂)
  by_cases hi : c.Rel i (c.next i)
  · refine ⟨A', π, inferInstance,
      π ≫ x₂ ≫ fstX S.f i _ hi ≫ inlX (𝟙 S.X₁) _ i hi + y ≫ inrX (𝟙 S.X₁) i, ?_⟩
    apply ext_to_X S.f i _ hi
    · simp
    · simpa using hy
  · refine ⟨A', π, inferInstance, y ≫ inrX (𝟙 S.X₁) i, ?_⟩
    apply ext_to_X' S.f i hi
    simpa using hy

include hS hc in
/-- **The mapping cone of a monomorphism computes its cokernel.** For a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes, the map from the mapping cone of `X₁ ⟶ X₂` to `X₃`
induced by `X₂ ⟶ X₃` is a quasi-isomorphism. This is the analogue for `homotopyCofiber`, and any
complex shape in which every index is the target of a relation, of Mathlib's
`CochainComplex.mappingCone.quasiIso_descShortComplex`.

The map is the cokernel of the degreewise monomorphism from the contractible mapping cone of
`𝟙 X₁` induced by `X₁ ⟶ X₂`, so its kernel is acyclic. -/
theorem quasiIso_homotopyCofiberDesc :
    _root_.QuasiIso (desc S.f S.g (_root_.Homotopy.ofEq S.zero)) :=
  (hS.shortExact_mapArrowHom_desc hc).quasiIso_g_iff.2 (acyclic_id S.X₁ hc)

end CategoryTheory.ShortComplex.ShortExact
