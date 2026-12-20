/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Torsor
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# Galois descent for fppf sheaves

Let `B` be a finite étale `G`-torsor over a ring `A` (`TauCeti.Algebra.IsFiniteEtaleTorsor`), for
instance a finite Galois extension of a field `A` with `G` its Galois group, and let
`a : Spec A ⟶ S` be a morphism of schemes. Each `σ ∈ G` acts on `Spec B` over `S` by the spectrum
morphism `specComap B G σ` of its action on `B`, and hence acts on the sections over `Spec B` of
every presheaf on the big site of `S`. For an fppf sheaf `P`, **the sections of `P` over `Spec A`
are the `G`-invariant sections over `Spec B`**
(`AlgebraicGeometry.Scheme.fppfSheafSectionsEquivInvariants`): restriction along
`Spec B ⟶ Spec A` is a bijection onto the sections fixed by every `σ ∈ G`.

For a finite Galois extension `L/K` this is the familiar statement `P(K) = P(L)^{Gal(L/K)}`.
On the absolute fppf site, the same descent for the quotient by a free finite-group action is
`TauCeti.AffineInvariantQuotient.existsUnique_fppfYoneda_comp_eq`; here the sheaf lives on the big
site of a base `S`, as relative functors of points such as the relative Picard sheaf do.

## Proof

The morphism `Spec B ⟶ Spec A` is finite étale and surjective, hence a single fppf covering. Its
kernel pair is the disjoint union `∐_{σ ∈ G} Spec B`, mapping to `Spec B ×_{Spec A} Spec B` by the
identity on the first factor and by `specComap B G σ` on the second
(`TauCeti.AffineInvariantQuotient.isPullback_specComap_of_isFiniteEtaleTorsor`, the
Chase–Harrison–Rosenberg isomorphism `B ⊗_A B ≅ ∏_{σ ∈ G} B`). The components of the disjoint
union form a Zariski covering, so a section of `P` over the kernel pair is determined by its
restrictions to them. The two restrictions of an invariant section agree on the component of `σ`,
being the section and its translate by `σ`, so the sheaf condition for the single covering
`Spec B ⟶ Spec A` descends it.

## Main definitions and results

* `AlgebraicGeometry.Scheme.specComapOverHom`: the automorphism `specComap B G σ` of `Spec B` as a
  morphism over `S`.
* `AlgebraicGeometry.Scheme.map_specComapOverHom_map`: sections pulled back from `Spec A` are
  invariant.
* `AlgebraicGeometry.Scheme.existsUnique_map_eq_of_isFiniteEtaleTorsor`: invariant sections
  descend uniquely to `Spec A`.
* `AlgebraicGeometry.Scheme.fppfSheafSectionsEquivInvariants`: the sections over `Spec A` are the
  invariant sections over `Spec B`.

## References

* S. U. Chase, D. K. Harrison and A. Rosenberg, *Galois theory and Galois cohomology of
  commutative rings*, Mem. Amer. Math. Soc. **52** (1965), 15–33, Theorem 1.3.
* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé IV, §3, and Exposé V, §4.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TauCeti.AffineInvariantQuotient TauCeti.Algebra

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {G : Type v} [Group G] [MulSemiringAction G B] [SMulCommClass G A B] (a : Spec (.of A) ⟶ S)

/-- The automorphism `specComap B G σ` of `Spec B`, induced by the action of `σ ∈ G` on `B`, as a
morphism over `S` of `Spec B`, viewed over `S` through `Spec B ⟶ Spec A ⟶ S`. -/
-- Exposed so that its underlying morphism of schemes is `specComap B G σ` by definition.
@[expose]
noncomputable def specComapOverHom (σ : G) :
    Over.mk (Spec.algebraMap A B ≫ a) ⟶ Over.mk (Spec.algebraMap A B ≫ a) :=
  Over.homMk (specComap B G σ) (specComap_specAlgebraMap_assoc B G A σ a)

@[simp]
lemma specComapOverHom_left (σ : G) : (specComapOverHom a σ).left = specComap B G σ :=
  rfl

/-- The morphism `Spec B ⟶ Spec A` as a morphism over `S`. -/
private noncomputable abbrev cov : Over.mk (Spec.algebraMap A B ≫ a) ⟶ Over.mk a :=
  Over.homMk (Spec.algebraMap A B)

@[reassoc (attr := simp)]
private lemma specComapOverHom_cov (σ : G) :
    specComapOverHom a σ ≫ cov (A := A) (B := B) a = cov a := by
  ext
  simp [specComapOverHom]

/-- **Sections pulled back from `Spec A` are invariant.** For a presheaf `P` on the big site of
`S`, the restriction of a section over `Spec A` to `Spec B` is fixed by every `σ ∈ G`. -/
@[simp]
theorem map_specComapOverHom_map {P : (Over S)ᵒᵖ ⥤ Type w} (y : P.obj (op (Over.mk a))) (σ : G) :
    P.map (specComapOverHom a σ).op
        (P.map (Over.homMk (Spec.algebraMap A B) : Over.mk (Spec.algebraMap A B ≫ a) ⟶
          Over.mk a).op y) =
      P.map (Over.homMk (Spec.algebraMap A B) : Over.mk (Spec.algebraMap A B ≫ a) ⟶
        Over.mk a).op y := by
  rw [← Functor.map_comp_apply, ← op_comp, specComapOverHom_cov]

variable [Finite G] [IsFiniteEtaleTorsor G A B]

/-- The sieve generated by `Spec B ⟶ Spec A` covers `Spec A` in the big fppf site of `S`. -/
private lemma generate_singleton_cov_mem [Algebra.FinitePresentation A B]
    [Module.FaithfullyFlat A B] :
    Sieve.generate (Presieve.singleton (cov (A := A) (B := B) a)) ∈
      (fppfTopology.over S) (Over.mk a) := by
  have : LocallyOfFinitePresentation (cov (A := A) (B := B) a).left :=
    locallyOfFinitePresentation_SpecMap_algebraMap A B
  have : Flat (cov (A := A) (B := B) a).left := inferInstanceAs (Flat (Spec.algebraMap A B))
  have : Surjective (cov (A := A) (B := B) a).left :=
    inferInstanceAs (Surjective (Spec.algebraMap A B))
  exact generate_singleton_mem_fppfTopology_over _

/-- The kernel pair `∐_{σ ∈ G} Spec B` of `Spec B ⟶ Spec A`, as an object over `S`. -/
private noncomputable abbrev kerPair : Over S :=
  Over.mk (Sigma.desc (fun _ : G ↦ 𝟙 (Spec (.of B))) ≫ Spec.algebraMap A B ≫ a)

/-- The first projection of the kernel pair: the identity on every component. -/
private noncomputable abbrev kerPairFst :
    kerPair (G := G) (B := B) a ⟶ Over.mk (Spec.algebraMap A B ≫ a) :=
  Over.homMk (Sigma.desc fun _ : G ↦ 𝟙 (Spec (.of B)))

/-- The second projection of the kernel pair: `specComap B G σ` on the component of `σ`. -/
private noncomputable abbrev kerPairSnd :
    kerPair (G := G) (B := B) a ⟶ Over.mk (Spec.algebraMap A B ≫ a) :=
  Over.homMk (Sigma.desc fun σ : G ↦ specComap B G σ) (by
    apply Sigma.hom_ext
    intro σ
    simp)

/-- The inclusion of the component of `σ` into the kernel pair. -/
private noncomputable abbrev kerPairι (σ : G) :
    Over.mk (Spec.algebraMap A B ≫ a) ⟶ kerPair (G := G) (B := B) a :=
  Over.homMk (Sigma.ι (fun _ : G ↦ Spec (.of B)) σ)

private lemma isPullback_kerPair :
    IsPullback (kerPairFst (G := G) (A := A) (B := B) a) (kerPairSnd a) (cov a) (cov a) :=
  IsPullback.of_map_of_faithful (Over.forget S)
    (isPullback_specComap_of_isFiniteEtaleTorsor B G A)

omit [Group G] [MulSemiringAction G B] [SMulCommClass G A B] [IsFiniteEtaleTorsor G A B] in
@[reassoc (attr := simp)]
private lemma kerPairι_fst (σ : G) :
    kerPairι (A := A) (B := B) a σ ≫ kerPairFst a = 𝟙 _ := by
  ext
  simp

omit [IsFiniteEtaleTorsor G A B] in
@[reassoc (attr := simp)]
private lemma kerPairι_snd (σ : G) :
    kerPairι (A := A) (B := B) a σ ≫ kerPairSnd a = specComapOverHom a σ := by
  ext
  simp [specComapOverHom]

omit [Group G] [MulSemiringAction G B] [SMulCommClass G A B] [IsFiniteEtaleTorsor G A B] in
/-- The components of the kernel pair cover it in the big fppf site of `S`. -/
private lemma ofArrows_kerPairι_mem :
    Sieve.generate (Presieve.ofArrows _ (kerPairι (A := A) (B := B) (G := G) a)) ∈
      (fppfTopology.over S) (kerPair (G := G) (B := B) a) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate,
    ← Sieve.arrows_generate_map_eq_functorPushforward, Sieve.generate_sieve,
    Presieve.map_ofArrows]
  exact zariskiTopology_le_fppfTopology _
    (sigmaOpenCover fun _ : G ↦ Spec (.of B)).mem_grothendieckTopology

/-- **Galois descent for fppf sheaves.** Let `B` be a finite étale `G`-torsor over `A`, for
instance a finite Galois extension of a field `A` with Galois group `G`, and `a : Spec A ⟶ S`. A
section over `Spec B` of an fppf sheaf `P` on the big site of `S` which is fixed by every `σ ∈ G`
is the restriction of a unique section over `Spec A`. -/
theorem existsUnique_map_eq_of_isFiniteEtaleTorsor {P : (Over S)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (fppfTopology.over S) P)
    (x : P.obj (op (Over.mk (Spec.algebraMap A B ≫ a))))
    (hx : ∀ σ : G, P.map (specComapOverHom a σ).op x = x) :
    ∃! y : P.obj (op (Over.mk a)),
      P.map (Over.homMk (Spec.algebraMap A B) : Over.mk (Spec.algebraMap A B ≫ a) ⟶
        Over.mk a).op y = x := by
  have := IsFiniteEtaleTorsor.etale (G := G) (A := A) (B := B)
  have := IsFiniteEtaleTorsor.faithfullyFlat (G := G) (A := A) (B := B)
  refine hP.existsUnique_restriction_of_covering_singleton (cov a)
    (generate_singleton_cov_mem a) (isPullback_kerPair (G := G) a) x ?_
  -- The two restrictions to the kernel pair agree on each of its components.
  refine (hP.isSheafFor _ (ofArrows_kerPairι_mem (G := G) a)).isSeparatedFor.ext ?_
  rintro _ _ ⟨σ⟩
  simp only [← Functor.map_comp_apply, ← op_comp, kerPairι_fst, kerPairι_snd, hx σ,
    op_id, Functor.map_id_apply]

/-- **The sections of an fppf sheaf over `Spec A` are the invariant sections over `Spec B`.** Let
`B` be a finite étale `G`-torsor over `A`, for instance a finite Galois extension of a field `A`
with Galois group `G`, and `a : Spec A ⟶ S`. For an fppf sheaf `P` on the big site of `S`,
restriction along `Spec B ⟶ Spec A` identifies the sections of `P` over `Spec A` with the sections
over `Spec B` fixed by every `σ ∈ G`. For a finite Galois extension `L/K` this is
`P(K) = P(L)^{Gal(L/K)}`. -/
noncomputable def fppfSheafSectionsEquivInvariants {P : (Over S)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (fppfTopology.over S) P) :
    P.obj (op (Over.mk a)) ≃ {x : P.obj (op (Over.mk (Spec.algebraMap A B ≫ a))) //
      ∀ σ : G, P.map (specComapOverHom a σ).op x = x} :=
  Equiv.ofBijective
    (fun y ↦ ⟨P.map (Over.homMk (Spec.algebraMap A B) : Over.mk (Spec.algebraMap A B ≫ a) ⟶
      Over.mk a).op y, map_specComapOverHom_map a y⟩)
    ⟨fun y₁ y₂ h ↦ by
      obtain ⟨y, -, hy⟩ := existsUnique_map_eq_of_isFiniteEtaleTorsor a hP _
        (map_specComapOverHom_map (B := B) (G := G) a y₂)
      exact (hy y₁ (congrArg Subtype.val h)).trans (hy y₂ rfl).symm,
    fun x ↦ by
      obtain ⟨y, hy, -⟩ := existsUnique_map_eq_of_isFiniteEtaleTorsor a hP x.val x.property
      exact ⟨y, Subtype.ext hy⟩⟩

@[simp]
lemma coe_fppfSheafSectionsEquivInvariants_apply {P : (Over S)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (fppfTopology.over S) P) (y : P.obj (op (Over.mk a))) :
    (fppfSheafSectionsEquivInvariants (B := B) (G := G) a hP y).val =
      P.map (Over.homMk (Spec.algebraMap A B) : Over.mk (Spec.algebraMap A B ≫ a) ⟶
        Over.mk a).op y :=
  (rfl)

end AlgebraicGeometry.Scheme
