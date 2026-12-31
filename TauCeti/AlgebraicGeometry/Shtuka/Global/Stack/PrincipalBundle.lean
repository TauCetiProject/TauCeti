/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.Frobenius
public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.GlobalHecke
public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.TwistedChain

/-!
# The moduli stack of global shtukas of a group scheme

Let `k` be a finite field with `q` elements, let `f : X ⟶ Spec k`, for instance a smooth curve, and
let `𝒢` be a group scheme affine over `X`, for instance a smooth affine model of a reductive group
over the function field of the curve; in the code it is written `G`. Let `S` be a scheme over `k`.
For legs `(x_i)_{i ∈ I}`, points of `X` with values in `S`, and an ordered partition
`c : I → Fin m` of the legs, this file defines the stack `torsorShtukaStack G ha c x` over `S` of
global `𝒢`-shtukas. It classifies the chains `P₀ ⤳ P₁ ⤳ ⋯ ⤳ P_m` of the Hecke stack
`torsorHeckeStack G c x` together with an isomorphism `(Frob × id_X)^* P₀ ≅ P_m`. It is a stack in
groupoids for the fppf topology. The _moduli stack of global `𝒢`-shtukas_
`torsorGlobalShtukaStack G f ha c` is the case of the tautological legs over the fibre power
`S = X^I`.

As a check, the automorphism group of the trivial `𝒢`-shtuka over `T ⟶ S` is computed: if `f` is
separated and smooth of relative dimension one, it is the group of sections of `𝒢` over `T ×_k X`
that are invariant under `Frob_T × id_X` (`torsorShtukaStack.autTrivialMulEquiv`).

The modifications have arbitrary poles at the legs, so no algebraicity is claimed. For `GL_n` the
corresponding stacks of vector bundles are `TauCeti.AlgebraicGeometry.shtukaStack` and
`TauCeti.AlgebraicGeometry.globalShtukaStack`. The two versions are not compared here.

## Main declarations

* `TauCeti.GroupScheme.torsorShtukaStack`: the stack of global `𝒢`-shtukas with given legs. It
  abbreviates a `TauCeti.GroupScheme.twistedChainStack`, whose API applies;
* `TauCeti.GroupScheme.torsorShtukaStack.isStack`: it is a stack for the fppf topology;
* `TauCeti.GroupScheme.torsorShtukaStack.chain`, `TauCeti.GroupScheme.torsorShtukaStack.bundle`: the
  projections to the Hecke stack and to the bundles;
* `TauCeti.GroupScheme.torsorShtukaStack.frobeniusIso`: the universal Frobenius isomorphism;
* `TauCeti.GroupScheme.torsorShtukaStack.trivial`,
  `TauCeti.GroupScheme.torsorShtukaStack.autTrivialMulEquiv`: the trivial `𝒢`-shtuka and its
  automorphism group;
* `TauCeti.GroupScheme.torsorShtukaStack.mapTrivialIso`,
  `TauCeti.GroupScheme.torsorShtukaStack.coe_autTrivialMulEquiv_autMulEquivOfIso_mapAut`: the base
  change of the trivial `𝒢`-shtuka and of its automorphism group;
* `TauCeti.GroupScheme.torsorShtukaStack_comp_of_surjective`: repeating legs along a surjection does
  not change the stack;
* `TauCeti.GroupScheme.torsorGlobalShtukaStack`: the moduli stack of global `𝒢`-shtukas over `X^I`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans MonObj

universe w w' u

namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} (G : Grp (Over X)) [IsAffineHom G.X.hom] {f : X ⟶ Spec (.of k)}
  (ha : Nat.card k = p ^ a) {I : Type w} [Fintype I] {m : ℕ} (c : I → Fin m)
  {S : Over (Spec (.of k))} (x : I → (S ⟶ Over.mk f))

/-- The **stack of global `𝒢`-shtukas** over `S` with legs `(x_i)_{i ∈ I}`, points of `X` with
values in `S`, and ordered partition `c : I → Fin m` of the legs. It classifies chains
`P₀ ⤳ P₁ ⤳ ⋯ ⤳ P_m` of the Hecke stack `torsorHeckeStack G c x` with an isomorphism between the
Frobenius twist `(Frob × id_X)^* P₀` and `P_m`. Here `ha : Nat.card k = p ^ a` records the number of
elements of the finite field `k`. -/
abbrev torsorShtukaStack : LocallyDiscrete (Over S.left)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  twistedChainStack G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) (legsCompl c x)
    (fiberProductOverFrobenius f S ha)

/-- **Repeating legs along a surjection does not change the stack of global `𝒢`-shtukas.** If the
legs `(y_{ζ i})_{i ∈ I}` repeat the legs `(y_j)_{j ∈ J}` along a surjection `ζ : I → J`, both
families have the same stack of global `𝒢`-shtukas. The partition `d ∘ ζ` of `I` puts the legs that
repeat one `y_j` in the same block. -/
theorem torsorShtukaStack_comp_of_surjective {J : Type w'} [Fintype J] {ζ : I → J}
    (hζ : ζ.Surjective) (d : J → Fin m) (y : J → (S ⟶ Over.mk f)) :
    torsorShtukaStack G ha (d ∘ ζ) (y ∘ ζ) = torsorShtukaStack G ha d y :=
  -- The stack of global `𝒢`-shtukas depends on the legs only through the opens `legsCompl`.
  congrArg (twistedChainStack G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) ·
    (fiberProductOverFrobenius f S ha)) (funext (legsCompl_comp_of_surjective hζ d y))

namespace torsorShtukaStack

/-- The fibres of the stack of global `𝒢`-shtukas are groupoids. This is not an instance, because
instance search already finds it. -/
theorem isGroupoid_obj (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    IsGroupoid ((torsorShtukaStack G ha c x).obj T) :=
  inferInstance

/-- **Global `𝒢`-shtukas form an fppf stack.** This is not an instance, because instance search
already finds it. -/
theorem isStack : (torsorShtukaStack G ha c x).IsStack (Scheme.fppfTopology.over S.left) :=
  inferInstance

/-- The projection of the stack of global `𝒢`-shtukas to the Hecke stack, which forgets the
Frobenius isomorphism. -/
abbrev chain : torsorShtukaStack G ha c x ⟶ torsorHeckeStack G c x :=
  twistedChainStack.chain G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) (legsCompl c x)
    (fiberProductOverFrobenius f S ha)

/-- The projection of the stack of global `𝒢`-shtukas to the stack of `𝒢`-bundles over `S`, which
sends a shtuka to its `j`-th bundle. It is the composite of `chain` with
`torsorHeckeStack.bundle`. -/
abbrev bundle (j : Fin (m + 1)) : torsorShtukaStack G ha c x ⟶ bunGOver G f S :=
  twistedChainStack.bundle G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f)
    (legsCompl c x) (fiberProductOverFrobenius f S ha) j

/-- The universal Frobenius isomorphism, between the Frobenius twist of the first bundle and the
last bundle of the universal shtuka. It is `twistedChainStack.twistIso`, whose lemmas apply. -/
abbrev frobeniusIso :
    bundle G ha c x 0 ≫ bunGOver.frobenius G f S ha ≅ bundle G ha c x (Fin.last m) :=
  twistedChainStack.twistIso G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f)
    (legsCompl c x) (fiberProductOverFrobenius f S ha)

/-- The **trivial `𝒢`-shtuka** over `T ⟶ S`. Its bundles are trivial, its modifications are
identities, and its Frobenius isomorphism is the identification `bunGOver.frobeniusTrivialIso` of
the Frobenius twist of the trivial `𝒢`-bundle with the trivial `𝒢`-bundle. -/
-- The type is the unfolded form of `(torsorShtukaStack G ha c x).obj _`, which unification does not
-- recognize as the type of `twistedChainStack.trivial` in reasonable time.
abbrev trivial (T : Over S.left) :
    (twistedChainStack G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) (legsCompl c x)
      (fiberProductOverFrobenius f S ha)).obj (.mk (op T)) :=
  twistedChainStack.trivial G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f)
    (legsCompl c x) (fiberProductOverFrobenius f S ha) T

/-- **The automorphism group of the trivial `𝒢`-shtuka.** If `f` is separated and smooth of relative
dimension one, the automorphisms of the trivial `𝒢`-shtuka over `T ⟶ S` are the sections of `𝒢` over
`T ×_k X` that are invariant under `Frob_T × id_X`. It is `twistedChainStack.autTrivialMulEquiv`,
whose lemmas apply. In general the automorphisms are described by
`twistedChainStack.exists_autTrivialSection_eq_iff`. -/
abbrev autTrivialMulEquiv [IsSeparated f] [SmoothOfRelativeDimension 1 f] (T : Over S.left) :
    Aut (trivial G ha c x T) ≃*
      twistedChainStack.fixedSections G (fiberProductOverFrobenius f S ha) T :=
  twistedChainStack.autTrivialMulEquiv (G := G) (Y := Over.mk (pullback.fst S.hom f))
    (y := pullback.snd S.hom f) (U := legsCompl c x) (β := fiberProductOverFrobenius f S ha)
    (isSchemeTheoreticallyDominant_fiberProductOverMap_legsCompl c x T)

/-- **Base change of the trivial `𝒢`-shtuka.** The pullback of the trivial `𝒢`-shtuka over `T` along
`g : T' ⟶ T` is the trivial `𝒢`-shtuka over `T'`. It is `twistedChainStack.mapTrivialIso`, whose
lemmas apply. -/
-- As for `trivial`, the type is the unfolded form of the one with `torsorShtukaStack G ha c x`.
abbrev mapTrivialIso {T T' : Over S.left} (g : T' ⟶ T) :
    ((twistedChainStack G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f) (legsCompl c x)
      (fiberProductOverFrobenius f S ha)).map g.op.toLoc).toFunctor.obj (trivial G ha c x T) ≅
        trivial G ha c x T' :=
  twistedChainStack.mapTrivialIso G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f)
    (legsCompl c x) (fiberProductOverFrobenius f S ha) g

/-- **Base change of the automorphism group of the trivial `𝒢`-shtuka.** If `f` is separated and
smooth of relative dimension one, the invariant section of `𝒢` given by the pullback along
`g : T' ⟶ T` of an automorphism `φ` of the trivial `𝒢`-shtuka is the composite of
`T' ×_k X ⟶ T ×_k X` with the invariant section given by `φ`. -/
theorem coe_autTrivialMulEquiv_autMulEquivOfIso_mapAut [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] {T T' : Over S.left} (g : T' ⟶ T)
    (φ : Aut (trivial G ha c x T)) :
    (autTrivialMulEquiv G ha c x T'
        (Aut.autMulEquivOfIso (mapTrivialIso G ha c x g) (Functor.mapAut _ _ φ))).val =
      (Over.fiberProductOver (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f)).map g ≫
        (autTrivialMulEquiv G ha c x T φ).val := by
  -- The arguments are given explicitly, because unification does not find them in reasonable time.
  have h := twistedChainStack.coe_autTrivialMulEquiv_autMulEquivOfIso_mapAut (G := G)
    (Y := Over.mk (pullback.fst S.hom f)) (y := pullback.snd S.hom f) (U := legsCompl c x)
    (β := fiberProductOverFrobenius f S ha)
    (isSchemeTheoreticallyDominant_fiberProductOverMap_legsCompl c x T)
    (isSchemeTheoreticallyDominant_fiberProductOverMap_legsCompl c x T') g φ
  exact h

end torsorShtukaStack

variable (f) in
/-- The **moduli stack of global `𝒢`-shtukas** `Sht_I^(I₁, …, I_m)` over the fibre power `X^I` of
`f : X ⟶ Spec k`. The blocks are `I_{j + 1} = c ⁻¹' {j}` for `j : Fin m`, so the legs in `I_{j + 1}`
are those of the modification `P_j ⤳ P_{j + 1}`. It is the stack of global `𝒢`-shtukas with the
tautological legs, so the legs of a shtuka are the point of `X^I`. -/
abbrev torsorGlobalShtukaStack :
    LocallyDiscrete (Over (widePullback (Spec (.of k)) (fun _ : I ↦ X) fun _ ↦ f))ᵒᵖ ⥤ᵖ
      Cat.{u, u + 1} :=
  torsorShtukaStack G ha c (tautologicalLeg f)

end

end TauCeti.GroupScheme
