/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Basic
public import TauCeti.AlgebraicGeometry.Stack.PrincipalBundle.ModificationChain
import TauCeti.AlgebraicGeometry.Over.Opens.Pullback

/-!
# Hecke stacks of a group scheme over a curve

Let `f : X ⟶ B` be a morphism of schemes, for instance a smooth curve over a field, and let `𝒢` be a
group scheme affine over `X`, for instance a smooth affine model of a reductive group over the
function field of the curve; in the code it is written `G`. Let `I` be a finite set and let
`c : I → Fin k` be an ordered partition of `I` into `k` possibly empty blocks. For legs
`(x_i)_{i ∈ I}`, points of `X` over `B` with values in a scheme `S` over `B`, the Hecke stack
`torsorHeckeStack G c x` over `S` classifies chains of modifications `P₀ ⤳ P₁ ⤳ ⋯ ⤳ P_k` of
`𝒢`-bundles on `S ×_B X`, in which `P_j ⤳ P_{j + 1}` is an isomorphism over the open
`legsCompl c x j`. This is the complement of the scheme-theoretic images of the graphs of the legs
`x_i` with `c i = j`, hence the complement of the graphs themselves when `f` is separated. The
global Hecke stack `torsorGlobalHecke G f c` is the case of the tautological legs over the fibre
power `S = X^I`.

For `GL_n` the corresponding stacks of vector bundles are `TauCeti.AlgebraicGeometry.heckeStack` and
`TauCeti.AlgebraicGeometry.globalHecke`. The two versions are not compared here. The modifications
have arbitrary poles, so no algebraicity is claimed.

If `f` is separated, the open of `T ×_S (S ×_B X)` over which a point of the Hecke stack over
`t : T ⟶ S` is modified is, under the identification with `T ×_B X`, the open `legsCompl c y j` for
the pullbacks `y_i = t ≫ x_i` of the legs. This is
`TauCeti.AlgebraicGeometry.preimage_legsCompl`, which does not involve `𝒢`.

## Main declarations

* `TauCeti.GroupScheme.torsorHeckeStack`: the stack of Hecke modifications of `𝒢`-bundles at given
  legs. It abbreviates a `TauCeti.GroupScheme.torsorModificationChainStack`, so
  `TauCeti.GroupScheme.torsorModificationChainStack.isStack` shows that it is a stack, and
  `TauCeti.GroupScheme.torsorModificationChainStack.isEquivalence_bundle_app` that for the empty
  chain it is the stack of `𝒢`-bundles;
* `TauCeti.GroupScheme.torsorHeckeStack.bundle`: the projections to the bundles `P_j`;
* `TauCeti.GroupScheme.torsorHeckeStack_comp_of_surjective`: repeating legs along a surjection does
  not change the Hecke stack;
* `TauCeti.GroupScheme.isSchemeTheoreticallyDominant_fiberProductOverMap_legsCompl`: if `f` is
  separated and smooth of relative dimension one, the opens over which the bundles are identified
  are scheme-theoretically dense after every base change;
* `TauCeti.GroupScheme.torsorGlobalHecke`: the global Hecke stack over `X^I`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 1.2.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe w w' u

namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

variable {B X : Scheme.{u}} (G : Grp (Over X)) [IsAffineHom G.X.hom] {f : X ⟶ B}
  {I : Type w} [Fintype I] {k : ℕ} (c : I → Fin k) {S : Over B} (x : I → (S ⟶ Over.mk f))

/-- The **Hecke stack** of `𝒢` over `S` with legs `(x_i)_{i ∈ I}`, points of `X` over `B` with
values in `S`: it classifies chains `P₀ ⤳ P₁ ⤳ ⋯ ⤳ P_k` of `𝒢`-bundles on `S ×_B X`, in which
`P_j ⤳ P_{j + 1}` is defined on `legsCompl c x j`. This open is the complement of the
scheme-theoretic images of the graphs of the legs `x_i` with `c i = j`, hence the complement of the
graphs themselves when `f` is separated. -/
abbrev torsorHeckeStack : LocallyDiscrete (Over S.left)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  torsorModificationChainStack G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f)
    (legsCompl c x)

/-- **Repeating legs along a surjection does not change the Hecke stack.** If the legs
`(y_{ζ i})_{i ∈ I}` repeat the legs `(y_j)_{j ∈ J}` along a surjection `ζ : I → J`, both families
have the same Hecke stack. -/
theorem torsorHeckeStack_comp_of_surjective {J : Type w'} [Fintype J] {ζ : I → J}
    (hζ : ζ.Surjective) (d : J → Fin k) (y : J → (S ⟶ Over.mk f)) :
    torsorHeckeStack G (d ∘ ζ) (y ∘ ζ) = torsorHeckeStack G d y :=
  congrArg (torsorModificationChainStack G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f))
    (funext (legsCompl_comp_of_surjective hζ d y))

/-- The projection of the Hecke stack to the stack of `𝒢`-bundles over `S`, which sends a chain to
its `j`-th bundle. The endpoint projections are the cases `j = 0` and `j = Fin.last k`. -/
abbrev torsorHeckeStack.bundle (j : Fin (k + 1)) : torsorHeckeStack G c x ⟶ bunGOver G f S :=
  torsorModificationChainStack.bundle G (Over.mk (pullback.fst S.hom f)) (pullback.snd S.hom f)
    (legsCompl c x) j

/-- If `f` is separated and smooth of relative dimension one, the open of `T ×_S (S ×_B X)` over
which the `j`-th modification of a point of the Hecke stack over `T` is defined is
scheme-theoretically dense, for every `T ⟶ S`. -/
lemma isSchemeTheoreticallyDominant_fiberProductOverMap_legsCompl [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] (T : Over S.left) (j : Fin k) :
    IsSchemeTheoreticallyDominant ((Over.fiberProductOverMap (pullback.snd S.hom f)
      (Scheme.overOpensι (Over.mk (pullback.fst S.hom f)) (legsCompl c x j))).app T).left := by
  have h : IsSchemeTheoreticallyDominant
      (pullback.snd T.hom (pullback.fst S.hom f) ⁻¹ᵁ legsCompl c x j).ι :=
    isSchemeTheoreticallyDominant_preimage_legsCompl_ι c
      (Over.homMk T.hom : Over.mk (T.hom ≫ S.hom) ⟶ S) x j
  rw [Over.fiberProductOverHom_app_left]
  exact (isSchemeTheoreticallyDominant_fiberProduct_map_overOpensι_app_iff T
    (X := Over.mk (pullback.fst S.hom f))).mpr h

variable (f) in
/-- The **global Hecke stack** `Hecke_I^(I₁, …, I_k)` of `𝒢` over the fibre power `X^I` of
`f : X ⟶ B`, where `I_{j + 1}` is the block `c ⁻¹' {j}` for `j : Fin k`. It is the Hecke stack with
the tautological legs, so the legs of a chain are the point of `X^I`. -/
abbrev torsorGlobalHecke :
    LocallyDiscrete (Over (widePullback B (fun _ : I ↦ X) fun _ ↦ f))ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  torsorHeckeStack G c (tautologicalLeg f)

end

end TauCeti.GroupScheme
