/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability
import TauCeti.AlgebraicGeometry.Over
import TauCeti.CategoryTheory.Limits.Shapes.IsTerminal
import TauCeti.CategoryTheory.Sites.Shrink
import TauCeti.CategoryTheory.Yoneda

/-!
# Representability by translates of an open chart

A group-valued Zariski sheaf on schemes over `S` is representable when its underlying presheaf
has values small in the scheme universe and translates of a representable open subfunctor by
sections over `S` cover field-valued points. In the gluing argument, the residue field at each
point tests whether the translate covers that point.
The same translates give an open immersion from the original chart through every point
of any representing scheme.

The criterion is the gluing step in the Picard scheme construction from a rank-one cohomology
chart. The existence of that chart and the coverage condition are inputs.

## References

* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge: Group Representability][JacobianChallenge].

[JacobianChallenge]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Group/Representability.lean
-/

public section

open CategoryTheory Opposite

universe u w

namespace AlgebraicGeometry.Scheme.LocalRepresentability

variable {S : Scheme.{u}} (G : (Over S)ᵒᵖ ⥤ GrpCat.{w})

private abbrev underlying := G ⋙ CategoryTheory.forget GrpCat.{w}

private lemma underlying_map_apply {T W : (Over S)ᵒᵖ} (a : T ⟶ W) (x : G.obj T) :
    (G ⋙ CategoryTheory.forget GrpCat.{w}).map a x = (G.map a).hom x := by
  rw [Functor.comp_map]
  -- The forgetful functor evaluates a group morphism by its underlying homomorphism.
  rfl

private lemma map_inv_terminal_mul {T W : Over S} (a : W ⟶ T)
    (g : G.obj (op (Over.mk (𝟙 S)))) (x : G.obj (op T)) :
    (G.map a.op).hom ((G.map (Over.mkIdTerminal.from T).op g)⁻¹ * x) =
      (G.map (Over.mkIdTerminal.from W).op g)⁻¹ * (G.map a.op).hom x := by
  rw [map_mul, map_inv, Over.mkIdTerminal.map_op_map_from_op_apply G]

private lemma map_translate_eq_iff {A T W : Over S} (a : W ⟶ T) (b : W ⟶ A)
    (g : G.obj (op (Over.mk (𝟙 S)))) (x : G.obj (op T)) (ξ : G.obj (op A)) :
    (G.map a.op).hom x = (G.map b.op).hom ((G.map (Over.mkIdTerminal.from A).op g)⁻¹ * ξ) ↔
      (G.map a.op).hom (G.map (Over.mkIdTerminal.from T).op g * x) = (G.map b.op).hom ξ := by
  rw [map_inv_terminal_mul, map_mul, Over.mkIdTerminal.map_op_map_from_op_apply G,
    eq_inv_mul_iff_mul_eq]

private lemma exists_translate_at_residuePoint {A T : Over S} (ξ : G.obj (op A))
    (hcov : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S) (x : G.obj (op (Over.mk s))),
      ∃ (g : G.obj (op (Over.mk (𝟙 S)))) (b : Over.mk s ⟶ A),
        G.map (Over.mkIdTerminal.from (Over.mk s)).op g * x =
          (G.map b.op).hom ξ)
    (x : G.obj (op T)) (t : T.left) :
    ∃ (g : G.obj (op (Over.mk (𝟙 S)))) (b : _ ⟶ A),
      (G.map (T.fromSpecResidueFieldOver t).op).hom x =
        (G.map b.op).hom ((G.map (Over.mkIdTerminal.from A).op g)⁻¹ * ξ) := by
  obtain ⟨g, b, hb⟩ := hcov (T.left.residueField t) (T.left.fromSpecResidueField t ≫ T.hom)
    ((G.map (T.fromSpecResidueFieldOver t).op).hom x)
  refine ⟨g, b, (map_translate_eq_iff G (T.fromSpecResidueFieldOver t) b g x ξ).2 ?_⟩
  rw [map_mul, Over.mkIdTerminal.map_op_map_from_op_apply G]
  exact hb

/-- A Zariski sheaf of groups whose underlying presheaf has values small in the scheme universe
is representable by translates of a single open chart when every field-valued section can be
translated into the chart by a section over the base. Here `ξ` is the universal section on the
chart `A`, and `hopen` says that the pullback of the chart by a section `x` over an affine test
scheme is represented by an open of that scheme on affine tests. -/
theorem isRepresentable_of_translates
    [FunctorToTypes.Small.{u} (G ⋙ CategoryTheory.forget GrpCat.{w})]
    (hG : Presheaf.IsSheaf (zariskiTopology.over S) (G ⋙ CategoryTheory.forget GrpCat.{w}))
    {A : Over S} (ξ : G.obj (op A))
    (hinj : ∀ {T : Over S} [IsAffine T.left] (a b : T ⟶ A),
      (G.map a.op).hom ξ = (G.map b.op).hom ξ → a = b)
    (hopen : ∀ (T : Over S) [IsAffine T.left] (x : G.obj (op T)), ∃ U : T.left.Opens,
      ∀ (W : Over S) [IsAffine W.left] (a : W ⟶ T),
        (∃ b : W ⟶ A, (G.map a.op).hom x = (G.map b.op).hom ξ) ↔
          Set.range a.left ⊆ U)
    (hcov : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S)
      (x : G.obj (op (Over.mk s))),
      ∃ (g : G.obj (op (Over.mk (𝟙 S)))) (b : Over.mk s ⟶ A),
        G.map (Over.mkIdTerminal.from (Over.mk s)).op g * x =
          (G.map b.op).hom ξ) :
    (G ⋙ CategoryTheory.forget GrpCat.{w}).IsRepresentable := by
  let P := underlying G
  let Q := FunctorToTypes.shrink.{u} P
  let e (T : (Over S)ᵒᵖ) : P.obj T ≃ Q.obj T := equivShrink _
  have emap {T W : (Over S)ᵒᵖ} (a : T ⟶ W) (x : G.obj T) :
      Q.map a (e T x) = e W ((G.map a).hom x) := by
    simp only [Q, e, P, underlying, FunctorToTypes.shrink_map, TypeCat.ofHom_apply,
      Function.comp_apply, Equiv.symm_apply_apply, underlying_map_apply]
  have hQ : Presheaf.IsSheaf (zariskiTopology.over S) Q :=
    (Presheaf.isSheaf_shrink_iff (P := P) _).2 hG
  let ι := Q.obj (op (Over.mk (𝟙 S)))
  let g (i : ι) : G.obj (op (Over.mk (𝟙 S))) := (e _).symm i
  let ζ (i : ι) : G.obj (op A) := (G.map (Over.mkIdTerminal.from A).op (g i))⁻¹ * ξ
  have transport {T W : Over S} (a : W ⟶ T) (b : W ⟶ A) (x : G.obj (op T)) (i : ι) :
      Q.map a.op (e _ x) = Q.map b.op (e _ (ζ i)) ↔
        (G.map a.op).hom (G.map (Over.mkIdTerminal.from T).op (g i) * x) = (G.map b.op).hom ξ := by
    rw [emap, emap, (e _).injective.eq_iff]
    exact map_translate_eq_iff G a b (g i) x ξ
  have hrep := isRepresentable_of_isSheaf_over_of_isAffine Q hQ (fun _ : ι ↦ A) (fun i ↦ e _ (ζ i))
    (fun i _ _ a b h ↦ by
      rw [emap, emap, (e _).injective.eq_iff] at h
      simp only [ζ, map_inv_terminal_mul, mul_right_inj] at h
      exact hinj _ _ h)
    (fun i T _ x ↦ by
      obtain ⟨(x : G.obj (op T)), rfl⟩ := (e (op T)).surjective x
      obtain ⟨U, hU⟩ := hopen T (G.map (Over.mkIdTerminal.from T).op (g i) * x)
      exact ⟨U, fun W _ a ↦ (exists_congr (fun b ↦ transport a b x i)).trans (hU W a)⟩)
    (fun T _ x t ↦ by
      obtain ⟨x, rfl⟩ := (e (op T)).surjective x
      obtain ⟨g₀, b, hb⟩ := exists_translate_at_residuePoint G ξ hcov x t
      refine ⟨e _ g₀, _, T.fromSpecResidueFieldOver t, b,
        T.mem_range_fromSpecResidueFieldOver t, ?_⟩
      rw [emap, emap]
      apply congrArg (e _)
      simpa only [ζ, g, Equiv.symm_apply_apply] using hb)
  obtain ⟨Y, ⟨r⟩⟩ := hrep.has_representation
  exact r.ofShrink.isRepresentable

/-- If translates of a representable open chart cover field-valued points, each point of
any representing scheme lies in the image of an open immersion from that chart. Injectivity
and open inverse images need only hold for affine test schemes. -/
theorem exists_isOpenImmersion_of_translates {A Y : Over S} (ξ : G.obj (op A))
    (hinj : ∀ {T : Over S} [IsAffine T.left] (a b : T ⟶ A),
      (G.map a.op).hom ξ = (G.map b.op).hom ξ → a = b)
    (hopen : ∀ (T : Over S) [IsAffine T.left] (x : G.obj (op T)), ∃ U : T.left.Opens,
      ∀ (W : Over S) [IsAffine W.left] (a : W ⟶ T),
        (∃ b : W ⟶ A, (G.map a.op).hom x = (G.map b.op).hom ξ) ↔ Set.range a.left ⊆ U)
    (hcov : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S) (x : G.obj (op (Over.mk s))),
      ∃ (g : G.obj (op (Over.mk (𝟙 S)))) (b : Over.mk s ⟶ A),
        G.map (Over.mkIdTerminal.from (Over.mk s)).op g * x =
          (G.map b.op).hom ξ)
    (r : (G ⋙ CategoryTheory.forget GrpCat.{w}).RepresentableBy Y) (t : Y.left) :
    ∃ ψ : A ⟶ Y, IsOpenImmersion ψ.left ∧ t ∈ Set.range ψ.left := by
  let x : G.obj (op Y) := r.homEquiv (𝟙 Y)
  obtain ⟨g, b, hg⟩ := exists_translate_at_residuePoint G ξ hcov x t
  let ζ : G.obj (op A) := (G.map (Over.mkIdTerminal.from A).op g)⁻¹ * ξ
  let ψ : A ⟶ Y := r.homEquiv.symm ζ
  have hψ : IsOpenImmersion ψ.left := isOpenImmersion_of_chart r ζ
    (fun c d h ↦ by
      have hc : (G.map c.op).hom ζ = (G.map d.op).hom ζ := by
        simpa only [underlying_map_apply] using h
      simp only [ζ, map_inv_terminal_mul, mul_right_inj] at hc
      exact hinj c d hc)
    (fun T _ (y : G.obj (op T)) ↦ by
      obtain ⟨U, hU⟩ := hopen T (G.map (Over.mkIdTerminal.from T).op g * y)
      refine ⟨U, fun W _ a ↦ ?_⟩
      simpa only [underlying_map_apply] using
        (exists_congr (fun c ↦ map_translate_eq_iff G a c g y ξ)).trans (hU W a))
  refine ⟨ψ, hψ, ?_⟩
  have hb : b ≫ ψ = Y.fromSpecResidueFieldOver t := by
    apply r.homEquiv.injective
    rw [r.homEquiv_comp, Equiv.apply_symm_apply, r.homEquiv_eq, underlying_map_apply,
      underlying_map_apply]
    exact hg.symm
  apply Scheme.Hom.range_comp_subset_range b.left ψ.left
  rw [← Over.comp_left, hb]
  exact Y.mem_range_fromSpecResidueFieldOver t

end AlgebraicGeometry.Scheme.LocalRepresentability
