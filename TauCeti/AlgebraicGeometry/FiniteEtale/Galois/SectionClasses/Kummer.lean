/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Lifts
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses

/-!
# Galois sections and Kummer cocycles of finite étale homomorphisms

Let `φ : H ⟶ G` be a finite étale homomorphism of group schemes over a field `k`, and let `K` be a
separable closure of `k`. Take the identity `1 ∈ G(K)` as geometric base point `x` of `G_K`. The
geometric fibre of `φ` at `1` is the kernel of `φ` on `H(K)`, and right translations by elements of
the kernel are automorphisms of the cover `H_K` of `G_K`, so they commute with `π₁(G_K, x)`. Hence
the action of `π₁(G_K, x)` on `1 ∈ H(K)` is a homomorphism

`θ : π₁(G_K, x) →* ker (H(K) → G(K))`, `δ ↦ δ • 1`,

`TauCeti.FiniteEtaleScheme.kerPointsHom`. It is surjective if `H` is geometrically connected, and it
is equivariant for the Galois action on `H(K)` and the action on `π₁(G_K, x)` by conjugation through
the section `s₁` of the identity of `G(k)`.

The **Kummer cocycle** of a rational point `a` of `G` is `σ ↦ b⁻¹ * σ • b`, for a point `b ∈ H(K)`
with `φ(b) = a`. It is the image under `θ` of the difference cocycle `σ ↦ s_a(σ) * s₁(σ)⁻¹` of the
Galois sections `s_a` of `a` and `s₁` (`TauCeti.FiniteEtaleScheme.exists_coe_kerPointsHom_eq`): the
étale path from `a` to `1` which defines `s_a` carries `b` to `1`, and `σ • b` to `b⁻¹ * σ • b`.

For `φ` the multiplication by `n` on an abelian variety, or the `n`-th power map of the
multiplicative group, with `n` invertible in `k`, this is the comparison of section classes with
classical Kummer theory.

## References

* J. Stix, *On cuspidal sections of algebraic fundamental groups*, arXiv:0809.0017v1 (2008),
  Appendix B, Proposition 44.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory PreGaloisCategory
open scoped CategoryTheory.MonObj CategoryTheory.Over

universe u

namespace TauCeti.FiniteEtaleScheme

variable {k K : Type u} [Field k] [Field K] [IsSepClosed K] [Algebra k K]
  {G H : Over (Spec (.of k))}

section Monoid

variable [MonObj G] [MonObj H] (φ : H ⟶ G) [IsMonHom φ] [IsFinite φ.left] [Etale φ.left]

/-- **Étale paths of `G_K` commute with right translation by the kernel of `φ`.** Let `x` and `x'`
be geometric points of `G_K` over the points `P` and `P'` of `G(K)`. The bijection from the lifts of
`P` to the lifts of `P'` along `φ : H ⟶ G` which is given by an étale path of `G_K` from `x` to `x'`
commutes with right multiplication by every `t ∈ H(K)` with `φ(t) = 1`. -/
theorem liftsEquiv_mapFiberIso_fst_mul {P P' : Over.mk (Spec.algebraMap k K) ⟶ G}
    {x x' : Spec (.of K) ⟶ Limits.pullback G.hom (Spec.algebraMap k K)}
    (hx : x ≫ Limits.pullback.fst G.hom (Spec.algebraMap k K) = P.left)
    (hx₂ : x ≫ Limits.pullback.snd G.hom (Spec.algebraMap k K) = 𝟙 _)
    (hx' : x' ≫ Limits.pullback.fst G.hom (Spec.algebraMap k K) = P'.left)
    (hx₂' : x' ≫ Limits.pullback.snd G.hom (Spec.algebraMap k K) = 𝟙 _)
    (γ : fiber x ≅ fiber x') (Q : {Q : Over.mk (Spec.algebraMap k K) ⟶ H // Q ≫ φ = P})
    {t : Over.mk (Spec.algebraMap k K) ⟶ H} (ht : t ≫ φ = 1) :
    (liftsEquiv φ (mapFiberIso (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx hx' γ)
      ⟨Q.val * t, by rw [MonObj.mul_comp, ht, mul_one, Q.property]⟩).val =
        (liftsEquiv φ (mapFiberIso (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx hx' γ)
          Q).val * t := by
  let f := Limits.pullback.fst G.hom (Spec.algebraMap k K)
  let g := Limits.pullback.snd G.hom (Spec.algebraMap k K)
  -- The cover `H ×_G G_K` of `G_K`, as a scheme over `k`, with its projections to `H` and `Spec K`.
  let W : Over (Spec (.of k)) := Over.mk (Limits.pullback.fst φ.left f ≫ H.hom)
  let p₁ : W ⟶ H := Over.homMk (Limits.pullback.fst φ.left f)
  let p₂ : W ⟶ Over.mk (Spec.algebraMap k K) :=
    Over.homMk (Limits.pullback.snd φ.left f ≫ g) <| by
      change (_ ≫ g) ≫ Spec.algebraMap k K = Limits.pullback.fst φ.left f ≫ H.hom
      rw [Category.assoc, ← Limits.pullback.condition, ← Limits.pullback.condition_assoc, Over.w]
  -- A lift `Q` of the image `P` of `x` is the point `(Q, x)` of this cover.
  let l {z : Spec (.of K) ⟶ Limits.pullback G.hom (Spec.algebraMap k K)}
      (Q : Over.mk (Spec.algebraMap k K) ⟶ H) (h : Q.left ≫ φ.left = z ≫ f) :
      Over.mk (Spec.algebraMap k K) ⟶ W :=
    Over.homMk (Limits.pullback.lift Q.left z h) <| by
      change Limits.pullback.lift Q.left z h ≫ Limits.pullback.fst φ.left f ≫ H.hom = _
      rw [Limits.pullback.lift_fst_assoc]
      exact Over.w Q
  have hl {z : Spec (.of K) ⟶ Limits.pullback G.hom (Spec.algebraMap k K)}
      (hz : z ≫ g = 𝟙 _) (Q : Over.mk (Spec.algebraMap k K) ⟶ H) (h : Q.left ≫ φ.left = z ≫ f) :
      l Q h ≫ (p₁ * (p₂ ≫ t)) = Q * t := by
    have h₁ : l Q h ≫ p₁ = Q := Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _)
    have h₂ : l Q h ≫ p₂ = 𝟙 _ := Over.OverMorphism.ext <|
      (Limits.pullback.lift_snd_assoc _ _ _ _).trans hz
    rw [MonObj.comp_mul, h₁, reassoc_of% h₂]
  have hu : (p₁ * (p₂ ≫ t)) ≫ φ = p₁ ≫ φ := by
    rw [MonObj.mul_comp, Category.assoc, ht, MonObj.comp_one, mul_one]
  refine Over.OverMorphism.ext ?_
  refine (liftsEquiv_mapFiberIso_lift_comp φ f (p₁ * (p₂ ≫ t)).left
    ((congrArg Over.Hom.left hu).trans Limits.pullback.condition) hx hx' γ Q _
    (congrArg Over.Hom.left (hl hx₂ Q.val _)).symm).trans ?_
  exact congrArg Over.Hom.left (hl hx₂' _ _)

end Monoid

section Group

variable [GrpObj G] [GrpObj H]
  {x : Spec (.of K) ⟶ Limits.pullback G.hom (Spec.algebraMap k K)}
  (hx : x ≫ Limits.pullback.fst G.hom (Spec.algebraMap k K) =
    (1 : Over.mk (Spec.algebraMap k K) ⟶ G).left)
  (hx₂ : x ≫ Limits.pullback.snd G.hom (Spec.algebraMap k K) = 𝟙 _)

section Hom

variable (φ : H ⟶ G) [IsMonHom φ] [IsFinite φ.left] [Etale φ.left]

include hx₂ in
/-- A loop `δ` of `G_K` acts on the kernel of `φ` by left multiplication with `δ • 1`. -/
private theorem liftsEquiv_mapAutFiber_fst_eq_one_mul (δ : Aut (fiber x))
    (Q : {Q : Over.mk (Spec.algebraMap k K) ⟶ H // Q ≫ φ = 1}) :
    (liftsEquiv φ (mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ).asIso
      Q).val = (liftsEquiv φ
        (mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ).asIso
          ⟨1, MonObj.one_comp φ⟩).val * Q.val := by
  have h := liftsEquiv_mapFiberIso_fst_mul φ hx hx₂ hx hx₂ δ.asIso ⟨1, MonObj.one_comp φ⟩ Q.property
  rw [← mapAutFiber_apply_asIso] at h
  exact (congrArg (fun R ↦ (liftsEquiv φ
    (mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ).asIso R).val)
      (Subtype.ext (one_mul Q.val).symm)).trans h

/-- **The homomorphism from the geometric fundamental group to the kernel of a finite étale
homomorphism** `φ : H ⟶ G`: a loop `δ` of `G_K` at the identity goes to the point `δ • 1` of the
geometric fibre of `φ` at the identity, which is the kernel of `φ` on `H(K)`. -/
noncomputable def kerPointsHom :
    Aut (fiber x) →* (IsMonHom.monoidHom φ (Over.mk (Spec.algebraMap k K))).ker :=
  (MonoidHom.mk' (fun δ ↦ (liftsEquiv φ
    (mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ).asIso
      ⟨1, MonObj.one_comp φ⟩).val) fun δ δ' ↦ by
    rw [map_mul, Aut.mul_asIso, liftsEquiv_trans]
    exact liftsEquiv_mapAutFiber_fst_eq_one_mul hx hx₂ φ δ _).codRestrict _
      fun δ ↦ (liftsEquiv φ
        (mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ).asIso
          ⟨1, MonObj.one_comp φ⟩).property

/-- The value of `kerPointsHom` at `δ` is the action of `δ` on the lift `1 ∈ H(K)` of the identity
of `G(K)`. -/
theorem coe_kerPointsHom (δ : Aut (fiber x)) :
    (kerPointsHom hx hx₂ φ δ).val = (liftsEquiv φ
      (mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ).asIso
        ⟨1, MonObj.one_comp φ⟩).val :=
  (rfl)

/-- A loop `δ` of `G_K` acts on the kernel of `φ` by left multiplication with `kerPointsHom δ`. -/
theorem liftsEquiv_mapAutFiber_fst_eq_mul (δ : Aut (fiber x))
    (Q : {Q : Over.mk (Spec.algebraMap k K) ⟶ H // Q ≫ φ = 1}) :
    (liftsEquiv φ (mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ).asIso
      Q).val = (kerPointsHom hx hx₂ φ δ).val * Q.val := by
  rw [coe_kerPointsHom]
  exact liftsEquiv_mapAutFiber_fst_eq_one_mul hx hx₂ φ δ Q

/-- The homomorphism `kerPointsHom` is locally constant. -/
theorem isLocallyConstant_kerPointsHom : IsLocallyConstant (kerPointsHom hx hx₂ φ) :=
  (isLocallyConstant_liftsEquiv φ ⟨1, MonObj.one_comp φ⟩).comp_continuous
    (mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx).continuous

/-- **The homomorphism `kerPointsHom` is surjective** if `G` and `H` are geometrically connected:
the fundamental group of `G_K` acts transitively on the geometric fibre of the connected cover
`H_K`. -/
theorem kerPointsHom_surjective [ConnectedSpace ↥(Limits.pullback G.hom (Spec.algebraMap k K))]
    [ConnectedSpace ↥(Limits.pullback H.hom (Spec.algebraMap k K))] :
    Function.Surjective (kerPointsHom hx hx₂ φ) := by
  let e : Limits.pullback φ.left (Limits.pullback.fst G.hom (Spec.algebraMap k K)) ≅
      Limits.pullback H.hom (Spec.algebraMap k K) :=
    Limits.pullbackRightPullbackFstIso G.hom (Spec.algebraMap k K) φ.left ≪≫
      Limits.pullback.congrHom (Over.w φ) rfl
  have : ConnectedSpace ↥(Limits.pullback φ.left
      (Limits.pullback.fst G.hom (Spec.algebraMap k K))) :=
    e.inv.surjective.connectedSpace (Scheme.Hom.continuous _)
  intro t
  obtain ⟨δ, hδ⟩ := exists_liftsEquiv_mapAutFiber_eq φ
    (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx ⟨1, MonObj.one_comp φ⟩ ⟨t.val, t.property⟩
  exact ⟨δ, Subtype.ext (congrArg Subtype.val hδ)⟩

end Hom

/-- **Naturality in the cover.** For homomorphisms `ψ : H' ⟶ H` and `φ : H ⟶ G`, the map induced by
`ψ` from the kernel of `ψ ≫ φ` to the kernel of `φ` is compatible with `kerPointsHom`. -/
theorem kerPointsHom_comp {H' : Over (Spec (.of k))} [GrpObj H'] (φ : H ⟶ G) [IsMonHom φ]
    [IsFinite φ.left] [Etale φ.left] (ψ : H' ⟶ H) [IsMonHom ψ] [IsFinite (ψ ≫ φ).left]
    [Etale (ψ ≫ φ).left] (δ : Aut (fiber x)) :
    (kerPointsHom hx hx₂ (ψ ≫ φ) δ).val ≫ ψ = (kerPointsHom hx hx₂ φ δ).val := by
  rw [coe_kerPointsHom, coe_kerPointsHom, liftsEquiv_comp]
  simp only [MonObj.one_comp]

section Galois

variable [IsGalois k K] (φ : H ⟶ G) [IsMonHom φ] [IsFinite φ.left] [Etale φ.left]
  {e : Spec (.of k) ⟶ G.left}
  (he : Spec.algebraMap k K ≫ e = (1 : Over.mk (Spec.algebraMap k K) ⟶ G).left)

/-- **Equivariance of `kerPointsHom`.** Let `s₁ : Gal(K/k) → π₁(G, 1)` be the homomorphism given by
the identity `e` of `G(k)`. If `δ'` is the conjugate of a loop `δ` of `G_K` by `s₁ σ`, then
`kerPointsHom δ' = σ • kerPointsHom δ`. -/
theorem coe_kerPointsHom_eq_smul (σ : Gal(K/k)) {δ δ' : Aut (fiber x)}
    (h : mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ' =
      mapAutFiber e he (toAut (fiber (Spec.algebraMap k K)) _ σ) *
        mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ *
          (mapAutFiber e he (toAut (fiber (Spec.algebraMap k K)) _ σ))⁻¹) :
    (kerPointsHom hx hx₂ φ δ').val = σ • (kerPointsHom hx hx₂ φ δ).val := by
  have h₁ : (liftsEquiv φ (mapAutFiber e he (toAut (fiber (Spec.algebraMap k K)) _ σ)).asIso).symm
      ⟨1, MonObj.one_comp φ⟩ = ⟨1, MonObj.one_comp φ⟩ :=
    (Equiv.symm_apply_eq _).2 <| Subtype.ext <| by
      rw [liftsEquiv_mapAutFiber_toAut, smul_one]
  rw [coe_kerPointsHom, h, Aut.mul_asIso, liftsEquiv_trans, Aut.inv_asIso, liftsEquiv_symm, h₁,
    Aut.mul_asIso, liftsEquiv_trans, liftsEquiv_mapAutFiber_toAut, coe_kerPointsHom]

/-- **The difference of two Galois sections is a Kummer cocycle.** Let `a` be a rational point of
`G` and `s_a` its Galois section, for an étale path `γ` of `G_K` from `a` to the identity, and let
`s₁` be the section given by the identity `e` of `G(k)`. There is a point `b ∈ H(K)` with `φ(b) = a`
such that the homomorphism `kerPointsHom` from `π₁(G_K, 1)` to the kernel of `φ` sends
`s_a(σ) * s₁(σ)⁻¹` to `b⁻¹ * σ • b`, for every `σ ∈ Gal(K/k)`. -/
theorem exists_coe_kerPointsHom_eq (a : Spec (.of k) ⟶ G.left) (ha : a ≫ G.hom = 𝟙 _)
    {P : Over.mk (Spec.algebraMap k K) ⟶ G} (hP : Spec.algebraMap k K ≫ a = P.left)
    (γ : fiber (Limits.pullbackSection G.hom (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    ∃ b : Over.mk (Spec.algebraMap k K) ⟶ H, b ≫ φ = P ∧
      ∀ (σ : Gal(K/k)) (δ : Aut (fiber x)),
        mapAutFiber (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hx δ =
          rationalPointSection G.hom (Spec.algebraMap k K) a ha hx
            (Over.w (1 : Over.mk (Spec.algebraMap k K) ⟶ G)) γ
              (toAut (fiber (Spec.algebraMap k K)) _ σ) *
            (mapAutFiber e he (toAut (fiber (Spec.algebraMap k K)) _ σ))⁻¹ →
        (kerPointsHom hx hx₂ φ δ).val = b⁻¹ * σ • b := by
  have hP' := (Limits.pullbackSection_fst G.hom (Spec.algebraMap k K)
    (Spec.algebraMap k K ≫ a) (by rw [Category.assoc, ha, Category.comp_id])).trans hP
  -- The path `γ`, as a path in `G` from `P` to `1`, and the lift `b` of `P` that it carries to `1`.
  let γ' := mapFiberIso (Limits.pullback.fst G.hom (Spec.algebraMap k K)) hP' hx γ
  let b := (liftsEquiv φ γ').symm ⟨1, MonObj.one_comp φ⟩
  refine ⟨b.val, b.property, fun σ δ h ↦ ?_⟩
  have h₁ : (liftsEquiv φ (mapAutFiber e he (toAut (fiber (Spec.algebraMap k K)) _ σ)).asIso).symm
      ⟨1, MonObj.one_comp φ⟩ = ⟨1, MonObj.one_comp φ⟩ :=
    (Equiv.symm_apply_eq _).2 <| Subtype.ext <| by
      rw [liftsEquiv_mapAutFiber_toAut, smul_one]
  -- The element `b⁻¹ * σ • b` lies in the kernel of `φ`, as `P` is a rational point.
  have hσ : (liftsEquiv φ (mapAutFiber a hP (toAut (fiber (Spec.algebraMap k K)) _ σ)).asIso
      b).val = b.val * (b.val⁻¹ * σ • b.val) := by
    rw [liftsEquiv_mapAutFiber_toAut, mul_inv_cancel_left]
  have hker : (b.val⁻¹ * σ • b.val) ≫ φ = 1 := by
    have := (liftsEquiv φ (mapAutFiber a hP (toAut (fiber (Spec.algebraMap k K)) _ σ)).asIso
      b).property
    rw [hσ, MonObj.mul_comp, b.property] at this
    exact mul_eq_left.1 this
  rw [coe_kerPointsHom, h, Aut.mul_asIso, liftsEquiv_trans, Aut.inv_asIso, liftsEquiv_symm, h₁,
    rationalPointSection_apply G.hom _ a ha hx _ hx₂ hP, Iso.conjAut_apply, liftsEquiv_trans,
    liftsEquiv_trans, liftsEquiv_symm]
  refine (congrArg (fun Q ↦ (liftsEquiv φ γ' Q).val) (Subtype.ext (a2 := ⟨b.val * (b.val⁻¹ *
    σ • b.val), by rw [MonObj.mul_comp, hker, mul_one, b.property]⟩) hσ)).trans ?_
  rw [liftsEquiv_mapFiberIso_fst_mul φ hP' (Limits.pullbackSection_snd _ _ _ _) hx hx₂ γ b hker,
    Equiv.apply_symm_apply, one_mul]

end Galois

end Group

end TauCeti.FiniteEtaleScheme
