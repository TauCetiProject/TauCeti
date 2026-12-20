/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Relative

/-!
# Classes with local coefficients living over the fundamental class of a base with boundary

Let `p : E → M` be a map to a manifold `M` with boundary `∂M`, for instance the projection of a
fibration, and let `K` be a local coefficient system on `E`. Barraud, Damian, Humilière and Oancea
say that a class `α ∈ Hₖ(E, ∂E)`, `∂E = p⁻¹(∂M)`, **lives over the fundamental class** of `M` if its
image under the shriek map of the inclusion of an interior point `b` is nonzero (their
Definition 2.3 and Example 2.4). Over a base which is not orientable this only makes sense with the
coefficients `K = p*or_M` pulled back from the orientation local system of the base, since such a
base has a fundamental class only in `Hₙ(M, ∂M; or_M)`. This file gives the notion with arbitrary
local coefficients, combining the twisted notion for a closed base
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`) with the untwisted one for a base with
boundary (`TauCeti.LivesOverFundamentalClassRel`).

The interior of the base is any subset `U` of `M`, and `Hₖ(E, ∂E; K)` is the relative twisted
homology `Hₖ(E, E ∖ p⁻¹(U); K)`, written `K.twistedLocalHomology (p ⁻¹' U) k` as for local
homology. A class `α` of it **lives over the fundamental class at `b ∈ U`, relative to `U`**
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel`) if its restriction
`Hₖ(E, E ∖ p⁻¹(U); K) → Hₖ(E, E ∖ p⁻¹(b); K)`
(`TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction`) is nonzero.

* **The closed case.** The image in `Hₖ(E, E ∖ p⁻¹(U); K)` of a class `α ∈ Hₖ(E; K)` lives over the
  fundamental class relative to `U` exactly when `α` lives over the fundamental class
  (`TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_twistedHomologyπ_iff`). Shrinking
  the interior does not change the notion
  (`livesOverFundamentalClassRel_twistedHomologyComplRestriction_iff`, in the namespace
  `TauCeti.LocalCoefficientSystem`).
* **Change of coefficients.** If the image of `α` under a morphism of local systems lives over the
  fundamental class, so does `α`
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel.of_twistedHomologyCoefficientMap`),
  and an isomorphism of local systems preserves and reflects living over the fundamental class
  (`livesOverFundamentalClassRel_twistedHomologyCoefficientMap_iff`, in the namespace
  `TauCeti.LocalCoefficientSystem`).
* **Maps over the base.** For `σ : E ⟶ E'` with `p' ∘ σ = p`, if the image of
  `α ∈ Hₖ(E, E ∖ p⁻¹(U); σ*K')` in `Hₖ(E', E' ∖ p'⁻¹(U); K')`
  (`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap`) lives over the fundamental class, so
  does `α`
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel.of_twistedLocalHomologyMap`);
  in particular `α` does when its image in the base does
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel.of_twistedLocalHomologyMap_proj`).
  For a system `K' = p'*L` pulled back from the base, the converse holds when `σ` has a left
  inverse over `B` up to a homotopy through maps over `B`
  (`livesOverFundamentalClassRel_twistedLocalHomologyMap_iff_of_homotopicWith`, in the namespace
  `TauCeti.LocalCoefficientSystem`), in particular for a fibre homotopy equivalence
  (`TauCeti.FiberHomotopyEquiv.livesOverFundamentalClassRel_twistedLocalHomologyMap_iff`): such a
  homotopy is a homotopy of maps of pairs, and transport along it in `p*L` is trivial.
* **Constant coefficients.** For a constant system with fibre `N`, twisted homology is ordinary
  homology with coefficients in `N`, and under this identification the notion is the untwisted
  `TauCeti.LivesOverFundamentalClassRel`
  (`TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_constantFunctor_iff`).

The hypotheses of Theorems L and M of Barraud–Damian–Humilière–Oancea concern classes of
`H_*(W, ∂W)` living over the fundamental class of a domain `W`; when `W` is not orientable they are
classes of this twisted form.

## Main definitions

* `TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel`: a class of
  `Hₖ(E, E ∖ p⁻¹(U); K)` lives over the fundamental class at `b ∈ U`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Example 2.4).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, homology with local coefficients and the orientation local system.
-/

public section

noncomputable section

open CategoryTheory Set

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {E : TopCat.{v}} {M : Type*}

section LivesOverRel

variable (K : LocalCoefficientSystem.{u, v, max v w} R E)

/-- A class `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` with coefficients in a local system `K` **lives over the
fundamental class** of `M` at a point `b` of `U`, relative to `U`, for a map `p : E → M`, if its
restriction `Hₖ(E, E ∖ p⁻¹(U); K) → Hₖ(E, E ∖ p⁻¹(b); K)` to the fibre over `b` is nonzero.

For a manifold `M` with boundary `∂M` and interior `U = M ∖ ∂M`, the source is `Hₖ(E, ∂E; K)` with
`∂E = p⁻¹(∂M)`. With `K` the pullback of the orientation local system of the base, this is
Definition 2.3 of Barraud–Damian–Humilière–Oancea for a base with boundary which need not be
orientable. For `α` coming from `Hₖ(E; K)` it is
`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_twistedHomologyπ_iff`), and for a
constant system it is `TauCeti.LivesOverFundamentalClassRel`
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_constantFunctor_iff`). -/
def LivesOverFundamentalClassRel (p : E → M) {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : K.twistedLocalHomology (p ⁻¹' U) k) : Prop :=
  (K.twistedHomologyComplRestriction (preimage_mono (singleton_subset_iff.2 hb)) k).hom α ≠ 0

theorem livesOverFundamentalClassRel_iff (p : E → M) {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K.LivesOverFundamentalClassRel p hb α ↔
      (K.twistedHomologyComplRestriction (preimage_mono (singleton_subset_iff.2 hb)) k).hom α ≠
        0 :=
  Iff.rfl

/-- The zero class does not live over the fundamental class. -/
@[simp]
theorem not_livesOverFundamentalClassRel_zero (p : E → M) {U : Set M} {b : M} (hb : b ∈ U)
    (k : ℕ) : ¬K.LivesOverFundamentalClassRel p hb (0 : K.twistedLocalHomology (p ⁻¹' U) k) :=
  fun h ↦ h (map_zero _)

variable {K} in
/-- A class lives over the fundamental class at `b` if one of its scalar multiples does. -/
theorem LivesOverFundamentalClassRel.of_smul {p : E → M} {U : Set M} {b : M} {hb : b ∈ U} {k : ℕ}
    {α : K.twistedLocalHomology (p ⁻¹' U) k} (c : R)
    (h : K.LivesOverFundamentalClassRel p hb (c • α)) : K.LivesOverFundamentalClassRel p hb α :=
  fun h' ↦ h (by rw [map_smul, h', smul_zero])

/-- **The closed case.** The image of a class `α ∈ Hₖ(E; K)` in `Hₖ(E, E ∖ p⁻¹(U); K)` lives over
the fundamental class at `b ∈ U` relative to `U` exactly when `α` lives over the fundamental class
at `b`: restricting the image of `α` to the fibre over `b` is localizing `α` at that fibre. -/
@[simp]
theorem livesOverFundamentalClassRel_twistedHomologyπ_iff (p : E → M) {U : Set M} {b : M}
    (hb : b ∈ U) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClassRel p hb
        (((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyπ K k).hom α) ↔
      K.LivesOverFundamentalClass p b α := by
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClass_iff, ← ModuleCat.comp_apply,
    twistedHomologyπ_comp_twistedHomologyComplRestriction]

/-- **Living over the fundamental class does not depend on the interior.** For `V ⊆ U` and
`b ∈ V`, the restriction of `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` to `Hₖ(E, E ∖ p⁻¹(V); K)` lives over the
fundamental class at `b` relative to `V` exactly when `α` does relative to `U`. -/
@[simp]
theorem livesOverFundamentalClassRel_twistedHomologyComplRestriction_iff (p : E → M)
    {U V : Set M} (hVU : V ⊆ U) {b : M} (hb : b ∈ V) {k : ℕ}
    (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K.LivesOverFundamentalClassRel p hb
        ((K.twistedHomologyComplRestriction (preimage_mono hVU) k).hom α) ↔
      K.LivesOverFundamentalClassRel p (hVU hb) α := by
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClassRel_iff, ← ModuleCat.comp_apply,
    twistedHomologyComplRestriction_comp]

variable {K} in
/-- **Classes living over the fundamental class pull back along morphisms of coefficients.** If
the image of `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` under a morphism `η : K ⟶ K'` of local systems lives over
the fundamental class at `b`, then so does `α`. -/
theorem LivesOverFundamentalClassRel.of_twistedHomologyCoefficientMap
    {K' : LocalCoefficientSystem.{u, v, max v w} R E} (η : K ⟶ K') {p : E → M} {U : Set M}
    {b : M} {hb : b ∈ U} {k : ℕ} {α : K.twistedLocalHomology (p ⁻¹' U) k}
    (h : K'.LivesOverFundamentalClassRel p hb
      (((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyCoefficientMap η k).hom α)) :
    K.LivesOverFundamentalClassRel p hb α := by
  intro h'
  apply h
  rw [← ModuleCat.comp_apply, ← twistedHomologyComplRestriction_naturality_coefficient,
    ModuleCat.comp_apply, h', map_zero]

variable {K} in
/-- **Living over the fundamental class is invariant under isomorphisms of coefficients**: for an
isomorphism `e : K ≅ K'` of local systems on `E`, the image of `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` under `e`
lives over the fundamental class at `b` exactly when `α` does. -/
theorem livesOverFundamentalClassRel_twistedHomologyCoefficientMap_iff
    {K' : LocalCoefficientSystem.{u, v, max v w} R E} (e : K ≅ K') {p : E → M} {U : Set M}
    {b : M} (hb : b ∈ U) {k : ℕ} (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K'.LivesOverFundamentalClassRel p hb
        (((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyCoefficientMap e.hom k).hom α) ↔
      K.LivesOverFundamentalClassRel p hb α := by
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClassRel_iff, ← ModuleCat.comp_apply,
    ← twistedHomologyComplRestriction_naturality_coefficient, ModuleCat.comp_apply]
  rw [← TopPair.twistedHomologyCoefficientIso_hom]
  exact not_congr ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientIso e
    k).toLinearEquiv.map_eq_zero_iff

/-- **Classes living over the fundamental class pull back along maps over the base.** If
`σ : E ⟶ E'` satisfies `p' ∘ σ = p`, `K'` is a local system on `E'` and the image
`σ_* α ∈ Hₖ(E', E' ∖ p'⁻¹(U); K')` lives over the fundamental class at `b` for `p'`, then
`α ∈ Hₖ(E, E ∖ p⁻¹(U); σ*K')` lives over the fundamental class at `b` for `p`. -/
theorem LivesOverFundamentalClassRel.of_twistedLocalHomologyMap {E' : TopCat.{v}} (σ : E ⟶ E')
    {p : E → M} {p' : E' → M} (h : p' ∘ σ = p) {U : Set M} {b : M} {hb : b ∈ U}
    {K' : LocalCoefficientSystem.{u, v, max v w} R E'} {k : ℕ}
    {α : ((pullback σ.hom).obj K').twistedLocalHomology (p ⁻¹' U) k}
    (hα : K'.LivesOverFundamentalClassRel p' hb
      ((K'.twistedLocalHomologyMap σ (by rw [← preimage_comp, h]) k).hom α)) :
    ((pullback σ.hom).obj K').LivesOverFundamentalClassRel p hb α := by
  intro h'
  apply hα
  have hb' : σ ⁻¹' (p' ⁻¹' {b}) ⊆ p ⁻¹' {b} := by rw [← preimage_comp, h]
  rw [← ModuleCat.comp_apply, twistedLocalHomologyMap_comp_twistedHomologyComplRestriction,
    ← twistedHomologyComplRestriction_comp_twistedLocalHomologyMap K' σ
      (preimage_mono (singleton_subset_iff.2 hb)) hb', ModuleCat.comp_apply, h', map_zero]

/-- **Detection on the base.** For `p : E ⟶ B` and a local system `L` on `B`, a class
`α ∈ Hₖ(E, E ∖ p⁻¹(U); p*L)` lives over the fundamental class at `b ∈ U` as soon as its image
`p_* α ∈ Hₖ(B, B ∖ U; L)` lives over the fundamental class at `b` for the identity of `B`. -/
theorem LivesOverFundamentalClassRel.of_twistedLocalHomologyMap_proj {B : TopCat.{v}} (p : E ⟶ B)
    {U : Set B} {b : B} {hb : b ∈ U} {L : LocalCoefficientSystem.{u, v, max v w} R B} {k : ℕ}
    {α : ((pullback p.hom).obj L).twistedLocalHomology (p ⁻¹' U) k}
    (hα : L.LivesOverFundamentalClassRel id hb ((L.twistedLocalHomologyMap p subset_rfl k).hom α)) :
    ((pullback p.hom).obj L).LivesOverFundamentalClassRel p hb α :=
  .of_twistedLocalHomologyMap p (Function.id_comp _) hα

/-- Transport in a local system along a path whose points all lie at its start is the
identification of the fibres at its two ends. -/
private theorem map_mk_eq_eqToHom {B : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R B)
    {a c : B} (γ : Path a c) (hγ : ∀ t, γ t = γ 0) :
    L.map (⟦γ⟧ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk c) =
      eqToHom (congrArg (fun z ↦ L.obj (FundamentalGroupoid.mk z))
        (γ.source.symm.trans ((hγ 1).symm.trans γ.target))) := by
  obtain rfl : a = c := γ.source.symm.trans ((hγ 1).symm.trans γ.target)
  obtain rfl : γ = Path.refl a := Path.ext (funext fun t ↦ (hγ t).trans γ.source)
  exact (L.map_id _).trans (eqToHom_refl _ _).symm

/-- A homotopy through maps over `B` keeps the complement of `p⁻¹(U)` inside itself. -/
private theorem mapsTo_compl_preimage_homotopyWith {B : TopCat.{v}} {p : E ⟶ B} {f : C(E, E)}
    (H : f.HomotopyWith (ContinuousMap.id E) fun f ↦ p.hom.comp f = p.hom) (U : Set B)
    (t : unitInterval) : MapsTo (fun x ↦ H (t, x)) (p ⁻¹' U)ᶜ (p ⁻¹' U)ᶜ :=
  fun x hx h ↦ hx (by rwa [mem_preimage, ← apply_homotopyWith H t x])

/-- A homotopy from `σ ≫ τ` to the identity through maps over `B`, as a homotopy of maps of pairs
of `(E, E ∖ p⁻¹(U))`. -/
private def complPreimagePairHomotopy {E' B : TopCat.{v}} {p : E ⟶ B} {σ : E ⟶ E'} {τ : E' ⟶ E}
    (H : (τ.hom.comp σ.hom).HomotopyWith (ContinuousMap.id E) fun f ↦ p.hom.comp f = p.hom)
    (U : Set B) (hστU : MapsTo (σ ≫ τ) (p ⁻¹' U)ᶜ (p ⁻¹' U)ᶜ)
    (h₁ : MapsTo (𝟙 E : E ⟶ E) (p ⁻¹' U)ᶜ (p ⁻¹' U)ᶜ) :
    TopPair.Homotopy (TopPair.ofSubsetMap (σ ≫ τ) hστU) (TopPair.ofSubsetMap (𝟙 E) h₁) where
  fst := H.toHomotopy.cast (by rw [TopPair.ofSubsetMap_fst]; rfl)
    (by rw [TopPair.ofSubsetMap_fst]; rfl)
  snd :=
    { toFun q := ⟨H (q.1, q.2.val), mapsTo_compl_preimage_homotopyWith H U q.1 q.2.property⟩
      continuous_toFun := by fun_prop
      map_zero_left x := Subtype.ext ((H.apply_zero x.val).trans
        (TopPair.ofSubsetMap_snd_apply _ hστU x).symm)
      map_one_left x := Subtype.ext ((H.apply_one x.val).trans
        (TopPair.ofSubsetMap_snd_apply _ h₁ x).symm) }
  w := by
    ext q
    rfl

/-- For maps `σ : E ⟶ E'` and `τ : E' ⟶ E` over `B` such that `τ ∘ σ` is homotopic to the identity
through maps over `B`, the map `σ_*` on `Hₖ(E, E ∖ p⁻¹(U); σ*(p'*L))`, followed by the
identification of `p'*L` with its pullback along `τ ≫ σ` and by `τ_*`, is the identity. -/
private theorem twistedLocalHomologyMap_comp_twistedLocalHomologyMap_eq_id {E' B : TopCat.{v}}
    {p : E ⟶ B} {p' : E' ⟶ B} (L : LocalCoefficientSystem.{u, v, max v w} R B) {σ : E ⟶ E'}
    (hσ : ⇑p' ∘ ⇑σ = ⇑p) {τ : E' ⟶ E}
    (H : (τ.hom.comp σ.hom).HomotopyWith (ContinuousMap.id E) fun f ↦ p.hom.comp f = p.hom)
    {U : Set B} (hσU : σ ⁻¹' (p' ⁻¹' U) ⊆ p ⁻¹' U) (hτU : τ ⁻¹' (p ⁻¹' U) ⊆ p' ⁻¹' U)
    (eK : (pullback p'.hom).obj L =
      (pullback τ.hom).obj ((pullback σ.hom).obj ((pullback p'.hom).obj L))) (k : ℕ) :
    ((pullback p'.hom).obj L).twistedLocalHomologyMap σ hσU k ≫
        (TopPair.ofSubset ((p' ⁻¹' U)ᶜ : Set E')).twistedHomologyCoefficientMap (eqToHom eK) k ≫
          ((pullback σ.hom).obj ((pullback p'.hom).obj L)).twistedLocalHomologyMap τ hτU k =
      𝟙 _ := by
  let M := (pullback σ.hom).obj ((pullback p'.hom).obj L)
  have hστU : MapsTo (σ ≫ τ) (p ⁻¹' U)ᶜ (p ⁻¹' U)ᶜ := fun x hx ↦
    (H.apply_zero x).symm ▸ mapsTo_compl_preimage_homotopyWith H U 0 hx
  have h₁ : MapsTo (𝟙 E : E ⟶ E) (p ⁻¹' U)ᶜ (p ⁻¹' U)ᶜ := fun _ hx ↦ hx
  let Hp := complPreimagePairHomotopy H U hστU h₁
  have hfst (q : unitInterval × E) : Hp.fst q = H q := rfl
  have eM : M = (pullback (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 E) h₁)).hom).obj M := by
    rw [TopPair.ofSubsetMap_fst]
    exact (pullback_obj_id E M).symm
  -- Write `τ_* ∘ σ_*` as `(σ ≫ τ)_*`, and that as the transport along the homotopy followed by the
  -- map of the identity.
  rw [twistedLocalHomologyMap_naturality_assoc, twistedLocalHomologyMap_comp,
    twistedLocalHomologyMap_def, TopPair.twistedHomologyMap_congr M
      (f' := TopPair.ofSubsetMap (σ ≫ τ) hστU) (by rw [TopPair.ofSubsetMap_fst]; rfl) k,
    TopPair.Homotopy.twistedHomologyMap_eq_comp Hp M k,
    ← TopPair.twistedHomologyCoefficientMap_comp_assoc]
  -- The coefficient systems of these maps agree with the expected ones only up to unfolding the
  -- ambient components of the maps of pairs, so the remaining compositions are merged by `erw`.
  erw [← TopPair.twistedHomologyCoefficientMap_comp_assoc,
    ← TopPair.twistedHomologyCoefficientMap_comp_assoc]
  refine (congrArg (fun Φ ↦ (TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyCoefficientMap
    Φ k ≫ TopPair.twistedHomologyMap (TopPair.ofSubsetMap (𝟙 E) h₁) M k)
    (?_ : _ = eqToHom eM)).trans ?_
  · -- Transport along the homotopy in `M`, a system pulled back from `B`, is trivial: the
    -- homotopy traces the path `t ↦ p' (σ (H (t, x)))`, which stays at `p x`.
    ext x : 2
    have hγ (t : unitInterval) :
        ((Hp.fst.evalAt x.as).map σ.hom.continuous).map p'.hom.continuous t =
          ((Hp.fst.evalAt x.as).map σ.hom.continuous).map p'.hom.continuous 0 := by
      -- The points of the path are those of the homotopy, by definition of `Path.map` and
      -- `ContinuousMap.Homotopy.evalAt`.
      change p' (σ (Hp.fst (t, x.as))) = p' (σ (Hp.fst (0, x.as)))
      rw [hfst, hfst]
      exact (congrArg (· (H (t, x.as))) hσ).trans ((apply_homotopyWith H t x.as).trans
        ((apply_homotopyWith H 0 x.as).symm.trans (congrArg (· (H (0, x.as))) hσ).symm))
    -- As above, the components of the composite are taken by `erw`; transport in `M` is transport
    -- in `L` along the image of the path in `B`.
    erw [eqToHom_map, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      pullbackHomotopyIso_hom_app_app]
    erw [map_mk_eq_eqToHom L
        (((Hp.fst.evalAt x.as).map σ.hom.continuous).map p'.hom.continuous) hγ]
    erw [eqToHom_app, eqToHom_app, eqToHom_app, eqToHom_app, eqToHom_trans, eqToHom_trans,
      eqToHom_trans]
  · rw [TopPair.twistedHomologyCoefficientMap_comp_twistedHomologyMap_of_eq_id _
      (TopPair.ofSubsetMap_id h₁) eM rfl k, eqToHom_refl, TopPair.twistedHomologyCoefficientMap_id]

/-- **Maps over the base with a left inverse up to fibrewise homotopy preserve and reflect classes
living over the fundamental class, relative to the interior, with pulled-back coefficients.** Let
`σ : E ⟶ E'` and `τ : E' ⟶ E` be maps over `B`, with `σ ≫ p' = p` and `τ ≫ p = p'`, such that
`τ ∘ σ` is homotopic to the identity of `E` through maps over `B`, and let `L` be a local system on
`B`. Then the image of `α ∈ Hₖ(E, E ∖ p⁻¹(U); σ*(p'*L))` in `Hₖ(E', E' ∖ p'⁻¹(U); p'*L)` lives over
the fundamental class at `b ∈ U` for `p'` exactly when `α` lives over the fundamental class at `b`
for `p`. -/
theorem livesOverFundamentalClassRel_twistedLocalHomologyMap_iff_of_homotopicWith
    {E' B : TopCat.{v}} {p : E ⟶ B} {p' : E' ⟶ B} (L : LocalCoefficientSystem.{u, v, max v w} R B)
    (σ : E ⟶ E') (hσ : σ ≫ p' = p) (τ : E' ⟶ E) (hτ : τ ≫ p = p')
    (hστ : (τ.hom.comp σ.hom).HomotopicWith (ContinuousMap.id E) fun f ↦ p.hom.comp f = p.hom)
    {U : Set B} {b : B} (hb : b ∈ U) {k : ℕ}
    (α : ((pullback σ.hom).obj ((pullback p'.hom).obj L)).twistedLocalHomology (p ⁻¹' U) k) :
    ((pullback p'.hom).obj L).LivesOverFundamentalClassRel p' hb
        ((((pullback p'.hom).obj L).twistedLocalHomologyMap σ
          (by rw [← preimage_comp, ← TopCat.coe_comp, hσ]) k).hom α) ↔
      ((pullback σ.hom).obj ((pullback p'.hom).obj L)).LivesOverFundamentalClassRel p hb α := by
  have hσ' : ⇑p' ∘ ⇑σ = ⇑p := congrArg (fun g : E ⟶ B ↦ ⇑g) hσ
  have hτ' : ⇑p ∘ ⇑τ = ⇑p' := congrArg (fun g : E' ⟶ B ↦ ⇑g) hτ
  refine ⟨fun h ↦ h.of_twistedLocalHomologyMap σ hσ', fun hα ↦ ?_⟩
  obtain ⟨H⟩ := hστ
  -- `p'*L` is its own pullback along `τ ≫ σ`, which lies over `B`.
  have eK : (pullback p'.hom).obj L =
      (pullback τ.hom).obj ((pullback σ.hom).obj ((pullback p'.hom).obj L)) :=
    (congrArg (fun g ↦ (pullback g).obj L) (ContinuousMap.ext fun x ↦
      (congrArg (· x) hτ').symm.trans (congrArg (· (τ x)) hσ').symm :
        p'.hom = p'.hom.comp (σ.hom.comp τ.hom))).trans
      ((pullback_obj_comp _ _ L).trans (pullback_obj_comp τ.hom σ.hom _))
  have hσU : σ ⁻¹' (p' ⁻¹' U) ⊆ p ⁻¹' U := by rw [← preimage_comp, hσ']
  have hτU : τ ⁻¹' (p ⁻¹' U) ⊆ p' ⁻¹' U := by rw [← preimage_comp, hτ']
  -- `α` is the image under `τ_*` of the image of `σ_* α`, so `τ` pulls living over back to it.
  have hα' := congrArg (fun φ ↦ φ.hom α)
    (twistedLocalHomologyMap_comp_twistedLocalHomologyMap_eq_id L hσ' H hσU hτU eK k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply] at hα'
  rw [← hα'] at hα
  exact (hα.of_twistedLocalHomologyMap τ hτ').of_twistedHomologyCoefficientMap (eqToHom eK)

end LivesOverRel

section Constant

/-- **With constant coefficients, living over the fundamental class relative to the interior is the
untwisted notion.** For the constant local system with fibre `N` on `E`, a class `α` of
`Hₖ(E, E ∖ p⁻¹(U); N)` lives over the fundamental class at `b ∈ U` exactly when its image in
ordinary relative homology with coefficients in `N`
(`TauCeti.TopPair.twistedHomologyConstantIso`) does, in the sense of
`TauCeti.LivesOverFundamentalClassRel`. -/
theorem livesOverFundamentalClassRel_constantFunctor_iff (N : ModuleCat.{v} R) (p : E → M)
    {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : ((constantFunctor E).obj N).twistedLocalHomology (p ⁻¹' U) k) :
    ((constantFunctor E).obj N).LivesOverFundamentalClassRel p hb α ↔
      TauCeti.LivesOverFundamentalClassRel N p hb
        (((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyConstantIso N k).hom.hom α) := by
  have h := congrArg (fun φ ↦ φ.hom α)
    (twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom N
      (preimage_mono (f := p) (singleton_subset_iff.2 hb)) k)
  rw [TauCeti.livesOverFundamentalClassRel_iff, localHomologyRestriction_def]
  -- The untwisted restriction is stated on `TopCat.of E`, which is `E` only up to unfolding, so
  -- the two sides are compared as terms rather than by rewriting.
  exact ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyConstantIso N
    k).toLinearEquiv.map_ne_zero_iff.symm.trans (Iff.of_eq (congrArg (· ≠ 0) h))

end Constant

end TauCeti.LocalCoefficientSystem

namespace TauCeti.FiberHomotopyEquiv

open LocalCoefficientSystem

variable {R : Type u} [Ring R] {E E' B : TopCat.{v}} {p : E ⟶ B} {p' : E' ⟶ B}

/-- **A fibre homotopy equivalence preserves and reflects classes living over the fundamental
class, relative to the interior, with pulled-back coefficients.** For a fibre homotopy equivalence
`Φ` from `p : E ⟶ B` to `p' : E' ⟶ B` and a local system `L` on `B`, the image under `Φ` of a
class `α ∈ Hₖ(E, E ∖ p⁻¹(U); Φ*(p'*L))` in `Hₖ(E', E' ∖ p'⁻¹(U); p'*L)` lives over the
fundamental class at `b ∈ U` for `p'` exactly when `α` lives over the fundamental class at `b` for
`p`. -/
theorem livesOverFundamentalClassRel_twistedLocalHomologyMap_iff
    (Φ : FiberHomotopyEquiv p.hom p'.hom) (L : LocalCoefficientSystem.{u, v, max v w} R B)
    {U : Set B} {b : B} (hb : b ∈ U) {k : ℕ}
    (α : ((LocalCoefficientSystem.pullback Φ.toFun).obj
      ((LocalCoefficientSystem.pullback p'.hom).obj L)).twistedLocalHomology (p ⁻¹' U) k) :
    ((LocalCoefficientSystem.pullback p'.hom).obj L).LivesOverFundamentalClassRel p' hb
        ((((LocalCoefficientSystem.pullback p'.hom).obj L).twistedLocalHomologyMap
          (TopCat.ofHom Φ.toFun) (S := p ⁻¹' U) (T := p' ⁻¹' U)
          (fun x hx ↦ (congrArg (· ∈ U) (ContinuousMap.congr_fun Φ.comp_toFun x)).mp hx)
          k).hom α) ↔
      ((LocalCoefficientSystem.pullback Φ.toFun).obj
        ((LocalCoefficientSystem.pullback p'.hom).obj L)).LivesOverFundamentalClassRel p hb α :=
  livesOverFundamentalClassRel_twistedLocalHomologyMap_iff_of_homotopicWith L
    (TopCat.ofHom Φ.toFun) (TopCat.hom_ext Φ.comp_toFun) (TopCat.ofHom Φ.invFun)
    (TopCat.hom_ext Φ.comp_invFun) Φ.left_inv hb α

end TauCeti.FiberHomotopyEquiv
