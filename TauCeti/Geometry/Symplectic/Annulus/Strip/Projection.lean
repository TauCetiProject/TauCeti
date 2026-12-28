/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup.Annulus
public import TauCeti.Geometry.Symplectic.Annulus.Strip.Diffeomorph
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Symplectic.Annulus.PlaneIsotopy
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# The strip as the universal cover of the closed annulus

The closed annulus `A = [0, 1] × ℝ/ℤ` (`TauCeti.Annulus`) is the quotient of the closed strip
`S = ℝ × [0, 1]` in the plane by the deck translation `(x, y) ↦ (x + 1, y)`, through the projection
`(x, y) ↦ (y, [x])` (`TauCeti.stripToAnnulus`). Isotopies of the annulus are constructed on the
strip, by calculus in the plane, while `A` is a manifold with boundary. This file passes between the
two: diffeomorphisms of `A` lift to maps of the strip, and isotopies of the strip commuting with the
deck translation descend to diffeotopies of `A`.

## Main definitions

* `TauCeti.stripToAnnulus`: the projection `(x, y) ↦ (y, [x])`. Off the strip, where it is not used,
  the height `y` is first projected to `[0, 1]`.

## Main results

* `TauCeti.contMDiffOn_stripToAnnulus`, `TauCeti.surjOn_stripToAnnulus`: the projection is smooth on
  the strip and maps it onto the annulus.
* `TauCeti.stripToAnnulus_add_intCast`: the projection is invariant under the deck translations.
* `TauCeti.stripToAnnulus_eq_iff`: two points of the strip have the same image exactly when they
  differ by a deck translation.
* `TauCeti.isInvertible_mfderivWithin_stripToAnnulus`: the differential of the projection within
  the strip is invertible at every point of the strip.
* `TauCeti.exists_strip_lift`: every `C^n` diffeomorphism of the annulus, `n ≠ 0`, lifts to a `C^n`
  injective map of the strip into itself with invertible differentials, which carries the deck
  translation to itself or to its inverse.
* `TauCeti.exists_diffeotopy_of_isStripDiffeomorph`: a smooth isotopy of the strip through lifts of
  annulus diffeomorphisms descends to a diffeotopy of the annulus.
* `TauCeti.exists_diffeotopy_final_eq_of_isStripDiffeomorph`: if such an isotopy ends at a lift of
  a map `f` of the annulus, then `f` is the final map of the diffeotopy.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press (2012),
  Section 2.2 (Proposition 2.4), where diffeomorphisms of the annulus are studied through their
  lifts to the strip.
-/

public section

noncomputable section

open Function Set unitInterval
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The projection of the strip onto the annulus -/

/-- The projection `(x, y) ↦ (y, [x])` of the closed strip `ℝ × [0, 1]` onto the annulus
`[0, 1] × ℝ/ℤ`. It is defined on the whole plane, by projecting the height `y` to `[0, 1]`. -/
def stripToAnnulus (p : ℝ × ℝ) : Annulus :=
  (projIcc 0 1 zero_le_one p.2, (p.1 : AddCircle (1 : ℝ)))

/-- The defining formula of the projection. -/
theorem stripToAnnulus_apply (p : ℝ × ℝ) :
    stripToAnnulus p = (projIcc 0 1 zero_le_one p.2, (p.1 : AddCircle (1 : ℝ))) :=
  (rfl)

/-- The radial coordinate of the projection of `(x, y)` is the projection of `y` to `[0, 1]`. -/
@[simp]
theorem fst_stripToAnnulus (p : ℝ × ℝ) : (stripToAnnulus p).1 = projIcc 0 1 zero_le_one p.2 :=
  (rfl)

/-- The angular coordinate of the projection of `(x, y)` is the class of `x`. -/
@[simp]
theorem snd_stripToAnnulus (p : ℝ × ℝ) : (stripToAnnulus p).2 = (p.1 : AddCircle (1 : ℝ)) :=
  (rfl)

/-- The projection is invariant under the deck translations `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`. -/
@[simp]
theorem stripToAnnulus_add_intCast (p : ℝ × ℝ) (k : ℤ) :
    stripToAnnulus (p + ((k : ℝ), 0)) = stripToAnnulus p := by
  ext1 <;> simp

/-- The projection is invariant under the deck translation `(x, y) ↦ (x + 1, y)`. -/
@[simp]
theorem stripToAnnulus_add_one (p : ℝ × ℝ) : stripToAnnulus (p + (1, 0)) = stripToAnnulus p := by
  simpa using stripToAnnulus_add_intCast p 1

/-- The point `(x, y)` of the strip projects to `(y, [x])`. -/
@[simp]
theorem stripToAnnulus_mk_coe (x : ℝ) (y : I) :
    stripToAnnulus (x, y) = (y, (x : AddCircle (1 : ℝ))) := by
  simp [stripToAnnulus]

/-- The projection preserves the height of the points of the strip. -/
theorem coe_fst_stripToAnnulus {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    ((stripToAnnulus p).1 : ℝ) = p.2 := by
  simp [stripToAnnulus, projIcc_of_mem _ hp.2]

/-- The projection is `C^n` on the strip, up to its boundary. -/
theorem contMDiffOn_stripToAnnulus {n : ℕ∞ω} :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) n stripToAnnulus (univ ×ˢ Icc 0 1) :=
  (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun _ hp ↦ (mem_prod.1 hp).2).prodMk
    ((AddCircle.contMDiff_coe 1 n).comp contDiff_fst.contMDiff).contMDiffOn

/-- The projection maps the strip onto the annulus. -/
theorem surjOn_stripToAnnulus : SurjOn stripToAnnulus (univ ×ˢ Icc 0 1) univ := by
  rintro ⟨y, θ⟩ -
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨(x, y), ⟨mem_univ _, y.property⟩, stripToAnnulus_mk_coe x y⟩

/-- Two points of the strip have the same image in the annulus exactly when they differ by a deck
translation `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`. -/
theorem stripToAnnulus_eq_iff {p q : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1)
    (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    stripToAnnulus p = stripToAnnulus q ↔ ∃ k : ℤ, p = q + ((k : ℝ), 0) := by
  have h2 : (stripToAnnulus p).1 = (stripToAnnulus q).1 ↔ p.2 = q.2 := by
    rw [← coe_fst_stripToAnnulus hp, ← coe_fst_stripToAnnulus hq, Subtype.coe_inj]
  rw [Prod.ext_iff, h2, stripToAnnulus_apply, stripToAnnulus_apply]
  simp [AddCircle.coe_eq_coe_iff_exists_zsmul, Prod.ext_iff, eq_sub_iff_add_eq',
    eq_comm (b := p.1), and_comm]

/-- The differential within the strip of the projection of the strip onto the annulus is
invertible at every point of the strip, including the points of the boundary lines. -/
theorem isInvertible_mfderivWithin_stripToAnnulus {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1)
      p).IsInvertible := by
  have hS := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one p hp
  have hπ := (contMDiffOn_stripToAnnulus.mdifferentiableOn one_ne_zero p hp).hasMFDerivWithinAt
  set L := mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) p
  have hinj (v : ℝ × ℝ) (hv : L v = 0) : v = 0 := by
    -- The second coordinate of the plane is the first coordinate of the projection.
    have h2 : v.2 = 0 := by
      have hval : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ) (fun a : Annulus ↦ (a.1 : ℝ))
          (stripToAnnulus p) :=
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst).mdifferentiable one_ne_zero _
      let B := mfderiv ((𝓡∂ 1).prod 𝓘(ℝ)) 𝓘(ℝ) (fun a : Annulus ↦ (a.1 : ℝ)) (stripToAnnulus p)
      let A : ℝ × ℝ →L[ℝ] ℝ := B.comp L
      have h : HasFDerivWithinAt Prod.snd A (univ ×ˢ Icc 0 1) p :=
        (hval.hasMFDerivAt.comp_hasMFDerivWithinAt p hπ).hasFDerivWithinAt.congr
          (fun q hq ↦ (coe_fst_stripToAnnulus hq).symm) (coe_fst_stripToAnnulus hp).symm
      have hAv : A v = 0 := (congrArg B hv).trans (map_zero B)
      rw [← hAv, hS.eq h hasFDerivWithinAt_snd, ContinuousLinearMap.coe_snd']
    -- The first coordinate, modulo `ℤ`, is the second coordinate of the projection.
    have h1 : v.1 = 0 := by
      have hker : ∀ A, HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Prod.snd ∘ stripToAnnulus)
          (univ ×ˢ Icc 0 1) p A → A v = 0 := fun A hA ↦ by
        have h := (hasMFDerivAt_snd («I» := 𝓡∂ 1) (I' := 𝓘(ℝ))
          (stripToAnnulus p)).comp_hasMFDerivWithinAt p hπ
        rw [hS.uniqueMDiffWithinAt.eq hA h]
        let B := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
        exact (congrArg B hv).trans (map_zero B)
      rw [show Prod.snd ∘ stripToAnnulus = (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) ∘ Prod.fst from
        funext snd_stripToAnnulus] at hker
      have hcoe := AddCircle.isLocalDiffeomorph_coe (1 : ℝ) 1 p.1
      refine (hcoe.isInvertible_mfderiv one_ne_zero).injective (Eq.trans ?_ (map_zero _).symm)
      exact hker _ ((hcoe.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt p
        (hasFDerivWithinAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).hasMFDerivWithinAt)
    exact Prod.ext h1 h2
  -- The tangent spaces are the model spaces by definition; both have dimension two.
  let L' : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ := L.toLinearMap
  have hL' : Injective L' := (injective_iff_map_eq_zero L').2 hinj
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq L' hL' (by simp)).toContinuousLinearEquiv, rfl⟩

/-! ### Descending isotopies of the strip -/

/-- A family of maps of the annulus induced by a jointly `C^n` family of maps of the strip is
jointly `C^n`. -/
private theorem contMDiff_of_stripToAnnulus {n : ℕ∞ω} {e : ℝ → ℝ × ℝ → ℝ × ℝ}
    (he : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ e q.1 q.2)
    (hS : ∀ t, MapsTo (e t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) {g : I × Annulus → Annulus}
    (hg : ∀ (t : I), ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
      g (t, stripToAnnulus p) = stripToAnnulus (e t p)) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod 𝓘(ℝ))) ((𝓡∂ 1).prod 𝓘(ℝ)) n g := by
  let A := Diffeomorph.prodAssocOfModels (𝓡∂ 1) (𝓡∂ 1) 𝓘(ℝ) I I (AddCircle (1 : ℝ)) n
  have h : ContMDiff (((𝓡∂ 1).prod (𝓡∂ 1)).prod 𝓘(ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ)) n
      ((g ∘ A) ∘ Prod.map id ((↑) : ℝ → AddCircle (1 : ℝ))) := by
    have hv := contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := n)
    have h1 : ContMDiff (((𝓡∂ 1).prod (𝓡∂ 1)).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) n
        fun z : (I × I) × ℝ ↦ e z.1.1 (z.2, z.1.2) :=
      he.contMDiff.comp ((hv.comp (contMDiff_fst.comp contMDiff_fst)).prodMk_space
        (contMDiff_snd.prodMk_space (hv.comp (contMDiff_snd.comp contMDiff_fst))))
    refine (contMDiffOn_stripToAnnulus.comp_contMDiff h1
      fun z ↦ hS _ ⟨mem_univ _, z.1.2.property⟩).congr fun z ↦ ?_
    simpa [A] using hg z.1.1 (z.2, z.1.2) ⟨mem_univ _, z.1.2.property⟩
  rw [(AddCircle.isLocalDiffeomorph_coe 1 n).contMDiff_comp_prodMap_iff
    QuotientAddGroup.mk_surjective le_rfl] at h
  exact (h.comp A.symm.contMDiff).congr fun z ↦ by simp [A]

/-- The map of the annulus induced by a map of the strip commuting with the deck translation. -/
private def descend (e : ℝ × ℝ → ℝ × ℝ) (a : Annulus) : Annulus :=
  stripToAnnulus (e (invFunOn stripToAnnulus (univ ×ˢ Icc 0 1) a))

private theorem descend_stripToAnnulus {e : ℝ × ℝ → ℝ × ℝ}
    (hdeck : ∀ p : ℝ × ℝ, e (p + (1, 0)) = e p + (1, 0))
    (hS : MapsTo e (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    descend e (stripToAnnulus p) = stripToAnnulus (e p) := by
  have hq := surjOn_stripToAnnulus.mapsTo_invFunOn (mem_univ (stripToAnnulus p))
  obtain ⟨k, hk⟩ := (stripToAnnulus_eq_iff hq hp).1
    (surjOn_stripToAnnulus.rightInvOn_invFunOn (mem_univ (stripToAnnulus p)))
  refine (stripToAnnulus_eq_iff (hS hq) (hS hp)).2 ⟨k, ?_⟩
  rw [hk]
  exact apply_add_intCast_of_apply_add_on_band (J := univ) (fun q _ ↦ hdeck q) k (mem_univ _)

/-- **Isotopies of the closed strip descend to diffeotopies of the annulus.** Let `H t`, `t ∈ ℝ`, be
maps of the plane, jointly `C^(n+1)` in `(t, p)`, `1 ≤ n`, each of which restricts to a lift of a
diffeomorphism of the closed annulus preserving each boundary circle, and let `H 0` be the identity
on the strip. Then the maps of the annulus with lifts `H t`, `t ∈ [0, 1]`, form a `C^n`
diffeotopy. -/
theorem exists_diffeotopy_of_isStripDiffeomorph {n : ℕ∞} (hn : 1 ≤ n) {H : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiff ℝ (n + 1) fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) (hS : ∀ t, IsStripDiffeomorph (H t))
    (h0 : EqOn (H 0) id (univ ×ˢ Icc 0 1)) :
    ∃ Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) n Annulus, ∀ (t : I), ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
      Φ (t, stripToAnnulus p) = stripToAnnulus (H t p) := by
  obtain ⟨k, hk, hk', hk0, hdeck, -, hbij, hkH⟩ := exists_diffeomorph_eqOn_strip_of_isotopy hn hH
    (fun t p _ ↦ by simpa using (hS t).add_int p 1) (fun t ↦ (hS t).bijOn)
    (fun t x ↦ ⟨(hS t).snd_mk_zero x, (hS t).snd_mk_one x⟩) (fun t ↦ (hS t).isInvertible) h0
  have hdeck' (t : ℝ) (p : ℝ × ℝ) : (k t).symm (p + (1, 0)) = (k t).symm p + (1, 0) := by
    apply (k t).injective
    simp [hdeck]
  have hS' (t : ℝ) : MapsTo (k t).symm (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := (hbij t).surjOn hp
    simpa using hq
  have hd (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :=
    descend_stripToAnnulus (hdeck t) (hbij t).mapsTo hp
  have hd' (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :=
    descend_stripToAnnulus (hdeck' t) (hS' t) hp
  let e : (I × Annulus) ≃ₘ^n⟮(𝓡∂ 1).prod ((𝓡∂ 1).prod 𝓘(ℝ)), (𝓡∂ 1).prod ((𝓡∂ 1).prod 𝓘(ℝ))⟯
      I × Annulus :=
    { toFun := fun z ↦ (z.1, descend (k z.1) z.2)
      invFun := fun z ↦ (z.1, descend (k z.1).symm z.2)
      left_inv := fun ⟨t, a⟩ ↦ by
        obtain ⟨p, hp, rfl⟩ := surjOn_stripToAnnulus (mem_univ a)
        simp [hd t hp, hd' t ((hbij t).mapsTo hp)]
      right_inv := fun ⟨t, a⟩ ↦ by
        obtain ⟨p, hp, rfl⟩ := surjOn_stripToAnnulus (mem_univ a)
        simp [hd' t hp, hd t (hS' t hp)]
      contMDiff_toFun := contMDiff_fst.prodMk
        (contMDiff_of_stripToAnnulus hk (fun t ↦ (hbij t).mapsTo) fun t p hp ↦ hd t hp)
      contMDiff_invFun := contMDiff_fst.prodMk
        (contMDiff_of_stripToAnnulus hk' hS' fun t p hp ↦ hd' t hp) }
  -- The total map `e` is a structure literal, which `simp` does not unfold; `he` states its value.
  have he (t : I) (a : Annulus) : e (t, a) = (t, descend (k t) a) := rfl
  refine ⟨⟨e, fun _ ↦ rfl, fun a ↦ ?_⟩, fun t p hp ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := surjOn_stripToAnnulus (mem_univ a)
    rw [he, Icc.coe_zero, hd 0 hp, hk0]
  · dsimp only
    rw [he, hd t hp, hkH t t.property hp]

/-! ### Lifting diffeomorphisms to the strip -/

/-- Two continuous maps of the strip into itself inducing the same map to the annulus differ by a
deck translation. -/
private theorem exists_int_forall_eq_add {F G : ℝ × ℝ → ℝ × ℝ}
    (hF : ContinuousOn F (univ ×ˢ Icc 0 1)) (hG : ContinuousOn G (univ ×ˢ Icc 0 1))
    (hFS : MapsTo F (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hGS : MapsTo G (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (h : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripToAnnulus (F p) = stripToAnnulus (G p)) :
    ∃ k : ℤ, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, F p = G p + ((k : ℝ), 0) := by
  have : PreconnectedSpace ↥((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_univ.prod isPreconnected_Icc)
  obtain ⟨k, hk⟩ := AddCircle.exists_int_forall_eq_add_mul_of_lift (T := 1)
    (continuous_fst.comp (continuousOn_iff_continuous_domRestrict.1 hF))
    (continuous_fst.comp (continuousOn_iff_continuous_domRestrict.1 hG))
    fun p ↦ by
      simpa only [snd_stripToAnnulus, comp_apply, domRestrict_apply] using
        congrArg Prod.snd (h p p.property)
  refine ⟨k, fun p hp ↦ Prod.ext (by simpa using hk ⟨p, hp⟩) ?_⟩
  rw [← coe_fst_stripToAnnulus (hFS hp), h p hp, coe_fst_stripToAnnulus (hGS hp)]
  simp

/-- A `C^n` map of the annulus lifts to a `C^n` map of the strip. -/
private theorem exists_contDiffOn_lift {n : ℕ∞ω} {f : Annulus → Annulus}
    (hf : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ)) n f) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ n F (univ ×ˢ Icc 0 1) ∧
      MapsTo F (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧
      ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripToAnnulus (F p) = f (stripToAnnulus p) := by
  -- Lift the angular coordinate of `f` on `[0, 1] × ℝ`, starting on the line at height `0`.
  have hg : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ)) n
      fun q : I × ℝ ↦ f (q.1, (q.2 : AddCircle (1 : ℝ))) :=
    hf.comp (contMDiff_fst.prodMk ((AddCircle.contMDiff_coe 1 n).comp contMDiff_snd))
  obtain ⟨g₀, hg₀, hfg₀⟩ := AddCircle.exists_continuous_lift (p := 1) (q := 1)
    (φ := fun θ ↦ (f (0, θ)).2)
    (continuous_snd.comp (hf.continuous.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨G, hG, hfG, -⟩ :=
    AddCircle.exists_contMDiff_lift_unitInterval_prod (contMDiff_snd.comp hg) hg₀ hfg₀
  have hq : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) n
      (fun p : ℝ × ℝ ↦ (projIcc (0 : ℝ) 1 zero_le_one p.2, p.1)) (univ ×ˢ Icc 0 1) :=
    (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn
      fun _ hp ↦ (mem_prod.1 hp).2).prodMk contDiff_fst.contMDiff.contMDiffOn
  refine ⟨fun p ↦ (G (projIcc 0 1 zero_le_one p.2, p.1), (f (stripToAnnulus p)).1), ?_,
    fun p _ ↦ ⟨mem_univ _, (f (stripToAnnulus p)).1.property⟩, fun p _ ↦ ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.1 (hG.comp_contMDiffOn hq)).prodMk
      (contMDiffOn_iff_contDiffOn.1
        ((contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp hf)).comp_contMDiffOn
          contMDiffOn_stripToAnnulus))
  · rw [stripToAnnulus_mk_coe, stripToAnnulus_apply p]
    exact Prod.ext rfl (hfG _).symm

/-- If the lifts `F` and `G` shift by `d` and `d'` under the deck translation and `G ∘ F` is a
deck translation, then `d * d' = 1`. -/
private theorem int_mul_eq_one_of_comp_eq_add {F G : ℝ × ℝ → ℝ × ℝ} {d d' k : ℤ}
    (h0 : F (0, 0) ∈ univ ×ˢ Icc (0 : ℝ) 1)
    (hd : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, F (p + (1, 0)) = F p + ((d : ℝ), 0))
    (hd' : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, G (p + (1, 0)) = G p + ((d' : ℝ), 0))
    (hk : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, G (F p) = p + ((k : ℝ), 0)) : d * d' = 1 := by
  -- Compare the first coordinates of `G (F (1, 0)) = (1 + k, 0)` and of
  -- `G (F (1, 0)) = G (F (0, 0) + (d, 0)) = G (F (0, 0)) + (d * d', 0) = (k + d * d', 0)`.
  have hS : ((0, 0) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by simp
  have hS1 : ((0, 0) : ℝ × ℝ) + (1, 0) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by simp
  -- Iterating the deck relation of `G` `d` times along the horizontal line through `F (0, 0)`.
  have hG := AddCircle.lift_add_int_mul (T := 1) (a := (d' : ℝ))
    (F := fun x ↦ (G (x, (F (0, 0)).2)).1)
    (fun x ↦ by simpa using congrArg Prod.fst (hd' (x, (F (0, 0)).2) ⟨mem_univ _, h0.2⟩))
    (F (0, 0)).1 d
  have h1 := congrArg Prod.fst (hk _ hS1)
  have hFd : F (0, 0) + ((d : ℝ), 0) = ((F (0, 0)).1 + d * 1, (F (0, 0)).2) := by ext <;> simp
  rw [hd _ hS, hFd, hG] at h1
  simp only [Prod.mk.eta, congrArg Prod.fst (hk _ hS), Prod.fst_add] at h1
  exact_mod_cast (by linarith : (d * d' : ℝ) = 1)

/-- **Diffeomorphisms of the annulus lift to the strip.** A `C^n` diffeomorphism `f` of the annulus,
`n ≠ 0`, has a lift `F` to the strip `ℝ × [0, 1]`: a `C^n` injective map of the strip into itself
with invertible differentials, inducing `f` on the annulus. For some sign `d = ±1` it satisfies
`F (x + 1, y) = F (x, y) + (d, 0)`. -/
theorem exists_strip_lift {n : ℕ∞ω} (hn : n ≠ 0) (f : Diff ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus n) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ n F (univ ×ˢ Icc 0 1) ∧
      MapsTo F (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧ InjOn F (univ ×ˢ Icc 0 1) ∧
      (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderivWithin ℝ F (univ ×ˢ Icc 0 1) p).IsInvertible) ∧
      (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripToAnnulus (F p) = f (stripToAnnulus p)) ∧
      ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
        ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, F (p + (1, 0)) = F p + ((d : ℝ), 0) := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  have hadd {p : ℝ × ℝ} (hp : p ∈ S) (c : ℝ) : p + (c, 0) ∈ S := by simpa [S] using hp
  obtain ⟨F, hF, hFS, hFf⟩ := exists_contDiffOn_lift f.contMDiff
  obtain ⟨G, hG, hGS, hGf⟩ := exists_contDiffOn_lift f.symm.contMDiff
  -- The lifts change by constant integers under the deck translation.
  have hdeck {u : ℝ × ℝ → ℝ × ℝ} {g : Annulus → Annulus} (hu : ContDiffOn ℝ n u S)
      (huS : MapsTo u S S) (hug : ∀ p ∈ S, stripToAnnulus (u p) = g (stripToAnnulus p)) :
      ∃ d : ℤ, ∀ p ∈ S, u (p + (1, 0)) = u p + ((d : ℝ), 0) := by
    refine exists_int_forall_eq_add
      (hu.continuousOn.comp (by fun_prop) fun p hp ↦ hadd hp 1) hu.continuousOn
      (fun p hp ↦ huS (hadd hp 1)) huS fun p hp ↦ ?_
    rw [hug p hp, hug _ (hadd hp 1), stripToAnnulus_add_one]
  obtain ⟨d, hd⟩ := hdeck hF hFS hFf
  obtain ⟨d', hd'⟩ := hdeck hG hGS hGf
  -- The composite of the lifts of `f` and `f⁻¹` is a deck translation.
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ p ∈ S, G (F p) = p + ((k : ℝ), 0) :=
    exists_int_forall_eq_add (G := id) (hG.continuousOn.comp hF.continuousOn hFS) continuousOn_id
      (hGS.comp hFS) (mapsTo_id _) fun p hp ↦ by simp [hGf _ (hFS hp), hFf p hp]
  have hdd : d * d' = 1 := int_mul_eq_one_of_comp_eq_add (hFS (by simp)) hd hd' hk
  refine ⟨F, hF, hFS, fun p hp q hq hpq ↦ ?_, fun p hp ↦ ?_, hFf, d,
    Int.isUnit_iff.1 (.of_mul_eq_one _ hdd), hd⟩
  · have := hk q hq
    rw [← hpq, hk p hp] at this
    exact add_right_cancel this
  · have hu : UniqueDiffWithinAt ℝ S p :=
      (uniqueDiffOn_univ (E := ℝ)).prod uniqueDiffOn_Icc_zero_one p hp
    exact (hF.differentiableOn hn p hp).hasFDerivWithinAt.isInvertible_of_eqOn_comp
      (hG.differentiableOn hn _ (hFS hp)).hasFDerivWithinAt
      ((hasFDerivWithinAt_id p S).add_const ((k : ℝ), 0)) hFS hk hu hp
      (ContinuousLinearMap.isInvertible_equiv (f := .refl ℝ (ℝ × ℝ))) rfl


/-- A lift `F` to the strip of a map `f` of the closed annulus maps the line of height `y` of the
strip into itself when `f` maps the circle of height `y` into itself. -/
theorem snd_apply_mk_coe_of_lift {f : Annulus → Annulus} {F : ℝ × ℝ → ℝ × ℝ}
    (hFS : MapsTo F (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hFf : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripToAnnulus (F p) = f (stripToAnnulus p)) {y : I}
    (hy : ∀ θ, (f (y, θ)).1 = y) (x : ℝ) : (F (x, y)).2 = y := by
  have hp : ((x, y) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, y.property⟩
  rw [← coe_fst_stripToAnnulus (hFS hp), hFf _ hp, stripToAnnulus_mk_coe, hy]

/-- **Lifts isotopic to the identity descend to diffeotopies.** Let `F` be a lift to the strip of a
map `f` of the closed annulus. Let `H t`, `t ∈ ℝ`, be maps of the plane, jointly `C^(n+1)` in
`(t, p)`, `1 ≤ n`, each of which restricts to a lift of a diffeomorphism of the closed annulus
preserving each boundary circle, with `H 0` the identity and `H 1 = F` on the strip. Then `f` is the
final map of a `C^n` diffeotopy whose stages have the lifts `H t`, `t ∈ [0, 1]`. -/
theorem exists_diffeotopy_final_eq_of_isStripDiffeomorph {n : ℕ∞} (hn : 1 ≤ n)
    {f : Annulus → Annulus} {F : ℝ × ℝ → ℝ × ℝ}
    (hFf : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripToAnnulus (F p) = f (stripToAnnulus p))
    {H : ℝ → ℝ × ℝ → ℝ × ℝ} (hH : ContDiff ℝ (n + 1) fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2)
    (hS : ∀ t, IsStripDiffeomorph (H t)) (h0 : EqOn (H 0) id (univ ×ˢ Icc 0 1))
    (h1 : EqOn (H 1) F (univ ×ˢ Icc 0 1)) :
    ∃ Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) n Annulus, ⇑Φ.final = f ∧
      ∀ (t : I), ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, Φ (t, stripToAnnulus p) = stripToAnnulus (H t p) := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeotopy_of_isStripDiffeomorph hn hH hS h0
  refine ⟨Φ, funext fun a ↦ ?_, hΦ⟩
  obtain ⟨p, hp, rfl⟩ := surjOn_stripToAnnulus (mem_univ a)
  rw [Diffeotopy.final_apply, hΦ 1 p hp, Icc.coe_one, h1 hp, hFf p hp]

end TauCeti
