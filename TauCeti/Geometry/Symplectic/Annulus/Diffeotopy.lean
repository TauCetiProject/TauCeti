/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup.Annulus
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation
import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph
import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.Geometry.Manifold.Orientation.Interval
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Symplectic.Annulus.FixedPoints
import TauCeti.Geometry.Symplectic.Annulus.Strip.Projection

/-!
# Diffeomorphisms of the closed annulus isotopic to the identity

A smooth diffeomorphism of the closed annulus `A = [0, 1] × ℝ/ℤ` (`TauCeti.Annulus`) is smoothly
isotopic to the identity exactly when it preserves orientation and maps each boundary circle to
itself (`TauCeti.exists_diffeotopy_annulus_final_eq_iff`). The isotopy may rotate the boundary
circles: the Dehn twist `(t, θ) ↦ (t, θ + t)` is isotopic to the identity here, though not relative
to `∂A`.

If orientation is not assumed, a diffeomorphism `f` mapping each boundary circle to itself is
isotopic to the identity, or `f ∘ ρ` is, where `ρ (t, θ) = (t, -θ)` is the reflection
(`TauCeti.exists_diffeotopy_annulus_final_eq_or_final_eq_comp_neg`). To see this, lift `f` to the
strip `ℝ × [0, 1]` (`TauCeti.exists_strip_lift`). The lift carries the deck translation to itself or
to its inverse, and composing with `ρ` exchanges the two cases. A lift commuting with the deck
translation is isotopic to the identity through such lifts (`TauCeti.exists_isotopy_strip_eqOn`, a
consequence of Smale's theorem), and the isotopy descends to `A`.

Conversely, every stage of a diffeotopy of `A` preserves every orientation
(`TauCeti.Diffeotopy.isOrientationPreservingAt_timeSlice`) and each boundary circle
(`TauCeti.Diffeotopy.fst_apply_annulus_zero`, `TauCeti.Diffeotopy.fst_apply_annulus_one`). So the
isotopies above run through orientation-preserving diffeomorphisms which map each boundary circle to
itself.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107,
  Theorem 6.4.
* A. Gramain, *Le type d'homotopie du groupe des difféomorphismes d'une surface compacte*, Ann. Sci.
  École Norm. Sup. 6 (1973), 53–66, Théorème 1.
* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
-/

public section

open Function Set unitInterval
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Boundary circles -/

/-- A homeomorphism of the annulus maps boundary points to boundary points. -/
private theorem fst_apply_eq_zero_or_eq_one (f : Annulus ≃ₜ Annulus) {p : Annulus}
    (hp : p.1 = 0 ∨ p.1 = 1) : (f p).1 = 0 ∨ (f p).1 = 1 := by
  rw [← mem_boundary_annulus_iff] at hp ⊢
  rw [← f.image_boundary ((𝓡∂ 1).prod 𝓘(ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ))]
  exact mem_image_of_mem f hp

/-- A continuous map from a preconnected space to `[0, 1]` with values in `{0, 1}` is constant. -/
private theorem apply_eq_of_forall_eq_zero_or_eq_one {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {g : X → I} (hg : Continuous g) (h : ∀ x, g x = 0 ∨ g x = 1) (x y : X) :
    g x = g y :=
  isPreconnected_univ.constant_of_mapsTo (Set.toFinite {(0 : I), 1}).isDiscrete hg.continuousOn
    (fun z _ ↦ h z) (mem_univ x) (mem_univ y)

/-- A homeomorphism of the annulus mapping the boundary circle `{0} × ℝ/ℤ` into itself maps the
other boundary circle into itself. -/
theorem fst_apply_annulus_one_of_forall_fst_apply_annulus_zero {f : Annulus ≃ₜ Annulus}
    (h₀ : ∀ θ, (f (0, θ)).1 = 0) (θ : AddCircle (1 : ℝ)) : (f (1, θ)).1 = 1 := by
  refine (fst_apply_eq_zero_or_eq_one f (.inr rfl)).resolve_left fun hθ ↦ ?_
  -- Otherwise `f` maps the whole boundary into `{0} × ℝ/ℤ`, and `(1, 0)` has no preimage.
  have h₁ (θ' : AddCircle (1 : ℝ)) : (f (1, θ')).1 = 0 :=
    (apply_eq_of_forall_eq_zero_or_eq_one
      (continuous_fst.comp (f.continuous.comp (continuous_const.prodMk continuous_id)))
      (fun _ ↦ fst_apply_eq_zero_or_eq_one f (.inr rfl)) θ' θ).trans hθ
  have hq := fst_apply_eq_zero_or_eq_one f.symm (p := (1, 0)) (.inr rfl)
  have hfq : f (f.symm (1, 0)) = (1, 0) := f.apply_symm_apply _
  generalize f.symm (1, 0) = q at hq hfq
  obtain ⟨y, θ'⟩ := q
  have h01 : (f (y, θ')).1 = 0 := by rcases hq with rfl | rfl <;> simp only [h₀, h₁]
  simp [hfq] at h01

namespace Diffeotopy

variable {n : ℕ∞ω} (Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) n Annulus) (t : I) (θ : AddCircle (1 : ℝ))

private theorem fst_apply_annulus {p : Annulus} (hp : p.1 = 0 ∨ p.1 = 1) : (Φ (t, p)).1 = p.1 := by
  have h := apply_eq_of_forall_eq_zero_or_eq_one (g := fun s ↦ (Φ (s, p)).1)
    (continuous_fst.comp (Φ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)))
    (fun s ↦ by
      simpa only [Diffeomorph.coe_toHomeomorph, Φ.timeSlice_apply] using
        fst_apply_eq_zero_or_eq_one (Φ.timeSlice s).toHomeomorph hp) t 0
  exact h.trans (congrArg Prod.fst (Φ.apply_zero p))

/-- Every stage of a diffeotopy of the annulus maps the boundary circle `{0} × ℝ/ℤ` into itself. -/
theorem fst_apply_annulus_zero : (Φ (t, (0, θ))).1 = 0 :=
  Φ.fst_apply_annulus t (.inl rfl)

/-- Every stage of a diffeotopy of the annulus maps the boundary circle `{1} × ℝ/ℤ` into itself. -/
theorem fst_apply_annulus_one : (Φ (t, (1, θ))).1 = 1 :=
  Φ.fst_apply_annulus t (.inr rfl)

end Diffeotopy

/-! ### The isotopy to the identity -/

/-- A diffeomorphism of the annulus with a lift commuting with the deck translation is isotopic to
the identity. -/
private theorem exists_diffeotopy_of_lift {f : Annulus → Annulus} (h₀ : ∀ θ, (f (0, θ)).1 = 0)
    (h₁ : ∀ θ, (f (1, θ)).1 = 1) {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Icc 0 1))
    (hFS : MapsTo F (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn F (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderivWithin ℝ F (univ ×ˢ Icc 0 1) p).IsInvertible)
    (hFf : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripToAnnulus (F p) = f (stripToAnnulus p))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, F (p + (1, 0)) = F p + (1, 0)) :
    ∃ Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ Annulus, ⇑Φ.final = f := by
  have hline {x : ℝ} {y : I} (hy : ∀ θ, (f (y, θ)).1 = y) : (F (x, y)).2 = y := by
    have hp : ((x, y) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, y.property⟩
    rw [← coe_fst_stripToAnnulus (hFS hp), hFf _ hp, stripToAnnulus_mk_coe, hy]
  obtain ⟨H, hH, hH0, hH1, hHS⟩ := exists_isotopy_strip_eqOn hF hdeck hFS hinj hinv
    (fun x ↦ by simpa using hline (x := x) h₀) (fun x ↦ by simpa using hline (x := x) h₁)
  obtain ⟨Φ, hΦ⟩ := exists_diffeotopy_of_isStripDiffeomorph (n := ⊤) le_top (by simpa using hH) hHS
    (hH0 ▸ eqOn_refl _ _)
  refine ⟨Φ, funext fun a ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := surjOn_stripToAnnulus (mem_univ a)
  rw [Diffeotopy.final_apply, hΦ 1 p hp, Icc.coe_one, hH1 hp, hFf p hp]

/-- **Isotopy classes of annulus diffeomorphisms, up to reflection.** Let `f` be a smooth
diffeomorphism of the closed annulus `[0, 1] × ℝ/ℤ` which maps the boundary circle `{0} × ℝ/ℤ` into
itself, hence also the other one
(`TauCeti.fst_apply_annulus_one_of_forall_fst_apply_annulus_zero`). Then `f` is the final map of a
diffeotopy starting at the identity, or its composite `(t, θ) ↦ f (t, -θ)` with the reflection
is. -/
theorem exists_diffeotopy_annulus_final_eq_or_final_eq_comp_neg
    {f : Diff ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ∞} (h₀ : ∀ θ, (f (0, θ)).1 = 0) :
    ∃ Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ Annulus,
      ⇑Φ.final = f ∨ ⇑Φ.final = f ∘ Prod.map id Neg.neg := by
  have h₁ : ∀ θ, (f (1, θ)).1 = 1 :=
    fst_apply_annulus_one_of_forall_fst_apply_annulus_zero (f := f.toHomeomorph) h₀
  obtain ⟨F, hF, hFS, hinj, hinv, hFf, d, rfl | rfl, hd⟩ := exists_strip_lift (by simp) f
  · obtain ⟨Φ, hΦ⟩ := exists_diffeotopy_of_lift h₀ h₁ hF hFS hinj hinv hFf (by simpa using hd)
    exact ⟨Φ, .inl hΦ⟩
  -- The composite of `F` with the reflection `R (x, y) = (-x, y)` commutes with the deck
  -- translation, and lifts the composite of `f` with the reflection.
  let R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ ℝ)
  have hR (p : ℝ × ℝ) : R p = (-p.1, p.2) := rfl
  have hRS : R ⁻¹' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 := by ext p; simp [hR]
  have hRm : MapsTo R (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) := fun p hp ↦ by simpa [hR] using hp
  suffices h : ∃ Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ Annulus,
      ⇑Φ.final = f ∘ Prod.map id Neg.neg from h.imp fun _ ↦ .inr
  refine exists_diffeotopy_of_lift (F := F ∘ R) (fun θ ↦ h₀ _) (fun θ ↦ h₁ _)
    (hF.comp R.contDiff.contDiffOn hRm) (hFS.comp hRm)
    (hinj.comp R.injective.injOn hRm) (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp ↦ ?_
  · have hS : UniqueDiffWithinAt ℝ (R ⁻¹' (univ ×ˢ Icc 0 1)) p := by
      rw [hRS]
      exact (uniqueDiffOn_univ (E := ℝ)).prod uniqueDiffOn_Icc_zero_one p hp
    have h := R.comp_right_fderivWithin (f := F) hS
    rw [hRS] at h
    rw [h]
    exact (hinv _ (hRm hp)).comp ContinuousLinearMap.isInvertible_equiv
  · rw [comp_apply, hFf _ (hRm hp)]
    exact congrArg f (by ext1 <;> simp [hR])
  · -- Apply the deck relation at the point `R (p + (1, 0)) = R p - (1, 0)`.
    have h := hd (R (p + (1, 0))) (hRm (by simpa using hp))
    have hRp : R (p + (1, 0)) + (1, 0) = R p := by ext <;> simp [hR]
    rw [hRp] at h
    rw [comp_apply, comp_apply, h, add_assoc]
    simp

/-- The reflection `(t, θ) ↦ (t, -θ)` reverses every orientation of the annulus. -/
private theorem isOrientationReversingAt_prodMap_neg {ι : Type*} [Fintype ι]
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ι) (p : Annulus) :
    Manifold.Orientation.IsOrientationReversingAt o o (Prod.map id Neg.neg) p := by
  -- The reflection reverses the product orientation, hence every orientation indexed by `Fin 2`.
  let o₀ := (Manifold.Orientation.interval 0 1).prod (AddCircle.orientation 1)
  have h₀ : Manifold.Orientation.IsOrientationReversingAt o₀ o₀ (Prod.map id Neg.neg) p := by
    have h := (Manifold.Orientation.isOrientationPreservingAt_id
      (Manifold.Orientation.interval 0 1) p.1).prodMap
        ((Manifold.Orientation.isOrientationPreservingAt_neg_right _ _ _ _).2
          (AddCircle.isOrientationReversingAt_neg 1 p.2))
    rwa [Manifold.Orientation.prod_neg_right,
      Manifold.Orientation.isOrientationPreservingAt_neg_right] at h
  let r : ι ≃ Fin (1 + 1) := Fintype.equivOfCardEq (o.card_eq.trans o₀.card_eq.symm)
  have hr : Manifold.Orientation.IsOrientationReversingAt (o.reindex r) (o.reindex r)
      (Prod.map id Neg.neg) p := by
    rcases (o.reindex r).eq_or_eq_neg o₀ with h | h <;> rw [h]
    · exact h₀
    · simpa using h₀
  obtain ⟨e, he⟩ := h₀.isInvertible_mfderiv
  exact (Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt o o _ p e
    he).resolve_left fun h ↦
      Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt _ _ _ _
        ⟨h.reindex r, hr⟩

/-- **Diffeomorphisms of the closed annulus isotopic to the identity.** For any orientation `o` of
the closed annulus `[0, 1] × ℝ/ℤ`, a smooth diffeomorphism `f` is the final map of a diffeotopy
starting at the identity exactly when it maps the boundary circle `{0} × ℝ/ℤ` into itself, hence
also the other one (`TauCeti.fst_apply_annulus_one_of_forall_fst_apply_annulus_zero`), and
preserves `o`. The statement only concerns the final map, but every stage of any diffeotopy of the
annulus has the same two properties, by `TauCeti.Diffeotopy.fst_apply_annulus_zero` and
`TauCeti.Diffeotopy.isOrientationPreservingAt_timeSlice`. -/
theorem exists_diffeotopy_annulus_final_eq_iff {ι : Type*} [Fintype ι]
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ι)
    {f : Diff ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ∞} :
    (∃ Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ Annulus, Φ.final = f) ↔
      (∀ θ, (f (0, θ)).1 = 0) ∧ f ∈ Diffeomorph.orientationPreservingSubgroup (by simp) o := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  refine ⟨?_, fun ⟨h₀, hf⟩ ↦ ?_⟩
  · rintro ⟨Φ, rfl⟩
    exact ⟨fun θ ↦ by simpa only [Φ.final_apply] using Φ.fst_apply_annulus_zero 1 θ,
      Diffeomorph.mem_orientationPreservingSubgroup_iff.2 (Φ.isOrientationPreservingAt_final h1 o)⟩
  obtain ⟨Φ, hΦ | hΦ⟩ := exists_diffeotopy_annulus_final_eq_or_final_eq_comp_neg h₀
  · exact ⟨Φ, DFunLike.coe_injective hΦ⟩
  · -- Otherwise the reflection would preserve orientation.
    refine (Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt o o
      Φ.final (0, 0) ⟨Φ.isOrientationPreservingAt_final h1 o _, ?_⟩).elim
    rw [hΦ]
    exact (Diffeomorph.mem_orientationPreservingSubgroup_iff.1 hf _).comp_reversing
      (isOrientationReversingAt_prodMap_neg o _)

end TauCeti
