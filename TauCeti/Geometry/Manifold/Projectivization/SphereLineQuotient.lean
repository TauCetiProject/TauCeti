/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.RealProjectiveSpace
public import TauCeti.Geometry.Manifold.Instances.Sphere.LineQuotient
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Sphere.LineInvolution
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Fiber
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# The antipodal sphere-line quotient as punctured projective space

Inverse stereographic projection composed with scaled radial coordinates identifies the
simultaneous antipodal and line-reflection action with the antipodal action on the sphere.
The sphere-line quotient is therefore diffeomorphic to real projective space minus a point.
For `n ≥ 2`, a surjective local diffeomorphism out of `Sⁿ × ℝ` whose fibres are the orbits
of a free isometric involution has target diffeomorphic to `RPⁿ × ℝ` or to the punctured
`RP^(n+1)`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 9.42.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Function Manifold Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold TauCeti

noncomputable section

namespace TauCeti.SphereLineQuotient

variable (n : ℕ)

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "F" => EuclideanSpace ℝ (Fin (n + 1 + 1))
local notation "S" => sphere (0 : E) 1
local notation "S'" => sphere (0 : F) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

local instance instProjectiveSphereFinrank (k : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local notation "chart" => sphereProdRealDiffeomorphSphereWithoutPoles n

private def projectiveCover (v : S') (p : S × ℝ) : RealProjectiveSpace.puncture (n + 1) v :=
  ⟨RealProjectiveSpace.mk (n + 1) (chart v p),
    (RealProjectiveSpace.mem_puncture_iff (n + 1) v _).2 fun h ↦ by
      rcases (RealProjectiveSpace.mk_eq_mk_iff (n + 1) _ _).1 h with h | h
      · exact (mem_sphereWithoutPoles.mp (chart v p).property).1 h
      · exact (mem_sphereWithoutPoles.mp (chart v p).property).2 h⟩

private theorem val_comp_projectiveCover (v : S') :
    Subtype.val ∘ projectiveCover n v = RealProjectiveSpace.mk (n + 1) ∘ Subtype.val ∘ chart v :=
  (rfl)

private theorem projectiveCover_surjective (v : S') : Surjective (projectiveCover n v) := by
  intro y
  obtain ⟨x, hx⟩ := RealProjectiveSpace.mk_surjective (n + 1) y.val
  have hy := (RealProjectiveSpace.mem_puncture_iff (n + 1) v y.val).1 y.property
  have hpoints : x ∈ sphereWithoutPoles v := by
    apply mem_sphereWithoutPoles.mpr
    refine ⟨fun h ↦ hy (hx.symm.trans (congrArg (RealProjectiveSpace.mk (n + 1)) h)), ?_⟩
    intro h
    exact hy (hx.symm.trans ((RealProjectiveSpace.mk_eq_mk_iff (n + 1) _ _).2 (.inr h)))
  obtain ⟨p, hp⟩ := (chart v).surjective ⟨x, hpoints⟩
  exact ⟨p, Subtype.ext ((congrArg (RealProjectiveSpace.mk (n + 1) ∘ Subtype.val) hp).trans hx)⟩

private theorem projectiveCover_isLocalDiffeomorph (v : S') :
    IsLocalDiffeomorph P (𝓡 (n + 1)) ∞ (projectiveCover n v) := by
  have h : IsLocalDiffeomorph P (𝓡 (n + 1)) ∞
      (Subtype.val ∘ projectiveCover n v) := by
    rw [val_comp_projectiveCover]
    intro p
    have h₁ := (chart v).isLocalDiffeomorph p
    have h₂ : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
        (Subtype.val : sphereWithoutPoles v → S') (chart v p) :=
      isLocalDiffeomorph_subtype_val _
    exact (h₁.comp (hg := h₂)).comp
      (hg := RealProjectiveSpace.isLocalDiffeomorph_mk (n + 1) ∞ _)
  have hc : Continuous (projectiveCover n v) :=
    IsInducing.subtypeVal.continuous_iff.mpr h.contMDiff.continuous
  intro p
  exact (h p).of_comp_left (isLocalDiffeomorph_subtype_val _) hc.continuousAt

private theorem projectiveCover_eq_iff (v : S') (p q : S × ℝ) :
    projectiveCover n v p = projectiveCover n v q ↔ mk n p = mk n q := by
  rw [Subtype.ext_iff, projectiveCover, projectiveCover, RealProjectiveSpace.mk_eq_mk_iff,
    mk_eq_mk_iff, ← coe_sphereProdRealDiffeomorphSphereWithoutPoles_neg]
  have key (a b : S × ℝ) : (chart v a : S') = chart v b ↔ a = b :=
    Subtype.val_injective.eq_iff.trans (chart v).injective.eq_iff
  exact or_congr (key _ _) (key _ _)

/-- The simultaneous antipodal and reflection quotient of `Sⁿ × ℝ` is diffeomorphic to
`RP^(n+1)` minus the projective point determined by a chosen pole. -/
def diffeomorphProjectivePuncture (v : S') :
    SphereLineQuotient n ≃ₘ^∞⟮P, 𝓡 (n + 1)⟯ RealProjectiveSpace.puncture (n + 1) v :=
  IsLocalDiffeomorph.diffeomorphOfSameFibres (mk_surjective n) (projectiveCover_eq_iff n v)
    (projectiveCover_surjective n v) (isLocalDiffeomorph_mk n ∞)
    (projectiveCover_isLocalDiffeomorph n v)

/-- On representatives, the diffeomorphism applies inverse stereographic projection to the
scaled radial coordinate, then takes its projective class. -/
@[simp]
theorem diffeomorphProjectivePuncture_mk (v : S') (p : S × ℝ) :
    (diffeomorphProjectivePuncture n v (mk n p) : RealProjectiveSpace (n + 1)) =
      RealProjectiveSpace.mk (n + 1)
        ((stereographic' (n + 1) v).symm ((2 * Real.exp p.2) • (p.1 : E))) := by
  rw [diffeomorphProjectivePuncture, IsLocalDiffeomorph.diffeomorphOfSameFibres_apply]
  simpa only [Function.comp_apply, coe_sphereProdRealDiffeomorphSphereWithoutPoles_apply] using
    congrFun (val_comp_projectiveCover n v) p

/-- The inverse sends a projective class in cylinder coordinates to its orbit representative. -/
@[simp]
theorem diffeomorphProjectivePuncture_symm_apply (v : S') (p : S × ℝ)
    (h : RealProjectiveSpace.mk (n + 1)
      ((stereographic' (n + 1) v).symm ((2 * Real.exp p.2) • (p.1 : E))) ∈
        RealProjectiveSpace.puncture (n + 1) v) :
    (diffeomorphProjectivePuncture n v).symm ⟨_, h⟩ = mk n p := by
  have he : diffeomorphProjectivePuncture n v (mk n p) = ⟨_, h⟩ :=
    Subtype.ext (diffeomorphProjectivePuncture_mk n v p)
  rw [← he, Diffeomorph.symm_apply_apply]

private def shift (a : ℝ) : (S × ℝ) ≃ₘ^∞⟮P, P⟯ (S × ℝ) :=
  (Diffeomorph.refl (𝓡 n) S ∞).prodCongr (Diffeomorph.smulAdd ∞ 1 (-a) one_ne_zero)

private theorem shift_apply (a : ℝ) (p : S × ℝ) : shift n a p = (p.1, p.2 - a) := by
  rw [shift, Diffeomorph.coe_prodCongr, Prod.map_apply, Diffeomorph.smulAdd_apply]
  simp [sub_eq_add_neg]

/-- For `n ≥ 2`, a surjective local diffeomorphism out of `Sⁿ × ℝ` whose fibres are the orbits of a
free isometric involution has target diffeomorphic to `RPⁿ × ℝ` or to punctured `RP^(n+1)`. -/
theorem quotientDiffeomorph_or_puncturedProjective {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (hn : 2 ≤ n) (Q : Isom P (S × ℝ)) (hinv : Involutive Q) (hfree : ∀ p, Q p ≠ p)
    (q : S × ℝ → M) (hq : Surjective q) (hql : IsLocalDiffeomorph P I ∞ q)
    (hf : ∀ p p', q p = q p' ↔ p = p' ∨ p = Q p') (v : S') :
    Nonempty (M ≃ₘ^∞⟮I, P⟯ (RealProjectiveSpace n × ℝ)) ∨
      Nonempty (M ≃ₘ^∞⟮I, 𝓡 (n + 1)⟯ RealProjectiveSpace.puncture (n + 1) v) := by
  rcases Q.sphereProdReal_involutive_eq_antipodal_or_reflection hn hinv hfree with h | ⟨a, ha⟩
  · let f := Prod.map (RealProjectiveSpace.mk n) (id : ℝ → ℝ)
    have hfs : Surjective f := (RealProjectiveSpace.mk_surjective n).prodMap surjective_id
    have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) := by
      simpa only [Diffeomorph.coe_refl] using (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
    have hfl : IsLocalDiffeomorph P P ∞ f := IsLocalDiffeomorph.prodMap
      (RealProjectiveSpace.isLocalDiffeomorph_mk n ∞) hid
    have he (p p' : S × ℝ) : f p = f p' ↔ q p = q p' := by
      have hprod : f p = f p' ↔
          RealProjectiveSpace.mk n p.1 = RealProjectiveSpace.mk n p'.1 ∧ p.2 = p'.2 :=
        Prod.ext_iff
      rw [hprod, RealProjectiveSpace.mk_eq_mk_iff, hf, h]
      simp only [Prod.ext_iff]
      tauto
    exact Or.inl ⟨IsLocalDiffeomorph.diffeomorphOfSameFibres hq he hfs hql hfl⟩
  · let f := mk n ∘ shift n a
    have hfs : Surjective f := (mk_surjective n).comp (shift n a).surjective
    have hfl : IsLocalDiffeomorph P P ∞ f := fun p ↦
      ((shift n a).isLocalDiffeomorph p).comp (hg := isLocalDiffeomorph_mk n ∞ _)
    have he (p p' : S × ℝ) : f p = f p' ↔ q p = q p' := by
      have hconj : (-(shift n a p').1, -(shift n a p').2) = shift n a (Q p') := by
        rw [shift_apply, shift_apply, ha]
        exact Prod.ext rfl (by dsimp only; ring)
      dsimp only [f, Function.comp_apply]
      rw [hf, mk_eq_mk_iff, hconj]
      exact or_congr (shift n a).injective.eq_iff (shift n a).injective.eq_iff
    exact Or.inr ⟨(IsLocalDiffeomorph.diffeomorphOfSameFibres hq he hfs hql hfl).trans
      (diffeomorphProjectivePuncture n v)⟩

end TauCeti.SphereLineQuotient

end
