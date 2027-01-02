/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum.RelevantFrame
public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
import TauCeti.Algebra.Module.Submodule.AddSubMem
import TauCeti.Data.Fin.Basic

/-!
# The ambient Bessel datum of a framed relevant pair

Let `i : W → V` be an orthogonal relevant pair of codimension `2ℓ + 1`, framed by
`TauCeti.OrthogonalRelevantFrame`, so that `V = H^ℓ ⊥ ⟨q⟩ ⊥ i W` with `q = Q w` a unit. Write
`B = QuadraticMap.associated` for the symmetric bilinear forms with `B x x = Q x`. Given `k`, put
`a = k + ℓ + 1` and let `X = H^a ⊥ W`: this is the space of the Eisenstein series that Jiang and
Zhang induce from `GL_a × SO(W)`, and the critical Bessel coefficients of their residues live on
the special orthogonal group of the Bessel space of a Bessel datum of index `k` in `X`.

This file realizes `V` inside `X` as that Bessel space, compatibly with the given embedding
`W ⊂ V` (Jiang–Zhang, Proposition 2.6, with the compatibility required by the descent).
The space `X` is presented by a *hyperbolic frame* `u₁, …, u_a`, `v₁, …, v_a` of an injective
isometry `j : W → X` (`TauCeti.OrthogonalHyperbolicFrame`, in
`TauCeti/LinearAlgebra/QuadraticForm/Hyperbolic.lean`). The first `k` hyperbolic pairs give
the isotropic flag. In the last plane, with `c = q / 2`, the vectors `u_a - c v_a` and `u_a + c v_a`
are orthogonal of values `-q` and `q`; the first is the anisotropic vector of the datum. The
middle `ℓ` pairs and the second vector frame the image of `V`. So the Bessel space of the
datum is `H^ℓ ⊥ ⟨q⟩ ⊥ j W`, a copy of `V`.

## Main definitions

* `TauCeti.OrthogonalRelevantFrame.ambientEmbedding`: the isometry `V → X` extending `j` along
  `i`, which sends the frame vectors `e±ₘ` to the middle pairs `u_{k+m}`, `v_{k+m}` and `w` to
  `u_a + (q / 2) v_a`.
* `TauCeti.OrthogonalRelevantFrame.ambientFrame`: the frame of index `k` of this embedding, a
  Bessel datum of index `k` in `X` whose Bessel space is the image of `V`.

## Main statements

* `TauCeti.OrthogonalRelevantFrame.ambientEmbedding_apply_apply`: the embedding `V → X`
  restricts to `j` on `W`.
* `TauCeti.OrthogonalRelevantFrame.apply_ambientFrame_w`: the anisotropic vector of the ambient
  datum has value `-q`.

Through `TauCeti.OrthogonalRelevantFrame.range_specialOrthogonalEmbedding`, the Bessel subgroup of
the ambient datum is then, when `V` is free of finite rank, the image of `SO(V)` in `SO(X)`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.4 (Proposition 2.6) and §4.4, (4.30)–(4.34).
-/

public section

open Module QuadraticMap

namespace TauCeti

universe u

namespace OrthogonalRelevantFrame

variable {R : Type u} {W M X : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M] [AddCommGroup X] [Module R X]
  {QW : QuadraticForm R W} {Q : QuadraticForm R M} {QX : QuadraticForm R X}
  {i : QW →qᵢ Q} {j : QW →qᵢ QX} {ℓ k : ℕ}
  (f : OrthogonalRelevantFrame i ℓ) (h : OrthogonalHyperbolicFrame j (k + (ℓ + 1)))

/-! The indices `Fin (k + (ℓ + 1))` of the hyperbolic frame split into the `k` indices
`Fin.castAdd (ℓ + 1) m` of the flag, the `ℓ` indices `Fin.natAdd k m.castSucc` of the frame of
`V`, and the last index `Fin.last (k + ℓ)`, of the plane containing the anisotropic vectors. -/

/-- The scalar `c = Q w / 2` of the last hyperbolic plane. -/
private noncomputable def halfValue : R :=
  ⅟2 * Q f.w

private theorem two_mul_halfValue : 2 * f.halfValue = Q f.w := by
  rw [halfValue, ← mul_assoc, mul_invOf_self, one_mul]

/-- The Bessel datum of index `ℓ` in `X` framing the image of `V`: the middle hyperbolic pairs
`u_{k+m}`, `v_{k+m}` and the vector `u_a + (q / 2) v_a` of value `q`. -/
private noncomputable def innerDatum : OrthogonalBesselDatum QX ℓ where
  e m := h.u (Fin.natAdd k m.castSucc)
  f m := h.v (Fin.natAdd k m.castSucc)
  w := h.u (Fin.last (k + ℓ)) + f.halfValue • h.v (Fin.last (k + ℓ))
  associated_e_e _ _ := h.associated_u_u _ _
  associated_f_f _ _ := h.associated_v_v _ _
  associated_e_f _ _ := by simp [Fin.natAdd_inj]
  associated_e_w _ := by simp
  associated_f_w _ := by simp
  apply_w_ne_zero := by
    rw [h.apply_u_add_smul_v, two_mul_halfValue]
    exact f.apply_w_ne_zero

private theorem apply_innerDatum_w : QX (f.innerDatum h).w = Q f.w :=
  (h.apply_u_add_smul_v _ _).trans f.two_mul_halfValue

private theorem range_le_besselSpace_innerDatum :
    LinearMap.range j.toLinearMap ≤ (f.innerDatum h).besselSpace := by
  rintro _ ⟨x, rfl⟩
  simp [innerDatum, OrthogonalBesselDatum.mem_besselSpace_iff]

/-- **The ambient embedding of a framed relevant pair.** For a frame of `i : W → V` of index `ℓ`
and a hyperbolic frame `u, v` of rank `a = k + ℓ + 1` of `j : W → X`, the isometry `V → X`
that restricts to `j` on `W` (`ambientEmbedding_apply_apply`) and sends the frame vectors
`e±ₘ` to `u_{k+m}`, `v_{k+m}` and `w` to `u_a + (Q w / 2) v_a`. Its image is the Bessel space of
the ambient datum of index `k` (`ambientFrame`). -/
noncomputable def ambientEmbedding : Q →qᵢ QX :=
  f.extend (f.range_le_besselSpace_innerDatum h) (f.apply_innerDatum_w h)

/-- The ambient embedding `V → X` restricts to `j` on `W`: it sends `i x` to `j x`. -/
@[simp]
theorem ambientEmbedding_apply_apply (x : W) : f.ambientEmbedding h (i x) = j x :=
  f.extend_apply_apply _ _ x

@[simp]
theorem ambientEmbedding_apply_e (m : Fin ℓ) :
    f.ambientEmbedding h (f.e m) = h.u (Fin.natAdd k m.castSucc) :=
  f.extend_apply_e _ _ m

@[simp]
theorem ambientEmbedding_apply_f (m : Fin ℓ) :
    f.ambientEmbedding h (f.f m) = h.v (Fin.natAdd k m.castSucc) :=
  f.extend_apply_f _ _ m

@[simp]
theorem ambientEmbedding_apply_w :
    f.ambientEmbedding h f.w =
      h.u (Fin.last (k + ℓ)) + (⅟2 * Q f.w) • h.v (Fin.last (k + ℓ)) :=
  f.extend_apply_w _ _

theorem ambientEmbedding_injective : Function.Injective (f.ambientEmbedding h) :=
  f.extend_injective _ _ h.injective

/-- The Bessel datum of index `k` in `X`: the first `k` hyperbolic pairs and the vector
`u_a - (q / 2) v_a` of value `-q`. -/
private noncomputable def ambientDatum : OrthogonalBesselDatum QX k where
  e m := h.u (Fin.castAdd (ℓ + 1) m)
  f m := h.v (Fin.castAdd (ℓ + 1) m)
  w := h.u (Fin.last (k + ℓ)) - f.halfValue • h.v (Fin.last (k + ℓ))
  associated_e_e _ _ := h.associated_u_u _ _
  associated_f_f _ _ := h.associated_v_v _ _
  associated_e_f _ _ := by simp
  associated_e_w _ := by simp
  associated_f_w _ := by simp
  apply_w_ne_zero := by
    rw [h.apply_u_sub_smul_v, two_mul_halfValue, neg_ne_zero]
    exact f.apply_w_ne_zero

private theorem ambientDatum_w :
    (f.ambientDatum h).w = h.u (Fin.last (k + ℓ)) - f.halfValue • h.v (Fin.last (k + ℓ)) :=
  (rfl)

private theorem apply_ambientDatum_w : QX (f.ambientDatum h).w = -Q f.w := by
  rw [ambientDatum_w, h.apply_u_sub_smul_v, two_mul_halfValue]

/-- The image of `V` is orthogonal to the vectors of the ambient datum. -/
private theorem range_ambientEmbedding_le :
    LinearMap.range (f.ambientEmbedding h).toLinearMap ≤ (f.ambientDatum h).besselSpace := by
  rw [ambientEmbedding, range_extend]
  refine sup_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ((⟨m, rfl⟩ | ⟨m, rfl⟩) | rfl) <;>
      simp [innerDatum, ambientDatum, OrthogonalBesselDatum.mem_besselSpace_iff, mul_comm]
  · rintro _ ⟨x, rfl⟩
    simp [ambientDatum, OrthogonalBesselDatum.mem_besselSpace_iff]

/-- The vectors of the ambient datum and the image of `V` span `X`. -/
private theorem span_sup_range_ambientEmbedding :
    Submodule.span R (Set.range (f.ambientDatum h).e ∪ Set.range (f.ambientDatum h).f ∪
      {(f.ambientDatum h).w}) ⊔ LinearMap.range (f.ambientEmbedding h).toLinearMap = ⊤ := by
  set P := Submodule.span R (Set.range (f.ambientDatum h).e ∪ Set.range (f.ambientDatum h).f ∪
      {(f.ambientDatum h).w}) ⊔ LinearMap.range (f.ambientEmbedding h).toLinearMap
  have hD : ∀ x ∈ Set.range (f.ambientDatum h).e ∪ Set.range (f.ambientDatum h).f ∪
      {(f.ambientDatum h).w}, x ∈ P :=
    fun x hx ↦ Submodule.mem_sup_left (Submodule.subset_span hx)
  have hV (y : M) : f.ambientEmbedding h y ∈ P :=
    Submodule.mem_sup_right (LinearMap.mem_range_self (f.ambientEmbedding h).toLinearMap y)
  -- The vectors of the last hyperbolic plane are combinations of the two anisotropic vectors.
  have hw := hD _ (Or.inr rfl)
  rw [ambientDatum_w] at hw
  have hw' := hV f.w
  rw [ambientEmbedding_apply_w, ← halfValue] at hw'
  have hu : h.u (Fin.last (k + ℓ)) ∈ P :=
    Submodule.mem_of_add_mem_of_sub_mem (isUnit_of_invertible (2 : R)) hw' hw
  have hc : IsUnit f.halfValue :=
    isUnit_of_mul_isUnit_right (x := 2) (by rw [two_mul_halfValue]; exact f.isUnit_apply_w)
  have hv : h.v (Fin.last (k + ℓ)) ∈ P :=
    (P.smul_mem_iff_of_isUnit hc).mp ((P.add_mem_iff_right hu).mp hw')
  refine top_unique (h.span_sup_range ▸ sup_le (Submodule.span_le.mpr ?_) ?_)
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · induction x using Fin.addCases with
      | left m => exact hD _ (Or.inl (Or.inl ⟨m, rfl⟩))
      | right n =>
        induction n using Fin.lastCases with
        | last => rwa [Fin.natAdd_last]
        | cast m => simpa using hV (f.e m)
    · induction x using Fin.addCases with
      | left m => exact hD _ (Or.inl (Or.inr ⟨m, rfl⟩))
      | right n =>
        induction n using Fin.lastCases with
        | last => rwa [Fin.natAdd_last]
        | cast m => simpa using hV (f.f m)
  · rintro _ ⟨x, rfl⟩
    simpa using hV (i x)

/-- **The ambient Bessel datum of a framed relevant pair.** The ambient embedding `V → X` of a
frame of index `ℓ` and a hyperbolic frame of rank `k + ℓ + 1` has a frame of index `k`: the
Bessel datum of index `k` in `X` given by the first `k` hyperbolic pairs `uₘ`, `vₘ` and the
anisotropic vector `u_a - (Q w / 2) v_a`, whose Bessel space is the image of `V`. -/
noncomputable def ambientFrame : OrthogonalRelevantFrame (f.ambientEmbedding h) k :=
  ofBesselDatum (f.ambientDatum h)
    (by rw [apply_ambientDatum_w]; exact f.isUnit_apply_w.neg)
    (f.ambientEmbedding_injective h) (f.range_ambientEmbedding_le h)
    (f.span_sup_range_ambientEmbedding h)

private theorem toOrthogonalBesselDatum_ambientFrame :
    (f.ambientFrame h).toOrthogonalBesselDatum = f.ambientDatum h :=
  toOrthogonalBesselDatum_ofBesselDatum _ _ _ _ _

@[simp]
theorem ambientFrame_e (m : Fin k) : (f.ambientFrame h).e m = h.u (Fin.castAdd (ℓ + 1) m) :=
  by rw [toOrthogonalBesselDatum_ambientFrame]; rfl

@[simp]
theorem ambientFrame_f (m : Fin k) : (f.ambientFrame h).f m = h.v (Fin.castAdd (ℓ + 1) m) :=
  by rw [toOrthogonalBesselDatum_ambientFrame]; rfl

@[simp]
theorem ambientFrame_w :
    (f.ambientFrame h).w =
      h.u (Fin.last (k + ℓ)) - (⅟2 * Q f.w) • h.v (Fin.last (k + ℓ)) :=
  by rw [toOrthogonalBesselDatum_ambientFrame]; rfl

/-- The anisotropic vector of the ambient datum has value `-Q w`. -/
theorem apply_ambientFrame_w : QX (f.ambientFrame h).w = -Q f.w :=
  by rw [toOrthogonalBesselDatum_ambientFrame, apply_ambientDatum_w]

end OrthogonalRelevantFrame

end TauCeti
