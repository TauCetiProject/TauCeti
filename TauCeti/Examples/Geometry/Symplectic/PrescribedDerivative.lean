/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph

/-!
# Examples: symplectic neighbourhood germs along `T² × {0}` depend on the ambient derivative

Let `Q` be a compact embedded submanifold of a symplectic manifold `M`. The theorem on symplectic
neighbourhood germs with a prescribed ambient derivative
(`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq`) takes two pieces of data along `Q`:
the restriction `f` of the germ to `Q`, and its full ambient differential `A_q` at every point of
`Q`, a linear symplectic isomorphism extending `df_q`. This file shows on an explicit example that
the germ is not determined by `f` alone, so that the theorem has to take `A` as data.

Let `M = T² × ℝ²`, where `T² = (ℝ / ℤ)²` carries its standard symplectic form and `ℝ²` the area
form `dx ∧ dy`, with the product form `ω` (`TauCeti.Examples.PrescribedDerivative.torusPlaneForm`),
and let `Q = T² × {0}`, embedded by the zero section `x ↦ (x, 0)`
(`TauCeti.Examples.PrescribedDerivative.zeroSection`). Take `f = id`.

* **The data `A = id`** are realized by the identity of `M`.
* **The data `A = id ⊕ (-id)`** on `T(T²) ⊕ T(ℝ²)` are realized by the reflection
  `R (x, y) = (x, -y)` (`TauCeti.Examples.PrescribedDerivative.reflection`). It preserves `ω`
  (`TauCeti.Examples.PrescribedDerivative.mpullback_reflection_torusPlaneForm`), since `-id`
  preserves `dx ∧ dy` and the two factors are `ω`-orthogonal. It fixes `Q` pointwise
  (`TauCeti.Examples.PrescribedDerivative.reflection_zeroSection`), and its differential is
  `(u, v) ↦ (u, -v)` everywhere (`TauCeti.Examples.PrescribedDerivative.mfderiv_reflection`). In
  particular `A` extends the differential of the inclusion of `Q`
  (`TauCeti.Examples.PrescribedDerivative.mfderiv_reflection_mfderiv_zeroSection`).
* **The germ depends on `A`.** A germ along `Q` determines the ambient differentials at the points
  of `Q`, so no map with differential `id` at a point of `Q` has the germ of a map with
  differential `id ⊕ (-id)` there
  (`TauCeti.Examples.PrescribedDerivative.not_eventuallyEq_of_mfderiv_eq`). Hence the identity
  and `R` are two symplectic neighbourhood maps along `Q` which agree on `Q` but have different
  germs along `Q`
  (`TauCeti.Examples.PrescribedDerivative.exists_isSymplecticMapOn_not_eventuallyEq`).

By `TauCeti.SmoothTwoForm.eqOn_and_forall_mfderiv_eq_iff_exists_eventuallyEq_comp`, two symplectic
neighbourhood maps with the same `f` and the same `A` differ by a symplectic germ fixing `Q` with
identity differential; the example shows that the differential cannot be dropped from that
statement.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 8.4 and the neighbourhood-equivalence germs of Lectures 7 and 8.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.Examples.PrescribedDerivative

/-- The torus `T² = (ℝ / ℤ)²`, written `∀ i : Unit ⊕ Unit, AddCircle 1` as the standard
symplectic torus with one pair of coordinates (`TauCeti.torusSymplecticForm`). -/
abbrev Torus := ∀ _ : Unit ⊕ Unit, AddCircle (1 : ℝ)

/-- The product symplectic form on `T² × ℝ²` of the standard symplectic form of the torus and the
area form `dx ∧ dy` of the plane. -/
def torusPlaneForm :
    SmoothTwoForm ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ))
      (Torus × (ℝ × ℝ)) :=
  SmoothTwoForm.prod (torusSymplecticForm fun _ ↦ 1) (stdSymplecticForm (V := ℝ)).constSmooth

/-- The product form on `T² × ℝ²` is symplectic. -/
theorem isSymplectic_torusPlaneForm : torusPlaneForm.IsSymplectic :=
  (isSymplectic_torusSymplecticForm _).prod (SymplecticForm.isSymplectic_constSmooth _)

/-- The zero section `x ↦ (x, 0)`, embedding the torus `T²` as `T² × {0}` in `T² × ℝ²`. -/
def zeroSection : SmoothEmbedding (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ))
    ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) ∞ Torus
    (Torus × (ℝ × ℝ)) :=
  SmoothEmbedding.ofIsSmoothEmbedding (fun x ↦ (x, 0))
    (ContMDiff.isSmoothEmbedding_graph (f := fun _ ↦ (0 : ℝ × ℝ)) contMDiff_const)

/-- The zero section sends `x` to `(x, 0)`. -/
@[simp]
theorem zeroSection_apply (x : Torus) : zeroSection x = (x, 0) :=
  SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ x

/-- The differential of the zero section is `u ↦ (u, 0)`. -/
@[simp]
theorem mfderiv_zeroSection (x : Torus)
    (u : TangentSpace (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) x) :
    mfderiv (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ))
      ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) zeroSection x u =
      (u, 0) := by
  rw [show (zeroSection : Torus → Torus × (ℝ × ℝ)) = fun y ↦ (y, 0) from funext zeroSection_apply,
    mfderiv_prod_left]
  -- The tangent spaces are the model spaces, on which `inl` sends `u` to `(u, 0)`.
  rfl

/-- The reflection `R (x, y) = (x, -y)` of `T² × ℝ²` in the zero section, the product of the
identity of the torus with the negation of the plane. -/
def reflection : (Torus × (ℝ × ℝ)) ≃ₘ⟮(ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod
    𝓘(ℝ, ℝ × ℝ), (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)⟯
    (Torus × (ℝ × ℝ)) :=
  (Diffeomorph.refl _ Torus ∞).prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph

/-- The reflection is the product map `id × (-id)`. -/
theorem coe_reflection : (reflection : Torus × (ℝ × ℝ) → Torus × (ℝ × ℝ)) =
    Prod.map id (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) := by
  rw [reflection, Diffeomorph.coe_prodCongr, Diffeomorph.coe_refl,
    ContinuousLinearEquiv.coe_toDiffeomorph]

/-- The reflection sends `(x, y)` to `(x, -y)`. -/
@[simp]
theorem reflection_apply (p : Torus × (ℝ × ℝ)) : reflection p = (p.1, -p.2) := by
  rw [coe_reflection, Prod.map_apply, id_eq, ContinuousLinearEquiv.neg_apply]

/-- **The reflection preserves the product form.** Negation preserves the area form `dx ∧ dy` of
the plane, and the reflection is the identity on the torus factor. -/
theorem mpullback_reflection_torusPlaneForm :
    SmoothForm.mpullback reflection reflection.contMDiff torusPlaneForm = torusPlaneForm := by
  have hneg : SymplecticForm.IsSymplectomorphism (stdSymplecticForm (V := ℝ)) stdSymplecticForm
      (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ).toLinearEquiv :=
    SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ by simp; ring
  -- The reflection is the product map `id × (-id)`, and pullbacks of product forms along product
  -- maps are computed factorwise.
  calc SmoothForm.mpullback reflection reflection.contMDiff torusPlaneForm
      = SmoothForm.mpullback (Prod.map id (ContinuousLinearEquiv.neg ℝ).toDiffeomorph)
          (contMDiff_id.prodMap (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.contMDiff)
          torusPlaneForm := by
        simp only [coe_reflection, ContinuousLinearEquiv.coe_toDiffeomorph]
    _ = torusPlaneForm := by
      rw [torusPlaneForm, SmoothTwoForm.mpullback_prodMap_prod contMDiff_id
          (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.contMDiff, SmoothForm.mpullback_id,
        LinearMap.id_apply, hneg.mpullback_constSmooth]

/-- The reflection is a symplectomorphism of `T² × ℝ²`. -/
theorem isSymplectomorphism_reflection :
    torusPlaneForm.IsSymplectomorphism torusPlaneForm reflection :=
  SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq.2 mpullback_reflection_torusPlaneForm

/-- The reflection fixes the zero section `T² × {0}` pointwise. -/
theorem reflection_zeroSection (x : Torus) : reflection (zeroSection x) = zeroSection x := by
  rw [zeroSection_apply, reflection_apply, neg_zero]

/-- **The differential of the reflection is `id ⊕ (-id)`**: at every point it sends a tangent
vector `(u, v)` of `T² × ℝ²` to `(u, -v)`. -/
@[simp]
theorem mfderiv_reflection (p : Torus × (ℝ × ℝ))
    (w : TangentSpace ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) p) :
    mfderiv ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ))
      ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) reflection p w =
      (w.1, -w.2) := by
  rw [coe_reflection, mfderiv_prodMap mdifferentiableAt_id
      (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ).mdifferentiableAt, mfderiv_id,
    ContinuousLinearEquiv.mfderiv_eq]
  -- The tangent spaces are the model spaces, on which `id.prodMap (-id)` acts componentwise.
  rfl

/-- **The data `id ⊕ (-id)` extend the differential of the inclusion of `T² × {0}`**: the
differential of the reflection at a point of the zero section fixes the tangent vectors of the zero
section. -/
theorem mfderiv_reflection_mfderiv_zeroSection (x : Torus)
    (u : TangentSpace (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) x) :
    mfderiv ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ))
      ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) reflection
        (zeroSection x)
        (mfderiv (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ))
          ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) zeroSection x u) =
      mfderiv (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ))
        ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) zeroSection x u := by
  rw [mfderiv_reflection, mfderiv_zeroSection, neg_zero]
  -- Both sides are the pair `(u, 0)` of the model space.
  rfl

/-- **A germ along `T² × {0}` determines the ambient differential there.** If at some point of the
zero section a map `Φ₁` has differential `id` and a map `Φ₂` has differential `id ⊕ (-id)`, then
`Φ₁` and `Φ₂` do not agree on any neighbourhood of `T² × {0}`. -/
theorem not_eventuallyEq_of_mfderiv_eq {Φ₁ Φ₂ : Torus × (ℝ × ℝ) → Torus × (ℝ × ℝ)} (x : Torus)
    (h₁ : ∀ w, mfderiv ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ))
      ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) Φ₁ (zeroSection x) w = w)
    (h₂ : ∀ w, mfderiv ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ))
      ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) Φ₂ (zeroSection x) w =
        (w.1, -w.2)) :
    ¬ Φ₁ =ᶠ[𝓝ˢ (range zeroSection)] Φ₂ := by
  intro h
  -- Equal germs along the zero section have equal differentials at its points; compare them on
  -- the vertical vector `(0, (1, 0))`.
  have hd := (h.filter_mono (nhds_le_nhdsSet (mem_range_self x))).mfderiv_eq
    (I := (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ))
    (I' := (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ))
  have hv : ((0, (1, 0)) : (Unit ⊕ Unit → ℝ) × (ℝ × ℝ)) = (0, (-1, 0)) := by
    have e₁ := h₁ (0, (1, 0))
    rw [hd] at e₁
    -- The cast between the tangent spaces at `Φ₂ (x, 0)` and `Φ₁ (x, 0)` is the identity of the
    -- model space, so `e₁` and `h₂` compute the same vector.
    exact e₁.symm.trans ((h₂ (0, (1, 0))).trans (by rw [Prod.neg_mk, neg_zero]))
  norm_num [Prod.ext_iff] at hv

/-- **Symplectic neighbourhood germs along `T² × {0}` are not determined by their restriction.**
The identity and the reflection `(x, y) ↦ (x, -y)` are symplectic maps of `T² × ℝ²`, defined on
all of it, which both fix the zero section `T² × {0}` pointwise, but they have different germs
along it: their ambient differentials along `T² × {0}` are `id` and `id ⊕ (-id)`. -/
theorem exists_isSymplecticMapOn_not_eventuallyEq :
    ∃ Φ₁ Φ₂ : PartialDiffeomorph ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, ℝ × ℝ)) ((ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)).prod 𝓘(ℝ, ℝ × ℝ))
        (Torus × (ℝ × ℝ)) (Torus × (ℝ × ℝ)) ∞,
      range zeroSection ⊆ Φ₁.source ∧ range zeroSection ⊆ Φ₂.source ∧
      torusPlaneForm.IsSymplecticMapOn torusPlaneForm Φ₁ Φ₁.source ∧
      torusPlaneForm.IsSymplecticMapOn torusPlaneForm Φ₂ Φ₂.source ∧
      (∀ x, Φ₁ (zeroSection x) = zeroSection x) ∧ (∀ x, Φ₂ (zeroSection x) = zeroSection x) ∧
      ¬ (Φ₁ : Torus × (ℝ × ℝ) → Torus × (ℝ × ℝ)) =ᶠ[𝓝ˢ (range zeroSection)] Φ₂ := by
  refine ⟨(Diffeomorph.refl _ _ ∞).toPartialDiffeomorph, reflection.toPartialDiffeomorph,
    by simp, by simp, by simp, ?_, fun x ↦ by simp, fun x ↦ by simp, ?_⟩
  · simpa using isSymplectomorphism_reflection.isSymplecticMap.isSymplecticMapOn univ
  · refine not_eventuallyEq_of_mfderiv_eq (Classical.arbitrary _) (fun w ↦ ?_) (fun w ↦ ?_)
    · rw [Diffeomorph.coe_toPartialDiffeomorph, Diffeomorph.coe_refl, mfderiv_id]
      -- The identity of the tangent space at `(x, 0)` fixes `w`.
      rfl
    · rw [Diffeomorph.coe_toPartialDiffeomorph, mfderiv_reflection]

end TauCeti.Examples.PrescribedDerivative
