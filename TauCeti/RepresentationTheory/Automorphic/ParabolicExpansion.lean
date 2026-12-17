/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.FaceCoefficient
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Gallery
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Simultaneous parabolic expansion of an Arthur family

For a fixed Levi, each chamber gives its own expansion (17.9). To split a product
as in (17.8), one needs a *single* function `d'_Q` for every parabolic `Q`, valid for
all chambers inside `Q`. Here we index parabolics by the distinct closed faces of
the dual chambers of the simple coroot bases.

Only agreement on adjacent walls is imposed on the smooth members. A gallery
through a face propagates that agreement to the whole linear space of the face,
including the central directions. The comparison of coroot covolumes on a shared
face then identifies the coefficients as functions on the ambient parameter space.
The construction combines `LinearIndependent.exists_contDiff_isCorootExpansion`
with `Module.Basis.eq_of_dualFace_eq_of_isCorootExpansion`.

With the same coefficient in every incident chamber, one can collect the terms
of the product by face. We prove the resulting splitting identity off the walls
and, given continuous regularizations of the partial sums, on the entire space.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.4, (17.8)–(17.9), pp. 97–98.
-/

public section

open Finset MeasureTheory Module Submodule
open scoped RealInnerProductSpace ContDiff

attribute [local instance] Module.Finite.span_range

namespace TauCeti

variable {E F P : Type*} {ι : P → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Submodule ℝ E} (b : ∀ p, Basis (ι p) ℝ W) (cross : ∀ p, ι p → P) [Finite P]
  (hadj : ∀ p i, ∃ j, (b p).dualFacet i = (b (cross p i)).dualFacet j ∧
    (b p).repr (b (cross p i) j) i < 0)
  (hdisj : ∀ p q (z : Dual ℝ W), (∀ i, 0 < z (b p i)) → (∀ i, 0 < z (b q i)) → p = q)
  {d : P → E → F} (hwall : ∀ p i x, ⟪(b p i : E), x⟫ = 0 → d (cross p i) x = d p x)

include hadj hwall

/-- Suppose the open chamber of `q` is disjoint from all other open chambers and
its closed chamber contains the face of `p` indexed by `s`. For a family agreeing on
adjacent walls, `d p` and `d q` then agree on the full subspace perpendicular to
the coroots indexed by `s`. -/
theorem eqOn_of_dualFace_subset {p q : P} {s : Set (ι p)}
    (hq : ∀ r (z : Dual ℝ W), (∀ i, 0 < z (b r i)) → (∀ i, 0 < z (b q i)) → r = q)
    (h : ∀ z ∈ (b p).dualFace s, ∀ i, 0 ≤ z (b q i)) :
    Set.EqOn (d p) (d q) {x | ∀ i ∈ s, ⟪(b p i : E), x⟫ = 0} := by
  have hpath := reflTransGen_of_dualFacet_eq b cross hadj ((b p).dualFace s)
    (p := p) hq (fun _ hz ↦ ((b p).mem_dualFace_iff.mp hz).2) h
  intro x hx
  refine eq_of_reflTransGen_dualFacet b cross hpath ((innerₗ E x).comp W.subtype)
    (d := fun r ↦ d r x) (fun i hi ↦ ?_) (fun r i hi ↦ hwall r i x ?_)
  · simpa [real_inner_comm x] using hx i hi
  simpa [real_inner_comm x] using hi

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]

include hdisj in
/-- **Simultaneous expansion (17.9).** For given Haar measures on the coroot
subspaces, a smooth wall-compatible family admits one smooth coefficient per
geometric face. These functions are unique even among continuous coefficients
satisfying the projection and cleared expansion identities in every chamber. -/
theorem exists_contDiff_isCorootExpansion_of_wall
    (μ : ∀ U : Submodule ℝ E, Measure U)
    [hμ : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], (μ U).IsAddHaarMeasure]
    (hd : ∀ p, ContDiff ℝ ∞ (d p)) :
    let face := fun u : Σ p, Finset (ι p) ↦ (b u.1).dualFace ↑(u.2ᶜ)
    let Q := Set.rangeFactorization face
    ∃ q : Set.range face → E → F, (∀ a, ContDiff ℝ ∞ (q a)) ∧
      (∀ p, (b p).linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _)
        (d p) (fun t ↦ q (Q ⟨p, t⟩))) ∧
      ∀ r, (∀ p, (b p).linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _)
        (d p) (fun t ↦ r (Q ⟨p, t⟩))) → r = q := by
  intro face Q
  choose f hf hex hu using fun p ↦
    (b p).linearIndependent_coe_basis.exists_contDiff_isCorootExpansion (fun _ ↦ μ _) (hd p)
  let g := fun u : Σ p, Finset (ι p) ↦ f u.1 u.2
  have hfac : Function.FactorsThrough g Q := by
    rintro ⟨p, t⟩ ⟨p', t'⟩ he
    have h : (b p).dualFace ↑(tᶜ) = (b p').dualFace ↑(t'ᶜ) := congrArg Subtype.val he
    apply (b p).eq_of_dualFace_eq_of_isCorootExpansion μ (hμ := hμ) (b p') h _ (hex p) (hex p')
    have hsub := eqOn_of_dualFace_subset b cross hadj hwall
      (p := p) (q := p') (s := ↑(tᶜ)) (fun r ↦ hdisj r p') fun _ hz ↦
        ((b p').mem_dualFace_iff.mp (h.subset hz)).2
    simpa only [mem_coe, mem_compl] using hsub
  let q := Function.extend Q g 0
  have he (p) (t : Finset (ι p)) : q (Q ⟨p, t⟩) = f p t := hfac.extend_apply _ _
  have hQ : Function.Surjective Q := Set.rangeFactorization_surjective
  refine ⟨q, fun a ↦ ?_, fun p ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨⟨p, t⟩, rfl⟩ := hQ a
    rw [he]
    exact hf p t
  · simp_rw [he]
    exact hex p
  funext a
  obtain ⟨⟨p, t⟩, rfl⟩ := hQ a
  rw [he]
  exact congrFun (hu p _ (hr p)) t

end TauCeti

namespace TauCeti.ArthurFamily.IsChamberExpansion

variable {E F P Q : Type*} {ι : P → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype P] [Fintype Q] [DecidableEq Q]
  [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  {ℓ : ∀ p, ι p → E →L[ℝ] ℝ} {a : ∀ p, Finset (ι p) → ℂˣ}
  {π : ∀ p, Finset (ι p) → E →L[ℝ] E} {d : P → E → F} {q : Q → E → F}
  (face : (Σ p, Finset (ι p)) → Q)
  (h : ∀ p, IsChamberExpansion (ℓ p) (a p) (π p) (d p) (fun t ↦ q (face ⟨p, t⟩)))

include h

/-- **Splitting off the walls.** In the simultaneous expansion, `face ⟨p, t⟩`
indexes the common coefficient of the face with free coordinates `t` in chamber `p`.
The inner sum uses the complementary coordinates and their own normalizations.
At a regular parameter no smoothness or compatibility is needed of the scalar factors. -/
theorem sum_inv_theta_smul_eq_sum_fiberwise (c : P → ℂ) {x : E}
    (hx : ∀ p i, ℓ p i x ≠ 0) :
    ∑ p, (theta (ℓ p) univ (a p ∅) x)⁻¹ • c p • d p x =
      ∑ y, (∑ u : {u // face u = y},
        c u.val.1 / theta (ℓ u.val.1) u.val.2ᶜ (a u.val.1 u.val.2) x) • q y x := by
  let w := fun u : Σ p, Finset (ι p) ↦ c u.1 / theta (ℓ u.1) u.2ᶜ (a u.1 u.2) x
  calc
    _ = ∑ u, w u • q (face u) x := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [smul_comm, (h p).inv_theta_smul_eq_sum (hx p), smul_sum]
      simp only [w, div_eq_mul_inv, mul_smul]
    _ = _ := by
      rw [← Fintype.sum_fiberwise face]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [sum_smul]
      exact sum_congr rfl fun u _ ↦ by rw [u.property]

/-- **Parabolic splitting (17.8).** Suppose `C y` continuously regularizes the
partial sum for each face. A continuous function regularizes the product exactly
when it is the sum of these partial regularizations acting on the face coefficients.
In particular the identity holds at zero. -/
theorem eq_sum_iff_of_continuous (hℓ : ∀ p i, ℓ p i ≠ 0) (c : P → E → ℂ)
    {C : Q → E → ℂ} (hC : ∀ y, Continuous (C y))
    (hreg : ∀ y x, (∀ p i, ℓ p i x ≠ 0) →
      C y x = ∑ u : {u // face u = y},
        c u.val.1 x / theta (ℓ u.val.1) u.val.2ᶜ (a u.val.1 u.val.2) x)
    {g : E → F} (hg : Continuous g) :
    g = (fun x ↦ ∑ y, C y x • q y x) ↔
      ∀ x, (∀ p i, ℓ p i x ≠ 0) →
        g x = ∑ p, (theta (ℓ p) univ (a p ∅) x)⁻¹ • c p x • d p x := by
  have hd := ContinuousLinearMap.dense_setOf_forall_apply_ne_zero
    (f := fun u : Σ p, ι p ↦ ℓ u.1 u.2) (fun u ↦ hℓ u.1 u.2)
  simp only [Sigma.forall] at hd
  have he (x) (hx : ∀ p i, ℓ p i x ≠ 0) :
      ∑ p, (theta (ℓ p) univ (a p ∅) x)⁻¹ • c p x • d p x = ∑ y, C y x • q y x := by
    rw [sum_inv_theta_smul_eq_sum_fiberwise face h (fun p ↦ c p x) hx]
    exact sum_congr rfl fun y _ ↦ by rw [hreg y x hx]
  refine ⟨fun h' x hx ↦ by rw [h']; exact (he x hx).symm, fun h' ↦ ?_⟩
  refine Continuous.ext_on hd hg (continuous_finsetSum _ fun y _ ↦ ?_)
    (fun x hx ↦ (h' x hx).trans (he x hx))
  by_cases hy : ∃ u, face u = y
  · obtain ⟨⟨p, t⟩, rfl⟩ := hy
    exact (hC _).smul ((h p).continuous t)
  -- Unused labels have zero partial sum, so no regularity of their q is required.
  have hzero : C y = 0 := by
    have : IsEmpty {u // face u = y} := ⟨fun u ↦ hy ⟨_, u.property⟩⟩
    exact Continuous.ext_on hd (hC y) continuous_zero fun x hx ↦ by simp [hreg y x hx]
  simp only [hzero, Pi.zero_apply, zero_smul]
  exact continuous_const

end TauCeti.ArthurFamily.IsChamberExpansion
