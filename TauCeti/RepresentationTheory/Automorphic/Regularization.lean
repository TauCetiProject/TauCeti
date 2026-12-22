/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Complex.ImaginaryAxis
public import TauCeti.RepresentationTheory.Automorphic.AdjacentWall
public import TauCeti.RepresentationTheory.Automorphic.ArthurFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Projectivization.Independence
import TauCeti.Analysis.LocallyConvex.SeparatingDual

/-!
# Regularizing Arthur families from simple coroot bases

Let `V` be the relative height space inside `E`. Members are smooth functions on the
imaginary dual of `E`, parametrized by its real dual. The denominators use the restriction
to `V`, while the members may also depend on central directions. Each chamber supplies its
own basis of simple coroots in `V`.

A flag is a chamber together with a simple coroot. Crossing the corresponding facet
permutes the flags. We require equality of the two closed facets, opposite orientations
of the normals and agreement of the members on the wall. These conditions suffice for
regularization with the actual lattice covolumes in one fixed Haar measure.

The proof groups flags by the projective class of the normal. It derives the signed
cancellation in `TauCeti.ArthurFamily.IsCompatible` by evaluating the two deleted factors
in the same transverse direction. No choices of equations or transverse directions occur
in the resulting sum.

`TauCeti.ArthurFamily.IsCorootFamily.restrict` applies the construction on a face with
the corresponding smaller coroot bases. In relative rank one, if each family has a common
value at zero across all chambers, the zero value of their product splits by the derivative
product rule, including for noncommuting operator families.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.1 and (17.8), pp. 93–98.
-/

public noncomputable section

open Finset MeasureTheory Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace TauCeti.ArthurFamily

variable {V : Submodule ℝ E} {P : Type*} {ι : P → Type*} {F : Type*}

/-- Wall agreement for a family on chambers with simple coroot bases `b`.
The permutation `τ` pairs each flag with an adjacent flag. Its cycles need not have
length two. Smoothness is in the real parameter underlying the imaginary dual. -/
structure IsCorootFamily [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ∀ p, Basis (ι p) ℝ V) (τ : Equiv.Perm (Σ p, ι p)) (c : P → StrongDual ℝ E → F) :
    Prop where
  /-- The two chambers have the same closed facet. -/
  facet : ∀ u, (b u.1).dualFacet u.2 = (b (τ u).1).dualFacet (τ u).2
  /-- Their normals point to opposite sides. -/
  neg : ∀ u, (b u.1).repr (b (τ u).1 (τ u).2) u.2 < 0
  /-- Each member is smooth. -/
  smooth : ∀ p, ContDiff ℝ ∞ (c p)
  /-- Adjacent members agree on the entire hyperplane in the ambient dual annihilating the
  distinguished coroot, including the central directions. -/
  wall : ∀ u (x : StrongDual ℝ E), x (b u.1 u.2) = 0 → c (τ u).1 x = c u.1 x

namespace IsCorootFamily

variable {b : ∀ p, Basis (ι p) ℝ V} {τ : Equiv.Perm (Σ p, ι p)}

/-- Pointwise multiplication preserves the family condition, also for operator products. -/
theorem mul [NormedRing F] [NormedAlgebra ℝ F] {c d : P → StrongDual ℝ E → F}
    (hc : IsCorootFamily b τ c) (hd : IsCorootFamily b τ d) :
    IsCorootFamily b τ (fun p x ↦ c p x * d p x) where
  facet := hc.facet
  neg := hc.neg
  smooth p := (hc.smooth p).mul (hd.smooth p)
  wall u x hx := by rw [hc.wall u x hx, hd.wall u x hx]

section Restriction

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {c : P → StrongDual ℝ E → F}

/-- Restriction to a collection of chambers with selected simple coroots. The selected
vectors must be bases of a common subspace, and crossing any selected wall must induce
the prescribed permutation of the smaller flags. -/
theorem restrict_of_perm (h : IsCorootFamily b τ c) {Q : Type*} (f : Q → P)
    (s : ∀ q, Set (ι (f q))) (σ : Equiv.Perm (Σ q, s q))
    (hσ : ∀ u, (⟨f (σ u).1, (σ u).2.val⟩ : Σ p, ι p) = τ ⟨f u.1, u.2.val⟩)
    {W : Submodule ℝ E} (hW : W ≤ V) (d : ∀ q, Basis (s q) ℝ W)
    (hd : ∀ q i, Submodule.inclusion hW (d q i) = b (f q) i.val) :
    IsCorootFamily d σ (fun q ↦ c (f q)) := by
  have he (u) : (b (f u.1)).dualFacet u.2.val =
      (b (f (σ u).1)).dualFacet (σ u).2.val := by
    have hf := h.facet ⟨f u.1, u.2.val⟩
    rw [← hσ] at hf
    exact hf
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun p ↦ h.smooth (f p), fun u x hx ↦ ?_⟩
  · have him (p) (i) := (b (f p)).image_dualFacet (d p) (Submodule.inclusion hW)
      (Function.Embedding.subtype _) (hd p) i
    rw [← him, ← him]
    exact congrArg (Set.image (Submodule.inclusion hW).dualMap) (he u)
  · let r := (b (f u.1)).repr (b (f (σ u).1) (σ u).2.val) u.2.val
    have hr : d (σ u).1 (σ u).2 = r • d u.1 u.2 := by
      apply Submodule.inclusion_injective hW
      rw [map_smul, hd, hd]
      exact (b (f u.1)).eq_smul_of_dualFacet_subset _ (he u).subset
    rw [hr, map_smul, Basis.repr_self, smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
    have hn := h.neg ⟨f u.1, u.2.val⟩
    rw [← hσ] at hn
    exact hn
  · have hw := h.wall ⟨f u.1, u.2.val⟩ x
    rw [← hσ] at hw
    apply hw
    dsimp only
    rw [← hd u.1 u.2, Submodule.coe_inclusion]
    exact hx

/-- Restriction to the face containing `η` in its relative interior. For each incident
chamber keep exactly the simple coroots killed by `η`. Given these bases of a common
subspace `W`, the members on the incident chambers form a family for `W` on the same
ambient dual. Its regularization uses just the partial denominators on `W`. -/
theorem restrict (h : IsCorootFamily b τ c) (η : V →ₗ[ℝ] ℝ) {W : Submodule ℝ E} (hW : W ≤ V)
    (d : ∀ p : {p // ∀ i, 0 ≤ η (b p i)}, Basis {i // η (b p.val i) = 0} ℝ W)
    (hd : ∀ p i, Submodule.inclusion hW (d p i) = b p.val i.val) :
    IsCorootFamily d (Basis.dualFacetPerm b τ h.facet η) (fun p ↦ c p.val) :=
  h.restrict_of_perm Subtype.val (fun p ↦ {i | η (b p.val i) = 0}) _
    (Basis.dualFacetPerm_apply b τ h.facet η) hW d hd

end Restriction

section Walls

open scoped LinearAlgebra.Projectivization

variable (b)

private def normalLine (u : Σ p, ι p) : ℙ ℝ V :=
  Projectivization.mk ℝ (b u.1 u.2) ((b u.1).ne_zero u.2)

private abbrev Wall := ↥(Set.range (normalLine b))

private def wallEmbedding (p : P) : ι p ↪ Wall b where
  toFun i := ⟨normalLine b ⟨p, i⟩, ⟨⟨p, i⟩, rfl⟩⟩
  inj' := by
    have h := Projectivization.independent_iff.mp
      (Projectivization.Independent.mk (b p) (b p).ne_zero (b p).linearIndependent)
    exact fun _ _ hij ↦ h.injective (congrArg (fun w : Wall b ↦ w.val.rep) hij)

private def equation (w : Wall b) : StrongDual ℝ E →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (w.val.rep : E)

private theorem equation_apply (w : Wall b) (x : StrongDual ℝ E) :
    equation b w x = x w.val.rep :=
  ContinuousLinearMap.apply_apply (w.val.rep : E) x

private theorem apply_eq_zero_iff (p : P) (i : ι p) (x : StrongDual ℝ E) :
    equation b (wallEmbedding b p i) x = 0 ↔ x (b p i) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (b p i) ((b p).ne_zero i)
  simp only [equation_apply, wallEmbedding, Function.Embedding.coeFn_mk, normalLine, ← ha,
    Units.smul_def]
  simp

private theorem regular_iff (x : StrongDual ℝ E) :
    (∀ w, equation b w x ≠ 0) ↔ ∀ p i, x (b p i) ≠ 0 := by
  constructor
  · exact fun h p i ↦ (apply_eq_zero_iff b p i x).not.mp (h _)
  · rintro h ⟨_, ⟨⟨p, i⟩, rfl⟩⟩
    exact (apply_eq_zero_iff b p i x).not.mpr (h p i)

variable [∀ p, Fintype (ι p)]

private def walls (p : P) : Finset (Wall b) := univ.map (wallEmbedding b p)

private def wallEquiv (p : P) : ι p ≃ walls b p :=
  (Equiv.subtypeUnivEquiv (fun i ↦ mem_univ i)).symm.trans (equivMap (wallEmbedding b p) univ)

private theorem wallEquiv_symm (p : P) (k : walls b p) :
    wallEmbedding b p ((wallEquiv b p).symm k) = k.val :=
  congrArg Subtype.val ((wallEquiv b p).apply_symm_apply k)

-- A chamber incident to a wall determines a unique flag above that wall.
private def flagEquiv (w : Wall b) :
    {p // w ∈ walls b p} ≃ {u // normalLine b u = w.val} where
  toFun p := ⟨⟨p.val, (wallEquiv b p.val).symm ⟨w, p.property⟩⟩,
    congrArg Subtype.val (wallEquiv_symm b p.val ⟨w, p.property⟩)⟩
  invFun u := ⟨u.val.1, mem_map.mpr ⟨u.val.2, mem_univ _, Subtype.ext u.property⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨p, i⟩, hi⟩
    apply Subtype.ext
    refine congrArg (Sigma.mk p) ((wallEquiv b p).symm_apply_eq.mpr ?_)
    exact Subtype.ext (Subtype.ext hi.symm)

private theorem exists_perm (he : ∀ u, normalLine b (τ u) = normalLine b u) (w : Wall b) :
    ∃ σ : Equiv.Perm {p // w ∈ walls b p},
      ∀ p, (flagEquiv b w (σ p)).val = τ (flagEquiv b w p).val := by
  let e := flagEquiv b w
  let f : Equiv.Perm {u // normalLine b u = w.val} :=
    τ.subtypeEquiv fun u ↦ by rw [he]
  refine ⟨e.symm.permCongr f, fun p ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f (e p)))

end Walls

section Coordinates

variable (b) [∀ p, Fintype (ι p)]

-- Express each coroot evaluation as a constant times its unoriented real equation.
private theorem exists_factors (p : P) :
    ∃ r : walls b p → ℂ, ∀ (x : StrongDual ℝ E) (k : walls b p),
      V.imaginaryRestriction x ((b p).reindex (wallEquiv b p) k) =
        r k * equation b k x := by
  have h (k : walls b p) : ∃ a : ℝ, a • k.val.val.rep = (b p).reindex (wallEquiv b p) k := by
    rw [Basis.reindex_apply, ← Projectivization.mk_eq_mk_iff' ℝ _ _ ((b p).ne_zero _)
      k.val.val.rep_ne_zero, Projectivization.mk_rep]
    exact congrArg Subtype.val (wallEquiv_symm b p k)
  choose a ha using h
  refine ⟨fun k ↦ Complex.I * a k, fun x k ↦ ?_⟩
  simp only [← ha, map_smul, Submodule.imaginaryRestriction_apply, ContinuousLinearMap.coe_coe,
    equation_apply, Complex.real_smul, mul_assoc, mul_left_comm (a k : ℂ) Complex.I]

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]

-- The very same coefficient normalizes every deletion. A unit transverse vector
-- evaluates the omitted factor, including its sign and its imaginary unit.
open Classical in
private theorem exists_coefficient (p : P) :
    ∃ a : ℂ, (∀ x, theta (equation b) (walls b p) a x =
        (b p).arthurTheta μ (V.imaginaryRestriction x)) ∧
      ∀ (k : walls b p) (x y : StrongDual ℝ E), equation b k y = 1 →
        theta (equation b) ((walls b p).erase k.val) a x =
          V.imaginaryRestriction y (b p ((wallEquiv b p).symm k)) *
          (b p).arthurThetaReduced μ ((wallEquiv b p).symm k) (V.imaginaryRestriction x) := by
  obtain ⟨r, hr⟩ := exists_factors b p
  let d := (b p).reindex (wallEquiv b p)
  refine ⟨(∏ k, r k) / algebraMap ℝ ℂ (ZLattice.covolume (Submodule.span ℤ (Set.range d)) μ),
    fun x ↦ ?_, fun k x y hy ↦ ?_⟩
  · have e := d.arthurTheta_eq_mul_prod_of_apply_eq_mul μ (V.imaginaryRestriction x)
      (a := r) (x := fun w ↦ (equation b w x : ℂ)) (hr x)
    unfold d at e
    rw [Basis.arthurTheta_reindex] at e
    rw [theta_def]
    exact e.symm
  · have e := d.mul_arthurThetaReduced_eq_mul_prod_erase_of_apply_eq_mul μ
      (V.imaginaryRestriction x) (a := r) (x := fun w ↦ (equation b w x : ℂ)) k
      (fun j _ ↦ hr x j)
    have ey := hr y k
    rw [hy, Complex.ofReal_one, mul_one, Basis.reindex_apply] at ey
    rw [ey]
    unfold d at e
    rw [Basis.arthurThetaReduced_reindex] at e
    rw [theta_def]
    exact e.symm

variable {b} [NormedAddCommGroup F] [NormedSpace ℂ F] {c : P → StrongDual ℝ E → F}

open Classical in
private theorem exists_compatible (h : IsCorootFamily b τ c) :
    ∃ (a : P → ℂ) (σ : ∀ w, Equiv.Perm {p // w ∈ walls b p}),
      IsCompatible (equation b) (walls b) a σ c ∧
        ∀ p x, theta (equation b) (walls b p) (a p) x =
          (b p).arthurTheta μ (V.imaginaryRestriction x) := by
  choose a ha hr using exists_coefficient b μ
  have he (u) : normalLine b (τ u) = normalLine b u :=
    (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
      ⟨_, ((b u.1).eq_smul_of_dualFacet_subset _ (h.facet u).subset).symm⟩
  choose σ hσ using exists_perm b he
  have hzero (w) (p : {p // w ∈ walls b p}) (x : StrongDual ℝ E) (hx : equation b w x = 0) :
      x (b (flagEquiv b w p).val.1 (flagEquiv b w p).val.2) = 0 := by
    let u := (flagEquiv b w p).val
    have hw : wallEmbedding b u.1 u.2 = w := Subtype.ext (flagEquiv b w p).property
    apply (apply_eq_zero_iff b u.1 u.2 x).mp
    rw [hw]
    exact hx
  have htrans (w : Wall b) : ∃ x, equation b w x = 1 := by
    simp only [equation_apply]
    exact SeparatingDual.exists_eq_one (R := ℝ) (x := (w.val.rep : E))
      (fun hz ↦ w.val.rep_ne_zero (Subtype.ext hz))
  refine ⟨a, σ, ⟨?_, ?_, ?_, h.smooth, ?_⟩, ha⟩
  · intro w hw
    obtain ⟨x, hx⟩ := htrans w
    simp [hw] at hx
  · intro w z hne
    simp only [equation_apply]
    exact Projectivization.exists_strongDual_apply_eq_zero_and_apply_ne_zero
      (Subtype.val_injective.ne hne)
  · intro w p x hx
    obtain ⟨y, hy⟩ := htrans w
    let R := fun u : Σ p, ι p ↦ V.imaginaryRestriction y (b u.1 u.2) *
      (b u.1).arthurThetaReduced μ u.2 (V.imaginaryRestriction x)
    have he (q : {p // w ∈ walls b p}) :
        theta (equation b) ((walls b q).erase w) (a q) x = R (flagEquiv b w q).val :=
      hr q ⟨w, q.property⟩ x y hy
    rw [he, he, hσ]
    apply Basis.mul_arthurThetaReduced_eq_neg_of_dualFacet_eq _ μ _ _
      (h.facet _) (h.neg _) _ (V.imaginaryRestriction y)
    simp [hzero w p x hx]
  · intro w p x hx
    have hw := h.wall (flagEquiv b w p).val x (hzero w p x hx)
    rw [← hσ] at hw
    exact hw

end Coordinates

section Extension

open Filter
open scoped Topology

variable [∀ p, Fintype (ι p)] [Fintype P] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {c : P → StrongDual ℝ E → F} (h : IsCorootFamily b τ c)
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]

include h in
private theorem exists_extension :
    ∃ g : StrongDual ℝ E → F, ContDiff ℝ ∞ g ∧
      (∀ x : StrongDual ℝ E, (∀ p i, x (b p i) ≠ 0) →
        g x = ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction x))⁻¹ • c p x) ∧
      (∀ q : StrongDual ℝ E → F, Continuous q →
        (∀ x : StrongDual ℝ E, (∀ p i, x (b p i) ≠ 0) →
          q x = ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction x))⁻¹ • c p x) → q = g) ∧
      ∀ y : StrongDual ℝ E, (∀ p i, y (b p i) ≠ 0) →
        g 0 = ((finrank ℝ V).factorial : ℝ)⁻¹ •
          ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction y))⁻¹ •
            iteratedDeriv (finrank ℝ V) (fun t : ℝ ↦ c p (t • y)) 0 := by
  classical
  have : Finite (Wall b) := (Set.finite_range (normalLine b)).to_subtype
  obtain ⟨a, σ, hc, ha⟩ := h.exists_compatible μ
  refine ⟨hc.regularizedSum, hc.contDiff_regularizedSum, fun x hx ↦ ?_, fun q hq he ↦ ?_,
    fun y hy ↦ ?_⟩
  · simpa only [ha] using hc.regularizedSum_eq x ((regular_iff b x).mpr hx)
  · apply hc.eq_regularizedSum hq
    intro x hx
    simp only [ha, he x ((regular_iff b x).mp hx)]
  · have hcard (p : P) : (walls b p).card = finrank ℝ V := by
      rw [finrank_eq_card_basis (b p), walls, card_map, card_univ]
    simpa only [ha] using
      hc.regularizedSum_zero_eq_sum_iteratedDeriv hcard ((regular_iff b y).mpr hy)

/-- Arthur's smooth sum with a common measure `μ` on the relative space. Its evaluation
at the zero functional is the scalar or operator attached to the family. -/
def regularizedSum (h : IsCorootFamily b τ c) (μ : Measure V)
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] : StrongDual ℝ E → F :=
  (h.exists_extension μ).choose

include h

/-- The sum extends smoothly even where several coroot evaluations vanish. -/
theorem contDiff_regularizedSum : ContDiff ℝ ∞ (h.regularizedSum μ) :=
  (h.exists_extension μ).choose_spec.1

/-- Off the walls the denominators are the coroot products divided by their covolumes. -/
theorem regularizedSum_eq (x : StrongDual ℝ E) (hx : ∀ p i, x (b p i) ≠ 0) :
    h.regularizedSum μ x = ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction x))⁻¹ • c p x :=
  (h.exists_extension μ).choose_spec.2.1 x hx

/-- Uniqueness among continuous extensions. In particular, the sum is independent of
which matching of adjacent flags was used. -/
theorem eq_regularizedSum {g : StrongDual ℝ E → F} (hg : Continuous g)
    (he : ∀ x : StrongDual ℝ E, (∀ p i, x (b p i) ≠ 0) →
      g x = ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction x))⁻¹ • c p x) :
    g = h.regularizedSum μ :=
  (h.exists_extension μ).choose_spec.2.2.1 g hg he

/-- Reindexing and positively rescaling the simple coroots in each chamber leaves the
regularized sum unchanged, even if the two families use different wall pairings. -/
theorem regularizedSum_eq_of_sameRay {κ : P → Type*} [∀ p, Fintype (κ p)]
    {b' : ∀ p, Basis (κ p) ℝ V} {τ' : Equiv.Perm (Σ p, κ p)} (h' : IsCorootFamily b' τ' c)
    (e : ∀ p, ι p ≃ κ p) (he : ∀ p i, SameRay ℝ (b p i) (b' p (e p i))) :
    h.regularizedSum μ = h'.regularizedSum μ := by
  refine h'.eq_regularizedSum μ (h.contDiff_regularizedSum μ).continuous fun x hx ↦ ?_
  have hx' (p) (i) : x (b p i) ≠ 0 := by
    obtain ⟨r, -, hr⟩ := (he p i).exists_nonneg_left ((b p).ne_zero i)
    intro hz
    apply hx p (e p i)
    rw [← hr, Submodule.coe_smul, map_smul, hz, smul_zero]
  rw [h.regularizedSum_eq μ x hx']
  refine sum_congr rfl fun p _ ↦ ?_
  rw [(b p).arthurTheta_eq_of_sameRay μ _ (b' p) (e p) (he p)]

/-- Changing the measure on the relative space scales the regularized family
by the same factor as the coroot lattice covolumes, even on the walls. -/
theorem regularizedSum_eq_addHaarScalarFactor_smul (ν μ : Measure V)
    [ν.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts ν] [μ.IsAddHaarMeasure]
    (x : StrongDual ℝ E) :
    h.regularizedSum ν x =
      ((ν.addHaarScalarFactor μ : ℝ) : ℂ) • h.regularizedSum μ x := by
  symm
  refine congrFun (h.eq_regularizedSum ν
    ((h.contDiff_regularizedSum μ).continuous.const_smul _) ?_) x
  intro y hy
  rw [Pi.smul_apply, h.regularizedSum_eq μ y hy, smul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [smul_smul, Basis.arthurTheta_def, Basis.arthurTheta_def,
    Measure.addHaarScalarFactor_eq_mul ν μ (b p).addHaar]
  simp [mul_div_assoc]

/-- Limit of the original quotients through regular parameters, in particular at zero. -/
theorem tendsto_sum (x : StrongDual ℝ E) :
    Tendsto (fun y : StrongDual ℝ E ↦
        ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction y))⁻¹ • c p y)
      (𝓝[{y : StrongDual ℝ E | ∀ p i, y (b p i) ≠ 0}] x) (𝓝 (h.regularizedSum μ x)) :=
  (h.contDiff_regularizedSum μ).continuous.continuousWithinAt.tendsto.congr'
    (eventually_mem_nhdsWithin.mono fun y hy ↦ h.regularizedSum_eq μ y hy)

/-- The zero value along any regular direction. Only the term of order the relative
rank contributes, even if the ambient parameter space is larger. -/
theorem regularizedSum_zero_eq_sum_iteratedDeriv {y : StrongDual ℝ E}
    (hy : ∀ p i, y (b p i) ≠ 0) :
    h.regularizedSum μ 0 = ((finrank ℝ V).factorial : ℝ)⁻¹ •
      ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction y))⁻¹ •
        iteratedDeriv (finrank ℝ V) (fun t : ℝ ↦ c p (t • y)) 0 :=
  (h.exists_extension μ).choose_spec.2.2.2 y hy

/-- In positive relative rank the values at zero, weighted by inverse denominators
in a regular direction, cancel. These values may differ between components of the
chamber adjacency graph. -/
theorem sum_inv_arthurTheta_smul_apply_zero (hV : V ≠ ⊥) {y : StrongDual ℝ E}
    (hy : ∀ p i, y (b p i) ≠ 0) :
    ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction y))⁻¹ • c p 0 = 0 := by
  cases isEmpty_or_nonempty P with
  | inl => simp
  | inr hn =>
    obtain ⟨p⟩ := hn
    have := (b p).finiteDimensional_of_finite
    have hn : finrank ℝ V ≠ 0 := mt Submodule.finrank_eq_zero.mp hV
    let g := h.regularizedSum μ
    have hg := (h.contDiff_regularizedSum μ).continuous
    have he : (fun t : ℝ ↦ ∑ p, ((b p).arthurTheta μ (V.imaginaryRestriction y))⁻¹ •
        c p (t • y)) = fun t : ℝ ↦ (t : ℂ) ^ finrank ℝ V • g (t • y) := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℝ))
        (continuous_finsetSum _ fun p _ ↦ continuous_const.smul
          ((h.smooth p).continuous.comp (continuous_id.smul continuous_const)))
        ((Complex.continuous_ofReal.pow _).smul (hg.comp (continuous_id.smul continuous_const))) ?_
      intro t ht
      have ht' : t ≠ 0 := ht
      have hr : V.imaginaryRestriction (t • y : StrongDual ℝ E) =
          (t : ℂ) • V.imaginaryRestriction y := by
        ext1 v
        simp [mul_left_comm]
      dsimp only [g]
      rw [h.regularizedSum_eq μ _ (fun p i ↦ by simp [ht', hy]), hr, smul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [Basis.arthurTheta_smul, smul_smul]
      congr 1
      field_simp [Complex.ofReal_ne_zero.mpr ht']
    simpa [hn] using congrFun he 0

/-- With no simple coroots only the total mass of the zero space remains. For one
chamber and unit mass this recovers the member itself. -/
@[simp] theorem regularizedSum_of_isEmpty [∀ p, IsEmpty (ι p)] (x : StrongDual ℝ E) :
    h.regularizedSum μ x = ∑ p, (μ.real Set.univ : ℂ) • c p x := by
  rw [h.regularizedSum_eq μ x (fun _ i ↦ isEmptyElim i)]
  simp

end Extension

/-- **Rank-one splitting.** If the respective wall values at zero are common to all
chambers, the regularized product is the sum of the two mixed terms, with multiplication
in the original order. The coroot covolumes are already incorporated in the two sums. -/
theorem regularizedSum_mul_zero_of_finrank_eq_one [∀ p, Fintype (ι p)] [Fintype P]
    [NormedRing F] [NormedAlgebra ℂ F] {c d : P → StrongDual ℝ E → F}
    (hc : IsCorootFamily b τ c) (hd : IsCorootFamily b τ d)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hV : finrank ℝ V = 1) {c₀ d₀ : F} (hc₀ : ∀ p, c p 0 = c₀) (hd₀ : ∀ p, d p 0 = d₀) :
    (hc.mul hd).regularizedSum μ 0 =
      hc.regularizedSum μ 0 * d₀ + c₀ * hd.regularizedSum μ 0 := by
  obtain ⟨y, hy⟩ := SeparatingDual.exists_forall_apply_ne_zero (𝕜 := ℝ)
    (fun u : Σ p, ι p ↦ (b u.1 u.2 : E)) fun u hz ↦ (b u.1).ne_zero u.2 (Subtype.ext hz)
  have hy' : ∀ p i, y (b p i) ≠ 0 := fun p i ↦ hy ⟨p, i⟩
  rw [(hc.mul hd).regularizedSum_zero_eq_sum_iteratedDeriv μ hy',
    hc.regularizedSum_zero_eq_sum_iteratedDeriv μ hy',
    hd.regularizedSum_zero_eq_sum_iteratedDeriv μ hy']
  simp only [hV, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one,
    sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have hline : ContDiff ℝ ∞ (fun t : ℝ ↦ t • y) := contDiff_id.smul_const y
  rw [deriv_fun_mul (c := fun t : ℝ ↦ c p (t • y)) (d := fun t : ℝ ↦ d p (t • y))
    (((hc.smooth p).comp hline).differentiable (by simp) 0)
    (((hd.smooth p).comp hline).differentiable (by simp) 0)]
  simp only [zero_smul, hc₀, hd₀, smul_add, smul_mul_assoc, mul_smul_comm]

end IsCorootFamily

end TauCeti.ArthurFamily
