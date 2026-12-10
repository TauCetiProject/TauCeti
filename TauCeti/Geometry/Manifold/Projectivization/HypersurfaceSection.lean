/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.TransverseHyperplane

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Geometry.Manifold.Projectivization.Veronese
import TauCeti.LinearAlgebra.Projectivization.Veronese
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

/-!
# Lefschetz theorems for a transverse hypersurface section

Let `X = complexProjectiveZeroLocus p ⊆ ℂℙⁿ` be the zero locus of a finite family of homogeneous
polynomials and `Y = {g = 0}` the hypersurface cut out by a homogeneous polynomial `g` of positive
degree `e`. Call `Y` transverse to `X` when the cone Jacobian of the enlarged family
`Sum.elim p (fun _ ↦ g)` is onto at every point of `X ∩ Y`. When `X` is smooth off `Y` and `Y` is
transverse to `X`, the pair `(X, X ∩ Y)` satisfies the Lefschetz theorems of a transverse
hyperplane section: the relative homotopy groups `π_{k+1}(X, X ∩ Y)` vanish for `k + 1 < n - |ι|`,
the inclusion `X ∩ Y ↪ X` induces surjections on `π_k` for `k < n - |ι|` and bijections for
`k + 1 < n - |ι|`, and likewise on singular homology with coefficients in any abelian category with
coproducts, where also `H_k(X, X ∩ Y)` vanishes for `k < n - |ι|`.

The proof transports the hyperplane argument through the Veronese map of degree `e`, under which
`Y` becomes a hyperplane section. Writing `ℓ` for the coefficient vector of `g` in the monomials of
degree `e`, the value of `g` at `v` is `ℓ ⬝ᵥ veroneseMonomials e v`
(`TauCeti.eval_veroneseMonomials_veroneseLinearForm`). A linear change of coordinates `φ` of the
target of the Veronese map making `ℓ` a coordinate `x_i` sends the image of `ℂℙⁿ \ Y` into the
standard affine chart `U_i`, and the Veronese map read through `φ` is a holomorphic immersion
(`Projectivization.isImmersion_map_comp_veronese`). So the affine coordinates of the image of a
point of `X \ Y` give a holomorphic immersion of the complex manifold `X \ Y` into affine space,
and the reciprocal squared distance of `TauCeti.exists_isMorse_affineChartInvOneAddDistSq_comp`,
read on `X`, is a Morse function on `X \ Y`, nonpositive on `X ∩ Y`, whose critical points have
index at least `n - |ι|`. The tubular neighbourhood of the transverse section `X ∩ Y`
(`TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_mem_complexProjectiveZeroLocus`)
supplies a neighbourhood of `X ∩ Y` homotopy equivalent to it, and the high-index Morse theory of
`TauCeti.Geometry.Manifold.Morse.Cell.Connectivity` gives the theorems. For `e = 1` they are the
Lefschetz theorems for the transverse hyperplane `{g = 0}` of
`TauCeti.Geometry.Manifold.Projectivization.TransverseHyperplane`.

## Main results

* `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface`,
  `TauCeti.surjective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface`,
  `TauCeti.bijective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface`: Milnor's relative
  homotopy Lefschetz theorem for a transverse hypersurface section.
* `TauCeti.isZero_singularHomology_complexProjectiveZeroLocus_hypersurface`,
  `TauCeti.epi_homologyMap_complexProjectiveZeroLocus_hypersurface`,
  `TauCeti.isIso_homologyMap_complexProjectiveZeroLocus_hypersurface`: the homological Lefschetz
  theorem for a transverse hypersurface section.
* `TauCeti.exists_joined_complexProjectiveZeroLocus_hypersurface`,
  `TauCeti.joined_complexProjectiveZeroLocus_hypersurface_iff`: the statements on path components.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7, Theorem 7.4.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133, Springer,
  1992, Lecture 2, Example 2.4, for the Veronese map.
-/

public section

open CategoryTheory Limits Function MvPolynomial Set Topology
open scoped ContDiff ContinuousMap LinearAlgebra.Projectivization Manifold Matrix Topology.Homotopy

universe v w

namespace TauCeti

variable {n : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}
  {g : MvPolynomial (Fin (n + 1)) ℂ} {e : ℕ}

/-- **A hypersurface is a hyperplane section through the Veronese map.** For a nonzero
homogeneous polynomial `g` of degree `e`, the Veronese map of degree `e`, read through a suitable
linear isomorphism `f` of its space of homogeneous coordinates, sends a point of `ℂℙⁿ` into the
standard affine open `U_i` exactly when it lies off the hypersurface `{g = 0}`. -/
private theorem exists_map_veronese_mem_affineOpen_iff (hg : g.IsHomogeneous e) (hg0 : g ≠ 0) :
    ∃ (i : Fin (veroneseDim (n + 1) e - 1 + 1))
      (f : (Fin (veroneseDim (n + 1) e) → ℂ) →ₗ[ℂ] Fin (veroneseDim (n + 1) e - 1 + 1) → ℂ)
      (hf : Injective f), ∀ x : ℙ ℂ (Fin (n + 1) → ℂ),
        Projectivization.map f hf (Projectivization.veronese ℂ e x) ∈
            Projectivization.affineOpen i ↔
          x ∉ complexProjectiveZeroLocus fun _ : Unit ↦ g := by
  set K := veroneseDim (n + 1) e
  -- The coefficient vector `ℓ` of `g` in the monomials of degree `e`, and its reindexing `r ℓ`
  -- by `Fin (K - 1 + 1)`.
  let ℓ : Fin K → ℂ := fun k ↦
    g.coeff (Finsupp.equivFunOnFinite.symm (veroneseExponent (n + 1) e k))
  let r := Projectivization.finSubOneAddOneLinearEquiv ℂ K
  have hℓ (v : Fin (n + 1) → ℂ) : r ℓ ⬝ᵥ r (veroneseMonomials e v) = eval v g := by
    rw [← eval_veroneseMonomials_veroneseLinearForm hg, eval_veroneseLinearForm, dotProduct]
    exact Fintype.sum_equiv (finCongr (Nat.sub_one_add_one (NeZero.ne K)))
      (fun k ↦ r ℓ k * r (veroneseMonomials e v) k) (fun k ↦ ℓ k * veroneseMonomials e v k)
      fun _ ↦ by simp [r]
  have hℓ0 : r ℓ ≠ 0 := by
    obtain ⟨v, hv⟩ : ∃ v, eval v g ≠ 0 := by
      by_contra! h
      exact hg0 (MvPolynomial.funext fun v ↦ by simp [h v])
    intro h0
    exact hv (by rw [← hℓ, h0, zero_dotProduct])
  obtain ⟨i, φ, hφ⟩ := exists_mapProjectivization_notMem_affineOpen_iff hℓ0
  refine ⟨i, (φ : (Fin (K - 1 + 1) → ℂ) →ₗ[ℂ] Fin (K - 1 + 1) → ℂ) ∘ₗ r.toLinearMap,
    φ.injective.comp r.injective, fun x ↦ ?_⟩
  induction x using Projectivization.ind with | h v hv => ?_
  have hw : veroneseMonomials e v ≠ 0 := veroneseMonomials_ne_zero e hv
  have hrw : r (veroneseMonomials e v) ≠ 0 := (LinearEquiv.map_ne_zero_iff r).2 hw
  rw [Projectivization.veronese_mk, Projectivization.map_mk,
    show Projectivization.mk ℂ _ _ = φ.mapProjectivization (Projectivization.mk ℂ _ hrw) by
      rw [ContinuousLinearEquiv.mapProjectivization_mk]; rfl,
    ← not_iff_not, not_not, hφ,
    complexProjectiveZeroLocus_mk_iff fun _ ↦ Matrix.toMvPolynomial_isHomogeneous _ _,
    complexProjectiveZeroLocus_mk_iff fun _ ↦ hg]
  simp [Matrix.toMvPolynomial_eval_eq_apply, Matrix.replicateRow_mulVec_eq_const, hℓ]

/-- **A high-index Morse function off a hypersurface section.** Let `X` be the zero locus of a
homogeneous family `p` whose cone Jacobian is onto off the hypersurface `Y = {g = 0}` of a nonzero
homogeneous polynomial `g` of positive degree. Reading the affine coordinates of the Veronese image
of `X \ Y` in a chart where `Y` becomes a hyperplane, the Morse function of
`TauCeti.exists_isMorse_affineChartInvOneAddDistSq_comp` is a Morse function on the complex
manifold `X \ Y`, nonpositive on `X ∩ Y`, whose critical points have index at least `n - |ι|`. -/
private theorem exists_isMorse_of_ne_zero [Fintype ι] (hp : ∀ m, (p m).IsHomogeneous (d m))
    (hg : g.IsHomogeneous e) (he : e ≠ 0) (hg0 : g ≠ 0)
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, L ∉ complexProjectiveZeroLocus (fun _ : Unit ↦ g) →
      Surjective (jacobiMatrixAt p L.rep).mulVec) :
    ∃ (M : Set (ℙ ℂ (Fin (n + 1) → ℂ))) (_ : ChartedSpace (Fin (n - Fintype.card ι) → ℂ) M)
      (_ : IsManifold 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) ∞ M)
      (j : M → complexProjectiveZeroLocus p) (F : complexProjectiveZeroLocus p → ℝ),
      IsOpenEmbedding j ∧ Continuous F ∧ IsMorse 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) (F ∘ j) ∧
      BddAbove (range F) ∧ (∀ x ∉ range j, F x ≤ 0) ∧
      (∀ x ∈ {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g}, F x ≤ 0) ∧
      (∀ x ∉ {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g}, 0 < F x) ∧
      (∀ a b, 0 < a → a ≤ b → IsCompact (F ⁻¹' Icc a b)) ∧
      ∀ q ∈ criticalPoints 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) (F ∘ j),
        n - Fintype.card ι ≤ manifoldMorseIndex 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) (F ∘ j) q := by
  -- Step 1: the complex manifold `X \ Y` and its open embedding into `X`.
  set V := (complexProjectiveZeroLocus fun _ : Unit ↦ g)ᶜ
  have hV : IsOpen V := (isClosed_complexProjectiveZeroLocus _).isOpen_compl
  have hrank (L) (hL : L ∈ complexProjectiveZeroLocus p ∩ V) :
      Surjective (jacobiMatrixAt p L.rep).mulVec := hX L hL.1 hL.2
  let _ := complexProjectiveZeroLocusChartedSpace hp hV rfl hrank
  have hman := isManifold_complexProjectiveZeroLocus hp hV rfl hrank ∞
  have hemb := isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus hp hV rfl hrank ∞
  have : CompactSpace (complexProjectiveZeroLocus p) :=
    isCompact_iff_compactSpace.1 (isClosed_complexProjectiveZeroLocus p).isCompact
  let j : (complexProjectiveZeroLocus p ∩ V : Set _) → complexProjectiveZeroLocus p :=
    Set.inclusion inter_subset_left
  have hrange : range j = {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ V} := by
    ext x
    simp [j, range_inclusion]
  have hj : IsOpenEmbedding j :=
    ⟨IsEmbedding.inclusion _, hrange ▸ hV.preimage continuous_subtypeVal⟩
  -- Step 2: the Veronese map, read through `f`, sends `X \ Y` into the affine chart `U_i`, and its
  -- affine coordinates there form a holomorphic immersion of `X \ Y`.
  obtain ⟨i, f, hf, hfi⟩ := exists_map_veronese_mem_affineOpen_iff hg hg0
  let P : complexProjectiveZeroLocus p → ℙ ℂ (Fin (veroneseDim (n + 1) e - 1 + 1) → ℂ) :=
    fun x ↦ Projectivization.map f hf (Projectivization.veronese ℂ e x)
  have hP : Continuous P :=
    (Projectivization.contMDiff_map_comp_veronese f hf 0).continuous.comp continuous_subtypeVal
  have hjP (z) : P (j z) ∈ Projectivization.affineOpen i := (hfi _).2 z.property.2
  have hQ : ContMDiff 𝓘(ℂ, Fin (n - Fintype.card ι) → ℂ)
      𝓘(ℂ, Fin (veroneseDim (n + 1) e - 1) → ℂ) ∞ (P ∘ j) :=
    (Projectivization.contMDiff_map_comp_veronese f hf ∞).comp hemb.contMDiff
  have hψ : ContMDiff 𝓘(ℂ, Fin (n - Fintype.card ι) → ℂ)
      𝓘(ℂ, Fin (veroneseDim (n + 1) e - 1) → ℂ) ∞ (Projectivization.affineChart i ∘ P ∘ j) :=
    (Projectivization.contMDiffOn_affineChart i ∞).comp_contMDiff hQ hjP
  have hinj (z) : Injective (mfderiv 𝓘(ℂ, Fin (n - Fintype.card ι) → ℂ)
      𝓘(ℂ, Fin (veroneseDim (n + 1) e - 1) → ℂ) (Projectivization.affineChart i ∘ P ∘ j) z) := by
    -- `P ∘ j` is the Veronese immersion after the embedding `X \ Y ↪ ℂℙⁿ`.
    refine Projectivization.injective_mfderiv_affineChart_comp
      ((hQ z).mdifferentiableAt (by simp)) (hjP z) ?_
    rw [show P ∘ j = (Projectivization.map f hf ∘ Projectivization.veronese ℂ e) ∘
        (Subtype.val : (complexProjectiveZeroLocus p ∩ V : Set _) → _) from rfl, mfderiv_comp z
      ((Projectivization.contMDiff_map_comp_veronese f hf ∞ _).mdifferentiableAt (by simp))
      (hemb.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    exact ((Projectivization.isImmersion_map_comp_veronese he f hf (r := ∞) (by simp))
      |>.mfderiv_injective (by simp) _).comp (hemb.isImmersion.mfderiv_injective (by simp) z)
  -- Step 3: the reciprocal squared distance in these coordinates, read on `X`.
  obtain ⟨F, hF, hf, hbdd, hAF, hpos, hcpt, hindex⟩ :=
    exists_isMorse_affineChartInvOneAddDistSq_comp hP i hjP hψ hinj
  have hY (x : complexProjectiveZeroLocus p) : P x ∉ Projectivization.affineOpen i ↔
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ complexProjectiveZeroLocus fun _ : Unit ↦ g := by
    rw [hfi, not_not]
  refine ⟨_, _, hman.restrictScalars ℝ, j, F, hj, hF, hf, hbdd,
    fun x hx ↦ hAF x ((hY x).2 (not_not.1 (by rwa [hrange] at hx))), fun x hx ↦ hAF x ((hY x).2 hx),
    fun x hx ↦ hpos x ((hfi x).2 hx), hcpt, fun q hq ↦ ?_⟩
  simpa [Module.finrank_fin_fun] using hindex q hq

/-- **The Morse function and the tubular neighbourhood of a transverse hypersurface section.**
If `X` is smooth off the hypersurface `Y = {g = 0}` of positive degree and `Y` is transverse to
`X`, then `X` is smooth and carries the Morse function off the hypersurface section, and the
tubular neighbourhood of the transverse section supplies a neighbourhood `W` of `X ∩ Y`
homotopy equivalent to it, containing a positive sublevel of that function. The zero polynomial
is transverse to `X` only when `X` is empty, where everything is vacuous. -/
private theorem exists_isMorse_of_sumElim [Fintype ι] (hp : ∀ m, (p m).IsHomogeneous (d m))
    (hg : g.IsHomogeneous e) (he : e ≠ 0)
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, L ∉ complexProjectiveZeroLocus (fun _ : Unit ↦ g) →
      Surjective (jacobiMatrixAt p L.rep).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ g),
      Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ g) L.rep).mulVec) :
    ∃ (M : Set (ℙ ℂ (Fin (n + 1) → ℂ))) (_ : ChartedSpace (Fin (n - Fintype.card ι) → ℂ) M)
      (_ : IsManifold 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) ∞ M)
      (j : M → complexProjectiveZeroLocus p) (F : complexProjectiveZeroLocus p → ℝ)
      (W : Set (complexProjectiveZeroLocus p))
      (hAW : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g} ⊆ W)
      (φ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g} ≃ₕ W),
      φ.toFun = ContinuousMap.inclusion hAW ∧ (∃ δ > 0, {x | F x ≤ δ} ⊆ W) ∧
      IsOpenEmbedding j ∧ Continuous F ∧ IsMorse 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) (F ∘ j) ∧
      BddAbove (range F) ∧ (∀ x ∉ range j, F x ≤ 0) ∧
      (∀ x ∈ {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g}, F x ≤ 0) ∧
      (∀ a b, 0 < a → a ≤ b → IsCompact (F ⁻¹' Icc a b)) ∧
      ∀ q ∈ criticalPoints 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) (F ∘ j),
        n - Fintype.card ι ≤ manifoldMorseIndex 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) (F ∘ j) q := by
  have hX' (L) (hL : L ∈ complexProjectiveZeroLocus p) :=
    mulVec_surjective_jacobiMatrixAt_rep_of_sumElim hX htrans hL
  have : CompactSpace (complexProjectiveZeroLocus p) :=
    isCompact_iff_compactSpace.1 (isClosed_complexProjectiveZeroLocus p).isCompact
  obtain ⟨W, hW, hAW, ψ, hψ⟩ :=
    exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_mem_complexProjectiveZeroLocus hp
      (fun _ : Unit ↦ hg) hX' htrans
  rcases eq_or_ne g 0 with rfl | hg0
  · -- The zero polynomial vanishes on all of `ℂℙⁿ`, and its cone Jacobian row is zero, so it is
    -- transverse to `X` only if `X` is empty; the Morse function for `X 0` then serves.
    have : IsEmpty (complexProjectiveZeroLocus p) := ⟨fun ⟨L, hL⟩ ↦ by
      classical
      obtain ⟨w, hw⟩ := htrans L (by
        rw [complexProjectiveZeroLocus_sumElim]
        exact ⟨hL, by simp [mem_complexProjectiveZeroLocus]⟩) (Pi.single (Sum.inr ()) 1)
      simpa [Matrix.mulVec, dotProduct] using congrFun hw (Sum.inr ())⟩
    obtain ⟨M, hMc, hMm, j, F, hj, hF, hf, hbdd, hA, -, -, hcpt, hindex⟩ :=
      exists_isMorse_of_ne_zero hp (isHomogeneous_X ℂ 0) one_ne_zero (X_ne_zero 0)
        fun L hL ↦ isEmptyElim (⟨L, hL⟩ : complexProjectiveZeroLocus p)
    exact ⟨M, hMc, hMm, j, F, W, hAW, ψ, hψ, ⟨1, one_pos, fun x _ ↦ isEmptyElim x⟩, hj, hF, hf,
      hbdd, hA, fun x ↦ isEmptyElim x, hcpt, hindex⟩
  obtain ⟨M, hMc, hMm, j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_isMorse_of_ne_zero hp hg he hg0 hX
  exact ⟨M, hMc, hMm, j, F, W, hAW, ψ, hψ,
    exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos (hW.mem_nhdsSet.2 hAW), hj, hF, hf, hbdd,
    hA, hAF, hcpt, hindex⟩

variable (hp : ∀ m, (p m).IsHomogeneous (d m)) (hg : g.IsHomogeneous e) (he : e ≠ 0)
  (hX : ∀ L ∈ complexProjectiveZeroLocus p, L ∉ complexProjectiveZeroLocus (fun _ : Unit ↦ g) →
    Surjective (jacobiMatrixAt p L.rep).mulVec)
  (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ g),
    Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ g) L.rep).mulVec)
include hp hg he hX htrans

variable [Fintype ι]

/-- **Path-component surjectivity for a transverse hypersurface section.** Let `X ⊆ ℂℙⁿ` be the
zero locus of a homogeneous family `p` and `Y = {g = 0}` the hypersurface of a homogeneous
polynomial `g` of positive degree, such that `X` is smooth off `Y` and `Y` is transverse to `X`. If
`X` has positive dimension `n - |ι|`, then every point of `X` is joined by a path in `X` to a point
of `X ∩ Y`. -/
theorem exists_joined_complexProjectiveZeroLocus_hypersurface (hd : 0 < n - Fintype.card ι)
    (x : complexProjectiveZeroLocus p) :
    ∃ a : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g},
      Joined (a : complexProjectiveZeroLocus p) x := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim hp hg he hX htrans
  exact hf.exists_joined_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hd x

/-- **Path-component injectivity for a transverse hypersurface section.** Under the hypotheses of
`TauCeti.exists_joined_complexProjectiveZeroLocus_hypersurface`, if `X` has dimension at least
`2`, then two points of `X ∩ Y` are joined by a path in `X` if and only if they are joined by a
path in `X ∩ Y`. -/
theorem joined_complexProjectiveZeroLocus_hypersurface_iff (hd : 1 < n - Fintype.card ι)
    {a₀ a₁ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus fun _ : Unit ↦ g}} :
    Joined (a₀ : complexProjectiveZeroLocus p) (a₁ : complexProjectiveZeroLocus p) ↔
      Joined a₀ a₁ := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim hp hg he hX htrans
  exact hf.joined_subtypeVal_iff_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hd

/-- **Relative homotopy Lefschetz theorem for a transverse hypersurface section.** Let
`X ⊆ ℂℙⁿ` be the zero locus of a homogeneous family `p` and `Y = {g = 0}` the hypersurface of a
homogeneous polynomial `g` of positive degree, such that `X` is smooth off `Y` and `Y` is
transverse to `X`, so that `X` is a smooth complete intersection of dimension `n - |ι|`. Then
`π_{k+1}(X, X ∩ Y, a₀) = 0` for `k + 1 < n - |ι|`. -/
theorem subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus fun _ : Unit ↦ g}) :
    Subsingleton (RelHomotopyGroup J
      ⟨TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
        {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
          complexProjectiveZeroLocus fun _ : Unit ↦ g}, a₀⟩) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim hp hg he hX htrans
  exact hf.subsingleton_relHomotopyGroup_ofSubset_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hJ a₀

/-- **Homotopy-group surjectivity for a transverse hypersurface section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface`, the inclusion
`X ∩ Y ↪ X` induces a surjection `π_k(X ∩ Y, a₀) → π_k(X, a₀)` for `k < n - |ι|`. -/
theorem surjective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface
    {J : Type v} [Finite J] (hJ : Nat.card J < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus fun _ : Unit ↦ g}) :
    Surjective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim hp hg he hX htrans
  exact hf.surjective_homotopyGroupMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hJ a₀

/-- **Homotopy-group bijectivity for a transverse hypersurface section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface`, the inclusion
`X ∩ Y ↪ X` induces a bijection `π_k(X ∩ Y, a₀) → π_k(X, a₀)` for `k + 1 < n - |ι|`. -/
theorem bijective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus fun _ : Unit ↦ g}) :
    Bijective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim hp hg he hX htrans
  exact hf.bijective_homotopyGroupMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hJ a₀

variable {A_cat : Type v} [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat]

/-- **Homological Lefschetz epimorphism for a transverse hypersurface section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface`,
the inclusion `X ∩ Y ↪ X` induces an epimorphism `H_k(X ∩ Y; R) ⟶ H_k(X; R)` for
`k < n - |ι|`. -/
theorem epi_homologyMap_complexProjectiveZeroLocus_hypersurface (R : A_cat) {k : ℕ}
    (hk : k < n - Fintype.card ι) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g}))) R k) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim hp hg he hX htrans
  exact hf.epi_homologyMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R
    (hφ ▸ φ.isIso_homologyMap R k) hδ hk

/-- **Homological Lefschetz isomorphism for a transverse hypersurface section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface`,
the inclusion `X ∩ Y ↪ X` induces an isomorphism `H_k(X ∩ Y; R) ≅ H_k(X; R)` for
`k + 1 < n - |ι|`. -/
theorem isIso_homologyMap_complexProjectiveZeroLocus_hypersurface (R : A_cat) {k : ℕ}
    (hk : k + 1 < n - Fintype.card ι) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g}))) R k) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim hp hg he hX htrans
  exact hf.isIso_homologyMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R
    (hφ ▸ φ.isIso_homologyMap R k) hδ hk

/-- **Homological weak Lefschetz theorem for a transverse hypersurface section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface`,
the relative singular homology `H_k(X, X ∩ Y; R)` vanishes for `k < n - |ι|`. -/
theorem isZero_singularHomology_complexProjectiveZeroLocus_hypersurface (R : A_cat) {k : ℕ}
    (hk : k < n - Fintype.card ι) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus fun _ : Unit ↦ g}).singularHomology R k) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim hp hg he hX htrans
  exact hf.isZero_singularHomology_ofSubset_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R
    (fun m _ ↦ hφ ▸ φ.isIso_homologyMap R m) hδ hk

end TauCeti
