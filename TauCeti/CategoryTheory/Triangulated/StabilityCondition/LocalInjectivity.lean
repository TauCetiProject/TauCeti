/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup

/-!
# A pre-stability condition is locally determined by its central charge

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map, for any
`[AddZero Λ]`. Two pre-stability conditions `σ` and `τ` with respect to `v` that have the same
central charge, and whose slicings are at distance less than `1` for Bridgeland's generalised
metric (`TauCeti.Slicing.instEMetricSpace`), are equal (Bridgeland, Lemma 6.4). For the slicings to
be equal it is enough that `Z(v[E])` is the same for every object `E`. When `v` is not surjective
this can hold for different central charges.

The bound `1` on the distance cannot be left out: if `C` has a nonzero object, shifting the phases
of `σ` by `2` gives another pre-stability condition with the same central charge.

## Main results

* `TauCeti.PreStabilityCondition.slicing_eq_of_edist_lt_one`: if `Z(v[E])` is the same for `σ` and
  `τ` at every object `E`, and the slicings of `σ` and `τ` are at distance less than `1`, then the
  slicings are equal.
* `TauCeti.PreStabilityCondition.eq_of_Z_eq_of_edist_lt_one`: Bridgeland's Lemma 6.4. If `σ` and
  `τ` have the same central charge and their slicings are at distance less than `1`, then `σ = τ`.

## Implementation notes

The support property plays no role here, and neither does the octahedral axiom: the category is
only pretriangulated.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 6.4.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `LocalInjectivity.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Foundation/Deformation/`
  (Apache 2.0, Copyright 2026 Mathlib Contributors), derived there from
  https://github.com/mattrobball/BridgelandStability at commit `9e48f23a`. Its
  `slicing_P_iff_of_Z_eq_of_dist_lt_one`, for the stability conditions of that library on a
  triangulated category, is the counterpart of
  `TauCeti.PreStabilityCondition.slicing_eq_of_edist_lt_one`, with a different proof. The
  computation there with the imaginary part of `exp (-iπφ) Z(v[E])` is also used here.
-/

public section

namespace TauCeti.PreStabilityCondition

open CategoryTheory Limits Pretriangulated

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} {σ τ : PreStabilityCondition v}

/-- If `Z(v[E])` is a real multiple of `exp (iπφ)` for a nonzero object `E` whose phases are all
above `φ - 1`, then `φ ≤ φ⁺(E)`. -/
private theorem le_phiPlus_of_Z_mem_line {E : C} (hE : ¬ IsZero E) {m φ : ℝ}
    (hZ : σ.Z (v (TriangulatedK0.of E)) =
      (m : ℂ) * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I))
    (h : φ - 1 < σ.slicing.phiMinus E) : φ ≤ σ.slicing.phiPlus E := by
  by_contra! hlt
  obtain ⟨F⟩ := σ.slicing.nonempty_hnFiltration E
  -- `f z` is the imaginary part of `exp (-iπφ) z`. It vanishes at `Z(v[E])`, and it is negative at
  -- the central charge of every factor of `E`, as the phases of `E` lie in `(φ - 1, φ)`.
  let f : ℂ →+ ℝ := Complex.imAddGroupHom.comp
    (AddMonoidHom.mulLeft (Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I)))
  have hf (r ψ : ℝ) : f ((r : ℂ) * Complex.exp (((Real.pi * ψ : ℝ) : ℂ) * Complex.I)) =
      r * Real.sin (Real.pi * (ψ - φ)) := by
    have hexp : Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi * ψ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi * (ψ - φ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [f, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, Complex.coe_imAddGroupHom]
    rw [mul_left_comm, hexp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine (Finset.sum_neg (fun i _ ↦ ?_) ⟨⟨0, F.n_pos hE⟩, Finset.mem_univ _⟩).ne
    ((F.map_map_of_eq_sum_factor (f.comp σ.Z) v).symm.trans
      (by rw [AddMonoidHom.comp_apply, hZ, hf]; simp))
  obtain ⟨r, hr, hi⟩ := σ.mem_ray _ _ (F.mem_factor i) (F.not_isZero_factor i)
  obtain ⟨h₁, h₂⟩ := σ.slicing.phase_mem_Icc F i
  rw [AddMonoidHom.comp_apply, hi, hf]
  exact mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt
    (mul_neg_of_pos_of_neg Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos, h.trans_le h₁]))

/-- If `Z(v[E])` is the same for `σ` and for `τ` at every object `E`, and their slicings are at
distance less than `1`, then `φ⁺_τ(E) ≤ φ⁺_σ(E)` for every object `E`. -/
private theorem phiPlus_le_phiPlus_of_edist_lt_one (hZ : σ.Z.comp v = τ.Z.comp v)
    (h : edist σ.slicing τ.slicing < 1) (E : C) :
    τ.slicing.phiPlus E ≤ σ.slicing.phiPlus E := by
  have hd (X : C) : |σ.slicing.phiMinus X - τ.slicing.phiMinus X| < 1 := by
    simpa [edist_dist, Real.dist_eq] using (σ.slicing.edist_phiMinus_le_edist τ.slicing).trans_lt h
  by_cases hE : IsZero E
  · simp [hE]
  obtain ⟨F⟩ := τ.slicing.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [τ.slicing.phiPlus_eq_phase F]
  -- The first step `A = E₁` of the filtration for `τ` lies in `P(φ₀)` for the first phase `φ₀`.
  obtain ⟨e⟩ := F.nonempty_iso_obj_one_factor_zero
  have hA : τ.slicing.P (F.phase 0) (F.obj (Fin.succ 0)) :=
    (τ.slicing.P _).prop_of_iso e.symm (F.mem_factor 0)
  have hA₀ := τ.slicing.not_isZero_obj_succ F 0
  -- As `Z(v[A])` has phase `φ₀`, some `W` of phase `φ⁺_σ(A) ≥ φ₀` for `σ` maps nonzero to `A`.
  have hle : F.phase 0 ≤ σ.slicing.phiPlus (F.obj (Fin.succ 0)) := by
    obtain ⟨m, -, hm⟩ := τ.mem_ray _ _ hA hA₀
    refine σ.le_phiPlus_of_Z_mem_line hA₀ ((DFunLike.congr_fun hZ _).trans hm) ?_
    linarith [abs_lt.1 (hd (F.obj (Fin.succ 0))), τ.slicing.phiMinus_eq_of_mem hA₀ hA]
  obtain ⟨W, f, hW, hf⟩ := (σ.slicing.isGreatest_phiPlus hA₀).1
  have hW₀ : ¬ IsZero W := fun h ↦ hf (h.eq_of_src _ _)
  -- The phases of `W` for `τ` are above `φ₀ - 1`, so its map to `E` through `A` is nonzero.
  refine hle.trans (σ.slicing.le_phiPlus_of_hom_ne_zero hW (f := f ≫ F.ι _) fun h0 ↦ hf ?_)
  refine τ.slicing.comp_ι_injective_of_leftOrthogonal F _ (fun l _ _ g hB ↦
    τ.slicing.hom_eq_zero_of_lt_phiMinus hB ?_ g) (by simpa using h0)
  linarith [abs_lt.1 (hd W), σ.slicing.phiMinus_eq_of_mem hW₀ hW, F.phase_le_phase_zero l]

/-- **The central charges of the objects determine the slicing locally.** If `Z(v[E])` is the same
for the pre-stability conditions `σ` and `τ` at every object `E` (`σ.Z.comp v = τ.Z.comp v`), and
the slicings of `σ` and `τ` are at distance less than `1`, then the slicings are equal. -/
theorem slicing_eq_of_edist_lt_one (hZ : σ.Z.comp v = τ.Z.comp v)
    (h : edist σ.slicing τ.slicing < 1) : σ.slicing = τ.slicing :=
  Slicing.phiPlus_injective <| funext fun E ↦
    le_antisymm (phiPlus_le_phiPlus_of_edist_lt_one hZ.symm (by rwa [edist_comm]) E)
      (phiPlus_le_phiPlus_of_edist_lt_one hZ h E)

/-- **Bridgeland, Lemma 6.4.** Two pre-stability conditions with the same central charge whose
slicings are at distance less than `1` are equal. -/
theorem eq_of_Z_eq_of_edist_lt_one (hZ : σ.Z = τ.Z) (h : edist σ.slicing τ.slicing < 1) :
    σ = τ :=
  PreStabilityCondition.ext (slicing_eq_of_edist_lt_one (by rw [hZ]) h) hZ

end TauCeti.PreStabilityCondition
