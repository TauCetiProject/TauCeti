/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.Trace
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Traces of the mixed semiclassical Sobolev norms on the fibres of a tube

Let `B` and `E` be finite-dimensional real inner product spaces, of dimensions `m` and `n`, and let
`V` be a subspace of `E`. In the tube `B × E`, with the Euclidean norm of `WithLp 2 (B × E)`, take
the normal subspace `0 × V` (`V.map (WithLp.inrL2 ℝ B E).toLinearMap`): the directions of the base
`B` are horizontal, unscaled, and those of `V` are normal, scaled by `h`. Restricting a field `u`
on the tube to the fibre `{b} × E` over a point `b` of the base loses `m` derivatives and no power
of `h` in the mixed semiclassical Sobolev norms `‖·‖_{j,h,V}`
(`Submodule.mixedSemiclassicalSobolevNorm`): for `u` compactly supported of class `Cʲ⁺ᵐ`,

`‖u(b, ·)‖_{j,h,V} ≤ C(j, m) ‖u‖_{j+m,h,0×V}`,  `C(j, m) = ∏_{i < m} (j + i + 1) 2^(j+i+2)`

(`Submodule.mixedSemiclassicalSobolevNorm_fiber_le`). The constant depends only on `j` and `m`,
not on `h`, `b` or `u`, and the normal volume `h^(dim V)` is the same on both sides.

The proof is by induction on `m`. A unit vector `e` of `B` splits it isometrically as
`ℝ × (ℝ ∙ e)ᗮ` (`Submodule.orthogonalDecomposition`), and so the tube as `ℝ × ((ℝ ∙ e)ᗮ × E)`, with
the normal subspace carried to `0 × (0 × V)`. The mixed norms are invariant under such isometries
(`Submodule.mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv`). The trace on the tangent
hyperplane `{a} × ((ℝ ∙ e)ᗮ × E)` loses one derivative
(`Submodule.mixedSemiclassicalSobolevNorm_hyperplane_le_map_inrL2`), and the induction hypothesis
applies on the tube `(ℝ ∙ e)ᗮ × E` of base dimension `m - 1`.

For `V = E` every direction of the fibre is normal, and the mixed norm on the fibre is the isotropic
semiclassical norm (`TauCeti.semiclassicalSobolevNorm_fiber_le`), which in the rescaled coordinate
`w = y / h` is the unscaled Sobolev norm of `w ↦ u(b, h w)`
(`TauCeti.semiclassicalSobolevNorm_eq_comp_smul`). For a tube around a pseudoholomorphic curve
in a four-manifold, with `B` and `E` the tangent and normal planes and `h = (2r)^(-1/2)`, this
restricts fields controlled in the tube norms of Taubes's large-parameter analysis to plane fields
on the normal fibres, the fields of the plane vortex equations.

The uniformly local mixed norms `‖·‖_{j,h,V,η}`
(`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm`) have the same fibre trace, with the
cutoff `η` restricted to `{0} × E`: the normal dilation fixes the horizontal coordinate of
`(b, y) - (b, x) = (0, y - x)`, so localizing the trace about `x ∈ E` is tracing the localization
about `(b, x)` (`Submodule.mixedSemiclassicalSobolevNorm_localization_fiber_le`), and

`‖f(b, ·)‖_{j,h,V,η(0, ·)} ≤ C(j, m) ‖f‖_{j+m,h,0×V,η}`

(`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_fiber_le`), with no compact support needed
for `f`.

## Main results

* `Submodule.mixedSemiclassicalSobolevNorm_fiber_le`: the fibre trace for the mixed norms,
  uniformly in `h`.
* `TauCeti.semiclassicalSobolevNorm_fiber_le`: the fibre trace into the isotropic semiclassical
  norm of the fibre.
* `Submodule.mixedSemiclassicalSobolevNorm_localization_fiber_le`: centre by centre, the
  localization of the fibre trace about `x` is bounded by the localization of `f` about `(b, x)`.
* `Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_fiber_le`: the fibre trace for the
  uniformly local mixed norms.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §5.5 (traces).
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace Submodule

open MeasureTheory Module Finset

section Fiber

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Over a trivial base the fibre is the whole tube. -/
private theorem mixedSemiclassicalSobolevNorm_fiber_eq_of_subsingleton (V : Submodule ℝ E)
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasurableSpace B] [BorelSpace B] [Subsingleton B] (j : ℕ) (h : ℝ)
    (u : WithLp 2 (B × E) → F) (b : B) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (b, y))) =
      (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm j h u := by
  -- With a trivial base, `y ↦ (0, y)` identifies `E` with the tube.
  let L : E ≃ₗᵢ[ℝ] WithLp 2 (B × E) := LinearIsometryEquiv.ofSurjective
    { toLinearMap := (WithLp.inrL2 ℝ B E).toLinearMap
      norm_map' := fun y ↦ by simp }
    fun z ↦ ⟨z.snd, WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) (by simp))⟩
  have hu : (fun y ↦ u (WithLp.toLp 2 (b, y))) = u ∘ L := by
    ext y
    exact congrArg u ((congrArg (WithLp.toLp 2 ∘ (·, y)) (Subsingleton.elim b 0)).trans
      (WithLp.inrL2_apply ℝ B E y).symm)
  rw [hu, V.mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv L
    (W := V.map (WithLp.inrL2 ℝ B E).toLinearMap) (congrArg (V.map ·) (LinearMap.ext fun y ↦
      (congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) y).trans (by simp)))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A unit vector `e` of the base splits the tube `B × E` isometrically as
`ℝ × ((ℝ ∙ e)ᗮ × E)`, carrying the normal subspace `0 × V` to `0 × (0 × V)` and each fibre
`{b} × E` to a fibre `{(a, b')} × E`. -/
private theorem exists_linearIsometryEquiv_tube (V : Submodule ℝ E) {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] {e : B}
    (he : ‖e‖ = 1) :
    ∃ Φ : WithLp 2 (B × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × WithLp 2 ((ℝ ∙ e)ᗮ × E)),
      (V.map (WithLp.inrL2 ℝ B E).toLinearMap).map (Φ.toLinearEquiv : _ →ₗ[ℝ] _) =
        (V.map (WithLp.inrL2 ℝ (ℝ ∙ e)ᗮ E).toLinearMap).map
          (WithLp.inrL2 ℝ ℝ (WithLp 2 ((ℝ ∙ e)ᗮ × E))).toLinearMap ∧
      ∀ b : B, ∃ a b', ∀ y, Φ.symm (WithLp.toLp 2 (a, WithLp.toLp 2 (b', y))) =
        WithLp.toLp 2 (b, y) := by
  let ψ : B ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) := (ℝ ∙ e).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.toSpanUnitSingleton e he).symm
      (LinearIsometryEquiv.refl ℝ (ℝ ∙ e)ᗮ))
  let Φ : WithLp 2 (B × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × WithLp 2 ((ℝ ∙ e)ᗮ × E)) :=
    (LinearIsometryEquiv.withLpProdCongr 2 ψ (LinearIsometryEquiv.refl ℝ E)).trans
      (LinearIsometryEquiv.withLpProdAssoc 2 ℝ ℝ (ℝ ∙ e)ᗮ E)
  have hΦs (z : WithLp 2 (ℝ × WithLp 2 ((ℝ ∙ e)ᗮ × E))) : Φ.symm z =
      WithLp.toLp 2 (ψ.symm (WithLp.toLp 2 (z.fst, z.snd.fst)), z.snd.snd) := by
    -- The second factor is moved by the identity isometry.
    have hrefl (y : E) : (LinearIsometryEquiv.refl ℝ E).symm y = y :=
      (LinearIsometryEquiv.refl ℝ E).symm_apply_eq.2 (by simp)
    simp only [Φ, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.withLpProdAssoc_symm_apply,
      LinearIsometryEquiv.withLpProdCongr_symm_apply, hrefl, WithLp.toLp_fst, WithLp.toLp_snd]
  refine ⟨Φ, ?_, fun b ↦ ⟨(ψ b).fst, (ψ b).snd, fun y ↦ ?_⟩⟩
  · simp only [map_inrL2_eq_comap_bot_prod]
    ext z
    simp [mem_map_equiv, hΦs, and_assoc]
  · have hab : WithLp.toLp 2 ((ψ b).fst, (ψ b).snd) = ψ b :=
      (congrArg (WithLp.toLp 2) Prod.mk.eta).trans (WithLp.toLp_ofLp 2 _)
    simp [hΦs, hab]

/-- The fibre trace over a base of dimension `m`, by induction on `m`. -/
private theorem mixedSemiclassicalSobolevNorm_fiber_le_aux (V : Submodule ℝ E) {j : ℕ} {h : ℝ}
    (hh : 0 < h) (m : ℕ) {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] (hB : finrank ℝ B = m)
    {u : WithLp 2 (B × E) → F} (hu : ContDiff ℝ (j + m) u) (hsupp : HasCompactSupport u)
    (b : B) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range m, ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm (j + m) h u := by
  induction m generalizing B with
  | zero =>
    have : Subsingleton B := Module.finrank_zero_iff.1 hB
    rw [mixedSemiclassicalSobolevNorm_fiber_eq_of_subsingleton, prod_range_zero, one_mul, add_zero]
  | succ m ih =>
    -- Split off one horizontal coordinate, trace on the hyperplane it cuts, and apply the
    -- induction hypothesis on the remaining tube.
    have : Nontrivial B := Module.finrank_pos_iff (R := ℝ).1 (by omega)
    obtain ⟨e, he⟩ := exists_norm_eq B zero_le_one
    have : Fact (finrank ℝ B = m + 1) := ⟨hB⟩
    have hB' : finrank ℝ (ℝ ∙ e)ᗮ = m :=
      finrank_orthogonal_span_singleton (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero))
    obtain ⟨Φ, hΦ, hfib⟩ := exists_linearIsometryEquiv_tube V he
    obtain ⟨a, b', hab⟩ := hfib b
    set U := u ∘ Φ.symm
    have hU : ContDiff ℝ (j + m + 1) U :=
      (hu.comp Φ.symm.contDiff).of_le (by push_cast; rw [add_assoc])
    have hUc : HasCompactSupport U := hsupp.comp_homeomorph Φ.symm.toHomeomorph
    have hU' : ContDiff ℝ (j + m) fun z ↦ U (WithLp.toLp 2 (a, z)) :=
      (hU.of_le (by norm_cast; omega)).comp
        (WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
    have hUc' : HasCompactSupport fun z ↦ U (WithLp.toLp 2 (a, z)) :=
      hUc.comp_isClosedEmbedding (WithLp.isClosedEmbedding_toLp_prodMk_left 2 a)
    have htr := (V.map (WithLp.inrL2 ℝ (ℝ ∙ e)ᗮ E).toLinearMap
      ).mixedSemiclassicalSobolevNorm_hyperplane_le_map_inrL2 (j := j + m) hU hUc hh a
    rw [← (V.map (WithLp.inrL2 ℝ B E).toLinearMap
      ).mixedSemiclassicalSobolevNorm_comp_linearIsometryEquiv Φ hΦ] at htr
    have hres : (fun y ↦ u (WithLp.toLp 2 (b, y))) =
        fun y ↦ U (WithLp.toLp 2 (a, WithLp.toLp 2 (b', y))) := by
      ext y
      simp [U, hab]
    rw [hres, prod_range_succ, mul_assoc, ← add_assoc]
    refine (ih hB' hU' hUc' b').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa [U, Function.comp_assoc] using htr

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] (V : Submodule ℝ E) {j : ℕ} {h : ℝ}

/-- **The fibre trace for the mixed norms, uniformly in the scale.** Let `V` be a subspace of `E`,
read as the normal directions of the tube `B × E` through the vectors `(0, v)`, `v ∈ V`, so that
the base `B`, of dimension `m`, is horizontal. For `h > 0` and `u` compactly supported of class
`Cʲ⁺ᵐ` on `B × E`, the restriction of `u` to the fibre `{b} × E` satisfies
`‖u(b, ·)‖_{j,h,V} ≤ C(j, m) ‖u‖_{j+m,h,0×V}` with `C(j, m) = ∏_{i < m} (j + i + 1) 2^(j+i+2)`,
independent of `h`, `b` and `u`. -/
theorem mixedSemiclassicalSobolevNorm_fiber_le {u : WithLp 2 (B × E) → F}
    (hu : ContDiff ℝ (j + finrank ℝ B) u) (hsupp : HasCompactSupport u) (hh : 0 < h) (b : B) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm
          (j + finrank ℝ B) h u :=
  V.mixedSemiclassicalSobolevNorm_fiber_le_aux hh _ rfl hu hsupp b

variable {η : WithLp 2 (B × E) → ℝ} {f : WithLp 2 (B × E) → F}

/-- **The fibre trace of a localization.** For `h > 0` and `η`, `f` of class `Cʲ⁺ᵐ` on the tube
`B × E`, `m = dim B`, with `η` compactly supported, the localization about `x ∈ E` of the
restriction of `f` to the fibre `{b} × E`, by the cutoff `η` restricted to `{0} × E`, is the
restriction of the localization of `f` about `(b, x)`. Its norm `‖·‖_{j,h,V}` is therefore at most
`C(j, m)` times the norm `‖·‖_{j+m,h,0×V}` of that localization. -/
theorem mixedSemiclassicalSobolevNorm_localization_fiber_le
    (hη : ContDiff ℝ (j + finrank ℝ B) η) (hηc : HasCompactSupport η)
    (hf : ContDiff ℝ (j + finrank ℝ B) f) (hh : 0 < h) (b : B) (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y : E ↦
        η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm
          (j + finrank ℝ B) h fun z ↦
            η ((V.map (WithLp.inrL2 ℝ B E).toLinearMap).normalDilation h⁻¹
              (z - WithLp.toLp 2 (b, x))) • f z := by
  set W := V.map (WithLp.inrL2 ℝ B E).toLinearMap
  -- The normal dilation fixes the vanishing horizontal coordinate of `(b, y) - (b, x)`.
  have hloc : (fun y : E ↦
      η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (b, y))) =
        fun y ↦ η (W.normalDilation h⁻¹ (WithLp.toLp 2 (b, y) - WithLp.toLp 2 (b, x))) •
          f (WithLp.toLp 2 (b, y)) := by
    ext y
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, normalDilation_map_inrL2_toLp]
  obtain ⟨hc, hs⟩ := W.contDiff_and_hasCompactSupport_localization (j := j + finrank ℝ B)
    (by exact_mod_cast hη) hηc (by exact_mod_cast hf) hh.ne' (WithLp.toLp 2 (b, x))
  rw [hloc]
  exact V.mixedSemiclassicalSobolevNorm_fiber_le (by exact_mod_cast hc) hs hh b

/-- When the localizations of `f` at order `j + m` in the tube `B × E`, `m = dim B`, with normal
subspace `0 × V` are bounded above, so are the localizations at order `j` of its restriction to the
fibre `{b} × E`, by the cutoff `η` restricted to `{0} × E`. -/
theorem bddAbove_mixedSemiclassicalSobolevNorm_localization_fiber
    (hη : ContDiff ℝ (j + finrank ℝ B) η) (hηc : HasCompactSupport η)
    (hf : ContDiff ℝ (j + finrank ℝ B) f) (hh : 0 < h)
    (hb : BddAbove (Set.range fun z ↦
      (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm (j + finrank ℝ B) h
        fun y ↦ η ((V.map (WithLp.inrL2 ℝ B E).toLinearMap).normalDilation h⁻¹ (y - z)) • f y))
    (b : B) :
    BddAbove (Set.range fun x : E ↦ V.mixedSemiclassicalSobolevNorm j h fun y ↦
      η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (b, y))) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨(∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) * M,
    Set.forall_mem_range.2 fun x ↦ ?_⟩
  exact (V.mixedSemiclassicalSobolevNorm_localization_fiber_le hη hηc hf hh b x).trans
    (mul_le_mul_of_nonneg_left (hM (Set.mem_range_self _)) (by positivity))

/-- **The fibre trace for the uniformly local mixed norms, uniformly in the scale.** Let `V` be a
subspace of `E`, read as the normal directions of the tube `B × E`, `m = dim B`. For `h > 0`, a
compactly supported cutoff `η` of class `Cʲ⁺ᵐ` on `B × E` and `f` of class `Cʲ⁺ᵐ` whose
localizations at order `j + m` are bounded above, the restriction of `f` to the fibre `{b} × E`
satisfies `‖f(b, ·)‖_{j,h,V,η(0, ·)} ≤ C(j, m) ‖f‖_{j+m,h,0×V,η}`, with
`C(j, m) = ∏_{i < m} (j + i + 1) 2^(j+i+2)` independent of `h`, `b` and `f`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_fiber_le
    (hη : ContDiff ℝ (j + finrank ℝ B) η) (hηc : HasCompactSupport η)
    (hf : ContDiff ℝ (j + finrank ℝ B) f) (hh : 0 < h)
    (hb : BddAbove (Set.range fun z ↦
      (V.map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm (j + finrank ℝ B) h
        fun y ↦ η ((V.map (WithLp.inrL2 ℝ B E).toLinearMap).normalDilation h⁻¹ (y - z)) • f y))
    (b : B) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h (fun y : E ↦ η (WithLp.toLp 2 (0, y)))
        (fun y ↦ f (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        (V.map (WithLp.inrL2 ℝ B E).toLinearMap).uniformlyLocalMixedSemiclassicalSobolevNorm
          (j + finrank ℝ B) h η f :=
  V.uniformlyLocalMixedSemiclassicalSobolevNorm_le fun x ↦
    (V.mixedSemiclassicalSobolevNorm_localization_fiber_le hη hηc hf hh b x).trans
      (mul_le_mul_of_nonneg_left
        (mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm _ hb _)
        (by positivity))

end Fiber

end Submodule

namespace TauCeti

open Module Finset

variable {B E F : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {j : ℕ} {h : ℝ} {u : WithLp 2 (B × E) → F}

/-- **The fibre trace into the semiclassical norm of the fibre.** In the tube `B × E`, `m = dim B`,
with every direction of the fibre `E` normal, the restriction of a compactly supported field `u` of
class `Cʲ⁺ᵐ` to the fibre `{b} × E` satisfies `‖u(b, ·)‖_{j,h} ≤ C(j, m) ‖u‖_{j+m,h,0×E}` for the
isotropic semiclassical norm `‖·‖_{j,h}` of the fibre, uniformly in `h > 0`. -/
theorem semiclassicalSobolevNorm_fiber_le (hu : ContDiff ℝ (j + finrank ℝ B) u)
    (hsupp : HasCompactSupport u) (hh : 0 < h) (b : B) :
    semiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (b, y))) ≤
      (∏ i ∈ range (finrank ℝ B), ((j + i + 1 : ℝ) * 2 ^ (j + i + 2))) *
        ((⊤ : Submodule ℝ E).map (WithLp.inrL2 ℝ B E).toLinearMap).mixedSemiclassicalSobolevNorm
          (j + finrank ℝ B) h u := by
  rw [← Submodule.mixedSemiclassicalSobolevNorm_top]
  exact (⊤ : Submodule ℝ E).mixedSemiclassicalSobolevNorm_fiber_le hu hsupp hh b

end TauCeti
