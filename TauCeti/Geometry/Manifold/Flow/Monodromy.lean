/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Return.Derivative
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.LinearAlgebra.Projection.SplittingEquiv
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.LinearAlgebra.Charpoly.Eigenline
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# The normal return derivative and the monodromy of a periodic orbit

Let `v` be a `C¹` vector field on a boundaryless Banach manifold, and let `p` return to
itself at time `T₀`. A `C¹` function `g` with `dg_p (v p) ≠ 0` cuts out a local section through `p`
transverse to `v`, with tangent space `ker dg_p`. The linearized return map
`DP_p = TauCeti.returnDerivative v g T₀ p` maps `T_p M` into `ker dg_p` and kills `v p`, and its
restriction to `ker dg_p` is the normal return derivative
`N = TauCeti.normalReturnDerivative v g T₀ p h`, the linearization of the return map of the
section. In finite dimension the characteristic polynomial of the monodromy is that of `N`
times `X - 1`, so `N` has eigenvalue `1` exactly when `1` is a multiple Floquet multiplier.
`TauCeti.Geometry.Manifold.Flow.Return.Derivative` shows that the eigenvalues of `N` are
independent of the section and base point. This file relates `N` to `DP_p` and to the
monodromy of the orbit. The conjugacy
formulas need only `dg_p (v p) ≠ 0` and the range inclusion defining `N`, once the field and
the closed return are fixed. The characteristic polynomial results and the
surjectivity criterion require finite dimension. The dimension formula for the fixed space
requires only that the fixed space on the complement be finite-dimensional.

The main results are:

* `TauCeti.charpoly_returnDerivative_eq_X_mul`: since `T_p M = ker dg_p ⊕ ℝ v p` with `DP_p`
  mapping everything into the first summand, `charpoly DP_p = X * charpoly N`.
  More generally, it suffices that `dg_p ≠ 0` and that the range lies in `ker dg_p`.
  The induced map on the one-dimensional quotient is then zero.
* `TauCeti.charpoly_mfderiv_flowOf_eq_X_sub_one_mul_charpoly_mapQ`,
  `TauCeti.charpoly_mfderiv_flowOf_eq_X_sub_one_mul_of_isCompl`: section-free and
  invariant-complement splittings `charpoly DΦ_{T₀} = (X - 1) * charpoly (DΦ_{T₀} / (ℝ ∙ v p))`.
* `TauCeti.eigenspace_mfderiv_flowOf_one_of_isCompl`,
  `TauCeti.finrank_eigenspace_mfderiv_flowOf_one_of_isCompl`: since `DΦ_{T₀}` fixes `v p`
  (`TauCeti.mfderiv_flowOf_apply_self_of_flowOf_eq`), its eigenspace for `1` is that of its
  restriction to an invariant complement `ξ` of `ℝ ∙ v p`, plus the line of `v p`; so it is that
  line exactly when `1` is not an eigenvalue of the restriction
  (`TauCeti.eigenspace_mfderiv_flowOf_one_eq_span_iff_of_isCompl`).
* `TauCeti.charpoly_mfderiv_flowOf_eq_X_sub_one_mul`: the derivative `DΦ_{T₀}` of the time-`T₀`
  map of the flow at `p`, the monodromy of the first variational equation along the orbit, has
  characteristic polynomial `(X - 1) * charpoly N`; the factor `X - 1` comes from `DΦ_{T₀}` fixing
  `v p` (`TauCeti.mfderiv_flowOf_apply_self`). Thus `N` and the monodromy have the same
  eigenvalues other than `1`
  (`TauCeti.hasEigenvalue_normalReturnDerivative_iff_hasEigenvalue_mfderiv_flowOf`).
  This eigenvalue comparison holds even in infinite dimension.
* `TauCeti.quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative`,
  `TauCeti.equivOfIsCompl_conj_normalReturnDerivative`: `Submodule.quotientEquivOfIsCompl`
  conjugates the quotient monodromy on `T_p M ⧸ (ℝ ∙ v p)` to `N`, and projection along `v p`
  (`Submodule.equivOfIsCompl`) conjugates `N` to the restriction of `DΦ_{T₀}` to any
  `DΦ_{T₀}`-invariant complement `ξ` of `ℝ ∙ v p`.
* `TauCeti.not_hasEigenvalue_returnDerivative_of_surjective`: if the linearization
  `(τ, ξ) ↦ τ • v p + (DΦ_{T₀} - 1) ξ` of the closed-orbit equation is onto, the return is
  nondegenerate in finite dimension.
* `TauCeti.returnDerivative_eq_smul_of_mfderiv_flowOf_sub_smul_mem_span`: if two fields return
  to `p` at possibly different times with a common velocity line there, and their monodromies
  agree up to multiplication by `c` modulo this line, so do their linearized return maps.
* `TauCeti.returnDerivative_eq_smul_of_eqOn_compl`: the corresponding comparison for two
  fields that reach the same point at possibly different times, then agree near the remaining
  trajectory back to `p` (`TauCeti.mfderiv_flowOf_add_eq_of_eqOn`).

As in `TauCeti.Geometry.Manifold.Flow.Return.Derivative`, `T₀` need not be the least period, and the
return branch need not be the first return to the section.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in
  Mathematics 140, 2012, §12.2 (the Poincaré map, its derivative and the monodromy matrix).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §1.
-/

public section

noncomputable section

open Function Manifold Set Filter Polynomial
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {T₀ : ℝ} {p : M}

/-- **The linearized return map splits off the normal return derivative.** If the linearized
return map takes values in `ker dg_p` and `dg_p ≠ 0`, its characteristic polynomial is `X` times
that of the normal return derivative. This requires no closed return or transversality. -/
theorem charpoly_returnDerivative_eq_X_mul [FiniteDimensional ℝ E]
    (hdg : (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) ≠ 0)
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    (returnDerivative v g T₀ p).charpoly = X * (normalReturnDerivative v g T₀ p h).charpoly := by
  set K := LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)
  set A := returnDerivative v g T₀ p
  have hK : K ≤ K.comap A := fun w _ ↦ h (LinearMap.mem_range_self A w)
  -- `A` maps everything into `K`, so it induces zero on the line `T_p M ⧸ K`.
  have hQ : K.mapQ K A hK = 0 := by
    ext w
    simp only [LinearMap.coe_comp, comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact h (LinearMap.mem_range_self A w)
  have hsurj : Surjective (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) :=
    LinearMap.surjective_of_ne_zero hdg
  have hrank : Module.finrank ℝ (TangentSpace I p ⧸ K) = 1 :=
    ((mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ).quotKerEquivOfSurjective
      hsurj).finrank_eq.trans (Module.finrank_self ℝ)
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ K A hK, hQ, LinearMap.charpoly_zero,
    hrank, pow_one, mul_comm, normalReturnDerivative_def]

section InvariantComplement

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
include hv hP hp

/-- **The monodromy fixes the field.** At a periodic point `p` with `flowOf v T₀ p = p`, the
monodromy `DΦ_{T₀}` fixes `v p`. -/
theorem mfderiv_flowOf_apply_self_of_flowOf_eq [CompleteSpace E] :
    mfderiv I I (flowOf v T₀) p (v p) = v p :=
  -- The tangent spaces at `flowOf v T₀ p` and at `p` are both the model space `E`, so
  -- `congrArg v hp` is a well-typed equation of vectors in `E`.
  (mfderiv_flowOf_apply_self hv hP).trans (congrArg v hp)

/-- At a periodic point `p` with `flowOf v T₀ p = p`, the flow line `ℝ ∙ v p` is invariant under
the monodromy `DΦ_{T₀}`. -/
theorem span_singleton_le_comap_mfderiv_flowOf [CompleteSpace E] :
    (ℝ ∙ v p) ≤ (ℝ ∙ v p).comap (mfderiv I I (flowOf v T₀) p).toLinearMap := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Submodule.mem_comap.2 <| by
    rw [ContinuousLinearMap.coe_coe, mfderiv_flowOf_apply_self_of_flowOf_eq hv hP hp]
    exact Submodule.mem_span_singleton_self (v p)

/-- **Section-free characteristic polynomial of the monodromy.** If `p` returns to itself at time
`T₀` with `v p ≠ 0`, the characteristic polynomial of `DΦ_{T₀}` splits as `X - 1` times that of the
quotient endomorphism induced on `T_p M ⧸ (ℝ ∙ v p)`. -/
theorem charpoly_mfderiv_flowOf_eq_X_sub_one_mul_charpoly_mapQ [FiniteDimensional ℝ E]
    (hv0 : v p ≠ 0)
    {hL : (ℝ ∙ v p) ≤ (ℝ ∙ v p).comap (mfderiv I I (flowOf v T₀) p).toLinearMap} :
    (mfderiv I I (flowOf v T₀) p).toLinearMap.charpoly =
      (X - 1) *
        ((ℝ ∙ v p).mapQ (ℝ ∙ v p) (mfderiv I I (flowOf v T₀) p).toLinearMap hL).charpoly := by
  let Mo : Module.End ℝ (TangentSpace I p) := (mfderiv I I (flowOf v T₀) p).toLinearMap
  have hfix : Mo (v p) = v p := mfderiv_flowOf_apply_self_of_flowOf_eq hv hP hp
  simpa using LinearMap.charpoly_eq_X_sub_C_mul_charpoly_mapQ (T := Mo) (a := 1)
    ⟨Module.End.mem_eigenspace_iff.2 (by rw [hfix, one_smul]), hv0⟩ hL

/-- **Characteristic polynomial of the monodromy on an invariant complement.** If `p` returns to
itself at time `T₀` with `v p ≠ 0`, `ξ` is a complement of `ℝ ∙ v p`, and `R : Module.End ℝ ξ`
agrees with `DΦ_{T₀}` on `ξ`, the characteristic polynomial of `DΦ_{T₀}` is `X - 1` times that of
`R`. -/
theorem charpoly_mfderiv_flowOf_eq_X_sub_one_mul_of_isCompl [FiniteDimensional ℝ E]
    (hv0 : v p ≠ 0)
    {ξ : Submodule ℝ (TangentSpace I p)} (hξ : IsCompl ξ (ℝ ∙ v p))
    {R : Module.End ℝ ξ} (hR : ∀ w : ξ, (R w : TangentSpace I p) = mfderiv I I (flowOf v T₀) p w) :
    (mfderiv I I (flowOf v T₀) p).toLinearMap.charpoly = (X - 1) * R.charpoly := by
  have hL := span_singleton_le_comap_mfderiv_flowOf hv hP hp
  rw [charpoly_mfderiv_flowOf_eq_X_sub_one_mul_charpoly_mapQ hv hP hp hv0 (hL := hL),
    ← Submodule.quotientEquivOfIsCompl_conj_mapQ hξ hL hR, LinearEquiv.charpoly_conj]

/-- **The eigenspace of the monodromy for `1` on an invariant complement.** If `p` returns to
itself at time `T₀`, `ξ` is a complement of `ℝ ∙ v p`, and `R : Module.End ℝ ξ` agrees with
`DΦ_{T₀}` on `ξ`, the vectors fixed by `DΦ_{T₀}` are the vectors of `ξ` fixed by `R`, plus the
multiples of `v p`. -/
theorem eigenspace_mfderiv_flowOf_one_of_isCompl [CompleteSpace E]
    {ξ : Submodule ℝ (TangentSpace I p)} (hξ : IsCompl ξ (ℝ ∙ v p))
    {R : Module.End ℝ ξ} (hR : ∀ w : ξ, (R w : TangentSpace I p) = mfderiv I I (flowOf v T₀) p w) :
    Module.End.eigenspace (mfderiv I I (flowOf v T₀) p).toLinearMap 1 =
      (Module.End.eigenspace R 1).map ξ.subtype ⊔ (ℝ ∙ v p) := by
  set D : Module.End ℝ (TangentSpace I p) := (mfderiv I I (flowOf v T₀) p).toLinearMap
  have hfix : D (v p) = v p := mfderiv_flowOf_apply_self_of_flowOf_eq hv hP hp
  refine le_antisymm (fun w hw ↦ ?_) (sup_le ?_ ?_)
  · -- Split `w = u + c • v p` along `T_p M = ξ ⊕ ℝ ∙ v p`; then `D u = u`.
    have hw' : w ∈ ξ ⊔ (ℝ ∙ v p) := by
      rw [hξ.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw'', rfl⟩ := Submodule.mem_sup.1 hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw''
    rw [Module.End.mem_eigenspace_iff, one_smul, map_add, map_smul, hfix] at hw
    refine Submodule.add_mem_sup ⟨⟨u, hu⟩, ?_, rfl⟩
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, one_smul]
    exact Subtype.ext ((hR ⟨u, hu⟩).trans (add_right_cancel hw))
  · rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, one_smul] at hu
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact (hR u).symm.trans (congrArg Subtype.val hu)
  · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, one_smul]
    exact hfix

/-- **Dimension of the eigenspace of the monodromy for `1`.** If `p` returns to itself at time
`T₀` with `v p ≠ 0`, `ξ` is a complement of `ℝ ∙ v p`, and `R : Module.End ℝ ξ` agrees with
`DΦ_{T₀}` on `ξ`, the fixed space of `DΦ_{T₀}` has one more dimension than that of `R` whenever
the latter is finite-dimensional. The extra direction is `v p`. -/
theorem finrank_eigenspace_mfderiv_flowOf_one_of_isCompl [CompleteSpace E]
    (hv0 : v p ≠ 0)
    {ξ : Submodule ℝ (TangentSpace I p)} (hξ : IsCompl ξ (ℝ ∙ v p))
    {R : Module.End ℝ ξ} (hR : ∀ w : ξ, (R w : TangentSpace I p) = mfderiv I I (flowOf v T₀) p w)
    [FiniteDimensional ℝ (Module.End.eigenspace R 1)] :
    Module.finrank ℝ (Module.End.eigenspace (mfderiv I I (flowOf v T₀) p).toLinearMap 1) =
      Module.finrank ℝ (Module.End.eigenspace R 1) + 1 := by
  have hdisj : (Module.End.eigenspace R 1).map ξ.subtype ⊓ (ℝ ∙ v p) = ⊥ :=
    (hξ.disjoint.mono_left (Submodule.map_subtype_le _ _)).eq_bot
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    ((Module.End.eigenspace R 1).map ξ.subtype) (ℝ ∙ v p)
  rw [hdisj, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
    finrank_span_singleton hv0] at hsum
  rw [eigenspace_mfderiv_flowOf_one_of_isCompl hv hP hp hξ hR, hsum]

/-- **Nondegeneracy through the monodromy.** If `p` returns to itself at time `T₀`, `ξ` is a
complement of `ℝ ∙ v p`, and `R : Module.End ℝ ξ` agrees with `DΦ_{T₀}` on `ξ`, the eigenspace of
`DΦ_{T₀}` for `1` is the line of `v p` exactly when `1` is not an eigenvalue of `R`. -/
theorem eigenspace_mfderiv_flowOf_one_eq_span_iff_of_isCompl [CompleteSpace E]
    {ξ : Submodule ℝ (TangentSpace I p)} (hξ : IsCompl ξ (ℝ ∙ v p))
    {R : Module.End ℝ ξ} (hR : ∀ w : ξ, (R w : TangentSpace I p) = mfderiv I I (flowOf v T₀) p w) :
    Module.End.eigenspace (mfderiv I I (flowOf v T₀) p).toLinearMap 1 = (ℝ ∙ v p) ↔
      ¬R.HasEigenvalue 1 := by
  rw [Module.End.hasEigenvalue_iff, not_not,
    eigenspace_mfderiv_flowOf_one_of_isCompl hv hP hp hξ hR]
  refine ⟨fun heq ↦ (Submodule.eq_bot_iff _).2 fun u hu ↦ Subtype.ext ?_, fun hbot ↦ ?_⟩
  · have hu' : (u : TangentSpace I p) ∈ ℝ ∙ v p := heq ▸ Submodule.mem_sup_left ⟨u, hu, rfl⟩
    exact Submodule.disjoint_def.1 hξ.disjoint _ u.property hu'
  · rw [hbot, Submodule.map_bot, bot_sup_eq]

end InvariantComplement

/-- At a return point, the linearized return map agrees with the derivative of the
fixed-time flow modulo the velocity line, for every level function. -/
theorem returnDerivative_sub_mfderiv_flowOf_mem_span [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p) (ξ : TangentSpace I p) :
    -- Both endpoint tangent spaces have model `E`, and `hp` identifies the endpoint with `p`.
    returnDerivative v g T₀ p ξ -
      (show TangentSpace I p from mfderiv I I (flowOf v T₀) p ξ) ∈ ℝ ∙ v p := by
  have h := mfderiv_flowTransition_apply (g := g) hv hP ξ
  rw [congrArg v hp] at h
  refine Submodule.mem_span_singleton.2 ⟨mvfderiv I (flowHittingTime v g T₀ p) p ξ, ?_⟩
  rw [returnDerivative_apply]
  exact eq_sub_of_add_eq h.symm

section Return

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p)
  (hgv : mvfderiv I g p (v p) ≠ 0)
include hv hP hp hgv

/-- **Quotient-monodromy conjugacy to the normal return derivative.** For any local section
`{g = g p}` transverse to `v` at a periodic point `p`, identifying `T_p M ⧸ (ℝ ∙ v p)` with
`ker dg_p` via `Submodule.quotientEquivOfIsCompl` conjugates the quotient monodromy on
`T_p M ⧸ (ℝ ∙ v p)` to `TauCeti.normalReturnDerivative`. -/
theorem quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative
    [CompleteSpace E]
    {hL : (ℝ ∙ v p) ≤ (ℝ ∙ v p).comap (mfderiv I I (flowOf v T₀) p).toLinearMap}
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    ((ℝ ∙ v p).quotientEquivOfIsCompl _ (isCompl_ker_mvfderiv_span_singleton hgv).symm).conj
        ((ℝ ∙ v p).mapQ (ℝ ∙ v p) (mfderiv I I (flowOf v T₀) p).toLinearMap hL) =
      normalReturnDerivative v g T₀ p h := by
  -- The tangent spaces at `flowOf v T₀ p` and at `p` are both the model space `E`, so `DΦ_{T₀}`
  -- has type `Module.End ℝ (TangentSpace I p)`.
  let Mo : Module.End ℝ (TangentSpace I p) := (mfderiv I I (flowOf v T₀) p).toLinearMap
  suffices ((ℝ ∙ v p).quotientEquivOfIsCompl _ (isCompl_ker_mvfderiv_span_singleton hgv).symm).conj
      ((ℝ ∙ v p).mapQ (ℝ ∙ v p) Mo hL) = normalReturnDerivative v g T₀ p h from this
  ext w
  have hMo : (Submodule.Quotient.mk (returnDerivative v g T₀ p w) :
      TangentSpace I p ⧸ (ℝ ∙ v p)) = Submodule.Quotient.mk (Mo w) :=
    (Submodule.Quotient.eq _).2 (returnDerivative_sub_mfderiv_flowOf_mem_span hv hP hp w)
  have hDP : returnDerivative v g T₀ p w ∈
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) :=
    h (LinearMap.mem_range_self _ (w : TangentSpace I p))
  rw [LinearEquiv.conj_apply_apply, Submodule.quotientEquivOfIsCompl_symm_apply,
    Submodule.mapQ_apply, ← hMo, Submodule.quotientEquivOfIsCompl_apply_mk,
    Submodule.projectionOnto_apply_of_mem_left _ hDP]
  exact (coe_normalReturnDerivative_apply w).symm

/-- **Invariant-complement monodromy conjugacy.** If `ξ` is any `DΦ_{T₀}`-invariant complement of
`ℝ ∙ v p` at a periodic point `p` and `R : Module.End ℝ ξ` agrees with `DΦ_{T₀}` on `ξ`, projection
along `v p` (`Submodule.equivOfIsCompl`) conjugates the normal return derivative on `ker dg_p` to
`R`. -/
theorem equivOfIsCompl_conj_normalReturnDerivative [CompleteSpace E]
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    {ξ : Submodule ℝ (TangentSpace I p)} (hξ : IsCompl ξ (ℝ ∙ v p))
    {R : Module.End ℝ ξ} (hR : ∀ w : ξ, (R w : TangentSpace I p) = mfderiv I I (flowOf v T₀) p w) :
    (Submodule.equivOfIsCompl _ ξ (ℝ ∙ v p) (isCompl_ker_mvfderiv_span_singleton hgv) hξ).conj
        (normalReturnDerivative v g T₀ p h) = R := by
  have hL := span_singleton_le_comap_mfderiv_flowOf hv hP hp
  rw [Submodule.equivOfIsCompl_def, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply,
    ← quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative hv hP hp hgv
      (hL := hL),
    LinearEquiv.conj_symm_conj, Submodule.quotientEquivOfIsCompl_conj_mapQ hξ hL hR]

/-- **The monodromy and the normal return derivative.** If `p` returns to itself at time `T₀`, the
characteristic polynomial of the derivative `DΦ_{T₀}` at `p` of the time-`T₀` map of the flow is
`X - 1` times that of the normal return derivative of any transverse section through `p`. The
factor `X - 1` comes from `DΦ_{T₀}` fixing `v p` (`TauCeti.mfderiv_flowOf_apply_self`). -/
theorem charpoly_mfderiv_flowOf_eq_X_sub_one_mul [FiniteDimensional ℝ E]
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    (mfderiv I I (flowOf v T₀) p).toLinearMap.charpoly =
      (X - 1) * (normalReturnDerivative v g T₀ p h).charpoly := by
  have hv0 : v p ≠ 0 := fun h0 ↦ hgv (by rw [h0, map_zero])
  have hL := span_singleton_le_comap_mfderiv_flowOf hv hP hp
  rw [charpoly_mfderiv_flowOf_eq_X_sub_one_mul_charpoly_mapQ hv hP hp hv0 (hL := hL),
    ← quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative hv hP hp hgv
      (hL := hL),
    LinearEquiv.charpoly_conj]

/-- The eigenvalues of the normal return derivative are those of the monodromy modulo
the flow line, including at `μ = 1`. -/
theorem hasEigenvalue_normalReturnDerivative_iff_hasEigenvalue_mapQ_mfderiv_flowOf
    [CompleteSpace E]
    {hL : (ℝ ∙ v p) ≤ (ℝ ∙ v p).comap (mfderiv I I (flowOf v T₀) p).toLinearMap}
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} (μ : ℝ) :
    (normalReturnDerivative v g T₀ p h).HasEigenvalue μ ↔
      Module.End.HasEigenvalue
        ((ℝ ∙ v p).mapQ (ℝ ∙ v p) (mfderiv I I (flowOf v T₀) p).toLinearMap hL) μ := by
  rw [← quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative hv hP hp hgv
    (hL := hL)]
  symm
  refine hasEigenvalue_iff_of_intertwine
    (e := (ℝ ∙ v p).quotientEquivOfIsCompl _ (isCompl_ker_mvfderiv_span_singleton hgv).symm)
    (fun x ↦ ?_) μ
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- **The normal return derivative and the monodromy have the same eigenvalues other than
`1`.** If `p` returns to itself at time `T₀`, every `μ ≠ 1` is an eigenvalue of the normal return
derivative exactly when it is an eigenvalue of the derivative `DΦ_{T₀}` at `p` of the time-`T₀` map
of the flow. -/
theorem hasEigenvalue_normalReturnDerivative_iff_hasEigenvalue_mfderiv_flowOf [CompleteSpace E]
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} {μ : ℝ} (hμ : μ ≠ 1) :
    (normalReturnDerivative v g T₀ p h).HasEigenvalue μ ↔
      Module.End.HasEigenvalue (mfderiv I I (flowOf v T₀) p).toLinearMap μ := by
  have hL := span_singleton_le_comap_mfderiv_flowOf hv hP hp
  rw [hasEigenvalue_normalReturnDerivative_iff_hasEigenvalue_mapQ_mfderiv_flowOf
    hv hP hp hgv μ (hL := hL)]
  symm
  have hu := isUnit_iff_ne_zero.2 (sub_ne_zero.2 hμ)
  refine hasEigenvalue_iff_of_ker_le_eigenspace (ℝ ∙ v p).mkQ_surjective
    (fun x ↦ by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
      exact (Submodule.mapQ_apply _ _ _ x).symm)
    ?_ (hu.isSMulRegular _) (hu.isSMulRegular _)
  rw [Submodule.ker_mkQ, Submodule.span_singleton_le_iff_mem]
  refine Module.End.mem_eigenspace_iff.2 ?_
  rw [one_smul]
  exact mfderiv_flowOf_apply_self_of_flowOf_eq hv hP hp

include hg

/-- **A transverse linearized closed-orbit equation is a nondegenerate return.** If `p` returns to
itself at time `T₀` and every tangent vector `u` at `p` is `τ • v p + (DΦ_{T₀} ξ - ξ)` for some
`τ` and `ξ`, that is, if the linearization `(τ, ξ) ↦ τ • v p + (DΦ_{T₀} - 1) ξ` of the closed-orbit
equation `Φ_t(x) = x` at `(T₀, p)` is onto, then `1` is not an eigenvalue of the linearized return
map of any section `{g = g p}` transverse to `v`. -/
theorem not_hasEigenvalue_returnDerivative_of_surjective [FiniteDimensional ℝ E]
    (hsurj : ∀ u : TangentSpace I p, ∃ τ : ℝ, ∃ ξ : TangentSpace I p,
      mfderiv I I (flowOf v T₀) p ξ = u + ξ - τ • v p) :
    ¬(returnDerivative v g T₀ p).HasEigenvalue 1 := by
  set Mo : Module.End ℝ (TangentSpace I p) := (mfderiv I I (flowOf v T₀) p).toLinearMap
  have hL := span_singleton_le_comap_mfderiv_flowOf hv hP hp
  set Q : Module.End ℝ (TangentSpace I p ⧸ (ℝ ∙ v p)) := (ℝ ∙ v p).mapQ (ℝ ∙ v p) Mo hL
  -- Modulo the flow line `ℝ ∙ v p` the linearization is `Q - 1` for the quotient monodromy `Q`,
  -- which is conjugate to the normal return derivative. `Q - 1` is onto, since every vector is
  -- `τ • v p + (Mo ξ - ξ)` and `Q` ignores `v p`; hence it is injective.
  have hQsurj : Function.Surjective ⇑(Q - 1) := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨τ, ξ, hξ⟩ := hsurj y
    refine ⟨Submodule.Quotient.mk ξ, ?_⟩
    rw [LinearMap.sub_apply, one_apply_eq_self, Submodule.mapQ_apply, ← Submodule.Quotient.mk_sub,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    -- `Mo` is the underlying linear map of `mfderiv I I (flowOf v T₀) p`, and `hξ` is stated in
    -- the tangent space at `Φ_{T₀}(p)`, which is the tangent space at `p` only up to unfolding
    -- `TangentSpace` to the model space `E`; `simpa [Mo]` cannot bridge the two base points.
    have hMo : Mo ξ = y + ξ - τ • v p := hξ
    rw [hMo, show y + ξ - τ • v p - ξ - y = -(τ • v p) by abel]
    exact (ℝ ∙ v p).neg_mem (Submodule.smul_mem _ τ (Submodule.mem_span_singleton_self (v p)))
  have hQ : ¬Q.HasEigenvalue 1 := by
    intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hx1 : (Q - 1 : Module.End ℝ _) x = (Q - 1 : Module.End ℝ _) 0 := by
      rw [map_zero, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
      simpa using Module.End.mem_eigenspace_iff.1 hx.1
    exact hx.2 (LinearMap.injective_iff_surjective.2 hQsurj hx1)
  intro h
  rw [← hasEigenvalue_normalReturnDerivative_iff
    (h := range_returnDerivative_le_ker hv hP hp hg hgv) one_ne_zero,
    hasEigenvalue_normalReturnDerivative_iff_hasEigenvalue_mapQ_mfderiv_flowOf
      hv hP hp hgv 1 (hL := hL)] at h
  exact hQ h

/-- **Rescaling the monodromy transversally rescales the linearized return map.** Suppose
`v` and `w` return to `p` at times `T₀` and `S`, respectively, with the same velocity line. If
the monodromy of `w` is `c` times that of `v` modulo this line, the linearized return maps on any
common transverse section satisfy `DP^w_p = c • DP^v_p`. -/
theorem returnDerivative_eq_smul_of_mfderiv_flowOf_sub_smul_mem_span [CompleteSpace E]
    {w : (x : M) → TangentSpace I x} {S : ℝ}
    (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) (hPw : (S, p) ∈ flowDomain w)
    (hpw : flowOf w S p = p) (hwv : ℝ ∙ w p = ℝ ∙ v p) {c : ℝ}
    -- Both returns end at `p`. Their target tangent spaces are definitionally the same model
    -- space `E`, so we read both differentials as endomorphisms of the tangent space at `p`.
    (hM : ∀ ξ : TangentSpace I p,
      (show TangentSpace I p from mfderiv I I (flowOf w S) p ξ) -
        c • (show TangentSpace I p from mfderiv I I (flowOf v T₀) p ξ) ∈ ℝ ∙ v p) :
    returnDerivative w g S p = c • returnDerivative v g T₀ p := by
  have hgw : mvfderiv I g p (w p) ≠ 0 := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (show v p ∈ ℝ ∙ w p by rw [hwv]; exact Submodule.mem_span_singleton_self _)
    exact fun h0 ↦ hgv (by rw [← hr, map_smul, h0, smul_zero])
  refine LinearMap.ext fun ξ ↦ ?_
  rw [LinearMap.smul_apply, ← sub_eq_zero]
  refine Submodule.disjoint_def.mp (isCompl_ker_mvfderiv_span_singleton hgv).disjoint _ ?_ ?_
  · exact Submodule.sub_mem _
      (range_returnDerivative_le_ker hw hPw hpw hg hgw (LinearMap.mem_range_self _ ξ))
      (Submodule.smul_mem _ c
        (range_returnDerivative_le_ker hv hP hp hg hgv (LinearMap.mem_range_self _ ξ)))
  have hw' := returnDerivative_sub_mfderiv_flowOf_mem_span (g := g) hw hPw hpw ξ
  rw [hwv] at hw'
  have hv' := returnDerivative_sub_mfderiv_flowOf_mem_span (g := g) hv hP hp ξ
  have h := (ℝ ∙ v p).add_mem
    ((ℝ ∙ v p).sub_mem hw' ((ℝ ∙ v p).smul_mem c hv')) (hM ξ)
  rw [smul_sub, sub_sub_sub_comm, sub_add_cancel] at h
  exact h

end Return

/-- **Perturbing a closed orbit off a closed set.** Let `v` return to `p` at time `T₀`. Suppose
`w` at time `τ` reaches the same point from `p` as `v` at time `σ`, and the derivative of this
time-`τ` map is that of the time-`σ` map composed with a map acting as multiplication by `c`
modulo `ℝ ∙ v p`. If the fields agree off a closed set avoided by the trajectory of `v` between
times `σ` and `T₀`, then `w` returns to `p` at time `τ + (T₀ - σ)` and its linearized return
map is `c` times that of `v`. The remaining leg can run in either direction. -/
theorem returnDerivative_eq_smul_of_eqOn_compl [CompleteSpace E] {w : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hP : (T₀, p) ∈ flowDomain v)
    (hp : flowOf v T₀ p = p) {σ τ c : ℝ} (hσ : (σ, p) ∈ flowDomain v)
    (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M)))
    (hτw : (τ, p) ∈ flowDomain w) (hτσ : flowOf w τ p = flowOf v σ p)
    {D : TangentSpace I p → TangentSpace I p} (hD : ∀ ξ, D ξ - c • ξ ∈ ℝ ∙ v p)
    (hM : ∀ ξ : TangentSpace I p,
      -- The tangent spaces at the two values are both the model space `E`.
      @Eq E (mfderiv I I (flowOf w τ) p ξ) (mfderiv I I (flowOf v σ) p (D ξ)))
    {S : Set M} (hS : IsClosed S) (hwv : EqOn w v Sᶜ)
    (hSv : ∀ t ∈ uIcc σ T₀, flowOf v t p ∉ S) :
    (τ + (T₀ - σ), p) ∈ flowDomain w ∧ flowOf w (τ + (T₀ - σ)) p = p ∧
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g p → mvfderiv I g p (v p) ≠ 0 →
        returnDerivative w g (τ + (T₀ - σ)) p = c • returnDerivative v g T₀ p := by
  set q := flowOf v σ p
  -- From the common point both fields follow the same leg back to `p`.
  have hsplit {s : ℝ} (hs : s ∈ uIcc 0 (T₀ - σ)) :=
    mem_flowDomain_flowOf_and_flowOf_eq_add hv hP hσ hs
  have hleg : (T₀ - σ, q) ∈ flowDomain v := (hsplit right_mem_uIcc).1
  have hlegS : MapsTo (fun s ↦ flowOf v s q) (uIcc 0 (T₀ - σ)) Sᶜ := by
    intro s hs
    dsimp only [q]
    rw [(hsplit hs).2]
    apply hSv
    have hadd : Monotone (σ + ·) := fun _ _ h ↦ add_le_add_right h σ
    simpa only [add_zero, add_sub_cancel] using hadd.mapsTo_uIcc hs
  obtain ⟨hdomw, hvalw, hderw⟩ :=
    mfderiv_flowOf_add_eq_of_eqOn hv hw hS.isOpen_compl hwv hτw hτσ hleg hlegS
  have hvalv : flowOf v (T₀ - σ) q = p := by
    rw [(hsplit right_mem_uIcc).2, add_sub_cancel, hp]
  have hw0 : w p = v p := hwv (show p ∉ S from hp ▸ hSv T₀ right_mem_uIcc)
  refine ⟨hdomw, hvalw.trans hvalv, fun g hg hgv ↦
    returnDerivative_eq_smul_of_mfderiv_flowOf_sub_smul_mem_span hv hP hp hg hgv hw hdomw
      (hvalw.trans hvalv) (by rw [hw0]) fun ξ ↦ ?_⟩
  -- The monodromy of `w` is that of `v` composed with `D`.
  have h₁ := mfderiv_flowOf_add_apply hv hσ rfl hleg (D ξ)
  rw [add_sub_cancel] at h₁
  let Mv : Module.End ℝ (TangentSpace I p) := (mfderiv I I (flowOf v T₀) p).toLinearMap
  have hmem : Mv (D ξ - c • ξ) ∈ ℝ ∙ v p :=
    span_singleton_le_comap_mfderiv_flowOf hv hP hp (hD ξ)
  rw [map_sub, map_smul] at hmem
  rw [hderw ξ, hM ξ, h₁]
  exact hmem

end TauCeti
