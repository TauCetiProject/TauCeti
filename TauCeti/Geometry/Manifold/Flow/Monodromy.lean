/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.ReturnDerivative
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.LinearAlgebra.Projection.SplittingEquiv
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.LinearAlgebra.Charpoly.Eigenline
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# The normal return derivative and the monodromy of a periodic orbit

Let `v` be a `C¹` vector field on a boundaryless finite-dimensional manifold, and let `p` return to
itself at time `T₀`. A function `g` with `dg_p (v p) ≠ 0` cuts out a local section through `p`
transverse to `v`, with tangent space `ker dg_p`. The linearized return map
`DP_p = TauCeti.returnDerivative v g T₀ p` maps `T_p M` into `ker dg_p` and kills `v p`, and its
restriction to `ker dg_p` is the normal return derivative
`N = TauCeti.normalReturnDerivative v g T₀ p h`, the linearization of the return map of the
section. Counted with algebraic multiplicity, the eigenvalues of `N` are the Floquet multipliers
of the orbit with one copy of the trivial multiplier `1` removed; so `N` itself has eigenvalue `1`
exactly when `1` is a multiple Floquet multiplier. `TauCeti.Geometry.Manifold.Flow.ReturnDerivative`
shows that the spectrum of `N` and of its powers depends neither on the section nor on the base
point; this file relates `N` to `DP_p` and to the monodromy of the orbit.

The main results are:

* `TauCeti.charpoly_returnDerivative_eq_X_mul`: since `T_p M = ker dg_p ⊕ ℝ v p` with `DP_p`
  mapping everything into the first summand, `charpoly DP_p = X * charpoly N`.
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
* `TauCeti.quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative`,
  `TauCeti.equivOfIsCompl_conj_normalReturnDerivative`: `Submodule.quotientEquivOfIsCompl`
  conjugates the quotient monodromy on `T_p M ⧸ (ℝ ∙ v p)` to `N`, and projection along `v p`
  (`Submodule.equivOfIsCompl`) conjugates `N` to the restriction of `DΦ_{T₀}` to any
  `DΦ_{T₀}`-invariant complement `ξ` of `ℝ ∙ v p`.
* `TauCeti.not_hasEigenvalue_returnDerivative_of_surjective`: if the linearization
  `(τ, ξ) ↦ τ • v p + (DΦ_{T₀} - 1) ξ` of the closed-orbit equation is onto, the return is
  nondegenerate.
* `TauCeti.returnDerivative_eq_smul_of_mfderiv_flowOf_eq`: if the monodromy of a second field
  with the same closed orbit through `p` is that of `v` composed with a map acting as
  multiplication by `c` modulo `ℝ ∙ v p`, its linearized return map is `c • DP_p`.
* `TauCeti.returnDerivative_eq_smul_of_eqOn_compl`: the same for a field agreeing with `v` off a
  closed set avoided by the orbit after time `σ`, whose time-`σ` map at `p` differs from that of
  `v` by a map acting as `c` modulo `ℝ ∙ v p`; the comparison rests on the composition of the flow
  through a region where the two fields agree, `TauCeti.mfderiv_flowOf_add_eq_of_eqOn`.

As in `TauCeti.Geometry.Manifold.Flow.ReturnDerivative`, `T₀` need not be the least period, and the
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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {T₀ : ℝ} {p : M}

/-- **The linearized return map splits off the normal return derivative.** If the linearized
return map of a section transverse to `v` takes values in the tangent space `ker dg_p` of the
section, its characteristic polynomial is `X` times that of the normal return derivative. -/
theorem charpoly_returnDerivative_eq_X_mul (hgv : mvfderiv I g p (v p) ≠ 0)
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
    LinearMap.surjective_of_ne_zero fun h0 ↦ hgv (LinearMap.congr_fun h0 (v p))
  have hrank : Module.finrank ℝ (TangentSpace I p ⧸ K) = 1 :=
    ((mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ).quotKerEquivOfSurjective
      hsurj).finrank_eq.trans (Module.finrank_self ℝ)
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ K A hK, hQ, LinearMap.charpoly_zero,
    hrank, pow_one, mul_comm, normalReturnDerivative_def]

section InvariantComplement

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
include hv hP hp

omit [FiniteDimensional ℝ E] in
/-- **The monodromy fixes the field.** At a periodic point `p` with `flowOf v T₀ p = p`, the
monodromy `DΦ_{T₀}` fixes `v p`. -/
theorem mfderiv_flowOf_apply_self_of_flowOf_eq [CompleteSpace E] :
    mfderiv I I (flowOf v T₀) p (v p) = v p :=
  -- The tangent spaces at `flowOf v T₀ p` and at `p` are both the model space `E`, so
  -- `congrArg v hp` is a well-typed equation of vectors in `E`.
  (mfderiv_flowOf_apply_self hv hP).trans (congrArg v hp)

omit [FiniteDimensional ℝ E] in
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
theorem charpoly_mfderiv_flowOf_eq_X_sub_one_mul_charpoly_mapQ (hv0 : v p ≠ 0)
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
theorem charpoly_mfderiv_flowOf_eq_X_sub_one_mul_of_isCompl (hv0 : v p ≠ 0)
    {ξ : Submodule ℝ (TangentSpace I p)} (hξ : IsCompl ξ (ℝ ∙ v p))
    {R : Module.End ℝ ξ} (hR : ∀ w : ξ, (R w : TangentSpace I p) = mfderiv I I (flowOf v T₀) p w) :
    (mfderiv I I (flowOf v T₀) p).toLinearMap.charpoly = (X - 1) * R.charpoly := by
  have hL := span_singleton_le_comap_mfderiv_flowOf hv hP hp
  rw [charpoly_mfderiv_flowOf_eq_X_sub_one_mul_charpoly_mapQ hv hP hp hv0 (hL := hL),
    ← Submodule.quotientEquivOfIsCompl_conj_mapQ hξ hL hR, LinearEquiv.charpoly_conj]

omit [FiniteDimensional ℝ E] in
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
`DΦ_{T₀}` on `ξ`, the eigenspace of `DΦ_{T₀}` for `1` has one more dimension than that of `R`, the
extra direction being `v p`. -/
theorem finrank_eigenspace_mfderiv_flowOf_one_of_isCompl (hv0 : v p ≠ 0)
    {ξ : Submodule ℝ (TangentSpace I p)} (hξ : IsCompl ξ (ℝ ∙ v p))
    {R : Module.End ℝ ξ} (hR : ∀ w : ξ, (R w : TangentSpace I p) = mfderiv I I (flowOf v T₀) p w) :
    Module.finrank ℝ (Module.End.eigenspace (mfderiv I I (flowOf v T₀) p).toLinearMap 1) =
      Module.finrank ℝ (Module.End.eigenspace R 1) + 1 := by
  have hdisj : (Module.End.eigenspace R 1).map ξ.subtype ⊓ (ℝ ∙ v p) = ⊥ :=
    (hξ.disjoint.mono_left (Submodule.map_subtype_le _ _)).eq_bot
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    ((Module.End.eigenspace R 1).map ξ.subtype) (ℝ ∙ v p)
  rw [hdisj, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
    finrank_span_singleton hv0] at hsum
  rw [eigenspace_mfderiv_flowOf_one_of_isCompl hv hP hp hξ hR, hsum]

omit [FiniteDimensional ℝ E] in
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

section Return

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p)
  (hgv : mvfderiv I g p (v p) ≠ 0)
include hv hP hp hg hgv

/-- **Quotient-monodromy conjugacy to the normal return derivative.** For any local section
`{g = g p}` transverse to `v` at a periodic point `p`, identifying `T_p M ⧸ (ℝ ∙ v p)` with
`ker dg_p` via `Submodule.quotientEquivOfIsCompl` conjugates the quotient monodromy on
`T_p M ⧸ (ℝ ∙ v p)` to `TauCeti.normalReturnDerivative`. -/
theorem quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative
    {hL : (ℝ ∙ v p) ≤ (ℝ ∙ v p).comap (mfderiv I I (flowOf v T₀) p).toLinearMap}
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    ((ℝ ∙ v p).quotientEquivOfIsCompl _ (isCompl_ker_mvfderiv_span_singleton hgv).symm).conj
        ((ℝ ∙ v p).mapQ (ℝ ∙ v p) (mfderiv I I (flowOf v T₀) p).toLinearMap hL) =
      normalReturnDerivative v g T₀ p h := by
  -- The tangent spaces at `flowOf v T₀ p` and at `p` are both the model space `E`, so `DΦ_{T₀}`
  -- has type `Module.End ℝ (TangentSpace I p)` and `congrArg v hp` equates vectors in `E`.
  let Mo : Module.End ℝ (TangentSpace I p) := (mfderiv I I (flowOf v T₀) p).toLinearMap
  suffices ((ℝ ∙ v p).quotientEquivOfIsCompl _ (isCompl_ker_mvfderiv_span_singleton hgv).symm).conj
      ((ℝ ∙ v p).mapQ (ℝ ∙ v p) Mo hL) = normalReturnDerivative v g T₀ p h from this
  ext w
  have hform := mfderiv_flowTransition_apply hv hP (by rwa [hp]) (by rwa [hp]) w
  rw [congrArg v hp] at hform
  simp only [LinearEquiv.conj_apply_apply, Submodule.quotientEquivOfIsCompl_symm_apply,
    Submodule.mapQ_apply, Submodule.quotientEquivOfIsCompl_apply_mk]
  have hDP : returnDerivative v g T₀ p w ∈
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) :=
    h (LinearMap.mem_range_self _ (w : TangentSpace I p))
  -- `Mo w` differs from the return derivative by a multiple of `v p`, which the projection kills.
  have hMo : Mo w =
      returnDerivative v g T₀ p w - mvfderiv I (flowHittingTime v g T₀ p) p w • v p := by
    rw [returnDerivative_apply]
    exact eq_sub_of_add_eq' hform.symm
  rw [hMo, map_sub, map_smul,
    Submodule.projectionOnto_apply_of_mem_right _ (Submodule.mem_span_singleton_self _),
    Submodule.projectionOnto_apply_of_mem_left _ hDP, smul_zero, sub_zero]
  exact (coe_normalReturnDerivative_apply w).symm

/-- **Invariant-complement monodromy conjugacy.** If `ξ` is any `DΦ_{T₀}`-invariant complement of
`ℝ ∙ v p` at a periodic point `p` and `R : Module.End ℝ ξ` agrees with `DΦ_{T₀}` on `ξ`, projection
along `v p` (`Submodule.equivOfIsCompl`) conjugates the normal return derivative on `ker dg_p` to
`R`. -/
theorem equivOfIsCompl_conj_normalReturnDerivative
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)}
    {ξ : Submodule ℝ (TangentSpace I p)} (hξ : IsCompl ξ (ℝ ∙ v p))
    {R : Module.End ℝ ξ} (hR : ∀ w : ξ, (R w : TangentSpace I p) = mfderiv I I (flowOf v T₀) p w) :
    (Submodule.equivOfIsCompl _ ξ (ℝ ∙ v p) (isCompl_ker_mvfderiv_span_singleton hgv) hξ).conj
        (normalReturnDerivative v g T₀ p h) = R := by
  have hL := span_singleton_le_comap_mfderiv_flowOf hv hP hp
  rw [Submodule.equivOfIsCompl_def, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply,
    ← quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative hv hP hp hg hgv
      (hL := hL),
    LinearEquiv.conj_symm_conj, Submodule.quotientEquivOfIsCompl_conj_mapQ hξ hL hR]

/-- **The monodromy and the normal return derivative.** If `p` returns to itself at time `T₀`, the
characteristic polynomial of the derivative `DΦ_{T₀}` at `p` of the time-`T₀` map of the flow is
`X - 1` times that of the normal return derivative of any transverse section through `p`. The
factor `X - 1` comes from `DΦ_{T₀}` fixing `v p` (`TauCeti.mfderiv_flowOf_apply_self`). -/
theorem charpoly_mfderiv_flowOf_eq_X_sub_one_mul
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    (mfderiv I I (flowOf v T₀) p).toLinearMap.charpoly =
      (X - 1) * (normalReturnDerivative v g T₀ p h).charpoly := by
  have hv0 : v p ≠ 0 := fun h0 ↦ hgv (by rw [h0, map_zero])
  have hL := span_singleton_le_comap_mfderiv_flowOf hv hP hp
  rw [charpoly_mfderiv_flowOf_eq_X_sub_one_mul_charpoly_mapQ hv hP hp hv0 (hL := hL),
    ← quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative hv hP hp hg hgv
      (hL := hL),
    LinearEquiv.charpoly_conj]

/-- **The normal return derivative and the monodromy have the same eigenvalues other than
`1`.** If `p` returns to itself at time `T₀`, every `μ ≠ 1` is an eigenvalue of the normal return
derivative exactly when it is an eigenvalue of the derivative `DΦ_{T₀}` at `p` of the time-`T₀` map
of the flow. -/
theorem hasEigenvalue_normalReturnDerivative_iff_hasEigenvalue_mfderiv_flowOf
    {h : LinearMap.range (returnDerivative v g T₀ p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} {μ : ℝ} (hμ : μ ≠ 1) :
    (normalReturnDerivative v g T₀ p h).HasEigenvalue μ ↔
      Module.End.HasEigenvalue (mfderiv I I (flowOf v T₀) p).toLinearMap μ := by
  refine (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).trans
    (Iff.trans ?_ (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).symm)
  rw [charpoly_mfderiv_flowOf_eq_X_sub_one_mul hv hP hp hg hgv, IsRoot.def, IsRoot.def, eval_mul,
    eval_sub, eval_X, eval_one, mul_eq_zero, or_iff_right (sub_ne_zero.2 hμ)]

/-- **A transverse linearized closed-orbit equation is a nondegenerate return.** If `p` returns to
itself at time `T₀` and every tangent vector `u` at `p` is `τ • v p + (DΦ_{T₀} ξ - ξ)` for some
`τ` and `ξ`, that is, if the linearization `(τ, ξ) ↦ τ • v p + (DΦ_{T₀} - 1) ξ` of the closed-orbit
equation `Φ_t(x) = x` at `(T₀, p)` is onto, then `1` is not an eigenvalue of the linearized return
map of any section `{g = g p}` transverse to `v`. -/
theorem not_hasEigenvalue_returnDerivative_of_surjective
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
    ← quotientEquivOfIsCompl_conj_mapQ_mfderiv_flowOf_eq_normalReturnDerivative hv hP hp hg hgv
      (hL := hL), Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearEquiv.charpoly_conj,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  exact hQ h

/-- **Rescaling the monodromy transversally rescales the linearized return map.** Let `w` be a
second `C¹` field with `w p = v p` along which `p` also returns at time `T₀`. If the monodromy of
`w` factors as `DΦ^w_{T₀} = DΦ^v_{T₀} ∘ D` through a map `D` of `T_p M` which acts as
multiplication by `c` modulo the flow line `ℝ ∙ v p`, then the linearized return maps of every
section `{g = g p}` transverse to `v` satisfy `DP^w_p = c • DP^v_p`. -/
theorem returnDerivative_eq_smul_of_mfderiv_flowOf_eq {w : (x : M) → TangentSpace I x}
    (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) (hPw : (T₀, p) ∈ flowDomain w)
    (hpw : flowOf w T₀ p = p) (hwv : w p = v p) {D : TangentSpace I p → TangentSpace I p} {c : ℝ}
    (hD : ∀ ξ, D ξ - c • ξ ∈ ℝ ∙ v p)
    (hM : ∀ ξ : TangentSpace I p,
      -- The tangent spaces at the two values are both the model space `E`.
      @Eq E (mfderiv I I (flowOf w T₀) p ξ) (mfderiv I I (flowOf v T₀) p (D ξ))) :
    returnDerivative w g T₀ p = c • returnDerivative v g T₀ p := by
  have hgw : mvfderiv I g p (w p) ≠ 0 := hwv ▸ hgv
  refine LinearMap.ext fun ξ ↦ ?_
  rw [LinearMap.smul_apply, ← sub_eq_zero]
  -- Both linearized return maps differ from the monodromies by multiples of the field at `p`.
  -- All tangent spaces are the model space `E`, in which the computation takes place.
  set α := mvfderiv I (flowHittingTime w g T₀ p) p ξ
  set β := mvfderiv I (flowHittingTime v g T₀ p) p ξ
  have hfix := mfderiv_flowOf_apply_self_of_flowOf_eq hv hP hp
  let V : E := v p
  let A : E := mfderiv I I (flowOf v T₀) p ξ
  let B : E := mfderiv I I (flowOf v T₀) p (D ξ)
  let Rw : E := returnDerivative w g T₀ p ξ
  let Rv : E := returnDerivative v g T₀ p ξ
  have e₁ : Rw = α • V + B :=
    (returnDerivative_apply ξ).trans <|
      (mfderiv_flowTransition_apply hw hPw (by rwa [hpw]) (by rwa [hpw]) ξ).trans <|
        congrArg₂ (fun a b : E ↦ α • a + b) ((congrArg w hpw).trans hwv) (hM ξ)
  have e₂ : Rv = β • V + A :=
    (returnDerivative_apply ξ).trans <|
      (mfderiv_flowTransition_apply hv hP (by rwa [hp]) (by rwa [hp]) ξ).trans <|
        congrArg (fun a : E ↦ β • a + A) (congrArg v hp)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hD ξ)
  have e₃ : B = c • A + r • V := by
    simp only [B, A, V]
    rw [show D ξ = c • ξ + r • v p by rw [hr, add_sub_cancel], map_add, map_smul, map_smul, hfix]
    -- The two sides are the same expression, with `+` and `•` taken in the tangent space at
    -- `flowOf v T₀ p` on the left and in `E` on the right; `TangentSpace I x` is by definition
    -- `E`, so they agree definitionally.
    rfl
  -- So their difference is a multiple `k • v p` of the field.
  set k := α - c * β + r
  have hdiff : Rw - c • Rv = k • V := by
    rw [e₁, e₂, e₃]
    module
  -- Both lie in the tangent space `ker dg_p` of the section, which does not contain `v p`.
  have hker : ∀ {u : (x : M) → TangentSpace I x}, CMDiff 1 (fun y ↦ (⟨y, u y⟩ :
      TangentBundle I M)) → (T₀, p) ∈ flowDomain u → flowOf u T₀ p = p →
      mvfderiv I g p (u p) ≠ 0 →
      mvfderiv I g p (returnDerivative u g T₀ p ξ) = 0 := fun hu hPu hpu hgu ↦
    LinearMap.mem_ker.1 (range_returnDerivative_le_ker hu hPu hpu hg hgu
      (LinearMap.mem_range_self _ ξ))
  let L : E →L[ℝ] ℝ := mvfderiv I g p
  have hk : k * L V = 0 := by
    have hRw : L Rw = 0 := hker hw hPw hpw hgw
    have hRv : L Rv = 0 := hker hv hP hp hgv
    have h := congrArg L hdiff
    rw [map_sub, map_smul, hRw, hRv, smul_zero, sub_zero, map_smul, smul_eq_mul] at h
    exact h.symm
  -- The goal is stated in `TangentSpace I p`, while `hdiff` is stated in `E` through the
  -- abbreviations `Rw` and `Rv`; the two types are definitionally equal, so `change` restates the
  -- goal in `E` and lets `hdiff` rewrite it.
  change Rw - c • Rv = 0
  rw [hdiff, (mul_eq_zero.1 hk).resolve_right hgv, zero_smul]

end Return

/-- **Perturbing a closed orbit off a closed set.** Let `p` return to itself at time `T₀` under a
`C¹` field `v`, and let `w` be a `C¹` field agreeing with `v` off a closed set `S` which the orbit
of `p` avoids after time `σ`, with `0 ≤ σ ≤ T₀`. Suppose that the time-`σ` maps of `w` and `v` carry
`p` to the same point, and that there the derivative of the time-`σ` map of `w` is that of `v`
composed with a map `D` acting as multiplication by `c` modulo `ℝ ∙ v p`. Then `p` returns to
itself at time `T₀` under `w` too, and the linearized return maps of `w` are `c` times those of
`v`. -/
theorem returnDerivative_eq_smul_of_eqOn_compl {w : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hP : (T₀, p) ∈ flowDomain v)
    (hp : flowOf v T₀ p = p) {σ c : ℝ} (hσ : 0 ≤ σ) (hσT : σ ≤ T₀)
    (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) (hw0 : w p = v p)
    (hσw : (σ, p) ∈ flowDomain w) (hσvw : flowOf w σ p = flowOf v σ p)
    {D : TangentSpace I p → TangentSpace I p} (hD : ∀ ξ, D ξ - c • ξ ∈ ℝ ∙ v p)
    (hM : ∀ ξ : TangentSpace I p,
      -- The tangent spaces at the two values are both the model space `E`.
      @Eq E (mfderiv I I (flowOf w σ) p ξ) (mfderiv I I (flowOf v σ) p (D ξ)))
    {S : Set M} (hS : IsClosed S) (hwv : EqOn w v Sᶜ)
    (hSv : ∀ t ∈ Icc σ T₀, flowOf v t p ∉ S) :
    (T₀, p) ∈ flowDomain w ∧ flowOf w T₀ p = p ∧
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g p → mvfderiv I g p (v p) ≠ 0 →
        returnDerivative w g T₀ p = c • returnDerivative v g T₀ p := by
  have hdom : ∀ t ∈ Icc 0 T₀, (t, p) ∈ flowDomain v := fun t ht ↦
    uIcc_subset_setOf_mem_flowDomain hP (Icc_subset_uIcc ht)
  have hσdom := hdom σ ⟨hσ, hσT⟩
  set q := flowOf v σ p
  -- After time `σ`, the trajectory runs where `w = v`, back to `p` at time `T₀`.
  have hsplit {s : ℝ} (hs : s ∈ uIcc 0 (T₀ - σ)) :=
    mem_flowDomain_flowOf_and_flowOf_eq_add hv hP hσ hσT hs
  have hleg : (T₀ - σ, q) ∈ flowDomain v := (hsplit right_mem_uIcc).1
  have hlegS : MapsTo (fun s ↦ flowOf v s q) (uIcc 0 (T₀ - σ)) Sᶜ := by
    intro s hs
    dsimp only [q]
    rw [(hsplit hs).2]
    rw [uIcc_of_le (by linarith)] at hs
    exact hSv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hdomw, hvalw, hderw⟩ :=
    mfderiv_flowOf_add_eq_of_eqOn hv hw hS.isOpen_compl hwv hσw hσvw hleg hlegS
  rw [add_sub_cancel] at hdomw hvalw hderw
  have hvalv : flowOf v (T₀ - σ) q = p := by
    rw [(hsplit right_mem_uIcc).2, add_sub_cancel, hp]
  refine ⟨hdomw, hvalw.trans hvalv, fun g hg hgv ↦
    returnDerivative_eq_smul_of_mfderiv_flowOf_eq hv hP hp hg hgv hw hdomw (hvalw.trans hvalv)
      hw0 hD fun ξ ↦ ?_⟩
  -- The monodromy of `w` is that of `v` composed with `D`.
  have h₁ := mfderiv_flowOf_add_apply hv hσdom rfl hleg (D ξ)
  rw [add_sub_cancel] at h₁
  rw [hderw ξ, hM ξ]
  exact h₁

end TauCeti
