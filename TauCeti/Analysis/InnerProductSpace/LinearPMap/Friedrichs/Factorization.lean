/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.OfLinearPMap
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Transport
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation

/-!
# The Friedrichs extension of an operator that factors through a closed operator

Let `S` be a densely defined symmetric operator with lower bound `γ` on a Hilbert space `E`, and
`S_F` its Friedrichs extension (`LinearPMap.friedrichsExtension`).

* The domain of `S_F` is the intersection of the form domain of `S` with the domain of the adjoint
  `S†`, and `S_F` acts there as `S†`
  (`LinearPMap.mem_graph_friedrichsExtension_iff_mem_graph_adjoint`,
  `LinearPMap.mem_domain_friedrichsExtension_iff_mem_domain_adjoint`).
* Suppose that `⟪S x, y⟫ = ⟪T x, T y⟫ + γ ⟪x, y⟫` for a closed operator `T : E → F` with core the
  domain of `S`; for instance `S = -div grad` on test functions and `T` the closure of `grad` on
  test functions. Then the closure of the form of `S` is the form `⟪T x, T y⟫ + γ ⟪x, y⟫` on the
  domain of `T` (`LinearPMap.friedrichsClosedForm_eq_ofLinearPMap`), and `S_F = T†T + γ`
  (`LinearPMap.friedrichsExtension_eq_adjointComp_subScalar`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3,
  Theorems 2.12 and 2.13.
-/

public section

open Set TauCeti
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {S : E →ₗ.[𝕜] E} {γ : ℝ}
  (hS : S.IsSymmetricBoundedBelow γ) (hdense : Dense (S.domain : Set E))

/-- **The Friedrichs extension is the adjoint on the form domain.** A pair `(x, h)` lies on the
graph of the Friedrichs extension of `S` exactly when `x` lies in the form domain of `S` and
`(x, h)` lies on the graph of `S†`. -/
theorem mem_graph_friedrichsExtension_iff_mem_graph_adjoint {x h : E} :
    (x, h) ∈ (friedrichsExtension hS hdense).graph ↔
      x ∈ (friedrichsClosedForm hS).domain ∧ (x, h) ∈ S.adjoint.graph := by
  rw [domain_friedrichsClosedForm, mem_graph_friedrichsExtension_iff]
  constructor
  · rintro ⟨u, hu, hform⟩
    exact ⟨⟨u, hu⟩, le_graph_of_le (friedrichsExtension_le_adjoint hS hdense)
      ((mem_graph_friedrichsExtension_iff hS hdense).2 ⟨u, hu, hform⟩)⟩
  · rintro ⟨⟨u, rfl⟩, hadj⟩
    refine ⟨u, rfl, fun v ↦ ?_⟩
    -- Both sides are continuous in `v`, so it is enough to take `v` in the domain of `S`.
    refine (denseRange_toFriedrichsSpace hS).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
    obtain ⟨z, hz, hzh⟩ := S.adjoint.mem_graph_iff.1 hadj
    dsimp only at hz hzh
    rw [friedrichsForm_toFriedrichsSpace_right, friedrichsInclusion_toFriedrichsSpace, ← hzh,
      adjoint_isFormalAdjoint hdense z y, hz]
    rfl

/-- **The domain of the Friedrichs extension** is the intersection of the form domain of `S` with
the domain of `S†`. -/
theorem mem_domain_friedrichsExtension_iff_mem_domain_adjoint {x : E} :
    x ∈ (friedrichsExtension hS hdense).domain ↔
      x ∈ (friedrichsClosedForm hS).domain ∧ x ∈ S.adjoint.domain := by
  simp only [mem_domain_iff, mem_graph_friedrichsExtension_iff_mem_graph_adjoint,
    exists_and_left]

section Factorization

variable {T : E →ₗ.[𝕜] F}

/-- If `⟪S x, y⟫ = ⟪T x, T y⟫ + γ ⟪x, y⟫` on the domain of `S`, a core of the closed operator `T`,
then the domain of `T` lies in the form domain of `S`: the form norm of `S` is the graph norm of
`T`. -/
private theorem mem_range_friedrichsInclusion_of_hasCore (hcore : T.HasCore S.domain)
    (h : ∀ x y : S.domain, ⟪S x, (y : E)⟫_𝕜 =
      ⟪T ⟨x, hcore.le_domain x.property⟩, T ⟨y, hcore.le_domain y.property⟩⟫_𝕜 +
        (γ : 𝕜) * ⟪(x : E), (y : E)⟫_𝕜) (x : T.domain) :
    (x : E) ∈ range (friedrichsInclusion hS) := by
  let i : S.domain →ₗ[𝕜] T.graphSpace :=
    T.toGraphSpace.toLinearMap ∘ₗ Submodule.inclusion hcore.le_domain
  have hnorm (d : S.domain) : ‖toFriedrichsSpace hS d‖ ≤ 1 * ‖i d‖ := by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toFriedrichsSpace_sq, h]
    simp only [i, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, norm_toGraphSpace_sq,
      _root_.map_add, inner_self_eq_norm_sq, RCLike.re_ofReal_mul, Submodule.coe_inclusion]
    exact le_of_eq (by rw [Submodule.inclusion_apply]; ring)
  rw [← T.graphFst_toGraphSpace x]
  exact apply_mem_range_friedrichsInclusion hS (i := i.toAddMonoidHom)
    hcore.denseRange_toGraphSpace (g := AddMonoidHom.id _) hnorm (G := T.graphFst)
    T.graphFst.continuous (fun d ↦ T.graphFst_toGraphSpace ⟨d, hcore.le_domain d.property⟩)
    (T.toGraphSpace x)

variable [CompleteSpace F]

include hdense in
/-- **The closed form of an operator that factors through a closed operator.** If
`⟪S x, y⟫ = ⟪T x, T y⟫ + γ ⟪x, y⟫` on the domain of `S`, and this domain is a core of the closed
operator `T`, then the closure of the form of `S` is the form `⟪T x, T y⟫ + γ ⟪x, y⟫` on the
domain of `T`. -/
theorem friedrichsClosedForm_eq_ofLinearPMap (hT : T.IsClosed) (hcore : T.HasCore S.domain)
    (h : ∀ x y : S.domain, ⟪S x, (y : E)⟫_𝕜 =
      ⟪T ⟨x, hcore.le_domain x.property⟩, T ⟨y, hcore.le_domain y.property⟩⟫_𝕜 +
        (γ : 𝕜) * ⟪(x : E), (y : E)⟫_𝕜) :
    friedrichsClosedForm hS = SemiboundedForm.ofLinearPMap T γ := by
  let q := SemiboundedForm.ofLinearPMap T γ
  have hq : q.IsClosed := (SemiboundedForm.isClosed_ofLinearPMap_iff T γ).2 hT
  have hqd : Dense (q.domain : Set E) := by
    rw [SemiboundedForm.ofLinearPMap_domain]
    exact hdense.mono hcore.le_domain
  refine SemiboundedForm.eq_of_operator_eq (isClosed_friedrichsClosedForm hS) hq
    (dense_domain_friedrichsClosedForm hS hdense) hqd ?_
  rw [operator_friedrichsClosedForm]
  -- The operator of the form of `T` is a self-adjoint extension of `S` inside the form domain.
  refine (eq_friedrichsExtension_of_isSelfAdjoint hS hdense (q.isSelfAdjoint_operator hqd hq)
    (le_of_le_graph ?_) fun x ↦ ?_).symm
  · intro p hp
    obtain ⟨x, rfl⟩ := (mem_graph_iff' _).1 hp
    refine (q.mem_graph_operator_iff hqd).2 ⟨⟨x, ?_⟩, rfl, fun v ↦ ?_⟩
    · rw [SemiboundedForm.ofLinearPMap_domain]
      exact hcore.le_domain x.property
    · have hv : (v : E) ∈ T.domain := by
        simpa only [q, SemiboundedForm.ofLinearPMap_domain] using v.property
      rw [SemiboundedForm.ofLinearPMap_form_apply]
      -- The identity holds for `v` in the domain of `S`, hence on the closure of its graph.
      have hs : _root_.IsClosed {p : E × F | ⟪T ⟨x, hcore.le_domain x.property⟩, p.2⟫_𝕜 +
          (γ : 𝕜) * ⟪(x : E), p.1⟫_𝕜 = ⟪S x, p.1⟫_𝕜} :=
        isClosed_eq (by fun_prop) (by fun_prop)
      refine hcore.graph_subset_of_isClosed hs ?_ (T.mem_graph ⟨v, hv⟩)
      intro p hp
      obtain ⟨y, rfl⟩ := (mem_graph_iff' _).1 hp
      have hy : (y : E) ∈ S.domain := (Submodule.mem_inf.1 y.property).1
      have hTy : T.domRestrict S.domain y = T ⟨y, hcore.le_domain hy⟩ := domRestrict_apply rfl
      rw [mem_ofPred_eq, h x ⟨y, hy⟩, hTy]
  · have hx : (x : E) ∈ T.domain := by
      simpa only [q, SemiboundedForm.ofLinearPMap_domain] using
        q.domain_operator_le hqd x.property
    exact mem_range_friedrichsInclusion_of_hasCore hS hcore h ⟨x, hx⟩

/-- **The Friedrichs extension of an operator that factors through a closed operator.** If
`⟪S x, y⟫ = ⟪T x, T y⟫ + γ ⟪x, y⟫` on the domain of `S`, and this domain is a core of the closed
operator `T`, then the Friedrichs extension of `S` is `T†T + γ`. -/
theorem friedrichsExtension_eq_adjointComp_subScalar (hT : T.IsClosed)
    (hcore : T.HasCore S.domain)
    (h : ∀ x y : S.domain, ⟪S x, (y : E)⟫_𝕜 =
      ⟪T ⟨x, hcore.le_domain x.property⟩, T ⟨y, hcore.le_domain y.property⟩⟫_𝕜 +
        (γ : 𝕜) * ⟪(x : E), (y : E)⟫_𝕜) :
    friedrichsExtension hS hdense = T.adjointComp.subScalar (-(γ : 𝕜)) := by
  rw [← SemiboundedForm.operator_ofLinearPMap T γ (hdense.mono hcore.le_domain),
    ← operator_friedrichsClosedForm]
  congr 1
  exact friedrichsClosedForm_eq_ofLinearPMap hS hdense hT hcore h

end Factorization

end LinearPMap
