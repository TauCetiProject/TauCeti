/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.EvenToOdd
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Fredholm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.OddBlock
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-!
# The index of the even-to-odd part of an odd self-adjoint operator

Let `D` be a self-adjoint operator on a Hilbert space `E`, graded by a continuous linear
involution `Γ` which `D` anticommutes with, and write `E⁺`, `E⁻` for the `1`- and
`-1`-eigenspaces of `Γ`. The even-to-odd part `D⁺ : dom D ∩ E⁺ → E⁻` of `D`
(`LinearPMap.evenToOddPart`) has kernel the even part `ker D ∩ E⁺` of the kernel of `D`. When the
range of `D` is closed, its cokernel is the odd part `ker D ∩ E⁻`
(`LinearPMap.cokerEvenToOddPartEquiv`): the range of `D` is the orthogonal complement of `ker D`,
so `E = range D ⊕ ker D`, and both summands are `Γ`-invariant, so `E⁻` is the sum of the range of
`D⁺` and of `ker D ∩ E⁻`; the sum is direct because `range D ⊥ ker D`. Hence

`index D⁺ = dim (ker D ∩ E⁺) - dim (ker D ∩ E⁻)`

(`LinearPMap.index_evenToOddPart`). For the operator `[[0, P*], [P, 0]]` of an operator `P`,
graded by `1 ⊕ -1`, this is `dim ker P - dim ker P*`; for a graded tensor product of two such
operators it is the right-hand side of the product formula for the index.

The operator `D⁺` is Fredholm when the bounded realization `D.graphSnd` of `D` on its graph space
is. For self-adjoint `D` this holds exactly when `D` has closed range and finite-dimensional
kernel (`IsSelfAdjoint.isFredholm_graphSnd_iff`, in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Fredholm`), in particular when `D` has compact
resolvent, as for a self-adjoint elliptic operator on a closed manifold.

The same operator can be read as an operator between the two parts. Let
`e : E ≃ₗᵢ E₀ ⊕ E₁` be a unitary carrying `Γ` to `1 ⊕ -1`, so that it identifies `E⁺` with `E₀`
and `E⁻` with `E₁`, and let `K : E₀ → E₁` send `x` to `y` exactly when `D` sends `e⁻¹ (x, 0)` to
`e⁻¹ (0, y)`. Then `e D e⁻¹` is the Hermitian dilation `[[0, K†], [K, 0]]`
(`LinearPMap.eq_hermitianDilation_evenToOddBlock`), so `ker K` is the even and `ker K†` the odd
part of `ker D` (`LinearPMap.kerEquivKerInfEigenspaceOne`,
`LinearPMap.kerAdjointEquivKerInfEigenspaceNegOne`, read off from
`LinearPMap.kerHermitianDilationEvenEquiv` and `LinearPMap.kerHermitianDilationOddEquiv` through
`LinearPMap.map_ker_inf_eigenspace_eq_ker_conj_inf_eigenspace`). When `D` is self-adjoint and
Fredholm on its graph space, `K` is Fredholm on its graph space: it is closed with closed range
(`LinearPMap.isFredholm_graphSnd_of_forall_mem_graph_iff`). This is how the external product
block of Atiyah and Singer, an operator between the sections of the even and the odd bundle, is
read off from the graded tensor sum.

## Main declarations

* `LinearPMap.cokerEvenToOddPartEquiv`: the cokernel of `D⁺` is `ker D ∩ E⁻`.
* `LinearPMap.index_evenToOddPart`: `index D⁺ = dim (ker D ∩ E⁺) - dim (ker D ∩ E⁻)`.
* `LinearPMap.kerEquivKerInfEigenspaceOne`,
  `LinearPMap.kerAdjointEquivKerInfEigenspaceNegOne`: for the operator `K : E₀ → E₁` read from `D`
  through a splitting, `ker K` and `ker K†` are the even and odd parts of `ker D`.
* `LinearPMap.isClosed_range_of_forall_mem_graph_iff`: `K` has closed range when `D` does.
* `LinearPMap.isFredholm_graphSnd_of_forall_mem_graph_iff`: `K` is Fredholm on its graph space
  when `D` is.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, where the index of the external product is that of the even-to-odd part of the graded
  product operator.
-/

public section

open Module Module.End

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E}
variable (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph)

/-! ### The cokernel of the even-to-odd part -/

/-- The map `ker D ∩ E⁻ → E⁻ ⧸ range D⁺` sending a vector to its class. -/
private def kerToCokerEvenToOddPart :
    ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)) →ₗ[𝕜]
      eigenspace (Γ : End 𝕜 E) (-1) ⧸
        LinearMap.range (evenToOddPart hΓ).toLinearMap :=
  (LinearMap.range (evenToOddPart hΓ).toLinearMap).mkQ ∘ₗ
    Submodule.inclusion inf_le_right

/-- For symmetric `D`, no nonzero vector of `ker D` lies in the range of `D⁺`, which is part of
the range of `D`. -/
private theorem kerToCokerEvenToOddPart_injective (hD : D.IsFormalAdjoint D) :
    Function.Injective (kerToCokerEvenToOddPart hΓ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨k, hkker, hk⟩ h
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have hz' := congrArg Subtype.val hz
  rw [ContinuousLinearMap.coe_coe, coe_evenToOddPart_apply,
    graphSnd_apply_eq_apply_toGraphSpace_symm, Submodule.coe_inclusion] at hz'
  have hrange : k ∈ LinearMap.range D.toFun := ⟨D.toGraphSpace.symm z, hz'⟩
  have hkk : inner 𝕜 k k = (0 : 𝕜) :=
    Submodule.inner_right_of_mem_orthogonal hkker (hD.range_le_orthogonal_ker hrange)
  exact Subtype.ext (inner_self_eq_zero.1 hkk)

/-- A vector `y` of `E⁻` written as `D x + k` with `k ∈ ker D` is `D⁺ x⁺ + k⁻`, where
`x⁺ = ½ (x + Γ x)` and `k⁻ = ½ (k - Γ k)`, the components of `x` in `E⁺` and of `k` in `E⁻`. -/
private theorem exists_eq_evenToOddPart_add (hΓinv : Function.Involutive Γ)
    (y : eigenspace (Γ : End 𝕜 E) (-1)) (x : D.domain) {k : E} (hk : k ∈ D.ker)
    (hy : D x + k = y) :
    ∃ z, ∃ k' : ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)),
      (evenToOddPart hΓ z : E) + k' = y := by
  have hΓy : Γ y = -(y : E) := by simpa using mem_eigenspace_iff.1 y.property
  let x' : D.domain := (2 : 𝕜)⁻¹ • (x + ⟨Γ x, apply_mem_domain_of_anticommute hΓ x.property⟩)
  have hx' : (x' : E) ∈ eigenspace (Γ : End 𝕜 E) 1 := by
    have := (ContinuousLinearMap.equivEigenspaceProd Γ hΓinv x).1.property
    rwa [ContinuousLinearMap.coe_equivEigenspaceProd_fst] at this
  let k' : E := (2 : 𝕜)⁻¹ • (k - Γ k)
  have hk' : k' ∈ D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1) := by
    refine Submodule.mem_inf.2
      ⟨D.ker.smul_mem _ (D.ker.sub_mem hk (apply_mem_ker_of_anticommute hΓ hk)), ?_⟩
    have := (ContinuousLinearMap.equivEigenspaceProd Γ hΓinv k).2.property
    rwa [ContinuousLinearMap.coe_equivEigenspaceProd_snd] at this
  refine ⟨⟨D.toGraphSpace x', toGraphSpace_mem_eigenspace_one hΓ x' hx'⟩, ⟨k', hk'⟩, ?_⟩
  rw [coe_evenToOddPart_apply, graphSnd_toGraphSpace]
  -- `D x⁺ + k⁻ = ½ ((D x + k) - Γ (D x + k)) = ½ (y - Γ y) = y`.
  have hDx' : D x' = (2 : 𝕜)⁻¹ • (D x - Γ (D x)) := by
    simp only [x', LinearPMap.map_smul, LinearPMap.map_add, apply_apply_eq_neg_apply_apply hΓ,
      sub_eq_add_neg]
  have hy' : (y : E) = (2 : 𝕜)⁻¹ • ((D x + k) - Γ (D x + k)) := by
    rw [hy, hΓy]
    module
  rw [hy', hDx', Γ.map_add]
  module

/-- For self-adjoint `D` with closed range, every vector of `E⁻` is congruent modulo the range of
`D⁺` to a vector of `ker D ∩ E⁻`, since `E = range D ⊕ ker D`. -/
private theorem kerToCokerEvenToOddPart_surjective [CompleteSpace E]
    (hΓinv : Function.Involutive Γ) (hD : IsSelfAdjoint D)
    (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E)) :
    Function.Surjective (kerToCokerEvenToOddPart hΓ) := by
  have : CompleteSpace (LinearMap.range D.toFun) := hR.completeSpace_coe
  intro c
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hy : (y : E) ∈ LinearMap.range D.toFun ⊔ D.ker := by
    rw [← hD.orthogonal_range_eq_ker, Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top
  obtain ⟨_, ⟨x, rfl⟩, k, hk, hxk⟩ := Submodule.mem_sup.1 hy
  obtain ⟨z, k', h⟩ := exists_eq_evenToOddPart_add hΓ hΓinv y x hk hxk
  refine ⟨k', (Submodule.Quotient.eq _).2 ⟨-z, Subtype.ext ?_⟩⟩
  simp [← h]

/-- **The cokernel of the even-to-odd part.** For a self-adjoint operator `D` with closed range,
anticommuting with an involution `Γ`, the cokernel `E⁻ ⧸ range D⁺` of the even-to-odd part is
the odd part `ker D ∩ E⁻` of the kernel of `D`. Its inverse sends a vector to its class
(`LinearPMap.cokerEvenToOddPartEquiv_symm_apply`). -/
noncomputable def cokerEvenToOddPartEquiv [CompleteSpace E] (hΓinv : Function.Involutive Γ)
    (hD : IsSelfAdjoint D) (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E)) :
    (eigenspace (Γ : End 𝕜 E) (-1) ⧸
        LinearMap.range (evenToOddPart hΓ).toLinearMap) ≃ₗ[𝕜]
      ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)) :=
  (LinearEquiv.ofBijective (kerToCokerEvenToOddPart hΓ)
    ⟨kerToCokerEvenToOddPart_injective hΓ hD.isFormalAdjoint,
      kerToCokerEvenToOddPart_surjective hΓ hΓinv hD hR⟩).symm

@[simp]
theorem cokerEvenToOddPartEquiv_symm_apply [CompleteSpace E] (hΓinv : Function.Involutive Γ)
    (hD : IsSelfAdjoint D) (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E))
    (k : ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1))) :
    (cokerEvenToOddPartEquiv hΓ hΓinv hD hR).symm k =
      Submodule.Quotient.mk (Submodule.inclusion inf_le_right k) :=
  (rfl)

/-- **The index of the even-to-odd part.** For a self-adjoint operator `D` with closed range,
anticommuting with an involution `Γ`, the index of the even-to-odd part `D⁺ : dom D ∩ E⁺ → E⁻` is
`dim (ker D ∩ E⁺) - dim (ker D ∩ E⁻)`. It is a Fredholm index when `D` also has
finite-dimensional kernel (`LinearPMap.isFredholm_evenToOddPart`,
`IsSelfAdjoint.isFredholm_graphSnd_iff`). -/
theorem index_evenToOddPart [CompleteSpace E] (hΓinv : Function.Involutive Γ)
    (hD : IsSelfAdjoint D) (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E)) :
    (evenToOddPart hΓ).index =
      (finrank 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1) : ℤ) -
        finrank 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)) := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, (kerEvenToOddPartEquiv hΓ).finrank_eq,
    (cokerEvenToOddPartEquiv hΓ hΓinv hD hR).finrank_eq]

/-! ### The even-to-odd block through a splitting -/

section Splitting

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace 𝕜 E₀] [NormedAddCommGroup E₁]
  [InnerProductSpace 𝕜 E₁] {e : E ≃ₗᵢ[𝕜] WithLp 2 (E₀ × E₁)} {K : E₀ →ₗ.[𝕜] E₁}
  (he : ∀ x, e (Γ x) = WithLp.toLp 2 ((e x).fst, -(e x).snd))
  (hK : ∀ x y, (x, y) ∈ K.graph ↔
    (e.symm (WithLp.toLp 2 (x, 0)), e.symm (WithLp.toLp 2 (0, y))) ∈ D.graph)

include hK in
/-- **The kernel of an operator read through a splitting.** If `K` sends `x` to `y` exactly when
`D` sends `e⁻¹ (x, 0)` to `e⁻¹ (0, y)`, then `x ∈ ker K` exactly when `e⁻¹ (x, 0) ∈ ker D`. -/
theorem mem_ker_iff_of_forall_mem_graph_iff {x : E₀} :
    x ∈ K.ker ↔ e.symm (WithLp.toLp 2 (x, 0)) ∈ D.ker := by
  rw [mem_ker_iff_mem_graph, hK, mem_ker_iff_mem_graph, Prod.mk_zero_zero, WithLp.toLp_zero,
    LinearIsometryEquiv.map_zero]

include hΓ he in
/-- Conjugating by `e` carries an operator odd for `Γ` to one odd for `1 ⊕ -1`. -/
private theorem withLpProdMap_id_neg_mem_graph_conj {u w : WithLp 2 (E₀ × E₁)}
    (h : (u, w) ∈ (D.conj e.toContinuousLinearEquiv.toLinearEquiv).graph) :
    ((ContinuousLinearMap.id 𝕜 E₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 E₁) u,
      -(ContinuousLinearMap.id 𝕜 E₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 E₁) w) ∈
      (D.conj e.toContinuousLinearEquiv.toLinearEquiv).graph := by
  -- `e⁻¹ ∘ (1 ⊕ -1) = Γ ∘ e⁻¹`.
  have hΓe (v : WithLp 2 (E₀ × E₁)) :
      e.symm (WithLp.toLp 2 (v.fst, -v.snd)) = Γ (e.symm v) := by
    rw [LinearIsometryEquiv.symm_apply_eq, he, LinearIsometryEquiv.apply_symm_apply]
  rw [mem_graph_conj_iff] at h ⊢
  simpa [hΓe] using hΓ _ _ h

include hΓ he hK in
/-- An operator read through a splitting is the even-to-odd block of the conjugate `e D e⁻¹`. -/
private theorem eq_evenToOddBlock_conj :
    K = (D.conj e.toContinuousLinearEquiv.toLinearEquiv).evenToOddBlock := by
  refine eq_of_eq_graph (Submodule.ext fun p ↦ ?_)
  rw [mem_graph_evenToOddBlock_iff (withLpProdMap_id_neg_mem_graph_conj hΓ he), mem_graph_conj_iff]
  exact hK p.1 p.2

include hK in
/-- **An operator read through a splitting is closed** when `D` is: its graph is the preimage of
the graph of `D` under `(x, y) ↦ (e⁻¹ (x, 0), e⁻¹ (0, y))`. -/
theorem isClosed_of_forall_mem_graph_iff (hD : D.IsClosed) : K.IsClosed := by
  have hgraph : (K.graph : Set (E₀ × E₁)) = (fun p : E₀ × E₁ ↦
      (e.symm (WithLp.toLp 2 (p.1, 0)), e.symm (WithLp.toLp 2 (0, p.2)))) ⁻¹' D.graph :=
    Set.ext fun p ↦ hK p.1 p.2
  rw [LinearPMap.IsClosed, hgraph]
  exact hD.preimage (by fun_prop)

include hΓ he hK in
/-- **An operator read through a splitting has closed range** when `D` does and anticommutes with
`Γ`, and `e` carries `Γ` to `1 ⊕ -1`: `y` lies in the range of `K` exactly when `e⁻¹ (0, y)` lies in
the range of `D`. -/
theorem isClosed_range_of_forall_mem_graph_iff
    (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E)) :
    _root_.IsClosed (LinearMap.range K.toFun : Set E₁) := by
  -- `y ∈ range K` exactly when `e⁻¹ (0, y) ∈ range D`, by the oddness of `e D e⁻¹`.
  have hrange : (LinearMap.range K.toFun : Set E₁) =
      (fun y ↦ e.symm (WithLp.toLp 2 (0, y))) ⁻¹' LinearMap.range D.toFun := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_preimage, mem_range_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨_, (hK x y).1 hx⟩, fun ⟨z, hz⟩ ↦ ⟨(e z).fst, (hK _ y).2 ?_⟩⟩
    have h : (e z, WithLp.toLp 2 (0, y)) ∈ (D.conj e.toContinuousLinearEquiv.toLinearEquiv).graph :=
      mem_graph_conj_iff.2 (by simpa using hz)
    have h' := (mem_graph_of_mem_graph_of_odd (withLpProdMap_id_neg_mem_graph_conj hΓ he) h).1
    rw [mem_graph_conj_iff] at h'
    exact h'
  rw [hrange]
  exact hR.preimage (by fun_prop)

include he in
/-- Following a splitting `e` carrying `Γ` to `1 ⊕ -1` by unitaries `U ⊕ U'` of the two parts gives
a splitting carrying `Γ` to `1 ⊕ -1`. -/
theorem _root_.LinearIsometryEquiv.trans_withLpProdCongr_apply_eq_toLp_neg {E₀' E₁' : Type*}
    [NormedAddCommGroup E₀'] [InnerProductSpace 𝕜 E₀'] [NormedAddCommGroup E₁']
    [InnerProductSpace 𝕜 E₁'] (U : E₀ ≃ₗᵢ[𝕜] E₀') (U' : E₁ ≃ₗᵢ[𝕜] E₁') (x : E) :
    e.trans (LinearIsometryEquiv.withLpProdCongr 2 U U') (Γ x) =
      WithLp.toLp 2 ((e.trans (LinearIsometryEquiv.withLpProdCongr 2 U U') x).fst,
        -(e.trans (LinearIsometryEquiv.withLpProdCongr 2 U U') x).snd) := by
  simp [he]

include hK in
/-- **Transporting an operator read through a splitting.** If `K` sends `x` to `y` exactly when `D`
sends `e⁻¹ (x, 0)` to `e⁻¹ (0, y)`, then its transport `U' K U⁻¹` along unitaries `U` and `U'` is
read from `D` in the same way through the splitting `e` followed by `U ⊕ U'`. -/
theorem mem_graph_arrowCongr_iff_of_forall_mem_graph_iff {E₀' E₁' : Type*}
    [NormedAddCommGroup E₀'] [InnerProductSpace 𝕜 E₀'] [NormedAddCommGroup E₁']
    [InnerProductSpace 𝕜 E₁'] (U : E₀ ≃ₗᵢ[𝕜] E₀') (U' : E₁ ≃ₗᵢ[𝕜] E₁') (x : E₀') (y : E₁') :
    (x, y) ∈ (K.arrowCongr U.toContinuousLinearEquiv.toLinearEquiv
        U'.toContinuousLinearEquiv.toLinearEquiv).graph ↔
      ((e.trans (LinearIsometryEquiv.withLpProdCongr 2 U U')).symm (WithLp.toLp 2 (x, 0)),
        (e.trans (LinearIsometryEquiv.withLpProdCongr 2 U U')).symm (WithLp.toLp 2 (0, y))) ∈
        D.graph := by
  rw [mem_graph_arrowCongr_iff, hK]
  simp

include he in
/-- **A splitting carries the graded parts of a kernel to those of the conjugate.** If `e` carries
`Γ` to `1 ⊕ -1`, it carries the vectors of `ker A` in the `r`-eigenspace of `Γ` onto the vectors
of `ker (e A e⁻¹)` in the `r`-eigenspace of `1 ⊕ -1`. -/
theorem map_ker_inf_eigenspace_eq_ker_conj_inf_eigenspace (A : E →ₗ.[𝕜] E) (r : 𝕜) :
    (A.ker ⊓ eigenspace (Γ : End 𝕜 E) r).map (e.toLinearEquiv : E →ₗ[𝕜] WithLp 2 (E₀ × E₁)) =
      (A.conj e.toLinearEquiv).ker ⊓ eigenspace ((ContinuousLinearMap.id 𝕜 E₀).withLpProdMap 2
        (-ContinuousLinearMap.id 𝕜 E₁) : End 𝕜 (WithLp 2 (E₀ × E₁))) r := by
  rw [Submodule.map_inf _ e.injective, ← ker_conj]
  congr 1
  ext y
  rw [Submodule.mem_map_equiv, mem_eigenspace_iff, mem_eigenspace_iff, ← e.injective.eq_iff]
  simp [he]

variable [CompleteSpace E] [CompleteSpace E₀] [CompleteSpace E₁]

include hΓ he hK in
/-- **An operator read through a splitting is densely defined** when `D` is self-adjoint and
anticommutes with `Γ`, and `e` carries `Γ` to `1 ⊕ -1`: it is the even-to-odd block of the
densely defined operator `e D e⁻¹`, odd for `1 ⊕ -1`. -/
theorem dense_domain_of_forall_mem_graph_iff (hD : IsSelfAdjoint D) :
    Dense (K.domain : Set E₀) := by
  rw [eq_evenToOddBlock_conj hΓ he hK]
  exact dense_evenToOddBlock_domain (withLpProdMap_id_neg_mem_graph_conj hΓ he)
    (hD.conj e).dense_domain

include hΓ he hK in
/-- For self-adjoint `D`, the conjugate `e D e⁻¹` is the Hermitian dilation `[[0, K†], [K, 0]]` of
the operator `K` read from `D` through the splitting `e`. -/
private theorem conj_eq_hermitianDilation (hD : IsSelfAdjoint D) :
    D.conj e.toContinuousLinearEquiv.toLinearEquiv = K.hermitianDilation := by
  rw [eq_evenToOddBlock_conj hΓ he hK]
  exact eq_hermitianDilation_evenToOddBlock (hD.conj e) (withLpProdMap_id_neg_mem_graph_conj hΓ he)

include hΓ he hK in
/-- **The kernel of the adjoint of an operator read through a splitting.** Let `D` be self-adjoint
and anticommute with `Γ`, let `e` carry `Γ` to `1 ⊕ -1`, and let `K` send `x` to `y` exactly when
`D` sends `e⁻¹ (x, 0)` to `e⁻¹ (0, y)`. Then `y ∈ ker K†` exactly when `e⁻¹ (0, y) ∈ ker D`: the
conjugate `e D e⁻¹` is the Hermitian dilation `[[0, K†], [K, 0]]`. -/
theorem mem_ker_adjoint_iff_of_forall_mem_graph_iff (hD : IsSelfAdjoint D) {y : E₁} :
    y ∈ K†.ker ↔ e.symm (WithLp.toLp 2 (0, y)) ∈ D.ker := by
  have h := (mem_ker_hermitianDilation (T := K) (u := WithLp.toLp 2 (0, y)))
  rw [← conj_eq_hermitianDilation hΓ he hK hD, ker_conj, Submodule.mem_map_equiv] at h
  simpa using h.symm

include hΓ he hK in
/-- **The kernel of an operator read through a splitting is the even part of `ker D`.** For
self-adjoint `D`, `x ↦ e⁻¹ (x, 0)` identifies `ker K` with `ker D ∩ E⁺`
(`LinearPMap.coe_kerEquivKerInfEigenspaceOne_apply`): `e` carries `ker D ∩ E⁺` onto the even part
of the kernel of `e D e⁻¹ = [[0, K†], [K, 0]]`, which is `ker K`
(`LinearPMap.kerHermitianDilationEvenEquiv`). -/
noncomputable def kerEquivKerInfEigenspaceOne (hD : IsSelfAdjoint D) :
    K.ker ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1) :=
  K.kerHermitianDilationEvenEquiv.trans ((LinearEquiv.ofEq _ _ (by
      rw [← conj_eq_hermitianDilation hΓ he hK hD]
      exact (map_ker_inf_eigenspace_eq_ker_conj_inf_eigenspace he D 1).symm)).trans
    (e.toLinearEquiv.submoduleMap _).symm)

/-- `LinearPMap.kerEquivKerInfEigenspaceOne` sends `x ∈ ker K` to `e⁻¹ (x, 0)`. -/
@[simp]
theorem coe_kerEquivKerInfEigenspaceOne_apply (hD : IsSelfAdjoint D) (x : K.ker) :
    (kerEquivKerInfEigenspaceOne hΓ he hK hD x : E) = e.symm (WithLp.toLp 2 ((x : E₀), 0)) := by
  simp [kerEquivKerInfEigenspaceOne]

include hΓ he hK in
/-- **The kernel of the adjoint of an operator read through a splitting is the odd part of
`ker D`.** For self-adjoint `D`, `y ↦ e⁻¹ (0, y)` identifies `ker K†` with `ker D ∩ E⁻`
(`LinearPMap.coe_kerAdjointEquivKerInfEigenspaceNegOne_apply`): `e` carries `ker D ∩ E⁻` onto the
odd part of the kernel of `e D e⁻¹ = [[0, K†], [K, 0]]`, which is `ker K†`
(`LinearPMap.kerHermitianDilationOddEquiv`). -/
noncomputable def kerAdjointEquivKerInfEigenspaceNegOne (hD : IsSelfAdjoint D) :
    K†.ker ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)) :=
  K.kerHermitianDilationOddEquiv.trans ((LinearEquiv.ofEq _ _ (by
      rw [← conj_eq_hermitianDilation hΓ he hK hD]
      exact (map_ker_inf_eigenspace_eq_ker_conj_inf_eigenspace he D (-1)).symm)).trans
    (e.toLinearEquiv.submoduleMap _).symm)

/-- `LinearPMap.kerAdjointEquivKerInfEigenspaceNegOne` sends `y ∈ ker K†` to `e⁻¹ (0, y)`. -/
@[simp]
theorem coe_kerAdjointEquivKerInfEigenspaceNegOne_apply (hD : IsSelfAdjoint D) (y : K†.ker) :
    (kerAdjointEquivKerInfEigenspaceNegOne hΓ he hK hD y : E) =
      e.symm (WithLp.toLp 2 (0, (y : E₁))) := by
  simp [kerAdjointEquivKerInfEigenspaceNegOne]

include hΓ he hK in
/-- **An operator read through a splitting is Fredholm when `D` is.** Let `D` be self-adjoint,
anticommute with `Γ` and be Fredholm on its graph space, let `e` carry `Γ` to `1 ⊕ -1`, and let
`K` send `x` to `y` exactly when `D` sends `e⁻¹ (x, 0)` to `e⁻¹ (0, y)`. Then `K` is Fredholm on
its graph space: its kernel and the kernel of its adjoint are the even and odd parts of `ker D`,
and its range is closed (`LinearPMap.isClosed_range_of_forall_mem_graph_iff`). -/
theorem isFredholm_graphSnd_of_forall_mem_graph_iff (hD : IsSelfAdjoint D)
    (hF : D.graphSnd.IsFredholm) : K.graphSnd.IsFredholm := by
  obtain ⟨hker, hR⟩ := hD.isFredholm_graphSnd_iff.1 hF
  have := (isClosed_of_forall_mem_graph_iff hK hD.isClosed).completeSpace_graphSpace
  -- `ker K` and `ker K†` are the even and odd parts of the finite-dimensional `ker D`.
  have := (kerEquivKerInfEigenspaceOne hΓ he hK hD).symm.finiteDimensional
  have := (kerAdjointEquivKerInfEigenspaceNegOne hΓ he hK hD).symm.finiteDimensional
  refine ContinuousLinearMap.IsFredholm.of_finite_ker_of_isClosed_range_of_finite_orthogonal _
    K.kerGraphSndEquiv.toLinearEquiv.symm.finiteDimensional ?_ ?_
  · rw [K.range_graphSnd]
    exact isClosed_range_of_forall_mem_graph_iff hΓ he hK hR
  · rwa [K.range_graphSnd,
      orthogonal_range_eq_ker_adjoint (dense_domain_of_forall_mem_graph_iff hΓ he hK hD)]

end Splitting

end LinearPMap
