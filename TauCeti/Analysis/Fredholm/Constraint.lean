/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import TauCeti.Analysis.Fredholm.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Prod.Ker

/-!
# Linearizations extended by finitely many constraints

Moduli spaces of pseudoholomorphic curves are often cut down by finitely many conditions:
a marked point is required to map into a cycle, a Floer end is matched with an incidence
condition, or the curve is normalized by a slice condition. Linearizing at a solution, the
equation contributes a continuous linear map `D : E →L[𝕜] F`, the conditions contribute a
continuous linear map `L : E →L[𝕜] G` to a finite-dimensional space `G`, typically an evaluation
map followed by the projection to the normal space of the constraint, and the linearization of
the constrained problem is the **extended operator** `D.prod L : E →L[𝕜] F × G`. The constrained
problem is regular when `D.prod L` is onto, and its kernel `ker D ⊓ ker L`
(`ContinuousLinearMap.ker_prod`) is then the candidate tangent space to the constrained moduli
space.

This file is the target-side counterpart of `TauCeti.Analysis.Fredholm.Parametric`, which treats
the domain extension `D₁.coprod D₂` by parameter directions. Everything is read off the exact
sequence
```text
0 → ker (D.prod L) → ker D → G → (F × G) ⧸ range (D.prod L) → F ⧸ range D → 0,
```
whose maps are the inclusion (`ContinuousLinearMap.kerProdToKer`), the restriction
`L.domRestrict D.ker` of the constraint map to the kernel of `D`, the map `g ↦ [(0, g)]`
(`ContinuousLinearMap.constraintToCoker`), and the map induced by the first projection
(`ContinuousLinearMap.cokerProdHom`). Exactness at the three inner terms is
`ContinuousLinearMap.exact_kerProdToKer_domRestrict` (equivalently
`ContinuousLinearMap.ker_domRestrict_eq_comap_ker_prod`),
`ContinuousLinearMap.exact_domRestrict_constraintToCoker` and
`ContinuousLinearMap.exact_constraintToCoker_cokerProdHom`, with no hypotheses. The determinant
line of the extended operator is read off this sequence in
`TauCeti.Analysis.Fredholm.DeterminantLine.Constraint`.

* **Regularity of the constrained problem.** `D.prod L` is onto exactly when `D` is onto and the
  constraint map is onto on the kernel of `D` (`ContinuousLinearMap.surjective_prod_iff`). For a
  constraint `L = (G ⧸ N) ∘ ev` cutting `G` down to a subspace `N`, the second condition reads
  `ev (ker D) ⊔ N = ⊤`: the evaluation map on the solutions of the linearized equation is
  transverse to the constraint (`ContinuousLinearMap.surjective_prod_mkQL_comp_iff`). When `D`
  is onto, the cokernel of the extended operator is the cokernel `G ⧸ L (ker D)` of the
  constraint map on the kernel (`ContinuousLinearMap.constraintCokerEquiv`). Likewise, `D.prod L`
  is injective exactly when the constraint map is injective on the kernel of `D`
  (`ContinuousLinearMap.injective_prod_iff`).
* **Dimensions.** The kernel shrinks by the rank of the constraint map on `ker D`
  (`ContinuousLinearMap.finrank_ker_prod_add_finrank_range_domRestrict`), and the cokernel grows
  by its corank (`ContinuousLinearMap.finrank_quotient_range_prod_add_finrank_range_domRestrict`).
  In particular `D (ker L)` has finite codimension when the range of `D` does
  (`ContinuousLinearMap.finiteDimensional_quotient_map_ker`).
  Hence imposing the constraints lowers the index by `dim G`
  (`ContinuousLinearMap.index_prod`), whether or not the extended operator is onto; for an
  incidence condition with a subspace `N`, where the constraint space is `G ⧸ N`, this is the
  codimension of `N`. For an onto `D`, the extended operator is onto exactly when its kernel has
  the expected dimension (`ContinuousLinearMap.surjective_prod_iff_finrank_ker_add`).
* **Fredholmness.** Over a complete scalar field, with Hausdorff topological vector spaces and
  finite-dimensional `G`, the extended operator is Fredholm exactly when `D` is
  (`ContinuousLinearMap.isFredholm_prod_iff`): `D.prod L` differs from `(x ↦ (D x, 0))` by an
  operator of finite rank.
* **Openness.** Between Banach spaces, regularity of the constrained problem is an open condition
  on the operator: if `D.prod L` is bijective, so is `D'.prod L` for every `D'` near `D`
  (`ContinuousLinearMap.eventually_nhds_bijective_prod`), since the invertible operators form an
  open set once `G` is read in coordinates.
* **Bounded inverses.** Let `D` have a bounded right inverse, and let `P : G → E` be nearly a right
  inverse of `L` with values nearly in the kernel of `D`. Then `D.prod L` has a right inverse whose
  norm is controlled by those of the right inverse of `D`, of `L` and of `P`
  (`ContinuousLinearMap.exists_rightInverse_prod_of_norm_comp_le`). When the kernel of `D` has the
  dimension of `G`, a right inverse of `D.prod L` is a two-sided inverse
  (`ContinuousLinearMap.comp_prod_eq_id_of_finrank_ker_eq`), so along a filter such operators with
  uniform bounds are eventually invertible, with uniformly bounded inverses
  (`ContinuousLinearMap.eventually_exists_inverse_prod_of_tendsto`). For an operator with a
  finite-dimensional kernel on which the constraints are injective, the pair is bounded below
  (`ContinuousLinearMap.exists_forall_norm_le_of_injective_domRestrict_ker`), and injectivity of the
  pair can replace the dimension of the kernel in making the right inverse two-sided
  (`ContinuousLinearMap.exists_inverse_prod_of_norm_comp_le`). The restriction of such an
  inverse to `F × 0`, a right inverse of `D` with range `ker L`, is the map `L.kerSection D` of
  `TauCeti.Analysis.Normed.Operator.Splitting.Basic`.

The exact sequence and the surjectivity criterion hold over any ring; the dimension formulas
need a division ring and the stated finite dimensions, and none of them needs the Fredholm
property.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.4 (evaluation maps and transversality to cycles) and
  Appendix A.1 (Fredholm operators).
-/

public section

namespace ContinuousLinearMap

open Module

section Ring

variable {𝕜 : Type*} [Ring 𝕜]
variable {E F G : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
variable (D : E →L[𝕜] F) (L : E →L[𝕜] G)

/-! ### Exactness at the kernel of `D` -/

/-- Exactness of `0 → ker (D.prod L) → ker D → G` at `ker D`: a solution of the linearized
equation satisfies the linearized constraints exactly when the constraint map kills it. -/
theorem ker_domRestrict_eq_comap_ker_prod :
    (L.domRestrict D.ker).ker = (D.prod L).ker.comap D.ker.subtype := by
  ext ⟨x, hx⟩
  simp

/-- The kernel of the extended operator is the kernel of the constraint map on `ker D`. -/
noncomputable def kerProdEquiv :
    (L.domRestrict D.ker).ker ≃ₗ[𝕜] (D.prod L).ker :=
  (LinearEquiv.ofEq _ _ (ker_domRestrict_eq_comap_ker_prod D L)).trans
    (Submodule.comapSubtypeEquivOfLe ((ker_prod D L).trans_le inf_le_left))

/-- The identification of kernels does not move the underlying vector. -/
theorem kerProdEquiv_apply (x : (L.domRestrict D.ker).ker) :
    ((kerProdEquiv D L x : (D.prod L).ker) : E) = ((x : D.ker) : E) :=
  (rfl)

/-- The inverse identification of kernels does not move the underlying vector either. -/
theorem kerProdEquiv_symm_apply (v : (D.prod L).ker) :
    (((kerProdEquiv D L).symm v : D.ker) : E) = v :=
  (rfl)

/-- The inclusion `ker (D.prod L) → ker D`: a solution of the constrained linearized problem
solves the unconstrained one. It is the first map of the exact sequence of the constraints. -/
def kerProdToKer : (D.prod L).ker →ₗ[𝕜] D.ker :=
  Submodule.inclusion ((ker_prod D L).trans_le inf_le_left)

/-- The inclusion of kernels does not move the underlying vector. It is not a `simp` lemma, since
`ContinuousLinearMap.coe_prod` rewrites the kernel in its type. -/
theorem coe_kerProdToKer_apply (v : (D.prod L).ker) : (kerProdToKer D L v : E) = v :=
  (rfl)

/-- The inclusion of kernels is injective: the exact sequence of the constraints starts with `0`. -/
theorem kerProdToKer_injective : Function.Injective (kerProdToKer D L) :=
  Submodule.inclusion_injective _

/-- Exactness of `0 → ker (D.prod L) → ker D → G` at `ker D`, in terms of the inclusion of
kernels. -/
theorem exact_kerProdToKer_domRestrict :
    Function.Exact (kerProdToKer D L) (L.domRestrict D.ker) := by
  intro x
  constructor
  · intro hx
    exact ⟨kerProdEquiv D L ⟨x, hx⟩,
      Subtype.ext <| (coe_kerProdToKer_apply D L _).trans (kerProdEquiv_apply D L _)⟩
  · rintro ⟨v, rfl⟩
    exact ((ker_prod D L).le v.property).2

/-! ### Exactness at the constraint space -/

/-- The map `G → (F × G) ⧸ range (D.prod L)`, `g ↦ [(0, g)]`: it sends a value of the constraints
to the obstruction to realizing it with zero error in the equation. It is the connecting map
`LinearMap.kerToCoker` of the composition `fst ∘ D.prod L = D`, read on `ker fst = G`. -/
noncomputable def constraintToCoker : G →ₗ[𝕜] (F × G) ⧸ (D.prod L).range :=
  (D.prod L : E →ₗ[𝕜] F × G).kerToCoker (LinearMap.fst 𝕜 F G) ∘ₗ
    (LinearMap.inr 𝕜 F G).codRestrict _ fun _ ↦ rfl

/-- The map into the cokernel sends `g` to the class of `(0, g)`. -/
theorem constraintToCoker_apply (g : G) :
    constraintToCoker D L g = Submodule.Quotient.mk ((0 : F), g) :=
  LinearMap.kerToCoker_apply _ _ _

/-- Exactness of `ker D → G → (F × G) ⧸ range (D.prod L)` at `G`: a value `g` of the
constraints has zero obstruction exactly when it is the value of the constraint map at a
solution of the linearized equation. -/
@[simp]
theorem ker_constraintToCoker :
    LinearMap.ker (constraintToCoker D L) = (L.domRestrict D.ker).range := by
  rw [constraintToCoker, LinearMap.ker_comp,
    (LinearMap.exact_kerCompToKer_kerToCoker _ _).linearMap_ker_eq]
  ext g
  -- `simp` would rewrite the kernels in the subtypes involved (`coe_prod`, `ker_fst`), so the two
  -- inclusions are proved by hand, reading `kerCompToKer` with `coe_kerCompToKer_apply`.
  rw [Submodule.mem_comap, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    have h : ((D y, L y) : F × G) = (0, g) :=
      (LinearMap.coe_kerCompToKer_apply _ _ y).symm.trans (congrArg Subtype.val hy)
    exact ⟨⟨y, congrArg Prod.fst h⟩, congrArg Prod.snd h⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨⟨y, hy⟩,
      Subtype.ext ((LinearMap.coe_kerCompToKer_apply _ _ _).trans (Prod.ext hy rfl))⟩

/-- Exactness of `ker D → G → (F × G) ⧸ range (D.prod L)` at the middle term. -/
theorem exact_domRestrict_constraintToCoker :
    Function.Exact (L.domRestrict D.ker) (constraintToCoker D L) :=
  LinearMap.exact_iff.mpr (ker_constraintToCoker D L)

/-! ### Exactness at the cokernel of the extended operator -/

/-- The map from the cokernel of the extended operator onto the cokernel of `D`, induced by the
projection `F × G → F`: it forgets the obstructions coming from the constraints. It is
`LinearMap.cokerToCokerComp` for the composition `fst ∘ D.prod L = D`. -/
noncomputable def cokerProdHom : ((F × G) ⧸ (D.prod L).range) →ₗ[𝕜] F ⧸ D.range :=
  (Submodule.quotEquivOfEq _ _ (by rw [coe_prod, LinearMap.fst_comp_prod])).toLinearMap ∘ₗ
    (D.prod L : E →ₗ[𝕜] F × G).cokerToCokerComp (LinearMap.fst 𝕜 F G)

/-- The cokernel map sends the class of `(y, g)` to the class of `y`. -/
theorem cokerProdHom_mk (y : F × G) :
    cokerProdHom D L (Submodule.Quotient.mk y) = Submodule.Quotient.mk y.1 := by
  -- `coe_prod` would rewrite the operator in the type of the quotient class and block
  -- `cokerToCokerComp_mk`.
  simp [cokerProdHom, -ContinuousLinearMap.coe_prod]

/-- Every obstruction for `D` is the image of an obstruction for the extended operator. -/
theorem cokerProdHom_surjective : Function.Surjective (cokerProdHom D L) := by
  rintro ⟨y⟩
  exact ⟨Submodule.Quotient.mk (y, 0), cokerProdHom_mk D L _⟩

/-- Exactness of `G → (F × G) ⧸ range (D.prod L) → F ⧸ range D` at the middle term: the
obstructions for the extended operator that vanish in the cokernel of `D` are exactly those coming
from the constraints. -/
@[simp]
theorem ker_cokerProdHom :
    LinearMap.ker (cokerProdHom D L) = LinearMap.range (constraintToCoker D L) := by
  rw [cokerProdHom, LinearEquiv.ker_comp,
    (LinearMap.exact_kerToCoker_cokerToCokerComp _ _).linearMap_ker_eq, constraintToCoker,
    LinearMap.range_comp_of_range_eq_top]
  -- It remains to see that `inr` maps onto `ker fst`.
  rw [LinearMap.range_eq_top]
  rintro ⟨⟨y, g⟩, hy⟩
  obtain rfl : y = 0 := LinearMap.mem_ker.mp hy
  -- The corestriction of `inr` sends `g` to `(0, g)` by definition.
  exact ⟨g, rfl⟩

/-- Exactness of `G → (F × G) ⧸ range (D.prod L) → F ⧸ range D` at the middle term. -/
theorem exact_constraintToCoker_cokerProdHom :
    Function.Exact (constraintToCoker D L) (cokerProdHom D L) :=
  LinearMap.exact_iff.mpr (ker_cokerProdHom D L)

/-! ### Regularity of the constrained problem -/

/-- **The extended operator is onto exactly when `D` is onto and the constraint map is onto on
the kernel of `D`.** This is the regularity criterion for a problem cut down by finitely many
constraints: a regular solution of the equation satisfies the constraints transversally when the
values of the constraint map on the solutions of the linearized equation fill out `G`. This is the
continuous case of `LinearMap.surjective_prod_iff`. -/
theorem surjective_prod_iff :
    Function.Surjective (D.prod L) ↔
      Function.Surjective D ∧ Function.Surjective (L.domRestrict D.ker) :=
  LinearMap.surjective_prod_iff (f := (D : E →ₗ[𝕜] F)) (g := (L : E →ₗ[𝕜] G))

/-- **The extended operator is injective exactly when the constraint map is injective on the
kernel of `D`**: the continuous case of `LinearMap.injective_prod_iff`. -/
theorem injective_prod_iff :
    Function.Injective (D.prod L) ↔ Function.Injective (L.domRestrict D.ker) :=
  LinearMap.injective_prod_iff (f := (D : E →ₗ[𝕜] F)) (g := (L : E →ₗ[𝕜] G))

/-- If `D` is onto, so is the map from the constraint space onto the cokernel of the extended
operator: every obstruction then comes from the constraints. -/
theorem constraintToCoker_surjective (hD : Function.Surjective D) :
    Function.Surjective (constraintToCoker D L) := by
  intro z
  have hz : z ∈ LinearMap.ker (cokerProdHom D L) := by
    have : Subsingleton (F ⧸ D.range) := by
      rw [LinearMap.range_eq_top.mpr hD]
      infer_instance
    exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  rw [ker_cokerProdHom] at hz
  exact LinearMap.mem_range.mp hz

/-- **For an onto `D`, the cokernel of the extended operator is the cokernel of the constraint
map on `ker D`**, identified by `g ↦ [(0, g)]`. It is the obstruction space of the constrained
problem at a regular solution of the unconstrained one. -/
noncomputable def constraintCokerEquiv (hD : Function.Surjective D) :
    (G ⧸ (L.domRestrict D.ker).range) ≃ₗ[𝕜] (F × G) ⧸ (D.prod L).range :=
  (Submodule.quotEquivOfEq _ _ (ker_constraintToCoker D L).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (constraintToCoker_surjective D L hD))

/-- The cokernel equivalence sends the class of `g` to the class of `(0, g)`. -/
theorem constraintCokerEquiv_mk (hD : Function.Surjective D) (g : G) :
    constraintCokerEquiv D L hD (Submodule.Quotient.mk g) = Submodule.Quotient.mk ((0 : F), g) :=
  constraintToCoker_apply D L g

/-! ### Incidence constraints -/

/-- **Transversality to an incidence condition.** Constraining the values of `ev` to a subspace
`N` gives the extended operator `x ↦ (D x, [ev x])` into `F × (G ⧸ N)`. It is onto exactly when
`D` is onto and the values of `ev` on the solutions of the linearized equation are transverse to
`N`. -/
theorem surjective_prod_mkQL_comp_iff (ev : E →L[𝕜] G) (N : Submodule 𝕜 G) :
    Function.Surjective (D.prod (N.mkQL ∘L ev)) ↔
      Function.Surjective D ∧ D.ker.map (ev : E →ₗ[𝕜] G) ⊔ N = ⊤ := by
  have hrange : ((N.mkQL ∘L ev).domRestrict D.ker).range =
      (D.ker.map (ev : E →ₗ[𝕜] G)).map N.mkQ := by
    ext z
    simp
  rw [surjective_prod_iff, ← coe_coe ((N.mkQL ∘L ev).domRestrict D.ker),
    ← LinearMap.range_eq_top, hrange, Submodule.map_mkQ_eq_top, sup_comm]

end Ring

/-! ### Dimensions -/

section DivisionRing

variable {𝕜 : Type*} [DivisionRing 𝕜]
variable {E F G : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
variable (D : E →L[𝕜] F) (L : E →L[𝕜] G)

/-- The constraints cut the kernel of `D` down by the rank of the constraint map on it. -/
theorem finrank_ker_prod_add_finrank_range_domRestrict [FiniteDimensional 𝕜 D.ker] :
    finrank 𝕜 (D.prod L).ker + finrank 𝕜 ((L.domRestrict D.ker).range) =
      finrank 𝕜 D.ker := by
  have h := (L.domRestrict D.ker : D.ker →ₗ[𝕜] G).finrank_range_add_finrank_ker
  rw [(kerProdEquiv D L).finrank_eq] at h
  omega

/-- The kernel of the extended operator is finite dimensional when the kernel of `D` is: it
embeds in `ker D` by `ContinuousLinearMap.kerProdToKer`. -/
theorem finiteDimensional_ker_prod [FiniteDimensional 𝕜 D.ker] :
    FiniteDimensional 𝕜 (D.prod L).ker :=
  Module.Finite.of_injective (kerProdToKer D L) (kerProdToKer_injective D L)

/-- The cokernel of the extended operator is finite dimensional when the cokernel of `D` and the
constraint space are. -/
theorem finiteDimensional_quotient_range_prod [FiniteDimensional 𝕜 (F ⧸ D.range)]
    [FiniteDimensional 𝕜 G] : FiniteDimensional 𝕜 ((F × G) ⧸ (D.prod L).range) :=
  (exact_constraintToCoker_cokerProdHom D L).moduleFinite

/-- The values of `D` on the solutions of finitely many constraints have finite codimension when the
range of `D` does. -/
theorem finiteDimensional_quotient_map_ker [FiniteDimensional 𝕜 (F ⧸ D.range)]
    [FiniteDimensional 𝕜 G] : FiniteDimensional 𝕜 (F ⧸ L.ker.map (D : E →ₗ[𝕜] F)) := by
  have := finiteDimensional_quotient_range_prod D L
  -- These values are the preimage of the range of the extended operator in the first factor.
  have h : L.ker.map (D : E →ₗ[𝕜] F) =
      LinearMap.ker ((D.prod L).range.mkQ ∘ₗ LinearMap.inl 𝕜 F G) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, coe_prod, LinearMap.comap_inl_range_prod]
  exact Module.Finite.of_injective (Submodule.liftQ _ _ h.le)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ h))

/-- The constraints enlarge the cokernel of `D` by the corank of the constraint map on `ker D`. -/
theorem finrank_quotient_range_prod_add_finrank_range_domRestrict
    [FiniteDimensional 𝕜 (F ⧸ D.range)] [FiniteDimensional 𝕜 G] :
    finrank 𝕜 ((F × G) ⧸ (D.prod L).range) +
        finrank 𝕜 ((L.domRestrict D.ker).range) =
      finrank 𝕜 (F ⧸ D.range) + finrank 𝕜 G := by
  have := finiteDimensional_quotient_range_prod D L
  have hcoker := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
    (exact_constraintToCoker_cokerProdHom D L)
  rw [LinearMap.range_eq_top.mpr (cokerProdHom_surjective D L), finrank_top] at hcoker
  have hconstr := (constraintToCoker D L).finrank_range_add_finrank_ker
  rw [ker_constraintToCoker] at hconstr
  omega

/-- **Imposing finitely many constraints lowers the index by their number**, provided the kernel
and cokernel of `D` are finite dimensional. Neither Fredholmness nor surjectivity of the extended
operator is required. -/
theorem index_prod [FiniteDimensional 𝕜 D.ker] [FiniteDimensional 𝕜 (F ⧸ D.range)]
    [FiniteDimensional 𝕜 G] :
    (D.prod L).index = D.index - finrank 𝕜 G := by
  have hker := finrank_ker_prod_add_finrank_range_domRestrict D L
  have hcoker := finrank_quotient_range_prod_add_finrank_range_domRestrict D L
  rw [index_eq_finrank_sub, index_eq_finrank_sub]
  omega

/-- For an onto `D`, the extended operator is onto exactly when its kernel has the expected
dimension `dim ker D - dim G`. -/
theorem surjective_prod_iff_finrank_ker_add [FiniteDimensional 𝕜 D.ker] [FiniteDimensional 𝕜 G]
    (hD : Function.Surjective D) :
    Function.Surjective (D.prod L) ↔ finrank 𝕜 (D.prod L).ker + finrank 𝕜 G = finrank 𝕜 D.ker := by
  have h := finrank_ker_prod_add_finrank_range_domRestrict D L
  rw [surjective_prod_iff, and_iff_right hD, ← coe_coe (L.domRestrict D.ker),
    ← LinearMap.range_eq_top]
  constructor
  · intro htop
    rw [htop, finrank_top] at h
    omega
  · intro hk
    exact Submodule.eq_top_of_finrank_eq (by omega)

variable {D L} in
/-- **As many constraints as the kernel has dimensions.** If the kernel of `D : E → F` is
finite-dimensional, of the same dimension as `G`, then a right inverse of `x ↦ (D x, L x)`, for
constraints `L : E → G`, is a two-sided inverse. -/
theorem comp_prod_eq_id_of_finrank_ker_eq [FiniteDimensional 𝕜 D.ker]
    (hD : finrank 𝕜 D.ker = finrank 𝕜 G) {S : F × G →L[𝕜] E}
    (hS : (D.prod L).comp S = ContinuousLinearMap.id 𝕜 _) :
    S.comp (D.prod L) = ContinuousLinearMap.id 𝕜 _ := by
  have hr : Function.RightInverse S (D.prod L) := fun y ↦ DFunLike.congr_fun hS y
  have hs : Function.Surjective ((D : E →ₗ[𝕜] F).prod (L : E →ₗ[𝕜] G)) := hr.surjective
  have hb := LinearMap.surjective_prod_iff.1 hs
  have : FiniteDimensional 𝕜 G := Module.Finite.of_surjective _ hb.2
  have hi : Function.Injective ((D : E →ₗ[𝕜] F).prod (L : E →ₗ[𝕜] G)) :=
    (LinearMap.bijective_prod_iff.2
      ⟨hb.1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hD).2 hb.2, hb.2⟩).1
  exact ContinuousLinearMap.ext fun e ↦ hi (hr (D.prod L e))

end DivisionRing

/-! ### Fredholmness -/

section Fredholm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E F G : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F]
variable [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G] [T2Space G] [FiniteDimensional 𝕜 G]

/-- **An operator extended by finitely many constraints is Fredholm exactly when the operator
is.** The extended operator differs from `x ↦ (D x, 0)` by the finite-rank operator
`x ↦ (0, L x)`. -/
@[simp]
theorem isFredholm_prod_iff {D : E →L[𝕜] F} {L : E →L[𝕜] G} :
    IsFredholm (D.prod L) ↔ IsFredholm D := by
  have hsplit : D.prod L = (inl 𝕜 F G).comp D + (inr 𝕜 F G).comp L := by
    ext x : 1
    simp
  have hfin (M : E →L[𝕜] G) : ((inr 𝕜 F G).comp M).toLinearMap.HasFiniteRange :=
    LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  rw [hsplit, ← (isFredholm_inl (K := 𝕜) F G).comp_iff_right (f := D)]
  exact ⟨fun h ↦ by simpa using h.add_hasFiniteRange (hfin (-L)),
    fun h ↦ h.add_hasFiniteRange (hfin L)⟩

end Fredholm

/-! ### Openness of regularity -/

section Open

open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G] [T2Space G] [FiniteDimensional 𝕜 G]

/-- **Regularity of a constrained problem is an open condition on the operator.** Between Banach
spaces, with a fixed constraint map `L` to a finite-dimensional Hausdorff space, if the extended
operator `D.prod L` is bijective then so is `D'.prod L` for every operator `D'` close enough to
`D`. -/
theorem eventually_nhds_bijective_prod {D : E →L[𝕜] F} (L : E →L[𝕜] G)
    (h : Function.Bijective (D.prod L)) :
    ∀ᶠ D' in 𝓝 D, Function.Bijective (D'.prod L) := by
  -- Read `G` in coordinates, so that the extended operators act between Banach spaces, where the
  -- invertible operators form an open set.
  let e : G ≃L[𝕜] (Fin (finrank 𝕜 G) → 𝕜) :=
    (Module.finBasis 𝕜 G).equivFun.toContinuousLinearEquiv
  have hiff (D' : E →L[𝕜] F) :
      Function.Bijective (D'.prod (e.toContinuousLinearMap.comp L)) ↔
        Function.Bijective (D'.prod L) := by
    -- The extended operator read in coordinates is `D'.prod L` followed by `id × e`.
    have hcomp : ⇑(D'.prod (e.toContinuousLinearMap.comp L)) =
        (Equiv.prodCongr (Equiv.refl F) e.toEquiv) ∘ D'.prod L := by
      ext <;> simp
    rw [hcomp, Equiv.comp_bijective]
  have hcont : Continuous fun D' : E →L[𝕜] F ↦ D'.prod (e.toContinuousLinearMap.comp L) :=
    (prodₗᵢ 𝕜).continuous.comp (continuous_id.prodMk continuous_const)
  exact ((hcont.tendsto D).eventually
    (IsInvertible.eventually_nhds (isInvertible_iff_bijective.2 ((hiff D).2 h)))).mono
      fun D' hD' ↦ (hiff D').1 (IsInvertible.bijective hD')

end Open

/-! ### Bounded inverses of the extended operator -/

section Inverse

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Right inverses of an operator with constraints.** Let `Q` be a bounded linear right inverse
of `A : E → F`, and let `ℓ : E → G` be constraints. Suppose that `P : G → E` is nearly a right
inverse of `ℓ` with values nearly in the kernel of `A`: `‖A ∘ P‖ ≤ δ` and `‖ℓ ∘ P - id‖ ≤ δ`. If
`‖Q‖ ≤ C`, `‖ℓ‖ ≤ L`, `‖P‖ ≤ m` and `δ (1 + L C) ≤ 1 / 2`, then `x ↦ (A x, ℓ x)` has a bounded
linear right inverse of norm at most `2 (C + m (1 + L C))`. -/
theorem exists_rightInverse_prod_of_norm_comp_le [CompleteSpace F] [CompleteSpace G]
    {A : E →L[𝕜] F} {ℓ : E →L[𝕜] G} {Q : F →L[𝕜] E} (hQ : A.comp Q = ContinuousLinearMap.id 𝕜 F)
    {P : G →L[𝕜] E} {C L m δ : ℝ}
    (hQC : ‖Q‖ ≤ C) (hℓ : ‖ℓ‖ ≤ L) (hP : ‖P‖ ≤ m) (hAP : ‖A.comp P‖ ≤ δ)
    (hℓP : ‖ℓ.comp P - ContinuousLinearMap.id 𝕜 G‖ ≤ δ) (hδ : δ * (1 + L * C) ≤ 1 / 2) :
    ∃ S : F × G →L[𝕜] E, (A.prod ℓ).comp S = ContinuousLinearMap.id 𝕜 (F × G) ∧
      ‖S‖ ≤ 2 * (C + m * (1 + L * C)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hQC
  have hL : 0 ≤ L := (norm_nonneg _).trans hℓ
  have hm : 0 ≤ m := (norm_nonneg _).trans hP
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hAP
  -- `c - ℓ (Q y)` is what remains of the constraint `c` after solving `A x = y` by `Q`.
  have hres (z : F × G) : ‖z.2 - ℓ (Q z.1)‖ ≤ (1 + L * C) * ‖z‖ := by
    have h₁ : ‖ℓ (Q z.1)‖ ≤ L * (C * ‖z‖) :=
      ℓ.le_of_opNorm_le_of_le hℓ (Q.le_of_opNorm_le_of_le hQC (_root_.norm_fst_le z))
    linarith [norm_sub_le z.2 (ℓ (Q z.1)), _root_.norm_snd_le z]
  set S₀ : F × G →L[𝕜] E := Q.comp (fst 𝕜 F G) + P.comp (snd 𝕜 F G - ℓ.comp (Q.comp (fst 𝕜 F G)))
  have hS₀ (z : F × G) : S₀ z = Q z.1 + P (z.2 - ℓ (Q z.1)) := rfl
  obtain ⟨S, hS, hSn⟩ := (A.prod ℓ).exists_rightInverse_of_norm_comp_sub_id_le_half S₀ (by
    refine (opNorm_le_bound _ (by positivity) fun z ↦ ?_).trans hδ
    have e : ((A.prod ℓ).comp S₀ - ContinuousLinearMap.id 𝕜 (F × G)) z =
        (A.comp P (z.2 - ℓ (Q z.1)),
          (ℓ.comp P - ContinuousLinearMap.id 𝕜 G) (z.2 - ℓ (Q z.1))) := by
      have h : A (Q z.1) = z.1 := congrArg (fun T ↦ T z.1) hQ
      refine Prod.ext ?_ ?_
      · simp [hS₀, h]
      · simp only [sub_apply, comp_apply, prod_apply, id_apply, Prod.snd_sub, hS₀]
        rw [map_add]
        abel
    rw [e, mul_assoc]
    exact norm_prod_le_iff.2 ⟨(A.comp P).le_of_opNorm_le_of_le hAP (hres z),
      (ℓ.comp P - ContinuousLinearMap.id 𝕜 G).le_of_opNorm_le_of_le hℓP (hres z)⟩)
  refine ⟨S, hS, hSn.trans (mul_le_mul_of_nonneg_left
    (opNorm_le_bound _ (by positivity) fun z ↦ ?_) zero_le_two)⟩
  rw [hS₀, add_mul, mul_assoc m]
  exact (norm_add_le _ _).trans (add_le_add (Q.le_of_opNorm_le_of_le hQC (_root_.norm_fst_le z))
    (P.le_of_opNorm_le_of_le hP (hres z)))

/-- **A lower bound with constraints.** Let `A : E → F` have a bounded right inverse and a
finite-dimensional kernel, on which the constraints `ℓ : E → G` are injective. Then `A` and `ℓ`
together are bounded below: `‖x‖ ≤ C (‖A x‖ + ‖ℓ x‖)` for a constant `C`. -/
theorem exists_forall_norm_le_of_injective_domRestrict_ker [CompleteSpace 𝕜]
    {A : E →L[𝕜] F} [FiniteDimensional 𝕜 A.ker] {Q : F →L[𝕜] E}
    (hQ : A.comp Q = ContinuousLinearMap.id 𝕜 F) {ℓ : E →L[𝕜] G}
    (hℓ : Function.Injective (ℓ.toLinearMap.domRestrict A.ker)) :
    ∃ C, ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖ℓ x‖) := by
  obtain ⟨K, -, hK⟩ := (ℓ.toLinearMap.domRestrict A.ker).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hℓ)
  refine ⟨‖Q‖ + K * (1 + ‖ℓ‖ * ‖Q‖), fun x ↦ ?_⟩
  -- `x - Q (A x)` lies in the kernel of `A`, where `ℓ` is bounded below.
  have hx : x - Q (A x) ∈ A.ker := by
    have h : A (Q (A x)) = A x := DFunLike.congr_fun hQ (A x)
    rw [LinearMap.mem_ker, coe_coe, map_sub, h, sub_self]
  have h₁ : ‖x - Q (A x)‖ ≤ K * ‖ℓ (x - Q (A x))‖ := by
    simpa using hK.le_mul_dist ⟨_, hx⟩ 0
  have hQA := Q.le_opNorm (A x)
  have h₂ : ‖ℓ (x - Q (A x))‖ ≤ ‖ℓ x‖ + ‖ℓ‖ * (‖Q‖ * ‖A x‖) := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_right (ℓ.le_opNorm_of_le hQA) _)
  calc ‖x‖ ≤ ‖Q (A x)‖ + ‖x - Q (A x)‖ := by simpa using norm_add_le (Q (A x)) (x - Q (A x))
    _ ≤ ‖Q‖ * ‖A x‖ + K * (‖ℓ x‖ + ‖ℓ‖ * (‖Q‖ * ‖A x‖)) :=
        add_le_add hQA (h₁.trans (by gcongr))
    _ ≤ (‖Q‖ + K * (1 + ‖ℓ‖ * ‖Q‖)) * (‖A x‖ + ‖ℓ x‖) := by
        have : 0 ≤ ‖Q‖ * ‖ℓ x‖ + K * ‖A x‖ + K * (‖ℓ‖ * ‖Q‖) * ‖ℓ x‖ := by positivity
        linarith

/-- **Inverses of an operator with constraints.** Under the hypotheses of
`ContinuousLinearMap.exists_rightInverse_prod_of_norm_comp_le`, if `x ↦ (A x, ℓ x)` is injective,
then its bounded right inverse is a two-sided inverse, of norm at most `2 (C + m (1 + L C))`. -/
theorem exists_inverse_prod_of_norm_comp_le [CompleteSpace F] [CompleteSpace G]
    {A : E →L[𝕜] F} {ℓ : E →L[𝕜] G} {Q : F →L[𝕜] E} (hQ : A.comp Q = ContinuousLinearMap.id 𝕜 F)
    {P : G →L[𝕜] E} {C L m δ : ℝ}
    (hQC : ‖Q‖ ≤ C) (hℓ : ‖ℓ‖ ≤ L) (hP : ‖P‖ ≤ m) (hAP : ‖A.comp P‖ ≤ δ)
    (hℓP : ‖ℓ.comp P - ContinuousLinearMap.id 𝕜 G‖ ≤ δ) (hδ : δ * (1 + L * C) ≤ 1 / 2)
    (hinj : Function.Injective (A.prod ℓ)) :
    ∃ S : F × G →L[𝕜] E, (A.prod ℓ).comp S = ContinuousLinearMap.id 𝕜 _ ∧
      S.comp (A.prod ℓ) = ContinuousLinearMap.id 𝕜 _ ∧ ‖S‖ ≤ 2 * (C + m * (1 + L * C)) := by
  obtain ⟨S, hS, hSn⟩ := exists_rightInverse_prod_of_norm_comp_le hQ hQC hℓ hP hAP hℓP hδ
  exact ⟨S, hS, ContinuousLinearMap.ext fun x ↦ hinj (DFunLike.congr_fun hS (A.prod ℓ x)), hSn⟩

/-- **Uniform invertibility of operators bordered by constraints.** Let `D i : E → F` be operators
between Banach spaces with uniformly bounded right inverses, whose kernels have the finite
dimension of `G`, and let `ℓ i : E → G` be uniformly bounded constraints. Suppose that uniformly
bounded `P i : G → E` are asymptotically right inverses of `ℓ i` with values in the kernel of
`D i`: `‖D i ∘ P i‖ → 0` and `‖ℓ i ∘ P i - id‖ → 0`. Then `x ↦ (D i x, ℓ i x)` is eventually
invertible, with uniformly bounded inverses. -/
theorem eventually_exists_inverse_prod_of_tendsto {ι : Type*} {l : Filter ι} [CompleteSpace F]
    [CompleteSpace G] {D : ι → E →L[𝕜] F} {ℓ : ι → E →L[𝕜] G}
    {P : ι → G →L[𝕜] E} {C L m : ℝ}
    (hD : ∀ᶠ i in l, ∃ Q : F →L[𝕜] E, (D i).comp Q = ContinuousLinearMap.id 𝕜 _ ∧ ‖Q‖ ≤ C)
    (hker : ∀ᶠ i in l, FiniteDimensional 𝕜 (D i).ker ∧ finrank 𝕜 (D i).ker = finrank 𝕜 G)
    (hℓ : ∀ᶠ i in l, ‖ℓ i‖ ≤ L) (hP : ∀ᶠ i in l, ‖P i‖ ≤ m)
    (hDP : Tendsto (fun i ↦ ‖(D i).comp (P i)‖) l (𝓝 0))
    (hℓP : Tendsto (fun i ↦ ‖(ℓ i).comp (P i) - ContinuousLinearMap.id 𝕜 G‖) l (𝓝 0)) :
    ∀ᶠ i in l, ∃ S : F × G →L[𝕜] E,
      ((D i).prod (ℓ i)).comp S = ContinuousLinearMap.id 𝕜 _ ∧
        S.comp ((D i).prod (ℓ i)) = ContinuousLinearMap.id 𝕜 _ ∧
        ‖S‖ ≤ 2 * (C + m * (1 + L * C)) := by
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, δ * (1 + L * C) ≤ 1 / 2 := by
    have h : Tendsto (fun δ ↦ δ * (1 + L * C)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const (1 + L * C)).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hδ0⟩ :=
      ((h.eventually_le_const one_half_pos).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ0, hδ⟩
  filter_upwards [hD, hker, hℓ, hP, hDP.eventually_le_const hδ0, hℓP.eventually_le_const hδ0]
    with i ⟨Q, hQ, hQC⟩ ⟨_, hk⟩ hℓi hPi hDPi hℓPi
  obtain ⟨S, hS, hSn⟩ := exists_rightInverse_prod_of_norm_comp_le hQ hQC hℓi hPi hDPi hℓPi hδ
  exact ⟨S, hS, comp_prod_eq_id_of_finrank_ker_eq hk hS, hSn⟩

end Inverse

end ContinuousLinearMap
