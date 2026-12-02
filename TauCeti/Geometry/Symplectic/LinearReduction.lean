/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.Geometry.Symplectic.ExistsCompatible
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Geometry.Symplectic.Invariants

/-!
# Linear symplectic reduction

Let `ω` be a linear symplectic form on a real vector space `V` and `U` a subspace. The restriction
of `ω` to `U` is in general degenerate: its kernel is `U ∩ U^ω`. Dividing it out gives the
**reduced space** `U ⧸ (U ∩ U^ω)` (`TauCeti.SymplecticForm.ReducedSpace ω U`), on which `ω`
descends to a symplectic form (`TauCeti.SymplecticForm.reduction ω U`),
`ω_red([u], [v]) = ω(u, v)`. This is the pointwise linear algebra underlying symplectic reduction:

* for a coisotropic `U` (a regular level of a moment map at a fixed value, say) the reduced space is
  `U ⧸ U^ω`, of dimension `2 dim U - dim V`;
* for an arbitrary `W`, the reduction of `U = W^ω` is the symplectic normal space
  `W^ω ⧸ (W ∩ W^ω)` of the local normal form of Hamiltonian actions, where `W` is the tangent space
  of an orbit; it has dimension `dim V - dim W - dim (W ∩ W^ω)`.

The construction is functorial: a linear symplectomorphism carrying `U` onto `U'` induces a
symplectomorphism of reduced spaces, compatibly with identities and composition
(`TauCeti.SymplecticForm.reducedSpaceCongr`). Hence a group acting by linear symplectomorphisms
preserving `U` acts by symplectomorphisms on the reduced space
(`TauCeti.SymplecticForm.reducedSpaceRepresentation`). Infinitesimally, endomorphisms that are
skew-adjoint for `ω` and preserve `U` descend to skew-adjoint endomorphisms `[u] ↦ [A u]` of the
reduced space (`TauCeti.SymplecticForm.reducedSpaceSkewAdjoint`).

For a semisimple representation preserving `ω` and `U`, the quotient map `U → U_red` has an
equivariant linear right inverse (`TauCeti.SymplecticForm.exists_equivariant_lift_reducedSpace`):
an equivariant projection onto the radical `U ∩ U^ω` splits it off. Even without
semisimplicity, a representation acting on `U_red` by `[u] ↦ [g u]` preserves the reduced form
(`TauCeti.SymplecticForm.isInvariantForm_reduction`). Any lift `s` of the reduced space of `U^ω`
embeds it into `V` beside `U`
(`TauCeti.SymplecticForm.injective_coprod_subtype_comp`), with coisotropic sum
`U + s(U^ω ⧸ (U ∩ U^ω))` (`TauCeti.SymplecticForm.isCoisotropic_sup_range_subtype_comp`).

For subspaces `U' ≤ U` such that the radical `U' ∩ U'^ω` is `ω`-orthogonal to `U`, the map
`[u] ↦ [u]` from the reduced space of `U'` to that of `U`
(`TauCeti.SymplecticForm.reducedSpaceMap`) preserves the reduced forms, hence is injective, and it
is onto when `U ≤ U' + U^ω`. It compares the reduction of a subspace with that of a smaller one
which meets every class modulo the radical.

Reduction also acts on subspaces: the image of `L ∩ U` in the reduced space is isotropic when `L`
is, and for coisotropic `U` it is Lagrangian when `L` is
(`TauCeti.SymplecticForm.IsLagrangian.reduction_map`). This is the linear form of the reduction of
Lagrangian submanifolds by a coisotropic one.

The underlying construction, valid for any alternating real bilinear form `B`, is the symplectic
form on `V ⧸ ker B` (`LinearMap.BilinForm.IsAlt.symplecticFormQuotKer`). A linear equivalence
`e` with `B' (e v) (e w) = B v w` carries `ker B` onto `ker B'`
(`LinearMap.BilinForm.map_ker_eq_ker`) and so induces `V ⧸ ker B ≃ W ⧸ ker B'`
(`LinearMap.BilinForm.quotKerCongr`), a symplectomorphism for alternating forms
(`LinearMap.BilinForm.IsAlt.isSymplectomorphism_quotKerCongr`).

## Main definitions

* `LinearMap.BilinForm.IsAlt.symplecticFormQuotKer`: an alternating form descends to a symplectic
  form on the quotient by its kernel.
* `LinearMap.BilinForm.quotKerCongr`: the equivalence `V ⧸ ker B ≃ W ⧸ ker B'` induced by a
  form-preserving linear equivalence.
* `TauCeti.SymplecticForm.ReducedSpace ω U`: the reduced space `U ⧸ (U ∩ U^ω)`.
* `TauCeti.SymplecticForm.reduction ω U`: its symplectic form `[u], [v] ↦ ω(u, v)`.
* `TauCeti.SymplecticForm.reducedSpaceTopEquiv ω`: the identification of `V` with the reduced
  space of `⊤`, a symplectomorphism.
* `TauCeti.SymplecticForm.reducedQuadraticForm ω U Q hQ`: the quadratic form `[u] ↦ Q u` on the
  reduced space, for a quadratic form `Q` whose polar form vanishes on `(U ∩ U^ω) × U`.
* `TauCeti.SymplecticForm.reducedSpaceEquivOfSlice`: the identification `a ↦ [j a]` of a
  symplectic slice `j : V₀ → U` with the reduced space, a symplectomorphism
  (`TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceEquivOfSlice`).
* `TauCeti.SymplecticForm.reducedSpaceCongr`: the symplectomorphism of reduced spaces induced by a
  linear symplectomorphism.
* `TauCeti.SymplecticForm.reducedSpaceRepresentation`: the induced symplectic representation of a
  group on a reduced space.
* `TauCeti.SymplecticForm.reducedSpaceMap`: the map `[u] ↦ [u]` from the reduced space of `U'` to
  that of `U ≥ U'`, when the radical of `U'` is `ω`-orthogonal to `U`.
* `TauCeti.SymplecticForm.reducedSpaceSkewAdjoint`: the induced linear map into the skew-adjoint
  endomorphisms of a reduced space, from a linear family of skew-adjoint endomorphisms preserving
  `U`.

## Main results

* `TauCeti.SymplecticForm.map_subtype_ker_restrict`: the kernel of the restriction of `ω` to `U`
  is `U ∩ U^ω`.
* `TauCeti.SymplecticForm.finrank_reducedSpace_add_finrank_inf`: `dim U_red + dim (U ∩ U^ω) =
  dim U`, and `TauCeti.SymplecticForm.even_finrank_add_finrank_inf`: `dim U + dim (U ∩ U^ω)` is
  even.
* `TauCeti.SymplecticForm.IsCoisotropic.finrank_reducedSpace_add_finrank`: for coisotropic `U`,
  `dim U_red + dim V = 2 dim U`.
* `TauCeti.SymplecticForm.finrank_reducedSpace_orthogonal_add`: `dim (W^ω)_red + dim W +
  dim (W ∩ W^ω) = dim V`.
* `TauCeti.SymplecticForm.subsingleton_reducedSpace_iff`,
  `TauCeti.SymplecticForm.isSymplectomorphism_quotEquivOfEqBot`: the reduced space is trivial
  exactly for isotropic `U`, and is `U` itself with the restricted form for symplectic `U`.
* `TauCeti.SymplecticForm.forall_polar_comp_eq_zero_iff`,
  `TauCeti.SymplecticForm.reducedQuadraticForm_comp_reducedSpaceCongr`: a quadratic form `Q`
  descends to a reduced space exactly when its pullback `Q ∘ e` does, and the induced map of
  reduced spaces intertwines the two induced quadratic forms.
* `TauCeti.SymplecticForm.exists_equivariant_lift_reducedSpace`: an equivariant lift of the
  reduced space for a semisimple representation.
* `TauCeti.SymplecticForm.isInvariantForm_reduction`: an action induced on the reduced space
  preserves the reduced form.
* `TauCeti.SymplecticForm.injective_coprod_subtype_comp`,
  `TauCeti.SymplecticForm.isCoisotropic_sup_range_subtype_comp`: for a lift `s` of the reduced
  space of `U^ω`, `(w, v) ↦ ι w + s v` is injective for injective `ι` with image in `U`, and
  `U + s(U^ω ⧸ (U ∩ U^ω))` is coisotropic.
* `TauCeti.SymplecticForm.IsIsotropic.reduction_map`,
  `TauCeti.SymplecticForm.IsLagrangian.reduction_map`: reduction of isotropic and Lagrangian
  subspaces.

## References

* Alan Weinstein, *Lectures on Symplectic Manifolds*, CBMS Regional Conference Series in
  Mathematics 29, American Mathematical Society, 1977 (linear symplectic reduction and the
  reduction of Lagrangian subspaces by a coisotropic subspace).
* Victor Guillemin and Shlomo Sternberg, *Symplectic Techniques in Physics*, Cambridge University
  Press, 1984 (linear reduction; the symplectic normal space in the local normal form of
  Hamiltonian actions).
-/

public section

open Module

namespace LinearMap.BilinForm.IsAlt

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- An alternating real bilinear form `B` descends to a symplectic form `[v], [w] ↦ B v w` on the
quotient of `V` by the kernel of `B`. -/
noncomputable def symplecticFormQuotKer (hB : B.IsAlt) :
    TauCeti.SymplecticForm (V ⧸ LinearMap.ker B) :=
  have hAlt : (hB.isRefl.liftQ₂ B (LinearMap.ker B) le_rfl).IsAlt := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H v => exact hB.self_eq_zero v
  { toBilinForm := hB.isRefl.liftQ₂ B (LinearMap.ker B) le_rfl
    isAlt := hAlt
    nondegenerate := by
      refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hAlt.isRefl).mpr fun x hx => ?_
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
        ext w
        exact hx (Submodule.Quotient.mk w) }

/-- The defining formula `[v], [w] ↦ B v w` of the symplectic form on `V ⧸ ker B`. -/
@[simp]
theorem symplecticFormQuotKer_mk (hB : B.IsAlt) (v w : V) :
    hB.symplecticFormQuotKer (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = B v w :=
  (rfl)

end LinearMap.BilinForm.IsAlt

namespace LinearMap.BilinForm

section QuotKerEquiv

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {B : LinearMap.BilinForm R V} {B' : LinearMap.BilinForm R W}

/-- A linear equivalence `e` with `B' (e v) (e w) = B v w` maps a vector into the kernel of `B'`
exactly when the vector lies in the kernel of `B`. -/
theorem apply_mem_ker_iff (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) {v : V} :
    e v ∈ LinearMap.ker B' ↔ v ∈ LinearMap.ker B := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  refine ⟨fun h w ↦ he v w ▸ h (e w), fun h u ↦ ?_⟩
  rw [← e.apply_symm_apply u, he, h]

/-- A linear equivalence `e` with `B' (e v) (e w) = B v w` carries the kernel of `B` onto the
kernel of `B'`. -/
theorem map_ker_eq_ker (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) :
    (LinearMap.ker B).map (e : V →ₗ[R] W) = LinearMap.ker B' := by
  ext u
  rw [Submodule.mem_map_equiv, ← apply_mem_ker_iff e he, e.apply_symm_apply]

variable (B B') in
/-- A linear equivalence `e` with `B' (e v) (e w) = B v w` descends to the linear equivalence
`V ⧸ ker B ≃ W ⧸ ker B'`, `[v] ↦ [e v]`. -/
noncomputable def quotKerCongr (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) :
    (V ⧸ LinearMap.ker B) ≃ₗ[R] W ⧸ LinearMap.ker B' :=
  Submodule.Quotient.equiv _ _ e (map_ker_eq_ker e he)

/-- `quotKerCongr` sends the class of `v` to the class of `e v`. -/
@[simp]
theorem quotKerCongr_mk (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) (v : V) :
    quotKerCongr B B' e he (Submodule.Quotient.mk v) = Submodule.Quotient.mk (e v) :=
  (rfl)

/-- The inverse of `quotKerCongr` sends the class of `u` to the class of `e⁻¹ u`. -/
@[simp]
theorem quotKerCongr_symm_mk (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) (u : W) :
    (quotKerCongr B B' e he).symm (Submodule.Quotient.mk u) = Submodule.Quotient.mk (e.symm u) :=
  (rfl)

end QuotKerEquiv

/-- **Form-preserving maps are symplectic on the quotients by the kernels.** For alternating real
forms `B`, `B'` and a linear equivalence `e` with `B' (e v) (e w) = B v w`, the induced
`V ⧸ ker B ≃ W ⧸ ker B'` is a linear symplectomorphism for the symplectic forms that `B` and `B'`
induce on these quotients. -/
theorem IsAlt.isSymplectomorphism_quotKerCongr {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {B : LinearMap.BilinForm ℝ V} {B' : LinearMap.BilinForm ℝ W}
    (hB : B.IsAlt) (hB' : B'.IsAlt) (e : V ≃ₗ[ℝ] W) (he : ∀ v w, B' (e v) (e w) = B v w) :
    TauCeti.SymplecticForm.IsSymplectomorphism hB.symplecticFormQuotKer hB'.symplecticFormQuotKer
      (quotKerCongr B B' e he) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro v w
  induction v using Submodule.Quotient.induction_on with | H v =>
  induction w using Submodule.Quotient.induction_on with | H w =>
  rw [quotKerCongr_mk, quotKerCongr_mk, IsAlt.symplecticFormQuotKer_mk,
    IsAlt.symplecticFormQuotKer_mk, he]

end LinearMap.BilinForm

namespace TauCeti.SymplecticForm

variable {V V' V'' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup V''] [Module ℝ V'']

section Basic

variable (ω : SymplecticForm V) (U : Submodule ℝ V)

/-- A vector of `U` lies in the kernel of the restriction of `ω` to `U` exactly when it lies in
the symplectic complement `U^ω`. -/
theorem mem_ker_restrict_iff {u : U} :
    u ∈ LinearMap.ker (ω.toBilinForm.restrict U) ↔ (u : V) ∈ ω.orthogonal U := by
  rw [LinearMap.mem_ker, mem_orthogonal_iff']
  refine ⟨fun h y hy => ?_, fun h => LinearMap.ext fun y => h y y.property⟩
  simpa using LinearMap.congr_fun h ⟨y, hy⟩

/-- The kernel of the restriction of `ω` to `U`, viewed in `V`, is `U ∩ U^ω`. -/
theorem map_subtype_ker_restrict :
    (LinearMap.ker (ω.toBilinForm.restrict U)).map U.subtype = U ⊓ ω.orthogonal U := by
  ext v
  rw [LinearMap.BilinForm.mem_map_subtype_ker_restrict_iff, Submodule.mem_inf, mem_orthogonal_iff']

/-- The **reduced space** `U ⧸ (U ∩ U^ω)` of a subspace `U` of a symplectic vector space: the
quotient of `U` by the kernel of the restriction of `ω`. -/
abbrev ReducedSpace : Type _ :=
  U ⧸ LinearMap.ker (ω.toBilinForm.restrict U)

/-- The **linear symplectic reduction** of `ω` along `U`: the symplectic form
`[u], [v] ↦ ω(u, v)` on the reduced space `U ⧸ (U ∩ U^ω)`. -/
noncomputable def reduction : SymplecticForm (ω.ReducedSpace U) :=
  LinearMap.BilinForm.IsAlt.symplecticFormQuotKer (B := ω.toBilinForm.restrict U) <| by
    intro u
    exact ω.self_eq_zero u

/-- The reduction of `ω` along `U` is the symplectic form induced on the quotient by the kernel
by the (alternating) restriction of `ω` to `U`. -/
theorem reduction_eq_symplecticFormQuotKer (hB : (ω.toBilinForm.restrict U).IsAlt) :
    ω.reduction U = hB.symplecticFormQuotKer :=
  (rfl)

/-- The defining formula `ω_red([u], [v]) = ω(u, v)` of the reduced symplectic form. -/
@[simp]
theorem reduction_mk (u v : U) :
    ω.reduction U (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = ω u v :=
  (rfl)

variable {ω U} in
/-- Two vectors of `U` have the same class in the reduced space exactly when they differ by an
element of `U^ω`. -/
theorem ReducedSpace.mk_eq_mk_iff {u v : U} :
    (Submodule.Quotient.mk u : ω.ReducedSpace U) = Submodule.Quotient.mk v ↔
      (u : V) - v ∈ ω.orthogonal U := by
  rw [Submodule.Quotient.eq, mem_ker_restrict_iff, Submodule.coe_sub]

variable {ω U} in
/-- A vector of `U` has zero class in the reduced space exactly when it lies in `U^ω`. -/
theorem ReducedSpace.mk_eq_zero_iff {u : U} :
    (Submodule.Quotient.mk u : ω.ReducedSpace U) = 0 ↔ (u : V) ∈ ω.orthogonal U := by
  rw [Submodule.Quotient.mk_eq_zero, mem_ker_restrict_iff]

/-- The reduced space is trivial exactly when `U` is isotropic. -/
theorem subsingleton_reducedSpace_iff :
    Subsingleton (ω.ReducedSpace U) ↔ ω.IsIsotropic U := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff', isIsotropic_iff_le]
  exact ⟨fun h u hu => (mem_ker_restrict_iff ω U).1 (h ⟨u, hu⟩),
    fun h u => (mem_ker_restrict_iff ω U).2 (h u.property)⟩

/-- The kernel of the restriction of `ω` to `U` is trivial exactly when `U` is a symplectic
subspace. -/
theorem ker_restrict_eq_bot_iff :
    LinearMap.ker (ω.toBilinForm.restrict U) = ⊥ ↔ ω.IsSymplectic U := by
  rw [isSymplectic_iff_disjoint, Submodule.disjoint_def, Submodule.eq_bot_iff]
  refine ⟨fun h v hv hv' => ?_,
    fun h u hu => Subtype.ext <| h u u.property ((mem_ker_restrict_iff ω U).1 hu)⟩
  simpa using h ⟨v, hv⟩ ((mem_ker_restrict_iff ω U).2 hv')

/-- For a symplectic subspace `U`, there is nothing to divide out: the identification of the
reduced space with `U` is a symplectomorphism onto the restriction of `ω` to `U`. -/
theorem isSymplectomorphism_quotEquivOfEqBot (h : ω.IsSymplectic U) :
    IsSymplectomorphism (ω.reduction U) (ω.restrict U h.nondegenerate_restrict)
      (Submodule.quotEquivOfEqBot _ ((ker_restrict_eq_bot_iff ω U).2 h)) := by
  rw [isSymplectomorphism_iff]
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | H u =>
  induction y using Submodule.Quotient.induction_on with
  | H v => simp

/-- The reduced space of the whole space is `V` itself: the linear equivalence `v ↦ [v]`, a
symplectomorphism by `TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceTopEquiv`. -/
noncomputable def reducedSpaceTopEquiv : V ≃ₗ[ℝ] ω.ReducedSpace (⊤ : Submodule ℝ V) :=
  Submodule.topEquiv.symm.trans
    (Submodule.quotEquivOfEqBot _ ((ker_restrict_eq_bot_iff ω ⊤).2 isSymplectic_top)).symm

/-- The defining formula `v ↦ [v]` of the identification of `V` with the reduced space of `⊤`. -/
@[simp]
theorem reducedSpaceTopEquiv_apply (v : V) :
    ω.reducedSpaceTopEquiv v = Submodule.Quotient.mk ⟨v, Submodule.mem_top⟩ :=
  (rfl)

/-- The identification of `V` with the reduced space of `⊤` is a symplectomorphism. -/
theorem isSymplectomorphism_reducedSpaceTopEquiv :
    IsSymplectomorphism ω (ω.reduction ⊤) ω.reducedSpaceTopEquiv := by
  rw [isSymplectomorphism_iff]
  intro v w
  rw [reducedSpaceTopEquiv_apply, reducedSpaceTopEquiv_apply, reduction_mk]

end Basic

section QuadraticForm

variable (ω : SymplecticForm V) (U : Submodule ℝ V)

/-- The polar form of `Q` restricted to `U`, as a bilinear form on `U`, kills the kernel of the
restriction of `ω` to `U` on either side when the polar form of `Q` vanishes on
`(U ∩ U^ω) × U`. -/
private theorem polar_comp_subtype_eq_zero {Q : QuadraticForm ℝ V}
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0) {w : U}
    (hw : w ∈ LinearMap.ker (ω.toBilinForm.restrict U)) (u : U) :
    QuadraticMap.polar (Q.comp U.subtype) w u = 0 := by
  rw [mem_ker_restrict_iff] at hw
  simpa [QuadraticMap.polar] using hQ w ⟨w.property, hw⟩ u u.property

/-- The **quadratic form induced on the reduced space** `U ⧸ (U ∩ U^ω)` by a quadratic form `Q` on
`V` whose polar form vanishes on `(U ∩ U^ω) × U`: the form `[u] ↦ Q u`. -/
noncomputable def reducedQuadraticForm (Q : QuadraticForm ℝ V)
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0) :
    QuadraticForm ℝ (ω.ReducedSpace U) :=
  (Q.comp U.subtype).lift _ fun _ hw ↦ by
    rw [QuadraticMap.radical_eq_ker_polarBilin]
    exact LinearMap.ext fun u ↦ polar_comp_subtype_eq_zero ω U hQ hw u

/-- The defining formula `Q_red [u] = Q u` of the induced quadratic form on the reduced space. -/
@[simp]
theorem reducedQuadraticForm_mk (Q : QuadraticForm ℝ V)
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0) (u : U) :
    ω.reducedQuadraticForm U Q hQ (Submodule.Quotient.mk u) = Q u :=
  QuadraticMap.lift_mk _ u

/-- The induced quadratic form on the reduced space only depends on the values of `Q` on `U`. -/
theorem reducedQuadraticForm_congr {Q Q' : QuadraticForm ℝ V}
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0)
    (hQ' : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q' w u = 0)
    (h : ∀ u ∈ U, Q u = Q' u) :
    ω.reducedQuadraticForm U Q hQ = ω.reducedQuadraticForm U Q' hQ' := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H u => simpa using h u u.property

end QuadraticForm

section Finrank

variable (ω : SymplecticForm V) (U : Submodule ℝ V)

/-- The dimension count of linear reduction: `dim (U ⧸ (U ∩ U^ω)) + dim (U ∩ U^ω) = dim U`. -/
theorem finrank_reducedSpace_add_finrank_inf [FiniteDimensional ℝ U] :
    finrank ℝ (ω.ReducedSpace U) + finrank ℝ ↥(U ⊓ ω.orthogonal U) = finrank ℝ U := by
  rw [← map_subtype_ker_restrict, Submodule.finrank_map_subtype_eq,
    Submodule.finrank_quotient_add_finrank]

/-- The restriction of a symplectic form to a subspace `U` has even rank: `dim U + dim (U ∩ U^ω)`
is even. -/
theorem even_finrank_add_finrank_inf [FiniteDimensional ℝ U] :
    Even (finrank ℝ U + finrank ℝ ↥(U ⊓ ω.orthogonal U)) := by
  obtain ⟨k, hk⟩ := (ω.reduction U).even_finrank
  refine ⟨k + finrank ℝ ↥(U ⊓ ω.orthogonal U), ?_⟩
  have := finrank_reducedSpace_add_finrank_inf ω U
  omega

/-- The reduced space of a coisotropic subspace `U` is `U ⧸ U^ω`, of dimension
`2 dim U - dim V`. -/
theorem IsCoisotropic.finrank_reducedSpace_add_finrank [FiniteDimensional ℝ V]
    {ω : SymplecticForm V} {U : Submodule ℝ V} (h : ω.IsCoisotropic U) :
    finrank ℝ (ω.ReducedSpace U) + finrank ℝ V = 2 * finrank ℝ U := by
  have h₁ := finrank_reducedSpace_add_finrank_inf ω U
  rw [inf_eq_right.2 (isCoisotropic_iff_le.1 h)] at h₁
  have h₂ := ω.finrank_add_finrank_orthogonal U
  omega

/-- The symplectic normal space `W^ω ⧸ (W ∩ W^ω)` of a subspace `W` has dimension
`dim V - dim W - dim (W ∩ W^ω)`: the radical of `ω` on `W^ω` is again `W ∩ W^ω`. -/
theorem finrank_reducedSpace_orthogonal_add [FiniteDimensional ℝ V] (W : Submodule ℝ V) :
    finrank ℝ (ω.ReducedSpace (ω.orthogonal W)) + finrank ℝ W +
      finrank ℝ ↥(W ⊓ ω.orthogonal W) = finrank ℝ V := by
  have h₁ := finrank_reducedSpace_add_finrank_inf ω (ω.orthogonal W)
  rw [orthogonal_orthogonal, inf_comm] at h₁
  have h₂ := ω.finrank_add_finrank_orthogonal W
  omega

end Finrank

section Slice

variable {V₀ : Type*} [AddCommGroup V₀] [Module ℝ V₀]
  {ω : SymplecticForm V} {U : Submodule ℝ V} {ω₀ : SymplecticForm V₀} {j : V₀ →ₗ[ℝ] V}

/-- A linear map `j : V₀ → V` with image in `U` pulling `ω` back to a symplectic form `ω₀` is
injective modulo `U ∩ U^ω`: the map `a ↦ [j a]` into the reduced space has trivial kernel. -/
private theorem injective_mkQ_comp_codRestrict (hjU : ∀ a, j a ∈ U)
    (hjω : ∀ a b, ω (j a) (j b) = ω₀ a b) :
    Function.Injective ((LinearMap.ker (ω.toBilinForm.restrict U)).mkQ ∘ₗ j.codRestrict U hjU) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, ReducedSpace.mk_eq_zero_iff,
    LinearMap.codRestrict_apply] at ha
  exact ω₀.nondegenerate.1 a fun b ↦ (hjω a b).symm.trans (mem_orthogonal_iff'.1 ha _ (hjU b))

variable (ω U ω₀ j) in
/-- A **symplectic slice** of the reduced space of `U`: a linear map `j : V₀ → V` with image in
`U` that pulls `ω` back to a symplectic form `ω₀`, from a space of the dimension of the reduced
space `U ⧸ (U ∩ U^ω)`, induces the linear equivalence `a ↦ [j a]` onto it. It is a
symplectomorphism (`TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceEquivOfSlice`), so the
reduced space may be computed in the coordinates of `V₀`. -/
noncomputable def reducedSpaceEquivOfSlice [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ U]
    (hjU : ∀ a, j a ∈ U) (hjω : ∀ a b, ω (j a) (j b) = ω₀ a b)
    (hd : finrank ℝ V₀ = finrank ℝ (ω.ReducedSpace U)) : V₀ ≃ₗ[ℝ] ω.ReducedSpace U :=
  LinearEquiv.ofBijective ((LinearMap.ker (ω.toBilinForm.restrict U)).mkQ ∘ₗ j.codRestrict U hjU)
    ⟨injective_mkQ_comp_codRestrict hjU hjω,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1
        (injective_mkQ_comp_codRestrict hjU hjω)⟩

/-- The symplectic slice sends `a` to the class of `j a` in the reduced space. -/
@[simp]
theorem reducedSpaceEquivOfSlice_apply [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ U]
    (hjU : ∀ a, j a ∈ U) (hjω : ∀ a b, ω (j a) (j b) = ω₀ a b)
    (hd : finrank ℝ V₀ = finrank ℝ (ω.ReducedSpace U)) (a : V₀) :
    reducedSpaceEquivOfSlice ω U ω₀ j hjU hjω hd a = Submodule.Quotient.mk ⟨j a, hjU a⟩ :=
  (rfl)

/-- The identification of a symplectic slice with the reduced space is a symplectomorphism from
`ω₀` to the reduced form. -/
theorem isSymplectomorphism_reducedSpaceEquivOfSlice [FiniteDimensional ℝ V₀]
    [FiniteDimensional ℝ U] (hjU : ∀ a, j a ∈ U) (hjω : ∀ a b, ω (j a) (j b) = ω₀ a b)
    (hd : finrank ℝ V₀ = finrank ℝ (ω.ReducedSpace U)) :
    IsSymplectomorphism ω₀ (ω.reduction U) (reducedSpaceEquivOfSlice ω U ω₀ j hjU hjω hd) := by
  rw [isSymplectomorphism_iff]
  intro a b
  rw [reducedSpaceEquivOfSlice_apply, reducedSpaceEquivOfSlice_apply, reduction_mk]
  exact hjω a b

end Slice

section Functoriality

variable {ω : SymplecticForm V} {ω' : SymplecticForm V'} {ω'' : SymplecticForm V''}

/-- A linear symplectomorphism `e` carrying `U` onto `U'` intertwines the restrictions of `ω` and
`ω'` along the induced equivalence `U ≃ U'`. -/
private theorem restrict_apply_submoduleMap_trans_ofEq (e : V ≃ₗ[ℝ] V')
    (he : IsSymplectomorphism ω ω' e) {U : Submodule ℝ V} {U' : Submodule ℝ V'}
    (hU : U.map (e : V →ₗ[ℝ] V') = U') (u v : U) :
    ω'.toBilinForm.restrict U' ((e.submoduleMap U).trans (LinearEquiv.ofEq _ _ hU) u)
        ((e.submoduleMap U).trans (LinearEquiv.ofEq _ _ hU) v) =
      ω.toBilinForm.restrict U u v := by
  simpa using he.apply u v

variable (ω ω') in
/-- A linear symplectomorphism `e : V ≃ V'` carrying `U` onto `U'` induces the linear equivalence
`[u] ↦ [e u]` of reduced spaces; it is a symplectomorphism
(`TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceCongr`). -/
noncomputable def reducedSpaceCongr (e : V ≃ₗ[ℝ] V') (he : IsSymplectomorphism ω ω' e)
    {U : Submodule ℝ V} {U' : Submodule ℝ V'} (hU : U.map (e : V →ₗ[ℝ] V') = U') :
    ω.ReducedSpace U ≃ₗ[ℝ] ω'.ReducedSpace U' :=
  LinearMap.BilinForm.quotKerCongr _ _ ((e.submoduleMap U).trans (LinearEquiv.ofEq _ _ hU))
    (restrict_apply_submoduleMap_trans_ofEq e he hU)

/-- The induced map of reduced spaces is `[u] ↦ [e u]`. -/
@[simp]
theorem reducedSpaceCongr_mk (e : V ≃ₗ[ℝ] V') (he : IsSymplectomorphism ω ω' e)
    {U : Submodule ℝ V} {U' : Submodule ℝ V'} (hU : U.map (e : V →ₗ[ℝ] V') = U') (u : U) :
    reducedSpaceCongr ω ω' e he hU (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨e u, hU ▸ Submodule.mem_map_of_mem u.property⟩ :=
  (rfl)

/-- The map of reduced spaces induced by a linear symplectomorphism is a symplectomorphism. -/
theorem isSymplectomorphism_reducedSpaceCongr (e : V ≃ₗ[ℝ] V')
    (he : IsSymplectomorphism ω ω' e) {U : Submodule ℝ V} {U' : Submodule ℝ V'}
    (hU : U.map (e : V →ₗ[ℝ] V') = U') :
    IsSymplectomorphism (ω.reduction U) (ω'.reduction U') (reducedSpaceCongr ω ω' e he hU) := by
  have hB : (ω.toBilinForm.restrict U).IsAlt := fun u ↦ by simp
  have hB' : (ω'.toBilinForm.restrict U').IsAlt := fun u ↦ by simp
  rw [reducedSpaceCongr, reduction_eq_symplecticFormQuotKer ω U hB,
    reduction_eq_symplecticFormQuotKer ω' U' hB']
  exact hB.isSymplectomorphism_quotKerCongr hB' _ (restrict_apply_submoduleMap_trans_ofEq e he hU)

/-- The descent condition of `TauCeti.SymplecticForm.reducedQuadraticForm` transfers along a linear
symplectomorphism `e` carrying `U` onto `U'`: the pullback `Q ∘ e` vanishes on `(U ∩ U^ω) × U`
exactly when `Q` vanishes on `(U' ∩ U'^ω') × U'`, since `e` carries `U ∩ U^ω` onto `U' ∩ U'^ω'`. -/
theorem forall_polar_comp_eq_zero_iff (e : V ≃ₗ[ℝ] V') (he : IsSymplectomorphism ω ω' e)
    {U : Submodule ℝ V} {U' : Submodule ℝ V'} (hU : U.map (e : V →ₗ[ℝ] V') = U')
    (Q : QuadraticForm ℝ V') :
    (∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar (Q.comp (e : V →ₗ[ℝ] V')) w u = 0) ↔
      ∀ w ∈ U' ⊓ ω'.orthogonal U', ∀ u ∈ U', QuadraticMap.polar Q w u = 0 := by
  subst hU
  have hmem (v : V) : e v ∈ U.map (e : V →ₗ[ℝ] V') ↔ v ∈ U := by simp
  have horth (v : V) : e v ∈ ω'.orthogonal (U.map (e : V →ₗ[ℝ] V')) ↔ v ∈ ω.orthogonal U := by
    rw [← he.map_orthogonal, Submodule.mem_map_equiv]
    simp
  constructor
  · intro h w' hw' u' hu'
    obtain ⟨w, rfl⟩ := e.surjective w'
    obtain ⟨u, rfl⟩ := e.surjective u'
    rw [Submodule.mem_inf, hmem, horth] at hw'
    simpa [QuadraticMap.polar, map_add] using h w hw' u ((hmem u).1 hu')
  · intro h w hw u hu
    simpa [QuadraticMap.polar, map_add] using
      h _ (Submodule.mem_inf.2 ⟨(hmem w).2 hw.1, (horth w).2 hw.2⟩) _ ((hmem u).2 hu)

/-- The map of reduced spaces induced by a linear symplectomorphism `e` carries the quadratic form
induced by `Q` back to the quadratic form induced by its pullback `Q ∘ e`. -/
theorem reducedQuadraticForm_comp_reducedSpaceCongr (e : V ≃ₗ[ℝ] V')
    (he : IsSymplectomorphism ω ω' e) {U : Submodule ℝ V} {U' : Submodule ℝ V'}
    (hU : U.map (e : V →ₗ[ℝ] V') = U') (Q : QuadraticForm ℝ V')
    (hQ : ∀ w ∈ U' ⊓ ω'.orthogonal U', ∀ u ∈ U', QuadraticMap.polar Q w u = 0)
    (hQe : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U,
      QuadraticMap.polar (Q.comp (e : V →ₗ[ℝ] V')) w u = 0) :
    (ω'.reducedQuadraticForm U' Q hQ).comp
        (reducedSpaceCongr ω ω' e he hU : ω.ReducedSpace U →ₗ[ℝ] ω'.ReducedSpace U') =
      ω.reducedQuadraticForm U (Q.comp (e : V →ₗ[ℝ] V')) hQe := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H u => simp

/-- The identity induces the identity of reduced spaces. -/
@[simp]
theorem reducedSpaceCongr_refl {U : Submodule ℝ V}
    (hU : U.map (LinearEquiv.refl ℝ V : V →ₗ[ℝ] V) = U) :
    reducedSpaceCongr ω ω (LinearEquiv.refl ℝ V) (IsSymplectomorphism.refl ω) hU =
      LinearEquiv.refl ℝ _ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H u => simp

/-- The map of reduced spaces induced by a composite is the composite of the induced maps. -/
theorem reducedSpaceCongr_trans {e : V ≃ₗ[ℝ] V'} {f : V' ≃ₗ[ℝ] V''}
    (he : IsSymplectomorphism ω ω' e) (hf : IsSymplectomorphism ω' ω'' f) {U : Submodule ℝ V}
    {U' : Submodule ℝ V'} {U'' : Submodule ℝ V''} (hU : U.map (e : V →ₗ[ℝ] V') = U')
    (hU' : U'.map (f : V' →ₗ[ℝ] V'') = U'')
    (hU'' : U.map ((e.trans f : V ≃ₗ[ℝ] V'') : V →ₗ[ℝ] V'') = U'') :
    reducedSpaceCongr ω ω'' (e.trans f) (he.trans hf) hU'' =
      (reducedSpaceCongr ω ω' e he hU).trans (reducedSpaceCongr ω' ω'' f hf hU') := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H u => simp

/-- The map of reduced spaces induced by an inverse is the inverse of the induced map. -/
theorem reducedSpaceCongr_symm {e : V ≃ₗ[ℝ] V'} (he : IsSymplectomorphism ω ω' e)
    {U : Submodule ℝ V} {U' : Submodule ℝ V'} (hU : U.map (e : V →ₗ[ℝ] V') = U')
    (hU' : U'.map (e.symm : V' →ₗ[ℝ] V) = U) :
    reducedSpaceCongr ω' ω e.symm he.symm hU' = (reducedSpaceCongr ω ω' e he hU).symm := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [LinearEquiv.eq_symm_apply, reducedSpaceCongr_mk, reducedSpaceCongr_mk]
    congr 1
    ext
    simp

variable (ω) in
/-- A group acting on `V` by linear symplectomorphisms that preserve `U` acts by
symplectomorphisms on the reduced space `U ⧸ (U ∩ U^ω)`
(`TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceRepresentation`), by `[u] ↦ [g u]`. -/
noncomputable def reducedSpaceRepresentation {G : Type*} [Group G] (ρ : G →* V ≃ₗ[ℝ] V)
    (hρ : ∀ g, IsSymplectomorphism ω ω (ρ g)) (U : Submodule ℝ V) (hU : ∀ g, ∀ u ∈ U, ρ g u ∈ U) :
    G →* ω.ReducedSpace U ≃ₗ[ℝ] ω.ReducedSpace U :=
  have hmap (g : G) : U.map (ρ g : V →ₗ[ℝ] V) = U := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun u hu => hU g u hu) fun u hu => ?_
    refine ⟨ρ g⁻¹ u, hU g⁻¹ u hu, ?_⟩
    simp
  { toFun g := reducedSpaceCongr ω ω (ρ g) (hρ g) (hmap g)
    map_one' := by
      ext x
      induction x using Submodule.Quotient.induction_on with
      | H u => simp
    map_mul' g h := by
      ext x
      induction x using Submodule.Quotient.induction_on with
      | H u => simp }

/-- The induced action on the reduced space is `[u] ↦ [g u]`. -/
@[simp]
theorem reducedSpaceRepresentation_apply_mk {G : Type*} [Group G] (ρ : G →* V ≃ₗ[ℝ] V)
    (hρ : ∀ g, IsSymplectomorphism ω ω (ρ g)) (U : Submodule ℝ V) (hU : ∀ g, ∀ u ∈ U, ρ g u ∈ U)
    (g : G) (u : U) :
    ω.reducedSpaceRepresentation ρ hρ U hU g (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨ρ g u, hU g u u.property⟩ :=
  (rfl)

/-- A group acting by linear symplectomorphisms preserving `U` acts by symplectomorphisms of the
reduced space. -/
theorem isSymplectomorphism_reducedSpaceRepresentation {G : Type*} [Group G]
    (ρ : G →* V ≃ₗ[ℝ] V) (hρ : ∀ g, IsSymplectomorphism ω ω (ρ g)) (U : Submodule ℝ V)
    (hU : ∀ g, ∀ u ∈ U, ρ g u ∈ U) (g : G) :
    IsSymplectomorphism (ω.reduction U) (ω.reduction U)
      (ω.reducedSpaceRepresentation ρ hρ U hU g) :=
  isSymplectomorphism_reducedSpaceCongr _ (hρ g) _

/-- **An equivariant lift of the reduced space.** For a semisimple representation `πT` preserving
`ω` and a subspace `U` it preserves, the reduced space `U ⧸ (U ∩ U^ω)` has a linear lift to `U`
intertwining a representation `πV` induced on the reduced space with the action on `U`. It is
`u ↦ u - P u` for an equivariant projection `P` onto the radical `U ∩ U^ω`. -/
theorem exists_equivariant_lift_reducedSpace {K : Type*} [Group K] {πT : Representation ℝ K V}
    [πT.IsSemisimpleRepresentation] (hπT : ∀ k u v, ω (πT k u) (πT k v) = ω u v)
    {U : Submodule ℝ V} (hU : ∀ k, ∀ u ∈ U, πT k u ∈ U)
    {πV : Representation ℝ K (ω.ReducedSpace U)}
    (hπV : ∀ k (u u' : U), (u' : V) = πT k u →
      πV k (Submodule.Quotient.mk u) = Submodule.Quotient.mk u') :
    ∃ s : ω.ReducedSpace U →ₗ[ℝ] U, (∀ v, Submodule.Quotient.mk (s v) = v) ∧
      ∀ k v, (s (πV k v) : V) = πT k (s v) := by
  let SU : Subrepresentation πT := ⟨U, fun k _ hu ↦ hU k _ hu⟩
  have : SU.toRepresentation.IsSemisimpleRepresentation :=
    SU.subtype.isSemisimpleRepresentation_of_injective SU.subtype_injective
  -- The radical `U ∩ U^ω` is a subrepresentation, with an equivariant projection `P`.
  let N : Subrepresentation SU.toRepresentation :=
    ⟨LinearMap.ker (ω.toBilinForm.restrict U), fun k u hu ↦ by
      rw [mem_ker_restrict_iff] at hu ⊢
      exact apply_mem_orthogonal hπT hU k hu⟩
  obtain ⟨P, hP, hPπ⟩ := Subrepresentation.exists_equivariant_projection N
  refine ⟨N.toSubmodule.liftQ (LinearMap.id - N.toSubmodule.subtype ∘ₗ P) fun u hu ↦ ?_,
    fun v ↦ ?_, fun k v ↦ ?_⟩
  · simp [hP ⟨u, hu⟩]
  · induction v using Submodule.Quotient.induction_on with
    | H u =>
      rw [Submodule.liftQ_apply, Submodule.Quotient.eq]
      simp
  · induction v using Submodule.Quotient.induction_on with
    | H u =>
      rw [hπV k u ⟨πT k u, hU k u u.property⟩ rfl, Submodule.liftQ_apply, Submodule.liftQ_apply]
      have h := congrArg Subtype.val (hPπ k u)
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.coe_sub, map_sub] at h ⊢
      exact congrArg (fun t ↦ πT k u - t) h

/-- **An induced action preserves the reduced form.** If `πT` preserves `ω` and `U`, a
representation `πV` on the reduced space `U ⧸ (U ∩ U^ω)` acting by `[u] ↦ [πT k u]` preserves the
reduced form. -/
theorem isInvariantForm_reduction {K : Type*} [Group K] {πT : Representation ℝ K V}
    (hπT : ∀ k u v, ω (πT k u) (πT k v) = ω u v) {U : Submodule ℝ V}
    (hU : ∀ k, ∀ u ∈ U, πT k u ∈ U) {πV : Representation ℝ K (ω.ReducedSpace U)}
    (hπV : ∀ k (u u' : U), (u' : V) = πT k u →
      πV k (Submodule.Quotient.mk u) = Submodule.Quotient.mk u') :
    Representation.IsInvariantForm πV (ω.reduction U).toBilinForm := by
  refine Representation.isInvariantForm_iff.2 fun k v v' ↦ ?_
  induction v using Submodule.Quotient.induction_on with | H u => ?_
  induction v' using Submodule.Quotient.induction_on with | H u' => ?_
  have h := hπV k u ⟨_, hU k u u.property⟩ rfl
  have h' := hπV k u' ⟨_, hU k u' u'.property⟩ rfl
  simpa [h, h'] using hπT k u u'

end Functoriality

section Map

variable {ω : SymplecticForm V} {U U' : Submodule ℝ V}

variable (ω) in
/-- **Reduction along a smaller subspace.** For subspaces `U' ≤ U` such that the radical
`U' ∩ U'^ω` of `U'` is `ω`-orthogonal to `U`, the map `[u] ↦ [u]` from the reduced space of `U'`
to that of `U`. It preserves the reduced forms
(`TauCeti.SymplecticForm.reduction_reducedSpaceMap`), so it is injective
(`TauCeti.SymplecticForm.injective_reducedSpaceMap`), and it is onto when `U ≤ U' + U^ω`
(`TauCeti.SymplecticForm.surjective_reducedSpaceMap`). -/
noncomputable def reducedSpaceMap (hle : U' ≤ U) (hrad : U' ⊓ ω.orthogonal U' ≤ ω.orthogonal U) :
    ω.ReducedSpace U' →ₗ[ℝ] ω.ReducedSpace U :=
  Submodule.mapQ _ _ (Submodule.inclusion hle) fun u hu ↦ by
    rw [Submodule.mem_comap, mem_ker_restrict_iff]
    exact hrad ⟨u.property, (mem_ker_restrict_iff ω U').1 hu⟩

@[simp]
theorem reducedSpaceMap_mk (hle : U' ≤ U) (hrad : U' ⊓ ω.orthogonal U' ≤ ω.orthogonal U)
    (u : U') :
    ω.reducedSpaceMap hle hrad (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (Submodule.inclusion hle u) :=
  (rfl)

/-- The map `[u] ↦ [u]` of reduced spaces preserves the reduced forms. -/
@[simp]
theorem reduction_reducedSpaceMap (hle : U' ≤ U) (hrad : U' ⊓ ω.orthogonal U' ≤ ω.orthogonal U)
    (a b : ω.ReducedSpace U') :
    ω.reduction U (ω.reducedSpaceMap hle hrad a) (ω.reducedSpaceMap hle hrad b) =
      ω.reduction U' a b := by
  induction a using Submodule.Quotient.induction_on with | H u => ?_
  induction b using Submodule.Quotient.induction_on with | H v => ?_
  simp

/-- The map `[u] ↦ [u]` of reduced spaces is injective: a vector of `U'` that is `ω`-orthogonal to
`U` is `ω`-orthogonal to `U'`. -/
theorem injective_reducedSpaceMap (hle : U' ≤ U) (hrad : U' ⊓ ω.orthogonal U' ≤ ω.orthogonal U) :
    Function.Injective (ω.reducedSpaceMap hle hrad) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  induction a using Submodule.Quotient.induction_on with | H u => ?_
  rw [reducedSpaceMap_mk, ReducedSpace.mk_eq_zero_iff] at ha
  exact ReducedSpace.mk_eq_zero_iff.2 (ω.orthogonal_le hle ha)

/-- The map `[u] ↦ [u]` of reduced spaces is onto when every vector of `U` is a vector of `U'` up
to a vector of `U^ω`. -/
theorem surjective_reducedSpaceMap (hle : U' ≤ U) (hrad : U' ⊓ ω.orthogonal U' ≤ ω.orthogonal U)
    (h : U ≤ U' ⊔ ω.orthogonal U) : Function.Surjective (ω.reducedSpaceMap hle hrad) := by
  intro a
  induction a using Submodule.Quotient.induction_on with | H u => ?_
  obtain ⟨u', hu', r, hr, hu'r⟩ := Submodule.mem_sup.1 (h u.property)
  refine ⟨Submodule.Quotient.mk ⟨u', hu'⟩, ?_⟩
  rw [reducedSpaceMap_mk, ReducedSpace.mk_eq_mk_iff, Submodule.coe_inclusion, ← hu'r,
    sub_add_cancel_left]
  exact neg_mem hr

end Map

section SkewAdjoint

variable (ω : SymplecticForm V) {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- A skew-adjoint endomorphism `A` of `(V, ω)` preserving `U` preserves `U ∩ U^ω`, the kernel of
the restriction of `ω` to `U`: for `u ∈ U^ω` and `y ∈ U`, `ω(y, A u) = -ω(A y, u) = 0`. -/
private theorem ker_restrict_le_comap_restrict (A : skewAdjointLieSubalgebra ω.toBilinForm)
    {U : Submodule ℝ V} (hU : ∀ u ∈ U, (A : Module.End ℝ V) u ∈ U) :
    LinearMap.ker (ω.toBilinForm.restrict U) ≤
      (LinearMap.ker (ω.toBilinForm.restrict U)).comap ((A : Module.End ℝ V).restrict hU) := by
  intro u hu
  rw [Submodule.mem_comap, mem_ker_restrict_iff, LinearMap.coe_restrict_apply, mem_orthogonal_iff]
  rw [mem_ker_restrict_iff, mem_orthogonal_iff] at hu
  intro y hy
  have h := skewAdjointLieSubalgebra.apply_left A y u
  rw [show ω.toBilinForm ((A : Module.End ℝ V) y) u = 0 from hu _ (hU y hy)] at h
  exact neg_eq_zero.1 h.symm

/-- The endomorphism `[u] ↦ [A u]` of the reduced space induced by a skew-adjoint endomorphism `A`
of `(V, ω)` preserving `U`. -/
private noncomputable def reducedSpaceEnd (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (U : Submodule ℝ V) (hU : ∀ u ∈ U, (A : Module.End ℝ V) u ∈ U) :
    Module.End ℝ (ω.ReducedSpace U) :=
  Submodule.mapQ _ _ ((A : Module.End ℝ V).restrict hU) (ker_restrict_le_comap_restrict ω A hU)

private theorem reducedSpaceEnd_mk (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (U : Submodule ℝ V) (hU : ∀ u ∈ U, (A : Module.End ℝ V) u ∈ U) (u : U) :
    reducedSpaceEnd ω A U hU (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨(A : Module.End ℝ V) u, hU u u.property⟩ :=
  (rfl)

/-- The induced endomorphism of the reduced space is skew-adjoint for the reduced form. -/
private theorem reducedSpaceEnd_mem (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (U : Submodule ℝ V) (hU : ∀ u ∈ U, (A : Module.End ℝ V) u ∈ U) :
    reducedSpaceEnd ω A U hU ∈ skewAdjointLieSubalgebra (ω.reduction U).toBilinForm := by
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun x y ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H u =>
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    rw [Pi.neg_apply, map_neg, reducedSpaceEnd_mk, reducedSpaceEnd_mk]
    exact skewAdjointLieSubalgebra.apply_left A u v

/-- **Skew-adjoint endomorphisms descend to the reduced space.** A linear family
`ρ : L → sp(V, ω)` of skew-adjoint endomorphisms which all preserve `U` induces the linear family
`ξ ↦ ([u] ↦ [ρ ξ u])` of skew-adjoint endomorphisms of the reduced space `U ⧸ (U ∩ U^ω)` for the
reduced form. It is the infinitesimal counterpart of
`TauCeti.SymplecticForm.reducedSpaceRepresentation`. -/
noncomputable def reducedSpaceSkewAdjoint (ρ : L →ₗ[ℝ] skewAdjointLieSubalgebra ω.toBilinForm)
    (U : Submodule ℝ V) (hU : ∀ ξ, ∀ u ∈ U, (ρ ξ : Module.End ℝ V) u ∈ U) :
    L →ₗ[ℝ] skewAdjointLieSubalgebra (ω.reduction U).toBilinForm where
  toFun ξ := ⟨reducedSpaceEnd ω (ρ ξ) U (hU ξ), reducedSpaceEnd_mem ω (ρ ξ) U (hU ξ)⟩
  map_add' ξ η := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    induction x using Submodule.Quotient.induction_on with
    | H u =>
      simp only [AddMemClass.coe_add, LinearMap.add_apply, reducedSpaceEnd_mk,
        ← Submodule.Quotient.mk_add]
      congr 1
      exact Subtype.ext (by simp)
  map_smul' c ξ := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    induction x using Submodule.Quotient.induction_on with
    | H u =>
      simp only [SetLike.val_smul, LinearMap.smul_apply, reducedSpaceEnd_mk, RingHom.id_apply,
        ← Submodule.Quotient.mk_smul]
      congr 1
      exact Subtype.ext (by simp)

/-- The induced endomorphism of the reduced space is `[u] ↦ [ρ ξ u]`. -/
@[simp]
theorem reducedSpaceSkewAdjoint_mk (ρ : L →ₗ[ℝ] skewAdjointLieSubalgebra ω.toBilinForm)
    (U : Submodule ℝ V) (hU : ∀ ξ, ∀ u ∈ U, (ρ ξ : Module.End ℝ V) u ∈ U) (ξ : L) (u : U) :
    (ω.reducedSpaceSkewAdjoint ρ U hU ξ : Module.End ℝ (ω.ReducedSpace U))
        (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨(ρ ξ : Module.End ℝ V) u, hU ξ u u.property⟩ :=
  (rfl)

end SkewAdjoint


section Subspaces

variable {ω : SymplecticForm V} {U L : Submodule ℝ V}

/-- The image in the reduced space of `L ∩ U`, for an isotropic subspace `L`, is isotropic. -/
theorem IsIsotropic.reduction_map (hL : ω.IsIsotropic L) :
    (ω.reduction U).IsIsotropic
      ((L.comap U.subtype).map (LinearMap.ker (ω.toBilinForm.restrict U)).mkQ) := by
  rw [isIsotropic_iff]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact (isIsotropic_iff.1 hL) u hu v hv

/-- **Reduction of Lagrangian subspaces.** For a coisotropic subspace `U` and a Lagrangian
subspace `L`, the image of `L ∩ U` in the reduced space `U ⧸ U^ω` is Lagrangian. -/
theorem IsLagrangian.reduction_map [FiniteDimensional ℝ V] (hL : ω.IsLagrangian L)
    (hU : ω.IsCoisotropic U) :
    (ω.reduction U).IsLagrangian
      ((L.comap U.subtype).map (LinearMap.ker (ω.toBilinForm.restrict U)).mkQ) := by
  refine isLagrangian_iff.2 ⟨hL.isIsotropic.reduction_map, ?_⟩
  rw [isCoisotropic_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H u =>
  -- `u` is `ω`-orthogonal to `L ∩ U`, hence lies in `(L ∩ U)^ω = L + U^ω`.
  have hu : (u : V) ∈ ω.orthogonal (L ⊓ U) := by
    rw [mem_orthogonal_iff']
    intro y hy
    simpa using (mem_orthogonal_iff'.1 hx) (Submodule.Quotient.mk ⟨y, hy.2⟩)
      ⟨⟨y, hy.2⟩, hy.1, rfl⟩
  rw [orthogonal_inf, le_antisymm (isCoisotropic_iff_le.1 hL.isCoisotropic)
    (isIsotropic_iff_le.1 hL.isIsotropic)] at hu
  obtain ⟨l, hl, c, hc, hlc⟩ := Submodule.mem_sup.1 hu
  -- Since `U^ω ⊆ U`, the `L`-component `l = u - c` lies in `L ∩ U` and has the class of `u`.
  have hlU : l ∈ U := by
    have : l = u - c := by rw [← hlc]; abel
    exact this ▸ U.sub_mem u.property (isCoisotropic_iff_le.1 hU hc)
  refine ⟨⟨l, hlU⟩, hl, ReducedSpace.mk_eq_mk_iff.2 ?_⟩
  have : l - (u : V) = -c := by rw [← hlc]; abel
  exact this ▸ (ω.orthogonal U).neg_mem hc

/-- For an injective `ι : V' → V` with image in `U` and a lift `s` of the reduced space
`V_U = U^ω ⧸ (U ∩ U^ω)` to `U^ω`, the map `V' × V_U → V`, `(w, v) ↦ ι w + s v` is injective: if
`ι w + s v = 0`, then `s v` lies in `U^ω ∩ U`, so `v = 0`, and then `w = 0`. -/
theorem injective_coprod_subtype_comp [FiniteDimensional ℝ V] {ι : V' →ₗ[ℝ] V}
    (hι : Function.Injective ι) (hιU : LinearMap.range ι ≤ U)
    {s : ω.ReducedSpace (ω.orthogonal U) →ₗ[ℝ] ω.orthogonal U}
    (hs : ∀ v, Submodule.Quotient.mk (s v) = v) :
    Function.Injective (ι.coprod ((ω.orthogonal U).subtype ∘ₗ s)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨w, v⟩ h
  simp only [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.comp_apply,
    Submodule.subtype_apply] at h
  obtain rfl : v = 0 := by
    rw [← hs v, ReducedSpace.mk_eq_zero_iff, ω.orthogonal_orthogonal,
      eq_neg_of_add_eq_zero_right h, neg_mem_iff]
    exact hιU ⟨w, rfl⟩
  rw [map_zero, Submodule.coe_zero, add_zero] at h
  exact Prod.ext (hι (h.trans (map_zero ι).symm)) rfl

/-- For a lift `s` of the reduced space `U^ω ⧸ (U ∩ U^ω)` to `U^ω`, the sum of `U` and the image of
`s` is coisotropic: a vector `ω`-orthogonal to it lies in `U^ω` with zero class in the reduced
space, so in `(U^ω)^ω = U`. -/
theorem isCoisotropic_sup_range_subtype_comp [FiniteDimensional ℝ V]
    {s : ω.ReducedSpace (ω.orthogonal U) →ₗ[ℝ] ω.orthogonal U}
    (hs : ∀ v, Submodule.Quotient.mk (s v) = v) :
    ω.IsCoisotropic (U ⊔ LinearMap.range ((ω.orthogonal U).subtype ∘ₗ s)) := by
  refine isCoisotropic_iff.2 fun y hy ↦ Submodule.mem_sup_left ?_
  have hyU : y ∈ ω.orthogonal U := ω.orthogonal_le le_sup_left hy
  have h0 : (Submodule.Quotient.mk ⟨y, hyU⟩ : ω.ReducedSpace (ω.orthogonal U)) = 0 :=
    (ω.reduction (ω.orthogonal U)).separatingLeft _ fun v ↦ by
      rw [← hs v]
      exact (reduction_mk ω _ _ _).trans
        (ω.isRefl.eq_zero (hy _ (Submodule.mem_sup_right ⟨v, rfl⟩)))
  rwa [ReducedSpace.mk_eq_zero_iff, ω.orthogonal_orthogonal] at h0

end Subspaces

end TauCeti.SymplecticForm
