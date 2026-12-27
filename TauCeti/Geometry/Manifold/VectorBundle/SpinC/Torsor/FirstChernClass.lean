/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.TransitionSign
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Turaev
import TauCeti.Topology.VectorBundle.SpinStructure.Twist.FirstChernClass

/-!
# First Chern classes in the `H²(M; ℤ)` torsor of `Spinᶜ` structures

Let `V` be a vector bundle with fibre metrics over a compact manifold `M`. The group `H²(M; ℤ)` acts
on isomorphism classes of `Spinᶜ` structures on `V` by twisting
(`TauCeti.SpinCStructure.isoClassAddAction`), and the classes which induce a given orientation of
`V` form a torsor when there are any. This file computes the first Chern class of the determinant
line along this action. With the sign `ε = TauCeti.circleBundleTransitionSign` relating the
transition class of a circle bundle, through which `H²(M; ℤ)` acts, to its first Chern class,

`c₁(a +ᵥ 𝔰) = c₁(𝔰) + 2 ε a`

(`TauCeti.SpinCStructure.IsoClass.firstChernClass_vadd`). The sign is the same for all manifolds and
all bundles. It does not affect the following consequences.

* **The values of `c₁`.** The first Chern classes of the `Spinᶜ` structures with the orientation of
  `𝔰` form the coset `c₁(𝔰) + 2 H²(M; ℤ)`
  (`TauCeti.SpinCStructure.IsoClass.exists_firstChernClass_eq_iff`).
* **The fibres of `c₁`.** Two `Spinᶜ` structures with the same orientation have the same first Chern
  class exactly when they differ by a class `a` with `2 a = 0`
  (`TauCeti.SpinCStructure.IsoClass.firstChernClass_eq_iff_exists_vadd_eq`). So `c₁` determines the
  `Spinᶜ` structure among those with a given orientation exactly when `H²(M; ℤ)` has no element of
  order two (`TauCeti.SpinCStructure.IsoClass.injOn_firstChernClass_iff`).
* **Torsion `Spinᶜ` structures.** If `c₁(𝔰)` is a torsion class, then `c₁(a +ᵥ 𝔰)` is torsion
  exactly when `a` is (`TauCeti.SpinCStructure.IsoClass.isOfFinAddOrder_firstChernClass_vadd_iff`).

For the `Spinᶜ` structures of nowhere vanishing vector fields on a three-manifold
(`TauCeti.VectorFieldClass.toSpinCIsoClass`), which all induce the given orientation, the first
Chern class determines the structure when `H²(M; ℤ)` has no element of order two
(`TauCeti.VectorFieldClass.toSpinCIsoClass_eq_iff_firstChernClass_eq`).

The group acting has coefficients `ℤ` and first Chern classes have coefficients `ULift ℤ`; they are
compared through `TopCat.uliftIntCohomologyIso`.

## Main results

* `TauCeti.SpinCStructure.IsoClass.firstChernClass_vadd`: `c₁(a +ᵥ 𝔰) = c₁(𝔰) + 2 ε a`.
* `TauCeti.SpinCStructure.IsoClass.firstChernClass_vadd_eq_iff`: `a` preserves the first Chern class
  exactly when `2 a = 0`.
* `TauCeti.SpinCStructure.IsoClass.exists_firstChernClass_eq_iff`: the first Chern classes of
  `Spinᶜ` structures with a given orientation form a coset of `2 H²(M; ℤ)`.
* `TauCeti.SpinCStructure.IsoClass.injOn_firstChernClass_iff`: the first Chern class determines the
  `Spinᶜ` structure exactly in the absence of elements of order two.

## References

* D. Salamon, *Spin Geometry and Seiberg–Witten Invariants*, §5.2, Theorem 5.8.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
-/

public section

noncomputable section

open Bundle CategoryTheory Module TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-- The group `H²(M; ℤ)` of singular cohomology classes, in which transition classes of principal
circle bundles take values. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

/-- The change of coefficients from `ℤ` to `ULift ℤ`, on the group acting on `Spinᶜ` structures. -/
private def uliftEquiv (M : Type) [TopologicalSpace M] :
    H²(M; ℤ) ≃+ (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  ((TopCat.of M).uliftIntCohomologyIso 2).symm.toLinearEquiv.toAddEquiv

private theorem uliftEquiv_apply {M : Type} [TopologicalSpace M] (a : H²(M; ℤ)) :
    uliftEquiv M a = ((TopCat.of M).uliftIntCohomologyIso 2).inv a :=
  rfl

namespace SpinCStructure.IsoClass

open TauCeti.OrthonormalFrameLift.IsoClass (mk_eq_mk_iff fiberOrientation_mk)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} {V : M → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] {n : ℕ} [NeZero n]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless]

/-! ### The first Chern class along the action -/

section Action

variable [CompactSpace M] (a : H²(M; ℤ)) (c : IsoClass F V n)

/-- **The first Chern class along the action of `H²(M; ℤ)` on `Spinᶜ` structures.** Over a compact
manifold, `c₁(a +ᵥ 𝔰) = c₁(𝔰) + 2 ε a`, for the universal sign
`ε = TauCeti.circleBundleTransitionSign` relating transition classes of circle bundles, through
which `H²(M; ℤ)` acts, to first Chern classes. -/
@[simp]
theorem firstChernClass_vadd :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    (a +ᵥ c).firstChernClass = c.firstChernClass +
      (2 * (circleBundleTransitionSign : ℤ)) • ((TopCat.of M).uliftIntCohomologyIso 2).inv a := by
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨L, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM a
  rw [circleBundleTransitionClass_vadd_mk, firstChernClass_mk, firstChernClass_mk,
    firstChernClass_twist, lineFirstChernClass_eq_circleBundleTransitionSign_zsmul L IM, mul_zsmul,
    ofNat_zsmul]

/-- A class `a ∈ H²(M; ℤ)` preserves the first Chern class of a `Spinᶜ` structure over a compact
manifold exactly when `2 a = 0`. -/
theorem firstChernClass_vadd_eq_iff :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    (a +ᵥ c).firstChernClass = c.firstChernClass ↔ 2 • a = 0 := by
  rw [firstChernClass_vadd, add_eq_left, ← uliftEquiv_apply, ← EmbeddingLike.map_eq_zero_iff
    (f := uliftEquiv M), map_nsmul]
  rcases Int.units_eq_one_or circleBundleTransitionSign with h | h <;> simp [h, ofNat_zsmul]

/-- **Torsion `Spinᶜ` structures.** If the first Chern class of a `Spinᶜ` structure `𝔰` over a
compact manifold is a torsion class, then that of `a +ᵥ 𝔰` is a torsion class exactly when `a` is.
So the torsion `Spinᶜ` structures with the orientation of `𝔰` are its translates by the torsion
subgroup of `H²(M; ℤ)`. -/
theorem isOfFinAddOrder_firstChernClass_vadd_iff {c : IsoClass F V n}
    (hc : IsOfFinAddOrder c.firstChernClass) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    IsOfFinAddOrder (a +ᵥ c).firstChernClass ↔ IsOfFinAddOrder a := by
  have h2 : IsOfFinAddOrder ((2 * (circleBundleTransitionSign : ℤ)) • uliftEquiv M a) ↔
      IsOfFinAddOrder (uliftEquiv M a) := by
    rcases Int.units_eq_one_or circleBundleTransitionSign with h | h <;>
      simp [h, ofNat_zsmul, isOfFinAddOrder_nsmul]
  rw [firstChernClass_vadd, ← uliftEquiv_apply]
  exact ((AddCommGroup.torsion _).add_mem_cancel_left hc).trans
    (h2.trans ((uliftEquiv M).injective.isOfFinAddOrder_iff (f := (uliftEquiv M).toAddMonoidHom)))

end Action

/-! ### The first Chern classes of `Spinᶜ` structures with a given orientation -/

section Orientation

variable [ContinuousFiberNorm F V] [CompactSpace M]
  (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) {c d : IsoClass F V n}

include IM in
/-- **The first Chern classes of `Spinᶜ` structures with a given orientation form a coset of
`2 H²(M; ℤ)`.** Over a compact manifold, a class `u` is the first Chern class of a `Spinᶜ` structure
with the orientation of `𝔰` exactly when `u = c₁(𝔰) + 2 v` for some `v`. -/
theorem exists_firstChernClass_eq_iff (c : IsoClass F V n)
    (u : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (∃ d : IsoClass F V n, d.fiberOrientation det_toSpecialOrthogonal_pos o =
        c.fiberOrientation det_toSpecialOrthogonal_pos o ∧ d.firstChernClass = u) ↔
      ∃ v, u = c.firstChernClass + 2 • v := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
    obtain ⟨t, rfl⟩ := IsoClass.exists_mk_eq d
    rw [fiberOrientation_mk, fiberOrientation_mk] at hd
    rw [firstChernClass_mk, firstChernClass_mk]
    exact s.exists_firstChernClass_eq_add_two_nsmul t o (congrFun hd.symm)
  · rintro ⟨v, rfl⟩
    obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
    obtain ⟨L, _, _, _, _, _, _, rfl⟩ := exists_lineFirstChernClass_eq IM v
    refine ⟨.mk (s.twist L), ?_, ?_⟩
    · ext1 x
      rw [fiberOrientation_mk, fiberOrientation_mk, fiberOrientation_twist]
    · rw [firstChernClass_mk, firstChernClass_mk, firstChernClass_twist]

/-- **`Spinᶜ` structures with the same first Chern class differ by a class of order at most two.**
Over a compact manifold, two `Spinᶜ` structures with the same orientation have the same first Chern
class exactly when one is the translate of the other by a class `a ∈ H²(M; ℤ)` with `2 a = 0`. -/
theorem firstChernClass_eq_iff_exists_vadd_eq
    (h : c.fiberOrientation det_toSpecialOrthogonal_pos o =
      d.fiberOrientation det_toSpecialOrthogonal_pos o) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    c.firstChernClass = d.firstChernClass ↔ ∃ a : H²(M; ℤ), 2 • a = 0 ∧ a +ᵥ c = d := by
  let := isoClassAddAction IM (F := F) (V := V) (n := n)
  constructor
  · intro hcd
    obtain ⟨a, rfl, -⟩ := existsUnique_vadd_eq IM o h
    exact ⟨a, (firstChernClass_vadd_eq_iff IM a c).1 hcd.symm, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ((firstChernClass_vadd_eq_iff IM a c).2 ha).symm

include IM in
/-- **When the first Chern class determines a `Spinᶜ` structure.** Over a compact manifold, suppose
that some `Spinᶜ` structure on `V` induces the orientation `σ`. The first Chern class is injective
on the isomorphism classes of `Spinᶜ` structures inducing `σ` exactly when `H²(M; ℤ)` has no element
of order two. -/
theorem injOn_firstChernClass_iff {σ : ∀ x, Orientation ℝ (V x) (Fin n)}
    (hσ : c.fiberOrientation det_toSpecialOrthogonal_pos o = σ) :
    Set.InjOn (firstChernClass (F := F) (E := V) (n := n))
        {d | d.fiberOrientation det_toSpecialOrthogonal_pos o = σ} ↔
      ∀ a : H²(M; ℤ), 2 • a = 0 → a = 0 := by
  let := isoClassAddAction IM (F := F) (V := V) (n := n)
  constructor
  · intro h a ha
    refine vadd_left_injective IM c ((h ((fiberOrientation_vadd IM a c o).trans hσ) hσ
      ((firstChernClass_vadd_eq_iff IM a c).2 ha)).trans (zero_vadd _ c).symm)
  · intro h d hd e he hde
    obtain ⟨a, ha, rfl⟩ :=
      (firstChernClass_eq_iff_exists_vadd_eq IM o (hd.trans he.symm)).1 hde
    rw [h a ha, zero_vadd]

end Orientation

end SpinCStructure.IsoClass

/-! ### Vector fields on three-manifolds -/

namespace VectorFieldClass

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContinuousFiberNorm F V]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [CompactSpace M]

include IM in
/-- **The first Chern class determines the `Spinᶜ` structure of a vector field**, when `H²(M; ℤ)`
has no element of order two: two classes of nowhere vanishing sections of an oriented rank-three
bundle over a compact manifold have the same `Spinᶜ` structure exactly when their first Chern
classes agree. -/
theorem toSpinCIsoClass_eq_iff_firstChernClass_eq (s : VectorBundleOrientation F V (Fin 3))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (hF : finrank ℝ F = 3)
    (hM : ∀ a : H²(M; ℤ), 2 • a = 0 → a = 0) (c d : VectorFieldClass F V) :
    toSpinCIsoClass s o hF c = toSpinCIsoClass s o hF d ↔
      (toSpinCIsoClass s o hF c).firstChernClass = (toSpinCIsoClass s o hF d).firstChernClass :=
  ⟨congrArg _, fun h ↦ (SpinCStructure.IsoClass.injOn_firstChernClass_iff IM o rfl).2 hM rfl
    (funext fun x ↦ by simp) h⟩

end VectorFieldClass

end TauCeti
