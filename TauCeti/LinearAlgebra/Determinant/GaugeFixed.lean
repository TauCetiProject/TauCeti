/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Line
public import TauCeti.LinearAlgebra.Prod.Ker

/-!
# Gauge-fixed operators of a complex and their determinant lines

Let `G --d₀--> B --d₁--> C` be linear maps with `d₁ ∘ d₀ = 0`: in gauge theory `d₀` is the
infinitesimal action of the gauge group on configurations and `d₁` the linearization of a
gauge-invariant equation. A *gauge row* is a linear map `P : B → A` such that `P ∘ d₀ : G → A` is
bijective; for instance `P = d₀*` is the formal adjoint of `d₀` for some metric on configurations,
and `ker P` is the corresponding slice of the gauge action. The *gauge-fixed operator* is
`(P, d₁) : B → A × C` (`LinearMap.prod P d₁`).

This file shows that the kernel and cokernel of the gauge-fixed operator do not depend on the gauge
row: they are the cohomology of the complex at `B` and at `C`.

* **The kernel.** Every `b ∈ B` splits as `b = (b - d₀ g) + d₀ g` with `P (b - d₀ g) = 0`, for the
  unique `g` with `P (d₀ g) = P b`. Sending an element of `ker (P, d₁)` to its class is a linear
  isomorphism `ker (P, d₁) ≃ ker d₁ ⧸ range d₀` (`LinearMap.gaugeFixedKerEquiv`), whose inverse
  sends the class of `c` to `c - d₀ g` (`LinearMap.coe_gaugeFixedKerEquiv_symm_mk`).
* **The cokernel.** Since `P` is onto and `B = ker P + ker d₁`, the range of `(P, d₁)` is
  `A × range d₁` (`LinearMap.range_prod_eq_prod_top_range`), and the second coordinate is a linear
  isomorphism `coker (P, d₁) ≃ C ⧸ range d₁` (`LinearMap.gaugeFixedCokerEquiv`). This side needs
  only that `P ∘ d₀` is onto.

So for two gauge rows `P : B → A` and `Q : B → A'` the determinant lines
`det (ker L) ⊗ (det (coker L))^*` of `L_P = (P, d₁)` and of `L_Q = (Q, d₁)` are canonically
isomorphic (`LinearMap.gaugeFixedDetLineEquiv`), with no choice of bases or orientations. On
kernels this isomorphism is the projection along the gauge orbits, `b ↦ b - d₀ g` with
`Q (d₀ g) = Q b` (`LinearMap.coe_gaugeFixedKerEquiv_trans_symm_apply`), and on cokernels it is the
identity of `C ⧸ range d₁`. The comparisons are coherent: the comparison of a row with itself is
the identity and comparisons compose (`LinearMap.gaugeFixedDetLineEquiv_self`,
`LinearMap.gaugeFixedDetLineEquiv_trans`). Rescaling the gauge row by a linear isomorphism
`e : A ≃ A'`, for instance multiplying it by a positive constant or identifying imaginary with real
functions, gives the comparison of `L_P` with `L_(e ∘ P)` that is the transport of determinant lines
along the commuting square `(id, e × id)` (`LinearMap.gaugeFixedDetLineEquiv_comp_eq_detLineCongr`).

The determinant lines here are those of `LinearMap.detLine`; they are lines only when
`ker d₁ ⧸ range d₀` and `C ⧸ range d₁` are finite-dimensional. In Seiberg–Witten theory this is
the algebraic input for comparing the determinant lines of the linearized equations in two gauge
slices, such as Taubes's charge-one slice of the large-parameter equations and the slice of the
metric on determinant connections and spinors; the gauge rows of these slices are in
`TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian`.

## Main definitions

* `LinearMap.gaugeFixedKerEquiv`: `ker (P, d₁) ≃ ker d₁ ⧸ range d₀`.
* `LinearMap.gaugeFixedCokerEquiv`: `coker (P, d₁) ≃ C ⧸ range d₁`.
* `LinearMap.gaugeFixedDetLineEquiv`: `det (P, d₁) ≃ det (Q, d₁)` for two gauge rows.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press (1996), Chapter 4 (the
  deformation complex and its gauge-fixed operator).
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334 (the charge-one gauge slice).
-/

public section

noncomputable section

open Module Submodule

namespace LinearMap

section Ring

variable {R : Type*} [Ring R] {G B A A' C : Type*} [AddCommGroup G] [Module R G]
  [AddCommGroup B] [Module R B] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup C] [Module R C] {d₀ : G →ₗ[R] B} {d₁ : B →ₗ[R] C} {P : B →ₗ[R] A}
  {Q : B →ₗ[R] A'}

/-- The gauge correction `g` of `b`: the unique element with `P (d₀ g) = P b`. -/
private def gaugeCorrection (hP : Function.Bijective (P ∘ₗ d₀)) (b : B) : G :=
  (LinearEquiv.ofBijective (P ∘ₗ d₀) hP).symm (P b)

private theorem gaugeCorrection_def (hP : Function.Bijective (P ∘ₗ d₀)) (b : B) :
    gaugeCorrection hP b = (LinearEquiv.ofBijective (P ∘ₗ d₀) hP).symm (P b) :=
  rfl

private theorem apply_gaugeCorrection (hP : Function.Bijective (P ∘ₗ d₀)) (b : B) :
    P (d₀ (gaugeCorrection hP b)) = P b :=
  (LinearEquiv.ofBijective (P ∘ₗ d₀) hP).apply_symm_apply (P b)

/-- Subtracting the gauge correction moves a cocycle `c` into the kernel of `(P, d₁)`. -/
private theorem sub_gaugeCorrection_mem_ker_prod (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Bijective (P ∘ₗ d₀)) (c : ker d₁) :
    (c : B) - d₀ (gaugeCorrection hP c) ∈ ker (P.prod d₁) := by
  have hd₀ (g : G) : d₁ (d₀ g) = 0 := LinearMap.congr_fun h g
  exact mem_ker_prod.2 ⟨by rw [map_sub, apply_gaugeCorrection, sub_self],
    by rw [map_sub, hd₀, mem_ker.1 c.property, sub_zero]⟩

/-- **The configurations split into slice and gauge directions.** If `d₁ ∘ d₀ = 0` and `P ∘ d₀` is
onto, every configuration is a sum of an element of the slice `ker P` and a cocycle; indeed
`b = (b - d₀ g) + d₀ g` for any `g` with `P (d₀ g) = P b`. -/
theorem ker_sup_ker_eq_top_of_surjective_comp (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Surjective (P ∘ₗ d₀)) : ker P ⊔ ker d₁ = ⊤ := by
  refine eq_top_iff.2 fun b _ ↦ ?_
  obtain ⟨g, hg⟩ := hP (P b)
  rw [← sub_add_cancel b (d₀ g)]
  refine Submodule.add_mem_sup (mem_ker.2 ?_) (mem_ker.2 (LinearMap.congr_fun h g))
  rw [map_sub, ← comp_apply, hg, sub_self]

/-- **The range of the gauge-fixed operator.** If `d₁ ∘ d₀ = 0` and `P ∘ d₀` is onto, the range of
`(P, d₁)` is `A × range d₁`. -/
theorem range_prod_eq_prod_top_range (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Surjective (P ∘ₗ d₀)) :
    range (P.prod d₁) = (⊤ : Submodule R A).prod (range d₁) := by
  rw [range_prod_eq (ker_sup_ker_eq_top_of_surjective_comp h hP),
    range_eq_top.2 (Function.Surjective.of_comp (f := P) hP)]

variable (d₀) in
/-- The class map `ker (P, d₁) → ker d₁ ⧸ range d₀`. -/
private def gaugeFixedKerMap : ker (P.prod d₁) →ₗ[R] ker d₁ ⧸ (range d₀).comap (ker d₁).subtype :=
  ((range d₀).comap (ker d₁).subtype).mkQ ∘ₗ Submodule.inclusion (ker_prod_le_ker_right P d₁)

private theorem gaugeFixedKerMap_bijective (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Bijective (P ∘ₗ d₀)) :
    Function.Bijective (gaugeFixedKerMap d₀ (P := P) (d₁ := d₁)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb ↦ ?_, fun c ↦ ?_⟩
  · -- A slice element that is a gauge direction `d₀ g` has `P (d₀ g) = 0`, so `g = 0`.
    simp only [gaugeFixedKerMap, comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion, mem_range] at hb
    obtain ⟨g, hg⟩ := hb
    have hPb : P b = 0 := (mem_ker_prod.1 b.property).1
    have hg' : (b : B) = d₀ g := hg.symm
    have : g = 0 := hP.1 (by simp [← hg', hPb])
    exact Subtype.ext (by simp [hg', this])
  · -- A cocycle `c` is cohomologous to `c - d₀ g`, which lies in the slice.
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ⟨⟨_, sub_gaugeCorrection_mem_ker_prod h hP c⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ?_
    simp [Submodule.mem_comap]

/-- **The kernel of a gauge-fixed operator is the cohomology of the complex.** If `d₁ ∘ d₀ = 0`
and `P ∘ d₀` is bijective, sending an element of the kernel of `(P, d₁)` to its class is a linear
isomorphism `ker (P, d₁) ≃ ker d₁ ⧸ range d₀`. -/
def gaugeFixedKerEquiv (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Bijective (P ∘ₗ d₀)) :
    ker (P.prod d₁) ≃ₗ[R] ker d₁ ⧸ (range d₀).comap (ker d₁).subtype :=
  LinearEquiv.ofBijective _ (gaugeFixedKerMap_bijective h hP)

@[simp]
theorem gaugeFixedKerEquiv_apply (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Bijective (P ∘ₗ d₀))
    (b : ker (P.prod d₁)) :
    gaugeFixedKerEquiv h hP b =
      Submodule.Quotient.mk ⟨b, (Submodule.mem_inf.1 ((ker_prod P d₁).le b.property)).2⟩ := by
  simp [gaugeFixedKerEquiv, gaugeFixedKerMap, Submodule.inclusion_apply]

/-- The inverse of `LinearMap.gaugeFixedKerEquiv` sends the class of a cocycle `c` to the slice
representative `c - d₀ g`, where `g` is the unique element with `P (d₀ g) = P c`. -/
@[simp]
theorem coe_gaugeFixedKerEquiv_symm_mk (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Bijective (P ∘ₗ d₀))
    (c : ker d₁) :
    ((gaugeFixedKerEquiv h hP).symm (Submodule.Quotient.mk c) : B) =
      c - d₀ ((LinearEquiv.ofBijective (P ∘ₗ d₀) hP).symm (P c)) := by
  have heq : (gaugeFixedKerEquiv h hP).symm (Submodule.Quotient.mk c) =
      ⟨_, sub_gaugeCorrection_mem_ker_prod h hP c⟩ := by
    refine (gaugeFixedKerEquiv h hP).symm_apply_eq.2 ?_
    rw [gaugeFixedKerEquiv_apply]
    refine (Submodule.Quotient.eq _).2 ?_
    simp [Submodule.mem_comap]
  rw [heq, Submodule.coe_mk, gaugeCorrection_def]

/-- **The comparison on kernels is the projection along the gauge orbits.** The isomorphism of
kernels underlying `LinearMap.gaugeFixedDetLineEquiv` sends `b ∈ ker (P, d₁)` to `b - d₀ g`, where
`g` is the unique element with `Q (d₀ g) = Q b`. -/
theorem coe_gaugeFixedKerEquiv_trans_symm_apply (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Bijective (P ∘ₗ d₀)) (hQ : Function.Bijective (Q ∘ₗ d₀))
    (b : ker (P.prod d₁)) :
    (((gaugeFixedKerEquiv h hP).trans (gaugeFixedKerEquiv h hQ).symm) b : B) =
      b - d₀ ((LinearEquiv.ofBijective (Q ∘ₗ d₀) hQ).symm (Q b)) := by
  rw [LinearEquiv.trans_apply, gaugeFixedKerEquiv_apply, coe_gaugeFixedKerEquiv_symm_mk]

variable (d₁ P) in
/-- The second coordinate followed by the quotient map, `A × C → C ⧸ range d₁`. -/
private def gaugeFixedCokerMap : A × C →ₗ[R] C ⧸ range d₁ :=
  (range d₁).mkQ ∘ₗ snd R A C

private theorem surjective_gaugeFixedCokerMap :
    Function.Surjective (gaugeFixedCokerMap d₁ (A := A)) :=
  (range d₁).mkQ_surjective.comp snd_surjective

private theorem ker_gaugeFixedCokerMap_eq (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Surjective (P ∘ₗ d₀)) :
    range (P.prod d₁) = ker (gaugeFixedCokerMap d₁ (A := A)) := by
  rw [range_prod_eq_prod_top_range h hP]
  ext ⟨a, c⟩
  simp [gaugeFixedCokerMap, Submodule.mem_prod]

/-- **The cokernel of a gauge-fixed operator is the cokernel of `d₁`.** If `d₁ ∘ d₀ = 0` and
`P ∘ d₀` is onto, the second coordinate induces a linear isomorphism
`coker (P, d₁) ≃ C ⧸ range d₁`. -/
def gaugeFixedCokerEquiv (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Surjective (P ∘ₗ d₀)) :
    ((A × C) ⧸ range (P.prod d₁)) ≃ₗ[R] C ⧸ range d₁ :=
  (Submodule.quotEquivOfEq _ _ (ker_gaugeFixedCokerMap_eq h hP)).trans
    ((gaugeFixedCokerMap d₁ (A := A)).quotKerEquivOfSurjective surjective_gaugeFixedCokerMap)

@[simp]
theorem gaugeFixedCokerEquiv_mk (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Surjective (P ∘ₗ d₀))
    (x : A × C) :
    gaugeFixedCokerEquiv h hP (Submodule.Quotient.mk x) = Submodule.Quotient.mk x.2 := by
  rw [gaugeFixedCokerEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    quotKerEquivOfSurjective_apply_mk]
  simp [gaugeFixedCokerMap]

/-- The inverse of `LinearMap.gaugeFixedCokerEquiv` sends the class of `c` to the class of
`(0, c)`. -/
@[simp]
theorem gaugeFixedCokerEquiv_symm_mk (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Surjective (P ∘ₗ d₀))
    (c : C) :
    (gaugeFixedCokerEquiv h hP).symm (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ((0 : A), c) := by
  rw [LinearEquiv.symm_apply_eq, gaugeFixedCokerEquiv_mk]

end Ring

section CommRing

variable {R : Type*} [CommRing R] {G B A A' A'' C : Type*} [AddCommGroup G] [Module R G]
  [AddCommGroup B] [Module R B] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup A''] [Module R A''] [AddCommGroup C] [Module R C]
  {d₀ : G →ₗ[R] B} {d₁ : B →ₗ[R] C} {P : B →ₗ[R] A} {Q : B →ₗ[R] A'} {S : B →ₗ[R] A''}

/-- **The determinant lines of two gauge-fixed operators.** If `d₁ ∘ d₀ = 0` and `P ∘ d₀` and
`Q ∘ d₀` are bijective, the determinant lines `det (ker L) ⊗ (det (coker L))^*` of the gauge-fixed
operators `(P, d₁)` and `(Q, d₁)` are canonically isomorphic: both kernels are `ker d₁ ⧸ range d₀`
and both cokernels are `C ⧸ range d₁` (`LinearMap.gaugeFixedKerEquiv`,
`LinearMap.gaugeFixedCokerEquiv`). -/
def gaugeFixedDetLineEquiv (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Bijective (P ∘ₗ d₀))
    (hQ : Function.Bijective (Q ∘ₗ d₀)) : (P.prod d₁).detLine ≃ₗ[R] (Q.prod d₁).detLine :=
  detLineCongrKerCoker ((gaugeFixedKerEquiv h hP).trans (gaugeFixedKerEquiv h hQ).symm)
    ((gaugeFixedCokerEquiv h hP.2).trans (gaugeFixedCokerEquiv h hQ.2).symm)

theorem gaugeFixedDetLineEquiv_def (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Bijective (P ∘ₗ d₀))
    (hQ : Function.Bijective (Q ∘ₗ d₀)) :
    gaugeFixedDetLineEquiv h hP hQ =
      detLineCongrKerCoker ((gaugeFixedKerEquiv h hP).trans (gaugeFixedKerEquiv h hQ).symm)
        ((gaugeFixedCokerEquiv h hP.2).trans (gaugeFixedCokerEquiv h hQ.2).symm) :=
  (rfl)

/-- The comparison of a gauge-fixed operator with itself is the identity. -/
@[simp]
theorem gaugeFixedDetLineEquiv_self (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Bijective (P ∘ₗ d₀)) :
    gaugeFixedDetLineEquiv h hP hP = LinearEquiv.refl R _ := by
  rw [gaugeFixedDetLineEquiv_def, LinearEquiv.self_trans_symm, LinearEquiv.self_trans_symm,
    detLineCongrKerCoker_refl]

/-- **The comparisons are coherent.** Comparing `(P, d₁)` with `(Q, d₁)` and then with `(S, d₁)`
is comparing `(P, d₁)` with `(S, d₁)`. -/
theorem gaugeFixedDetLineEquiv_trans (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Bijective (P ∘ₗ d₀))
    (hQ : Function.Bijective (Q ∘ₗ d₀)) (hS : Function.Bijective (S ∘ₗ d₀)) :
    (gaugeFixedDetLineEquiv h hP hQ).trans (gaugeFixedDetLineEquiv h hQ hS) =
      gaugeFixedDetLineEquiv h hP hS := by
  rw [gaugeFixedDetLineEquiv_def, gaugeFixedDetLineEquiv_def, gaugeFixedDetLineEquiv_def,
    ← detLineCongrKerCoker_trans]
  congr 1 <;> ext x <;> simp

/-- The inverse of the comparison of `(P, d₁)` with `(Q, d₁)` is the comparison of `(Q, d₁)` with
`(P, d₁)`. -/
@[simp]
theorem gaugeFixedDetLineEquiv_symm (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Bijective (P ∘ₗ d₀))
    (hQ : Function.Bijective (Q ∘ₗ d₀)) :
    (gaugeFixedDetLineEquiv h hP hQ).symm = gaugeFixedDetLineEquiv h hQ hP := by
  simp [gaugeFixedDetLineEquiv_def]

/-- **Rescaling the gauge row.** For a linear isomorphism `e : A ≃ A'`, the comparison of `(P, d₁)`
with `(e ∘ P, d₁)` is the transport of determinant lines along the commuting square with the
identity of the configurations and `e × id` on the targets. For instance multiplying the gauge row
by a unit acts on the determinant line only through this square, which induces the identity on
kernels and on cokernels. -/
theorem gaugeFixedDetLineEquiv_comp_eq_detLineCongr (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Bijective (P ∘ₗ d₀)) (e : A ≃ₗ[R] A') :
    gaugeFixedDetLineEquiv h hP (Q := e.toLinearMap ∘ₗ P) (e.bijective.comp hP) =
      (P.prod d₁).detLineCongr (LinearEquiv.refl R B) (e.prodCongr (LinearEquiv.refl R C))
        (LinearMap.ext fun b ↦ by simp) := by
  rw [gaugeFixedDetLineEquiv_def, detLineCongr_eq_detLineCongrKerCoker]
  congr 1
  · ext b
    rw [coe_gaugeFixedKerEquiv_trans_symm_apply]
    have hPb : P b = 0 := (mem_ker_prod.1 b.property).1
    simp [hPb]
  · refine LinearEquiv.toLinearMap_injective
      (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_))
    obtain ⟨a, c⟩ := x
    simp [Submodule.Quotient.equiv_apply, Submodule.Quotient.eq,
      range_prod_eq_prod_top_range (P := e.toLinearMap ∘ₗ P) h (e.surjective.comp hP.2),
      Submodule.mem_prod]

end CommRing

end LinearMap
