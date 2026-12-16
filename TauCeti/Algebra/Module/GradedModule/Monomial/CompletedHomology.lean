/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.Algebra.Module.GradedModule.Monomial.PowerSeries

/-!
# Homology of completed monomially graded complexes

Let `deg x k` be the degree of the chain `U ^ k x`, for `x : σ` and `k : ℕ`, and let `d` be a
square-zero `S[U]`-linear endomorphism of the polynomial chains `σ →₀ S[U]`, homogeneous of degree
`r` for a grading whose pieces are the monomial pieces of `deg` (`TauCeti.monomialGradedPiece`),
such as `TauCeti.monomialGrading`. A **completion** of `d` is a square-zero
`S⟦U⟧`-linear endomorphism `dc` of the completed chains `σ → S⟦U⟧` which

* extends `d`: it agrees with `d` on polynomial chains read in the completion, and
* commutes with homogeneous components, shifting the degree by `r`: the degree-`(a + r)` component
  of `dc c` is `dc` of the degree-`a` component of `c` (`TauCeti.completedMonomialComponent`).

The completed differentials of Floer-type complexes over `𝔽₂⟦U⟧` are of this form; they are given
by locally finite polynomial coefficients, and the second condition then follows from
`TauCeti.completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent`.

The completed chains are not the base change of the polynomial chains along `S[U] → S⟦U⟧` when
there are infinitely many generators, and even for finitely many the homology of `dc` is not read
off from that of `d` without an argument. When only finitely many chains `U ^ k x` have each degree,
this file supplies that argument, degree by degree, on the chain carriers:

* **Completed cycles and boundaries are products.** A completed chain is a cycle exactly when
  each of its homogeneous components is a polynomial cycle
  (`TauCeti.mem_ker_iff_forall_exists_completedMonomialComponent`), and a boundary exactly when
  its component of degree `a + r` is the boundary of a polynomial chain of degree `a`, for every
  `a` (`TauCeti.mem_range_iff_forall_exists_completedMonomialComponent`).
* **Boundaries are detected in the completion.** A homogeneous polynomial chain is a boundary
  exactly when its image is a completed boundary
  (`TauCeti.coe_polynomial_finsupp_mem_range_iff`), and then it is the boundary of a homogeneous
  polynomial chain (`TauCeti.exists_mem_monomialGradedPiece_eq_of_coe_mem_range`).
* **Completed homology is a product.** The homology of `dc` is, as an `S`-module, the product over
  all degrees `a` of the degree-`a` pieces of the homology of `d`, graded by the classes of the
  polynomial cycles of each degree (`TauCeti.completedMonomialHomologyEquivPi`): the degree-`a`
  entry of the class of a completed cycle is the class of the polynomial cycle which is its
  degree-`a` component (`TauCeti.completedMonomialHomologyEquivPi_homologyπ`). When `U` lowers
  every degree by `δ`, `U` acts on the product by moving the entry of degree `a + δ` to degree `a`
  (`TauCeti.coe_completedMonomialHomologyEquivPi_X_smul`).
* **Completed chain maps.** A completion `fc` of an `S[U]`-linear map `f` between two such
  complexes, agreeing with `f` on polynomial chains and commuting with homogeneous components up
  to a shift `s`, is a chain map as soon as `f` is
  (`TauCeti.comp_eq_comp_of_completedMonomialComponent`). On homology, written as products of
  graded pieces, the map induced by `fc` sends the degree-`a` entry to the degree-`(s + a)` entry
  by the map induced by `f`
  (`TauCeti.completedMonomialHomologyEquivPi_homologyMap`): the continuous extension of a chain map
  is computed degree by degree on the polynomial complexes.

No equality of the completion of the homology of `d` with the homology of the completion is assumed;
the finitely many monomials in each degree are what make each homogeneous component of a completed
chain a polynomial chain (`TauCeti.exists_mem_monomialGradedPiece_coe_eq`).

## Main definitions

* `TauCeti.completedMonomialHomologyEquivPi`: the homology of a completion is the product of the
  graded pieces of the homology of the polynomial complex.

## Main results

* `TauCeti.mem_ker_iff_forall_exists_completedMonomialComponent`: completed cycles, degree by
  degree.
* `TauCeti.mem_range_iff_forall_exists_completedMonomialComponent`: completed boundaries, degree
  by degree.
* `TauCeti.coe_polynomial_finsupp_mem_range_iff`: a homogeneous polynomial chain is a boundary
  exactly when its image is a completed boundary.
* `TauCeti.completedMonomialHomologyEquivPi_homologyπ`: the product decomposition on classes of
  cycles.
* `TauCeti.coe_completedMonomialHomologyEquivPi_X_smul`: the action of `U` on the product.
* `TauCeti.comp_eq_comp_of_completedMonomialComponent`: the completion of a chain map is a chain
  map.
* `TauCeti.completedMonomialHomologyEquivPi_homologyMap`: completed chain maps act on the product
  degree by degree.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2.3 (completed complexes over `𝔽⟦U⟧` as
  direct products over their generators, graded degree by degree).
-/

public section

open PowerSeries

namespace TauCeti

variable {S : Type*} [CommRing S] {σ ι : Type*} [DecidableEq ι] [AddGroup ι] {deg : σ → ℕ → ι}
  {r : ι} {d : (σ →₀ Polynomial S) →ₗ[Polynomial S] σ →₀ Polynomial S}
  {dc : (σ → S⟦X⟧) →ₗ[S⟦X⟧] σ → S⟦X⟧}
  (hext : ∀ p : σ →₀ Polynomial S, dc (fun x => (p x : S⟦X⟧)) = fun x => (d p x : S⟦X⟧))
  (hcomp : ∀ a c, completedMonomialComponent S deg (a + r) (dc c) =
    dc (completedMonomialComponent S deg a c))
  (hfin : ∀ a, {xk : σ × ℕ | deg xk.1 xk.2 = a}.Finite)

/-! ### Cycles and boundaries -/

include hext hcomp hfin in
/-- **Completed cycles are products of polynomial cycles.** For a completion `dc` of `d`, a
completed chain is a cycle exactly when, in every degree `a`, its degree-`a` component is a
polynomial cycle of degree `a`, read in the completion. -/
theorem mem_ker_iff_forall_exists_completedMonomialComponent {c : σ → S⟦X⟧} :
    c ∈ LinearMap.ker dc ↔ ∀ a, ∃ z ∈ monomialGradedPiece S deg a, d z = 0 ∧
      (fun x => (z x : S⟦X⟧)) = completedMonomialComponent S deg a c := by
  refine ⟨fun hc a => ?_, fun h => ?_⟩
  · -- The degree-`a` component is a polynomial chain, and `dc` kills it since `dc c = 0`.
    obtain ⟨z, hz, hzc⟩ := exists_mem_monomialGradedPiece_coe_eq (hfin a)
      (completedMonomialComponent_mem (R := S) (deg := deg) a c)
    refine ⟨z, hz, coe_polynomial_finsupp_injective ?_, hzc⟩
    beta_reduce
    rw [← hext, hzc, ← hcomp, LinearMap.mem_ker.mp hc, map_zero, coe_polynomial_finsupp_zero]
  · -- Every component of `dc c` is `dc` of a component of `c`, which vanishes.
    rw [LinearMap.mem_ker]
    refine ext_completedMonomialComponent (R := S) (deg := deg) fun a => ?_
    obtain ⟨z, -, hdz, hzc⟩ := h (a - r)
    rw [map_zero, ← sub_add_cancel a r, hcomp, ← hzc, hext, hdz, coe_polynomial_finsupp_zero]

include hext hcomp in
/-- A completed chain is a boundary as soon as, for every `a`, its degree-`(a + r)` component is the
completed degree-`(a + r)` component of the boundary of a polynomial chain. -/
private theorem mem_range_of_forall_exists {c : σ → S⟦X⟧}
    (h : ∀ a, ∃ y : σ →₀ Polynomial S, completedMonomialComponent S deg (a + r)
      (fun x => (d y x : S⟦X⟧)) = completedMonomialComponent S deg (a + r) c) :
    c ∈ LinearMap.range dc := by
  choose y hy using h
  -- Assemble the degree-`a` components of the chains `y a` into one completed chain `b`.
  obtain ⟨b, hb⟩ := exists_forall_completedMonomialComponent_eq (R := S) (deg := deg) fun a =>
    ⟨completedMonomialComponent S deg a fun x => (y a x : S⟦X⟧),
      completedMonomialComponent_mem (R := S) (deg := deg) a _⟩
  refine ⟨b, ext_completedMonomialComponent (R := S) (deg := deg) fun a => ?_⟩
  rw [← sub_add_cancel a r, hcomp, hb]
  dsimp only
  rw [← hcomp, hext, hy]

include hext hcomp hfin in
/-- **Completed boundaries are products of polynomial boundaries.** For a completion `dc` of `d`,
a completed chain is a boundary exactly when, in every degree `a`, its degree-`(a + r)` component is
the boundary of a polynomial chain of degree `a`, read in the completion. -/
theorem mem_range_iff_forall_exists_completedMonomialComponent {c : σ → S⟦X⟧} :
    c ∈ LinearMap.range dc ↔ ∀ a, ∃ y ∈ monomialGradedPiece S deg a,
      (fun x => (d y x : S⟦X⟧)) = completedMonomialComponent S deg (a + r) c := by
  refine ⟨?_, fun h => mem_range_of_forall_exists hext hcomp fun a => ?_⟩
  · rintro ⟨b, rfl⟩ a
    obtain ⟨y, hy, hyb⟩ := exists_mem_monomialGradedPiece_coe_eq (hfin a)
      (completedMonomialComponent_mem (R := S) (deg := deg) a b)
    exact ⟨y, hy, by rw [← hext, hyb, hcomp]⟩
  · obtain ⟨y, -, hy⟩ := h a
    refine ⟨y, ?_⟩
    rw [hy, completedMonomialComponent_eq_self_iff]
    exact completedMonomialComponent_mem _ _

include hext hcomp hfin in
/-- **Completed boundaries of polynomial chains are polynomial boundaries.** For a completion `dc`
of `d`, a polynomial chain of degree `a + r` whose image in the completion is a completed boundary
is the boundary of a polynomial chain of degree `a`. -/
theorem exists_mem_monomialGradedPiece_eq_of_coe_mem_range {a : ι} {p : σ →₀ Polynomial S}
    (hp : p ∈ monomialGradedPiece S deg (a + r))
    (h : (fun x => (p x : S⟦X⟧)) ∈ LinearMap.range dc) :
    ∃ y ∈ monomialGradedPiece S deg a, d y = p := by
  obtain ⟨y, hy, hdy⟩ :=
    (mem_range_iff_forall_exists_completedMonomialComponent hext hcomp hfin).mp h a
  refine ⟨y, hy, coe_polynomial_finsupp_injective ?_⟩
  beta_reduce
  rw [hdy, completedMonomialComponent_eq_self_iff]
  exact coe_mem_completedMonomialGradedPiece_iff.mpr hp

include hext hcomp hfin in
/-- **The completion detects boundaries.** For a completion `dc` of `d`, a homogeneous polynomial
chain is a boundary exactly when its image in the completion is a completed boundary. -/
theorem coe_polynomial_finsupp_mem_range_iff {a : ι} {p : σ →₀ Polynomial S}
    (hp : p ∈ monomialGradedPiece S deg a) :
    (fun x => (p x : S⟦X⟧)) ∈ LinearMap.range dc ↔ p ∈ LinearMap.range d := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [← sub_add_cancel a r] at hp
    obtain ⟨y, -, rfl⟩ := exists_mem_monomialGradedPiece_eq_of_coe_mem_range hext hcomp hfin hp h
    exact LinearMap.mem_range_self d y
  · rintro ⟨y, rfl⟩
    exact ⟨_, hext y⟩

/-! ### Completed homology is the product of the graded pieces -/

/-- The polynomial chain of degree `a` which is the degree-`a` component of a completed chain. -/
private noncomputable def componentChain (a : ι) : (σ → S⟦X⟧) →ₗ[S] σ →₀ Polynomial S :=
  (monomialGradedPiece S deg a).subtype ∘ₗ
    (monomialGradedPieceEquivCompleted (hfin a)).symm.toLinearMap ∘ₗ
    (completedMonomialComponent S deg a).codRestrict _ (completedMonomialComponent_mem a)

omit [AddGroup ι] in
include hfin in
private theorem componentChain_mem (a : ι) (c : σ → S⟦X⟧) :
    componentChain hfin a c ∈ monomialGradedPiece S deg a :=
  Submodule.coe_mem _

omit [AddGroup ι] in
include hfin in
private theorem coe_componentChain (a : ι) (c : σ → S⟦X⟧) :
    (fun x => (componentChain hfin a c x : S⟦X⟧)) = completedMonomialComponent S deg a c := by
  have := coe_monomialGradedPieceEquivCompleted_apply (hfin a)
    ((monomialGradedPieceEquivCompleted (hfin a)).symm
      ⟨completedMonomialComponent S deg a c, completedMonomialComponent_mem a c⟩)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this.symm

omit [AddGroup ι] in
include hfin in
/-- A polynomial chain is `componentChain hfin a c` as soon as its image in the completion is the
degree-`a` component of `c`. -/
private theorem componentChain_eq {a : ι} {c : σ → S⟦X⟧} {z : σ →₀ Polynomial S}
    (hzc : (fun x => (z x : S⟦X⟧)) = completedMonomialComponent S deg a c) :
    componentChain hfin a c = z :=
  coe_polynomial_finsupp_injective (by beta_reduce; rw [coe_componentChain, hzc])

include hext hcomp hfin in
private theorem componentChain_mem_ker (a : ι) (z : LinearMap.ker dc) :
    componentChain hfin a z ∈ LinearMap.ker d := by
  rw [LinearMap.mem_ker]
  refine coe_polynomial_finsupp_injective ?_
  beta_reduce
  rw [← hext, coe_componentChain, ← hcomp, LinearMap.mem_ker.mp z.property, map_zero,
    coe_polynomial_finsupp_zero]

variable {hd : d ∘ₗ d = 0} {K : InternalGrading S (d.homology hd) ι}
  (hK : ∀ a y, y ∈ K.piece a ↔
    ∃ z : LinearMap.ker d, (z : σ →₀ Polynomial S) ∈ monomialGradedPiece S deg a ∧
      d.homologyπ hd z = y)

/-- The class of the degree-`a` component of a completed cycle, in the degree-`a` piece of the
homology of `d`. -/
private noncomputable def homologyComponent (a : ι) : LinearMap.ker dc →ₗ[S] K.piece a :=
  LinearMap.codRestrict _
    ((d.homologyπ hd).restrictScalars S ∘ₗ
      ((componentChain hfin a ∘ₗ (LinearMap.ker dc).subtype.restrictScalars S).codRestrict
        ((LinearMap.ker d).restrictScalars S) (componentChain_mem_ker hext hcomp hfin a)))
    fun z => (hK a _).mpr ⟨_, componentChain_mem hfin a (z : σ → S⟦X⟧), rfl⟩

private theorem coe_homologyComponent_apply (a : ι) (z : LinearMap.ker dc) :
    (homologyComponent hext hcomp hfin hK a z : d.homology hd) =
      d.homologyπ hd ⟨componentChain hfin a z, componentChain_mem_ker hext hcomp hfin a z⟩ :=
  (rfl)

/-- A completed cycle is a boundary exactly when the classes of all its components vanish. -/
private theorem forall_homologyComponent_eq_zero_iff (z : LinearMap.ker dc) :
    (∀ a, homologyComponent hext hcomp hfin hK a z = 0) ↔
      (z : σ → S⟦X⟧) ∈ LinearMap.range dc := by
  refine ⟨fun h => mem_range_of_forall_exists hext hcomp fun a => ?_, fun h a => ?_⟩
  · -- The component of degree `a + r` is the boundary of some polynomial chain.
    have hz := h (a + r)
    rw [← Submodule.coe_eq_zero, coe_homologyComponent_apply, LinearMap.homologyπ_eq_zero_iff]
      at hz
    obtain ⟨y, hy⟩ := hz
    refine ⟨y, ?_⟩
    rw [hy, coe_componentChain, completedMonomialComponent_eq_self_iff]
    exact completedMonomialComponent_mem _ _
  · rw [← Submodule.coe_eq_zero, coe_homologyComponent_apply, LinearMap.homologyπ_eq_zero_iff]
    obtain ⟨y, -, hy⟩ :=
      (mem_range_iff_forall_exists_completedMonomialComponent hext hcomp hfin).mp h (a - r)
    rw [sub_add_cancel] at hy
    exact ⟨y, (componentChain_eq hfin hy).symm⟩

/-- The map from the homology of the completion to the product of the graded pieces of the homology
of `d`. -/
private noncomputable def completedMonomialHomologyToPi (hdc : dc ∘ₗ dc = 0) :
    dc.homology hdc →ₗ[S] ∀ a, K.piece a :=
  (dc.boundariesInKer.restrictScalars S).liftQ
      (LinearMap.pi (homologyComponent hext hcomp hfin hK)) (fun z hz => by
        rw [LinearMap.mem_ker]
        exact funext
          ((forall_homologyComponent_eq_zero_iff hext hcomp hfin hK z).mpr hz)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv S dc.boundariesInKer).symm.toLinearMap

private theorem completedMonomialHomologyToPi_homologyπ (hdc : dc ∘ₗ dc = 0)
    (z : LinearMap.ker dc) :
    completedMonomialHomologyToPi hext hcomp hfin hK hdc (dc.homologyπ hdc z) =
      fun a => homologyComponent hext hcomp hfin hK a z := by
  simp only [completedMonomialHomologyToPi, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.homologyπ_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
  exact funext fun a => LinearMap.pi_apply _ _ _

private theorem completedMonomialHomologyToPi_bijective (hdc : dc ∘ₗ dc = 0) :
    Function.Bijective (completedMonomialHomologyToPi hext hcomp hfin hK hdc) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => ?_, fun F => ?_⟩
  · -- A class whose graded parts all vanish is the class of a completed boundary.
    obtain ⟨z, rfl⟩ := LinearMap.homologyπ_surjective _ _ y
    rw [completedMonomialHomologyToPi_homologyπ] at hy
    rw [LinearMap.homologyπ_eq_zero_iff]
    exact (forall_homologyComponent_eq_zero_iff hext hcomp hfin hK z).mp
      fun a => congr_fun hy a
  · -- Represent each graded class by a homogeneous polynomial cycle and assemble their images.
    choose z hz hzF using fun a => (hK a _).mp (F a).property
    obtain ⟨c, hc⟩ := exists_forall_completedMonomialComponent_eq (R := S) (deg := deg) fun a =>
      ⟨fun x => ((z a : σ →₀ Polynomial S) x : S⟦X⟧),
        coe_mem_completedMonomialGradedPiece_iff.mpr (hz a)⟩
    have hcyc : c ∈ LinearMap.ker dc :=
      (mem_ker_iff_forall_exists_completedMonomialComponent hext hcomp hfin).mpr fun a =>
        ⟨z a, hz a, (z a).property, (hc a).symm⟩
    refine ⟨dc.homologyπ hdc ⟨c, hcyc⟩, ?_⟩
    rw [completedMonomialHomologyToPi_homologyπ]
    funext a
    refine Subtype.ext ?_
    rw [coe_homologyComponent_apply, ← hzF a]
    congr 2
    exact componentChain_eq hfin (hc a).symm

/-- **The homology of a completion is the product of the graded pieces of the homology.** Let
`d` be a square-zero endomorphism of the polynomial chains, with finitely many chains `U ^ k x` of
each degree (`hfin`), and let `dc` be a completion of `d`: it agrees with `d` on polynomial chains
(`hext`) and commutes with homogeneous components (`hcomp`). Let `K` be a grading of the homology
of `d` whose degree-`a` piece consists of the classes of the polynomial cycles of degree `a`
(`hK`), such as the grading `TauCeti.InternalGrading.homology` induced by a grading of the chains
whose pieces are the monomial pieces of `deg`. Then the homology of `dc` over `S⟦U⟧` is, as an
`S`-module, the product over all degrees `a` of the degree-`a` pieces of `K`. The degree-`a` entry
of the class of a completed cycle is the class of the polynomial cycle which is its degree-`a`
component (`completedMonomialHomologyEquivPi_homologyπ`). -/
noncomputable def completedMonomialHomologyEquivPi (hdc : dc ∘ₗ dc = 0) :
    dc.homology hdc ≃ₗ[S] ∀ a, K.piece a :=
  LinearEquiv.ofBijective _ (completedMonomialHomologyToPi_bijective hext hcomp hfin hK hdc)

/-- The degree-`a` entry of the class of a completed cycle `c` is the class of a polynomial cycle
`z` whose image in the completion is the degree-`a` component of `c`. -/
theorem completedMonomialHomologyEquivPi_homologyπ (hdc : dc ∘ₗ dc = 0) {c : σ → S⟦X⟧}
    (hc : c ∈ LinearMap.ker dc) {a : ι} {z : σ →₀ Polynomial S} (hz : z ∈ LinearMap.ker d)
    (hzc : (fun x => (z x : S⟦X⟧)) = completedMonomialComponent S deg a c) :
    (completedMonomialHomologyEquivPi hext hcomp hfin hK hdc (dc.homologyπ hdc ⟨c, hc⟩) a :
        d.homology hd) = d.homologyπ hd ⟨z, hz⟩ := by
  rw [completedMonomialHomologyEquivPi, LinearEquiv.ofBijective_apply,
    completedMonomialHomologyToPi_homologyπ,
    coe_homologyComponent_apply]
  congr 2
  exact componentChain_eq hfin hzc

/-- **`U` moves the entries down.** When multiplying each chain `U ^ k x` by `U` lowers its degree
by `δ`, the degree-`a` entry of `U` times a class of the homology of the completion is `U` times the
degree-`(a + δ)` entry of the class. -/
theorem coe_completedMonomialHomologyEquivPi_X_smul (hdc : dc ∘ₗ dc = 0) {δ : ι}
    (hdeg : ∀ x k, deg x (k + 1) = deg x k - δ) (y : dc.homology hdc) (a : ι) :
    (completedMonomialHomologyEquivPi hext hcomp hfin hK hdc ((X : S⟦X⟧) • y) a :
        d.homology hd) =
      (Polynomial.X : Polynomial S) •
        (completedMonomialHomologyEquivPi hext hcomp hfin hK hdc y (a + δ) :
          d.homology hd) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := LinearMap.homologyπ_surjective _ _ y
  have hz := componentChain_mem_ker hext hcomp hfin (a + δ) ⟨c, hc⟩
  have hX := completedMonomialComponent_sub_X_smul (R := S) hdeg (a + δ) c
  rw [add_sub_cancel_right] at hX
  have hXc : (fun x => (((Polynomial.X : Polynomial S) • componentChain hfin (a + δ) c) x : S⟦X⟧)) =
      completedMonomialComponent S deg a ((X : S⟦X⟧) • c) := by
    rw [hX, ← coe_componentChain hfin]
    funext x
    simp only [Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul, Polynomial.coe_mul,
      Polynomial.coe_X]
  rw [LinearMap.smul_homologyπ,
    completedMonomialHomologyEquivPi_homologyπ hext hcomp hfin hK hdc _
      (Submodule.smul_mem _ _ hz) hXc,
    completedMonomialHomologyEquivPi_homologyπ hext hcomp hfin hK hdc hc hz
      (coe_componentChain hfin _ _), LinearMap.smul_homologyπ]

/-! ### Chain maps -/

section ChainMap

variable {τ : Type*} {deg' : τ → ℕ → ι}
  {d' : (τ →₀ Polynomial S) →ₗ[Polynomial S] τ →₀ Polynomial S}
  {dc' : (τ → S⟦X⟧) →ₗ[S⟦X⟧] τ → S⟦X⟧}
  (hext' : ∀ p : τ →₀ Polynomial S, dc' (fun y => (p y : S⟦X⟧)) = fun y => (d' p y : S⟦X⟧))
  (hcomp' : ∀ a c, completedMonomialComponent S deg' (a + r) (dc' c) =
    dc' (completedMonomialComponent S deg' a c))
  (hfin' : ∀ a, {yk : τ × ℕ | deg' yk.1 yk.2 = a}.Finite)
  {s : ι} {f : (σ →₀ Polynomial S) →ₗ[Polynomial S] τ →₀ Polynomial S}
  {fc : (σ → S⟦X⟧) →ₗ[S⟦X⟧] τ → S⟦X⟧}
  (hfext : ∀ p : σ →₀ Polynomial S, fc (fun x => (p x : S⟦X⟧)) = fun y => (f p y : S⟦X⟧))
  (hfcomp : ∀ a c, completedMonomialComponent S deg' (s + a) (fc c) =
    fc (completedMonomialComponent S deg a c))

include hext hcomp hfin hext' hcomp' hfext hfcomp in
/-- **The completion of a chain map is a chain map.** Let `dc` and `dc'` be completions of `d` and
`d'`, both shifting the degree by `r`, with finitely many chains `U ^ k x` of each degree on the
source, and let `fc` be a completion of `f`: it agrees with `f` on polynomial chains (`hfext`) and
commutes with homogeneous components, shifting the degree by `s` (`hfcomp`). If `f` is a chain map,
`f ∘ d = d' ∘ f`, then so is `fc`. The shift `s` is written on the left of the degrees, so that
`s + (a + r) = (s + a) + r` holds without commutativity of the degrees. -/
theorem comp_eq_comp_of_completedMonomialComponent (hf : f ∘ₗ d = d' ∘ₗ f) :
    fc ∘ₗ dc = dc' ∘ₗ fc := by
  refine LinearMap.ext fun c => ext_completedMonomialComponent (R := S) (deg := deg') fun e => ?_
  -- The degree-`a` component of `c`, for `s + (a + r) = e`, is a polynomial chain `z`, and both
  -- sides have degree-`e` component the image of `f (d z) = d' (f z)`.
  obtain ⟨z, -, hz⟩ := exists_mem_monomialGradedPiece_coe_eq (hfin (-s + e - r))
    (completedMonomialComponent_mem (R := S) (deg := deg) (-s + e - r) c)
  have he : e = s + ((-s + e - r) + r) := by rw [sub_add_cancel, add_neg_cancel_left]
  have he' : e = (s + (-s + e - r)) + r := by rw [add_assoc, ← he]
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  conv_lhs => rw [he, hfcomp, hcomp, ← hz, hext, hfext]
  conv_rhs => rw [he', hcomp', hfcomp, ← hz, hfext, hext']
  rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply]

variable {hd' : d' ∘ₗ d' = 0} {K' : InternalGrading S (d'.homology hd') ι}
  (hK' : ∀ a y, y ∈ K'.piece a ↔
    ∃ z : LinearMap.ker d', (z : τ →₀ Polynomial S) ∈ monomialGradedPiece S deg' a ∧
      d'.homologyπ hd' z = y)

include hfext hfcomp in
/-- **Completed chain maps act on completed homology degree by degree.** In the setting of
`TauCeti.comp_eq_comp_of_completedMonomialComponent`, write the homology of the completions `dc`
and `dc'` as the products of the graded pieces of the homology of `d` and `d'`
(`TauCeti.completedMonomialHomologyEquivPi`). Then the degree-`(s + a)` entry of the image of a
class under the map induced by `fc` is the image of its degree-`a` entry under the map induced by
`f`: on homology, the completion of `f` is the product of the maps that `f` induces between the
graded pieces. -/
theorem completedMonomialHomologyEquivPi_homologyMap (hdc : dc ∘ₗ dc = 0)
    (hdc' : dc' ∘ₗ dc' = 0) (hf : f ∘ₗ d = d' ∘ₗ f) (y : dc.homology hdc) (a : ι) :
    (completedMonomialHomologyEquivPi hext' hcomp' hfin' hK' hdc'
        (LinearMap.homologyMap fc hdc hdc'
          (comp_eq_comp_of_completedMonomialComponent hext hcomp hfin hext' hcomp' hfext hfcomp hf)
          y) (s + a) :
        d'.homology hd') =
      LinearMap.homologyMap f hd hd' hf
        (completedMonomialHomologyEquivPi hext hcomp hfin hK hdc y a : d.homology hd) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := LinearMap.homologyπ_surjective _ _ y
  obtain ⟨z, -, hdz, hzc⟩ :=
    (mem_ker_iff_forall_exists_completedMonomialComponent hext hcomp hfin).mp hc a
  have hz : z ∈ LinearMap.ker d := LinearMap.mem_ker.mpr hdz
  -- The degree-`(s + a)` component of `fc c` is `fc` of the degree-`a` component `z` of `c`, which
  -- is the polynomial chain `f z`.
  have hfzc : (fun y => (f z y : S⟦X⟧)) = completedMonomialComponent S deg' (s + a) (fc c) := by
    rw [hfcomp, ← hzc, hfext]
  rw [LinearMap.homologyMap_homologyπ,
    completedMonomialHomologyEquivPi_homologyπ hext' hcomp' hfin' hK' hdc' _
      (LinearMap.map_mem_ker_of_comp_eq (d := d) (e := d') f hf hz) hfzc,
    completedMonomialHomologyEquivPi_homologyπ hext hcomp hfin hK hdc hc hz hzc,
    LinearMap.homologyMap_homologyπ]

end ChainMap

end TauCeti
